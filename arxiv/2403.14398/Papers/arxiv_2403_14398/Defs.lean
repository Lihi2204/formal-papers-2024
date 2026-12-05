module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zih-Syuan Huang, Ching-pei Lee,
   "Regularized Adaptive Momentum Dual Averaging with an Efficient Inexact Subproblem Solver for
   Training Structured Neural Network", arXiv:2403.14398 (v1), https://arxiv.org/abs/2403.14398.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixShrinkage
public import PaperLib.Optimization.CardinalityConstrained.Basic
public import PaperLib.Optimization.FirstOrder.NonconvexProximalGradient
public import PaperLib.Optimization.VariationalAnalysis.ManifoldIdentification
public import PaperLib.Probability.StochasticApproximation.RuszczynskiTracking

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Algorithmic Framework for RAMDA and Inexact ProxGen (`arXiv:2403.14398v1`)

This module formalizes the stochastic composite optimization problem, algorithmic recursions,
inexactness conditions, proximal-gradient subproblem solver, variational structure interfaces,
and nuclear-norm regularization carriers from:

* Zih-Syuan Huang and Ching-pei Lee, *Regularized Adaptive Momentum Dual Averaging with an
  Efficient Inexact Subproblem Solver for Training Structured Neural Network*,
  `arXiv:2403.14398v1` (2024).

All declarations reside in `namespace Papers.arxiv_2403_14398` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Indexing convention

For an iterate sequence `W : ℕ → ...` initialized at `W 0`, step index `t : ℕ` represents the
`(t + 1)`-th outer iteration of Algorithms 1 and 3 (`t_paper = t + 1 ≥ 1`), updating from
`W t` (`W^{t_paper - 1}`) to `W (t + 1)` (`W^{t_paper}`):
* Cumulative dual-averaging sequences `V, U : ℕ → ...` and `α : ℕ → ℝ` satisfy `V 0 = 0`,
  `U 0 = 0`, `α 0 = 0`, and at step `t : ℕ` (`t_paper = t + 1`),
  `ramdaWeight η t = η t * √((t : ℝ) + 1)`,
  `ramdaAlpha η (t + 1) = ramdaAlpha η t + ramdaWeight η t`,
  `V (t + 1) = V t + s_t • G t`, and `U (t + 1) = U t + s_t • (G t ∘ G t)`.
* The subproblem iterate sequence `WHat : ℕ → ...` has `WHat t` representing `\hat{W}^{t_paper}`
  obtained by approximately minimizing `ramdaSubproblemObj` at cumulative level `t + 1` from
  previous iterate `W t`, and `W (t + 1) = (1 - c t) • W t + c t • WHat t`.
* Similarly, in ProxGen (Algorithm 3), `m 0 = 0`, `m (t + 1) = ρ t • m t + (1 - ρ t) • G t`, and
  `W (t + 1)` approximately minimizes `proxGenSubproblemObj` around `W t`.

## Main declarations

* **Problem (1)**:
  `expectedLoss`, `compositeObjective`, `realCompositeObjective`, `stationarySet`.
* **RAMDA dual-averaging and momentum updates (Eqs. 2–5, Algorithm 1 `\label{alg:framework}`)**:
  `hadamardSq` (backed by `Optimization.hadamardProd`), `diagLin`, `ramdaWeight`, `ramdaAlpha`,
  `ramdaStepRatio`, `ramdaGradAccum`, `ramdaSqAccum`, `ramdaPrecondDiag`, `ramdaPrecond`,
  `ramdaMaxDiag`, `ramdaSmoothPart`, `ramdaSmoothGrad`, `ramdaSubproblemObj`,
  `ramdaScaledSmoothPart`, `ramdaScaledSmoothGrad`, `ramdaScaledSubproblemObj`, `ramdaMomentumStep`,
  `IsRamdaTrajectory`.
* **ProxGen framework (Eq. 6 `\label{eq:proxgen}`, Algorithm 3 `\label{alg:proxgen}`, C-1..C-5)**:
  `proxGenSmoothPart`, `proxGenSmoothGrad`, `proxGenSubproblemObj`, `proxGenMomentum`,
  `IsProxGenTrajectory`, `ProxGenSmoothLowerBounded`, `ProxGenUnbiasedBoundedVar`,
  `ProxGenBoundedIteratesAndGrads`, `ProxGenUpperPrecond`, `ProxGenLowerPrecondStep`.
* **Inexactness criterion and PG solver (Eqs. 7–8, Algorithm 2 `\label{alg:solver}`)**:
  `SatisfiesInexactSubproblem`, `errorEnergy`, `pgSmoothPart`, `pgSmoothGrad`, `pgSolverIter`,
  `pgEffectiveStep`, `pgSolverRun`.
* **Definitions 1–2 and Appendix E**:
  `isPartlySmoothAt_iff_paper`, `isProxRegularAtFor_iff_paper`, `isProxRegularAt_iff_paper`,
  `fixedRankManifold` (paired with `Matrix.singularValueThreshold`).

## Source correspondence

* `\label{eq:f}` (`ramda.tex`:453–456): `expectedLoss`, `compositeObjective`, `stationarySet`.
* `\label{eq:da}` (`ramda.tex`:480–488): `Optimization.hadamardProd`, `hadamardSq`,
  `ramdaWeight`, `ramdaGradAccum`, `ramdaSqAccum`.
* `\label{eq:ramda}` (`ramda.tex`:493–497): `ramdaPrecondDiag`, `ramdaPrecond`, `ramdaAlpha`.
* `\label{eq:prox}` (`ramda.tex`:503–507): `ramdaSubproblemObj`, `ramdaScaledSubproblemObj`.
* `\label{eq:update}` (`ramda.tex`:514–516): `ramdaMomentumStep`.
* `\label{alg:framework}` (`ramda.tex`:528–554): `IsRamdaTrajectory`.
* `\label{eq:proxgen}` (`ramda.tex`:564–568): `proxGenSubproblemObj`.
* `\label{eq:inexact}` (`ramda.tex`:591–594): `SatisfiesInexactSubproblem`.
* `\label{eq:eps}` (`ramda.tex`:618–620): `errorEnergy`.
* `\label{alg:solver}` (`ramda.tex`:625–640): `pgEffectiveStep`, `pgSolverIter`, `pgSolverRun`.
* `\label{def:ps}` (`ramda.tex`:715–730) & Prox-regularity (`ramda.tex`:736–745):
  `isPartlySmoothAt_iff_paper`, `isProxRegularAtFor_iff_paper`, `isProxRegularAt_iff_paper`.
* `\label{alg:proxgen}` (`ramda.tex`:1507–1534) & `(C-1)`–`(C-5)` (`ramda.tex`:1540–1568):
  `proxGenMomentum`, `IsProxGenTrajectory`, `ProxGenSmoothLowerBounded`,
  `ProxGenUnbiasedBoundedVar`, `ProxGenBoundedIteratesAndGrads`, `ProxGenUpperPrecond`,
  `ProxGenLowerPrecondStep`.
* `\label{app:nuc}` (`ramda.tex`:1980–1993): `Matrix.singularValueThreshold`, `fixedRankManifold`.

## Formalization Notes

See `README.md#formalization-notes` (in `(C-1)` at `ramda.tex`:1541–1542, `L ≥ 0` is tightened
to `L_pos : 0 < L` to match `(C-5)` `ramda.tex`:1563 where `δ / (3 L)` appears; Algorithm 2
`ramda.tex`:633 omits the step size `θ` on `prox_ψ`, restored in `pgSolverIter` matching
`ramda.tex`:1153).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix NNReal Pointwise
  ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2403_14398

/-! ### Coordinatewise Hadamard operations and diagonal preconditioners on `EuclideanSpace` -/

section HadamardPointwise

/-- Coordinatewise Hadamard square `u ∘ u` on `EuclideanSpace ℝ ι` (`ramda.tex`:483–484),
backed by `Optimization.hadamardProd`. -/
noncomputable def hadamardSq {ι : Type*} (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Optimization.hadamardProd u u

theorem hadamardSq_def {ι : Type*} (u : EuclideanSpace ℝ ι) :
    hadamardSq u = Optimization.hadamardProd u u := by rfl

@[simp, grind =]
theorem hadamardSq_apply {ι : Type*} (u : EuclideanSpace ℝ ι) (i : ι) :
    hadamardSq u i = u i ^ 2 := by
  rw [hadamardSq_def, Optimization.hadamardProd_apply, sq]

@[simp]
theorem hadamardSq_zero {ι : Type*} : hadamardSq (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i; simp

theorem hadamardSq_nonneg {ι : Type*} (u : EuclideanSpace ℝ ι) (i : ι) :
    0 ≤ hadamardSq u i := by
  rw [hadamardSq_apply]; exact sq_nonneg (u i)

/-- Continuous linear diagonal operator `Diag(d)` on `EuclideanSpace ℝ ι` sending `w` to
`i ↦ d i * w i` (`ramda.tex`:494, 499–500). -/
noncomputable def diagLin {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ d i * w i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }

theorem diagLin_def {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    (diagLin d : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      fun w ↦ WithLp.toLp 2 fun i ↦ d i * w i := by rfl

@[simp, grind =]
theorem diagLin_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) (w : EuclideanSpace ℝ ι) (i : ι) :
    diagLin d w i = d i * w i := by rfl

@[simp]
theorem diagLin_zero {ι : Type*} [Fintype ι] : diagLin (0 : ι → ℝ) = 0 := by
  ext w i; simp

@[simp]
theorem diagLin_const {ι : Type*} [Fintype ι] (c : ℝ) :
    diagLin (fun _ : ι ↦ c) = c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  ext w i; simp

theorem diagLin_add {ι : Type*} [Fintype ι] (d₁ d₂ : ι → ℝ) :
    diagLin (d₁ + d₂) = diagLin d₁ + diagLin d₂ := by
  ext w i; simp [add_mul]

theorem diagLin_smul {ι : Type*} [Fintype ι] (c : ℝ) (d : ι → ℝ) :
    diagLin (c • d) = c • diagLin d := by
  ext w i; simp [mul_assoc]

end HadamardPointwise

section EuclideanFintypeOps

variable {ι : Type*} [Fintype ι]

/-- Norm bound `‖u ∘ u‖ ≤ ‖u‖^2` on `EuclideanSpace ℝ ι`. -/
theorem norm_hadamardSq_le_norm_sq (u : EuclideanSpace ℝ ι) :
    ‖hadamardSq u‖ ≤ ‖u‖ ^ 2 := by
  have hsq : ‖hadamardSq u‖ ^ 2 ≤ (‖u‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖hadamardSq u i‖ ^ 2
        = ∑ i : ι, (u i ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hadamardSq_apply, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ (∑ i : ι, u i ^ 2) ^ 2 :=
          sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sq_nonneg (u i)
      _ = (∑ i : ι, ‖u i‖ ^ 2) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
  have habs := sq_le_sq.1 hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (sq_nonneg _)] at habs

/-- Local Lipschitz difference bound `‖u ∘ u - v ∘ v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖`. -/
theorem norm_hadamardSq_sub_le (u v : EuclideanSpace ℝ ι) :
    ‖hadamardSq u - hadamardSq v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hcoord : ∀ w : EuclideanSpace ℝ ι, ∀ i : ι, |w i| ≤ ‖w‖ := fun w i ↦ by
    have hsq : |w i| ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [sq_abs, EuclideanSpace.norm_sq_eq]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg |w j|) (Finset.mem_univ i)
    have habs := sq_le_sq.1 hsq
    rwa [abs_abs, abs_of_nonneg (norm_nonneg _)] at habs
  have hsq : ‖hadamardSq u - hadamardSq v‖ ^ 2 ≤ ((‖u‖ + ‖v‖) * ‖u - v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff : (hadamardSq u - hadamardSq v) i = (u i + v i) * (u i - v i) := by
      simp only [PiLp.sub_apply, hadamardSq_apply]; ring
    have hsum_le : |u i + v i| ≤ ‖u‖ + ‖v‖ :=
      (abs_add_le (u i) (v i)).trans (add_le_add (hcoord u i) (hcoord v i))
    rw [hdiff, Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs, PiLp.sub_apply]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hsum_le 2) (sq_nonneg _)
  have habs := sq_le_sq.1 hsq
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
    at habs

theorem inner_diagLin_self (d : ι → ℝ) (w : EuclideanSpace ℝ ι) :
    ⟪w, diagLin d w⟫ = ∑ i : ι, d i * w i ^ 2 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, diagLin_apply]
  ring

theorem inner_diagLin_comm (d : ι → ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, diagLin d v⟫ = ⟪diagLin d u, v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, diagLin_apply]
  ring

theorem norm_diagLin_apply_le {d : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M)
    (w : EuclideanSpace ℝ ι) : ‖diagLin d w‖ ≤ M * ‖w‖ := by
  have hsq : ‖diagLin d w‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [diagLin_apply, Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)
  have habs := sq_le_sq.1 hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hM (norm_nonneg _))] at habs

theorem opNorm_diagLin_le {d : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M) :
    ‖diagLin d‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (norm_diagLin_apply_le hM hd)

theorem lower_quad_diagLin {d : ι → ℝ} {δ : ℝ} (hd : ∀ i, δ ≤ d i) (w : EuclideanSpace ℝ ι) :
    δ * ‖w‖ ^ 2 ≤ ⟪w, diagLin d w⟫ := by
  rw [inner_diagLin_self, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

theorem upper_quad_diagLin {d : ι → ℝ} {M : ℝ} (hd : ∀ i, d i ≤ M) (w : EuclideanSpace ℝ ι) :
    ⟪w, diagLin d w⟫ ≤ M * ‖w‖ ^ 2 := by
  rw [inner_diagLin_self, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

/-- Exact quadratic Taylor expansion of `z ↦ ⟪v₀, z⟫ + (1/2) ⟪z - w₀, Diag(d)(z - w₀)⟫`. -/
theorem quad_diagLin_add_eq (d : ι → ℝ) (w₀ v₀ w h : EuclideanSpace ℝ ι) :
    (⟪v₀, w + h⟫ + (1 / 2 : ℝ) * ⟪(w + h) - w₀, diagLin d ((w + h) - w₀)⟫) -
      (⟪v₀, w⟫ + (1 / 2 : ℝ) * ⟪w - w₀, diagLin d (w - w₀)⟫) =
      ⟪v₀ + diagLin d (w - w₀), h⟫ + (1 / 2 : ℝ) * ⟪h, diagLin d h⟫ := by
  have hexp : (w + h) - w₀ = (w - w₀) + h := by abel
  rw [hexp, map_add, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    inner_add_right, inner_diagLin_comm d (w - w₀) h, real_inner_comm h (diagLin d (w - w₀))]
  ring

/-- Fréchet derivative of `z ↦ ⟪v₀, z⟫ + (1/2) ⟪z - w₀, Diag(d)(z - w₀)⟫` on
`EuclideanSpace ℝ ι`. -/
theorem hasFDerivAt_quad_diagLin (d : ι → ℝ) (w₀ v₀ w : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z ↦ ⟪v₀, z⟫ + (1 / 2 : ℝ) * ⟪z - w₀, diagLin d (z - w₀)⟫)
      (innerSL ℝ (v₀ + diagLin d (w - w₀))) w := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : EuclideanSpace ℝ ι ↦
      (⟪v₀, w + h⟫ + (1 / 2 : ℝ) * ⟪(w + h) - w₀, diagLin d ((w + h) - w₀)⟫) -
        (⟪v₀, w⟫ + (1 / 2 : ℝ) * ⟪w - w₀, diagLin d (w - w₀)⟫) -
        innerSL ℝ (v₀ + diagLin d (w - w₀)) h) =
      fun h ↦ (1 / 2 : ℝ) * ⟪h, diagLin d h⟫ := by
    ext h
    rw [quad_diagLin_add_eq, innerSL_apply_apply]
    ring
  rw [hrem]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hden : 0 < ‖diagLin d‖ + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι)
      (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε) hden)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hquad_le :
      |(1 / 2 : ℝ) * ⟪h, diagLin d h⟫| ≤ (1 / 2 : ℝ) * (‖diagLin d‖ + 1) * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hcs : |⟪h, diagLin d h⟫| ≤ ‖h‖ * ‖diagLin d h‖ := abs_real_inner_le_norm h (diagLin d h)
    have hop : ‖diagLin d h‖ ≤ (‖diagLin d‖ + 1) * ‖h‖ :=
      ((diagLin d).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
    nlinarith [norm_nonneg h]
  rw [Real.norm_eq_abs]
  have hle := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hden).1 hh).le (norm_nonneg h)
  nlinarith [norm_nonneg h]

end EuclideanFintypeOps

/-! ### Problem (1): Stochastic composite objective and stationary point set -/

section ProblemSetting

/-- Expected loss `f(W) = 𝔼_{ξ ∼ D}[f_ξ(W)] = ∫ ξ, fLoss ξ W ∂ν` over a data distribution `ν`
(`ramda.tex`:453, 1398). -/
noncomputable def expectedLoss {Ξ E : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (fLoss : Ξ → E → ℝ) (w : E) : ℝ :=
  ∫ ξ, fLoss ξ w ∂ν

theorem expectedLoss_def {Ξ E : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (fLoss : Ξ → E → ℝ) :
    expectedLoss ν fLoss = fun w ↦ ∫ ξ, fLoss ξ w ∂ν := by rfl

@[simp, grind =]
theorem expectedLoss_apply {Ξ E : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (fLoss : Ξ → E → ℝ) (w : E) :
    expectedLoss ν fLoss w = ∫ ξ, fLoss ξ w ∂ν := by rfl

/-- Extended-real composite objective `F(W) = f(W) + ψ(W)` (`ramda.tex`:453 `\label{eq:f}`),
backed by `TauCeti.erealCompositeObj f ψ`. -/
noncomputable def compositeObjective {E : Type*} (f : E → ℝ) (ψ : E → EReal) : E → EReal :=
  TauCeti.erealCompositeObj f ψ

theorem compositeObjective_def {E : Type*} (f : E → ℝ) (ψ : E → EReal) :
    compositeObjective f ψ = TauCeti.erealCompositeObj f ψ := by rfl

@[simp, grind =]
theorem compositeObjective_apply {E : Type*} (f : E → ℝ) (ψ : E → EReal) (w : E) :
    compositeObjective f ψ w = (f w : EReal) + ψ w := by rfl

/-- Real-valued projection `f w + (ψ w).toReal` of the composite objective `F(W) = f(W) + ψ(W)` on
`dom ψ`, backed by `TauCeti.compositeObj f ψ`. -/
noncomputable def realCompositeObjective {E : Type*} (f : E → ℝ) (ψ : E → EReal) : E → ℝ :=
  TauCeti.compositeObj f ψ

theorem realCompositeObjective_def {E : Type*} (f : E → ℝ) (ψ : E → EReal) :
    realCompositeObjective f ψ = TauCeti.compositeObj f ψ := by rfl

@[simp, grind =]
theorem realCompositeObjective_apply {E : Type*} (f : E → ℝ) (ψ : E → EReal) (w : E) :
    realCompositeObjective f ψ w = f w + (ψ w).toReal := by rfl

/-- Set of (limiting) stationary points `Z = {W | 0 ∈ ∂F(W)}` of the composite objective
`F = f + ψ` (`ramda.tex`:686–687). -/
def stationarySet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ψ : H → EReal) : Set H :=
  {w : H | (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) w}

theorem stationarySet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ψ : H → EReal) :
    stationarySet f ψ =
      {w : H | (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) w} :=
  by rfl

@[simp, grind =]
theorem mem_stationarySet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {ψ : H → EReal} {w : H} :
    w ∈ stationarySet f ψ ↔
      (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) w :=
  Iff.rfl

end ProblemSetting

/-! ### RAMDA dual-averaging and momentum updates (Eqs. 2–5, Algorithm 1 `\label{alg:framework}`) -/

section RamdaScalarAndAccum

/-- Per-step dual-averaging weight `s_{t+1} = η_t √(t + 1)` at 0-indexed step `t : ℕ`
corresponding to paper iteration `t_paper = t + 1 ≥ 1` (`ramda.tex`:487 `\label{eq:da}`). -/
noncomputable def ramdaWeight (η : ℕ → ℝ) (t : ℕ) : ℝ :=
  η t * Real.sqrt ((t : ℝ) + 1)

theorem ramdaWeight_def (η : ℕ → ℝ) :
    ramdaWeight η = fun t ↦ η t * Real.sqrt ((t : ℝ) + 1) := by rfl

@[simp, grind =]
theorem ramdaWeight_apply (η : ℕ → ℝ) (t : ℕ) :
    ramdaWeight η t = η t * Real.sqrt ((t : ℝ) + 1) := by rfl

theorem ramdaWeight_pos {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) (t : ℕ) : 0 < ramdaWeight η t := by
  rw [ramdaWeight_apply]
  exact mul_pos (hη t) (Real.sqrt_pos.2 (by positivity))

theorem ramdaWeight_nonneg {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (t : ℕ) : 0 ≤ ramdaWeight η t := by
  rw [ramdaWeight_apply]
  exact mul_nonneg (hη t) (Real.sqrt_nonneg _)

/-- Cumulative weight sum `α_k = ∑_{j=0}^{k-1} s_j = stepClock (ramdaWeight η) k` (`α_0 = 0`,
`α_{t+1} = α_t + s_t`; `ramda.tex`:495–496 `\label{eq:ramda}`). -/
noncomputable def ramdaAlpha (η : ℕ → ℝ) (k : ℕ) : ℝ :=
  ProbabilityTheory.stepClock (ramdaWeight η) k

theorem ramdaAlpha_def (η : ℕ → ℝ) :
    ramdaAlpha η = ProbabilityTheory.stepClock (ramdaWeight η) := by rfl

@[simp]
theorem ramdaAlpha_zero (η : ℕ → ℝ) : ramdaAlpha η 0 = 0 :=
  ProbabilityTheory.stepClock_zero (ramdaWeight η)

@[simp]
theorem ramdaAlpha_succ (η : ℕ → ℝ) (t : ℕ) :
    ramdaAlpha η (t + 1) = ramdaAlpha η t + ramdaWeight η t :=
  ProbabilityTheory.stepClock_succ (ramdaWeight η) t

theorem ramdaAlpha_succ_pos {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) (t : ℕ) :
    0 < ramdaAlpha η (t + 1) := by
  rw [ramdaAlpha_succ]
  exact add_pos_of_nonneg_of_pos
    (ProbabilityTheory.stepClock_nonneg (ramdaWeight_nonneg fun k ↦ (hη k).le) t)
    (ramdaWeight_pos hη t)

/-- Normalized dual-averaging step ratio `s_t / α_{t+1} = weightedAvgStepSize (ramdaWeight η) t`
appearing in Eqs. (1220)–(1222) (`\label{eq:schedule}`, `ramda.tex`:693–694, 1220–1222). -/
noncomputable def ramdaStepRatio (η : ℕ → ℝ) (t : ℕ) : ℝ :=
  ProbabilityTheory.weightedAvgStepSize (ramdaWeight η) t

theorem ramdaStepRatio_def (η : ℕ → ℝ) :
    ramdaStepRatio η = ProbabilityTheory.weightedAvgStepSize (ramdaWeight η) := by rfl

@[simp, grind =]
theorem ramdaStepRatio_apply (η : ℕ → ℝ) (t : ℕ) :
    ramdaStepRatio η t = ramdaWeight η t / ramdaAlpha η (t + 1) := by
  rw [ramdaStepRatio_def, ProbabilityTheory.weightedAvgStepSize_apply, ramdaAlpha_def]

/-- Cumulative weighted gradient sum `V_0 = 0`, `V_{t+1} = V_t + s_t • G_t`
(`ramda.tex`:482 `\label{eq:da}`). -/
noncomputable def ramdaGradAccum {ι : Type*} (η : ℕ → ℝ) (G : ℕ → EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => 0
  | t + 1 => ramdaGradAccum η G t + ramdaWeight η t • G t

@[simp]
theorem ramdaGradAccum_zero {ι : Type*} (η : ℕ → ℝ) (G : ℕ → EuclideanSpace ℝ ι) :
    ramdaGradAccum η G 0 = 0 := by rfl

@[simp]
theorem ramdaGradAccum_succ {ι : Type*} (η : ℕ → ℝ) (G : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    ramdaGradAccum η G (t + 1) = ramdaGradAccum η G t + ramdaWeight η t • G t := by rfl

/-- Cumulative weighted Hadamard-square gradient sum `U_0 = 0`,
`U_{t+1} = U_t + s_t • (G_t ∘ G_t)` (`ramda.tex`:483–484 `\label{eq:da}`). -/
noncomputable def ramdaSqAccum {ι : Type*} (η : ℕ → ℝ) (G : ℕ → EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => 0
  | t + 1 => ramdaSqAccum η G t + ramdaWeight η t • hadamardSq (G t)

@[simp]
theorem ramdaSqAccum_zero {ι : Type*} (η : ℕ → ℝ) (G : ℕ → EuclideanSpace ℝ ι) :
    ramdaSqAccum η G 0 = 0 := by rfl

@[simp]
theorem ramdaSqAccum_succ {ι : Type*} (η : ℕ → ℝ) (G : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    ramdaSqAccum η G (t + 1) = ramdaSqAccum η G t + ramdaWeight η t • hadamardSq (G t) := by rfl

theorem ramdaSqAccum_nonneg {ι : Type*} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (G : ℕ → EuclideanSpace ℝ ι) : ∀ k i, 0 ≤ ramdaSqAccum η G k i
  | 0, _ => by simp
  | t + 1, i => by
      rw [ramdaSqAccum_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (ramdaSqAccum_nonneg hη G t i)
        (mul_nonneg (ramdaWeight_nonneg hη t) (hadamardSq_nonneg (G t) i))

/-- Diagonal entries `d_i = (U_i)^(1/3) + ε` of the RAMDA cubic-root preconditioner
`P^t = Diag(∛(U^t) + ε)` (`ramda.tex`:494 `\label{eq:ramda}`). -/
noncomputable def ramdaPrecondDiag {ι : Type*} (u : EuclideanSpace ℝ ι) (εStab : ℝ) (i : ι) : ℝ :=
  Real.rpow (u i) (1 / 3 : ℝ) + εStab

theorem ramdaPrecondDiag_def {ι : Type*} (u : EuclideanSpace ℝ ι) (εStab : ℝ) :
    ramdaPrecondDiag u εStab = fun i ↦ Real.rpow (u i) (1 / 3 : ℝ) + εStab := by rfl

@[simp, grind =]
theorem ramdaPrecondDiag_apply {ι : Type*} (u : EuclideanSpace ℝ ι) (εStab : ℝ) (i : ι) :
    ramdaPrecondDiag u εStab i = Real.rpow (u i) (1 / 3 : ℝ) + εStab := by rfl

theorem le_ramdaPrecondDiag_of_nonneg {ι : Type*} {u : EuclideanSpace ℝ ι} (hu : ∀ i, 0 ≤ u i)
    (εStab : ℝ) (i : ι) : εStab ≤ ramdaPrecondDiag u εStab i := by
  rw [ramdaPrecondDiag_apply]
  have hr : 0 ≤ Real.rpow (u i) (1 / 3 : ℝ) := Real.rpow_nonneg (hu i) (1 / 3 : ℝ)
  linarith

/-- Momentum primal averaging update `W^{t} = (1 - c_t) W^{t-1} + c_t Ŵ^t`
(`ramda.tex`:514–516 `\label{eq:update}`). -/
noncomputable def ramdaMomentumStep {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (wPrev wHat : E) : E :=
  (1 - c) • wPrev + c • wHat

theorem ramdaMomentumStep_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (wPrev wHat : E) :
    ramdaMomentumStep c wPrev wHat = (1 - c) • wPrev + c • wHat := by rfl

@[simp, grind =]
theorem ramdaMomentumStep_apply {ι : Type*} (c : ℝ) (wPrev wHat : EuclideanSpace ℝ ι) (i : ι) :
    ramdaMomentumStep c wPrev wHat i = (1 - c) * wPrev i + c * wHat i := by
  simp [ramdaMomentumStep_def]

end RamdaScalarAndAccum

section RamdaFintypeSubproblem

variable {ι : Type*} [Fintype ι]

/-- Continuous linear diagonal preconditioner `P = Diag(∛U + ε)` (`ramda.tex`:494). -/
noncomputable def ramdaPrecond (u : EuclideanSpace ℝ ι) (εStab : ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  diagLin (ramdaPrecondDiag u εStab)

theorem ramdaPrecond_def (u : EuclideanSpace ℝ ι) (εStab : ℝ) :
    ramdaPrecond u εStab = diagLin (ramdaPrecondDiag u εStab) := by rfl

@[simp, grind =]
theorem ramdaPrecond_apply (u : EuclideanSpace ℝ ι) (εStab : ℝ) (w : EuclideanSpace ℝ ι)
    (i : ι) : ramdaPrecond u εStab w i = (Real.rpow (u i) (1 / 3 : ℝ) + εStab) * w i := by rfl

/-- Largest diagonal entry `max_i d_i` of a diagonal preconditioner on a nonempty index type `ι`
(`ramda.tex`:544–545, 606). -/
def ramdaMaxDiag [Nonempty ι] (d : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty d

theorem ramdaMaxDiag_def [Nonempty ι] (d : ι → ℝ) :
    ramdaMaxDiag d = Finset.univ.sup' Finset.univ_nonempty d := by rfl

theorem le_ramdaMaxDiag [Nonempty ι] (d : ι → ℝ) (i : ι) : d i ≤ ramdaMaxDiag d :=
  Finset.le_sup' d (Finset.mem_univ i)

theorem ramdaMaxDiag_pos [Nonempty ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) : 0 < ramdaMaxDiag d := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (hd i₀).trans_le (le_ramdaMaxDiag d i₀)

/-- Smooth quadratic part `⟪V, W⟫ + (1/2) ⟪W - W^0, Diag(p)(W - W^0)⟫` of the unscaled RAMDA
subproblem (4) (`\label{eq:prox}`, `ramda.tex`:503–507). -/
noncomputable def ramdaSmoothPart (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) : ℝ :=
  ⟪v, w⟫ + (1 / 2 : ℝ) * ⟪w - w₀, diagLin p (w - w₀)⟫

theorem ramdaSmoothPart_def (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    ramdaSmoothPart w₀ v p =
      fun w ↦ ⟪v, w⟫ + (1 / 2 : ℝ) * ⟪w - w₀, diagLin p (w - w₀)⟫ := by rfl

@[simp, grind =]
theorem ramdaSmoothPart_apply (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) (w : EuclideanSpace ℝ ι) :
    ramdaSmoothPart w₀ v p w = ⟪v, w⟫ + (1 / 2 : ℝ) * ⟪w - w₀, diagLin p (w - w₀)⟫ := by rfl

/-- Gradient `V + Diag(p)(W - W^0)` of `ramdaSmoothPart w₀ v p`. -/
noncomputable def ramdaSmoothGrad (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  v + diagLin p (w - w₀)

theorem ramdaSmoothGrad_def (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    ramdaSmoothGrad w₀ v p = fun w ↦ v + diagLin p (w - w₀) := by rfl

@[simp, grind =]
theorem ramdaSmoothGrad_apply (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) (w : EuclideanSpace ℝ ι) :
    ramdaSmoothGrad w₀ v p w = v + diagLin p (w - w₀) := by rfl

/-- Unscaled RAMDA subproblem objective (4) (`\label{eq:prox}`, `ramda.tex`:503–507):
`Q_t(W) = α_t ψ(W) + ⟪V^t, W⟫ + (1/2) ⟪W - W^0, P^t (W - W^0)⟫`. -/
noncomputable def ramdaSubproblemObj (ψ : EuclideanSpace ℝ ι → EReal) (α : ℝ)
    (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) (w : EuclideanSpace ℝ ι) : EReal :=
  (ramdaSmoothPart w₀ v p w : EReal) + (α : EReal) * ψ w

theorem ramdaSubproblemObj_def (ψ : EuclideanSpace ℝ ι → EReal) (α : ℝ)
    (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    ramdaSubproblemObj ψ α w₀ v p =
      fun w ↦ (ramdaSmoothPart w₀ v p w : EReal) + (α : EReal) * ψ w := by rfl

@[simp, grind =]
theorem ramdaSubproblemObj_apply (ψ : EuclideanSpace ℝ ι → EReal) (α : ℝ)
    (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) (w : EuclideanSpace ℝ ι) :
    ramdaSubproblemObj ψ α w₀ v p w =
      (ramdaSmoothPart w₀ v p w : EReal) + (α : EReal) * ψ w := by rfl

/-- Normalized RAMDA smooth part `⟪α⁻¹ • V, W⟫ + (1/2) ⟪W - W^0, Diag(α⁻¹ • p)(W - W^0)⟫` used in
Algorithm 1 line 5 (`ramda.tex`:547–549) and the proof of Theorem 1 (`Q̄_t = Q_t / α_t`,
`ramda.tex`:1144–1146). -/
noncomputable def ramdaScaledSmoothPart (α : ℝ) (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) : ℝ :=
  ramdaSmoothPart w₀ (α⁻¹ • v) (α⁻¹ • p) w

theorem ramdaScaledSmoothPart_def (α : ℝ) (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    ramdaScaledSmoothPart α w₀ v p = ramdaSmoothPart w₀ (α⁻¹ • v) (α⁻¹ • p) := by rfl

@[simp, grind =]
theorem ramdaScaledSmoothPart_apply (α : ℝ) (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) :
    ramdaScaledSmoothPart α w₀ v p w =
      ⟪α⁻¹ • v, w⟫ + (1 / 2 : ℝ) * ⟪w - w₀, diagLin (α⁻¹ • p) (w - w₀)⟫ := by rfl

/-- Gradient `α⁻¹ • V + Diag(α⁻¹ • p)(W - W^0)` of `ramdaScaledSmoothPart`. -/
noncomputable def ramdaScaledSmoothGrad (α : ℝ) (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ramdaSmoothGrad w₀ (α⁻¹ • v) (α⁻¹ • p) w

theorem ramdaScaledSmoothGrad_def (α : ℝ) (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    ramdaScaledSmoothGrad α w₀ v p = ramdaSmoothGrad w₀ (α⁻¹ • v) (α⁻¹ • p) := by rfl

@[simp, grind =]
theorem ramdaScaledSmoothGrad_apply (α : ℝ) (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) :
    ramdaScaledSmoothGrad α w₀ v p w = α⁻¹ • v + diagLin (α⁻¹ • p) (w - w₀) := by rfl

/-- Normalized RAMDA subproblem objective `Q̄_t(W) = Q_t(W) / α_t = f_t(W) + ψ(W)`
(`ramda.tex`:1144–1146). -/
noncomputable def ramdaScaledSubproblemObj (ψ : EuclideanSpace ℝ ι → EReal) (α : ℝ)
    (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) : EuclideanSpace ℝ ι → EReal :=
  TauCeti.erealCompositeObj (ramdaScaledSmoothPart α w₀ v p) ψ

theorem ramdaScaledSubproblemObj_def (ψ : EuclideanSpace ℝ ι → EReal) (α : ℝ)
    (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    ramdaScaledSubproblemObj ψ α w₀ v p =
      TauCeti.erealCompositeObj (ramdaScaledSmoothPart α w₀ v p) ψ := by rfl

@[simp, grind =]
theorem ramdaScaledSubproblemObj_apply (ψ : EuclideanSpace ℝ ι → EReal) (α : ℝ)
    (w₀ v : EuclideanSpace ℝ ι) (p : ι → ℝ) (w : EuclideanSpace ℝ ι) :
    ramdaScaledSubproblemObj ψ α w₀ v p w =
      (ramdaScaledSmoothPart α w₀ v p w : EReal) + ψ w := by rfl

end RamdaFintypeSubproblem

/-! ### Inexactness criterion (Eqs. 7–8) and PG solver (Algorithm 2 `\label{alg:solver}`) -/

section InexactnessGeneral

/-- Implementable subproblem inexactness criterion (`\label{eq:inexact}`, `ramda.tex`:591–594):
there exists a limiting subgradient `s ∈ ∂Q(wHat)` with `‖s‖ ≤ εTol` (attaining
`min_{s ∈ ∂Q(wHat)} ‖s‖ ≤ εTol`) and objective non-increase `Q(wHat) ≤ Q(wPrev)`. -/
def SatisfiesInexactSubproblem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : H → EReal) (wPrev wHat : H) (εTol : ℝ) : Prop :=
  (∃ s ∈ VariationalAnalysis.innerLimitingSubdiff Q wHat, ‖s‖ ≤ εTol) ∧ Q wHat ≤ Q wPrev

theorem satisfiesInexactSubproblem_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : H → EReal) (wPrev wHat : H) (εTol : ℝ) :
    SatisfiesInexactSubproblem Q wPrev wHat εTol =
      ((∃ s ∈ VariationalAnalysis.innerLimitingSubdiff Q wHat, ‖s‖ ≤ εTol) ∧
        Q wHat ≤ Q wPrev) := by rfl

@[simp, grind =]
theorem satisfiesInexactSubproblem_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : H → EReal} {wPrev wHat : H} {εTol : ℝ} :
    SatisfiesInexactSubproblem Q wPrev wHat εTol ↔
      (∃ s ∈ VariationalAnalysis.innerLimitingSubdiff Q wHat, ‖s‖ ≤ εTol) ∧
        Q wHat ≤ Q wPrev := Iff.rfl

/-- Total squared inexactness error series `ε̄ = ∑'_{t=0}^∞ ε_t^2` (`\label{eq:eps}`,
`ramda.tex`:618–620). -/
noncomputable def errorEnergy (εSeq : ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, εSeq t ^ 2

theorem errorEnergy_def (εSeq : ℕ → ℝ) : errorEnergy εSeq = ∑' t : ℕ, εSeq t ^ 2 := by rfl

theorem sum_sq_le_errorEnergy {εSeq : ℕ → ℝ} (hsum : Summable fun t ↦ εSeq t ^ 2) (T : ℕ) :
    ∑ t ∈ Finset.range T, εSeq t ^ 2 ≤ errorEnergy εSeq :=
  hsum.sum_le_tsum (Finset.range T) fun _ _ ↦ sq_nonneg _

/-- Step-size rule of Algorithm 2 line 1 (`ramda.tex`:629–630, 1172, 1190): keeps `θ` (`= 1/L`)
when `isConvex` is `true` and halves `θ` (`θ / 2 = 1/(2L)`) when `isConvex` is `false`. -/
noncomputable def pgEffectiveStep (isConvex : Bool) (θ : ℝ≥0) : ℝ≥0 :=
  if isConvex then θ else θ / 2

theorem pgEffectiveStep_def (isConvex : Bool) (θ : ℝ≥0) :
    pgEffectiveStep isConvex θ = if isConvex then θ else θ / 2 := by rfl

@[simp]
theorem pgEffectiveStep_true (θ : ℝ≥0) : pgEffectiveStep true θ = θ := by rfl

@[simp]
theorem pgEffectiveStep_false (θ : ℝ≥0) : pgEffectiveStep false θ = θ / 2 := by rfl

end InexactnessGeneral

section PgSolverFintype

variable {ι : Type*} [Fintype ι]

/-- Unified quadratic smooth part `f_t(Z) = ⟪V, Z⟫ + (1/2) ⟪Z - W^0, Diag(p)(Z - W^0)⟫` of the
PG subproblem solver (Algorithm 2 `\label{alg:solver}`, `ramda.tex`:627–640, 1143–1148),
recovering `ramdaScaledSmoothPart` (`V ← α_t⁻¹ V^t`, `p ← α_t⁻¹ p^t`, `W^0 ← W^0`) and
`proxGenSmoothPart` (`V ← m_t`, `p ← η_t⁻¹ p^t`, `W^0 ← W^{t-1}`). -/
noncomputable def pgSmoothPart (wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    EuclideanSpace ℝ ι → ℝ :=
  ramdaSmoothPart wAnchor v p

theorem pgSmoothPart_def (wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    pgSmoothPart wAnchor v p = ramdaSmoothPart wAnchor v p := by rfl

@[simp, grind =]
theorem pgSmoothPart_apply (wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ)
    (z : EuclideanSpace ℝ ι) :
    pgSmoothPart wAnchor v p z = ⟪v, z⟫ + (1 / 2 : ℝ) * ⟪z - wAnchor, diagLin p (z - wAnchor)⟫ :=
  by rfl

/-- Gradient `∇ f_t(Z) = V + Diag(p)(Z - W^0)` used in Algorithm 2 (`ramda.tex`:633). -/
noncomputable def pgSmoothGrad (wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  ramdaSmoothGrad wAnchor v p

theorem pgSmoothGrad_def (wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    pgSmoothGrad wAnchor v p = ramdaSmoothGrad wAnchor v p := by rfl

@[simp, grind =]
theorem pgSmoothGrad_apply (wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ)
    (z : EuclideanSpace ℝ ι) :
    pgSmoothGrad wAnchor v p z = v + diagLin p (z - wAnchor) := by rfl

/-- Underlying proximal-gradient iterate sequence `Z^j` generated by Algorithm 2 (`ramda.tex`:633,
1151–1154): `Z^0 = z₀` and `Z^{j+1} = prox_{θ_eff ψ}(Z^j - θ_eff (V + Diag(p)(Z^j - W^0)))`,
built directly on `TauCeti.proxGradIter`. -/
noncomputable def pgSolverIter (ψ : EuclideanSpace ℝ ι → EReal) (wAnchor v : EuclideanSpace ℝ ι)
    (p : ι → ℝ) (θEff : ℝ≥0) (z₀ : EuclideanSpace ℝ ι) (j : ℕ) : EuclideanSpace ℝ ι :=
  TauCeti.proxGradIter (pgSmoothGrad wAnchor v p) ψ θEff z₀ j

theorem pgSolverIter_def (ψ : EuclideanSpace ℝ ι → EReal) (wAnchor v : EuclideanSpace ℝ ι)
    (p : ι → ℝ) (θEff : ℝ≥0) (z₀ : EuclideanSpace ℝ ι) :
    pgSolverIter ψ wAnchor v p θEff z₀ =
      TauCeti.proxGradIter (pgSmoothGrad wAnchor v p) ψ θEff z₀ := by rfl

@[simp]
theorem pgSolverIter_zero (ψ : EuclideanSpace ℝ ι → EReal) (wAnchor v : EuclideanSpace ℝ ι)
    (p : ι → ℝ) (θEff : ℝ≥0) (z₀ : EuclideanSpace ℝ ι) :
    pgSolverIter ψ wAnchor v p θEff z₀ 0 = z₀ := by rfl

@[simp]
theorem pgSolverIter_succ (ψ : EuclideanSpace ℝ ι → EReal) (wAnchor v : EuclideanSpace ℝ ι)
    (p : ι → ℝ) (θEff : ℝ≥0) (z₀ : EuclideanSpace ℝ ι) (j : ℕ) :
    pgSolverIter ψ wAnchor v p θEff z₀ (j + 1) =
      TauCeti.proxGradStep (pgSmoothGrad wAnchor v p) ψ θEff
        (pgSolverIter ψ wAnchor v p θEff z₀ j) :=
  TauCeti.proxGradIter_succ _ _ _ _ _

/-- Output of Algorithm 2 (`PG(Z^0, W^0, V, P, θ, T_2, ε̂)`, `ramda.tex`:625–640) with early
stopping on `Q`: returns the first iterate `Z^j` (`1 ≤ j ≤ T₂`) satisfying
`SatisfiesInexactSubproblem Q Z^0 Z^j εHat` if one exists, and `Z^{T₂}` otherwise. -/
noncomputable def pgSolverRun (Q ψ : EuclideanSpace ℝ ι → EReal) (isConvex : Bool)
    (z₀ wAnchor v : EuclideanSpace ℝ ι) (p : ι → ℝ) (θ : ℝ≥0) (T₂ : ℕ) (εHat : ℝ) :
    EuclideanSpace ℝ ι := by
  classical
  let θEff := pgEffectiveStep isConvex θ
  let Z := pgSolverIter ψ wAnchor v p θEff z₀
  exact if h : ∃ j : ℕ, 1 ≤ j ∧ j ≤ T₂ ∧ SatisfiesInexactSubproblem Q z₀ (Z j) εHat then
    Z (Nat.find h)
  else
    Z T₂

/-- Whenever some PG iterate `1 ≤ j ≤ T₂` satisfies `SatisfiesInexactSubproblem Q z₀ (Z j) εHat`,
`pgSolverRun` returns an iterate satisfying `SatisfiesInexactSubproblem Q z₀ · εHat`. -/
theorem pgSolverRun_satisfies_of_exists {Q ψ : EuclideanSpace ℝ ι → EReal} {isConvex : Bool}
    {z₀ wAnchor v : EuclideanSpace ℝ ι} {p : ι → ℝ} {θ : ℝ≥0} {T₂ : ℕ} {εHat : ℝ}
    (hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ T₂ ∧
      SatisfiesInexactSubproblem Q z₀
        (pgSolverIter ψ wAnchor v p (pgEffectiveStep isConvex θ) z₀ j) εHat) :
    SatisfiesInexactSubproblem Q z₀
      (pgSolverRun Q ψ isConvex z₀ wAnchor v p θ T₂ εHat) εHat := by
  classical
  dsimp only [pgSolverRun]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (Nat.find_spec hex).2.2

/-- `pgSolverRun` returns `pgSolverIter ... j` for some `1 ≤ j ≤ T₂` whenever `1 ≤ T₂`. -/
theorem pgSolverRun_exists_iter_ge_one {Q ψ : EuclideanSpace ℝ ι → EReal} {isConvex : Bool}
    {z₀ wAnchor v : EuclideanSpace ℝ ι} {p : ι → ℝ} {θ : ℝ≥0} {T₂ : ℕ} {εHat : ℝ}
    (hT₂ : 1 ≤ T₂) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ T₂ ∧
      pgSolverRun Q ψ isConvex z₀ wAnchor v p θ T₂ εHat =
        pgSolverIter ψ wAnchor v p (pgEffectiveStep isConvex θ) z₀ j := by
  classical
  dsimp only [pgSolverRun]
  split_ifs with hex
  · exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, rfl⟩
  · exact ⟨T₂, hT₂, le_rfl, rfl⟩

end PgSolverFintype

/-! ### Stochastic RAMDA trajectory specification (Algorithm 1 `\label{alg:framework}`) -/

section RamdaTrajectory

/-- Event `{s | WHat t s → wBar}` on which the RAMDA subproblem iterates converge to a target point
`wBar` (`ramda.tex`:688–689). -/
def ramdaConvergentEvent {Ω E : Type*} [TopologicalSpace E] (WHat : ℕ → Ω → E) (wBar : E) :
    Set Ω :=
  {s : Ω | Tendsto (fun t ↦ WHat t s) atTop (𝓝 wBar)}

theorem ramdaConvergentEvent_def {Ω E : Type*} [TopologicalSpace E] (WHat : ℕ → Ω → E)
    (wBar : E) :
    ramdaConvergentEvent WHat wBar = {s : Ω | Tendsto (fun t ↦ WHat t s) atTop (𝓝 wBar)} :=
  by rfl

@[simp, grind =]
theorem mem_ramdaConvergentEvent_iff {Ω E : Type*} [TopologicalSpace E] {WHat : ℕ → Ω → E}
    {wBar : E} {s : Ω} :
    s ∈ ramdaConvergentEvent WHat wBar ↔ Tendsto (fun t ↦ WHat t s) atTop (𝓝 wBar) := Iff.rfl

/-- Stochastic RAMDA trajectory generated by Algorithm 1 (`\label{alg:framework}`,
`ramda.tex`:528–554) with inexact subproblem solutions satisfying Eq. (7):
starting from a deterministic initial iterate `w₀`, at each step `t : ℕ` (`t_paper = t + 1 ≥ 1`):
* `W` is adapted to the filtration `ℱ` (`W t` is `ℱ t`-measurable),
* the stochastic gradient `G t` is `ℱ (t + 1)`-measurable and unbiased conditional on `ℱ t`
  (`𝔼[G t | ℱ t] = ∇ f(W t)` a.s., modeling an i.i.d. draw `ξ_t ∼ D` independent of `ℱ t` with
  `G^t = ∇ f_{ξ_t}(W^{t-1})`),
* `WHat t` satisfies the inexactness condition (7) for `Q_{t+1}` from `W t` with tolerance `εSeq t`
  almost surely, and
* `W (t + 1) = (1 - c t) W t + c t WHat t` with `c t ∈ [0, 1]`. -/
structure IsRamdaTrajectory {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ψ : EuclideanSpace ℝ ι → EReal) (w₀ : EuclideanSpace ℝ ι) (εStab : ℝ)
    (η c εSeq : ℕ → ℝ) (G W WHat : ℕ → Ω → EuclideanSpace ℝ ι) : Prop where
  /-- Initial point `W^0 = w₀` (`ramda.tex`:508). -/
  init_eq : ∀ s, W 0 s = w₀
  /-- Iterates `W t` are strongly adapted to `ℱ`. -/
  adapted_W : StronglyAdapted ℱ W
  /-- Stochastic gradients `G t` are `ℱ (t + 1)`-strongly measurable. -/
  measurable_G : ∀ t, StronglyMeasurable[ℱ (t + 1)] (G t)
  /-- Integrability of `G t`. -/
  integrable_G : ∀ t, Integrable (G t) μ
  /-- Conditional unbiasedness `𝔼[G^t | ℱ_{t-1}] = ∇ f(W^{t-1})` a.s. (`ramda.tex`:471–475). -/
  condExp_G : ∀ t, μ[G t | ℱ t] =ᵐ[μ] fun s ↦ gradF (W t s)
  /-- Positive learning rates `η_t > 0` (`ramda.tex`:470). -/
  eta_pos : ∀ t, 0 < η t
  /-- Numerical stability constant `ε > 0` in `P^t = Diag(∛U^t + ε)` (`ramda.tex`:498). -/
  epsStab_pos : 0 < εStab
  /-- Momentum averaging weights `c_t ∈ [0, 1]` (`ramda.tex`:512). -/
  c_mem : ∀ t, c t ∈ Set.Icc (0 : ℝ) 1
  /-- Nonnegative subproblem tolerances `ε_t ≥ 0` (`ramda.tex`:591). -/
  eps_nonneg : ∀ t, 0 ≤ εSeq t
  /-- Approximate subproblem optimality and descent Eq. (7) at step `t`. -/
  inexact : ∀ t, ∀ᵐ s ∂μ,
    SatisfiesInexactSubproblem
      (ramdaSubproblemObj ψ (ramdaAlpha η (t + 1)) w₀
        (ramdaGradAccum η (fun k ↦ G k s) (t + 1))
        (ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ G k s) (t + 1)) εStab))
      (W t s) (WHat t s) (εSeq t)
  /-- Momentum averaging update Eq. (5) (`\label{eq:update}`, `ramda.tex`:515). -/
  update_W : ∀ t s, W (t + 1) s = ramdaMomentumStep (c t) (W t s) (WHat t s)

end RamdaTrajectory

/-! ### ProxGen framework (Eq. 6, Algorithm 3 `\label{alg:proxgen}`, Conditions C-1..C-5) -/

section ProxGenMomentumSec

/-- Exponential moving-average momentum recursion `m_0 = 0`,
`m_{t+1} = ρ_t m_t + (1 - ρ_t) G_t` in Algorithm 3 (`\label{alg:proxgen}`,
`ramda.tex`:1514, 1522). -/
noncomputable def proxGenMomentum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ρ : ℕ → ℝ) (G : ℕ → E) : ℕ → E
  | 0 => 0
  | t + 1 => ρ t • proxGenMomentum ρ G t + (1 - ρ t) • G t

@[simp]
theorem proxGenMomentum_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ρ : ℕ → ℝ) (G : ℕ → E) :
    proxGenMomentum ρ G 0 = 0 := by rfl

@[simp]
theorem proxGenMomentum_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ρ : ℕ → ℝ) (G : ℕ → E) (t : ℕ) :
    proxGenMomentum ρ G (t + 1) = ρ t • proxGenMomentum ρ G t + (1 - ρ t) • G t := by rfl

end ProxGenMomentumSec

section ProxGenFintype

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Smooth quadratic part `⟪m_t, W⟫ + (1 / (2 η_t)) ⟪W - W^{t-1}, P^t (W - W^{t-1})⟫` of the
ProxGen subproblem Eq. (6) (`\label{eq:proxgen}`, `ramda.tex`:564–568). -/
noncomputable def proxGenSmoothPart (wPrev m : EuclideanSpace ℝ ι) (η : ℝ) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) : ℝ :=
  ⟪m, w⟫ + (1 / (2 * η)) * ⟪w - wPrev, diagLin p (w - wPrev)⟫

theorem proxGenSmoothPart_def (wPrev m : EuclideanSpace ℝ ι) (η : ℝ) (p : ι → ℝ) :
    proxGenSmoothPart wPrev m η p =
      fun w ↦ ⟪m, w⟫ + (1 / (2 * η)) * ⟪w - wPrev, diagLin p (w - wPrev)⟫ := by rfl

@[simp, grind =]
theorem proxGenSmoothPart_apply (wPrev m : EuclideanSpace ℝ ι) (η : ℝ) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) :
    proxGenSmoothPart wPrev m η p w =
      ⟪m, w⟫ + (1 / (2 * η)) * ⟪w - wPrev, diagLin p (w - wPrev)⟫ := by rfl

theorem proxGenSmoothPart_eq_pgSmoothPart (wPrev m : EuclideanSpace ℝ ι) (η : ℝ) (p : ι → ℝ) :
    proxGenSmoothPart wPrev m η p = pgSmoothPart wPrev m (η⁻¹ • p) := by
  ext w
  simp only [proxGenSmoothPart_apply, pgSmoothPart_apply, diagLin_smul,
    FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
  ring

/-- Gradient `m_t + η_t⁻¹ P^t (W - W^{t-1})` of `proxGenSmoothPart`. -/
noncomputable def proxGenSmoothGrad (wPrev m : EuclideanSpace ℝ ι) (η : ℝ) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  m + diagLin (η⁻¹ • p) (w - wPrev)

theorem proxGenSmoothGrad_def (wPrev m : EuclideanSpace ℝ ι) (η : ℝ) (p : ι → ℝ) :
    proxGenSmoothGrad wPrev m η p = fun w ↦ m + diagLin (η⁻¹ • p) (w - wPrev) := by rfl

@[simp, grind =]
theorem proxGenSmoothGrad_apply (wPrev m : EuclideanSpace ℝ ι) (η : ℝ) (p : ι → ℝ)
    (w : EuclideanSpace ℝ ι) :
    proxGenSmoothGrad wPrev m η p w = m + diagLin (η⁻¹ • p) (w - wPrev) := by rfl

/-- ProxGen subproblem objective
`Q̂_t(W) = ⟪m_t, W⟫ + (1 / (2 η_t)) ⟪W - W^{t-1}, P^t (W - W^{t-1})⟫ + ψ(W)`
(`ramda.tex`:564–568 `\label{eq:proxgen}`). -/
noncomputable def proxGenSubproblemObj (ψ : EuclideanSpace ℝ ι → EReal)
    (wPrev m : EuclideanSpace ℝ ι) (η : ℝ) (p : ι → ℝ) : EuclideanSpace ℝ ι → EReal :=
  TauCeti.erealCompositeObj (proxGenSmoothPart wPrev m η p) ψ

theorem proxGenSubproblemObj_def (ψ : EuclideanSpace ℝ ι → EReal) (wPrev m : EuclideanSpace ℝ ι)
    (η : ℝ) (p : ι → ℝ) :
    proxGenSubproblemObj ψ wPrev m η p =
      TauCeti.erealCompositeObj (proxGenSmoothPart wPrev m η p) ψ := by rfl

@[simp, grind =]
theorem proxGenSubproblemObj_apply (ψ : EuclideanSpace ℝ ι → EReal) (wPrev m : EuclideanSpace ℝ ι)
    (η : ℝ) (p : ι → ℝ) (w : EuclideanSpace ℝ ι) :
    proxGenSubproblemObj ψ wPrev m η p w =
      (proxGenSmoothPart wPrev m η p w : EReal) + ψ w := by rfl

/-- Condition `(C-1)` (`\label{con:smooth}`, `ramda.tex`:1540–1543): `f` is `L`-Lipschitz-smooth
and composite objective `F = f + ψ` is lower-bounded by `FStar` (with `ψ(w₀)` finite so
`Δ = F(W^0) - FStar` is finite, `ramda.tex`:1670). -/
structure ProxGenSmoothLowerBounded (L FStar : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ψ : EuclideanSpace ℝ ι → EReal)
    (w₀ : EuclideanSpace ℝ ι) : Prop where
  /-- Positive smoothness parameter `L > 0` (`ramda.tex`:1542, 1563 where `δ / (3 L)` appears). -/
  L_pos : 0 < L
  /-- `f` has `L`-Lipschitz Fréchet gradient `gradF`. -/
  smooth_f : TauCeti.HasLipschitzGrad L f gradF
  /-- Properness of `ψ`. -/
  proper_psi : TauCeti.IsProper ψ
  /-- Initial point `w₀` lies in `dom ψ`. -/
  dom_init : ψ w₀ ≠ ⊤
  /-- Lower bound `FStar ≤ F(W)` across `dom ψ` (`ramda.tex`:1541, 1670). -/
  lower_bound : ∀ w, ψ w ≠ ⊤ → FStar ≤ realCompositeObjective f ψ w

/-- Condition `(C-2)` (`\label{con:var}`, `ramda.tex`:1544–1554): unbiasedness and batch-scaled
variance bound `𝔼[‖G^t - ∇ f(W^{t-1})‖^2] ≤ σ^2 / b_t` with `b_t > 0` and `σ ≥ 0`. -/
structure ProxGenUnbiasedBoundedVar (μ : Measure Ω) (σ : ℝ) (b : ℕ → ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (G W : ℕ → Ω → EuclideanSpace ℝ ι) : Prop where
  /-- Nonnegative noise scale `σ ≥ 0`. -/
  sigma_nonneg : 0 ≤ σ
  /-- Positive mini-batch sizes `b_t > 0`. -/
  batch_pos : ∀ t, 0 < b t
  /-- Integrability of stochastic gradients `G^t`. -/
  integrable_G : ∀ t, Integrable (G t) μ
  /-- Integrability of true gradients `∇ f(W^{t-1})`. -/
  integrable_grad : ∀ t, Integrable (fun s ↦ gradF (W t s)) μ
  /-- Unbiasedness `𝔼[G^t] = 𝔼[∇ f(W^{t-1})]` (`ramda.tex`:1548). -/
  unbiased : ∀ t, ∫ s, G t s ∂μ = ∫ s, gradF (W t s) ∂μ
  /-- Square-integrability of gradient noise `G^t - ∇ f(W^{t-1})`. -/
  memLp_noise : ∀ t, MemLp (fun s ↦ G t s - gradF (W t s)) 2 μ
  /-- Variance bound `𝔼[‖G^t - ∇ f(W^{t-1})‖^2] ≤ σ^2 / b_t` (`ramda.tex`:1549–1550). -/
  var_le : ∀ t, ∫ s, ‖G t s - gradF (W t s)‖ ^ 2 ∂μ ≤ σ ^ 2 / b t

/-- Condition `(C-3)` (`\label{con:mild}`, `ramda.tex`:1555–1558): `ρ_0, μRate ∈ [0, 1)`,
`D, GMax > 0`, `‖W^{t+1} - W^t‖ ≤ D`, `‖G^t‖ ≤ GMax`, and `ρ_t = ρ_0 * μRate^t`. -/
structure ProxGenBoundedIteratesAndGrads (μ : Measure Ω) (ρ₀ μRate D GMax : ℝ) (ρ : ℕ → ℝ)
    (G W : ℕ → Ω → EuclideanSpace ℝ ι) : Prop where
  /-- `ρ_0 ∈ [0, 1)`. -/
  rho0_nonneg : 0 ≤ ρ₀
  /-- `ρ_0 < 1`. -/
  rho0_lt_one : ρ₀ < 1
  /-- `μ ∈ [0, 1)`. -/
  mu_nonneg : 0 ≤ μRate
  /-- `μ < 1`. -/
  mu_lt_one : μRate < 1
  /-- `D > 0`. -/
  D_pos : 0 < D
  /-- `G > 0`. -/
  G_pos : 0 < GMax
  /-- Geometric decay schedule `ρ_t = ρ_0 * μ^t` (`ramda.tex`:1556–1557). -/
  rho_eq : ∀ t, ρ t = ρ₀ * μRate ^ t
  /-- Step-size displacement bound `‖W^{t+1} - W^t‖ ≤ D` a.s. -/
  step_le : ∀ t, ∀ᵐ s ∂μ, ‖W (t + 1) s - W t s‖ ≤ D
  /-- Stochastic gradient norm bound `‖G^t‖ ≤ GMax` a.s. -/
  grad_le : ∀ t, ∀ᵐ s ∂μ, ‖G t s‖ ≤ GMax

/-- Condition `(C-4)` (`\label{con:mineig}`, `ramda.tex`:1559–1561): there is `γ > 0` such that
`‖η_t⁻¹ P^t‖₂ ≤ 1 / γ` for all `t`. -/
structure ProxGenUpperPrecond (μ : Measure Ω) (γ : ℝ) (η : ℕ → ℝ) (P : ℕ → Ω → ι → ℝ) : Prop where
  /-- `γ > 0`. -/
  gamma_pos : 0 < γ
  /-- Spectral norm upper bound `|η_t⁻¹ P^t_i| ≤ 1 / γ` a.s. -/
  precond_upper : ∀ t, ∀ᵐ s ∂μ, ∀ i, |(η t)⁻¹ * P t s i| ≤ 1 / γ

/-- Condition `(C-5)` (`\label{con:maxeig}`, `ramda.tex`:1562–1567):
there is `δ > 0` such that `P^t ≥ δ` and `0 < η_t ≤ δ / (3 L)` for all `t`. -/
structure ProxGenLowerPrecondStep (μ : Measure Ω) (δ L : ℝ) (η : ℕ → ℝ)
    (P : ℕ → Ω → ι → ℝ) : Prop where
  /-- `δ > 0`. -/
  delta_pos : 0 < δ
  /-- Positive learning rates `η_t > 0`. -/
  eta_pos : ∀ t, 0 < η t
  /-- Step-size upper bound `η_t ≤ δ / (3 L)` (`ramda.tex`:1563). -/
  eta_le : ∀ t, η t ≤ δ / (3 * L)
  /-- Preconditioner diagonal lower bound `P^t_i ≥ δ` a.s. (`ramda.tex`:1563). -/
  precond_lower : ∀ t, ∀ᵐ s ∂μ, ∀ i, δ ≤ P t s i

/-- Inexact ProxGen trajectory generated by Algorithm 3 (`\label{alg:proxgen}`,
`ramda.tex`:1507–1534) solving Eq. (6) approximately under Eq. (7). -/
structure IsProxGenTrajectory (μ : Measure Ω) (ψ : EuclideanSpace ℝ ι → EReal)
    (w₀ : EuclideanSpace ℝ ι) (η ρ εSeq : ℕ → ℝ) (P : ℕ → Ω → ι → ℝ)
    (G W : ℕ → Ω → EuclideanSpace ℝ ι) : Prop where
  /-- Initial point `W^0 = w₀`. -/
  init_eq : ∀ s, W 0 s = w₀
  /-- Strong measurability of iterates `W t`. -/
  measurable_W : ∀ t, AEStronglyMeasurable (W t) μ
  /-- Nonnegative subproblem tolerances `ε_t ≥ 0`. -/
  eps_nonneg : ∀ t, 0 ≤ εSeq t
  /-- Approximate subproblem optimality and descent Eq. (7) for `Q̂_t` (`ramda.tex`:1528–1531). -/
  inexact : ∀ t, ∀ᵐ s ∂μ,
    SatisfiesInexactSubproblem
      (proxGenSubproblemObj ψ (W t s) (proxGenMomentum ρ (fun k ↦ G k s) (t + 1))
        (η t) (P t s))
      (W t s) (W (t + 1) s) (εSeq t)

end ProxGenFintype

/-! ### Definitions 1–2 and Appendix E nuclear norm -/

section VariationalAndNuclear

/-- Bridge for Definition 1 (Partial Smoothness, `ramda.tex`:715–730):
`VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M wBar` captures (1) local `C^2` embedded
submanifold structure of `M` around `wBar` and `C^2` restriction of `ψ` to `M`, (2) regularity and
nonempty subdifferential on `M` near `wBar`, (3) normal sharpness
`(affineSpan ℝ (∂ψ(wBar))).direction = N_M(wBar)`, and (4) continuity (inner + outer
semicontinuity) of `∂ψ` at `wBar` relative to `M`. -/
theorem isPartlySmoothAt_iff_paper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {ψ : H → EReal} {M : Set H} {wBar : H} :
    VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M wBar ↔
      wBar ∈ M ∧
      (∃ U : Set H, IsOpen U ∧ wBar ∈ U ∧ ∃ d : ℕ,
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) 2 d (M ∩ U) ∧
        ∃ g : H → ℝ, ContDiffOn ℝ 2 g U ∧ ∀ x ∈ M ∩ U, ψ x = (g x : EReal)) ∧
      (∀ᶠ x in 𝓝[M] wBar, ψ x ≠ ⊥ ∧ ψ x ≠ ⊤ ∧
        (VariationalAnalysis.innerLimitingSubdiff ψ x).Nonempty ∧
        VariationalAnalysis.innerLimitingSubdiff ψ x =
          VariationalAnalysis.innerFrechetSubdiff ψ x) ∧
      ((affineSpan ℝ (VariationalAnalysis.innerLimitingSubdiff ψ wBar)).direction : Set H) =
        VariationalAnalysis.innerLimitingNormalCone M wBar ∧
      Dynamics.IsLowerSemicontinuousSetValuedWithinAt
        (VariationalAnalysis.innerLimitingSubdiff ψ) M wBar ∧
      Dynamics.IsOuterSemicontinuousWithinAt
        (VariationalAnalysis.innerLimitingSubdiff ψ) M wBar :=
  VariationalAnalysis.isEmbeddedPartlySmoothAt_iff_innerLimitingNormalCone

/-- Bridge for Definition 2 (Prox-regularity at `wBar` for `vStar`, `ramda.tex`:736–743):
matches `VariationalAnalysis.IsProxRegularAtFor`. -/
theorem isProxRegularAtFor_iff_paper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → EReal} {wBar vStar : H} :
    VariationalAnalysis.IsProxRegularAtFor ψ wBar vStar ↔
      VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ wBar ∧
      vStar ∈ VariationalAnalysis.innerLimitingSubdiff ψ wBar ∧
      ∃ ε > 0, ∃ ρ ≥ 0, ∀ w₂ ∈ Metric.closedBall wBar ε, ∀ w₁ ∈ Metric.closedBall wBar ε,
        ψ w₂ ≤ (((ψ wBar).toReal + ε : ℝ) : EReal) →
        ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff ψ w₂ ∩ Metric.closedBall vStar ε,
          (((ψ w₂).toReal + ⟪v, w₁ - w₂⟫ - (ρ / 2) * ‖w₁ - w₂‖ ^ 2 : ℝ) : EReal) ≤ ψ w₁ :=
  VariationalAnalysis.isProxRegularAtFor_iff

/-- Bridge for Definition 2 (Prox-regularity at `wBar`, `ramda.tex`:743–744): `ψ` is prox-regular
at `wBar` iff it is locally lower semicontinuous and finite at `wBar` and prox-regular for every
`v ∈ ∂ψ(wBar)`. -/
theorem isProxRegularAt_iff_paper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → EReal} {wBar : H} :
    VariationalAnalysis.IsProxRegularAt ψ wBar ↔
      VariationalAnalysis.IsLocallyLowerSemicontinuousAt ψ wBar ∧
      ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff ψ wBar,
        VariationalAnalysis.IsProxRegularAtFor ψ wBar v :=
  VariationalAnalysis.isProxRegularAt_iff

/-- Constant-rank set `M(X*) = {Y ∈ ℝ^{m × n} | rank(Y) = rank(X*)}` representing the active
manifold of the nuclear norm at `X*` (`ramda.tex`:1991–1993 `\label{app:nuc}`). -/
def fixedRankManifold {m n : Type*} [Fintype n] (XStar : Matrix m n ℝ) :
    Set (Matrix m n ℝ) :=
  {Y : Matrix m n ℝ | Y.rank = XStar.rank}

theorem fixedRankManifold_def {m n : Type*} [Fintype n] (XStar : Matrix m n ℝ) :
    fixedRankManifold XStar = {Y : Matrix m n ℝ | Y.rank = XStar.rank} := by rfl

@[simp, grind =]
theorem mem_fixedRankManifold_iff {m n : Type*} [Fintype n]
    {XStar Y : Matrix m n ℝ} :
    Y ∈ fixedRankManifold XStar ↔ Y.rank = XStar.rank := Iff.rfl

theorem self_mem_fixedRankManifold {m n : Type*} [Fintype n]
    (XStar : Matrix m n ℝ) : XStar ∈ fixedRankManifold XStar := by rfl

end VariationalAndNuclear

end Papers.arxiv_2403_14398
