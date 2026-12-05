module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenyi Li, Ziyu Wang, Wanyi He, Yuxuan Wu, Shengyang Xu, and Zaiwen Wen, "Formalization of
Complexity Analysis of the First-order Algorithms for Convex Optimization", arXiv:2403.11437,
https://arxiv.org/abs/2403.11437v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2403_11437/README.md. -/

public import Papers.arxiv_2403_11437.ConvexSmooth
public import Papers.arxiv_2403_11437.SubgradientProximal

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.PSeries

/-!
# Gradient Descent and Subgradient Descent on Hilbert Spaces

This module formalizes unconstrained smooth gradient descent and nonsmooth subgradient descent on
arbitrary real Hilbert spaces, adapting Sections 2.2, 8.1, and 8.2 of Li, Wang, He, Wu, Xu, and
Wen (`arXiv:2403.11437v1`):

1. **Gradient descent classes and canonical trajectory rollouts**: variable-stepsize
   `GradientDescent` and constant-stepsize `GDFixedStepsize` (together with the typeclass coercion
   instance `instGradientDescentOfFixedStepsize`), canonical iterate recurrence `gdIter`, and
   canonical constructors `gradientDescentOfSmooth` and `gdFixedStepsizeOfSmooth` witnessing
   inhabitation on every `l`-smooth potential with `0 < (l : ℝ)` and positive step sizes.
2. **Convergence rates of fixed-stepsize gradient descent**: monotonic objective decrease
   `gdFixedStepsize_apply_succ_le`, sublinear `O(1 / k)` objective convergence
   `gradient_method_fix_stepsize` for convex `l`-smooth potentials against every reference point
   `xm : E`, Fermat global stationarity `hasGradientAt_eq_zero_of_isMinOn`, linear iterate
   contraction `gradient_method_strong_convex_fix_stepsize` for `m`-strongly convex `l`-smooth
   potentials, and a non-degenerate anisotropic quadratic witness `quad2_gdFixedStepsize_bounds` on
   `EuclideanSpace ℝ (Fin 2)`.
3. **Subgradient descent, finite-minimum `sInf` guards, and complexity bounds**: the
   `SubgradientMethod` class, canonical rollout constructor `subgradientMethodOfConvexLipschitz`
   via `subderivAt_nonempty`, finite-minimum guards `subgradient_values_nonempty_and_bddBelow` and
   `sInf_subgradient_values_eq_min'`, non-asymptotic bounds `subgradient_method_converge` and
   `subgradient_method_converge_div`, and best-iterate objective convergence
   `subgradient_method_diminishing_step_size` under diminishing non-summable positive stepsizes.
4. **Iterate-convergence counterexample and unique-minimizer theorem**: concrete counterexample
   `erratum_subgradient_not_tendsto_minimizer` on `EuclideanSpace ℝ (Fin 2)` satisfying all
   hypotheses of Section 8.2 whose iterates stay at distance `≥ 1` from `xStar = 0`, paired with
   the sharp iterate-convergence theorem `subgradient_method_tendsto_of_unique_min` on proper
   Hilbert spaces when `xm` is the unique global minimizer.

## Main declarations

* `Papers.arxiv_2403_11437.gdIter`, `Papers.arxiv_2403_11437.GradientDescent`,
  `Papers.arxiv_2403_11437.GDFixedStepsize`,
  `Papers.arxiv_2403_11437.instGradientDescentOfFixedStepsize`,
  `Papers.arxiv_2403_11437.gradientDescentOfSmooth`,
  `Papers.arxiv_2403_11437.gdFixedStepsizeOfSmooth`: gradient descent classes and canonical
  rollouts.
* `Papers.arxiv_2403_11437.gdFixedStepsize_apply_succ_le`,
  `Papers.arxiv_2403_11437.gradient_method_fix_stepsize`,
  `Papers.arxiv_2403_11437.hasGradientAt_eq_zero_of_isMinOn`,
  `Papers.arxiv_2403_11437.gradient_method_strong_convex_fix_stepsize`: monotonic descent,
  convex `O(1 / k)` rate, Fermat stationarity, and strongly convex linear rate.
* `Papers.arxiv_2403_11437.quadObj2`, `Papers.arxiv_2403_11437.quadGrad2`,
  `Papers.arxiv_2403_11437.quadInit2`, `Papers.arxiv_2403_11437.instGDFixedStepsizeQuad2`,
  `Papers.arxiv_2403_11437.quad2_gdFixedStepsize_bounds`: concrete `EuclideanSpace ℝ (Fin 2)`
  fixed-stepsize gradient descent instance and rate verification.
* `Papers.arxiv_2403_11437.SubgradientMethod`,
  `Papers.arxiv_2403_11437.subgradientMethodOfConvexLipschitz`: subgradient descent class and
  canonical rollout constructor for convex Lipschitz functions.
* `Papers.arxiv_2403_11437.subgradient_values_nonempty_and_bddBelow`,
  `Papers.arxiv_2403_11437.sInf_subgradient_values_eq_min'`,
  `Papers.arxiv_2403_11437.subgradient_method_converge`,
  `Papers.arxiv_2403_11437.subgradient_method_converge_div`,
  `Papers.arxiv_2403_11437.subgradient_method_diminishing_step_size`: finite-set `sInf`
  identification, telescoping subgradient complexity bounds, and diminishing-stepsize best-value
  convergence.
* `Papers.arxiv_2403_11437.absCoord0`, `Papers.arxiv_2403_11437.absCoord0Subgrad`,
  `Papers.arxiv_2403_11437.harmonicStepsize`, `Papers.arxiv_2403_11437.lipschitzWith_absCoord0`,
  `Papers.arxiv_2403_11437.absCoord0Subgrad_mem_subderivAt`,
  `Papers.arxiv_2403_11437.instSubgradientMethodAbsCoord0`,
  `Papers.arxiv_2403_11437.erratum_subgradient_not_tendsto_minimizer`,
  `Papers.arxiv_2403_11437.subgradient_method_tendsto_of_unique_min`: non-unique-minimizer
  counterexample to iterate convergence to an arbitrary minimizer and repaired iterate convergence
  under uniqueness on `[ProperSpace E]`.

## Source correspondence

From `sn-article.tex` (`arXiv:2403.11437v1`):

* Section 2.2 and Section 8.1
  (`\label{sec: Convergence of First Algorithms in Lean}`, Theorem 7):
  `Papers.arxiv_2403_11437.GradientDescent`, `Papers.arxiv_2403_11437.GDFixedStepsize`,
  `Papers.arxiv_2403_11437.instGradientDescentOfFixedStepsize`,
  `Papers.arxiv_2403_11437.gdIter`, `Papers.arxiv_2403_11437.gradientDescentOfSmooth`,
  `Papers.arxiv_2403_11437.gdFixedStepsizeOfSmooth`,
  `Papers.arxiv_2403_11437.gdFixedStepsize_apply_succ_le`,
  `Papers.arxiv_2403_11437.gradient_method_fix_stepsize`,
  `Papers.arxiv_2403_11437.hasGradientAt_eq_zero_of_isMinOn`,
  `Papers.arxiv_2403_11437.gradient_method_strong_convex_fix_stepsize`,
  `Papers.arxiv_2403_11437.quad2_gdFixedStepsize_bounds`.
* Section 2.2 and Section 8.2
  (`\label{assump: subgradient}`, Theorem 8):
  `Papers.arxiv_2403_11437.SubgradientMethod`,
  `Papers.arxiv_2403_11437.subgradientMethodOfConvexLipschitz`,
  `Papers.arxiv_2403_11437.subgradient_values_nonempty_and_bddBelow`,
  `Papers.arxiv_2403_11437.sInf_subgradient_values_eq_min'`,
  `Papers.arxiv_2403_11437.subgradient_method_converge`,
  `Papers.arxiv_2403_11437.subgradient_method_converge_div`,
  `Papers.arxiv_2403_11437.subgradient_method_diminishing_step_size`,
  `Papers.arxiv_2403_11437.erratum_subgradient_not_tendsto_minimizer`,
  `Papers.arxiv_2403_11437.subgradient_method_tendsto_of_unique_min`.

## Formalization Notes

* **Duplicate `initial` field in `GD_fixed_stepsize` (`sn-article.tex`, Section 8.1, lines 637 and
  641, `arXiv:2403.11437v1`):** the printed class declaration repeats `(initial : x 0 = x0)` twice;
  `Papers.arxiv_2403_11437.GDFixedStepsize` retains a single `initial : x 0 = x₀` field.
* **Iterate convergence vs. best-value convergence in Section 8.2
  (`\label{thm: subgradient method}`, lines 716–722 and 753–757, `arXiv:2403.11437v1`):** the prose
  statement of Theorem 8 asserts that under Assumption 1 and
  diminishing non-summable stepsizes (`a k > 0`, `a k → 0`, `∑ a k = +∞`), the iterate sequence
  `x^k` converges to the optimal solution `x*`, whereas the accompanying Lean statement
  `subgradient_method_diminishing_step_size` proves convergence of the best objective value
  `min_{0 ≤ i ≤ k} f(x^i) → f(x*)`. When the set of global minimizers is not a singleton, iterates
  need not converge to a given minimizer `x*`:
  `Papers.arxiv_2403_11437.erratum_subgradient_not_tendsto_minimizer` constructs `f(x) = |x_0|` on
  `EuclideanSpace ℝ (Fin 2)` with `x* = 0`, `x_0 = (1, 1) ∉ \mathrm{argmin}\, f`, `G = 1 > 0`, and
  `a_k = 1 / (k + 1)` satisfying every hypothesis of Section 8.2, while `(x_k)_1 = 1` and
  `‖x_k - x*‖ ≥ 1` for all `k`. Conversely, when `x*` is the unique global minimizer on a proper
  Hilbert space (`[ProperSpace E]`),
  `Papers.arxiv_2403_11437.subgradient_method_tendsto_of_unique_min` establishes full iterate
  convergence `alg.x → x*`.
-/

@[expose] public section

namespace Papers.arxiv_2403_11437

open Filter Set
open scoped InnerProductSpace NNReal Topology

/-! ### Canonical explicit first-order iterate rollout -/

section Rollout

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Canonical explicit first-order trajectory generated from `x₀ : E` by step directions
`f' : E → E` and stepsize sequence `a : ℕ → ℝ` via `x_{k + 1} = x_k - a_k • f'(x_k)`. -/
def gdIter (f' : E → E) (a : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => gdIter f' a x₀ k - a k • f' (gdIter f' a x₀ k)

/-- Characterization of `gdIter` via `Nat.rec`. -/
theorem gdIter_def (f' : E → E) (a : ℕ → ℝ) (x₀ : E) :
    gdIter f' a x₀ = Nat.rec x₀ (fun k xk ↦ xk - a k • f' xk) := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih => simp [gdIter, ih]

/-- Initial iterate of `gdIter`. -/
@[simp, grind =]
theorem gdIter_zero (f' : E → E) (a : ℕ → ℝ) (x₀ : E) :
    gdIter f' a x₀ 0 = x₀ := rfl

/-- One-step recurrence of `gdIter`. -/
@[simp, grind =]
theorem gdIter_succ (f' : E → E) (a : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    gdIter f' a x₀ (k + 1) = gdIter f' a x₀ k - a k • f' (gdIter f' a x₀ k) := rfl

end Rollout

/-! ### Gradient descent classes, canonical constructors, and convergence rates -/

section GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- General variable-stepsize gradient descent method for an `l`-Lipschitz smooth objective
`f : E → ℝ` with gradient map `f' : E → E` initialized at `x₀ : E`. -/
class GradientDescent (f : E → ℝ) (f' : E → E) (x₀ : E) where
  /-- Iterate sequence generated by the gradient descent method. -/
  x : ℕ → E
  /-- Positive stepsize sequence. -/
  a : ℕ → ℝ
  /-- Lipschitz constant of the gradient map `f'`. -/
  l : ℝ≥0
  /-- Pointwise Hilbert-space gradient specification `∇f(x₁) = f'(x₁)`. -/
  diff : ∀ x₁, HasGradientAt f (f' x₁) x₁
  /-- Global `l`-Lipschitz continuity of the gradient map `f'`. -/
  smooth : LipschitzWith l f'
  /-- Strict positivity of the smoothness modulus `l`. -/
  hl : (0 : ℝ) < l
  /-- Explicit gradient descent update rule `x_{k + 1} = x_k - a_k • f'(x_k)`. -/
  update : ∀ k : ℕ, x (k + 1) = x k - a k • f' (x k)
  /-- Positivity of every stepsize `a_k`. -/
  step1 : ∀ k, 0 < a k
  /-- Initial iterate condition `x_0 = x₀`. -/
  initial : x 0 = x₀

/-- Constant-stepsize gradient descent method for an `l`-Lipschitz smooth objective `f : E → ℝ`
with gradient map `f' : E → E` initialized at `x₀ : E`. -/
class GDFixedStepsize (f : E → ℝ) (f' : E → E) (x₀ : E) where
  /-- Iterate sequence generated by fixed-stepsize gradient descent. -/
  x : ℕ → E
  /-- Constant positive stepsize `a`. -/
  a : ℝ
  /-- Lipschitz constant of the gradient map `f'`. -/
  l : ℝ≥0
  /-- Pointwise Hilbert-space gradient specification `∇f(x₁) = f'(x₁)`. -/
  diff : ∀ x₁, HasGradientAt f (f' x₁) x₁
  /-- Global `l`-Lipschitz continuity of the gradient map `f'`. -/
  smooth : LipschitzWith l f'
  /-- Strict positivity of the smoothness modulus `l`. -/
  hl : (0 : ℝ) < l
  /-- Explicit constant-stepsize update rule `x_{k + 1} = x_k - a • f'(x_k)`. -/
  update : ∀ k : ℕ, x (k + 1) = x k - a • f' (x k)
  /-- Positivity of the constant stepsize `a`. -/
  step1 : 0 < a
  /-- Initial iterate condition `x_0 = x₀`. -/
  initial : x 0 = x₀

/-- Every fixed-stepsize gradient descent configuration induces a variable-stepsize
`GradientDescent` configuration with constant stepsize sequence `fun _ ↦ p.a`. -/
instance instGradientDescentOfFixedStepsize {f : E → ℝ} {f' : E → E} {x₀ : E}
    [p : GDFixedStepsize f f' x₀] : GradientDescent f f' x₀ where
  x := p.x
  a := fun _ ↦ p.a
  l := p.l
  diff := p.diff
  smooth := p.smooth
  hl := p.hl
  update := p.update
  step1 := fun _ ↦ p.step1
  initial := p.initial

/-- Canonical `GradientDescent` rollout for any differentiable objective `f : E → ℝ` with
`l`-Lipschitz gradient `f'` (`0 < (l : ℝ)`), initial point `x₀`, and positive stepsizes `a`. -/
@[instance_reducible]
def gradientDescentOfSmooth {f : E → ℝ} {f' : E → E} (x₀ : E) (a : ℕ → ℝ) (l : ℝ≥0)
    (hdiff : ∀ x₁, HasGradientAt f (f' x₁) x₁) (hsmooth : LipschitzWith l f')
    (hl : (0 : ℝ) < l) (ha : ∀ k, 0 < a k) : GradientDescent f f' x₀ where
  x := gdIter f' a x₀
  a := a
  l := l
  diff := hdiff
  smooth := hsmooth
  hl := hl
  update := gdIter_succ f' a x₀
  step1 := ha
  initial := rfl

/-- Canonical `GDFixedStepsize` rollout for any differentiable objective `f : E → ℝ` with
`l`-Lipschitz gradient `f'` (`0 < (l : ℝ)`), initial point `x₀`, and positive stepsize `a > 0`. -/
@[instance_reducible]
def gdFixedStepsizeOfSmooth {f : E → ℝ} {f' : E → E} (x₀ : E) (a : ℝ) (l : ℝ≥0)
    (hdiff : ∀ x₁, HasGradientAt f (f' x₁) x₁) (hsmooth : LipschitzWith l f')
    (hl : (0 : ℝ) < l) (ha : 0 < a) : GDFixedStepsize f f' x₀ where
  x := gdIter f' (fun _ ↦ a) x₀
  a := a
  l := l
  diff := hdiff
  smooth := hsmooth
  hl := hl
  update := gdIter_succ f' (fun _ ↦ a) x₀
  step1 := ha
  initial := rfl

/-- Quantitative one-step sufficient decrease for fixed-stepsize gradient descent under
`alg.a ≤ 1 / (alg.l : ℝ)`: `f(x_{k + 1}) ≤ f(x_k) - (a / 2) ‖f'(x_k)‖²`. -/
private lemma gdFixedStepsize_descent_step {f : E → ℝ} {f' : E → E} {x₀ : E}
    [alg : GDFixedStepsize f f' x₀] (step2 : alg.a ≤ 1 / (alg.l : ℝ)) (k : ℕ) :
    f (alg.x (k + 1)) ≤ f (alg.x k) - alg.a / 2 * ‖f' (alg.x k)‖ ^ 2 := by
  have hub :=
    lipschitz_continuous_upper_bound_gradient alg.diff alg.smooth (alg.x k) (alg.x (k + 1))
  have hstep : alg.x (k + 1) - alg.x k = -(alg.a • f' (alg.x k)) := by
    rw [alg.update k]
    abel
  have hin : ⟪f' (alg.x k), alg.x (k + 1) - alg.x k⟫_ℝ = -alg.a * ‖f' (alg.x k)‖ ^ 2 := by
    rw [hstep, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnsq : ‖alg.x (k + 1) - alg.x k‖ ^ 2 = alg.a ^ 2 * ‖f' (alg.x k)‖ ^ 2 := by
    rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg alg.step1.le, mul_pow]
  rw [hin, hnsq] at hub
  have hla : (alg.l : ℝ) * alg.a ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left step2 alg.hl.le
    rwa [mul_one_div_cancel alg.hl.ne'] at hmul
  have ha_pos : 0 < alg.a := alg.step1
  have hsq_nn : 0 ≤ ‖f' (alg.x k)‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Monotonic objective decrease for fixed-stepsize gradient descent: whenever
`alg.a ≤ 1 / (alg.l : ℝ)`, every step satisfies `f (alg.x (k + 1)) ≤ f (alg.x k)`. -/
theorem gdFixedStepsize_apply_succ_le {f : E → ℝ} {f' : E → E} {x₀ : E}
    [alg : GDFixedStepsize f f' x₀] (step2 : alg.a ≤ 1 / (alg.l : ℝ)) (k : ℕ) :
    f (alg.x (k + 1)) ≤ f (alg.x k) := by
  have hdesc := gdFixedStepsize_descent_step step2 k
  have hnn : 0 ≤ alg.a / 2 * ‖f' (alg.x k)‖ ^ 2 := by
    have ha_pos : 0 < alg.a := alg.step1
    positivity
  linarith

/-- Sublinear `O(1 / k)` objective convergence rate of fixed-stepsize gradient descent for a convex
`l`-smooth objective on a real Hilbert space: for any stepsize `0 < a ≤ 1 / l` and any reference
point `xm : E`, `f(x_{k + 1}) - f(xm) ≤ (1 / (2 (k + 1) a)) ‖x₀ - xm‖²`. -/
theorem gradient_method_fix_stepsize {f : E → ℝ} {f' : E → E} {x₀ xm : E}
    [alg : GDFixedStepsize f f' x₀] (hfun : ConvexOn ℝ Set.univ f)
    (step2 : alg.a ≤ 1 / (alg.l : ℝ)) (k : ℕ) :
    f (alg.x (k + 1)) - f xm ≤ 1 / (2 * ((k : ℝ) + 1) * alg.a) * ‖x₀ - xm‖ ^ 2 := by
  have htan := (convex_first_order_condition_iff convex_univ (fun z _ ↦ alg.diff z)).mp hfun
  have ha_pos : 0 < alg.a := alg.step1
  have hiter : ∀ i : ℕ,
      2 * alg.a * (f (alg.x (i + 1)) - f xm) ≤
        ‖alg.x i - xm‖ ^ 2 - ‖alg.x (i + 1) - xm‖ ^ 2 := by
    intro i
    have hdesc := gdFixedStepsize_descent_step step2 i
    have hconv : f (alg.x i) + ⟪f' (alg.x i), xm - alg.x i⟫_ℝ ≤ f xm :=
      htan (alg.x i) (mem_univ _) xm (mem_univ _)
    have hrev : ⟪f' (alg.x i), xm - alg.x i⟫_ℝ = -⟪alg.x i - xm, f' (alg.x i)⟫_ℝ := by
      rw [show xm - alg.x i = -(alg.x i - xm) by abel, inner_neg_right, real_inner_comm]
    rw [hrev] at hconv
    have hdiff : alg.x (i + 1) - xm = (alg.x i - xm) - alg.a • f' (alg.x i) := by
      rw [alg.update i]
      abel
    have hnsq : ‖alg.x (i + 1) - xm‖ ^ 2 =
        ‖alg.x i - xm‖ ^ 2 - 2 * alg.a * ⟪alg.x i - xm, f' (alg.x i)⟫_ℝ +
          alg.a ^ 2 * ‖f' (alg.x i)‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ha_pos.le, mul_pow]
      ring
    nlinarith
  have hantitone : Antitone (fun n : ℕ ↦ f (alg.x n)) :=
    antitone_nat_of_succ_le (gdFixedStepsize_apply_succ_le step2)
  have hsum_le :
      (∑ i ∈ Finset.range (k + 1), 2 * alg.a * (f (alg.x (k + 1)) - f xm)) ≤
        ∑ i ∈ Finset.range (k + 1), (‖alg.x i - xm‖ ^ 2 - ‖alg.x (i + 1) - xm‖ ^ 2) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hfi : f (alg.x (k + 1)) - f xm ≤ f (alg.x (i + 1)) - f xm :=
      sub_le_sub_right (hantitone hik) (f xm)
    exact (mul_le_mul_of_nonneg_left hfi (by positivity)).trans (hiter i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' (fun i ↦ ‖alg.x i - xm‖ ^ 2) (k + 1), alg.initial] at hsum_le
  have hprod : 2 * ((k : ℝ) + 1) * alg.a * (f (alg.x (k + 1)) - f xm) ≤ ‖x₀ - xm‖ ^ 2 := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hsum_le
    linarith [sq_nonneg ‖alg.x (k + 1) - xm‖]
  have hdenom_pos : 0 < 2 * ((k : ℝ) + 1) * alg.a := by positivity
  have hdiv : f (alg.x (k + 1)) - f xm ≤ ‖x₀ - xm‖ ^ 2 / (2 * ((k : ℝ) + 1) * alg.a) :=
    (le_div_iff₀' hdenom_pos).mpr hprod
  simpa only [one_div_mul_eq_div] using hdiv

/-- First-order Fermat stationarity on a real Hilbert space: if `f : E → ℝ` has gradient `g` at a
global minimizer `xm`, then `g = 0`. -/
theorem hasGradientAt_eq_zero_of_isMinOn {f : E → ℝ} {g xm : E}
    (hg : HasGradientAt f g xm) (hmin : IsMinOn f Set.univ xm) : g = 0 := by
  have hloc : IsLocalMin f xm := hmin.isLocalMin Filter.univ_mem
  have hzero : InnerProductSpace.toDual ℝ E g = 0 := hloc.hasFDerivAt_eq_zero hg.hasFDerivAt
  exact (InnerProductSpace.toDual ℝ E).map_eq_zero_iff.mp hzero

/-- Linear iterate convergence of fixed-stepsize gradient descent for an `m`-strongly convex
(`0 < m`) and `l`-smooth potential on a real Hilbert space: if `xm` globally minimizes `f` and
`0 < alg.a ≤ 2 / (m + l)`, then
`‖alg.x k - xm‖² ≤ (1 - alg.a * (2 m l / (m + l)))^k ‖x₀ - xm‖²` for every `k : ℕ`. -/
theorem gradient_method_strong_convex_fix_stepsize {f : E → ℝ} {f' : E → E} {x₀ xm : E} {m : ℝ}
    [alg : GDFixedStepsize f f' x₀] (hsc : StrongConvexOn Set.univ m f) (hm : 0 < m)
    (hmin : IsMinOn f Set.univ xm) (step2 : alg.a ≤ 2 / (m + (alg.l : ℝ))) (k : ℕ) :
    ‖alg.x k - xm‖ ^ 2 ≤
      (1 - alg.a * (2 * m * (alg.l : ℝ) / (m + (alg.l : ℝ)))) ^ k * ‖x₀ - xm‖ ^ 2 := by
  set L : ℝ := (alg.l : ℝ)
  have hL : 0 < L := alg.hl
  have hmL : 0 < m + L := add_pos hm hL
  have ha_pos : 0 < alg.a := alg.step1
  have hfxm : f' xm = 0 := hasGradientAt_eq_zero_of_isMinOn (alg.diff xm) hmin
  set ρ : ℝ := 1 - alg.a * (2 * m * L / (m + L))
  have hρ_nonneg : 0 ≤ ρ := by
    have hcoeff_nonneg : 0 ≤ 2 * m * L / (m + L) := by positivity
    have hmul : alg.a * (2 * m * L / (m + L)) ≤ (2 / (m + L)) * (2 * m * L / (m + L)) :=
      mul_le_mul_of_nonneg_right step2 hcoeff_nonneg
    have h4mL : (2 / (m + L)) * (2 * m * L / (m + L)) ≤ 1 := by
      rw [div_mul_div_comm, div_le_one (mul_pos hmL hmL)]
      nlinarith [sq_nonneg (m - L)]
    dsimp only [ρ]
    linarith
  have hstep : ∀ n : ℕ, ‖alg.x (n + 1) - xm‖ ^ 2 ≤ ρ * ‖alg.x n - xm‖ ^ 2 := by
    intro n
    have hcoerc := strong_convex_lipschitz_smooth hsc alg.diff alg.smooth hm.le alg.hl (alg.x n) xm
    rw [hfxm, sub_zero] at hcoerc
    have hdiff : alg.x (n + 1) - xm = (alg.x n - xm) - alg.a • f' (alg.x n) := by
      rw [alg.update n]
      abel
    have hnsq : ‖alg.x (n + 1) - xm‖ ^ 2 =
        ‖alg.x n - xm‖ ^ 2 - 2 * alg.a * ⟪f' (alg.x n), alg.x n - xm⟫_ℝ +
          alg.a ^ 2 * ‖f' (alg.x n)‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (alg.x n - xm),
        norm_smul, Real.norm_of_nonneg ha_pos.le, mul_pow]
      ring
    have hcoerc_mul :
        2 * alg.a * (m * L / (m + L) * ‖alg.x n - xm‖ ^ 2 +
          1 / (m + L) * ‖f' (alg.x n)‖ ^ 2) ≤
          2 * alg.a * ⟪f' (alg.x n), alg.x n - xm⟫_ℝ :=
      mul_le_mul_of_nonneg_left hcoerc (by positivity)
    have hgrad_term : alg.a ^ 2 * ‖f' (alg.x n)‖ ^ 2 ≤
        2 * alg.a * (1 / (m + L) * ‖f' (alg.x n)‖ ^ 2) := by
      have hfactor : 2 * alg.a * (1 / (m + L) * ‖f' (alg.x n)‖ ^ 2) =
          alg.a * (2 / (m + L)) * ‖f' (alg.x n)‖ ^ 2 := by ring
      rw [hfactor, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step2 ha_pos.le) (sq_nonneg _)
    have hρ_expand : ‖alg.x n - xm‖ ^ 2 - 2 * alg.a * (m * L / (m + L) * ‖alg.x n - xm‖ ^ 2) =
        ρ * ‖alg.x n - xm‖ ^ 2 := by
      dsimp only [ρ]
      ring
    linarith
  induction k with
  | zero =>
    rw [alg.initial, pow_zero, one_mul]
  | succ n ih =>
    calc
      ‖alg.x (n + 1) - xm‖ ^ 2 ≤ ρ * ‖alg.x n - xm‖ ^ 2 := hstep n
      _ ≤ ρ * (ρ ^ n * ‖x₀ - xm‖ ^ 2) := mul_le_mul_of_nonneg_left ih hρ_nonneg
      _ = ρ ^ (n + 1) * ‖x₀ - xm‖ ^ 2 := by rw [← mul_assoc, ← pow_succ']

end GradientDescent

/-! ### Concrete anisotropic quadratic witness on `EuclideanSpace ℝ (Fin 2)` -/

section Quad2Witness

/-- Anisotropic quadratic objective `f(x) = (x 0)² + 2 (x 1)²` on `EuclideanSpace ℝ (Fin 2)` with
strong convexity modulus `m = 2` and gradient Lipschitz constant `l = 4`. -/
def quadObj2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + 2 * (x 1) ^ 2

/-- Pointwise evaluation of `quadObj2`. -/
@[simp, grind =]
theorem quadObj2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadObj2 x = (x 0) ^ 2 + 2 * (x 1) ^ 2 := rfl

/-- Gradient map `f'(x) = (2 x 0, 4 x 1)` of `quadObj2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadGrad2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * x 0, 4 * x 1]

/-- Pointwise evaluation of `quadGrad2`. -/
@[simp, grind =]
theorem quadGrad2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadGrad2 x = WithLp.toLp 2 ![2 * x 0, 4 * x 1] := rfl

/-- Nonzero initial iterate `x₀ = (1, 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadInit2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Definition of `quadInit2` as `WithLp.toLp 2 ![1, 1]`. -/
theorem quadInit2_def : quadInit2 = WithLp.toLp 2 ![1, 1] := rfl

/-- Concrete `GDFixedStepsize` instance on `EuclideanSpace ℝ (Fin 2)` for `quadObj2` with gradient
`quadGrad2`, smoothness modulus `l = 4`, constant stepsize `a = 1 / 4`, and initial point
`quadInit2 = (1, 1)`. -/
noncomputable instance instGDFixedStepsizeQuad2 :
    GDFixedStepsize quadObj2 quadGrad2 quadInit2 :=
  gdFixedStepsizeOfSmooth quadInit2 (1 / 4) 4
    anisotropic_quadratic_fin2_witness.2.1
    anisotropic_quadratic_fin2_witness.2.2.1
    (by norm_num) (by norm_num)

/-- Joint verification on `EuclideanSpace ℝ (Fin 2)` of both the sublinear `O(1 / k)` convex bound
and the `(1 / 3)^k` strongly convex linear contraction bound for `instGDFixedStepsizeQuad2`. -/
theorem quad2_gdFixedStepsize_bounds :
    (∀ k : ℕ,
      quadObj2 (instGDFixedStepsizeQuad2.x (k + 1)) - quadObj2 0 ≤
        1 / (2 * ((k : ℝ) + 1) * (1 / 4)) * ‖quadInit2 - 0‖ ^ 2) ∧
      (∀ k : ℕ,
        ‖instGDFixedStepsizeQuad2.x k - 0‖ ^ 2 ≤
          (1 - (1 / 4 : ℝ) * (2 * 2 * 4 / (2 + 4))) ^ k * ‖quadInit2 - 0‖ ^ 2) ∧
      ‖quadInit2 - 0‖ ^ 2 = 2 ∧
      (1 - (1 / 4 : ℝ) * (2 * 2 * 4 / (2 + 4))) = 1 / 3 := by
  have hsc : StrongConvexOn Set.univ 2 quadObj2 := anisotropic_quadratic_fin2_witness.1
  have hconv : ConvexOn ℝ Set.univ quadObj2 :=
    strongConvexOn_zero.mp (hsc.mono (by norm_num))
  have hmin : IsMinOn quadObj2 Set.univ 0 := by
    rw [isMinOn_iff]
    intro y _
    have h0 : quadObj2 0 = 0 := by simp [quadObj2]
    rw [h0]
    exact add_nonneg (sq_nonneg (y 0)) (mul_nonneg zero_le_two (sq_nonneg (y 1)))
  have hstep_conv : instGDFixedStepsizeQuad2.a ≤ 1 / (instGDFixedStepsizeQuad2.l : ℝ) := by
    change (1 / 4 : ℝ) ≤ 1 / ((4 : ℝ≥0) : ℝ)
    norm_num
  have hstep_sc : instGDFixedStepsizeQuad2.a ≤ 2 / (2 + (instGDFixedStepsizeQuad2.l : ℝ)) := by
    change (1 / 4 : ℝ) ≤ 2 / (2 + ((4 : ℝ≥0) : ℝ))
    norm_num
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, by norm_num⟩
  · exact gradient_method_fix_stepsize (xm := 0) hconv hstep_conv k
  · have hl_eq : (instGDFixedStepsizeQuad2.l : ℝ) = 4 := by
      change ((4 : ℝ≥0) : ℝ) = 4
      norm_num
    have ha_eq : instGDFixedStepsizeQuad2.a = 1 / 4 := rfl
    have hbound := gradient_method_strong_convex_fix_stepsize hsc (by norm_num) hmin hstep_sc k
    rwa [ha_eq, hl_eq] at hbound
  · rw [sub_zero, PiLp.norm_sq_eq_of_L2]
    simp only [quadInit2, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
    norm_num

end Quad2Witness

/-! ### Subgradient descent method, finite-set `sInf` guards, and complexity bounds -/

section SubgradientMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subgradient descent method for a `G`-Lipschitz objective `f : E → ℝ` initialized at `x₀ : E`
with positive stepsize sequence `a : ℕ → ℝ` and subgradient choices `g_n ∈ ∂f(x_n)`. -/
class SubgradientMethod (f : E → ℝ) (x₀ : E) where
  /-- Iterate sequence generated by subgradient descent. -/
  x : ℕ → E
  /-- Sequence of selected subgradients along the trajectory. -/
  g : ℕ → E
  /-- Stepsize sequence. -/
  a : ℕ → ℝ
  /-- Strict positivity of every stepsize `a_n`. -/
  ha : ∀ n, 0 < a n
  /-- Global Lipschitz constant of the objective `f`. -/
  G : ℝ≥0
  /-- Global `G`-Lipschitz continuity of `f`. -/
  lipschitz : LipschitzWith G f
  /-- Initial iterate condition `x_0 = x₀`. -/
  initial : x 0 = x₀
  /-- Subgradient update rule `x_{k + 1} = x_k - a_k • g_k`. -/
  update : ∀ k, x (k + 1) = x k - a k • g k
  /-- Membership of each direction `g_n` in the global subdifferential `∂f(x_n)`. -/
  hg : ∀ n, g n ∈ subderivAt f (x n)

/-- Canonical `SubgradientMethod` rollout on a real Hilbert space for every convex `G`-Lipschitz
objective `f : E → ℝ`, initial point `x₀ : E`, and positive stepsize sequence `a : ℕ → ℝ`, using
`subderivAt_nonempty` to select a genuine subgradient at each visited point. -/
@[instance_reducible]
noncomputable def subgradientMethodOfConvexLipschitz [CompleteSpace E] {f : E → ℝ} (x₀ : E)
    (a : ℕ → ℝ) (G : ℝ≥0) (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (ha : ∀ n, 0 < a n) : SubgradientMethod f x₀ :=
  let gSel : E → E := fun z ↦ (subderivAt_nonempty hf hlip.continuous.continuousOn z).some
  { x := gdIter gSel a x₀
    g := fun n ↦ gSel (gdIter gSel a x₀ n)
    a := a
    ha := ha
    G := G
    lipschitz := hlip
    initial := rfl
    update := gdIter_succ gSel a x₀
    hg := fun n ↦
      (subderivAt_nonempty hf hlip.continuous.continuousOn (gdIter gSel a x₀ n)).some_mem }

private lemma subgradient_values_eq_coe_finset {f : E → ℝ} {x₀ : E}
    [alg : SubgradientMethod f x₀] (k : ℕ) :
    {f (alg.x i) | i ∈ Finset.range (k + 1)} =
      (((Finset.range (k + 1)).image (fun i ↦ f (alg.x i)) : Finset ℝ) : Set ℝ) := by
  ext y
  simp

/-- For every horizon `k : ℕ`, the set `{f (alg.x i) | i ∈ Finset.range (k + 1)}` of objective
values visited up to step `k` is nonempty and bounded below, guarding `sInf` against totalized
default values. -/
theorem subgradient_values_nonempty_and_bddBelow {f : E → ℝ} {x₀ : E}
    [alg : SubgradientMethod f x₀] (k : ℕ) :
    {f (alg.x i) | i ∈ Finset.range (k + 1)}.Nonempty ∧
      BddBelow {f (alg.x i) | i ∈ Finset.range (k + 1)} := by
  rw [subgradient_values_eq_coe_finset]
  exact ⟨by simp, Finset.bddBelow _⟩

/-- The real infimum `sInf {f (alg.x i) | i ∈ Finset.range (k + 1)}` coincides with the finite
minimum `Finset.min'` of `{f(x_0), ..., f(x_k)}`. -/
theorem sInf_subgradient_values_eq_min' {f : E → ℝ} {x₀ : E}
    [alg : SubgradientMethod f x₀] (k : ℕ) :
    sInf {f (alg.x i) | i ∈ Finset.range (k + 1)} =
      ((Finset.range (k + 1)).image (fun i ↦ f (alg.x i))).min' (by simp) := by
  set S : Finset ℝ := (Finset.range (k + 1)).image (fun i ↦ f (alg.x i))
  have hS : S.Nonempty := by simp [S]
  rw [subgradient_values_eq_coe_finset]
  refine le_antisymm ?_ ?_
  · exact csInf_le S.bddBelow (Finset.mem_coe.mpr (S.min'_mem hS))
  · exact le_csInf (Finset.coe_nonempty.mpr hS) fun z hz ↦ S.min'_le z (Finset.mem_coe.mp hz)

/-- Fundamental one-step Lyapunov inequality for subgradient descent against any reference point
`xm : E`. -/
private lemma subgradient_one_step {f : E → ℝ} {x₀ : E} [alg : SubgradientMethod f x₀]
    (xm : E) (i : ℕ) :
    ‖alg.x (i + 1) - xm‖ ^ 2 ≤
      ‖alg.x i - xm‖ ^ 2 - 2 * alg.a i * (f (alg.x i) - f xm) +
        alg.a i ^ 2 * (alg.G : ℝ) ^ 2 := by
  have hsub : f (alg.x i) + ⟪alg.g i, xm - alg.x i⟫_ℝ ≤ f xm :=
    (hasSubgradientAt_iff.mp (mem_subderivAt.mp (alg.hg i))) xm
  have hrev : ⟪alg.g i, xm - alg.x i⟫_ℝ = -⟪alg.x i - xm, alg.g i⟫_ℝ := by
    rw [show xm - alg.x i = -(alg.x i - xm) by abel, inner_neg_right, real_inner_comm]
  rw [hrev] at hsub
  have hgnorm : ‖alg.g i‖ ≤ (alg.G : ℝ) :=
    norm_le_of_mem_subderivAt_of_lipschitzWith (alg.hg i) alg.lipschitz
  have hgsq : ‖alg.g i‖ ^ 2 ≤ (alg.G : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgnorm 2
  have ha_pos : 0 < alg.a i := alg.ha i
  have hdiff : alg.x (i + 1) - xm = (alg.x i - xm) - alg.a i • alg.g i := by
    rw [alg.update i]
    abel
  have hnsq : ‖alg.x (i + 1) - xm‖ ^ 2 =
      ‖alg.x i - xm‖ ^ 2 - 2 * alg.a i * ⟪alg.x i - xm, alg.g i⟫_ℝ +
        alg.a i ^ 2 * ‖alg.g i‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ha_pos.le, mul_pow]
    ring
  have hag_le : alg.a i ^ 2 * ‖alg.g i‖ ^ 2 ≤ alg.a i ^ 2 * (alg.G : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hgsq (sq_nonneg _)
  nlinarith

/-- Non-asymptotic telescoping complexity inequality for subgradient descent against any reference
point `xm : E`:
`2 (∑_{i = 0}^k a_i) (min_{0 ≤ i ≤ k} f(x_i) - f(xm)) ≤ ‖x₀ - xm‖² + G² ∑_{i = 0}^k a_i²`. -/
theorem subgradient_method_converge {f : E → ℝ} {x₀ : E} [alg : SubgradientMethod f x₀]
    (xm : E) (k : ℕ) :
    2 * (∑ i ∈ Finset.range (k + 1), alg.a i) *
        (sInf {y | ∃ i ∈ Finset.range (k + 1), f (alg.x i) = y} - f xm) ≤
      ‖x₀ - xm‖ ^ 2 + (alg.G : ℝ) ^ 2 * ∑ i ∈ Finset.range (k + 1), alg.a i ^ 2 := by
  have hb : BddBelow {f (alg.x i) | i ∈ Finset.range (k + 1)} :=
    (subgradient_values_nonempty_and_bddBelow (alg := alg) k).2
  set fbest : ℝ := sInf {y | ∃ i ∈ Finset.range (k + 1), f (alg.x i) = y}
  have hterm : ∀ i ∈ Finset.range (k + 1),
      2 * alg.a i * (fbest - f xm) ≤
        (‖alg.x i - xm‖ ^ 2 - ‖alg.x (i + 1) - xm‖ ^ 2) + (alg.G : ℝ) ^ 2 * alg.a i ^ 2 := by
    intro i hi
    have hmin_le : fbest ≤ f (alg.x i) := csInf_le hb ⟨i, hi, rfl⟩
    have ha_pos : 0 < alg.a i := alg.ha i
    have h1 : 2 * alg.a i * (fbest - f xm) ≤ 2 * alg.a i * (f (alg.x i) - f xm) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hmin_le (f xm)) (by positivity)
    have h2 := subgradient_one_step (alg := alg) xm i
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hlhs : (∑ i ∈ Finset.range (k + 1), 2 * alg.a i * (fbest - f xm)) =
      2 * (∑ i ∈ Finset.range (k + 1), alg.a i) * (fbest - f xm) := by
    simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hlhs, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun i ↦ ‖alg.x i - xm‖ ^ 2) (k + 1),
    ← Finset.mul_sum, alg.initial] at hsum
  linarith [sq_nonneg ‖alg.x (k + 1) - xm‖]

/-- Divided subgradient complexity rate: for any reference point `xm : E` and `k : ℕ`,
`min_{0 ≤ i ≤ k} f(x_i) - f(xm) ≤ (‖x₀ - xm‖² + G² ∑_{i = 0}^k a_i²) / (2 ∑_{i = 0}^k a_i)`. -/
theorem subgradient_method_converge_div {f : E → ℝ} {x₀ : E} [alg : SubgradientMethod f x₀]
    (xm : E) (k : ℕ) :
    sInf {f (alg.x i) | i ∈ Finset.range (k + 1)} - f xm ≤
      (‖x₀ - xm‖ ^ 2 + (alg.G : ℝ) ^ 2 * ∑ i ∈ Finset.range (k + 1), alg.a i ^ 2) /
        (2 * ∑ i ∈ Finset.range (k + 1), alg.a i) := by
  have hsum_pos : 0 < ∑ i ∈ Finset.range (k + 1), alg.a i :=
    Finset.sum_pos (fun i _ ↦ alg.ha i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  exact (le_div_iff₀' (mul_pos zero_lt_two hsum_pos)).mpr (subgradient_method_converge xm k)

/-- Weighted Cesàro lemma for positive diminishing non-summable stepsizes: if `0 < a n`,
`a n → 0`, and `∑_{i = 0}^k a_i → +∞`, then `(∑_{i = 0}^k a_i²) / (∑_{i = 0}^k a_i) → 0`. -/
private lemma tendsto_sum_sq_div_sum_zero {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ha' : Tendsto a atTop (𝓝 0))
    (ha'' : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), a i) atTop atTop) :
    Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range (k + 1), a i ^ 2) /
      (∑ i ∈ Finset.range (k + 1), a i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha' (ε / 2) (half_pos hε)
  set C : ℝ := ∑ i ∈ Finset.range N, a i ^ 2
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
  obtain ⟨M, hM⟩ :=
    Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ha'') (2 * (C + 1) / ε))
  refine ⟨max N M, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := (le_max_left N M).trans hk
  have hkM : M ≤ k := (le_max_right N M).trans hk
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), a i
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ ha i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  have hpw : ∀ i ∈ Finset.range (k + 1),
      a i ^ 2 ≤ (if i ∈ Finset.range N then a i ^ 2 else 0) + (ε / 2) * a i := by
    intro i _
    by_cases hiN : i ∈ Finset.range N
    · simp only [hiN, ↓reduceIte]
      linarith [mul_pos (half_pos hε) (ha i)]
    · simp only [hiN, ↓reduceIte, zero_add]
      have hge : N ≤ i := Nat.not_lt.mp fun hlt ↦ hiN (Finset.mem_range.mpr hlt)
      have hdist := hN i hge
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha i)] at hdist
      rw [sq]
      exact mul_le_mul_of_nonneg_right hdist.le (ha i).le
  have hsum_sq : (∑ i ∈ Finset.range (k + 1), a i ^ 2) ≤ C + (ε / 2) * S := by
    have hle := Finset.sum_le_sum hpw
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (Finset.range_mono (Nat.le_succ_of_le hkN)),
      ← Finset.mul_sum] at hle
    exact hle
  have hdiv_le : (∑ i ∈ Finset.range (k + 1), a i ^ 2) / S ≤ C / S + ε / 2 := by
    calc
      (∑ i ∈ Finset.range (k + 1), a i ^ 2) / S ≤ (C + (ε / 2) * S) / S :=
        div_le_div_of_nonneg_right hsum_sq hS_pos.le
      _ = C / S + ε / 2 := by
        rw [add_div, mul_div_cancel_right₀ (ε / 2) hS_pos.ne']
  have hCS_lt : C / S < ε / 2 := by
    have hSM : 2 * (C + 1) / ε ≤ S := hM k hkM
    rw [div_lt_iff₀ hS_pos]
    have h1 : 2 * (C + 1) ≤ ε * S := by
      have hmul := mul_le_mul_of_nonneg_left hSM hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at hmul
    linarith
  have hquot_nn : 0 ≤ (∑ i ∈ Finset.range (k + 1), a i ^ 2) / S :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)) hS_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hquot_nn]
  linarith

/-- Best-iterate objective convergence for subgradient descent with diminishing non-summable
positive stepsizes: if `xm` globally minimizes `f`, `alg.a → 0`, and `∑_{i = 0}^k alg.a i → +∞`,
then `sInf {f (alg.x i) | i ∈ Finset.range (k + 1)} → f xm`. -/
theorem subgradient_method_diminishing_step_size {f : E → ℝ} {x₀ xm : E}
    [alg : SubgradientMethod f x₀] (hmin : IsMinOn f Set.univ xm)
    (ha' : Tendsto alg.a atTop (𝓝 0))
    (ha'' : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), alg.a i) atTop atTop) :
    Tendsto (fun k : ℕ ↦ sInf {f (alg.x i) | i ∈ Finset.range (k + 1)}) atTop (𝓝 (f xm)) := by
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), alg.a i
  let Q : ℕ → ℝ := fun k ↦ (∑ i ∈ Finset.range (k + 1), alg.a i ^ 2) / S k
  let ub : ℕ → ℝ := fun k ↦ f xm + (‖x₀ - xm‖ ^ 2 / 2 * (S k)⁻¹ + (alg.G : ℝ) ^ 2 / 2 * Q k)
  have hinv : Tendsto (fun k : ℕ ↦ (S k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ha''
  have hQ : Tendsto Q atTop (𝓝 0) := tendsto_sum_sq_div_sum_zero alg.ha ha' ha''
  have hub_lim : Tendsto ub atTop (𝓝 (f xm)) := by
    have h1 : Tendsto (fun k : ℕ ↦ ‖x₀ - xm‖ ^ 2 / 2 * (S k)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (‖x₀ - xm‖ ^ 2 / 2)
    have h2 : Tendsto (fun k : ℕ ↦ (alg.G : ℝ) ^ 2 / 2 * Q k) atTop (𝓝 0) := by
      simpa using hQ.const_mul ((alg.G : ℝ) ^ 2 / 2)
    simpa [ub] using tendsto_const_nhds.add (h1.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_lim ?_ ?_
  · intro k
    obtain ⟨hne, _⟩ := subgradient_values_nonempty_and_bddBelow (alg := alg) k
    refine le_csInf hne ?_
    rintro _ ⟨i, -, rfl⟩
    exact hmin (mem_univ (alg.x i))
  · intro k
    have hS_pos : 0 < S k :=
      Finset.sum_pos (fun i _ ↦ alg.ha i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
    have hrate := subgradient_method_converge_div (alg := alg) xm k
    have hsplit :
        (‖x₀ - xm‖ ^ 2 + (alg.G : ℝ) ^ 2 * ∑ i ∈ Finset.range (k + 1), alg.a i ^ 2) /
          (2 * S k) = ‖x₀ - xm‖ ^ 2 / 2 * (S k)⁻¹ + (alg.G : ℝ) ^ 2 / 2 * Q k := by
      dsimp only [Q]
      field_simp [hS_pos.ne']
    change sInf {f (alg.x i) | i ∈ Finset.range (k + 1)} ≤ ub k
    dsimp only [ub]
    linarith

/-! ### Iterate-convergence counterexample and unique-minimizer convergence theorem -/

/-- Nonsmooth convex 1-Lipschitz objective `f(x) = |x 0|` on `EuclideanSpace ℝ (Fin 2)` whose
global minimizer set `{x | x 0 = 0}` is a line rather than a singleton. -/
def absCoord0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := |x 0|

/-- Pointwise evaluation of `absCoord0`. -/
@[simp, grind =]
theorem absCoord0_apply (x : EuclideanSpace ℝ (Fin 2)) : absCoord0 x = |x 0| := rfl

/-- Valid subgradient selection `z ↦ (sign₊(z 0), 0)` in `∂ absCoord0(z)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def absCoord0Subgrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if 0 ≤ z 0 then (1 : ℝ) else -1, 0]

/-- Pointwise evaluation of `absCoord0Subgrad`. -/
@[simp, grind =]
theorem absCoord0Subgrad_apply (z : EuclideanSpace ℝ (Fin 2)) :
    absCoord0Subgrad z = WithLp.toLp 2 ![if 0 ≤ z 0 then (1 : ℝ) else -1, 0] := rfl

/-- Harmonic diminishing non-summable stepsize sequence `a_k = 1 / (k + 1)`. -/
noncomputable def harmonicStepsize (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- Pointwise evaluation of `harmonicStepsize`. -/
@[simp, grind =]
theorem harmonicStepsize_apply (k : ℕ) : harmonicStepsize k = 1 / ((k : ℝ) + 1) := rfl

/-- The coordinate-modulus objective `absCoord0` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_absCoord0 : LipschitzWith 1 absCoord0 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  calc
    |(|x 0| - |y 0|)| ≤ |x 0 - y 0| := abs_abs_sub_abs_le_abs_sub (x 0) (y 0)
    _ = ‖(x - y) 0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0

/-- At every `z : EuclideanSpace ℝ (Fin 2)`, `absCoord0Subgrad z` is a valid subgradient of
`absCoord0` at `z`. -/
theorem absCoord0Subgrad_mem_subderivAt (z : EuclideanSpace ℝ (Fin 2)) :
    absCoord0Subgrad z ∈ subderivAt absCoord0 z := by
  rw [mem_subderivAt, hasSubgradientAt_iff]
  intro y
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [absCoord0, absCoord0Subgrad, star_trivial, dotProduct, Fin.sum_univ_two,
    PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, add_zero]
  split_ifs with hz
  · rw [abs_of_nonneg hz]
    linarith [le_abs_self (y 0)]
  · push Not at hz
    rw [abs_of_neg hz]
    linarith [neg_le_abs (y 0)]

/-- Concrete `SubgradientMethod` instance on `EuclideanSpace ℝ (Fin 2)` for `absCoord0` starting
from `quadInit2 = (1, 1)` with Lipschitz constant `G = 1`, harmonic stepsizes `harmonicStepsize`,
and subgradient choices `absCoord0Subgrad`. -/
noncomputable instance instSubgradientMethodAbsCoord0 :
    SubgradientMethod absCoord0 quadInit2 where
  x := gdIter absCoord0Subgrad harmonicStepsize quadInit2
  g := fun k ↦ absCoord0Subgrad (gdIter absCoord0Subgrad harmonicStepsize quadInit2 k)
  a := harmonicStepsize
  ha := fun k ↦ by dsimp only [harmonicStepsize]; positivity
  G := 1
  lipschitz := lipschitzWith_absCoord0
  initial := rfl
  update := gdIter_succ absCoord0Subgrad harmonicStepsize quadInit2
  hg := fun _ ↦ absCoord0Subgrad_mem_subderivAt _

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` to unconditional iterate convergence toward an
arbitrary minimizer `xStar` when `argmin f` is not a singleton: for `absCoord0(x) = |x 0|`,
`xStar = 0`, `quadInit2 = (1, 1) ∉ argmin absCoord0`, `G = 1 > 0`, and harmonic stepsizes
`a_k = 1 / (k + 1)`, convexity, global optimality of `xStar`, `1`-Lipschitz continuity, and
diminishing non-summable positive stepsizes all hold (and best-iterate values converge to
`absCoord0 xStar`), yet the second coordinate of the iterates remains `1` for all `k`, so
`1 ≤ ‖x_k - xStar‖` and `¬Tendsto x atTop (𝓝 xStar)`. -/
theorem erratum_subgradient_not_tendsto_minimizer :
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    ConvexOn ℝ Set.univ absCoord0 ∧
      IsMinOn absCoord0 Set.univ xStar ∧
      ¬IsMinOn absCoord0 Set.univ quadInit2 ∧
      LipschitzWith 1 absCoord0 ∧
      (0 : ℝ) < (1 : ℝ≥0) ∧
      instSubgradientMethodAbsCoord0.G = 1 ∧
      (∀ k : ℕ, instSubgradientMethodAbsCoord0.a k = 1 / ((k : ℝ) + 1)) ∧
      Tendsto instSubgradientMethodAbsCoord0.a atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), instSubgradientMethodAbsCoord0.a i)
        atTop atTop ∧
      Tendsto
        (fun k : ℕ ↦ sInf {absCoord0 (instSubgradientMethodAbsCoord0.x i) |
          i ∈ Finset.range (k + 1)})
        atTop (𝓝 (absCoord0 xStar)) ∧
      (∀ k : ℕ, (instSubgradientMethodAbsCoord0.x k) 1 = 1) ∧
      (∀ k : ℕ, 1 ≤ ‖instSubgradientMethodAbsCoord0.x k - xStar‖) ∧
      ¬Tendsto instSubgradientMethodAbsCoord0.x atTop (𝓝 xStar) := by
  intro xStar
  have hconv : ConvexOn ℝ Set.univ absCoord0 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [absCoord0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmin : IsMinOn absCoord0 Set.univ xStar := by
    rw [isMinOn_iff]
    intro y _
    simp [absCoord0, xStar]
  have hnot_min : ¬IsMinOn absCoord0 Set.univ quadInit2 := by
    intro h
    have h0 : absCoord0 quadInit2 ≤ absCoord0 xStar := isMinOn_iff.mp h xStar (mem_univ xStar)
    have hq : absCoord0 quadInit2 = 1 := by simp [absCoord0, quadInit2]
    have hx0 : absCoord0 xStar = 0 := by simp [absCoord0, xStar]
    linarith
  have ha_zero : Tendsto instSubgradientMethodAbsCoord0.a atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha_div :
      Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), instSubgradientMethodAbsCoord0.a i)
        atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
  have hx1 : ∀ k : ℕ, (instSubgradientMethodAbsCoord0.x k) 1 = 1 := by
    intro k
    change (gdIter absCoord0Subgrad harmonicStepsize quadInit2 k) 1 = 1
    induction k with
    | zero => simp [quadInit2]
    | succ k ih =>
      rw [gdIter_succ, PiLp.sub_apply, PiLp.smul_apply, ih]
      simp [absCoord0Subgrad]
  have hnorm_ge : ∀ k : ℕ, 1 ≤ ‖instSubgradientMethodAbsCoord0.x k - xStar‖ := by
    intro k
    have hcoord :
        ‖(instSubgradientMethodAbsCoord0.x k - xStar) 1‖ ≤
          ‖instSubgradientMethodAbsCoord0.x k - xStar‖ :=
      PiLp.norm_apply_le (instSubgradientMethodAbsCoord0.x k - xStar) 1
    simpa [xStar, hx1 k] using hcoord
  have hnot_tendsto : ¬Tendsto instSubgradientMethodAbsCoord0.x atTop (𝓝 xStar) := by
    intro ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 2) (by norm_num)
    have hlt := hN N le_rfl
    rw [dist_eq_norm] at hlt
    linarith [hnorm_ge N]
  have hval_tendsto :
      Tendsto
        (fun k : ℕ ↦ sInf {absCoord0 (instSubgradientMethodAbsCoord0.x i) |
          i ∈ Finset.range (k + 1)})
        atTop (𝓝 (absCoord0 xStar)) :=
    subgradient_method_diminishing_step_size hmin ha_zero ha_div
  exact ⟨hconv, hmin, hnot_min, lipschitzWith_absCoord0, by norm_num, rfl, fun _ ↦ rfl, ha_zero,
    ha_div, hval_tendsto, hx1, hnorm_ge, hnot_tendsto⟩

/-- Radial coercivity of a continuous convex function around a unique global minimizer on a proper
normed space: for every radius `r > 0` in `[Nontrivial E]`, there exists `δ > 0` such that
`δ ≤ f y - f xm` whenever `r ≤ ‖y - xm‖`. -/
private lemma exists_pos_sub_le_outside_ball [ProperSpace E] [Nontrivial E]
    {f : E → ℝ} {xm : E} (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (huniq : ∀ y : E, IsMinOn f Set.univ y ↔ y = xm) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ y : E, r ≤ ‖y - xm‖ → δ ≤ f y - f xm := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : E := xm + (r / ‖v‖) • v
  have hw_mem : w ∈ Metric.sphere xm r := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le), div_mul_cancel₀ r hv_pos.ne']
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    (isCompact_sphere xm r).exists_isMinOn ⟨w, hw_mem⟩ hcont.continuousOn
  have hz₀_norm : ‖z₀ - xm‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz₀_mem
  have hz₀_ne : z₀ ≠ xm := by
    intro heq
    rw [heq, sub_self, norm_zero] at hz₀_norm
    linarith
  have hmin_xm : IsMinOn f Set.univ xm := (huniq xm).mpr rfl
  have hz₀_not_min : ¬IsMinOn f Set.univ z₀ := fun h ↦ hz₀_ne ((huniq z₀).mp h)
  have hδ_pos : 0 < f z₀ - f xm := by
    by_contra hle
    push Not at hle
    apply hz₀_not_min
    rw [isMinOn_iff]
    intro u _
    have hxm_u : f xm ≤ f u := hmin_xm (mem_univ u)
    linarith
  refine ⟨f z₀ - f xm, hδ_pos, fun y hy ↦ ?_⟩
  have hy_pos : 0 < ‖y - xm‖ := lt_of_lt_of_le hr hy
  let t : ℝ := r / ‖y - xm‖
  have ht_pos : 0 < t := div_pos hr hy_pos
  have ht_le_one : t ≤ 1 := (div_le_one hy_pos).mpr hy
  let z : E := (1 - t) • xm + t • y
  have hz_diff : z - xm = t • (y - xm) := by
    simp only [z]
    module
  have hz_mem : z ∈ Metric.sphere xm r := by
    rw [Metric.mem_sphere, dist_eq_norm, hz_diff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ r hy_pos.ne'
  have hz₀_le_z : f z₀ ≤ f z := hz₀_min hz_mem
  have hz_conv : f z ≤ (1 - t) * f xm + t * f y :=
    hconv.2 (mem_univ xm) (mem_univ y) (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  have hfy_nn : 0 ≤ f y - f xm := sub_nonneg.mpr (hmin_xm (mem_univ y))
  have ht_le : t * (f y - f xm) ≤ f y - f xm := by nlinarith
  linarith

/-- Sharp iterate-convergence theorem for subgradient descent on a proper real Hilbert space: if
`f : E → ℝ` is convex on `Set.univ`, `xm` is the unique global minimizer of `f`, `alg.a → 0`, and
`∑_{i = 0}^k alg.a i → +∞`, then the iterate sequence `alg.x` converges to `xm`. -/
theorem subgradient_method_tendsto_of_unique_min [ProperSpace E] {f : E → ℝ} {x₀ xm : E}
    [alg : SubgradientMethod f x₀] (hconv : ConvexOn ℝ Set.univ f)
    (huniq : ∀ y : E, IsMinOn f Set.univ y ↔ y = xm)
    (ha' : Tendsto alg.a atTop (𝓝 0))
    (ha'' : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), alg.a i) atTop atTop) :
    Tendsto alg.x atTop (𝓝 xm) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · refine ⟨0, fun k _ ↦ ?_⟩
    rw [Subsingleton.elim (alg.x k) xm, dist_self]
    exact hε
  · let r : ℝ := ε / 4
    have hr : 0 < r := by dsimp only [r]; positivity
    obtain ⟨δ, hδ, hcoerc⟩ :=
      exists_pos_sub_le_outside_ball hconv alg.lipschitz.continuous huniq hr
    let η : ℝ := min (δ / ((alg.G : ℝ) ^ 2 + 1)) (r / ((alg.G : ℝ) + 1))
    have hη : 0 < η := lt_min (div_pos hδ (by positivity)) (div_pos hr (by positivity))
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp ha' η hη
    have ha_small : ∀ k ≥ K₀, alg.a k * (alg.G : ℝ) ^ 2 ≤ δ ∧ alg.a k * (alg.G : ℝ) ≤ r := by
      intro k hk
      have hlt := hK₀ k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (alg.ha k)] at hlt
      have h1 : alg.a k ≤ δ / ((alg.G : ℝ) ^ 2 + 1) := hlt.le.trans (min_le_left _ _)
      have h2 : alg.a k ≤ r / ((alg.G : ℝ) + 1) := hlt.le.trans (min_le_right _ _)
      constructor
      · calc
          alg.a k * (alg.G : ℝ) ^ 2 ≤ alg.a k * ((alg.G : ℝ) ^ 2 + 1) := by
            linarith [alg.ha k]
          _ ≤ (δ / ((alg.G : ℝ) ^ 2 + 1)) * ((alg.G : ℝ) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = δ := div_mul_cancel₀ δ (by positivity)
      · calc
          alg.a k * (alg.G : ℝ) ≤ alg.a k * ((alg.G : ℝ) + 1) := by linarith [alg.ha k]
          _ ≤ (r / ((alg.G : ℝ) + 1)) * ((alg.G : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = r := div_mul_cancel₀ r (by positivity)
    have hdescent_out : ∀ k ≥ K₀, r ≤ ‖alg.x k - xm‖ →
        ‖alg.x (k + 1) - xm‖ ^ 2 ≤ ‖alg.x k - xm‖ ^ 2 - alg.a k * δ := by
      intro k hk hout
      have hstep := subgradient_one_step (alg := alg) xm k
      have hfgap : δ ≤ f (alg.x k) - f xm := hcoerc (alg.x k) hout
      have haG : alg.a k * (alg.G : ℝ) ^ 2 ≤ δ := (ha_small k hk).1
      have ha_pos : 0 < alg.a k := alg.ha k
      nlinarith
    have hex_in : ∃ K₁ ≥ K₀, ‖alg.x K₁ - xm‖ < r := by
      by_contra hall
      push Not at hall
      have hsum_tail : ∀ m : ℕ,
          δ * (∑ j ∈ Finset.range (m + 1), alg.a (K₀ + j)) ≤ ‖alg.x K₀ - xm‖ ^ 2 := by
        intro m
        have hpw : ∀ j ∈ Finset.range (m + 1),
            alg.a (K₀ + j) * δ ≤
              ‖alg.x (K₀ + j) - xm‖ ^ 2 - ‖alg.x (K₀ + (j + 1)) - xm‖ ^ 2 := by
          intro j _
          have hd := hdescent_out (K₀ + j) (Nat.le_add_right K₀ j)
            (hall (K₀ + j) (Nat.le_add_right K₀ j))
          rw [← Nat.add_assoc]
          linarith
        have hs := Finset.sum_le_sum hpw
        rw [← Finset.sum_mul,
          Finset.sum_range_sub' (fun j ↦ ‖alg.x (K₀ + j) - xm‖ ^ 2) (m + 1),
          Nat.add_zero K₀, mul_comm] at hs
        linarith [sq_nonneg ‖alg.x (K₀ + (m + 1)) - xm‖]
      let B : ℝ := (∑ i ∈ Finset.range K₀, alg.a i) + ‖alg.x K₀ - xm‖ ^ 2 / δ
      obtain ⟨M, hM⟩ :=
        Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ha'') (B + 1))
      have hge : B + 1 ≤ ∑ i ∈ Finset.range (K₀ + M + 1), alg.a i :=
        hM (K₀ + M) (Nat.le_add_left M K₀)
      rw [Nat.add_assoc, Finset.sum_range_add] at hge
      have htail_div : (∑ j ∈ Finset.range (M + 1), alg.a (K₀ + j)) ≤
          ‖alg.x K₀ - xm‖ ^ 2 / δ :=
        (le_div_iff₀' hδ).mpr (hsum_tail M)
      dsimp only [B] at hge
      linarith
    obtain ⟨K₁, hK₁, hK₁_in⟩ := hex_in
    have htrap : ∀ d : ℕ, ‖alg.x (K₁ + d) - xm‖ ≤ 2 * r := by
      intro d
      induction d with
      | zero =>
        rw [Nat.add_zero]
        linarith
      | succ d ih =>
        set k : ℕ := K₁ + d
        have hk : K₀ ≤ k := hK₁.trans (Nat.le_add_right K₁ d)
        rw [show K₁ + (d + 1) = k + 1 by omega]
        rcases lt_or_ge ‖alg.x k - xm‖ r with hin | hout
        · have hdiff : alg.x (k + 1) - xm = (alg.x k - xm) - alg.a k • alg.g k := by
            rw [alg.update k]
            abel
          have htri : ‖alg.x (k + 1) - xm‖ ≤ ‖alg.x k - xm‖ + ‖alg.a k • alg.g k‖ := by
            rw [hdiff]
            exact norm_sub_le _ _
          have hgnorm : ‖alg.g k‖ ≤ (alg.G : ℝ) :=
            norm_le_of_mem_subderivAt_of_lipschitzWith (alg.hg k) alg.lipschitz
          have hstep_norm : ‖alg.a k • alg.g k‖ ≤ r := by
            rw [norm_smul, Real.norm_of_nonneg (alg.ha k).le]
            exact (mul_le_mul_of_nonneg_left hgnorm (alg.ha k).le).trans (ha_small k hk).2
          linarith
        · have hd := hdescent_out k hk hout
          have haδ_nn : 0 ≤ alg.a k * δ := mul_nonneg (alg.ha k).le hδ.le
          have hsq_le : ‖alg.x (k + 1) - xm‖ ^ 2 ≤ (2 * r) ^ 2 := by
            have ih_sq : ‖alg.x k - xm‖ ^ 2 ≤ (2 * r) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ih 2
            linarith
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
    refine ⟨K₁, fun k hk ↦ ?_⟩
    have hle : ‖alg.x k - xm‖ ≤ 2 * r := by
      simpa [Nat.add_sub_of_le hk] using htrap (k - K₁)
    rw [dist_eq_norm]
    dsimp only [r] at hle
    linarith

end SubgradientMethod

end Papers.arxiv_2403_11437
