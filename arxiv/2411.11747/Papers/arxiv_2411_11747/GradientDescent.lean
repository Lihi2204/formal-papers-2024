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
public import Papers.arxiv_2411_11747.GaussianDifferentiation
public import Papers.arxiv_2411_11747.GaussianMoments
public import Papers.arxiv_2411_11747.SmoothingProperties

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Anisotropic Gaussian Smoothing Gradient Descent (AGS-GD)

Deterministic trajectory definition, one-step descent estimates, global convergence rates, and
counterexamples for Anisotropic Gaussian Smoothing Gradient Descent (AGS-GD) on
`EuclideanSpace ℝ (Fin d)` in both the convex and non-convex `L`-smooth regimes.

## Main declarations

* `Papers.arxiv_2411_11747.agsgdIter`: recursive iterate sequence `x_t` of AGS-GD.
* `Papers.arxiv_2411_11747.agsgd_convex_convergence`: `O(1 / T)` suboptimality convergence rate
  plus smoothing and matrix-variation error terms for convex `L`-smooth objectives.
* `Papers.arxiv_2411_11747.agsgd_nonconvex_avg_grad_sq_le`,
  `Papers.arxiv_2411_11747.agsgd_nonconvex_convergence`: ergodic and best-iterate squared
  gradient norm convergence bounds with the dimensional factor `((6 + d) / 2) ^ 3` for non-convex
  `L`-smooth objectives.
* `Papers.arxiv_2411_11747.agsgd_nonconvex_avg_grad_sq_le_cor24`,
  `Papers.arxiv_2411_11747.agsgd_nonconvex_convergence_cor24`: ergodic and best-iterate squared
  gradient norm convergence bounds with the tighter dimensional factor `(3 + d) ^ 3 / 4`.
* `Papers.arxiv_2411_11747.agsgd_convex_const_smoothing`,
  `Papers.arxiv_2411_11747.agsgd_witness`: stationary-matrix specialization and concrete
  intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2411_11747.agsgd_convex_paper_counterexample`,
  `Papers.arxiv_2411_11747.agsgd_nonconvex_paper_counterexample`: genuine-carrier 1D quadratic
  counterexamples witnessing the necessity of `lam⁻¹` in Theorem 3.1 and `lam * L ≤ 1` in
  Theorem 3.2.

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`), Section 3 and Appendix B:

* `\label{alg:agsgd}`: `agsgdIter`.
* `\label{thm:AGSmoothGD_convex}`: `agsgd_convex_convergence`, `agsgd_convex_const_smoothing`,
  `agsgd_convex_paper_counterexample`.
* `\label{thm:AGSmoothGD_nonconvex}`: `agsgd_nonconvex_avg_grad_sq_le`,
  `agsgd_nonconvex_convergence`, `agsgd_nonconvex_avg_grad_sq_le_cor24`,
  `agsgd_nonconvex_convergence_cor24`, `agsgd_nonconvex_paper_counterexample`.

## Formalization Notes

* In Theorem 3.1 (`\label{thm:AGSmoothGD_convex}`, `arXiv:2411.11747v1`), the displayed upper
  bound omits the `lam⁻¹` factor in `(2 * lam * T)⁻¹ * ‖x₀ - xStar‖ ^ 2` (present before dividing
  by `T` in Appendix B) and leaves the step-size bound `lam * L ≤ 1` implicit;
  `agsgd_convex_paper_counterexample` shows that even with `lam * L ≤ 1` satisfied, the displayed
  bound without `lam⁻¹` fails on `f(x) = x_0^2`, while `agsgd_convex_convergence` establishes the
  repaired bound with `(2 * lam * T)⁻¹` and switching weights `(t + 1) * B (S (t + 1)) (S t)`.
* In Theorem 3.2 (`\label{thm:AGSmoothGD_nonconvex}`, `arXiv:2411.11747v1`), the step-size bound
  `lam * L ≤ 1` is omitted (along with explicit boundary padding `S₀ = 0` and restricted switching
  sum `∑ t ∈ Finset.range T`); `agsgd_nonconvex_paper_counterexample` shows that for `0 < lam`
  violating `lam * L ≤ 1`, the bound fails on `f(x) = x_0^2` under both `0 ≤ t < T` and
  `1 ≤ t ≤ T` iterate indexing, while `agsgd_nonconvex_avg_grad_sq_le` and
  `agsgd_nonconvex_convergence` establish the repaired bound over `1 ≤ t ≤ T` with
  `((6 + d) / 2) ^ 3` (alongside the `(3 + d) ^ 3 / 4` variants from Corollary 2.4).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

section AGSGD

variable {d : ℕ}

/-- Recursive iterate sequence `x_t` of Anisotropic Gaussian Smoothing Gradient Descent (AGS-GD):
`x₀` at `t = 0`, and `x_{t+1} = x_t - lam • ∇ f_{S t} (x_t)`, where `S t` denotes the smoothing
matrix used at step `t`. -/
def agsgdIter (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | t + 1 =>
      let x := agsgdIter S f lam x0 t
      x - lam • gradient (gaussianSmooth (S t) f) x

/-- Definitional equation for `agsgdIter`. -/
theorem agsgdIter_def (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    agsgdIter S f lam x0 t = match t with
      | 0 => x0
      | k + 1 =>
          let x := agsgdIter S f lam x0 k
          x - lam • gradient (gaussianSmooth (S k) f) x := by
  cases t <;> rfl

@[simp]
theorem agsgdIter_zero (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) :
    agsgdIter S f lam x0 0 = x0 := rfl

@[simp]
theorem agsgdIter_succ (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    agsgdIter S f lam x0 (t + 1) =
      agsgdIter S f lam x0 t -
        lam • gradient (gaussianSmooth (S t) f) (agsgdIter S f lam x0 t) := rfl

/-- One-step smooth descent for `gaussianSmooth (S t) f` along an AGS-GD step when
`0 ≤ lam` and `lam * L ≤ 1`. -/
private lemma agsgd_step_descent {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let x := agsgdIter S f lam x0
    gaussianSmooth (S t) f (x (t + 1)) ≤
      gaussianSmooth (S t) f (x t) -
        (lam / 2) * ‖gaussianSmoothGrad (S t) gradf (x t)‖ ^ 2 := by
  intro x
  set g := gaussianSmoothGrad (S t) gradf (x t)
  have hsmooth := gaussianSmooth_hasLipschitzGrad hf (S t)
  have hgrad : gradient (gaussianSmooth (S t) f) (x t) = g :=
    gradient_gaussianSmooth_of_hasLipschitzGrad hf (S t) (x t)
  have hstep : x (t + 1) - x t = (-lam) • g := by
    simp only [x, agsgdIter_succ, hgrad, neg_smul]
    abel
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x t) (x (t + 1))
  rw [hstep, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    norm_neg, Real.norm_of_nonneg hlam_nn, mul_pow] at hdesc
  have hquad : lam * (L * lam / 2 - 1) ≤ -(lam / 2) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖g‖)]

/-- One-step smoothed function monotonicity along AGS-GD when `0 ≤ lam` and `lam * L ≤ 1`. -/
private lemma agsgd_step_mono {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gaussianSmooth (S t) f (agsgdIter S f lam x0 (t + 1)) ≤
      gaussianSmooth (S t) f (agsgdIter S f lam x0 t) := by
  have h := agsgd_step_descent hf S hlam_nn hlam_le x0 t
  have hnn : 0 ≤ (lam / 2) * ‖gaussianSmoothGrad (S t) gradf (agsgdIter S f lam x0 t)‖ ^ 2 :=
    by positivity
  linarith

/-- One-step convex Lyapunov bound for AGS-GD:
`f_{S t}(x_{t+1}) - f(xStar) ≤ (2 * lam)⁻¹ * (‖x_t - xStar‖ ^ 2 - ‖x_{t+1} - xStar‖ ^ 2) +
(L * d / 4) * ‖S t‖ ^ 2`. -/
private lemma agsgd_convex_step_lyapunov {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gradf)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1)
    (x0 xStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let x := agsgdIter S f lam x0
    gaussianSmooth (S t) f (x (t + 1)) - f xStar ≤
      (2 * lam)⁻¹ * (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2) +
        (L * d / 4) * ‖S t‖ ^ 2 := by
  intro x
  set g := gaussianSmoothGrad (S t) gradf (x t)
  have hdesc := agsgd_step_descent hf S hlam_pos.le hlam_le x0 t
  have hSconv := gaussianSmooth_convexOn_of_hasLipschitzGrad hconv hf (S t)
  have hfderiv := hasFDerivAt_gaussianSmooth_of_hasLipschitzGrad hf (S t) (x t)
  have hsupp := hSconv.add_inner_le_of_hasFDerivAt hfderiv xStar
  have hsub_star : gaussianSmooth (S t) f xStar - f xStar ≤ (L * d / 4) * ‖S t‖ ^ 2 :=
    (le_abs_self _).trans (abs_gaussianSmooth_sub_le hf (S t) xStar)
  have hgrad : gradient (gaussianSmooth (S t) f) (x t) = g :=
    gradient_gaussianSmooth_of_hasLipschitzGrad hf (S t) (x t)
  have hnorm_sq : ‖x (t + 1) - xStar‖ ^ 2 =
      ‖x t - xStar‖ ^ 2 - 2 * lam * ⟪g, x t - xStar⟫ + lam ^ 2 * ‖g‖ ^ 2 := by
    have hrew : x (t + 1) - xStar = (x t - xStar) - lam • g := by
      simp only [x, agsgdIter_succ, hgrad]; abel
    rw [hrew, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x t - xStar) g,
      norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow]; ring
  have hinner_eq : ⟪g, x t - xStar⟫ - (lam / 2) * ‖g‖ ^ 2 =
      (2 * lam)⁻¹ * (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2) := by
    rw [hnorm_sq]; field_simp [hlam_pos.ne']; ring
  rw [← neg_sub (x t) xStar, inner_neg_right] at hsupp
  linarith

/-- Telescoping comparison across smoothing matrices from step `t + 1` to step `T`:
`f_{S (T - 1)}(x_T) ≤ f_{S t}(x_{t+1}) + ∑ j ∈ Finset.Ico t (T - 1), B (S (j + 1)) (S j)`. -/
private lemma agsgd_tail_switch_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : ∀ s t x, |gaussianSmooth (S s) f x - gaussianSmooth (S t) f x| ≤ B (S s) (S t))
    {t T : ℕ} (ht : t < T) :
    gaussianSmooth (S (T - 1)) f (agsgdIter S f lam x0 T) ≤
      gaussianSmooth (S t) f (agsgdIter S f lam x0 (t + 1)) +
        ∑ j ∈ Finset.Ico t (T - 1), B (S (j + 1)) (S j) := by
  suffices h : ∀ m : ℕ, t + m ≤ T - 1 →
      gaussianSmooth (S (t + m)) f (agsgdIter S f lam x0 (t + m + 1)) ≤
        gaussianSmooth (S t) f (agsgdIter S f lam x0 (t + 1)) +
          ∑ j ∈ Finset.Ico t (t + m), B (S (j + 1)) (S j) by
    have htm := h (T - 1 - t) (by omega)
    rwa [show t + (T - 1 - t) = T - 1 by omega,
      show (T - 1) + 1 = T from Nat.sub_add_cancel (by omega)] at htm
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ihm := ih (by omega)
    have hstep := agsgd_step_mono hf S hlam_nn hlam_le x0 (t + m + 1)
    have hsw : gaussianSmooth (S (t + m + 1)) f (agsgdIter S f lam x0 (t + m + 1)) ≤
        gaussianSmooth (S (t + m)) f (agsgdIter S f lam x0 (t + m + 1)) +
          B (S (t + m + 1)) (S (t + m)) := by
      linarith [(le_abs_self _).trans (hB (t + m + 1) (t + m) (agsgdIter S f lam x0 (t + m + 1)))]
    have hico : Finset.Ico t (t + (m + 1)) = insert (t + m) (Finset.Ico t (t + m)) := by
      rw [show t + (m + 1) = (t + m) + 1 by omega]
      exact Nat.Ico_succ_right_eq_insert_Ico (by omega)
    rw [hico, Finset.sum_insert Finset.right_notMem_Ico, show t + (m + 1) = t + m + 1 by omega]
    linarith

private lemma sum_Ico_weight_swap {T : ℕ} (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range T, ∑ j ∈ Finset.Ico t (T - 1), g j =
      ∑ j ∈ Finset.range (T - 1), ((j : ℝ) + 1) * g j := by
  have hinner : ∀ j ∈ Finset.range (T - 1),
      (∑ _t ∈ Finset.filter (fun t ↦ t ≤ j) (Finset.range T), g j) = ((j : ℝ) + 1) * g j := by
    intro j hj
    have hj_lt : j < T - 1 := Finset.mem_range.1 hj
    have hfilt : Finset.filter (fun t ↦ t ≤ j) (Finset.range T) = Finset.range (j + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc ∑ t ∈ Finset.range T, ∑ j ∈ Finset.Ico t (T - 1), g j
      = ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range (T - 1), (if t ≤ j then g j else 0) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hset : Finset.Ico t (T - 1) =
            Finset.filter (fun j ↦ t ≤ j) (Finset.range (T - 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
        rw [hset, Finset.sum_filter]
    _ = ∑ j ∈ Finset.range (T - 1),
          ∑ t ∈ Finset.range T, (if t ≤ j then g j else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (T - 1),
          ∑ _t ∈ Finset.filter (fun t ↦ t ≤ j) (Finset.range T), g j :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ j ∈ Finset.range (T - 1), ((j : ℝ) + 1) * g j := Finset.sum_congr rfl hinner

/-- Suboptimality convergence bound for AGS-GD on a convex `L`-smooth objective `f` with global
minimizer `xStar`: for step size `0 < lam` satisfying `lam * L ≤ 1`, horizon `T ≥ 1`, and
matrix-pair switching bound `|gaussianSmooth (S s) f x - gaussianSmooth (S t) f x| ≤ B (S s) (S t)`,
the `T`-th iterate `x_T` satisfies `0 ≤ f x_T - f xStar` and
`f x_T - f xStar ≤ (2 * lam * T)⁻¹ * ‖x₀ - xStar‖ ^ 2 +
T⁻¹ * ((L * d / 4) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 2 +
∑ t ∈ Finset.range (T - 1), ((t : ℝ) + 1) * B (S (t + 1)) (S t))`. -/
theorem agsgd_convex_convergence {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f univ xStar)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : ∀ s t x, |gaussianSmooth (S s) f x - gaussianSmooth (S t) f x| ≤ B (S s) (S t))
    {T : ℕ} (hT : 0 < T) :
    0 ≤ f (agsgdIter S f lam x0 T) - f xStar ∧
      f (agsgdIter S f lam x0 T) - f xStar ≤
        (2 * lam * T)⁻¹ * ‖x0 - xStar‖ ^ 2 +
          (T : ℝ)⁻¹ * ((L * d / 4) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 2 +
            ∑ t ∈ Finset.range (T - 1), ((t : ℝ) + 1) * B (S (t + 1)) (S t)) := by
  let x := agsgdIter S f lam x0
  refine ⟨sub_nonneg.2 (hmin (mem_univ (x T))), ?_⟩
  have hsum_lyap : ∑ t ∈ Finset.range T, (gaussianSmooth (S t) f (x (t + 1)) - f xStar) ≤
      (2 * lam)⁻¹ * ‖x0 - xStar‖ ^ 2 + (L * d / 4) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 2 := by
    have hle := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      agsgd_convex_step_lyapunov hconv hf S hlam_pos hlam_le x0 xStar t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun t ↦ ‖x t - xStar‖ ^ 2) T, show x 0 = x0 from rfl, mul_sub] at hle
    have hxT_nn : 0 ≤ (2 * lam)⁻¹ * ‖x T - xStar‖ ^ 2 := by positivity
    linarith
  have htail_sum : (T : ℝ) * (gaussianSmooth (S (T - 1)) f (x T) - f xStar) ≤
      ∑ t ∈ Finset.range T, (gaussianSmooth (S t) f (x (t + 1)) - f xStar) +
        ∑ t ∈ Finset.range (T - 1), ((t : ℝ) + 1) * B (S (t + 1)) (S t) := by
    have hpt : ∑ _t ∈ Finset.range T, (gaussianSmooth (S (T - 1)) f (x T) - f xStar) ≤
        ∑ t ∈ Finset.range T, ((gaussianSmooth (S t) f (x (t + 1)) - f xStar) +
          ∑ j ∈ Finset.Ico t (T - 1), B (S (j + 1)) (S j)) :=
      Finset.sum_le_sum fun t ht ↦ by
        linarith [agsgd_tail_switch_le hf S hlam_pos.le hlam_le x0 hB (Finset.mem_range.1 ht)]
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      sum_Ico_weight_swap (fun j ↦ B (S (j + 1)) (S j))] at hpt
  have hconv_T : f (x T) - f xStar ≤ gaussianSmooth (S (T - 1)) f (x T) - f xStar := by
    linarith [le_gaussianSmooth_of_convexOn_of_hasLipschitzGrad hconv hf (S (T - 1)) (x T)]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hmul_T : (T : ℝ) * (f (x T) - f xStar) ≤
      (2 * lam)⁻¹ * ‖x0 - xStar‖ ^ 2 + (L * d / 4) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 2 +
        ∑ t ∈ Finset.range (T - 1), ((t : ℝ) + 1) * B (S (t + 1)) (S t) := by
    linarith [mul_le_mul_of_nonneg_left hconv_T hT_pos.le]
  have hdiv := mul_le_mul_of_nonneg_left hmul_T (inv_nonneg.2 hT_pos.le)
  rw [inv_mul_cancel_left₀ hT_pos.ne'] at hdiv
  exact hdiv.trans_eq (by ring)

private lemma gaussianSmooth_ge_of_forall_ge {S : Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} (hf_min : ∀ y, fStar ≤ f y)
    (x : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume) :
    fStar ≤ gaussianSmooth S f x := by
  rw [← gaussianSmooth_const S fStar x, gaussianSmooth_eq_integral_gaussianWeightMeasure,
    gaussianSmooth_eq_integral_gaussianWeightMeasure]
  exact integral_mono (integrable_const fStar)
    (integrable_gaussianWeight_of_mul_exp_neg_norm_sq hint) fun _ ↦ hf_min _

private lemma agsgd_smooth_grad_sq_le_of_bddBelow {L : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {gradg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : TauCeti.HasLipschitzGrad L g gradg) {fStar : ℝ} (hg_min : ∀ y, fStar ≤ g y)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    ‖gradg y‖ ^ 2 ≤ (2 / lam) * (g y - fStar) := by
  let z := y - lam • gradg y
  have hdesc := hg.apply_le_add_inner_add_div_norm_sq y z
  have hstep : z - y = (-lam) • gradg y := by simp only [z, neg_smul]; abel
  rw [hstep, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    norm_neg, Real.norm_of_nonneg hlam_pos.le, mul_pow] at hdesc
  have hquad : lam * (L * lam / 2 - 1) ≤ -(lam / 2) := by nlinarith
  have hlow : fStar ≤ g z := hg_min z
  have hmul : (lam / 2) * ‖gradg y‖ ^ 2 ≤ g y - fStar := by
    linarith [mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖gradg y‖)]
  have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / lam)
  have hcancel : (2 / lam) * ((lam / 2) * ‖gradg y‖ ^ 2) = ‖gradg y‖ ^ 2 := by
    field_simp [hlam_pos.ne']
  rwa [hcancel] at hdiv

private lemma agsgd_nonconvex_Icc_sum_smooth_grad_sq_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {fStar : ℝ} (hf_min : ∀ y, fStar ≤ f y)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      ∀ s t x, |gaussianSmooth (S0 s) f x - gaussianSmooth (S0 t) f x| ≤ B (S0 s) (S0 t))
    {T : ℕ} (hT : 0 < T) :
    let x := agsgdIter S f lam x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let m : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = T then S (T - 1) else S t
    ∑ t ∈ Finset.Icc 1 T, ‖gaussianSmoothGrad (m t) gradf (x t)‖ ^ 2 ≤
      (2 / lam) * (f x0 - fStar) +
        (2 / lam) * ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) := by
  intro x S0 m
  have hB' : ∀ s t y, |gaussianSmooth (S0 s) f y - gaussianSmooth (S0 t) f y| ≤
      B (S0 s) (S0 t) := hB
  let a : ℕ → ℝ := fun t ↦ if t = 0 then 0 else ‖gaussianSmoothGrad (S t) gradf (x t)‖ ^ 2
  have hstep_a : ∀ t : ℕ, a t ≤
      (2 / lam) * (gaussianSmooth (S0 t) f (x t) -
        gaussianSmooth (S0 (t + 1)) f (x (t + 1))) + (2 / lam) * B (S0 (t + 1)) (S0 t) := by
    intro t
    have hdesc : gaussianSmooth (S0 (t + 1)) f (x (t + 1)) ≤
        gaussianSmooth (S0 (t + 1)) f (x t) -
          (lam / 2) * ‖gaussianSmoothGrad (S t) gradf (x t)‖ ^ 2 :=
      agsgd_step_descent hf S hlam_pos.le hlam_le x0 t
    have hsw : gaussianSmooth (S0 (t + 1)) f (x t) ≤
        gaussianSmooth (S0 t) f (x t) + B (S0 (t + 1)) (S0 t) := by
      linarith [(le_abs_self _).trans (hB' (t + 1) t (x t))]
    by_cases ht0 : t = 0
    · simp only [a, ht0, ↓reduceIte]
      have hnn : 0 ≤ (lam / 2) * ‖gaussianSmoothGrad (S 0) gradf (x 0)‖ ^ 2 := by positivity
      have hmul : 0 ≤ gaussianSmooth (S0 0) f (x 0) -
          gaussianSmooth (S0 1) f (x 1) + B (S0 1) (S0 0) := by
        rw [ht0] at hdesc hsw; linarith
      have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / lam)
      simpa [mul_add] using hdiv
    · simp only [a, ht0, ↓reduceIte]
      have hmul : (lam / 2) * ‖gaussianSmoothGrad (S t) gradf (x t)‖ ^ 2 ≤
          gaussianSmooth (S0 t) f (x t) - gaussianSmooth (S0 (t + 1)) f (x (t + 1)) +
            B (S0 (t + 1)) (S0 t) := by linarith
      have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / lam)
      have hcancel : (2 / lam) * ((lam / 2) * ‖gaussianSmoothGrad (S t) gradf (x t)‖ ^ 2) =
          ‖gaussianSmoothGrad (S t) gradf (x t)‖ ^ 2 := by field_simp [hlam_pos.ne']
      rw [hcancel] at hdiv; linarith
  have hsum_a : ∑ t ∈ Finset.range T, a t ≤
      (2 / lam) * (f x0 - gaussianSmooth (S0 T) f (x T)) +
        (2 / lam) * ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) := by
    have hle := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_a t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun t ↦ gaussianSmooth (S0 t) f (x t)) T] at hle
    have h0 : gaussianSmooth (S0 0) f (x 0) = f x0 := gaussianSmooth_zero_matrix f x0
    rwa [h0] at hle
  have hIco_eq : ∑ t ∈ Finset.Ico 1 T, ‖gaussianSmoothGrad (m t) gradf (x t)‖ ^ 2 =
      ∑ t ∈ Finset.range T, a t := by
    have hrange : Finset.range T = insert 0 (Finset.Ico 1 T) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), show a 0 = 0 from rfl, zero_add]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Ico.1 ht).1
    have htT : t < T := (Finset.mem_Ico.1 ht).2
    dsimp only [a, m]
    split_ifs <;> first | omega | rfl
  have hT_last : ‖gaussianSmoothGrad (m T) gradf (x T)‖ ^ 2 ≤
      (2 / lam) * (gaussianSmooth (S0 T) f (x T) - fStar) := by
    have hmT : m T = S (T - 1) := ite_eq_left_iff.2 fun h ↦ absurd rfl h
    have hS0T : S0 T = S (T - 1) := ite_eq_right_iff.2 fun h ↦ by omega
    rw [hmT, ← hS0T]
    exact agsgd_smooth_grad_sq_le_of_bddBelow (gaussianSmooth_hasLipschitzGrad hf (S0 T))
      (fun y ↦ gaussianSmooth_ge_of_forall_ge hf_min y
        (integrable_gaussianSmooth_of_hasLipschitzGrad hf (S0 T) y))
      hlam_pos hlam_le (x T)
  have hIcc : Finset.Icc 1 T = insert T (Finset.Ico 1 T) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), hIco_eq]
  linarith

private lemma exists_Icc_le_avg {T : ℕ} (hT : 0 < T) (g : ℕ → ℝ) :
    ∃ t ∈ Finset.Icc 1 T, g t ≤ (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, g s := by
  have hne : (Finset.Icc 1 T).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := Finset.exists_min_image (Finset.Icc 1 T) g hne
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hcard : (Finset.Icc 1 T).card = T := by simp
  have hsum : (T : ℝ) * g t₀ ≤ ∑ s ∈ Finset.Icc 1 T, g s := by
    simpa [Finset.sum_const, hcard, nsmul_eq_mul] using
      Finset.sum_le_sum fun s hs ↦ ht₀_min s hs
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hT_pos.le)
  rw [inv_mul_cancel_left₀ hT_pos.ne'] at hmul
  exact ⟨t₀, ht₀_mem, hmul⟩

private lemma agsgd_nonconvex_grad_sum_Icc_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {fStar : ℝ} (hf_min : ∀ y, fStar ≤ f y)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (hSdet : ∀ t, (S t).det ≠ 0)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      ∀ s t x, |gaussianSmooth (S0 s) f x - gaussianSmooth (S0 t) f x| ≤ B (S0 s) (S0 t))
    {T : ℕ} (hT : 0 < T) {C : ℝ} (hC : 2 * (d : ℝ) ≤ C) :
    let x := agsgdIter S f lam x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t)‖ ^ 2 ≤
      4 / (T * lam) * (f x0 - fStar) +
        L ^ 2 * C / (T : ℝ) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
        4 / (T * lam) * ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) := by
  intro x S0
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hB_nn : 0 ≤ ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) :=
    Finset.sum_nonneg fun t _ ↦ (abs_nonneg _).trans (hB (t + 1) t x0)
  have hC_nn : 0 ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) d]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hgrad_zero : ∀ t, gradf (x t) = 0 := fun t ↦ Subsingleton.elim _ _
    have hfx0 : 0 ≤ f x0 - fStar := sub_nonneg.2 (hf_min x0)
    simp only [hgrad_zero, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero]
    positivity
  · let m : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = T then S (T - 1) else S t
    have hsum_smooth :=
      agsgd_nonconvex_Icc_sum_smooth_grad_sq_le hf hf_min S hlam_pos hlam_le x0 hB hT
    have hpt : ∀ t, ‖gradf (x t)‖ ^ 2 ≤
        2 * ‖gaussianSmoothGrad (m t) gradf (x t)‖ ^ 2 +
          L ^ 2 * (d : ℝ) * ‖m t‖ ^ 2 := fun t ↦ by
      have hsq : ‖gradf (x t)‖ ^ 2 ≤
          2 * ‖gaussianSmoothGrad (m t) gradf (x t)‖ ^ 2 +
            2 * ‖gaussianSmoothGrad (m t) gradf (x t) - gradf (x t)‖ ^ 2 := by
        have hsplit : gradf (x t) = gaussianSmoothGrad (m t) gradf (x t) -
            (gaussianSmoothGrad (m t) gradf (x t) - gradf (x t)) := by abel
        have h1 := norm_sub_sq_real (gaussianSmoothGrad (m t) gradf (x t))
          (gaussianSmoothGrad (m t) gradf (x t) - gradf (x t))
        have h2 := norm_add_sq_real (gaussianSmoothGrad (m t) gradf (x t))
          (gaussianSmoothGrad (m t) gradf (x t) - gradf (x t))
        rw [← hsplit] at h1
        linarith [sq_nonneg ‖gaussianSmoothGrad (m t) gradf (x t) +
          (gaussianSmoothGrad (m t) gradf (x t) - gradf (x t))‖]
      have hfo := pow_le_pow_left₀ (norm_nonneg _)
        (norm_gaussianSmoothGrad_sub_le_firstOrder hf (m t) (x t)) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hfo
      linarith
    have hm_sum : ∑ t ∈ Finset.Icc 1 T, (d : ℝ) * ‖m t‖ ^ 2 ≤
        ∑ t ∈ Finset.range T, C * (‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2) := by
      have hIcc : Finset.Icc 1 T = insert T (Finset.Ico 1 T) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hIco_le : ∑ t ∈ Finset.Ico 1 T, (d : ℝ) * ‖m t‖ ^ 2 ≤
          ∑ t ∈ Finset.range T, (d : ℝ) * ‖S t‖ ^ 2 := by
        calc ∑ t ∈ Finset.Ico 1 T, (d : ℝ) * ‖m t‖ ^ 2
            = ∑ t ∈ Finset.Ico 1 T, (d : ℝ) * ‖S t‖ ^ 2 := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have htT : t < T := (Finset.mem_Ico.1 ht).2
              dsimp only [m]; split_ifs <;> first | omega | rfl
          _ ≤ ∑ t ∈ Finset.range T, (d : ℝ) * ‖S t‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦
                Finset.mem_range.2 (Finset.mem_Ico.1 ht).2) fun _ _ _ ↦ by positivity
      have hlast_le : (d : ℝ) * ‖m T‖ ^ 2 ≤ ∑ t ∈ Finset.range T, (d : ℝ) * ‖S t‖ ^ 2 := by
        rw [show m T = S (T - 1) from ite_eq_left_iff.2 fun h ↦ absurd rfl h]
        exact Finset.single_le_sum (f := fun t ↦ (d : ℝ) * ‖S t‖ ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_range.2 (Nat.sub_lt hT Nat.one_pos))
      have h2d_sum : ∑ t ∈ Finset.Icc 1 T, (d : ℝ) * ‖m t‖ ^ 2 ≤
          ∑ t ∈ Finset.range T, (2 * (d : ℝ)) * ‖S t‖ ^ 2 := by
        rw [hIcc, Finset.sum_insert (by simp)]
        calc (d : ℝ) * ‖m T‖ ^ 2 + ∑ t ∈ Finset.Ico 1 T, (d : ℝ) * ‖m t‖ ^ 2
            ≤ (∑ t ∈ Finset.range T, (d : ℝ) * ‖S t‖ ^ 2) +
                ∑ t ∈ Finset.range T, (d : ℝ) * ‖S t‖ ^ 2 := add_le_add hlast_le hIco_le
          _ = ∑ t ∈ Finset.range T, (2 * (d : ℝ)) * ‖S t‖ ^ 2 := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
      refine h2d_sum.trans (Finset.sum_le_sum fun t _ ↦ ?_)
      have hS_sq : ‖S t‖ ^ 2 ≤ ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 := by
        calc ‖S t‖ ^ 2 ≤ (‖S t‖ ^ 2 * ‖(S t)⁻¹‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_le_sq_mul_norm_inv hd (hSdet t)).2 2
          _ = ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 := by ring
      exact mul_le_mul hC hS_sq (sq_nonneg _) hC_nn
    have hsum_grad : ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t)‖ ^ 2 ≤
        2 * ∑ t ∈ Finset.Icc 1 T, ‖gaussianSmoothGrad (m t) gradf (x t)‖ ^ 2 +
          (L ^ 2 * C) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 := by
      have hle : ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t)‖ ^ 2 ≤
          ∑ t ∈ Finset.Icc 1 T, (2 * ‖gaussianSmoothGrad (m t) gradf (x t)‖ ^ 2 +
            L ^ 2 * ((d : ℝ) * ‖m t‖ ^ 2)) :=
        Finset.sum_le_sum fun t _ ↦ (hpt t).trans_eq (by ring)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
      have hL_le : L ^ 2 * ∑ t ∈ Finset.Icc 1 T, (d : ℝ) * ‖m t‖ ^ 2 ≤
          (L ^ 2 * C) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 := by
        calc L ^ 2 * ∑ t ∈ Finset.Icc 1 T, (d : ℝ) * ‖m t‖ ^ 2
            ≤ L ^ 2 * ∑ t ∈ Finset.range T, C * (‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hm_sum (sq_nonneg L)
          _ = (L ^ 2 * C) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 := by
              rw [← Finset.mul_sum]; ring
      linarith
    have hcomb : ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t)‖ ^ 2 ≤
        2 * ((2 / lam) * (f x0 - fStar) +
          (2 / lam) * ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t)) +
          (L ^ 2 * C) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 hT_pos.le)).trans_eq (by ring)

/-- Ergodic squared-gradient bound for non-convex AGS-GD with dimensional factor
`((6 + d) / 2) ^ 3` over iterates `1 ≤ t ≤ T`: for an `L`-smooth function `f` bounded below by
`fStar`, step size `0 < lam` with `lam * L ≤ 1`, horizon `T ≥ 1`, and nonsingular matrices `S t`,
let `S0 0 = 0` and `S0 (t + 1) = S t`. If
`|gaussianSmooth (S0 s) f x - gaussianSmooth (S0 t) f x| ≤ B (S0 s) (S0 t)`, then
`T⁻¹ * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x_t)‖ ^ 2 ≤ 4 / (T * lam) * (f x₀ - fStar) +
L ^ 2 / T * ((6 + d) / 2) ^ 3 * ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
4 / (T * lam) * ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t)`. -/
theorem agsgd_nonconvex_avg_grad_sq_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {fStar : ℝ} (hf_min : ∀ y, fStar ≤ f y)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (hSdet : ∀ t, (S t).det ≠ 0)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      ∀ s t x, |gaussianSmooth (S0 s) f x - gaussianSmooth (S0 t) f x| ≤ B (S0 s) (S0 t))
    {T : ℕ} (hT : 0 < T) :
    let x := agsgdIter S f lam x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t)‖ ^ 2 ≤
      4 / (T * lam) * (f x0 - fStar) +
        L ^ 2 / (T : ℝ) * ((6 + (d : ℝ)) / 2) ^ 3 *
          ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
        4 / (T * lam) * ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC : 2 * (d : ℝ) ≤ ((6 + (d : ℝ)) / 2) ^ 3 := by
    nlinarith [sq_nonneg (d : ℝ), mul_nonneg hd0 (sq_nonneg (d : ℝ))]
  exact (agsgd_nonconvex_grad_sum_Icc_le hf hf_min S hSdet hlam_pos hlam_le x0 hB hT hC).trans_eq
    (by ring)

/-- Best-iterate squared-gradient bound for non-convex AGS-GD with dimensional factor
`((6 + d) / 2) ^ 3`: under the hypotheses of `agsgd_nonconvex_avg_grad_sq_le`, there exists an
iterate `t ∈ Finset.Icc 1 T` (`1 ≤ t ≤ T`) whose squared gradient norm `‖gradf (x_t)‖ ^ 2`
satisfies the ergodic bound. -/
theorem agsgd_nonconvex_convergence {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {fStar : ℝ} (hf_min : ∀ y, fStar ≤ f y)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (hSdet : ∀ t, (S t).det ≠ 0)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      ∀ s t x, |gaussianSmooth (S0 s) f x - gaussianSmooth (S0 t) f x| ≤ B (S0 s) (S0 t))
    {T : ℕ} (hT : 0 < T) :
    let x := agsgdIter S f lam x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    ∃ t ∈ Finset.Icc 1 T, ‖gradf (x t)‖ ^ 2 ≤
      4 / (T * lam) * (f x0 - fStar) +
        L ^ 2 / (T : ℝ) * ((6 + (d : ℝ)) / 2) ^ 3 *
          ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
        4 / (T * lam) * ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) := by
  intro x S0
  obtain ⟨t₀, ht₀, hle⟩ := exists_Icc_le_avg hT (fun t ↦ ‖gradf (x t)‖ ^ 2)
  exact ⟨t₀, ht₀,
    hle.trans (agsgd_nonconvex_avg_grad_sq_le hf hf_min S hSdet hlam_pos hlam_le x0 hB hT)⟩

/-- Ergodic squared-gradient bound for non-convex AGS-GD over `1 ≤ t ≤ T` with the tighter
dimensional factor `(3 + d) ^ 3 / 4` obtained from Corollary 2.4. -/
theorem agsgd_nonconvex_avg_grad_sq_le_cor24 {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {fStar : ℝ} (hf_min : ∀ y, fStar ≤ f y)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (hSdet : ∀ t, (S t).det ≠ 0)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      ∀ s t x, |gaussianSmooth (S0 s) f x - gaussianSmooth (S0 t) f x| ≤ B (S0 s) (S0 t))
    {T : ℕ} (hT : 0 < T) :
    let x := agsgdIter S f lam x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t)‖ ^ 2 ≤
      4 / (T * lam) * (f x0 - fStar) +
        L ^ 2 * (((3 + (d : ℝ)) ^ 3) / (4 * T)) *
          ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
        4 / (T * lam) * ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC : 2 * (d : ℝ) ≤ (3 + (d : ℝ)) ^ 3 / 4 := by
    nlinarith [sq_nonneg (d : ℝ), mul_nonneg hd0 (sq_nonneg (d : ℝ))]
  exact (agsgd_nonconvex_grad_sum_Icc_le hf hf_min S hSdet hlam_pos hlam_le x0 hB hT hC).trans_eq
    (by ring)

/-- Best-iterate squared-gradient bound for non-convex AGS-GD with dimensional factor
`(3 + d) ^ 3 / 4`: under the hypotheses of `agsgd_nonconvex_avg_grad_sq_le_cor24`, there exists an
iterate `t ∈ Finset.Icc 1 T` (`1 ≤ t ≤ T`) whose squared gradient norm `‖gradf (x_t)‖ ^ 2`
satisfies the ergodic bound. -/
theorem agsgd_nonconvex_convergence_cor24 {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) {fStar : ℝ} (hf_min : ∀ y, fStar ≤ f y)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (hSdet : ∀ t, (S t).det ≠ 0)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      ∀ s t x, |gaussianSmooth (S0 s) f x - gaussianSmooth (S0 t) f x| ≤ B (S0 s) (S0 t))
    {T : ℕ} (hT : 0 < T) :
    let x := agsgdIter S f lam x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    ∃ t ∈ Finset.Icc 1 T, ‖gradf (x t)‖ ^ 2 ≤
      4 / (T * lam) * (f x0 - fStar) +
        L ^ 2 * (((3 + (d : ℝ)) ^ 3) / (4 * T)) *
          ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
        4 / (T * lam) * ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) := by
  intro x S0
  obtain ⟨t₀, ht₀, hle⟩ := exists_Icc_le_avg hT (fun t ↦ ‖gradf (x t)‖ ^ 2)
  exact ⟨t₀, ht₀, hle.trans
    (agsgd_nonconvex_avg_grad_sq_le_cor24 hf hf_min S hSdet hlam_pos hlam_le x0 hB hT)⟩

/-- Stationary-matrix specialization of `agsgd_convex_convergence`: when `S t = S₀` for all `t`,
the matrix-variation term vanishes (`B = 0`) and
`f (x_T) - f xStar ≤ (2 * lam * T)⁻¹ * ‖x₀ - xStar‖ ^ 2 + (L * d / 4) * ‖S₀‖ ^ 2`. -/
theorem agsgd_convex_const_smoothing {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ConvexOn ℝ univ f) (hf : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f univ xStar)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam * L ≤ 1)
    (x0 : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 0 < T) :
    f (agsgdIter (fun _ ↦ S₀) f lam x0 T) - f xStar ≤
      (2 * lam * T)⁻¹ * ‖x0 - xStar‖ ^ 2 + (L * d / 4) * ‖S₀‖ ^ 2 := by
  have hconv_T := agsgd_convex_convergence hconv hf hmin (fun _ ↦ S₀) hlam_pos hlam_le x0
    (B := fun _ _ ↦ 0) (fun _ _ _ ↦ by simp) hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  refine hconv_T.2.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_zero, add_zero]
  field_simp [hT_pos.ne']

/-! ### 1D Quadratic Counterexamples and Non-Vacuity Witness -/

private lemma sq_coord_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]

private lemma matrix_fin1_norm (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ = |M 0 0| := by
  have hM : M = Matrix.diagonal ![M 0 0] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  rw [hM, Matrix.l2_opNorm_diagonal, Pi.norm_def]; simp

private lemma sq_fin1_convexOn :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 ^ 2) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ sq_coord_le ha hb hab⟩

private lemma sq_fin1_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 ^ 2)
      (fun x ↦ WithLp.toLp 2 ![2 * x 0]) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
    ext v; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring
  · have hsq : ‖(WithLp.toLp 2 ![2 * x 0] : EuclideanSpace ℝ (Fin 1)) -
        WithLp.toLp 2 ![2 * y 0]‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero]
      exact le_of_eq (by ring)
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma integrable_exp_smul_id_fin1 :
    Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖u‖ ^ 2)) volume ∧
      Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖u‖ ^ 2) • u) volume := by
  refine ⟨?_, ?_⟩
  · simpa using integrable_mul_exp_neg_norm_sq_of_gaussianWeight
      (integrable_const (1 : ℝ) (μ := gaussianWeightMeasure 1))
  · simpa using integrable_gaussianSmooth_zeroOrder_of_bound (d := 1) (f := fun _ ↦ (1 : ℝ))
      measurable_const (C₀ := 1) (C₁ := 0) (C₂ := 0) (fun _ ↦ by simp) 0 0

private lemma sq_fin1_gradient_gaussianSmooth (M : Matrix (Fin 1) (Fin 1) ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (gaussianSmooth M (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ 2)) x =
      WithLp.toLp 2 ![2 * x 0] := by
  let gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ WithLp.toLp 2 ![2 * z 0]
  rw [gradient_gaussianSmooth_of_hasLipschitzGrad sq_fin1_hasLipschitzGrad M x,
    gaussianSmoothGrad_def]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) M
  obtain ⟨hexp_int, hid_int⟩ := integrable_exp_smul_id_fin1
  have hcongr : (fun u : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-‖u‖ ^ 2) • gradf (x + M.toEuclideanLin u)) =
      fun u ↦ Real.exp (-‖u‖ ^ 2) • gradf x + L (Real.exp (-‖u‖ ^ 2) • u) := by
    ext u i; rw [Subsingleton.elim i 0]; simp [gradf, L, Matrix.toEuclideanCLM_apply]; ring
  rw [hcongr, integral_add (hexp_int.smul_const _) (L.integrable_comp hid_int),
    integral_smul_const, L.integral_comp_comm hid_int, gaussianWeight_integral_smul_id 1,
    map_zero, add_zero, gaussianWeight_integral 1, smul_smul, ← Real.rpow_add Real.pi_pos,
    Nat.cast_one, show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero, one_smul]

private lemma sq_fin1_gaussianSmooth_eq (M : Matrix (Fin 1) (Fin 1) ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianSmooth M (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ 2) x =
      x 0 ^ 2 + (M 0 0) ^ 2 / 2 := by
  obtain ⟨hexp_int, hid_int⟩ := integrable_exp_smul_id_fin1
  have hlin_int : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 * Real.exp (-‖u‖ ^ 2))
      volume :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hid_int).congr
      (.of_forall fun u ↦ by simp [mul_comm])
  have hsq_int : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2))
      volume :=
    integrable_mul_exp_neg_norm_sq_of_gaussianWeight (integrable_norm_sq_gaussianWeightMeasure 1)
  have hlin_zero : (∫ u : EuclideanSpace ℝ (Fin 1), u 0 * Real.exp (-‖u‖ ^ 2)) = 0 := by
    have hsymm := gaussianWeight_integral_mul_neg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
    have hneg : (∫ u : EuclideanSpace ℝ (Fin 1), (-u) 0 * Real.exp (-‖u‖ ^ 2)) =
        -∫ u : EuclideanSpace ℝ (Fin 1), u 0 * Real.exp (-‖u‖ ^ 2) := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun u ↦ by simp)
    linarith
  have h23_int : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
      (2 * x 0 * M 0 0) * (u 0 * Real.exp (-‖u‖ ^ 2)) +
        (M 0 0) ^ 2 * (‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2))) volume :=
    (hlin_int.const_mul _).add (hsq_int.const_mul _)
  have hexpand : (fun u : EuclideanSpace ℝ (Fin 1) ↦
      (x + M.toEuclideanLin u) 0 ^ 2 * Real.exp (-‖u‖ ^ 2)) =
      fun u ↦ x 0 ^ 2 * Real.exp (-‖u‖ ^ 2) +
        ((2 * x 0 * M 0 0) * (u 0 * Real.exp (-‖u‖ ^ 2)) +
          (M 0 0) ^ 2 * (‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2))) := by
    ext u
    have hu_sq : ‖u‖ ^ 2 = u 0 ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    have hMu : (M.toEuclideanLin u) 0 = M 0 0 * u 0 := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp only [PiLp.add_apply, hMu, hu_sq]; ring
  rw [gaussianSmooth_def, hexpand, integral_add (hexp_int.const_mul _) h23_int,
    integral_add (hlin_int.const_mul _) (hsq_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hlin_zero, mul_zero, zero_add, gaussianWeight_integral 1, Nat.cast_one]
  have hpi : (Real.pi : ℝ) ^ (-(1 : ℝ) / 2) * (Real.pi : ℝ) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hnorm_sq := gaussianWeight_integral_norm_sq 1
  rw [Nat.cast_one] at hnorm_sq
  linear_combination x 0 ^ 2 * hpi + (M 0 0) ^ 2 * hnorm_sq

private lemma sq_fin1_abs_gaussianSmooth_sub_eq (S₁ S₂ : Matrix (Fin 1) (Fin 1) ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    |gaussianSmooth S₁ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ 2) x -
        gaussianSmooth S₂ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ 2) x| =
      (2 * (1 : ℝ) / 4) * ‖S₁ ^ 2 - S₂ ^ 2‖ := by
  rw [sq_fin1_gaussianSmooth_eq S₁ x, sq_fin1_gaussianSmooth_eq S₂ x, matrix_fin1_norm]
  have hsq : (S₁ ^ 2 - S₂ ^ 2) 0 0 = S₁ 0 0 ^ 2 - S₂ 0 0 ^ 2 := by simp [sq, Matrix.mul_apply]
  have hsub : x 0 ^ 2 + S₁ 0 0 ^ 2 / 2 - (x 0 ^ 2 + S₂ 0 0 ^ 2 / 2) =
      (1 / 2 : ℝ) * (S₁ 0 0 ^ 2 - S₂ 0 0 ^ 2) := by ring
  rw [hsq, hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring

/-- Genuine-carrier 1D quadratic counterexample showing that omitting the `lam⁻¹` factor in the
convex AGS-GD upper bound fails even when `0 < lam` and `lam * L ≤ 1` hold: on `d = 1` with
`f x = x 0 ^ 2` (`L = 2`), `xStar = 0`, `x0 = e₀`, `S t = diag(1/10)`, `lam = 1/10`, and `T = 1`,
all hypotheses of convex AGS-GD hold, yet `f x₁ - f xStar = 16 / 25 = 0.64 > 0.505`. -/
theorem agsgd_convex_paper_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2
    let gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0]
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal ![1 / 10]
    let B : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun S₁ S₂ ↦ (2 * (1 : ℝ) / 4) * ‖S₁ ^ 2 - S₂ ^ 2‖
    let lam : ℝ := 1 / 10
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 2 f gradf ∧ IsMinOn f univ xStar ∧
      0 < lam ∧ lam * 2 ≤ 1 ∧ (∀ t, (S t).IsSymm ∧ (S t).det ≠ 0) ∧
      (∀ S₁ S₂ x, |gaussianSmooth S₁ f x - gaussianSmooth S₂ f x| ≤ B S₁ S₂) ∧
      ¬ (f (agsgdIter S f lam x0 1) - f xStar ≤
        1 / (2 * (1 : ℝ)) * ‖x0 - xStar‖ ^ 2 +
          (1 : ℝ)⁻¹ * ((2 * (1 : ℝ) / 4) * ∑ t ∈ Finset.range 1, ‖S t‖ ^ 2 +
            ∑ t ∈ Finset.range (1 - 1), ((t : ℝ) + 1) * B (S (t + 1)) (S t))) := by
  intro f gradf xStar x0 S B lam
  have hmin : IsMinOn f univ xStar := fun x _ ↦ by simp [f, xStar, sq_nonneg]
  have hS : ∀ t, (S t).IsSymm ∧ (S t).det ≠ 0 := fun _ ↦
    ⟨Matrix.isSymm_diagonal _, by rw [Matrix.det_diagonal]; simp⟩
  have hB : ∀ S₁ S₂ x, |gaussianSmooth S₁ f x - gaussianSmooth S₂ f x| ≤ B S₁ S₂ :=
    fun S₁ S₂ x ↦ (sq_fin1_abs_gaussianSmooth_sub_eq S₁ S₂ x).le
  refine ⟨sq_fin1_convexOn, sq_fin1_hasLipschitzGrad, hmin, by norm_num, by norm_num, hS, hB, ?_⟩
  have hx0_coord : x0 0 = 1 := by simp [x0]
  have hx1_coord : agsgdIter S f lam x0 1 0 = 4 / 5 := by
    rw [agsgdIter_succ, agsgdIter_zero]
    dsimp only [f]
    rw [sq_fin1_gradient_gaussianSmooth]
    simp only [hx0_coord, lam, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    norm_num
  have hflhs : f (agsgdIter S f lam x0 1) - f xStar = 16 / 25 := by
    change agsgdIter S f lam x0 1 0 ^ 2 - xStar 0 ^ 2 = 16 / 25
    rw [hx1_coord]; simp [xStar]; norm_num
  have hx0_norm : ‖x0 - xStar‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [x0, xStar]
  have hS_norm : ‖S 0‖ = 1 / 10 := by rw [matrix_fin1_norm]; simp [S]
  rw [hflhs, hx0_norm, Finset.sum_range_one, hS_norm]
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Genuine-carrier 1D quadratic counterexample showing that omitting the step-size bound
`lam * L ≤ 1` in non-convex AGS-GD fails: on `d = 1` with `f x = x 0 ^ 2` (`L = 2`, `fStar = 0`),
`x0 = e₀`, `S t = diag(1/10)`, `lam = 10 > 0`, and `T = 2`, all standing and local hypotheses
without `lam * L ≤ 1` hold, yet `‖gradf (x_t)‖ ^ 2 ≥ 4` for all `t ≤ 2` while the unguarded upper
bound equals `479 / 250 = 1.916 < 4` under both `0 ≤ t < 2` and `1 ≤ t ≤ 2` iterate indexing. -/
theorem agsgd_nonconvex_paper_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2
    let gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0]
    let fStar : ℝ := 0
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal ![1 / 10]
    let S0 : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let B : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun S₁ S₂ ↦ (2 * (1 : ℝ) / 4) * ‖S₁ ^ 2 - S₂ ^ 2‖
    let lam : ℝ := 10
    TauCeti.HasLipschitzGrad 2 f gradf ∧ IsMinOn f univ 0 ∧ f 0 = fStar ∧
      (∀ y, fStar ≤ f y) ∧ 0 < lam ∧ (∀ t, (S t).IsSymm ∧ (S t).det ≠ 0) ∧
      (∀ S₁ S₂ y, |gaussianSmooth S₁ f y - gaussianSmooth S₂ f y| ≤ B S₁ S₂) ∧
      ¬ (∃ t < 2, ‖gradf (agsgdIter S f lam x0 t)‖ ^ 2 ≤
        4 / ((2 : ℝ) * lam) * (f x0 - fStar) +
          (2 : ℝ) ^ 2 / (2 : ℝ) * ((6 + (1 : ℝ)) / 2) ^ 3 *
            ∑ t ∈ Finset.range 2, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
          4 / ((2 : ℝ) * lam) * ∑ t ∈ Finset.range 2, B (S0 (t + 1)) (S0 t)) ∧
      ¬ (∃ t ∈ Finset.Icc 1 2, ‖gradf (agsgdIter S f lam x0 t)‖ ^ 2 ≤
        4 / ((2 : ℝ) * lam) * (f x0 - fStar) +
          (2 : ℝ) ^ 2 / (2 : ℝ) * ((6 + (1 : ℝ)) / 2) ^ 3 *
            ∑ t ∈ Finset.range 2, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
          4 / ((2 : ℝ) * lam) * ∑ t ∈ Finset.range 3, B (S0 (t + 1)) (S0 t)) := by
  intro f gradf fStar x0 S S0 B lam
  have hmin : IsMinOn f univ 0 := fun y _ ↦ by simp [f, sq_nonneg]
  have hf0 : f 0 = fStar := by simp [f, fStar]
  have hS : ∀ t, (S t).IsSymm ∧ (S t).det ≠ 0 := fun _ ↦
    ⟨Matrix.isSymm_diagonal _, by rw [Matrix.det_diagonal]; simp⟩
  have hB : ∀ S₁ S₂ y, |gaussianSmooth S₁ f y - gaussianSmooth S₂ f y| ≤ B S₁ S₂ :=
    fun S₁ S₂ y ↦ (sq_fin1_abs_gaussianSmooth_sub_eq S₁ S₂ y).le
  have hstep_coord : ∀ t, agsgdIter S f lam x0 (t + 1) 0 =
      agsgdIter S f lam x0 t 0 - 20 * agsgdIter S f lam x0 t 0 := fun t ↦ by
    rw [agsgdIter_succ]
    dsimp only [f]
    rw [sq_fin1_gradient_gaussianSmooth]
    simp only [lam, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring
  have hx0_coord : agsgdIter S f lam x0 0 0 = 1 := by simp [x0]
  have hx1_coord : agsgdIter S f lam x0 1 0 = -19 := by rw [hstep_coord 0, hx0_coord]; norm_num
  have hx2_coord : agsgdIter S f lam x0 2 0 = 361 := by rw [hstep_coord 1, hx1_coord]; norm_num
  have hgrad_norm : ∀ z : EuclideanSpace ℝ (Fin 1), ‖gradf z‖ ^ 2 = 4 * z 0 ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, gradf, Matrix.cons_val_zero]
    ring
  have hge4 : ∀ t ≤ 2, (4 : ℝ) ≤ ‖gradf (agsgdIter S f lam x0 t)‖ ^ 2 := by
    intro t ht; rw [hgrad_norm]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · rw [hx0_coord]; norm_num
    · rw [hx1_coord]; norm_num
    · rw [hx2_coord]; norm_num
  have hS_norm : ‖S 0‖ = 1 / 10 := by rw [matrix_fin1_norm]; simp [S]
  have hSinv_norm : ‖(S 0)⁻¹‖ = 10 := by rw [matrix_fin1_norm]; simp [S]
  have hB0 : B (S0 1) (S0 0) = 1 / 200 := by
    simp only [B, S0, S, ↓reduceIte, Nat.add_one_ne_zero, zero_pow two_ne_zero, sub_zero,
      matrix_fin1_norm]
    simp [sq, Matrix.mul_apply]; norm_num
  have hB_succ : ∀ k, B (S0 (k + 2)) (S0 (k + 1)) = 0 := fun _ ↦ by simp [B, S0, S]
  have hfx0 : f x0 = 1 := by simp [f, x0]
  have hrhs2 : 4 / ((2 : ℝ) * lam) * (f x0 - fStar) +
      (2 : ℝ) ^ 2 / (2 : ℝ) * ((6 + (1 : ℝ)) / 2) ^ 3 *
        ∑ t ∈ Finset.range 2, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
      4 / ((2 : ℝ) * lam) * ∑ t ∈ Finset.range 2, B (S0 (t + 1)) (S0 t) = 479 / 250 := by
    rw [hfx0, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    change 4 / ((2 : ℝ) * lam) * (1 - fStar) +
        (2 : ℝ) ^ 2 / (2 : ℝ) * ((6 + (1 : ℝ)) / 2) ^ 3 *
          (‖S 0‖ ^ 4 * ‖(S 0)⁻¹‖ ^ 2 + ‖S 0‖ ^ 4 * ‖(S 0)⁻¹‖ ^ 2) +
        4 / ((2 : ℝ) * lam) * (B (S0 1) (S0 0) + B (S0 (0 + 2)) (S0 (0 + 1))) = 479 / 250
    rw [hS_norm, hSinv_norm, hB0, hB_succ 0]; simp only [fStar, lam]; norm_num
  have hrhs3 : 4 / ((2 : ℝ) * lam) * (f x0 - fStar) +
      (2 : ℝ) ^ 2 / (2 : ℝ) * ((6 + (1 : ℝ)) / 2) ^ 3 *
        ∑ t ∈ Finset.range 2, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 +
      4 / ((2 : ℝ) * lam) * ∑ t ∈ Finset.range 3, B (S0 (t + 1)) (S0 t) = 479 / 250 := by
    rw [Finset.sum_range_succ _ 2, hB_succ 1, add_zero, hrhs2]
  refine ⟨sq_fin1_hasLipschitzGrad, hmin, hf0, fun y ↦ by simpa [hf0] using hmin (mem_univ y),
    by norm_num, hS, hB, ?_, ?_⟩
  · rintro ⟨t, ht, hle⟩; linarith [hge4 t (by omega), hrhs2 ▸ hle]
  · rintro ⟨t, ht, hle⟩; linarith [hge4 t (Finset.mem_Icc.1 ht).2, hrhs3 ▸ hle]

/-- Intended-domain non-vacuity witness for `agsgd_convex_convergence` and
`agsgd_nonconvex_convergence` on `EuclideanSpace ℝ (Fin 2)` with `f x = (x 0) ^ 2 + (x 1) ^ 2 / 2`,
non-scalar diagonal smoothing `S = diag(1/2, 1/4)`, `lam = 1/2`, `x0 = e_0 + e_1`, and `T = 4`. -/
theorem agsgd_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2 / 2
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, x 1]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun S₁ S₂ ↦ (2 * (2 : ℝ) / 4) * (‖S₁‖ ^ 2 + ‖S₂‖ ^ 2)
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let S0 : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ if t = 0 then 0 else S
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 2 f gradf ∧ IsMinOn f univ 0 ∧
      S.IsSymm ∧ S.det ≠ 0 ∧ (1 / 2 : ℝ) * 2 ≤ 1 ∧
      (0 ≤ f (agsgdIter (fun _ ↦ S) f (1 / 2) x0 4) - f 0 ∧
        f (agsgdIter (fun _ ↦ S) f (1 / 2) x0 4) - f 0 ≤
          (2 * (1 / 2 : ℝ) * 4)⁻¹ * ‖x0 - 0‖ ^ 2 +
            (4 : ℝ)⁻¹ * ((2 * (2 : ℝ) / 4) * ∑ _t ∈ Finset.range 4, ‖S‖ ^ 2 +
              ∑ t ∈ Finset.range (4 - 1), ((t : ℝ) + 1) * B S S)) ∧
      (∃ t ∈ Finset.Icc 1 4, ‖gradf (agsgdIter (fun _ ↦ S) f (1 / 2) x0 t)‖ ^ 2 ≤
        4 / ((4 : ℝ) * (1 / 2 : ℝ)) * (f x0 - 0) +
          2 ^ 2 / (4 : ℝ) * ((6 + (2 : ℝ)) / 2) ^ 3 *
            ∑ _t ∈ Finset.range 4, ‖S‖ ^ 4 * ‖S⁻¹‖ ^ 2 +
          4 / ((4 : ℝ) * (1 / 2 : ℝ)) * ∑ t ∈ Finset.range 4, B (S0 (t + 1)) (S0 t)) := by
  intro f gradf S B x0 S0
  have hconv : ConvexOn ℝ univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [f, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    linarith [sq_coord_le (u := x 0) (v := y 0) ha hb hab,
      sq_coord_le (u := x 1) (v := y 1) ha hb hab]⟩
  have hsmooth : TauCeti.HasLipschitzGrad 2 f gradf := by
    refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
      have hd1 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2).const_mul (2⁻¹ : ℝ)
      have hfg : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y) ^ 2 +
            2⁻¹ * (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y) ^ 2) =ᶠ[𝓝 x] f :=
        Eventually.of_forall fun y ↦ by simp only [f, div_eq_inv_mul]; rfl
      refine ((hd0.add hd1).congr_of_eventuallyEq hfg.symm).congr_fderiv ?_
      ext v; simp [gradf, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring
    · have hsq : ‖gradf x - gradf y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [gradf, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (x 1 - y 1)]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hmin : IsMinOn f univ 0 := fun x _ ↦ by
    change 0 ^ 2 + 0 ^ 2 / 2 ≤ x 0 ^ 2 + x 1 ^ 2 / 2; norm_num; positivity
  have hSdet : S.det ≠ 0 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hB : ∀ s t x, |gaussianSmooth (S0 s) f x - gaussianSmooth (S0 t) f x| ≤ B (S0 s) (S0 t) :=
    fun s t x ↦ by
      have hs := abs_gaussianSmooth_sub_le hsmooth (S0 s) x
      have ht := abs_gaussianSmooth_sub_le hsmooth (S0 t) x
      calc |gaussianSmooth (S0 s) f x - gaussianSmooth (S0 t) f x|
          ≤ |gaussianSmooth (S0 s) f x - f x| + |gaussianSmooth (S0 t) f x - f x| := by
            rw [← sub_sub_sub_cancel_right (gaussianSmooth (S0 s) f x) (gaussianSmooth (S0 t) f x)
              (f x)]
            exact (abs_sub _ _).trans (by rw [abs_sub_comm])
        _ ≤ (2 * (2 : ℝ) / 4) * ‖S0 s‖ ^ 2 + (2 * (2 : ℝ) / 4) * ‖S0 t‖ ^ 2 :=
            add_le_add (hs.trans_eq (by simp)) (ht.trans_eq (by simp))
        _ = B (S0 s) (S0 t) := by dsimp only [B]; ring
  have hconv_res := agsgd_convex_convergence hconv hsmooth hmin (fun _ ↦ S)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) * 2 ≤ 1) x0
    (B := B) (fun _ _ x ↦ hB 1 1 x) (by norm_num : 0 < 4)
  have hf0_eq : f 0 = 0 := by simp [f]
  have hnc_res := agsgd_nonconvex_convergence hsmooth (fun y ↦ by simpa using hmin (mem_univ y))
    (fun _ ↦ S) (fun _ ↦ hSdet) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) * 2 ≤ 1) x0 hB (by norm_num : 0 < 4)
  rw [hf0_eq] at hnc_res
  exact ⟨hconv, hsmooth, hmin, Matrix.isSymm_diagonal _, hSdet, by norm_num, hconv_res, hnc_res⟩

end AGSGD

end Papers.arxiv_2411_11747

end
