/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Joseph Outmezguine, Noam Levi,
   "Decoupled Weight Decay for Any $p$ Norm", arXiv:2404.10824 (v1),
   https://arxiv.org/abs/2404.10824v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for $p$-Norm Weight Decay ($p$WD)

This module defines the mathematical objects of Outmezguine and Levi,
*Decoupled Weight Decay for Any $p$ Norm* (`arXiv:2404.10824v1`): the $L_p$ regularizer, the
biconvex auxiliary-variable regularizer, the optimal auxiliary weight map, the one-dimensional and
coordinatewise $p$-norm weight decay ($p$WD) update steps and iterative schedule, the multi-$p$
elastic weight decay extension, and the one-dimensional benchmark objective.

## Main declarations

* `Papers.arxiv_2404_10824.lpRegularizer1D`, `Papers.arxiv_2404_10824.lpRegularizer`:
  one-dimensional and finite-dimensional $L_p$ regularizers `(\lambda_p / p) \sum_i |w_i|^p`.
* `Papers.arxiv_2404_10824.biconvexKernel`, `Papers.arxiv_2404_10824.biconvexRegularizer1D`,
  `Papers.arxiv_2404_10824.biconvexRegularizer`: the auxiliary-variable regularizer
  `(\lambda_p / 2) \sum_i (s_i w_i^2 + ((2 - p) / p) s_i^{p / (p - 2)})`.
* `Papers.arxiv_2404_10824.optimalAuxWeight1D`, `Papers.arxiv_2404_10824.optimalAuxWeight`:
  the optimal auxiliary weight `|w_i|^{p - 2}`.
* `Papers.arxiv_2404_10824.pwdStep1D`, `Papers.arxiv_2404_10824.pwdStep`,
  `Papers.arxiv_2404_10824.pwdIter`: one-dimensional and vector $p$WD updates and iterates.
* `Papers.arxiv_2404_10824.elasticPwdStep1D`, `Papers.arxiv_2404_10824.multiPwdStep1D`:
  elastic and general multi-$p$ weight decay updates.
* `Papers.arxiv_2404_10824.toyLoss`, `Papers.arxiv_2404_10824.toyDirectGDStep`:
  the one-dimensional regularized quadratic objective and its direct gradient descent step.

## Source correspondence

Read against `Main_ICML.tex` (`arXiv:2404.10824v1`):

* Section 3, Equations `\eqref{eq:reg_dual}` and `\eqref{eq:g}`:
  `lpRegularizer`, `biconvexKernel`, `biconvexRegularizer`.
* Section 4.1, Equations `\eqref{eq:s_opt}` and `\eqref{eq:proximal}`:
  `optimalAuxWeight`, `pwdStep1D`, `pwdStep`.
* Section 4.2, Equations `\eqref{eq:toy_loss}` and `\eqref{eq:grad}`:
  `toyLoss`, `toyDirectGDStep`.
* Section 4.3, Algorithm `\ref{alg:pwd}`: `pwdIter`.
* Section 5, Equations `\eqref{eq:elastic}` and
  `\eqref{eq:elastic_general}`: `elasticPwdStep1D`, `multiPwdStep1D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10824

/-! ### Regularizers and biconvex auxiliary lift -/

/-- One-dimensional $L_p$ penalty term `(\lambda_p / p) |w|^p`. -/
noncomputable def lpRegularizer1D (p lambdaP w : ℝ) : ℝ :=
  (lambdaP / p) * |w| ^ p

/-- Defining equation for `lpRegularizer1D`. -/
theorem lpRegularizer1D_def (p lambdaP w : ℝ) :
    lpRegularizer1D p lambdaP w = (lambdaP / p) * |w| ^ p := by rfl

/-- At `w = 0` with `p ≠ 0`, `lpRegularizer1D p lambdaP 0 = 0`. -/
@[simp] theorem lpRegularizer1D_zero {p : ℝ} (hp : p ≠ 0) (lambdaP : ℝ) :
    lpRegularizer1D p lambdaP 0 = 0 := by
  simp [lpRegularizer1D_def, Real.zero_rpow hp]

/-- Symmetry `lpRegularizer1D p lambdaP (-w) = lpRegularizer1D p lambdaP w`. -/
@[simp] theorem lpRegularizer1D_neg (p lambdaP w : ℝ) :
    lpRegularizer1D p lambdaP (-w) = lpRegularizer1D p lambdaP w := by
  simp [lpRegularizer1D_def]

/-- Nonnegativity of `lpRegularizer1D` for `0 < p` and `0 ≤ lambdaP`. -/
theorem lpRegularizer1D_nonneg {p lambdaP : ℝ} (hp : 0 < p) (hlam : 0 ≤ lambdaP) (w : ℝ) :
    0 ≤ lpRegularizer1D p lambdaP w := by
  rw [lpRegularizer1D_def]
  exact mul_nonneg (div_nonneg hlam hp.le) (Real.rpow_nonneg (abs_nonneg w) p)

/-- Finite-dimensional $L_p$ regularizer `R_p(w) = (\lambda_p / p) \sum_i |w_i|^p` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lpRegularizer {n : ℕ} (p lambdaP : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, lpRegularizer1D p lambdaP (w.ofLp i)

/-- Defining equation for `lpRegularizer`. -/
theorem lpRegularizer_def {n : ℕ} (p lambdaP : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    lpRegularizer p lambdaP w = ∑ i : Fin n, lpRegularizer1D p lambdaP (w.ofLp i) := by rfl

/-- At `w = 0` with `p ≠ 0`, `lpRegularizer p lambdaP 0 = 0`. -/
@[simp] theorem lpRegularizer_zero {n : ℕ} {p : ℝ} (hp : p ≠ 0) (lambdaP : ℝ) :
    lpRegularizer p lambdaP (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [lpRegularizer_def, hp]

/-- Nonnegativity of `lpRegularizer` for `0 < p` and `0 ≤ lambdaP`. -/
theorem lpRegularizer_nonneg {n : ℕ} {p lambdaP : ℝ} (hp : 0 < p) (hlam : 0 ≤ lambdaP)
    (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ lpRegularizer p lambdaP w := by
  rw [lpRegularizer_def]
  exact Finset.sum_nonneg fun i _ ↦ lpRegularizer1D_nonneg hp hlam (w.ofLp i)

/-- Auxiliary convex kernel `K_p(s) = ((2 - p) / p) s^{p / (p - 2)}` for `s > 0` and `p ≠ 2`. -/
noncomputable def biconvexKernel (p s : ℝ) : ℝ :=
  ((2 - p) / p) * s ^ (p / (p - 2))

/-- Defining equation for `biconvexKernel`. -/
theorem biconvexKernel_def (p s : ℝ) :
    biconvexKernel p s = ((2 - p) / p) * s ^ (p / (p - 2)) := by rfl

/-- One-dimensional biconvex regularizer `(\lambda_p / 2) (s w^2 + K_p(s))`. -/
noncomputable def biconvexRegularizer1D (p lambdaP w s : ℝ) : ℝ :=
  (lambdaP / 2) * (s * w ^ 2 + biconvexKernel p s)

/-- Defining equation for `biconvexRegularizer1D`. -/
theorem biconvexRegularizer1D_def (p lambdaP w s : ℝ) :
    biconvexRegularizer1D p lambdaP w s = (lambdaP / 2) * (s * w ^ 2 + biconvexKernel p s) := by rfl

/-- Finite-dimensional biconvex regularizer
`R_p(w, s) = (\lambda_p / 2) \sum_i (s_i w_i^2 + K_p(s_i))` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def biconvexRegularizer {n : ℕ} (p lambdaP : ℝ)
    (w s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, biconvexRegularizer1D p lambdaP (w.ofLp i) (s.ofLp i)

/-- Defining equation for `biconvexRegularizer`. -/
theorem biconvexRegularizer_def {n : ℕ} (p lambdaP : ℝ) (w s : EuclideanSpace ℝ (Fin n)) :
    biconvexRegularizer p lambdaP w s =
      ∑ i : Fin n, biconvexRegularizer1D p lambdaP (w.ofLp i) (s.ofLp i) := by rfl

/-- One-dimensional optimal auxiliary weight `s_*(w) = |w|^{p - 2}`. -/
noncomputable def optimalAuxWeight1D (p w : ℝ) : ℝ :=
  |w| ^ (p - 2)

/-- Defining equation for `optimalAuxWeight1D`. -/
theorem optimalAuxWeight1D_def (p w : ℝ) :
    optimalAuxWeight1D p w = |w| ^ (p - 2) := by rfl

/-- Coordinatewise optimal auxiliary weight vector `\hat{s}_p(w)_i = |w_i|^{p - 2}`. -/
noncomputable def optimalAuxWeight {n : ℕ} (p : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ optimalAuxWeight1D p (w.ofLp i))

/-- Coordinate evaluation of `optimalAuxWeight`. -/
@[simp] theorem optimalAuxWeight_apply {n : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (optimalAuxWeight p w).ofLp i = optimalAuxWeight1D p (w.ofLp i) := by rfl

/-! ### The $p$WD step, Algorithm 1 iterates, and multi-$p$ elastic weight decay -/

/-- One-dimensional $p$-norm weight decay ($p$WD) step
`(|w|^{2 - p} / (|w|^{2 - p} + \alpha \lambda_p)) (w - \alpha \delta w)`. -/
noncomputable def pwdStep1D (p alpha lambdaP w dw : ℝ) : ℝ :=
  (|w| ^ (2 - p) / (|w| ^ (2 - p) + alpha * lambdaP)) * (w - alpha * dw)

/-- Defining equation for `pwdStep1D`. -/
theorem pwdStep1D_def (p alpha lambdaP w dw : ℝ) :
    pwdStep1D p alpha lambdaP w dw =
      (|w| ^ (2 - p) / (|w| ^ (2 - p) + alpha * lambdaP)) * (w - alpha * dw) := by rfl

/-- At `w = 0` with `p < 2`, `pwdStep1D p alpha lambdaP 0 dw = 0`. -/
@[simp] theorem pwdStep1D_zero {p : ℝ} (hp : p < 2) (alpha lambdaP dw : ℝ) :
    pwdStep1D p alpha lambdaP 0 dw = 0 := by
  have h2p : 2 - p ≠ 0 := sub_ne_zero.2 hp.ne'
  simp [pwdStep1D_def, Real.zero_rpow h2p]

/-- For `p = 2`, `pwdStep1D 2 alpha lambdaP w dw` reduces to standard decoupled $L_2$ weight decay
`(w - \alpha \delta w) / (1 + \alpha \lambda_2)`. -/
theorem pwdStep1D_two (alpha lambdaP w dw : ℝ) :
    pwdStep1D 2 alpha lambdaP w dw = (w - alpha * dw) / (1 + alpha * lambdaP) := by
  rw [pwdStep1D_def, sub_self, Real.rpow_zero]
  ring

/-- Coordinatewise $p$WD step on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def pwdStep {n : ℕ} (p alpha lambdaP : ℝ)
    (w dw : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ pwdStep1D p alpha lambdaP (w.ofLp i) (dw.ofLp i))

/-- Coordinate evaluation of `pwdStep`. -/
@[simp] theorem pwdStep_apply {n : ℕ} (p alpha lambdaP : ℝ)
    (w dw : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (pwdStep p alpha lambdaP w dw).ofLp i =
      pwdStep1D p alpha lambdaP (w.ofLp i) (dw.ofLp i) := by rfl

/-- At `w = 0` with `p < 2`, `pwdStep p alpha lambdaP 0 dw = 0`. -/
@[simp] theorem pwdStep_zero {n : ℕ} {p : ℝ} (hp : p < 2) (alpha lambdaP : ℝ)
    (dw : EuclideanSpace ℝ (Fin n)) :
    pwdStep p alpha lambdaP 0 dw = 0 := by
  ext i
  simp [hp]

/-- Gradient-based $p$WD iterate sequence (Algorithm 1) given an optimizer direction oracle
`optUpdate : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` and schedule multiplier
`sched : ℕ → ℝ` (indexed so step `t + 1` uses `optUpdate (t + 1) w_t` and `sched (t + 1)`). -/
noncomputable def pwdIter {n : ℕ} (p alpha lambdaP : ℝ)
    (optUpdate : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (sched : ℕ → ℝ) (w0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => w0
  | t + 1 =>
    let wPrev := pwdIter p alpha lambdaP optUpdate sched w0 t
    pwdStep p (sched (t + 1) * alpha) lambdaP wPrev (optUpdate (t + 1) wPrev)

/-- Initial iterate `pwdIter ... w0 0 = w0`. -/
@[simp] theorem pwdIter_zero {n : ℕ} (p alpha lambdaP : ℝ)
    (optUpdate : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (sched : ℕ → ℝ) (w0 : EuclideanSpace ℝ (Fin n)) :
    pwdIter p alpha lambdaP optUpdate sched w0 0 = w0 := by rfl

/-- Recursive step `pwdIter ... w0 (t + 1)`. -/
@[simp] theorem pwdIter_succ {n : ℕ} (p alpha lambdaP : ℝ)
    (optUpdate : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (sched : ℕ → ℝ) (w0 : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    pwdIter p alpha lambdaP optUpdate sched w0 (t + 1) =
      pwdStep p (sched (t + 1) * alpha) lambdaP
        (pwdIter p alpha lambdaP optUpdate sched w0 t)
        (optUpdate (t + 1) (pwdIter p alpha lambdaP optUpdate sched w0 t)) := by rfl

/-- Elastic net weight decay step combining $L_1$ and $L_2$ penalties:
`(w - \alpha \delta w) / (1 + \alpha (\lambda_1 |w|^{-1} + \lambda_2))`. -/
noncomputable def elasticPwdStep1D (alpha lambda1 lambda2 w dw : ℝ) : ℝ :=
  (w - alpha * dw) / (1 + alpha * (lambda1 * |w| ^ (-1 : ℝ) + lambda2))

/-- Defining equation for `elasticPwdStep1D`. -/
theorem elasticPwdStep1D_def (alpha lambda1 lambda2 w dw : ℝ) :
    elasticPwdStep1D alpha lambda1 lambda2 w dw =
      (w - alpha * dw) / (1 + alpha * (lambda1 * |w| ^ (-1 : ℝ) + lambda2)) := by rfl

/-- General multi-$p$ elastic weight decay step over a finite index set `ι` of exponents `p_k`
and weights `\lambda_k`:
`(w - \alpha \delta w) / (1 + \alpha \sum_{k \in s} \lambda_k |w|^{p_k - 2})`. -/
noncomputable def multiPwdStep1D {ι : Type*} (s : Finset ι) (p lambda : ι → ℝ)
    (alpha w dw : ℝ) : ℝ :=
  (w - alpha * dw) / (1 + alpha * ∑ k ∈ s, lambda k * |w| ^ (p k - 2))

/-- Defining equation for `multiPwdStep1D`. -/
theorem multiPwdStep1D_def {ι : Type*} (s : Finset ι) (p lambda : ι → ℝ)
    (alpha w dw : ℝ) :
    multiPwdStep1D s p lambda alpha w dw =
      (w - alpha * dw) / (1 + alpha * ∑ k ∈ s, lambda k * |w| ^ (p k - 2)) := by rfl

/-! ### One-dimensional benchmark objective -/

/-- One-dimensional regularized quadratic toy loss
`\mathcal{L}(w) = (1 / 2) (w - 1)^2 + (\lambda_p / p) |w|^p`. -/
noncomputable def toyLoss (p lambdaP w : ℝ) : ℝ :=
  (1 / 2) * (w - 1) ^ 2 + lpRegularizer1D p lambdaP w

/-- Defining equation for `toyLoss`. -/
theorem toyLoss_def (p lambdaP w : ℝ) :
    toyLoss p lambdaP w = (1 / 2) * (w - 1) ^ 2 + lpRegularizer1D p lambdaP w := by rfl

/-- Value `toyLoss p lambdaP 0 = 1 / 2` for `p ≠ 0`. -/
@[simp] theorem toyLoss_zero {p : ℝ} (hp : p ≠ 0) (lambdaP : ℝ) :
    toyLoss p lambdaP 0 = 1 / 2 := by
  simp [toyLoss_def, hp]

/-- Value `toyLoss p lambdaP 1 = lambdaP / p`. -/
@[simp] theorem toyLoss_one (p lambdaP : ℝ) :
    toyLoss p lambdaP 1 = lambdaP / p := by
  simp [toyLoss_def, lpRegularizer1D_def]

/-- Direct gradient descent step for `toyLoss`:
`w_{t+1} = w_t - \alpha (w_t (1 + \lambda_p |w_t|^{p - 2}) - 1)`. -/
noncomputable def toyDirectGDStep (p alpha lambdaP w : ℝ) : ℝ :=
  w - alpha * (w * (1 + lambdaP * |w| ^ (p - 2)) - 1)

/-- Defining equation for `toyDirectGDStep`. -/
theorem toyDirectGDStep_def (p alpha lambdaP w : ℝ) :
    toyDirectGDStep p alpha lambdaP w =
      w - alpha * (w * (1 + lambdaP * |w| ^ (p - 2)) - 1) := by rfl

end Papers.arxiv_2404_10824
