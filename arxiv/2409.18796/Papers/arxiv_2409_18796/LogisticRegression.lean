module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Nicola
   Bastianello, Karl H. Johansson, Viktoria Fodor, "Hierarchical Federated ADMM",
   arXiv:2409.18796 (v1), https://arxiv.org/abs/2409.18796v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_18796/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logistic Regression Objective and Experimental Parameters

This module formalizes Section VII ("Experimental Results") of `arXiv:2409.18796v1` in Lean with
standard axioms. Each client $k \in \mathcal{V}^c$ in cluster $c$ solves an $\ell_2$-regularized
binary logistic regression problem over a real Hilbert space $E$ with local objective
$$
  f_{kc}(\mathbf{w})
  = \frac{1}{D_{kc}} \sum_{j=1}^{D_{kc}}
      \left(\ln\left(1 + e^{\langle \mathbf{a}_{kc}^j, \mathbf{w}\rangle}\right)
        - b_{kc}^j \langle \mathbf{a}_{kc}^j, \mathbf{w}\rangle\right)
    + \frac{\lambda}{2} \|\mathbf{w}\|^2,
$$
where $(\mathbf{a}_{kc}^j, b_{kc}^j \in \{0, 1\})$ is the $j$-th sample in $\mathcal{D}_{kc}$ of
size $D_{kc}$ and $\lambda = 0.001 > 0$ is the regularization penalty parameter.

We verify that $f_{kc}$ is continuous, has a closed epigraph, is convex for $\lambda \ge 0$, and
is $\lambda$-strongly convex (hence strictly convex) for $\lambda > 0$, confirming that the
experimental objective satisfies the closed, proper, and convex assumptions required by the
convergence theory in Section VI. We also derive the exact Fréchet gradient of both the sample
loss and the regularized client objective on any real Hilbert space, prove the first-order strong
convexity subgradient inequality and gradient strong monotonicity, and record the benchmark
hyperparameters from Table I.

## Main declarations

* `Papers.arxiv_2409_18796.logOneAddExp`: the 1D logistic log-partition function
  $t \mapsto \ln(1 + e^t)$, together with its positivity, derivative, and convexity.
* `Papers.arxiv_2409_18796.logisticSigmoid`: the logistic sigmoid function
  $t \mapsto e^t / (1 + e^t) = 1 / (1 + e^{-t})$, its derivative $\sigma(t)(1 - \sigma(t))$, and
  its strict monotonicity.
* `Papers.arxiv_2409_18796.logisticSampleLoss`: the single-sample logistic loss
  $\mathbf{w} \mapsto \ln(1 + e^{\langle \mathbf{a}, \mathbf{w}\rangle})
  - b \langle \mathbf{a}, \mathbf{w}\rangle$ on a real inner product space $E$.
* `Papers.arxiv_2409_18796.logisticClientObj`: the client $\ell_2$-regularized empirical logistic
  regression objective $f_{kc}(\mathbf{w})$ and its decomposition into sample-wise regularized
  terms.
* `Papers.arxiv_2409_18796.isClosed_epigraph_logisticClientObj`,
  `Papers.arxiv_2409_18796.convexOn_logisticClientObj`,
  `Papers.arxiv_2409_18796.strongConvexOn_logisticClientObj`,
  `Papers.arxiv_2409_18796.strictConvexOn_logisticClientObj`: closedness of the epigraph,
  convexity, and $\lambda$-strong convexity of the client objective.
* `Papers.arxiv_2409_18796.hasGradientAt_logisticSampleLoss`,
  `Papers.arxiv_2409_18796.gradient_logisticSampleLoss`,
  `Papers.arxiv_2409_18796.hasGradientAt_logisticClientObj`,
  `Papers.arxiv_2409_18796.gradient_logisticClientObj`: Fréchet gradients of the sample and
  client objectives on a complete real inner product space.
* `Papers.arxiv_2409_18796.logisticClientObj_sub_gradient_inner_ge_half_lam_norm_sq`: first-order
  $\lambda$-strong convexity inequality for `logisticClientObj`.
* `Papers.arxiv_2409_18796.table1NumClusters`,
  `Papers.arxiv_2409_18796.table1ClientsPerCluster`,
  `Papers.arxiv_2409_18796.table1LearningRate`,
  `Papers.arxiv_2409_18796.table1ClusterPenalty`,
  `Papers.arxiv_2409_18796.table1ClientPenalty`,
  `Papers.arxiv_2409_18796.table1IntraSetIters`,
  `Papers.arxiv_2409_18796.table1RegPenalty`: benchmark parameters and consistency identities.

## Source correspondence

* Section VII, Equation (25) (lines 483–487): `logisticSampleLoss`, `logisticClientObj`,
  `logisticClientObj_eq_sum_regularized_sample`.
* Section VI Proposition 1 & Section VII Equation (25) (lines 473–475, 483–487):
  `isClosed_epigraph_logisticClientObj`, `convexOn_logisticClientObj`,
  `strongConvexOn_logisticClientObj`, `hasGradientAt_logisticClientObj`,
  `logisticClientObj_sub_gradient_inner_ge_half_lam_norm_sq`.
* Section VII, Table I and experimental setup (lines 487, 491, 496–511):
  `table1NumClusters`, `table1ClientsPerCluster`, `table1LearningRate`, `table1ClusterPenalty`,
  `table1ClientPenalty`, `table1IntraSetIters`, `table1RegPenalty`, `table1Parameters_pos`,
  `table1TotalClients_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_18796

open Real Set Finset InnerProductSpace
open scoped RealInnerProductSpace Gradient

/-! ### 1D Logistic Log-Partition Function and Sigmoid -/

/-- The 1D logistic log-partition (softplus) function $t \mapsto \ln(1 + e^t)$. -/
noncomputable def logOneAddExp (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp t)

/-- Definitional unfolding of `logOneAddExp`. -/
theorem logOneAddExp_def (t : ℝ) : logOneAddExp t = Real.log (1 + Real.exp t) :=
  rfl

private theorem one_add_exp_pos (t : ℝ) : 0 < 1 + Real.exp t := by
  positivity

private theorem one_lt_one_add_exp (t : ℝ) : 1 < 1 + Real.exp t :=
  lt_add_of_pos_right 1 (Real.exp_pos t)

/-- The logistic log-partition function is strictly positive everywhere on $\mathbb{R}$. -/
theorem logOneAddExp_pos (t : ℝ) : 0 < logOneAddExp t :=
  Real.log_pos (one_lt_one_add_exp t)

/-- The logistic log-partition function is nonnegative everywhere on $\mathbb{R}$. -/
theorem logOneAddExp_nonneg (t : ℝ) : 0 ≤ logOneAddExp t :=
  (logOneAddExp_pos t).le

/-- At $t = 0$, the logistic log-partition function evaluates to $\ln 2$. -/
@[simp]
theorem logOneAddExp_zero : logOneAddExp 0 = Real.log 2 := by
  simp [logOneAddExp, one_add_one_eq_two]

/-- Symmetry identity $\ln(1 + e^t) - t = \ln(1 + e^{-t})$. -/
theorem logOneAddExp_sub_self (t : ℝ) : logOneAddExp t - t = logOneAddExp (-t) := by
  have h1 : 0 < 1 + Real.exp t := one_add_exp_pos t
  have h2 : 0 < Real.exp t := Real.exp_pos t
  calc
    logOneAddExp t - t = Real.log (1 + Real.exp t) - Real.log (Real.exp t) := by
      rw [logOneAddExp, Real.log_exp]
    _ = Real.log ((1 + Real.exp t) / Real.exp t) := (Real.log_div h1.ne' h2.ne').symm
    _ = logOneAddExp (-t) := by
      rw [logOneAddExp, add_div, div_self h2.ne', Real.exp_neg, one_div, add_comm]

/-- The logistic sigmoid function $\sigma(t) = e^t / (1 + e^t)$. -/
noncomputable def logisticSigmoid (t : ℝ) : ℝ :=
  Real.exp t / (1 + Real.exp t)

/-- Definitional unfolding of `logisticSigmoid`. -/
theorem logisticSigmoid_def (t : ℝ) : logisticSigmoid t = Real.exp t / (1 + Real.exp t) :=
  rfl

/-- The logistic sigmoid is strictly positive for all $t \in \mathbb{R}$. -/
theorem logisticSigmoid_pos (t : ℝ) : 0 < logisticSigmoid t :=
  div_pos (Real.exp_pos t) (one_add_exp_pos t)

/-- The logistic sigmoid is nonnegative for all $t \in \mathbb{R}$. -/
theorem logisticSigmoid_nonneg (t : ℝ) : 0 ≤ logisticSigmoid t :=
  (logisticSigmoid_pos t).le

/-- The logistic sigmoid is strictly bounded above by $1$ for all $t \in \mathbb{R}$. -/
theorem logisticSigmoid_lt_one (t : ℝ) : logisticSigmoid t < 1 := by
  rw [logisticSigmoid, div_lt_one (one_add_exp_pos t)]
  linarith

/-- The logistic sigmoid is bounded above by $1$ for all $t \in \mathbb{R}$. -/
theorem logisticSigmoid_le_one (t : ℝ) : logisticSigmoid t ≤ 1 :=
  (logisticSigmoid_lt_one t).le

/-- Complementary identity $1 - \sigma(t) = 1 / (1 + e^t)$. -/
theorem one_sub_logisticSigmoid (t : ℝ) : 1 - logisticSigmoid t = 1 / (1 + Real.exp t) := by
  have h : 1 + Real.exp t ≠ 0 := (one_add_exp_pos t).ne'
  rw [logisticSigmoid, one_sub_div h]
  ring_nf

/-- For all $t \in \mathbb{R}$, $0 < 1 - \sigma(t)$. -/
theorem one_sub_logisticSigmoid_pos (t : ℝ) : 0 < 1 - logisticSigmoid t :=
  sub_pos.mpr (logisticSigmoid_lt_one t)

/-- At $t = 0$, the logistic sigmoid evaluates to $1 / 2$. -/
@[simp]
theorem logisticSigmoid_zero : logisticSigmoid 0 = 1 / 2 := by
  norm_num [logisticSigmoid]

/-- Equivalent reciprocal form $\sigma(t) = 1 / (1 + e^{-t})$ of the logistic sigmoid. -/
theorem logisticSigmoid_eq_inv (t : ℝ) : logisticSigmoid t = 1 / (1 + Real.exp (-t)) := by
  have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [logisticSigmoid, Real.exp_neg, ← one_div]
  have h1 : 1 + 1 / Real.exp t = (Real.exp t + 1) / Real.exp t := by
    rw [one_add_div hexp]
  rw [h1, one_div_div, add_comm]

/-- Reflection identity $\sigma(-t) = 1 - \sigma(t)$. -/
theorem logisticSigmoid_neg (t : ℝ) : logisticSigmoid (-t) = 1 - logisticSigmoid t := by
  rw [logisticSigmoid_eq_inv (-t), neg_neg, one_sub_logisticSigmoid]

/-- The derivative of `logOneAddExp` at $t$ is `logisticSigmoid t`. -/
theorem hasDerivAt_logOneAddExp (t : ℝ) : HasDerivAt logOneAddExp (logisticSigmoid t) t := by
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  exact hinner.log (one_add_exp_pos t).ne'

/-- Pointwise derivative formula $\frac{d}{dt}\ln(1 + e^t) = \sigma(t)$. -/
@[simp]
theorem deriv_logOneAddExp (t : ℝ) : deriv logOneAddExp t = logisticSigmoid t :=
  (hasDerivAt_logOneAddExp t).deriv

/-- `logOneAddExp` is differentiable on all of $\mathbb{R}$. -/
theorem differentiable_logOneAddExp : Differentiable ℝ logOneAddExp :=
  fun t ↦ (hasDerivAt_logOneAddExp t).differentiableAt

/-- `logOneAddExp` is continuous on all of $\mathbb{R}$. -/
theorem continuous_logOneAddExp : Continuous logOneAddExp :=
  differentiable_logOneAddExp.continuous

/-- The derivative of `logisticSigmoid` at $t$ is $\sigma(t)(1 - \sigma(t))$. -/
theorem hasDerivAt_logisticSigmoid (t : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid t * (1 - logisticSigmoid t)) t := by
  have hexp : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  have hpos : 1 + Real.exp t ≠ 0 := (one_add_exp_pos t).ne'
  have hdiv :
      HasDerivAt logisticSigmoid
        ((Real.exp t * (1 + Real.exp t) - Real.exp t * Real.exp t) / (1 + Real.exp t) ^ 2) t :=
    hexp.div hden hpos
  have heq :
      (Real.exp t * (1 + Real.exp t) - Real.exp t * Real.exp t) / (1 + Real.exp t) ^ 2 =
        logisticSigmoid t * (1 - logisticSigmoid t) := by
    rw [one_sub_logisticSigmoid, logisticSigmoid]
    field_simp [hpos]
    ring
  rwa [heq] at hdiv

/-- Pointwise derivative formula $\sigma'(t) = \sigma(t)(1 - \sigma(t))$. -/
@[simp]
theorem deriv_logisticSigmoid (t : ℝ) :
    deriv logisticSigmoid t = logisticSigmoid t * (1 - logisticSigmoid t) :=
  (hasDerivAt_logisticSigmoid t).deriv

/-- The derivative of the logistic sigmoid is strictly positive everywhere on $\mathbb{R}$. -/
theorem deriv_logisticSigmoid_pos (t : ℝ) : 0 < deriv logisticSigmoid t := by
  rw [deriv_logisticSigmoid]
  exact mul_pos (logisticSigmoid_pos t) (one_sub_logisticSigmoid_pos t)

/-- `logisticSigmoid` is differentiable on all of $\mathbb{R}$. -/
theorem differentiable_logisticSigmoid : Differentiable ℝ logisticSigmoid :=
  fun t ↦ (hasDerivAt_logisticSigmoid t).differentiableAt

/-- `logisticSigmoid` is continuous on all of $\mathbb{R}$. -/
theorem continuous_logisticSigmoid : Continuous logisticSigmoid :=
  differentiable_logisticSigmoid.continuous

/-- The logistic sigmoid is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_logisticSigmoid : StrictMono logisticSigmoid :=
  strictMono_of_deriv_pos deriv_logisticSigmoid_pos

/-- The logistic sigmoid is monotone increasing on $\mathbb{R}$. -/
theorem monotone_logisticSigmoid : Monotone logisticSigmoid :=
  strictMono_logisticSigmoid.monotone

/-- `logOneAddExp` is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_logOneAddExp : StrictConvexOn ℝ Set.univ logOneAddExp := by
  apply StrictMono.strictConvexOn_univ_of_deriv continuous_logOneAddExp
  have hderiv : deriv logOneAddExp = logisticSigmoid := funext deriv_logOneAddExp
  rw [hderiv]
  exact strictMono_logisticSigmoid

/-- `logOneAddExp` is convex on $\mathbb{R}$. -/
theorem convexOn_logOneAddExp : ConvexOn ℝ Set.univ logOneAddExp :=
  strictConvexOn_logOneAddExp.convexOn

/-- First-order supporting-hyperplane inequality for `logOneAddExp`:
$\sigma(s)(t - s) \le \ln(1 + e^t) - \ln(1 + e^s)$ for all $s, t \in \mathbb{R}$. -/
theorem logOneAddExp_sub_ge_mul_sub (s t : ℝ) :
    logisticSigmoid s * (t - s) ≤ logOneAddExp t - logOneAddExp s := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hslope :=
      convexOn_logOneAddExp.le_slope_of_hasDerivAt (mem_univ s) (mem_univ t) hst
        (hasDerivAt_logOneAddExp s)
    rw [slope_def_field] at hslope
    exact (le_div_iff₀ (sub_pos.mpr hst)).mp hslope
  · simp
  · have hslope :=
      convexOn_logOneAddExp.slope_le_of_hasDerivAt (mem_univ t) (mem_univ s) hts
        (hasDerivAt_logOneAddExp s)
    rw [slope_def_field] at hslope
    have hmul := (div_le_iff₀ (sub_pos.mpr hts)).mp hslope
    linarith

/-! ### Sample and Client Logistic Regression Objectives -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-sample binary logistic loss on a real inner product space $E$:
for feature vector $\mathbf{a} \in E$, label $b \in \mathbb{R}$, and weight vector
$\mathbf{w} \in E$,
$$
  \ell(\mathbf{a}, b; \mathbf{w})
  = \ln\left(1 + e^{\langle \mathbf{a}, \mathbf{w}\rangle}\right)
    - b \langle \mathbf{a}, \mathbf{w}\rangle.
$$ -/
noncomputable def logisticSampleLoss (a : E) (b : ℝ) (w : E) : ℝ :=
  Real.log (1 + Real.exp ⟪a, w⟫_ℝ) - b * ⟪a, w⟫_ℝ

/-- Definitional unfolding of `logisticSampleLoss`. -/
theorem logisticSampleLoss_def (a : E) (b : ℝ) (w : E) :
    logisticSampleLoss a b w = Real.log (1 + Real.exp ⟪a, w⟫_ℝ) - b * ⟪a, w⟫_ℝ :=
  rfl

/-- Representation of `logisticSampleLoss` in terms of `logOneAddExp`. -/
theorem logisticSampleLoss_eq_logOneAddExp_sub (a : E) (b : ℝ) (w : E) :
    logisticSampleLoss a b w = logOneAddExp ⟪a, w⟫_ℝ - b * ⟪a, w⟫_ℝ :=
  rfl

/-- At zero weight $\mathbf{w} = 0$, the single-sample logistic loss equals $\ln 2$. -/
@[simp]
theorem logisticSampleLoss_zero_weight (a : E) (b : ℝ) :
    logisticSampleLoss a b 0 = Real.log 2 := by
  simp [logisticSampleLoss, one_add_one_eq_two]

/-- For a zero feature vector $\mathbf{a} = 0$, the single-sample logistic loss equals $\ln 2$. -/
@[simp]
theorem logisticSampleLoss_zero_feature (b : ℝ) (w : E) :
    logisticSampleLoss (0 : E) b w = Real.log 2 := by
  simp [logisticSampleLoss, one_add_one_eq_two]

/-- For negative class label $b = 0$, the sample loss reduces to
$\ln(1 + e^{\langle \mathbf{a}, \mathbf{w}\rangle})$. -/
@[simp]
theorem logisticSampleLoss_label_zero (a w : E) :
    logisticSampleLoss a 0 w = logOneAddExp ⟪a, w⟫_ℝ := by
  simp [logisticSampleLoss_eq_logOneAddExp_sub]

/-- For positive class label $b = 1$, the sample loss reduces to
$\ln(1 + e^{-\langle \mathbf{a}, \mathbf{w}\rangle})$. -/
theorem logisticSampleLoss_label_one (a w : E) :
    logisticSampleLoss a 1 w = logOneAddExp (-⟪a, w⟫_ℝ) := by
  rw [logisticSampleLoss_eq_logOneAddExp_sub, one_mul, logOneAddExp_sub_self]

/-- For any binary label $b \in \{0, 1\}$, the single-sample logistic loss is strictly positive
for all feature and weight vectors. -/
theorem logisticSampleLoss_pos_of_binary (a w : E) {b : ℝ} (hb : b = 0 ∨ b = 1) :
    0 < logisticSampleLoss a b w := by
  rcases hb with rfl | rfl
  · rw [logisticSampleLoss_label_zero]
    exact logOneAddExp_pos _
  · rw [logisticSampleLoss_label_one]
    exact logOneAddExp_pos _

/-- Client $\ell_2$-regularized empirical logistic regression objective for a local dataset of
size $d = D_{kc}$ with feature vectors $a : \mathrm{Fin}\, d \to E$, binary labels
$b : \mathrm{Fin}\, d \to \mathbb{R}$, and penalty parameter $\lambda \in \mathbb{R}$:
$$
  f_{kc}(\mathbf{w})
  = \frac{1}{d} \sum_{j=0}^{d-1}
      \left(\ln\left(1 + e^{\langle \mathbf{a}^j, \mathbf{w}\rangle}\right)
        - b^j \langle \mathbf{a}^j, \mathbf{w}\rangle\right)
    + \frac{\lambda}{2} \|\mathbf{w}\|^2.
$$ -/
noncomputable def logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ)
    (w : E) : ℝ :=
  (1 / (d : ℝ)) * ∑ j : Fin d, logisticSampleLoss (a j) (b j) w + (lam / 2) * ‖w‖ ^ 2

/-- Definitional unfolding of `logisticClientObj`. -/
theorem logisticClientObj_def (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ) (w : E) :
    logisticClientObj d a b lam w =
      (1 / (d : ℝ)) * ∑ j : Fin d, logisticSampleLoss (a j) (b j) w + (lam / 2) * ‖w‖ ^ 2 :=
  rfl

/-- Subtracting the $\ell_2$ regularizer from `logisticClientObj` recovers the unregularized
empirical logistic loss. -/
theorem logisticClientObj_sub_reg (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ) (w : E) :
    logisticClientObj d a b lam w - (lam / 2) * ‖w‖ ^ 2 =
      (1 / (d : ℝ)) * ∑ j : Fin d, logisticSampleLoss (a j) (b j) w :=
  add_sub_cancel_right _ _

/-- At zero regularization $\lambda = 0$, `logisticClientObj` equals the empirical average of
the sample logistic losses. -/
@[simp]
theorem logisticClientObj_zero_reg (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (w : E) :
    logisticClientObj d a b 0 w =
      (1 / (d : ℝ)) * ∑ j : Fin d, logisticSampleLoss (a j) (b j) w := by
  simp [logisticClientObj]

/-- At zero weight $\mathbf{w} = 0$ and positive dataset size $d > 0$, the client logistic
regression objective evaluates to $\ln 2$. -/
@[simp]
theorem logisticClientObj_zero_weight {d : ℕ} (hd : 0 < d) (a : Fin d → E) (b : Fin d → ℝ)
    (lam : ℝ) : logisticClientObj d a b lam 0 = Real.log 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp [logisticClientObj, hd_ne]

/-- When $d > 0$, the client objective decomposes as the empirical average of the sample-wise
regularized losses $\ell(\mathbf{a}^j, b^j; \mathbf{w}) + \frac{\lambda}{2}\|\mathbf{w}\|^2$. -/
theorem logisticClientObj_eq_sum_regularized_sample {d : ℕ} (hd : 0 < d) (a : Fin d → E)
    (b : Fin d → ℝ) (lam : ℝ) (w : E) :
    logisticClientObj d a b lam w =
      (1 / (d : ℝ)) * ∑ j : Fin d, (logisticSampleLoss (a j) (b j) w + (lam / 2) * ‖w‖ ^ 2) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [logisticClientObj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc, one_div_mul_cancel hd_ne, one_mul]

/-- Under binary labels $b^j \in \{0, 1\}$, $d > 0$, and $\lambda \ge 0$, the client logistic
regression objective is strictly positive everywhere on $E$ (and in particular proper and bounded
below). -/
theorem logisticClientObj_pos_of_binary {d : ℕ} (hd : 0 < d) (a : Fin d → E) (b : Fin d → ℝ)
    (hb : ∀ j : Fin d, b j = 0 ∨ b j = 1) {lam : ℝ} (hlam : 0 ≤ lam) (w : E) :
    0 < logisticClientObj d a b lam w := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hsum : 0 < ∑ j : Fin d, logisticSampleLoss (a j) (b j) w :=
    Finset.sum_pos (fun j _ ↦ logisticSampleLoss_pos_of_binary (a j) w (hb j)) Finset.univ_nonempty
  have hd_pos : 0 < (1 / (d : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have hreg : 0 ≤ (lam / 2) * ‖w‖ ^ 2 := by positivity
  exact add_pos_of_pos_of_nonneg (mul_pos hd_pos hsum) hreg

/-! ### Continuity, Closed Epigraph, Convexity, and Strong Convexity -/

/-- The single-sample logistic loss is continuous on $E$. -/
theorem continuous_logisticSampleLoss (a : E) (b : ℝ) :
    Continuous (logisticSampleLoss a b) := by
  unfold logisticSampleLoss
  have hinner : Continuous (fun w : E ↦ ⟪a, w⟫_ℝ) := continuous_const.inner continuous_id
  exact (continuous_logOneAddExp.comp hinner).sub (continuous_const.mul hinner)

/-- The client regularized logistic regression objective is continuous on $E$. -/
theorem continuous_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ) :
    Continuous (logisticClientObj d a b lam) := by
  unfold logisticClientObj
  refine (continuous_const.mul ?_).add (continuous_const.mul (continuous_norm.pow 2))
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
  · simpa using (continuous_const : Continuous fun _ : E ↦ (0 : ℝ))
  · intro j s hjs hs
    simp only [Finset.sum_insert hjs]
    exact (continuous_logisticSampleLoss (a j) (b j)).add hs

/-- The epigraph of `logisticSampleLoss` is closed in $E \times \mathbb{R}$. -/
theorem isClosed_epigraph_logisticSampleLoss (a : E) (b : ℝ) :
    IsClosed {p : E × ℝ | logisticSampleLoss a b p.1 ≤ p.2} :=
  isClosed_le ((continuous_logisticSampleLoss a b).comp continuous_fst) continuous_snd

/-- The epigraph of `logisticClientObj` is closed in $E \times \mathbb{R}$, confirming the
closedness hypothesis required by the convergence analysis in Section VI. -/
theorem isClosed_epigraph_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ) :
    IsClosed {p : E × ℝ | logisticClientObj d a b lam p.1 ≤ p.2} :=
  isClosed_le ((continuous_logisticClientObj d a b lam).comp continuous_fst) continuous_snd

/-- Every sublevel set $\{w \in E \mid f_{kc}(w) \le c\}$ of `logisticClientObj` is closed. -/
theorem isClosed_sublevel_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ)
    (c : ℝ) : IsClosed {w : E | logisticClientObj d a b lam w ≤ c} :=
  isClosed_le (continuous_logisticClientObj d a b lam) continuous_const

/-- The single-sample logistic loss is convex on $E$. -/
theorem convexOn_logisticSampleLoss (a : E) (b : ℝ) :
    ConvexOn ℝ Set.univ (logisticSampleLoss a b) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hab ↦ ?_⟩
  have hlog :
      logOneAddExp (α * ⟪a, u⟫_ℝ + β * ⟪a, v⟫_ℝ) ≤
        α * logOneAddExp ⟪a, u⟫_ℝ + β * logOneAddExp ⟪a, v⟫_ℝ :=
    convexOn_logOneAddExp.2 (mem_univ _) (mem_univ _) hα hβ hab
  simp only [logisticSampleLoss_eq_logOneAddExp_sub, inner_add_right, real_inner_smul_right,
    smul_eq_mul]
  linarith

/-- The unregularized empirical logistic loss is convex on $E$. -/
theorem convexOn_empiricalLogisticLoss (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) :
    ConvexOn ℝ Set.univ
      (fun w : E ↦ (1 / (d : ℝ)) * ∑ j : Fin d, logisticSampleLoss (a j) (b j) w) := by
  have hsum :
      ConvexOn ℝ Set.univ (fun w : E ↦ ∑ j : Fin d, logisticSampleLoss (a j) (b j) w) := by
    refine ⟨convex_univ, fun u _ v _ α β hα hβ hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (convexOn_logisticSampleLoss (a j) (b j)).2 (mem_univ u) (mem_univ v) hα hβ hab
  exact hsum.smul (by positivity : 0 ≤ (1 / (d : ℝ)))

/-- Affine combination identity for the scaled squared norm
$\mathbf{w} \mapsto \frac{\lambda}{2}\|\mathbf{w}\|^2$:
for all $\mathbf{u}, \mathbf{v} \in E$ and $\alpha, \beta \in \mathbb{R}$ with $\alpha + \beta = 1$,
$$
  \alpha \left(\frac{\lambda}{2}\|\mathbf{u}\|^2\right)
    + \beta \left(\frac{\lambda}{2}\|\mathbf{v}\|^2\right)
    - \frac{\lambda}{2}\|\alpha \mathbf{u} + \beta \mathbf{v}\|^2
  = \alpha \beta \frac{\lambda}{2}\|\mathbf{u} - \mathbf{v}\|^2.
$$ -/
theorem half_lam_norm_sq_combo_sub (lam : ℝ) (u v : E) {α β : ℝ} (hab : α + β = 1) :
    α * ((lam / 2) * ‖u‖ ^ 2) + β * ((lam / 2) * ‖v‖ ^ 2) -
        (lam / 2) * ‖α • u + β • v‖ ^ 2 =
      α * β * (lam / 2) * ‖u - v‖ ^ 2 := by
  have hadd :
      ‖α • u + β • v‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + 2 * α * β * ⟪u, v⟫_ℝ + β ^ 2 * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  rw [hadd, hsub]
  obtain rfl := eq_sub_of_add_eq hab
  ring

/-- The half squared norm $\mathbf{w} \mapsto \frac{1}{2}\|\mathbf{w}\|^2$ is convex on $E$. -/
theorem convexOn_half_norm_sq :
    ConvexOn ℝ Set.univ (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hid := half_lam_norm_sq_combo_sub (1 : ℝ) u v hab
  have hnonneg : 0 ≤ α * β * (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by positivity
  linarith

/-- For any $\lambda \ge 0$, the client logistic regression objective `logisticClientObj` is
convex on $E$. -/
theorem convexOn_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : ConvexOn ℝ Set.univ (logisticClientObj d a b lam) := by
  have hreg : ConvexOn ℝ Set.univ (fun w : E ↦ (lam / 2) * ‖w‖ ^ 2) := by
    have heq :
        (fun w : E ↦ (lam / 2) * ‖w‖ ^ 2) = fun w : E ↦ lam * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := by
      ext w
      ring
    rw [heq]
    exact convexOn_half_norm_sq.smul hlam
  exact (convexOn_empiricalLogisticLoss d a b).add hreg

/-- For $\lambda \ge 0$, the epigraph of `logisticClientObj` is a convex subset of
$E \times \mathbb{R}$. -/
theorem convex_epigraph_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : Convex ℝ {p : E × ℝ | logisticClientObj d a b lam p.1 ≤ p.2} := by
  intro p hp q hq α β hα hβ hab
  change logisticClientObj d a b lam p.1 ≤ p.2 at hp
  change logisticClientObj d a b lam q.1 ≤ q.2 at hq
  change logisticClientObj d a b lam (α • p.1 + β • q.1) ≤ α * p.2 + β * q.2
  have hconv := (convexOn_logisticClientObj d a b hlam).2 (mem_univ p.1) (mem_univ q.1) hα hβ hab
  simp only [smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left hp hα, mul_le_mul_of_nonneg_left hq hβ]

/-- The client logistic regression objective `logisticClientObj d a b lam` is $\lambda$-strongly
convex on $E$ in the sense of `StrongConvexOn`. -/
theorem strongConvexOn_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ) :
    StrongConvexOn Set.univ lam (logisticClientObj d a b lam) := by
  rw [strongConvexOn_iff_convex]
  have heq :
      (fun w : E ↦ logisticClientObj d a b lam w - lam / 2 * ‖w‖ ^ 2) =
        fun w : E ↦ (1 / (d : ℝ)) * ∑ j : Fin d, logisticSampleLoss (a j) (b j) w := by
    ext w
    exact logisticClientObj_sub_reg d a b lam w
  rw [heq]
  exact convexOn_empiricalLogisticLoss d a b

/-- Explicit $\lambda$-strong convexity inequality for `logisticClientObj`:
for all $\mathbf{u}, \mathbf{v} \in E$ and $\alpha, \beta \ge 0$ with $\alpha + \beta = 1$,
$$
  f_{kc}(\alpha \mathbf{u} + \beta \mathbf{v})
    + \alpha \beta \frac{\lambda}{2} \|\mathbf{u} - \mathbf{v}\|^2
  \le \alpha f_{kc}(\mathbf{u}) + \beta f_{kc}(\mathbf{v}).
$$ -/
theorem logisticClientObj_combo_add_sq_le (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ)
    (u v : E) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    logisticClientObj d a b lam (α • u + β • v) + α * β * (lam / 2) * ‖u - v‖ ^ 2 ≤
      α * logisticClientObj d a b lam u + β * logisticClientObj d a b lam v := by
  have hsc :=
    (strongConvexOn_logisticClientObj d a b lam).2 (mem_univ u) (mem_univ v) hα hβ hab
  simp only [smul_eq_mul] at hsc
  linarith

/-- For any positive regularization penalty $\lambda > 0$, the client logistic regression
objective is strictly convex on $E$. -/
theorem strictConvexOn_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) {lam : ℝ}
    (hlam : 0 < lam) : StrictConvexOn ℝ Set.univ (logisticClientObj d a b lam) :=
  (strongConvexOn_logisticClientObj d a b lam).strictConvexOn hlam

/-- When $\lambda > 0$, any two global minimizers of `logisticClientObj` on $E$ coincide. -/
theorem eq_of_isMinOn_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) {lam : ℝ}
    (hlam : 0 < lam) {u v : E}
    (hu : IsMinOn (logisticClientObj d a b lam) Set.univ u)
    (hv : IsMinOn (logisticClientObj d a b lam) Set.univ v) : u = v := by
  by_contra huv
  have hmid :=
    (strictConvexOn_logisticClientObj d a b hlam).2 (mem_univ u) (mem_univ v) huv
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle : logisticClientObj d a b lam u ≤
      logisticClientObj d a b lam ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) :=
    hu (mem_univ _)
  have hvu : logisticClientObj d a b lam v ≤ logisticClientObj d a b lam u :=
    hv (mem_univ u)
  simp only [smul_eq_mul] at hmid
  linarith

/-- Exact Bregman-divergence identity for the $\ell_2$ penalty $\frac{\lambda}{2}\|\mathbf{w}\|^2$:
for all $\mathbf{u}, \mathbf{v} \in E$,
$$
  \frac{\lambda}{2}\|\mathbf{v}\|^2 - \frac{\lambda}{2}\|\mathbf{u}\|^2
    - \langle \lambda \mathbf{u}, \mathbf{v} - \mathbf{u}\rangle
  = \frac{\lambda}{2}\|\mathbf{v} - \mathbf{u}\|^2.
$$ -/
theorem half_lam_norm_sq_sub_gradient_inner (lam : ℝ) (u v : E) :
    (lam / 2) * ‖v‖ ^ 2 - (lam / 2) * ‖u‖ ^ 2 - ⟪lam • u, v - u⟫_ℝ =
      (lam / 2) * ‖v - u‖ ^ 2 := by
  rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm u v]
  ring

/-! ### Fréchet Gradient Calculus for Logistic Regression -/

section GradientCalculus

variable [CompleteSpace E]

private theorem toDual_real_smul (c : ℝ) (x : E) :
    toDual ℝ E (c • x) = c • toDual ℝ E x := by
  ext v
  simp [toDual_apply_apply]

private theorem hasGradientAt_add {f g : E → ℝ} {f' g' : E} {w : E}
    (hf : HasGradientAt f f' w) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun v : E ↦ f v + g v) (f' + g') w := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private theorem hasGradientAt_sub {f g : E → ℝ} {f' g' : E} {w : E}
    (hf : HasGradientAt f f' w) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun v : E ↦ f v - g v) (f' - g') w := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

private theorem hasGradientAt_const_mul {f : E → ℝ} {f' : E} {w : E} (c : ℝ)
    (hf : HasGradientAt f f' w) :
    HasGradientAt (fun v : E ↦ c * f v) (c • f') w := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_real_smul]
  exact hf.hasFDerivAt.const_mul c

private theorem hasGradientAt_comp_left {φ : ℝ → ℝ} {g : E → ℝ} {φ' : ℝ} {g' : E} {w : E}
    (hφ : HasDerivAt φ φ' (g w)) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun v : E ↦ φ (g v)) (φ' • g') w := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_real_smul]
  exact hφ.comp_hasFDerivAt w hg.hasFDerivAt

private theorem hasGradientAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    {f' : ι → E} {w : E} (hf : ∀ j ∈ s, HasGradientAt (f j) (f' j) w) :
    HasGradientAt (fun v : E ↦ ∑ j ∈ s, f j v) (∑ j ∈ s, f' j) w := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun j hj ↦ (hf j hj).hasFDerivAt

/-- The Fréchet gradient of the linear functional
$\mathbf{w} \mapsto \langle \mathbf{a}, \mathbf{w}\rangle$ at $\mathbf{w}$ is $\mathbf{a}$. -/
theorem hasGradientAt_inner_const_left (a w : E) :
    HasGradientAt (fun v : E ↦ ⟪a, v⟫_ℝ) a w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (toDual ℝ E a).hasFDerivAt

/-- The Fréchet gradient of the squared norm $\mathbf{w} \mapsto \|\mathbf{w}\|^2$ at $\mathbf{w}$
is $2\mathbf{w}$. -/
theorem hasGradientAt_norm_sq (w : E) :
    HasGradientAt (fun v : E ↦ ‖v‖ ^ 2) ((2 : ℝ) • w) w := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_real_smul]
  convert (hasStrictFDerivAt_norm_sq w).hasFDerivAt using 1
  ext v
  simp [two_smul]

/-- The Fréchet gradient of the $\ell_2$ penalty
$\mathbf{w} \mapsto \frac{\lambda}{2}\|\mathbf{w}\|^2$ at $\mathbf{w}$ is $\lambda \mathbf{w}$. -/
theorem hasGradientAt_half_lam_norm_sq (lam : ℝ) (w : E) :
    HasGradientAt (fun v : E ↦ (lam / 2) * ‖v‖ ^ 2) (lam • w) w := by
  have h := hasGradientAt_const_mul (lam / 2) (hasGradientAt_norm_sq w)
  rwa [smul_smul, div_mul_cancel₀ _ two_ne_zero] at h

/-- The Fréchet gradient of the single-sample logistic loss `logisticSampleLoss a b` at
$\mathbf{w} \in E$ is $(\sigma(\langle \mathbf{a}, \mathbf{w}\rangle) - b)\mathbf{a}$. -/
theorem hasGradientAt_logisticSampleLoss (a : E) (b : ℝ) (w : E) :
    HasGradientAt (logisticSampleLoss a b) ((logisticSigmoid ⟪a, w⟫_ℝ - b) • a) w := by
  have h1 : HasGradientAt (fun v : E ↦ logOneAddExp ⟪a, v⟫_ℝ) (logisticSigmoid ⟪a, w⟫_ℝ • a) w :=
    hasGradientAt_comp_left (hasDerivAt_logOneAddExp ⟪a, w⟫_ℝ) (hasGradientAt_inner_const_left a w)
  have h2 : HasGradientAt (fun v : E ↦ b * ⟪a, v⟫_ℝ) (b • a) w :=
    hasGradientAt_const_mul b (hasGradientAt_inner_const_left a w)
  have hsub := hasGradientAt_sub h1 h2
  rwa [← sub_smul] at hsub

/-- Formula for the Fréchet `gradient` of `logisticSampleLoss a b` at $\mathbf{w}$. -/
@[simp]
theorem gradient_logisticSampleLoss (a : E) (b : ℝ) (w : E) :
    gradient (logisticSampleLoss a b) w = (logisticSigmoid ⟪a, w⟫_ℝ - b) • a :=
  (hasGradientAt_logisticSampleLoss a b w).gradient

/-- `logisticSampleLoss a b` is Fréchet differentiable on $E$. -/
theorem differentiable_logisticSampleLoss (a : E) (b : ℝ) :
    Differentiable ℝ (logisticSampleLoss a b) :=
  fun w ↦ (hasGradientAt_logisticSampleLoss a b w).differentiableAt

/-- The Fréchet gradient of the client regularized logistic regression objective
`logisticClientObj d a b lam` at $\mathbf{w} \in E$ is
$$
  \nabla f_{kc}(\mathbf{w})
  = \frac{1}{d} \sum_{j=0}^{d-1}
      \left(\sigma(\langle \mathbf{a}^j, \mathbf{w}\rangle) - b^j\right) \mathbf{a}^j
    + \lambda \mathbf{w}.
$$ -/
theorem hasGradientAt_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ)
    (w : E) :
    HasGradientAt (logisticClientObj d a b lam)
      ((1 / (d : ℝ)) • ∑ j : Fin d, (logisticSigmoid ⟪a j, w⟫_ℝ - b j) • a j + lam • w) w := by
  have hsum :
      HasGradientAt (fun v : E ↦ ∑ j : Fin d, logisticSampleLoss (a j) (b j) v)
        (∑ j : Fin d, (logisticSigmoid ⟪a j, w⟫_ℝ - b j) • a j) w :=
    hasGradientAt_finset_sum Finset.univ fun j _ ↦ hasGradientAt_logisticSampleLoss (a j) (b j) w
  have hemp := hasGradientAt_const_mul (1 / (d : ℝ)) hsum
  exact hasGradientAt_add hemp (hasGradientAt_half_lam_norm_sq lam w)

/-- Formula for the Fréchet `gradient` of `logisticClientObj d a b lam` at $\mathbf{w}$. -/
@[simp]
theorem gradient_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ) (w : E) :
    gradient (logisticClientObj d a b lam) w =
      (1 / (d : ℝ)) • ∑ j : Fin d, (logisticSigmoid ⟪a j, w⟫_ℝ - b j) • a j + lam • w :=
  (hasGradientAt_logisticClientObj d a b lam w).gradient

/-- `logisticClientObj d a b lam` is Fréchet differentiable on $E$. -/
theorem differentiable_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) (lam : ℝ) :
    Differentiable ℝ (logisticClientObj d a b lam) :=
  fun w ↦ (hasGradientAt_logisticClientObj d a b lam w).differentiableAt

/-- First-order convexity inequality for `logisticSampleLoss`:
for all $\mathbf{u}, \mathbf{v} \in E$,
$$
  0 \le \ell(\mathbf{a}, b; \mathbf{v}) - \ell(\mathbf{a}, b; \mathbf{u})
    - \langle \nabla \ell(\mathbf{a}, b; \mathbf{u}), \mathbf{v} - \mathbf{u}\rangle.
$$ -/
theorem logisticSampleLoss_sub_gradient_inner_nonneg (a : E) (b : ℝ) (u v : E) :
    0 ≤ logisticSampleLoss a b v - logisticSampleLoss a b u -
          ⟪gradient (logisticSampleLoss a b) u, v - u⟫_ℝ := by
  have h1d := logOneAddExp_sub_ge_mul_sub ⟪a, u⟫_ℝ ⟪a, v⟫_ℝ
  rw [gradient_logisticSampleLoss, real_inner_smul_left, inner_sub_right,
    logisticSampleLoss_eq_logOneAddExp_sub, logisticSampleLoss_eq_logOneAddExp_sub]
  linarith

/-- First-order $\lambda$-strong convexity inequality for `logisticClientObj`:
for all $\mathbf{u}, \mathbf{v} \in E$,
$$
  f_{kc}(\mathbf{v}) - f_{kc}(\mathbf{u})
    - \langle \nabla f_{kc}(\mathbf{u}), \mathbf{v} - \mathbf{u}\rangle
  \ge \frac{\lambda}{2} \|\mathbf{v} - \mathbf{u}\|^2.
$$ -/
theorem logisticClientObj_sub_gradient_inner_ge_half_lam_norm_sq (d : ℕ) (a : Fin d → E)
    (b : Fin d → ℝ) (lam : ℝ) (u v : E) :
    logisticClientObj d a b lam v - logisticClientObj d a b lam u -
        ⟪gradient (logisticClientObj d a b lam) u, v - u⟫_ℝ ≥
      (lam / 2) * ‖v - u‖ ^ 2 := by
  have hemp :
      0 ≤ (1 / (d : ℝ)) *
            ∑ j : Fin d,
              (logisticSampleLoss (a j) (b j) v - logisticSampleLoss (a j) (b j) u -
                ⟪gradient (logisticSampleLoss (a j) (b j)) u, v - u⟫_ℝ) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact logisticSampleLoss_sub_gradient_inner_nonneg (a j) (b j) u v
  have hsum_inner :
      ⟪(1 / (d : ℝ)) • ∑ j : Fin d, (logisticSigmoid ⟪a j, u⟫_ℝ - b j) • a j, v - u⟫_ℝ =
        (1 / (d : ℝ)) *
          ∑ j : Fin d, ⟪gradient (logisticSampleLoss (a j) (b j)) u, v - u⟫_ℝ := by
    rw [real_inner_smul_left, sum_inner]
    simp only [gradient_logisticSampleLoss]
  have hreg := half_lam_norm_sq_sub_gradient_inner lam u v
  rw [logisticClientObj_def, logisticClientObj_def, gradient_logisticClientObj, inner_add_left,
    hsum_inner]
  simp only [Finset.sum_sub_distrib] at hemp
  linarith

/-- For $\lambda \ge 0$, `logisticClientObj` satisfies the first-order convexity inequality
$f_{kc}(\mathbf{v}) - f_{kc}(\mathbf{u})
- \langle \nabla f_{kc}(\mathbf{u}), \mathbf{v} - \mathbf{u}\rangle \ge 0$. -/
theorem logisticClientObj_sub_gradient_inner_nonneg (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (u v : E) :
    0 ≤ logisticClientObj d a b lam v - logisticClientObj d a b lam u -
          ⟪gradient (logisticClientObj d a b lam) u, v - u⟫_ℝ := by
  have hge := logisticClientObj_sub_gradient_inner_ge_half_lam_norm_sq d a b lam u v
  have hnonneg : 0 ≤ (lam / 2) * ‖v - u‖ ^ 2 := by positivity
  linarith

/-- Any stationary point $\nabla f_{kc}(\mathbf{u}) = 0$ of `logisticClientObj` with $\lambda \ge 0$
is a global minimizer on $E$. -/
theorem isMinOn_of_gradient_logisticClientObj_eq_zero (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : E}
    (hu : gradient (logisticClientObj d a b lam) u = 0) :
    IsMinOn (logisticClientObj d a b lam) Set.univ u := by
  intro v _
  have h := logisticClientObj_sub_gradient_inner_nonneg d a b hlam u v
  rw [hu, inner_zero_left, sub_zero, sub_nonneg] at h
  exact h

/-- Monotonicity of the gradient of `logisticSampleLoss`:
$\langle \nabla \ell(\mathbf{a}, b; \mathbf{v}) - \nabla \ell(\mathbf{a}, b; \mathbf{u}),
\mathbf{v} - \mathbf{u}\rangle \ge 0$. -/
theorem inner_gradient_logisticSampleLoss_sub_nonneg (a : E) (b : ℝ) (u v : E) :
    0 ≤ ⟪gradient (logisticSampleLoss a b) v - gradient (logisticSampleLoss a b) u, v - u⟫_ℝ := by
  have h1 := logisticSampleLoss_sub_gradient_inner_nonneg a b u v
  have h2 := logisticSampleLoss_sub_gradient_inner_nonneg a b v u
  have hrev :
      ⟪gradient (logisticSampleLoss a b) v, u - v⟫_ℝ =
        -⟪gradient (logisticSampleLoss a b) v, v - u⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]
  linarith

/-- $\lambda$-strong monotonicity of the gradient of `logisticClientObj`:
for all $\mathbf{u}, \mathbf{v} \in E$,
$$
  \langle \nabla f_{kc}(\mathbf{v}) - \nabla f_{kc}(\mathbf{u}), \mathbf{v} - \mathbf{u}\rangle
  \ge \lambda \|\mathbf{v} - \mathbf{u}\|^2.
$$ -/
theorem inner_gradient_logisticClientObj_sub_ge_lam_norm_sq (d : ℕ) (a : Fin d → E)
    (b : Fin d → ℝ) (lam : ℝ) (u v : E) :
    ⟪gradient (logisticClientObj d a b lam) v - gradient (logisticClientObj d a b lam) u,
        v - u⟫_ℝ ≥
      lam * ‖v - u‖ ^ 2 := by
  have h1 := logisticClientObj_sub_gradient_inner_ge_half_lam_norm_sq d a b lam u v
  have h2 := logisticClientObj_sub_gradient_inner_ge_half_lam_norm_sq d a b lam v u
  have hnorm : ‖u - v‖ = ‖v - u‖ := norm_sub_rev u v
  rw [hnorm] at h2
  have hrev :
      ⟪gradient (logisticClientObj d a b lam) v, u - v⟫_ℝ =
        -⟪gradient (logisticClientObj d a b lam) v, v - u⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]
  linarith

/-- The derivative of `logisticSigmoid` is bounded above by $1 / 4$ everywhere on $\mathbb{R}$. -/
theorem deriv_logisticSigmoid_le_quarter (t : ℝ) :
    deriv logisticSigmoid t ≤ 1 / 4 := by
  rw [deriv_logisticSigmoid]
  nlinarith [sq_nonneg (logisticSigmoid t - 1 / 2)]

/-- The logistic sigmoid function is $(1 / 4)$-Lipschitz on $\mathbb{R}$. -/
theorem abs_logisticSigmoid_sub_le (s t : ℝ) :
    |logisticSigmoid t - logisticSigmoid s| ≤ (1 / 4 : ℝ) * |t - s| := by
  have hbound : ∀ x : ℝ, ‖deriv logisticSigmoid x‖ ≤ (1 / 4 : ℝ) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (deriv_logisticSigmoid_pos x)]
    exact deriv_logisticSigmoid_le_quarter x
  simpa [Real.dist_eq] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ differentiable_logisticSigmoid x)
      (fun x _ ↦ hbound x) convex_univ (mem_univ s) (mem_univ t)

/-- The single-sample logistic loss has $(\|\mathbf{a}\|^2 / 4)$-Lipschitz Fréchet gradient. -/
theorem hasLipschitzGrad_logisticSampleLoss (a : E) (b : ℝ) :
    TauCeti.HasLipschitzGrad (‖a‖ ^ 2 / 4) (logisticSampleLoss a b)
      (gradient (logisticSampleLoss a b)) := by
  refine ⟨by positivity, fun w ↦ ?_, fun u v ↦ ?_⟩
  · have hgrad := (hasGradientAt_logisticSampleLoss a b w).hasFDerivAt
    rw [gradient_logisticSampleLoss]
    convert hgrad using 1
    ext x
    simp [toDual_apply_apply]
  · rw [gradient_logisticSampleLoss, gradient_logisticSampleLoss, ← sub_smul, norm_smul,
      Real.norm_eq_abs]
    have hsub : logisticSigmoid ⟪a, u⟫_ℝ - b - (logisticSigmoid ⟪a, v⟫_ℝ - b) =
        logisticSigmoid ⟪a, u⟫_ℝ - logisticSigmoid ⟪a, v⟫_ℝ := by ring
    rw [hsub]
    have h1 := abs_logisticSigmoid_sub_le ⟪a, v⟫_ℝ ⟪a, u⟫_ℝ
    have h2 : |⟪a, u⟫_ℝ - ⟪a, v⟫_ℝ| ≤ ‖a‖ * ‖u - v‖ := by
      rw [← inner_sub_right]
      exact abs_real_inner_le_norm a (u - v)
    calc
      |logisticSigmoid ⟪a, u⟫_ℝ - logisticSigmoid ⟪a, v⟫_ℝ| * ‖a‖
          ≤ ((1 / 4 : ℝ) * |⟪a, u⟫_ℝ - ⟪a, v⟫_ℝ|) * ‖a‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg a)
      _ ≤ ((1 / 4 : ℝ) * (‖a‖ * ‖u - v‖)) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg a)
      _ = (‖a‖ ^ 2 / 4) * ‖u - v‖ := by ring

/-- The client $\ell_2$-regularized empirical logistic regression objective has
$\bigl(\frac{1}{4d}\sum_{j=1}^{d}\|\mathbf{a}^j\|^2 + \lambda\bigr)$-Lipschitz Fréchet gradient
whenever $\lambda \ge 0$. -/
theorem hasLipschitzGrad_logisticClientObj (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    TauCeti.HasLipschitzGrad ((1 / (4 * (d : ℝ))) * (∑ j : Fin d, ‖a j‖ ^ 2) + lam)
      (logisticClientObj d a b lam) (gradient (logisticClientObj d a b lam)) := by
  have hsum_nonneg : 0 ≤ ∑ j : Fin d, ‖a j‖ ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine ⟨by positivity, fun w ↦ ?_, fun u v ↦ ?_⟩
  · have hgrad := (hasGradientAt_logisticClientObj d a b lam w).hasFDerivAt
    rw [gradient_logisticClientObj]
    convert hgrad using 1
    ext x
    simp [toDual_apply_apply]
  · rw [gradient_logisticClientObj, gradient_logisticClientObj]
    have hdiff :
        ((1 / (d : ℝ)) • ∑ j : Fin d, (logisticSigmoid ⟪a j, u⟫_ℝ - b j) • a j + lam • u) -
          ((1 / (d : ℝ)) • ∑ j : Fin d, (logisticSigmoid ⟪a j, v⟫_ℝ - b j) • a j + lam • v) =
        (1 / (d : ℝ)) •
            ∑ j : Fin d, (gradient (logisticSampleLoss (a j) (b j)) u -
              gradient (logisticSampleLoss (a j) (b j)) v) +
          lam • (u - v) := by
      simp only [gradient_logisticSampleLoss, Finset.sum_sub_distrib, smul_sub]
      abel
    rw [hdiff]
    have hsum_le :
        ‖∑ j : Fin d, (gradient (logisticSampleLoss (a j) (b j)) u -
            gradient (logisticSampleLoss (a j) (b j)) v)‖ ≤
          ∑ j : Fin d, (‖a j‖ ^ 2 / 4) * ‖u - v‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact (hasLipschitzGrad_logisticSampleLoss (a j) (b j)).lipschitz u v
    calc
      ‖(1 / (d : ℝ)) •
            ∑ j : Fin d, (gradient (logisticSampleLoss (a j) (b j)) u -
              gradient (logisticSampleLoss (a j) (b j)) v) +
          lam • (u - v)‖
          ≤ ‖(1 / (d : ℝ)) •
              ∑ j : Fin d, (gradient (logisticSampleLoss (a j) (b j)) u -
                gradient (logisticSampleLoss (a j) (b j)) v)‖ + ‖lam • (u - v)‖ :=
        norm_add_le _ _
      _ = (1 / (d : ℝ)) *
            ‖∑ j : Fin d, (gradient (logisticSampleLoss (a j) (b j)) u -
              gradient (logisticSampleLoss (a j) (b j)) v)‖ + lam * ‖u - v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlam]
      _ ≤ (1 / (d : ℝ)) * (∑ j : Fin d, (‖a j‖ ^ 2 / 4) * ‖u - v‖) + lam * ‖u - v‖ := by
        gcongr
      _ = ((1 / (4 * (d : ℝ))) * (∑ j : Fin d, ‖a j‖ ^ 2) + lam) * ‖u - v‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        ring

/-- Under a uniform feature norm bound $\|\mathbf{a}^j\| \le R$, $d > 0$, and $\lambda \ge 0$,
`logisticClientObj` has $(R^2 / 4 + \lambda)$-Lipschitz Fréchet gradient. -/
theorem hasLipschitzGrad_logisticClientObj_of_norm_le {d : ℕ} (hd : 0 < d) (a : Fin d → E)
    (b : Fin d → ℝ) {lam R : ℝ} (hlam : 0 ≤ lam) (ha : ∀ j : Fin d, ‖a j‖ ≤ R) :
    TauCeti.HasLipschitzGrad (R ^ 2 / 4 + lam) (logisticClientObj d a b lam)
      (gradient (logisticClientObj d a b lam)) := by
  refine (hasLipschitzGrad_logisticClientObj d a b hlam).mono ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsum : ∑ j : Fin d, ‖a j‖ ^ 2 ≤ (d : ℝ) * R ^ 2 := by
    calc
      ∑ j : Fin d, ‖a j‖ ^ 2 ≤ ∑ _j : Fin d, R ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (ha j) 2
      _ = (d : ℝ) * R ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 :
      (1 / (4 * (d : ℝ))) * (∑ j : Fin d, ‖a j‖ ^ 2) ≤ (1 / (4 * (d : ℝ))) * ((d : ℝ) * R ^ 2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have h2 : (1 / (4 * (d : ℝ))) * ((d : ℝ) * R ^ 2) = R ^ 2 / 4 := by
    field_simp [hd_pos.ne']
  linarith

end GradientCalculus

/-! ### Benchmark Hyperparameters and Experimental Setup -/

/-- Default number of clusters $C = 5$ in the experimental benchmark. -/
def table1NumClusters : ℕ := 5

/-- Definitional expansion of `table1NumClusters`. -/
theorem table1NumClusters_def : table1NumClusters = 5 := rfl

/-- Default number of clients per cluster $N_c = 30$ for all $c$ in the experimental benchmark. -/
def table1ClientsPerCluster : ℕ := 30

/-- Definitional expansion of `table1ClientsPerCluster`. -/
theorem table1ClientsPerCluster_def : table1ClientsPerCluster = 30 := rfl

/-- Gradient-descent learning rate $\mu = 0.01$ in the experimental benchmark. -/
noncomputable def table1LearningRate : ℝ := 0.01

/-- Definitional expansion of `table1LearningRate`. -/
theorem table1LearningRate_def : table1LearningRate = 0.01 := rfl

/-- Top-layer cluster ADMM penalty parameter $\sigma_c = 0.1$ for all $c$ in the experimental
benchmark. -/
noncomputable def table1ClusterPenalty : ℝ := 0.1

/-- Definitional expansion of `table1ClusterPenalty`. -/
theorem table1ClusterPenalty_def : table1ClusterPenalty = 0.1 := rfl

/-- Lower-layer client ADMM penalty parameter $\sigma_{kc} = 0.1$ for all $k, c$ in the
experimental benchmark. -/
noncomputable def table1ClientPenalty : ℝ := 0.1

/-- Definitional expansion of `table1ClientPenalty`. -/
theorem table1ClientPenalty_def : table1ClientPenalty = 0.1 := rfl

/-- Number of intra-set iterations $\tau = 6$ in the experimental benchmark. -/
def table1IntraSetIters : ℕ := 6

/-- Definitional expansion of `table1IntraSetIters`. -/
theorem table1IntraSetIters_def : table1IntraSetIters = 6 := rfl

/-- Regularization penalty parameter $\lambda = 0.001$ in the logistic regression objective. -/
noncomputable def table1RegPenalty : ℝ := 0.001

/-- Definitional expansion of `table1RegPenalty`. -/
theorem table1RegPenalty_def : table1RegPenalty = 0.001 := rfl

/-- Positivity of `table1NumClusters`. -/
theorem table1NumClusters_pos : 0 < table1NumClusters := by
  decide

/-- Positivity of `table1ClientsPerCluster`. -/
theorem table1ClientsPerCluster_pos : 0 < table1ClientsPerCluster := by
  decide

/-- Positivity of `table1LearningRate`. -/
theorem table1LearningRate_pos : 0 < table1LearningRate := by
  norm_num [table1LearningRate]

/-- Positivity of `table1ClusterPenalty`. -/
theorem table1ClusterPenalty_pos : 0 < table1ClusterPenalty := by
  norm_num [table1ClusterPenalty]

/-- Positivity of `table1ClientPenalty`. -/
theorem table1ClientPenalty_pos : 0 < table1ClientPenalty := by
  norm_num [table1ClientPenalty]

/-- Positivity of `table1IntraSetIters`. -/
theorem table1IntraSetIters_pos : 0 < table1IntraSetIters := by
  decide

/-- Positivity of `table1RegPenalty`. -/
theorem table1RegPenalty_pos : 0 < table1RegPenalty := by
  norm_num [table1RegPenalty]

/-- Nonnegativity of `table1RegPenalty`. -/
theorem table1RegPenalty_nonneg : 0 ≤ table1RegPenalty :=
  table1RegPenalty_pos.le

/-- All seven benchmark hyperparameters in Section VII are strictly positive. -/
theorem table1Parameters_pos :
    0 < table1NumClusters ∧
      0 < table1ClientsPerCluster ∧
      0 < table1LearningRate ∧
      0 < table1ClusterPenalty ∧
      0 < table1ClientPenalty ∧
      0 < table1IntraSetIters ∧
      0 < table1RegPenalty :=
  ⟨table1NumClusters_pos, table1ClientsPerCluster_pos, table1LearningRate_pos,
    table1ClusterPenalty_pos, table1ClientPenalty_pos, table1IntraSetIters_pos,
    table1RegPenalty_pos⟩

/-- The total number of clients across all $C = 5$ clusters with $N_c = 30$ clients per cluster
equals $150$. -/
@[simp]
theorem table1TotalClients_eq : table1NumClusters * table1ClientsPerCluster = 150 := by
  rfl

/-- In the $C = 3$ cluster comparison with $150$ total clients, each cluster has $N_c = 50$
clients. -/
theorem fig4ThreeClustersClients_eq :
    (table1NumClusters * table1ClientsPerCluster) / 3 = 50 := by
  rfl

/-- In the $C = 6$ cluster comparison with $150$ total clients, each cluster has $N_c = 25$
clients. -/
theorem fig4SixClustersClients_eq :
    (table1NumClusters * table1ClientsPerCluster) / 6 = 25 := by
  rfl

/-- Under the benchmark regularization penalty `table1RegPenalty` ($\lambda = 0.001$), the client
logistic regression objective is convex on $E$. -/
theorem convexOn_logisticClientObj_table1 (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (logisticClientObj d a b table1RegPenalty) :=
  convexOn_logisticClientObj d a b table1RegPenalty_nonneg

/-- Under the benchmark regularization penalty `table1RegPenalty` ($\lambda = 0.001$), the client
logistic regression objective is `table1RegPenalty`-strongly convex on $E$. -/
theorem strongConvexOn_logisticClientObj_table1 (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) :
    StrongConvexOn Set.univ table1RegPenalty (logisticClientObj d a b table1RegPenalty) :=
  strongConvexOn_logisticClientObj d a b table1RegPenalty

/-- Under the benchmark regularization penalty `table1RegPenalty` ($\lambda = 0.001$), the client
logistic regression objective is strictly convex on $E$. -/
theorem strictConvexOn_logisticClientObj_table1 (d : ℕ) (a : Fin d → E) (b : Fin d → ℝ) :
    StrictConvexOn ℝ Set.univ (logisticClientObj d a b table1RegPenalty) :=
  strictConvexOn_logisticClientObj d a b table1RegPenalty_pos

end Papers.arxiv_2409_18796
