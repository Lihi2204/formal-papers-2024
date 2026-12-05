module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, P. R. Kumar, Shahin
   Shahrampour, "Linear Convergence of Independent Natural Policy Gradient in Games with Entropy
   Regularization", arXiv:2405.02769 (v1), https://arxiv.org/abs/2405.02769. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2405_02769.GameFormulation
import Mathlib.Tactic

/-!
# Policy Gradient, Fisher Information Pseudoinverse, and Multiplicative NPG Updates

This module formalizes Section III.A and Appendix A of *Linear Convergence of Independent
Natural Policy Gradient in Games with Entropy Regularization* (`arXiv:2405.02769v1`): the softmax
Jacobian, exact score and regularized-reward coordinate derivatives, the Fisher information matrix
$\mathcal{F}_{\theta_i}$ and its Moore–Penrose pseudoinverse `Matrix.pinv`, the exact equivalence
between the parameter-space NPG update (Equation (1)) and the multiplicative policy update
(Equation (2)), Boltzmann fixed-point stationarity, and single-agent convergence to the Boltzmann
best response (Equation (3)), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02769».softmaxJacobian`,
  `Papers.«arxiv-2405.02769».hasDerivAt_softmax_coord`,
  `Papers.«arxiv-2405.02769».hasDerivAt_log_softmax_coord`: softmax Jacobian matrix, coordinate
  derivative of `Finset.softmax`, and exact score derivative $\nabla_{\theta_i} \log \pi_i(a_j)$.
* `Papers.«arxiv-2405.02769».StrategicGame.policyGradient`,
  `Papers.«arxiv-2405.02769».sum_partialRegReward_mul_softmaxJacobian`,
  `Papers.«arxiv-2405.02769».hasDerivAt_regReward_softmax_coord`: Appendix A policy gradient
  calculation.
* `Papers.«arxiv-2405.02769».fisherMatrix`,
  `Papers.«arxiv-2405.02769».fisherMatrix_eq_softmaxJacobian`,
  `Papers.«arxiv-2405.02769».fisherMatrix_mulVec_eq_policyGradient`,
  `Papers.«arxiv-2405.02769».fisherMatrix_mulVec_eq_zero_iff_const`: Fisher information matrix as
  a `Matrix α α ℝ`, coincidence with `softmaxJacobian`, natural gradient equation, and kernel
  characterization $\ker(\mathcal{F}_{\theta_i}) = \mathrm{span}\{\mathbf{1}\}$.
* `Papers.«arxiv-2405.02769».StrategicGame.npgParamStep`,
  `Papers.«arxiv-2405.02769».StrategicGame.npgAgentStep`,
  `Papers.«arxiv-2405.02769».StrategicGame.npgStep`,
  `Papers.«arxiv-2405.02769».StrategicGame.npgIter`,
  `Papers.«arxiv-2405.02769».softmax_npgParamStep_eq_npgAgentStep`: Equation (1) via
  `Matrix.pinv`, Equation (2) multiplicative update, and their exact equivalence.
* `Papers.«arxiv-2405.02769».npgAgentStep_qreBestResponse_fixedPoint`,
  `Papers.«arxiv-2405.02769».npgStep_eq_self_of_isQRE`,
  `Papers.«arxiv-2405.02769».StrategicGame.singleAgentNpgIter`,
  `Papers.«arxiv-2405.02769».tendsto_singleAgentNpgIter`: Equation (3) stationarity and geometric
  single-agent convergence for fixed $\pi_{-i}$ and $0 < \eta \tau < 1$.

## Source correspondence

* Section III.A, Equations (1)–(3) (`eq:NPG`, `SG-entropy-update`, `eq:optimal_pi`, lines
  236–275): `npgParamStep`, `fisherMatrix`, `softmax_npgParamStep_eq_npgAgentStep`,
  `npgAgentStep`, `npgStep`, `npgIter`, `npgAgentStep_qreBestResponse_fixedPoint`,
  `singleAgentNpgIter`, `tendsto_singleAgentNpgIter`.
* Appendix A (lines 552–584): `softmaxJacobian`, `hasDerivAt_softmax_coord`,
  `hasDerivAt_log_softmax_coord`, `policyGradient`, `sum_partialRegReward_mul_softmaxJacobian`,
  `hasDerivAt_regReward_softmax_coord`.
-/

public section

namespace Papers.arxiv_2405_02769

open ProbabilityTheory GameTheory Matrix

/-! ### Softmax Jacobian, Score Derivative, and Policy Gradient -/

/-- The Jacobian matrix
$\left[\frac{\partial \mathrm{softmax}(\theta)}{\partial \theta}\right]_{j,k} =
\mathbb{1}_{a_j = a_k} \mathrm{softmax}(\theta)(a_j) -
\mathrm{softmax}(\theta)(a_j) \mathrm{softmax}(\theta)(a_k)$ of the softmax map. -/
noncomputable def softmaxJacobian {α : Type*} [Fintype α] (θ : α → ℝ) : Matrix α α ℝ := by
  classical
  exact Matrix.of fun a_j a_k ↦
    (if a_j = a_k then 1 else 0) * (Finset.univ : Finset α).softmax θ a_j -
      (Finset.univ : Finset α).softmax θ a_j * (Finset.univ : Finset α).softmax θ a_k

theorem softmaxJacobian_apply {α : Type*} [Fintype α] [DecidableEq α] (θ : α → ℝ) (a_j a_k : α) :
    softmaxJacobian θ a_j a_k =
      (if a_j = a_k then 1 else 0) * (Finset.univ : Finset α).softmax θ a_j -
        (Finset.univ : Finset α).softmax θ a_j * (Finset.univ : Finset α).softmax θ a_k := by
  unfold softmaxJacobian; simp only [Matrix.of_apply]; split_ifs <;> rfl

theorem softmaxJacobian_comm {α : Type*} [Fintype α] (θ : α → ℝ) (a_j a_k : α) :
    softmaxJacobian θ a_j a_k = softmaxJacobian θ a_k a_j := by
  classical
  simp only [softmaxJacobian_apply]
  by_cases h : a_j = a_k
  · subst h; ring
  · simp [h, Ne.symm h, mul_comm]

@[simp] theorem sum_softmaxJacobian_left {α : Type*} [Fintype α] [Nonempty α]
    (θ : α → ℝ) (a_k : α) : ∑ a_j : α, softmaxJacobian θ a_j a_k = 0 := by
  classical
  simp only [softmaxJacobian_apply, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_softmax Finset.univ_nonempty]
  simp

@[simp] theorem sum_softmaxJacobian_right {α : Type*} [Fintype α] [Nonempty α]
    (θ : α → ℝ) (a_j : α) : ∑ a_k : α, softmaxJacobian θ a_j a_k = 0 := by
  simp_rw [softmaxJacobian_comm θ a_j]; exact sum_softmaxJacobian_left θ a_j

private theorem hasDerivAt_exp_update {α : Type*} [DecidableEq α] (θ : α → ℝ) (a_j a_k : α) :
    HasDerivAt (fun t ↦ Real.exp (Function.update θ a_k t a_j))
      ((if a_j = a_k then 1 else 0) * Real.exp (θ a_j)) (θ a_k) := by
  by_cases h : a_j = a_k
  · subst h; simp only [Function.update_self, ↓reduceIte, one_mul]; exact Real.hasDerivAt_exp _
  · simp only [Function.update_of_ne h, h, ↓reduceIte, zero_mul]
    exact hasDerivAt_const (θ a_k) (Real.exp (θ a_j))

private theorem hasDerivAt_sum_exp_update {α : Type*} [Fintype α] [DecidableEq α]
    (θ : α → ℝ) (a_k : α) :
    HasDerivAt (fun t ↦ ∑ b : α, Real.exp (Function.update θ a_k t b))
      (Real.exp (θ a_k)) (θ a_k) := by
  have hsum : ∑ b : α, (if b = a_k then (1 : ℝ) else 0) * Real.exp (θ b) = Real.exp (θ a_k) := by
    simp
  rw [← hsum]; exact HasDerivAt.fun_sum fun b _ ↦ hasDerivAt_exp_update θ b a_k

/-- Coordinate derivative of the softmax parameterization: the derivative of
$t \mapsto \mathrm{softmax}(\theta[a_k \mapsto t])(a_j)$ at $t = \theta(a_k)$ is
`softmaxJacobian θ a_j a_k`. -/
theorem hasDerivAt_softmax_coord {α : Type*} [Fintype α] [DecidableEq α]
    (θ : α → ℝ) (a_j a_k : α) :
    HasDerivAt (fun t ↦ (Finset.univ : Finset α).softmax (Function.update θ a_k t) a_j)
      (softmaxJacobian θ a_j a_k) (θ a_k) := by
  have : Nonempty α := ⟨a_j⟩
  have hZ : ∑ b : α, Real.exp (Function.update θ a_k (θ a_k) b) ≠ 0 := by
    rw [Function.update_eq_self]; exact (Finset.sum_exp_pos Finset.univ_nonempty θ).ne'
  have hdiv := (hasDerivAt_exp_update θ a_j a_k).div (hasDerivAt_sum_exp_update θ a_k) hZ
  simp only [Function.update_eq_self] at hdiv
  simp_rw [Finset.softmax_apply]; convert hdiv using 1
  rw [softmaxJacobian_apply, Finset.softmax_apply, Finset.softmax_apply]
  have hZ' : ∑ b : α, Real.exp (θ b) ≠ 0 := (Finset.sum_exp_pos Finset.univ_nonempty θ).ne'
  field_simp [hZ']

/-- Exact score coordinate derivative for softmax policies:
$\frac{\partial \log \pi(a_j)}{\partial \theta(a_k)} = \mathbb{1}_{a_j = a_k} - \pi(a_k)$. -/
theorem hasDerivAt_log_softmax_coord {α : Type*} [Fintype α] [DecidableEq α]
    (θ : α → ℝ) (a_j a_k : α) :
    HasDerivAt
      (fun t ↦ Real.log ((Finset.univ : Finset α).softmax (Function.update θ a_k t) a_j))
      ((if a_j = a_k then 1 else 0) - (Finset.univ : Finset α).softmax θ a_k) (θ a_k) := by
  have : Nonempty α := ⟨a_j⟩
  have hpos : (Finset.univ : Finset α).softmax (Function.update θ a_k (θ a_k)) a_j ≠ 0 := by
    rw [Function.update_eq_self]
    exact (Finset.softmax_pos Finset.univ_nonempty θ a_j).ne'
  have hlog := (hasDerivAt_softmax_coord θ a_j a_k).log hpos
  simp only [Function.update_eq_self] at hlog
  convert hlog using 1
  rw [softmaxJacobian_apply]
  have hp : (Finset.univ : Finset α).softmax θ a_j ≠ 0 :=
    (Finset.softmax_pos Finset.univ_nonempty θ a_j).ne'
  field_simp [hp]

/-- The partial derivative $\frac{\partial \hat{r}_i(\pi)}{\partial \theta_i(a_k)} =
\pi_i(a_k)\left(\bar{r}_i(a_k) - \tau \log \pi_i(a_k) - \hat{r}_i(\pi)\right)$ of the
entropy-regularized reward with respect to the softmax parameter $\theta_i(a_k)$. -/
noncomputable def StrategicGame.policyGradient {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (i : Fin n)
    (π : ∀ j, A j → ℝ) (a_k : A i) : ℝ :=
  π i a_k * (G.marginalReward i π a_k - τ * Real.log (π i a_k) - G.regReward τ i π)

theorem policyGradient_def {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (i : Fin n)
    (π : ∀ j, A j → ℝ) (a_k : A i) :
    G.policyGradient τ i π a_k =
      π i a_k * (G.marginalReward i π a_k - τ * Real.log (π i a_k) - G.regReward τ i π) := by rfl

/-- Chain-rule derivation of the policy gradient under softmax parameterization (Appendix A):
contracting $\frac{\partial \hat{r}_i(\pi)}{\partial \pi_i(a_j)} =
\bar{r}_i(a_j) - \tau \log \pi_i(a_j) - \tau$ with `softmaxJacobian θ_i` yields
`G.policyGradient τ i π a_k`. -/
theorem sum_partialRegReward_mul_softmaxJacobian {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ)
    (i : Fin n) (θ_i : A i → ℝ) {π : ∀ j, A j → ℝ}
    (hπ : π i = (Finset.univ : Finset (A i)).softmax θ_i) (a_k : A i) :
    ∑ a_j : A i, (G.marginalReward i π a_j - τ * Real.log (π i a_j) - τ) *
        softmaxJacobian θ_i a_j a_k = G.policyGradient τ i π a_k := by
  classical
  have hsum_pi : ∑ a_j : A i, π i a_j = 1 := by
    rw [hπ]; exact Finset.sum_softmax Finset.univ_nonempty θ_i
  have hreg : G.regReward τ i π =
      ∑ a_j : A i, π i a_j * (G.marginalReward i π a_j - τ * Real.log (π i a_j)) := by
    rw [regReward_def, expectedReward_eq_dotProduct_marginalReward, dotProduct,
      shannonEntropy_eq_neg_sum, mul_neg, ← sub_eq_add_neg, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a_j _ ↦ by ring
  have hjac : ∀ a_j : A i, softmaxJacobian θ_i a_j a_k =
      (if a_j = a_k then 1 else 0) * π i a_j - π i a_j * π i a_k := fun a_j ↦ by
    rw [softmaxJacobian_apply, ← hπ]
  simp_rw [hjac, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ a_j : A i, (G.marginalReward i π a_j - τ * Real.log (π i a_j) - τ) *
        ((if a_j = a_k then (1 : ℝ) else 0) * π i a_j) =
      π i a_k * (G.marginalReward i π a_k - τ * Real.log (π i a_k) - τ) := by
    have h1' : ∀ a_j : A i, (G.marginalReward i π a_j - τ * Real.log (π i a_j) - τ) *
          ((if a_j = a_k then (1 : ℝ) else 0) * π i a_j) =
        if a_j = a_k then π i a_j * (G.marginalReward i π a_j - τ * Real.log (π i a_j) - τ)
        else 0 := fun a_j ↦ by split_ifs <;> ring
    simp_rw [h1']; simp
  have h2 : ∑ a_j : A i,
      (G.marginalReward i π a_j - τ * Real.log (π i a_j) - τ) * (π i a_j * π i a_k) =
      π i a_k * G.regReward τ i π - τ * π i a_k := by
    have h2' : ∑ a_j : A i,
        (G.marginalReward i π a_j - τ * Real.log (π i a_j) - τ) * (π i a_j * π i a_k) =
        π i a_k * (∑ a_j : A i, π i a_j * (G.marginalReward i π a_j - τ * Real.log (π i a_j))) -
          τ * π i a_k * (∑ a_j : A i, π i a_j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a_j _ ↦ by ring
    rw [h2', ← hreg, hsum_pi, mul_one]
  rw [h1, h2, policyGradient_def]; ring

private theorem hasDerivAt_mul_log_softmax_coord {α : Type*} [Fintype α] [DecidableEq α]
    (θ : α → ℝ) (a_j a_k : α) :
    HasDerivAt (fun t ↦ (Finset.univ : Finset α).softmax (Function.update θ a_k t) a_j *
        Real.log ((Finset.univ : Finset α).softmax (Function.update θ a_k t) a_j))
      ((Real.log ((Finset.univ : Finset α).softmax θ a_j) + 1) * softmaxJacobian θ a_j a_k)
      (θ a_k) := by
  have : Nonempty α := ⟨a_j⟩
  have hpos : (Finset.univ : Finset α).softmax (Function.update θ a_k (θ a_k)) a_j ≠ 0 := by
    rw [Function.update_eq_self]
    exact (Finset.softmax_pos Finset.univ_nonempty θ a_j).ne'
  have hf := hasDerivAt_softmax_coord θ a_j a_k
  have hmul := hf.mul (hf.log hpos)
  simp only [Function.update_eq_self] at hmul; convert hmul using 1
  have hpos' : (Finset.univ : Finset α).softmax θ a_j ≠ 0 :=
    (Finset.softmax_pos Finset.univ_nonempty θ a_j).ne'
  field_simp [hpos']

/-- Exact coordinate derivative of the entropy-regularized reward objective under softmax
parameterization (Section III.A and Appendix A). -/
theorem hasDerivAt_regReward_softmax_coord {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ)
    (i : Fin n) [DecidableEq (A i)] (θ_i : A i → ℝ) (π : ∀ j, A j → ℝ) (a_k : A i) :
    HasDerivAt
      (fun t ↦ G.regReward τ i
        (Function.update π i ((Finset.univ : Finset (A i)).softmax (Function.update θ_i a_k t))))
      (G.policyGradient τ i
        (Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i)) a_k)
      (θ_i a_k) := by
  have hfun : (fun t ↦ G.regReward τ i
        (Function.update π i ((Finset.univ : Finset (A i)).softmax (Function.update θ_i a_k t)))) =
      fun t ↦ ∑ a_j : A i,
        ((Finset.univ : Finset (A i)).softmax (Function.update θ_i a_k t) a_j *
            G.marginalReward i π a_j -
          τ * ((Finset.univ : Finset (A i)).softmax (Function.update θ_i a_k t) a_j *
            Real.log ((Finset.univ : Finset (A i)).softmax (Function.update θ_i a_k t) a_j))) := by
    ext t
    rw [regReward_update_eq, dotProduct, shannonEntropy_eq_neg_sum, mul_neg, ← sub_eq_add_neg,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hfun]
  have hsum : HasDerivAt
      (fun t ↦ ∑ a_j : A i,
        ((Finset.univ : Finset (A i)).softmax (Function.update θ_i a_k t) a_j *
            G.marginalReward i π a_j -
          τ * ((Finset.univ : Finset (A i)).softmax (Function.update θ_i a_k t) a_j *
            Real.log ((Finset.univ : Finset (A i)).softmax (Function.update θ_i a_k t) a_j))))
      (∑ a_j : A i, (softmaxJacobian θ_i a_j a_k * G.marginalReward i π a_j -
        τ * ((Real.log ((Finset.univ : Finset (A i)).softmax θ_i a_j) + 1) *
          softmaxJacobian θ_i a_j a_k))) (θ_i a_k) :=
    HasDerivAt.fun_sum fun a_j _ ↦
      ((hasDerivAt_softmax_coord θ_i a_j a_k).mul_const (G.marginalReward i π a_j)).sub
        ((hasDerivAt_mul_log_softmax_coord θ_i a_j a_k).const_mul τ)
  convert hsum using 1
  rw [← sum_partialRegReward_mul_softmaxJacobian G τ i θ_i
    (π := Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i))
    (Function.update_self i _ π) a_k]
  refine Finset.sum_congr rfl fun a_j _ ↦ ?_
  rw [marginalReward_update_self, Function.update_self]; ring

/-! ### Fisher Information Matrix, Moore–Penrose Pseudoinverse, and Equations (1)–(3) -/

/-- The Fisher information matrix $\mathcal{F}_{\theta_i} = \mathbb{E}_{a_i \sim \pi_i}[
(\nabla_{\theta_i} \log \pi_i(a_i))(\nabla_{\theta_i} \log \pi_i(a_i))^\top] \in
\mathrm{Matrix}\;\alpha\;\alpha\;\mathbb{R}$ of the softmax policy
$\pi_i = \mathrm{softmax}(\theta_i)$, where
$\nabla_{\theta_i(a_j)} \log \pi_i(a) = \mathbb{1}_{a = a_j} - \pi_i(a_j)$ by
`hasDerivAt_log_softmax_coord`. -/
noncomputable def fisherMatrix {α : Type*} [Fintype α] (θ : α → ℝ) : Matrix α α ℝ := by
  classical
  exact Matrix.of fun a_j a_k ↦ ∑ a : α, (Finset.univ : Finset α).softmax θ a *
    ((if a = a_j then 1 else 0) - (Finset.univ : Finset α).softmax θ a_j) *
    ((if a = a_k then 1 else 0) - (Finset.univ : Finset α).softmax θ a_k)

theorem fisherMatrix_apply {α : Type*} [Fintype α] [DecidableEq α] (θ : α → ℝ) (a_j a_k : α) :
    fisherMatrix θ a_j a_k = ∑ a : α, (Finset.univ : Finset α).softmax θ a *
      ((if a = a_j then 1 else 0) - (Finset.univ : Finset α).softmax θ a_j) *
      ((if a = a_k then 1 else 0) - (Finset.univ : Finset α).softmax θ a_k) := by
  unfold fisherMatrix; simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> rfl

/-- For the softmax policy parameterization, the Fisher information matrix coincides with the
softmax Jacobian matrix. -/
theorem fisherMatrix_eq_softmaxJacobian {α : Type*} [Fintype α] (θ : α → ℝ) :
    fisherMatrix θ = softmaxJacobian θ := by
  classical
  ext a_j a_k
  have : Nonempty α := ⟨a_j⟩
  rw [fisherMatrix_apply, softmaxJacobian_apply]
  have hexpand : ∀ a : α, (Finset.univ : Finset α).softmax θ a *
        ((if a = a_j then (1 : ℝ) else 0) - (Finset.univ : Finset α).softmax θ a_j) *
        ((if a = a_k then (1 : ℝ) else 0) - (Finset.univ : Finset α).softmax θ a_k) =
      (if a = a_j then (Finset.univ : Finset α).softmax θ a * (if a = a_k then 1 else 0) else 0) -
        (if a = a_j then (Finset.univ : Finset α).softmax θ a *
          (Finset.univ : Finset α).softmax θ a_k else 0) -
        (if a = a_k then (Finset.univ : Finset α).softmax θ a_j *
          (Finset.univ : Finset α).softmax θ a else 0) +
        (Finset.univ : Finset α).softmax θ a *
          ((Finset.univ : Finset α).softmax θ a_j * (Finset.univ : Finset α).softmax θ a_k) := by
    intro a
    by_cases hj : a = a_j
    · subst hj; by_cases hk : a = a_k <;> simp [hk] <;> ring
    · by_cases hk : a = a_k
      · subst hk; simp [hj]; ring
      · simp [hj, hk]; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_softmax Finset.univ_nonempty]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Quadratic form of the softmax Fisher information matrix equals the variance under
$\pi = \mathrm{softmax}(\theta)$:
$v^\top \mathcal{F}_\theta v = \sum_{a \in \alpha} \pi(a) (v(a) - \langle \pi, v \rangle)^2$. -/
theorem dotProduct_fisherMatrix_mulVec {α : Type*} [Fintype α] [Nonempty α]
    (θ v : α → ℝ) :
    v ⬝ᵥ (fisherMatrix θ *ᵥ v) =
      ∑ a : α, (Finset.univ : Finset α).softmax θ a *
        (v a - (Finset.univ : Finset α).softmax θ ⬝ᵥ v) ^ 2 := by
  classical
  set p := (Finset.univ : Finset α).softmax θ
  have hsum_p : ∑ a : α, p a = 1 := Finset.sum_softmax Finset.univ_nonempty θ
  have hrow : ∀ a_j : α, (fisherMatrix θ *ᵥ v) a_j = p a_j * (v a_j - p ⬝ᵥ v) := fun a_j ↦ by
    rw [Matrix.mulVec, dotProduct, fisherMatrix_eq_softmaxJacobian]
    simp_rw [softmaxJacobian_apply, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ a_k : α, (if a_j = a_k then (1 : ℝ) else 0) * p a_j * v a_k = p a_j * v a_j := by
      have h1' : ∀ a_k : α, (if a_j = a_k then (1 : ℝ) else 0) * p a_j * v a_k =
          if a_k = a_j then p a_j * v a_k else 0 := fun a_k ↦ by
        by_cases h : a_k = a_j
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [h1']; simp
    have h2 : ∑ a_k : α, p a_j * p a_k * v a_k = p a_j * (p ⬝ᵥ v) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a_k _ ↦ by ring
    rw [h1, h2]; ring
  rw [dotProduct]
  simp_rw [hrow]
  have hvar : ∑ a : α, p a * (v a - p ⬝ᵥ v) ^ 2 =
      ∑ a : α, p a * (v a) ^ 2 - (p ⬝ᵥ v) ^ 2 := by
    have hexp : ∀ a : α, p a * (v a - p ⬝ᵥ v) ^ 2 =
        p a * (v a) ^ 2 - 2 * (p ⬝ᵥ v) * (p a * v a) + (p ⬝ᵥ v) ^ 2 * p a := fun a ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p]
    change (∑ a : α, p a * v a ^ 2) - 2 * (p ⬝ᵥ v) * (p ⬝ᵥ v) + (p ⬝ᵥ v) ^ 2 * 1 = _
    ring
  have hlhs : ∑ a : α, v a * (p a * (v a - p ⬝ᵥ v)) =
      ∑ a : α, p a * (v a) ^ 2 - (p ⬝ᵥ v) ^ 2 := by
    have hexp : ∀ a : α, v a * (p a * (v a - p ⬝ᵥ v)) =
        p a * (v a) ^ 2 - (p ⬝ᵥ v) * (p a * v a) := fun a ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ a : α, p a * v a ^ 2) - (p ⬝ᵥ v) * (p ⬝ᵥ v) = _
    ring
  rw [hlhs, hvar]

/-- Kernel characterization of the softmax Fisher information matrix:
$\mathcal{F}_\theta v = 0$ if and only if $v$ is constant. -/
theorem fisherMatrix_mulVec_eq_zero_iff_const {α : Type*} [Fintype α] [Nonempty α]
    (θ v : α → ℝ) :
    fisherMatrix θ *ᵥ v = 0 ↔ ∃ c : ℝ, ∀ a : α, v a = c := by
  constructor
  · intro hzero
    refine ⟨(Finset.univ : Finset α).softmax θ ⬝ᵥ v, fun a ↦ ?_⟩
    have hq : ∑ b : α, (Finset.univ : Finset α).softmax θ b *
        (v b - (Finset.univ : Finset α).softmax θ ⬝ᵥ v) ^ 2 = 0 := by
      rw [← dotProduct_fisherMatrix_mulVec, hzero, dotProduct_zero]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (Finset.softmax_nonneg _ θ b) (sq_nonneg _)).mp hq a (Finset.mem_univ a)
    have hsq : (v a - (Finset.univ : Finset α).softmax θ ⬝ᵥ v) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (Finset.softmax_pos Finset.univ_nonempty θ a).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨c, hc⟩
    ext a_j
    rw [Matrix.mulVec, dotProduct, fisherMatrix_eq_softmaxJacobian]
    simp_rw [hc, ← Finset.sum_mul, sum_softmaxJacobian_right, zero_mul, Pi.zero_apply]

/-- Natural policy gradient preconditioning equation: multiplying the Fisher information matrix
$\mathcal{F}_{\theta_i}$ by $\bar{r}_i - \tau \log \pi_i$ recovers the policy gradient
$\nabla_{\theta_i} \hat{r}_i(\pi)$. -/
theorem fisherMatrix_mulVec_eq_policyGradient {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ)
    (i : Fin n) (θ_i : A i → ℝ) (π : ∀ j, A j → ℝ) :
    fisherMatrix θ_i *ᵥ
        (fun a_k ↦ G.marginalReward i π a_k -
          τ * Real.log ((Finset.univ : Finset (A i)).softmax θ_i a_k)) =
      G.policyGradient τ i (Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i)) := by
  ext a_j
  rw [Matrix.mulVec, dotProduct]
  have hshift : ∑ a_k : A i,
      fisherMatrix θ_i a_j a_k * (G.marginalReward i π a_k -
        τ * Real.log ((Finset.univ : Finset (A i)).softmax θ_i a_k)) =
      ∑ a_k : A i,
        (G.marginalReward i (Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i)) a_k -
          τ * Real.log (Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i) i a_k) - τ) *
        softmaxJacobian θ_i a_k a_j := by
    rw [marginalReward_update_self, Function.update_self]
    have hzero : ∑ a_k : A i, τ * softmaxJacobian θ_i a_k a_j = 0 := by
      rw [← Finset.mul_sum, sum_softmaxJacobian_left, mul_zero]
    rw [← sub_zero (∑ a_k : A i, fisherMatrix θ_i a_j a_k * _), ← hzero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a_k _ ↦ ?_
    rw [fisherMatrix_eq_softmaxJacobian, softmaxJacobian_comm θ_i a_j a_k]; ring
  rw [hshift]
  exact sum_partialRegReward_mul_softmaxJacobian G τ i θ_i
    (Function.update_self i ((Finset.univ : Finset (A i)).softmax θ_i) π) a_j

/-- Equation (1) (`eq:NPG`): parameter-space independent NPG update using the canonical
Moore–Penrose pseudoinverse `Matrix.pinv` of the Fisher information matrix:
$\theta_i^{k+1} = \theta_i^k + \eta \mathcal{F}_{\theta_i}^\dagger
\nabla_{\theta_i} \hat{r}_i(\pi)$. -/
noncomputable def StrategicGame.npgParamStep {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) (θ_i : A i → ℝ) : A i → ℝ :=
  θ_i + η • ((fisherMatrix θ_i).pinv *ᵥ
    G.policyGradient τ i (Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i)))

theorem npgParamStep_def {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) (θ_i : A i → ℝ) :
    G.npgParamStep τ η π i θ_i =
      θ_i + η • ((fisherMatrix θ_i).pinv *ᵥ
        G.policyGradient τ i (Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i))) := by
  rfl

/-- The Moore–Penrose preconditioned natural policy gradient
$\mathcal{F}_{\theta_i}^\dagger \nabla_{\theta_i} \hat{r}_i(\pi)$ agrees with
$\bar{r}_i - \tau \log \pi_i$ up to an additive action-independent constant. -/
theorem pinv_fisherMatrix_mulVec_policyGradient_eq_add_const {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    (τ : ℝ) (i : Fin n) (θ_i : A i → ℝ) (π : ∀ j, A j → ℝ) :
    ∃ c : ℝ, ∀ a_i : A i,
      ((fisherMatrix θ_i).pinv *ᵥ
        G.policyGradient τ i (Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i))) a_i =
        G.marginalReward i π a_i -
          τ * Real.log ((Finset.univ : Finset (A i)).softmax θ_i a_i) + c := by
  set F := fisherMatrix θ_i
  set v : A i → ℝ := fun a_k ↦
    G.marginalReward i π a_k - τ * Real.log ((Finset.univ : Finset (A i)).softmax θ_i a_k)
  set w : A i → ℝ := F.pinv *ᵥ (F *ᵥ v)
  have hgrad : G.policyGradient τ i
      (Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i)) = F *ᵥ v :=
    (fisherMatrix_mulVec_eq_policyGradient G τ i θ_i π).symm
  have hker : F *ᵥ (w - v) = 0 := by
    rw [Matrix.mulVec_sub]
    have hFw : F *ᵥ w = F *ᵥ v := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
    rw [hFw, sub_self]
  obtain ⟨c, hc⟩ := (fisherMatrix_mulVec_eq_zero_iff_const θ_i (w - v)).mp hker
  refine ⟨c, fun a_i ↦ ?_⟩
  rw [hgrad]
  have ha := hc a_i
  rw [Pi.sub_apply] at ha
  linarith

/-- Equation (2) (`SG-entropy-update`): single-agent multiplicative natural policy gradient update
with entropy regularization:
$\pi_i^{k+1}(a_i) = \frac{\pi_i^k(a_i)^{1 - \eta \tau} \exp(\eta \bar{r}_i^k(a_i))}
{\sum_{b \in \mathcal{A}_i} \pi_i^k(b)^{1 - \eta \tau} \exp(\eta \bar{r}_i^k(b))}$. -/
noncomputable def StrategicGame.npgAgentStep {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) (a_i : A i) : ℝ :=
  (π i a_i) ^ (1 - η * τ) * Real.exp (η * G.marginalReward i π a_i) /
    ∑ b : A i, (π i b) ^ (1 - η * τ) * Real.exp (η * G.marginalReward i π b)

theorem npgAgentStep_def {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) (a_i : A i) :
    G.npgAgentStep τ η π i a_i =
      (π i a_i) ^ (1 - η * τ) * Real.exp (η * G.marginalReward i π a_i) /
        ∑ b : A i, (π i b) ^ (1 - η * τ) * Real.exp (η * G.marginalReward i π b) := by rfl

/-- Simultaneous multi-agent NPG update mapping a joint policy $\pi^k$ to $\pi^{k+1}$. -/
noncomputable def StrategicGame.npgStep {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) : A i → ℝ := G.npgAgentStep τ η π i

theorem npgStep_def {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) : G.npgStep τ η π i = G.npgAgentStep τ η π i := by rfl

/-- The sequence of joint policies $\{\pi^k\}_{k \in \mathbb{N}}$ generated by independent natural
policy gradient updates from an initial joint policy $\pi^0$. -/
noncomputable def StrategicGame.npgIter {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π₀ : ∀ j, A j → ℝ) : ℕ → ∀ j, A j → ℝ
  | 0 => π₀
  | k + 1 => G.npgStep τ η (npgIter G τ η π₀ k)

@[simp] theorem npgIter_zero {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ) (π₀ : ∀ j, A j → ℝ) :
    G.npgIter τ η π₀ 0 = π₀ := by rfl

@[simp] theorem npgIter_succ {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ) (π₀ : ∀ j, A j → ℝ) (k : ℕ) :
    G.npgIter τ η π₀ (k + 1) = G.npgStep τ η (G.npgIter τ η π₀ k) := by rfl

/-- For any strictly positive policy $\pi_i$, the multiplicative NPG update coincides with the
softmax policy of $(1 - \eta \tau) \log \pi_i(a_i) + \eta \bar{r}_i(a_i)$. -/
theorem npgAgentStep_eq_softmax {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π : ∀ j, A j → ℝ} {i : Fin n} (hπi : ∀ a_i, 0 < π i a_i) :
    G.npgAgentStep τ η π i =
      (Finset.univ : Finset (A i)).softmax
        (fun a_i ↦ (1 - η * τ) * Real.log (π i a_i) + η * G.marginalReward i π a_i) := by
  have hterm : ∀ b : A i, (π i b) ^ (1 - η * τ) * Real.exp (η * G.marginalReward i π b) =
      Real.exp ((1 - η * τ) * Real.log (π i b) + η * G.marginalReward i π b) := fun b ↦ by
    rw [Real.rpow_def_of_pos (hπi b), mul_comm (Real.log (π i b)) (1 - η * τ), ← Real.exp_add]
  ext a_i; simp only [npgAgentStep_def, Finset.softmax_apply, hterm]

/-- Exact equivalence between Equation (1) (`eq:NPG`) and Equation (2) (`SG-entropy-update`):
applying `Finset.softmax` to the Moore–Penrose Fisher-preconditioned parameter update
$\theta_i^{k+1} = \theta_i^k + \eta \mathcal{F}_{\theta_i}^\dagger \nabla_{\theta_i} \hat{r}_i(\pi)$
yields identically the multiplicative policy update `G.npgAgentStep τ η`. -/
theorem softmax_npgParamStep_eq_npgAgentStep {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) (θ_i : A i → ℝ) :
    (Finset.univ : Finset (A i)).softmax (G.npgParamStep τ η π i θ_i) =
      G.npgAgentStep τ η (Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i)) i := by
  classical
  have hpos : ∀ a_i : A i,
      0 < Function.update π i ((Finset.univ : Finset (A i)).softmax θ_i) i a_i := fun a_i ↦ by
    rw [Function.update_self]; exact Finset.softmax_pos Finset.univ_nonempty θ_i a_i
  rw [npgAgentStep_eq_softmax G τ η hpos, Function.update_self, marginalReward_update_self]
  obtain ⟨c, hc⟩ := pinv_fisherMatrix_mulVec_policyGradient_eq_add_const G τ i θ_i π
  have hshift : G.npgParamStep τ η π i θ_i =
      fun a_i ↦ ((1 - η * τ) * Real.log ((Finset.univ : Finset (A i)).softmax θ_i a_i) +
        η * G.marginalReward i π a_i) +
        ((Finset.univ : Finset (A i)).logSumExp θ_i + η * c) := by
    ext a_i
    rw [npgParamStep_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc a_i,
      Finset.log_softmax Finset.univ_nonempty θ_i a_i]
    ring
  rw [hshift, Finset.softmax_add_const]

theorem isPosProbDist_npgAgentStep {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π : ∀ j, A j → ℝ} {i : Fin n} (hπi : IsPosProbDist (π i)) :
    IsPosProbDist (G.npgAgentStep τ η π i) := by
  rw [npgAgentStep_eq_softmax G τ η hπi.pos]; exact isPosProbDist_softmax _

theorem isProbDist_npgAgentStep {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π : ∀ j, A j → ℝ} {i : Fin n} (hπi : IsPosProbDist (π i)) :
    ProbabilityTheory.IsProbDist (G.npgAgentStep τ η π i) :=
  (isPosProbDist_npgAgentStep G τ η hπi).isProbDist

theorem isPosJointPolicy_npgStep {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π : ∀ j, A j → ℝ} (hπ : IsPosJointPolicy π) : IsPosJointPolicy (G.npgStep τ η π) :=
  (isPosJointPolicy_iff _).mpr fun i ↦ isPosProbDist_npgAgentStep G τ η (hπ.apply i)

theorem isPosJointPolicy_npgIter {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    IsPosJointPolicy (G.npgIter τ η π₀ k) := by
  induction k with
  | zero => exact hπ₀
  | succ k ih => exact isPosJointPolicy_npgStep G τ η ih

theorem isJointPolicy_npgIter {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    IsJointPolicy (G.npgIter τ η π₀ k) := (isPosJointPolicy_npgIter G τ η hπ₀ k).isJointPolicy

/-- When the opponent policy profile $\pi_{-i}$ is held fixed and $\tau \ne 0$, the Boltzmann
best-response policy $\pi_i^*(a_i) \propto \exp(\bar{r}_i(a_i)/\tau)$ is a fixed point of the
single-agent NPG update `G.npgAgentStep τ η`. -/
theorem npgAgentStep_qreBestResponse_fixedPoint {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : τ ≠ 0) (η : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n) :
    G.npgAgentStep τ η (Function.update π i (G.qreBestResponse τ π i)) i =
      G.qreBestResponse τ π i := by
  have hpos : ∀ a_i : A i, 0 < Function.update π i (G.qreBestResponse τ π i) i a_i := fun a_i ↦ by
    rw [Function.update_self]; exact (isPosProbDist_qreBestResponse G τ π i).pos a_i
  rw [npgAgentStep_eq_softmax G τ η hpos, Function.update_self, marginalReward_update_self]
  have hlin : (fun a_i ↦ (1 - η * τ) * Real.log (G.qreBestResponse τ π i a_i) +
      η * G.marginalReward i π a_i) = fun a_i ↦ G.marginalReward i π a_i / τ +
        (-(1 - η * τ) * (Finset.univ : Finset (A i)).logSumExp
          (fun b ↦ G.marginalReward i π b / τ)) := by
    ext a_i; rw [log_qreBestResponse]
    have hmul : τ * (G.marginalReward i π a_i / τ) = G.marginalReward i π a_i :=
      mul_div_cancel₀ _ hτ
    linear_combination -η * hmul
  rw [hlin, Finset.softmax_add_const, qreBestResponse_def]

/-- Any Quantal Response Equilibrium $\pi^*$ with $\tau > 0$ is a stationary fixed point of the
multi-agent NPG update `G.npgStep τ η`. -/
theorem npgStep_eq_self_of_isQRE {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : 0 < τ) (η : ℝ)
    {π : ∀ j, A j → ℝ} (hQRE : G.IsQRE τ π) : G.npgStep τ η π = π := by
  have hπ : IsJointPolicy π := ((isQRE_iff G τ π).mp hQRE).1
  have hfp := (isQRE_iff_eq_qreBestResponse G hτ hπ).mp hQRE
  ext i a_i
  have hupd : Function.update π i (G.qreBestResponse τ π i) = π := by
    rw [← hfp i, Function.update_eq_self]
  have hstep := npgAgentStep_qreBestResponse_fixedPoint G hτ.ne' η π i
  rw [hupd, ← hfp i] at hstep; exact congrFun hstep a_i

/-- Single-agent NPG iteration for agent $i$ with opponent policy profile $\pi_{-i}$ held fixed
(Equation (3), `eq:optimal_pi`). -/
noncomputable def StrategicGame.singleAgentNpgIter {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) (p₀ : A i → ℝ) : ℕ → A i → ℝ
  | 0 => p₀
  | m + 1 => G.npgAgentStep τ η (Function.update π i (singleAgentNpgIter G τ η π i p₀ m)) i

@[simp] theorem singleAgentNpgIter_zero {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n)
    (p₀ : A i → ℝ) : G.singleAgentNpgIter τ η π i p₀ 0 = p₀ := by rfl

@[simp] theorem singleAgentNpgIter_succ {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n)
    (p₀ : A i → ℝ) (m : ℕ) :
    G.singleAgentNpgIter τ η π i p₀ (m + 1) =
      G.npgAgentStep τ η (Function.update π i (G.singleAgentNpgIter τ η π i p₀ m)) i := by rfl

theorem isPosProbDist_singleAgentNpgIter {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n)
    {p₀ : A i → ℝ} (hp₀ : IsPosProbDist p₀) (m : ℕ) :
    IsPosProbDist (G.singleAgentNpgIter τ η π i p₀ m) := by
  induction m with
  | zero => exact hp₀
  | succ m ih =>
    rw [singleAgentNpgIter_succ]
    refine isPosProbDist_npgAgentStep G τ η ?_
    simpa [Function.update_self] using ih

/-- Exact closed-form softmax representation of the $m$-th single-agent NPG iterate with fixed
opponent policy $\pi_{-i}$: its log-parameters contract geometrically toward
$\bar{r}_i / \tau$ with factor $(1 - \eta \tau)^m$. -/
theorem singleAgentNpgIter_eq_softmax {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : τ ≠ 0) (η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) {p₀ : A i → ℝ} (hp₀ : IsPosProbDist p₀) (m : ℕ) :
    G.singleAgentNpgIter τ η π i p₀ m =
      (Finset.univ : Finset (A i)).softmax (fun a_i ↦
        (1 - η * τ) ^ m * (Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i)) +
          Real.log (G.qreBestResponse τ π i a_i)) := by
  induction m with
  | zero =>
    simp only [singleAgentNpgIter_zero, pow_zero, one_mul, sub_add_cancel]
    have hprop : IsProportionalExp p₀ (fun a_i ↦ Real.log (p₀ a_i)) :=
      isProportionalExp_iff.mpr ⟨1, one_pos, fun a_i ↦ by rw [one_mul, Real.exp_log (hp₀.pos a_i)]⟩
    exact eq_softmax_of_isProbDist_of_isProportionalExp hp₀.isProbDist hprop
  | succ m ih =>
    have hpos_m : ∀ a_i, 0 < Function.update π i (G.singleAgentNpgIter τ η π i p₀ m) i a_i :=
      fun a_i ↦ by
        rw [Function.update_self]; exact (isPosProbDist_singleAgentNpgIter G τ η π i hp₀ m).pos a_i
    rw [singleAgentNpgIter_succ, npgAgentStep_eq_softmax G τ η hpos_m, Function.update_self,
      marginalReward_update_self]
    set θm : A i → ℝ := fun a_i ↦
      (1 - η * τ) ^ m * (Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i)) +
        Real.log (G.qreBestResponse τ π i a_i)
    have hlog_m : ∀ a_i, Real.log (G.singleAgentNpgIter τ η π i p₀ m a_i) =
        θm a_i - (Finset.univ : Finset (A i)).logSumExp θm := fun a_i ↦ by
      rw [congrFun ih a_i, Finset.log_softmax Finset.univ_nonempty]
    have hshift : (fun a_i ↦ (1 - η * τ) * Real.log (G.singleAgentNpgIter τ η π i p₀ m a_i) +
        η * G.marginalReward i π a_i) =
        fun a_i ↦ ((1 - η * τ) ^ (m + 1) *
            (Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i)) +
          Real.log (G.qreBestResponse τ π i a_i)) +
          (η * τ * (Finset.univ : Finset (A i)).logSumExp (fun b ↦ G.marginalReward i π b / τ) -
            (1 - η * τ) * (Finset.univ : Finset (A i)).logSumExp θm) := by
      ext a_i
      rw [hlog_m a_i]
      have hr : G.marginalReward i π a_i =
          τ * (Real.log (G.qreBestResponse τ π i a_i) +
            (Finset.univ : Finset (A i)).logSumExp (fun b ↦ G.marginalReward i π b / τ)) := by
        rw [log_qreBestResponse, sub_add_cancel, mul_div_cancel₀ _ hτ]
      rw [hr, pow_succ']
      dsimp only [θm]; ring
    rw [hshift, Finset.softmax_add_const]

/-- Geometric convergence rate of the single-agent NPG iteration (Equation (3), `eq:optimal_pi`)
when $\pi_{-i}$ is fixed:
$\|\pi_i^{(m)} - \pi_i^*\|_\infty \le
2 |1 - \eta \tau|^m \|\log \pi_i^{(0)} - \log \pi_i^*\|_\infty$. -/
theorem norm_singleAgentNpgIter_sub_le {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : τ ≠ 0) (η : ℝ)
    (π : ∀ j, A j → ℝ) (i : Fin n) {p₀ : A i → ℝ} (hp₀ : IsPosProbDist p₀) (m : ℕ) :
    ‖G.singleAgentNpgIter τ η π i p₀ m - G.qreBestResponse τ π i‖ ≤
      2 * |1 - η * τ| ^ m *
        ‖fun a_i ↦ Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i)‖ := by
  have h1 := norm_sub_le_norm_log_sub
    (isPosProbDist_singleAgentNpgIter G τ η π i hp₀ m) (isPosProbDist_qreBestResponse G τ π i)
  have hprop_star : IsProportionalExp (G.qreBestResponse τ π i)
      (fun a_i ↦ Real.log (G.qreBestResponse τ π i a_i)) :=
    isProportionalExp_iff.mpr ⟨1, one_pos, fun a_i ↦ by
      rw [one_mul, Real.exp_log ((isPosProbDist_qreBestResponse G τ π i).pos a_i)]⟩
  have h2 := norm_log_sub_le_two_mul_of_isProportionalExp
    (isPosProbDist_singleAgentNpgIter G τ η π i hp₀ m).isProbDist
    (isProbDist_qreBestResponse G τ π i)
    (singleAgentNpgIter_eq_softmax G hτ η π i hp₀ m ▸ isProportionalExp_softmax _)
    hprop_star
  have hdiff : ((fun a_i ↦
      (1 - η * τ) ^ m * (Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i)) +
        Real.log (G.qreBestResponse τ π i a_i)) -
      fun a_i ↦ Real.log (G.qreBestResponse τ π i a_i)) =
      ((1 - η * τ) ^ m) • fun a_i ↦ Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i) := by
    ext a_i; simp
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_pow] at h2
  calc
    ‖G.singleAgentNpgIter τ η π i p₀ m - G.qreBestResponse τ π i‖ ≤
        ‖fun a_i ↦ Real.log (G.singleAgentNpgIter τ η π i p₀ m a_i) -
          Real.log (G.qreBestResponse τ π i a_i)‖ := h1
    _ ≤ 2 * (|1 - η * τ| ^ m *
          ‖fun a_i ↦ Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i)‖) := h2
    _ = 2 * |1 - η * τ| ^ m *
          ‖fun a_i ↦ Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i)‖ := by ring

/-- Equation (3) (`eq:optimal_pi`): for fixed $\pi_{-i}$, $\tau \ne 0$, and $0 < \eta \tau < 1$,
the single-agent NPG iterates converge to the Boltzmann best response
$\pi_i^* \propto \exp(\bar{r}_i / \tau)$. -/
theorem tendsto_singleAgentNpgIter {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ η : ℝ} (hτ : τ ≠ 0)
    (h0 : 0 < η * τ) (h1 : η * τ < 1) (π : ∀ j, A j → ℝ) (i : Fin n)
    {p₀ : A i → ℝ} (hp₀ : IsPosProbDist p₀) :
    Filter.Tendsto (G.singleAgentNpgIter τ η π i p₀) Filter.atTop
      (nhds (G.qreBestResponse τ π i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlt : |1 - η * τ| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hpow : Filter.Tendsto (fun m : ℕ ↦ |1 - η * τ| ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt
  have hupper : Filter.Tendsto (fun m : ℕ ↦ 2 * |1 - η * τ| ^ m *
      ‖fun a_i ↦ Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i)‖)
      Filter.atTop (nhds 0) := by
    simpa using (hpow.const_mul (2 : ℝ)).mul_const
      ‖fun a_i ↦ Real.log (p₀ a_i) - Real.log (G.qreBestResponse τ π i a_i)‖
  exact squeeze_zero (fun m ↦ norm_nonneg _)
    (fun m ↦ norm_singleAgentNpgIter_sub_le G hτ η π i hp₀ m) hupper

end Papers.arxiv_2405_02769
