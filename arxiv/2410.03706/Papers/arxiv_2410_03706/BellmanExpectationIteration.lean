module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krame Kadurha, "Topological
   Foundations of Reinforcement Learning", arXiv:2410.03706 (v1),
   https://arxiv.org/abs/2410.03706. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import Papers.arxiv_2410_03706.BellmanContractionOperators

import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bellman Expectation Operators and Operator-Setting Policy Iteration

Formalization of Sections 4.3–4.4 of Chapter 4 ("Bellman Operators and Convergence of RL
algorithms", `chapter3.tex`, lines 137–215,
compiled as Chapter 4 in `main.tex`) of David Krame Kadurha, *Topological Foundations of
Reinforcement Learning*, `arXiv:2410.03706v1`, under standard Lean axioms, built on
`Papers.arxiv_2410_03706.BellmanContractionOperators` and canonical `Mathlib` / `PaperLib`
primitives.

## Main declarations

- **Section 4.3 — Bellman expectation operators**:
  `bellmanExpVOp`, `isNormContraction_bellmanExpVOp`, `bellmanExpVOp_mono`, `bellmanExpVFixedPoint`,
  `bellmanExpVFixedPoint_eq_stateValueFn`, `bellmanExpQOp`, `isNormContraction_bellmanExpQOp`,
  `bellmanExpQOp_mono`, `bellmanExpQFixedPoint`, `bellmanExpQFixedPoint_eq_actionValueFn`,
  `bellmanExpVFixedPoint_le_bellmanOptVFixedPoint`,
  `bellmanExpQFixedPoint_le_bellmanOptQFixedPoint`.
- **Section 4.4 — Policy evaluation and policy iteration in the operator setting**:
  `policyEvalVIterate`, `tendsto_policyEvalVIterate`, `policyEvalQIterate`,
  `tendsto_policyEvalQIterate`, `greedyImproveAction`, `greedyImprovePolicy`,
  `bellmanExpVFixedPoint_le_greedyImprovePolicy`, `policyLe_greedyImprovePolicy`,
  `bellmanExpVFixedPoint_eq_opt_of_greedyImprovePolicy_eq`,
  `bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt`,
  `exists_bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt`,
  `tendsto_bellmanExpVFixedPoint_iterate_greedyImprovePolicy`,
  `tendsto_bellmanExpQFixedPoint_iterate_greedyImprovePolicy`.
- **Two-state MDP witnesses**: `isNormContraction_canonicalTwoStateMDP`,
  `exists_bellmanOptFixedPoints_fin_two`.

## Source correspondence

- Section 4.3 (`chapter3.tex:137–190`, Eq. (4.3.1) `\label{eq:BellmanExpOperat}`, Prop. 4.3.1,
  Remark 4.3.2 Eq. (4.3.4) `\label{eq:BellExpeOperQValues}`):
  `bellmanExpVOp`, `norm_bellmanExpVOp_sub_le`, `isNormContraction_bellmanExpVOp`,
  `bellmanExpVOp_mono`, `bellmanExpVFixedPoint`, `bellmanExpVFixedPoint_eq_stateValueFn`,
  `bellmanExpQOp`, `norm_bellmanExpQOp_sub_le`, `isNormContraction_bellmanExpQOp`,
  `bellmanExpQOp_mono`, `bellmanExpQFixedPoint`, `sum_bellmanExpQFixedPoint_eq`,
  `bellmanExpQFixedPoint_eq_actionValueFn`.
- Section 4.4 (`chapter3.tex:191–213`):
  `policyEvalVIterate`, `tendsto_policyEvalVIterate`, `policyEvalQIterate`,
  `tendsto_policyEvalQIterate`, `greedyImproveAction`, `greedyImprovePolicy`,
  `bellmanExpVFixedPoint_le_greedyImprovePolicy`, `policyLe_greedyImprovePolicy`,
  `monotone_bellmanExpVFixedPoint_iterate_greedyImprovePolicy`,
  `bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt`,
  `tendsto_bellmanExpVFixedPoint_iterate_greedyImprovePolicy`,
  `tendsto_bellmanExpQFixedPoint_iterate_greedyImprovePolicy`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_03706

/-! ### Section 4.3: Bellman Expectation Operators -/

section BellmanExpVOperator
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Bellman expectation operator $\mathcal{T}^\pi_v : \mathcal{V} \to \mathcal{V}$ for state-value
functions under a stationary policy $\pi : S \to \mathrm{PMF}(A)$:
$(\mathcal{T}^\pi_v f)(s) = \sum_{a \in A} \pi(a \mid s)
[r(s, a) + \gamma \sum_{s' \in S} P(s' \mid s, a) f(s')]$. -/
def bellmanExpVOp (γ : ℝ) (π : S → PMF A) (f : S → ℝ) : S → ℝ :=
  ProbabilityTheory.randPolicyBellmanOp P r γ π f

lemma bellmanExpVOp_def (γ : ℝ) (π : S → PMF A) (f : S → ℝ) :
    bellmanExpVOp P r γ π f = ProbabilityTheory.randPolicyBellmanOp P r γ π f := (rfl)

/-- Expression of `bellmanExpVOp` in terms of `ProbabilityTheory.bellmanActionVal`. -/
lemma bellmanExpVOp_apply_bellmanActionVal (γ : ℝ) (π : S → PMF A) (f : S → ℝ) (s : S) :
    bellmanExpVOp P r γ π f s =
      ∑ a : A, (π s a).toReal * ProbabilityTheory.bellmanActionVal P r γ f s a :=
  ProbabilityTheory.randPolicyBellmanOp_apply P r γ π f s

/-- Pointwise evaluation formula for `bellmanExpVOp`. -/
@[simp, grind =] lemma bellmanExpVOp_apply (γ : ℝ) (π : S → PMF A) (f : S → ℝ) (s : S) :
    bellmanExpVOp P r γ π f s =
      ∑ a : A, (π s a).toReal * (r s a + γ * ∑ s' : S, (P s a s').toReal * f s') := by
  rw [bellmanExpVOp_apply_bellmanActionVal]; simp_rw [ProbabilityTheory.bellmanActionVal_def]

/-- Supremum-norm Lipschitz bound $\|\mathcal{T}^\pi_v u - \mathcal{T}^\pi_v v\|_\infty \le
\gamma \|u - v\|_\infty$ for $\gamma \ge 0$. -/
theorem norm_bellmanExpVOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (u v : S → ℝ) :
    ‖bellmanExpVOp P r γ π u - bellmanExpVOp P r γ π v‖ ≤ γ * ‖u - v‖ :=
  ProbabilityTheory.norm_randPolicyBellmanOp_sub_le P r hγ₀ π u v

/-- For $\gamma \in [0, 1)$, $\mathcal{T}^\pi_v$ is a $\gamma$-contraction on $S \to \mathbb{R}$. -/
theorem isNormContraction_bellmanExpVOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    IsNormContraction γ (bellmanExpVOp P r γ π) :=
  isNormContraction_iff.mpr ⟨hγ₀, hγ₁, norm_bellmanExpVOp_sub_le P r hγ₀ π⟩

/-- For $\gamma \ge 0$, $\mathcal{T}^\pi_v$ is monotonic: $u \le v \implies \mathcal{T}^\pi_v u \le
\mathcal{T}^\pi_v v$. -/
theorem bellmanExpVOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) :
    Monotone (bellmanExpVOp P r γ π) := ProbabilityTheory.randPolicyBellmanOp_mono P r hγ₀ π

/-- Unique policy state-value fixed point $v_\pi \in \mathcal{V}$ of $\mathcal{T}^\pi_v$ for
$\gamma \in [0, 1)$. -/
def bellmanExpVFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : S → ℝ :=
  ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ π

lemma bellmanExpVFixedPoint_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ π = ProbabilityTheory.randPolicyValue P r hγ₀ hγ₁ π := (rfl)

/-- Identification of `bellmanExpVFixedPoint` with the Banach fixed point of
`isNormContraction_bellmanExpVOp`. -/
lemma bellmanExpVFixedPoint_eq_fixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ π =
      (isNormContraction_bellmanExpVOp P r hγ₀ hγ₁ π).fixedPoint :=
  (ProbabilityTheory.randPolicyValue_unique P r hγ₀ hγ₁ π
    (isNormContraction_bellmanExpVOp P r hγ₀ hγ₁ π).isFixedPt_fixedPoint).symm

/-- Bridge identifying `bellmanExpVFixedPoint` with `stateValueFn`. -/
theorem bellmanExpVFixedPoint_eq_stateValueFn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : bellmanExpVFixedPoint P r hγ₀ hγ₁ π = stateValueFn P r hγ₀ hγ₁ π := by
  rw [bellmanExpVFixedPoint_def, stateValueFn_def]

/-- Bellman expectation fixed-point equation $\mathcal{T}^\pi_v v_\pi = v_\pi$. -/
@[simp, grind =] theorem bellmanExpVOp_bellmanExpVFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    bellmanExpVOp P r γ π (bellmanExpVFixedPoint P r hγ₀ hγ₁ π) =
      bellmanExpVFixedPoint P r hγ₀ hγ₁ π :=
  ProbabilityTheory.randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ π

/-- Uniqueness of the fixed point $v_\pi$ of $\mathcal{T}^\pi_v$. -/
theorem bellmanExpVFixedPoint_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {v : S → ℝ} (hv : bellmanExpVOp P r γ π v = v) : v = bellmanExpVFixedPoint P r hγ₀ hγ₁ π :=
  ProbabilityTheory.randPolicyValue_unique P r hγ₀ hγ₁ π hv

/-- Geometric convergence rate $\|(\mathcal{T}^\pi_v)^{[n]} f_0 - v_\pi\|_\infty \le
\gamma^n \|f_0 - v_\pi\|_\infty$. -/
theorem norm_iterate_bellmanExpVOp_sub_fixedPoint_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (f₀ : S → ℝ) (n : ℕ) :
    ‖(bellmanExpVOp P r γ π)^[n] f₀ - bellmanExpVFixedPoint P r hγ₀ hγ₁ π‖ ≤
      γ ^ n * ‖f₀ - bellmanExpVFixedPoint P r hγ₀ hγ₁ π‖ := by
  rw [bellmanExpVFixedPoint_eq_fixedPoint]
  exact (isNormContraction_bellmanExpVOp P r hγ₀ hγ₁ π).norm_iterate_sub_fixedPoint_le f₀ n

/-- The iterates $f_n = (\mathcal{T}^\pi_v)^{[n]} f_0$ converge to $v_\pi$ for every $f_0 \in
\mathcal{V}$. -/
theorem tendsto_iterate_bellmanExpVOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (f₀ : S → ℝ) :
    Filter.Tendsto (fun n ↦ (bellmanExpVOp P r γ π)^[n] f₀) Filter.atTop
      (𝓝 (bellmanExpVFixedPoint P r hγ₀ hγ₁ π)) := by
  rw [bellmanExpVFixedPoint_eq_fixedPoint]
  exact (isNormContraction_bellmanExpVOp P r hγ₀ hγ₁ π).tendsto_iterate_fixedPoint f₀

end BellmanExpVOperator

section BellmanExpQOperator
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Bellman expectation operator $\mathcal{T}^\pi_Q : \mathcal{Q} \to \mathcal{Q}$ for action-value
functions under a stationary policy $\pi : S \to \mathrm{PMF}(A)$:
$(\mathcal{T}^\pi_Q f)(s, a) = r(s, a) + \gamma \sum_{s' \in S} P(s' \mid s, a)
\sum_{a' \in A} \pi(a' \mid s') f(s', a')$. -/
def bellmanExpQOp (γ : ℝ) (π : S → PMF A) (f : S × A → ℝ) : S × A → ℝ :=
  ProbabilityTheory.randPolicyQBellmanOp P r γ π f

lemma bellmanExpQOp_def (γ : ℝ) (π : S → PMF A) (f : S × A → ℝ) :
    bellmanExpQOp P r γ π f = ProbabilityTheory.randPolicyQBellmanOp P r γ π f := (rfl)

/-- Pointwise relation between `bellmanExpQOp` and `ProbabilityTheory.bellmanActionVal`. -/
lemma bellmanExpQOp_eq_bellmanActionVal (γ : ℝ) (π : S → PMF A) (f : S × A → ℝ) (s : S) (a : A) :
    bellmanExpQOp P r γ π f (s, a) =
      ProbabilityTheory.bellmanActionVal P r γ
        (fun s' ↦ ∑ a' : A, (π s' a').toReal * f (s', a')) s a :=
  ProbabilityTheory.randPolicyQBellmanOp_apply P r γ π f (s, a)

@[simp, grind =] lemma bellmanExpQOp_apply (γ : ℝ) (π : S → PMF A) (f : S × A → ℝ) (sa : S × A) :
    bellmanExpQOp P r γ π f sa = r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
      (∑ a' : A, (π s' a').toReal * f (s', a')) := by
  rw [bellmanExpQOp_eq_bellmanActionVal, ProbabilityTheory.bellmanActionVal_def]

/-- For $\gamma \ge 0$, $\mathcal{T}^\pi_Q$ is monotonic: $u \le v \implies \mathcal{T}^\pi_Q u \le
\mathcal{T}^\pi_Q v$. -/
theorem bellmanExpQOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) :
    Monotone (bellmanExpQOp P r γ π) :=
  ProbabilityTheory.randPolicyQBellmanOp_mono P r hγ₀ π

/-- Constant-shift equivariance $\mathcal{T}^\pi_Q(f + c\,\mathbf{1}_{S \times A}) =
\mathcal{T}^\pi_Q f + \gamma c\,\mathbf{1}_{S \times A}$. -/
theorem bellmanExpQOp_add_const (γ : ℝ) (π : S → PMF A) (f : S × A → ℝ) (c : ℝ) :
    bellmanExpQOp P r γ π (f + Function.const (S × A) c) =
      bellmanExpQOp P r γ π f + Function.const (S × A) (γ * c) :=
  ProbabilityTheory.randPolicyQBellmanOp_add_const P r γ π f c

/-- Supremum-norm Lipschitz bound $\|\mathcal{T}^\pi_Q u - \mathcal{T}^\pi_Q v\|_\infty \le
\gamma \|u - v\|_\infty$ for $\gamma \ge 0$. -/
theorem norm_bellmanExpQOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (u v : S × A → ℝ) :
    ‖bellmanExpQOp P r γ π u - bellmanExpQOp P r γ π v‖ ≤ γ * ‖u - v‖ :=
  ProbabilityTheory.norm_randPolicyQBellmanOp_sub_le P r hγ₀ π u v

/-- For $\gamma \in [0, 1)$, $\mathcal{T}^\pi_Q$ is a $\gamma$-contraction on $S \times A \to
\mathbb{R}$. -/
theorem isNormContraction_bellmanExpQOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    IsNormContraction γ (bellmanExpQOp P r γ π) :=
  isNormContraction_iff.mpr ⟨hγ₀, hγ₁, norm_bellmanExpQOp_sub_le P r hγ₀ π⟩

/-- Unique policy action-value fixed point $q_\pi \in \mathcal{Q}$ of $\mathcal{T}^\pi_Q$ for
$\gamma \in [0, 1)$. -/
def bellmanExpQFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : S × A → ℝ :=
  ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π

lemma bellmanExpQFixedPoint_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π = ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π :=
  (rfl)

/-- Identification of `bellmanExpQFixedPoint` with the Banach fixed point of
`isNormContraction_bellmanExpQOp`. -/
lemma bellmanExpQFixedPoint_eq_fixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π =
      (isNormContraction_bellmanExpQOp P r hγ₀ hγ₁ π).fixedPoint :=
  (ProbabilityTheory.randPolicyQValue_unique P r hγ₀ hγ₁ π
    (isNormContraction_bellmanExpQOp P r hγ₀ hγ₁ π).isFixedPt_fixedPoint).symm

/-- Action-value Bellman expectation fixed-point equation $\mathcal{T}^\pi_Q q_\pi = q_\pi$. -/
@[simp, grind =] theorem bellmanExpQOp_bellmanExpQFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    bellmanExpQOp P r γ π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) =
      bellmanExpQFixedPoint P r hγ₀ hγ₁ π :=
  ProbabilityTheory.randPolicyQBellmanOp_randPolicyQValue P r hγ₀ hγ₁ π

/-- Uniqueness of the fixed point $q_\pi$ of $\mathcal{T}^\pi_Q$. -/
theorem bellmanExpQFixedPoint_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    {q : S × A → ℝ} (hq : bellmanExpQOp P r γ π q = q) :
    q = bellmanExpQFixedPoint P r hγ₀ hγ₁ π :=
  ProbabilityTheory.randPolicyQValue_unique P r hγ₀ hγ₁ π hq

/-- Geometric convergence rate $\|(\mathcal{T}^\pi_Q)^{[n]} q_0 - q_\pi\|_\infty \le
\gamma^n \|q_0 - q_\pi\|_\infty$. -/
theorem norm_iterate_bellmanExpQOp_sub_fixedPoint_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (q₀ : S × A → ℝ) (n : ℕ) :
    ‖(bellmanExpQOp P r γ π)^[n] q₀ - bellmanExpQFixedPoint P r hγ₀ hγ₁ π‖ ≤
      γ ^ n * ‖q₀ - bellmanExpQFixedPoint P r hγ₀ hγ₁ π‖ := by
  rw [bellmanExpQFixedPoint_eq_fixedPoint]
  exact (isNormContraction_bellmanExpQOp P r hγ₀ hγ₁ π).norm_iterate_sub_fixedPoint_le q₀ n

/-- The iterates $q_n = (\mathcal{T}^\pi_Q)^{[n]} q_0$ converge to $q_\pi$ for every $q_0 \in
\mathcal{Q}$. -/
theorem tendsto_iterate_bellmanExpQOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (q₀ : S × A → ℝ) :
    Filter.Tendsto (fun n ↦ (bellmanExpQOp P r γ π)^[n] q₀) Filter.atTop
      (𝓝 (bellmanExpQFixedPoint P r hγ₀ hγ₁ π)) :=
  ProbabilityTheory.tendsto_iterate_randPolicyQBellmanOp P r hγ₀ hγ₁ π q₀

/-- State-action expectation duality: $q_\pi(s, a)$ equals `bellmanActionVal` of $v_\pi$. -/
theorem bellmanExpQFixedPoint_eq_bellmanActionVal {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, a) =
      ProbabilityTheory.bellmanActionVal P r γ (bellmanExpVFixedPoint P r hγ₀ hγ₁ π) s a :=
  ProbabilityTheory.randPolicyQValue_eq_bellmanActionVal P r hγ₀ hγ₁ π (s, a)

/-- Explicit expansion $q_\pi(s, a) = r(s, a) + \gamma \sum_{s' \in S} P(s' \mid s, a)
v_\pi(s')$. -/
theorem bellmanExpQFixedPoint_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) (a : A) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, a) =
      r s a + γ * ∑ s' : S, (P s a s').toReal * bellmanExpVFixedPoint P r hγ₀ hγ₁ π s' := by
  rw [bellmanExpQFixedPoint_eq_bellmanActionVal, ProbabilityTheory.bellmanActionVal_def]

/-- Averaging $q_\pi(s, a)$ against $\pi(a \mid s)$ recovers $v_\pi(s)$:
$\sum_{a \in A} \pi(a \mid s) q_\pi(s, a) = v_\pi(s)$. -/
theorem sum_bellmanExpQFixedPoint_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (s : S) :
    ∑ a : A, (π s a).toReal * bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, a) =
      bellmanExpVFixedPoint P r hγ₀ hγ₁ π s :=
  ProbabilityTheory.sum_randPolicyQValue_eq_randPolicyValue P r hγ₀ hγ₁ π s

/-- Bridge identifying `bellmanExpQFixedPoint` at `(s, a)` with `actionValueFn`. -/
theorem bellmanExpQFixedPoint_eq_actionValueFn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, a) = actionValueFn P r hγ₀ hγ₁ π s a := by
  rw [bellmanExpQFixedPoint_eq_bellmanActionVal, actionValueFn_def,
    bellmanExpVFixedPoint_eq_stateValueFn]

/-- Every policy state-value fixed point is bounded above by $v^*$: $v_\pi \le v^*$. -/
theorem bellmanExpVFixedPoint_le_bellmanOptVFixedPoint [Nonempty A] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ π ≤ bellmanOptVFixedPoint P r hγ₀ hγ₁ := by
  rw [bellmanExpVFixedPoint_def, bellmanOptVFixedPoint_def]
  exact ProbabilityTheory.randPolicyValue_le_optValue P r hγ₀ hγ₁ π

/-- Every policy action-value fixed point is bounded above by $q^*$: $q_\pi \le q^*$. -/
theorem bellmanExpQFixedPoint_le_bellmanOptQFixedPoint [Nonempty A] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π ≤ bellmanOptQFixedPoint P r hγ₀ hγ₁ := by
  rw [bellmanExpQFixedPoint_def, bellmanOptQFixedPoint_def]
  exact ProbabilityTheory.randPolicyQValue_le_optQValue P r hγ₀ hγ₁ π

end BellmanExpQOperator

/-! ### Section 4.4: Policy Evaluation and Policy Iteration in the Operator Setting -/

section PolicyEvaluation
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Iterative state-value policy evaluation sequence $v_k = (\mathcal{T}^\pi_v)^{[k]} v_0$. -/
def policyEvalVIterate (γ : ℝ) (π : S → PMF A) (v₀ : S → ℝ) (k : ℕ) : S → ℝ :=
  (bellmanExpVOp P r γ π)^[k] v₀

lemma policyEvalVIterate_def (γ : ℝ) (π : S → PMF A) (v₀ : S → ℝ) (k : ℕ) :
    policyEvalVIterate P r γ π v₀ k = (bellmanExpVOp P r γ π)^[k] v₀ := (rfl)

@[simp, grind =] lemma policyEvalVIterate_zero (γ : ℝ) (π : S → PMF A) (v₀ : S → ℝ) :
    policyEvalVIterate P r γ π v₀ 0 = v₀ := (rfl)

@[simp, grind =] lemma policyEvalVIterate_succ (γ : ℝ) (π : S → PMF A) (v₀ : S → ℝ) (k : ℕ) :
    policyEvalVIterate P r γ π v₀ (k + 1) =
      bellmanExpVOp P r γ π (policyEvalVIterate P r γ π v₀ k) :=
  Function.iterate_succ_apply' (bellmanExpVOp P r γ π) k v₀

/-- State-value policy evaluation $v_{k+1} = \mathcal{T}^\pi_v v_k$ converges to $v_\pi$ for any
initial $v_0 \in \mathcal{V}$. -/
theorem tendsto_policyEvalVIterate {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (v₀ : S → ℝ) :
    Filter.Tendsto (policyEvalVIterate P r γ π v₀) Filter.atTop
      (𝓝 (bellmanExpVFixedPoint P r hγ₀ hγ₁ π)) :=
  tendsto_iterate_bellmanExpVOp P r hγ₀ hγ₁ π v₀

/-- Iterative action-value policy evaluation sequence $q_k = (\mathcal{T}^\pi_Q)^{[k]} q_0$. -/
def policyEvalQIterate (γ : ℝ) (π : S → PMF A) (q₀ : S × A → ℝ) (k : ℕ) : S × A → ℝ :=
  (bellmanExpQOp P r γ π)^[k] q₀

lemma policyEvalQIterate_def (γ : ℝ) (π : S → PMF A) (q₀ : S × A → ℝ) (k : ℕ) :
    policyEvalQIterate P r γ π q₀ k = (bellmanExpQOp P r γ π)^[k] q₀ := (rfl)

@[simp, grind =] lemma policyEvalQIterate_zero (γ : ℝ) (π : S → PMF A) (q₀ : S × A → ℝ) :
    policyEvalQIterate P r γ π q₀ 0 = q₀ := (rfl)

@[simp, grind =] lemma policyEvalQIterate_succ (γ : ℝ) (π : S → PMF A) (q₀ : S × A → ℝ) (k : ℕ) :
    policyEvalQIterate P r γ π q₀ (k + 1) =
      bellmanExpQOp P r γ π (policyEvalQIterate P r γ π q₀ k) :=
  Function.iterate_succ_apply' (bellmanExpQOp P r γ π) k q₀

/-- Action-value policy evaluation $q_{k+1} = \mathcal{T}^\pi_Q q_k$ converges to $q_\pi$ for any
initial $q_0 \in \mathcal{Q}$. -/
theorem tendsto_policyEvalQIterate {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (q₀ : S × A → ℝ) :
    Filter.Tendsto (policyEvalQIterate P r γ π q₀) Filter.atTop
      (𝓝 (bellmanExpQFixedPoint P r hγ₀ hγ₁ π)) :=
  tendsto_iterate_bellmanExpQOp P r hγ₀ hγ₁ π q₀

end PolicyEvaluation

section PolicyIteration
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Greedy action selector $\mathrm{argmax}_{a \in A} q_\pi(s, a)$ with respect to $\pi$. -/
def greedyImproveAction {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : S → A :=
  ProbabilityTheory.greedyPolicy P r γ (bellmanExpVFixedPoint P r hγ₀ hγ₁ π)

lemma greedyImproveAction_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    greedyImproveAction P r hγ₀ hγ₁ π =
      ProbabilityTheory.greedyPolicy P r γ (bellmanExpVFixedPoint P r hγ₀ hγ₁ π) := (rfl)

/-- One step of greedy policy improvement $\pi_{i+1}(s) = \delta_{\mathrm{argmax}_{a \in A}
q_{\pi_i}(s, a)}$. -/
def greedyImprovePolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : S → PMF A :=
  fun s ↦ PMF.pure (greedyImproveAction P r hγ₀ hγ₁ π s)

lemma greedyImprovePolicy_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    greedyImprovePolicy P r hγ₀ hγ₁ π =
      fun s ↦ PMF.pure (greedyImproveAction P r hγ₀ hγ₁ π s) := (rfl)

@[simp, grind =] lemma greedyImprovePolicy_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) :
    greedyImprovePolicy P r hγ₀ hγ₁ π s = PMF.pure (greedyImproveAction P r hγ₀ hγ₁ π s) := (rfl)

/-- Bridge expressing `greedyImprovePolicy` via `deterministicToStochastic`. -/
theorem greedyImprovePolicy_eq_deterministicToStochastic {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    greedyImprovePolicy P r hγ₀ hγ₁ π =
      deterministicToStochastic (greedyImproveAction P r hγ₀ hγ₁ π) := by
  rw [greedyImprovePolicy_def, deterministicToStochastic_def]

/-- The greedy action `greedyImproveAction P r hγ₀ hγ₁ π s` attains $\max_{a \in A} q_\pi(s, a)$. -/
@[simp, grind =] theorem bellmanExpQFixedPoint_greedyImproveAction {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, greedyImproveAction P r hγ₀ hγ₁ π s) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, a)) := by
  simp_rw [bellmanExpQFixedPoint_eq_bellmanActionVal P r hγ₀ hγ₁ π s]
  rw [greedyImproveAction_def, ProbabilityTheory.bellmanActionVal_greedyPolicy]

/-- Every $q_\pi(s, a)$ is bounded above by $q_\pi(s, \mathrm{greedyImproveAction}(\pi)(s))$. -/
theorem le_bellmanExpQFixedPoint_greedyImproveAction {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (s : S) (a : A) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, a) ≤
      bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, greedyImproveAction P r hγ₀ hγ₁ π s) := by
  rw [bellmanExpQFixedPoint_greedyImproveAction]
  exact Finset.le_sup' (fun b : A ↦ bellmanExpQFixedPoint P r hγ₀ hγ₁ π (s, b))
    (Finset.mem_univ a)

/-- Applying $\mathcal{T}^{\pi'}_v$ of the greedily improved policy $\pi'$ to $v_\pi$ yields
$\mathcal{T}^*_v v_\pi$. -/
@[simp, grind =] theorem bellmanExpVOp_greedyImprovePolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    bellmanExpVOp P r γ (greedyImprovePolicy P r hγ₀ hγ₁ π)
        (bellmanExpVFixedPoint P r hγ₀ hγ₁ π) =
      bellmanOptVOp P r γ (bellmanExpVFixedPoint P r hγ₀ hγ₁ π) := by
  rw [bellmanExpVOp_def, bellmanOptVOp_def, greedyImprovePolicy_def,
    ProbabilityTheory.randPolicyBellmanOp_pure]
  exact ProbabilityTheory.isGreedyPolicy_iff.mp
    (ProbabilityTheory.isGreedyPolicy_greedyPolicy P r γ (bellmanExpVFixedPoint P r hγ₀ hγ₁ π))

/-- Monotone one-step Bellman improvement $v_\pi \le \mathcal{T}^{\pi'}_v v_\pi$ for
$\pi' = \mathrm{greedyImprovePolicy}(\pi)$. -/
theorem bellmanExpVFixedPoint_le_bellmanExpVOp_greedyImprovePolicy {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ π ≤
      bellmanExpVOp P r γ (greedyImprovePolicy P r hγ₀ hγ₁ π)
        (bellmanExpVFixedPoint P r hγ₀ hγ₁ π) := by
  rw [bellmanExpVOp_greedyImprovePolicy, bellmanOptVOp_def]
  exact (bellmanExpVOp_bellmanExpVFixedPoint P r hγ₀ hγ₁ π).symm.trans_le
    (ProbabilityTheory.randPolicyBellmanOp_le_optBellmanOp P r γ π _)

/-- Policy improvement for state values: $v_\pi \le v_{\mathrm{greedyImprovePolicy}(\pi)}$. -/
theorem bellmanExpVFixedPoint_le_greedyImprovePolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ π ≤
      bellmanExpVFixedPoint P r hγ₀ hγ₁ (greedyImprovePolicy P r hγ₀ hγ₁ π) :=
  ProbabilityTheory.le_randPolicyValue_of_le_randPolicyBellmanOp P r hγ₀ hγ₁
    (greedyImprovePolicy P r hγ₀ hγ₁ π)
    (bellmanExpVFixedPoint_le_bellmanExpVOp_greedyImprovePolicy P r hγ₀ hγ₁ π)

/-- Greedy policy improvement dominates the input policy with respect to `PolicyLe`. -/
theorem policyLe_greedyImprovePolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    PolicyLe P r hγ₀ hγ₁ π (greedyImprovePolicy P r hγ₀ hγ₁ π) := by
  rw [policyLe_iff]; intro s; simp_rw [← bellmanExpVFixedPoint_eq_stateValueFn]
  exact bellmanExpVFixedPoint_le_greedyImprovePolicy P r hγ₀ hγ₁ π s

/-- Policy improvement for action values: $q_\pi \le q_{\mathrm{greedyImprovePolicy}(\pi)}$. -/
theorem bellmanExpQFixedPoint_le_greedyImprovePolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π ≤
      bellmanExpQFixedPoint P r hγ₀ hγ₁ (greedyImprovePolicy P r hγ₀ hγ₁ π) := by
  intro ⟨s, a⟩
  rw [bellmanExpQFixedPoint_eq_bellmanActionVal P r hγ₀ hγ₁ π s a,
    bellmanExpQFixedPoint_eq_bellmanActionVal P r hγ₀ hγ₁ (greedyImprovePolicy P r hγ₀ hγ₁ π) s a]
  exact ProbabilityTheory.bellmanActionVal_mono P r hγ₀
    (bellmanExpVFixedPoint_le_greedyImprovePolicy P r hγ₀ hγ₁ π) s a

/-- The sequence $i \mapsto v_{\pi_i}$ with $\pi_i = (\mathrm{greedyImprovePolicy})^{[i]} \pi_0$ is
monotonically non-decreasing. -/
theorem monotone_bellmanExpVFixedPoint_iterate_greedyImprovePolicy {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) :
    Monotone (fun i ↦
      bellmanExpVFixedPoint P r hγ₀ hγ₁ ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀)) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [Function.iterate_succ_apply']
  exact bellmanExpVFixedPoint_le_greedyImprovePolicy P r hγ₀ hγ₁
    ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀)

/-- Every policy-iteration state-value function $v_{\pi_i}$ is bounded above by $v^*$. -/
theorem bellmanExpVFixedPoint_iterate_greedyImprovePolicy_le_opt {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) (i : ℕ) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀) ≤
      bellmanOptVFixedPoint P r hγ₀ hγ₁ :=
  bellmanExpVFixedPoint_le_bellmanOptVFixedPoint P r hγ₀ hγ₁
    ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀)

/-- If greedy policy improvement stabilizes in state value ($v_{\pi'} = v_\pi$), then $v_\pi =
v^*$. -/
theorem bellmanExpVFixedPoint_eq_opt_of_greedyImprovePolicy_eq {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (h : bellmanExpVFixedPoint P r hγ₀ hγ₁ (greedyImprovePolicy P r hγ₀ hγ₁ π) =
      bellmanExpVFixedPoint P r hγ₀ hγ₁ π) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ π = bellmanOptVFixedPoint P r hγ₀ hγ₁ := by
  apply bellmanOptVFixedPoint_unique P r hγ₀ hγ₁
  rw [← bellmanExpVOp_greedyImprovePolicy P r hγ₀ hγ₁ π]
  exact (congr_arg (bellmanExpVOp P r γ (greedyImprovePolicy P r hγ₀ hγ₁ π)) h.symm).trans
    ((bellmanExpVOp_bellmanExpVFixedPoint P r hγ₀ hγ₁ (greedyImprovePolicy P r hγ₀ hγ₁ π)).trans h)

/-- If greedy policy improvement stabilizes in state value ($v_{\pi'} = v_\pi$), then $q_\pi =
q^*$. -/
theorem bellmanExpQFixedPoint_eq_opt_of_greedyImprovePolicy_eq {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (h : bellmanExpVFixedPoint P r hγ₀ hγ₁ (greedyImprovePolicy P r hγ₀ hγ₁ π) =
      bellmanExpVFixedPoint P r hγ₀ hγ₁ π) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π = bellmanOptQFixedPoint P r hγ₀ hγ₁ := by
  ext ⟨s, a⟩
  rw [bellmanExpQFixedPoint_eq_bellmanActionVal P r hγ₀ hγ₁ π s a,
    bellmanOptQFixedPoint_eq_bellmanActionVal P r hγ₀ hγ₁ s a,
    bellmanExpVFixedPoint_eq_opt_of_greedyImprovePolicy_eq P r hγ₀ hγ₁ h]

/-- Any fixed-point policy $\pi$ of `greedyImprovePolicy` attains $v_\pi = v^*$. -/
theorem bellmanExpVFixedPoint_eq_opt_of_isFixedPt_greedyImprovePolicy {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (h : greedyImprovePolicy P r hγ₀ hγ₁ π = π) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ π = bellmanOptVFixedPoint P r hγ₀ hγ₁ :=
  bellmanExpVFixedPoint_eq_opt_of_greedyImprovePolicy_eq P r hγ₀ hγ₁ (congr_arg _ h)

/-- Any fixed-point policy $\pi$ of `greedyImprovePolicy` attains $q_\pi = q^*$. -/
theorem bellmanExpQFixedPoint_eq_opt_of_isFixedPt_greedyImprovePolicy {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → PMF A}
    (h : greedyImprovePolicy P r hγ₀ hγ₁ π = π) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ π = bellmanOptQFixedPoint P r hγ₀ hγ₁ :=
  bellmanExpQFixedPoint_eq_opt_of_greedyImprovePolicy_eq P r hγ₀ hγ₁ (congr_arg _ h)

/-- Exact finite-step convergence of policy iteration on a finite MDP: from any initial stochastic
policy $\pi_0$, after at most $|A|^{|S|}$ greedy policy-improvement steps every iterate
$\pi_i = (\mathrm{greedyImprovePolicy})^{[i]} \pi_0$ attains $v_{\pi_i} = v^*$. -/
theorem bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) {i : ℕ}
    (hi : Fintype.card A ^ Fintype.card S ≤ i) :
    bellmanExpVFixedPoint P r hγ₀ hγ₁ ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ := by
  classical
  let G := greedyImprovePolicy P r hγ₀ hγ₁
  let dSeq : ℕ → S → A := fun m ↦ greedyImproveAction P r hγ₀ hγ₁ (G^[m] π₀)
  have hG_succ : ∀ m : ℕ, G^[m + 1] π₀ = deterministicToStochastic (dSeq m) := fun m ↦ by
    rw [Function.iterate_succ_apply']
    exact greedyImprovePolicy_eq_deterministicToStochastic P r hγ₀ hγ₁ (G^[m] π₀)
  have hcard :
      Fintype.card (S → A) < Fintype.card (Fin (Fintype.card A ^ Fintype.card S + 1)) := by
    simp
  obtain ⟨x, y, hne, hxy_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : Fin (Fintype.card A ^ Fintype.card S + 1) ↦ dSeq m.val) hcard
  have hex : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card A ^ Fintype.card S ∧ dSeq a = dSeq b := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨x.val, y.val, hlt, Nat.le_of_lt_succ y.isLt, hxy_eq⟩
    · exact ⟨y.val, x.val, hlt, Nat.le_of_lt_succ x.isLt, hxy_eq.symm⟩
  obtain ⟨a, b, hab, hb, hdab⟩ := hex
  have hpol_eq : G^[a + 1] π₀ = G^[b + 1] π₀ := by rw [hG_succ, hG_succ, hdab]
  have hmono := monotone_bellmanExpVFixedPoint_iterate_greedyImprovePolicy P r hγ₀ hγ₁ π₀
  have hstab : bellmanExpVFixedPoint P r hγ₀ hγ₁ (G (G^[a + 1] π₀)) =
      bellmanExpVFixedPoint P r hγ₀ hγ₁ (G^[a + 1] π₀) := by
    rw [← Function.iterate_succ_apply' G (a + 1) π₀]
    refine le_antisymm ?_ (hmono (Nat.le_succ (a + 1)))
    exact (hmono (by omega : a + 1 + 1 ≤ b + 1)).trans_eq (by rw [hpol_eq])
  have hopt_a : bellmanExpVFixedPoint P r hγ₀ hγ₁ (G^[a + 1] π₀) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ :=
    bellmanExpVFixedPoint_eq_opt_of_greedyImprovePolicy_eq P r hγ₀ hγ₁ hstab
  refine le_antisymm
    (bellmanExpVFixedPoint_iterate_greedyImprovePolicy_le_opt P r hγ₀ hγ₁ π₀ i) ?_
  rw [← hopt_a]; exact hmono (by omega)

/-- Exact finite-step convergence of policy iteration for action values: for every
$i \ge |A|^{|S|}$, $q_{\pi_i} = q^*$. -/
theorem bellmanExpQFixedPoint_iterate_greedyImprovePolicy_eq_opt {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) {i : ℕ}
    (hi : Fintype.card A ^ Fintype.card S ≤ i) :
    bellmanExpQFixedPoint P r hγ₀ hγ₁ ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀) =
      bellmanOptQFixedPoint P r hγ₀ hγ₁ := by
  ext ⟨s, a⟩
  rw [bellmanExpQFixedPoint_eq_bellmanActionVal, bellmanOptQFixedPoint_eq_bellmanActionVal,
    bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt P r hγ₀ hγ₁ π₀ hi]

/-- Policy iteration stabilizes in finitely many steps at the optimal state-value function $v^*$. -/
theorem exists_bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) :
    ∃ N : ℕ, ∀ i ≥ N,
      bellmanExpVFixedPoint P r hγ₀ hγ₁ ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀) =
        bellmanOptVFixedPoint P r hγ₀ hγ₁ :=
  ⟨Fintype.card A ^ Fintype.card S,
    fun _ hi ↦ bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt P r hγ₀ hγ₁ π₀ hi⟩

/-- As $i \to \infty$, the state-value functions $v_{\pi_i}$ generated by policy iteration converge
to $v^*$. -/
theorem tendsto_bellmanExpVFixedPoint_iterate_greedyImprovePolicy {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) :
    Filter.Tendsto
      (fun i ↦ bellmanExpVFixedPoint P r hγ₀ hγ₁ ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀))
      Filter.atTop (𝓝 (bellmanOptVFixedPoint P r hγ₀ hγ₁)) :=
  tendsto_atTop_of_eventually_const
    (fun _ hi ↦ bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt P r hγ₀ hγ₁ π₀ hi)

/-- As $i \to \infty$, the action-value functions $q_{\pi_i}$ generated by policy iteration converge
to $q^*$. -/
theorem tendsto_bellmanExpQFixedPoint_iterate_greedyImprovePolicy {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) :
    Filter.Tendsto
      (fun i ↦ bellmanExpQFixedPoint P r hγ₀ hγ₁ ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀))
      Filter.atTop (𝓝 (bellmanOptQFixedPoint P r hγ₀ hγ₁)) :=
  tendsto_atTop_of_eventually_const
    (fun _ hi ↦ bellmanExpQFixedPoint_iterate_greedyImprovePolicy_eq_opt P r hγ₀ hγ₁ π₀ hi)

/-- Every policy-iteration iterate $\pi_i = (\mathrm{greedyImprovePolicy})^{[i]} \pi_0$ with
$i \ge |A|^{|S|}$ dominates every stationary policy $\pi$ under `PolicyLe`. -/
theorem policyLe_iterate_greedyImprovePolicy_of_pow_le {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₀ : S → PMF A) {i : ℕ}
    (hi : Fintype.card A ^ Fintype.card S ≤ i) (π : S → PMF A) :
    PolicyLe P r hγ₀ hγ₁ π ((greedyImprovePolicy P r hγ₀ hγ₁)^[i] π₀) := by
  rw [policyLe_iff]; intro s; simp_rw [← bellmanExpVFixedPoint_eq_stateValueFn]
  rw [bellmanExpVFixedPoint_iterate_greedyImprovePolicy_eq_opt P r hγ₀ hγ₁ π₀ hi]
  exact bellmanExpVFixedPoint_le_bellmanOptVFixedPoint P r hγ₀ hγ₁ π s

end PolicyIteration

/-! ### Concrete Non-Vacuity Witnesses on a Two-State, Two-Action MDP -/

section FinTwoBenchmark

/-- Both Bellman optimality operators associated with `canonicalTwoStateMDP` are
$\gamma$-contractions whose state-value fixed point agrees with `optimalStateValueFn`. -/
theorem isNormContraction_canonicalTwoStateMDP :
    IsNormContraction canonicalTwoStateMDP.γ
      (bellmanOptVOp canonicalTwoStateMDP.P canonicalTwoStateMDP.reward canonicalTwoStateMDP.γ) ∧
    IsNormContraction canonicalTwoStateMDP.γ
      (bellmanOptQOp canonicalTwoStateMDP.P canonicalTwoStateMDP.reward canonicalTwoStateMDP.γ) ∧
    bellmanOptVFixedPoint canonicalTwoStateMDP.P canonicalTwoStateMDP.reward
      canonicalTwoStateMDP.γ_nonneg canonicalTwoStateMDP.γ_lt_one =
      optimalStateValueFn canonicalTwoStateMDP.P canonicalTwoStateMDP.reward
        canonicalTwoStateMDP.γ_nonneg canonicalTwoStateMDP.γ_lt_one :=
  ⟨canonicalTwoStateMDP.isNormContraction_bellmanOptVOp,
    canonicalTwoStateMDP.isNormContraction_bellmanOptQOp,
    canonicalTwoStateMDP.bellmanOptVFixedPoint_eq_optimalStateValueFn⟩

/-- Concrete non-vacuity witness on `Fin 2`: a two-state, two-action discounted `MDP` at
$\gamma = 1 / 2$ whose Bellman optimality operators $\mathcal{T}^*_v$ and $\mathcal{T}^*_Q$ are
norm contractions with explicit non-constant fixed points $v^*(0) = 1$, $v^*(1) = 2$,
$q^*(0, 0) = 1 / 2$, $q^*(0, 1) = 1$, and $q^*(1, 1) = 2$. -/
theorem exists_bellmanOptFixedPoints_fin_two :
    ∃ M : MDP (Fin 2) (Fin 2),
      M.γ = 1 / 2 ∧
      IsNormContraction M.γ (bellmanOptVOp M.P M.reward M.γ) ∧
      IsNormContraction M.γ (bellmanOptQOp M.P M.reward M.γ) ∧
      bellmanOptVFixedPoint M.P M.reward M.γ_nonneg M.γ_lt_one 0 = 1 ∧
      bellmanOptVFixedPoint M.P M.reward M.γ_nonneg M.γ_lt_one 1 = 2 ∧
      bellmanOptQFixedPoint M.P M.reward M.γ_nonneg M.γ_lt_one (0, 0) = 1 / 2 ∧
      bellmanOptQFixedPoint M.P M.reward M.γ_nonneg M.γ_lt_one (0, 1) = 1 ∧
      bellmanOptQFixedPoint M.P M.reward M.γ_nonneg M.γ_lt_one (1, 1) = 2 := by
  let M : MDP (Fin 2) (Fin 2) :=
    { P := fun _ a ↦ PMF.pure a
      rTrans := fun s a _ ↦ if s = 1 ∧ a = 1 then 1 else 0
      γ := 1 / 2, γ_nonneg := by norm_num, γ_lt_one := by norm_num }
  have hr : ∀ s a : Fin 2, M.reward s a = if s = 1 ∧ a = 1 then 1 else 0 := fun s a ↦ by
    simpa [M] using M.reward_of_nextState_indep
      (fun s₀ a₀ ↦ if s₀ = 1 ∧ a₀ = 1 then (1 : ℝ) else 0) (fun _ _ _ ↦ rfl) s a
  let vStar : Fin 2 → ℝ := fun s ↦ if s = 1 then 2 else 1
  have hv : bellmanOptVFixedPoint M.P M.reward M.γ_nonneg M.γ_lt_one = vStar := by
    symm; apply bellmanOptVFixedPoint_unique M.P M.reward M.γ_nonneg M.γ_lt_one
    ext s; rw [bellmanOptVOp_apply]; apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      rw [hr s a, Fin.sum_univ_two]
      fin_cases s <;> fin_cases a <;> simp [M, vStar, PMF.pure_apply]
      all_goals norm_num
    · refine le_trans ?_ (Finset.le_sup'
        (fun a : Fin 2 ↦ M.reward s a + M.γ * ∑ s' : Fin 2, (M.P s a s').toReal * vStar s')
        (Finset.mem_univ (1 : Fin 2)))
      rw [hr s 1, Fin.sum_univ_two]
      fin_cases s <;> simp [M, vStar, PMF.pure_apply]
      norm_num
  refine ⟨M, rfl, M.isNormContraction_bellmanOptVOp, M.isNormContraction_bellmanOptQOp,
    by simp [hv, vStar], by simp [hv, vStar], ?_, ?_, ?_⟩
  · rw [bellmanOptQFixedPoint_apply, hv, hr 0 0, Fin.sum_univ_two]; simp [M, vStar, PMF.pure_apply]
  · rw [bellmanOptQFixedPoint_apply, hv, hr 0 1, Fin.sum_univ_two]; simp [M, vStar, PMF.pure_apply]
  · rw [bellmanOptQFixedPoint_apply, hv, hr 1 1, Fin.sum_univ_two]
    simp [M, vStar, PMF.pure_apply]; norm_num

end FinTwoBenchmark

end Papers.arxiv_2410_03706
end
end
