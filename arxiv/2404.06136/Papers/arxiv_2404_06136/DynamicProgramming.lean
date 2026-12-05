module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Robin Sieber, Efe Balta,
   Dominic Liao-McPherson, John Lygeros, "Inexact Policy Iteration Methods for Large-Scale
   Markov Decision Processes", arXiv:2404.06136, https://arxiv.org/abs/2404.06136. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06136.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Dynamic Programming: Value Iteration, Policy Iteration, and Optimistic Policy Iteration

This module formalizes Section 2.1 (Dynamic Programming) and the greedy-policy suboptimality bound
deployed in Section 4.1 of Matilde Gargiani, Robin Sieber, Efe Balta, Dominic Liao-McPherson, and
John Lygeros, *Inexact Policy Iteration Methods for Large-Scale Markov Decision Processes*
(`arXiv:2404.06136v1`), proved under standard Lean axioms atop `Papers.«arxiv-2404.06136».Defs`.

## Main declarations

- `Papers.«arxiv-2404.06136».DiscountedMDP.valueIteration`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.policyValueIteration`: value iteration `T^k V_0` and
  policy-evaluation value iteration `T_π^k V_0`, together with one-step and `k`-step
  `γ`-contraction bounds (`norm_valueIteration_succ_sub_optimalCost_le`,
  `norm_policyValueIteration_succ_sub_policyCost_le`), asymptotic convergence
  (`tendsto_valueIteration`, `tendsto_policyValueIteration`), and finite-tolerance stopping
  certificates (`norm_sub_optimalCost_le_div_one_sub`, `exists_norm_valueIteration_succ_sub_le`).
- `Papers.«arxiv-2404.06136».DiscountedMDP.IsPISeq`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.piPolicy`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.piIterates`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.piPolicyFrom`: general greedy policy iteration
  sequences (free of tie-breaking restrictions) and canonical selectors starting from an initial
  cost vector or an initial policy, with monotone cost improvement (`IsPISeq.antitone`),
  Bellman sandwiching (`IsPISeq.sub_optimalCost_le_bellmanOp_sub`), `γ`-linear contraction
  (`IsPISeq.norm_succ_sub_optimalCost_le`), and exact convergence in at most `|A|^{|S|}`
  iterations (`IsPISeq.optimal_of_card_pow_le`).
- `Papers.«arxiv-2404.06136».DiscountedMDP.norm_policyCost_sub_optimalCost_le_of_isGreedyPolicy`:
  greedy-policy suboptimality bound `‖V^π - V^*‖_∞ ≤ (2γ / (1 - γ)) ‖V - V^*‖_∞`.
- `Papers.«arxiv-2404.06136».DiscountedMDP.IsOPISeq`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.opiPolicy`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.opiIterates`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.opiShift`: optimistic policy iteration with `w ≥ 1`
  inner policy-evaluation sweeps, auxiliary shift constant `b ≥ 0`, global convergence bound
  `‖V_k - V^*‖_∞ ≤ γ^k ‖V_0 - V^*‖_∞ + γ^k b` (`IsOPISeq.norm_sub_optimalCost_le`), and one-step
  contraction under `T V_0 ≤ V_0` (`IsOPISeq.norm_succ_sub_optimalCost_le_of_bellmanOp_le`).

## Source correspondence

- `sn-article.tex:381-419` (`\label{alg:VI}`, `\label{prop: convergence_VI}`): `valueIteration`,
  `policyValueIteration`, `norm_valueIteration_succ_sub_optimalCost_le`,
  `norm_valueIteration_sub_optimalCost_le`, `tendsto_valueIteration`,
  `norm_policyValueIteration_succ_sub_policyCost_le`,
  `norm_policyValueIteration_sub_policyCost_le`, `tendsto_policyValueIteration`,
  `norm_sub_optimalCost_le_div_one_sub`, `exists_norm_valueIteration_succ_sub_le`.
- `sn-article.tex:429-476` (`\label{prop: PI_convergence}`,
  `\label{eq: PI_improvement_per_iteration}`, `\label{eq: positive_difference}`,
  `\label{alg:PI}`): `IsPISeq`, `piPolicyFrom`, `piIteratesFrom`, `piPolicy`, `piIterates`,
  `IsPISeq.le_bellmanOp`, `IsPISeq.antitone`, `IsPISeq.sub_optimalCost_le_bellmanOp_sub`,
  `IsPISeq.norm_succ_sub_optimalCost_le`, `IsPISeq.norm_sub_optimalCost_le`,
  `IsPISeq.tendsto_optimalCost`, `IsPISeq.optimal_of_card_pow_le`,
  `IsPISeq.exists_optimal_le_card_pow`, `IsPISeq.exists_norm_succ_sub_eq_zero_le_card_pow`.
- `sn-article.tex:886-888`, `sn-article.tex:920-932` (`\label{eq:2.3.3Bertsekas}`,
  `\label{eq:ineq_TVk}`): `norm_policyCost_sub_optimalCost_le_of_isGreedyPolicy`,
  `policyCost_le_bellmanOp_of_bellmanOp_le`.
- `sn-article.tex:493-564` (`\label{prop: convergence_OPI}`, `\label{eq:opi_ineq0}`,
  `\label{eq:opi_inequalities}`, `\label{eq: sandwitch_OPI}`): `IsOPISeq`, `opiPolicy`,
  `opiIterates`, `opiIterates_one_eq_valueIteration`, `opiShift`, `opiShift_nonneg`,
  `opiShift_eq_zero_of_bellmanOp_le`, `bellmanOp_add_opiShift_le`,
  `IsOPISeq.norm_sub_optimalCost_le`, `IsOPISeq.norm_succ_sub_optimalCost_le_of_bellmanOp_le`,
  `IsOPISeq.tendsto_optimalCost`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06136

open Filter Finset

namespace DiscountedMDP

section Helpers
variable {S : Type*} [Fintype S]

private lemma norm_le_norm_of_nonneg_of_le {f g : S → ℝ} (hf : 0 ≤ f) (hfg : f ≤ g) :
    ‖f‖ ≤ ‖g‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg g)]
  intro i
  calc
    ‖f i‖ = f i := Real.norm_of_nonneg (hf i)
    _ ≤ g i := hfg i
    _ ≤ |g i| := le_abs_self (g i)
    _ = ‖g i‖ := (Real.norm_eq_abs (g i)).symm
    _ ≤ ‖g‖ := norm_le_pi_norm g i

end Helpers

/-! ### Value Iteration and Policy-Evaluation Value Iteration -/

section ValueIteration
variable {S A : Type*} [Fintype S] [Fintype A] (M : DiscountedMDP S A)

/-- Iterated fixed-point equation `T^k V^* = V^*` for the optimal Bellman operator. -/
@[simp]
theorem bellmanOp_iterate_optimalCost [Nonempty A] (k : ℕ) :
    M.bellmanOp^[k] M.optimalCost = M.optimalCost :=
  Function.IsFixedPt.iterate M.bellmanOp_optimalCost k

/-- Iterated fixed-point equation `T_π^k V^π = V^π` for the policy Bellman operator. -/
@[simp]
theorem policyBellmanOp_iterate_policyCost (π : S → A) (k : ℕ) :
    (M.policyBellmanOp π)^[k] (M.policyCost π) = M.policyCost π :=
  Function.IsFixedPt.iterate (M.policyBellmanOp_policyCost π) k

/-- Value iteration sequence `V_k = T^k V_0` generated by repeated application of the optimal
Bellman operator starting from `V₀ : S → ℝ`. -/
noncomputable def valueIteration [Nonempty A] (V₀ : S → ℝ) (k : ℕ) : S → ℝ :=
  M.bellmanOp^[k] V₀

lemma valueIteration_def [Nonempty A] (V₀ : S → ℝ) (k : ℕ) :
    M.valueIteration V₀ k = M.bellmanOp^[k] V₀ := rfl

/-- Initial iterate `V_0` of value iteration. -/
@[simp]
theorem valueIteration_zero [Nonempty A] (V₀ : S → ℝ) : M.valueIteration V₀ 0 = V₀ := rfl

/-- One-step recurrence `V_{k+1} = T V_k` of value iteration. -/
theorem valueIteration_succ [Nonempty A] (V₀ : S → ℝ) (k : ℕ) :
    M.valueIteration V₀ (k + 1) = M.bellmanOp (M.valueIteration V₀ k) :=
  Function.iterate_succ_apply' M.bellmanOp k V₀

/-- Policy-evaluation value iteration sequence `V_k^π = T_π^k V_0` generated by repeated
application of the policy Bellman operator `T_π` starting from `V₀ : S → ℝ`. -/
noncomputable def policyValueIteration (π : S → A) (V₀ : S → ℝ) (k : ℕ) : S → ℝ :=
  (M.policyBellmanOp π)^[k] V₀

lemma policyValueIteration_def (π : S → A) (V₀ : S → ℝ) (k : ℕ) :
    M.policyValueIteration π V₀ k = (M.policyBellmanOp π)^[k] V₀ := rfl

/-- Initial iterate `V_0` of policy-evaluation value iteration. -/
@[simp]
theorem policyValueIteration_zero (π : S → A) (V₀ : S → ℝ) :
    M.policyValueIteration π V₀ 0 = V₀ := rfl

/-- One-step recurrence `V_{k+1}^π = T_π V_k^π` of policy-evaluation value iteration. -/
theorem policyValueIteration_succ (π : S → A) (V₀ : S → ℝ) (k : ℕ) :
    M.policyValueIteration π V₀ (k + 1) = M.policyBellmanOp π (M.policyValueIteration π V₀ k) :=
  Function.iterate_succ_apply' (M.policyBellmanOp π) k V₀

/-- One-step `γ`-contraction `‖V_{k+1} - V^*‖_∞ ≤ γ ‖V_k - V^*‖_∞` of value iteration toward
the optimal cost vector `V^*`. -/
theorem norm_valueIteration_succ_sub_optimalCost_le [Nonempty A] (V₀ : S → ℝ) (k : ℕ) :
    ‖M.valueIteration V₀ (k + 1) - M.optimalCost‖ ≤
      M.γ * ‖M.valueIteration V₀ k - M.optimalCost‖ :=
  calc
    ‖M.valueIteration V₀ (k + 1) - M.optimalCost‖
      = ‖M.bellmanOp (M.valueIteration V₀ k) - M.bellmanOp M.optimalCost‖ := by
        rw [M.valueIteration_succ, M.bellmanOp_optimalCost]
    _ ≤ M.γ * ‖M.valueIteration V₀ k - M.optimalCost‖ :=
        M.norm_bellmanOp_sub_le (M.valueIteration V₀ k) M.optimalCost

/-- Multi-step geometric contraction `‖V_k - V^*‖_∞ ≤ γ^k ‖V_0 - V^*‖_∞` of value iteration. -/
theorem norm_valueIteration_sub_optimalCost_le [Nonempty A] (V₀ : S → ℝ) (k : ℕ) :
    ‖M.valueIteration V₀ k - M.optimalCost‖ ≤ M.γ ^ k * ‖V₀ - M.optimalCost‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖M.valueIteration V₀ (k + 1) - M.optimalCost‖
        ≤ M.γ * ‖M.valueIteration V₀ k - M.optimalCost‖ :=
          M.norm_valueIteration_succ_sub_optimalCost_le V₀ k
      _ ≤ M.γ * (M.γ ^ k * ‖V₀ - M.optimalCost‖) :=
          mul_le_mul_of_nonneg_left ih M.γ_nonneg
      _ = M.γ ^ (k + 1) * ‖V₀ - M.optimalCost‖ := by ring

/-- Value iteration converges to `V^*` from every initial vector `V₀ : S → ℝ`. -/
theorem tendsto_valueIteration [Nonempty A] (V₀ : S → ℝ) :
    Tendsto (M.valueIteration V₀) atTop (nhds M.optimalCost) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun k : ℕ ↦ M.γ ^ k * ‖V₀ - M.optimalCost‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).mul_const
      ‖V₀ - M.optimalCost‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (M.norm_valueIteration_sub_optimalCost_le V₀) hzero

/-- One-step `γ`-contraction `‖V_{k+1}^π - V^π‖_∞ ≤ γ ‖V_k^π - V^π‖_∞` of policy-evaluation
value iteration toward `V^π`. -/
theorem norm_policyValueIteration_succ_sub_policyCost_le (π : S → A) (V₀ : S → ℝ) (k : ℕ) :
    ‖M.policyValueIteration π V₀ (k + 1) - M.policyCost π‖ ≤
      M.γ * ‖M.policyValueIteration π V₀ k - M.policyCost π‖ :=
  calc
    ‖M.policyValueIteration π V₀ (k + 1) - M.policyCost π‖
      = ‖M.policyBellmanOp π (M.policyValueIteration π V₀ k) -
          M.policyBellmanOp π (M.policyCost π)‖ := by
        rw [M.policyValueIteration_succ, M.policyBellmanOp_policyCost]
    _ ≤ M.γ * ‖M.policyValueIteration π V₀ k - M.policyCost π‖ :=
        M.norm_policyBellmanOp_sub_le π (M.policyValueIteration π V₀ k) (M.policyCost π)

/-- Multi-step geometric contraction `‖V_k^π - V^π‖_∞ ≤ γ^k ‖V_0 - V^π‖_∞` of policy-evaluation
value iteration. -/
theorem norm_policyValueIteration_sub_policyCost_le (π : S → A) (V₀ : S → ℝ) (k : ℕ) :
    ‖M.policyValueIteration π V₀ k - M.policyCost π‖ ≤ M.γ ^ k * ‖V₀ - M.policyCost π‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖M.policyValueIteration π V₀ (k + 1) - M.policyCost π‖
        ≤ M.γ * ‖M.policyValueIteration π V₀ k - M.policyCost π‖ :=
          M.norm_policyValueIteration_succ_sub_policyCost_le π V₀ k
      _ ≤ M.γ * (M.γ ^ k * ‖V₀ - M.policyCost π‖) :=
          mul_le_mul_of_nonneg_left ih M.γ_nonneg
      _ = M.γ ^ (k + 1) * ‖V₀ - M.policyCost π‖ := by ring

/-- Policy-evaluation value iteration converges to `V^π` from every initial vector
`V₀ : S → ℝ`. -/
theorem tendsto_policyValueIteration (π : S → A) (V₀ : S → ℝ) :
    Tendsto (M.policyValueIteration π V₀) atTop (nhds (M.policyCost π)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun k : ℕ ↦ M.γ ^ k * ‖V₀ - M.policyCost π‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).mul_const
      ‖V₀ - M.policyCost π‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (M.norm_policyValueIteration_sub_policyCost_le π V₀) hzero

/-- Stopping-criterion error bound `‖V - V^*‖_∞ ≤ ‖T V - V‖_∞ / (1 - γ)` bounding distance to
optimality by the Bellman step residual. -/
theorem norm_sub_optimalCost_le_div_one_sub [Nonempty A] (V : S → ℝ) :
    ‖V - M.optimalCost‖ ≤ ‖M.bellmanOp V - V‖ / (1 - M.γ) := by
  have htri : ‖V - M.optimalCost‖ ≤ ‖M.bellmanOp V - V‖ + M.γ * ‖V - M.optimalCost‖ :=
    calc
      ‖V - M.optimalCost‖
        = ‖(V - M.bellmanOp V) + (M.bellmanOp V - M.optimalCost)‖ := by abel_nf
      _ ≤ ‖V - M.bellmanOp V‖ + ‖M.bellmanOp V - M.optimalCost‖ := norm_add_le _ _
      _ = ‖M.bellmanOp V - V‖ + ‖M.bellmanOp V - M.bellmanOp M.optimalCost‖ := by
        rw [norm_sub_rev, M.bellmanOp_optimalCost]
      _ ≤ ‖M.bellmanOp V - V‖ + M.γ * ‖V - M.optimalCost‖ :=
        add_le_add le_rfl (M.norm_bellmanOp_sub_le V M.optimalCost)
  rw [le_div_iff₀ M.one_sub_γ_pos]
  linarith

/-- Finite-termination guarantee for value iteration: for every positive tolerance `tol > 0`,
there exists an iteration index `k` such that `‖V_{k+1} - V_k‖_∞ ≤ tol`. -/
theorem exists_norm_valueIteration_succ_sub_le [Nonempty A] (V₀ : S → ℝ) {tol : ℝ}
    (htol : 0 < tol) :
    ∃ k : ℕ, ‖M.valueIteration V₀ (k + 1) - M.valueIteration V₀ k‖ ≤ tol := by
  have hstep : ∀ k : ℕ,
      ‖M.valueIteration V₀ (k + 1) - M.valueIteration V₀ k‖ ≤
        M.γ ^ k * ‖M.bellmanOp V₀ - V₀‖ := by
    intro k
    rw [valueIteration_def, valueIteration_def, Function.iterate_succ_apply]
    exact M.norm_bellmanOp_iterate_sub_le (M.bellmanOp V₀) V₀ k
  have hzero : Tendsto (fun k : ℕ ↦ M.γ ^ k * ‖M.bellmanOp V₀ - V₀‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).mul_const
      ‖M.bellmanOp V₀ - V₀‖
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hzero tol htol)
  refine ⟨k, (hstep k).trans ?_⟩
  have hk' := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (pow_nonneg M.γ_nonneg k) (norm_nonneg _))] at hk'
  exact hk'.le

/-- Accuracy certificate at value-iteration termination: if `‖V_{k+1} - V_k‖_∞ ≤ tol`, then
`‖V_k - V^*‖_∞ ≤ tol / (1 - γ)` and `‖V_{k+1} - V^*‖_∞ ≤ (γ * tol) / (1 - γ)`. -/
theorem norm_valueIteration_sub_optimalCost_le_of_norm_succ_sub_le [Nonempty A] (V₀ : S → ℝ)
    {k : ℕ} {tol : ℝ} (hk : ‖M.valueIteration V₀ (k + 1) - M.valueIteration V₀ k‖ ≤ tol) :
    ‖M.valueIteration V₀ k - M.optimalCost‖ ≤ tol / (1 - M.γ) ∧
      ‖M.valueIteration V₀ (k + 1) - M.optimalCost‖ ≤ M.γ * tol / (1 - M.γ) := by
  have h1 : ‖M.valueIteration V₀ k - M.optimalCost‖ ≤ tol / (1 - M.γ) := by
    refine (M.norm_sub_optimalCost_le_div_one_sub (M.valueIteration V₀ k)).trans ?_
    rw [← M.valueIteration_succ]
    exact div_le_div_of_nonneg_right hk M.one_sub_γ_pos.le
  refine ⟨h1, ?_⟩
  calc
    ‖M.valueIteration V₀ (k + 1) - M.optimalCost‖
      ≤ M.γ * ‖M.valueIteration V₀ k - M.optimalCost‖ :=
        M.norm_valueIteration_succ_sub_optimalCost_le V₀ k
    _ ≤ M.γ * (tol / (1 - M.γ)) := mul_le_mul_of_nonneg_left h1 M.γ_nonneg
    _ = M.γ * tol / (1 - M.γ) := (mul_div_assoc M.γ tol (1 - M.γ)).symm

end ValueIteration

/-! ### Exact Policy Iteration and Greedy Policy Suboptimality -/

section PolicyIteration
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Predicate characterizing any exact policy iteration sequence `(π_k, V_k)_{k ≥ 0}` in which
each `V_k = V^{π_k}` is the exact cost of `π_k` and each `π_{k+1}` is greedy with respect to `V_k`
(allowing arbitrary tie-breaking among minimizing actions). -/
def IsPISeq [Nonempty A] (M : DiscountedMDP S A) (π : ℕ → S → A) (V : ℕ → S → ℝ) : Prop :=
  ∀ k : ℕ, V k = M.policyCost (π k) ∧ M.IsGreedyPolicy (V k) (π (k + 1))

lemma isPISeq_def [Nonempty A] (M : DiscountedMDP S A) (π : ℕ → S → A) (V : ℕ → S → ℝ) :
    M.IsPISeq π V = ∀ k : ℕ, V k = M.policyCost (π k) ∧ M.IsGreedyPolicy (V k) (π (k + 1)) := rfl

@[simp, grind =]
lemma isPISeq_iff [Nonempty A] {M : DiscountedMDP S A} {π : ℕ → S → A} {V : ℕ → S → ℝ} :
    M.IsPISeq π V ↔ ∀ k : ℕ, V k = M.policyCost (π k) ∧ M.IsGreedyPolicy (V k) (π (k + 1)) :=
  Iff.rfl

/-- Canonical policy iteration policy sequence initialized at a prescribed deterministic policy
`π₀ : S → A`, updating via `M.greedyPolicy` at each policy improvement step. -/
noncomputable def piPolicyFrom [Nonempty A] (M : DiscountedMDP S A) (π₀ : S → A) : ℕ → S → A
  | 0 => π₀
  | k + 1 => M.greedyPolicy (M.policyCost (M.piPolicyFrom π₀ k))

/-- Initial policy of `piPolicyFrom`. -/
@[simp]
theorem piPolicyFrom_zero [Nonempty A] (M : DiscountedMDP S A) (π₀ : S → A) :
    M.piPolicyFrom π₀ 0 = π₀ := rfl

/-- Policy improvement update of `piPolicyFrom`. -/
@[simp]
theorem piPolicyFrom_succ [Nonempty A] (M : DiscountedMDP S A) (π₀ : S → A) (k : ℕ) :
    M.piPolicyFrom π₀ (k + 1) = M.greedyPolicy (M.policyCost (M.piPolicyFrom π₀ k)) := rfl

/-- Value iterate sequence `V_k = V^{π_k}` associated with `piPolicyFrom M π₀`. -/
noncomputable def piIteratesFrom [Nonempty A] (M : DiscountedMDP S A) (π₀ : S → A) (k : ℕ) :
    S → ℝ :=
  M.policyCost (M.piPolicyFrom π₀ k)

lemma piIteratesFrom_def [Nonempty A] (M : DiscountedMDP S A) (π₀ : S → A) (k : ℕ) :
    M.piIteratesFrom π₀ k = M.policyCost (M.piPolicyFrom π₀ k) := rfl

/-- Initial value iterate `V^{π₀}` of `piIteratesFrom`. -/
@[simp]
theorem piIteratesFrom_zero [Nonempty A] (M : DiscountedMDP S A) (π₀ : S → A) :
    M.piIteratesFrom π₀ 0 = M.policyCost π₀ := rfl

/-- `(M.piPolicyFrom π₀, M.piIteratesFrom π₀)` forms a valid exact policy iteration sequence. -/
theorem isPISeq_piPolicyFrom [Nonempty A] (M : DiscountedMDP S A) (π₀ : S → A) :
    M.IsPISeq (M.piPolicyFrom π₀) (M.piIteratesFrom π₀) :=
  fun k ↦ ⟨rfl, M.isGreedyPolicy_greedyPolicy (M.policyCost (M.piPolicyFrom π₀ k))⟩

/-- Canonical policy iteration policy sequence initialized from a cost vector `V_tilde : S → ℝ` by
extracting `π_0 = M.greedyPolicy V_tilde` and alternating exact policy evaluation with greedy
policy improvement. -/
noncomputable def piPolicy [Nonempty A] (M : DiscountedMDP S A) (V_tilde : S → ℝ) : ℕ → S → A :=
  M.piPolicyFrom (M.greedyPolicy V_tilde)

lemma piPolicy_def [Nonempty A] (M : DiscountedMDP S A) (V_tilde : S → ℝ) :
    M.piPolicy V_tilde = M.piPolicyFrom (M.greedyPolicy V_tilde) := rfl

/-- Initial greedy policy `π_0 = M.greedyPolicy V_tilde` of `piPolicy`. -/
@[simp]
theorem piPolicy_zero [Nonempty A] (M : DiscountedMDP S A) (V_tilde : S → ℝ) :
    M.piPolicy V_tilde 0 = M.greedyPolicy V_tilde := rfl

/-- Greedy policy update `π_{k+1} = M.greedyPolicy (V^{π_k})` of `piPolicy`. -/
@[simp]
theorem piPolicy_succ [Nonempty A] (M : DiscountedMDP S A) (V_tilde : S → ℝ) (k : ℕ) :
    M.piPolicy V_tilde (k + 1) = M.greedyPolicy (M.policyCost (M.piPolicy V_tilde k)) := rfl

/-- Canonical policy iteration value sequence `V_k = V^{π_k}` initialized from
`V_tilde : S → ℝ`. -/
noncomputable def piIterates [Nonempty A] (M : DiscountedMDP S A) (V_tilde : S → ℝ) (k : ℕ) :
    S → ℝ :=
  M.policyCost (M.piPolicy V_tilde k)

lemma piIterates_def [Nonempty A] (M : DiscountedMDP S A) (V_tilde : S → ℝ) (k : ℕ) :
    M.piIterates V_tilde k = M.policyCost (M.piPolicy V_tilde k) := rfl

/-- `(M.piPolicy V_tilde, M.piIterates V_tilde)` forms a valid exact policy iteration sequence. -/
theorem isPISeq_piPolicy [Nonempty A] (M : DiscountedMDP S A) (V_tilde : S → ℝ) :
    M.IsPISeq (M.piPolicy V_tilde) (M.piIterates V_tilde) :=
  M.isPISeq_piPolicyFrom (M.greedyPolicy V_tilde)

/-- Policy improvement inequality on the superharmonic region: if `T V ≤ V` and `π` is greedy at
`V`, then `V^π ≤ T V ≤ V`. -/
theorem policyCost_le_bellmanOp_of_bellmanOp_le [Nonempty A] (M : DiscountedMDP S A)
    {V : S → ℝ} {π : S → A} (hV : M.bellmanOp V ≤ V) (hπ : M.IsGreedyPolicy V π) :
    M.policyCost π ≤ M.bellmanOp V := by
  have hTπ : M.policyBellmanOp π V ≤ V := by
    rwa [(M.isGreedyPolicy_iff).mp hπ]
  have hle : M.policyCost π ≤ V := M.policyCost_le_of_policyBellmanOp_le π hTπ
  calc
    M.policyCost π = M.policyBellmanOp π (M.policyCost π) := (M.policyBellmanOp_policyCost π).symm
    _ ≤ M.policyBellmanOp π V := M.policyBellmanOp_mono π hle
    _ = M.bellmanOp V := (M.isGreedyPolicy_iff).mp hπ

/-- Every policy iteration value iterate satisfies `T V_k ≤ V_k`. -/
theorem IsPISeq.bellmanOp_le [Nonempty A] {M : DiscountedMDP S A} {π : ℕ → S → A}
    {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) (k : ℕ) :
    M.bellmanOp (V k) ≤ V k := by
  calc
    M.bellmanOp (V k)
      ≤ M.policyBellmanOp (π k) (V k) := M.bellmanOp_le_policyBellmanOp (π k) (V k)
    _ = M.policyBellmanOp (π k) (M.policyCost (π k)) := by rw [(hPI k).1]
    _ = M.policyCost (π k) := M.policyBellmanOp_policyCost (π k)
    _ = V k := ((hPI k).1).symm

/-- Every policy iteration step satisfies `V_{k+1} ≤ T V_k`. -/
theorem IsPISeq.le_bellmanOp [Nonempty A] {M : DiscountedMDP S A} {π : ℕ → S → A}
    {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) (k : ℕ) :
    V (k + 1) ≤ M.bellmanOp (V k) := by
  rw [(hPI (k + 1)).1]
  exact M.policyCost_le_bellmanOp_of_bellmanOp_le (hPI.bellmanOp_le k) (hPI k).2

/-- Pointwise monotonic cost decrease `V_{k+1} ≤ V_k` (`Antitone V`) along policy iteration. -/
theorem IsPISeq.antitone [Nonempty A] {M : DiscountedMDP S A} {π : ℕ → S → A}
    {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) :
    Antitone V :=
  antitone_nat_of_succ_le fun k ↦ (hPI.le_bellmanOp k).trans (hPI.bellmanOp_le k)

/-- Pointwise Bellman sandwich `0 ≤ V_{k+1} - V^* ≤ T V_k - T V^*` along policy iteration. -/
theorem IsPISeq.sub_optimalCost_le_bellmanOp_sub [Nonempty A] {M : DiscountedMDP S A}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) (k : ℕ) :
    0 ≤ V (k + 1) - M.optimalCost ∧
      V (k + 1) - M.optimalCost ≤ M.bellmanOp (V k) - M.bellmanOp M.optimalCost := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg, (hPI (k + 1)).1]
    exact M.optimalCost_le_policyCost (π (k + 1)) i
  · simp only [Pi.sub_apply, M.bellmanOp_optimalCost]
    exact sub_le_sub_right (hPI.le_bellmanOp k i) (M.optimalCost i)

/-- One-step `γ`-contraction `‖V_{k+1} - V^*‖_∞ ≤ γ ‖V_k - V^*‖_∞` of exact policy iteration. -/
theorem IsPISeq.norm_succ_sub_optimalCost_le [Nonempty A] {M : DiscountedMDP S A}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) (k : ℕ) :
    ‖V (k + 1) - M.optimalCost‖ ≤ M.γ * ‖V k - M.optimalCost‖ := by
  obtain ⟨h0, hle⟩ := hPI.sub_optimalCost_le_bellmanOp_sub k
  exact (norm_le_norm_of_nonneg_of_le h0 hle).trans (M.norm_bellmanOp_sub_le (V k) M.optimalCost)

/-- Multi-step geometric contraction `‖V_k - V^*‖_∞ ≤ γ^k ‖V_0 - V^*‖_∞` of exact policy
iteration. -/
theorem IsPISeq.norm_sub_optimalCost_le [Nonempty A] {M : DiscountedMDP S A}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) (k : ℕ) :
    ‖V k - M.optimalCost‖ ≤ M.γ ^ k * ‖V 0 - M.optimalCost‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖V (k + 1) - M.optimalCost‖
        ≤ M.γ * ‖V k - M.optimalCost‖ := hPI.norm_succ_sub_optimalCost_le k
      _ ≤ M.γ * (M.γ ^ k * ‖V 0 - M.optimalCost‖) := mul_le_mul_of_nonneg_left ih M.γ_nonneg
      _ = M.γ ^ (k + 1) * ‖V 0 - M.optimalCost‖ := by ring

/-- Asymptotic convergence `V_k → V^*` of exact policy iteration. -/
theorem IsPISeq.tendsto_optimalCost [Nonempty A] {M : DiscountedMDP S A}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) :
    Tendsto V atTop (nhds M.optimalCost) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun k : ℕ ↦ M.γ ^ k * ‖V 0 - M.optimalCost‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).mul_const
      ‖V 0 - M.optimalCost‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hPI.norm_sub_optimalCost_le hzero

/-- Exact policy iteration converges to optimal policy and optimal cost in at most `|A|^{|S|}`
iterations: for every `k ≥ |A|^{|S|}`, `π_k` is an optimal policy and `V_k = V^*`. -/
theorem IsPISeq.optimal_of_card_pow_le [Nonempty A] {M : DiscountedMDP S A}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) (k : ℕ)
    (hk : Fintype.card A ^ Fintype.card S ≤ k) :
    M.IsOptimalPolicy (π k) ∧ V k = M.optimalCost := by
  classical
  let N := Fintype.card A ^ Fintype.card S
  have hlt : Fintype.card (S → A) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.lt_succ_self N
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (N + 1) ↦ π j.1) hlt
  have hex : ∃ i j : ℕ, i < j ∧ j ≤ N ∧ π i = π j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · exact ⟨x.1, y.1, hlt', Nat.le_of_lt_succ y.2, hxy⟩
    · exact ⟨y.1, x.1, hgt', Nat.le_of_lt_succ x.2, hxy.symm⟩
  obtain ⟨i, j, hij, hjN, hπij⟩ := hex
  have hVij : V i = V j := by
    rw [(hPI i).1, (hPI j).1, hπij]
  have hfixed : M.bellmanOp (V i) = V i := by
    apply le_antisymm (hPI.bellmanOp_le i)
    calc
      V i = V j := hVij
      _ ≤ V (i + 1) := hPI.antitone hij
      _ ≤ M.bellmanOp (V i) := hPI.le_bellmanOp i
  have hVi : V i = M.optimalCost := M.eq_optimalCost_of_fixedPt hfixed
  have hik : i ≤ k := (hij.le.trans hjN).trans hk
  have hVk : V k = M.optimalCost := by
    apply le_antisymm
    · exact hVi ▸ hPI.antitone hik
    · rw [(hPI k).1]
      exact M.optimalCost_le_policyCost (π k)
  refine ⟨?_, hVk⟩
  rw [M.isOptimalPolicy_iff, ← (hPI k).1]
  exact hVk

/-- Existence of an optimal policy iterate within the first `|A|^{|S|}` iterations of exact policy
iteration. -/
theorem IsPISeq.exists_optimal_le_card_pow [Nonempty A] {M : DiscountedMDP S A}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) :
    ∃ k ≤ Fintype.card A ^ Fintype.card S, M.IsOptimalPolicy (π k) ∧ V k = M.optimalCost :=
  ⟨Fintype.card A ^ Fintype.card S, le_rfl,
    hPI.optimal_of_card_pow_le (Fintype.card A ^ Fintype.card S) le_rfl⟩

/-- Exact policy iteration reaches zero step residual `‖V_{k+1} - V_k‖_∞ = 0` within at most
`|A|^{|S|}` iterations, guaranteeing finite termination for any tolerance `tol ≥ 0`. -/
theorem IsPISeq.exists_norm_succ_sub_eq_zero_le_card_pow [Nonempty A] {M : DiscountedMDP S A}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hPI : M.IsPISeq π V) :
    ∃ k ≤ Fintype.card A ^ Fintype.card S, ‖V (k + 1) - V k‖ = 0 := by
  let N := Fintype.card A ^ Fintype.card S
  refine ⟨N, le_rfl, ?_⟩
  rw [(hPI.optimal_of_card_pow_le (N + 1) (Nat.le_succ N)).2,
    (hPI.optimal_of_card_pow_le N le_rfl).2, sub_self, norm_zero]

/-- Suboptimality bound for greedy policies: if `π` is greedy with respect to `V : S → ℝ`, then
`‖V^π - V^*‖_∞ ≤ (2γ / (1 - γ)) ‖V - V^*‖_∞`. -/
theorem norm_policyCost_sub_optimalCost_le_of_isGreedyPolicy [Nonempty A]
    (M : DiscountedMDP S A) {V : S → ℝ} {π : S → A} (hπ : M.IsGreedyPolicy V π) :
    ‖M.policyCost π - M.optimalCost‖ ≤ 2 * M.γ / (1 - M.γ) * ‖V - M.optimalCost‖ := by
  have hsplit : M.policyCost π - M.optimalCost =
      (M.policyBellmanOp π (M.policyCost π) - M.policyBellmanOp π V) +
        (M.bellmanOp V - M.bellmanOp M.optimalCost) := by
    rw [M.policyBellmanOp_policyCost, (M.isGreedyPolicy_iff).mp hπ, M.bellmanOp_optimalCost,
      sub_add_sub_cancel]
  have h1 : ‖M.policyBellmanOp π (M.policyCost π) - M.policyBellmanOp π V‖ ≤
      M.γ * (‖M.policyCost π - M.optimalCost‖ + ‖V - M.optimalCost‖) := by
    refine (M.norm_policyBellmanOp_sub_le π (M.policyCost π) V).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
    calc
      ‖M.policyCost π - V‖
        = ‖(M.policyCost π - M.optimalCost) + (M.optimalCost - V)‖ := by abel_nf
      _ ≤ ‖M.policyCost π - M.optimalCost‖ + ‖M.optimalCost - V‖ := norm_add_le _ _
      _ = ‖M.policyCost π - M.optimalCost‖ + ‖V - M.optimalCost‖ := by rw [norm_sub_rev V]
  have h2 : ‖M.bellmanOp V - M.bellmanOp M.optimalCost‖ ≤ M.γ * ‖V - M.optimalCost‖ :=
    M.norm_bellmanOp_sub_le V M.optimalCost
  have htri : ‖M.policyCost π - M.optimalCost‖ ≤
      M.γ * ‖M.policyCost π - M.optimalCost‖ + 2 * M.γ * ‖V - M.optimalCost‖ := by
    calc
      ‖M.policyCost π - M.optimalCost‖
        ≤ ‖M.policyBellmanOp π (M.policyCost π) - M.policyBellmanOp π V‖ +
            ‖M.bellmanOp V - M.bellmanOp M.optimalCost‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ M.γ * (‖M.policyCost π - M.optimalCost‖ + ‖V - M.optimalCost‖) +
            M.γ * ‖V - M.optimalCost‖ := add_le_add h1 h2
      _ = M.γ * ‖M.policyCost π - M.optimalCost‖ + 2 * M.γ * ‖V - M.optimalCost‖ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ M.one_sub_γ_pos]
  linarith

end PolicyIteration

/-! ### Optimistic Policy Iteration -/

section OptimisticPolicyIteration
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Predicate characterizing an optimistic policy iteration sequence `(π_k, V_k)` with `w` inner
policy-evaluation sweeps per outer step: `π_{k+1}` is greedy at `V_k` and
`V_{k+1} = T_{π_{k+1}}^w V_k`. -/
def IsOPISeq [Nonempty A] (M : DiscountedMDP S A) (w : ℕ) (π : ℕ → S → A) (V : ℕ → S → ℝ) :
    Prop :=
  ∀ k : ℕ, M.IsGreedyPolicy (V k) (π (k + 1)) ∧
    V (k + 1) = (M.policyBellmanOp (π (k + 1)))^[w] (V k)

lemma isOPISeq_def [Nonempty A] (M : DiscountedMDP S A) (w : ℕ) (π : ℕ → S → A)
    (V : ℕ → S → ℝ) :
    M.IsOPISeq w π V =
      ∀ k : ℕ, M.IsGreedyPolicy (V k) (π (k + 1)) ∧
        V (k + 1) = (M.policyBellmanOp (π (k + 1)))^[w] (V k) := rfl

@[simp, grind =]
lemma isOPISeq_iff [Nonempty A] {M : DiscountedMDP S A} {w : ℕ} {π : ℕ → S → A}
    {V : ℕ → S → ℝ} :
    M.IsOPISeq w π V ↔
      ∀ k : ℕ, M.IsGreedyPolicy (V k) (π (k + 1)) ∧
        V (k + 1) = (M.policyBellmanOp (π (k + 1)))^[w] (V k) := Iff.rfl

/-- Canonical optimistic policy iteration value sequence `V_{k+1} = T_{π_{k+1}}^w V_k` using
`M.greedyPolicy` at each outer iteration. -/
noncomputable def opiIterates [Nonempty A] (M : DiscountedMDP S A) (w : ℕ) (V₀ : S → ℝ) :
    ℕ → S → ℝ
  | 0 => V₀
  | k + 1 =>
    let Vk := M.opiIterates w V₀ k
    (M.policyBellmanOp (M.greedyPolicy Vk))^[w] Vk

/-- Canonical optimistic policy iteration greedy-policy sequence associated with `opiIterates`. -/
noncomputable def opiPolicy [Nonempty A] (M : DiscountedMDP S A) (w : ℕ) (V₀ : S → ℝ) :
    ℕ → S → A
  | 0 => M.greedyPolicy V₀
  | k + 1 => M.greedyPolicy (M.opiIterates w V₀ k)

/-- Initial iterate `V₀` of `opiIterates`. -/
@[simp]
theorem opiIterates_zero [Nonempty A] (M : DiscountedMDP S A) (w : ℕ) (V₀ : S → ℝ) :
    M.opiIterates w V₀ 0 = V₀ := rfl

/-- Initial policy `M.greedyPolicy V₀` of `opiPolicy`. -/
@[simp]
theorem opiPolicy_zero [Nonempty A] (M : DiscountedMDP S A) (w : ℕ) (V₀ : S → ℝ) :
    M.opiPolicy w V₀ 0 = M.greedyPolicy V₀ := rfl

/-- Outer greedy policy update of `opiPolicy`. -/
@[simp]
theorem opiPolicy_succ [Nonempty A] (M : DiscountedMDP S A) (w : ℕ) (V₀ : S → ℝ) (k : ℕ) :
    M.opiPolicy w V₀ (k + 1) = M.greedyPolicy (M.opiIterates w V₀ k) := rfl

/-- Outer value update `V_{k+1} = T_{π_{k+1}}^w V_k` of `opiIterates`. -/
theorem opiIterates_succ [Nonempty A] (M : DiscountedMDP S A) (w : ℕ) (V₀ : S → ℝ) (k : ℕ) :
    M.opiIterates w V₀ (k + 1) =
      (M.policyBellmanOp (M.opiPolicy w V₀ (k + 1)))^[w] (M.opiIterates w V₀ k) := rfl

/-- `(M.opiPolicy w V₀, M.opiIterates w V₀)` forms a valid optimistic policy iteration
sequence. -/
theorem isOPISeq_opiPolicy [Nonempty A] (M : DiscountedMDP S A) (w : ℕ) (V₀ : S → ℝ) :
    M.IsOPISeq w (M.opiPolicy w V₀) (M.opiIterates w V₀) :=
  fun k ↦ ⟨M.isGreedyPolicy_greedyPolicy (M.opiIterates w V₀ k), rfl⟩

/-- With `w = 1` inner sweep, every optimistic policy iteration value sequence coincides with
standard value iteration. -/
theorem IsOPISeq.eq_valueIteration [Nonempty A] {M : DiscountedMDP S A} {π : ℕ → S → A}
    {V : ℕ → S → ℝ} (hOPI : M.IsOPISeq 1 π V) (k : ℕ) :
    V k = M.valueIteration (V 0) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(hOPI k).2, Function.iterate_one, (M.isGreedyPolicy_iff).mp (hOPI k).1, ih,
      M.valueIteration_succ]

/-- With `w = 1` inner sweep, `M.opiIterates 1 V₀` coincides with `M.valueIteration V₀`. -/
theorem opiIterates_one_eq_valueIteration [Nonempty A] (M : DiscountedMDP S A) (V₀ : S → ℝ)
    (k : ℕ) :
    M.opiIterates 1 V₀ k = M.valueIteration V₀ k :=
  (M.isOPISeq_opiPolicy 1 V₀).eq_valueIteration k

/-- Non-negative shift scalar `b ≥ 0` shifting an initial vector `V₀ : S → ℝ` into the
superharmonic cone `{W | T W ≤ W}`: equal to `0` when `T V₀ ≤ V₀`, and to
`(max_i (T V₀ i - V₀ i)) / (1 - γ)` otherwise. -/
noncomputable def opiShift [Nonempty A] (M : DiscountedMDP S A) (V₀ : S → ℝ) : ℝ := by
  classical
  exact if h : M.bellmanOp V₀ ≤ V₀ then 0
    else
      have : Nonempty S := ⟨(not_forall.mp h).choose⟩
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ M.bellmanOp V₀ i - V₀ i) / (1 - M.γ)

/-- When `T V₀ ≤ V₀`, the auxiliary shift constant `opiShift` vanishes. -/
theorem opiShift_eq_zero_of_bellmanOp_le [Nonempty A] (M : DiscountedMDP S A) {V₀ : S → ℝ}
    (h : M.bellmanOp V₀ ≤ V₀) :
    M.opiShift V₀ = 0 := by
  classical
  change (if h' : M.bellmanOp V₀ ≤ V₀ then (0 : ℝ) else _) = 0
  split_ifs
  rfl

/-- Non-negativity `0 ≤ M.opiShift V₀` for every initial vector `V₀ : S → ℝ`. -/
theorem opiShift_nonneg [Nonempty A] (M : DiscountedMDP S A) (V₀ : S → ℝ) :
    0 ≤ M.opiShift V₀ := by
  classical
  change 0 ≤ if h : M.bellmanOp V₀ ≤ V₀ then (0 : ℝ) else _
  split_ifs with h
  · exact le_rfl
  · let i₀ : S := (not_forall.mp h).choose
    have hi₀ : ¬ M.bellmanOp V₀ i₀ ≤ V₀ i₀ := (not_forall.mp h).choose_spec
    have hpos : 0 ≤ M.bellmanOp V₀ i₀ - V₀ i₀ := sub_nonneg.mpr (le_of_not_ge hi₀)
    have : Nonempty S := ⟨i₀⟩
    have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M.bellmanOp V₀ i - V₀ i) :=
      hpos.trans (Finset.le_sup' (fun i ↦ M.bellmanOp V₀ i - V₀ i) (Finset.mem_univ i₀))
    exact div_nonneg hsup M.one_sub_γ_pos.le

/-- Shifted superharmonicity `T (V₀ + opiShift(V₀) • e) ≤ V₀ + opiShift(V₀) • e`. -/
theorem bellmanOp_add_opiShift_le [Nonempty A] (M : DiscountedMDP S A) (V₀ : S → ℝ) :
    M.bellmanOp (V₀ + M.opiShift V₀ • unitVec) ≤ V₀ + M.opiShift V₀ • unitVec := by
  classical
  rw [M.bellmanOp_add_smul_unitVec]
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, mul_one]
  suffices hdiff : M.bellmanOp V₀ i - V₀ i ≤ (1 - M.γ) * M.opiShift V₀ by linarith
  change M.bellmanOp V₀ i - V₀ i ≤ (1 - M.γ) * (if h : M.bellmanOp V₀ ≤ V₀ then (0 : ℝ) else _)
  split_ifs with h
  · linarith [h i]
  · have : Nonempty S := ⟨(not_forall.mp h).choose⟩
    rw [mul_div_cancel₀ _ M.one_sub_γ_ne_zero]
    exact Finset.le_sup' (fun j ↦ M.bellmanOp V₀ j - V₀ j) (Finset.mem_univ i)

/-- Superharmonicity `T V_k ≤ V_k` is preserved at every iteration of optimistic policy iteration
whenever `T V_0 ≤ V_0`. -/
theorem IsOPISeq.bellmanOp_le_of_bellmanOp_le [Nonempty A] {M : DiscountedMDP S A} {w : ℕ}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hOPI : M.IsOPISeq w π V)
    (hV0 : M.bellmanOp (V 0) ≤ V 0) (k : ℕ) :
    M.bellmanOp (V k) ≤ V k := by
  induction k with
  | zero => exact hV0
  | succ k ih =>
    have hTπ : M.policyBellmanOp (π (k + 1)) (V k) ≤ V k := by
      rwa [(M.isGreedyPolicy_iff).mp (hOPI k).1]
    have hstep : M.policyBellmanOp (π (k + 1)) (V (k + 1)) ≤ V (k + 1) := by
      rw [(hOPI k).2, ← Function.iterate_succ_apply' (M.policyBellmanOp (π (k + 1))) w (V k),
        Function.iterate_succ_apply]
      exact M.policyBellmanOp_iterate_mono (π (k + 1)) w hTπ
    exact (M.bellmanOp_le_policyBellmanOp (π (k + 1)) (V (k + 1))).trans hstep

/-- One-step Bellman domination `V_{k+1} ≤ T V_k` along optimistic policy iteration with `w ≥ 1`
when `T V_0 ≤ V_0`. -/
theorem IsOPISeq.le_bellmanOp_of_bellmanOp_le [Nonempty A] {M : DiscountedMDP S A} {w : ℕ}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hOPI : M.IsOPISeq w π V) (hw : 1 ≤ w)
    (hV0 : M.bellmanOp (V 0) ≤ V 0) (k : ℕ) :
    V (k + 1) ≤ M.bellmanOp (V k) := by
  have hVk : M.bellmanOp (V k) ≤ V k := hOPI.bellmanOp_le_of_bellmanOp_le hV0 k
  have hTπ : M.policyBellmanOp (π (k + 1)) (V k) ≤ V k := by
    rwa [(M.isGreedyPolicy_iff).mp (hOPI k).1]
  have hiter : ∀ m : ℕ, (M.policyBellmanOp (π (k + 1)))^[m] (V k) ≤ V k := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      exact (M.policyBellmanOp_mono (π (k + 1)) ihm).trans hTπ
  have hw_eq : (w - 1) + 1 = w := Nat.sub_add_cancel hw
  rw [(hOPI k).2, ← hw_eq, Function.iterate_succ_apply', ← (M.isGreedyPolicy_iff).mp (hOPI k).1]
  exact M.policyBellmanOp_mono (π (k + 1)) (hiter (w - 1))

/-- Order sandwich `V^* ≤ V_k ≤ T^k V_0` along optimistic policy iteration with `w ≥ 1` when
`T V_0 ≤ V_0`. -/
theorem IsOPISeq.optimalCost_le_and_le_iterate_of_bellmanOp_le [Nonempty A]
    {M : DiscountedMDP S A} {w : ℕ} {π : ℕ → S → A} {V : ℕ → S → ℝ} (hOPI : M.IsOPISeq w π V)
    (hw : 1 ≤ w) (hV0 : M.bellmanOp (V 0) ≤ V 0) (k : ℕ) :
    M.optimalCost ≤ V k ∧ V k ≤ M.bellmanOp^[k] (V 0) := by
  refine ⟨M.optimalCost_le_of_bellmanOp_le (hOPI.bellmanOp_le_of_bellmanOp_le hV0 k), ?_⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hOPI.le_bellmanOp_of_bellmanOp_le hw hV0 k).trans (M.bellmanOp_mono ih)

/-- Global `ℓ_∞` convergence bound `‖V_k - V^*‖_∞ ≤ γ^k ‖V_0 - V^*‖_∞ + γ^k b` for optimistic
policy iteration with `w ≥ 1` inner sweeps, where `b = M.opiShift (V 0)`. -/
theorem IsOPISeq.norm_sub_optimalCost_le [Nonempty A] {M : DiscountedMDP S A} {w : ℕ}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hOPI : M.IsOPISeq w π V) (hw : 1 ≤ w) (k : ℕ) :
    ‖V k - M.optimalCost‖ ≤ M.γ ^ k * ‖V 0 - M.optimalCost‖ + M.γ ^ k * M.opiShift (V 0) := by
  let b : ℝ := M.opiShift (V 0)
  have hb : 0 ≤ b := M.opiShift_nonneg (V 0)
  let Vbar : ℕ → S → ℝ := fun n ↦ V n + (M.γ ^ (n * w) * b) • unitVec
  have hOPI_bar : M.IsOPISeq w π Vbar := by
    intro n
    refine ⟨(M.isGreedyPolicy_add_smul_unitVec_iff (V n) (M.γ ^ (n * w) * b) (π (n + 1))).mpr
      (hOPI n).1, ?_⟩
    rw [M.policyBellmanOp_iterate_add_smul_unitVec, ← (hOPI n).2]
    have hpow : M.γ ^ w * (M.γ ^ (n * w) * b) = M.γ ^ ((n + 1) * w) * b := by
      rw [← mul_assoc, ← pow_add, add_comm w (n * w), ← add_one_mul]
    simp only [Vbar, hpow]
  have hVbar0_eq : Vbar 0 = V 0 + b • unitVec := by simp [Vbar]
  have hVbar0 : M.bellmanOp (Vbar 0) ≤ Vbar 0 := by
    rw [hVbar0_eq]
    exact M.bellmanOp_add_opiShift_le (V 0)
  obtain ⟨hlo_bar, hhi_bar⟩ :=
    hOPI_bar.optimalCost_le_and_le_iterate_of_bellmanOp_le hw hVbar0 k
  have hpow_le : M.γ ^ (k * w) * b ≤ M.γ ^ k * b := by
    refine mul_le_mul_of_nonneg_right ?_ hb
    exact pow_le_pow_of_le_one M.γ_nonneg M.γ_lt_one.le (Nat.le_mul_of_pos_right k hw)
  have hpow_nonneg : 0 ≤ M.γ ^ (k * w) * b :=
    mul_nonneg (pow_nonneg M.γ_nonneg (k * w)) hb
  have hiter_shift :
      M.bellmanOp^[k] (Vbar 0) = M.bellmanOp^[k] (V 0) + (M.γ ^ k * b) • unitVec := by
    rw [hVbar0_eq, M.bellmanOp_iterate_add_smul_unitVec]
  have hrhs_nonneg : 0 ≤ M.γ ^ k * ‖V 0 - M.optimalCost‖ + M.γ ^ k * b :=
    add_nonneg (mul_nonneg (pow_nonneg M.γ_nonneg k) (norm_nonneg _))
      (mul_nonneg (pow_nonneg M.γ_nonneg k) hb)
  rw [pi_norm_le_iff_of_nonneg hrhs_nonneg]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hlo_i := hlo_bar i
  have hhi_i := hhi_bar i
  rw [hiter_shift] at hhi_i
  simp only [Vbar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply,
    mul_one] at hlo_i hhi_i
  have hTk_le : M.bellmanOp^[k] (V 0) i - M.optimalCost i ≤ M.γ ^ k * ‖V 0 - M.optimalCost‖ := by
    have h1 : M.bellmanOp^[k] (V 0) i - M.bellmanOp^[k] M.optimalCost i ≤
        ‖M.bellmanOp^[k] (V 0) - M.bellmanOp^[k] M.optimalCost‖ := by
      calc
        M.bellmanOp^[k] (V 0) i - M.bellmanOp^[k] M.optimalCost i
          ≤ |M.bellmanOp^[k] (V 0) i - M.bellmanOp^[k] M.optimalCost i| := le_abs_self _
        _ = ‖(M.bellmanOp^[k] (V 0) - M.bellmanOp^[k] M.optimalCost) i‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ‖M.bellmanOp^[k] (V 0) - M.bellmanOp^[k] M.optimalCost‖ := norm_le_pi_norm _ i
    have h2 := h1.trans (M.norm_bellmanOp_iterate_sub_le (V 0) M.optimalCost k)
    rwa [M.bellmanOp_iterate_optimalCost] at h2
  have hnorm_nonneg : 0 ≤ M.γ ^ k * ‖V 0 - M.optimalCost‖ :=
    mul_nonneg (pow_nonneg M.γ_nonneg k) (norm_nonneg _)
  constructor <;> linarith

/-- One-step `γ`-contraction `‖V_{k+1} - V^*‖_∞ ≤ γ ‖V_k - V^*‖_∞` of optimistic policy iteration
whenever `w ≥ 1` and `T V_0 ≤ V_0`. -/
theorem IsOPISeq.norm_succ_sub_optimalCost_le_of_bellmanOp_le [Nonempty A]
    {M : DiscountedMDP S A} {w : ℕ} {π : ℕ → S → A} {V : ℕ → S → ℝ} (hOPI : M.IsOPISeq w π V)
    (hw : 1 ≤ w) (hV0 : M.bellmanOp (V 0) ≤ V 0) (k : ℕ) :
    ‖V (k + 1) - M.optimalCost‖ ≤ M.γ * ‖V k - M.optimalCost‖ := by
  have hlo : 0 ≤ V (k + 1) - M.optimalCost := fun i ↦ by
    simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg]
    exact (hOPI.optimalCost_le_and_le_iterate_of_bellmanOp_le hw hV0 (k + 1)).1 i
  have hhi : V (k + 1) - M.optimalCost ≤ M.bellmanOp (V k) - M.bellmanOp M.optimalCost :=
    fun i ↦ by
      simp only [Pi.sub_apply, M.bellmanOp_optimalCost]
      exact sub_le_sub_right (hOPI.le_bellmanOp_of_bellmanOp_le hw hV0 k i) (M.optimalCost i)
  exact (norm_le_norm_of_nonneg_of_le hlo hhi).trans (M.norm_bellmanOp_sub_le (V k) M.optimalCost)

/-- Asymptotic convergence `V_k → V^*` of optimistic policy iteration for any `w ≥ 1` and any
initial cost vector `V 0`. -/
theorem IsOPISeq.tendsto_optimalCost [Nonempty A] {M : DiscountedMDP S A} {w : ℕ}
    {π : ℕ → S → A} {V : ℕ → S → ℝ} (hOPI : M.IsOPISeq w π V) (hw : 1 ≤ w) :
    Tendsto V atTop (nhds M.optimalCost) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto
      (fun k : ℕ ↦ M.γ ^ k * ‖V 0 - M.optimalCost‖ + M.γ ^ k * M.opiShift (V 0))
      atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one
    simpa using (hpow.mul_const ‖V 0 - M.optimalCost‖).add (hpow.mul_const (M.opiShift (V 0)))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (hOPI.norm_sub_optimalCost_le hw) hzero

end OptimisticPolicyIteration

end DiscountedMDP

end Papers.arxiv_2404_06136
