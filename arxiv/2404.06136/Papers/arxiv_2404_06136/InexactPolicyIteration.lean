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
public import Papers.arxiv_2404_06136.DynamicProgramming
public import Papers.arxiv_2404_06136.SemismoothNewton
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Inexact Policy Iteration: Local and Global Convergence Analysis

Section 4 up to Section 4.1 (`sn-article.tex:704-1047`) of Gargiani, Sieber, Balta,
Liao-McPherson, and Lygeros, *Inexact Policy Iteration Methods for Large-Scale Markov Decision
Processes* (`arXiv:2404.06136v1`), proved under standard Lean axioms.

## Main declarations
- `IsInexactPISeq`, `isInexactPISeq_iff_bellmanResidual`, `iPIInnerSteps`, `iPIIterates`,
  `iPIPolicies`, `isInexactPISeq_iPIIterates`: iPI sequences and iterative-solver realization.
- `iPILocalRadius`, `inexactPI_local_convergence`, `inexactPI_asymptotic_qLinear_rate`,
  `inexactPI_qSuperlinear_convergence`: local radius `ω` and Q-linear/Q-superlinear convergence.
- `norm_succ_sub_optimalCost_le_add_policyCost`,
  `inexactPI_global_convergence_of_gamma_lt_one_third`, `not_global_gamma_contraction_fin_two`,
  `norm_succ_sub_optimalCost_le_of_modified_stopping`,
  `inexactPI_global_convergence_of_bellmanOp_le`: discount-range and `{V | T V ≤ V}` rates.
- `iPIGlobalBallRadius`, `inexactPI_global_convergence_to_ball`,
  `not_global_conv_corollary_unrestricted_alpha_fin_two`, `iPIGlobalAlphaMax`,
  `tendsto_optimalCost_of_cost_bound`: ball convergence and `(0, α₁)` global convergence.
- `norm_policyEvalResidual_le_of_normStar_contraction`: finite inner-loop termination bound.

## Source correspondence
- `sn-article.tex:715-790` (`\label{eq:stopping_cond}`, `\label{alg:iPI}`): `IsInexactPISeq`,
  `isInexactPISeq_iff_bellmanResidual`, `iPIInnerSteps`, `iPIIterates`, `iPIPolicies`.
- `sn-article.tex:803-837` (`\label{th: iPI_localconvergence}`, `\label{eq: ineq_TH4}`):
  `iPILocalRadius`, `inexactPI_local_convergence`, `inexactPI_asymptotic_qLinear_rate`,
  `inexactPI_qSuperlinear_convergence` (without `NoSpuriousPolicies`).
- `sn-article.tex:849-938` (`\label{prop: upper_bound}`, `\label{prop: global_gamma}`):
  `norm_succ_sub_optimalCost_le_add_policyCost`,
  `inexactPI_global_convergence_of_gamma_lt_one_third`, `not_global_gamma_contraction_fin_two`,
  `norm_succ_sub_optimalCost_le_of_modified_stopping`,
  `inexactPI_global_convergence_of_bellmanOp_le`.
- `sn-article.tex:944-1002` (`\label{th: global_conv_iPI_ball}`, `\label{eq:ineq_alpha}`):
  `iPIGlobalBallRadius`, `norm_sub_optimalCost_le_recursive_geom`,
  `inexactPI_global_convergence_to_ball`, `not_global_conv_corollary_unrestricted_alpha_fin_two`,
  `tendsto_optimalCost_of_cost_bound`.
- `sn-article.tex:1009-1046` (`\label{prop: iPI_stoppingcondition}`):
  `norm_policyEvalResidual_le_of_normStar_contraction`.

## Formalization notes
- Proposition 15 (`\label{prop: global_gamma}`, `sn-article.tex:894-915`): Line 908 uses
  `‖(V_{k+1} - V_k) + J_k r(V_k)‖_∞ ≤ α ‖r(V_k)‖_∞` instead of Algorithm 3's
  `‖r(V_k) + J_k (V_{k+1} - V_k)‖_∞ ≤ α ‖r(V_k)‖_∞`; `not_global_gamma_contraction_fin_two`
  refutes the step bound (`γ = 2 / 5`, `α = 1 / 100`), while `γ < 1 / 3` and modified-residual
  contractions are proved.
- Corollary 17 (`sn-article.tex:984-1002`, following Theorem 16): Lines 990-1001 derive `α₁` for
  `B ≤ ω`, but the statement omits `α < α₁`; `not_global_conv_corollary_unrestricted_alpha_fin_two`
  gives a 2-periodic counterexample for `α > α₁`, and `tendsto_optimalCost_of_cost_bound` proves
  global convergence on `(0, α₁)`.
-/
@[expose] public section
namespace Papers.arxiv_2404_06136
open Asymptotics Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators NNReal Matrix.Norms.Operator
namespace DiscountedMDP
/-! ### Inexact Policy Iteration Sequences and Iterative-Solver Realization -/
section InexactPISeq
variable {S A : Type*} [Fintype S] [Fintype A]
/-- Inexact policy iteration sequence `(π_k, V_k)` with forcing sequence `α`. -/
def IsInexactPISeq [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A) (α : ℕ → ℝ)
    (π : ℕ → (S → A)) (V : ℕ → (S → ℝ)) : Prop :=
  ∀ k : ℕ, M.IsGreedyPolicy (V k) (π (k + 1)) ∧
    ‖M.policyEvalResidual (π (k + 1)) (V (k + 1))‖ ≤
      α k * ‖M.policyEvalResidual (π (k + 1)) (V k)‖
/-- Definitional unfolding of `IsInexactPISeq`. -/
theorem isInexactPISeq_def [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A) (α : ℕ → ℝ)
    (π : ℕ → (S → A)) (V : ℕ → (S → ℝ)) :
    M.IsInexactPISeq α π V = (∀ k : ℕ, M.IsGreedyPolicy (V k) (π (k + 1)) ∧
      ‖M.policyEvalResidual (π (k + 1)) (V (k + 1))‖ ≤
        α k * ‖M.policyEvalResidual (π (k + 1)) (V k)‖) := rfl
/-- Equivalence characterization of `IsInexactPISeq`. -/
@[simp, grind =] theorem isInexactPISeq_iff [DecidableEq S] [Nonempty A] {M : DiscountedMDP S A}
    {α : ℕ → ℝ} {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)} :
    M.IsInexactPISeq α π V ↔ ∀ k : ℕ, M.IsGreedyPolicy (V k) (π (k + 1)) ∧
      ‖M.policyEvalResidual (π (k + 1)) (V (k + 1))‖ ≤
        α k * ‖M.policyEvalResidual (π (k + 1)) (V k)‖ := Iff.rfl
/-- Equivalence between policy-evaluation and Newtonian stopping rules. -/
theorem isInexactPISeq_iff_bellmanResidual [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A)
    {α : ℕ → ℝ} {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)} :
    M.IsInexactPISeq α π V ↔ ∀ k : ℕ, M.IsGreedyPolicy (V k) (π (k + 1)) ∧
      ‖M.bellmanResidual (V k) + M.policyJacobian (π (k + 1)) *ᵥ (V (k + 1) - V k)‖ ≤
        α k * ‖M.bellmanResidual (V k)‖ := by
  rw [isInexactPISeq_iff]; refine forall_congr' fun k ↦ and_congr_right fun hπ ↦ ?_
  have hrk : M.policyEvalResidual (π (k + 1)) (V k) = -M.bellmanResidual (V k) := by
    rw [policyEvalResidual_def, M.bellmanResidual_eq_of_isGreedyPolicy hπ, neg_sub]
  have hrk1 : M.bellmanResidual (V k) + M.policyJacobian (π (k + 1)) *ᵥ (V (k + 1) - V k) =
      -M.policyEvalResidual (π (k + 1)) (V (k + 1)) := by
    rw [M.bellmanResidual_eq_of_isGreedyPolicy hπ, policyEvalResidual_def, mulVec_sub]; abel
  rw [hrk, hrk1, norm_neg, norm_neg]
/-- Minimal inner linear-solver step count satisfying `‖Φ^π(θ_i)‖_∞ ≤ α ‖Φ^π(θ₀)‖_∞`. -/
noncomputable def iPIInnerSteps [DecidableEq S] (M : DiscountedMDP S A)
    (solver : Matrix S S ℝ → (S → ℝ) → (S → ℝ) → (S → ℝ)) (α : ℝ)
    (hTerm : ∀ (π : S → A) (θ₀ : S → ℝ), ∃ i : ℕ,
      ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[i] θ₀)‖ ≤
        α * ‖M.policyEvalResidual π θ₀‖)
    (π : S → A) (θ₀ : S → ℝ) : ℕ := @Nat.find _ (Classical.decPred _) (hTerm π θ₀)
section InnerStepsAPI
variable [DecidableEq S] (M : DiscountedMDP S A)
  (solver : Matrix S S ℝ → (S → ℝ) → (S → ℝ) → (S → ℝ)) (α : ℝ)
  (hTerm : ∀ (π : S → A) (θ₀ : S → ℝ), ∃ i : ℕ,
    ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[i] θ₀)‖ ≤
      α * ‖M.policyEvalResidual π θ₀‖)
/-- Definitional unfolding of `iPIInnerSteps`. -/
theorem iPIInnerSteps_def (π : S → A) (θ₀ : S → ℝ) :
    M.iPIInnerSteps solver α hTerm π θ₀ = @Nat.find _ (Classical.decPred _) (hTerm π θ₀) := rfl
/-- At `i = M.iPIInnerSteps solver α hTerm π θ₀`, the inner iterate stops. -/
theorem iPIInnerSteps_spec (π : S → A) (θ₀ : S → ℝ) :
    ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[
      M.iPIInnerSteps solver α hTerm π θ₀] θ₀)‖ ≤ α * ‖M.policyEvalResidual π θ₀‖ :=
  @Nat.find_spec _ (Classical.decPred _) (hTerm π θ₀)
/-- Upper bound `M.iPIInnerSteps solver α hTerm π θ₀ ≤ n` whenever inner step `n` stops. -/
theorem iPIInnerSteps_le (π : S → A) (θ₀ : S → ℝ) {n : ℕ}
    (hn : ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[n] θ₀)‖ ≤
      α * ‖M.policyEvalResidual π θ₀‖) : M.iPIInnerSteps solver α hTerm π θ₀ ≤ n :=
  @Nat.find_min' _ (Classical.decPred _) (hTerm π θ₀) n hn
/-- Characterization of `M.iPIInnerSteps solver α hTerm π θ₀ = n` as the first stopping step. -/
theorem iPIInnerSteps_eq_iff (π : S → A) (θ₀ : S → ℝ) (n : ℕ) :
    M.iPIInnerSteps solver α hTerm π θ₀ = n ↔
      ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[n] θ₀)‖ ≤
        α * ‖M.policyEvalResidual π θ₀‖ ∧
      ∀ m < n, ¬ ‖M.policyEvalResidual π
        ((solver (M.policyJacobian π) (M.policyCostVec π))^[m] θ₀)‖ ≤
          α * ‖M.policyEvalResidual π θ₀‖ := by
  refine ⟨fun h ↦ ⟨h ▸ M.iPIInnerSteps_spec solver α hTerm π θ₀, fun m hm ↦ ?_⟩,
    fun ⟨hn, hlt⟩ ↦ le_antisymm (M.iPIInnerSteps_le solver α hTerm π θ₀ hn)
      (not_lt.mp fun h ↦ hlt _ h (M.iPIInnerSteps_spec solver α hTerm π θ₀))⟩
  rw [← h, iPIInnerSteps_def] at hm; exact @Nat.find_min _ (Classical.decPred _) (hTerm π θ₀) m hm
end InnerStepsAPI
/-- Outer value iterates generated by inexact policy iteration with inner solver `solver`. -/
noncomputable def iPIIterates [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A)
    (solver : Matrix S S ℝ → (S → ℝ) → (S → ℝ) → (S → ℝ)) (α : ℝ)
    (hTerm : ∀ (π : S → A) (θ₀ : S → ℝ), ∃ i : ℕ,
      ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[i] θ₀)‖ ≤
        α * ‖M.policyEvalResidual π θ₀‖) (V₀ : S → ℝ) : ℕ → (S → ℝ)
  | 0 => V₀
  | k + 1 =>
      let Vk := M.iPIIterates solver α hTerm V₀ k; let π := M.greedyPolicy Vk
      (solver (M.policyJacobian π) (M.policyCostVec π))^[M.iPIInnerSteps solver α hTerm π Vk] Vk
/-- Sequence of greedy policies associated with `M.iPIIterates solver α hTerm V₀`. -/
noncomputable def iPIPolicies [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A)
    (solver : Matrix S S ℝ → (S → ℝ) → (S → ℝ) → (S → ℝ)) (α : ℝ)
    (hTerm : ∀ (π : S → A) (θ₀ : S → ℝ), ∃ i : ℕ,
      ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[i] θ₀)‖ ≤
        α * ‖M.policyEvalResidual π θ₀‖) (V₀ : S → ℝ) : ℕ → (S → A)
  | 0 => M.greedyPolicy V₀
  | k + 1 => M.greedyPolicy (M.iPIIterates solver α hTerm V₀ k)
section IteratesWithSolver
variable [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A)
  (solver : Matrix S S ℝ → (S → ℝ) → (S → ℝ) → (S → ℝ)) (α : ℝ)
  (hTerm : ∀ (π : S → A) (θ₀ : S → ℝ), ∃ i : ℕ,
    ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[i] θ₀)‖ ≤
      α * ‖M.policyEvalResidual π θ₀‖)
/-- Initial iterate `V_0 = V₀` of `iPIIterates`. -/
@[simp] theorem iPIIterates_zero (V₀ : S → ℝ) : M.iPIIterates solver α hTerm V₀ 0 = V₀ := rfl
/-- Initial greedy policy of `iPIPolicies`. -/
@[simp] theorem iPIPolicies_zero (V₀ : S → ℝ) :
    M.iPIPolicies solver α hTerm V₀ 0 = M.greedyPolicy V₀ := rfl
/-- Greedy policy update `π_{k+1} = M.greedyPolicy V_k` of `iPIPolicies`. -/
@[simp] theorem iPIPolicies_succ (V₀ : S → ℝ) (k : ℕ) :
    M.iPIPolicies solver α hTerm V₀ (k + 1) =
      M.greedyPolicy (M.iPIIterates solver α hTerm V₀ k) := rfl
/-- One-step outer value recursion of `iPIIterates`. -/
theorem iPIIterates_succ (V₀ : S → ℝ) (k : ℕ) :
    M.iPIIterates solver α hTerm V₀ (k + 1) =
      (solver (M.policyJacobian (M.iPIPolicies solver α hTerm V₀ (k + 1)))
        (M.policyCostVec (M.iPIPolicies solver α hTerm V₀ (k + 1))))^[
          M.iPIInnerSteps solver α hTerm (M.iPIPolicies solver α hTerm V₀ (k + 1))
            (M.iPIIterates solver α hTerm V₀ k)] (M.iPIIterates solver α hTerm V₀ k) := rfl
/-- Every iterate sequence generated by `iPIIterates` satisfies `M.IsInexactPISeq (fun _ ↦ α)`. -/
theorem isInexactPISeq_iPIIterates (V₀ : S → ℝ) :
    M.IsInexactPISeq (fun _ ↦ α) (M.iPIPolicies solver α hTerm V₀)
      (M.iPIIterates solver α hTerm V₀) :=
  fun _ ↦ ⟨M.isGreedyPolicy_greedyPolicy _, M.iPIInnerSteps_spec solver α hTerm _ _⟩
end IteratesWithSolver
end InexactPISeq

/-! ### Local Q-Linear and Q-Superlinear Convergence -/

section LocalConvergence
variable {S A : Type*} [Fintype S] [Fintype A]
private lemma pow_and_tendsto_of_step_le {V : ℕ → S → ℝ} {V_star : S → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hstep : ∀ k, ‖V (k + 1) - V_star‖ ≤ r * ‖V k - V_star‖) :
    (∀ k, ‖V k - V_star‖ ≤ r ^ k * ‖V 0 - V_star‖) ∧
      Tendsto (fun k ↦ ‖V k - V_star‖) atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 V_star) := by
  have hpow : ∀ k, ‖V k - V_star‖ ≤ r ^ k * ‖V 0 - V_star‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (hstep k).trans ((mul_le_mul_of_nonneg_left ih hr0).trans_eq
        (by rw [pow_succ']; ring))
  have htend_norm : Tendsto (fun k ↦ ‖V k - V_star‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hpow
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖V 0 - V_star‖)
  exact ⟨hpow, htend_norm, tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm⟩
/-- Radius `ω = ((1 - γ) - (1 + γ) α) / C_min` of the local ball of attraction around `V^*`. -/
noncomputable def iPILocalRadius (M : DiscountedMDP S A) (δ α : ℝ) : ℝ :=
  ((1 - M.γ) - (1 + M.γ) * α) / M.semismoothConst δ
/-- Definitional unfolding of `iPILocalRadius`. -/
theorem iPILocalRadius_def (M : DiscountedMDP S A) (δ α : ℝ) :
    M.iPILocalRadius δ α = ((1 - M.γ) - (1 + M.γ) * α) / M.semismoothConst δ := rfl
/-- Positivity of `M.iPILocalRadius δ α` whenever `δ > 0` and `α < (1 - γ) / (1 + γ)`. -/
theorem iPILocalRadius_pos (M : DiscountedMDP S A) {δ α : ℝ} (hδ : 0 < δ)
    (hα : α < (1 - M.γ) / (1 + M.γ)) : 0 < M.iPILocalRadius δ α :=
  div_pos (by linarith [(lt_div_iff₀ M.one_add_γ_pos).mp hα]) (M.semismoothConst_pos hδ)
/-- Fundamental one-step linearization error bound for any inexact policy iteration sequence. -/
theorem norm_succ_sub_optimalCost_le_of_isInexactPISeq [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {α_seq : ℕ → ℝ} {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)}
    (hSeq : M.IsInexactPISeq α_seq π V) (hα_nonneg : ∀ k, 0 ≤ α_seq k) (k : ℕ) :
    ‖V (k + 1) - M.optimalCost‖ ≤ (1 / (1 - M.γ)) *
      (‖M.bellmanResidual (V k) - M.bellmanResidual M.optimalCost -
          M.policyJacobian (π (k + 1)) *ᵥ (V k - M.optimalCost)‖ +
        (1 + M.γ) * α_seq k * ‖V k - M.optimalCost‖) := by
  let Jk := M.policyJacobian (π (k + 1))
  let s1 := M.bellmanResidual (V k) + Jk *ᵥ (V (k + 1) - V k)
  let s2 := M.bellmanResidual (V k) - M.bellmanResidual M.optimalCost -
    Jk *ᵥ (V k - M.optimalCost)
  have hJk_left : Jk⁻¹ * Jk = 1 := Matrix.nonsing_inv_mul Jk
    ((Matrix.isUnit_iff_isUnit_det Jk).mp (M.isUnit_policyJacobian (π (k + 1))))
  have hident : V (k + 1) - M.optimalCost = Jk⁻¹ *ᵥ (s1 - s2) := by
    have hmul : Jk *ᵥ (V (k + 1) - M.optimalCost) = s1 - s2 := by
      simp only [s1, s2, M.bellmanResidual_optimalCost, sub_zero, mulVec_sub]; abel
    rw [← hmul, mulVec_mulVec, hJk_left, one_mulVec]
  have hstop : ‖s1‖ ≤ (1 + M.γ) * α_seq k * ‖V k - M.optimalCost‖ :=
    (((M.isInexactPISeq_iff_bellmanResidual.mp hSeq) k).2).trans
      ((mul_le_mul_of_nonneg_left (M.norm_bellmanResidual_le (V k)) (hα_nonneg k)).trans_eq
        (by ring))
  rw [hident]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans
    ((mul_le_mul (M.linfty_opNorm_policyJacobian_inv_le (π (k + 1)))
      ((norm_sub_le s1 s2).trans_eq (add_comm _ _)) (norm_nonneg _)
      (one_div_nonneg.mpr M.one_sub_γ_pos.le)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hstop)
        (one_div_nonneg.mpr M.one_sub_γ_pos.le)))
/-- Quadratic-plus-linear one-step error bound from global strong semismoothness at `V^*`. -/
theorem norm_succ_sub_optimalCost_le_quadratic_of_isInexactPISeq [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {δ : ℝ} (hδ : M.IsOptStabilityRadius δ) {α_seq : ℕ → ℝ}
    {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)} (hSeq : M.IsInexactPISeq α_seq π V)
    (hα_nonneg : ∀ k, 0 ≤ α_seq k) (k : ℕ) :
    ‖V (k + 1) - M.optimalCost‖ ≤ (M.semismoothConst δ / (1 - M.γ) * ‖V k - M.optimalCost‖ +
      (1 + M.γ) / (1 - M.γ) * α_seq k) * ‖V k - M.optimalCost‖ := by
  have h1 := M.norm_succ_sub_optimalCost_le_of_isInexactPISeq hSeq hα_nonneg k
  have hss := M.norm_bellmanResidual_sub_policyJacobian_le hδ le_rfl (V k) (hSeq k).1
  refine (h1.trans (mul_le_mul_of_nonneg_left (add_le_add hss le_rfl)
    (one_div_nonneg.mpr M.one_sub_γ_pos.le))).trans_eq ?_; field_simp [M.one_sub_γ_ne_zero]
section LocalBall
variable [DecidableEq S] [Nonempty A] (M : DiscountedMDP S A) {δ α : ℝ}
  (hδ : M.IsOptStabilityRadius δ) (hα : α ∈ Set.Ioo (0 : ℝ) ((1 - M.γ) / (1 + M.γ)))
  {α_seq : ℕ → ℝ} {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)} (hSeq : M.IsInexactPISeq α_seq π V)
  (hα_seq : ∀ k, α_seq k ∈ Set.Icc 0 α)
  (hV₀ : V 0 ∈ Metric.ball M.optimalCost (M.iPILocalRadius δ α))
include hδ hα hSeq hα_seq hV₀
/-- Local Q-linear contraction and convergence to `V^*` when `V_0 ∈ B(V^*, ω)`. -/
theorem inexactPI_local_convergence :
    let δ₀ := M.semismoothConst δ / (1 - M.γ) * ‖V 0 - M.optimalCost‖ + (1 + M.γ) / (1 - M.γ) * α
    (0 ≤ δ₀ ∧ δ₀ < 1) ∧ (∀ k, ‖V (k + 1) - M.optimalCost‖ ≤ δ₀ * ‖V k - M.optimalCost‖) ∧
      (∀ k, ‖V k - M.optimalCost‖ ≤ δ₀ ^ k * ‖V 0 - M.optimalCost‖) ∧
      Tendsto (fun k ↦ ‖V k - M.optimalCost‖) atTop (𝓝 0) ∧
      Tendsto V atTop (𝓝 M.optimalCost) := by
  intro δ₀; have hC_pos : 0 < M.semismoothConst δ := M.semismoothConst_pos hδ.1
  have hV₀_norm : ‖V 0 - M.optimalCost‖ < M.iPILocalRadius δ α := by
    rwa [Metric.mem_ball, dist_eq_norm] at hV₀
  have hδ₀_nonneg : 0 ≤ δ₀ := by
    dsimp [δ₀]; positivity [hC_pos.le, M.one_sub_γ_pos.le, M.one_add_γ_pos.le, hα.1.le]
  have hδ₀_lt_one : δ₀ < 1 := by
    have hmul := (lt_div_iff₀ hC_pos).mp hV₀_norm; dsimp [δ₀]
    rw [show M.semismoothConst δ / (1 - M.γ) * ‖V 0 - M.optimalCost‖ +
        (1 + M.γ) / (1 - M.γ) * α =
        (M.semismoothConst δ * ‖V 0 - M.optimalCost‖ + (1 + M.γ) * α) / (1 - M.γ) by ring,
      div_lt_one M.one_sub_γ_pos]; linarith
  have hstep_of (k : ℕ) (hk : ‖V k - M.optimalCost‖ ≤ ‖V 0 - M.optimalCost‖) :
      ‖V (k + 1) - M.optimalCost‖ ≤ δ₀ * ‖V k - M.optimalCost‖ :=
    (M.norm_succ_sub_optimalCost_le_quadratic_of_isInexactPISeq hδ hSeq (fun n ↦ (hα_seq n).1)
      k).trans (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hk (div_nonneg hC_pos.le M.one_sub_γ_pos.le))
          (mul_le_mul_of_nonneg_left (hα_seq k).2
            (div_nonneg M.one_add_γ_pos.le M.one_sub_γ_pos.le))) (norm_nonneg _))
  have hstay : ∀ k, ‖V k - M.optimalCost‖ ≤ ‖V 0 - M.optimalCost‖ := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (hstep_of k ih).trans
        ((mul_le_mul_of_nonneg_right hδ₀_lt_one.le (norm_nonneg _)).trans (by simpa using ih))
  have hstep := fun k ↦ hstep_of k (hstay k)
  obtain ⟨hpow, htend_norm, htend⟩ := pow_and_tendsto_of_step_le hδ₀_nonneg hδ₀_lt_one hstep
  exact ⟨⟨hδ₀_nonneg, hδ₀_lt_one⟩, hstep, hpow, htend_norm, htend⟩
/-- Asymptotic Q-linear contraction rate `(1 + γ) / (1 - γ) * α < 1` inside `B(V^*, ω)`. -/
theorem inexactPI_asymptotic_qLinear_rate :
    (1 + M.γ) / (1 - M.γ) * α < 1 ∧ ∀ ε > 0, ∀ᶠ k in atTop,
      ‖V (k + 1) - M.optimalCost‖ ≤ ((1 + M.γ) / (1 - M.γ) * α + ε) * ‖V k - M.optimalCost‖ := by
  have hrate_lt : (1 + M.γ) / (1 - M.γ) * α < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one M.one_sub_γ_pos]
    linarith [(lt_div_iff₀ M.one_add_γ_pos).mp hα.2]
  refine ⟨hrate_lt, fun ε hε ↦ ?_⟩
  obtain ⟨_, _, _, htend_norm, _⟩ := M.inexactPI_local_convergence hδ hα hSeq hα_seq hV₀
  have hterm_lim :
      Tendsto (fun k ↦ M.semismoothConst δ / (1 - M.γ) * ‖V k - M.optimalCost‖) atTop (𝓝 0) := by
    simpa using htend_norm.const_mul (M.semismoothConst δ / (1 - M.γ))
  filter_upwards [hterm_lim.eventually (gt_mem_nhds hε)] with k hk
  have hαk : (1 + M.γ) / (1 - M.γ) * α_seq k ≤ (1 + M.γ) / (1 - M.γ) * α :=
    mul_le_mul_of_nonneg_left (hα_seq k).2 (div_nonneg M.one_add_γ_pos.le M.one_sub_γ_pos.le)
  exact (M.norm_succ_sub_optimalCost_le_quadratic_of_isInexactPISeq hδ hSeq
    (fun n ↦ (hα_seq n).1) k).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
/-- Local Q-superlinear convergence `(V_{k+1} - V^*) =o[atTop] (V_k - V^*)` when `α_k → 0`. -/
theorem inexactPI_qSuperlinear_convergence (hα_lim : Tendsto α_seq atTop (𝓝 0)) :
    ((fun k ↦ V (k + 1) - M.optimalCost) =o[atTop] (fun k ↦ V k - M.optimalCost)) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ‖V (k + 1) - M.optimalCost‖ ≤ ε * ‖V k - M.optimalCost‖ := by
  obtain ⟨_, _, _, htend_norm, _⟩ := M.inexactPI_local_convergence hδ hα hSeq hα_seq hV₀
  have h1 : Tendsto (fun k ↦ M.semismoothConst δ / (1 - M.γ) * ‖V k - M.optimalCost‖)
      atTop (𝓝 0) := by simpa using htend_norm.const_mul (M.semismoothConst δ / (1 - M.γ))
  have h2 : Tendsto (fun k ↦ (1 + M.γ) / (1 - M.γ) * α_seq k) atTop (𝓝 0) := by
    simpa using hα_lim.const_mul ((1 + M.γ) / (1 - M.γ))
  have hφ_lim := by simpa using h1.add h2
  have hev : ∀ ε > 0, ∀ᶠ k in atTop,
      ‖V (k + 1) - M.optimalCost‖ ≤ ε * ‖V k - M.optimalCost‖ := fun ε hε ↦ by
    filter_upwards [hφ_lim.eventually (gt_mem_nhds hε)] with k hk
    exact (M.norm_succ_sub_optimalCost_le_quadratic_of_isInexactPISeq hδ hSeq
      (fun n ↦ (hα_seq n).1) k).trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  exact ⟨isLittleO_iff.mpr fun ε hε ↦ hev ε hε, hev⟩
end LocalBall
end LocalConvergence

/-! ### Global Suboptimality Bounds, Discount-Range Contractions, and Region of Decreasing -/

section DiscountAndDecreasing
variable {S A : Type*} [Fintype S] [Fintype A]
private lemma norm_le_norm_of_nonneg_of_le_pi {f g : S → ℝ} (hf : 0 ≤ f) (hfg : f ≤ g) :
    ‖f‖ ≤ ‖g‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg g)).mpr fun i ↦ by
  rw [Real.norm_of_nonneg (hf i)]
  exact (hfg i).trans ((le_abs_self (g i)).trans
    ((Real.norm_eq_abs (g i)).symm ▸ norm_le_pi_norm g i))
/-- Bound `‖V_{k+1} - V^{π_{k+1}}‖_∞ ≤ (1 + γ) / (1 - γ) * α_k ‖V_k - V^*‖_∞`. -/
theorem norm_succ_sub_policyCost_le_of_isInexactPISeq [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {α_seq : ℕ → ℝ} {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)}
    (hSeq : M.IsInexactPISeq α_seq π V) (hα_nonneg : ∀ k, 0 ≤ α_seq k) (k : ℕ) :
    ‖V (k + 1) - M.policyCost (π (k + 1))‖ ≤
      (1 + M.γ) / (1 - M.γ) * α_seq k * ‖V k - M.optimalCost‖ := by
  let Jk := M.policyJacobian (π (k + 1))
  have hJk_left : Jk⁻¹ * Jk = 1 := Matrix.nonsing_inv_mul Jk
    ((Matrix.isUnit_iff_isUnit_det Jk).mp (M.isUnit_policyJacobian (π (k + 1))))
  have hident : M.policyCost (π (k + 1)) - V (k + 1) =
      Jk⁻¹ *ᵥ M.policyEvalResidual (π (k + 1)) (V (k + 1)) := by
    rw [policyEvalResidual_def, mulVec_sub, M.policyJacobian_inv_mulVec_policyCostVec,
      mulVec_mulVec, hJk_left, one_mulVec]
  have hrk : ‖M.policyEvalResidual (π (k + 1)) (V k)‖ = ‖M.bellmanResidual (V k)‖ := by
    rw [policyEvalResidual_def, M.bellmanResidual_eq_of_isGreedyPolicy (hSeq k).1, norm_sub_rev]
  rw [norm_sub_rev, hident]
  refine (Matrix.linfty_opNorm_mulVec _ _).trans
    ((mul_le_mul (M.linfty_opNorm_policyJacobian_inv_le (π (k + 1))) (hSeq k).2
      (norm_nonneg _) (one_div_nonneg.mpr M.one_sub_γ_pos.le)).trans ?_)
  rw [hrk]; exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (M.norm_bellmanResidual_le (V k)) (hα_nonneg k))
    (one_div_nonneg.mpr M.one_sub_γ_pos.le)).trans_eq (by ring)
/-- One-step bound decomposing suboptimality of `V_{k+1}` into evaluation and greedy errors. -/
theorem norm_succ_sub_optimalCost_le_add_policyCost [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {α : ℝ} {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)}
    (hSeq : M.IsInexactPISeq (fun _ ↦ α) π V) (hα : 0 ≤ α) (k : ℕ) :
    ‖V (k + 1) - M.optimalCost‖ ≤ (1 + M.γ) / (1 - M.γ) * α * ‖V k - M.optimalCost‖ +
      ‖M.policyCost (π (k + 1)) - M.optimalCost‖ := by
  rw [← sub_add_sub_cancel (V (k + 1)) (M.policyCost (π (k + 1))) M.optimalCost]
  exact (norm_add_le _ _).trans
    (add_le_add (M.norm_succ_sub_policyCost_le_of_isInexactPISeq hSeq (fun _ ↦ hα) k) le_rfl)
/-- Unconditional one-step suboptimality bound with factor `((1 + γ) α + 2 γ) / (1 - γ)`. -/
theorem norm_succ_sub_optimalCost_le_small_gamma [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {α : ℝ} {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)}
    (hSeq : M.IsInexactPISeq (fun _ ↦ α) π V) (hα : 0 ≤ α) (k : ℕ) :
    ‖V (k + 1) - M.optimalCost‖ ≤
      ((1 + M.γ) * α + 2 * M.γ) / (1 - M.γ) * ‖V k - M.optimalCost‖ := by
  have h1 := M.norm_succ_sub_optimalCost_le_add_policyCost hSeq hα k
  have h2 := M.norm_policyCost_sub_optimalCost_le_of_isGreedyPolicy (hSeq k).1
  exact (h1.trans (add_le_add le_rfl h2)).trans_eq (by ring)
/-- Global Q-linear contraction to `V^*` when `γ < 1 / 3` and `α ∈ (0, (1 - 3 γ) / (1 + γ))`. -/
theorem inexactPI_global_convergence_of_gamma_lt_one_third [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) (hγ : M.γ < 1 / 3) :
    0 < (1 - 3 * M.γ) / (1 + M.γ) ∧
      ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) ((1 - 3 * M.γ) / (1 + M.γ)) →
        ∀ {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)}, M.IsInexactPISeq (fun _ ↦ α) π V →
          let rate := ((1 + M.γ) * α + 2 * M.γ) / (1 - M.γ)
          (0 < rate ∧ rate < 1) ∧
            (∀ k, ‖V (k + 1) - M.optimalCost‖ ≤ rate * ‖V k - M.optimalCost‖) ∧
            (∀ k, ‖V k - M.optimalCost‖ ≤ rate ^ k * ‖V 0 - M.optimalCost‖) ∧
            Tendsto V atTop (𝓝 M.optimalCost) := by
  refine ⟨div_pos (by linarith) M.one_add_γ_pos, fun {α} hα {π V} hSeq ↦ ?_⟩; intro rate
  have hrate_pos : 0 < rate := by
    dsimp [rate]; positivity [M.one_add_γ_pos, hα.1, M.γ_pos, M.one_sub_γ_pos]
  have hrate_lt : rate < 1 := by
    dsimp [rate]; rw [div_lt_one M.one_sub_γ_pos]
    linarith [(lt_div_iff₀ M.one_add_γ_pos).mp hα.2]
  have hstep := M.norm_succ_sub_optimalCost_le_small_gamma hSeq hα.1.le
  obtain ⟨hpow, _, htend⟩ := pow_and_tendsto_of_step_le hrate_pos.le hrate_lt hstep
  exact ⟨⟨hrate_pos, hrate_lt⟩, hstep, hpow, htend⟩
/-- Two-state counterexample where iPI with policy-evaluation VI for `γ = 2 / 5 < -1 + √2` and
`α = 1 / 100` violates `‖V_1 - V^*‖_∞ ≤ ((α + γ)(1 + γ) + γ) ‖V_0 - V^*‖_∞`. -/
theorem not_global_gamma_contraction_fin_two :
    ∃ (M : DiscountedMDP (Fin 2) (Fin 2)) (α : ℝ)
      (solver : Matrix (Fin 2) (Fin 2) ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (hTerm : ∀ (π : Fin 2 → Fin 2) (θ₀ : Fin 2 → ℝ), ∃ i : ℕ,
        ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[i] θ₀)‖ ≤
          α * ‖M.policyEvalResidual π θ₀‖) (V₀ : Fin 2 → ℝ),
      M.γ ∈ Set.Ioo (0 : ℝ) (-1 + Real.sqrt 2) ∧
      α ∈ Set.Ioo (0 : ℝ) ((1 - 2 * M.γ - M.γ ^ 2) / (1 + M.γ)) ∧
      M.IsInexactPISeq (fun _ ↦ α) (M.iPIPolicies solver α hTerm V₀)
        (M.iPIIterates solver α hTerm V₀) ∧
      ((α + M.γ) * (1 + M.γ) + M.γ) * ‖V₀ - M.optimalCost‖ <
        ‖M.iPIIterates solver α hTerm V₀ 1 - M.optimalCost‖ := by
  let M : DiscountedMDP (Fin 2) (Fin 2) :=
    { P := fun _ a j ↦ if a = j then 1 else 0, g := fun _ a ↦ if a = 0 then 0 else 79 / 100
      R := 1, γ := 2 / 5, cost_le := fun _ _ ↦ by split_ifs <;> norm_num
      isKernel := (isMDPTransitionKernel_iff).mpr fun a ↦
        ⟨fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by fin_cases a <;> simp⟩
      R_pos := by norm_num, γ_pos := by norm_num, γ_lt_one := by norm_num }
  let α : ℝ := 1 / 100; let V₀ : Fin 2 → ℝ := ![1, -1]
  let solver : Matrix (Fin 2) (Fin 2) ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun J b θ ↦ b + (1 - J) *ᵥ θ
  have hsolver_eq (π : Fin 2 → Fin 2) :
      solver (M.policyJacobian π) (M.policyCostVec π) = M.policyBellmanOp π := by
    ext θ i; have h := congr_fun (M.policyBellmanOp_eq_add_smul_mulVec π θ) i
    simp only [solver, policyJacobian_def, sub_sub_cancel, smul_mulVec] at h ⊢; exact h.symm
  have hres_eq (π : Fin 2 → Fin 2) (W : Fin 2 → ℝ) :
      M.policyEvalResidual π W = M.policyBellmanOp π W - W := by
    rw [M.policyEvalResidual_eq_neg_policyResidual, policyResidual_def, neg_sub]
  have h6 (π : Fin 2 → Fin 2) (θ₀ : Fin 2 → ℝ) :
      ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[6] θ₀)‖ ≤
        α * ‖M.policyEvalResidual π θ₀‖ := by
    rw [hsolver_eq π, hres_eq π, hres_eq π,
      ← Function.iterate_succ_apply' (M.policyBellmanOp π) 6 θ₀, Function.iterate_succ_apply]
    exact (M.norm_policyBellmanOp_iterate_sub_le π (M.policyBellmanOp π θ₀) θ₀ 6).trans
      (mul_le_mul_of_nonneg_right (by norm_num [M, α]) (norm_nonneg _))
  have hTerm : ∀ (π : Fin 2 → Fin 2) (θ₀ : Fin 2 → ℝ), ∃ i : ℕ,
      ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[i] θ₀)‖ ≤
        α * ‖M.policyEvalResidual π θ₀‖ := fun π θ₀ ↦ ⟨6, h6 π θ₀⟩
  have hopt : M.optimalCost = 0 := by
    symm; apply M.eq_optimalCost_of_fixedPt; ext i; rw [bellmanOp_apply]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by simp [M]))
      (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ by fin_cases a <;> simp [M]; norm_num)
  have hgreedy : M.greedyPolicy V₀ = fun _ ↦ 1 := by
    have hg := (M.isGreedyPolicy_iff_forall).mp (M.isGreedyPolicy_greedyPolicy V₀)
    ext i; have hi := hg i 1; generalize ha : M.greedyPolicy V₀ i = a at hi
    fin_cases a <;> [(exfalso; simp [M, V₀] at hi; norm_num at hi); rfl]
  have hT1 (w : Fin 2 → ℝ) :
      M.policyBellmanOp (fun _ ↦ 1) w = fun _ ↦ 79 / 100 + (2 / 5) * w 1 := by
    ext i; simp [policyBellmanOp_apply, M]
  have hres0 : ‖M.policyEvalResidual (fun _ ↦ 1) V₀‖ = 139 / 100 := by
    rw [hres_eq, hT1]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> simp [V₀] <;> norm_num) ?_
    have hv : ‖((fun _ : Fin 2 ↦ 79 / 100 + (2 / 5) * V₀ 1) - V₀) 1‖ = 139 / 100 := by
      simp [V₀, Real.norm_eq_abs]; norm_num
    linarith [norm_le_pi_norm ((fun _ : Fin 2 ↦ 79 / 100 + (2 / 5) * V₀ 1) - V₀) 1]
  let n := M.iPIInnerSteps solver α hTerm (fun _ ↦ 1) V₀
  have hn_le : n ≤ 6 := M.iPIInnerSteps_le solver α hTerm (fun _ ↦ 1) V₀ (h6 _ V₀)
  have hn_spec : |((M.policyBellmanOp (fun _ ↦ 1))^[n] V₀ 1) -
      (79 / 100 + 2 / 5 * ((M.policyBellmanOp (fun _ ↦ 1))^[n] V₀ 1))| ≤ 139 / 10000 := by
    have hsp := M.iPIInnerSteps_spec solver α hTerm (fun _ ↦ 1) V₀
    rw [show M.iPIInnerSteps solver α hTerm (fun _ ↦ 1) V₀ = n from rfl,
      hsolver_eq, hres0, hres_eq] at hsp
    have hc1 := (norm_le_pi_norm _ 1).trans hsp
    rw [Pi.sub_apply, hT1, Real.norm_eq_abs, abs_sub_comm] at hc1
    exact hc1.trans (by norm_num [α])
  have hn_eq : n = 6 := by
    interval_cases n <;> simp only [Function.iterate_zero, Function.iterate_succ_apply',
      id_eq, hT1, V₀, Matrix.cons_val_one, Matrix.cons_val_zero] at hn_spec <;>
      norm_num at hn_spec; rfl
  have hV₀_norm : ‖V₀ - M.optimalCost‖ = 1 := by
    rw [hopt, sub_zero]; exact le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp [V₀])
      (by simpa [V₀] using norm_le_pi_norm V₀ 0)
  have hV₁_gt : 1 < ‖M.iPIIterates solver α hTerm V₀ 1 - M.optimalCost‖ := by
    rw [hopt, sub_zero, iPIIterates_succ, iPIPolicies_succ, iPIIterates_zero, hgreedy,
      show M.iPIInnerSteps solver α hTerm (fun _ ↦ 1) V₀ = n from rfl, hn_eq, hsolver_eq]
    have hc0 := norm_le_pi_norm ((M.policyBellmanOp (fun _ ↦ 1))^[6] V₀) 0
    have hval : 1 < (M.policyBellmanOp (fun _ ↦ 1))^[6] V₀ 0 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hT1, V₀,
        Matrix.cons_val_one]; norm_num
    rw [Real.norm_eq_abs] at hc0
    linarith [le_abs_self ((M.policyBellmanOp (fun _ ↦ 1))^[6] V₀ 0)]
  refine ⟨M, α, solver, hTerm, V₀, ⟨by norm_num [M], ?_⟩, by norm_num [M, α],
    M.isInexactPISeq_iPIIterates solver α hTerm V₀, ?_⟩
  · have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    change (2 / 5 : ℝ) < -1 + Real.sqrt 2; linarith
  · rw [hV₀_norm]
    exact (by norm_num [M, α] : ((α + M.γ) * (1 + M.γ) + M.γ) * 1 < 1).trans hV₁_gt
/-- Global contraction with rate `(α + γ)(1 + γ) + γ < 1` under the modified residual bound
`‖(V_{k+1} - V_k) + (I - γ P^{π_{k+1}}) r(V_k)‖_∞ ≤ α ‖r(V_k)‖_∞` for `γ ∈ (0, -1 + √2)`. -/
theorem norm_succ_sub_optimalCost_le_of_modified_stopping [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) (hγ : M.γ ∈ Set.Ioo (0 : ℝ) (-1 + Real.sqrt 2)) :
    0 < (1 - 2 * M.γ - M.γ ^ 2) / (1 + M.γ) ∧
      ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) ((1 - 2 * M.γ - M.γ ^ 2) / (1 + M.γ)) →
        ∀ {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)},
          (∀ k, ‖(V (k + 1) - V k) +
              M.policyJacobian (π (k + 1)) *ᵥ M.bellmanResidual (V k)‖ ≤
            α * ‖M.bellmanResidual (V k)‖) →
          let rate := (α + M.γ) * (1 + M.γ) + M.γ
          (0 < rate ∧ rate < 1) ∧
            (∀ k, ‖V (k + 1) - M.optimalCost‖ ≤ rate * ‖V k - M.optimalCost‖) ∧
            Tendsto V atTop (𝓝 M.optimalCost) := by
  have hsq : (1 + M.γ) ^ 2 < 2 := by
    have hlt := pow_lt_pow_left₀ (by linarith [hγ.2] : 1 + M.γ < Real.sqrt 2)
      M.one_add_γ_pos.le (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt zero_le_two] at hlt
  refine ⟨div_pos (by nlinarith) M.one_add_γ_pos, fun {α} hα {π V} hMod ↦ ?_⟩; intro rate
  have hrate_pos : 0 < rate := by dsimp [rate]; positivity [hα.1, M.γ_pos, M.one_add_γ_pos]
  have hrate_lt : rate < 1 := by
    dsimp [rate]; nlinarith [(lt_div_iff₀ M.one_add_γ_pos).mp hα.2, M.one_add_γ_pos]
  have hstep : ∀ k, ‖V (k + 1) - M.optimalCost‖ ≤ rate * ‖V k - M.optimalCost‖ := fun k ↦ by
    have hsplit : V (k + 1) - M.optimalCost =
        ((V (k + 1) - V k) + M.policyJacobian (π (k + 1)) *ᵥ M.bellmanResidual (V k)) +
          (M.γ • M.policyMatrix (π (k + 1))) *ᵥ M.bellmanResidual (V k) +
          (M.bellmanOp (V k) - M.optimalCost) := by
      have hj : M.policyJacobian (π (k + 1)) *ᵥ M.bellmanResidual (V k) +
          (M.γ • M.policyMatrix (π (k + 1))) *ᵥ M.bellmanResidual (V k) =
          M.bellmanResidual (V k) := by
        rw [← add_mulVec, policyJacobian_def, sub_add_cancel, one_mulVec]
      rw [add_assoc (V (k + 1) - V k), hj, bellmanResidual_def]; abel
    have h1 : ‖(V (k + 1) - V k) + M.policyJacobian (π (k + 1)) *ᵥ M.bellmanResidual (V k)‖ ≤
        α * (1 + M.γ) * ‖V k - M.optimalCost‖ :=
      (hMod k).trans
        ((mul_le_mul_of_nonneg_left (M.norm_bellmanResidual_le (V k)) hα.1.le).trans_eq (by ring))
    have hP := linfty_opNorm_le_one_of_isStochasticMatrix
      (M.isStochasticMatrix_policyMatrix (π (k + 1)))
    have h2 : ‖(M.γ • M.policyMatrix (π (k + 1))) *ᵥ M.bellmanResidual (V k)‖ ≤
        M.γ * (1 + M.γ) * ‖V k - M.optimalCost‖ := by
      rw [smul_mulVec, norm_smul, Real.norm_of_nonneg M.γ_nonneg]
      exact (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) M.γ_nonneg).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul hP (M.norm_bellmanResidual_le (V k)) (norm_nonneg _) zero_le_one)
          M.γ_nonneg).trans_eq (by ring))
    have h3 : ‖M.bellmanOp (V k) - M.optimalCost‖ ≤ M.γ * ‖V k - M.optimalCost‖ := by
      simpa [M.bellmanOp_optimalCost] using M.norm_bellmanOp_sub_le (V k) M.optimalCost
    rw [hsplit]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [rate]; ring))
  obtain ⟨_, _, htend⟩ := pow_and_tendsto_of_step_le hrate_pos.le hrate_lt hstep
  exact ⟨⟨hrate_pos, hrate_lt⟩, hstep, htend⟩
/-- Global Q-linear contraction on `{V | T V ≤ V}` for `α ∈ (0, (1 - γ)² / (1 + γ))`. -/
theorem inexactPI_global_convergence_of_bellmanOp_le [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) ((1 - M.γ) ^ 2 / (1 + M.γ)))
    {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)} (hSeq : M.IsInexactPISeq (fun _ ↦ α) π V)
    (hDec : ∀ k, M.bellmanOp (V k) ≤ V k) :
    let rate := (1 + M.γ) * α / (1 - M.γ) + M.γ
    (0 < rate ∧ rate < 1) ∧ (∀ k, ‖V (k + 1) - M.optimalCost‖ ≤ rate * ‖V k - M.optimalCost‖) ∧
      (∀ k, ‖V k - M.optimalCost‖ ≤ rate ^ k * ‖V 0 - M.optimalCost‖) ∧
      Tendsto V atTop (𝓝 M.optimalCost) := by
  intro rate
  have hrate_pos : 0 < rate := by
    dsimp [rate]; positivity [M.one_add_γ_pos, hα.1, M.one_sub_γ_pos, M.γ_pos]
  have hrate_lt : rate < 1 := by
    have hdiv : (1 + M.γ) * α / (1 - M.γ) < 1 - M.γ :=
      (div_lt_iff₀ M.one_sub_γ_pos).mpr (by linarith [(lt_div_iff₀ M.one_add_γ_pos).mp hα.2])
    dsimp [rate]; linarith
  have hstep : ∀ k, ‖V (k + 1) - M.optimalCost‖ ≤ rate * ‖V k - M.optimalCost‖ := fun k ↦ by
    have hlo : 0 ≤ M.policyCost (π (k + 1)) - M.optimalCost := fun i ↦
      sub_nonneg.mpr (M.optimalCost_le_policyCost (π (k + 1)) i)
    have hhi : M.policyCost (π (k + 1)) - M.optimalCost ≤
        M.bellmanOp (V k) - M.bellmanOp M.optimalCost := fun i ↦ by
      simp only [Pi.sub_apply, M.bellmanOp_optimalCost]
      exact sub_le_sub_right
        (M.policyCost_le_bellmanOp_of_bellmanOp_le (hDec k) (hSeq k).1 i) (M.optimalCost i)
    have hpol : ‖M.policyCost (π (k + 1)) - M.optimalCost‖ ≤ M.γ * ‖V k - M.optimalCost‖ :=
      (norm_le_norm_of_nonneg_of_le_pi hlo hhi).trans
        (M.norm_bellmanOp_sub_le (V k) M.optimalCost)
    exact ((M.norm_succ_sub_optimalCost_le_add_policyCost hSeq hα.1.le k).trans
      (add_le_add le_rfl hpol)).trans_eq (by dsimp [rate]; ring)
  obtain ⟨hpow, _, htend⟩ := pow_and_tendsto_of_step_le hrate_pos.le hrate_lt hstep
  exact ⟨⟨hrate_pos, hrate_lt⟩, hstep, hpow, htend⟩
end DiscountAndDecreasing

/-! ### Global Convergence to a Neighborhood and Small-Cost Global Convergence -/

section GlobalBallAndCostBound
variable {S A : Type*} [Fintype S] [Fintype A]
/-- Asymptotic global ball radius `B = 2 R / ((1 - γ) (1 - ζ))`. -/
noncomputable def iPIGlobalBallRadius (M : DiscountedMDP S A) (α : ℝ) : ℝ :=
  2 * M.R / ((1 - M.γ) * (1 - (1 + M.γ) / (1 - M.γ) * α))
/-- Definitional unfolding of `iPIGlobalBallRadius`. -/
theorem iPIGlobalBallRadius_def (M : DiscountedMDP S A) (α : ℝ) :
    M.iPIGlobalBallRadius α = 2 * M.R / ((1 - M.γ) * (1 - (1 + M.γ) / (1 - M.γ) * α)) := rfl
/-- Simplified expression `M.iPIGlobalBallRadius α = 2 R / ((1 - γ) - (1 + γ) α)`. -/
theorem iPIGlobalBallRadius_eq (M : DiscountedMDP S A) (α : ℝ) :
    M.iPIGlobalBallRadius α = 2 * M.R / ((1 - M.γ) - (1 + M.γ) * α) := by
  rw [iPIGlobalBallRadius_def]; congr 1; field_simp [M.one_sub_γ_ne_zero]
/-- One-step suboptimality bound comparing iPI against exact PI initialized at `π_1`. -/
theorem norm_succ_sub_optimalCost_le_piIteratesFrom [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {α : ℝ} {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)}
    (hSeq : M.IsInexactPISeq (fun _ ↦ α) π V) (hα : 0 ≤ α) (k : ℕ) :
    ‖V (k + 1) - M.optimalCost‖ ≤ (1 + M.γ) / (1 - M.γ) * α * ‖V k - M.optimalCost‖ +
      M.γ ^ (k + 1) * ‖M.policyCost (π 1) - M.optimalCost‖ + 2 * M.R / (1 - M.γ) := by
  have h1 := M.norm_succ_sub_optimalCost_le_add_policyCost hSeq hα k
  have hdiff : ‖M.policyCost (π (k + 1)) - M.piIteratesFrom (π 1) (k + 1)‖ ≤
      2 * M.R / (1 - M.γ) := by
    rw [piIteratesFrom_def]; exact (norm_sub_le _ _).trans
      ((add_le_add (M.norm_policyCost_le _) (M.norm_policyCost_le _)).trans_eq (by ring))
  have hpi := (M.isPISeq_piPolicyFrom (π 1)).norm_sub_optimalCost_le (k + 1)
  rw [piIteratesFrom_zero] at hpi
  have hpol : ‖M.policyCost (π (k + 1)) - M.optimalCost‖ ≤
      2 * M.R / (1 - M.γ) + M.γ ^ (k + 1) * ‖M.policyCost (π 1) - M.optimalCost‖ := by
    rw [← sub_add_sub_cancel (M.policyCost (π (k + 1))) (M.piIteratesFrom (π 1) (k + 1))]
    exact (norm_add_le _ _).trans (add_le_add hdiff hpi)
  linarith
/-- Recursive multi-step bound on `‖V_{k+1} - V^*‖_∞` via geometric sums in `ζ` and `ζ / γ`. -/
theorem norm_sub_optimalCost_le_recursive_geom [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {α : ℝ} {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)}
    (hSeq : M.IsInexactPISeq (fun _ ↦ α) π V) (hα : 0 ≤ α) (k : ℕ) :
    let ζ := (1 + M.γ) / (1 - M.γ) * α
    ‖V (k + 1) - M.optimalCost‖ ≤ ζ ^ (k + 1) * ‖V 0 - M.optimalCost‖ +
      ‖M.policyCost (π 1) - M.optimalCost‖ *
        (M.γ ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), (ζ / M.γ) ^ j) +
      (2 * M.R / (1 - M.γ)) * ∑ j ∈ Finset.range (k + 1), ζ ^ j := by
  intro ζ
  have hζ_nonneg : 0 ≤ ζ := by dsimp [ζ]; positivity [M.one_add_γ_pos.le, M.one_sub_γ_pos.le, hα]
  induction k with
  | zero =>
    have h0 := M.norm_succ_sub_optimalCost_le_piIteratesFrom hSeq hα 0; rw [pow_one] at h0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, mul_one]
    dsimp [ζ]; linarith
  | succ k ih =>
    have hstep := M.norm_succ_sub_optimalCost_le_piIteratesFrom hSeq hα (k + 1)
    have hmul := mul_le_mul_of_nonneg_left ih hζ_nonneg
    have hsum1 : M.γ ^ (k + 2) * ∑ j ∈ Finset.range (k + 2), (ζ / M.γ) ^ j =
        M.γ ^ (k + 2) + ζ * (M.γ ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), (ζ / M.γ) ^ j) := by
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, add_comm]; congr 1
      have hpull : ∑ j ∈ Finset.range (k + 1), (ζ / M.γ) ^ (j + 1) =
          (ζ / M.γ) * ∑ j ∈ Finset.range (k + 1), (ζ / M.γ) ^ j := by
        simp_rw [pow_succ', ← Finset.mul_sum]
      rw [hpull, pow_succ M.γ (k + 1)]; field_simp [M.γ_pos.ne']
    have hsum2 : ∑ j ∈ Finset.range (k + 2), ζ ^ j =
        1 + ζ * ∑ j ∈ Finset.range (k + 1), ζ ^ j := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]; simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hsum1, hsum2, pow_succ' ζ (k + 1)]; dsimp [ζ] at hmul ⊢; linarith
/-- Vanishing limit `γ^{k+1} ∑_{j=0}^k (ζ / γ)^j → 0` for every `ζ ∈ [0, 1)`. -/
theorem tendsto_pow_mul_geom_sum_div_zero (M : DiscountedMDP S A) {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    Tendsto (fun k : ℕ ↦ M.γ ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), (ζ / M.γ) ^ j)
      atTop (𝓝 0) := by
  rcases eq_or_ne ζ M.γ with rfl | hne
  · have heq : (fun k : ℕ ↦ M.γ ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), (M.γ / M.γ) ^ j) =
        fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * M.γ ^ (k + 1) := by
      ext k; rw [div_self M.γ_pos.ne']; simp [mul_comm]
    rw [heq]; exact (tendsto_self_mul_const_pow_of_lt_one M.γ_nonneg M.γ_lt_one).comp
      (tendsto_add_atTop_nat 1)
  · have hdiv_ne : ζ / M.γ ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq M.γ_pos.ne').mp h)
    have hsub_ne : ζ / M.γ - 1 ≠ 0 := sub_ne_zero.mpr hdiv_ne
    have heq : (fun k : ℕ ↦ M.γ ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), (ζ / M.γ) ^ j) =
        fun k : ℕ ↦ (ζ ^ (k + 1) - M.γ ^ (k + 1)) / (ζ / M.γ - 1) := by
      ext k; rw [geom_sum_eq hdiv_ne, div_pow]
      field_simp [pow_ne_zero (k + 1) M.γ_pos.ne', hsub_ne]
    rw [heq]
    have hζ_lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hζ0 hζ1).comp (tendsto_add_atTop_nat 1)
    have hγ_lim := (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).comp
      (tendsto_add_atTop_nat 1)
    simpa using (hζ_lim.sub hγ_lim).div_const (ζ / M.γ - 1)
/-- Global convergence of iPI to `B(V^*, B)` for every `α ∈ (0, (1 - γ) / (1 + γ))`. -/
theorem inexactPI_global_convergence_to_ball [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) ((1 - M.γ) / (1 + M.γ)))
    {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)} (hSeq : M.IsInexactPISeq (fun _ ↦ α) π V) :
    let B := M.iPIGlobalBallRadius α
    0 < B ∧ (∀ ε > 0, ∀ᶠ k in atTop, V k ∈ Metric.ball M.optimalCost (B + ε)) ∧
      Tendsto (fun k ↦ Metric.infDist (V k) (Metric.ball M.optimalCost B)) atTop (𝓝 0) := by
  intro B; let ζ := (1 + M.γ) / (1 - M.γ) * α
  have hζ_pos : 0 < ζ := by dsimp [ζ]; positivity [M.one_add_γ_pos, M.one_sub_γ_pos, hα.1]
  have hζ_lt : ζ < 1 := by
    dsimp [ζ]; rw [div_mul_eq_mul_div, div_lt_one M.one_sub_γ_pos]
    linarith [(lt_div_iff₀ M.one_add_γ_pos).mp hα.2]
  have hB_pos : 0 < B := by
    dsimp [B]; rw [iPIGlobalBallRadius_def]
    exact div_pos (mul_pos zero_lt_two M.R_pos) (mul_pos M.one_sub_γ_pos (sub_pos.mpr hζ_lt))
  have hrhs_lim : Tendsto (fun k : ℕ ↦ ζ ^ (k + 1) * ‖V 0 - M.optimalCost‖ +
      ‖M.policyCost (π 1) - M.optimalCost‖ *
        (M.γ ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), (ζ / M.γ) ^ j) +
      (2 * M.R / (1 - M.γ)) * ∑ j ∈ Finset.range (k + 1), ζ ^ j) atTop (𝓝 B) := by
    have h1 : Tendsto (fun k : ℕ ↦ ζ ^ (k + 1) * ‖V 0 - M.optimalCost‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hζ_pos.le hζ_lt).comp
        (tendsto_add_atTop_nat 1)).mul_const ‖V 0 - M.optimalCost‖
    have h2 : Tendsto (fun k : ℕ ↦ ‖M.policyCost (π 1) - M.optimalCost‖ *
        (M.γ ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), (ζ / M.γ) ^ j)) atTop (𝓝 0) := by
      simpa using (M.tendsto_pow_mul_geom_sum_div_zero hζ_pos.le hζ_lt).const_mul _
    have hgeom : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), ζ ^ j) atTop (𝓝 (1 - ζ)⁻¹) :=
      (hasSum_geometric_of_lt_one hζ_pos.le hζ_lt).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hB_eq : (2 * M.R / (1 - M.γ)) * (1 - ζ)⁻¹ = B := by
      dsimp [B, ζ]
      rw [iPIGlobalBallRadius_def, div_mul_eq_div_div, div_eq_mul_inv (2 * M.R / (1 - M.γ))]
    have h3 : Tendsto (fun k : ℕ ↦ (2 * M.R / (1 - M.γ)) *
        ∑ j ∈ Finset.range (k + 1), ζ ^ j) atTop (𝓝 B) := by
      rw [← hB_eq]; exact hgeom.const_mul (2 * M.R / (1 - M.γ))
    simpa using (h1.add h2).add h3
  have hball : ∀ ε > 0, ∀ᶠ k in atTop, V k ∈ Metric.ball M.optimalCost (B + ε) := fun ε hε ↦ by
    have hev : ∀ᶠ k in atTop, V (k + 1) ∈ Metric.ball M.optimalCost (B + ε) := by
      filter_upwards [hrhs_lim.eventually (gt_mem_nhds (by linarith : B < B + ε))] with k hk
      rw [Metric.mem_ball, dist_eq_norm]
      exact (M.norm_sub_optimalCost_le_recursive_geom hSeq hα.1.le k).trans_lt hk
    rw [Filter.eventually_atTop] at hev ⊢; obtain ⟨K, hK⟩ := hev
    refine ⟨K + 1, fun m hm ↦ ?_⟩; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show K + 1 + j = (K + j) + 1 by omega]; exact hK (K + j) (Nat.le_add_right K j)
  refine ⟨hB_pos, hball, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hball (ε / 2) (half_pos hε))
  refine ⟨K, fun k hk ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  have hVk := hK k hk; rw [Metric.mem_ball, dist_eq_norm] at hVk
  rcases lt_or_ge ‖V k - M.optimalCost‖ B with hlt | hge
  · rw [Metric.infDist_zero_of_mem (by rwa [Metric.mem_ball, dist_eq_norm])]; exact hε
  · let δ' := min (B / 2) (ε / 2); have hδ'_pos : 0 < δ' := lt_min (half_pos hB_pos) (half_pos hε)
    have hBδ : 0 < B - δ' := by linarith [min_le_left (B / 2) (ε / 2)]
    have hnorm_pos : 0 < ‖V k - M.optimalCost‖ := hB_pos.trans_le hge
    let y : S → ℝ := M.optimalCost + ((B - δ') / ‖V k - M.optimalCost‖) • (V k - M.optimalCost)
    have hy : y ∈ Metric.ball M.optimalCost B := by
      rw [Metric.mem_ball, dist_eq_norm, show y - M.optimalCost =
        ((B - δ') / ‖V k - M.optimalCost‖) • (V k - M.optimalCost) from add_sub_cancel_left _ _,
        norm_smul, Real.norm_of_nonneg (div_nonneg hBδ.le hnorm_pos.le),
        div_mul_cancel₀ _ hnorm_pos.ne']; linarith
    have hdist : dist (V k) y < ε := by
      rw [dist_eq_norm, show V k - y = (1 - (B - δ') / ‖V k - M.optimalCost‖) •
        (V k - M.optimalCost) by dsimp [y]; rw [sub_smul, one_smul]; abel]
      have hnonneg : 0 ≤ 1 - (B - δ') / ‖V k - M.optimalCost‖ := by
        rw [sub_nonneg, div_le_one hnorm_pos]; linarith
      rw [norm_smul, Real.norm_of_nonneg hnonneg, sub_mul, one_mul,
        div_mul_cancel₀ _ hnorm_pos.ne']; linarith [min_le_right (B / 2) (ε / 2)]
    exact (Metric.infDist_le_dist_of_mem hy).trans_lt hdist
private def mkNilMat (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c * d, - c ^ 2; d ^ 2, - c * d]
private lemma smul_mkNilMat_mul_self (s c d : ℝ) :
    (s • mkNilMat c d) * (s • mkNilMat c d) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mkNilMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Two-state counterexample satisfying `NoSpuriousPolicies`, `M.IsOptStabilityRadius 20`, and
`R < (1 - γ)^{3/2} δ / 2`, where for `α = 89 / 100 ∈ (0, (1 - γ) / (1 + γ))` a 1-step
preconditioned solver generates a non-convergent 2-periodic iPI sequence. -/
theorem not_global_conv_corollary_unrestricted_alpha_fin_two :
    ∃ (M : DiscountedMDP (Fin 2) (Fin 2)) (δ α : ℝ)
      (solver : Matrix (Fin 2) (Fin 2) ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (hTerm : ∀ (π : Fin 2 → Fin 2) (θ₀ : Fin 2 → ℝ), ∃ i : ℕ,
        ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[i] θ₀)‖ ≤
          α * ‖M.policyEvalResidual π θ₀‖) (V₀ : Fin 2 → ℝ),
      M.NoSpuriousPolicies ∧ M.IsOptStabilityRadius δ ∧
      M.R < (1 - M.γ) ^ ((3 : ℝ) / 2) * δ / 2 ∧
      α ∈ Set.Ioo (0 : ℝ) ((1 - M.γ) / (1 + M.γ)) ∧
      M.IsInexactPISeq (fun _ ↦ α) (M.iPIPolicies solver α hTerm V₀)
        (M.iPIIterates solver α hTerm V₀) ∧
      (∀ k, M.iPIIterates solver α hTerm V₀ k =
        if Even k then ![37, -34] else ![-17, 38]) ∧
      ¬ Tendsto (fun k ↦ ‖M.iPIIterates solver α hTerm V₀ k - M.optimalCost‖) atTop (𝓝 0) := by
  let M : DiscountedMDP (Fin 2) (Fin 2) :=
    { P := fun i a j ↦ if a = 0 then (if i = j then 0 else 1) else (if i = j then 1 else 0)
      g := fun _ a ↦ if a = 0 then -1 else 1, R := 1, γ := 1 / 20
      cost_le := fun _ _ ↦ by split_ifs <;> norm_num
      isKernel := (isMDPTransitionKernel_iff).mpr fun a ↦
        ⟨fun _ _ ↦ by split_ifs <;> norm_num,
          fun i ↦ by fin_cases a <;> fin_cases i <;> simp [Fin.sum_univ_two]⟩
      R_pos := by norm_num, γ_pos := by norm_num, γ_lt_one := by norm_num }
  have hopt : M.optimalCost = fun _ ↦ -20 / 19 := by
    symm; apply M.eq_optimalCost_of_fixedPt; ext i; rw [bellmanOp_apply]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans
      (by fin_cases i <;> simp [M, Fin.sum_univ_two] <;> norm_num))
      (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ by
        fin_cases i <;> fin_cases a <;> simp [M, Fin.sum_univ_two] <;> norm_num)
  have hcost (π : Fin 2 → Fin 2) (w : Fin 2 → ℝ) (hw : ∀ i, M.policyBellmanOp π w i = w i) :
      M.policyCost π = w := by symm; apply M.eq_policyCost_of_fixedPt; ext i; exact hw i
  have hcost00 : M.policyCost ![0, 0] = fun _ ↦ -20 / 19 := hcost _ _ fun i ↦ by
    fin_cases i <;> simp [policyBellmanOp_apply, M, Fin.sum_univ_two] <;> norm_num
  have huniq00 {U : Fin 2 → ℝ} (h1 : -40 < U 0 - U 1) (h2 : U 0 - U 1 < 40)
      {π : Fin 2 → Fin 2} (hπ : M.IsGreedyPolicy U π) : π = ![0, 0] := by
    have hg := (M.isGreedyPolicy_iff_forall).mp hπ
    funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · have hi := hg 0 0; generalize ha : π 0 = a at hi ⊢
      fin_cases a <;> [rfl; (exfalso; simp [M, Fin.sum_univ_two] at hi; linarith)]
    · have hi := hg 1 0; generalize ha : π 1 = a at hi ⊢
      fin_cases a <;> [rfl; (exfalso; simp [M, Fin.sum_univ_two] at hi; linarith)]
  have hns : M.NoSpuriousPolicies := by
    have hdiff_cont : Continuous fun U : Fin 2 → ℝ ↦ U 0 - U 1 :=
      (continuous_apply 0).sub (continuous_apply 1)
    intro π hπ; rw [show {V : Fin 2 → ℝ | M.bellmanResidual V = M.policyResidual π V} =
      {V : Fin 2 → ℝ | M.IsGreedyPolicy V π} from
      Set.ext fun _ ↦ M.bellmanResidual_eq_policyResidual_iff]
    generalize ha0 : π 0 = a0, ha1 : π 1 = a1
    have hπ_eta : π = ![a0, a1] := by ext i; fin_cases i <;> simp [ha0, ha1]
    have hmem (W : Fin 2 → ℝ) {t : Set (Fin 2 → ℝ)} (ht : IsOpen t) (h0 : W ∈ t)
        (hsub : ∀ U ∈ t, ∀ i a, M.g i (![a0, a1] i) + M.γ * ∑ j, M.P i (![a0, a1] i) j * U j ≤
          M.g i a + M.γ * ∑ j, M.P i a j * U j) :
        (interior {V : Fin 2 → ℝ | M.IsGreedyPolicy V π}).Nonempty :=
      ⟨W, interior_maximal (fun U hU ↦ hπ_eta ▸ (M.isGreedyPolicy_iff_forall).mpr (hsub U hU))
        ht h0⟩
    rcases (M.mem_activePolicies_iff).mp hπ with ⟨V, hV⟩; fin_cases a0 <;> fin_cases a1
    · exact hmem ![0, 0] (t := {U | -40 < U 0 - U 1} ∩ {U | U 0 - U 1 < 40})
        ((isOpen_lt continuous_const hdiff_cont).inter (isOpen_lt hdiff_cont continuous_const))
        (by change -40 < (0 : ℝ) - 0 ∧ (0 : ℝ) - 0 < 40; norm_num)
        fun U ⟨(h1 : -40 < U 0 - U 1), (h2 : U 0 - U 1 < 40)⟩ i a ↦ by
          fin_cases i <;> fin_cases a <;> simp [M, Fin.sum_univ_two] <;> linarith
    · exact hmem ![50, 0] (isOpen_lt continuous_const hdiff_cont)
        (by change (40 : ℝ) < 50 - 0; norm_num) fun U (hU : 40 < U 0 - U 1) i a ↦ by
          fin_cases i <;> fin_cases a <;> simp [M, Fin.sum_univ_two] <;> linarith
    · exact hmem ![0, 50] (isOpen_lt hdiff_cont continuous_const)
        (by change (0 : ℝ) - 50 < -40; norm_num) fun U (hU : U 0 - U 1 < -40) i a ↦ by
          fin_cases i <;> fin_cases a <;> simp [M, Fin.sum_univ_two] <;> linarith
    · exfalso; rw [M.isGreedyPolicy_iff_forall] at hV
      have hc0 := hV 0 0; have hc1 := hV 1 0; rw [ha0] at hc0; rw [ha1] at hc1
      simp [M, Fin.sum_univ_two] at hc0 hc1; linarith
  have hδ20 : M.IsOptStabilityRadius 20 := by
    refine ⟨by norm_num, fun V hV π hπ ↦ ?_⟩
    have hc0 : |V 0 - (-20 / 19)| < 20 := by
      simpa [hopt, Real.norm_eq_abs] using (norm_le_pi_norm (V - M.optimalCost) 0).trans_lt hV
    have hc1 : |V 1 - (-20 / 19)| < 20 := by
      simpa [hopt, Real.norm_eq_abs] using (norm_le_pi_norm (V - M.optimalCost) 1).trans_lt hV
    rw [abs_lt] at hc0 hc1
    rw [M.isOptimalPolicy_iff, huniq00 (by linarith) (by linarith) hπ, hcost00, hopt]
  have hR_lt : M.R < (1 - M.γ) ^ ((3 : ℝ) / 2) * 20 / 2 := by
    have hpow : ((19 / 20 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (19 / 20 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [hpow]; norm_num : (1 / 10 : ℝ) ^ 2 < ((19 / 20 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2)
    change (1 : ℝ) < (1 - 1 / 20 : ℝ) ^ ((3 : ℝ) / 2) * 20 / 2; norm_num; linarith
  let α : ℝ := 89 / 100; let U₀ : Fin 2 → ℝ := ![37, -34]; let U₁ : Fin 2 → ℝ := ![-17, 38]
  let Neven := (1 / (721 * 702 - (-666) * (-305) : ℝ)) • mkNilMat (-305) 702
  let Nodd := (1 / ((-343) * (-628) - 740 * 683 : ℝ)) • mkNilMat 683 (-628)
  let nilMat : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun J ↦ if J 0 0 = 1 then Neven else if J 1 1 = 1 then Nodd else 0
  have hnil_sq (J : Matrix (Fin 2) (Fin 2) ℝ) : nilMat J * nilMat J = 0 := by
    dsimp [nilMat]; split_ifs <;> [exact smul_mkNilMat_mul_self _ _ _;
      exact smul_mkNilMat_mul_self _ _ _; simp]
  let solver : Matrix (Fin 2) (Fin 2) ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun J b θ ↦ θ + ((1 - nilMat J) * J⁻¹) *ᵥ (b - J *ᵥ θ)
  have hsolver_step (π : Fin 2 → Fin 2) (θ : Fin 2 → ℝ) :
      solver (M.policyJacobian π) (M.policyCostVec π) θ =
        M.policyCost π + nilMat (M.policyJacobian π) *ᵥ (θ - M.policyCost π) := by
    let J := M.policyJacobian π
    have hJ_left : J⁻¹ * J = 1 :=
      Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp (M.isUnit_policyJacobian π))
    have hinv_res : J⁻¹ *ᵥ (M.policyCostVec π - J *ᵥ θ) = M.policyCost π - θ := by
      rw [mulVec_sub, M.policyJacobian_inv_mulVec_policyCostVec, mulVec_mulVec, hJ_left,
        one_mulVec]
    dsimp only [solver]; rw [← mulVec_mulVec, hinv_res, sub_mulVec, one_mulVec,
      sub_eq_add_neg (M.policyCost π - θ) (nilMat J *ᵥ (M.policyCost π - θ)),
      ← mulVec_neg, neg_sub]; abel
  have hTerm : ∀ (π : Fin 2 → Fin 2) (θ₀ : Fin 2 → ℝ), ∃ i : ℕ,
      ‖M.policyEvalResidual π ((solver (M.policyJacobian π) (M.policyCostVec π))^[i] θ₀)‖ ≤
        α * ‖M.policyEvalResidual π θ₀‖ := fun π θ₀ ↦ ⟨2, by
    rw [Function.iterate_succ_apply', Function.iterate_one, hsolver_step, hsolver_step,
      add_sub_cancel_left, mulVec_mulVec, hnil_sq, zero_mulVec, add_zero,
      M.policyEvalResidual_policyCost, norm_zero]
    positivity [norm_nonneg (M.policyEvalResidual π θ₀)]⟩
  have hcost01 : M.policyCost ![0, 1] = ![-18 / 19, 20 / 19] := hcost _ _ fun i ↦ by
    fin_cases i <;> simp [policyBellmanOp_apply, M, Fin.sum_univ_two] <;> norm_num
  have hcost10 : M.policyCost ![1, 0] = ![20 / 19, -18 / 19] := hcost _ _ fun i ↦ by
    fin_cases i <;> simp [policyBellmanOp_apply, M, Fin.sum_univ_two] <;> norm_num
  have hgr0 : M.greedyPolicy U₀ = ![0, 1] := by
    have hg := (M.isGreedyPolicy_iff_forall).mp (M.isGreedyPolicy_greedyPolicy U₀)
    funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · have hi := hg 0 0; generalize ha : M.greedyPolicy U₀ 0 = a at hi ⊢
      fin_cases a <;> [rfl; (exfalso; simp [M, U₀, Fin.sum_univ_two] at hi; norm_num at hi)]
    · have hi := hg 1 1; generalize ha : M.greedyPolicy U₀ 1 = a at hi ⊢
      fin_cases a <;> [(exfalso; simp [M, U₀, Fin.sum_univ_two] at hi; norm_num at hi); rfl]
  have hgr1 : M.greedyPolicy U₁ = ![1, 0] := by
    have hg := (M.isGreedyPolicy_iff_forall).mp (M.isGreedyPolicy_greedyPolicy U₁)
    funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · have hi := hg 0 1; generalize ha : M.greedyPolicy U₁ 0 = a at hi ⊢
      fin_cases a <;> [(exfalso; simp [M, U₁, Fin.sum_univ_two] at hi; norm_num at hi); rfl]
    · have hi := hg 1 0; generalize ha : M.greedyPolicy U₁ 1 = a at hi ⊢
      fin_cases a <;> [rfl; (exfalso; simp [M, U₁, Fin.sum_univ_two] at hi; norm_num at hi)]
  have hmap0 : solver (M.policyJacobian ![0, 1]) (M.policyCostVec ![0, 1]) U₀ = U₁ := by
    have hj00 : M.policyJacobian ![0, 1] 0 0 = 1 := by simp [policyJacobian_def, M]
    rw [hsolver_step, hcost01, show nilMat (M.policyJacobian ![0, 1]) = Neven from
      ite_eq_left_iff.mpr fun hc ↦ (hc hj00).elim]
    ext i; fin_cases i <;> simp [Neven, mkNilMat, U₀, U₁] <;> norm_num
  have hmap1 : solver (M.policyJacobian ![1, 0]) (M.policyCostVec ![1, 0]) U₁ = U₀ := by
    have hj00 : M.policyJacobian ![1, 0] 0 0 ≠ 1 := by simp [policyJacobian_def, M]
    have hj11 : M.policyJacobian ![1, 0] 1 1 = 1 := by simp [policyJacobian_def, M]
    rw [hsolver_step, hcost10, show nilMat (M.policyJacobian ![1, 0]) = Nodd by
      dsimp [nilMat]; rw [ite_eq_right_iff.mpr fun h ↦ (hj00 h).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hj11).elim]]
    ext i; fin_cases i <;> simp [Nodd, mkNilMat, U₀, U₁] <;> norm_num
  have hres00_lo : 397 / 10 ≤ ‖M.policyEvalResidual ![0, 1] U₀‖ := by
    have hv : ‖M.policyEvalResidual ![0, 1] U₀ 0‖ = 397 / 10 := by
      simp [policyEvalResidual_def, policyJacobian_def, M, U₀, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Real.norm_eq_abs]; norm_num
    linarith [norm_le_pi_norm (M.policyEvalResidual ![0, 1] U₀) 0]
  have hres01 : ‖M.policyEvalResidual ![0, 1] U₁‖ ≤ 351 / 10 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> simp [policyEvalResidual_def, policyJacobian_def, M, U₁, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two] <;> norm_num
  have hres11_lo : 797 / 20 ≤ ‖M.policyEvalResidual ![1, 0] U₁‖ := by
    have hv : ‖M.policyEvalResidual ![1, 0] U₁ 1‖ = 797 / 20 := by
      simp [policyEvalResidual_def, policyJacobian_def, M, U₁, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Real.norm_eq_abs]; norm_num
    linarith [norm_le_pi_norm (M.policyEvalResidual ![1, 0] U₁) 1]
  have hres10 : ‖M.policyEvalResidual ![1, 0] U₀‖ ≤ 697 / 20 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> simp [policyEvalResidual_def, policyJacobian_def, M, U₀, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two] <;> norm_num
  have hsteps0 : M.iPIInnerSteps solver α hTerm ![0, 1] U₀ = 1 :=
    (M.iPIInnerSteps_eq_iff solver α hTerm ![0, 1] U₀ 1).mpr
      ⟨by rw [Function.iterate_one, hmap0]; dsimp [α]; linarith,
        fun m hm ↦ by interval_cases m; rw [Function.iterate_zero, id_eq]; dsimp [α]; linarith⟩
  have hsteps1 : M.iPIInnerSteps solver α hTerm ![1, 0] U₁ = 1 :=
    (M.iPIInnerSteps_eq_iff solver α hTerm ![1, 0] U₁ 1).mpr
      ⟨by rw [Function.iterate_one, hmap1]; dsimp [α]; linarith,
        fun m hm ↦ by interval_cases m; rw [Function.iterate_zero, id_eq]; dsimp [α]; linarith⟩
  have hper : ∀ k, M.iPIIterates solver α hTerm U₀ k = if Even k then U₀ else U₁ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iPIIterates_succ, iPIPolicies_succ, ih]; rcases Nat.even_or_odd k with hk | hk
      · have hnot : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [ite_eq_left_iff.mpr fun c ↦ (c hk).elim, ite_eq_right_iff.mpr fun c ↦ (hnot c).elim,
          hgr0, hsteps0, Function.iterate_one, hmap0]
      · have hk' : ¬ Even k := Nat.not_even_iff_odd.mpr hk
        have hev : Even (k + 1) := by rw [Nat.even_add_one]; exact hk'
        rw [ite_eq_right_iff.mpr fun c ↦ (hk' c).elim, ite_eq_left_iff.mpr fun c ↦ (c hev).elim,
          hgr1, hsteps1, Function.iterate_one, hmap1]
  have hnot_tend : ¬ Tendsto (fun k ↦ ‖M.iPIIterates solver α hTerm U₀ k - M.optimalCost‖)
      atTop (𝓝 0) := fun ht ↦ by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one; have h2K := hK (2 * K) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hper (2 * K),
      ite_eq_left_iff.mpr fun c ↦ (c (even_two_mul K)).elim] at h2K
    have hc0 := (norm_le_pi_norm (U₀ - M.optimalCost) 0).trans_lt h2K
    rw [hopt, Pi.sub_apply, Real.norm_eq_abs] at hc0; norm_num [U₀] at hc0
  exact ⟨M, 20, α, solver, hTerm, U₀, hns, hδ20, hR_lt, by norm_num [M, α],
    M.isInexactPISeq_iPIIterates solver α hTerm U₀, hper, hnot_tend⟩
/-- Sharp upper threshold `α₁ = ((1 - γ) - √(2 R C_min)) / (1 + γ)` ensuring `B ≤ ω`. -/
noncomputable def iPIGlobalAlphaMax (M : DiscountedMDP S A) (δ : ℝ) : ℝ :=
  ((1 - M.γ) - Real.sqrt (2 * M.R * M.semismoothConst δ)) / (1 + M.γ)
/-- Definitional unfolding of `iPIGlobalAlphaMax`. -/
theorem iPIGlobalAlphaMax_def (M : DiscountedMDP S A) (δ : ℝ) :
    M.iPIGlobalAlphaMax δ =
      ((1 - M.γ) - Real.sqrt (2 * M.R * M.semismoothConst δ)) / (1 + M.γ) := rfl
/-- Under `R < (1 - γ)^{3/2} δ / 2`, `0 < α₁ < (1 - γ) / (1 + γ)`, `B ≤ ω` on `(0, α₁]`, `B < ω`
on `(0, α₁)`, and every iPI sequence with `α ∈ (0, α₁)` converges globally to `V^*`. -/
theorem tendsto_optimalCost_of_cost_bound [DecidableEq S] [Nonempty A]
    (M : DiscountedMDP S A) {δ : ℝ} (hδ : M.IsOptStabilityRadius δ)
    (hR : M.R < (1 - M.γ) ^ ((3 : ℝ) / 2) * δ / 2) :
    let α₁ := M.iPIGlobalAlphaMax δ
    (0 < α₁ ∧ α₁ < (1 - M.γ) / (1 + M.γ)) ∧
      (∀ α ∈ Set.Ioc 0 α₁, M.iPIGlobalBallRadius α ≤ M.iPILocalRadius δ α) ∧
      (∀ α ∈ Set.Ioo 0 α₁, M.iPIGlobalBallRadius α < M.iPILocalRadius δ α ∧
        ∀ {π : ℕ → (S → A)} {V : ℕ → (S → ℝ)}, M.IsInexactPISeq (fun _ ↦ α) π V →
          Tendsto (fun k ↦ ‖V k - M.optimalCost‖) atTop (𝓝 0) ∧
            Tendsto V atTop (𝓝 M.optimalCost)) := by
  intro α₁; have hC_pos : 0 < M.semismoothConst δ := M.semismoothConst_pos hδ.1
  have h2RC_pos : 0 < 2 * M.R * M.semismoothConst δ :=
    mul_pos (mul_pos zero_lt_two M.R_pos) hC_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * M.R * M.semismoothConst δ) := Real.sqrt_pos.mpr h2RC_pos
  have hsqrt_lt : Real.sqrt (2 * M.R * M.semismoothConst δ) < 1 - M.γ := by
    have hpow : ((1 - M.γ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (1 - M.γ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul M.one_sub_γ_pos.le,
        show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hsq_lt : (2 * M.R) ^ 2 < ((1 - M.γ) ^ ((3 : ℝ) / 2) * δ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (mul_pos zero_lt_two M.R_pos).le (by decide : 2 ≠ 0)
    rw [mul_pow, mul_pow, hpow] at hsq_lt
    have hprod_lt : 2 * M.R * M.semismoothConst δ < (1 - M.γ) ^ 2 := by
      rw [semismoothConst_def, show 2 * M.R * (2 * M.R / ((1 - M.γ) * δ ^ 2)) =
        (2 * M.R) ^ 2 / ((1 - M.γ) * δ ^ 2) by ring,
        div_lt_iff₀ (mul_pos M.one_sub_γ_pos (pow_pos hδ.1 2))]; linarith
    rw [← Real.sqrt_sq M.one_sub_γ_pos.le]; exact Real.sqrt_lt_sqrt h2RC_pos.le hprod_lt
  have hα₁_lt : α₁ < (1 - M.γ) / (1 + M.γ) :=
    div_lt_div_of_pos_right (by linarith) M.one_add_γ_pos
  refine ⟨⟨div_pos (sub_pos.mpr hsqrt_lt) M.one_add_γ_pos, hα₁_lt⟩,
    fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · have hmul : (1 + M.γ) * α ≤ (1 - M.γ) - Real.sqrt (2 * M.R * M.semismoothConst δ) := by
      have h := mul_le_mul_of_nonneg_left hα.2 M.one_add_γ_pos.le
      dsimp [α₁] at h; rwa [iPIGlobalAlphaMax_def, mul_div_cancel₀ _ M.one_add_γ_pos.ne'] at h
    have h2 := pow_le_pow_left₀ hsqrt_pos.le
      (by linarith : Real.sqrt (2 * M.R * M.semismoothConst δ) ≤ (1 - M.γ) - (1 + M.γ) * α) 2
    rw [Real.sq_sqrt h2RC_pos.le] at h2
    rw [iPIGlobalBallRadius_eq, iPILocalRadius_def, div_le_div_iff₀ (by linarith) hC_pos]
    linarith
  · have hmul : (1 + M.γ) * α < (1 - M.γ) - Real.sqrt (2 * M.R * M.semismoothConst δ) := by
      have h := mul_lt_mul_of_pos_left hα.2 M.one_add_γ_pos
      dsimp [α₁] at h; rwa [iPIGlobalAlphaMax_def, mul_div_cancel₀ _ M.one_add_γ_pos.ne'] at h
    have h2 := pow_lt_pow_left₀
      (by linarith : Real.sqrt (2 * M.R * M.semismoothConst δ) < (1 - M.γ) - (1 + M.γ) * α)
      hsqrt_pos.le (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt h2RC_pos.le] at h2
    have hB_lt_ω : M.iPIGlobalBallRadius α < M.iPILocalRadius δ α := by
      rw [iPIGlobalBallRadius_eq, iPILocalRadius_def, div_lt_div_iff₀ (by linarith) hC_pos]
      linarith
    refine ⟨hB_lt_ω, fun {π V} hSeq ↦ ?_⟩
    have hα_full : α ∈ Set.Ioo (0 : ℝ) ((1 - M.γ) / (1 + M.γ)) := ⟨hα.1, hα.2.trans hα₁_lt⟩
    obtain ⟨_, hball, _⟩ := M.inexactPI_global_convergence_to_ball hα_full hSeq
    let ε := (M.iPILocalRadius δ α - M.iPIGlobalBallRadius α) / 2
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hball ε (half_pos (sub_pos.mpr hB_lt_ω)))
    have hVK : V K ∈ Metric.ball M.optimalCost (M.iPILocalRadius δ α) :=
      Metric.ball_subset_ball (by dsimp [ε]; linarith) (hK K le_rfl)
    have hSeq_shift : M.IsInexactPISeq (fun _ ↦ α) (fun m ↦ π (K + m)) (fun m ↦ V (K + m)) :=
      fun m ↦ by simpa [Nat.add_assoc] using hSeq (K + m)
    obtain ⟨_, _, _, _, htend_V⟩ := M.inexactPI_local_convergence hδ hα_full hSeq_shift
      (fun _ ↦ ⟨hα.1.le, le_rfl⟩) hVK
    have hV_conv : Tendsto V atTop (𝓝 M.optimalCost) :=
      (tendsto_add_atTop_iff_nat K).mp (by simpa [add_comm] using htend_V)
    exact ⟨tendsto_iff_norm_sub_tendsto_zero.mp hV_conv, hV_conv⟩
end GlobalBallAndCostBound

/-! ### Finite Termination of the Inner Policy-Evaluation Stopping Rule -/

section InnerStoppingTermination
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
  (M : DiscountedMDP S A) (π : S → A) {normStar : (S → ℝ) → ℝ} {z α C_star : ℝ}
  (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hC : 1 ≤ C_star)
  (hEquiv : ∃ c₁ > 0, ∃ c₂ > 0, c₁ * c₂ ≤ C_star ∧
    ∀ x : S → ℝ, ‖x‖ ≤ c₁ * normStar x ∧ normStar x ≤ c₂ * ‖x‖) {θ : ℕ → (S → ℝ)}
  (hContr : (∀ j : ℕ, normStar (M.policyEvalResidual π (θ j)) ≤
      z ^ j * normStar (M.policyEvalResidual π (θ 0))) ∨
    (∀ j : ℕ, normStar (θ j - M.policyCost π) ≤ z ^ j * normStar (θ 0 - M.policyCost π)))
include hz hα hC hEquiv hContr
/-- If an inner solver contracts residuals `Φ^π(θ_j)` or errors `θ_j - V^π` at rate `z ∈ (0, 1)`
in a norm `normStar` equivalent to `ℓ_∞` with product constant `C_* ≥ 1`, then
`‖Φ^π(θ_i)‖_∞ ≤ α ‖Φ^π(θ_0)‖_∞` holds for all `i ≥ ⌈log_z ((α / C_*) * ((1 - γ) / (1 + γ)))⌉`. -/
theorem norm_policyEvalResidual_le_of_normStar_contraction {i : ℕ}
    (hi : Int.ceil (Real.logb z ((α / C_star) * ((1 - M.γ) / (1 + M.γ)))) ≤ (i : ℤ)) :
    ‖M.policyEvalResidual π (θ i)‖ ≤ α * ‖M.policyEvalResidual π (θ 0)‖ := by
  rcases hEquiv with ⟨c₁, hc₁, c₂, -, hc, hEquiv⟩
  have hC_pos : 0 < C_star := zero_lt_one.trans_le hC
  let target := (α / C_star) * ((1 - M.γ) / (1 + M.γ))
  have ht_pos : 0 < target :=
    mul_pos (div_pos hα.1 hC_pos) (div_pos M.one_sub_γ_pos M.one_add_γ_pos)
  have hzi : z ^ i ≤ target := by
    have hlogb : Real.logb z target ≤ (i : ℝ) := by simpa using Int.ceil_le.mp hi
    have hrpow := (Real.logb_le_iff_le_rpow_of_base_lt_one hz.1 hz.2 ht_pos).mp hlogb
    rwa [Real.rpow_natCast] at hrpow
  have hconv (u v : S → ℝ) (huv : normStar u ≤ z ^ i * normStar v) :
      ‖u‖ ≤ z ^ i * C_star * ‖v‖ :=
    ((hEquiv u).1).trans ((mul_le_mul_of_nonneg_left huv hc₁.le).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hEquiv v).2 (pow_nonneg hz.1.le i))
        hc₁.le).trans ((by ring : c₁ * (z ^ i * (c₂ * ‖v‖)) = z ^ i * (c₁ * c₂) * ‖v‖) ▸
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (pow_nonneg hz.1.le i))
            (norm_nonneg v))))
  rcases hContr with hRes | hIter
  · have hfrac_le : (1 - M.γ) / (1 + M.γ) ≤ 1 :=
      (div_le_one M.one_add_γ_pos).mpr (by linarith [M.γ_pos])
    have hzC : z ^ i * C_star ≤ α := (le_div_iff₀ hC_pos).mp
      (hzi.trans (mul_le_of_le_one_right (div_nonneg hα.1.le hC_pos.le) hfrac_le))
    exact (hconv _ _ (hRes i)).trans (mul_le_mul_of_nonneg_right hzC (norm_nonneg _))
  · have hθ := hconv _ _ (hIter i); let J := M.policyJacobian π
    have hJ_left : J⁻¹ * J = 1 :=
      Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp (M.isUnit_policyJacobian π))
    have hres_i : M.policyEvalResidual π (θ i) = J *ᵥ (M.policyCost π - θ i) := by
      rw [policyEvalResidual_def, ← M.policyJacobian_mulVec_policyCost π, mulVec_sub]
    have herr_0 : M.policyCost π - θ 0 = J⁻¹ *ᵥ M.policyEvalResidual π (θ 0) := by
      rw [policyEvalResidual_def, mulVec_sub, M.policyJacobian_inv_mulVec_policyCostVec,
        mulVec_mulVec, hJ_left, one_mulVec]
    have h1 : ‖M.policyEvalResidual π (θ i)‖ ≤ (1 + M.γ) * ‖θ i - M.policyCost π‖ := by
      rw [hres_i, norm_sub_rev (θ i) (M.policyCost π)]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (M.linfty_opNorm_policyJacobian_le π) (norm_nonneg _))
    have h2 : ‖θ 0 - M.policyCost π‖ ≤ (1 / (1 - M.γ)) * ‖M.policyEvalResidual π (θ 0)‖ := by
      rw [norm_sub_rev, herr_0]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (M.linfty_opNorm_policyJacobian_inv_le π) (norm_nonneg _))
    have hcomb : ‖M.policyEvalResidual π (θ i)‖ ≤
        (z ^ i * C_star * ((1 + M.γ) / (1 - M.γ))) * ‖M.policyEvalResidual π (θ 0)‖ :=
      (h1.trans (mul_le_mul_of_nonneg_left hθ M.one_add_γ_pos.le)).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hz.1.le i) hC_pos.le))
          M.one_add_γ_pos.le).trans_eq (by ring))
    have hcoef : z ^ i * C_star * ((1 + M.γ) / (1 - M.γ)) ≤ α := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzi hC_pos.le)
        (div_nonneg M.one_add_γ_pos.le M.one_sub_γ_pos.le)).trans_eq ?_
      dsimp [target]; field_simp [hC_pos.ne', M.one_sub_γ_ne_zero, M.one_add_γ_pos.ne']
    exact hcomb.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
/-- Natural-number ceiling form of finite inner-loop stopping termination. -/
theorem norm_policyEvalResidual_le_of_normStar_contraction_nat {i : ℕ}
    (hi : Nat.ceil (Real.logb z ((α / C_star) * ((1 - M.γ) / (1 + M.γ)))) ≤ i) :
    ‖M.policyEvalResidual π (θ i)‖ ≤ α * ‖M.policyEvalResidual π (θ 0)‖ :=
  M.norm_policyEvalResidual_le_of_normStar_contraction π hz hα hC hEquiv hContr
    ((Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil _)).trans (Int.ofNat_le.mpr hi))
/-- Existence of a finite inner-iteration index satisfying the `ℓ_∞` stopping condition. -/
theorem exists_policyEvalResidual_le_of_normStar_contraction :
    ∃ i : ℕ, ‖M.policyEvalResidual π (θ i)‖ ≤ α * ‖M.policyEvalResidual π (θ 0)‖ :=
  ⟨Nat.ceil (Real.logb z ((α / C_star) * ((1 - M.γ) / (1 + M.γ)))),
    M.norm_policyEvalResidual_le_of_normStar_contraction_nat π hz hα hC hEquiv hContr le_rfl⟩
end InnerStoppingTermination
end DiscountedMDP
end Papers.arxiv_2404_06136
