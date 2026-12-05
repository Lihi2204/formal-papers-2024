module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stef Baas, Aleida Braaksma, Richard J.
   Boucherie, "Constrained Markov decision processes for response-adaptive procedures in
   clinical trials with binary outcomes", arXiv:2401.15694 (v1),
   https://arxiv.org/abs/2401.15694. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15694.OccupancyLP
public import Papers.arxiv_2401_15694.BayesianLikelihood
public import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Programming Strong Duality, Theorem 7, and LP Counterexamples

This module completes the linear programming (LP) solution theory for multi-prior Constrained
Markov Decision Processes (CMDPs) in Section 3.2 of `arXiv:2401.15694v1` via strong duality
for standard-form linear programs. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.cmdpStdMatrix`, `Papers.arxiv_2401_15694.cmdpStdRHS`,
  `Papers.arxiv_2401_15694.cmdpStdCost`: Slack-augmented standard-form LP representation of
  the CMDP occupancy program.
* `Papers.arxiv_2401_15694.exists_isOptimalCMDP_LP_and_dual`,
  `Papers.arxiv_2401_15694.exists_isOptimalCMDP_LP_of_feasible`: Existence of optimal primal
  and dual LP solutions whenever the CMDP is feasible.
* `Papers.arxiv_2401_15694.IsOptimalCMDP.expectedTotalReward_eq_cmdpOptimalValue`,
  `Papers.arxiv_2401_15694.exists_isOptimalCMDP_of_feasible`,
  `Papers.arxiv_2401_15694.exists_isOptimalMeasureCMDP_of_feasible`: Theorem 7 existence of an
  optimal Markov policy extracted from an LP solution (marginal-likelihood and measure-level).
* `Papers.arxiv_2401_15694.exists_nonneg_multipliers_saddle_eq_optimalValue`: Lagrangian strong
  duality and complementary slackness from the dual optimal multipliers.
* `Papers.arxiv_2401_15694.IsFeasibleCMDP_LPLiteral`,
  `Papers.arxiv_2401_15694.lpRewardVecLiteral_not_optimal_counterexample`,
  `Papers.arxiv_2401_15694.lp_infeasible_of_nonAffine_constraintReward`,
  `Papers.arxiv_2401_15694.not_exists_optimal_of_infeasible`: Errata counterexample at
  $n = 1, p = 1$ for the literal `lpRewardVec` display and sharpness examples for action-affinity
  and feasibility hypotheses.

## Source correspondence

* Section 3.2 (`CMDP_for_RA_binary_arxiv.tex`, lines 527–552):
  `cmdpStdMatrix`, `cmdpStdRHS`, `cmdpStdCost`, `exists_isOptimalCMDP_LP_and_dual`,
  `exists_isOptimalCMDP_LP_of_feasible`, `exists_isOptimalCMDP_of_feasible`,
  `exists_isOptimalMeasureCMDP_of_feasible`,
  `exists_nonneg_multipliers_saddle_eq_optimalValue`,
  `lp_infeasible_of_nonAffine_constraintReward`, `not_exists_optimal_of_infeasible`.

## Formalization Notes

* Section 3.2 (`CMDP_for_RA_binary_arxiv.tex`, line 521): `lpRewardVecLiteral` sums
  $\mathbb{I}(j = i(\boldsymbol{x}))$ over all $\boldsymbol{x} \in \mathcal{X}$ rather than
  $\mathcal{X}_{<n}$, creating index collisions with block-2/block-3 columns. Theorem
  `lpRewardVecLiteral_not_optimal_counterexample` exhibits a genuine-carrier counterexample at
  $n = 1, p = 1$ where no literal-LP feasible vector extracts an optimal CMDP policy.
-/

public section

namespace Papers.arxiv_2401_15694

open scoped Matrix

/-! ### 1. Slack-Augmented Standard-Form LP and Strong Duality -/

/-- Slack-augmented standard-form LP constraint matrix combining conservation equations
$\boldsymbol{A}\boldsymbol{\mu} = \boldsymbol{b}$ and inequality constraints
$\boldsymbol{\mu}^\top \tilde{\boldsymbol{r}}_c + s_c = V_c$. -/
noncomputable def cmdpStdMatrix {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ) :
    Matrix (Fin (numStates n) ⊕ {c // c ∈ Cset}) (Fin (numLPCols n) ⊕ {c // c ∈ Cset}) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl r, .inl j => lpConservationMatrix n idx q p r j
    | .inl _, .inr _ => 0
    | .inr c, .inl j => lpRewardVec n idx p (r_tilde c.1) j
    | .inr c, .inr c' => @ite ℝ (c = c') (Classical.propDecidable _) 1 0

theorem cmdpStdMatrix_def {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ) :
    cmdpStdMatrix Cset n idx q p r_tilde = Matrix.of fun row col ↦ match row, col with
      | .inl r, .inl j => lpConservationMatrix n idx q p r j
      | .inl _, .inr _ => 0
      | .inr c, .inl j => lpRewardVec n idx p (r_tilde c.1) j
      | .inr c, .inr c' => @ite ℝ (c = c') (Classical.propDecidable _) 1 0 := by rfl

@[simp]
private lemma cmdpStdMatrix_inl_inl {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ)
    (r : Fin (numStates n)) (j : Fin (numLPCols n)) :
    cmdpStdMatrix Cset n idx q p r_tilde (.inl r) (.inl j) =
      lpConservationMatrix n idx q p r j := by rfl

@[simp]
private lemma cmdpStdMatrix_inl_inr {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ)
    (r : Fin (numStates n)) (c : {c // c ∈ Cset}) :
    cmdpStdMatrix Cset n idx q p r_tilde (.inl r) (.inr c) = 0 := by rfl

@[simp]
private lemma cmdpStdMatrix_inr_inl {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ)
    (c : {c // c ∈ Cset}) (j : Fin (numLPCols n)) :
    cmdpStdMatrix Cset n idx q p r_tilde (.inr c) (.inl j) =
      lpRewardVec n idx p (r_tilde c.1) j := by rfl

@[simp]
private lemma cmdpStdMatrix_inr_inr {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ)
    (c c' : {c // c ∈ Cset}) :
    cmdpStdMatrix Cset n idx q p r_tilde (.inr c) (.inr c') =
      @ite ℝ (c = c') (Classical.propDecidable _) 1 0 := by rfl

/-- Right-hand side vector $(\boldsymbol{b}, (V_c)_{c \in \mathcal{C}})$ of the slack-augmented
LP. -/
def cmdpStdRHS {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n) (Vc : C → ℝ) :
    Fin (numStates n) ⊕ {c // c ∈ Cset} → ℝ :=
  Sum.elim (lpInitialVec n idx) (fun c ↦ Vc c.1)

theorem cmdpStdRHS_def {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n) (Vc : C → ℝ) :
    cmdpStdRHS Cset n idx Vc = Sum.elim (lpInitialVec n idx) (fun c ↦ Vc c.1) := by rfl

/-- Minimization cost vector $(-\boldsymbol{r}, \boldsymbol{0})$ of the slack-augmented LP. -/
noncomputable def cmdpStdCost {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n) (p : ℝ)
    (r : ArmCounts → ℝ → ℝ) : Fin (numLPCols n) ⊕ {c // c ∈ Cset} → ℝ :=
  Sum.elim (-lpRewardVec n idx p r) 0

theorem cmdpStdCost_def {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n) (p : ℝ)
    (r : ArmCounts → ℝ → ℝ) :
    cmdpStdCost Cset n idx p r = Sum.elim (-lpRewardVec n idx p r) 0 := by rfl

private lemma isPrimalFeasible_cmdpStd_iff {C : Type*} (Cset : Finset C) (n : ℕ)
    (idx : StorageMap n) (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ)
    (Vc : C → ℝ) (x : Fin (numLPCols n) ⊕ {c // c ∈ Cset} → ℝ) :
    LinearProgramming.IsPrimalFeasible (cmdpStdMatrix Cset n idx q p r_tilde)
      (cmdpStdRHS Cset n idx Vc) x ↔
      IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc (x ∘ Sum.inl) ∧
        ∀ c : {c // c ∈ Cset},
          x (.inr c) = Vc c.1 - (x ∘ Sum.inl) ⬝ᵥ lpRewardVec n idx p (r_tilde c.1) := by
  classical
  rw [LinearProgramming.isPrimalFeasible_iff, isFeasibleCMDP_LP_def]
  constructor
  · rintro ⟨hAx, hnonneg⟩
    have hcons : lpConservationMatrix n idx q p *ᵥ (x ∘ Sum.inl) = lpInitialVec n idx := by
      ext r
      simpa [cmdpStdRHS_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        congrFun hAx (.inl r)
    have hslack : ∀ c : {c // c ∈ Cset},
        (x ∘ Sum.inl) ⬝ᵥ lpRewardVec n idx p (r_tilde c.1) + x (.inr c) = Vc c.1 := fun c ↦ by
      have hc := congrFun hAx (.inr c)
      simp only [cmdpStdRHS_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        cmdpStdMatrix_inr_inl, cmdpStdMatrix_inr_inr, Sum.elim_inr] at hc
      rw [Fintype.sum_eq_single c (fun c' hc' ↦ by simp [hc'.symm])] at hc
      simp only [↓reduceIte, one_mul] at hc
      have hcomm : ∑ j : Fin (numLPCols n), lpRewardVec n idx p (r_tilde c.1) j * x (.inl j) =
          (x ∘ Sum.inl) ⬝ᵥ lpRewardVec n idx p (r_tilde c.1) :=
        Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
      linarith
    refine ⟨⟨hcons, fun c hc ↦ ?_, fun j ↦ hnonneg (.inl j)⟩,
      fun c ↦ by linarith [hslack c]⟩
    linarith [hslack ⟨c, hc⟩, hnonneg (.inr ⟨c, hc⟩)]
  · rintro ⟨⟨hcons, hle, hμ⟩, hslack⟩
    refine ⟨?_, ?_⟩
    · ext (r | c)
      · simpa [cmdpStdRHS_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congrFun hcons r
      · simp only [cmdpStdRHS_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          cmdpStdMatrix_inr_inl, cmdpStdMatrix_inr_inr, Sum.elim_inr]
        rw [Fintype.sum_eq_single c (fun c' hc' ↦ by simp [hc'.symm])]
        simp only [↓reduceIte, one_mul, hslack c]
        have hcomm : ∑ j : Fin (numLPCols n), lpRewardVec n idx p (r_tilde c.1) j * x (.inl j) =
            (x ∘ Sum.inl) ⬝ᵥ lpRewardVec n idx p (r_tilde c.1) :=
          Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
        linarith
    · rintro (j | c)
      · exact hμ j
      · rw [hslack c]; linarith [hle c.1 c.2]

private lemma cmdpStdCost_dotProduct {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (p : ℝ) (r : ArmCounts → ℝ → ℝ) (x : Fin (numLPCols n) ⊕ {c // c ∈ Cset} → ℝ) :
    cmdpStdCost Cset n idx p r ⬝ᵥ x = -((x ∘ Sum.inl) ⬝ᵥ lpRewardVec n idx p r) := by
  classical
  simp only [cmdpStdCost_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, Pi.zero_apply, neg_mul, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.sum_neg_distrib, Function.comp_apply]
  congr 1; exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

/-- Existence of primal-optimal and dual-optimal solutions for the slack-augmented CMDP LP. -/
theorem exists_isOptimalCMDP_LP_and_dual {C : Type*} (Cset : Finset C) (n : ℕ)
    (idx : StorageMap n) {q : ArmCounts → ℝ} {p : ℝ} (hp1 : p ≤ 1)
    (hq : IsMarginalLikelihood n q) (r : ArmCounts → ℝ → ℝ)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    ∃ (μ : Fin (numLPCols n) → ℝ) (y : Fin (numStates n) ⊕ {c // c ∈ Cset} → ℝ),
      IsOptimalCMDP_LP Cset n idx q p r
        (fun c ↦ transformedReward q (qc c) (rc c)) Vc μ ∧
      LinearProgramming.IsDualOptimal
        (cmdpStdMatrix Cset n idx q p (fun c ↦ transformedReward q (qc c) (rc c)))
        (cmdpStdRHS Cset n idx Vc) (cmdpStdCost Cset n idx p r) y ∧
      -(μ ⬝ᵥ lpRewardVec n idx p r) = cmdpStdRHS Cset n idx Vc ⬝ᵥ y := by
  classical
  let r_tilde : C → ArmCounts → ℝ → ℝ := fun c ↦ transformedReward q (qc c) (rc c)
  rcases hfeas with ⟨π₀, hπ₀⟩
  have hLP₀ := isFeasibleCMDP_LP_policyOccupancy Cset n idx hp1 hq habs hrc hπ₀
  let x₀ : Fin (numLPCols n) ⊕ {c // c ∈ Cset} → ℝ :=
    Sum.elim (policyOccupancy n idx q p π₀)
      (fun c ↦ Vc c.1 - policyOccupancy n idx q p π₀ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1))
  have hx₀ : LinearProgramming.IsPrimalFeasible (cmdpStdMatrix Cset n idx q p r_tilde)
      (cmdpStdRHS Cset n idx Vc) x₀ := (isPrimalFeasible_cmdpStd_iff ..).mpr ⟨hLP₀, fun _ ↦ rfl⟩
  have hbdd : BddBelow ((cmdpStdCost Cset n idx p r ⬝ᵥ ·) ''
      {x | LinearProgramming.IsPrimalFeasible (cmdpStdMatrix Cset n idx q p r_tilde)
        (cmdpStdRHS Cset n idx Vc) x}) := by
    refine ⟨-(∑ j : Fin (numLPCols n), |lpRewardVec n idx p r j| * (n + 1 : ℝ)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [Set.mem_ofPred_eq, isPrimalFeasible_cmdpStd_iff] at hx
    have hcons := hx.1.mulVec_eq
    have hμ := hx.1.nonneg
    have hsum := sum_lpCols_eq_succ n idx hq hcons
    rw [cmdpStdCost_dotProduct, neg_le_neg_iff, dotProduct]
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    have hjle : x (.inl j) ≤ (n + 1 : ℝ) := by
      rw [← hsum]; exact Finset.single_le_sum (fun k _ ↦ hμ k) (Finset.mem_univ j)
    calc x (.inl j) * lpRewardVec n idx p r j
        ≤ x (.inl j) * |lpRewardVec n idx p r j| := mul_le_mul_of_nonneg_left (le_abs_self _) (hμ j)
      _ ≤ (n + 1 : ℝ) * |lpRewardVec n idx p r j| := mul_le_mul_of_nonneg_right hjle (abs_nonneg _)
      _ = |lpRewardVec n idx p r j| * (n + 1 : ℝ) := mul_comm _ _
  obtain ⟨xStar, yStar, hxOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow ⟨x₀, hx₀⟩ hbdd
  refine ⟨xStar ∘ Sum.inl, yStar, ?_, hyOpt, ?_⟩
  · have hxFeas := (isPrimalFeasible_cmdpStd_iff ..).mp hxOpt.isPrimalFeasible
    refine (isOptimalCMDP_LP_def ..).mpr ⟨hxFeas.1, fun μ' hμ' ↦ ?_⟩
    have hle := hxOpt.le_dotProduct ((isPrimalFeasible_cmdpStd_iff Cset n idx q p r_tilde Vc
      (Sum.elim μ' (fun c ↦ Vc c.1 - μ' ⬝ᵥ lpRewardVec n idx p (r_tilde c.1)))).mpr
      ⟨hμ', fun _ ↦ rfl⟩)
    rw [cmdpStdCost_dotProduct, cmdpStdCost_dotProduct] at hle; exact neg_le_neg_iff.mp hle
  · rwa [cmdpStdCost_dotProduct] at hEq

/-- If the CMDP is feasible, its occupancy LP admits an optimal solution. -/
theorem exists_isOptimalCMDP_LP_of_feasible {C : Type*} (Cset : Finset C) (n : ℕ)
    (idx : StorageMap n) {q : ArmCounts → ℝ} {p : ℝ} (hp1 : p ≤ 1)
    (hq : IsMarginalLikelihood n q) (r : ArmCounts → ℝ → ℝ)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    ∃ μ : Fin (numLPCols n) → ℝ,
      IsOptimalCMDP_LP Cset n idx q p r
        (fun c ↦ transformedReward q (qc c) (rc c)) Vc μ := by
  obtain ⟨μ, _, hμ, _, _⟩ :=
    exists_isOptimalCMDP_LP_and_dual Cset n idx hp1 hq r habs hrc hfeas
  exact ⟨μ, hμ⟩

/-! ### 2. Theorem 7 (LP Policy Extraction) and Lagrangian Strong Duality -/

/-- Any optimal Markov policy attains `cmdpOptimalValue`. -/
theorem IsOptimalCMDP.expectedTotalReward_eq_cmdpOptimalValue {C : Type*} {Cset : Finset C}
    {n : ℕ} {p : ℝ} {q : ArmCounts → ℝ} {r : ArmCounts → ℝ → ℝ}
    {qc : C → ArmCounts → ℝ} {rc : C → ArmCounts → ℝ → ℝ} {Vc : C → ℝ} {π : MarkovPolicy}
    (hopt : IsOptimalCMDP Cset n p q r qc rc Vc π) :
    expectedTotalReward n q r π = cmdpOptimalValue Cset n p q r qc rc Vc := by
  rw [cmdpOptimalValue_def]
  have hopt' := (isOptimalCMDP_def Cset n p q r qc rc Vc π).mp hopt
  exact (show IsGreatest (expectedTotalReward n q r ''
      {π' : MarkovPolicy | IsFeasibleCMDP Cset n p qc rc Vc π'}) (expectedTotalReward n q r π) from
    ⟨⟨π, hopt'.1, rfl⟩, by rintro _ ⟨π', hπ', rfl⟩; exact hopt'.2 π' hπ'⟩).csSup_eq.symm

/-- Theorem 7 (LP formulation and policy extraction): whenever the CMDP is feasible and
$q(\boldsymbol{x}) = 0 \implies q_c(\boldsymbol{x}) = 0$, the occupancy LP admits an optimal
vector $\boldsymbol{\mu}$ from which `occupancyToPolicy n idx p μ` extracts an optimal Markov
policy attaining `cmdpOptimalValue`. -/
theorem exists_isOptimalCMDP_of_feasible {C : Type*} (Cset : Finset C) (n : ℕ)
    (idx : StorageMap n) {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    ∃ μ : Fin (numLPCols n) → ℝ,
      IsOptimalCMDP_LP Cset n idx q p r (fun c ↦ transformedReward q (qc c) (rc c)) Vc μ ∧
      IsOptimalCMDP Cset n p q r qc rc Vc (occupancyToPolicy n idx p μ) ∧
      expectedTotalReward n q r (occupancyToPolicy n idx p μ) =
        cmdpOptimalValue Cset n p q r qc rc Vc := by
  obtain ⟨μ, hμ⟩ := exists_isOptimalCMDP_LP_of_feasible Cset n idx hp1 hq r habs hrc hfeas
  have hopt := isOptimalCMDP_occupancyToPolicy Cset n idx hp12 hp1 hq hr habs hrc hμ
  exact ⟨μ, hμ, hopt, hopt.expectedTotalReward_eq_cmdpOptimalValue⟩

/-- Measure-level Theorem 7: every feasible measure-level CMDP satisfying
$q(\boldsymbol{x}) = 0 \implies q_c(\boldsymbol{x}) = 0$ admits an optimal Markov policy
extracted from an optimal solution $\boldsymbol{\mu}$ of the occupancy LP, attaining
`measureCmdpOptimalValue`. -/
theorem exists_isOptimalMeasureCMDP_of_feasible {C : Type*} (Cset : Finset C) (n : ℕ)
    (idx : StorageMap n) {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    {μ : MeasureTheory.Measure Param} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, IsArmProb θ) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {μc : C → MeasureTheory.Measure Param}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n,
      priorMarginalLikelihood μ x = 0 → priorMarginalLikelihood (μc c) x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} (hfeas : ∃ π : MarkovPolicy, IsFeasibleMeasureCMDP Cset n p μc rc Vc π) :
    ∃ v : Fin (numLPCols n) → ℝ,
      IsOptimalCMDP_LP Cset n idx (priorMarginalLikelihood μ) p r
        (fun c ↦ transformedReward (priorMarginalLikelihood μ)
          (priorMarginalLikelihood (μc c)) (rc c)) Vc v ∧
      IsOptimalMeasureCMDP Cset n p μ r μc rc Vc (occupancyToPolicy n idx p v) ∧
      priorExpectedTotalReward n μ r (occupancyToPolicy n idx p v) =
        measureCmdpOptimalValue Cset n p μ r μc rc Vc := by
  have hq := isMarginalLikelihood_priorMarginalLikelihood n μ hμ
  have hfeas' : ∃ π : MarkovPolicy,
      IsFeasibleCMDP Cset n p (fun c ↦ priorMarginalLikelihood (μc c)) rc Vc π := by
    rcases hfeas with ⟨π, hπ⟩
    exact ⟨π, (isFeasibleMeasureCMDP_iff_isFeasibleCMDP Cset n p μc rc Vc π).mp hπ⟩
  obtain ⟨v, hvLP, hvOpt, hvEq⟩ :=
    exists_isOptimalCMDP_of_feasible Cset n idx hp12 hp1 hq hr habs hrc hfeas'
  refine ⟨v, hvLP, (isOptimalMeasureCMDP_iff_isOptimalCMDP Cset n p μ r μc rc Vc _).mpr hvOpt, ?_⟩
  rw [priorExpectedTotalReward_eq_expectedTotalReward,
    measureCmdpOptimalValue_eq_cmdpOptimalValue]
  exact hvEq

/-- Strong Lagrangian duality and complementary slackness from the slack-augmented LP dual. -/
theorem exists_nonneg_multipliers_saddle_eq_optimalValue {C : Type*} (Cset : Finset C) (n : ℕ)
    {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    ∃ (πStar : MarkovPolicy) (lam : C → ℝ),
      IsOptimalCMDP Cset n p q r qc rc Vc πStar ∧
      (∀ c : C, 0 ≤ lam c) ∧
      (∑ c ∈ Cset, lam c *
        (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) πStar) = 0) ∧
      ∀ π : MarkovPolicy, IsAdmissiblePolicy p π →
        expectedTotalReward n q r π +
          ∑ c ∈ Cset, lam c *
            (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) ≤
          cmdpOptimalValue Cset n p q r qc rc Vc := by
  classical
  let idx := canonicalStorageMap n
  let r_tilde : C → ArmCounts → ℝ → ℝ := fun c ↦ transformedReward q (qc c) (rc c)
  obtain ⟨μStar, yStar, hμOpt, hyOpt, hStrong⟩ :=
    exists_isOptimalCMDP_LP_and_dual Cset n idx hp1 hq r habs hrc hfeas
  let πStar := occupancyToPolicy n idx p μStar
  have hπOpt := isOptimalCMDP_occupancyToPolicy Cset n idx hp12 hp1 hq hr habs hrc hμOpt
  have hV : μStar ⬝ᵥ lpRewardVec n idx p r = cmdpOptimalValue Cset n p q r qc rc Vc := by
    rw [← expectedTotalReward_occupancyToPolicy n idx hq hμOpt.isFeasible.mulVec_eq
      hμOpt.isFeasible.nonneg hr]
    exact hπOpt.expectedTotalReward_eq_cmdpOptimalValue
  let lam : C → ℝ := fun c ↦ if hc : c ∈ Cset then -yStar (.inr ⟨c, hc⟩) else 0
  have hDual := hyOpt.isDualFeasible
  have hlam_nonneg : ∀ c : C, 0 ≤ lam c := fun c ↦ by
    dsimp only [lam]; split_ifs with hc
    · have h := hDual.le (.inr ⟨c, hc⟩)
      simp only [cmdpStdCost_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.transpose_apply, cmdpStdMatrix_inl_inr, zero_mul, Finset.sum_const_zero,
        zero_add, cmdpStdMatrix_inr_inr, Sum.elim_inr, Pi.zero_apply] at h
      rw [Fintype.sum_eq_single ⟨c, hc⟩ (fun c' hc' ↦ by simp [hc'])] at h
      simp only [↓reduceIte, one_mul] at h
      linarith
    · exact le_rfl
  have hsaddle : ∀ π : MarkovPolicy, IsAdmissiblePolicy p π →
      expectedTotalReward n q r π +
        ∑ c ∈ Cset, lam c * (Vc c - expectedTotalReward n q (r_tilde c) π) ≤
        cmdpOptimalValue Cset n p q r qc rc Vc := by
    intro π hπ; let μ := policyOccupancy n idx q p π
    have hμ_nonneg := policyOccupancy_nonneg n idx hp1 hq hπ
    have hμ_cons := lpConservationMatrix_mulVec_policyOccupancy n idx hq hπ
    have hcol : ∀ j : Fin (numLPCols n),
        lpRewardVec n idx p r j -
          ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * lpRewardVec n idx p (r_tilde c.1) j ≤
        -((lpConservationMatrix n idx q p)ᵀ *ᵥ (yStar ∘ Sum.inl)) j := by
      intro j; have hj := hDual.le (.inl j)
      simp only [cmdpStdCost_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.transpose_apply, cmdpStdMatrix_inl_inl, cmdpStdMatrix_inr_inl,
        Sum.elim_inl, Pi.neg_apply] at hj
      have hcomm : ∑ c : {c // c ∈ Cset},
          lpRewardVec n idx p (r_tilde c.1) j * yStar (.inr c) =
          -∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * lpRewardVec n idx p (r_tilde c.1) j := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      have hA : ∑ x : Fin (numStates n), lpConservationMatrix n idx q p x j * yStar (.inl x) =
          ((lpConservationMatrix n idx q p)ᵀ *ᵥ (yStar ∘ Sum.inl)) j := by rfl
      linarith
    have hdot_le : ∑ j : Fin (numLPCols n),
        μ j * (lpRewardVec n idx p r j -
          ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * lpRewardVec n idx p (r_tilde c.1) j) ≤
        ∑ j : Fin (numLPCols n),
          μ j * (-((lpConservationMatrix n idx q p)ᵀ *ᵥ (yStar ∘ Sum.inl)) j) :=
      Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hcol j) (hμ_nonneg j))
    have hrhs_eq : ∑ j : Fin (numLPCols n),
        μ j * (-((lpConservationMatrix n idx q p)ᵀ *ᵥ (yStar ∘ Sum.inl)) j) =
        -(lpInitialVec n idx ⬝ᵥ (yStar ∘ Sum.inl)) := by
      have h1 : ∑ j : Fin (numLPCols n),
          μ j * (-((lpConservationMatrix n idx q p)ᵀ *ᵥ (yStar ∘ Sum.inl)) j) =
          -(μ ⬝ᵥ ((lpConservationMatrix n idx q p)ᵀ *ᵥ (yStar ∘ Sum.inl))) := by
        simp [dotProduct, Finset.sum_neg_distrib]
      rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hμ_cons]
    have hStrong' : -(lpInitialVec n idx ⬝ᵥ (yStar ∘ Sum.inl)) +
        ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * Vc c.1 =
        cmdpOptimalValue Cset n p q r qc rc Vc := by
      rw [← hV]
      simp only [cmdpStdRHS_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply] at hStrong ⊢
      have hsum : ∑ c : {c // c ∈ Cset}, Vc c.1 * yStar (.inr c) =
          -∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * Vc c.1 := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      linarith
    have hlhs_eq : expectedTotalReward n q r π +
        ∑ c ∈ Cset, lam c * (Vc c - expectedTotalReward n q (r_tilde c) π) =
        (∑ j : Fin (numLPCols n),
          μ j * (lpRewardVec n idx p r j -
            ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * lpRewardVec n idx p (r_tilde c.1) j)) +
        ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * Vc c.1 := by
      rw [← policyOccupancy_dotProduct_lpRewardVec n idx q p hr hπ]
      have hcsum : ∑ c ∈ Cset, lam c * (Vc c - expectedTotalReward n q (r_tilde c) π) =
          ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * Vc c.1 -
            ∑ c : {c // c ∈ Cset},
              (-yStar (.inr c)) * (μ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1)) := by
        rw [← Finset.sum_coe_sort Cset, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun c _ ↦ ?_)
        rw [← policyOccupancy_dotProduct_lpRewardVec n idx q p
          ((hrc c.1 c.2).transformedReward q (qc c.1)) hπ]
        simp only [lam, c.2, ↓reduceDIte, μ]; ring
      have hswap : ∑ c : {c // c ∈ Cset},
          (-yStar (.inr c)) * (μ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1)) =
          ∑ j : Fin (numLPCols n), μ j *
            ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * lpRewardVec n idx p (r_tilde c.1) j := by
        simp_rw [dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))
      rw [hcsum, hswap, dotProduct]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    linarith
  have hπOpt' := (isOptimalCMDP_def ..).mp hπOpt
  have hπFeas := (isFeasibleCMDP_def ..).mp hπOpt'.1
  refine ⟨πStar, lam, hπOpt, hlam_nonneg, le_antisymm ?_ ?_, hsaddle⟩
  · linarith [hsaddle πStar hπFeas.1, hπOpt.expectedTotalReward_eq_cmdpOptimalValue]
  · refine Finset.sum_nonneg (fun c hc ↦ mul_nonneg (hlam_nonneg c) ?_)
    rw [← expectedTotalReward_eq_transformedReward (isMarginalLikelihood_def n q |>.mp hq).2.1
      (habs c hc) (rc c) πStar]
    linarith [hπFeas.2 c hc]

/-! ### 3. Literal LP Errata Counterexample and Sharpness Witnesses -/

private noncomputable def uniformMarginalOne (x : ArmCounts) : ℝ :=
  if x = initialCounts then 1 else 1 / 2

private lemma isMarginalLikelihood_uniformMarginalOne :
    IsMarginalLikelihood 1 uniformMarginalOne := by
  rw [isMarginalLikelihood_def]
  refine ⟨by simp [uniformMarginalOne],
    fun _ _ ↦ by unfold uniformMarginalOne; split_ifs <;> norm_num, fun x hx a ↦ ?_⟩
  rw [mem_nonTerminalStateSpace] at hx
  have hx0 : x = initialCounts := by ext <;> simp <;> omega
  subst hx0
  cases a <;> simp [uniformMarginalOne, ArmCounts.ext_iff] <;> norm_num

private lemma nonTerminalStateSpace_one : nonTerminalStateSpace 1 = {initialCounts} := by
  ext x; simp only [mem_nonTerminalStateSpace, Finset.mem_singleton, ArmCounts.ext_iff,
    initialCounts_sC, initialCounts_sD, initialCounts_nC, initialCounts_nD]
  omega

private lemma numNonTerminalStates_one : numNonTerminalStates 1 = 1 := by
  rw [numNonTerminalStates_def, nonTerminalStateSpace_one]; simp

private lemma one_lt_numStates_one : 1 < numStates 1 := by
  rw [numStates_def]
  have hsub : ({initialCounts, deltaSuccess .C} : Finset ArmCounts) ⊆ stateSpace 1 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rw [mem_stateSpace] <;> simp
  have hcard : ({initialCounts, deltaSuccess .C} : Finset ArmCounts).card = 2 := by
    rw [Finset.card_pair]; simp [ArmCounts.ext_iff]
  have := Finset.card_le_card hsub; omega

private lemma pathWeight_one_le_one {p : ℝ} {π : MarkovPolicy} (hp1 : p ≤ 1)
    (hπ : IsAdmissiblePolicy p π) (x : ArmCounts) : pathWeight π 1 x ≤ 1 := by
  rw [pathWeight_succ, stateSpaceAt_zero, Finset.sum_singleton, pathWeight_zero]
  simp only [↓reduceIte, one_mul, sum_arm]
  have hC0 := actionAllocationProb_nonneg hp1 hπ initialCounts .C
  have hD0 := actionAllocationProb_nonneg hp1 hπ initialCounts .D
  have hsum : actionAllocationProb π initialCounts .C +
      actionAllocationProb π initialCounts .D = 1 := by
    rw [← sum_arm, sum_actionAllocationProb]
  split_ifs <;> linarith

/-- Feasibility for the literal LP using `lpRewardVecLiteral`. -/
def IsFeasibleCMDP_LPLiteral {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (μ : Fin (numLPCols n) → ℝ) : Prop :=
  lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx ∧
    (∀ c ∈ Cset, μ ⬝ᵥ lpRewardVecLiteral n idx p (r_tilde c) ≤ Vc c) ∧
    ∀ j : Fin (numLPCols n), 0 ≤ μ j

theorem isFeasibleCMDP_LPLiteral_def {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (μ : Fin (numLPCols n) → ℝ) :
    IsFeasibleCMDP_LPLiteral Cset n idx q p r_tilde Vc μ ↔
      lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx ∧
        (∀ c ∈ Cset, μ ⬝ᵥ lpRewardVecLiteral n idx p (r_tilde c) ≤ Vc c) ∧
        ∀ j : Fin (numLPCols n), 0 ≤ μ j := by rfl

/-- Genuine-carrier errata counterexample at $n = 1, p = 1$: for every storage mapping `idx`,
no literal-LP feasible vector (hence no literal-LP optimal solution) yields an optimal policy for
the CMDP via `occupancyToPolicy`. -/
theorem lpRewardVecLiteral_not_optimal_counterexample (idx : StorageMap 1) :
    ∃ (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ) (qc : Unit → ArmCounts → ℝ)
      (rc : Unit → ArmCounts → ℝ → ℝ) (Vc : Unit → ℝ),
      IsMarginalLikelihood 1 q ∧
      (∀ c ∈ ({()} : Finset Unit), ∀ x ∈ stateSpace 1, q x = 0 → qc c x = 0) ∧
      IsActionAffine 1 r ∧
      (∀ c ∈ ({()} : Finset Unit), IsActionAffine 1 (rc c)) ∧
      (∃ π, IsFeasibleCMDP ({()} : Finset Unit) 1 1 qc rc Vc π) ∧
      (∃ μ, IsFeasibleCMDP_LPLiteral ({()} : Finset Unit) 1 idx q 1
        (fun c ↦ transformedReward q (qc c) (rc c)) Vc μ) ∧
      ∀ μ, IsFeasibleCMDP_LPLiteral ({()} : Finset Unit) 1 idx q 1
        (fun c ↦ transformedReward q (qc c) (rc c)) Vc μ →
        ¬ IsOptimalCMDP ({()} : Finset Unit) 1 1 q r qc rc Vc
          (occupancyToPolicy 1 idx 1 μ) := by
  let r0 : Fin (numStates 1) := idx.toEquiv ⟨initialCounts, initialCounts_mem_stateSpace 1⟩
  have hr0_val : r0.val = 0 := by
    have hlt := (idx.mem_nonTerminal_iff initialCounts (initialCounts_mem_stateSpace 1)).mpr
      (by simp [nonTerminalStateSpace_one])
    rw [numNonTerminalStates_one] at hlt; omega
  let r1 : Fin (numStates 1) := ⟨1, one_lt_numStates_one⟩
  let x1 : ArmCounts := idx.stateOf r1
  have hx1_term : x1 ∈ stateSpaceAt 1 := by
    rw [StorageMap.stateOf_mem_stateSpaceAt_iff]; simp [r1, numNonTerminalStates_one]
  have hx1_ne0 : x1 ≠ initialCounts := fun h ↦ by
    have := (mem_stateSpaceAt.mp (h ▸ hx1_term)).2.2; simp at this
  let q := uniformMarginalOne
  let r : ArmCounts → ℝ → ℝ := fun x δ ↦ if x = initialCounts then 1 - δ else 0
  let qc : Unit → ArmCounts → ℝ := fun _ ↦ q
  let rc : Unit → ArmCounts → ℝ → ℝ := fun _ x _ ↦ if x = x1 then 1 else 0
  let Vc : Unit → ℝ := fun _ ↦ 1 / 2
  have hq := isMarginalLikelihood_uniformMarginalOne
  have hqpos : ∀ x, 0 < q x := fun x ↦ by unfold q uniformMarginalOne; split_ifs <;> norm_num
  have hr : IsActionAffine 1 r := by
    rw [isActionAffine_def]; refine ⟨fun x ↦ ?_, fun x hx _ _ ↦ ?_⟩
    · by_cases hx0 : x = initialCounts
      · exact ⟨-1, 1, fun δ ↦ by simp [r, hx0]; ring⟩
      · exact ⟨0, 0, fun δ ↦ by simp [r, hx0]⟩
    · have : x ≠ initialCounts := fun h ↦ by
        have := (mem_stateSpaceAt.mp (h ▸ hx)).2.2; simp at this
      simp [r, this]
  have hrc : ∀ c ∈ ({()} : Finset Unit), IsActionAffine 1 (rc c) := fun _ _ ↦ by
    rw [isActionAffine_def]
    exact ⟨fun x ↦ ⟨0, if x = x1 then 1 else 0, fun _ ↦ by simp [rc]⟩, fun _ _ _ _ ↦ rfl⟩
  have htr_eq : transformedReward q (qc ()) (rc ()) = rc () := by
    ext x δ; rw [transformedReward_of_pos _ (hqpos x)]; dsimp only [qc]
    exact mul_div_cancel_right₀ _ (ne_of_gt (hqpos x))
  have hdot_rc : ∀ μ : Fin (numLPCols 1) → ℝ,
      μ ⬝ᵥ lpRewardVecLiteral 1 idx 1 (rc ()) = μ (lpColD 1 r0) + μ (lpColD 1 r1) := by
    intro μ
    have h1 : ∀ j : Fin (numLPCols 1),
        lpRewardVecLiteral 1 idx 1 (rc ()) j =
          (if j = lpColD 1 r0 then 1 else 0) + (if j = lpColD 1 r1 then 1 else 0) := by
      intro j; rw [lpRewardVecLiteral_apply]
      have hsub1 : ∀ x : {x // x ∈ stateSpace 1},
          (if j.val = (idx.toEquiv x).val then rc () x.1 1 else 0) +
          (if j.val = (idx.toEquiv x).val + numNonTerminalStates 1 then
            rc () x.1 (1 - 1) else 0) =
          if x = ⟨x1, idx.stateOf_mem r1⟩ then
            (if j = lpColD 1 r0 then 1 else 0) + (if j = lpColD 1 r1 then 1 else 0)
          else 0 := fun x ↦ by
        by_cases hx : x.1 = x1
        · have hxeq : x = ⟨x1, idx.stateOf_mem r1⟩ := Subtype.ext hx
          subst hxeq
          have hidx : idx.toEquiv ⟨x1, idx.stateOf_mem r1⟩ = r1 := by simp [x1]
          simp only [rc, ↓reduceIte, hidx, numNonTerminalStates_one]
          have h0 : (j.val = r1.val) ↔ (j = lpColD 1 r0) :=
            ⟨fun h ↦ Fin.ext (by
               simp only [val_lpColD, hr0_val, numNonTerminalStates_one, zero_add]; exact h),
             fun h ↦ by
               have hv := congrArg Fin.val h
               simp only [val_lpColD, hr0_val, numNonTerminalStates_one, zero_add] at hv
               exact hv⟩
          have h2 : (j.val = r1.val + 1) ↔ (j = lpColD 1 r1) :=
            ⟨fun h ↦ Fin.ext (by simp only [val_lpColD, numNonTerminalStates_one]; exact h),
             fun h ↦ by
               have hv := congrArg Fin.val h
               simp only [val_lpColD, numNonTerminalStates_one] at hv; exact hv⟩
          simp only [h0, h2]
        · have hxne : x ≠ ⟨x1, idx.stateOf_mem r1⟩ := fun h ↦ hx (congrArg Subtype.val h)
          simp [rc, hx, hxne]
      simp_rw [hsub1]; simp
    rw [dotProduct]; simp_rw [h1, mul_add, Finset.sum_add_distrib]; simp
  have hdot_r : ∀ μ : Fin (numLPCols 1) → ℝ, μ ⬝ᵥ lpRewardVec 1 idx 1 r = μ (lpColD 1 r0) := by
    intro μ; rw [dotProduct_lpRewardVec]
    have hA : ∑ x : {x // x ∈ stateSpace 1},
        (if x.1 ∈ nonTerminalStateSpace 1 then
           μ (lpColP 1 (idx.toEquiv x)) * r x.1 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun x _ ↦ by
        by_cases hnt : x.1 ∈ nonTerminalStateSpace 1
        · rw [nonTerminalStateSpace_one, Finset.mem_singleton] at hnt; simp [hnt, r]
        · simp [hnt])
    have hB : ∑ x : {x // x ∈ stateSpace 1}, μ (lpColD 1 (idx.toEquiv x)) * r x.1 (1 - 1) =
        μ (lpColD 1 r0) := by
      have h1 : ∀ x : {x // x ∈ stateSpace 1},
          μ (lpColD 1 (idx.toEquiv x)) * r x.1 (1 - 1) =
            if x = ⟨initialCounts, initialCounts_mem_stateSpace 1⟩ then μ (lpColD 1 r0) else 0 :=
        fun x ↦ by
          by_cases hx : x.1 = initialCounts
          · have hxeq : x = ⟨initialCounts, initialCounts_mem_stateSpace 1⟩ := Subtype.ext hx
            subst hxeq; simp [r, r0]
          · have hxne : x ≠ ⟨initialCounts, initialCounts_mem_stateSpace 1⟩ :=
              fun h ↦ hx (congrArg Subtype.val h)
            simp [r, hx, hxne]
      simp_rw [h1]; simp
    rw [hA, hB, zero_add]
  let πD : MarkovPolicy := fun _ ↦ 0
  have hπD_adm : IsAdmissiblePolicy 1 πD := by rw [isAdmissiblePolicy_iff]; simp [πD]
  have hπD_rew : expectedTotalReward 1 q r πD = 1 := by
    rw [expectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one, stateSpaceAt_zero,
      Finset.sum_singleton]
    have hq0 : q initialCounts = 1 := (isMarginalLikelihood_def 1 q |>.mp hq).1
    have h1 : ∑ x ∈ stateSpaceAt 1, pathWeight πD 1 x * q x * r x (πD x) = 0 :=
      Finset.sum_eq_zero (fun x hx ↦ by
        have hxne : x ≠ initialCounts := fun h ↦ by
          have := (mem_stateSpaceAt.mp (h ▸ hx)).2.2; simp at this
        simp [r, hxne])
    rw [h1, add_zero, pathWeight_zero, hq0]; simp [r, πD]
  have hπD_feas : IsFeasibleCMDP ({()} : Finset Unit) 1 1 qc rc Vc πD := by
    refine (isFeasibleCMDP_def ..).mpr ⟨hπD_adm, fun c hc ↦ ?_⟩
    rw [Finset.mem_singleton] at hc; subst hc
    rw [expectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one, stateSpaceAt_zero,
      Finset.sum_singleton]
    have h0 : pathWeight πD 0 initialCounts * qc () initialCounts * rc () initialCounts
        (πD initialCounts) = 0 := by simp [rc, hx1_ne0.symm]
    have h1 : ∑ x ∈ stateSpaceAt 1, pathWeight πD 1 x * qc () x * rc () x (πD x) =
        pathWeight πD 1 x1 * q x1 := by
      have hterm : ∀ x ∈ stateSpaceAt 1,
          pathWeight πD 1 x * qc () x * rc () x (πD x) =
            if x = x1 then pathWeight πD 1 x1 * q x1 else 0 := fun x _ ↦ by
        dsimp only [rc, qc]; split_ifs with hx <;> simp [hx]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hx1_term]
    rw [h0, h1, zero_add]
    have hqx1 : q x1 = 1 / 2 := by simp [q, uniformMarginalOne, hx1_ne0]
    dsimp only [Vc]; rw [hqx1]
    nlinarith [pathWeight_one_le_one (le_refl 1) hπD_adm x1]
  let πC : MarkovPolicy := fun _ ↦ 1
  have hπC_adm : IsAdmissiblePolicy 1 πC := by rw [isAdmissiblePolicy_iff]; simp [πC]
  let μC := policyOccupancy 1 idx q 1 πC
  have hμC_feas : IsFeasibleCMDP_LPLiteral ({()} : Finset Unit) 1 idx q 1
      (fun c ↦ transformedReward q (qc c) (rc c)) Vc μC := by
    refine (isFeasibleCMDP_LPLiteral_def ..).mpr
      ⟨lpConservationMatrix_mulVec_policyOccupancy 1 idx hq hπC_adm,
        fun c hc ↦ ?_, policyOccupancy_nonneg 1 idx (le_refl 1) hq hπC_adm⟩
    rw [Finset.mem_singleton] at hc; subst hc
    rw [htr_eq, hdot_rc]
    have hr0lt : r0.val < numNonTerminalStates 1 := by simp [hr0_val, numNonTerminalStates_one]
    have hμC_0 : μC (lpColD 1 r0) = 0 := by
      simp [μC, policyOccupancy_lpColD_of_lt 1 idx q 1 πC hr0lt, πC]
    have hr1ge : ¬ r1.val < numNonTerminalStates 1 := by simp [r1, numNonTerminalStates_one]
    have hμC_2 : μC (lpColD 1 r1) = pathWeight πC 1 x1 * q x1 := by
      dsimp only [μC]; rw [policyOccupancy_lpColD_of_ge 1 idx q 1 πC hr1ge]
      have hx1_tot : (idx.stateOf r1).totalAllocations = 1 :=
        ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx1_term
      rw [hx1_tot]
    have hqx1 : q x1 = 1 / 2 := by simp [q, uniformMarginalOne, hx1_ne0]
    dsimp only [Vc]; rw [hμC_0, hμC_2, hqx1]
    nlinarith [pathWeight_one_le_one (le_refl 1) hπC_adm x1]
  refine ⟨q, r, qc, rc, Vc, hq, fun _ _ x _ h0 ↦ absurd h0 (ne_of_gt (hqpos x)), hr, hrc,
    ⟨πD, hπD_feas⟩, ⟨μC, hμC_feas⟩, fun μ hμ hopt ↦ ?_⟩
  rw [isFeasibleCMDP_LPLiteral_def] at hμ
  have hμle : μ (lpColD 1 r0) ≤ 1 / 2 := by
    have hc := hμ.2.1 () (by simp)
    rw [htr_eq, hdot_rc] at hc
    dsimp only [Vc] at hc
    linarith [hμ.2.2 (lpColD 1 r1)]
  have hrew : expectedTotalReward 1 q r (occupancyToPolicy 1 idx 1 μ) = μ (lpColD 1 r0) := by
    rw [expectedTotalReward_occupancyToPolicy 1 idx hq hμ.1 hμ.2.2 hr, hdot_r]
  have hopt' := (isOptimalCMDP_def ..).mp hopt
  linarith [hopt'.2 πD hπD_feas]

/-- Sharpness of `IsActionAffine`: at $n = 1, p = 1$, a quadratic constraint reward
$r_1(\boldsymbol{x}_0, \delta) = (\delta - 1/2)^2$ with $V_1 = 0$ makes the CMDP feasible (at
$\pi \equiv 1/2$) while its LP relaxation is infeasible. -/
theorem lp_infeasible_of_nonAffine_constraintReward (idx : StorageMap 1) :
    let q : ArmCounts → ℝ := fun x ↦ if x = initialCounts then 1 else 1 / 2
    let qc : Unit → ArmCounts → ℝ := fun _ ↦ q
    let rc : Unit → ArmCounts → ℝ → ℝ := fun _ x δ ↦
      if x = initialCounts then (δ - 1 / 2) ^ 2 else 0
    let Vc : Unit → ℝ := fun _ ↦ 0
    IsMarginalLikelihood 1 q ∧
      (∃ π, IsFeasibleCMDP ({()} : Finset Unit) 1 1 qc rc Vc π) ∧
      ¬ ∃ μ, IsFeasibleCMDP_LP ({()} : Finset Unit) 1 idx q 1
        (fun c ↦ transformedReward q (qc c) (rc c)) Vc μ := by
  intro q qc rc Vc
  have hq_eq : q = uniformMarginalOne := rfl
  have hq : IsMarginalLikelihood 1 q := hq_eq ▸ isMarginalLikelihood_uniformMarginalOne
  have hqpos : ∀ x, 0 < q x := fun x ↦ by dsimp [q]; split_ifs <;> norm_num
  refine ⟨hq, ⟨fun _ ↦ 1 / 2, (isFeasibleCMDP_def ..).mpr
    ⟨by rw [isAdmissiblePolicy_iff]; norm_num, fun c hc ↦ ?_⟩⟩, ?_⟩
  · rw [Finset.mem_singleton] at hc; subst hc
    rw [expectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one, stateSpaceAt_zero,
      Finset.sum_singleton]
    have h1 : ∑ x ∈ stateSpaceAt 1,
        pathWeight (fun _ ↦ 1 / 2) 1 x * qc () x * rc () x (1 / 2) = 0 :=
      Finset.sum_eq_zero (fun x hx ↦ by
        have hxne : x ≠ initialCounts := fun h ↦ by
          have := (mem_stateSpaceAt.mp (h ▸ hx)).2.2; simp at this
        simp [rc, hxne])
    rw [h1]; simp [rc, Vc]
  · rintro ⟨μ, hfeas⟩
    rcases (isFeasibleCMDP_LP_def ..).mp hfeas with ⟨hcons, hle, _⟩
    have htr : transformedReward q (qc ()) (rc ()) = rc () := by
      ext x δ; rw [transformedReward_of_pos _ (hqpos x)]; dsimp only [qc]
      exact mul_div_cancel_right₀ _ (ne_of_gt (hqpos x))
    have hc := hle () (by simp)
    rw [htr, dotProduct_lpRewardVec] at hc
    let r0 := idx.toEquiv ⟨initialCounts, initialCounts_mem_stateSpace 1⟩
    have hA : ∑ x : {x // x ∈ stateSpace 1},
        (if x.1 ∈ nonTerminalStateSpace 1 then
           μ (lpColP 1 (idx.toEquiv x)) * rc () x.1 1 else 0) =
        μ (lpColP 1 r0) * (1 / 4) := by
      have h1 : ∀ x : {x // x ∈ stateSpace 1},
          (if x.1 ∈ nonTerminalStateSpace 1 then
             μ (lpColP 1 (idx.toEquiv x)) * rc () x.1 1 else 0) =
          if x = ⟨initialCounts, initialCounts_mem_stateSpace 1⟩ then
            μ (lpColP 1 r0) * (1 / 4) else 0 := fun x ↦ by
        by_cases hx : x.1 = initialCounts
        · have hxeq : x = ⟨initialCounts, initialCounts_mem_stateSpace 1⟩ := Subtype.ext hx
          subst hxeq; simp [rc, r0]; norm_num
        · have hxne : x ≠ ⟨initialCounts, initialCounts_mem_stateSpace 1⟩ :=
            fun h ↦ hx (congrArg Subtype.val h)
          have hnot : x.1 ∉ nonTerminalStateSpace 1 := by simp [nonTerminalStateSpace_one, hx]
          simp [hnot, hxne]
      simp_rw [h1]; simp
    have hB : ∑ x : {x // x ∈ stateSpace 1}, μ (lpColD 1 (idx.toEquiv x)) * rc () x.1 (1 - 1) =
        μ (lpColD 1 r0) * (1 / 4) := by
      have h1 : ∀ x : {x // x ∈ stateSpace 1},
          μ (lpColD 1 (idx.toEquiv x)) * rc () x.1 (1 - 1) =
          if x = ⟨initialCounts, initialCounts_mem_stateSpace 1⟩ then
            μ (lpColD 1 r0) * (1 / 4) else 0 := fun x ↦ by
        by_cases hx : x.1 = initialCounts
        · have hxeq : x = ⟨initialCounts, initialCounts_mem_stateSpace 1⟩ := Subtype.ext hx
          subst hxeq; simp [rc, r0]; norm_num
        · have hxne : x ≠ ⟨initialCounts, initialCounts_mem_stateSpace 1⟩ :=
            fun h ↦ hx (congrArg Subtype.val h)
          simp [rc, hx, hxne]
      simp_rw [h1]; simp
    have hocc : μ (lpColP 1 r0) + μ (lpColD 1 r0) = 1 := by
      have hm := stateRowOccupancy_initialCounts 1 idx hcons
      have hr0lt : r0.val < numNonTerminalStates 1 :=
        (idx.mem_nonTerminal_iff initialCounts (initialCounts_mem_stateSpace 1)).mpr
          (by simp [nonTerminalStateSpace_one])
      rw [stateRowOccupancy_def] at hm
      simp only [r0, hr0lt, ↓reduceIte] at hm
      exact hm
    rw [hA, hB] at hc; linarith

/-- Necessity of feasibility `hfeas`: an infeasible CMDP admits no optimal Markov policy. -/
theorem not_exists_optimal_of_infeasible :
    ∃ (Cset : Finset Unit) (n : ℕ) (p : ℝ) (q : ArmCounts → ℝ) (r : ArmCounts → ℝ → ℝ)
      (qc : Unit → ArmCounts → ℝ) (rc : Unit → ArmCounts → ℝ → ℝ) (Vc : Unit → ℝ),
      1 / 2 ≤ p ∧ p ≤ 1 ∧ IsMarginalLikelihood n q ∧ IsActionAffine n r ∧
      (∀ c ∈ Cset, IsActionAffine n (rc c)) ∧
      (¬ ∃ π, IsFeasibleCMDP Cset n p qc rc Vc π) ∧
      ¬ ∃ π, IsOptimalCMDP Cset n p q r qc rc Vc π := by
  refine ⟨{()}, 1, 1, uniformMarginalOne, fun _ _ ↦ 0, fun _ ↦ uniformMarginalOne,
    fun _ x _ ↦ if x = initialCounts then 1 else 0, fun _ ↦ 0,
    by norm_num, le_rfl, isMarginalLikelihood_uniformMarginalOne,
    (isActionAffine_def ..).mpr ⟨fun _ ↦ ⟨0, 0, fun _ ↦ by ring⟩, fun _ _ _ _ ↦ rfl⟩,
    fun _ _ ↦ (isActionAffine_def ..).mpr
      ⟨fun x ↦ ⟨0, if x = initialCounts then 1 else 0, fun _ ↦ by simp⟩, fun _ _ _ _ ↦ rfl⟩,
    ?_, ?_⟩
  · rintro ⟨π, hfeas⟩
    have h := (isFeasibleCMDP_def ..).mp hfeas |>.2 () (by simp)
    rw [expectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one, stateSpaceAt_zero,
      Finset.sum_singleton] at h
    have h1 : ∑ x ∈ stateSpaceAt 1,
        pathWeight π 1 x * uniformMarginalOne x * (if x = initialCounts then (1 : ℝ) else 0) =
        0 := Finset.sum_eq_zero (fun x hx ↦ by
      have : x ≠ initialCounts := fun heq ↦ by
        have := (mem_stateSpaceAt.mp (heq ▸ hx)).2.2; simp at this
      simp [this])
    rw [h1] at h; simp [uniformMarginalOne] at h; linarith
  · rintro ⟨π, hopt⟩
    have h := (isFeasibleCMDP_def ..).mp ((isOptimalCMDP_def ..).mp hopt).1 |>.2 () (by simp)
    rw [expectedTotalReward_def, Finset.sum_range_succ, Finset.sum_range_one, stateSpaceAt_zero,
      Finset.sum_singleton] at h
    have h1 : ∑ x ∈ stateSpaceAt 1,
        pathWeight π 1 x * uniformMarginalOne x * (if x = initialCounts then (1 : ℝ) else 0) =
        0 := Finset.sum_eq_zero (fun x hx ↦ by
      have : x ≠ initialCounts := fun heq ↦ by
        have := (mem_stateSpaceAt.mp (heq ▸ hx)).2.2; simp at this
      simp [this])
    rw [h1] at h; simp [uniformMarginalOne] at h; linarith

end Papers.arxiv_2401_15694
