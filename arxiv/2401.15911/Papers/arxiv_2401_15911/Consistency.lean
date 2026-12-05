module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heyang Gong, Chaochao Lu, Yu Zhang,
   "Distribution-consistency Structural Causal Models", arXiv:2401.15911 (v1),
   https://arxiv.org/abs/2401.15911. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15911.Defs
public import PaperLib.Statistics.Causal.InstrumentalVariable
public import PaperLib.Statistics.Causal.PotentialOutcome

/-!
# Consistency, Degenerative Counterfactuals, and the Distribution-Consistency Assumption

This module formalizes the potential-outcome and structural-causal-model preliminaries, the
personalized-incentive causal model, the degenerative counterfactual phenomenon under pointwise
outcome consistency, and the distribution-consistency assumption with its binary-treatment
distributional identification result from Heyang Gong, Chaochao Lu, and Yu Zhang,
*Distribution-consistency Structural Causal Models* (`arXiv:2401.15911v1`), formalized under
standard Lean axioms inside `Papers.«arxiv-2401.15911»`:

1. **Pointwise outcome consistency and binary switching**:
   equational consequences of `IsOutcomeConsistent`, equivalence with
   `ProbabilityTheory.realizedOutcome` for binary `Bool` treatments, the binary linear-combination
   identity $Y = T Y(1) + (1 - T) Y(0)$, and singleton-intervention outcome consistency in any
   `ProbabilityTheory.RecursiveSCM`.
2. **Discrete conditional probability and SCM consistency probability degeneration**:
   implication-to-one, nonnegativity, and upper-bound properties of `discreteCondProb`, causal
   hierarchy valuation bridges to `discreteProb`, and degeneration of the conditional probability
   of consistency $P(Y(x) = y \mid X = x, Y = y, E)$ to $1$ in recursive SCMs.
3. **Personalized-incentive motivating causal model**:
   directed acyclicity of `incentiveDigraph`, structural solution and interventional
   potential-outcome equations of `incentiveSCM` (`incentiveSCM_potentialOutcome_{U,X,Y}`),
   control-arm vanishing, conditional-expectation linearity, and potential-outcome expression of
   `incentiveCATE` (`incentiveCATE_incentiveSCM_eq`), policy tower-law return decomposition
   (`discreteExp_policy_sub_zero_eq_sum_cate`,
   `incentiveSCM_expectedReturn_eq_zero_add_sum_cate`), baseline zero-cost feasibility
   (`isBudgetFeasiblePolicy_const_of_cost_eq_zero`), and a non-vacuous budget-feasible optimality
   witness (`exists_incentiveSCM_optimal_budgetFeasiblePolicy`).
4. **Degenerative counterfactuals and principal response strata**:
   collapse of $Y(t)$ to a constant $y$ on $\{\omega \mid T(\omega) = t \wedge Y(\omega) = y\}$
   under `IsOutcomeConsistent`, and classification of observed binary treatment-outcome pairs
   across `ProbabilityTheory.complierSet`, `ProbabilityTheory.alwaysTakerSet`,
   `ProbabilityTheory.neverTakerSet`, and `ProbabilityTheory.defierSet`.
5. **Distribution-consistency assumption and binary-treatment identification**:
   strict relaxation from `IsOutcomeConsistent` to `IsDistConsistent` (with a non-degenerate
   finite probability space witness where `IsDistConsistent` holds with positive conditioning mass
   while `IsOutcomeConsistent` fails), binary total-probability decomposition, intermediate
   conditional equivalences (`discreteCondProb_eq_binary_linear_comb_of_isDistConsistent`), and
   distributional identification $P(Y = y \mid U = u) = P(X Y(1) + (1 - X) Y(0) = y \mid U = u)$
   (including positive-arm normalization `IsProbDist.dist_ident_binary_treatment_of_pos`).

## Source correspondence

- `main.tex` (`\label{appendix:framework}`, `\label{eq:y_obs}`,
  `\label{assump:consist}`, `\label{def:scm}`, `\label{def:l3-semantics}`, lines 170–245):
  `IsOutcomeConsistent.eq_of_eq`, `IsOutcomeConsistent.apply_eq`,
  `isOutcomeConsistent_iff_forall_apply_eq`, `isOutcomeConsistent_bool_iff_eq_realizedOutcome`,
  `obs_outcome_eq_binary_linear_comb`, `IsOutcomeConsistent.obs_outcome_eq_binary_linear_comb`,
  `isOutcomeConsistent_singleton_potentialOutcome`, `scmAssociationalValuation_eq_discreteProb`,
  `scmInterventionalValuation_eq_discreteProb`, `scmCounterfactualValuation_eq_discreteProb`,
  `discreteCondProb_eq_one_of_imp`, `discreteCondProb_nonneg`, `discreteCondProb_le_one`,
  `scm_condProb_consistency_eq_one`.
- `main.tex` (`\label{eg:incentive}`, `\label{fig:incentive}`,
  lines 246–335):
  `isAcyclic_incentiveDigraph`, `incentiveSCM_sol_S`, `incentiveSCM_sol_U`, `incentiveSCM_sol_X`,
  `incentiveSCM_sol_T`, `incentiveSCM_sol_Y`, `incentiveCATE_zero`, `incentiveCATE_eq_sub`,
  `isBudgetFeasiblePolicy_const_of_cost_eq_zero`, `incentiveSCM_potentialOutcome_U`,
  `incentiveSCM_potentialOutcome_X`, `incentiveSCM_potentialOutcome_Y`,
  `incentiveCATE_incentiveSCM_eq`, `discreteExp_policy_sub_zero_eq_sum_cate`,
  `incentiveSCM_expectedReturn_eq_zero_add_sum_cate`,
  `exists_incentiveSCM_optimal_budgetFeasiblePolicy`.
- `main.tex` (degenerative counterfactuals and response categories,
  lines 337–367):
  `degenerative_counterfactual_of_isOutcomeConsistent`,
  `eqOn_degenerative_counterfactual_of_isOutcomeConsistent`,
  `mem_complierSet_or_alwaysTakerSet_of_isOutcomeConsistent`,
  `mem_defierSet_or_alwaysTakerSet_of_isOutcomeConsistent`,
  `mem_defierSet_or_neverTakerSet_of_isOutcomeConsistent`,
  `mem_complierSet_or_neverTakerSet_of_isOutcomeConsistent`,
  `mem_complierSet_iff_of_isOutcomeConsistent_true`,
  `mem_complierSet_iff_of_isOutcomeConsistent_false`.
- `main.tex` (`\label{assump:distri-consist}`,
  `\label{eq:assump:distri-consist}`, `\label{lemma:ident}`, lines 368–435):
  `IsOutcomeConsistent.isDistConsistent`, `exists_isDistConsistent_and_not_isOutcomeConsistent`,
  `discreteCondProb_eq_binary_sum`, `discreteCondProb_binary_linear_comb_one`,
  `discreteCondProb_binary_linear_comb_zero`, `dist_ident_binary_treatment_sum`,
  `dist_ident_binary_treatment`, `IsProbDist.dist_ident_binary_treatment`,
  `discreteCondProb_eq_binary_linear_comb_of_isDistConsistent`,
  `IsProbDist.dist_ident_binary_treatment_of_pos`.
-/

namespace Papers.arxiv_2401_15911

open ProbabilityTheory
open scoped BigOperators

public section

/-! ### Pointwise Outcome Consistency and Binary Potential-Outcome Switching -/

section PointwiseConsistency

variable {Ω τ α : Type*}

/-- Under `IsOutcomeConsistent T Y_po Y`, observing $T(\omega) = t$ implies
$Y(t)(\omega) = Y(\omega)$. -/
theorem IsOutcomeConsistent.eq_of_eq {T : Ω → τ} {Y_po : τ → Ω → α} {Y : Ω → α}
    (hc : IsOutcomeConsistent T Y_po Y) {ω : Ω} {t : τ} (hT : T ω = t) :
    Y_po t ω = Y ω :=
  isOutcomeConsistent_iff.mp hc ω t hT

/-- Under `IsOutcomeConsistent T Y_po Y`, the potential outcome at the realized treatment
$T(\omega)$ equals $Y(\omega)$ for every $\omega \in \Omega$. -/
theorem IsOutcomeConsistent.apply_eq {T : Ω → τ} {Y_po : τ → Ω → α} {Y : Ω → α}
    (hc : IsOutcomeConsistent T Y_po Y) (ω : Ω) :
    Y_po (T ω) ω = Y ω :=
  hc.eq_of_eq rfl

/-- `IsOutcomeConsistent T Y_po Y` holds if and only if $Y(T(\omega))(\omega) = Y(\omega)$ for all
$\omega \in \Omega$. -/
theorem isOutcomeConsistent_iff_forall_apply_eq {T : Ω → τ} {Y_po : τ → Ω → α} {Y : Ω → α} :
    IsOutcomeConsistent T Y_po Y ↔ ∀ ω, Y_po (T ω) ω = Y ω :=
  ⟨fun hc ω ↦ hc.apply_eq ω, fun h ↦ isOutcomeConsistent_iff.mpr fun ω _ hT ↦ hT ▸ h ω⟩

/-- For a binary `Bool`-valued treatment $T : \Omega \to \mathrm{Bool}$, `IsOutcomeConsistent`
holds if and only if the observed outcome $Y$ equals
`ProbabilityTheory.realizedOutcome T Y_po`. -/
theorem isOutcomeConsistent_bool_iff_eq_realizedOutcome
    {T : Ω → Bool} {Y_po : Bool → Ω → α} {Y : Ω → α} :
    IsOutcomeConsistent T Y_po Y ↔ Y = realizedOutcome T Y_po := by
  rw [isOutcomeConsistent_iff_forall_apply_eq, funext_iff]
  simp only [realizedOutcome_apply]
  exact ⟨fun h ω ↦ (h ω).symm, fun h ω ↦ (h ω).symm⟩

/-- Binary potential-outcome switching identity: in any ring $R$, if a binary treatment
$T : \Omega \to R$ takes values in $\{0, 1\}$ and satisfies the consistency implications
$T(\omega) = 0 \Rightarrow Y_0(\omega) = Y(\omega)$ and
$T(\omega) = 1 \Rightarrow Y_1(\omega) = Y(\omega)$, then
$Y(\omega) = T(\omega) Y_1(\omega) + (1 - T(\omega)) Y_0(\omega)$ for all $\omega \in \Omega$. -/
theorem obs_outcome_eq_binary_linear_comb {R : Type*} [Ring R]
    {T Y0 Y1 Y : Ω → R} (hT : ∀ ω, T ω = 0 ∨ T ω = 1)
    (h0 : ∀ ω, T ω = 0 → Y0 ω = Y ω) (h1 : ∀ ω, T ω = 1 → Y1 ω = Y ω) (ω : Ω) :
    Y ω = T ω * Y1 ω + (1 - T ω) * Y0 ω := by
  rcases hT ω with hT0 | hT1
  · rw [← h0 ω hT0, hT0, zero_mul, sub_zero, one_mul, zero_add]
  · rw [← h1 ω hT1, hT1, one_mul, sub_self, zero_mul, add_zero]

/-- Binary potential-outcome switching identity under `IsOutcomeConsistent`: for any ring $R$, if
$T : \Omega \to R$ takes values in $\{0, 1\}$ and `IsOutcomeConsistent T Y_po Y` holds, then
$Y(\omega) = T(\omega) Y(1)(\omega) + (1 - T(\omega)) Y(0)(\omega)$ for all
$\omega \in \Omega$. -/
theorem IsOutcomeConsistent.obs_outcome_eq_binary_linear_comb {R : Type*} [Ring R]
    {T Y : Ω → R} {Y_po : R → Ω → R} (hc : IsOutcomeConsistent T Y_po Y)
    (hT : ∀ ω, T ω = 0 ∨ T ω = 1) (ω : Ω) :
    Y ω = T ω * Y_po 1 ω + (1 - T ω) * Y_po 0 ω :=
  Papers.arxiv_2401_15911.obs_outcome_eq_binary_linear_comb hT
    (fun _ h0 ↦ hc.eq_of_eq h0) (fun _ h1 ↦ hc.eq_of_eq h1) ω

/-- For any single treatment variable `t_idx : ι` and outcome variable `y_idx : ι` in a recursive
structural causal model `M`, the singleton-intervention potential outcome satisfies
`IsOutcomeConsistent` with the factual treatment `fun u ↦ M.sol u t_idx` and factual outcome
`fun u ↦ M.sol u y_idx`. -/
theorem isOutcomeConsistent_singleton_potentialOutcome
    {ι : Type*} {Val : ι → Type*} {U : Type*} [DecidableEq ι]
    (M : RecursiveSCM ι Val U) (t_idx y_idx : ι) :
    IsOutcomeConsistent
      (fun u ↦ M.sol u t_idx)
      (fun t_val u ↦ M.potentialOutcome {t_idx} (Function.update (M.sol u) t_idx t_val) u y_idx)
      (fun u ↦ M.sol u y_idx) := by
  rw [isOutcomeConsistent_iff]
  intro u t_val hT
  have hsol :
      M.potentialOutcome {t_idx} (Function.update (M.sol u) t_idx t_val) u = M.sol u := by
    refine M.potentialOutcome_eq_sol_of_eq fun i hi ↦ ?_
    rcases Set.mem_singleton_iff.mp hi with rfl
    simp [hT]
  exact congr_fun hsol y_idx

end PointwiseConsistency

/-! ### Discrete Conditional Probability and SCM Consistency Probability Degeneration -/

section DiscreteCondProbSCM

variable {Ω : Type*} [Fintype Ω]

/-- Representation of `ProbabilityTheory.scmAssociationalValuation` via `discreteProb`. -/
theorem scmAssociationalValuation_eq_discreteProb
    {ι : Type*} {Val : ι → Type*} {U : Type*} [Fintype U]
    (M : RecursiveSCM ι Val U) (P : U → ℝ) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    scmAssociationalValuation M P obs = discreteProb P (fun u ↦ obs (M.sol u)) := by
  rw [scmAssociationalValuation_def, discreteProb_def]

/-- Representation of `ProbabilityTheory.scmInterventionalValuation` via `discreteProb`. -/
theorem scmInterventionalValuation_eq_discreteProb
    {ι : Type*} {Val : ι → Type*} {U : Type*} [Fintype U]
    (M : RecursiveSCM ι Val U) (P : U → ℝ) (X : Set ι) (x : ∀ i, Val i)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    scmInterventionalValuation M P X x obs =
      discreteProb P (fun u ↦ obs (M.potentialOutcome X x u)) := by
  rw [scmInterventionalValuation_def, discreteProb_def]

/-- Representation of `ProbabilityTheory.scmCounterfactualValuation` via `discreteProb`. -/
theorem scmCounterfactualValuation_eq_discreteProb
    {ι : Type*} {Val : ι → Type*} {U : Type*} [Fintype U] {k : ℕ}
    (M : RecursiveSCM ι Val U) (P : U → ℝ) (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    scmCounterfactualValuation M P X x obs =
      discreteProb P (fun u ↦ obs (fun r ↦ M.potentialOutcome (X r) (x r) u)) := by
  rw [scmCounterfactualValuation_def, discreteProb_def]

/-- If $B(\omega) \Rightarrow A(\omega)$ for every $\omega \in \Omega$ and the conditioning event
$B$ has nonzero total weight $\sum_{\omega : B(\omega)} P(\omega) \neq 0$, then
`discreteCondProb P A B = 1`. -/
theorem discreteCondProb_eq_one_of_imp {P : Ω → ℝ} {A B : Ω → Prop} [DecidablePred B]
    (himp : ∀ ω, B ω → A ω) (hB : ∑ ω ∈ Finset.univ.filter B, P ω ≠ 0) :
    discreteCondProb P A B = 1 := by
  classical
  rw [discreteCondProb_def]
  have hfilt : Finset.univ.filter (fun ω ↦ A ω ∧ B ω) = Finset.univ.filter B := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact himp ω
  rw [hfilt, div_self hB]

/-- Nonnegativity of `discreteCondProb` under a nonnegative weight function `P`. -/
theorem discreteCondProb_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (A B : Ω → Prop) :
    0 ≤ discreteCondProb P A B := by
  classical
  rw [discreteCondProb_def]
  exact div_nonneg (Finset.sum_nonneg fun ω _ ↦ hP ω) (Finset.sum_nonneg fun ω _ ↦ hP ω)

/-- Upper bound `discreteCondProb P A B ≤ 1` under a nonnegative weight function `P`. -/
theorem discreteCondProb_le_one {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (A B : Ω → Prop) :
    discreteCondProb P A B ≤ 1 := by
  classical
  rw [discreteCondProb_def]
  have hden : 0 ≤ ∑ ω ∈ Finset.univ.filter B, P ω := Finset.sum_nonneg fun ω _ ↦ hP ω
  rcases hden.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ ↦ hP ω
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω.2

/-- Degeneration of the probability of consistency in recursive structural causal models: for any
intervention $\mathrm{do}(X = x)$, outcome coordinate `y_idx : ι`, outcome value `y : Val y_idx`,
and additional evidence predicate `E : U → Prop`, whenever the conditioning event
$\{u \mid (\forall i \in X,\; M.\mathrm{sol}\;u\;i = x_i) \wedge
M.\mathrm{sol}\;u\;y_{\mathrm{idx}} = y \wedge E(u)\}$ has nonzero probability mass under `P`, the
conditional probability of consistency $P(Y(x) = y \mid X = x, Y = y, E)$ equals $1$. -/
theorem scm_condProb_consistency_eq_one {ι : Type*} {Val : ι → Type*} {U : Type*} [Fintype U]
    (M : RecursiveSCM ι Val U) (P : U → ℝ)
    (X : Set ι) (x : ∀ i, Val i) (y_idx : ι) (y : Val y_idx) (E : U → Prop)
    (hB : discreteProb P
      (fun u ↦ (∀ i ∈ X, M.sol u i = x i) ∧ M.sol u y_idx = y ∧ E u) ≠ 0) :
    discreteCondProb P
      (fun u ↦ M.potentialOutcome X x u y_idx = y)
      (fun u ↦ (∀ i ∈ X, M.sol u i = x i) ∧ M.sol u y_idx = y ∧ E u) = 1 := by
  classical
  rw [discreteProb_def] at hB
  refine discreteCondProb_eq_one_of_imp (fun u ⟨hX, hY, _⟩ ↦ ?_) hB
  rw [M.potentialOutcome_eq_sol_of_eq hX, hY]

end DiscreteCondProbSCM

/-! ### Personalized-Incentive Motivating Causal Model -/

section PersonalizedIncentives

/-- The personalized-incentive causal diagram `incentiveDigraph` is directed acyclic. -/
theorem isAcyclic_incentiveDigraph : incentiveDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff.mpr fun v hv ↦
    (WellFounded.irrefl wellFounded_incentiveDigraph.transGen).irrefl v hv

/-- Factual experiment-group coordinate `.S` in `incentiveSCM`. -/
@[simp, grind =]
theorem incentiveSCM_sol_S {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y) (ω : Ω_ex) :
    (incentiveSCM fS fU fX fT fY).sol ω .S = fS ω := by
  rw [RecursiveSCM.sol_eq, incentiveSCM_def]

/-- Factual user-representation coordinate `.U` in `incentiveSCM`. -/
@[simp, grind =]
theorem incentiveSCM_sol_U {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y) (ω : Ω_ex) :
    (incentiveSCM fS fU fX fT fY).sol ω .U = fU ω := by
  rw [RecursiveSCM.sol_eq, incentiveSCM_def]

/-- Factual pre-treatment feature coordinate `.X` in `incentiveSCM`. -/
@[simp, grind =]
theorem incentiveSCM_sol_X {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y) (ω : Ω_ex) :
    (incentiveSCM fS fU fX fT fY).sol ω .X = fX (fU ω) ω := by
  have hU := incentiveSCM_sol_U fS fU fX fT fY ω
  rw [RecursiveSCM.sol_eq]
  conv_lhs => rw [incentiveSCM_def]
  dsimp only
  rw [← incentiveSCM_def, hU]

/-- Factual incentive-treatment coordinate `.T` in `incentiveSCM`. -/
@[simp, grind =]
theorem incentiveSCM_sol_T {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y) (ω : Ω_ex) :
    (incentiveSCM fS fU fX fT fY).sol ω .T = fT (fS ω) (fU ω) (fX (fU ω) ω) ω := by
  have hS := incentiveSCM_sol_S fS fU fX fT fY ω
  have hU := incentiveSCM_sol_U fS fU fX fT fY ω
  have hX := incentiveSCM_sol_X fS fU fX fT fY ω
  rw [RecursiveSCM.sol_eq]
  conv_lhs => rw [incentiveSCM_def]
  dsimp only
  rw [← incentiveSCM_def, hS, hU, hX]

/-- Factual response-outcome coordinate `.Y` in `incentiveSCM`. -/
@[simp, grind =]
theorem incentiveSCM_sol_Y {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y) (ω : Ω_ex) :
    (incentiveSCM fS fU fX fT fY).sol ω .Y =
      fY (fU ω) (fT (fS ω) (fU ω) (fX (fU ω) ω) ω) ω := by
  have hU := incentiveSCM_sol_U fS fU fX fT fY ω
  have hT := incentiveSCM_sol_T fS fU fX fT fY ω
  rw [RecursiveSCM.sol_eq]
  conv_lhs => rw [incentiveSCM_def]
  dsimp only
  rw [← incentiveSCM_def, hU, hT]

/-- For the control arm $j = 0$, the multi-arm conditional average treatment effect
$\tau_0(\mathbf{x}_u) = \mathbb{E}_P[Y(0) - Y(0) \mid \mathbf{X} = \mathbf{x}_u]$ vanishes. -/
@[simp]
theorem incentiveCATE_zero {Ω χ : Type*} [Fintype Ω] {K : ℕ}
    (P : Ω → ℝ) (X_feat : Ω → χ) (Y_po : Fin (K + 1) → Ω → ℝ) (x_u : χ) :
    incentiveCATE P X_feat Y_po 0 x_u = 0 := by
  classical
  simp [incentiveCATE_def, discreteCondExp_def]

/-- Linearity of `incentiveCATE`: $\tau_j(\mathbf{x}_u)$ decomposes as the difference of
conditional expectations $\mathbb{E}_P[Y(j) \mid \mathbf{X} = \mathbf{x}_u] -
\mathbb{E}_P[Y(0) \mid \mathbf{X} = \mathbf{x}_u]$. -/
theorem incentiveCATE_eq_sub {Ω χ : Type*} [Fintype Ω] {K : ℕ}
    (P : Ω → ℝ) (X_feat : Ω → χ) (Y_po : Fin (K + 1) → Ω → ℝ)
    (j : Fin (K + 1)) (x_u : χ) :
    incentiveCATE P X_feat Y_po j x_u =
      discreteCondExp P (Y_po j) (fun ω ↦ X_feat ω = x_u) -
        discreteCondExp P (Y_po 0) (fun ω ↦ X_feat ω = x_u) := by
  classical
  simp only [incentiveCATE_def, discreteCondExp_def, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- Any zero-cost baseline policy (where $c_{u, t_0} = 0$ for all $u \in U$) satisfies
`IsBudgetFeasiblePolicy` whenever the total budget satisfies $0 \le B$. -/
theorem isBudgetFeasiblePolicy_const_of_cost_eq_zero {U χ τ : Type*} [Fintype U]
    (X_feat : U → χ) {cost : U → τ → ℝ} {t₀ : τ} (hc : ∀ u, cost u t₀ = 0)
    {B : ℝ} (hB : 0 ≤ B) :
    IsBudgetFeasiblePolicy X_feat cost B (fun _ ↦ t₀) := by
  rw [isBudgetFeasiblePolicy_iff]
  simp [hc, hB]

/-- Under $\mathrm{do}(T = j)$ in `incentiveSCM`, the unit coordinate `.U` remains `fU ω`. -/
@[simp]
theorem incentiveSCM_potentialOutcome_U {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y)
    (v₀ : ∀ i : IncentiveVar, Val i) (j : Val .T) (ω : Ω_ex) :
    (incentiveSCM fS fU fX fT fY).potentialOutcome {.T} (Function.update v₀ .T j) ω .U =
      fU ω := by
  have hU : (IncentiveVar.U : IncentiveVar) ∉ ({IncentiveVar.T} : Set IncentiveVar) := by simp
  rw [RecursiveSCM.potentialOutcome_of_notMem _ _ _ hU]
  conv_lhs => rw [incentiveSCM_def]

/-- Under $\mathrm{do}(T = j)$ in `incentiveSCM`, the pre-treatment feature `.X` remains
`fX (fU ω) ω`. -/
@[simp]
theorem incentiveSCM_potentialOutcome_X {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y)
    (v₀ : ∀ i : IncentiveVar, Val i) (j : Val .T) (ω : Ω_ex) :
    (incentiveSCM fS fU fX fT fY).potentialOutcome {.T} (Function.update v₀ .T j) ω .X =
      fX (fU ω) ω := by
  have hX : (IncentiveVar.X : IncentiveVar) ∉ ({IncentiveVar.T} : Set IncentiveVar) := by simp
  have hU := incentiveSCM_potentialOutcome_U fS fU fX fT fY v₀ j ω
  rw [RecursiveSCM.potentialOutcome_of_notMem _ _ _ hX]
  conv_lhs => rw [incentiveSCM_def]
  dsimp only
  rw [← incentiveSCM_def, hU]

/-- Under $\mathrm{do}(T = j)$ in `incentiveSCM`, the outcome coordinate `.Y` equals
`fY (fU ω) j ω`. -/
@[simp]
theorem incentiveSCM_potentialOutcome_Y {Val : IncentiveVar → Type*} {Ω_ex : Type*}
    (fS : Ω_ex → Val .S) (fU : Ω_ex → Val .U) (fX : Val .U → Ω_ex → Val .X)
    (fT : Val .S → Val .U → Val .X → Ω_ex → Val .T)
    (fY : Val .U → Val .T → Ω_ex → Val .Y)
    (v₀ : ∀ i : IncentiveVar, Val i) (j : Val .T) (ω : Ω_ex) :
    (incentiveSCM fS fU fX fT fY).potentialOutcome {.T} (Function.update v₀ .T j) ω .Y =
      fY (fU ω) j ω := by
  have hY : (IncentiveVar.Y : IncentiveVar) ∉ ({IncentiveVar.T} : Set IncentiveVar) := by simp
  have hU := incentiveSCM_potentialOutcome_U fS fU fX fT fY v₀ j ω
  have hT : (incentiveSCM fS fU fX fT fY).potentialOutcome {.T} (Function.update v₀ .T j) ω .T =
      j := by
    rw [RecursiveSCM.potentialOutcome_of_mem _ _ _ (Set.mem_singleton IncentiveVar.T),
      Function.update_self]
  rw [RecursiveSCM.potentialOutcome_of_notMem _ _ _ hY]
  conv_lhs => rw [incentiveSCM_def]
  dsimp only
  rw [← incentiveSCM_def, hU, hT]

/-- Expression of `incentiveCATE` computed from the potential outcomes of `incentiveSCM`. -/
theorem incentiveCATE_incentiveSCM_eq {Ω_ex σ U_rep χ : Type} [Fintype Ω_ex] {K : ℕ}
    (P : Ω_ex → ℝ)
    (fS : Ω_ex → σ) (fU : Ω_ex → U_rep) (fX : U_rep → Ω_ex → χ)
    (fT : σ → U_rep → χ → Ω_ex → Fin (K + 1))
    (fY : U_rep → Fin (K + 1) → Ω_ex → ℝ)
    (v₀ : Ω_ex → ∀ i : IncentiveVar,
      (fun | .S => σ | .U => U_rep | .X => χ | .T => Fin (K + 1) | .Y => ℝ) i)
    (j : Fin (K + 1)) (x_u : χ) :
    let M := incentiveSCM
      (Val := fun | .S => σ | .U => U_rep | .X => χ | .T => Fin (K + 1) | .Y => ℝ)
      fS fU fX fT fY
    incentiveCATE P (fun ω ↦ M.sol ω .X)
        (fun arm ω ↦ M.potentialOutcome {.T} (Function.update (v₀ ω) .T arm) ω .Y) j x_u =
      discreteCondExp P (fun ω ↦ fY (fU ω) j ω - fY (fU ω) 0 ω)
        (fun ω ↦ fX (fU ω) ω = x_u) := by
  intro M
  simp [incentiveCATE_def, M]

/-- Tower-law expected-return decomposition of a personalized policy `π : χ → Fin (K + 1)` via
`incentiveCATE`:
$\mathbb{E}_P[Y(\pi(\mathbf{X})) - Y(0)] = \sum_{x \in \chi} P(\mathbf{X} = x) \tau_{\pi(x)}(x)$. -/
theorem discreteExp_policy_sub_zero_eq_sum_cate {Ω χ : Type*} [Fintype Ω] [Fintype χ]
    {K : ℕ} {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X_feat : Ω → χ)
    (Y_po : Fin (K + 1) → Ω → ℝ) (π : χ → Fin (K + 1)) :
    discreteExp P (fun ω ↦ Y_po (π (X_feat ω)) ω) - discreteExp P (Y_po 0) =
      ∑ x : χ, discreteProb P (fun ω ↦ X_feat ω = x) *
        incentiveCATE P X_feat Y_po (π x) x := by
  classical
  rw [discreteExp_def, discreteExp_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_fiberwise_of_maps_to (g := X_feat) (s := Finset.univ) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [incentiveCATE_def, discreteCondExp_def, discreteProb_def]
  set px := ∑ ω ∈ Finset.univ.filter (fun ω ↦ X_feat ω = x), P ω
  have hsum : (∑ ω ∈ Finset.univ.filter (fun ω ↦ X_feat ω = x),
        (P ω * Y_po (π (X_feat ω)) ω - P ω * Y_po 0 ω)) =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ X_feat ω = x), P ω * (Y_po (π x) ω - Y_po 0 ω) := by
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [(Finset.mem_filter.mp hω).2]
    ring
  rw [hsum]
  by_cases hpx : px = 0
  · have hzero : ∀ ω ∈ Finset.univ.filter (fun ω ↦ X_feat ω = x), P ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ hP ω).mp hpx
    have hL : (∑ ω ∈ Finset.univ.filter (fun ω ↦ X_feat ω = x),
        P ω * (Y_po (π x) ω - Y_po 0 ω)) = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by rw [hzero ω hω, zero_mul]
    rw [hL, hpx, zero_mul]
  · rw [mul_div_cancel₀ _ hpx]

/-- Expected return identity in `incentiveSCM`: the expected policy outcome equals the baseline
control return plus the `incentiveCATE`-weighted uplift across feature strata. -/
theorem incentiveSCM_expectedReturn_eq_zero_add_sum_cate {Ω_ex σ U_rep χ : Type}
    [Fintype Ω_ex] [Fintype χ] {K : ℕ} {P : Ω_ex → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (fS : Ω_ex → σ) (fU : Ω_ex → U_rep) (fX : U_rep → Ω_ex → χ)
    (fT : σ → U_rep → χ → Ω_ex → Fin (K + 1))
    (fY : U_rep → Fin (K + 1) → Ω_ex → ℝ)
    (v₀ : Ω_ex → ∀ i : IncentiveVar,
      (fun | .S => σ | .U => U_rep | .X => χ | .T => Fin (K + 1) | .Y => ℝ) i)
    (π : χ → Fin (K + 1)) :
    let M := incentiveSCM
      (Val := fun | .S => σ | .U => U_rep | .X => χ | .T => Fin (K + 1) | .Y => ℝ)
      fS fU fX fT fY
    let Y_po : Fin (K + 1) → Ω_ex → ℝ :=
      fun arm ω ↦ M.potentialOutcome {.T} (Function.update (v₀ ω) .T arm) ω .Y
    discreteExp P (fun ω ↦ Y_po (π (M.sol ω .X)) ω) =
      discreteExp P (Y_po 0) +
        ∑ x : χ, discreteProb P (fun ω ↦ M.sol ω .X = x) *
          incentiveCATE P (fun ω ↦ M.sol ω .X) Y_po (π x) x := by
  intro M Y_po
  have h := discreteExp_policy_sub_zero_eq_sum_cate hP (fun ω ↦ M.sol ω .X) Y_po π
  linarith

/-- Non-vacuous personalized-incentive `incentiveSCM` optimality witness: for two user types
`U = Bool` with uniform prior, budget `B = 1`, unit treatment costs `c_{u, 0} = 0` and
`c_{u, 1} = 1`, and heterogeneous potential returns (`3` for `u = true`, `1` for `u = false`),
the targeted policy `π_opt x := if x then 1 else 0` satisfies `IsBudgetFeasiblePolicy`, achieves
strictly positive uplift over the zero-cost baseline `fun _ ↦ 0` (`3 / 2 > 0`), and attains the
maximum expected return over all budget-feasible policies `π : Bool → Fin 2`. -/
theorem exists_incentiveSCM_optimal_budgetFeasiblePolicy :
    let Val : IncentiveVar → Type :=
      fun | .S => Unit | .U => Bool | .X => Bool | .T => Fin 2 | .Y => ℝ
    let fS : Bool → Unit := fun _ ↦ ()
    let fU : Bool → Bool := id
    let fX : Bool → Bool → Bool := fun u _ ↦ u
    let π_opt : Bool → Fin 2 := fun x ↦ if x then 1 else 0
    let fT : Unit → Bool → Bool → Bool → Fin 2 := fun _ _ x _ ↦ π_opt x
    let fY : Bool → Fin 2 → Bool → ℝ := fun u t _ ↦
      if t = 0 then 0 else (if u then 3 else 1)
    let M : RecursiveSCM IncentiveVar Val Bool :=
      incentiveSCM (Val := Val) fS fU fX fT fY
    let P : Bool → ℝ := fun _ ↦ 1 / 2
    let cost : Bool → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 0 else 1
    let Y_po : Fin 2 → Bool → ℝ :=
      fun arm ω ↦ M.potentialOutcome {.T} (Function.update (M.sol ω) .T arm) ω .Y
    IsProbDist P ∧
    IsBudgetFeasiblePolicy (fun u ↦ M.sol u .X) cost 1 π_opt ∧
    discreteExp P (fun ω ↦ Y_po (π_opt (M.sol ω .X)) ω) = 3 / 2 ∧
    discreteExp P (Y_po 0) < discreteExp P (fun ω ↦ Y_po (π_opt (M.sol ω .X)) ω) ∧
    (∀ π : Bool → Fin 2, IsBudgetFeasiblePolicy (fun u ↦ M.sol u .X) cost 1 π →
      discreteExp P (fun ω ↦ Y_po (π (M.sol ω .X)) ω) ≤
        discreteExp P (fun ω ↦ Y_po (π_opt (M.sol ω .X)) ω)) := by
  intro Val fS fU fX π_opt fT fY M P cost Y_po
  have hP : IsProbDist P :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [P]⟩
  have hX : ∀ u : Bool, M.sol u .X = u := fun u ↦ by simp [M, fX, fU]
  have hY : ∀ (arm : Fin 2) (u : Bool), Y_po arm u = if arm = 0 then 0 else (if u then 3 else 1) :=
    fun arm u ↦ by simp [Y_po, M, fY, fU]
  have hopt_feas : IsBudgetFeasiblePolicy (fun u ↦ M.sol u .X) cost 1 π_opt := by
    rw [isBudgetFeasiblePolicy_iff, Fintype.sum_bool]
    simp [hX, cost, π_opt]
  have hopt_val : discreteExp P (fun ω ↦ Y_po (π_opt (M.sol ω .X)) ω) = 3 / 2 := by
    rw [discreteExp_def, Fintype.sum_bool]
    simp only [P, hY, hX, π_opt]
    norm_num
  have hzero_val : discreteExp P (Y_po 0) = 0 := by
    rw [discreteExp_def, Fintype.sum_bool]
    simp only [P, hY]
    norm_num
  refine ⟨hP, hopt_feas, hopt_val, by linarith, fun π hfeas ↦ ?_⟩
  rw [isBudgetFeasiblePolicy_iff, Fintype.sum_bool] at hfeas
  simp only [hX, cost] at hfeas
  rw [hopt_val, discreteExp_def, Fintype.sum_bool]
  simp only [P, hY, hX]
  generalize h1 : π true = x1 at hfeas ⊢
  generalize h0 : π false = x0 at hfeas ⊢
  fin_cases x1 <;> fin_cases x0 <;> simp_all <;> linarith

end PersonalizedIncentives

/-! ### Degenerative Counterfactuals and Principal Response Strata -/

section DegenerativeCounterfactuals

variable {Ω τ α : Type*}

/-- Degenerative counterfactual property under outcome consistency: on the subpopulation
$\{\omega \in \Omega \mid T(\omega) = t \wedge Y(\omega) = y\}$ with observed treatment $t$ and
observed outcome $y$, the potential outcome $Y(t)$ degenerates to the deterministic constant
$y$. -/
theorem degenerative_counterfactual_of_isOutcomeConsistent
    {T : Ω → τ} {Y_po : τ → Ω → α} {Y : Ω → α} (hc : IsOutcomeConsistent T Y_po Y)
    (t : τ) (y : α) {ω : Ω} (hω : ω ∈ {ω' | T ω' = t ∧ Y ω' = y}) :
    Y_po t ω = y :=
  (hc.eq_of_eq hω.1).trans hω.2

/-- Set-wise `Set.EqOn` form of the degenerative counterfactual property: under
`IsOutcomeConsistent T Y_po Y`, `Y_po t` agrees with `fun _ ↦ y` on
$\{\omega \mid T(\omega) = t \wedge Y(\omega) = y\}$. -/
theorem eqOn_degenerative_counterfactual_of_isOutcomeConsistent
    {T : Ω → τ} {Y_po : τ → Ω → α} {Y : Ω → α} (hc : IsOutcomeConsistent T Y_po Y)
    (t : τ) (y : α) :
    Set.EqOn (Y_po t) (fun _ ↦ y) {ω | T ω = t ∧ Y ω = y} :=
  fun _ hω ↦ degenerative_counterfactual_of_isOutcomeConsistent hc t y hω

/-- Under binary outcome consistency, any unit $\omega$ with observed treatment
$T(\omega) = \mathrm{true}$ and positive response $Y(\omega) = \mathrm{true}$ belongs to the union
of the complier and always-taker strata `complierSet Y_po ∪ alwaysTakerSet Y_po`. -/
theorem mem_complierSet_or_alwaysTakerSet_of_isOutcomeConsistent
    {T Y : Ω → Bool} {Y_po : Bool → Ω → Bool} (hc : IsOutcomeConsistent T Y_po Y)
    {ω : Ω} (hT : T ω = true) (hY : Y ω = true) :
    ω ∈ complierSet Y_po ∪ alwaysTakerSet Y_po := by
  rw [← setOf_apply_true_eq_complierSet_union_alwaysTakerSet]
  exact (hc.eq_of_eq hT).trans hY

/-- Under binary outcome consistency, any unit $\omega$ with observed treatment
$T(\omega) = \mathrm{false}$ and positive response $Y(\omega) = \mathrm{true}$ belongs to the
union of the defier and always-taker strata `defierSet Y_po ∪ alwaysTakerSet Y_po`. -/
theorem mem_defierSet_or_alwaysTakerSet_of_isOutcomeConsistent
    {T Y : Ω → Bool} {Y_po : Bool → Ω → Bool} (hc : IsOutcomeConsistent T Y_po Y)
    {ω : Ω} (hT : T ω = false) (hY : Y ω = true) :
    ω ∈ defierSet Y_po ∪ alwaysTakerSet Y_po := by
  rw [← setOf_apply_false_eq_defierSet_union_alwaysTakerSet]
  exact (hc.eq_of_eq hT).trans hY

/-- Under binary outcome consistency, any unit $\omega$ with observed treatment
$T(\omega) = \mathrm{true}$ and negative response $Y(\omega) = \mathrm{false}$ belongs to the
union of the defier and never-taker strata `defierSet Y_po ∪ neverTakerSet Y_po`. -/
theorem mem_defierSet_or_neverTakerSet_of_isOutcomeConsistent
    {T Y : Ω → Bool} {Y_po : Bool → Ω → Bool} (hc : IsOutcomeConsistent T Y_po Y)
    {ω : Ω} (hT : T ω = true) (hY : Y ω = false) :
    ω ∈ defierSet Y_po ∪ neverTakerSet Y_po := by
  have h1 : Y_po true ω = false := (hc.eq_of_eq hT).trans hY
  rw [Set.mem_union, defierSet_def, neverTakerSet_def]
  cases h0 : Y_po false ω
  · exact Or.inr ⟨h0, h1⟩
  · exact Or.inl ⟨h0, h1⟩

/-- Under binary outcome consistency, any unit $\omega$ with observed treatment
$T(\omega) = \mathrm{false}$ and negative response $Y(\omega) = \mathrm{false}$ belongs to the
union of the complier and never-taker strata `complierSet Y_po ∪ neverTakerSet Y_po`. -/
theorem mem_complierSet_or_neverTakerSet_of_isOutcomeConsistent
    {T Y : Ω → Bool} {Y_po : Bool → Ω → Bool} (hc : IsOutcomeConsistent T Y_po Y)
    {ω : Ω} (hT : T ω = false) (hY : Y ω = false) :
    ω ∈ complierSet Y_po ∪ neverTakerSet Y_po := by
  have h0 : Y_po false ω = false := (hc.eq_of_eq hT).trans hY
  rw [Set.mem_union, complierSet_def, neverTakerSet_def]
  cases h1 : Y_po true ω
  · exact Or.inr ⟨h0, h1⟩
  · exact Or.inl ⟨h0, h1⟩

/-- Under binary outcome consistency, on the subpopulation with $T(\omega) = \mathrm{true}$ and
$Y(\omega) = \mathrm{true}$ (where $Y(\mathrm{true})(\omega)$ degenerates to $\mathrm{true}$),
membership in `complierSet Y_po` depends solely on the unobserved counterfactual arm
$Y(\mathrm{false})(\omega) = \mathrm{false}$. -/
theorem mem_complierSet_iff_of_isOutcomeConsistent_true
    {T Y : Ω → Bool} {Y_po : Bool → Ω → Bool} (hc : IsOutcomeConsistent T Y_po Y)
    {ω : Ω} (hT : T ω = true) (hY : Y ω = true) :
    ω ∈ complierSet Y_po ↔ Y_po false ω = false := by
  rw [mem_complierSet_iff]
  simp [(hc.eq_of_eq hT).trans hY]

/-- Under binary outcome consistency, on the subpopulation with $T(\omega) = \mathrm{false}$ and
$Y(\omega) = \mathrm{false}$ (where $Y(\mathrm{false})(\omega)$ degenerates to $\mathrm{false}$),
membership in `complierSet Y_po` depends solely on the unobserved counterfactual arm
$Y(\mathrm{true})(\omega) = \mathrm{true}$. -/
theorem mem_complierSet_iff_of_isOutcomeConsistent_false
    {T Y : Ω → Bool} {Y_po : Bool → Ω → Bool} (hc : IsOutcomeConsistent T Y_po Y)
    {ω : Ω} (hT : T ω = false) (hY : Y ω = false) :
    ω ∈ complierSet Y_po ↔ Y_po true ω = true := by
  rw [mem_complierSet_iff]
  simp [(hc.eq_of_eq hT).trans hY]

end DegenerativeCounterfactuals

/-! ### Distribution-Consistency Assumption and Binary-Treatment Identification -/

section DistributionConsistency

variable {Ω U τ α : Type*} [Fintype Ω]

/-- Distribution-consistency is a relaxation of pointwise outcome consistency: if
`IsOutcomeConsistent X_var Y_cf Y_var` holds, then `IsDistConsistent P U_var X_var Y_var Y_cf`
holds for every weight function `P` and unit representation `U_var`. -/
theorem IsOutcomeConsistent.isDistConsistent {P : Ω → ℝ} {U_var : Ω → U}
    {X_var : Ω → τ} {Y_var : Ω → α} {Y_cf : τ → Ω → α}
    (hc : IsOutcomeConsistent X_var Y_cf Y_var) :
    IsDistConsistent P U_var X_var Y_var Y_cf := by
  classical
  rw [isDistConsistent_iff]
  intro u x y
  simp only [discreteCondProb_def]
  congr 2
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
  rintro ⟨hX, _⟩
  rw [hc.eq_of_eq hX]

/-- Strictness of the distribution-consistency relaxation: there exists a finite probability space
(`Bool × Bool × Bool` with uniform probability mass $1/8$ modeling independent treatment, factual
noise, and counterfactual retest noise) on which `IsProbDist P` holds, every conditioning event
$\{X = x \wedge U = u\}$ has strictly positive probability mass $1/2 > 0$, `IsDistConsistent`
holds, yet pointwise `IsOutcomeConsistent` fails because factual and counterfactual outcomes are
independent fair coin flips. -/
theorem exists_isDistConsistent_and_not_isOutcomeConsistent :
    ∃ (P : Bool × Bool × Bool → ℝ)
      (U_var : Bool × Bool × Bool → Unit)
      (X_var Y_var : Bool × Bool × Bool → Bool)
      (Y_cf : Bool → Bool × Bool × Bool → Bool),
      IsProbDist P ∧
      (∀ u x, 0 < discreteProb P (fun ω ↦ X_var ω = x ∧ U_var ω = u)) ∧
      IsDistConsistent P U_var X_var Y_var Y_cf ∧
      ¬ IsOutcomeConsistent X_var Y_cf Y_var := by
  refine ⟨fun _ ↦ (1 : ℝ) / 8, fun _ ↦ (), fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun _ ω ↦ ω.2.2,
    ?_, ?_, ?_, ?_⟩
  · rw [isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (Bool × Bool × Bool) = 8 := by decide
    rw [hcard]
    norm_num
  · intro u x
    rw [discreteProb_def, Finset.sum_const]
    have hcard :
        ((Finset.univ : Finset (Bool × Bool × Bool)).filter
          (fun ω ↦ ω.1 = x ∧ () = u)).card = 4 := by
      cases u
      cases x <;> decide
    rw [hcard]
    norm_num
  · rw [isDistConsistent_iff]
    intro u x y
    rw [discreteCondProb_def, discreteCondProb_def]
    congr 1
    simp only [Finset.sum_const]
    congr 1
    have hcard :
        ((Finset.univ : Finset (Bool × Bool × Bool)).filter
          (fun ω ↦ ω.2.2 = y ∧ ω.1 = x ∧ () = u)).card =
        ((Finset.univ : Finset (Bool × Bool × Bool)).filter
          (fun ω ↦ ω.2.1 = y ∧ ω.1 = x ∧ () = u)).card := by
      cases u
      cases x <;> cases y <;> decide
    exact congrArg Nat.cast hcard
  · rw [isOutcomeConsistent_iff]
    intro hc
    have hbad := hc (true, true, false) true rfl
    exact Bool.false_ne_true hbad

private lemma condProb_mul_arm_eq_div {R : Type*} [DecidableEq U] [DecidableEq R]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (A : Ω → Prop) [DecidablePred A]
    (U_var : Ω → U) (X_var : Ω → R) (u : U) (x : R) :
    discreteCondProb P A (fun ω ↦ X_var ω = x ∧ U_var ω = u) *
        discreteCondProb P (fun ω ↦ X_var ω = x) (fun ω ↦ U_var ω = u) =
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ A ω ∧ (X_var ω = x ∧ U_var ω = u)), P ω) /
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ U_var ω = u), P ω) := by
  simp only [discreteCondProb_def]
  set S_Ax := Finset.univ.filter (fun ω ↦ A ω ∧ (X_var ω = x ∧ U_var ω = u))
  set S_x := Finset.univ.filter (fun ω ↦ X_var ω = x ∧ U_var ω = u)
  by_cases hSx : (∑ ω ∈ S_x, P ω) = 0
  · have hzero : ∀ ω ∈ S_x, P ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ hP ω).mp hSx
    have hAx_zero : (∑ ω ∈ S_Ax, P ω) = 0 := by
      refine Finset.sum_eq_zero fun ω hω ↦ hzero ω ?_
      simp only [S_Ax, S_x, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact hω.2
    rw [hSx, hAx_zero, div_zero, zero_mul, zero_div]
  · exact div_mul_div_cancel₀ hSx

/-- Law of total probability across a binary treatment partition: for any nonnegative weight
function `P` and binary treatment `X_var : Ω → R` taking values in $\{0, 1\}$ with
$(0 : R) \neq 1$, the conditional probability $P(A \mid U = u)$ decomposes into the sum of
arm-conditioned probabilities over $X = 1$ and $X = 0$. -/
theorem discreteCondProb_eq_binary_sum {R : Type*} [Ring R]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (h01 : (0 : R) ≠ 1)
    {X_var : Ω → R} (hX : ∀ ω, X_var ω = 0 ∨ X_var ω = 1)
    (A : Ω → Prop) (U_var : Ω → U) (u : U) :
    discreteCondProb P A (fun ω ↦ U_var ω = u) =
      discreteCondProb P A (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) *
          discreteCondProb P (fun ω ↦ X_var ω = 1) (fun ω ↦ U_var ω = u) +
        discreteCondProb P A (fun ω ↦ X_var ω = 0 ∧ U_var ω = u) *
          discreteCondProb P (fun ω ↦ X_var ω = 0) (fun ω ↦ U_var ω = u) := by
  classical
  rw [condProb_mul_arm_eq_div hP A U_var X_var u 1,
    condProb_mul_arm_eq_div hP A U_var X_var u 0, ← add_div, discreteCondProb_def]
  congr 1
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun ω ↦ A ω ∧ (X_var ω = 1 ∧ U_var ω = u)))
        (Finset.univ.filter (fun ω ↦ A ω ∧ (X_var ω = 0 ∧ U_var ω = u))) := by
    rw [Finset.disjoint_filter]
    rintro ω _ ⟨_, h1, _⟩ ⟨_, h0, _⟩
    exact h01 (h0.symm.trans h1)
  rw [← Finset.sum_union hdisj]
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  rcases hX ω with h0 | h1
  · simp [h0, h01]
  · simp [h1, h01.symm]

/-- On the active treatment event $\{X = 1 \wedge U = u\}$, the conditional probability that the
counterfactual linear combination $X Y(1) + (1 - X) Y(0)$ equals $y$ agrees with
$P(Y(1) = y \mid X = 1, U = u)$. -/
theorem discreteCondProb_binary_linear_comb_one {R : Type*} [Ring R]
    (P : Ω → ℝ) (U_var : Ω → U) (X_var : Ω → R) (Y_cf : R → Ω → R) (u : U) (y : R) :
    discreteCondProb P (fun ω ↦ Y_cf 1 ω = y) (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) =
      discreteCondProb P
        (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)
        (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) := by
  classical
  simp only [discreteCondProb_def]
  congr 2
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
  rintro ⟨hX, _⟩
  simp [hX]

/-- On the control treatment event $\{X = 0 \wedge U = u\}$, the conditional probability that the
counterfactual linear combination $X Y(1) + (1 - X) Y(0)$ equals $y$ agrees with
$P(Y(0) = y \mid X = 0, U = u)$. -/
theorem discreteCondProb_binary_linear_comb_zero {R : Type*} [Ring R]
    (P : Ω → ℝ) (U_var : Ω → U) (X_var : Ω → R) (Y_cf : R → Ω → R) (u : U) (y : R) :
    discreteCondProb P (fun ω ↦ Y_cf 0 ω = y) (fun ω ↦ X_var ω = 0 ∧ U_var ω = u) =
      discreteCondProb P
        (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)
        (fun ω ↦ X_var ω = 0 ∧ U_var ω = u) := by
  classical
  simp only [discreteCondProb_def]
  congr 2
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
  rintro ⟨hX, _⟩
  simp [hX]

/-- Total-probability arm expansion of binary-treatment distributional identification: under
`IsDistConsistent P U_var X_var Y_var Y_cf`, the two-arm total-probability expansion for the
observed outcome $Y$ equals that of the counterfactual linear combination
$X Y(1) + (1 - X) Y(0)$. -/
theorem dist_ident_binary_treatment_sum {R : Type*} [Ring R]
    (P : Ω → ℝ) (U_var : Ω → U) (X_var Y_var : Ω → R) (Y_cf : R → Ω → R)
    (hcons : IsDistConsistent P U_var X_var Y_var Y_cf) (u : U) (y : R) :
    discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) *
        discreteCondProb P (fun ω ↦ X_var ω = 1) (fun ω ↦ U_var ω = u) +
      discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ X_var ω = 0 ∧ U_var ω = u) *
        discreteCondProb P (fun ω ↦ X_var ω = 0) (fun ω ↦ U_var ω = u) =
    discreteCondProb P
        (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)
        (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) *
        discreteCondProb P (fun ω ↦ X_var ω = 1) (fun ω ↦ U_var ω = u) +
      discreteCondProb P
        (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)
        (fun ω ↦ X_var ω = 0 ∧ U_var ω = u) *
        discreteCondProb P (fun ω ↦ X_var ω = 0) (fun ω ↦ U_var ω = u) := by
  have hc := isDistConsistent_iff.mp hcons
  rw [← hc u 1 y, ← hc u 0 y,
    discreteCondProb_binary_linear_comb_one, discreteCondProb_binary_linear_comb_zero]

/-- Binary-treatment distributional identification under distribution-consistency: for a
nonnegative weight function `P` and binary treatment `X_var : Ω → R` taking values in $\{0, 1\}$,
`IsDistConsistent P U_var X_var Y_var Y_cf` implies that for every individual $u \in U$ and
outcome value $y \in R$,
$P(Y = y \mid U = u) = P(X Y(1) + (1 - X) Y(0) = y \mid U = u)$
(i.e., $Y \stackrel{d}{=} X Y(1) + (1 - X) Y(0)$ conditional on $U = u$). -/
theorem dist_ident_binary_treatment {R : Type*} [Ring R]
    {P : Ω → ℝ} {U_var : Ω → U} {X_var Y_var : Ω → R} {Y_cf : R → Ω → R}
    (hP : ∀ ω, 0 ≤ P ω) (hX : ∀ ω, X_var ω = 0 ∨ X_var ω = 1)
    (hcons : IsDistConsistent P U_var X_var Y_var Y_cf) (u : U) (y : R) :
    discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ U_var ω = u) =
      discreteCondProb P
        (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)
        (fun ω ↦ U_var ω = u) := by
  classical
  by_cases h01 : (0 : R) = 1
  · have hall : ∀ a b : R, a = b := fun a b ↦ by
      calc
        a = a * 1 := (mul_one a).symm
        _ = a * 0 := by rw [← h01]
        _ = 0 := mul_zero a
        _ = b * 0 := (mul_zero b).symm
        _ = b * 1 := by rw [h01]
        _ = b := mul_one b
    simp only [discreteCondProb_def]
    congr 2
    ext ω
    simp [hall (Y_var ω) y, hall (X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω) y]
  · rw [discreteCondProb_eq_binary_sum hP h01 hX (fun ω ↦ Y_var ω = y),
      discreteCondProb_eq_binary_sum hP h01 hX
        (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)]
    exact dist_ident_binary_treatment_sum P U_var X_var Y_var Y_cf hcons u y

/-- Specialization of `dist_ident_binary_treatment` to a probability distribution
`ProbabilityTheory.IsProbDist P`. -/
theorem IsProbDist.dist_ident_binary_treatment {R : Type*} [Ring R]
    {P : Ω → ℝ} (hP : IsProbDist P) {U_var : Ω → U} {X_var Y_var : Ω → R} {Y_cf : R → Ω → R}
    (hX : ∀ ω, X_var ω = 0 ∨ X_var ω = 1)
    (hcons : IsDistConsistent P U_var X_var Y_var Y_cf) (u : U) (y : R) :
    discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ U_var ω = u) =
      discreteCondProb P
        (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)
        (fun ω ↦ U_var ω = u) :=
  Papers.arxiv_2401_15911.dist_ident_binary_treatment hP.nonneg hX hcons u y

/-- Intermediate conditional equivalence in Lemma 1 (`main.tex:394–401`): under `IsDistConsistent`,
conditioning on $X = 1, U = u$ equates $P(Y = y \mid X = 1, U = u)$ with
$P(Y(1) = y \mid X = 1, U = u)$ and $P(X Y(1) + (1 - X) Y(0) = y \mid X = 1, U = u)$, and similarly
on $X = 0, U = u$. -/
theorem discreteCondProb_eq_binary_linear_comb_of_isDistConsistent {R : Type*} [Ring R]
    (P : Ω → ℝ) (U_var : Ω → U) (X_var Y_var : Ω → R) (Y_cf : R → Ω → R)
    (hcons : IsDistConsistent P U_var X_var Y_var Y_cf) (u : U) (y : R) :
    (discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) =
        discreteCondProb P (fun ω ↦ Y_cf 1 ω = y) (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) ∧
      discreteCondProb P (fun ω ↦ Y_cf 1 ω = y) (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) =
        discreteCondProb P
          (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)
          (fun ω ↦ X_var ω = 1 ∧ U_var ω = u)) ∧
    (discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ X_var ω = 0 ∧ U_var ω = u) =
        discreteCondProb P (fun ω ↦ Y_cf 0 ω = y) (fun ω ↦ X_var ω = 0 ∧ U_var ω = u) ∧
      discreteCondProb P (fun ω ↦ Y_cf 0 ω = y) (fun ω ↦ X_var ω = 0 ∧ U_var ω = u) =
        discreteCondProb P
          (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)
          (fun ω ↦ X_var ω = 0 ∧ U_var ω = u)) := by
  have hc := isDistConsistent_iff.mp hcons
  exact ⟨⟨(hc u 1 y).symm, discreteCondProb_binary_linear_comb_one P U_var X_var Y_cf u y⟩,
    ⟨(hc u 0 y).symm, discreteCondProb_binary_linear_comb_zero P U_var X_var Y_cf u y⟩⟩

/-- Non-vacuous positive-conditioning formulation of Lemma 1 under `IsProbDist P`: when
$(0 : R) \neq 1$ and both treatment arms at $U = u$ have strictly positive probability mass
($P(X = 1, U = u) > 0$ and $P(X = 0, U = u) > 0$), all conditional probabilities in the proof
are well-defined positive-denominator ratios and $P(Y = y \mid U = u) =
P(X Y(1) + (1 - X) Y(0) = y \mid U = u)$. -/
theorem IsProbDist.dist_ident_binary_treatment_of_pos {R : Type*} [Ring R]
    {P : Ω → ℝ} (hP : IsProbDist P) {U_var : Ω → U} {X_var Y_var : Ω → R} {Y_cf : R → Ω → R}
    (hX : ∀ ω, X_var ω = 0 ∨ X_var ω = 1)
    (hcons : IsDistConsistent P U_var X_var Y_var Y_cf) {u : U}
    (hpos1 : 0 < discreteProb P (fun ω ↦ X_var ω = 1 ∧ U_var ω = u))
    (hpos0 : 0 < discreteProb P (fun ω ↦ X_var ω = 0 ∧ U_var ω = u)) (y : R) :
    0 < discreteProb P (fun ω ↦ U_var ω = u) ∧
    discreteCondProb P (fun ω ↦ Y_var ω = y) (fun ω ↦ U_var ω = u) =
      discreteCondProb P
        (fun ω ↦ X_var ω * Y_cf 1 ω + (1 - X_var ω) * Y_cf 0 ω = y)
        (fun ω ↦ U_var ω = u) := by
  classical
  have hle1 : discreteProb P (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) ≤
      discreteProb P (fun ω ↦ U_var ω = u) := by
    rw [discreteProb_def, discreteProb_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ ↦ hP.nonneg ω
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω.2
  have hle0 : discreteProb P (fun ω ↦ X_var ω = 0 ∧ U_var ω = u) ≤
      discreteProb P (fun ω ↦ U_var ω = u) := by
    rw [discreteProb_def, discreteProb_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ ↦ hP.nonneg ω
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω.2
  have hhalf : 0 < (discreteProb P (fun ω ↦ X_var ω = 1 ∧ U_var ω = u) +
      discreteProb P (fun ω ↦ X_var ω = 0 ∧ U_var ω = u)) / 2 :=
    div_pos (add_pos hpos1 hpos0) (by norm_num)
  refine ⟨lt_of_lt_of_le hhalf (by linarith [hle1, hle0]),
    Papers.arxiv_2401_15911.dist_ident_binary_treatment hP.nonneg hX hcons u y⟩

end DistributionConsistency

end

end Papers.arxiv_2401_15911
