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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Causal Hierarchy Valuations in Distribution-Consistency Structural Causal Models

This module formalizes the causal valuation framework of Heyang Gong, Chaochao Lu, and Yu Zhang,
*Distribution-consistency Structural Causal Models* (`arXiv:2401.15911v1`), under standard Lean
axioms inside `namespace Papers.«arxiv-2401.15911»`:

1. **Hierarchy specialization and probability bounds**: reduction of interventional valuations
   under $\emptyset$ to associational valuations, reduction of single-world counterfactual
   valuations on `Fin 1` to interventional valuations, and nonnegativity, normalization, and upper
   bounds under `IsProbDist` at both unit and population levels.
2. **Equivalence of associational and interventional valuations with `RecursiveSCM`**: population
   associational and interventional valuations in `M` coincide with `scmAssociationalValuation`
   and `scmInterventionalValuation` on `M.toSCM` under matching exogenous noise marginals.
3. **Equivalence of counterfactual valuations under unit-determined outcomes**: when
   counterfactual outcomes are constant across the support of `P_E` for each unit of nonzero
   weight, `discoPopLayer3Valuation` coincides with `scmCounterfactualValuation` on `M.toSCM`,
   with corollaries for Dirac noise and diagonal noise coupling across worlds.
4. **Unit conditional independence, population abduction, individual valuations, and
   consistency**: under `IsIndepCounterfactualNoise`, counterfactual outcomes are conditionally
   independent of factual evidence given $U = u$, population counterfactual queries decompose via
   unit abduction, general `DiscoSCM`s satisfy individual valuation equivalence
   $P(y_x \mid e; u) = P(y_x; u) = P(y \mid x; u)$ and $\mathrm{PC}(u) = P(y \mid x; u)$ under
   `IsDistConsistent` (with separation counterexamples showing both `IsDistConsistent` and
   `IsIndepCounterfactualNoise` are essential), and Markovian `DiscoSCM`s and `TwoVarDiscoSCM`s
   satisfy both identities unconditionally.

## Source correspondence

- `main.tex` (`\label{def:semantics_new}`,
  `\label{eq:def:l3-semantics_new}`, `\label{eq:def:l2-semantics_new}`,
  `\label{eq:def:l1-semantics_new}`, lines 611–638):
  `discoLayer2Valuation_eq_discoLayer1Valuation_intervene`,
  `discoLayer2Valuation_empty_eq_discoLayer1Valuation`,
  `discoLayer3Valuation_fin_one_eq_discoLayer2Valuation`, and probability mass bounds.
- `main.tex` (`\label{thm:relation_l12}`, lines 641–663):
  `discoPopLayer1Valuation_eq_scmAssociationalValuation`,
  `discoLayer2Valuation_eq_sum_toSCM_potentialOutcome`,
  `discoPopLayer2Valuation_eq_scmInterventionalValuation`,
  `discoPopLayer2Valuation_self_eq_scmInterventionalValuation`.
- `main.tex` (`\label{thm:relation_l3}`, lines 687–698):
  `discoPopLayer3Valuation_eq_scmCounterfactualValuation_of_unitDeterministic`,
  `discoPopLayer3Valuation_eq_of_dirac_noise`, `discoPopLayer3Valuation_eq_of_diagonal_noise`.
- `main.tex` (`\label{algo:population}`, `\label{eq:population}`,
  `\label{asmp:indep}`, `\label{lemma:unit_indep}`, lines 707–754):
  `condProb_counterfactual_given_evidence_unit_eq_discoLayer2Valuation`,
  `condProb_counterfactual_given_unit_eq_discoLayer2Valuation`,
  `condProb_counterfactual_given_evidence_unit_eq`,
  `condProb_counterfactual_given_evidence_unit_eq_of_isProbDist`,
  `popCounterfactualCondProb_eq_sum_abduction`,
  `popCounterfactualCondProb_eq_sum_abduction_of_isProbDist`.
- `main.tex` (`\label{thm:layer12e}`, `\label{lemma:pc}`,
  lines 814–844):
  `indivCounterfactualCondProb_eq_layer2_and_condFactual`,
  `indivCounterfactualCondProb_eq_layer2_and_condFactual_of_isProbDist`,
  `probConsistency_eq_condFactual_of_indivValuations`,
  `probConsistency_eq_condFactual_of_indivValuations_of_isProbDist`,
  `exists_sharedNoise_discoSCM_not_isDistConsistent_and_indivLayerValuations_ne`,
  `exists_diagonalNoise_discoSCM_not_indep_and_indivLayerValuations_ne`,
  `DiscoSCM.isDistConsistent_of_markovian`, `DiscoSCM.indivLayerValuations_eq`,
  `DiscoSCM.indivLayerValuations_eq_of_isProbDist`, `DiscoSCM.probConsistency_eq_condFactual`,
  `DiscoSCM.probConsistency_eq_condFactual_of_isProbDist`,
  `TwoVarDiscoSCM.indivLayerValuations_eq`,
  `TwoVarDiscoSCM.indivLayerValuations_eq_of_isProbDist`,
  `TwoVarDiscoSCM.probConsistency_eq_condProb_and_condFactual`,
  `TwoVarDiscoSCM.probConsistency_eq_condProb_and_condFactual_of_isProbDist`.
-/

namespace Papers.arxiv_2401_15911

open ProbabilityTheory
open scoped BigOperators

universe u

public section

/-! ### Hierarchy Specialization and Probability Bounds for `DiscoSCM` Valuations -/

section ValuationProperties

variable {ι : Type*} {Val : ι → Type*} {U E : Type*}

/-- Individual interventional valuation under $\mathrm{do}(X = x)$ coincides with the individual
associational valuation of the intervened submodel `M.intervene X x`. -/
theorem discoLayer2Valuation_eq_discoLayer1Valuation_intervene
    (M : DiscoSCM ι Val U E) [Fintype E] (P_E_cf : E → ℝ) (X : Set ι) (x : ∀ i, Val i) (u : U)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoLayer2Valuation M P_E_cf X x u obs =
      discoLayer1Valuation (M.intervene X x) P_E_cf u obs := by
  rw [discoLayer2Valuation_def, discoLayer1Valuation_def]
  simp_rw [DiscoSCM.counterfactualOutcome_def]

/-- Under the empty intervention $\emptyset$, `discoLayer2Valuation` reduces to
`discoLayer1Valuation`. -/
@[simp, grind =] theorem discoLayer2Valuation_empty_eq_discoLayer1Valuation
    (M : DiscoSCM ι Val U E) [Fintype E] (P_E : E → ℝ) (x : ∀ i, Val i) (u : U)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoLayer2Valuation M P_E ∅ x u obs = discoLayer1Valuation M P_E u obs := by
  rw [discoLayer2Valuation_def, discoLayer1Valuation_def]
  congr 1; ext e; simp [DiscoSCM.emptyInterventionOutcome_def]

/-- Population interventional valuation under the empty intervention $\emptyset$ reduces to
`discoPopLayer1Valuation`. -/
@[simp, grind =] theorem discoPopLayer2Valuation_empty_eq_discoPopLayer1Valuation
    (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E] (P_U : U → ℝ) (P_E : E → ℝ)
    (x : ∀ i, Val i) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer2Valuation M P_U P_E ∅ x obs = discoPopLayer1Valuation M P_U P_E obs := by
  rw [discoPopLayer2Valuation_def, discoPopLayer1Valuation_def]; simp

/-- For a single counterfactual world (`Fin 1`), `discoLayer3Valuation` reduces to
`discoLayer2Valuation` under the induced marginal noise distribution `e ↦ P_cf (fun _ ↦ e)`. -/
theorem discoLayer3Valuation_fin_one_eq_discoLayer2Valuation
    (M : DiscoSCM ι Val U E) [Fintype E] (P_cf : (Fin 1 → E) → ℝ) (X : Fin 1 → Set ι)
    (x : Fin 1 → ∀ i, Val i) (u : U) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoLayer3Valuation M P_cf X x u (fun v ↦ obs (v 0)) =
      discoLayer2Valuation M (fun e ↦ P_cf (fun _ ↦ e)) (X 0) (x 0) u obs := by
  rw [discoLayer3Valuation_def, discoLayer2Valuation_def, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) E) _ _ fun e_vec ↦ ?_
  have heq : e_vec = fun _ : Fin 1 ↦ e_vec 0 :=
    funext fun r ↦ congrArg e_vec (Subsingleton.elim r 0)
  have hfun : Equiv.funUnique (Fin 1) E e_vec = e_vec 0 := rfl
  rw [hfun]; conv_lhs => rw [heq]

/-- Population counterfactual valuation over a single world (`Fin 1`) reduces to
`discoPopLayer2Valuation`. -/
theorem discoPopLayer3Valuation_fin_one_eq_discoPopLayer2Valuation
    (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E] (P_U : U → ℝ) (P_cf : (Fin 1 → E) → ℝ)
    (X : Fin 1 → Set ι) (x : Fin 1 → ∀ i, Val i) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer3Valuation M P_U P_cf X x (fun v ↦ obs (v 0)) =
      discoPopLayer2Valuation M P_U (fun e ↦ P_cf (fun _ ↦ e)) (X 0) (x 0) obs := by
  rw [discoPopLayer3Valuation_def, discoPopLayer2Valuation_def]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [discoLayer3Valuation_fin_one_eq_discoLayer2Valuation]

/-- Nonnegativity of `discoLayer1Valuation` under nonnegative noise weights. -/
theorem discoLayer1Valuation_nonneg (M : DiscoSCM ι Val U E) [Fintype E] {P_E : E → ℝ}
    (hP : ∀ e, 0 ≤ P_E e) (u : U) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    0 ≤ discoLayer1Valuation M P_E u obs := by
  rw [discoLayer1Valuation_def]; exact Finset.sum_nonneg fun e _ ↦ hP e

/-- Nonnegativity of `discoLayer2Valuation` under nonnegative counterfactual noise weights. -/
theorem discoLayer2Valuation_nonneg (M : DiscoSCM ι Val U E) [Fintype E] {P_E_cf : E → ℝ}
    (hP : ∀ e, 0 ≤ P_E_cf e) (X : Set ι) (x : ∀ i, Val i) (u : U)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    0 ≤ discoLayer2Valuation M P_E_cf X x u obs := by
  rw [discoLayer2Valuation_def]; exact Finset.sum_nonneg fun e _ ↦ hP e

/-- Nonnegativity of `discoLayer3Valuation` under nonnegative counterfactual noise weights. -/
theorem discoLayer3Valuation_nonneg (M : DiscoSCM ι Val U E) [Fintype E] {k : ℕ}
    {P_cf : (Fin k → E) → ℝ} (hP : ∀ e_vec, 0 ≤ P_cf e_vec) (X : Fin k → Set ι)
    (x : Fin k → ∀ i, Val i) (u : U) (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    0 ≤ discoLayer3Valuation M P_cf X x u obs := by
  rw [discoLayer3Valuation_def]; exact Finset.sum_nonneg fun e_vec _ ↦ hP e_vec

/-- Normalization of `discoLayer1Valuation` on the trivial observation `fun _ ↦ True`. -/
theorem discoLayer1Valuation_true (M : DiscoSCM ι Val U E) [Fintype E] {P_E : E → ℝ}
    (hP : IsProbDist P_E) (u : U) : discoLayer1Valuation M P_E u (fun _ ↦ True) = 1 := by
  rw [discoLayer1Valuation_def]; simp [hP.sum_eq_one]

/-- Normalization of `discoLayer2Valuation` on the trivial observation `fun _ ↦ True`. -/
theorem discoLayer2Valuation_true (M : DiscoSCM ι Val U E) [Fintype E] {P_E_cf : E → ℝ}
    (hP : IsProbDist P_E_cf) (X : Set ι) (x : ∀ i, Val i) (u : U) :
    discoLayer2Valuation M P_E_cf X x u (fun _ ↦ True) = 1 := by
  rw [discoLayer2Valuation_def]; simp [hP.sum_eq_one]

/-- Normalization of `discoLayer3Valuation` on the trivial observation `fun _ ↦ True`. -/
theorem discoLayer3Valuation_true (M : DiscoSCM ι Val U E) [Fintype E] {k : ℕ}
    {P_cf : (Fin k → E) → ℝ} (hP : IsProbDist P_cf) (X : Fin k → Set ι)
    (x : Fin k → ∀ i, Val i) (u : U) : discoLayer3Valuation M P_cf X x u (fun _ ↦ True) = 1 := by
  rw [discoLayer3Valuation_def]; simp [hP.sum_eq_one]

/-- Upper bound `discoLayer1Valuation M P_E u obs ≤ 1` for a probability distribution `P_E`. -/
theorem discoLayer1Valuation_le_one (M : DiscoSCM ι Val U E) [Fintype E] {P_E : E → ℝ}
    (hP : IsProbDist P_E) (u : U) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoLayer1Valuation M P_E u obs ≤ 1 := by
  rw [discoLayer1Valuation_def, ← hP.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hP.nonneg e

/-- Upper bound `discoLayer2Valuation M P_E_cf X x u obs ≤ 1` for a probability distribution
`P_E_cf`. -/
theorem discoLayer2Valuation_le_one (M : DiscoSCM ι Val U E) [Fintype E] {P_E_cf : E → ℝ}
    (hP : IsProbDist P_E_cf) (X : Set ι) (x : ∀ i, Val i) (u : U)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoLayer2Valuation M P_E_cf X x u obs ≤ 1 := by
  rw [discoLayer2Valuation_def, ← hP.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hP.nonneg e

/-- Upper bound `discoLayer3Valuation M P_cf X x u obs ≤ 1` for a probability distribution
`P_cf`. -/
theorem discoLayer3Valuation_le_one (M : DiscoSCM ι Val U E) [Fintype E] {k : ℕ}
    {P_cf : (Fin k → E) → ℝ} (hP : IsProbDist P_cf) (X : Fin k → Set ι)
    (x : Fin k → ∀ i, Val i) (u : U) (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    discoLayer3Valuation M P_cf X x u obs ≤ 1 := by
  rw [discoLayer3Valuation_def, ← hP.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hP.nonneg v

/-- Nonnegativity of `discoPopLayer1Valuation` under nonnegative unit and noise weights. -/
theorem discoPopLayer1Valuation_nonneg (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {P_U : U → ℝ} {P_E : E → ℝ} (hU : ∀ u, 0 ≤ P_U u) (hE : ∀ e, 0 ≤ P_E e)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    0 ≤ discoPopLayer1Valuation M P_U P_E obs := by
  rw [discoPopLayer1Valuation_def]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hU u) (discoLayer1Valuation_nonneg M hE u obs)

/-- Nonnegativity of `discoPopLayer2Valuation` under nonnegative unit and noise weights. -/
theorem discoPopLayer2Valuation_nonneg (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {P_U : U → ℝ} {P_E_cf : E → ℝ} (hU : ∀ u, 0 ≤ P_U u) (hE : ∀ e, 0 ≤ P_E_cf e)
    (X : Set ι) (x : ∀ i, Val i) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    0 ≤ discoPopLayer2Valuation M P_U P_E_cf X x obs := by
  rw [discoPopLayer2Valuation_def]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hU u) (discoLayer2Valuation_nonneg M hE X x u obs)

/-- Nonnegativity of `discoPopLayer3Valuation` under nonnegative unit and noise weights. -/
theorem discoPopLayer3Valuation_nonneg (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {k : ℕ} {P_U : U → ℝ} {P_cf : (Fin k → E) → ℝ} (hU : ∀ u, 0 ≤ P_U u)
    (hE : ∀ e_vec, 0 ≤ P_cf e_vec) (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    0 ≤ discoPopLayer3Valuation M P_U P_cf X x obs := by
  rw [discoPopLayer3Valuation_def]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hU u) (discoLayer3Valuation_nonneg M hE X x u obs)

/-- Normalization of `discoPopLayer1Valuation` on `fun _ ↦ True`. -/
theorem discoPopLayer1Valuation_true (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {P_U : U → ℝ} {P_E : E → ℝ} (hU : IsProbDist P_U) (hE : IsProbDist P_E) :
    discoPopLayer1Valuation M P_U P_E (fun _ ↦ True) = 1 := by
  rw [discoPopLayer1Valuation_def]; simp [discoLayer1Valuation_true M hE, hU.sum_eq_one]

/-- Normalization of `discoPopLayer2Valuation` on `fun _ ↦ True`. -/
theorem discoPopLayer2Valuation_true (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {P_U : U → ℝ} {P_E_cf : E → ℝ} (hU : IsProbDist P_U) (hE : IsProbDist P_E_cf)
    (X : Set ι) (x : ∀ i, Val i) :
    discoPopLayer2Valuation M P_U P_E_cf X x (fun _ ↦ True) = 1 := by
  rw [discoPopLayer2Valuation_def]; simp [discoLayer2Valuation_true M hE, hU.sum_eq_one]

/-- Normalization of `discoPopLayer3Valuation` on `fun _ ↦ True`. -/
theorem discoPopLayer3Valuation_true (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {k : ℕ} {P_U : U → ℝ} {P_cf : (Fin k → E) → ℝ} (hU : IsProbDist P_U) (hE : IsProbDist P_cf)
    (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i) :
    discoPopLayer3Valuation M P_U P_cf X x (fun _ ↦ True) = 1 := by
  rw [discoPopLayer3Valuation_def]; simp [discoLayer3Valuation_true M hE, hU.sum_eq_one]

/-- Upper bound `discoPopLayer1Valuation M P_U P_E obs ≤ 1` for probability distributions. -/
theorem discoPopLayer1Valuation_le_one (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {P_U : U → ℝ} {P_E : E → ℝ} (hU : IsProbDist P_U) (hE : IsProbDist P_E)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer1Valuation M P_U P_E obs ≤ 1 := by
  rw [discoPopLayer1Valuation_def, ← hU.sum_eq_one]
  exact Finset.sum_le_sum fun u _ ↦
    mul_le_of_le_one_right (hU.nonneg u) (discoLayer1Valuation_le_one M hE u obs)

/-- Upper bound `discoPopLayer2Valuation M P_U P_E_cf X x obs ≤ 1`. -/
theorem discoPopLayer2Valuation_le_one (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {P_U : U → ℝ} {P_E_cf : E → ℝ} (hU : IsProbDist P_U) (hE : IsProbDist P_E_cf)
    (X : Set ι) (x : ∀ i, Val i) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer2Valuation M P_U P_E_cf X x obs ≤ 1 := by
  rw [discoPopLayer2Valuation_def, ← hU.sum_eq_one]
  exact Finset.sum_le_sum fun u _ ↦
    mul_le_of_le_one_right (hU.nonneg u) (discoLayer2Valuation_le_one M hE X x u obs)

/-- Upper bound `discoPopLayer3Valuation M P_U P_cf X x obs ≤ 1` for probability distributions. -/
theorem discoPopLayer3Valuation_le_one (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    {k : ℕ} {P_U : U → ℝ} {P_cf : (Fin k → E) → ℝ} (hU : IsProbDist P_U) (hE : IsProbDist P_cf)
    (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer3Valuation M P_U P_cf X x obs ≤ 1 := by
  rw [discoPopLayer3Valuation_def, ← hU.sum_eq_one]
  exact Finset.sum_le_sum fun u _ ↦
    mul_le_of_le_one_right (hU.nonneg u) (discoLayer3Valuation_le_one M hE X x u obs)

/-! ### Equivalence of Associational and Interventional Valuations with `RecursiveSCM` -/

/-- Population associational valuation in any `DiscoSCM` coincides with
`scmAssociationalValuation` on the corresponding `M.toSCM` under the product exogenous
distribution `(u, e) ↦ P_U u * P_E e`. -/
theorem discoPopLayer1Valuation_eq_scmAssociationalValuation
    (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    (P_U : U → ℝ) (P_E : E → ℝ) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer1Valuation M P_U P_E obs =
      scmAssociationalValuation M.toSCM (fun ue ↦ P_U ue.1 * P_E ue.2) obs := by
  rw [discoPopLayer1Valuation_def, scmAssociationalValuation_def, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [discoLayer1Valuation_def, Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [M.toSCM_sol]; split_ifs <;> ring

/-- Unit-level interventional valuation identity: whenever counterfactual noise `P_E_cf` has the
same distribution as factual noise `P_E`, `discoLayer2Valuation` at unit `u` equals the factual
noise mass of potential outcomes of `M.toSCM` satisfying `obs`. -/
theorem discoLayer2Valuation_eq_sum_toSCM_potentialOutcome
    (M : DiscoSCM ι Val U E) [Fintype E] {P_E_cf P_E : E → ℝ}
    (hE : ∀ e, P_E_cf e = P_E e) (X : Set ι) (x : ∀ i, Val i) (u : U)
    (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoLayer2Valuation M P_E_cf X x u obs =
      ∑ e ∈ Finset.univ.filter (fun e ↦ obs ((M.toSCM).potentialOutcome X x (u, e))), P_E e := by
  rw [discoLayer2Valuation_def, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [M.toSCM_potentialOutcome, hE e]

/-- Population interventional valuation in any `DiscoSCM` coincides with
`scmInterventionalValuation` on `M.toSCM` whenever counterfactual noise `P_E_cf` has the same
marginal distribution as factual noise `P_E`. -/
theorem discoPopLayer2Valuation_eq_scmInterventionalValuation
    (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E]
    (P_U : U → ℝ) {P_E_cf P_E : E → ℝ} (hE : ∀ e, P_E_cf e = P_E e)
    (X : Set ι) (x : ∀ i, Val i) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer2Valuation M P_U P_E_cf X x obs =
      scmInterventionalValuation M.toSCM (fun ue ↦ P_U ue.1 * P_E ue.2) X x obs := by
  rw [discoPopLayer2Valuation_def, scmInterventionalValuation_def, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [discoLayer2Valuation_eq_sum_toSCM_potentialOutcome M hE X x u obs, Finset.sum_filter,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring

/-- Specialization of `discoPopLayer2Valuation_eq_scmInterventionalValuation` when `P_E_cf = P_E`
definitionally. -/
theorem discoPopLayer2Valuation_self_eq_scmInterventionalValuation
    (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E] (P_U : U → ℝ) (P_E : E → ℝ) (X : Set ι)
    (x : ∀ i, Val i) (obs : (∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer2Valuation M P_U P_E X x obs =
      scmInterventionalValuation M.toSCM (fun ue ↦ P_U ue.1 * P_E ue.2) X x obs :=
  discoPopLayer2Valuation_eq_scmInterventionalValuation M P_U (fun _ ↦ rfl) X x obs

/-! ### Equivalence of Counterfactual Valuations Under Unit-Determined Outcomes -/

/-- Population counterfactual valuation in `M` coincides with `scmCounterfactualValuation` on
`M.toSCM` whenever counterfactual world marginals match `P_E` and counterfactual outcomes depend
only on unit selection across the support of `P_E`. -/
theorem discoPopLayer3Valuation_eq_scmCounterfactualValuation_of_unitDeterministic
    (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E] [DecidableEq E] {k : ℕ}
    (P_U : U → ℝ) {P_E : E → ℝ} (hP_E : IsProbDist P_E) {P_cf : (Fin k → E) → ℝ}
    (hP_cf : IsProbDist P_cf) {X : Fin k → Set ι} {x : Fin k → ∀ i, Val i}
    (hmarg : ∀ (r : Fin k) (e : E),
      (∑ e_vec ∈ Finset.univ.filter (fun v : Fin k → E ↦ v r = e), P_cf e_vec) = P_E e)
    (hdet : ∀ (r : Fin k) (u : U), P_U u ≠ 0 → ∀ e₁ e₂ : E, P_E e₁ ≠ 0 → P_E e₂ ≠ 0 →
      M.counterfactualOutcome (X r) (x r) u e₁ = M.counterfactualOutcome (X r) (x r) u e₂)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer3Valuation M P_U P_cf X x obs =
      scmCounterfactualValuation M.toSCM (fun ue ↦ P_U ue.1 * P_E ue.2) X x obs := by
  obtain ⟨e₀, he₀_pos⟩ := hP_E.exists_pos
  have he₀ : P_E e₀ ≠ 0 := ne_of_gt he₀_pos
  rw [discoPopLayer3Valuation_def, scmCounterfactualValuation_def, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hPu : P_U u = 0
  · simp [hPu]
  · have hlhs : discoLayer3Valuation M P_cf X x u obs =
        if obs (fun r ↦ M.counterfactualOutcome (X r) (x r) u e₀) then 1 else 0 := by
      rw [discoLayer3Valuation_def, Finset.sum_filter]
      trans ∑ e_vec : Fin k → E,
        if obs (fun r ↦ M.counterfactualOutcome (X r) (x r) u e₀) then P_cf e_vec else 0
      · refine Finset.sum_congr rfl fun e_vec _ ↦ ?_
        by_cases hvec : P_cf e_vec = 0
        · simp [hvec]
        · have hvec_pos : 0 < P_cf e_vec := lt_of_le_of_ne (hP_cf.nonneg e_vec) (Ne.symm hvec)
          have hprof : (fun r ↦ M.counterfactualOutcome (X r) (x r) u (e_vec r)) =
              (fun r ↦ M.counterfactualOutcome (X r) (x r) u e₀) := funext fun r ↦ by
            have hle : P_cf e_vec ≤ P_E (e_vec r) := by
              rw [← hmarg r (e_vec r)]
              exact Finset.single_le_sum (fun v _ ↦ hP_cf.nonneg v) (by simp)
            exact hdet r u hPu (e_vec r) e₀ (ne_of_gt (lt_of_lt_of_le hvec_pos hle)) he₀
          rw [hprof]
      · split_ifs <;> simp [hP_cf.sum_eq_one]
    rw [hlhs]; symm
    trans ∑ e : E,
      if obs (fun r ↦ M.counterfactualOutcome (X r) (x r) u e₀) then P_U u * P_E e else 0
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : P_E e = 0
      · simp [he]
      · have hprof : (fun r ↦ (M.toSCM).potentialOutcome (X r) (x r) (u, e)) =
            (fun r ↦ M.counterfactualOutcome (X r) (x r) u e₀) := by
          funext r; rw [M.toSCM_potentialOutcome]; exact hdet r u hPu e e₀ he he₀
        rw [hprof]
    · split_ifs
      · rw [← Finset.mul_sum, hP_E.sum_eq_one, mul_one]
      · simp

/-- When noise is concentrated at a Dirac point mass `e₀` across factual and counterfactual
worlds, `discoPopLayer3Valuation` coincides with `scmCounterfactualValuation` for every
`DiscoSCM`. -/
theorem discoPopLayer3Valuation_eq_of_dirac_noise
    (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E] [DecidableEq E] {k : ℕ}
    (P_U : U → ℝ) (e₀ : E) (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer3Valuation M P_U (Pi.single (fun _ : Fin k ↦ e₀) 1) X x obs =
      scmCounterfactualValuation M.toSCM
        (fun ue ↦ P_U ue.1 * (Pi.single e₀ 1 : E → ℝ) ue.2) X x obs := by
  refine discoPopLayer3Valuation_eq_scmCounterfactualValuation_of_unitDeterministic
    M P_U (isProbDist_pi_single e₀) (isProbDist_pi_single (fun _ : Fin k ↦ e₀)) ?_ ?_ obs
  · intro r e; rw [Finset.sum_filter, Finset.sum_eq_single (fun _ : Fin k ↦ e₀)]
    · rcases eq_or_ne e₀ e with rfl | h <;> simp [*]
    · intro v _ hv; simp [Pi.single_eq_of_ne hv]
    · simp
  · intro r u _ e₁ e₂ he₁ he₂
    have h₁ : e₁ = e₀ := by by_contra hne; exact he₁ (Pi.single_eq_of_ne hne 1)
    have h₂ : e₂ = e₀ := by by_contra hne; exact he₂ (Pi.single_eq_of_ne hne 1)
    rw [h₁, h₂]

/-- When all counterfactual worlds (`0 < k`) share the identical noise realization as the factual
world ($\mathbf{E}(\mathbf{x}_r) = \mathbf{E}$), `discoPopLayer3Valuation` coincides with
`scmCounterfactualValuation` for every `DiscoSCM` and noise distribution `P_E`. -/
theorem discoPopLayer3Valuation_eq_of_diagonal_noise
    (M : DiscoSCM ι Val U E) [Fintype U] [Fintype E] [DecidableEq E] {k : ℕ} (hk : 0 < k)
    (P_U : U → ℝ) (P_E : E → ℝ) (X : Fin k → Set ι) (x : Fin k → ∀ i, Val i)
    (obs : (Fin k → ∀ i, Val i) → Prop) [DecidablePred obs] :
    discoPopLayer3Valuation M P_U
        (fun v : Fin k → E ↦
          if ∀ r : Fin k, v r = v ⟨0, hk⟩ then P_E (v ⟨0, hk⟩) else 0) X x obs =
      scmCounterfactualValuation M.toSCM (fun ue ↦ P_U ue.1 * P_E ue.2) X x obs := by
  rw [discoPopLayer3Valuation_def, scmCounterfactualValuation_def, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [discoLayer3Valuation_def, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin k → E ↦ v ⟨0, hk⟩)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single (fun _ : Fin k ↦ e)]
  · simp only [M.toSCM_potentialOutcome]
    by_cases hobs : obs (fun r ↦ M.counterfactualOutcome (X r) (x r) u e) <;> simp [hobs]
  · intro e_vec hmem hne; rw [Finset.mem_filter] at hmem
    have hnot : ¬ ∀ r : Fin k, e_vec r = e_vec ⟨0, hk⟩ := fun hall ↦
      hne (funext fun r ↦ (hall r).trans hmem.2)
    simp [hnot]
  · intro hmem; exact False.elim (hmem (by simp))

end ValuationProperties

/-! ### Unit Conditional Independence, Population Abduction, and Individual Valuations -/

section AbductionAndIndividualValuations

variable {ι : Type*} {Val : ι → Type*} {U E : Type*}

private theorem discreteProb_discoJointPMF_slice [Fintype U] [Fintype E]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (A_cf B_fact : U → E → Prop)
    [∀ u, DecidablePred (A_cf u)] [∀ u, DecidablePred (B_fact u)] (u : U) :
    discreteProb (discoJointPMF P_U P_noise)
        (fun ω ↦ A_cf ω.1 ω.2.2 ∧ B_fact ω.1 ω.2.1 ∧ ω.1 = u) =
      P_U u * ((∑ e ∈ Finset.univ.filter (B_fact u), P_E e) *
        (∑ e_cf ∈ Finset.univ.filter (A_cf u), P_E e_cf)) := by
  classical
  rw [isIndepCounterfactualNoise_iff] at hindep
  rw [discreteProb_def, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type]
    simp only [discoJointPMF_apply, hindep, and_true, Finset.sum_filter]
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun e_cf _ ↦ ?_
    by_cases ha : A_cf u e_cf <;> by_cases hb : B_fact u e <;> simp [ha, hb]
  · intro u' _ hu'; simp [hu']
  · simp

/-- Joint probability mass of factual evidence `ev` and unit `ω.1 = u` under
`IsIndepCounterfactualNoise` and normalized `P_E`. -/
theorem discreteProb_evidence_and_unit_eq [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (hsum : ∑ e : E, P_E e = 1)
    (ev : (∀ i, Val i) → Prop) [DecidablePred ev] (u : U) :
    discreteProb (discoJointPMF P_U P_noise) (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) =
      P_U u * discoLayer1Valuation M P_E u ev := by
  have h := discreteProb_discoJointPMF_slice P_U hindep (fun _ _ ↦ True)
    (fun u' e ↦ ev (M.sol u' e)) u
  simp only [true_and, Finset.filter_true, hsum, mul_one] at h; rw [h, discoLayer1Valuation_def]

/-- Marginal probability mass of unit `ω.1 = u` under `discoJointPMF P_U P_noise` when `P_E` sums
to `1`. -/
theorem discreteProb_unit_eq [Fintype U] [Fintype E]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (hsum : ∑ e : E, P_E e = 1) (u : U) :
    discreteProb (discoJointPMF P_U P_noise) (fun ω ↦ ω.1 = u) = P_U u := by
  simpa [hsum] using discreteProb_discoJointPMF_slice P_U hindep (fun _ _ ↦ True)
    (fun _ _ ↦ True) u

/-- Joint probability mass of counterfactual observation `cf_obs`, factual evidence `ev`, and unit
`ω.1 = u` factors into `P_U u * discoLayer1Valuation ... * discoLayer2Valuation ...` under
`IsIndepCounterfactualNoise`. -/
theorem discreteProb_counterfactual_evidence_unit_eq [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (X : Set ι) (x : ∀ i, Val i)
    (cf_obs ev : (∀ i, Val i) → Prop) [DecidablePred cf_obs] [DecidablePred ev] (u : U) :
    discreteProb (discoJointPMF P_U P_noise)
        (fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2) ∧
          (ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u)) =
      P_U u * (discoLayer1Valuation M P_E u ev * discoLayer2Valuation M P_E X x u cf_obs) := by
  rw [discreteProb_discoJointPMF_slice P_U hindep
    (fun u' e_cf ↦ cf_obs (M.counterfactualOutcome X x u' e_cf))
    (fun u' e ↦ ev (M.sol u' e)) u, discoLayer1Valuation_def, discoLayer2Valuation_def]

/-- Under `IsIndepCounterfactualNoise`, the conditional probability of a counterfactual event
given factual evidence `ev` and unit selection `U = u` equals `discoLayer2Valuation M P_E X x u
cf_obs`. -/
theorem condProb_counterfactual_given_evidence_unit_eq_discoLayer2Valuation
    [Fintype U] [Fintype E] (M : DiscoSCM ι Val U E) (P_U : U → ℝ)
    {P_E : E → ℝ} {P_noise : E × E → ℝ} (hindep : IsIndepCounterfactualNoise P_E P_noise)
    (hsum : ∑ e : E, P_E e = 1) (X : Set ι) (x : ∀ i, Val i) (cf_obs ev : (∀ i, Val i) → Prop)
    [DecidablePred cf_obs] {u : U}
    (hEvU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2))
        (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) = discoLayer2Valuation M P_E X x u cf_obs := by
  classical
  rw [discreteCondProb_eq_div_discreteProb,
    discreteProb_counterfactual_evidence_unit_eq M P_U hindep X x cf_obs ev u,
    discreteProb_evidence_and_unit_eq M P_U hindep hsum ev u]
  rw [discreteProb_evidence_and_unit_eq M P_U hindep hsum ev u] at hEvU
  rw [← mul_assoc]; exact mul_div_cancel_left₀ (discoLayer2Valuation M P_E X x u cf_obs) hEvU

/-- Under `IsIndepCounterfactualNoise`, the conditional probability of a counterfactual event
given unit selection `U = u` alone equals `discoLayer2Valuation M P_E X x u cf_obs`. -/
theorem condProb_counterfactual_given_unit_eq_discoLayer2Valuation
    [Fintype U] [Fintype E] (M : DiscoSCM ι Val U E) (P_U : U → ℝ)
    {P_E : E → ℝ} {P_noise : E × E → ℝ} (hindep : IsIndepCounterfactualNoise P_E P_noise)
    (hsum : ∑ e : E, P_E e = 1) (X : Set ι) (x : ∀ i, Val i) (cf_obs : (∀ i, Val i) → Prop)
    [DecidablePred cf_obs] {u : U} (hPu : P_U u ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2)) (fun ω ↦ ω.1 = u) =
      discoLayer2Valuation M P_E X x u cf_obs := by
  have h := discreteProb_discoJointPMF_slice P_U hindep
    (fun u' e_cf ↦ cf_obs (M.counterfactualOutcome X x u' e_cf)) (fun _ _ ↦ True) u
  simp only [true_and, Finset.filter_true, hsum, one_mul] at h
  rw [discreteCondProb_eq_div_discreteProb, h, ← discoLayer2Valuation_def,
    discreteProb_unit_eq P_U hindep hsum u]
  exact mul_div_cancel_left₀ (discoLayer2Valuation M P_E X x u cf_obs) hPu

/-- Unit conditional independence of counterfactual outcomes from factual evidence: given unit
selection `U = u` and `IsIndepCounterfactualNoise`, conditioning further on factual evidence `ev`
leaves the counterfactual probability unchanged (`P(Y^d(x) = y | ev, U = u) = P(Y^d(x) = y |
U = u)`). -/
theorem condProb_counterfactual_given_evidence_unit_eq [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (hsum : ∑ e : E, P_E e = 1)
    (X : Set ι) (x : ∀ i, Val i) (cf_obs ev : (∀ i, Val i) → Prop) {u : U}
    (hEvU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2))
        (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) =
      discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2)) (fun ω ↦ ω.1 = u) := by
  classical
  have hPu : P_U u ≠ 0 :=
    left_ne_zero_of_mul ((discreteProb_evidence_and_unit_eq M P_U hindep hsum ev u) ▸ hEvU)
  rw [condProb_counterfactual_given_evidence_unit_eq_discoLayer2Valuation M P_U hindep hsum X x
      cf_obs ev hEvU,
    condProb_counterfactual_given_unit_eq_discoLayer2Valuation M P_U hindep hsum X x cf_obs hPu]

/-- Unit conditional independence of counterfactual outcomes from factual evidence under
`IsProbDist P_E` and `IsIndepCounterfactualNoise`. -/
theorem condProb_counterfactual_given_evidence_unit_eq_of_isProbDist [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (hPE : IsProbDist P_E)
    (X : Set ι) (x : ∀ i, Val i) (cf_obs ev : (∀ i, Val i) → Prop) {u : U}
    (hEvU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2))
        (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) =
      discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2)) (fun ω ↦ ω.1 = u) :=
  condProb_counterfactual_given_evidence_unit_eq M P_U hindep hPE.sum_eq_one X x cf_obs ev hEvU

/-- Law of total conditional probability over unit selection `U`: for any finite sample space
with unit projection `U_var : Ω → U` and nonnegative weights `P`, conditioning `A` on `B`
decomposes across units `u : U` via unit posterior `P(U = u | B)`. -/
theorem discreteCondProb_eq_sum_unit {Ω : Type*} [Fintype Ω] [Fintype U]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U_var : Ω → U) (A B : Ω → Prop) :
    discreteCondProb P A B = ∑ u : U,
      discreteCondProb P A (fun ω ↦ B ω ∧ U_var ω = u) *
        discreteCondProb P (fun ω ↦ U_var ω = u) B := by
  classical
  rw [discreteCondProb_eq_div_discreteProb, discreteProb_eq_sum_fiber P U_var, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [discreteCondProb_eq_div_discreteProb]
  rw [discreteProb_congr P (A := fun ω ↦ (A ω ∧ B ω) ∧ U_var ω = u)
      (A' := fun ω ↦ A ω ∧ (B ω ∧ U_var ω = u)) (fun _ ↦ and_assoc),
    discreteProb_congr P (A := fun ω ↦ U_var ω = u ∧ B ω)
      (A' := fun ω ↦ B ω ∧ U_var ω = u) (fun _ ↦ and_comm)]
  by_cases hBU : discreteProb P (fun ω ↦ B ω ∧ U_var ω = u) = 0
  · have hABU : discreteProb P (fun ω ↦ A ω ∧ (B ω ∧ U_var ω = u)) = 0 := by
      have hnonneg : 0 ≤ discreteProb P (fun ω ↦ A ω ∧ (B ω ∧ U_var ω = u)) := by
        rw [discreteProb_def]; exact Finset.sum_nonneg fun ω _ ↦ hP ω
      have hle : discreteProb P (fun ω ↦ A ω ∧ (B ω ∧ U_var ω = u)) ≤
          discreteProb P (fun ω ↦ B ω ∧ U_var ω = u) := by
        rw [discreteProb_def, discreteProb_def]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ ↦ hP ω
        intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact hω.2
      linarith
    simp [hBU, hABU]
  · rw [div_mul_div_cancel₀ hBU]

/-- Population-level counterfactual valuation formula (abduction-valuation-reduction): under
`IsIndepCounterfactualNoise` and normalized `P_E`, the trace-conditioned counterfactual
probability `P(Y^d(x) ∈ cf_obs | ev)` equals the sum over units `u : U` of the individual
interventional valuation `discoLayer2Valuation M P_E X x u cf_obs` weighted by the unit posterior
`P(U = u | ev)`. -/
theorem popCounterfactualCondProb_eq_sum_abduction [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (hsum : ∑ e : E, P_E e = 1)
    (X : Set ι) (x : ∀ i, Val i) (cf_obs ev : (∀ i, Val i) → Prop) [DecidablePred cf_obs] :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2)) (fun ω ↦ ev (M.sol ω.1 ω.2.1)) =
      ∑ u : U, discoLayer2Valuation M P_E X x u cf_obs *
        discreteCondProb (discoJointPMF P_U P_noise)
          (fun ω ↦ ω.1 = u) (fun ω ↦ ev (M.sol ω.1 ω.2.1)) := by
  classical
  rw [discreteCondProb_eq_div_discreteProb,
    discreteProb_eq_sum_fiber (discoJointPMF P_U P_noise) (fun ω ↦ ω.1), Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [discreteProb_congr (discoJointPMF P_U P_noise)
      (A := fun ω ↦ (cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2) ∧
        ev (M.sol ω.1 ω.2.1)) ∧ ω.1 = u)
      (A' := fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2) ∧
        (ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u)) (fun _ ↦ and_assoc),
    discreteProb_counterfactual_evidence_unit_eq M P_U hindep X x cf_obs ev u,
    discreteCondProb_eq_div_discreteProb,
    discreteProb_congr (discoJointPMF P_U P_noise)
      (A := fun ω ↦ ω.1 = u ∧ ev (M.sol ω.1 ω.2.1))
      (A' := fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) (fun _ ↦ and_comm),
    discreteProb_evidence_and_unit_eq M P_U hindep hsum ev u]; ring

/-- Population-level counterfactual valuation formula (abduction-valuation-reduction) under
`IsProbDist P_E` and `IsIndepCounterfactualNoise`. -/
theorem popCounterfactualCondProb_eq_sum_abduction_of_isProbDist [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (hPE : IsProbDist P_E)
    (X : Set ι) (x : ∀ i, Val i) (cf_obs ev : (∀ i, Val i) → Prop) [DecidablePred cf_obs] :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ cf_obs (M.counterfactualOutcome X x ω.1 ω.2.2)) (fun ω ↦ ev (M.sol ω.1 ω.2.1)) =
      ∑ u : U, discoLayer2Valuation M P_E X x u cf_obs *
        discreteCondProb (discoJointPMF P_U P_noise)
          (fun ω ↦ ω.1 = u) (fun ω ↦ ev (M.sol ω.1 ω.2.1)) :=
  popCounterfactualCondProb_eq_sum_abduction M P_U hindep hPE.sum_eq_one X x cf_obs ev

/-- Individual-level valuation equivalence for a general `DiscoSCM`: under
`IsIndepCounterfactualNoise`, normalized `P_E`, and `IsDistConsistent`, the evidence-conditioned
counterfactual probability $P(y_x \mid \mathrm{ev}; u)$, the interventional valuation
`discoLayer2Valuation`, and the factual conditional probability $P(y \mid x; u)$ all coincide. -/
theorem indivCounterfactualCondProb_eq_layer2_and_condFactual
    [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (hsum : ∑ e : E, P_E e = 1)
    (x_idx y_idx : ι) [DecidableEq (Val y_idx)]
    (x_cf : Val x_idx → ∀ i, Val i)
    (hdist : IsDistConsistent (discoJointPMF P_U P_noise) (fun ω ↦ ω.1)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun xv ω ↦ M.counterfactualOutcome {x_idx} (x_cf xv) ω.1 ω.2.2 y_idx))
    (ev : (∀ i, Val i) → Prop) {u : U} {x_val : Val x_idx} (y : Val y_idx)
    (hEvU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0)
    (hXU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x_val ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.counterfactualOutcome {x_idx} (x_cf x_val) ω.1 ω.2.2 y_idx = y)
        (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) =
      discoLayer2Valuation M P_E {x_idx} (x_cf x_val) u (fun v ↦ v y_idx = y) ∧
    discoLayer2Valuation M P_E {x_idx} (x_cf x_val) u (fun v ↦ v y_idx = y) =
      discreteCondProb (discoJointPMF P_U P_noise) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx = y)
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x_val ∧ ω.1 = u) := by
  refine ⟨condProb_counterfactual_given_evidence_unit_eq_discoLayer2Valuation M P_U hindep hsum
    {x_idx} (x_cf x_val) (fun v ↦ v y_idx = y) ev hEvU, ?_⟩
  rw [← condProb_counterfactual_given_evidence_unit_eq_discoLayer2Valuation M P_U hindep hsum
    {x_idx} (x_cf x_val) (fun v ↦ v y_idx = y) (fun v ↦ v x_idx = x_val) hXU]
  exact isDistConsistent_iff.mp hdist u x_val y

/-- Individual-level valuation equivalence for a general `DiscoSCM` under `IsProbDist P_E`,
`IsIndepCounterfactualNoise`, and `IsDistConsistent`. -/
theorem indivCounterfactualCondProb_eq_layer2_and_condFactual_of_isProbDist
    [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (hPE : IsProbDist P_E)
    (x_idx y_idx : ι) [DecidableEq (Val y_idx)]
    (x_cf : Val x_idx → ∀ i, Val i)
    (hdist : IsDistConsistent (discoJointPMF P_U P_noise) (fun ω ↦ ω.1)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun xv ω ↦ M.counterfactualOutcome {x_idx} (x_cf xv) ω.1 ω.2.2 y_idx))
    (ev : (∀ i, Val i) → Prop) {u : U} {x_val : Val x_idx} (y : Val y_idx)
    (hEvU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0)
    (hXU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x_val ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.counterfactualOutcome {x_idx} (x_cf x_val) ω.1 ω.2.2 y_idx = y)
        (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) =
      discoLayer2Valuation M P_E {x_idx} (x_cf x_val) u (fun v ↦ v y_idx = y) ∧
    discoLayer2Valuation M P_E {x_idx} (x_cf x_val) u (fun v ↦ v y_idx = y) =
      discreteCondProb (discoJointPMF P_U P_noise) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx = y)
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x_val ∧ ω.1 = u) :=
  indivCounterfactualCondProb_eq_layer2_and_condFactual M P_U hindep hPE.sum_eq_one x_idx y_idx
    x_cf hdist ev y hEvU hXU

/-- Probability of consistency identity $\mathrm{PC}(u) = P(y \mid x; u)$ for a general
`DiscoSCM`: under nonnegative `P_U` and `P_E`, `IsIndepCounterfactualNoise`, normalized `P_E`,
and `IsDistConsistent`, conditioning on $\{X = x, Y = y, U = u\}$ recovers
$P(Y = y \mid X = x, U = u)$. -/
theorem probConsistency_eq_condFactual_of_indivValuations
    [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU_nonneg : ∀ u, 0 ≤ P_U u) (hE_nonneg : ∀ e, 0 ≤ P_E e)
    (hindep : IsIndepCounterfactualNoise P_E P_noise) (hsum : ∑ e : E, P_E e = 1)
    (x_idx y_idx : ι) (x_cf : Val x_idx → ∀ i, Val i)
    (hdist : IsDistConsistent (discoJointPMF P_U P_noise) (fun ω ↦ ω.1)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun xv ω ↦ M.counterfactualOutcome {x_idx} (x_cf xv) ω.1 ω.2.2 y_idx))
    {u : U} {x_val : Val x_idx} {y : Val y_idx}
    (hXYU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x_val ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.counterfactualOutcome {x_idx} (x_cf x_val) ω.1 ω.2.2 y_idx = y)
        (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x_val ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) =
      discreteCondProb (discoJointPMF P_U P_noise) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx = y)
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x_val ∧ ω.1 = u) := by
  classical
  have hP_nonneg : ∀ ω : U × (E × E), 0 ≤ discoJointPMF P_U P_noise ω := fun ω ↦ by
    rw [discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hindep]
    exact mul_nonneg (hU_nonneg ω.1) (mul_nonneg (hE_nonneg ω.2.1) (hE_nonneg ω.2.2))
  have hXU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x_val ∧ ω.1 = u) ≠ 0 := by
    have h0 : 0 ≤ discreteProb (discoJointPMF P_U P_noise)
        (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x_val ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) := by
      rw [discreteProb_def]; exact Finset.sum_nonneg fun ω _ ↦ hP_nonneg ω
    have hle : discreteProb (discoJointPMF P_U P_noise)
          (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x_val ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) ≤
        discreteProb (discoJointPMF P_U P_noise)
          (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x_val ∧ ω.1 = u) := by
      rw [discreteProb_def, discreteProb_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ ↦ hP_nonneg ω
      intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact ⟨hω.1.1, hω.2⟩
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm hXYU)) hle)
  have h := indivCounterfactualCondProb_eq_layer2_and_condFactual M P_U hindep hsum x_idx y_idx
    x_cf hdist (fun v ↦ v x_idx = x_val ∧ v y_idx = y) y hXYU hXU
  exact h.1.trans h.2

/-- Probability of consistency identity $\mathrm{PC}(u) = P(y \mid x; u)$ for a general
`DiscoSCM` under `IsProbDist P_U`, `IsProbDist P_E`, `IsIndepCounterfactualNoise`, and
`IsDistConsistent`. -/
theorem probConsistency_eq_condFactual_of_indivValuations_of_isProbDist
    [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hindep : IsIndepCounterfactualNoise P_E P_noise)
    (x_idx y_idx : ι) (x_cf : Val x_idx → ∀ i, Val i)
    (hdist : IsDistConsistent (discoJointPMF P_U P_noise) (fun ω ↦ ω.1)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun xv ω ↦ M.counterfactualOutcome {x_idx} (x_cf xv) ω.1 ω.2.2 y_idx))
    {u : U} {x_val : Val x_idx} {y : Val y_idx}
    (hXYU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x_val ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.counterfactualOutcome {x_idx} (x_cf x_val) ω.1 ω.2.2 y_idx = y)
        (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x_val ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) =
      discreteCondProb (discoJointPMF P_U P_noise) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx = y)
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x_val ∧ ω.1 = u) :=
  probConsistency_eq_condFactual_of_indivValuations M hU.nonneg hPE.nonneg hindep hPE.sum_eq_one
    x_idx y_idx x_cf hdist hXYU

end AbductionAndIndividualValuations

/-! ### Separation Counterexamples for Distribution-Consistency and Noise Independence -/

/-- Non-redundancy of `IsDistConsistent` in individual-level valuation equivalence and
$\mathrm{PC}(u) = P(y \mid x; u)$: a shared-noise two-variable `DiscoSCM` satisfies `IsProbDist`
and `IsIndepCounterfactualNoise`, yet `IsDistConsistent` fails and the counterfactual valuation
$1 / 2$ differs from the conditional factual probability $1$. -/
theorem exists_sharedNoise_discoSCM_not_isDistConsistent_and_indivLayerValuations_ne :
    ∃ (M : DiscoSCM TwoVar (TwoVar.Val Bool Bool) Unit Bool)
      (P_U : Unit → ℝ) (P_E : Bool → ℝ) (P_noise : Bool × Bool → ℝ),
      IsProbDist P_U ∧ IsProbDist P_E ∧ IsIndepCounterfactualNoise P_E P_noise ∧
      ¬ IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
        (fun ω ↦ M.sol ω.1 ω.2.1 .trt) (fun ω ↦ M.sol ω.1 ω.2.1 .out)
        (fun xv ω ↦
          M.counterfactualOutcome {.trt} (TwoVar.mkVal xv false) ω.1 ω.2.2 .out) ∧
      discoLayer2Valuation M P_E {.trt} (TwoVar.mkVal true false) ()
        (fun v ↦ v .out = true) = 1 / 2 ∧
      discreteCondProb (discoJointPMF P_U P_noise) (fun ω ↦ M.sol ω.1 ω.2.1 .out = true)
        (fun ω ↦ M.sol ω.1 ω.2.1 .trt = true ∧ ω.1 = ()) = 1 ∧
      discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦
          M.counterfactualOutcome {.trt} (TwoVar.mkVal true false) ω.1 ω.2.2 .out = true)
        (fun ω ↦
          (M.sol ω.1 ω.2.1 .trt = true ∧ M.sol ω.1 ω.2.1 .out = true) ∧ ω.1 = ()) = 1 / 2 := by
  let M : DiscoSCM TwoVar (TwoVar.Val Bool Bool) Unit Bool :=
    { parents := fun
        | .trt => ∅
        | .out => {TwoVar.trt}
      hwf := by
        constructor
        have htrt : Acc
            (fun j i : TwoVar ↦
              j ∈ (match i with | .trt => (∅ : Set TwoVar) | .out => {TwoVar.trt}))
            .trt := Acc.intro _ fun _ hj ↦ False.elim hj
        intro i
        cases i with
        | trt => exact htrt
        | out =>
          refine Acc.intro _ fun j hj ↦ ?_
          rcases Set.mem_singleton_iff.mp hj with rfl
          exact htrt
      mech := fun
        | .trt, _, e, _ => e
        | .out, pa, e, _ => pa .trt (Set.mem_singleton TwoVar.trt) && e }
  let P_U : Unit → ℝ := fun _ ↦ 1
  let P_E : Bool → ℝ := fun _ ↦ 1 / 2
  let P_noise : Bool × Bool → ℝ := fun p ↦ P_E p.1 * P_E p.2
  have hsol_trt : ∀ u e, M.sol u e .trt = e := fun u e ↦ by
    rw [DiscoSCM.sol_eq]
  have hsol_out : ∀ u e, M.sol u e .out = e := fun u e ↦ by
    rw [DiscoSCM.sol_eq]
    exact (congrArg (fun z ↦ z && e) (hsol_trt u e)).trans (Bool.and_self e)
  have hcf_out : ∀ xv u e_cf,
      M.counterfactualOutcome {.trt} (TwoVar.mkVal xv false) u e_cf .out = (xv && e_cf) :=
    fun xv u e_cf ↦ by
      have hout : (TwoVar.out : TwoVar) ∉ ({TwoVar.trt} : Set TwoVar) := by simp
      rw [DiscoSCM.counterfactualOutcome_of_notMem _ _ _ _ _ hout]
      have htrt : M.counterfactualOutcome {.trt} (TwoVar.mkVal xv false) u e_cf .trt = xv := by
        simp
      exact congrArg (fun z ↦ z && e_cf) htrt
  have hcond_cf_x :
      discreteCondProb (discoJointPMF P_U P_noise)
          (fun ω ↦
            M.counterfactualOutcome {.trt} (TwoVar.mkVal true false) ω.1 ω.2.2 .out = true)
          (fun ω ↦ M.sol ω.1 ω.2.1 .trt = true ∧ ω.1 = ()) = 1 / 2 := by
    rw [discreteCondProb_def, Finset.sum_filter, Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, discoJointPMF_apply,
      hcf_out, hsol_trt, Bool.true_and, P_U, P_noise, P_E]
    norm_num
  have hcond_y_x :
      discreteCondProb (discoJointPMF P_U P_noise) (fun ω ↦ M.sol ω.1 ω.2.1 .out = true)
          (fun ω ↦ M.sol ω.1 ω.2.1 .trt = true ∧ ω.1 = ()) = 1 := by
    rw [discreteCondProb_def, Finset.sum_filter, Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, discoJointPMF_apply,
      hsol_trt, hsol_out, P_U, P_noise, P_E]
    norm_num
  refine ⟨M, P_U, P_E, P_noise, ?_, ?_, ?_, ?_, ?_, hcond_y_x, ?_⟩
  · exact isProbDist_const_one
  · exact isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by rw [Fintype.sum_bool]; norm_num [P_E]⟩
  · exact isIndepCounterfactualNoise_iff.mpr fun _ _ ↦ rfl
  · intro hdist
    have heq := isDistConsistent_iff.mp hdist () true true
    rw [hcond_cf_x, hcond_y_x] at heq
    norm_num at heq
  · rw [discoLayer2Valuation_def, Finset.sum_filter, Fintype.sum_bool]
    simp only [hcf_out, Bool.true_and, P_E]
    norm_num
  · rw [discreteCondProb_def, Finset.sum_filter, Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, discoJointPMF_apply,
      hcf_out, hsol_trt, hsol_out, Bool.true_and, P_U, P_noise, P_E]
    norm_num

/-- Non-redundancy of `IsIndepCounterfactualNoise` in individual-level valuation equivalence and
$\mathrm{PC}(u) = P(y \mid x; u)$: a two-variable `DiscoSCM` with diagonal factual-counterfactual
noise coupling satisfies `IsProbDist` and `IsDistConsistent`, yet `IsIndepCounterfactualNoise`
fails and $\mathrm{PC}(()) = 1$ differs from $P(Y = \mathrm{true} \mid X = \mathrm{true}, U = ())
= 1 / 2$. -/
theorem exists_diagonalNoise_discoSCM_not_indep_and_indivLayerValuations_ne :
    ∃ (M : DiscoSCM TwoVar (TwoVar.Val Bool Bool) Unit (Bool × Bool))
      (P_U : Unit → ℝ) (P_E : Bool × Bool → ℝ)
      (P_noise : (Bool × Bool) × (Bool × Bool) → ℝ),
      IsProbDist P_U ∧ IsProbDist P_E ∧ ¬ IsIndepCounterfactualNoise P_E P_noise ∧
      IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
        (fun ω ↦ M.sol ω.1 ω.2.1 .trt) (fun ω ↦ M.sol ω.1 ω.2.1 .out)
        (fun xv ω ↦
          M.counterfactualOutcome {.trt} (TwoVar.mkVal xv false) ω.1 ω.2.2 .out) ∧
      discoLayer2Valuation M P_E {.trt} (TwoVar.mkVal true false) ()
        (fun v ↦ v .out = true) = 1 / 2 ∧
      discreteCondProb (discoJointPMF P_U P_noise) (fun ω ↦ M.sol ω.1 ω.2.1 .out = true)
        (fun ω ↦ M.sol ω.1 ω.2.1 .trt = true ∧ ω.1 = ()) = 1 / 2 ∧
      discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦
          M.counterfactualOutcome {.trt} (TwoVar.mkVal true false) ω.1 ω.2.2 .out = true)
        (fun ω ↦
          (M.sol ω.1 ω.2.1 .trt = true ∧ M.sol ω.1 ω.2.1 .out = true) ∧ ω.1 = ()) = 1 := by
  let M : DiscoSCM TwoVar (TwoVar.Val Bool Bool) Unit (Bool × Bool) :=
    DiscoSCM.ofTwoVar (fun (e₁ : Bool) (_ : Unit) ↦ e₁)
      (fun (_ : Bool) (e₂ : Bool) (_ : Unit) ↦ e₂)
  let P_U : Unit → ℝ := fun _ ↦ 1
  let P_E : Bool × Bool → ℝ := fun _ ↦ 1 / 4
  let P_noise : (Bool × Bool) × (Bool × Bool) → ℝ := fun p ↦ if p.2 = p.1 then P_E p.1 else 0
  refine ⟨M, P_U, P_E, P_noise, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isProbDist_const_one
  · refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, P_E]
    norm_num
  · intro hindep
    have heq := isIndepCounterfactualNoise_iff.mp hindep (true, true) (true, false)
    simp only [P_noise, P_E] at heq
    norm_num at heq
  · rw [isDistConsistent_iff]
    intro u x y
    rw [discreteCondProb_eq_div_discreteProb, discreteCondProb_eq_div_discreteProb]
    congr 1
    rw [discreteProb_def, discreteProb_def, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [discoJointPMF_apply, P_noise]
    by_cases hdiag : ω.2.2 = ω.2.1
    · simp only [M, DiscoSCM.counterfactualOutcome_ofTwoVar_out, DiscoSCM.sol_ofTwoVar_out,
        DiscoSCM.sol_ofTwoVar_trt, hdiag, ↓reduceIte]
    · simp [hdiag]
  · rw [discoLayer2Valuation_def, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [M, DiscoSCM.counterfactualOutcome_ofTwoVar_out, Fintype.sum_bool, P_E]
    norm_num
  · rw [discreteCondProb_def, Finset.sum_filter, Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, discoJointPMF_apply,
      M, DiscoSCM.sol_ofTwoVar_trt, DiscoSCM.sol_ofTwoVar_out, P_U, P_noise, P_E,
      Fintype.sum_bool]
    norm_num
  · rw [discreteCondProb_def, Finset.sum_filter, Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, discoJointPMF_apply,
      M, DiscoSCM.counterfactualOutcome_ofTwoVar_out, DiscoSCM.sol_ofTwoVar_trt,
      DiscoSCM.sol_ofTwoVar_out, P_U, P_noise, P_E, Fintype.sum_bool]
    norm_num

/-! ### Unconditional Individual-Level Valuations and PC on Markovian `DiscoSCM`s -/

namespace DiscoSCM

section MarkovianValuations

variable {ι : Type*} {Val : ι → Type*} {U E_rest E_y : Type*}

/-- If `x_idx` is a direct parent of `y_idx` in `M`, well-foundedness of `M.parents` precludes
`y_idx` from being equal to or a causal ancestor of `x_idx`. -/
theorem not_reflTransGen_of_mem_parents {E : Type*} (M : DiscoSCM ι Val U E)
    {x_idx y_idx : ι} (hx : x_idx ∈ M.parents y_idx) :
    ¬ Relation.ReflTransGen (fun j k ↦ j ∈ M.parents k) y_idx x_idx := fun hpath ↦
  (WellFounded.irrefl M.hwf.transGen).irrefl y_idx (Relation.TransGen.tail' hpath hx)

private theorem sol_indep_out_noise (M : DiscoSCM ι Val U (E_rest × E_y)) {y_idx : ι}
    (hmech_rest : ∀ i ≠ y_idx, ∀ pa e₁ e₂ e₂' u,
      M.mech i pa (e₁, e₂) u = M.mech i pa (e₁, e₂') u)
    (u : U) (e₁ : E_rest) (e₂ e₂' : E_y) :
    ∀ i, ¬ Relation.ReflTransGen (fun j k ↦ j ∈ M.parents k) y_idx i →
      M.sol u (e₁, e₂) i = M.sol u (e₁, e₂') i := by
  intro i; induction i using M.hwf.induction with
  | h i ih =>
    intro hnot
    have hi_ne : i ≠ y_idx := fun h ↦ hnot (h ▸ Relation.ReflTransGen.refl)
    rw [M.sol_eq, M.sol_eq]
    have hpa : (fun j (_ : j ∈ M.parents i) ↦ M.sol u (e₁, e₂) j) =
        (fun j (_ : j ∈ M.parents i) ↦ M.sol u (e₁, e₂') j) :=
      funext fun j ↦ funext fun hj ↦ ih j hj fun hpath ↦ hnot (hpath.tail hj)
    rw [hpa]; exact hmech_rest i hi_ne _ e₁ e₂ e₂' u

/-- Distribution-consistency for any multi-variable Markovian `DiscoSCM` whose outcome `y_idx`
has parent set contained in `{x_idx}`, is not equal to or an ancestor of `x_idx`, and is driven by
an independent local exogenous noise component `E_y`. -/
theorem isDistConsistent_of_markovian [Fintype U] [Fintype E_rest] [Fintype E_y]
    (M : DiscoSCM ι Val U (E_rest × E_y)) (P_U : U → ℝ) {P_rest : E_rest → ℝ} {P_y : E_y → ℝ}
    {P_noise : (E_rest × E_y) × (E_rest × E_y) → ℝ}
    (hrest_sum : ∑ e₁ : E_rest, P_rest e₁ = 1) (hy_sum : ∑ e₂ : E_y, P_y e₂ = 1)
    (hindep : IsIndepCounterfactualNoise (fun e ↦ P_rest e.1 * P_y e.2) P_noise)
    {x_idx y_idx : ι}
    (hpa_y : M.parents y_idx ⊆ {x_idx})
    (hno_anc : ¬ Relation.ReflTransGen (fun j k ↦ j ∈ M.parents k) y_idx x_idx)
    (hmech_rest : ∀ i ≠ y_idx, ∀ pa e₁ e₂ e₂' u,
      M.mech i pa (e₁, e₂) u = M.mech i pa (e₁, e₂') u)
    (hmech_y : ∀ pa e₁ e₁' e₂ u, M.mech y_idx pa (e₁, e₂) u = M.mech y_idx pa (e₁', e₂) u)
    (x_cf : Val x_idx → ∀ i, Val i) (hx_cf : ∀ xv, x_cf xv x_idx = xv) :
    IsDistConsistent (discoJointPMF P_U P_noise) (fun ω ↦ ω.1)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun xv ω ↦ M.counterfactualOutcome {x_idx} (x_cf xv) ω.1 ω.2.2 y_idx) := by
  classical
  have hne_rest : Nonempty E_rest := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hrest_sum
  have hne_y : Nonempty E_y := by by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hy_sum
  obtain ⟨e₁₀⟩ := hne_rest; obtain ⟨e₂₀⟩ := hne_y
  have hy_not_mem : y_idx ∉ ({x_idx} : Set ι) := fun h ↦
    hno_anc (Set.mem_singleton_iff.mp h ▸ Relation.ReflTransGen.refl)
  have hsum : ∑ e : E_rest × E_y, P_rest e.1 * P_y e.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, hy_sum, mul_one, hrest_sum]
  rw [isDistConsistent_iff]; intro u xv y
  rw [discreteCondProb_eq_div_discreteProb, discreteCondProb_eq_div_discreteProb]; congr 1
  have hcf_eval : ∀ e₁' e₂', M.counterfactualOutcome {x_idx} (x_cf xv) u (e₁', e₂') y_idx =
      M.mech y_idx (fun j _ ↦ x_cf xv j) (e₁₀, e₂') u := fun e₁' e₂' ↦ by
    rw [M.counterfactualOutcome_of_notMem {x_idx} (x_cf xv) u (e₁', e₂') hy_not_mem]
    have hpa : (fun j (_ : j ∈ M.parents y_idx) ↦
        M.counterfactualOutcome {x_idx} (x_cf xv) u (e₁', e₂') j) = (fun j _ ↦ x_cf xv j) :=
      funext fun j ↦ funext fun hj ↦
        M.counterfactualOutcome_of_mem {x_idx} (x_cf xv) u (e₁', e₂') (hpa_y hj)
    rw [hpa]; exact hmech_y _ e₁' e₁₀ e₂' u
  have hsol_x : ∀ e₁ e₂, M.sol u (e₁, e₂) x_idx = M.sol u (e₁, e₂₀) x_idx := fun e₁ e₂ ↦
    sol_indep_out_noise M hmech_rest u e₁ e₂ e₂₀ x_idx hno_anc
  have hsol_y : ∀ e₁ e₂, M.sol u (e₁, e₂₀) x_idx = xv →
      M.sol u (e₁, e₂) y_idx = M.mech y_idx (fun j _ ↦ x_cf xv j) (e₁₀, e₂) u :=
    fun e₁ e₂ hx ↦ by
      rw [M.sol_eq]
      have hpa : (fun j (_ : j ∈ M.parents y_idx) ↦ M.sol u (e₁, e₂) j) = (fun j _ ↦ x_cf xv j) :=
        funext fun j ↦ funext fun hj ↦ by
          rcases Set.mem_singleton_iff.mp (hpa_y hj) with rfl
          exact (hsol_x e₁ e₂).trans (hx.trans (hx_cf xv).symm)
      rw [hpa]; exact hmech_y _ e₁ e₁₀ e₂ u
  rw [discreteProb_discoJointPMF_slice P_U hindep
      (fun u' e_cf ↦ M.counterfactualOutcome {x_idx} (x_cf xv) u' e_cf y_idx = y)
      (fun u' e ↦ M.sol u' e x_idx = xv) u,
    discreteProb_congr _ (A' := fun ω ↦ True ∧
      (M.sol ω.1 ω.2.1 y_idx = y ∧ M.sol ω.1 ω.2.1 x_idx = xv) ∧ ω.1 = u)
      (fun _ ↦ by simp [and_assoc]),
    discreteProb_discoJointPMF_slice P_U hindep (fun _ _ ↦ True)
      (fun u' e ↦ M.sol u' e y_idx = y ∧ M.sol u' e x_idx = xv) u]
  simp only [Finset.filter_true, hsum, mul_one]; congr 1
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  have hf₁ : (∑ e₁ : E_rest, ∑ e₂ : E_y,
        if M.sol u (e₁, e₂) x_idx = xv then P_rest e₁ * P_y e₂ else 0) =
      ∑ e₁ : E_rest, if M.sol u (e₁, e₂₀) x_idx = xv then P_rest e₁ else 0 := by
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    simp_rw [hsol_x e₁]; by_cases hx : M.sol u (e₁, e₂₀) x_idx = xv <;>
      simp [hx, ← Finset.mul_sum, hy_sum]
  have hf₂ : (∑ e₁' : E_rest, ∑ e₂' : E_y,
        if M.counterfactualOutcome {x_idx} (x_cf xv) u (e₁', e₂') y_idx = y then
          P_rest e₁' * P_y e₂' else 0) =
      ∑ e₂' : E_y,
        if M.mech y_idx (fun j _ ↦ x_cf xv j) (e₁₀, e₂') u = y then P_y e₂' else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₂' _ ↦ ?_
    simp_rw [hcf_eval _ e₂']
    by_cases hy : M.mech y_idx (fun j _ ↦ x_cf xv j) (e₁₀, e₂') u = y <;>
      simp [hy, ← Finset.sum_mul, hrest_sum]
  rw [hf₁, hf₂, Finset.sum_mul]; refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
  simp_rw [hsol_x e₁ e₂]
  by_cases hx : M.sol u (e₁, e₂₀) x_idx = xv
  · simp [hx, hsol_y e₁ e₂ hx]
  · simp [hx]

/-- Unconditional individual-level valuation equivalence on any Markovian multi-variable
`DiscoSCM`: without any external `IsDistConsistent` hypothesis, `P(Y^d(x) = y | ev, U = u)`,
`discoLayer2Valuation`, and `P(Y = y | X = x, U = u)` all coincide. -/
theorem indivLayerValuations_eq [Fintype U] [Fintype E_rest] [Fintype E_y]
    (M : DiscoSCM ι Val U (E_rest × E_y)) (P_U : U → ℝ) {P_rest : E_rest → ℝ} {P_y : E_y → ℝ}
    {P_noise : (E_rest × E_y) × (E_rest × E_y) → ℝ}
    (hrest_sum : ∑ e₁ : E_rest, P_rest e₁ = 1) (hy_sum : ∑ e₂ : E_y, P_y e₂ = 1)
    (hindep : IsIndepCounterfactualNoise (fun e ↦ P_rest e.1 * P_y e.2) P_noise)
    {x_idx y_idx : ι} [DecidableEq (Val y_idx)]
    (hpa_y : M.parents y_idx ⊆ {x_idx})
    (hno_anc : ¬ Relation.ReflTransGen (fun j k ↦ j ∈ M.parents k) y_idx x_idx)
    (hmech_rest : ∀ i ≠ y_idx, ∀ pa e₁ e₂ e₂' u,
      M.mech i pa (e₁, e₂) u = M.mech i pa (e₁, e₂') u)
    (hmech_y : ∀ pa e₁ e₁' e₂ u, M.mech y_idx pa (e₁, e₂) u = M.mech y_idx pa (e₁', e₂) u)
    (x : ∀ i, Val i) (ev : (∀ i, Val i) → Prop) {u : U} (y : Val y_idx)
    (hEvU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0)
    (hXU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.counterfactualOutcome {x_idx} x ω.1 ω.2.2 y_idx = y)
        (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) =
      discoLayer2Valuation M (fun e ↦ P_rest e.1 * P_y e.2) {x_idx} x u (fun v ↦ v y_idx = y) ∧
    discoLayer2Valuation M (fun e ↦ P_rest e.1 * P_y e.2) {x_idx} x u (fun v ↦ v y_idx = y) =
      discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.sol ω.1 ω.2.1 y_idx = y)
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ ω.1 = u) := by
  classical
  have hsum : ∑ e : E_rest × E_y, P_rest e.1 * P_y e.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, hy_sum, mul_one, hrest_sum]
  have hdist := M.isDistConsistent_of_markovian P_U hrest_sum hy_sum hindep hpa_y hno_anc
    hmech_rest hmech_y (Function.update x x_idx) (fun xv ↦ Function.update_self x_idx xv x)
  simpa only [Function.update_eq_self] using indivCounterfactualCondProb_eq_layer2_and_condFactual
    M P_U hindep hsum x_idx y_idx (Function.update x x_idx) hdist ev y hEvU hXU

/-- Unconditional individual-level valuation equivalence on any Markovian multi-variable
`DiscoSCM` under `IsProbDist P_rest` and `IsProbDist P_y`. -/
theorem indivLayerValuations_eq_of_isProbDist [Fintype U] [Fintype E_rest] [Fintype E_y]
    (M : DiscoSCM ι Val U (E_rest × E_y)) (P_U : U → ℝ) {P_rest : E_rest → ℝ} {P_y : E_y → ℝ}
    {P_noise : (E_rest × E_y) × (E_rest × E_y) → ℝ}
    (hrest : IsProbDist P_rest) (hy : IsProbDist P_y)
    (hindep : IsIndepCounterfactualNoise (fun e ↦ P_rest e.1 * P_y e.2) P_noise)
    {x_idx y_idx : ι} [DecidableEq (Val y_idx)]
    (hpa_y : M.parents y_idx ⊆ {x_idx})
    (hno_anc : ¬ Relation.ReflTransGen (fun j k ↦ j ∈ M.parents k) y_idx x_idx)
    (hmech_rest : ∀ i ≠ y_idx, ∀ pa e₁ e₂ e₂' u,
      M.mech i pa (e₁, e₂) u = M.mech i pa (e₁, e₂') u)
    (hmech_y : ∀ pa e₁ e₁' e₂ u, M.mech y_idx pa (e₁, e₂) u = M.mech y_idx pa (e₁', e₂) u)
    (x : ∀ i, Val i) (ev : (∀ i, Val i) → Prop) {u : U} (y : Val y_idx)
    (hEvU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0)
    (hXU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.counterfactualOutcome {x_idx} x ω.1 ω.2.2 y_idx = y)
        (fun ω ↦ ev (M.sol ω.1 ω.2.1) ∧ ω.1 = u) =
      discoLayer2Valuation M (fun e ↦ P_rest e.1 * P_y e.2) {x_idx} x u (fun v ↦ v y_idx = y) ∧
    discoLayer2Valuation M (fun e ↦ P_rest e.1 * P_y e.2) {x_idx} x u (fun v ↦ v y_idx = y) =
      discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.sol ω.1 ω.2.1 y_idx = y)
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ ω.1 = u) :=
  M.indivLayerValuations_eq P_U hrest.sum_eq_one hy.sum_eq_one hindep hpa_y hno_anc
    hmech_rest hmech_y x ev y hEvU hXU

/-- Unconditional probability of consistency identity $\mathrm{PC}(u) = P(y \mid x; u)$ on any
Markovian multi-variable `DiscoSCM`, proved without any external `IsDistConsistent` assumption. -/
theorem probConsistency_eq_condFactual [Fintype U] [Fintype E_rest] [Fintype E_y]
    (M : DiscoSCM ι Val U (E_rest × E_y)) {P_U : U → ℝ} {P_rest : E_rest → ℝ} {P_y : E_y → ℝ}
    {P_noise : (E_rest × E_y) × (E_rest × E_y) → ℝ}
    (hU_nonneg : ∀ u, 0 ≤ P_U u)
    (hrest_nonneg : ∀ e₁, 0 ≤ P_rest e₁) (hy_nonneg : ∀ e₂, 0 ≤ P_y e₂)
    (hrest_sum : ∑ e₁ : E_rest, P_rest e₁ = 1) (hy_sum : ∑ e₂ : E_y, P_y e₂ = 1)
    (hindep : IsIndepCounterfactualNoise (fun e ↦ P_rest e.1 * P_y e.2) P_noise)
    {x_idx y_idx : ι}
    (hpa_y : M.parents y_idx ⊆ {x_idx})
    (hno_anc : ¬ Relation.ReflTransGen (fun j k ↦ j ∈ M.parents k) y_idx x_idx)
    (hmech_rest : ∀ i ≠ y_idx, ∀ pa e₁ e₂ e₂' u,
      M.mech i pa (e₁, e₂) u = M.mech i pa (e₁, e₂') u)
    (hmech_y : ∀ pa e₁ e₁' e₂ u, M.mech y_idx pa (e₁, e₂) u = M.mech y_idx pa (e₁', e₂) u)
    (x : ∀ i, Val i) {u : U} {y : Val y_idx}
    (hXYU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.counterfactualOutcome {x_idx} x ω.1 ω.2.2 y_idx = y)
        (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) =
      discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.sol ω.1 ω.2.1 y_idx = y)
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ ω.1 = u) := by
  classical
  have hsum : ∑ e : E_rest × E_y, P_rest e.1 * P_y e.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, hy_sum, mul_one, hrest_sum]
  have hdist := M.isDistConsistent_of_markovian P_U hrest_sum hy_sum hindep hpa_y hno_anc
    hmech_rest hmech_y (Function.update x x_idx) (fun xv ↦ Function.update_self x_idx xv x)
  simpa only [Function.update_eq_self] using probConsistency_eq_condFactual_of_indivValuations
    M hU_nonneg (fun e ↦ mul_nonneg (hrest_nonneg e.1) (hy_nonneg e.2)) hindep hsum x_idx y_idx
    (Function.update x x_idx) hdist hXYU

/-- Unconditional probability of consistency identity $\mathrm{PC}(u) = P(y \mid x; u)$ on any
Markovian multi-variable `DiscoSCM` under `IsProbDist P_U`, `IsProbDist P_rest`, and
`IsProbDist P_y`. -/
theorem probConsistency_eq_condFactual_of_isProbDist [Fintype U] [Fintype E_rest] [Fintype E_y]
    (M : DiscoSCM ι Val U (E_rest × E_y)) {P_U : U → ℝ} {P_rest : E_rest → ℝ} {P_y : E_y → ℝ}
    {P_noise : (E_rest × E_y) × (E_rest × E_y) → ℝ}
    (hU : IsProbDist P_U) (hrest : IsProbDist P_rest) (hy : IsProbDist P_y)
    (hindep : IsIndepCounterfactualNoise (fun e ↦ P_rest e.1 * P_y e.2) P_noise)
    {x_idx y_idx : ι}
    (hpa_y : M.parents y_idx ⊆ {x_idx})
    (hno_anc : ¬ Relation.ReflTransGen (fun j k ↦ j ∈ M.parents k) y_idx x_idx)
    (hmech_rest : ∀ i ≠ y_idx, ∀ pa e₁ e₂ e₂' u,
      M.mech i pa (e₁, e₂) u = M.mech i pa (e₁, e₂') u)
    (hmech_y : ∀ pa e₁ e₁' e₂ u, M.mech y_idx pa (e₁, e₂) u = M.mech y_idx pa (e₁', e₂) u)
    (x : ∀ i, Val i) {u : U} {y : Val y_idx}
    (hXYU : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) ≠ 0) :
    discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.counterfactualOutcome {x_idx} x ω.1 ω.2.2 y_idx = y)
        (fun ω ↦ (M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u) =
      discreteCondProb (discoJointPMF P_U P_noise)
        (fun ω ↦ M.sol ω.1 ω.2.1 y_idx = y)
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x x_idx ∧ ω.1 = u) :=
  M.probConsistency_eq_condFactual hU.nonneg hrest.nonneg hy.nonneg hrest.sum_eq_one hy.sum_eq_one
    hindep hpa_y hno_anc hmech_rest hmech_y x hXYU

end MarkovianValuations

end DiscoSCM

/-! ### Unconditional Individual-Level Valuations and PC on `TwoVarDiscoSCM` -/

namespace TwoVarDiscoSCM

section TwoVarValuations

variable {U E₁ E₂ : Type*} {τ α : Type u}

/-- Product factorization of `D.jointFactualProb u x y` into `D.unitDist u`, `D.trtProb u x`, and
`D.indivOutcomeProb u x y`. -/
theorem jointFactualProb_factor (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α] (u : U) (x : τ) (y : α) :
    D.jointFactualProb u x y = D.unitDist u * (D.trtProb u x * D.indivOutcomeProb u x y) := by
  rw [jointFactualProb_def, trtProb_def, indivOutcomeProb_def, Finset.sum_filter,
    Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₂ _ ↦ by by_cases h₁ : D.f₁ e₁ u = x <;> simp [h₁]

/-- Individual interventional valuation of `D.toDiscoSCM` at outcome `y` under
$\mathrm{do}(X = x)$ equals `D.indivOutcomeProb u x y` whenever `D.trtNoiseDist` sums to `1`. -/
theorem discoLayer2Valuation_toDiscoSCM_eq_indivOutcomeProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype E₁] [Fintype E₂] [DecidableEq α]
    (htrt_sum : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1) (u : U) (x : τ) (y₀ y : α) :
    discoLayer2Valuation D.toDiscoSCM (fun p : E₁ × E₂ ↦ D.trtNoiseDist p.1 * D.outNoiseDist p.2)
        {.trt} (TwoVar.mkVal x y₀) u (fun v ↦ v .out = y) =
      D.indivOutcomeProb u x y := by
  rw [discoLayer2Valuation_def, toDiscoSCM_def, indivOutcomeProb_def, Finset.sum_filter,
    Finset.sum_filter, Fintype.sum_prod_type]
  trans (∑ e₁ : E₁, D.trtNoiseDist e₁) *
    (∑ e₂ : E₂, if D.f₂ x e₂ u = y then D.outNoiseDist e₂ else 0)
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [DiscoSCM.counterfactualOutcome_ofTwoVar_out]; split_ifs <;> ring
  · rw [htrt_sum, one_mul]

/-- Unconditional individual-level valuation equivalence on any `TwoVarDiscoSCM`: without any
external `IsDistConsistent` assumption, the evidence-conditioned counterfactual probability
`P(Y^d(x) = y | ev, U = u)`, the individual outcome probability `D.indivOutcomeProb u x y`, and
`D.condFactualOutcomeProb u x y` all coincide. -/
theorem indivLayerValuations_eq (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype U] [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (htrt_sum : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1) (hout_sum : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1)
    (ev : (∀ i : TwoVar, TwoVar.Val τ α i) → Prop) {u : U} {x : τ} (y₀ y : α)
    (hEvU : discreteProb
      (discoProdPMF D.unitDist (fun p : E₁ × E₂ ↦ D.trtNoiseDist p.1 * D.outNoiseDist p.2))
      (fun ω ↦ ev ((D.toDiscoSCM).sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0)
    (htrt : D.trtProb u x ≠ 0) :
    discreteCondProb
        (discoProdPMF D.unitDist (fun p : E₁ × E₂ ↦ D.trtNoiseDist p.1 * D.outNoiseDist p.2))
        (fun ω ↦ (D.toDiscoSCM).counterfactualOutcome {.trt} (TwoVar.mkVal x y₀) ω.1 ω.2.2 .out =
          y)
        (fun ω ↦ ev ((D.toDiscoSCM).sol ω.1 ω.2.1) ∧ ω.1 = u) =
      D.indivOutcomeProb u x y ∧
    D.indivOutcomeProb u x y = D.condFactualOutcomeProb u x y := by
  classical
  let P_E : E₁ × E₂ → ℝ := fun p ↦ D.trtNoiseDist p.1 * D.outNoiseDist p.2
  have hsum : ∑ p : E₁ × E₂, P_E p = 1 := by
    rw [Fintype.sum_prod_type]; simp only [P_E, ← Finset.mul_sum, hout_sum, mul_one, htrt_sum]
  have hindep : IsIndepCounterfactualNoise P_E
      (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ P_E q.1 * P_E q.2) :=
    isIndepCounterfactualNoise_iff.mpr fun _ _ ↦ rfl
  rw [discoProdPMF_eq_discoJointPMF] at hEvU ⊢
  have h₁ := condProb_counterfactual_given_evidence_unit_eq_discoLayer2Valuation
    D.toDiscoSCM D.unitDist hindep hsum {.trt} (TwoVar.mkVal x y₀) (fun v ↦ v .out = y) ev hEvU
  rw [D.discoLayer2Valuation_toDiscoSCM_eq_indivOutcomeProb htrt_sum u x y₀ y] at h₁
  have hPu : D.unitDist u ≠ 0 := by
    rw [discreteProb_evidence_and_unit_eq D.toDiscoSCM D.unitDist hindep hsum ev u] at hEvU
    exact left_ne_zero_of_mul hEvU
  exact ⟨h₁, by
    rw [condFactualOutcomeProb_def, D.jointFactualProb_factor u x y, ← mul_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero hPu htrt)]⟩

/-- Unconditional individual-level valuation equivalence on any `TwoVarDiscoSCM` under
`IsProbDist D.trtNoiseDist` and `IsProbDist D.outNoiseDist`. -/
theorem indivLayerValuations_eq_of_isProbDist (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype U] [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (htrt_dist : IsProbDist D.trtNoiseDist) (hout_dist : IsProbDist D.outNoiseDist)
    (ev : (∀ i : TwoVar, TwoVar.Val τ α i) → Prop) {u : U} {x : τ} (y₀ y : α)
    (hEvU : discreteProb
      (discoProdPMF D.unitDist (fun p : E₁ × E₂ ↦ D.trtNoiseDist p.1 * D.outNoiseDist p.2))
      (fun ω ↦ ev ((D.toDiscoSCM).sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0)
    (htrt : D.trtProb u x ≠ 0) :
    discreteCondProb
        (discoProdPMF D.unitDist (fun p : E₁ × E₂ ↦ D.trtNoiseDist p.1 * D.outNoiseDist p.2))
        (fun ω ↦ (D.toDiscoSCM).counterfactualOutcome {.trt} (TwoVar.mkVal x y₀) ω.1 ω.2.2 .out =
          y)
        (fun ω ↦ ev ((D.toDiscoSCM).sol ω.1 ω.2.1) ∧ ω.1 = u) =
      D.indivOutcomeProb u x y ∧
    D.indivOutcomeProb u x y = D.condFactualOutcomeProb u x y :=
  D.indivLayerValuations_eq htrt_dist.sum_eq_one hout_dist.sum_eq_one ev y₀ y hEvU htrt

/-- Bridge between `D.probConsistency u x y`, the trace-conditioned probability on `discoProdPMF`,
and `D.condFactualOutcomeProb u x y` (`PC(u) = P(y | x; u)`). -/
theorem probConsistency_eq_condProb_and_condFactual (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype U] [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (htrt_sum : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1) (hout_sum : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1)
    {u : U} {x : τ} {y : α} (hjoint : D.jointFactualProb u x y ≠ 0) :
    D.probConsistency u x y =
      discreteCondProb
        (discoProdPMF D.unitDist (fun p : E₁ × E₂ ↦ D.trtNoiseDist p.1 * D.outNoiseDist p.2))
        (fun ω ↦ (D.toDiscoSCM).counterfactualOutcome {.trt} (TwoVar.mkVal x y) ω.1 ω.2.2 .out =
          y)
        (fun ω ↦ ((D.toDiscoSCM).sol ω.1 ω.2.1 .trt = x ∧
          (D.toDiscoSCM).sol ω.1 ω.2.1 .out = y) ∧ ω.1 = u) ∧
    D.probConsistency u x y = D.condFactualOutcomeProb u x y := by
  have hfac := D.jointFactualProb_factor u x y
  have htrt : D.trtProb u x ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul (hfac ▸ hjoint))
  have hpc : D.probConsistency u x y = D.indivOutcomeProb u x y := by
    rw [probConsistency_def, jointCounterfactualFactualProb_def, Finset.sum_filter,
      Fintype.sum_prod_type]
    have hnum : D.unitDist u * (∑ p : E₁ × E₂, ∑ e₂' : E₂,
          if D.f₂ x e₂' u = y ∧ D.f₁ p.1 u = x ∧ D.f₂ (D.f₁ p.1 u) p.2 u = y then
            D.trtNoiseDist p.1 * D.outNoiseDist p.2 * D.outNoiseDist e₂' else 0) =
        D.jointFactualProb u x y * D.indivOutcomeProb u x y := by
      rw [jointFactualProb_def, indivOutcomeProb_def, Finset.sum_filter, Finset.sum_filter,
        mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : D.f₁ p.1 u = x ∧ D.f₂ (D.f₁ p.1 u) p.2 u = y
      · rcases hp with ⟨hp₁, hp₂⟩; rw [hp₁] at hp₂ ⊢
        simp only [hp₂, and_true, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂' _ ↦ by by_cases hy : D.f₂ x e₂' u = y <;> simp [hy]
      · simp [hp]
    rw [hnum, mul_div_cancel_left₀ _ hjoint]
  let P_E : E₁ × E₂ → ℝ := fun p ↦ D.trtNoiseDist p.1 * D.outNoiseDist p.2
  have hsum : ∑ p : E₁ × E₂, P_E p = 1 := by
    rw [Fintype.sum_prod_type]; simp only [P_E, ← Finset.mul_sum, hout_sum, mul_one, htrt_sum]
  have hindep : IsIndepCounterfactualNoise P_E
      (fun q : (E₁ × E₂) × (E₁ × E₂) ↦ P_E q.1 * P_E q.2) :=
    isIndepCounterfactualNoise_iff.mpr fun _ _ ↦ rfl
  have hEvU : discreteProb (discoProdPMF D.unitDist P_E)
      (fun ω ↦ ((D.toDiscoSCM).sol ω.1 ω.2.1 .trt = x ∧
        (D.toDiscoSCM).sol ω.1 ω.2.1 .out = y) ∧ ω.1 = u) ≠ 0 := by
    rw [discoProdPMF_eq_discoJointPMF,
      discreteProb_evidence_and_unit_eq D.toDiscoSCM D.unitDist hindep hsum
        (fun v ↦ v .trt = x ∧ v .out = y) u]
    have heq : D.unitDist u * discoLayer1Valuation D.toDiscoSCM P_E u
        (fun v ↦ v .trt = x ∧ v .out = y) = D.jointFactualProb u x y := by
      rw [discoLayer1Valuation_def, jointFactualProb_def, toDiscoSCM_def]; congr 2; ext p; simp
    exact heq.symm ▸ hjoint
  have hval := D.indivLayerValuations_eq htrt_sum hout_sum (fun v ↦ v .trt = x ∧ v .out = y)
    y y hEvU htrt
  exact ⟨hpc.trans hval.1.symm, hpc.trans hval.2⟩

/-- Bridge between `D.probConsistency u x y`, the trace-conditioned probability on `discoProdPMF`,
and `D.condFactualOutcomeProb u x y` under `IsProbDist D.trtNoiseDist` and
`IsProbDist D.outNoiseDist`. -/
theorem probConsistency_eq_condProb_and_condFactual_of_isProbDist
    (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    [Fintype U] [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (htrt_dist : IsProbDist D.trtNoiseDist) (hout_dist : IsProbDist D.outNoiseDist)
    {u : U} {x : τ} {y : α} (hjoint : D.jointFactualProb u x y ≠ 0) :
    D.probConsistency u x y =
      discreteCondProb
        (discoProdPMF D.unitDist (fun p : E₁ × E₂ ↦ D.trtNoiseDist p.1 * D.outNoiseDist p.2))
        (fun ω ↦ (D.toDiscoSCM).counterfactualOutcome {.trt} (TwoVar.mkVal x y) ω.1 ω.2.2 .out =
          y)
        (fun ω ↦ ((D.toDiscoSCM).sol ω.1 ω.2.1 .trt = x ∧
          (D.toDiscoSCM).sol ω.1 ω.2.1 .out = y) ∧ ω.1 = u) ∧
    D.probConsistency u x y = D.condFactualOutcomeProb u x y :=
  D.probConsistency_eq_condProb_and_condFactual htrt_dist.sum_eq_one hout_dist.sum_eq_one hjoint

end TwoVarValuations

end TwoVarDiscoSCM

end

end Papers.arxiv_2401_15911
