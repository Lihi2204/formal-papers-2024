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

public import Papers.arxiv_2401_15694.LPMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Occupancy Linear Program Feasibility, Policy Extraction, and CMDP Equivalence

This module develops the bijection between admissible Markov policies and state-action occupancy
vectors satisfying the block conservation equations $\boldsymbol{A}\boldsymbol{\mu} =
\boldsymbol{b}$ and $\boldsymbol{\mu} \ge \boldsymbol{0}$ in Section 3.2 of `arXiv:2401.15694v1`.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.IsFeasibleCMDP_LP`, `Papers.arxiv_2401_15694.IsOptimalCMDP_LP`:
  Feasibility and optimality predicates for occupancy vectors $\boldsymbol{\mu} \in \mathbb{R}^d$.
* `Papers.arxiv_2401_15694.policyOccupancy`, `Papers.arxiv_2401_15694.occupancyToPolicy`:
  Forward occupancy map $\pi \mapsto \boldsymbol{\mu}^\pi$ and backward policy extraction map
  $\boldsymbol{\mu} \mapsto \pi_{\boldsymbol{\mu}}$.
* `Papers.arxiv_2401_15694.lpConservationMatrix_mulVec_policyOccupancy`,
  `Papers.arxiv_2401_15694.policyOccupancy_dotProduct_lpRewardVec`,
  `Papers.arxiv_2401_15694.isFeasibleCMDP_LP_policyOccupancy`: Conservation, reward identity,
  and CMDP-to-LP feasibility transfer.
* `Papers.arxiv_2401_15694.sum_stateSpaceAt_stateRowOccupancy`,
  `Papers.arxiv_2401_15694.sum_lpCols_eq_succ`,
  `Papers.arxiv_2401_15694.expectedTotalReward_occupancyToPolicy`,
  `Papers.arxiv_2401_15694.isFeasibleCMDP_occupancyToPolicy`,
  `Papers.arxiv_2401_15694.isOptimalCMDP_occupancyToPolicy`: Probability normalization $\sum_j
  \mu_j = n + 1$, exact occupancy recovery, and LP-to-CMDP optimality transfer.

## Source correspondence

* Section 3.2 (`CMDP_for_RA_binary_arxiv.tex`, lines 530–552):
  `IsFeasibleCMDP_LP`, `IsOptimalCMDP_LP`, `policyOccupancy`, `occupancyToPolicy`,
  `isFeasibleCMDP_LP_policyOccupancy`, `isFeasibleCMDP_occupancyToPolicy`,
  `isOptimalCMDP_occupancyToPolicy`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2401_15694

open scoped Matrix

private lemma expectedTotalReward_transformedReward_eq (n : ℕ) {q qc : ArmCounts → ℝ}
    (hq : ∀ x ∈ stateSpace n, 0 ≤ q x) (habs : ∀ x ∈ stateSpace n, q x = 0 → qc x = 0)
    (rc : ArmCounts → ℝ → ℝ) (π : MarkovPolicy) :
    expectedTotalReward n q (transformedReward q qc rc) π = expectedTotalReward n qc rc π := by
  rw [expectedTotalReward_def, expectedTotalReward_def]
  refine Finset.sum_congr rfl (fun t ht ↦ Finset.sum_congr rfl (fun x hx ↦ ?_))
  have hxs : x ∈ stateSpace n := by
    rw [mem_stateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [Finset.mem_range] at ht; omega⟩
  by_cases hqpos : 0 < q x
  · rw [transformedReward_of_pos rc hqpos]; have : q x ≠ 0 := ne_of_gt hqpos; field_simp
  · have hq0 : q x = 0 := le_antisymm (le_of_not_gt hqpos) (hq x hxs)
    rw [transformedReward_of_nonpos rc (le_of_not_gt hqpos), hq0, habs x hxs hq0]; ring

/-! ### 1. Occupancy LP Feasibility and Optimality Predicates -/

/-- Feasibility of a state-action occupancy vector $\boldsymbol{\mu} \in \mathbb{R}^d$ for the
CMDP linear program. -/
def IsFeasibleCMDP_LP {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (μ : Fin (numLPCols n) → ℝ) : Prop :=
  lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx ∧
    (∀ c ∈ Cset, μ ⬝ᵥ lpRewardVec n idx p (r_tilde c) ≤ Vc c) ∧
    ∀ j : Fin (numLPCols n), 0 ≤ μ j

theorem isFeasibleCMDP_LP_def {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ)
    (μ : Fin (numLPCols n) → ℝ) :
    IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ ↔
      lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx ∧
        (∀ c ∈ Cset, μ ⬝ᵥ lpRewardVec n idx p (r_tilde c) ≤ Vc c) ∧
        ∀ j : Fin (numLPCols n), 0 ≤ μ j := by rfl

/-- Conservation equality $\boldsymbol{A}\boldsymbol{\mu} = \boldsymbol{b}$ for an LP-feasible
occupancy vector. -/
theorem IsFeasibleCMDP_LP.mulVec_eq {C : Type*} {Cset : Finset C} {n : ℕ}
    {idx : StorageMap n} {q : ArmCounts → ℝ} {p : ℝ} {r_tilde : C → ArmCounts → ℝ → ℝ}
    {Vc : C → ℝ} {μ : Fin (numLPCols n) → ℝ}
    (h : IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ) :
    lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx :=
  (isFeasibleCMDP_LP_def Cset n idx q p r_tilde Vc μ |>.mp h).1

/-- Constraint inequality $\boldsymbol{\mu}^\top \tilde{\boldsymbol{r}}_c \le V_c$ for an
LP-feasible occupancy vector. -/
theorem IsFeasibleCMDP_LP.constraint_le {C : Type*} {Cset : Finset C} {n : ℕ}
    {idx : StorageMap n} {q : ArmCounts → ℝ} {p : ℝ} {r_tilde : C → ArmCounts → ℝ → ℝ}
    {Vc : C → ℝ} {μ : Fin (numLPCols n) → ℝ}
    (h : IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ) {c : C} (hc : c ∈ Cset) :
    μ ⬝ᵥ lpRewardVec n idx p (r_tilde c) ≤ Vc c :=
  (isFeasibleCMDP_LP_def Cset n idx q p r_tilde Vc μ |>.mp h).2.1 c hc

/-- Coordinatewise nonnegativity $\boldsymbol{\mu} \ge \boldsymbol{0}$ for an LP-feasible
occupancy vector. -/
theorem IsFeasibleCMDP_LP.nonneg {C : Type*} {Cset : Finset C} {n : ℕ}
    {idx : StorageMap n} {q : ArmCounts → ℝ} {p : ℝ} {r_tilde : C → ArmCounts → ℝ → ℝ}
    {Vc : C → ℝ} {μ : Fin (numLPCols n) → ℝ}
    (h : IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ) (j : Fin (numLPCols n)) :
    0 ≤ μ j :=
  (isFeasibleCMDP_LP_def Cset n idx q p r_tilde Vc μ |>.mp h).2.2 j

/-- Optimality of an occupancy vector $\boldsymbol{\mu} \in \mathbb{R}^d$ for the CMDP LP. -/
def IsOptimalCMDP_LP {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r : ArmCounts → ℝ → ℝ)
    (r_tilde : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) (μ : Fin (numLPCols n) → ℝ) : Prop :=
  IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ ∧
    ∀ μ' : Fin (numLPCols n) → ℝ,
      IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ' →
        μ' ⬝ᵥ lpRewardVec n idx p r ≤ μ ⬝ᵥ lpRewardVec n idx p r

theorem isOptimalCMDP_LP_def {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r : ArmCounts → ℝ → ℝ)
    (r_tilde : C → ArmCounts → ℝ → ℝ) (Vc : C → ℝ) (μ : Fin (numLPCols n) → ℝ) :
    IsOptimalCMDP_LP Cset n idx q p r r_tilde Vc μ ↔
      IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ ∧
        ∀ μ' : Fin (numLPCols n) → ℝ,
          IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ' →
            μ' ⬝ᵥ lpRewardVec n idx p r ≤ μ ⬝ᵥ lpRewardVec n idx p r := by rfl

/-- An optimal occupancy vector is LP-feasible. -/
theorem IsOptimalCMDP_LP.isFeasible {C : Type*} {Cset : Finset C} {n : ℕ}
    {idx : StorageMap n} {q : ArmCounts → ℝ} {p : ℝ} {r : ArmCounts → ℝ → ℝ}
    {r_tilde : C → ArmCounts → ℝ → ℝ} {Vc : C → ℝ} {μ : Fin (numLPCols n) → ℝ}
    (h : IsOptimalCMDP_LP Cset n idx q p r r_tilde Vc μ) :
    IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ :=
  (isOptimalCMDP_LP_def Cset n idx q p r r_tilde Vc μ |>.mp h).1

/-- Objective bound for an optimal occupancy vector over all LP-feasible vectors. -/
theorem IsOptimalCMDP_LP.dotProduct_ge {C : Type*} {Cset : Finset C} {n : ℕ}
    {idx : StorageMap n} {q : ArmCounts → ℝ} {p : ℝ} {r : ArmCounts → ℝ → ℝ}
    {r_tilde : C → ArmCounts → ℝ → ℝ} {Vc : C → ℝ} {μ : Fin (numLPCols n) → ℝ}
    (h : IsOptimalCMDP_LP Cset n idx q p r r_tilde Vc μ) {μ' : Fin (numLPCols n) → ℝ}
    (hμ' : IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μ') :
    μ' ⬝ᵥ lpRewardVec n idx p r ≤ μ ⬝ᵥ lpRewardVec n idx p r :=
  (isOptimalCMDP_LP_def Cset n idx q p r r_tilde Vc μ |>.mp h).2 μ' hμ'

/-! ### 2. Policy-to-Occupancy Map and Forward Conservation -/

private noncomputable def actionWeightP (p δ : ℝ) : ℝ :=
  if 1 / 2 < p then (δ - (1 - p)) / (2 * p - 1) else 1

private noncomputable def actionWeightD (p δ : ℝ) : ℝ :=
  if 1 / 2 < p then (p - δ) / (2 * p - 1) else 0

private lemma actionWeight_add (p δ : ℝ) : actionWeightP p δ + actionWeightD p δ = 1 := by
  unfold actionWeightP actionWeightD; split_ifs with hp
  · have hne : 2 * p - 1 ≠ 0 := by linarith
    rw [← add_div, show (δ - (1 - p)) + (p - δ) = 2 * p - 1 by ring, div_self hne]
  · ring

private lemma actionWeight_nonneg {p δ : ℝ} (h1 : 1 - p ≤ δ) (h2 : δ ≤ p) :
    0 ≤ actionWeightP p δ ∧ 0 ≤ actionWeightD p δ := by
  unfold actionWeightP actionWeightD; split_ifs
  · exact ⟨div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith)⟩
  · exact ⟨by norm_num, by norm_num⟩

private lemma actionWeight_combo {p δ : ℝ} (h1 : 1 - p ≤ δ) (h2 : δ ≤ p) :
    actionWeightP p δ * p + actionWeightD p δ * (1 - p) = δ := by
  unfold actionWeightP actionWeightD; split_ifs with hp
  · have hne : 2 * p - 1 ≠ 0 := by linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      show (δ - (1 - p)) * p + (p - δ) * (1 - p) = δ * (2 * p - 1) by ring,
      mul_div_cancel_right₀ _ hne]
  · linarith

/-- State-action occupancy vector $\boldsymbol{\mu}^\pi \in \mathbb{R}^d$ induced by a Markov
policy $\pi$ and marginal likelihood $q$. -/
noncomputable def policyOccupancy (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ) (p : ℝ)
    (π : MarkovPolicy) (j : Fin (numLPCols n)) : ℝ :=
  if h1 : j.val < numNonTerminalStates n then
    let x := idx.stateOf (nonTerminalToStateFin n ⟨j.val, h1⟩)
    pathWeight π x.totalAllocations x * q x * actionWeightP p (π x)
  else if h2 : j.val < 2 * numNonTerminalStates n then
    let x := idx.stateOf (nonTerminalToStateFin n ⟨j.val - numNonTerminalStates n, by omega⟩)
    pathWeight π x.totalAllocations x * q x * actionWeightD p (π x)
  else
    let x := idx.stateOf ⟨j.val - numNonTerminalStates n, by
      have := j.isLt; have := numLPCols_eq_add n; omega⟩
    pathWeight π x.totalAllocations x * q x

theorem policyOccupancy_def (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ) (p : ℝ)
    (π : MarkovPolicy) (j : Fin (numLPCols n)) :
    policyOccupancy n idx q p π j =
      if h1 : j.val < numNonTerminalStates n then
        let x := idx.stateOf (nonTerminalToStateFin n ⟨j.val, h1⟩)
        pathWeight π x.totalAllocations x * q x *
          (if 1 / 2 < p then (π x - (1 - p)) / (2 * p - 1) else 1)
      else if h2 : j.val < 2 * numNonTerminalStates n then
        let x := idx.stateOf (nonTerminalToStateFin n ⟨j.val - numNonTerminalStates n, by omega⟩)
        pathWeight π x.totalAllocations x * q x *
          (if 1 / 2 < p then (p - π x) / (2 * p - 1) else 0)
      else
        let x := idx.stateOf ⟨j.val - numNonTerminalStates n, by
          have := j.isLt; have := numLPCols_eq_add n; omega⟩
        pathWeight π x.totalAllocations x * q x := by rfl

/-- Evaluation of `policyOccupancy` at a non-terminal block-1 column `lpColP n r`. -/
theorem policyOccupancy_lpColP (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ) (p : ℝ)
    (π : MarkovPolicy) {r : Fin (numStates n)} (hr : r.val < numNonTerminalStates n) :
    policyOccupancy n idx q p π (lpColP n r) =
      pathWeight π (idx.stateOf r).totalAllocations (idx.stateOf r) * q (idx.stateOf r) *
        (if 1 / 2 < p then (π (idx.stateOf r) - (1 - p)) / (2 * p - 1) else 1) := by
  rw [policyOccupancy_def]
  have hsub : nonTerminalToStateFin n ⟨r.val, hr⟩ = r :=
    Fin.ext (val_nonTerminalToStateFin n ⟨r.val, hr⟩)
  simp only [val_lpColP, hr, ↓reduceDIte, hsub]

/-- Evaluation of `policyOccupancy` at a non-terminal shifted column `lpColD n r`. -/
theorem policyOccupancy_lpColD_of_lt (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ)
    (p : ℝ) (π : MarkovPolicy) {r : Fin (numStates n)} (hr : r.val < numNonTerminalStates n) :
    policyOccupancy n idx q p π (lpColD n r) =
      pathWeight π (idx.stateOf r).totalAllocations (idx.stateOf r) * q (idx.stateOf r) *
        (if 1 / 2 < p then (p - π (idx.stateOf r)) / (2 * p - 1) else 0) := by
  rw [policyOccupancy_def]
  have hnot1 : ¬ r.val + numNonTerminalStates n < numNonTerminalStates n := by omega
  have h2 : r.val + numNonTerminalStates n < 2 * numNonTerminalStates n := by omega
  have hsub : nonTerminalToStateFin n ⟨r.val, hr⟩ = r :=
    Fin.ext (val_nonTerminalToStateFin n ⟨r.val, hr⟩)
  simp only [val_lpColD, hnot1, h2, ↓reduceDIte, Nat.add_sub_cancel, hsub]

/-- Evaluation of `policyOccupancy` at a terminal shifted column `lpColD n r`. -/
theorem policyOccupancy_lpColD_of_ge (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ)
    (p : ℝ) (π : MarkovPolicy) {r : Fin (numStates n)} (hr : ¬ r.val < numNonTerminalStates n) :
    policyOccupancy n idx q p π (lpColD n r) =
      pathWeight π (idx.stateOf r).totalAllocations (idx.stateOf r) * q (idx.stateOf r) := by
  rw [policyOccupancy_def]
  have hnot1 : ¬ r.val + numNonTerminalStates n < numNonTerminalStates n := by omega
  have hnot2 : ¬ r.val + numNonTerminalStates n < 2 * numNonTerminalStates n := by omega
  simp only [val_lpColD, hnot1, hnot2, ↓reduceDIte, Nat.add_sub_cancel]

/-- Nonnegativity of `policyOccupancy` for $p \le 1$, valid $q$, and $p$-admissible $\pi$. -/
theorem policyOccupancy_nonneg (n : ℕ) (idx : StorageMap n) {q : ArmCounts → ℝ} {p : ℝ}
    {π : MarkovPolicy} (hp1 : p ≤ 1) (hq : IsMarginalLikelihood n q)
    (hπ : IsAdmissiblePolicy p π) (j : Fin (numLPCols n)) :
    0 ≤ policyOccupancy n idx q p π j := by
  unfold policyOccupancy; have hqnonneg := (isMarginalLikelihood_def n q |>.mp hq).2.1
  split_ifs with h1 h2
  · let x := idx.stateOf (nonTerminalToStateFin n ⟨j.val, h1⟩)
    have hx := isAdmissiblePolicy_iff p π |>.mp hπ x
    exact mul_nonneg (mul_nonneg (pathWeight_nonneg hp1 hπ _ x) (hqnonneg x (idx.stateOf_mem _)))
      (actionWeight_nonneg hx.1 hx.2).1
  · let x := idx.stateOf (nonTerminalToStateFin n ⟨j.val - numNonTerminalStates n, by omega⟩)
    have hx := isAdmissiblePolicy_iff p π |>.mp hπ x
    exact mul_nonneg (mul_nonneg (pathWeight_nonneg hp1 hπ _ x) (hqnonneg x (idx.stateOf_mem _)))
      (actionWeight_nonneg hx.1 hx.2).2
  · exact mul_nonneg (pathWeight_nonneg hp1 hπ _ _) (hqnonneg _ (idx.stateOf_mem _))

/-- Forward conservation $\boldsymbol{A} \boldsymbol{\mu}^\pi = \boldsymbol{b}$ for
`policyOccupancy`. -/
theorem lpConservationMatrix_mulVec_policyOccupancy (n : ℕ) (idx : StorageMap n)
    {q : ArmCounts → ℝ} {p : ℝ} {π : MarkovPolicy}
    (hq : IsMarginalLikelihood n q) (hπ : IsAdmissiblePolicy p π) :
    lpConservationMatrix n idx q p *ᵥ policyOccupancy n idx q p π = lpInitialVec n idx := by
  ext r; rw [lpConservationMatrix_mulVec_apply, lpInitialVec_apply]
  have hy_mem := idx.stateOf_mem r
  have hy_at := mem_stateSpaceAt_totalAllocations hy_mem
  have hrow : stateRowOccupancy n (policyOccupancy n idx q p π) r =
      pathWeight π (idx.stateOf r).totalAllocations (idx.stateOf r) * q (idx.stateOf r) := by
    rw [stateRowOccupancy_def]; by_cases hr : r.val < numNonTerminalStates n
    · simp only [hr, ↓reduceIte, policyOccupancy_lpColP n idx q p π hr,
        policyOccupancy_lpColD_of_lt n idx q p π hr]
      change pathWeight π (idx.stateOf r).totalAllocations (idx.stateOf r) * q (idx.stateOf r) *
            actionWeightP p (π (idx.stateOf r)) +
          pathWeight π (idx.stateOf r).totalAllocations (idx.stateOf r) * q (idx.stateOf r) *
            actionWeightD p (π (idx.stateOf r)) =
        pathWeight π (idx.stateOf r).totalAllocations (idx.stateOf r) * q (idx.stateOf r)
      linarith [congrArg (pathWeight π (idx.stateOf r).totalAllocations (idx.stateOf r) *
        q (idx.stateOf r) * ·) (actionWeight_add p (π (idx.stateOf r)))]
    · simp [hr, policyOccupancy_lpColD_of_ge n idx q p π hr]
  have hinc : ∑ k : Fin (numNonTerminalStates n),
      (lpTransitionMatrix n idx q p r k *
         policyOccupancy n idx q p π (lpColP n (nonTerminalToStateFin n k)) +
       lpTransitionMatrix n idx q (1 - p) r k *
         policyOccupancy n idx q p π (lpColD n (nonTerminalToStateFin n k))) =
      ∑ s ∈ Finset.range n, ∑ x ∈ stateSpaceAt s,
        (pathWeight π s x * q x) * marginalPredictiveTransition q (idx.stateOf r) x (π x) := by
    have hterm : ∀ k : Fin (numNonTerminalStates n),
        lpTransitionMatrix n idx q p r k *
          policyOccupancy n idx q p π (lpColP n (nonTerminalToStateFin n k)) +
        lpTransitionMatrix n idx q (1 - p) r k *
          policyOccupancy n idx q p π (lpColD n (nonTerminalToStateFin n k)) =
        (pathWeight π (idx.stateOf (nonTerminalToStateFin n k)).totalAllocations
          (idx.stateOf (nonTerminalToStateFin n k)) * q (idx.stateOf (nonTerminalToStateFin n k))) *
          marginalPredictiveTransition q (idx.stateOf r)
            (idx.stateOf (nonTerminalToStateFin n k))
            (π (idx.stateOf (nonTerminalToStateFin n k))) := by
      intro k
      have hklt : (nonTerminalToStateFin n k).val < numNonTerminalStates n := by
        simp
      rw [policyOccupancy_lpColP n idx q p π hklt, policyOccupancy_lpColD_of_lt n idx q p π hklt,
        lpTransitionMatrix_apply, lpTransitionMatrix_apply]
      let x := idx.stateOf (nonTerminalToStateFin n k)
      have hx := isAdmissiblePolicy_iff p π |>.mp hπ x
      have hconv := marginalPredictiveTransition_convex_combo q (idx.stateOf r) x
        (actionWeightP p (π x)) p (1 - p)
      rw [show 1 - actionWeightP p (π x) = actionWeightD p (π x) by
        linarith [actionWeight_add p (π x)], actionWeight_combo hx.1 hx.2] at hconv
      change marginalPredictiveTransition q (idx.stateOf r) x p *
          (pathWeight π x.totalAllocations x * q x * actionWeightP p (π x)) +
        marginalPredictiveTransition q (idx.stateOf r) x (1 - p) *
          (pathWeight π x.totalAllocations x * q x * actionWeightD p (π x)) =
        (pathWeight π x.totalAllocations x * q x) *
          marginalPredictiveTransition q (idx.stateOf r) x (π x)
      rw [hconv]; ring
    simp_rw [hterm]
    have hreidx := sum_nonTerminalToStateFin n idx (fun x ↦ (pathWeight π x.totalAllocations x *
      q x) * marginalPredictiveTransition q (idx.stateOf r) x (π x))
    rw [hreidx, sum_nonTerminalStateSpace]
    exact Finset.sum_congr rfl (fun s _ ↦ Finset.sum_congr rfl (fun x hx ↦ by
      rw [ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx]))
  rw [hrow, hinc]
  cases ht : (idx.stateOf r).totalAllocations with
  | zero =>
    rw [ht] at hy_at
    have hy0 : idx.stateOf r = initialCounts := by simpa [stateSpaceAt_zero] using hy_at
    rw [hy0]
    simp only [↓reduceIte, pathWeight_zero, (isMarginalLikelihood_def n q |>.mp hq).1, mul_one]
    rw [Finset.sum_eq_zero (fun s _ ↦ Finset.sum_eq_zero (fun x hx ↦ by
      rw [marginalPredictiveTransition_eq_zero_of_not_mem q hx
        (by rw [mem_stateSpaceAt]; simp), mul_zero]))]; ring
  | succ t' =>
    have hyne : idx.stateOf r ≠ initialCounts := fun h ↦ by
      rw [h, ArmCounts.totalAllocations_def] at ht; simp at ht
    have ht' : t' < n := by
      have hle := (mem_stateSpace.mp hy_mem).2.2
      rw [ArmCounts.totalAllocations_def] at ht
      omega
    simp only [hyne, ↓reduceIte]
    rw [Finset.sum_eq_single t' (fun s _ _ ↦ Finset.sum_eq_zero (fun x hx ↦ by
        rw [ht] at hy_at
        rw [marginalPredictiveTransition_eq_zero_of_not_mem q hx
          (Finset.disjoint_left.mp (disjoint_stateSpaceAt (by omega)) hy_at), mul_zero]))
      (fun hnot ↦ absurd (Finset.mem_range.mpr ht') hnot),
      sum_pathWeight_mul_marginalPredictiveTransition hq ht' π (idx.stateOf r)]; ring

/-- Inner product of `policyOccupancy` with `lpRewardVec` equals `expectedTotalReward`. -/
theorem policyOccupancy_dotProduct_lpRewardVec (n : ℕ) (idx : StorageMap n) (q : ArmCounts → ℝ)
    (p : ℝ) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {π : MarkovPolicy} (hπ : IsAdmissiblePolicy p π) :
    policyOccupancy n idx q p π ⬝ᵥ lpRewardVec n idx p r = expectedTotalReward n q r π := by
  rw [dotProduct_lpRewardVec, ← Finset.sum_add_distrib]
  have hcongr : ∀ x : {x // x ∈ stateSpace n},
      (if x.1 ∈ nonTerminalStateSpace n then
         policyOccupancy n idx q p π (lpColP n (idx.toEquiv x)) * r x.1 p else 0) +
      policyOccupancy n idx q p π (lpColD n (idx.toEquiv x)) * r x.1 (1 - p) =
      pathWeight π x.1.totalAllocations x.1 * q x.1 * r x.1 (π x.1) := by
    intro x; let row := idx.toEquiv x; have hstate := idx.stateOf_toEquiv x
    by_cases hnt : x.1 ∈ nonTerminalStateSpace n
    · have hlt := (idx.mem_nonTerminal_iff x.1 x.2).mpr hnt
      simp only [hnt, ↓reduceIte]
      change policyOccupancy n idx q p π (lpColP n row) * r x.1 p +
          policyOccupancy n idx q p π (lpColD n row) * r x.1 (1 - p) =
        pathWeight π x.1.totalAllocations x.1 * q x.1 * r x.1 (π x.1)
      rw [policyOccupancy_lpColP n idx q p π hlt, policyOccupancy_lpColD_of_lt n idx q p π hlt,
        hstate]
      have hx := isAdmissiblePolicy_iff p π |>.mp hπ x.1
      have hconv := hr.convex_combo x.1 (actionWeightP p (π x.1)) p (1 - p)
      rw [show 1 - actionWeightP p (π x.1) = actionWeightD p (π x.1) by
        linarith [actionWeight_add p (π x.1)], actionWeight_combo hx.1 hx.2] at hconv
      change pathWeight π x.1.totalAllocations x.1 * q x.1 * actionWeightP p (π x.1) * r x.1 p +
          pathWeight π x.1.totalAllocations x.1 * q x.1 * actionWeightD p (π x.1) *
            r x.1 (1 - p) =
        pathWeight π x.1.totalAllocations x.1 * q x.1 * r x.1 (π x.1)
      linarith [congrArg (pathWeight π x.1.totalAllocations x.1 * q x.1 * ·) hconv]
    · have hge : ¬ row.val < numNonTerminalStates n :=
        fun hlt ↦ hnt ((idx.mem_nonTerminal_iff x.1 x.2).mp hlt)
      have hxterm : x.1 ∈ stateSpaceAt n :=
        (Finset.mem_union.mp (stateSpace_eq_union n ▸ x.2)).resolve_left hnt
      simp only [hnt, ↓reduceIte, zero_add]
      change policyOccupancy n idx q p π (lpColD n row) * r x.1 (1 - p) =
        pathWeight π x.1.totalAllocations x.1 * q x.1 * r x.1 (π x.1)
      rw [policyOccupancy_lpColD_of_ge n idx q p π hge, hstate,
        (isActionAffine_def n r |>.mp hr).2 x.1 hxterm (1 - p) (π x.1)]
  simp_rw [hcongr]
  rw [Finset.sum_coe_sort (stateSpace n) (fun x ↦ pathWeight π x.totalAllocations x * q x *
    r x (π x)), sum_stateSpace, expectedTotalReward_def]
  exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun x hx ↦ by
    rw [ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx]))

/-- Every CMDP-feasible Markov policy induces an LP-feasible occupancy vector. -/
theorem isFeasibleCMDP_LP_policyOccupancy {C : Type*} (Cset : Finset C) (n : ℕ)
    (idx : StorageMap n) {q : ArmCounts → ℝ} {p : ℝ} (hp1 : p ≤ 1)
    (hq : IsMarginalLikelihood n q)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} {π : MarkovPolicy} (hπ : IsFeasibleCMDP Cset n p qc rc Vc π) :
    IsFeasibleCMDP_LP Cset n idx q p (fun c ↦ transformedReward q (qc c) (rc c)) Vc
      (policyOccupancy n idx q p π) := by
  rw [isFeasibleCMDP_def] at hπ
  refine ⟨lpConservationMatrix_mulVec_policyOccupancy n idx hq hπ.1, fun c hc ↦ ?_,
    policyOccupancy_nonneg n idx hp1 hq hπ.1⟩
  rw [policyOccupancy_dotProduct_lpRewardVec n idx q p ((hrc c hc).transformedReward q (qc c))
    hπ.1, expectedTotalReward_transformedReward_eq n (isMarginalLikelihood_def n q |>.mp hq).2.1
    (habs c hc)]
  exact hπ.2 c hc

/-! ### 3. Policy Extraction, Normalization, and CMDP–LP Equivalence -/

/-- Markov policy $\pi^*$ extracted from an LP occupancy vector $\boldsymbol{\mu}$. -/
noncomputable def occupancyToPolicy (n : ℕ) (idx : StorageMap n) (p : ℝ)
    (μ : Fin (numLPCols n) → ℝ) (x : ArmCounts) : ℝ :=
  if hx : x ∈ stateSpace n then
    let r := idx.toEquiv ⟨x, hx⟩
    if 0 < μ (lpColP n r) + μ (lpColD n r) then
      (p * μ (lpColP n r) + (1 - p) * μ (lpColD n r)) / (μ (lpColP n r) + μ (lpColD n r))
    else 1 / 2
  else 1 / 2

theorem occupancyToPolicy_def (n : ℕ) (idx : StorageMap n) (p : ℝ) (μ : Fin (numLPCols n) → ℝ) :
    occupancyToPolicy n idx p μ = fun x ↦
      if hx : x ∈ stateSpace n then
        let r := idx.toEquiv ⟨x, hx⟩
        if 0 < μ (lpColP n r) + μ (lpColD n r) then
          (p * μ (lpColP n r) + (1 - p) * μ (lpColD n r)) / (μ (lpColP n r) + μ (lpColD n r))
        else 1 / 2
      else 1 / 2 := by rfl

@[simp]
theorem occupancyToPolicy_apply (n : ℕ) (idx : StorageMap n) (p : ℝ)
    (μ : Fin (numLPCols n) → ℝ) (x : ArmCounts) :
    occupancyToPolicy n idx p μ x =
      if hx : x ∈ stateSpace n then
        let r := idx.toEquiv ⟨x, hx⟩
        if 0 < μ (lpColP n r) + μ (lpColD n r) then
          (p * μ (lpColP n r) + (1 - p) * μ (lpColD n r)) / (μ (lpColP n r) + μ (lpColD n r))
        else 1 / 2
      else 1 / 2 := by rfl

/-- For $p \ge 1/2$ and nonnegative $\boldsymbol{\mu}$, `occupancyToPolicy` is $p$-admissible. -/
theorem isAdmissiblePolicy_occupancyToPolicy (n : ℕ) (idx : StorageMap n) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) {μ : Fin (numLPCols n) → ℝ} (hμ : ∀ j, 0 ≤ μ j) :
    IsAdmissiblePolicy p (occupancyToPolicy n idx p μ) := by
  rw [isAdmissiblePolicy_iff]; intro x; rw [occupancyToPolicy_apply]
  by_cases hx : x ∈ stateSpace n
  · simp only [hx, ↓reduceDIte]; let r := idx.toEquiv ⟨x, hx⟩
    have h1 := hμ (lpColP n r); have h2 := hμ (lpColD n r)
    split_ifs with hpos
    · exact ⟨(le_div_iff₀ hpos).mpr (by nlinarith), (div_le_iff₀ hpos).mpr (by nlinarith)⟩
    · constructor <;> linarith
  · simp only [hx, ↓reduceDIte]; constructor <;> linarith

private noncomputable def muOcc (n : ℕ) (idx : StorageMap n) (μ : Fin (numLPCols n) → ℝ)
    (x : ArmCounts) : ℝ :=
  if hx : x ∈ stateSpace n then stateRowOccupancy n μ (idx.toEquiv ⟨x, hx⟩) else 0

private lemma muOcc_initialCounts (n : ℕ) (idx : StorageMap n) {q : ArmCounts → ℝ} {p : ℝ}
    {μ : Fin (numLPCols n) → ℝ} (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx) :
    muOcc n idx μ initialCounts = 1 := by
  have hx0 := initialCounts_mem_stateSpace n; let r0 := idx.toEquiv ⟨initialCounts, hx0⟩
  have hrow := congrFun hcons r0
  have hr0 : idx.stateOf r0 = initialCounts := idx.stateOf_toEquiv _
  rw [lpConservationMatrix_mulVec_apply, lpInitialVec_apply, hr0] at hrow
  simp only [↓reduceIte] at hrow
  have hzero : ∑ k : Fin (numNonTerminalStates n),
      (lpTransitionMatrix n idx q p r0 k * μ (lpColP n (nonTerminalToStateFin n k)) +
       lpTransitionMatrix n idx q (1 - p) r0 k * μ (lpColD n (nonTerminalToStateFin n k))) = 0 :=
    Finset.sum_eq_zero (fun k _ ↦ by
      have hx'at := mem_stateSpaceAt_totalAllocations (idx.stateOf_mem (nonTerminalToStateFin n k))
      have hnot : initialCounts ∉
          stateSpaceAt ((idx.stateOf (nonTerminalToStateFin n k)).totalAllocations + 1) := by
        rw [mem_stateSpaceAt]; simp
      simp [lpTransitionMatrix_apply, hr0,
        marginalPredictiveTransition_eq_zero_of_not_mem q hx'at hnot])
  rw [hzero, sub_zero] at hrow; simpa [muOcc, hx0, r0] using hrow

/-- Any conservation-feasible vector assigns occupancy $1$ to the initial state row. -/
theorem stateRowOccupancy_initialCounts (n : ℕ) (idx : StorageMap n) {q : ArmCounts → ℝ}
    {p : ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx) :
    stateRowOccupancy n μ (idx.toEquiv ⟨initialCounts, initialCounts_mem_stateSpace n⟩) = 1 := by
  simpa [muOcc, initialCounts_mem_stateSpace n] using muOcc_initialCounts n idx hcons

private lemma muOcc_of_mem_stateSpaceAt_succ {n t : ℕ} (ht : t < n) (idx : StorageMap n)
    {q : ArmCounts → ℝ} {p : ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx)
    {y : ArmCounts} (hy : y ∈ stateSpaceAt (t + 1)) :
    muOcc n idx μ y =
      ∑ x ∈ stateSpaceAt t,
        if hx : x ∈ stateSpace n then
          marginalPredictiveTransition q y x p * μ (lpColP n (idx.toEquiv ⟨x, hx⟩)) +
          marginalPredictiveTransition q y x (1 - p) * μ (lpColD n (idx.toEquiv ⟨x, hx⟩))
        else 0 := by
  have hys : y ∈ stateSpace n := by
    rw [mem_stateSpace]; rcases mem_stateSpaceAt.mp hy with ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  let r := idx.toEquiv ⟨y, hys⟩; have hrow := congrFun hcons r
  have hr_eq : idx.stateOf r = y := idx.stateOf_toEquiv _
  rw [lpConservationMatrix_mulVec_apply, lpInitialVec_apply, hr_eq] at hrow
  have hyne : y ≠ initialCounts := fun h ↦ by
    have := (mem_stateSpaceAt.mp (h ▸ hy)).2.2; simp at this
  simp only [hyne, ↓reduceIte] at hrow
  have hinc : ∑ k : Fin (numNonTerminalStates n),
      (lpTransitionMatrix n idx q p r k * μ (lpColP n (nonTerminalToStateFin n k)) +
       lpTransitionMatrix n idx q (1 - p) r k * μ (lpColD n (nonTerminalToStateFin n k))) =
      ∑ x ∈ stateSpaceAt t,
        if hx : x ∈ stateSpace n then
          marginalPredictiveTransition q y x p * μ (lpColP n (idx.toEquiv ⟨x, hx⟩)) +
          marginalPredictiveTransition q y x (1 - p) * μ (lpColD n (idx.toEquiv ⟨x, hx⟩))
        else 0 := by
    have hterm : ∀ k : Fin (numNonTerminalStates n),
        lpTransitionMatrix n idx q p r k * μ (lpColP n (nonTerminalToStateFin n k)) +
        lpTransitionMatrix n idx q (1 - p) r k * μ (lpColD n (nonTerminalToStateFin n k)) =
        (if hx : idx.stateOf (nonTerminalToStateFin n k) ∈ stateSpace n then
          marginalPredictiveTransition q y (idx.stateOf (nonTerminalToStateFin n k)) p *
            μ (lpColP n (idx.toEquiv ⟨idx.stateOf (nonTerminalToStateFin n k), hx⟩)) +
          marginalPredictiveTransition q y (idx.stateOf (nonTerminalToStateFin n k)) (1 - p) *
            μ (lpColD n (idx.toEquiv ⟨idx.stateOf (nonTerminalToStateFin n k), hx⟩))
        else 0) := fun k ↦ by
      simp only [lpTransitionMatrix_apply, hr_eq,
        idx.stateOf_mem (nonTerminalToStateFin n k), ↓reduceDIte, idx.toEquiv_stateOf]
    simp_rw [hterm]
    have hreidx := sum_nonTerminalToStateFin n idx (fun x ↦ if hx : x ∈ stateSpace n then
      marginalPredictiveTransition q y x p * μ (lpColP n (idx.toEquiv ⟨x, hx⟩)) +
      marginalPredictiveTransition q y x (1 - p) * μ (lpColD n (idx.toEquiv ⟨x, hx⟩)) else 0)
    rw [hreidx, sum_nonTerminalStateSpace]
    refine Finset.sum_eq_single t (fun s _ hsne ↦ Finset.sum_eq_zero (fun x hx ↦ ?_))
      (fun hnot ↦ absurd (Finset.mem_range.mpr ht) hnot)
    have hynot : y ∉ stateSpaceAt (s + 1) :=
      Finset.disjoint_left.mp (disjoint_stateSpaceAt (by omega)) hy
    split_ifs <;> simp [marginalPredictiveTransition_eq_zero_of_not_mem q hx hynot]
  simp only [muOcc, hys, ↓reduceDIte]
  change stateRowOccupancy n μ r = _
  linarith

/-- Epoch sum conservation: total occupancy of $\mathcal{X}_t$ equals $1$ for every $t \le n$. -/
theorem sum_stateSpaceAt_stateRowOccupancy {n t : ℕ} (ht : t ≤ n) (idx : StorageMap n)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {p : ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx) :
    ∑ x ∈ stateSpaceAt t,
      (if hx : x ∈ stateSpace n then stateRowOccupancy n μ (idx.toEquiv ⟨x, hx⟩) else 0) = 1 := by
  change ∑ x ∈ stateSpaceAt t, muOcc n idx μ x = 1
  induction t with
  | zero => simp [stateSpaceAt_zero, muOcc_initialCounts n idx hcons]
  | succ t ih =>
    have htlt : t < n := by omega
    rw [Finset.sum_congr rfl (fun y hy ↦ muOcc_of_mem_stateSpaceAt_succ htlt idx hcons hy),
      Finset.sum_comm]
    have hinner : ∀ x ∈ stateSpaceAt t,
        (∑ y ∈ stateSpaceAt (t + 1),
          if hx : x ∈ stateSpace n then
            marginalPredictiveTransition q y x p * μ (lpColP n (idx.toEquiv ⟨x, hx⟩)) +
            marginalPredictiveTransition q y x (1 - p) * μ (lpColD n (idx.toEquiv ⟨x, hx⟩))
          else 0) = muOcc n idx μ x := by
      intro x hx
      have hnt : x ∈ nonTerminalStateSpace n := by
        rw [mem_nonTerminalStateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by omega⟩
      have hxs := mem_stateSpace_of_mem_nonTerminalStateSpace hnt
      have hlt := (idx.mem_nonTerminal_iff x hxs).mpr hnt
      simp only [hxs, ↓reduceDIte, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_marginalPredictiveTransition_eq_one hq htlt hx, one_mul, muOcc, stateRowOccupancy_def,
        hlt, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, ih (by omega)]

/-- Every conservation-feasible vector $\boldsymbol{\mu}$ satisfies $\sum_j \mu_j = n + 1$. -/
theorem sum_lpCols_eq_succ (n : ℕ) (idx : StorageMap n) {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) {p : ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx) :
    ∑ j : Fin (numLPCols n), μ j = (n + 1 : ℝ) := by
  have h1 : ∑ j : Fin (numLPCols n), μ j = ∑ r : Fin (numStates n), stateRowOccupancy n μ r := by
    rw [sum_fin_numLPCols]
    let emb : Fin (numNonTerminalStates n) ↪ Fin (numStates n) :=
      ⟨nonTerminalToStateFin n, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : ∑ k : Fin (numNonTerminalStates n), μ (lpColP n (nonTerminalToStateFin n k)) =
        ∑ r : Fin (numStates n), if r.val < numNonTerminalStates n then μ (lpColP n r) else 0 := by
      have hmap : ∑ r : Fin (numStates n),
          (if r.val < numNonTerminalStates n then μ (lpColP n r) else 0) =
          ∑ r ∈ Finset.univ.map emb,
            (if r.val < numNonTerminalStates n then μ (lpColP n r) else 0) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) (fun r _ hrnot ↦ ?_)
        have hrge : ¬ r.val < numNonTerminalStates n := fun hrlt ↦
          hrnot (Finset.mem_map.mpr ⟨⟨r.val, hrlt⟩, Finset.mem_univ _,
            Fin.ext (val_nonTerminalToStateFin n ⟨r.val, hrlt⟩)⟩)
        simp [hrge]
      rw [hmap, Finset.sum_map]; refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      have hemb : emb k = nonTerminalToStateFin n k := rfl; simp [hemb, k.isLt]
    rw [hsub, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun r _ ↦ by rw [stateRowOccupancy_def]; split_ifs <;> ring)
  have h2 : ∑ r : Fin (numStates n), stateRowOccupancy n μ r =
      ∑ x ∈ stateSpace n, muOcc n idx μ x := by
    rw [← sum_stateOf n idx (muOcc n idx μ)]
    exact Finset.sum_congr rfl (fun r _ ↦ by simp [muOcc, idx.stateOf_mem])
  have hsum : ∀ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t, muOcc n idx μ x = 1 :=
    fun t ht ↦ sum_stateSpaceAt_stateRowOccupancy (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
      idx hq hcons
  rw [h1, h2, sum_stateSpace, Finset.sum_congr rfl hsum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; rfl

private lemma pathWeight_mul_eq_muOcc_of_agree {n : ℕ} (idx : StorageMap n) {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) {p : ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx) (hμ : ∀ j, 0 ≤ μ j)
    {π : MarkovPolicy}
    (hagree : ∀ (x : ArmCounts) (hx : x ∈ nonTerminalStateSpace n),
      let r := idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩
      0 < μ (lpColP n r) + μ (lpColD n r) →
        π x = (p * μ (lpColP n r) + (1 - p) * μ (lpColD n r)) /
          (μ (lpColP n r) + μ (lpColD n r))) :
    ∀ {t : ℕ}, t ≤ n → ∀ {x : ArmCounts}, x ∈ stateSpaceAt t →
      pathWeight π t x * q x = muOcc n idx μ x := by
  intro t ht; induction t with
  | zero =>
    intro x hx; have hx0 : x = initialCounts := by simpa [stateSpaceAt_zero] using hx
    subst hx0; rw [pathWeight_zero]; simp [(isMarginalLikelihood_def n q |>.mp hq).1,
      muOcc_initialCounts n idx hcons]
  | succ t ih =>
    intro y hy; have htlt : t < n := by omega
    rw [muOcc_of_mem_stateSpaceAt_succ htlt idx hcons hy,
      ← sum_pathWeight_mul_marginalPredictiveTransition hq htlt π y]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    have hnt : x ∈ nonTerminalStateSpace n := by
      rw [mem_nonTerminalStateSpace]; rcases mem_stateSpaceAt.mp hx with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩
    have hxs := mem_stateSpace_of_mem_nonTerminalStateSpace hnt
    let r := idx.toEquiv ⟨x, hxs⟩; have hlt := (idx.mem_nonTerminal_iff x hxs).mpr hnt
    have hih : pathWeight π t x * q x = μ (lpColP n r) + μ (lpColD n r) := by
      simpa [muOcc, hxs, stateRowOccupancy_def, hlt, r] using ih (by omega) hx
    simp only [hxs, ↓reduceDIte]
    change pathWeight π t x * q x * marginalPredictiveTransition q y x (π x) =
      marginalPredictiveTransition q y x p * μ (lpColP n r) +
      marginalPredictiveTransition q y x (1 - p) * μ (lpColD n r)
    rw [hih]
    by_cases hpos : 0 < μ (lpColP n r) + μ (lpColD n r)
    · have hne : μ (lpColP n r) + μ (lpColD n r) ≠ 0 := ne_of_gt hpos
      have hsplit : (p * μ (lpColP n r) + (1 - p) * μ (lpColD n r)) /
          (μ (lpColP n r) + μ (lpColD n r)) =
          (μ (lpColP n r) / (μ (lpColP n r) + μ (lpColD n r))) * p +
            (1 - μ (lpColP n r) / (μ (lpColP n r) + μ (lpColD n r))) * (1 - p) := by
        field_simp; ring
      rw [hagree x hnt hpos, hsplit, marginalPredictiveTransition_convex_combo]; field_simp; ring
    · have h1 : μ (lpColP n r) = 0 := le_antisymm (by linarith [hμ (lpColD n r)]) (hμ _)
      have h2 : μ (lpColD n r) = 0 := le_antisymm (by linarith [hμ (lpColP n r)]) (hμ _)
      simp [h1, h2]

/-- Any Markov policy $\pi$ matching the occupancy ratio on all positive-occupancy non-terminal
states achieves expected total reward equal to $\boldsymbol{\mu}^\top \boldsymbol{r}$. -/
theorem expectedTotalReward_eq_dotProduct_of_agree {n : ℕ} (idx : StorageMap n)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {p : ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx) (hμ : ∀ j, 0 ≤ μ j)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {π : MarkovPolicy}
    (hagree : ∀ (x : ArmCounts) (hx : x ∈ nonTerminalStateSpace n),
      let row := idx.toEquiv ⟨x, mem_stateSpace_of_mem_nonTerminalStateSpace hx⟩
      0 < μ (lpColP n row) + μ (lpColD n row) →
        π x = (p * μ (lpColP n row) + (1 - p) * μ (lpColD n row)) /
          (μ (lpColP n row) + μ (lpColD n row))) :
    expectedTotalReward n q r π = μ ⬝ᵥ lpRewardVec n idx p r := by
  rw [expectedTotalReward_def, dotProduct_lpRewardVec, ← Finset.sum_add_distrib]
  have hlhs : ∑ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t, pathWeight π t x * q x * r x (π x) =
      ∑ t ∈ Finset.range (n + 1), ∑ x ∈ stateSpaceAt t,
        pathWeight π x.totalAllocations x * q x * r x (π x) :=
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun x hx ↦ by
      rw [ArmCounts.totalAllocations_eq_of_mem_stateSpaceAt hx]))
  rw [hlhs, ← sum_stateSpace, ← Finset.sum_coe_sort (stateSpace n)]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_); let row := idx.toEquiv x
  have hxle : x.1.totalAllocations ≤ n := by
    rw [ArmCounts.totalAllocations_def]; exact (mem_stateSpace.mp x.2).2.2
  have hocc := pathWeight_mul_eq_muOcc_of_agree idx hq hcons hμ hagree
    hxle (mem_stateSpaceAt_totalAllocations x.2)
  simp only [muOcc, x.2, ↓reduceDIte, Subtype.coe_eta] at hocc
  by_cases hnt : x.1 ∈ nonTerminalStateSpace n
  · have hlt := (idx.mem_nonTerminal_iff x.1 x.2).mpr hnt
    rw [stateRowOccupancy_def] at hocc; simp only [hlt, ↓reduceIte] at hocc
    simp only [hnt, ↓reduceIte]
    change pathWeight π x.1.totalAllocations x.1 * q x.1 * r x.1 (π x.1) =
        μ (lpColP n row) * r x.1 p + μ (lpColD n row) * r x.1 (1 - p)
    rw [hocc]
    by_cases hpos : 0 < μ (lpColP n row) + μ (lpColD n row)
    · have hne : μ (lpColP n row) + μ (lpColD n row) ≠ 0 := ne_of_gt hpos
      have hsplit : (p * μ (lpColP n row) + (1 - p) * μ (lpColD n row)) /
          (μ (lpColP n row) + μ (lpColD n row)) =
          (μ (lpColP n row) / (μ (lpColP n row) + μ (lpColD n row))) * p +
            (1 - μ (lpColP n row) / (μ (lpColP n row) + μ (lpColD n row))) * (1 - p) := by
        field_simp; ring
      rw [hagree x.1 hnt hpos, hsplit, hr.convex_combo]; field_simp; ring
    · have h1 : μ (lpColP n row) = 0 := le_antisymm (by linarith [hμ (lpColD n row)]) (hμ _)
      have h2 : μ (lpColD n row) = 0 := le_antisymm (by linarith [hμ (lpColP n row)]) (hμ _)
      simp only [row, h1, h2, zero_mul, add_zero]
  · have hge : ¬ row.val < numNonTerminalStates n :=
      fun hlt ↦ hnt ((idx.mem_nonTerminal_iff x.1 x.2).mp hlt)
    have hxterm : x.1 ∈ stateSpaceAt n :=
      (Finset.mem_union.mp (stateSpace_eq_union n ▸ x.2)).resolve_left hnt
    rw [stateRowOccupancy_def] at hocc; simp only [row, hge, ↓reduceIte] at hocc
    simp only [hnt, ↓reduceIte, zero_add]
    change pathWeight π x.1.totalAllocations x.1 * q x.1 * r x.1 (π x.1) =
        μ (lpColD n row) * r x.1 (1 - p)
    rw [hocc, (isActionAffine_def n r |>.mp hr).2 x.1 hxterm (π x.1) (1 - p)]

/-- Exact occupancy recovery for `occupancyToPolicy` on $\mathcal{X}_t$ ($t \le n$). -/
theorem pathWeight_occupancyToPolicy_mul_eq {n t : ℕ} (ht : t ≤ n) (idx : StorageMap n)
    {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q) {p : ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx) (hμ : ∀ j, 0 ≤ μ j)
    {x : ArmCounts} (hx : x ∈ stateSpaceAt t) (hxs : x ∈ stateSpace n) :
    pathWeight (occupancyToPolicy n idx p μ) t x * q x =
      stateRowOccupancy n μ (idx.toEquiv ⟨x, hxs⟩) := by
  have h := pathWeight_mul_eq_muOcc_of_agree idx hq hcons hμ
    (π := occupancyToPolicy n idx p μ) (fun y hy hpos ↦ by
      have hys := mem_stateSpace_of_mem_nonTerminalStateSpace hy
      simp [occupancyToPolicy_apply, hys, hpos]) ht hx
  simpa [muOcc, hxs] using h

/-- Expected total reward under `occupancyToPolicy` equals $\boldsymbol{\mu}^\top
\boldsymbol{r}$. -/
theorem expectedTotalReward_occupancyToPolicy (n : ℕ) (idx : StorageMap n) {q : ArmCounts → ℝ}
    (hq : IsMarginalLikelihood n q) {p : ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hcons : lpConservationMatrix n idx q p *ᵥ μ = lpInitialVec n idx) (hμ : ∀ j, 0 ≤ μ j)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) :
    expectedTotalReward n q r (occupancyToPolicy n idx p μ) = μ ⬝ᵥ lpRewardVec n idx p r :=
  expectedTotalReward_eq_dotProduct_of_agree idx hq hcons hμ hr (fun y hy hpos ↦ by
    have hys := mem_stateSpace_of_mem_nonTerminalStateSpace hy
    simp [occupancyToPolicy_apply, hys, hpos])

/-- If $\boldsymbol{\mu}$ is LP-feasible, then `occupancyToPolicy n idx p μ` is CMDP-feasible. -/
theorem isFeasibleCMDP_occupancyToPolicy {C : Type*} (Cset : Finset C) (n : ℕ)
    (idx : StorageMap n) {q : ArmCounts → ℝ} {p : ℝ} (hp12 : 1 / 2 ≤ p)
    (hq : IsMarginalLikelihood n q)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hfeas : IsFeasibleCMDP_LP Cset n idx q p (fun c ↦ transformedReward q (qc c) (rc c)) Vc μ) :
    IsFeasibleCMDP Cset n p qc rc Vc (occupancyToPolicy n idx p μ) := by
  rw [isFeasibleCMDP_LP_def] at hfeas
  rcases hfeas with ⟨hcons, hle, hμ⟩
  refine (isFeasibleCMDP_def Cset n p qc rc Vc (occupancyToPolicy n idx p μ)).mpr
    ⟨isAdmissiblePolicy_occupancyToPolicy n idx hp12 hμ, fun c hc ↦ ?_⟩
  rw [← expectedTotalReward_transformedReward_eq n (isMarginalLikelihood_def n q |>.mp hq).2.1
    (habs c hc), expectedTotalReward_occupancyToPolicy n idx hq hcons hμ
    ((hrc c hc).transformedReward q (qc c))]
  exact hle c hc

/-- Optimality transfer from the occupancy LP to the CMDP. -/
theorem isOptimalCMDP_occupancyToPolicy {C : Type*} (Cset : Finset C) (n : ℕ)
    (idx : StorageMap n) {q : ArmCounts → ℝ} {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    (hq : IsMarginalLikelihood n q) {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c))
    {Vc : C → ℝ} {μ : Fin (numLPCols n) → ℝ}
    (hopt : IsOptimalCMDP_LP Cset n idx q p r
      (fun c ↦ transformedReward q (qc c) (rc c)) Vc μ) :
    IsOptimalCMDP Cset n p q r qc rc Vc (occupancyToPolicy n idx p μ) := by
  rw [isOptimalCMDP_LP_def] at hopt
  rcases hopt with ⟨hfeas, hmax⟩
  refine (isOptimalCMDP_def Cset n p q r qc rc Vc (occupancyToPolicy n idx p μ)).mpr
    ⟨isFeasibleCMDP_occupancyToPolicy Cset n idx hp12 hq habs hrc hfeas, fun π' hπ' ↦ ?_⟩
  have hLP' := isFeasibleCMDP_LP_policyOccupancy Cset n idx hp1 hq habs hrc hπ'
  have hπ'_adm := (isFeasibleCMDP_def Cset n p qc rc Vc π' |>.mp hπ').1
  rw [← policyOccupancy_dotProduct_lpRewardVec n idx q p hr hπ'_adm,
    expectedTotalReward_occupancyToPolicy n idx hq hfeas.mulVec_eq hfeas.nonneg hr]
  exact hmax _ hLP'

end Papers.arxiv_2401_15694
