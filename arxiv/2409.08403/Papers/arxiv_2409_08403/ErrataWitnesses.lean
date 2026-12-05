module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Medal, Samuel Affar, "A Successive
   Refinement for Solving Stochastic Programs with Decision-Dependent Random Capacities",
   arXiv:2409.08403, https://arxiv.org/abs/2409.08403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08403.Algorithm
public import Papers.arxiv_2409_08403.GridBenchmarks


import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Errata Witnesses and Mathematical Discrepancy Analysis

This module constructs explicit counterexamples on the genuine `RecourseLP`, `InterdictionNetwork`,
`gridInterdictionNetwork`, and `SupportPartitionTree` structures—each satisfying every standing
assumption of Hugh Medal and Samuel Affar, *A Successive Refinement for Solving Stochastic Programs
with Decision-Dependent Random Capacities* (`arXiv:2409.08403`)—together with verified repairs,
proved under standard Lean axioms:

1. **Penalized formulation (`verbatimPenalizedVal`, `verbatim_penalized_discrepancy_binary`,
   `no_concave_exact_extension_for_multiLevel`)**:
   - On the binary complete-recourse LP `RecourseLP 1 1 2` (`W = [1, 1]`, `b = ![1]`,
     `q = ![0, 10]`, `u = ![1]`, `M = ![10]`), the uncapacitated penalty `\xi^\top M y` produces
     `0 < 10` at `\xi = 0`, `10 > 0` at `\xi = 1`, and fails the upper-bound inequality (`5 / 2 <
     15 / 2`), whereas `RecourseLP.penalizedRecourseVal` agrees at `{0, 1}` and restores the upper
     bound.
   - On the multi-level complete-recourse LP `RecourseLP 2 1 4` (`K = 2`, recourse values `5, 1, 0`
     at `\xi = 0, 1, 2`), no concave function on `[0, 2]` can match `recourseVal` at all three
     discrete support points (`5 / 2 > 1`).
2. **Component selection rule (`kappaWeightedChildGap`, `selectMinKappaWeightedCoord`,
   `exists_section52_selection_discrepancy`)**:
   - On the `n = 2, K = 1` complete-recourse LP with `b = ![5 / 4]`, `q = ![0, 1, 3]`,
     `M = ![3, 2]`, and marginals `p_0 = (3 / 4, 1 / 4)`, `p_1 = (9 / 10, 1 / 10)`, both
     `selectMinExpectedGapCoord` and `selectMinKappaWeightedCoord` select `i = 1`, while
     `selectMinRefinedGapCoord` selects `i = 0` with strictly smaller post-refinement total gap
     (`3 / 80 < 9 / 160`).
3. **Flow-conservation sign (`IsVerbatimFlowConserve`,
   `verbatimFlowConserve_forces_zero_on_grid3x3`)**:
   - Outflow-minus-inflow set equal to `-y_{ts}` at `s` and `y_{ts}` at `t` forces `y_{ts} = 0` on
     any network lacking incoming arcs at `s` (in particular on the `3 × 3` grid network, whose
     true max-flow and cut-dual optimum equal `3`).
4. **Cut-dual tree bound orientation (`interdict_cutDual_tree_is_upper_bound`,
   `exists_interdict_tree_upper_exceeds_true_opt`)**:
   - Because `maxFlowVal` and `cutDualInfVal` are concave in `\xi`, evaluating `cutDualInfVal` at
     partition-tree leaf expectations upper-bounds the true expected max-flow; on a 2-arc series
     network with independent failures `p = (1 / 2, 1 / 2)`, the root cut-dual value `1 / 2`
     strictly exceeds `z^* = 1 / 4`.
5. **Penalized max-flow objective sign (`InterdictionNetwork.verbatimPenalizedMaxFlowVal`,
   `verbatimPenalizedMaxFlowVal_discrepancy`)**:
   - Subtracting `(1 - \xi_k) y_k` instead of `\xi_k y_k` yields `0 < 1` at `\xi = 0` and `1 > 0`
     at `\xi = 1` on a unit-capacity 1-arc network, whereas
     `InterdictionNetwork.penalizedMaxFlowVal` matches `maxFlowVal` at both binary points.

## Main declarations

- `verbatimPenalizedVal`, `verbatimPenalizedVal_def`, `verbatimPenalizedVal_apply`,
  `verbatim_penalized_discrepancy_binary`, `no_concave_exact_extension_for_multiLevel`.
- `kappaWeightedChildGap`, `kappaWeightedChildGap_def`, `kappaWeightedChildGap_apply`,
  `selectMinKappaWeightedCoord`, `selectMinKappaWeightedCoord_spec`,
  `exists_section52_selection_discrepancy`.
- `IsVerbatimFlowConserve`, `isVerbatimFlowConserve_def`, `isVerbatimFlowConserve_iff`,
  `verbatimFlowConserve_eq_zero_of_no_inflow_at_s`, `verbatimFlowConserve_forces_zero_on_grid3x3`.
- `interdict_cutDual_tree_is_upper_bound`, `interdict_cutDual_tree_is_upper_bound_of_equiv`,
  `exists_interdict_tree_upper_exceeds_true_opt`.
- `InterdictionNetwork.verbatimPenalizedMaxFlowVal`,
  `InterdictionNetwork.verbatimPenalizedMaxFlowVal_def`,
  `InterdictionNetwork.verbatimPenalizedMaxFlowVal_apply`,
  `verbatimPenalizedMaxFlowVal_discrepancy`.

## Source correspondence

Witnesses compiled source discrepancies in `ArXiV.tex`:
- Section 4.1–4.2 (lines 229–239, 296, 357, 367): `\eqref{mod:penalty-mvp}`, `\eqref{eqn:ub}`,
  and multi-level concave extension claims.
- Section 5.2 and Algorithm 1 (lines 424 and 453): component selection objective.
- Section 6.1 (lines 486, 490, 502–513, 517, 518): `\eqref{flow-conserve}`,
  `\eqref{mod:interdict-epi}`, and `\eqref{mod:max-flow-penalty-recourse}`.

## Formalization Notes

Documents and witnesses the five compiled source discrepancies summarized above alongside their
verified mathematical repairs (`RecourseLP.penalizedRecourseVal`, `refinedChildGapSum`,
`nonnegFlow_iff_outflow_sub_inflow`, `interdict_cutDual_tree_is_upper_bound`, and
`InterdictionNetwork.penalizedMaxFlowVal`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2409_08403

/-! ### 1. Penalized formulation and multi-level non-concavity -/

section PenalizedFormulationErrata

/-- Penalized recourse expression without static upper capacity bounds `y_i ≤ u_i` and with
penalty term `+\sum_i \xi_i M_i y_i`. -/
noncomputable def verbatimPenalizedVal {m n n₂ : ℕ} (P : RecourseLP m n n₂) (M : Fin n → ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  sInf ((fun y ↦ P.q ⬝ᵥ y + ∑ i : Fin n, ξ i * M i * y (Fin.castLE P.hn i)) ''
    {y : Fin n₂ → ℝ | P.W *ᵥ y = P.b ∧ ∀ j : Fin n₂, 0 ≤ y j})

lemma verbatimPenalizedVal_def {m n n₂ : ℕ} (P : RecourseLP m n n₂) (M : Fin n → ℝ)
    (ξ : Fin n → ℝ) :
    verbatimPenalizedVal P M ξ =
      sInf ((fun y ↦ P.q ⬝ᵥ y + ∑ i : Fin n, ξ i * M i * y (Fin.castLE P.hn i)) ''
        {y : Fin n₂ → ℝ | P.W *ᵥ y = P.b ∧ ∀ j : Fin n₂, 0 ≤ y j}) := rfl

@[simp, grind =] lemma verbatimPenalizedVal_apply {m n n₂ : ℕ} (P : RecourseLP m n n₂)
    (M : Fin n → ℝ) (ξ : Fin n → ℝ) :
    verbatimPenalizedVal P M ξ =
      sInf ((fun y ↦ P.q ⬝ᵥ y + ∑ i : Fin n, ξ i * M i * y (Fin.castLE P.hn i)) ''
        {y : Fin n₂ → ℝ | P.W *ᵥ y = P.b ∧ ∀ j : Fin n₂, 0 ≤ y j}) := rfl

private noncomputable def binaryPenaltyLP : RecourseLP 1 1 2 where
  hn := by decide
  q := ![0, 10]
  W := Matrix.of fun _ _ ↦ 1
  b := ![1]
  u := ![1]

private lemma binaryPenaltyLP_isFeasible_iff (ξ : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    binaryPenaltyLP.IsFeasible ξ y ↔ y 0 + y 1 = 1 ∧ y 0 ≤ ξ 0 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 := by
  rw [RecourseLP.isFeasible_iff]
  refine ⟨fun ⟨hW, hCap, hy0⟩ ↦ ⟨?_, ?_, hy0 0, hy0 1⟩,
      fun ⟨hsum, h0, hy0, hy1⟩ ↦ ⟨funext fun r ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simpa [binaryPenaltyLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hW 0
  · simpa [binaryPenaltyLP] using hCap 0
  · fin_cases r; simpa [binaryPenaltyLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hsum
  · fin_cases i; simpa [binaryPenaltyLP] using h0
  · fin_cases j <;> assumption

private lemma binaryPenaltyLP_isDualFeasible (α₀ β₀ : ℝ) (hβ : 0 ≤ β₀) (h0 : α₀ - β₀ ≤ 0)
    (h1 : α₀ ≤ 10) :
    binaryPenaltyLP.IsDualFeasible (fun _ ↦ α₀) ![β₀] := by
  rw [RecourseLP.isDualFeasible_iff]
  refine ⟨fun i ↦ by fin_cases i; exact hβ, fun j ↦ ?_⟩
  fin_cases j
  · simpa [binaryPenaltyLP, Matrix.mulVec, dotProduct] using by linarith
  · simpa [binaryPenaltyLP, Matrix.mulVec, dotProduct] using h1

private lemma binaryPenaltyLP_recourseVal_eq {ξ₀ : ℝ} (h0 : 0 ≤ ξ₀) (h1 : ξ₀ ≤ 1) :
    binaryPenaltyLP.recourseVal ![ξ₀] = 10 * (1 - ξ₀) := by
  have hP : binaryPenaltyLP.IsFeasible ![ξ₀] ![ξ₀, 1 - ξ₀] :=
    (binaryPenaltyLP_isFeasible_iff _ _).mpr ⟨by simp, by simp, h0, by simp [h1]⟩
  have hD := binaryPenaltyLP_isDualFeasible 10 10 (by norm_num) (by norm_num) (by norm_num)
  have hq : binaryPenaltyLP.q ⬝ᵥ ![ξ₀, 1 - ξ₀] = 10 * (1 - ξ₀) := by
    simp [binaryPenaltyLP, dotProduct, Fin.sum_univ_two]
  have hd : binaryPenaltyLP.dualObj ![ξ₀] (fun _ ↦ 10) ![10] = 10 * (1 - ξ₀) := by
    rw [RecourseLP.dualObj_apply]; simp [binaryPenaltyLP, dotProduct]; ring
  exact le_antisymm
    (hq ▸ binaryPenaltyLP.recourseVal_le (binaryPenaltyLP.bddBelow_of_dualFeasible ⟨_, _, hD⟩ _) hP)
    (hd ▸ binaryPenaltyLP.le_recourseVal ⟨_, hP⟩ fun _ hy ↦
      binaryPenaltyLP.weak_duality_recourse hy hD)

private lemma binaryPenaltyLP_verbatim_eval {ξ₀ val : ℝ} (hMin : val = min (10 * ξ₀) 10)
    (hξ0 : 0 ≤ ξ₀) :
    verbatimPenalizedVal binaryPenaltyLP ![10] ![ξ₀] = val := by
  rw [verbatimPenalizedVal_apply]
  have hObjEq : ∀ y : Fin 2 → ℝ,
      binaryPenaltyLP.q ⬝ᵥ y +
          ∑ i : Fin 1, (![ξ₀] : Fin 1 → ℝ) i * (![10] : Fin 1 → ℝ) i *
            y (Fin.castLE binaryPenaltyLP.hn i) =
        10 * y 1 + 10 * ξ₀ * y 0 := fun y ↦ by
    have hc0 : Fin.castLE binaryPenaltyLP.hn 0 = (0 : Fin 2) := rfl
    rw [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [binaryPenaltyLP, hc0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hWiff : ∀ y : Fin 2 → ℝ,
      (binaryPenaltyLP.W *ᵥ y = binaryPenaltyLP.b ∧ ∀ j : Fin 2, 0 ≤ y j) ↔
        y 0 + y 1 = 1 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 := fun y ↦ by
    refine ⟨fun ⟨hW, hy⟩ ↦ ⟨?_, hy 0, hy 1⟩, fun ⟨hs, hy0, hy1⟩ ↦ ⟨funext fun r ↦ ?_, fun j ↦ ?_⟩⟩
    · simpa [binaryPenaltyLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hW 0
    · fin_cases r; simpa [binaryPenaltyLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hs
    · fin_cases j <;> assumption
  let yStar : Fin 2 → ℝ := if ξ₀ ≤ 1 then ![1, 0] else ![0, 1]
  have hyStar : binaryPenaltyLP.W *ᵥ yStar = binaryPenaltyLP.b ∧ ∀ j : Fin 2, 0 ≤ yStar j := by
    dsimp only [yStar]; split_ifs <;> exact (hWiff _).mpr (by norm_num)
  have hAtt : 10 * yStar 1 + 10 * ξ₀ * yStar 0 = val := by
    rw [hMin]; dsimp only [yStar]; split_ifs with h
    · rw [min_eq_left (by linarith)]; simp
    · rw [min_eq_right (by linarith)]; simp
  have hBdd : ∀ y : Fin 2 → ℝ,
      (binaryPenaltyLP.W *ᵥ y = binaryPenaltyLP.b ∧ ∀ j : Fin 2, 0 ≤ y j) →
      val ≤ 10 * y 1 + 10 * ξ₀ * y 0 := by
    intro y hy
    obtain ⟨hs, hy0, hy1⟩ := (hWiff y).mp hy
    rw [hMin]
    by_cases h : ξ₀ ≤ 1
    · rw [min_eq_left (by linarith)]
      nlinarith
    · rw [min_eq_right (by linarith)]
      nlinarith
  have hBddS : BddBelow ((fun y ↦ binaryPenaltyLP.q ⬝ᵥ y +
        ∑ i : Fin 1, (![ξ₀] : Fin 1 → ℝ) i * (![10] : Fin 1 → ℝ) i *
          y (Fin.castLE binaryPenaltyLP.hn i)) ''
        {y : Fin 2 → ℝ | binaryPenaltyLP.W *ᵥ y = binaryPenaltyLP.b ∧ ∀ j : Fin 2, 0 ≤ y j}) :=
    ⟨val, fun _ ⟨y, hy, heq⟩ ↦ by subst heq; dsimp only; rw [hObjEq]; exact hBdd y hy⟩
  have hMem : val ∈ (fun y ↦ binaryPenaltyLP.q ⬝ᵥ y +
        ∑ i : Fin 1, (![ξ₀] : Fin 1 → ℝ) i * (![10] : Fin 1 → ℝ) i *
          y (Fin.castLE binaryPenaltyLP.hn i)) ''
        {y : Fin 2 → ℝ | binaryPenaltyLP.W *ᵥ y = binaryPenaltyLP.b ∧ ∀ j : Fin 2, 0 ≤ y j} :=
    ⟨yStar, hyStar, by dsimp only; rw [hObjEq, hAtt]⟩
  refine le_antisymm (csInf_le hBddS hMem) (le_csInf ⟨val, hMem⟩ ?_)
  rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [hObjEq]; exact hBdd y hy

/-- **Binary penalized formulation discrepancy**: on the complete-recourse LP `binaryPenaltyLP`
with global dual-optimal multipliers `α = ![10], β = ![10] ≤ M = ![10]`, the uncapacitated
penalized objective with `+\xi^\top M y` swaps the binary endpoint values (`0 < 10` at `\xi = 0`,
`10 > 0` at `\xi = 1`) and violates the mean-value upper bound (`5 / 2 < 15 / 2`), whereas
`RecourseLP.penalizedRecourseVal` matches `recourseVal` at both binary endpoints and upper-bounds
the true expectation. -/
theorem verbatim_penalized_discrepancy_binary :
    ∃ (P : RecourseLP 1 1 2) (M : Fin 1 → ℝ) (f : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (x₀ : Fin 1 → Fin 2 → ℝ),
      P.W = Matrix.of (fun _ _ ↦ 1) ∧ P.b = ![1] ∧ P.q = ![0, 10] ∧ P.u = ![1] ∧ M = ![10] ∧
      (∀ ξ ∈ Optimization.supportBox 1 1, ∃ y, P.IsFeasible ξ y) ∧
      (∃ α β, (∀ ξ ∈ Optimization.supportBox 1 1, P.IsDualOptimal ξ α β) ∧
        ∀ i, β i ≤ M i) ∧
      (∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) ∧
      IsOneHotBinary x₀ ∧
      verbatimPenalizedVal P M ![0] = 0 ∧
      P.recourseVal ![0] = 10 ∧
      verbatimPenalizedVal P M ![0] < P.recourseVal ![0] ∧
      P.recourseVal ![1] = 0 ∧
      verbatimPenalizedVal P M ![1] = 10 ∧
      P.recourseVal ![1] < verbatimPenalizedVal P M ![1] ∧
      recourseExpectation f P.recourseVal x₀ = 15 / 2 ∧
      verbatimPenalizedVal P M (meanCapacityVec f x₀) = 5 / 2 ∧
      verbatimPenalizedVal P M (meanCapacityVec f x₀) <
        recourseExpectation f P.recourseVal x₀ ∧
      P.penalizedRecourseVal M ![0] = P.recourseVal ![0] ∧
      P.penalizedRecourseVal M ![1] = P.recourseVal ![1] ∧
      recourseExpectation f P.recourseVal x₀ ≤
        P.penalizedRecourseVal M (meanCapacityVec f x₀) := by
  let P : RecourseLP 1 1 2 := binaryPenaltyLP
  let M : Fin 1 → ℝ := ![10]
  let f : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ κ _ ↦ if κ = 0 then 3 / 4 else 1 / 4
  let x₀ : Fin 1 → Fin 2 → ℝ := ((oneHotEquiv 1 1).symm ![0]).1
  have hP : ∀ ξ ∈ Optimization.supportBox 1 1, ∃ y, P.IsFeasible ξ y := fun ξ hξ ↦
    ⟨![0, 1], (binaryPenaltyLP_isFeasible_iff ξ _).mpr ⟨by norm_num, (hξ 0).1, le_rfl, zero_le_one⟩⟩
  have hD : binaryPenaltyLP.IsDualFeasible (fun _ ↦ 10) ![10] :=
    binaryPenaltyLP_isDualFeasible 10 10 (by norm_num) (by norm_num) (by norm_num)
  have hOptAll : ∀ ξ ∈ Optimization.supportBox 1 1, P.IsDualOptimal ξ (fun _ ↦ 10) ![10] := by
    intro ξ hξ
    refine ⟨hD, fun α' β' hD' ↦ ?_⟩
    have hy : P.IsFeasible ξ ![ξ 0, 1 - ξ 0] :=
      (binaryPenaltyLP_isFeasible_iff ξ _).mpr
        ⟨by simp, le_rfl, (hξ 0).1, sub_nonneg.mpr (by simpa using (hξ 0).2)⟩
    have hEq : P.q ⬝ᵥ ![ξ 0, 1 - ξ 0] = P.dualObj ξ (fun _ ↦ 10) ![10] := by
      rw [RecourseLP.dualObj_apply]
      simp [P, binaryPenaltyLP, dotProduct, Fin.sum_univ_two]; ring
    exact (P.weak_duality_recourse hy hD').trans_eq hEq
  have hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l) := fun _ _ ↦
    ⟨fun κ ↦ by fin_cases κ <;> norm_num [f],
      by rw [Fin.sum_univ_two]; norm_num [f]⟩
  have hx₀ : IsOneHotBinary x₀ := ((oneHotEquiv 1 1).symm ![0]).2
  have hm : discreteMarginalProb f x₀ = fun _ κ ↦ if κ = 0 then 3 / 4 else 1 / 4 := by
    ext i κ; rw [discreteMarginalProb_eq_of_isOneHot f hx₀ i κ]
  have hMean : meanCapacityVec f x₀ = ![1 / 4] := by
    ext i; rw [meanCapacityVec_apply, hm, Fin.sum_univ_two]; fin_cases i; norm_num
  have hRec0 : P.recourseVal ![0] = 10 := by
    simpa [P] using (binaryPenaltyLP_recourseVal_eq le_rfl zero_le_one).trans (by norm_num)
  have hRec1 : P.recourseVal ![1] = 0 := by
    simpa [P] using (binaryPenaltyLP_recourseVal_eq zero_le_one le_rfl).trans (by norm_num)
  have hVerb0 : verbatimPenalizedVal P M ![0] = 0 :=
    binaryPenaltyLP_verbatim_eval (by norm_num) le_rfl
  have hVerb1 : verbatimPenalizedVal P M ![1] = 10 :=
    binaryPenaltyLP_verbatim_eval (by norm_num) zero_le_one
  have hVerbMean : verbatimPenalizedVal P M (meanCapacityVec f x₀) = 5 / 2 := by
    rw [hMean]; exact binaryPenaltyLP_verbatim_eval (by norm_num) (by norm_num)
  have hExp : recourseExpectation f P.recourseVal x₀ = 15 / 2 := by
    rw [recourseExpectation_apply]
    let e : (Fin 1 → Fin 2) ≃ Fin 2 :=
      { toFun := fun ξ ↦ ξ 0, invFun := fun κ _ ↦ κ
        left_inv := fun ξ ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    have hSum :
        ∑ ξ : Fin 1 → Fin 2, discreteProdLaw f x₀ ξ * P.recourseVal (fun i ↦ (ξ i : ℝ)) =
          ∑ κ : Fin 2,
            (if κ = 0 then (3 / 4 : ℝ) else 1 / 4) * P.recourseVal ![(κ : ℝ)] := by
      refine Fintype.sum_equiv e _ _ fun ξ ↦ ?_
      rw [discreteProdLaw_apply, Fin.prod_univ_one, hm]
      have hξEq : (fun i : Fin 1 ↦ (ξ i : ℝ)) = ![(ξ 0 : ℝ)] := by
        ext i; fin_cases i; rfl
      rw [hξEq]; rfl
    rw [hSum, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Fin.val_zero, Nat.cast_zero, one_ne_zero, Fin.val_one,
      Nat.cast_one]
    rw [hRec0, hRec1]; norm_num
  have hBin0 : P.penalizedRecourseVal M ![0] = P.recourseVal ![0] := by
    have h0 : (fun i : Fin 1 ↦ ((fun _ ↦ (0 : Fin 2)) i : ℝ)) = ![0] := by
      ext i; fin_cases i; simp
    rw [← h0]
    exact P.penalizedRecourseVal_eq_recourseVal_on_binary (fun _ ↦ 0)
      (fun i ↦ by fin_cases i; simp [P, binaryPenaltyLP])
      (hP _ (Optimization.gridPoint_mem_supportBox _))
      ⟨_, _, hOptAll _ (Optimization.gridPoint_mem_supportBox _), fun i ↦ by fin_cases i; rfl⟩
  have hBin1 : P.penalizedRecourseVal M ![1] = P.recourseVal ![1] := by
    have h1 : (fun i : Fin 1 ↦ ((fun _ ↦ (1 : Fin 2)) i : ℝ)) = ![1] := by
      ext i; fin_cases i; simp
    rw [← h1]
    exact P.penalizedRecourseVal_eq_recourseVal_on_binary (fun _ ↦ 1)
      (fun i ↦ by fin_cases i; simp [P, binaryPenaltyLP])
      (hP _ (Optimization.gridPoint_mem_supportBox _))
      ⟨_, _, hOptAll _ (Optimization.gridPoint_mem_supportBox _), fun i ↦ by fin_cases i; rfl⟩
  have hPenUb : recourseExpectation f P.recourseVal x₀ ≤
      P.penalizedRecourseVal M (meanCapacityVec f x₀) :=
    recourseExpectation_le_penalized_mvp P hf hx₀
      (fun i ↦ by fin_cases i; simp [P, binaryPenaltyLP])
      (fun ξ ↦ hP _ (Optimization.gridPoint_mem_supportBox ξ))
      fun ξ ↦ ⟨_, _, hOptAll _ (Optimization.gridPoint_mem_supportBox ξ),
        fun i ↦ by fin_cases i; rfl⟩
  exact ⟨P, M, f, x₀, rfl, rfl, rfl, rfl, rfl, hP, ⟨_, _, hOptAll, fun i ↦ by fin_cases i; rfl⟩,
    hf, hx₀, hVerb0, hRec0, by linarith, hRec1, hVerb1, by linarith, hExp, hVerbMean,
    by linarith, hBin0, hBin1, hPenUb⟩

private noncomputable def multiLevelWitnessLP : RecourseLP 2 1 4 where
  hn := by decide
  q := ![0, 1, 4, 0]
  W := Matrix.of ![![1, 1, 1, 0], ![0, 1, 0, 1]]
  b := ![2, 1]
  u := ![1]

private lemma multiLevelWitnessLP_isFeasible_iff (ξ : Fin 1 → ℝ) (y : Fin 4 → ℝ) :
    multiLevelWitnessLP.IsFeasible ξ y ↔
      y 0 + y 1 + y 2 = 2 ∧ y 1 + y 3 = 1 ∧ y 0 ≤ ξ 0 ∧
        0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 := by
  rw [RecourseLP.isFeasible_iff]
  constructor
  · rintro ⟨hW, hCap, hy⟩
    have h0 := congrFun hW 0
    have h1 := congrFun hW 1
    simp only [multiLevelWitnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero,
      zero_add] at h0 h1
    refine ⟨by linarith, by linarith, ?_, hy 0, hy 1, hy 2, hy 3⟩
    simpa [multiLevelWitnessLP] using hCap 0
  · rintro ⟨hs0, hs1, hCap, hy0, hy1, hy2, hy3⟩
    refine ⟨funext fun r ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases r
      · simpa [multiLevelWitnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using by linarith
      · simpa [multiLevelWitnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hs1
    · fin_cases i; simpa [multiLevelWitnessLP] using hCap
    · fin_cases j <;> assumption

private lemma multiLevelWitnessLP_isDualFeasible (α₀ α₁ β₀ : ℝ) (hβ : 0 ≤ β₀)
    (h0 : α₀ - β₀ ≤ 0) (h1 : α₀ + α₁ ≤ 1) (h2 : α₀ ≤ 4) (h3 : α₁ ≤ 0) :
    multiLevelWitnessLP.IsDualFeasible ![α₀, α₁] ![β₀] := by
  rw [RecourseLP.isDualFeasible_iff]
  refine ⟨fun i ↦ by fin_cases i; exact hβ, fun j ↦ ?_⟩
  fin_cases j
  · simpa [multiLevelWitnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using by linarith
  · simpa [multiLevelWitnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  · simpa [multiLevelWitnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
  · simpa [multiLevelWitnessLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h3

private lemma multiLevelWitnessLP_recourseVal_eq {ξ₀ val α₀ α₁ β₀ : ℝ} {y : Fin 4 → ℝ}
    (hP : multiLevelWitnessLP.IsFeasible ![ξ₀] y)
    (hD : multiLevelWitnessLP.IsDualFeasible ![α₀, α₁] ![β₀])
    (hq : multiLevelWitnessLP.q ⬝ᵥ y = val)
    (hd : multiLevelWitnessLP.dualObj ![ξ₀] ![α₀, α₁] ![β₀] = val) :
    multiLevelWitnessLP.recourseVal ![ξ₀] = val :=
  le_antisymm
    (hq ▸ multiLevelWitnessLP.recourseVal_le
      (multiLevelWitnessLP.bddBelow_of_dualFeasible ⟨_, _, hD⟩ _) hP)
    (hd ▸ multiLevelWitnessLP.le_recourseVal ⟨_, hP⟩ fun _ hy' ↦
      multiLevelWitnessLP.weak_duality_recourse hy' hD)

/-- **Impossibility of concave exact extension for `K ≥ 2`**: on the concrete `K = 2`
complete-recourse LP `multiLevelWitnessLP` (`W` rows `[1, 1, 1, 0]` and `[0, 1, 0, 1]`,
`b = ![2, 1]`, `q = ![0, 1, 4, 0]`, `u = ![1]`), the optimal recourse values at `ξ = 0, 1, 2` are
`5, 1, 0`. Because `1 = (0 + 2) / 2` lies strictly in the convex hull of `{0, 2}` and
`(5 + 0) / 2 = 5 / 2 > 1`, no function concave on `[0, 2]` can agree with `recourseVal` on all
three support points. -/
theorem no_concave_exact_extension_for_multiLevel :
    ∃ P : RecourseLP 2 1 4,
      P.W = Matrix.of ![![(1 : ℝ), 1, 1, 0], ![0, 1, 0, 1]] ∧ P.b = ![2, 1] ∧
      P.q = ![0, 1, 4, 0] ∧
      P.u = ![1] ∧
      (∀ ξ ∈ Optimization.supportBox 1 2, ∃ y, P.IsFeasible ξ y) ∧
      (∃ α β, P.IsDualFeasible α β) ∧
      P.recourseVal ![0] = 5 ∧
      P.recourseVal ![1] = 1 ∧
      P.recourseVal ![2] = 0 ∧
      ¬ ∃ Θtilde : (Fin 1 → ℝ) → ℝ,
        ConcaveOn ℝ (Optimization.supportBox 1 2) Θtilde ∧
        ∀ ξ : Fin 1 → Fin 3, Θtilde (fun i ↦ (ξ i : ℝ)) = P.recourseVal (fun i ↦ (ξ i : ℝ)) := by
  let P := multiLevelWitnessLP
  have hP : ∀ ξ ∈ Optimization.supportBox 1 2, ∃ y, P.IsFeasible ξ y := fun ξ hξ ↦
    ⟨![0, 0, 2, 1], (multiLevelWitnessLP_isFeasible_iff ξ _).mpr
      ⟨by norm_num, by norm_num, (hξ 0).1, le_rfl, le_rfl, by norm_num, zero_le_one⟩⟩
  have hD0 := multiLevelWitnessLP_isDualFeasible 0 0 0 le_rfl (by norm_num) (by norm_num)
    (by norm_num) le_rfl
  have hD43 := multiLevelWitnessLP_isDualFeasible 4 (-3) 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hVal0 : P.recourseVal ![0] = 5 :=
    multiLevelWitnessLP_recourseVal_eq
      ((multiLevelWitnessLP_isFeasible_iff _ ![0, 1, 1, 0]).mpr (by norm_num)) hD43
      (by simp [multiLevelWitnessLP, dotProduct, Fin.sum_univ_four]; norm_num)
      (by rw [RecourseLP.dualObj_apply]; simp [multiLevelWitnessLP, dotProduct]; norm_num)
  have hVal1 : P.recourseVal ![1] = 1 :=
    multiLevelWitnessLP_recourseVal_eq
      ((multiLevelWitnessLP_isFeasible_iff _ ![1, 1, 0, 0]).mpr (by norm_num)) hD43
      (by simp [multiLevelWitnessLP, dotProduct, Fin.sum_univ_four])
      (by rw [RecourseLP.dualObj_apply]; simp [multiLevelWitnessLP, dotProduct]; norm_num)
  have hVal2 : P.recourseVal ![2] = 0 :=
    multiLevelWitnessLP_recourseVal_eq
      ((multiLevelWitnessLP_isFeasible_iff _ ![2, 0, 0, 1]).mpr (by norm_num)) hD0
      (by simp [multiLevelWitnessLP, dotProduct, Fin.sum_univ_four])
      (by rw [RecourseLP.dualObj_apply]; simp [multiLevelWitnessLP, dotProduct])
  refine ⟨P, rfl, rfl, rfl, rfl, hP, ⟨_, _, hD0⟩, hVal0, hVal1, hVal2, ?_⟩
  rintro ⟨Θtilde, hConc, hGrid⟩
  have hz0 : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ Optimization.supportBox 1 2 := by
    rw [Optimization.mem_supportBox_iff]; intro _; norm_num
  have hz2 : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ Optimization.supportBox 1 2 := by
    rw [Optimization.mem_supportBox_iff]; intro _; norm_num
  have hIne : (1 / 2 : ℝ) • Θtilde (fun _ ↦ 0) + (1 / 2 : ℝ) • Θtilde (fun _ ↦ 2) ≤
      Θtilde ((1 / 2 : ℝ) • (fun _ ↦ 0) + (1 / 2 : ℝ) • (fun _ ↦ 2)) :=
    hConc.2 hz0 hz2 (by norm_num) (by norm_num) (by norm_num)
  have hComb : (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (0 : ℝ)) + (1 / 2 : ℝ) • (fun _ ↦ 2) =
      fun _ ↦ 1 := by ext i; simp
  have hg0 : Θtilde (fun _ ↦ 0) = 5 := by
    have h := hGrid (fun _ ↦ 0)
    rw [show (fun i : Fin 1 ↦ ((0 : Fin 3) : ℝ)) = fun _ ↦ 0 from by ext; simp] at h
    exact h.trans (by
      rw [show (fun _ : Fin 1 ↦ (0 : ℝ)) = ![0] from by ext i; fin_cases i; rfl, hVal0])
  have hg1 : Θtilde (fun _ ↦ 1) = 1 := by
    have h := hGrid (fun _ ↦ 1)
    rw [show (fun i : Fin 1 ↦ ((1 : Fin 3) : ℝ)) = fun _ ↦ 1 from by ext; simp] at h
    exact h.trans (by
      rw [show (fun _ : Fin 1 ↦ (1 : ℝ)) = ![1] from by ext i; fin_cases i; rfl, hVal1])
  have hg2 : Θtilde (fun _ ↦ 2) = 0 := by
    have h := hGrid (fun _ ↦ 2)
    rw [show (fun i : Fin 1 ↦ ((2 : Fin 3) : ℝ)) = fun _ ↦ 2 from by ext; simp] at h
    exact h.trans (by
      rw [show (fun _ : Fin 1 ↦ (2 : ℝ)) = ![2] from by ext i; fin_cases i; rfl, hVal2])
  rw [hComb, hg0, hg1, hg2, smul_eq_mul, smul_eq_mul] at hIne
  norm_num at hIne

end PenalizedFormulationErrata

/-! ### 2. Section 5.2 component selection rule discrepancy -/

section ComponentSelectionErrata

/-- Outcome-and-marginal-weighted child-gap objective weighting each child gap
`D^{\Lambda(\lambda, i, \kappa)}` by both outcome index `\kappa` and marginal probability
`p_i(\kappa)`. -/
def kappaWeightedChildGap {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) (i : Fin n) (x : Fin n → Fin (L + 1) → ℝ) : ℝ :=
  ∑ κ : Fin (K + 1), (κ : ℝ) * discreteMarginalProb f x i κ *
    leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.refinedChildLeaf l i κ)

lemma kappaWeightedChildGap_def {n K L : ℕ} (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ)
    (Θ Θtilde : (Fin n → ℝ) → ℝ) (T : Optimization.SupportPartitionTree n K)
    (l : Optimization.SupportLeaf T) (i : Fin n) (x : Fin n → Fin (L + 1) → ℝ) :
    kappaWeightedChildGap f Θ Θtilde T l i x = ∑ κ : Fin (K + 1),
      (κ : ℝ) * discreteMarginalProb f x i κ *
        leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.refinedChildLeaf l i κ) := rfl

@[simp, grind =] lemma kappaWeightedChildGap_apply {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T) (i : Fin n)
    (x : Fin n → Fin (L + 1) → ℝ) :
    kappaWeightedChildGap f Θ Θtilde T l i x = ∑ κ : Fin (K + 1),
      (κ : ℝ) * discreteMarginalProb f x i κ *
        leafGap f Θ Θtilde (T.refineLeaf l i) x (Optimization.refinedChildLeaf l i κ) := rfl

/-- Component-selection rule choosing an unfixed coordinate minimizing `kappaWeightedChildGap`. -/
noncomputable def selectMinKappaWeightedCoord {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T)
    (x : Fin n → Fin (L + 1) → ℝ) (hUnf : ∃ i : Fin n, i ∉ l.fixedCoords) :
    {i : Fin n // i ∉ l.fixedCoords} :=
  let s := Finset.univ.filter (fun i ↦ i ∉ l.fixedCoords)
  have hs : s.Nonempty := let ⟨i, hi⟩ := hUnf; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let hex := s.exists_min_image (fun i ↦ kappaWeightedChildGap f Θ Θtilde T l i x) hs
  ⟨hex.choose, (Finset.mem_filter.mp hex.choose_spec.1).2⟩

/-- Minimality specification for `selectMinKappaWeightedCoord`. -/
theorem selectMinKappaWeightedCoord_spec {n K L : ℕ}
    (f : Fin n → Fin (K + 1) → Fin (L + 1) → ℝ) (Θ Θtilde : (Fin n → ℝ) → ℝ)
    (T : Optimization.SupportPartitionTree n K) (l : Optimization.SupportLeaf T)
    (x : Fin n → Fin (L + 1) → ℝ) (hUnf : ∃ i : Fin n, i ∉ l.fixedCoords)
    (i : Fin n) (hi : i ∉ l.fixedCoords) :
    kappaWeightedChildGap f Θ Θtilde T l
        (selectMinKappaWeightedCoord f Θ Θtilde T l x hUnf).1 x ≤
      kappaWeightedChildGap f Θ Θtilde T l i x := by
  classical
  let s := Finset.univ.filter (fun j ↦ j ∉ l.fixedCoords)
  exact (s.exists_min_image (fun j ↦ kappaWeightedChildGap f Θ Θtilde T l j x)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).choose_spec.2
    i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private noncomputable def s52LP : RecourseLP 1 2 3 where
  hn := by decide
  q := ![0, 1, 3]
  W := Matrix.of fun _ _ ↦ 1
  b := ![5 / 4]
  u := ![1, 1]

private lemma s52LP_isFeasible_iff (ξ : Fin 2 → ℝ) (y : Fin 3 → ℝ) :
    s52LP.IsFeasible ξ y ↔
      y 0 + y 1 + y 2 = 5 / 4 ∧ y 0 ≤ ξ 0 ∧ y 1 ≤ ξ 1 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 := by
  rw [RecourseLP.isFeasible_iff]
  refine ⟨fun ⟨hW, hCap, hy0⟩ ↦ ⟨?_, by simpa [s52LP] using hCap 0,
      by simpa [s52LP] using hCap 1, hy0 0, hy0 1, hy0 2⟩,
      fun ⟨hsum, h0, h1, hy0, hy1, hy2⟩ ↦ ⟨funext fun r ↦ ?_,
        fun i ↦ by fin_cases i <;> simpa [s52LP], fun j ↦ by fin_cases j <;> assumption⟩⟩
  · simpa [s52LP, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun hW 0
  · fin_cases r; simp [s52LP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith

private lemma s52LP_isPenalizedFeasible_iff (y : Fin 3 → ℝ) :
    s52LP.IsPenalizedFeasible y ↔
      y 0 + y 1 + y 2 = 5 / 4 ∧ y 0 ≤ 1 ∧ y 1 ≤ 1 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 := by
  simpa [RecourseLP.isPenalizedFeasible_iff, RecourseLP.isFeasible_iff] using
    s52LP_isFeasible_iff (fun _ ↦ 1) y

private lemma s52LP_isDualFeasible (α₀ β₀ β₁ : ℝ) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (h0 : α₀ - β₀ ≤ 0) (h1 : α₀ - β₁ ≤ 1) (h2 : α₀ ≤ 3) :
    s52LP.IsDualFeasible (fun _ ↦ α₀) ![β₀, β₁] :=
  ⟨fun i ↦ by fin_cases i <;> assumption,
    fun j ↦ by fin_cases j <;> simp [s52LP, Matrix.mulVec, dotProduct] <;> linarith⟩

private lemma s52LP_rec_formula {ξ₀ ξ₁ : ℝ} (hξ0 : 0 ≤ ξ₀ ∧ ξ₀ ≤ 1) (hξ1 : 0 ≤ ξ₁ ∧ ξ₁ ≤ 1) :
    s52LP.recourseVal ![ξ₀, ξ₁] = max (5 / 4 - ξ₀) (15 / 4 - 3 * ξ₀ - 2 * ξ₁) := by
  have hD32 := s52LP_isDualFeasible 3 3 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  by_cases hCmp : ξ₀ + ξ₁ ≤ 5 / 4
  · rw [max_eq_right (by linarith)]
    have hP : s52LP.IsFeasible ![ξ₀, ξ₁] ![ξ₀, ξ₁, 5 / 4 - ξ₀ - ξ₁] :=
      (s52LP_isFeasible_iff _ _).mpr ⟨by simp, le_rfl, le_rfl, hξ0.1, hξ1.1, by simp; linarith⟩
    refine le_antisymm ?_ (s52LP.le_recourseVal ⟨_, hP⟩ ?_)
    · have hq : s52LP.q ⬝ᵥ ![ξ₀, ξ₁, 5 / 4 - ξ₀ - ξ₁] = 15 / 4 - 3 * ξ₀ - 2 * ξ₁ := by
        simp [s52LP, dotProduct, Fin.sum_univ_three]; ring
      exact hq ▸ s52LP.recourseVal_le (s52LP.bddBelow_of_dualFeasible ⟨_, _, hD32⟩ _) hP
    · intro y hy; obtain ⟨hs, h0, h1, _, _, _⟩ := (s52LP_isFeasible_iff _ _).mp hy
      simp [s52LP, dotProduct, Fin.sum_univ_three] at hs h0 h1 ⊢; linarith
  · rw [max_eq_left (by linarith)]
    have hP : s52LP.IsFeasible ![ξ₀, ξ₁] ![ξ₀, 5 / 4 - ξ₀, 0] :=
      (s52LP_isFeasible_iff _ _).mpr ⟨by simp, le_rfl, by simp; linarith, hξ0.1, by simp; linarith,
        le_rfl⟩
    refine le_antisymm ?_ (s52LP.le_recourseVal ⟨_, hP⟩ ?_)
    · have hq : s52LP.q ⬝ᵥ ![ξ₀, 5 / 4 - ξ₀, 0] = 5 / 4 - ξ₀ := by
        simp [s52LP, dotProduct, Fin.sum_univ_three]
      exact hq ▸ s52LP.recourseVal_le (s52LP.bddBelow_of_dualFeasible ⟨_, _, hD32⟩ _) hP
    · intro y hy; obtain ⟨hs, h0, _, _, _, hy2⟩ := (s52LP_isFeasible_iff _ _).mp hy
      simp [s52LP, dotProduct, Fin.sum_univ_three] at hs h0 ⊢; linarith

private lemma s52LP_pen_formula {ξ₀ ξ₁ : ℝ} (hξ0 : 0 ≤ ξ₀ ∧ ξ₀ ≤ 1) (hξ1 : 0 ≤ ξ₁ ∧ ξ₁ ≤ 1) :
    s52LP.penalizedRecourseVal ![3, 2] ![ξ₀, ξ₁] =
      min ((3 - 3 * ξ₀) + (3 - 2 * ξ₁) / 4) ((3 - 3 * ξ₀) / 4 + (3 - 2 * ξ₁)) := by
  have hD32 := s52LP_isDualFeasible 3 3 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hξ : ![ξ₀, ξ₁] ∈ Optimization.supportBox 2 1 := fun i ↦ by fin_cases i <;> simpa using ‹_›
  have hDM : ∃ α β, s52LP.IsDualFeasible α β ∧ ∀ i, β i ≤ (![3, 2] : Fin 2 → ℝ) i :=
    ⟨fun _ ↦ 3, ![3, 2], hD32, fun i ↦ by fin_cases i <;> norm_num⟩
  have hBdd := s52LP.penalizedRecourseVal_bddBelow_of_dualFeasible hξ hDM
  have hObjEq : ∀ w : Fin 3 → ℝ, s52LP.q ⬝ᵥ w + ∑ i : Fin 2,
        (![3, 2] : Fin 2 → ℝ) i * (1 - ![ξ₀, ξ₁] i) * w (Fin.castLE s52LP.hn i) =
      (3 - 3 * ξ₀) * w 0 + (3 - 2 * ξ₁) * w 1 + 3 * w 2 := fun w ↦ by
    have hc0 : Fin.castLE s52LP.hn 0 = (0 : Fin 3) := rfl
    have hc1 : Fin.castLE s52LP.hn 1 = (1 : Fin 3) := rfl
    simp only [s52LP, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hc0, hc1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul]; ring
  rw [RecourseLP.penalizedRecourseVal_apply]
  let wStar : Fin 3 → ℝ := if 3 - 3 * ξ₀ ≤ 3 - 2 * ξ₁ then ![1, 1 / 4, 0] else ![1 / 4, 1, 0]
  have hwP : s52LP.IsPenalizedFeasible wStar := by
    dsimp only [wStar]; split_ifs <;> exact (s52LP_isPenalizedFeasible_iff _).mpr (by norm_num)
  refine le_antisymm ?_ (le_csInf ⟨_, wStar, hwP, rfl⟩ ?_)
  · have hAtt : (3 - 3 * ξ₀) * wStar 0 + (3 - 2 * ξ₁) * wStar 1 + 3 * wStar 2 =
        min ((3 - 3 * ξ₀) + (3 - 2 * ξ₁) / 4) ((3 - 3 * ξ₀) / 4 + (3 - 2 * ξ₁)) := by
      dsimp only [wStar]; split_ifs with hCmp
      · rw [min_eq_left (by linarith)]; simp; ring
      · rw [min_eq_right (by linarith)]; simp; ring
    rw [← hAtt, ← hObjEq wStar]; exact csInf_le hBdd ⟨wStar, hwP, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [hObjEq w]
    obtain ⟨hs, h0, h1, hy0, hy1, hy2⟩ := (s52LP_isPenalizedFeasible_iff w).mp hw
    by_cases hCmp : 3 - 3 * ξ₀ ≤ 3 - 2 * ξ₁
    · rw [min_eq_left (by linarith)]; nlinarith [hξ0.1, hξ0.2, hξ1.1, hξ1.2]
    · rw [min_eq_right (by linarith)]; nlinarith [hξ0.1, hξ0.2, hξ1.1, hξ1.2]

private lemma s52LP_gap_eval {ξ₀ ξ₁ : ℝ} (hξ0 : 0 ≤ ξ₀ ∧ ξ₀ ≤ 1) (hξ1 : 0 ≤ ξ₁ ∧ ξ₁ ≤ 1) :
    s52LP.penalizedRecourseVal ![3, 2] ![ξ₀, ξ₁] - s52LP.recourseVal ![ξ₀, ξ₁] =
      min ((3 - 3 * ξ₀) + (3 - 2 * ξ₁) / 4) ((3 - 3 * ξ₀) / 4 + (3 - 2 * ξ₁)) -
        max (5 / 4 - ξ₀) (15 / 4 - 3 * ξ₀ - 2 * ξ₁) := by
  rw [s52LP_pen_formula hξ0 hξ1, s52LP_rec_formula hξ0 hξ1]

private lemma s52_split_gap_all (f : Fin 2 → Fin 2 → Fin 2 → ℝ) (Θ Θtilde : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (p₀ p₁ : Fin 2 → ℝ) (e₀ e₁ : ℝ)
    (hm : discreteMarginalProb f x = fun j κ ↦ if j = 0 then p₀ κ else p₁ κ)
    (hExp : Optimization.prodExpectation (discreteMarginalProb f x) = ![e₀, e₁]) :
    refinedChildGapSum f Θ Θtilde (.leaf : Optimization.SupportPartitionTree 2 1) .here i x =
      (if i = 0 then p₀ 0 else p₁ 0) *
          (Θtilde (Function.update ![e₀, e₁] i 0) - Θ (Function.update ![e₀, e₁] i 0)) +
        (if i = 0 then p₀ 1 else p₁ 1) *
          (Θtilde (Function.update ![e₀, e₁] i 1) - Θ (Function.update ![e₀, e₁] i 1)) ∧
    expectedChildGap f Θ Θtilde (.leaf : Optimization.SupportPartitionTree 2 1) .here i x =
      (if i = 0 then p₀ 0 else p₁ 0) ^ 2 *
          (Θtilde (Function.update ![e₀, e₁] i 0) - Θ (Function.update ![e₀, e₁] i 0)) +
        (if i = 0 then p₀ 1 else p₁ 1) ^ 2 *
          (Θtilde (Function.update ![e₀, e₁] i 1) - Θ (Function.update ![e₀, e₁] i 1)) ∧
    kappaWeightedChildGap f Θ Θtilde (.leaf : Optimization.SupportPartitionTree 2 1) .here i x =
      (if i = 0 then p₀ 1 else p₁ 1) ^ 2 *
        (Θtilde (Function.update ![e₀, e₁] i 1) - Θ (Function.update ![e₀, e₁] i 1)) := by
  have hGapK : ∀ κ : Fin 2,
      leafGap f Θ Θtilde ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here i) x
          (Optimization.refinedChildLeaf .here i κ) =
        (if i = 0 then p₀ κ else p₁ κ) *
          (Θtilde (Function.update ![e₀, e₁] i (κ : ℝ)) -
            Θ (Function.update ![e₀, e₁] i (κ : ℝ))) := fun κ ↦ by
    rw [leafGap_apply, Optimization.leafProb_refinedChildLeaf,
      Optimization.leafCondExp_refinedChildLeaf _ .here (by simp), Optimization.leafProb_leaf,
      one_mul, Optimization.leafCondExp_leaf, hExp, hm]
  refine ⟨?_, ?_, ?_⟩
  · rw [refinedChildGapSum_apply, Fin.sum_univ_two, hGapK 0, hGapK 1]; simp
  · rw [expectedChildGap_apply, Fin.sum_univ_two, hGapK 0, hGapK 1, hm]
    fin_cases i <;> simp <;> ring
  · rw [kappaWeightedChildGap_apply, Fin.sum_univ_two, hGapK 1, hm]
    fin_cases i <;> simp <;> ring

private lemma s52_upd0 (a b κ : ℝ) : Function.update (![a, b] : Fin 2 → ℝ) 0 κ = ![κ, b] := by
  ext j; fin_cases j <;> simp [Function.update]

private lemma s52_upd1 (a b κ : ℝ) : Function.update (![a, b] : Fin 2 → ℝ) 1 κ = ![a, κ] := by
  ext j; fin_cases j <;> simp [Function.update]

/-- **Component selection discrepancy witness**: on the complete-recourse LP `s52LP` (`n = 2`,
`K = 1`, `b = ![5 / 4]`, `q = ![0, 1, 3]`, `M = ![3, 2]`) with product marginals
`p₀ = (3 / 4, 1 / 4)` and `p₁ = (9 / 10, 1 / 10)`, both `selectMinExpectedGapCoord` and
`selectMinKappaWeightedCoord` select `i = 1`, whereas `selectMinRefinedGapCoord` selects `i = 0`,
achieving a strictly smaller post-refinement total gap (`3 / 80 < 9 / 160`). -/
theorem exists_section52_selection_discrepancy :
    ∃ (P : RecourseLP 1 2 3) (M : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (x₀ : Fin 2 → Fin 2 → ℝ),
      P.W = Matrix.of (fun _ _ ↦ 1) ∧ P.b = ![5 / 4] ∧ P.q = ![0, 1, 3] ∧
      P.u = ![1, 1] ∧ M = ![3, 2] ∧
      (∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y) ∧
      (∀ ξ : Fin 2 → Fin 2,
        ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i) ∧
      (∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) ∧ IsOneHotBinary x₀ ∧
      (selectMinExpectedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 1 ∧
      (selectMinKappaWeightedCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 1 ∧
      (selectMinRefinedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 0 ∧
      treeUpperBound f (P.penalizedRecourseVal M)
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 0) x₀ -
        treeLowerBound f P.recourseVal
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 0) x₀ = 3 / 80 ∧
      treeUpperBound f (P.penalizedRecourseVal M)
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 1) x₀ -
        treeLowerBound f P.recourseVal
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 1) x₀ = 9 / 160 ∧
      treeUpperBound f (P.penalizedRecourseVal M)
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 0) x₀ -
        treeLowerBound f P.recourseVal
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 0) x₀ <
      treeUpperBound f (P.penalizedRecourseVal M)
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 1) x₀ -
        treeLowerBound f P.recourseVal
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 1) x₀ := by
  let P : RecourseLP 1 2 3 := s52LP
  let M : Fin 2 → ℝ := ![3, 2]
  let p₀ : Fin 2 → ℝ := fun κ ↦ if κ = 0 then 3 / 4 else 1 / 4
  let p₁ : Fin 2 → ℝ := fun κ ↦ if κ = 0 then 9 / 10 else 1 / 10
  let f : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i κ _ ↦ if i = 0 then p₀ κ else p₁ κ
  let x₀ : Fin 2 → Fin 2 → ℝ := ((oneHotEquiv 2 1).symm ![0, 0]).1
  have hP : ∀ ξ ∈ Optimization.supportBox 2 1, ∃ y, P.IsFeasible ξ y := fun ξ hξ ↦
    ⟨![0, 0, 5 / 4], (s52LP_isFeasible_iff ξ _).mpr
      ⟨by norm_num, (hξ 0).1, (hξ 1).1, le_rfl, le_rfl, by norm_num⟩⟩
  have hD32 := s52LP_isDualFeasible 3 3 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hD10 := s52LP_isDualFeasible 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hOpt : ∀ ξ : Fin 2 → Fin 2,
      ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i := by
    intro ξ
    have hSub : ∀ (ξR : Fin 2 → ℝ) (α₀ β₀ β₁ : ℝ) (y : Fin 3 → ℝ),
        (fun i ↦ (ξ i : ℝ)) = ξR → P.IsFeasible ξR y →
        P.IsDualFeasible (fun _ ↦ α₀) ![β₀, β₁] →
        P.q ⬝ᵥ y = P.dualObj ξR (fun _ ↦ α₀) ![β₀, β₁] → β₀ ≤ 3 → β₁ ≤ 2 →
        ∃ α β, P.IsDualOptimal (fun i ↦ (ξ i : ℝ)) α β ∧ ∀ i, β i ≤ M i := by
      rintro ξR α₀ β₀ β₁ y rfl hy hD hEq hβ₀ hβ₁
      exact ⟨fun _ ↦ α₀, ![β₀, β₁], ⟨hD, fun α' β' hD' ↦ hEq ▸ P.weak_duality_recourse hy hD'⟩,
        fun i ↦ by fin_cases i <;> simpa [M]⟩
    generalize h0 : ξ 0 = κ₀; generalize h1 : ξ 1 = κ₁
    fin_cases κ₀ <;> fin_cases κ₁
    · refine hSub ![0, 0] 3 3 2 ![0, 0, 5 / 4] (by ext i; fin_cases i <;> simp [h0, h1])
        ((s52LP_isFeasible_iff _ _).mpr (by norm_num)) hD32
        (by rw [RecourseLP.dualObj_apply]; simp [P, s52LP, dotProduct, Fin.sum_univ_three]
            norm_num) (by norm_num) (by norm_num)
    · refine hSub ![0, 1] 3 3 2 ![0, 1, 1 / 4] (by ext i; fin_cases i <;> simp [h0, h1])
        ((s52LP_isFeasible_iff _ _).mpr (by norm_num)) hD32
        (by rw [RecourseLP.dualObj_apply]; simp [P, s52LP, dotProduct, Fin.sum_univ_three]
            norm_num) (by norm_num) (by norm_num)
    · refine hSub ![1, 0] 3 3 2 ![1, 0, 1 / 4] (by ext i; fin_cases i <;> simp [h0, h1])
        ((s52LP_isFeasible_iff _ _).mpr (by norm_num)) hD32
        (by rw [RecourseLP.dualObj_apply]; simp [P, s52LP, dotProduct, Fin.sum_univ_three]
            norm_num) (by norm_num) (by norm_num)
    · refine hSub ![1, 1] 1 1 0 ![1, 1 / 4, 0] (by ext i; fin_cases i <;> simp [h0, h1])
        ((s52LP_isFeasible_iff _ _).mpr (by norm_num)) hD10
        (by rw [RecourseLP.dualObj_apply]; simp [P, s52LP, dotProduct, Fin.sum_univ_three]
            norm_num) (by norm_num) (by norm_num)
  have hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l) := fun i _ ↦
    ⟨fun κ ↦ by fin_cases i <;> fin_cases κ <;> norm_num [f, p₀, p₁],
      by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [f, p₀, p₁]⟩
  have hx₀ : IsOneHotBinary x₀ := ((oneHotEquiv 2 1).symm ![0, 0]).2
  have hm : discreteMarginalProb f x₀ = fun j κ ↦ if j = 0 then p₀ κ else p₁ κ := by
    ext j κ; rw [discreteMarginalProb_eq_of_isOneHot f hx₀ j κ]
  have hExp : Optimization.prodExpectation (discreteMarginalProb f x₀) = ![1 / 4, 1 / 10] := by
    ext j; rw [Optimization.prodExpectation_apply, hm, Fin.sum_univ_two]
    fin_cases j <;> norm_num [p₀, p₁]
  have hS0 := s52_split_gap_all f P.recourseVal (P.penalizedRecourseVal M) x₀ 0
    p₀ p₁ (1 / 4) (1 / 10) hm hExp
  have hS1 := s52_split_gap_all f P.recourseVal (P.penalizedRecourseVal M) x₀ 1
    p₀ p₁ (1 / 4) (1 / 10) hm hExp
  have hRef0 : refinedChildGapSum f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 0 x₀ = 3 / 80 := by
    rw [hS0.1, s52_upd0, s52_upd0]; dsimp only [P, M]
    simp only [Fin.isValue, ↓reduceIte, p₀, one_ne_zero]
    rw [s52LP_gap_eval (by norm_num) (by norm_num), s52LP_gap_eval (by norm_num) (by norm_num)]
    norm_num
  have hRef1 : refinedChildGapSum f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 1 x₀ = 9 / 160 := by
    rw [hS1.1, s52_upd1, s52_upd1]; dsimp only [P, M]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, p₁]
    rw [s52LP_gap_eval (by norm_num) (by norm_num), s52LP_gap_eval (by norm_num) (by norm_num)]
    norm_num
  have hExp0 : expectedChildGap f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 0 x₀ = 3 / 320 := by
    rw [hS0.2.1, s52_upd0, s52_upd0]; dsimp only [P, M]
    simp only [Fin.isValue, ↓reduceIte, p₀, one_ne_zero]
    rw [s52LP_gap_eval (by norm_num) (by norm_num), s52LP_gap_eval (by norm_num) (by norm_num)]
    norm_num
  have hExp1 : expectedChildGap f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 1 x₀ = 9 / 1600 := by
    rw [hS1.2.1, s52_upd1, s52_upd1]; dsimp only [P, M]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, p₁]
    rw [s52LP_gap_eval (by norm_num) (by norm_num), s52LP_gap_eval (by norm_num) (by norm_num)]
    norm_num
  have hKap0 : kappaWeightedChildGap f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 0 x₀ = 3 / 320 := by
    rw [hS0.2.2, s52_upd0]; dsimp only [P, M]
    simp only [Fin.isValue, ↓reduceIte, p₀, one_ne_zero]
    rw [s52LP_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hKap1 : kappaWeightedChildGap f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here 1 x₀ = 9 / 1600 := by
    rw [hS1.2.2, s52_upd1]; dsimp only [P, M]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, p₁]
    rw [s52LP_gap_eval (by norm_num) (by norm_num)]; norm_num
  have hSelExp : (selectMinExpectedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 1 := by
    have hSpec := selectMinExpectedGapCoord_spec f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩ 1 (by simp)
    by_contra hNe
    have h0 : (selectMinExpectedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 0 :=
      Fin.ext (by have := (selectMinExpectedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1.isLt; omega)
    rw [h0, hExp0, hExp1] at hSpec; norm_num at hSpec
  have hSelKap : (selectMinKappaWeightedCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 1 := by
    have hSpec := selectMinKappaWeightedCoord_spec f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩ 1 (by simp)
    by_contra hNe
    have h0 : (selectMinKappaWeightedCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 0 :=
      Fin.ext (by have := (selectMinKappaWeightedCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1.isLt; omega)
    rw [h0, hKap0, hKap1] at hSpec; norm_num at hSpec
  have hSelRef : (selectMinRefinedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 0 := by
    have hSpec := selectMinRefinedGapCoord_spec f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩ 0 (by simp)
    by_contra hNe
    have h1 : (selectMinRefinedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
      (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1 = 1 :=
      Fin.ext (by have := (selectMinRefinedGapCoord f P.recourseVal (P.penalizedRecourseVal M)
        (.leaf : Optimization.SupportPartitionTree 2 1) .here x₀ ⟨0, by simp⟩).1.isLt; omega)
    rw [h1, hRef0, hRef1] at hSpec; norm_num at hSpec
  have hRootEq : ∀ i : Fin 2,
      treeUpperBound f (P.penalizedRecourseVal M)
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here i) x₀ -
        treeLowerBound f P.recourseVal
          ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here i) x₀ =
        refinedChildGapSum f P.recourseVal (P.penalizedRecourseVal M)
          (.leaf : Optimization.SupportPartitionTree 2 1) .here i x₀ := by
    intro i
    rw [← sum_leafGap_eq_sub, sum_leafGap_refineLeaf_eq,
      Optimization.sum_supportLeaf_leaf]; ring
  have hGap0 : treeUpperBound f (P.penalizedRecourseVal M)
        ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 0) x₀ -
      treeLowerBound f P.recourseVal
        ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 0) x₀ = 3 / 80 :=
    (hRootEq 0).trans hRef0
  have hGap1 : treeUpperBound f (P.penalizedRecourseVal M)
        ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 1) x₀ -
      treeLowerBound f P.recourseVal
        ((.leaf : Optimization.SupportPartitionTree 2 1).refineLeaf .here 1) x₀ = 9 / 160 :=
    (hRootEq 1).trans hRef1
  refine ⟨P, M, f, x₀, rfl, ?_, rfl, rfl, rfl, hP, hOpt, hf, hx₀,
    hSelExp, hSelKap, hSelRef, hGap0, hGap1, by linarith⟩
  ext i; fin_cases i; rfl

end ComponentSelectionErrata

/-! ### 3. Network interdiction flow conservation, cut-dual orientation, and penalty sign -/

section InterdictionErrata

/-- Flow-conservation predicate placing `-y_{ts}` at `s` and `y_{ts}` at `t` on the
outflow-minus-inflow left-hand side. -/
def IsVerbatimFlowConserve {V A : Type*} [Fintype A] [DecidableEq V]
    (G : InterdictionNetwork V A) (y : A → ℝ) (yts : ℝ) : Prop :=
  0 ≤ yts ∧ (∀ k : A, 0 ≤ y k ∧ y k ≤ G.cap k) ∧
    ∀ i : V, (∑ k : A, if G.src k = i then y k else 0) -
      (∑ k : A, if G.dst k = i then y k else 0) =
      if i = G.s then -yts else if i = G.t then yts else 0

lemma isVerbatimFlowConserve_def {V A : Type*} [Fintype A] [DecidableEq V]
    (G : InterdictionNetwork V A) (y : A → ℝ) (yts : ℝ) :
    IsVerbatimFlowConserve G y yts =
      (0 ≤ yts ∧ (∀ k : A, 0 ≤ y k ∧ y k ≤ G.cap k) ∧
        ∀ i : V, (∑ k : A, if G.src k = i then y k else 0) -
          (∑ k : A, if G.dst k = i then y k else 0) =
          if i = G.s then -yts else if i = G.t then yts else 0) := rfl

@[simp, grind =] lemma isVerbatimFlowConserve_iff {V A : Type*} [Fintype A]
    [DecidableEq V] {G : InterdictionNetwork V A} {y : A → ℝ} {yts : ℝ} :
    IsVerbatimFlowConserve G y yts ↔
      0 ≤ yts ∧ (∀ k : A, 0 ≤ y k ∧ y k ≤ G.cap k) ∧
        ∀ i : V, (∑ k : A, if G.src k = i then y k else 0) -
          (∑ k : A, if G.dst k = i then y k else 0) =
          if i = G.s then -yts else if i = G.t then yts else 0 := .rfl

/-- Whenever `G` has no incoming arcs at source `G.s`, any solution `(y, y_{ts})` to
`IsVerbatimFlowConserve G y y_{ts}` satisfies `y_{ts} = 0`. -/
theorem verbatimFlowConserve_eq_zero_of_no_inflow_at_s {V A : Type*} [Fintype A]
    [DecidableEq V] {G : InterdictionNetwork V A} (hNoIn : ∀ k : A, G.dst k ≠ G.s)
    {y : A → ℝ} {yts : ℝ} (hy : IsVerbatimFlowConserve G y yts) : yts = 0 := by
  obtain ⟨hyts, hyCap, hBal⟩ := (isVerbatimFlowConserve_iff).mp hy
  have hs := hBal G.s
  have hIn0 : (∑ k : A, if G.dst k = G.s then y k else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hNoIn k)
  have hOutNn : 0 ≤ ∑ k : A, if G.src k = G.s then y k else 0 :=
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact (hyCap k).1; exact le_rfl]
  simp only [hIn0, sub_zero, ↓reduceIte] at hs
  linarith

private def grid3ArcEquiv :
    GridArc 3 3 ≃
      {e : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
        (Combinatorics.Grid.rectGridGraph 3 3).Adj e.1 e.2} ⊕ Fin 3 ⊕ Fin 3 where
  toFun
    | .internal e => .inl e
    | .source i => .inr (.inl i)
    | .sink i => .inr (.inr i)
  invFun
    | .inl e => .internal e
    | .inr (.inl i) => .source i
    | .inr (.inr i) => .sink i
  left_inv k := by cases k <;> rfl
  right_inv x := by rcases x with e | i | i <;> rfl

private def grid3InternalEquiv :
    {e : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
      (Combinatorics.Grid.rectGridGraph 3 3).Adj e.1 e.2} ≃
      (Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2) where
  toFun e :=
    let u := e.1.1
    let v := e.1.2
    if hU : Combinatorics.Grid.IsUpStep u v then
      .inl (⟨v.1.1, by have := hU.1; omega⟩, v.2)
    else if hD : Combinatorics.Grid.IsDownStep u v then
      .inr (.inl (⟨u.1.1, by have := hD.1; omega⟩, u.2))
    else if hL : Combinatorics.Grid.IsLeftStep u v then
      .inr (.inr (.inl (u.1, ⟨v.2.1, by have := hL.2; omega⟩)))
    else
      have hR : Combinatorics.Grid.IsRightStep u v := by
        rcases Combinatorics.Grid.rectGridGraph_adj_iff_step.mp e.2 with h | h | h | h
        · exact absurd h hU
        · exact absurd h hD
        · exact absurd h hL
        · exact h
      .inr (.inr (.inr (u.1, ⟨u.2.1, by have := hR.2; omega⟩)))
  invFun
    | .inl (i, j) =>
      ⟨((⟨i.1 + 1, by have := i.isLt; omega⟩, j), (⟨i.1, by have := i.isLt; omega⟩, j)),
        Combinatorics.Grid.IsUpStep.adj ⟨rfl, rfl⟩⟩
    | .inr (.inl (i, j)) =>
      ⟨((⟨i.1, by have := i.isLt; omega⟩, j), (⟨i.1 + 1, by have := i.isLt; omega⟩, j)),
        Combinatorics.Grid.IsDownStep.adj ⟨rfl, rfl⟩⟩
    | .inr (.inr (.inl (i, j))) =>
      ⟨((i, ⟨j.1 + 1, by have := j.isLt; omega⟩), (i, ⟨j.1, by have := j.isLt; omega⟩)),
        Combinatorics.Grid.IsLeftStep.adj ⟨rfl, rfl⟩⟩
    | .inr (.inr (.inr (i, j))) =>
      ⟨((i, ⟨j.1, by have := j.isLt; omega⟩), (i, ⟨j.1 + 1, by have := j.isLt; omega⟩)),
        Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩
  left_inv e := by
    rcases e with ⟨⟨u, v⟩, hadj⟩
    rcases Combinatorics.Grid.rectGridGraph_adj_iff_step.mp hadj with hU | hD | hL | hR
    · simp only [hU, ↓reduceDIte]
      have hU' := Combinatorics.Grid.isUpStep_iff.mp hU
      exact Subtype.ext (Prod.ext
        (Prod.ext (Fin.ext (by dsimp only; exact hU'.1)) (Fin.ext (congrArg Fin.val hU'.2)))
        (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
    · simp only [hD.not_isUpStep, hD, ↓reduceDIte]
      have hD' := Combinatorics.Grid.isDownStep_iff.mp hD
      exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
        (Prod.ext (Fin.ext (by dsimp only; exact hD'.1)) (Fin.ext (congrArg Fin.val hD'.2.symm))))
    · simp only [hL.not_isUpStep, hL.not_isDownStep, hL, ↓reduceDIte]
      have hL' := Combinatorics.Grid.isLeftStep_iff.mp hL
      exact Subtype.ext (Prod.ext
        (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; exact hL'.2)))
        (Prod.ext (Fin.ext (congrArg Fin.val hL'.1.symm)) (Fin.ext rfl)))
    · simp only [hR.not_isUpStep, hR.not_isDownStep, hR.not_isLeftStep, ↓reduceDIte]
      have hR' := Combinatorics.Grid.isRightStep_iff.mp hR
      exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
        (Prod.ext (Fin.ext (congrArg Fin.val hR'.1.symm)) (Fin.ext (by dsimp only; exact hR'.2))))
  right_inv x := by
    rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
    · have hU : Combinatorics.Grid.IsUpStep (m := 3) (n := 3)
          (⟨i.1 + 1, by have := i.isLt; omega⟩, j)
          (⟨i.1, by have := i.isLt; omega⟩, j) := ⟨rfl, rfl⟩
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true hU)]
    · have hD : Combinatorics.Grid.IsDownStep (m := 3) (n := 3)
          (⟨i.1, by have := i.isLt; omega⟩, j)
          (⟨i.1 + 1, by have := i.isLt; omega⟩, j) := ⟨rfl, rfl⟩
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false hD.not_isUpStep),
        dite_eq_left_of_eq_true (eq_true hD)]
    · have hL : Combinatorics.Grid.IsLeftStep (m := 3) (n := 3)
          (i, ⟨j.1 + 1, by have := j.isLt; omega⟩)
          (i, ⟨j.1, by have := j.isLt; omega⟩) := ⟨rfl, rfl⟩
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false hL.not_isUpStep),
        dite_eq_right_of_eq_false (eq_false hL.not_isDownStep),
        dite_eq_left_of_eq_true (eq_true hL)]
    · have hR : Combinatorics.Grid.IsRightStep (m := 3) (n := 3)
          (i, ⟨j.1, by have := j.isLt; omega⟩)
          (i, ⟨j.1 + 1, by have := j.isLt; omega⟩) := ⟨rfl, rfl⟩
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false hR.not_isUpStep),
        dite_eq_right_of_eq_false (eq_false hR.not_isDownStep),
        dite_eq_right_of_eq_false (eq_false hR.not_isLeftStep)]

private lemma sum_grid3Arc_full (f : GridArc 3 3 → ℝ) :
    (∑ k : GridArc 3 3, f k) =
      (∑ p : Fin 2 × Fin 3, f (.internal ⟨((⟨p.1.1 + 1, by have := p.1.isLt; omega⟩, p.2),
        (⟨p.1.1, by have := p.1.isLt; omega⟩, p.2)),
        Combinatorics.Grid.IsUpStep.adj ⟨rfl, rfl⟩⟩)) +
      (∑ p : Fin 2 × Fin 3, f (.internal ⟨((⟨p.1.1, by have := p.1.isLt; omega⟩, p.2),
        (⟨p.1.1 + 1, by have := p.1.isLt; omega⟩, p.2)),
        Combinatorics.Grid.IsDownStep.adj ⟨rfl, rfl⟩⟩)) +
      (∑ p : Fin 3 × Fin 2, f (.internal ⟨((p.1, ⟨p.2.1 + 1, by have := p.2.isLt; omega⟩),
        (p.1, ⟨p.2.1, by have := p.2.isLt; omega⟩)),
        Combinatorics.Grid.IsLeftStep.adj ⟨rfl, rfl⟩⟩)) +
      (∑ p : Fin 3 × Fin 2, f (.internal ⟨((p.1, ⟨p.2.1, by have := p.2.isLt; omega⟩),
        (p.1, ⟨p.2.1 + 1, by have := p.2.isLt; omega⟩)),
        Combinatorics.Grid.IsRightStep.adj ⟨rfl, rfl⟩⟩)) +
      (∑ i : Fin 3, f (.source i)) + (∑ i : Fin 3, f (.sink i)) := by
  let fSum :
      {e : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
        (Combinatorics.Grid.rectGridGraph 3 3).Adj e.1 e.2} ⊕ Fin 3 ⊕ Fin 3 → ℝ := fun
    | .inl e => f (.internal e) | .inr (.inl i) => f (.source i) | .inr (.inr i) => f (.sink i)
  rw [Fintype.sum_equiv grid3ArcEquiv f fSum (fun k ↦ by cases k <;> rfl), Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  dsimp only [fSum]
  rw [Fintype.sum_equiv grid3InternalEquiv (fun e ↦ f (.internal e))
    (fun x ↦ f (.internal (grid3InternalEquiv.symm x))) (fun e ↦ by simp)]
  simp only [Fintype.sum_sum_type, grid3InternalEquiv, Equiv.coe_fn_symm_mk]
  ring

private def grid3AllRowsUnitFlow : GridArc 3 3 → ℝ
  | .source _ => 1
  | .sink _ => 1
  | .internal e =>
    if e.1.1.1 = e.1.2.1 ∧ (e.1.1.2 : ℕ) + 1 = (e.1.2.2 : ℕ) then 1 else 0

private lemma grid3_src_internal (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k) (e) :
    (gridInterdictionNetwork 3 3 (by decide) (by decide) u hu).src (.internal e) =
      .inr (.inr e.1.1) := rfl

private lemma grid3_src_source (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k) (i) :
    (gridInterdictionNetwork 3 3 (by decide) (by decide) u hu).src (.source i) = .inl () := rfl

private lemma grid3_src_sink (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k) (i) :
    (gridInterdictionNetwork 3 3 (by decide) (by decide) u hu).src (.sink i) =
      .inr (.inr (i, ⟨2, by decide⟩)) := rfl

private lemma grid3_dst_internal (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k) (e) :
    (gridInterdictionNetwork 3 3 (by decide) (by decide) u hu).dst (.internal e) =
      .inr (.inr e.1.2) := rfl

private lemma grid3_dst_source (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k) (i) :
    (gridInterdictionNetwork 3 3 (by decide) (by decide) u hu).dst (.source i) =
      .inr (.inr (i, ⟨0, by decide⟩)) := rfl

private lemma grid3_dst_sink (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k) (i) :
    (gridInterdictionNetwork 3 3 (by decide) (by decide) u hu).dst (.sink i) =
      .inr (.inl ()) := rfl

private lemma grid3_s_eq (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k) :
    (gridInterdictionNetwork 3 3 (by decide) (by decide) u hu).s = .inl () := rfl

private lemma grid3_t_eq (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k) :
    (gridInterdictionNetwork 3 3 (by decide) (by decide) u hu).t = .inr (.inl ()) := rfl

private lemma grid3_cap_eq (u : GridArc 3 3 → ℝ) (hu : ∀ k, 0 ≤ u k) (k) :
    (gridInterdictionNetwork 3 3 (by decide) (by decide) u hu).cap k = u k := rfl

/-- **Flow-conservation orientation discrepancy on the `3 × 3` grid**: because `s` has no incoming
arcs in `gridInterdictionNetwork 3 3`, any solution `(y, y_{ts})` to `IsVerbatimFlowConserve`
forces `y_{ts} = 0`, whereas both `G.maxFlowVal 0 _` and `G.cutDualInfVal 0` equal `3`. -/
theorem verbatimFlowConserve_forces_zero_on_grid3x3 :
    let u : GridArc 3 3 → ℝ := fun | .internal _ => 1 | .source _ => 10 | .sink _ => 10
    let hu : ∀ k : GridArc 3 3, 0 ≤ u k := fun k ↦ by cases k <;> norm_num [u]
    let G := gridInterdictionNetwork 3 3 (by decide) (by decide) u hu
    (∀ y yts, IsVerbatimFlowConserve G y yts → yts = 0) ∧
      G.maxFlowVal 0 (fun _ ↦ zero_le_one) = 3 ∧ G.cutDualInfVal 0 = 3 := by
  intro u hu G
  have hNoIn : ∀ k : GridArc 3 3, G.dst k ≠ G.s := fun k ↦ by
    cases k <;> intro h <;> cases h
  have hZero : ∀ y yts, IsVerbatimFlowConserve G y yts → yts = 0 := fun _ _ hy ↦
    verbatimFlowConserve_eq_zero_of_no_inflow_at_s hNoIn hy
  have hBal : ∀ v : GridVertex 3 3,
      (∑ k : GridArc 3 3, if G.src k = v then grid3AllRowsUnitFlow k else 0) -
        (∑ k : GridArc 3 3, if G.dst k = v then grid3AllRowsUnitFlow k else 0) =
        (if v = G.s then (3 : ℝ) else 0) - (if v = G.t then (3 : ℝ) else 0) := by
    intro v
    rw [sum_grid3Arc_full, sum_grid3Arc_full]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    dsimp only [G]
    rw [grid3_s_eq, grid3_t_eq]
    simp only [grid3_src_internal, grid3_src_source, grid3_src_sink, grid3_dst_internal,
      grid3_dst_source, grid3_dst_sink]
    rcases v with ⟨⟩ | ⟨⟨⟩ | ⟨i₀, j₀⟩⟩
    · simp [grid3AllRowsUnitFlow]; norm_num
    · simp [grid3AllRowsUnitFlow]; norm_num
    · fin_cases i₀ <;> fin_cases j₀ <;> simp [grid3AllRowsUnitFlow]
  have hCap : ∀ k : GridArc 3 3, 0 ≤ grid3AllRowsUnitFlow k ∧
      grid3AllRowsUnitFlow k ≤ G.cap k * (1 - (0 : GridArc 3 3 → ℝ) k) := fun k ↦ by
    dsimp only [G]
    rw [grid3_cap_eq]
    cases k <;> dsimp only [grid3AllRowsUnitFlow, u] <;> (try split_ifs) <;> norm_num
  obtain ⟨f, hfval, _⟩ :=
    (nonnegFlow_iff_outflow_sub_inflow G 0 (fun _ ↦ zero_le_one) grid3AllRowsUnitFlow 3).mp
      ⟨by norm_num, hCap, hBal⟩
  let S₀ : Finset (GridVertex 3 3) :=
    insert (.inl ()) (Finset.univ.image fun i : Fin 3 ↦ .inr (.inr (i, 0)))
  let α₀ : GridVertex 3 3 → ℝ := fun v ↦ if v ∈ S₀ then 0 else 1
  let β₀ : GridArc 3 3 → ℝ := fun k ↦ if G.src k ∈ S₀ ∧ G.dst k ∉ S₀ then 1 else 0
  have hsS₀ : G.s ∈ S₀ := by dsimp only [G]; rw [grid3_s_eq]; simp [S₀]
  have htS₀ : G.t ∉ S₀ := by dsimp only [G]; rw [grid3_t_eq]; simp [S₀]
  have hdual₀ : G.IsCutDualFeasible α₀ β₀ := by
    rw [InterdictionNetwork.isCutDualFeasible_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, by simp [α₀, hsS₀], by simp [α₀, htS₀]⟩
    · dsimp only [α₀, β₀]; by_cases h1 : G.src k ∈ S₀ <;> by_cases h2 : G.dst k ∈ S₀ <;>
        simp [h1, h2]
    · dsimp only [β₀]; split_ifs <;> norm_num
  have hCutObj : G.cutDualObj 0 β₀ = 3 := by
    rw [InterdictionNetwork.cutDualObj_apply, sum_grid3Arc_full]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    dsimp only [β₀, G]
    simp only [grid3_src_internal, grid3_src_source, grid3_src_sink, grid3_dst_internal,
      grid3_dst_source, grid3_dst_sink, grid3_cap_eq, S₀, u]
    norm_num
  have hMax : G.maxFlowVal 0 (fun _ ↦ zero_le_one) = 3 := by
    refine le_antisymm ?_ (hfval ▸ G.flow_val_le_maxFlowVal _ f)
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact (G.cutDualInfVal_le 0 hdual₀).trans_eq hCutObj
  exact ⟨hZero, hMax, (G.maxFlowVal_eq_cutDualInfVal 0 (fun _ ↦ zero_le_one)).symm.trans hMax⟩

/-- **Cut-dual partition-tree bound is an upper bound** (`Fin n` arc index): because
`InterdictionNetwork.cutDualInfVal` is concave on `ℝ^n` and agrees with `G.maxFlowVal` on
`{0, 1}^n`, evaluating `G.cutDualInfVal` at partition-tree leaf expectations upper-bounds the true
expected max-flow for any one-hot binary allocation `x` and path-distinct tree `T`. -/
theorem interdict_cutDual_tree_is_upper_bound {V : Type*} [Fintype V] {n L : ℕ}
    (G : InterdictionNetwork V (Fin n))
    {f : Fin n → Fin 2 → Fin (L + 1) → ℝ} {x : Fin n → Fin (L + 1) → ℝ}
    {T : Optimization.SupportPartitionTree n 1}
    (hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l))
    (hx : IsOneHotBinary x) (hT : T.IsPathDistinct) :
    ∑ ξ : Fin n → Fin 2,
        discreteProdLaw f x ξ *
          G.maxFlowVal (fun i ↦ (ξ i : ℝ))
            (fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (ξ i).isLt) ≤
      treeUpperBound f G.cutDualInfVal T x := by
  let Θ : (Fin n → ℝ) → ℝ := fun z ↦ if h : ∀ i : Fin n, z i ≤ 1 then G.maxFlowVal z h else 0
  have hConc : ConcaveOn ℝ (Optimization.supportBox n 1) G.cutDualInfVal :=
    ⟨Optimization.convex_supportBox n 1, fun z₁ _ z₂ _ a b ha hb hab ↦
      G.concaveOn_cutDualInfVal.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab⟩
  have hDom : ∀ ξ : Fin n → Fin 2,
      Θ (fun i ↦ (ξ i : ℝ)) ≤ G.cutDualInfVal (fun i ↦ (ξ i : ℝ)) := fun ξ ↦ by
    have hξ : ∀ i : Fin n, (ξ i : ℝ) ≤ 1 := fun i ↦ by
      exact_mod_cast Nat.le_of_lt_succ (ξ i).isLt
    dsimp only [Θ]
    rw [dite_eq_left_of_eq_true (eq_true hξ), G.maxFlowVal_eq_cutDualInfVal]
  have hUb := Optimization.expectation_le_partitionTreeUpperBound
    (isProbWeights_discreteMarginalProb hf hx) hT hConc hDom
  rw [← treeUpperBound_def] at hUb
  refine le_trans (le_of_eq ?_) hUb
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hξ : ∀ i : Fin n, (ξ i : ℝ) ≤ 1 := fun i ↦ by
    exact_mod_cast Nat.le_of_lt_succ (ξ i).isLt
  rw [discreteProdLaw_apply, Optimization.prodProbWeights_apply]
  dsimp only [Θ]
  rw [dite_eq_left_of_eq_true (eq_true hξ)]

/-- **Cut-dual partition-tree bound is an upper bound** (general finite arc type `A` via
`e : A ≃ Fin n` and `interdictFeasible bA L x`). -/
theorem interdict_cutDual_tree_is_upper_bound_of_equiv {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq A] {n L : ℕ} (G : InterdictionNetwork V A) (e : A ≃ Fin n) (bA : ℝ)
    {f : A → Fin 2 → Fin (L + 1) → ℝ} {x : A → Fin (L + 1) → ℝ}
    {T : Optimization.SupportPartitionTree n 1}
    (hf : ∀ k l, Optimization.IsProbWeights (fun κ ↦ f k κ l))
    (hx : interdictFeasible bA L x) (hT : T.IsPathDistinct) :
    ∑ ξ : A → Fin 2,
        (∏ k : A, ∑ l : Fin (L + 1), f k (ξ k) l * x k l) *
          G.maxFlowVal (fun k ↦ (ξ k : ℝ))
            (fun k ↦ by exact_mod_cast Nat.le_of_lt_succ (ξ k).isLt) ≤
      treeUpperBound (fun i ↦ f (e.symm i)) (fun z ↦ G.cutDualInfVal (fun k ↦ z (e k))) T
        (fun i ↦ x (e.symm i)) := by
  let f' : Fin n → Fin 2 → Fin (L + 1) → ℝ := fun i ↦ f (e.symm i)
  let x' : Fin n → Fin (L + 1) → ℝ := fun i ↦ x (e.symm i)
  have hf' : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f' i κ l) := fun i l ↦ hf (e.symm i) l
  have hx' : IsOneHotBinary x' := ((interdictFeasible_iff_isOneHotBinary e bA x).mp hx).1
  let Θ : (Fin n → ℝ) → ℝ := fun z ↦
    if h : ∀ k : A, z (e k) ≤ 1 then G.maxFlowVal (fun k ↦ z (e k)) h else 0
  let Θtilde : (Fin n → ℝ) → ℝ := fun z ↦ G.cutDualInfVal (fun k ↦ z (e k))
  have hConc : ConcaveOn ℝ (Optimization.supportBox n 1) Θtilde := by
    refine ⟨Optimization.convex_supportBox n 1, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    exact G.concaveOn_cutDualInfVal.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hDom : ∀ η : Fin n → Fin 2, Θ (fun i ↦ (η i : ℝ)) ≤ Θtilde (fun i ↦ (η i : ℝ)) := by
    intro η
    have hη : ∀ k : A, (η (e k) : ℝ) ≤ 1 := fun k ↦ by
      exact_mod_cast Nat.le_of_lt_succ (η (e k)).isLt
    dsimp only [Θ, Θtilde]
    rw [dite_eq_left_of_eq_true (eq_true hη), G.maxFlowVal_eq_cutDualInfVal]
  have hUb := Optimization.expectation_le_partitionTreeUpperBound
    (isProbWeights_discreteMarginalProb hf' hx') hT hConc hDom
  rw [← treeUpperBound_def] at hUb
  refine le_trans (le_of_eq ?_) hUb
  let eMap : (A → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun ξ i ↦ ξ (e.symm i), invFun := fun η k ↦ η (e k)
      left_inv := fun ξ ↦ funext fun k ↦ by simp
      right_inv := fun η ↦ funext fun i ↦ by simp }
  refine Fintype.sum_equiv eMap _ _ fun ξ ↦ ?_
  have hProd : (∏ k : A, ∑ l : Fin (L + 1), f k (ξ k) l * x k l) =
      Optimization.prodProbWeights (discreteMarginalProb f' x') (eMap ξ) := by
    rw [Optimization.prodProbWeights_apply]
    refine Fintype.prod_equiv e _ _ fun k ↦ ?_
    rw [discreteMarginalProb_apply]; simp [f', x', eMap]
  have hFlowEq :
      G.maxFlowVal (fun k ↦ (ξ k : ℝ))
          (fun k ↦ by exact_mod_cast Nat.le_of_lt_succ (ξ k).isLt) =
        Θ (fun i ↦ (eMap ξ i : ℝ)) := by
    have hη : ∀ k : A, (eMap ξ (e k) : ℝ) ≤ 1 := fun k ↦ by
      exact_mod_cast Nat.le_of_lt_succ (eMap ξ (e k)).isLt
    dsimp only [Θ]
    rw [dite_eq_left_of_eq_true (eq_true hη)]
    have hFun : (fun k : A ↦ (ξ k : ℝ)) = (fun k : A ↦ (eMap ξ (e k) : ℝ)) :=
      funext fun k ↦ by simp [eMap]
    congr 1
  rw [hProd, hFlowEq]

/-- **Counterexample showing the interdiction cut-dual tree problem can strictly exceed `z^*`**:
on the 2-arc series network `0 → 1 → 2` with unit capacities, singleton one-hot feasible set
`{x₀}`, and failure marginals `(1 / 2, 1 / 2)`, the true expected max-flow (`z^*`) is `1 / 4`,
while the root cut-dual value `G.cutDualInfVal ![1 / 2, 1 / 2]` equals `1 / 2 > 1 / 4`. -/
theorem exists_interdict_tree_upper_exceeds_true_opt :
    ∃ (G : InterdictionNetwork (Fin 3) (Fin 2)) (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (X : Set (Fin 2 → Fin 2 → ℝ)) (x₀ : Fin 2 → Fin 2 → ℝ),
      G.s = 0 ∧ G.t = 2 ∧ G.src = ![0, 1] ∧ G.dst = ![1, 2] ∧ G.cap = ![1, 1] ∧
      X = {x₀} ∧ interdictFeasible 1 1 x₀ ∧
      (∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l)) ∧
      meanCapacityVec f x₀ = ![1 / 2, 1 / 2] ∧
      firstStageOptVal X (fun _ ↦ 0) (fun i κ x' ↦ discreteMarginalProb f x' i κ)
        (fun z ↦ if h : ∀ k : Fin 2, z k ≤ 1 then G.maxFlowVal z h else 0) = 1 / 4 ∧
      G.cutDualInfVal (meanCapacityVec f x₀) = 1 / 2 ∧
      treeUpperBound f G.cutDualInfVal (Optimization.rootTree 2 1) x₀ = 1 / 2 ∧
      firstStageOptVal X (fun _ ↦ 0) (fun i κ x' ↦ discreteMarginalProb f x' i κ)
          (fun z ↦ if h : ∀ k : Fin 2, z k ≤ 1 then G.maxFlowVal z h else 0) <
        G.cutDualInfVal (meanCapacityVec f x₀) := by
  let G : InterdictionNetwork (Fin 3) (Fin 2) :=
    { src := ![0, 1], dst := ![1, 2], s := 0, t := 2, hst := by decide
      cap := ![1, 1], cap_nonneg := fun k ↦ by fin_cases k <;> norm_num }
  let f : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2
  let x₀ : Fin 2 → Fin 2 → ℝ := ((oneHotEquiv 2 1).symm ![0, 0]).1
  let X : Set (Fin 2 → Fin 2 → ℝ) := {x₀}
  have hx₀ : IsOneHotBinary x₀ := ((oneHotEquiv 2 1).symm ![0, 0]).2
  have hFeasX : interdictFeasible 1 1 x₀ :=
    (interdictFeasible_iff_isOneHotBinary (Equiv.refl (Fin 2)) 1 x₀).mpr ⟨hx₀, by
      have h0 : ∑ l : Fin 2, (l : ℝ) * x₀ 0 l = 0 := by simp [x₀, oneHotEquiv_symm_apply]
      have h1 : ∑ l : Fin 2, (l : ℝ) * x₀ 1 l = 0 := by simp [x₀, oneHotEquiv_symm_apply]
      rw [Fin.sum_univ_two, h0, h1]; norm_num⟩
  have hf : ∀ i l, Optimization.IsProbWeights (fun κ ↦ f i κ l) := fun _ _ ↦
    ⟨fun _ ↦ by norm_num [f], by rw [Fin.sum_univ_two]; norm_num [f]⟩
  have hm : discreteMarginalProb f x₀ = fun _ _ ↦ 1 / 2 := by
    ext i κ; rw [discreteMarginalProb_eq_of_isOneHot f hx₀ i κ]
  have hMean : meanCapacityVec f x₀ = ![1 / 2, 1 / 2] := by
    ext i; rw [meanCapacityVec_apply, hm, Fin.sum_univ_two]; fin_cases i <;> norm_num
  have hDualS0 : G.IsCutDualFeasible ![0, 1, 1] ![1, 0] := by
    rw [InterdictionNetwork.isCutDualFeasible_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, rfl, rfl⟩
    · fin_cases k <;> norm_num [G]
    · fin_cases k <;> norm_num
  have hDualS1 : G.IsCutDualFeasible ![0, 0, 1] ![0, 1] := by
    rw [InterdictionNetwork.isCutDualFeasible_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, rfl, rfl⟩
    · fin_cases k <;> norm_num [G]
    · fin_cases k <;> norm_num
  have hFlow00 : G.maxFlowVal ![0, 0] (fun k ↦ by fin_cases k <;> norm_num) = 1 := by
    have hyBal : ∀ v : Fin 3,
        (∑ k : Fin 2, if G.src k = v then (![1, 1] : Fin 2 → ℝ) k else 0) -
          (∑ k : Fin 2, if G.dst k = v then (![1, 1] : Fin 2 → ℝ) k else 0) =
          (if v = G.s then (1 : ℝ) else 0) - (if v = G.t then (1 : ℝ) else 0) := fun v ↦ by
      fin_cases v <;> simp [G, Fin.sum_univ_two]
    obtain ⟨fl, hfl, _⟩ := (nonnegFlow_iff_outflow_sub_inflow G ![0, 0]
      (fun k ↦ by fin_cases k <;> norm_num) ![1, 1] 1).mp
      ⟨zero_le_one, fun k ↦ by fin_cases k <;> norm_num [G], hyBal⟩
    refine le_antisymm ?_ (calc (1 : ℝ) = fl.val := hfl.symm
      _ ≤ G.maxFlowVal ![0, 0] _ := G.flow_val_le_maxFlowVal _ fl)
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact (G.cutDualInfVal_le ![0, 0] hDualS0).trans_eq
      (by rw [InterdictionNetwork.cutDualObj_apply, Fin.sum_univ_two]; norm_num [G])
  have hFlow01 : G.maxFlowVal ![0, 1] (fun k ↦ by fin_cases k <;> norm_num) = 0 := by
    refine le_antisymm ?_ (G.maxFlowVal_nonneg _ _)
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact (G.cutDualInfVal_le ![0, 1] hDualS1).trans_eq
      (by rw [InterdictionNetwork.cutDualObj_apply, Fin.sum_univ_two]; norm_num [G])
  have hFlow10 : G.maxFlowVal ![1, 0] (fun k ↦ by fin_cases k <;> norm_num) = 0 := by
    refine le_antisymm ?_ (G.maxFlowVal_nonneg _ _)
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact (G.cutDualInfVal_le ![1, 0] hDualS0).trans_eq
      (by rw [InterdictionNetwork.cutDualObj_apply, Fin.sum_univ_two]; norm_num [G])
  have hFlow11 : G.maxFlowVal ![1, 1] (fun k ↦ by fin_cases k <;> norm_num) = 0 := by
    refine le_antisymm ?_ (G.maxFlowVal_nonneg _ _)
    rw [G.maxFlowVal_eq_cutDualInfVal]
    exact (G.cutDualInfVal_le ![1, 1] hDualS0).trans_eq
      (by rw [InterdictionNetwork.cutDualObj_apply, Fin.sum_univ_two]; norm_num [G])
  have hOptVal : firstStageOptVal X (fun _ ↦ 0) (fun i κ x' ↦ discreteMarginalProb f x' i κ)
      (fun z ↦ if h : ∀ k : Fin 2, z k ≤ 1 then G.maxFlowVal z h else 0) = 1 / 4 := by
    rw [firstStageOptVal_apply, show X = {x₀} from rfl, Set.image_singleton, csInf_singleton,
      firstStageObj_apply, zero_add]
    let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun ξ ↦ (ξ 0, ξ 1), invFun := fun q i ↦ if i = 0 then q.1 else q.2
        left_inv := fun ξ ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun q ↦ by ext <;> rfl }
    have hLe2 : ∀ a b : Fin 2, ∀ k : Fin 2, (![(a : ℝ), (b : ℝ)] : Fin 2 → ℝ) k ≤ 1 :=
      fun a b k ↦ by
        fin_cases k
        · dsimp; exact_mod_cast Nat.le_of_lt_succ a.isLt
        · dsimp; exact_mod_cast Nat.le_of_lt_succ b.isLt
    let g : Fin 2 → Fin 2 → ℝ := fun a b ↦
      (1 / 4 : ℝ) * G.maxFlowVal ![(a : ℝ), (b : ℝ)] (hLe2 a b)
    have hCongr : ∀ ξ : Fin 2 → Fin 2,
        prodLaw (fun i κ x' ↦ discreteMarginalProb f x' i κ) x₀ ξ *
          (if h : ∀ k : Fin 2, (ξ k : ℝ) ≤ 1 then G.maxFlowVal (fun i ↦ (ξ i : ℝ)) h else 0) =
          g (ξ 0) (ξ 1) := fun ξ ↦ by
      have hξ : ∀ k : Fin 2, (ξ k : ℝ) ≤ 1 := fun k ↦ by
        exact_mod_cast Nat.le_of_lt_succ (ξ k).isLt
      rw [dite_eq_left_of_eq_true (eq_true hξ), prodLaw_apply, hm, Fin.prod_univ_two]
      have hVec : (fun i : Fin 2 ↦ (ξ i : ℝ)) = ![(ξ 0 : ℝ), (ξ 1 : ℝ)] := by
        ext i; fin_cases i <;> rfl
      have hValEq : G.maxFlowVal (fun i ↦ (ξ i : ℝ)) hξ =
          G.maxFlowVal ![(ξ 0 : ℝ), (ξ 1 : ℝ)] (hLe2 (ξ 0) (ξ 1)) := by
        congr 1
      rw [hValEq]; dsimp only [g]; ring
    rw [Finset.sum_congr rfl fun ξ _ ↦ hCongr ξ]
    rw [Fintype.sum_equiv e (fun ξ ↦ g (ξ 0) (ξ 1)) (fun q ↦ g q.1 q.2) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [g]; simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one]
    rw [hFlow00, hFlow01, hFlow10, hFlow11]; norm_num
  have hCutHalf : G.cutDualInfVal (meanCapacityVec f x₀) = 1 / 2 := by
    rw [hMean]
    refine le_antisymm ?_ (G.le_cutDualInfVal ![1 / 2, 1 / 2] fun α β hD ↦ ?_)
    · exact (G.cutDualInfVal_le ![1 / 2, 1 / 2] hDualS0).trans_eq
        (by rw [InterdictionNetwork.cutDualObj_apply, Fin.sum_univ_two]; norm_num [G])
    · have h0 := hD.reducedCost 0; have h1 := hD.reducedCost 1
      have hs := hD.alpha_s; have ht := hD.alpha_t
      simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 hs ht
      rw [InterdictionNetwork.cutDualObj_apply, Fin.sum_univ_two]
      simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hTreeUb : treeUpperBound f G.cutDualInfVal (Optimization.rootTree 2 1) x₀ = 1 / 2 := by
    rw [treeUpperBound_def, Optimization.partitionTreeUpperBound_def, Optimization.rootTree_eq,
      Optimization.partitionTreeLowerBound_root, ← meanCapacityVec_def, hCutHalf]
  exact ⟨G, f, X, x₀, rfl, rfl, rfl, rfl, rfl, rfl, hFeasX, hf, hMean, hOptVal, hCutHalf,
    hTreeUb, by linarith⟩

/-- Penalized max-flow objective with verbatim sign `y_{ts} - \sum_{k \in A} (1 - \xi_k) y_k`. -/
noncomputable def InterdictionNetwork.verbatimPenalizedMaxFlowVal {V A : Type*} [Fintype V]
    [Fintype A] (G : InterdictionNetwork V A) (ξ : A → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
    v = f.val - ∑ k : A, (1 - ξ k) * arrowVal f k}

lemma InterdictionNetwork.verbatimPenalizedMaxFlowVal_def {V A : Type*} [Fintype V] [Fintype A]
    (G : InterdictionNetwork V A) (ξ : A → ℝ) :
    G.verbatimPenalizedMaxFlowVal ξ =
      sSup {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
        v = f.val - ∑ k : A, (1 - ξ k) * arrowVal f k} := rfl

@[simp, grind =] lemma InterdictionNetwork.verbatimPenalizedMaxFlowVal_apply {V A : Type*}
    [Fintype V] [Fintype A] (G : InterdictionNetwork V A) (ξ : A → ℝ) :
    G.verbatimPenalizedMaxFlowVal ξ =
      sSup {v : ℝ | ∃ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
        v = f.val - ∑ k : A, (1 - ξ k) * arrowVal f k} := rfl

/-- **Penalized max-flow sign discrepancy**: on the unit-capacity 1-arc network `0 → 1`, the
verbatim penalty `y_{ts} - \sum_k (1 - \xi_k) y_k` gives `0 < 1` at `\xi = 0` and `1 > 0` at
`\xi = 1`, while the corrected `G.penalizedMaxFlowVal` matches `G.maxFlowVal` on both `0` and
`1`. -/
theorem verbatimPenalizedMaxFlowVal_discrepancy :
    ∃ G : InterdictionNetwork (Fin 2) (Fin 1),
      G.s = 0 ∧ G.t = 1 ∧ G.src = (fun _ ↦ 0) ∧ G.dst = (fun _ ↦ 1) ∧ G.cap = (fun _ ↦ 1) ∧
      G.verbatimPenalizedMaxFlowVal 0 = 0 ∧
      G.maxFlowVal 0 (fun _ ↦ zero_le_one) = 1 ∧
      G.verbatimPenalizedMaxFlowVal 0 < G.maxFlowVal 0 (fun _ ↦ zero_le_one) ∧
      G.verbatimPenalizedMaxFlowVal 1 = 1 ∧
      G.maxFlowVal 1 (fun _ ↦ le_rfl) = 0 ∧
      G.maxFlowVal 1 (fun _ ↦ le_rfl) < G.verbatimPenalizedMaxFlowVal 1 ∧
      G.penalizedMaxFlowVal 0 = G.maxFlowVal 0 (fun _ ↦ zero_le_one) ∧
      G.penalizedMaxFlowVal 1 = G.maxFlowVal 1 (fun _ ↦ le_rfl) := by
  let G : InterdictionNetwork (Fin 2) (Fin 1) :=
    { src := fun _ ↦ 0, dst := fun _ ↦ 1, s := 0, t := 1, hst := by decide
      cap := fun _ ↦ 1, cap_nonneg := fun _ ↦ zero_le_one }
  have hFlowEq : ∀ (f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t),
      arrowVal f 0 = f.val ∧ f.val ≤ 1 := by
    intro f
    have hBal := outflow_sub_inflow_eq f 0
    simp only [G, Fin.sum_univ_one, ↓reduceIte, zero_ne_one, one_ne_zero, sub_zero] at hBal
    have hCap := arrowVal_le_cap f 0
    simp only [TauCeti.Assignment.map_apply, InterdictionNetwork.tauCap_apply,
      G, Pi.zero_apply, sub_zero, mul_one] at hCap
    exact ⟨hBal, hBal ▸ hCap⟩
  have hUnitExists : ∃ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
      f.val = 1 ∧ ∀ k : Fin 1, arrowVal f k = 1 :=
    (nonnegFlow_iff_outflow_sub_inflow G 0 (fun _ ↦ zero_le_one) (fun _ ↦ 1) 1).mp
      ⟨zero_le_one, fun _ ↦ ⟨zero_le_one, by simp [G]⟩, fun v ↦ by fin_cases v <;> simp [G]⟩
  obtain ⟨f1, hf1Val, _⟩ := hUnitExists
  let f0 : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t :=
    TauCeti.Flow.zero (fun _ _ e ↦ (G.tauCap 0 (fun _ ↦ zero_le_one) e).2)
  have hMax0 : G.maxFlowVal 0 (fun _ ↦ zero_le_one) = 1 := by
    refine le_antisymm ?_ (hf1Val ▸ G.flow_val_le_maxFlowVal _ f1)
    rw [G.maxFlowVal_apply]
    exact csSup_le ⟨f1.val, f1, rfl⟩ fun _ ⟨f, hf⟩ ↦ hf ▸ (hFlowEq f).2
  have hMax1 : G.maxFlowVal 1 (fun _ ↦ le_rfl) = 0 := by
    refine le_antisymm ?_ (G.maxFlowVal_nonneg 1 _)
    rw [G.maxFlowVal_apply]
    let fz : TauCeti.NonnegFlow (G.tauCap 1 (fun _ ↦ le_rfl)) G.s G.t :=
      TauCeti.Flow.zero (fun _ _ e ↦ (G.tauCap 1 (fun _ ↦ le_rfl) e).2)
    refine csSup_le ⟨fz.val, fz, rfl⟩ fun _ ⟨f, hf⟩ ↦ ?_
    have hBal := outflow_sub_inflow_eq f 0
    simp only [G, Fin.sum_univ_one, ↓reduceIte, zero_ne_one, one_ne_zero, sub_zero] at hBal
    have hCap := arrowVal_le_cap f 0
    simp only [TauCeti.Assignment.map_apply, InterdictionNetwork.tauCap_apply,
      G, Pi.one_apply, sub_self, mul_zero] at hCap
    linarith
  have hVerb0 : G.verbatimPenalizedMaxFlowVal 0 = 0 := by
    rw [InterdictionNetwork.verbatimPenalizedMaxFlowVal_apply]
    have hAll0 : ∀ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
        f.val - ∑ k : Fin 1, (1 - (0 : Fin 1 → ℝ) k) * arrowVal f k = 0 := fun f ↦ by
      simp only [Pi.zero_apply, sub_zero, one_mul, Fin.sum_univ_one, (hFlowEq f).1, sub_self]
    refine le_antisymm (csSup_le ⟨_, f0, rfl⟩ ?_) (le_csSup ⟨0, ?_⟩ ⟨f0, (hAll0 f0).symm⟩)
    · rintro _ ⟨f, rfl⟩; rw [hAll0 f]
    · rintro _ ⟨f, rfl⟩; rw [hAll0 f]
  have hVerb1 : G.verbatimPenalizedMaxFlowVal 1 = 1 := by
    rw [InterdictionNetwork.verbatimPenalizedMaxFlowVal_apply]
    have hAllId : ∀ f : TauCeti.NonnegFlow (G.tauCap 0 (fun _ ↦ zero_le_one)) G.s G.t,
        f.val - ∑ k : Fin 1, (1 - (1 : Fin 1 → ℝ) k) * arrowVal f k = f.val := fun f ↦ by
      simp only [Pi.one_apply, sub_self, zero_mul, Finset.sum_const_zero, sub_zero]
    refine le_antisymm (csSup_le ⟨_, f1, rfl⟩ ?_) (le_csSup ⟨1, ?_⟩ ⟨f1, by rw [hAllId, hf1Val]⟩)
    · rintro _ ⟨f, rfl⟩; rw [hAllId f]; exact (hFlowEq f).2
    · rintro _ ⟨f, rfl⟩; rw [hAllId f]; exact (hFlowEq f).2
  have hPen0 : G.penalizedMaxFlowVal 0 = G.maxFlowVal 0 (fun _ ↦ zero_le_one) := by
    have hEq0 : (fun k : Fin 1 ↦ ((0 : Fin 1 → Fin 2) k : ℝ)) = 0 := funext fun _ ↦ by simp
    have h := G.penalizedMaxFlowVal_eq_maxFlowVal (0 : Fin 1 → Fin 2)
    simp only [hEq0] at h
    exact h
  have hPen1 : G.penalizedMaxFlowVal 1 = G.maxFlowVal 1 (fun _ ↦ le_rfl) := by
    have hEq1 : (fun k : Fin 1 ↦ (((fun _ ↦ (1 : Fin 2)) k : ℝ))) = 1 := by
      ext k; simp
    have h := G.penalizedMaxFlowVal_eq_maxFlowVal (fun _ ↦ (1 : Fin 2))
    simp only [hEq1] at h
    exact h
  exact ⟨G, rfl, rfl, rfl, rfl, rfl, hVerb0, hMax0, by linarith, hVerb1, hMax1, by linarith,
    hPen0, hPen1⟩

end InterdictionErrata

end Papers.arxiv_2409_08403
