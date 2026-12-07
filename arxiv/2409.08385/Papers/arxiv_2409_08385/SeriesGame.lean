module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Affar, Hugh Medal, "A Successive
   Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
   Decision-Dependent Probability Distributions", arXiv:2409.08385 (v1),
   https://arxiv.org/abs/2409.08385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08385.SeriesNetwork

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Series-Network Tri-Level Game, Partition Trees, and Tightening (`arXiv:2409.08385`)

Intended-domain `TriLevelGame` and `PartTree` instantiations on the 3-vertex series network
`0 → 1 → 2` (`SeriesPathHom`, `seriesFlowRecourseLP`), strict tightening under partition
refinement, and tree/selection counterexamples for `arXiv:2409.08385v1`:

- **Series-network `TriLevelGame` instantiation**: binary one-hot defender/attacker allocations
  (`singleArcLevelSel`, `isBinarySelectionFeasible_singleArcLevelSel`), product contest
  probabilities (`seriesCompTable`, `seriesProductProb`, `isProductDist_seriesProductProb`),
  negated max-flow recourse (`seriesNetworkGame`), a non-affine `IsConcaveEquivalent` witness
  (`isConcaveEquivalent_seriesNetworkGame`), and strict lower/upper bound tightening under
  partition refinement (`seriesNetworkGame_strict_tightening`).
- **2-leaf and depth-2 partition trees & dual/defender inhabitations**: `seriesFirstArcTree`,
  `seriesFirstArcTree_isPartitionTree`, `seriesFirstArcTree_eval_eq`, `seriesDepthTwoTree`,
  `seriesDepthTwoTree_isPartitionTree_and_refines`,
  `seriesFirstArcTree_attackerDualFeasible`, `seriesFirstArcTree_maxFlowAttackerFeasible`, and
  `seriesFirstArcTree_defenderFeasible`.
- **Tree-probability & level-selection counterexamples**:
  `exists_unconditional_tree_prob_depth2_counterexample` (`main.tex:728`) and
  `exists_binary_selection_le_one_not_prob_counterexample` (`main.tex:688–689`).

## Main declarations

- `Papers.arxiv_2409_08385.singleArcLevelSel`,
  `Papers.arxiv_2409_08385.isBinarySelectionFeasible_singleArcLevelSel`,
  `Papers.arxiv_2409_08385.seriesCompTable`, `Papers.arxiv_2409_08385.seriesProductProb`,
  `Papers.arxiv_2409_08385.isProductDist_seriesProductProb`,
  `Papers.arxiv_2409_08385.binarySquareSupport`, `Papers.arxiv_2409_08385.convex_unitSquare`,
  `Papers.arxiv_2409_08385.seriesNetworkGame`,
  `Papers.arxiv_2409_08385.isConcaveEquivalent_seriesNetworkGame`,
  `Papers.arxiv_2409_08385.seriesNetworkGame_strict_tightening`.
- `Papers.arxiv_2409_08385.seriesFirstArcTree`,
  `Papers.arxiv_2409_08385.seriesFirstArcTree_isPartitionTree`,
  `Papers.arxiv_2409_08385.seriesFirstArcTree_eval_eq`,
  `Papers.arxiv_2409_08385.seriesDepthTwoTree`,
  `Papers.arxiv_2409_08385.seriesDepthTwoTree_isPartitionTree_and_refines`,
  `Papers.arxiv_2409_08385.seriesFirstArcTree_attackerDualFeasible`,
  `Papers.arxiv_2409_08385.seriesFirstArcTree_maxFlowAttackerFeasible`,
  `Papers.arxiv_2409_08385.seriesFirstArcTree_defenderFeasible`.
- `Papers.arxiv_2409_08385.exists_unconditional_tree_prob_depth2_counterexample`,
  `Papers.arxiv_2409_08385.exists_binary_selection_le_one_not_prob_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2409.08385v1`):
  - Section 6 & 7 (`main.tex:460–670`,
    `img/tree-attacker-4-3-1.tex`, `img/tree-defender-6-2.tex`, `img/tree-attacker-9-3-2.tex`):
    `singleArcLevelSel`, `seriesProductProb`, `seriesFirstArcTree`, `seriesFirstArcTree_eval_eq`,
    `seriesDepthTwoTree`, `seriesDepthTwoTree_isPartitionTree_and_refines`,
    `seriesFirstArcTree_attackerDualFeasible`.
  - Section 8.1 (`main.tex:675–749`, `(25)` at `main.tex:704–706`, `(28)`–`(29)` at
    `main.tex:730–748`): `seriesNetworkGame`, `isConcaveEquivalent_seriesNetworkGame`,
    `seriesNetworkGame_strict_tightening`, `seriesFirstArcTree_maxFlowAttackerFeasible`,
    `seriesFirstArcTree_defenderFeasible`, `exists_unconditional_tree_prob_depth2_counterexample`,
    and `exists_binary_selection_le_one_not_prob_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for Section 8.1 (`main.tex:688–689, 728`).
-/

public section

namespace Papers.arxiv_2409_08385

open scoped BigOperators Matrix
open TauCeti Optimization

section SeriesGameInstantiation

/-- Binary level-selection vector choosing level `1` on arc `k₀ : Fin 2` and level `0` on the
other arc (budget `1`, `L = 1`). -/
@[expose] def singleArcLevelSel (k₀ : Fin 2) : Fin 2 → Fin 2 → ℝ :=
  fun k ℓ ↦ if (k = k₀ ∧ ℓ = 1) ∨ (k ≠ k₀ ∧ ℓ = 0) then 1 else 0

lemma singleArcLevelSel_def (k₀ : Fin 2) :
    singleArcLevelSel k₀ = fun k ℓ ↦ if (k = k₀ ∧ ℓ = 1) ∨ (k ≠ k₀ ∧ ℓ = 0) then 1 else 0 := rfl

@[simp, grind =] lemma singleArcLevelSel_apply (k₀ k ℓ : Fin 2) :
    singleArcLevelSel k₀ k ℓ = if (k = k₀ ∧ ℓ = 1) ∨ (k ≠ k₀ ∧ ℓ = 0) then 1 else 0 := rfl

/-- `singleArcLevelSel k₀` satisfies `IsBinarySelectionFeasible 1 1`. -/
theorem isBinarySelectionFeasible_singleArcLevelSel (k₀ : Fin 2) :
    IsBinarySelectionFeasible 1 1 (singleArcLevelSel k₀) := by
  refine ⟨fun k ℓ ↦ by dsimp [singleArcLevelSel]; split_ifs <;> simp,
    fun k ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    by_cases hk : k = k₀ <;> simp [singleArcLevelSel, hk]
  · rw [Fin.sum_univ_two]
    fin_cases k₀ <;>
      simp [binaryLevelAllocation_apply, singleArcLevelSel]

/-- Component probability table `f k ω ℓ ℓ'` for `SeriesPathHom` using `contestStateProb` on
binary outcomes `{0, 1} ⊆ ℝ`. -/
@[expose] noncomputable def seriesCompTable (_ : Fin 2) (ω : ℝ) (ℓ ℓ' : Fin 2) : ℝ :=
  if ω = 1 then contestStateProb 1 (ℓ : ℝ) (ℓ' : ℝ)
  else if ω = 0 then contestStateProb 0 (ℓ : ℝ) (ℓ' : ℝ)
  else 0

lemma seriesCompTable_def (k : Fin 2) (ω : ℝ) (ℓ ℓ' : Fin 2) :
    seriesCompTable k ω ℓ ℓ' =
      (if ω = 1 then contestStateProb 1 (ℓ : ℝ) (ℓ' : ℝ)
        else if ω = 0 then contestStateProb 0 (ℓ : ℝ) (ℓ' : ℝ) else 0) := rfl

@[simp, grind =] lemma seriesCompTable_one (k : Fin 2) (ℓ ℓ' : Fin 2) :
    seriesCompTable k 1 ℓ ℓ' = contestStateProb 1 (ℓ : ℝ) (ℓ' : ℝ) := by
  simp [seriesCompTable_def]

@[simp, grind =] lemma seriesCompTable_zero (k : Fin 2) (ℓ ℓ' : Fin 2) :
    seriesCompTable k 0 ℓ ℓ' = contestStateProb 0 (ℓ : ℝ) (ℓ' : ℝ) := by
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  simp [seriesCompTable_def, h01]

/-- Decision-dependent product probability distribution on `Fin 2 → ℝ` induced by `binaryLevelProb`
and `seriesCompTable` (`IsProductDist`). -/
@[expose] noncomputable def seriesProductProb (x v : Fin 2 → Fin 2 → ℝ) (ω : Fin 2 → ℝ) : ℝ :=
  ∏ k : Fin 2, binaryLevelProb 1 1 seriesCompTable x v k (ω k)

lemma seriesProductProb_def (x v : Fin 2 → Fin 2 → ℝ) (ω : Fin 2 → ℝ) :
    seriesProductProb x v ω = ∏ k : Fin 2, binaryLevelProb 1 1 seriesCompTable x v k (ω k) := rfl

@[simp, grind =] lemma seriesProductProb_apply (x v : Fin 2 → Fin 2 → ℝ) (ω : Fin 2 → ℝ) :
    seriesProductProb x v ω = ∏ k : Fin 2, binaryLevelProb 1 1 seriesCompTable x v k (ω k) := rfl

/-- `seriesProductProb` satisfies `IsProductDist`. -/
theorem isProductDist_seriesProductProb :
    IsProductDist (fun k x v a ↦ binaryLevelProb 1 1 seriesCompTable x v k a)
      seriesProductProb :=
  fun _ _ _ ↦ rfl

/-- Finite binary support `Fintype.piFinset (fun _ : Fin 2 ↦ ({0, 1} : Finset ℝ))` of `{0, 1}^2`. -/
@[expose] noncomputable def binarySquareSupport : Finset (Fin 2 → ℝ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ ({0, 1} : Finset ℝ)

lemma binarySquareSupport_def :
    binarySquareSupport = Fintype.piFinset fun _ : Fin 2 ↦ ({0, 1} : Finset ℝ) := rfl

@[simp, grind =] lemma mem_binarySquareSupport {ω : Fin 2 → ℝ} :
    ω ∈ binarySquareSupport ↔ ∀ k : Fin 2, ω k = 0 ∨ ω k = 1 := by
  simp [binarySquareSupport_def]

/-- Convexity of the unit square `[0, 1]^2` in `Fin 2 → ℝ`. -/
theorem convex_unitSquare :
    Convex ℝ {ω : Fin 2 → ℝ | ∀ j : Fin 2, ω j ∈ Set.Icc (0 : ℝ) 1} := by
  rintro ω₁ h₁ ω₂ h₂ a b ha hb hab j
  have hj₁ := h₁ j
  have hj₂ := h₂ j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hj₁.1) (mul_nonneg hb hj₂.1), ?_⟩
  calc
    a * ω₁ j + b * ω₂ j ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hj₁.2 ha) (mul_le_mul_of_nonneg_left hj₂.2 hb)
    _ = 1 := by linarith

/-- **Intended-domain `TriLevelGame` instantiation** on the 2-arc series path (`SeriesPathHom`):
defender and attacker select one-hot binary allocations in
`{singleArcLevelSel 0, singleArcLevelSel 1}` (satisfying `IsBinarySelectionFeasible 1 1`),
probabilities are given by `seriesProductProb` (`IsProductDist` + `binaryLevelProb` +
`contestStateProb`), and the operator solves the convex minimization recourse
`lpRecourse seriesFlowRecourseLP` (`= -maxFlowRecourse`, so defender `sInf` maximizes expected max
flow while attacker `sSup` minimizes expected max flow). -/
@[expose] noncomputable def seriesNetworkGame :
    TriLevelGame (Fin 2 → Fin 2 → ℝ) (Fin 2 → Fin 2 → ℝ) (Fin 2 → ℝ) where
  defenderSet := {singleArcLevelSel 0, singleArcLevelSel 1}
  attackerSet := {singleArcLevelSel 0, singleArcLevelSel 1}
  support := binarySquareSupport
  convexDomain := {ω | ∀ j : Fin 2, ω j ∈ Set.Icc (0 : ℝ) 1}
  prob := seriesProductProb
  recourse := lpRecourse seriesFlowRecourseLP
  convex_domain := convex_unitSquare
  support_subset := by
    intro ω hω j
    have hj := Fintype.mem_piFinset.mp hω j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj <;> rw [hj] <;> exact ⟨by norm_num, by norm_num⟩
  isFiniteProbDist := by
    intro x hx v hv
    refine isFiniteProbDist_of_isProductDist isProductDist_seriesProductProb
      (fun _ ↦ {0, 1}) x v fun k ↦ ?_
    have hx_one : ∃ ℓ₀ : Fin 2, ∀ ℓ, x k ℓ = if ℓ = ℓ₀ then 1 else 0 := by
      rcases hx with rfl | rfl <;> fin_cases k
      · exact ⟨1, fun ℓ ↦ by fin_cases ℓ <;> rfl⟩
      · exact ⟨0, fun ℓ ↦ by fin_cases ℓ <;> rfl⟩
      · exact ⟨0, fun ℓ ↦ by fin_cases ℓ <;> rfl⟩
      · exact ⟨1, fun ℓ ↦ by fin_cases ℓ <;> rfl⟩
    have hv_one : ∃ ℓ₀' : Fin 2, ∀ ℓ', v k ℓ' = if ℓ' = ℓ₀' then 1 else 0 := by
      rcases hv with rfl | rfl <;> fin_cases k
      · exact ⟨1, fun ℓ' ↦ by fin_cases ℓ' <;> rfl⟩
      · exact ⟨0, fun ℓ' ↦ by fin_cases ℓ' <;> rfl⟩
      · exact ⟨0, fun ℓ' ↦ by fin_cases ℓ' <;> rfl⟩
      · exact ⟨1, fun ℓ' ↦ by fin_cases ℓ' <;> rfl⟩
    obtain ⟨ℓ₀, hℓ₀⟩ := hx_one
    obtain ⟨ℓ₀', hℓ₀'⟩ := hv_one
    have heval : ∀ a : ℝ, binaryLevelProb 1 1 seriesCompTable x v k a =
        seriesCompTable k a ℓ₀ ℓ₀' := fun a ↦
      binaryLevelProb_single 1 1 seriesCompTable x v k a ℓ₀ ℓ₀' hℓ₀ hℓ₀'
    have h01 : (0 : ℝ) ≠ 1 := by norm_num
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · change 0 ≤ binaryLevelProb 1 1 seriesCompTable x v k a
      rw [heval a]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · dsimp [seriesCompTable]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact contestStateProb_nonneg (Nat.cast_nonneg ℓ₀.1) (Nat.cast_nonneg ℓ₀'.1) 0
      · dsimp [seriesCompTable]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact contestStateProb_nonneg (Nat.cast_nonneg ℓ₀.1) (Nat.cast_nonneg ℓ₀'.1) 1
    · rw [Finset.sum_pair h01, heval 0, heval 1]
      have hsum := contestStateProb_sum_eq_one (ℓ₀ : ℝ) (ℓ₀' : ℝ)
      rw [Fin.sum_univ_two] at hsum
      dsimp [seriesCompTable]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact hsum
  convexOn_recourse := by
    refine convexOn_lpRecourse seriesFlowRecourseLP convex_unitSquare ?_ ?_ ?_
    · intro j
      refine ⟨convex_unitSquare, fun ω₁ _ ω₂ _ a b _ _ _ ↦ ?_⟩
      simp only [seriesFlowRecourseLP_rhsUB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · intro ω hω
      refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, by norm_num⟩, ?_, fun j ↦ ?_⟩
      · ext ⟨⟩; simp [Matrix.mulVec, dotProduct]
      · exact mul_nonneg (by norm_num) (hω j).1
    · intro ω _
      refine ⟨-2, ?_⟩
      rintro _ ⟨y, ⟨hy_dom, _, _⟩, rfl⟩
      have hy0 := (hy_dom 0).2
      have hcost : seriesFlowRecourseLP.cost ⬝ᵥ y = -y 0 := by
        rw [dotProduct, Fin.sum_univ_two]
        simp
      change -2 ≤ seriesFlowRecourseLP.cost ⬝ᵥ y
      linarith

@[simp, grind =] lemma seriesNetworkGame_defenderSet :
    seriesNetworkGame.defenderSet = {singleArcLevelSel 0, singleArcLevelSel 1} := rfl

@[simp, grind =] lemma seriesNetworkGame_attackerSet :
    seriesNetworkGame.attackerSet = {singleArcLevelSel 0, singleArcLevelSel 1} := rfl

@[simp, grind =] lemma seriesNetworkGame_support :
    seriesNetworkGame.support = binarySquareSupport := rfl

@[simp, grind =] lemma seriesNetworkGame_prob :
    seriesNetworkGame.prob = seriesProductProb := rfl

@[simp, grind =] lemma seriesNetworkGame_recourse :
    seriesNetworkGame.recourse = lpRecourse seriesFlowRecourseLP := rfl

/-- `lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1)` is a non-affine
`IsConcaveEquivalent` witness for `seriesNetworkGame`. -/
theorem isConcaveEquivalent_seriesNetworkGame :
    IsConcaveEquivalent seriesNetworkGame
      (lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1)) := by
  refine ⟨concaveOn_lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1)
    seriesNetworkGame.convex_domain ?_ ?_, fun ω hω ↦ ?_⟩
  · refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, by norm_num⟩, ?_⟩
    ext ⟨⟩; simp [Matrix.mulVec, dotProduct]
  · intro ω hω
    refine ⟨-4, ?_⟩
    rintro _ ⟨y, ⟨hy_dom, hy_eq⟩, rfl⟩
    have hcons : y 0 - y 1 = 0 := by
      have hc := congrFun hy_eq ()
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
        using hc
    have hy01 : y 1 = y 0 := (sub_eq_zero.mp hcons).symm
    have hdom0 := hy_dom 0
    have hω0 := hω 0; have hω1 := hω 1
    have hval : seriesFlowRecourseLP.cost ⬝ᵥ y + ∑ j : Fin 2, (1 : ℝ) * (1 - ω j) * y j =
        -y 0 + (1 - ω 0) * y 0 + (1 - ω 1) * y 0 := by
      have hc1 : seriesFlowRecourseLP.cost ⬝ᵥ y = -y 0 := by
        rw [dotProduct, Fin.sum_univ_two]; simp
      rw [hc1, Fin.sum_univ_two, hy01]
      ring
    change -4 ≤ seriesFlowRecourseLP.cost ⬝ᵥ y + ∑ j : Fin 2, (1 : ℝ) * (1 - ω j) * y j
    rw [hval]
    nlinarith [hdom0.1, hdom0.2, hω0.1, hω0.2, hω1.1, hω1.2]
  · have hmem : ∀ j, ω j ∈ Set.Icc (0 : ℝ) 1 := seriesNetworkGame.support_subset hω
    change lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1) ω =
      lpRecourse seriesFlowRecourseLP ω
    rw [seriesFlowBinaryPenalty_eq_neg_penalizedMaxFlow,
      seriesFlowRecourseLP_eq_neg_maxFlow (hmem 0) (hmem 1),
      maxFlowRecourse_seriesPath (hmem 0).1 (hmem 1).1]
    have hb0 := Fintype.mem_piFinset.mp hω 0
    have hb1 := Fintype.mem_piFinset.mp hω 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb0 hb1
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rw [h0, h1] <;> norm_num

private lemma binarySquareSupport_eq_four [DecidableEq (Fin 2 → ℝ)] :
    let ω00 : Fin 2 → ℝ := fun _ ↦ 0
    let ω10 : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let ω01 : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
    let ω11 : Fin 2 → ℝ := fun _ ↦ 1
    binarySquareSupport = {ω00, ω10, ω01, ω11} := by
  intro ω00 ω10 ω01 ω11
  ext ω
  simp only [binarySquareSupport, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1
    · left; ext j; fin_cases j <;> assumption
    · right; right; left; ext j; fin_cases j <;> simpa [ω01]
    · right; left; ext j; fin_cases j <;> simpa [ω10]
    · right; right; right; ext j; fin_cases j <;> assumption
  · rintro (rfl | rfl | rfl | rfl) j <;> fin_cases j <;> simp [ω00, ω10, ω01, ω11]

/-- **Strict lower- and upper-bound tightening under partition refinement on `seriesNetworkGame`**:
using the 2-arc uniform product distribution on `seriesNetworkGame.support` (`ξ_k = 1` with
probability `1/2` on each arc), refining the indiscrete root partition to `⊥` strictly raises
`partitionBound` for `seriesNetworkGame.recourse` from `-1` to `-1/2` and strictly lowers
`partitionBound` for `lpBinaryPenaltyRecourse` from `0` to `-1/2`. -/
theorem seriesNetworkGame_strict_tightening [DecidableEq (Fin 2 → ℝ)] :
    ∃ (p : (Fin 2 → ℝ) → ℝ) (hne : seriesNetworkGame.support ≠ ⊥),
      IsFiniteProbDist seriesNetworkGame.support p ∧
      partitionBound p seriesNetworkGame.recourse (Finpartition.indiscrete hne) = -1 ∧
      partitionBound p seriesNetworkGame.recourse
        (⊥ : Finpartition seriesNetworkGame.support) = -1 / 2 ∧
      partitionBound p (lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1))
        (⊥ : Finpartition seriesNetworkGame.support) = -1 / 2 ∧
      partitionBound p (lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1))
        (Finpartition.indiscrete hne) = 0 ∧
      partitionBound p seriesNetworkGame.recourse (Finpartition.indiscrete hne) <
        partitionBound p seriesNetworkGame.recourse
          (⊥ : Finpartition seriesNetworkGame.support) ∧
      partitionBound p (lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1))
          (⊥ : Finpartition seriesNetworkGame.support) <
        partitionBound p (lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1))
          (Finpartition.indiscrete hne) := by
  let g : Fin 2 → ℝ → ℝ := fun _ a ↦ if a = 0 ∨ a = 1 then 1 / 2 else 0
  let p : (Fin 2 → ℝ) → ℝ := fun ω ↦ ∏ k : Fin 2, g k (ω k)
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  have hg_dist : ∀ k : Fin 2, IsFiniteProbDist ({0, 1} : Finset ℝ) (g k) := fun k ↦ by
    refine ⟨fun a _ ↦ by dsimp [g]; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_pair h01]
    norm_num [g]
  have hp : IsFiniteProbDist seriesNetworkGame.support p := by
    refine ⟨fun ω hω ↦ Finset.prod_nonneg fun k _ ↦
      (hg_dist k).nonneg (Fintype.mem_piFinset.mp hω k), ?_⟩
    change ∑ ω ∈ Fintype.piFinset (fun _ : Fin 2 ↦ ({0, 1} : Finset ℝ)),
        (∏ k : Fin 2, g k (ω k)) = 1
    rw [sum_pi_prod_eq_prod_sum]
    exact Finset.prod_eq_one fun k _ ↦ (hg_dist k).sum_eq_one
  have hne : seriesNetworkGame.support ≠ ⊥ :=
    Finset.nonempty_iff_ne_empty.mp hp.nonempty
  let ω00 : Fin 2 → ℝ := fun _ ↦ 0
  let ω10 : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let ω01 : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
  let ω11 : Fin 2 → ℝ := fun _ ↦ 1
  have hsupp_eq : seriesNetworkGame.support = {ω00, ω10, ω01, ω11} :=
    binarySquareSupport_eq_four
  have hne1 : ω00 ∉ ({ω10, ω01, ω11} : Finset (Fin 2 → ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · have := congrFun h 0; norm_num [ω00, ω10] at this
    · have := congrFun h 1; norm_num [ω00, ω01] at this
    · have := congrFun h 0; norm_num [ω00, ω11] at this
  have hne2 : ω10 ∉ ({ω01, ω11} : Finset (Fin 2 → ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · have := congrFun h 0; norm_num [ω10, ω01] at this
    · have := congrFun h 1; norm_num [ω10, ω11] at this
  have hne3 : ω01 ≠ ω11 := by
    intro h; have := congrFun h 0; norm_num [ω01, ω11] at this
  have hp_quarter : ∀ ω ∈ ({ω00, ω10, ω01, ω11} : Finset (Fin 2 → ℝ)), p ω = 1 / 4 := by
    intro ω hω
    simp only [Finset.mem_insert, Finset.mem_singleton] at hω
    rcases hω with rfl | rfl | rfl | rfl <;>
      norm_num [p, g, Fin.prod_univ_two, ω00, ω10, ω01, ω11]
  have hmean : cellMean p seriesNetworkGame.support = fun _ ↦ 1 / 2 := by
    rw [cellMean_apply, cellProb_apply, hp.sum_eq_one, inv_one, one_smul, hsupp_eq,
      Finset.sum_insert hne1, Finset.sum_insert hne2,
      Finset.sum_pair hne3]
    ext j
    have hp00 := hp_quarter ω00 (by simp)
    have hp10 := hp_quarter ω10 (by simp)
    have hp01 := hp_quarter ω01 (by simp)
    have hp11 := hp_quarter ω11 (by simp)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp00, hp10, hp01, hp11]
    fin_cases j <;> norm_num [ω00, ω10, ω01, ω11]
  have hrec_vals :
      seriesNetworkGame.recourse ω00 = 0 ∧
      seriesNetworkGame.recourse ω10 = 0 ∧
      seriesNetworkGame.recourse ω01 = 0 ∧
      seriesNetworkGame.recourse ω11 = -2 := by
    have eval_rec : ∀ ω : Fin 2 → ℝ, (∀ j, ω j ∈ Set.Icc (0 : ℝ) 1) →
        seriesNetworkGame.recourse ω = -2 * min (ω 0) (ω 1) := fun ω hω ↦ by
      change lpRecourse seriesFlowRecourseLP ω = -2 * min (ω 0) (ω 1)
      rw [seriesFlowRecourseLP_eq_neg_maxFlow (hω 0) (hω 1),
        maxFlowRecourse_seriesPath (hω 0).1 (hω 1).1]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eval_rec ω00 (fun j ↦ by fin_cases j <;> exact ⟨by norm_num, by norm_num⟩)]
      norm_num [ω00]
    · rw [eval_rec ω10 (fun j ↦ by fin_cases j <;> simp [ω10])]
      norm_num [ω10]
    · rw [eval_rec ω01 (fun j ↦ by fin_cases j <;> simp [ω01])]
      norm_num [ω01]
    · rw [eval_rec ω11 (fun j ↦ by fin_cases j <;> exact ⟨by norm_num, by norm_num⟩)]
      norm_num [ω11]
  have hexp : finiteExpect seriesNetworkGame.support p seriesNetworkGame.recourse = -1 / 2 := by
    rw [finiteExpect_apply, hsupp_eq, Finset.sum_insert hne1, Finset.sum_insert hne2,
      Finset.sum_pair hne3,
      hp_quarter ω00 (by simp), hp_quarter ω10 (by simp),
      hp_quarter ω01 (by simp), hp_quarter ω11 (by simp),
      hrec_vals.1, hrec_vals.2.1, hrec_vals.2.2.1, hrec_vals.2.2.2]
    norm_num
  have hbot_lb : partitionBound p seriesNetworkGame.recourse
      (⊥ : Finpartition seriesNetworkGame.support) = -1 / 2 := by
    rw [partitionBound_bot_eq_finiteExpect, hexp]
  have hind_lb :
      partitionBound p seriesNetworkGame.recourse (Finpartition.indiscrete hne) = -1 := by
    rw [partitionBound_indiscrete_eq hp hne, hmean]
    change lpRecourse seriesFlowRecourseLP (fun _ ↦ 1 / 2) = -1
    rw [seriesFlowRecourseLP_eq_neg_maxFlow ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
      maxFlowRecourse_seriesPath (by norm_num) (by norm_num)]
    norm_num
  have hbot_ub : partitionBound p (lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1))
      (⊥ : Finpartition seriesNetworkGame.support) = -1 / 2 := by
    rw [partitionBound_bot_eq_finiteExpect,
      finiteExpect_congr isConcaveEquivalent_seriesNetworkGame.2, hexp]
  have hind_ub : partitionBound p (lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1))
      (Finpartition.indiscrete hne) = 0 := by
    rw [partitionBound_indiscrete_eq hp hne, hmean, seriesFlowBinaryPenalty_eq_neg_penalizedMaxFlow]
    norm_num
  exact ⟨p, hne, hp, hind_lb, hbot_lb, hbot_ub, hind_ub, by linarith, by linarith⟩

/-- Concrete 2-leaf `PartTree` on `seriesNetworkGame.support` splitting along the first arc
(`ω 0 = 0` vs. `ω 0 = 1`). -/
@[expose] noncomputable def seriesFirstArcTree : PartTree (Fin 2 → ℝ) :=
  .branch binarySquareSupport
    (.leaf {fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0})
    (.leaf {fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1})

lemma seriesFirstArcTree_def :
    seriesFirstArcTree =
      .branch binarySquareSupport
        (.leaf {fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0})
        (.leaf {fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1}) := rfl

@[simp, grind =] lemma seriesFirstArcTree_rootCell :
    seriesFirstArcTree.rootCell = binarySquareSupport := rfl

/-- `seriesFirstArcTree` is a valid `IsPartitionTree` with root cell `seriesNetworkGame.support`. -/
theorem seriesFirstArcTree_isPartitionTree [DecidableEq (Fin 2 → ℝ)] :
    seriesFirstArcTree.IsPartitionTree ∧
      seriesFirstArcTree.rootCell = seriesNetworkGame.support := by
  refine ⟨?_, rfl⟩
  unfold seriesFirstArcTree
  rw [PartTree.isPartitionTree_branch, PartTree.isPartitionTree_leaf,
    PartTree.isPartitionTree_leaf]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rw [PartTree.rootCell_leaf, PartTree.rootCell_leaf, Finset.disjoint_left]
    intro ω hL hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL hR
    rcases hL with rfl | rfl <;> rcases hR with hR | hR <;>
      (have := congrFun hR 0; norm_num at this)
  · rw [PartTree.rootCell_leaf, PartTree.rootCell_leaf, binarySquareSupport_eq_four]
    ext ω
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- Recursive `treeEpiEval` on `seriesFirstArcTree` equals the leaf-partition sum for every feasible
`(x, v)` of `seriesNetworkGame`. -/
theorem seriesFirstArcTree_eval_eq [DecidableEq (Fin 2 → ℝ)]
    {x v : Fin 2 → Fin 2 → ℝ} (hx : x ∈ seriesNetworkGame.defenderSet)
    (hv : v ∈ seriesNetworkGame.attackerSet) (val : Finset (Fin 2 → ℝ) → ℝ) :
    PartTree.treeEpiEval (seriesNetworkGame.prob x v) val seriesFirstArcTree =
      ∑ Δ ∈ (seriesFirstArcTree.toPartition seriesFirstArcTree_isPartitionTree.1).parts,
        cellProb (seriesNetworkGame.prob x v) Δ * val Δ :=
  PartTree.treeEpiEval_eq_sum_leaves (seriesNetworkGame.isFiniteProbDist x hx v hv) val
    seriesFirstArcTree seriesFirstArcTree_isPartitionTree.1 seriesFirstArcTree_isPartitionTree.2

/-- Depth-2 binary `PartTree` on `seriesNetworkGame.support` splitting the root along arc `0` and
subdividing the `ω 0 = 0` child along arc `1` into two singleton leaves (realizing the 3-leaf
depth-2 binary refinement tree topology of `img/tree-defender-6-2.tex`). -/
@[expose] noncomputable def seriesDepthTwoTree : PartTree (Fin 2 → ℝ) :=
  .branch binarySquareSupport
    (.branch {fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0}
      (.leaf {fun _ ↦ 0})
      (.leaf {fun j ↦ if j = 1 then 1 else 0}))
    (.leaf {fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1})

lemma seriesDepthTwoTree_def :
    seriesDepthTwoTree =
      .branch binarySquareSupport
        (.branch {fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0}
          (.leaf {fun _ ↦ 0})
          (.leaf {fun j ↦ if j = 1 then 1 else 0}))
        (.leaf {fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1}) := rfl

@[simp, grind =] lemma seriesDepthTwoTree_rootCell :
    seriesDepthTwoTree.rootCell = binarySquareSupport := rfl

/-- `seriesDepthTwoTree` is a valid 3-leaf `IsPartitionTree` with root cell
`seriesNetworkGame.support` whose induced `Finpartition` strictly refines that of
`seriesFirstArcTree`. -/
theorem seriesDepthTwoTree_isPartitionTree_and_refines [DecidableEq (Fin 2 → ℝ)] :
    ∃ (hT₂ : seriesDepthTwoTree.IsPartitionTree)
      (hRoot₂ : seriesDepthTwoTree.rootCell = seriesNetworkGame.support),
      IsStrictRefinement
        ((seriesDepthTwoTree.toPartition hT₂).copy hRoot₂)
        ((seriesFirstArcTree.toPartition seriesFirstArcTree_isPartitionTree.1).copy
          seriesFirstArcTree_isPartitionTree.2) := by
  let ω00 : Fin 2 → ℝ := fun _ ↦ 0
  let ω01 : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
  let ω10 : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let ω11 : Fin 2 → ℝ := fun _ ↦ 1
  have h00_01 : ω00 ≠ ω01 := fun h ↦ by have := congrFun h 1; norm_num [ω00, ω01] at this
  have hT₂ : seriesDepthTwoTree.IsPartitionTree := by
    rw [seriesDepthTwoTree_def, PartTree.isPartitionTree_branch, PartTree.isPartitionTree_branch,
      PartTree.isPartitionTree_leaf, PartTree.isPartitionTree_leaf, PartTree.isPartitionTree_leaf]
    refine ⟨⟨by simp, by simp, ?_, ?_⟩, by simp, ?_, ?_⟩
    · rw [PartTree.rootCell_leaf, PartTree.rootCell_leaf, Finset.disjoint_singleton]
      exact h00_01
    · rw [PartTree.rootCell_leaf, PartTree.rootCell_leaf]
      ext ω; simp
    · rw [PartTree.rootCell_branch, PartTree.rootCell_leaf, Finset.disjoint_left]
      intro ω hL hR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL hR
      rcases hL with rfl | rfl <;> rcases hR with hR | hR <;>
        (have := congrFun hR 0; norm_num at this)
    · rw [PartTree.rootCell_branch, PartTree.rootCell_leaf, binarySquareSupport_eq_four]
      ext ω; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hmem_first_0 : {ω00, ω01} ∈
      ((seriesFirstArcTree.toPartition seriesFirstArcTree_isPartitionTree.1).copy
        seriesFirstArcTree_isPartitionTree.2).parts := by
    rw [Finpartition.copy_parts, PartTree.toPartition_parts, seriesFirstArcTree_def,
      PartTree.leavesList_branch, PartTree.leavesList_leaf, PartTree.leavesList_leaf,
      List.mem_toFinset]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    exact .inl (by ext; simp [ω00, ω01])
  have hmem_first_1 : {ω10, ω11} ∈
      ((seriesFirstArcTree.toPartition seriesFirstArcTree_isPartitionTree.1).copy
        seriesFirstArcTree_isPartitionTree.2).parts := by
    rw [Finpartition.copy_parts, PartTree.toPartition_parts, seriesFirstArcTree_def,
      PartTree.leavesList_branch, PartTree.leavesList_leaf, PartTree.leavesList_leaf,
      List.mem_toFinset]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    exact .inr (by ext; simp [ω10, ω11])
  have hRoot₂ : seriesDepthTwoTree.rootCell = seriesNetworkGame.support := rfl
  refine ⟨hT₂, hRoot₂, ?_, {ω00}, ?_, {ω00, ω01}, hmem_first_0, ?_⟩
  · intro Δ hΔ
    rw [Finpartition.copy_parts, PartTree.toPartition_parts, seriesDepthTwoTree_def,
      PartTree.leavesList_branch, PartTree.leavesList_branch, PartTree.leavesList_leaf,
      PartTree.leavesList_leaf, PartTree.leavesList_leaf, List.mem_toFinset] at hΔ
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hΔ
    rcases hΔ with rfl | rfl | rfl
    · exact ⟨{ω00, ω01}, hmem_first_0, by simp [ω00]⟩
    · exact ⟨{ω00, ω01}, hmem_first_0, by simp [ω01]⟩
    · exact ⟨{ω10, ω11}, hmem_first_1, fun _ hx ↦ by simpa [ω10, ω11] using hx⟩
  · rw [Finpartition.copy_parts, PartTree.toPartition_parts, seriesDepthTwoTree_def,
      PartTree.leavesList_branch, PartTree.leavesList_branch, PartTree.leavesList_leaf,
      PartTree.leavesList_leaf, PartTree.leavesList_leaf, List.mem_toFinset]
    simp [ω00]
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨by simp, fun heq ↦ ?_⟩
    have hmem : ω01 ∈ ({ω00} : Finset (Fin 2 → ℝ)) := heq ▸ by simp
    exact h00_01 (Finset.mem_singleton.mp hmem).symm

/-- Concrete intended-domain inhabitation of `treeAttackerDualFeasible` on
`seriesFlowRecourseLP`, `seriesNetworkGame`, and `seriesFirstArcTree` at
`(singleArcLevelSel 0, singleArcLevelSel 0)`: on the 2-leaf tree (`ω 0 = 0` vs. `ω 0 = 1`),
taking `α _ = 0` and `β Δ = (if leaf0, (0, 0) else (1, 0))` satisfies
`attackerPenaltyDualFeasible` with `θ₀ = -1` matching the exact tree upper bound `-1` (while
`le_partitionUpperBound` gives `-1 ≤ partitionUpperBound`). -/
theorem seriesFirstArcTree_attackerDualFeasible [DecidableEq (Fin 2 → ℝ)] :
    let cap : Fin 2 → ℝ := fun _ ↦ 2
    let M : Fin 2 → ℝ := fun _ ↦ 1
    let leaf0 : Finset (Fin 2 → ℝ) := {fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0}
    let leafVal : Finset (Fin 2 → ℝ) → ℝ := fun Δ ↦ if Δ = leaf0 then 0 else -2
    let α : Finset (Fin 2 → ℝ) → Unit → ℝ := fun _ _ ↦ 0
    let β : Finset (Fin 2 → ℝ) → Fin 2 → ℝ := fun Δ j ↦ if Δ ≠ leaf0 ∧ j = 0 then 1 else 0
    ∃ θ₀ : ℝ,
      treeAttackerDualFeasible seriesFlowRecourseLP cap M seriesNetworkGame seriesFirstArcTree
        (singleArcLevelSel 0) (singleArcLevelSel 0) θ₀ leafVal α β ∧
      θ₀ ≤ partitionUpperBound seriesNetworkGame (lpBinaryPenaltyRecourse seriesFlowRecourseLP M)
        ((seriesFirstArcTree.toPartition seriesFirstArcTree_isPartitionTree.1).copy
          seriesFirstArcTree_isPartitionTree.2)
        (singleArcLevelSel 0) (singleArcLevelSel 0) := by
  let cap : Fin 2 → ℝ := fun _ ↦ 2
  let M : Fin 2 → ℝ := fun _ ↦ 1
  let x0 : Fin 2 → Fin 2 → ℝ := singleArcLevelSel 0
  let leaf0 : Finset (Fin 2 → ℝ) := {fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0}
  let leaf1 : Finset (Fin 2 → ℝ) := {fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1}
  let leafVal : Finset (Fin 2 → ℝ) → ℝ := fun Δ ↦ if Δ = leaf0 then 0 else -2
  let α : Finset (Fin 2 → ℝ) → Unit → ℝ := fun _ _ ↦ 0
  let β : Finset (Fin 2 → ℝ) → Fin 2 → ℝ := fun Δ j ↦ if Δ ≠ leaf0 ∧ j = 0 then 1 else 0
  have hleaves : seriesFirstArcTree.leavesList = [leaf0, leaf1] := by
    rw [seriesFirstArcTree_def, PartTree.leavesList_branch, PartTree.leavesList_leaf,
      PartTree.leavesList_leaf]
    simp only [List.singleton_append, List.cons.injEq, and_true]
    exact ⟨by ext; simp [leaf0], by ext; simp [leaf1]⟩
  have hne_leaves : leaf1 ≠ leaf0 := by
    intro heq
    have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ leaf0 := heq ▸ by simp [leaf1]
    simp only [leaf0, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hmem | hmem <;> (have := congrFun hmem 0; norm_num at this)
  let ω00 : Fin 2 → ℝ := fun _ ↦ 0
  let ω01 : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
  let ω10 : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let ω11 : Fin 2 → ℝ := fun _ ↦ 1
  have h00_01 : ω00 ≠ ω01 := fun h ↦ by have := congrFun h 1; norm_num [ω00, ω01] at this
  have h10_11 : ω10 ≠ ω11 := fun h ↦ by have := congrFun h 1; norm_num [ω10, ω11] at this
  have hx0_0 : ∀ m : Fin 2, x0 0 m = if m = 1 then 1 else 0 := fun m ↦ by fin_cases m <;> rfl
  have hx0_1 : ∀ m : Fin 2, x0 1 m = if m = 0 then 1 else 0 := fun m ↦ by fin_cases m <;> rfl
  have harc0 : ∀ a : ℝ, binaryLevelProb 1 1 seriesCompTable x0 x0 0 a =
      if a = 1 then 1 / 2 else if a = 0 then 1 / 2 else 0 := fun a ↦ by
    rw [binaryLevelProb_single 1 1 seriesCompTable x0 x0 0 a 1 1 hx0_0 hx0_0]
    simp only [seriesCompTable_def]
    split_ifs <;> norm_num [contestStateProb_apply, contestSuccessProb_apply]
  have harc1 : ∀ a : ℝ, binaryLevelProb 1 1 seriesCompTable x0 x0 1 a =
      if a = 1 then 1 else 0 := fun a ↦ by
    rw [binaryLevelProb_single 1 1 seriesCompTable x0 x0 1 a 0 0 hx0_1 hx0_1]
    simp only [seriesCompTable_def]
    split_ifs <;> norm_num [contestStateProb_apply, contestSuccessProb_apply]
  have hp00 : seriesProductProb x0 x0 ω00 = 0 := by
    rw [seriesProductProb_apply, Fin.prod_univ_two, harc0, harc1]
    norm_num [ω00]
  have hp01 : seriesProductProb x0 x0 ω01 = 1 / 2 := by
    rw [seriesProductProb_apply, Fin.prod_univ_two, harc0, harc1]
    simp [ω01]
  have hp10 : seriesProductProb x0 x0 ω10 = 0 := by
    rw [seriesProductProb_apply, Fin.prod_univ_two, harc0, harc1]
    simp [ω10]
  have hp11 : seriesProductProb x0 x0 ω11 = 1 / 2 := by
    rw [seriesProductProb_apply, Fin.prod_univ_two, harc0, harc1]
    norm_num [ω11]
  have hcp0 : cellProb (seriesNetworkGame.prob x0 x0) leaf0 = 1 / 2 := by
    rw [seriesNetworkGame_prob, cellProb_apply]
    change ∑ ξ ∈ {ω00, ω01}, seriesProductProb x0 x0 ξ = 1 / 2
    rw [Finset.sum_pair h00_01, hp00, hp01]
    norm_num
  have hcp1 : cellProb (seriesNetworkGame.prob x0 x0) leaf1 = 1 / 2 := by
    rw [seriesNetworkGame_prob, cellProb_apply]
    change ∑ ξ ∈ {ω10, ω11}, seriesProductProb x0 x0 ξ = 1 / 2
    rw [Finset.sum_pair h10_11, hp10, hp11]
    norm_num
  have hmean0 :
      ∀ j : Fin 2, cellMean (seriesNetworkGame.prob x0 x0) leaf0 j = if j = 1 then 1 else 0 :=
    fun j ↦ by
      rw [cellMean_apply, hcp0, seriesNetworkGame_prob]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      change (1 / 2 : ℝ)⁻¹ * ∑ ξ ∈ {ω00, ω01}, seriesProductProb x0 x0 ξ * ξ j = _
      rw [Finset.sum_pair h00_01, hp00, hp01]
      fin_cases j <;> norm_num [ω00, ω01]
  have hmean1 : ∀ j : Fin 2, cellMean (seriesNetworkGame.prob x0 x0) leaf1 j = 1 := fun j ↦ by
    rw [cellMean_apply, hcp1, seriesNetworkGame_prob]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    change (1 / 2 : ℝ)⁻¹ * ∑ ξ ∈ {ω10, ω11}, seriesProductProb x0 x0 ξ * ξ j = 1
    rw [Finset.sum_pair h10_11, hp10, hp11]
    fin_cases j <;> norm_num [ω10, ω11]
  have hp := seriesNetworkGame.isFiniteProbDist x0 (by simp [x0]) x0 (by simp [x0])
  have hroot : cellProb (seriesNetworkGame.prob x0 x0) binarySquareSupport = 1 := by
    rw [← seriesNetworkGame_support, cellProb_apply, hp.sum_eq_one]
  have hcond0 : PartTree.condEdgeProb (seriesNetworkGame.prob x0 x0)
      binarySquareSupport leaf0 = 1 / 2 := by
    rw [PartTree.condEdgeProb_apply, hcp0, hroot, div_one]
  have hcond1 : PartTree.condEdgeProb (seriesNetworkGame.prob x0 x0)
      binarySquareSupport leaf1 = 1 / 2 := by
    rw [PartTree.condEdgeProb_apply, hcp1, hroot, div_one]
  have hθ :
      -1 ≤ PartTree.treeEpiEval (seriesNetworkGame.prob x0 x0) leafVal seriesFirstArcTree := by
    rw [seriesFirstArcTree_def, PartTree.treeEpiEval_branch, PartTree.treeEpiEval_leaf,
      PartTree.treeEpiEval_leaf, PartTree.rootCell_leaf, PartTree.rootCell_leaf]
    have hsum :
        PartTree.condEdgeProb (seriesNetworkGame.prob x0 x0) binarySquareSupport leaf0 *
            leafVal leaf0 +
          PartTree.condEdgeProb (seriesNetworkGame.prob x0 x0) binarySquareSupport leaf1 *
            leafVal leaf1 = -1 := by
      rw [hcond0, hcond1]
      dsimp [leafVal]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne_leaves]
      norm_num
    convert hsum.symm.le using 2
    · congr 1 <;> congr 1 <;> ext <;> simp [leaf0]
    · congr 1 <;> congr 1 <;> ext <;> simp [leaf1]
  have hFeas : treeAttackerDualFeasible seriesFlowRecourseLP cap M seriesNetworkGame
      seriesFirstArcTree x0 x0 (-1) leafVal α β := by
    refine ⟨by simp [x0], fun Δ hΔ ↦ ?_, hθ⟩
    rw [hleaves] at hΔ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
    rcases hΔ with rfl | rfl
    · refine ⟨⟨fun j ↦ by dsimp [β]; split_ifs <;> norm_num, fun j ↦ ?_⟩, ?_⟩
      · rw [Pi.sub_apply, hmean0 j]
        fin_cases j <;> simp [α, β, M, Matrix.mulVec, dotProduct]
      · simp [leafVal, α, β, dotProduct]
    · refine ⟨⟨fun j ↦ by dsimp [β]; split_ifs <;> norm_num, fun j ↦ ?_⟩, ?_⟩
      · rw [Pi.sub_apply, hmean1 j]
        fin_cases j
        · simp [α, β, M, Matrix.mulVec, dotProduct, hne_leaves]
        · simp [α, β, M, Matrix.mulVec, dotProduct]
      · dsimp [leafVal, α, β, cap, dotProduct]
        rw [Fin.sum_univ_two, ite_eq_right_iff.mpr fun h ↦ absurd h hne_leaves,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne_leaves, rfl⟩ h,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by decide)]
        norm_num
  have hFixNe : {y : Fin 2 → ℝ | y ∈ seriesFlowRecourseLP.domain ∧
      seriesFlowRecourseLP.mat *ᵥ y = seriesFlowRecourseLP.rhs}.Nonempty :=
    ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, by norm_num⟩,
      by ext i; cases i; simp [Matrix.mulVec, dotProduct]⟩
  exact ⟨-1, hFeas, hFeas.le_partitionUpperBound seriesFlowRecourseLP cap M seriesNetworkGame
    (fun _ hy ↦ hy) hFixNe seriesFirstArcTree_isPartitionTree.1
    seriesFirstArcTree_isPartitionTree.2 (by simp [x0])⟩

/-- Counterexample showing that at depth 2, multiplying marginal probabilities across all fixed arcs
of a child cell need not equal its conditional transition probability given its parent cell: under
uniform `1/4` weights on `{0, 1}^2` with `Δ₁ = {ω | ω 0 = 1}` and `Δ₂ = {(1, 1)}`,
`condEdgeProb p Δ₁ Δ₂ = 1/2 ≠ (1/2) * (1/2)`. -/
theorem exists_unconditional_tree_prob_depth2_counterexample [DecidableEq (Fin 2 → ℝ)] :
    let p : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1 / 4
    let Δ₁ : Finset (Fin 2 → ℝ) := {fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1}
    let Δ₂ : Finset (Fin 2 → ℝ) := {fun _ ↦ 1}
    IsFiniteProbDist binarySquareSupport p ∧
    Δ₂ ⊆ Δ₁ ∧ Δ₁ ⊆ binarySquareSupport ∧
    PartTree.condEdgeProb p Δ₁ Δ₂ = 1 / 2 ∧
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ≠ PartTree.condEdgeProb p Δ₁ Δ₂ := by
  let p : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1 / 4
  let ω10 : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let ω11 : Fin 2 → ℝ := fun _ ↦ 1
  let ω00 : Fin 2 → ℝ := fun _ ↦ 0
  let ω01 : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
  let Δ₁ : Finset (Fin 2 → ℝ) := {ω10, ω11}
  let Δ₂ : Finset (Fin 2 → ℝ) := {ω11}
  have h10_11 : ω10 ≠ ω11 := fun h ↦ by have := congrFun h 1; norm_num [ω10, ω11] at this
  have h00_mem : ω00 ∉ ({ω10, ω01, ω11} : Finset (Fin 2 → ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · have := congrFun h 0; norm_num [ω00, ω10] at this
    · have := congrFun h 1; norm_num [ω00, ω01] at this
    · have := congrFun h 0; norm_num [ω00, ω11] at this
  have h10_01 : ω10 ∉ ({ω01, ω11} : Finset (Fin 2 → ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · have := congrFun h 0; norm_num [ω10, ω01] at this
    · exact h10_11 h
  have h01_11 : ω01 ≠ ω11 := fun h ↦ by have := congrFun h 0; norm_num [ω01, ω11] at this
  have hsupp : binarySquareSupport = {ω00, ω10, ω01, ω11} := binarySquareSupport_eq_four
  have hp : IsFiniteProbDist binarySquareSupport p := by
    refine ⟨fun _ _ ↦ by norm_num [p], ?_⟩
    rw [hsupp, Finset.sum_insert h00_mem, Finset.sum_insert h10_01, Finset.sum_pair h01_11]
    norm_num [p]
  have hcond : PartTree.condEdgeProb p Δ₁ Δ₂ = 1 / 2 := by
    rw [PartTree.condEdgeProb_apply, cellProb_apply, cellProb_apply,
      Finset.sum_pair h10_11, Finset.sum_singleton]
    norm_num [p]
  refine ⟨hp, ?_, ?_, hcond, ?_⟩
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rw [hsupp]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rw [hcond]; norm_num

/-- Counterexample showing that relaxing `∑ ℓ, x k ℓ = 1` to `∑ ℓ, x k ℓ ≤ 1` admits `x = 0`
(satisfying binary indicators and the budget inequality), for which
`seriesProductProb x (singleArcLevelSel 0)` is identically `0` on `binarySquareSupport` and thus
violates `IsFiniteProbDist binarySquareSupport`. -/
theorem exists_binary_selection_le_one_not_prob_counterexample :
    let x0 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    (∀ k ℓ, x0 k ℓ = 0 ∨ x0 k ℓ = 1) ∧
    (∀ k, ∑ ℓ : Fin 2, x0 k ℓ ≤ 1) ∧
    ∑ k : Fin 2, binaryLevelAllocation 1 x0 k ≤ 1 ∧
    ¬ IsFiniteProbDist binarySquareSupport (seriesProductProb x0 (singleArcLevelSel 0)) := by
  let x0 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  refine ⟨fun _ _ ↦ .inl rfl, fun _ ↦ by simp, by simp [binaryLevelAllocation_apply], ?_⟩
  intro hDist
  have hzero : ∀ ω, seriesProductProb x0 (singleArcLevelSel 0) ω = 0 := fun ω ↦ by
    simp [seriesProductProb, binaryLevelProb_apply, x0]
  have hsum : ∑ ω ∈ binarySquareSupport, seriesProductProb x0 (singleArcLevelSel 0) ω = 0 :=
    Finset.sum_eq_zero fun ω _ ↦ hzero ω
  linarith [hDist.sum_eq_one]

/-- Concrete intended-domain inhabitation of `treeMaxFlowDefenderFeasible` on `SeriesPathHom`:
with `x = singleArcLevelSel 0`, `Vfin = {singleArcLevelSel 0}`, constant cut duals
`αhat = (0, 0, 1)`, `βhat = (0, 1)`, and `θ₀ = 0`, `treeMaxFlowDefenderFeasible` holds on the
lifted 2-leaf partition tree over `SeriesPathHom`. -/
theorem seriesFirstArcTree_defenderFeasible :
    let leaf0Set : Finset (Fin 2 → ℝ) := {fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0}
    let leaf1Set : Finset (Fin 2 → ℝ) := {fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1}
    let liftTree : PartTree ((Σ v w, SeriesPathHom v w) → ℝ) :=
      .branch (binarySquareSupport.image liftSeriesXi)
        (.leaf (leaf0Set.image liftSeriesXi))
        (.leaf (leaf1Set.image liftSeriesXi))
    let αhat : Finset ((Σ v w, SeriesPathHom v w) → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 3 → ℝ :=
      fun _ _ v ↦ if v = 2 then 1 else 0
    let βhat : Finset ((Σ v w, SeriesPathHom v w) → ℝ) → (Fin 2 → Fin 2 → ℝ) →
        Assignment SeriesPathHom ℝ :=
      fun _ _ v w _ ↦ if v = 1 ∧ w = 2 then 1 else 0
    treeMaxFlowDefenderFeasible seriesCap 0 2 seriesNetworkGame.defenderSet
      (fun x v ξ ↦ seriesProductProb x v (fun i ↦ ξ (seriesArcEquiv.symm i)))
      liftTree {singleArcLevelSel 0} αhat βhat (singleArcLevelSel 0) 0 := by
  let pFun : (Fin 2 → Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) →
      ((Σ v w, SeriesPathHom v w) → ℝ) → ℝ :=
    fun x v ξ ↦ seriesProductProb x v (fun i ↦ ξ (seriesArcEquiv.symm i))
  let αhat : Finset ((Σ v w, SeriesPathHom v w) → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 3 → ℝ :=
    fun _ _ v ↦ if v = 2 then 1 else 0
  let βhat : Finset ((Σ v w, SeriesPathHom v w) → ℝ) → (Fin 2 → Fin 2 → ℝ) →
      Assignment SeriesPathHom ℝ :=
    fun _ _ v w _ ↦ if v = 1 ∧ w = 2 then 1 else 0
  have hp_nonneg : ∀ ξ, 0 ≤ pFun (singleArcLevelSel 0) (singleArcLevelSel 0) ξ := fun ξ ↦ by
    refine Finset.prod_nonneg fun k _ ↦ ?_
    change 0 ≤ binaryLevelProb 1 1 seriesCompTable (singleArcLevelSel 0) (singleArcLevelSel 0) k _
    let ℓ : Fin 2 := if k = 0 then 1 else 0
    rw [binaryLevelProb_single 1 1 seriesCompTable (singleArcLevelSel 0) (singleArcLevelSel 0) k _
      ℓ ℓ
      (fun m ↦ by fin_cases k <;> fin_cases m <;> simp [ℓ, singleArcLevelSel])
      (fun m ↦ by fin_cases k <;> fin_cases m <;> simp [ℓ, singleArcLevelSel])]
    dsimp [seriesCompTable]
    by_cases hξ1 : ξ (seriesArcEquiv.symm k) = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hξ1 h]
      exact contestStateProb_nonneg (Nat.cast_nonneg ℓ.1) (Nat.cast_nonneg ℓ.1) 1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ1]
      by_cases hξ0 : ξ (seriesArcEquiv.symm k) = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hξ0 h]
        exact contestStateProb_nonneg (Nat.cast_nonneg ℓ.1) (Nat.cast_nonneg ℓ.1) 0
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ0]
  let leaf0 : Finset ((Σ v w, SeriesPathHom v w) → ℝ) :=
    ({fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0} : Finset (Fin 2 → ℝ)).image liftSeriesXi
  let leaf1 : Finset ((Σ v w, SeriesPathHom v w) → ℝ) :=
    ({fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1} : Finset (Fin 2 → ℝ)).image liftSeriesXi
  have hleaf_nn : ∀ Δ : Finset ((Σ v w, SeriesPathHom v w) → ℝ),
      (∀ ξ ∈ Δ, 0 ≤ ξ ⟨1, 2, seriesEdge12⟩) →
      0 ≤ ∑ u : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom u w,
        scaledCap seriesCap (cellMean (pFun (singleArcLevelSel 0) (singleArcLevelSel 0)) Δ) e *
          βhat Δ (singleArcLevelSel 0) e := by
    intro Δ hΔ
    rw [sum_seriesPathHom]
    have hβ01 : βhat Δ (singleArcLevelSel 0) seriesEdge01 = 0 := by simp [βhat]
    have hβ12 : βhat Δ (singleArcLevelSel 0) seriesEdge12 = 1 := by simp [βhat]
    rw [hβ01, hβ12, mul_zero, zero_add, mul_one, scaledCap_apply]
    have hcap12 : seriesCap seriesEdge12 = 2 := seriesCap_apply seriesEdge12
    rw [hcap12]
    refine mul_nonneg (by norm_num) ?_
    rcases eq_or_ne (cellProb (pFun (singleArcLevelSel 0) (singleArcLevelSel 0)) Δ) 0 with
        h0 | hne
    · rw [cellMean_apply, h0, inv_zero, zero_smul, Pi.zero_apply]
    · have hcp_pos : 0 < cellProb (pFun (singleArcLevelSel 0) (singleArcLevelSel 0)) Δ :=
        lt_of_le_of_ne (Finset.sum_nonneg fun ξ _ ↦ hp_nonneg ξ) (Ne.symm hne)
      rw [cellMean_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      refine mul_nonneg (inv_nonneg.mpr hcp_pos.le) ?_
      exact Finset.sum_nonneg fun ξ hξ ↦ mul_nonneg (hp_nonneg ξ) (hΔ ξ hξ)
  have hL0 : 0 ≤ ∑ u : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom u w,
      scaledCap seriesCap (cellMean (pFun (singleArcLevelSel 0) (singleArcLevelSel 0)) leaf0) e *
        βhat leaf0 (singleArcLevelSel 0) e := by
    refine hleaf_nn leaf0 fun ξ hξ ↦ ?_
    simp only [leaf0, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hξ
    rcases hξ with ⟨ω, rfl | rfl, rfl⟩ <;> simp
  have hL1 : 0 ≤ ∑ u : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom u w,
      scaledCap seriesCap (cellMean (pFun (singleArcLevelSel 0) (singleArcLevelSel 0)) leaf1) e *
        βhat leaf1 (singleArcLevelSel 0) e := by
    refine hleaf_nn leaf1 fun ξ hξ ↦ ?_
    simp only [leaf1, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hξ
    rcases hξ with ⟨ω, rfl | rfl, rfl⟩ <;> simp
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro att hatt Δ hΔ
    refine ⟨by simp, by simp, fun v w e ↦ ?_, fun v w e ↦ ?_⟩
    · dsimp [βhat]; split_ifs <;> norm_num
    · fin_cases v <;> fin_cases w <;> first | exact Empty.elim e | simp
  · intro att hatt
    simp only [Finset.mem_singleton] at hatt
    subst hatt
    rw [PartTree.treeEpiEval_branch, PartTree.treeEpiEval_leaf, PartTree.treeEpiEval_leaf,
      PartTree.rootCell_leaf, PartTree.rootCell_leaf]
    have hcond0 : 0 ≤ PartTree.condEdgeProb (pFun (singleArcLevelSel 0) (singleArcLevelSel 0))
        (binarySquareSupport.image liftSeriesXi) leaf0 := by
      rw [PartTree.condEdgeProb_apply]
      exact div_nonneg (Finset.sum_nonneg fun ξ _ ↦ hp_nonneg ξ)
        (Finset.sum_nonneg fun ξ _ ↦ hp_nonneg ξ)
    have hcond1 : 0 ≤ PartTree.condEdgeProb (pFun (singleArcLevelSel 0) (singleArcLevelSel 0))
        (binarySquareSupport.image liftSeriesXi) leaf1 := by
      rw [PartTree.condEdgeProb_apply]
      exact div_nonneg (Finset.sum_nonneg fun ξ _ ↦ hp_nonneg ξ)
        (Finset.sum_nonneg fun ξ _ ↦ hp_nonneg ξ)
    exact add_nonneg (mul_nonneg hcond0 hL0) (mul_nonneg hcond1 hL1)

/-- Concrete intended-domain inhabitation of `treeMaxFlowAttackerFeasible` on `SeriesPathHom`:
with `att = singleArcLevelSel 0`, constant potential/cut duals `α = (0, 0, 1)`, `β = (0, 1)`,
leaf bounds `leafVal ≡ 2`, and root epigraph bound `θ₀ = 2`, `treeMaxFlowAttackerFeasible` holds
on the lifted 2-leaf partition tree over `SeriesPathHom`. -/
theorem seriesFirstArcTree_maxFlowAttackerFeasible :
    let leaf0Set : Finset (Fin 2 → ℝ) := {fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0}
    let leaf1Set : Finset (Fin 2 → ℝ) := {fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1}
    let liftTree : PartTree ((Σ v w, SeriesPathHom v w) → ℝ) :=
      .branch (binarySquareSupport.image liftSeriesXi)
        (.leaf (leaf0Set.image liftSeriesXi))
        (.leaf (leaf1Set.image liftSeriesXi))
    let α : Finset ((Σ v w, SeriesPathHom v w) → ℝ) → Fin 3 → ℝ :=
      fun _ v ↦ if v = 2 then 1 else 0
    let β : Finset ((Σ v w, SeriesPathHom v w) → ℝ) → Assignment SeriesPathHom ℝ :=
      fun _ v w _ ↦ if v = 1 ∧ w = 2 then 1 else 0
    let leafVal : Finset ((Σ v w, SeriesPathHom v w) → ℝ) → ℝ := fun _ ↦ 2
    treeMaxFlowAttackerFeasible seriesCap 0 2 seriesNetworkGame.attackerSet
      (fun att ξ ↦ seriesProductProb (singleArcLevelSel 0) att (fun i ↦ ξ (seriesArcEquiv.symm i)))
      liftTree (singleArcLevelSel 0) 2 leafVal α β := by
  let pAtt : ((Σ v w, SeriesPathHom v w) → ℝ) → ℝ :=
    fun ξ ↦ seriesProductProb (singleArcLevelSel 0) (singleArcLevelSel 0)
      (fun i ↦ ξ (seriesArcEquiv.symm i))
  let α : Finset ((Σ v w, SeriesPathHom v w) → ℝ) → Fin 3 → ℝ :=
    fun _ v ↦ if v = 2 then 1 else 0
  let β : Finset ((Σ v w, SeriesPathHom v w) → ℝ) → Assignment SeriesPathHom ℝ :=
    fun _ v w _ ↦ if v = 1 ∧ w = 2 then 1 else 0
  let leaf0 : Finset ((Σ v w, SeriesPathHom v w) → ℝ) :=
    ({fun _ ↦ 0, fun j ↦ if j = 1 then 1 else 0} : Finset (Fin 2 → ℝ)).image liftSeriesXi
  let leaf1 : Finset ((Σ v w, SeriesPathHom v w) → ℝ) :=
    ({fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 1} : Finset (Fin 2 → ℝ)).image liftSeriesXi
  have hp_nonneg : ∀ ξ, 0 ≤ pAtt ξ := fun ξ ↦ by
    refine Finset.prod_nonneg fun k _ ↦ ?_
    change 0 ≤ binaryLevelProb 1 1 seriesCompTable (singleArcLevelSel 0) (singleArcLevelSel 0) k _
    let ℓ : Fin 2 := if k = 0 then 1 else 0
    rw [binaryLevelProb_single 1 1 seriesCompTable (singleArcLevelSel 0) (singleArcLevelSel 0) k _
      ℓ ℓ
      (fun m ↦ by fin_cases k <;> fin_cases m <;> simp [ℓ, singleArcLevelSel])
      (fun m ↦ by fin_cases k <;> fin_cases m <;> simp [ℓ, singleArcLevelSel])]
    dsimp [seriesCompTable]
    by_cases hξ1 : ξ (seriesArcEquiv.symm k) = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hξ1 h]
      exact contestStateProb_nonneg (Nat.cast_nonneg ℓ.1) (Nat.cast_nonneg ℓ.1) 1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ1]
      by_cases hξ0 : ξ (seriesArcEquiv.symm k) = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hξ0 h]
        exact contestStateProb_nonneg (Nat.cast_nonneg ℓ.1) (Nat.cast_nonneg ℓ.1) 0
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ0]
  have hcell_le_one : ∀ Δ : Finset ((Σ v w, SeriesPathHom v w) → ℝ),
      (∀ ξ ∈ Δ, ∀ a, ξ a ≤ 1) → ∀ a, cellMean pAtt Δ a ≤ 1 := by
    intro Δ hΔ a
    rcases eq_or_ne (cellProb pAtt Δ) 0 with h0 | hne
    · rw [cellMean_apply, h0, inv_zero, zero_smul, Pi.zero_apply]
      norm_num
    · have hcp_pos : 0 < cellProb pAtt Δ :=
        lt_of_le_of_ne (Finset.sum_nonneg fun ξ _ ↦ hp_nonneg ξ) (Ne.symm hne)
      rw [cellMean_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        inv_mul_le_iff₀ hcp_pos, mul_one, cellProb_apply]
      exact Finset.sum_le_sum fun ξ hξ ↦ mul_le_of_le_one_right (hp_nonneg ξ) (hΔ ξ hξ a)
  have hL0_le : ∀ ξ ∈ leaf0, ∀ a, ξ a ≤ 1 := by
    intro ξ hξ a
    simp only [leaf0, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hξ
    rcases hξ with ⟨ω, rfl | rfl, rfl⟩
    · simp [liftSeriesXi_apply]
    · rcases a with ⟨v, w, e⟩
      fin_cases v <;> fin_cases w <;> first | exact Empty.elim e | simp [liftSeriesXi_apply]
  have hL1_le : ∀ ξ ∈ leaf1, ∀ a, ξ a ≤ 1 := by
    intro ξ hξ a
    simp only [leaf1, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hξ
    rcases hξ with ⟨ω, rfl | rfl, rfl⟩
    · rcases a with ⟨v, w, e⟩
      fin_cases v <;> fin_cases w <;> first | exact Empty.elim e | simp [liftSeriesXi_apply]
    · simp [liftSeriesXi_apply]
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro Δ hΔ
    simp only [PartTree.leavesList_branch, PartTree.leavesList_leaf, List.mem_append,
      List.mem_singleton] at hΔ
    have hMean : ∀ a, cellMean pAtt Δ a ≤ 1 := by
      rcases hΔ with rfl | rfl
      · exact hcell_le_one leaf0 hL0_le
      · exact hcell_le_one leaf1 hL1_le
    refine ⟨⟨by simp, by simp, fun v w e ↦ ?_, fun v w e ↦ ?_⟩, ?_⟩
    · dsimp [β]; split_ifs <;> norm_num
    · have h0 : ∀ u w (e' : SeriesPathHom u w), α Δ u - α Δ w + β Δ e' = 0 := by
        intro u w e'
        fin_cases u <;> fin_cases w <;> first | exact Empty.elim e' | (dsimp [α, β]; norm_num)
      change (0 : ℝ) ≤ α Δ v - α Δ w + β Δ e + (1 - cellMean pAtt Δ ⟨v, w, e⟩)
      rw [h0 v w e, zero_add]
      exact sub_nonneg.mpr (hMean _)
    · rw [sum_seriesPathHom]
      simp [seriesCap_apply]
  · rw [PartTree.treeEpiEval_branch, PartTree.treeEpiEval_leaf, PartTree.treeEpiEval_leaf,
      PartTree.rootCell_leaf, PartTree.rootCell_leaf]
    have hsub0 : leaf0 ⊆ binarySquareSupport.image liftSeriesXi := by
      intro ξ hξ
      simp only [leaf0, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hξ
      rcases hξ with ⟨ω, rfl | rfl, rfl⟩ <;>
        exact Finset.mem_image_of_mem _ (by simp [mem_binarySquareSupport])
    have hsub1 : leaf1 ⊆ binarySquareSupport.image liftSeriesXi := by
      intro ξ hξ
      simp only [leaf1, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hξ
      rcases hξ with ⟨ω, rfl | rfl, rfl⟩ <;>
        exact Finset.mem_image_of_mem _ (by simp [mem_binarySquareSupport])
    have hdisj : Disjoint leaf0 leaf1 := by
      rw [Finset.disjoint_left]
      intro ξ h0 h1
      simp only [leaf0, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at h0
      simp only [leaf1, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h0 with ⟨ω₀, rfl | rfl, rfl⟩ <;> rcases h1 with ⟨ω₁, rfl | rfl, heq⟩
      · have := congrFun heq ⟨0, 1, seriesEdge01⟩; simp [liftSeriesXi_zero] at this
      · have := congrFun heq ⟨0, 1, seriesEdge01⟩; simp [liftSeriesXi_zero] at this
      · have := congrFun heq ⟨0, 1, seriesEdge01⟩; simp [liftSeriesXi_zero] at this
      · have := congrFun heq ⟨0, 1, seriesEdge01⟩; simp [liftSeriesXi_zero] at this
    have hsum_le : cellProb pAtt leaf0 + cellProb pAtt leaf1 ≤
        cellProb pAtt (binarySquareSupport.image liftSeriesXi) := by
      rw [cellProb_apply, cellProb_apply, ← Finset.sum_union hdisj, cellProb_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub0 hsub1)
        fun ξ _ _ ↦ hp_nonneg ξ
    have hroot_nn : 0 ≤ cellProb pAtt (binarySquareSupport.image liftSeriesXi) :=
      Finset.sum_nonneg fun ξ _ ↦ hp_nonneg ξ
    have hdiv_le : PartTree.condEdgeProb pAtt (binarySquareSupport.image liftSeriesXi) leaf0 +
        PartTree.condEdgeProb pAtt (binarySquareSupport.image liftSeriesXi) leaf1 ≤ 1 := by
      rw [PartTree.condEdgeProb_apply, PartTree.condEdgeProb_apply, ← add_div]
      exact div_le_one_of_le₀ hsum_le hroot_nn
    linarith

example [DecidableEq (Fin 2 → ℝ)] :
    let Φ := (seriesFirstArcTree.toPartition seriesFirstArcTree_isPartitionTree.1).copy
      seriesFirstArcTree_isPartitionTree.2
    defenderMasterFeasible seriesFlowRecourseLP seriesNetworkGame Φ {singleArcLevelSel 0}
      (singleArcLevelSel 0) 0 (fun _ _ _ ↦ 0) ∧
    attackerPartitionDualFeasible seriesFlowRecourseLP seriesNetworkGame Φ
      (singleArcLevelSel 0) (fun _ _ ↦ 0) (fun _ j ↦ if j = 0 then 1 else 0) ∧
    treeDefenderBendersFeasible seriesFlowRecourseLP seriesNetworkGame seriesFirstArcTree
      {singleArcLevelSel 0} (fun _ _ _ ↦ 0) (fun _ _ j ↦ if j = 0 then 1 else 0)
      (singleArcLevelSel 0) 0 ∧
    defMasterFeasible seriesFlowRecourseLP seriesNetworkGame {singleArcLevelSel 0}
      (singleArcLevelSel 0) 0 (fun ω _ _ ↦ 2 * min (ω 0) (ω 1)) ∧
    defProductMasterFeasible 1 1 1 seriesCompTable seriesFlowRecourseLP seriesNetworkGame
      {singleArcLevelSel 0} (singleArcLevelSel 0) 0 (fun ω _ _ ↦ 2 * min (ω 0) (ω 1)) ∧
    defAttackerFeasible seriesFlowRecourseLP seriesNetworkGame (singleArcLevelSel 0)
      (fun ω _ ↦ 2 * min (ω 0) (ω 1)) := by
  let Φ := (seriesFirstArcTree.toPartition seriesFirstArcTree_isPartitionTree.1).copy
    seriesFirstArcTree_isPartitionTree.2
  have hp : IsFiniteProbDist seriesNetworkGame.support
      (seriesNetworkGame.prob (singleArcLevelSel 0) (singleArcLevelSel 0)) :=
    seriesNetworkGame.isFiniteProbDist _ (Or.inl rfl) _ (Or.inl rfl)
  have hcell_nn : ∀ Δ ⊆ seriesNetworkGame.support,
      ∀ j, 0 ≤ cellMean (seriesNetworkGame.prob (singleArcLevelSel 0) (singleArcLevelSel 0)) Δ j :=
    fun Δ hΔ j ↦ by
      rcases (cellProb_nonneg hp hΔ).eq_or_lt with h0 | hpos
      · rw [cellMean_apply, ← h0, inv_zero, zero_smul, Pi.zero_apply]
      · rw [cellMean_apply, Pi.smul_apply, smul_eq_mul]
        refine mul_nonneg (inv_nonneg.mpr hpos.le) ?_
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun ω hω ↦ mul_nonneg (hp.nonneg (hΔ hω))
          (seriesNetworkGame.support_subset (hΔ hω) j).1
  have hdual : attackerCellDualFeasible seriesFlowRecourseLP
      (fun _ ↦ 0) (fun j ↦ if j = 0 then 1 else 0) := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ ?_⟩
    fin_cases j <;> simp [Matrix.mulVec]
  have hprimal_min : ∀ ω ∈ seriesNetworkGame.support,
      lpPrimalFeasible seriesFlowRecourseLP ω (fun _ ↦ 2 * min (ω 0) (ω 1)) := by
    intro ω hω
    have h0 := seriesNetworkGame.support_subset hω 0
    have h1 := seriesNetworkGame.support_subset hω 1
    refine ⟨fun j ↦ ⟨by linarith [le_min h0.1 h1.1],
        by linarith [min_le_left (ω 0) (ω 1), h0.2]⟩, ?_, fun j ↦ ?_⟩
    · ext ⟨⟩; simp [Matrix.mulVec, dotProduct]
    · fin_cases j
      · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hleaf_nn : ∀ Δ ∈ seriesFirstArcTree.leavesList,
      0 ≤ cellMean (seriesNetworkGame.prob (singleArcLevelSel 0) (singleArcLevelSel 0)) Δ 0 :=
    fun Δ hΔ ↦ hcell_nn Δ (PartTree.subset_rootCell_of_mem_leavesList
      seriesFirstArcTree_isPartitionTree.1 hΔ) 0
  refine ⟨⟨Or.inl rfl, le_rfl, fun v hv Δ hΔ ↦ ?_, fun v hv ↦ ?_⟩,
    ⟨Or.inl rfl, fun _ _ ↦ hdual⟩,
    ⟨Or.inl rfl, fun _ _ _ _ ↦ hdual, fun v hv ↦ ?_⟩,
    ⟨Or.inl rfl, fun v _ ω hω ↦ hprimal_min ω hω, fun v hv ↦ ?_⟩,
    ⟨isBinarySelectionFeasible_singleArcLevelSel 0, Or.inl rfl,
      fun v _ ω hω ↦ hprimal_min ω hω, fun v hv ↦ ?_⟩,
    ⟨Or.inl rfl, fun ω hω ↦ hprimal_min ω hω⟩⟩
  · simp only [Finset.mem_singleton] at hv
    subst hv
    refine ⟨fun _ ↦ ⟨le_rfl, by norm_num⟩, by ext ⟨⟩; simp [Matrix.mulVec, dotProduct], fun j ↦ ?_⟩
    exact mul_nonneg (by norm_num) (hcell_nn Δ (Φ.le hΔ) j)
  · simp [dotProduct]
  · simp only [Finset.mem_singleton] at hv
    subst hv
    rw [PartTree.treeEpiEval_eq_sum_leaves hp _ seriesFirstArcTree
      seriesFirstArcTree_isPartitionTree.1 seriesFirstArcTree_isPartitionTree.2]
    refine Finset.sum_nonpos fun Δ hΔ ↦ mul_nonpos_of_nonneg_of_nonpos
      (cellProb_nonneg hp (PartTree.subset_rootCell_of_mem_leavesList
        seriesFirstArcTree_isPartitionTree.1 (List.mem_toFinset.mp hΔ))) ?_
    rw [bendersLeafCut_apply, dotProduct, dotProduct, Fintype.sum_unique, Fin.sum_univ_two]
    simp only [seriesFlowRecourseLP_rhs, mul_zero, zero_sub,
      seriesFlowRecourseLP_rhsUB, Fin.isValue, ↓reduceIte, one_mul, Left.neg_nonpos_iff]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01, zero_mul, add_zero]
    exact mul_nonneg (by norm_num) (hleaf_nn Δ (List.mem_toFinset.mp hΔ))
  · simp only [Finset.mem_singleton] at hv
    subst hv
    refine Finset.sum_nonpos fun ω hω ↦ mul_nonpos_of_nonneg_of_nonpos (hp.nonneg hω) ?_
    have h0 := (seriesNetworkGame.support_subset hω 0).1
    have h1 := (seriesNetworkGame.support_subset hω 1).1
    rw [dotProduct, Fin.sum_univ_two]
    simp only [seriesFlowRecourseLP_cost, Fin.isValue, ↓reduceIte]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01, zero_mul, add_zero]
    linarith [le_min h0 h1]
  · simp only [Finset.mem_singleton] at hv
    subst hv
    refine Finset.sum_nonpos fun ω hω ↦ mul_nonpos_of_nonneg_of_nonpos ?_ ?_
    · exact (isProductDist_seriesProductProb (singleArcLevelSel 0)
        (singleArcLevelSel 0) ω) ▸ hp.nonneg hω
    · have h0 := (seriesNetworkGame.support_subset hω 0).1
      have h1 := (seriesNetworkGame.support_subset hω 1).1
      rw [dotProduct, Fin.sum_univ_two]
      simp only [seriesFlowRecourseLP_cost, Fin.isValue, ↓reduceIte]
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01, zero_mul, add_zero]
      linarith [le_min h0 h1]

end SeriesGameInstantiation

end Papers.arxiv_2409_08385
