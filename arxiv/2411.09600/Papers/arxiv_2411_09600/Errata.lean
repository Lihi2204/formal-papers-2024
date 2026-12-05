module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Ye Hu, Minchae Jung,
   "Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and
   Interference Control", arXiv:2411.09600 (v1), https://arxiv.org/abs/2411.09600v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2411_09600.GraphAllocation
public import Papers.arxiv_2411_09600.QueueLatency

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Discrepancies and Repaired Theorems

Counterexamples on canonical carriers and repaired probability, graph-generation, and queueing
latency theorems for compiled-source statement discrepancies in Qianqian Zhang, Ye Hu, and
Minchae Jung, *"Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and
Interference Control"* (`arXiv:2411.09600v1`).

## Main declarations

- **Edge assignment probability**:
  `Papers.arxiv_2411_09600.erratum_literalEdgeProb_gt_one`,
  `Papers.arxiv_2411_09600.repaired_disjointStepEdgeProb_bounds`,
  `Papers.arxiv_2411_09600.indepUnionEdgeProb`,
  `Papers.arxiv_2411_09600.indepUnionEdgeProb_def`,
  `Papers.arxiv_2411_09600.indepUnionEdgeProb_apply`, and
  `Papers.arxiv_2411_09600.repaired_indepUnionEdgeProb_bounds`.
- **Graph distribution normalization**:
  `Papers.arxiv_2411_09600.erratum_literalGraphProb_sum_ne_one` and
  `Papers.arxiv_2411_09600.repaired_indepGraphProb_normalized`.
- **Sequential channel allocation loop**:
  `Papers.arxiv_2411_09600.erratum_literalAlgorithm1_skips_channels` and
  `Papers.arxiv_2411_09600.repairedGraphGeneration_allocates_channel`.
- **Waiting clock and completion latency**:
  `Papers.arxiv_2411_09600.erratum_waitingClock_off_by_one_slot` and
  `Papers.arxiv_2411_09600.repaired_preSlotWaitingClock_eq_completion_mul`.

## Formalization Notes

All four items refer to `LEO_satellite_multi-beam.tex`
(`arXiv:2411.09600v1`):

1. **Edge assignment probability sum exceeding `1` (Section III-B3, lines 541–543)**:
   `Pr(e_{m,b} ∈ E) = ∑_{j=1}^{J_m} [f_{node}(b | G_j^m) · ∏_{i=1}^j f_{addedge}(m | G_i^m)]`
   omits the survival factors `(1 - f_{node}(b | G_i^m))` for non-selection at prior steps `i < j`.
   With a genuine two-beam softmax distribution `(3/4, 1/4)` and sigmoid gate
   `sigmoid (Real.log 4) = 4/5 ∈ (0, 1)`, `literalEdgeProb 2 nodeProb addProb = 27 / 25 > 1`
   (and `3 / 2 > 1` for binary gate `1`). Including `(1 - nodeProb i)` (`disjointStepEdgeProb`)
   or taking the independent step-union complement `1 - ∏ j, (1 - stepProb j)`
   (`indepUnionEdgeProb`) restores `[0, 1]` bounds.
2. **Graph probability product missing non-edge complements (Section III-B3, lines 544–545)**:
   `Pr(G) = ∏_{m ∈ M, b ∈ B} Pr(e_{m,b} ∈ E)` omits `(1 - Pr(e_{m,b} ∈ E))` for absent edges
   `(m, b) ∉ E`, making `literalGraphProb` constant across distinct graphs and failing
   normalization (`∑ E, literalGraphProb edgeProb E = 4 / 9 ≠ 1` and
   `expectedLatency (literalGraphProb edgeProb) (fun _ ↦ 1) = 4 / 9 ≠ 1` on `M = 1, B = 2` with
   `edgeProb _ _ = 1 / 3`). Using `indepGraphProb` restores nonnegativity, unit total mass, and
   constant expectation preservation.
3. **Algorithm 1 outer-loop `break` skipping remaining channels (Algorithm 1, lines 571–576 vs.
   lines 534–535)**: the single loop over `m ∈ [1, ..., M]` executes `Else break the loop` when
   `f_{addedge}(G, m) = 0`, terminating the entire channel loop and adding at most one beam per
   channel rather than advancing to `m + 1`. On `B = 2, M = 2, N = 2`, `literalAlgorithm1` exits at
   `m = 0` with `0` edges whereas `repairedGraphGeneration` allocates edge `(0, 1)` while
   maintaining `beamChannelDegree b ≤ 2`.
4. **Waiting clock post-transmission check off-by-one shift (Section II-C, lines 376–387)**:
   `τ^t_{u,s}` increments by `ΔT` when `Q^t_{u,s} ≠ 0` (post-slot backlog) instead of when
   `Q^{t-1}_{u,s} ≠ 0` (pre-slot backlog), yielding `τ^{t*}_{u,s} = (t* - t⁰ - 1) ΔT` at the
   completion slot `Q^{t*}_{u,s} = 0` (`0 ≠ 1` when `q0 = 10`, `rate = 10`, `ΔT = 1` completes at
   `k = 1`). Incrementing on pre-slot non-emptiness (`preSlotWaitingClock`) gives
   `preSlotWaitingClock q ΔT k = k * ΔT`.
-/

@[expose] public section

namespace Papers.arxiv_2411_09600

/-! ### 1. Edge Assignment Probability Sum Exceeding `1` -/

section EdgeAssignmentProbability

/-- Explicit counterexample showing that `literalEdgeProb` exceeds `1` on genuine softmax node
distributions `(3 / 4, 1 / 4)` summing to `1` and both genuine sigmoid edge-addition probabilities
`sigmoid (Real.log 4) = 4 / 5 ∈ (0, 1)` (giving `27 / 25 > 1`) and binary edge-addition outputs
`1` (giving `3 / 2 > 1`). -/
theorem erratum_literalEdgeProb_gt_one :
    let score : Fin 2 → ℝ := fun b ↦ if b = 0 then Real.log 3 else 0
    let beamDist : ℕ → Fin 2 → ℝ := fun _ ↦ maskedSoftmax Finset.univ score
    let nodeProb : ℕ → ℝ := fun j ↦ beamDist j 0
    let addProbSig : ℕ → ℝ := fun _ ↦ sigmoid (Real.log 4)
    let addProbBin : ℕ → ℝ := fun _ ↦ 1
    (∀ j, beamDist j 0 = 3 / 4 ∧ beamDist j 1 = 1 / 4 ∧
      ∑ b : Fin 2, beamDist j b = 1) ∧
    (∀ i, addProbSig i = 4 / 5 ∧ 0 < addProbSig i ∧ addProbSig i < 1) ∧
    literalEdgeProb 2 nodeProb addProbSig = 27 / 25 ∧
    1 < literalEdgeProb 2 nodeProb addProbSig ∧
    literalEdgeProb 2 nodeProb addProbBin = 3 / 2 ∧
    1 < literalEdgeProb 2 nodeProb addProbBin := by
  intro score beamDist nodeProb addProbSig addProbBin
  have hLog3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hDen : ∑ b' : Fin 2, Real.exp (score b') = 4 := by
    rw [Fin.sum_univ_two]
    simp only [score, ↓reduceIte, Fin.isValue, one_ne_zero, Real.exp_zero, hLog3]
    norm_num
  have hBeam0 : ∀ j, beamDist j 0 = 3 / 4 := by
    intro j
    change maskedSoftmax Finset.univ score 0 = 3 / 4
    rw [maskedSoftmax_apply]
    simp only [Finset.mem_univ, ↓reduceIte, hDen, score, hLog3]
  have hBeam1 : ∀ j, beamDist j 1 = 1 / 4 := by
    intro j
    change maskedSoftmax Finset.univ score 1 = 1 / 4
    rw [maskedSoftmax_apply]
    simp only [Finset.mem_univ, ↓reduceIte, hDen, score, Fin.isValue, one_ne_zero, Real.exp_zero]
  have hBeamSum : ∀ j, ∑ b : Fin 2, beamDist j b = 1 := by
    intro j
    rw [Fin.sum_univ_two, hBeam0 j, hBeam1 j]
    norm_num
  have hSigVal : ∀ i, addProbSig i = 4 / 5 := by
    intro i
    change sigmoid (Real.log 4) = 4 / 5
    rw [sigmoid_apply, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hSigLit : literalEdgeProb 2 nodeProb addProbSig = 27 / 25 := by
    rw [literalEdgeProb_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, zero_add, one_mul, nodeProb, hBeam0, hSigVal]
    norm_num
  have hBinLit : literalEdgeProb 2 nodeProb addProbBin = 3 / 2 := by
    rw [literalEdgeProb_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, zero_add, one_mul, nodeProb, hBeam0, addProbBin]
    norm_num
  refine ⟨fun j ↦ ⟨hBeam0 j, hBeam1 j, hBeamSum j⟩, fun i ↦ ?_, hSigLit, ?_, hBinLit, ?_⟩
  · rw [hSigVal i]
    norm_num
  · rw [hSigLit]
    norm_num
  · rw [hBinLit]
    norm_num

/-- Sharp probability bounds for the disjoint-step edge assignment expression
`disjointStepEdgeProb`: whenever `0 ≤ addProb i ≤ 1`, `0 ≤ nodeProb j`, and
`∑ j ∈ Finset.range J, nodeProb j ≤ 1`, the resulting probability lies in `[0, 1]`. -/
theorem repaired_disjointStepEdgeProb_bounds (J : ℕ) {nodeProb addProb : ℕ → ℝ}
    (hNode0 : ∀ j ∈ Finset.range J, 0 ≤ nodeProb j)
    (hNodeSum : ∑ j ∈ Finset.range J, nodeProb j ≤ 1)
    (hAdd0 : ∀ i ∈ Finset.range J, 0 ≤ addProb i)
    (hAdd1 : ∀ i ∈ Finset.range J, addProb i ≤ 1) :
    0 ≤ disjointStepEdgeProb J nodeProb addProb ∧
      disjointStepEdgeProb J nodeProb addProb ≤ 1 := by
  let nodeProb' : ℕ → ℝ := fun j ↦ if j < J then nodeProb j else 0
  let addProb' : ℕ → ℝ := fun i ↦ if i < J then addProb i else 0
  have hN0 : ∀ j, 0 ≤ nodeProb' j := fun j ↦ by
    by_cases hj : j < J
    · simp only [nodeProb', hj, ↓reduceIte]
      exact hNode0 j (Finset.mem_range.mpr hj)
    · simp only [nodeProb', hj, ↓reduceIte, le_rfl]
  have hN1 : ∀ j, nodeProb' j ≤ 1 := fun j ↦ by
    by_cases hj : j < J
    · simp only [nodeProb', hj, ↓reduceIte]
      exact (Finset.single_le_sum hNode0 (Finset.mem_range.mpr hj)).trans hNodeSum
    · simp only [nodeProb', hj, ↓reduceIte, zero_le_one]
  have hA0 : ∀ i, 0 ≤ addProb' i := fun i ↦ by
    by_cases hi : i < J
    · simp only [addProb', hi, ↓reduceIte]
      exact hAdd0 i (Finset.mem_range.mpr hi)
    · simp only [addProb', hi, ↓reduceIte, le_rfl]
  have hA1 : ∀ i, addProb' i ≤ 1 := fun i ↦ by
    by_cases hi : i < J
    · simp only [addProb', hi, ↓reduceIte]
      exact hAdd1 i (Finset.mem_range.mpr hi)
    · simp only [addProb', hi, ↓reduceIte, zero_le_one]
  have hEq : disjointStepEdgeProb J nodeProb addProb =
      disjointStepEdgeProb J nodeProb' addProb' := by
    rw [disjointStepEdgeProb_apply, disjointStepEdgeProb_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjLt : j < J := Finset.mem_range.mp hj
    simp only [nodeProb', addProb', hjLt, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiLt : i < J := (Finset.mem_range.mp hi).trans hjLt
    simp only [hiLt, ↓reduceIte]
  rw [hEq]
  exact ⟨disjointStepEdgeProb_nonneg J hN0 hN1 hA0, disjointStepEdgeProb_le_one J hN1 hA0 hA1⟩

/-- Union probability `1 - ∏ j < J, (1 - stepProb j)` that an edge is added in at least one of
`J` independent generation steps. -/
def indepUnionEdgeProb (J : ℕ) (stepProb : ℕ → ℝ) : ℝ :=
  1 - ∏ j ∈ Finset.range J, (1 - stepProb j)

/-- Definitional unfolding lemma for `indepUnionEdgeProb`. -/
theorem indepUnionEdgeProb_def (J : ℕ) (stepProb : ℕ → ℝ) :
    indepUnionEdgeProb J stepProb = 1 - ∏ j ∈ Finset.range J, (1 - stepProb j) :=
  rfl

/-- Simplification lemma for `indepUnionEdgeProb`. -/
@[simp, grind =]
lemma indepUnionEdgeProb_apply (J : ℕ) (stepProb : ℕ → ℝ) :
    indepUnionEdgeProb J stepProb = 1 - ∏ j ∈ Finset.range J, (1 - stepProb j) :=
  rfl

/-- Sharp probability bounds for `indepUnionEdgeProb`: whenever every step probability lies in
`[0, 1]`, `indepUnionEdgeProb J stepProb` lies in `[0, 1]`. -/
theorem repaired_indepUnionEdgeProb_bounds (J : ℕ) {stepProb : ℕ → ℝ}
    (hStep : ∀ j, 0 ≤ stepProb j ∧ stepProb j ≤ 1) :
    0 ≤ indepUnionEdgeProb J stepProb ∧ indepUnionEdgeProb J stepProb ≤ 1 := by
  rw [indepUnionEdgeProb_apply]
  have hProd :
      0 ≤ (∏ j ∈ Finset.range J, (1 - stepProb j)) ∧
      (∏ j ∈ Finset.range J, (1 - stepProb j)) ≤ 1 := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.prod_range_succ]
      have hJ0 : 0 ≤ 1 - stepProb J := sub_nonneg.mpr (hStep J).2
      have hJ1 : 1 - stepProb J ≤ 1 := sub_le_self 1 (hStep J).1
      refine ⟨mul_nonneg ih.1 hJ0, ?_⟩
      calc
        (∏ j ∈ Finset.range J, (1 - stepProb j)) * (1 - stepProb J)
            ≤ (∏ j ∈ Finset.range J, (1 - stepProb j)) * 1 :=
              mul_le_mul_of_nonneg_left hJ1 ih.1
        _ = ∏ j ∈ Finset.range J, (1 - stepProb j) := mul_one _
        _ ≤ 1 := ih.2
  exact ⟨sub_nonneg.mpr hProd.2, sub_le_self 1 hProd.1⟩

end EdgeAssignmentProbability

/-! ### 2. Graph Probability Product Missing Non-Edge Complements -/

section GraphDistributionNormalization

/-- Explicit counterexample on `M = 1` channel and `B = 2` beams with `edgeProb _ _ = 1 / 3`:
`literalGraphProb` is identical on `∅` and `Finset.univ`, sums to `4 / 9 ≠ 1` across all
bipartite graphs, and assigns expected latency `4 / 9 ≠ 1` to the unit latency function. -/
theorem erratum_literalGraphProb_sum_ne_one :
    let edgeProb : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 3
    (∀ m b, 0 < edgeProb m b ∧ edgeProb m b < 1) ∧
    (∅ : Finset (Fin 1 × Fin 2)) ≠ Finset.univ ∧
    literalGraphProb edgeProb ∅ = literalGraphProb edgeProb Finset.univ ∧
    ∑ E : Finset (Fin 1 × Fin 2), literalGraphProb edgeProb E = 4 / 9 ∧
    ∑ E : Finset (Fin 1 × Fin 2), literalGraphProb edgeProb E ≠ 1 ∧
    expectedLatency (literalGraphProb edgeProb) (fun _ ↦ (1 : ℝ)) = 4 / 9 ∧
    expectedLatency (literalGraphProb edgeProb) (fun _ ↦ (1 : ℝ)) ≠ 1 := by
  intro edgeProb
  have hConst : ∀ E : Finset (Fin 1 × Fin 2), literalGraphProb edgeProb E = 1 / 9 := by
    intro E
    rw [literalGraphProb_apply, Fin.prod_univ_one, Fin.prod_univ_two]
    norm_num [edgeProb]
  have hSum : ∑ E : Finset (Fin 1 × Fin 2), literalGraphProb edgeProb E = 4 / 9 := by
    rw [Finset.sum_congr rfl fun E _ ↦ hConst E, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hExp : expectedLatency (literalGraphProb edgeProb) (fun _ ↦ (1 : ℝ)) = 4 / 9 := by
    rw [expectedLatency_apply]
    simp only [mul_one, hSum]
  refine ⟨fun _ _ ↦ by norm_num [edgeProb], by decide, ?_, hSum, ?_, hExp, ?_⟩
  · rw [hConst ∅, hConst Finset.univ]
  · rw [hSum]
    norm_num
  · rw [hExp]
    norm_num

/-- Repaired graph distribution normalization: whenever `edgeProb m b ∈ [0, 1]` for all `m, b`,
`indepGraphProb edgeProb` is nonnegative on every graph, sums to `1` over all edge sets, and
preserves the unit constant latency expectation. -/
theorem repaired_indepGraphProb_normalized {M B : ℕ} {edgeProb : Fin M → Fin B → ℝ}
    (h0 : ∀ m b, 0 ≤ edgeProb m b) (h1 : ∀ m b, edgeProb m b ≤ 1) :
    (∀ E : Finset (Fin M × Fin B), 0 ≤ indepGraphProb edgeProb E) ∧
    ∑ E : Finset (Fin M × Fin B), indepGraphProb edgeProb E = 1 ∧
    expectedLatency (indepGraphProb edgeProb) (fun _ ↦ (1 : ℝ)) = 1 := by
  have hSum : ∑ E : Finset (Fin M × Fin B), indepGraphProb edgeProb E = 1 :=
    sum_indepGraphProb_eq_one edgeProb
  exact ⟨indepGraphProb_nonneg h0 h1, hSum, expectedLatency_const hSum 1⟩

end GraphDistributionNormalization

/-! ### 3. Sequential Channel Loop Termination -/

section SequentialChannelAllocation

private lemma channelAllocLoop_eq_of_false {B M : ℕ} (N : ℕ)
    (addDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (m : Fin M) (steps : ℕ) (G : BeamChannelGraph B M)
    (hFalse : addDecision G m = false) :
    channelAllocLoop N addDecision selectBeam m steps G = G := by
  cases steps with
  | zero => rfl
  | succ s =>
    change (if addDecision G m then _ else G) = G
    simp [hFalse]

private lemma channelAllocLoop_hasEdge_mono {B M : ℕ} (N : ℕ)
    (addDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (m : Fin M) (steps : ℕ) (G : BeamChannelGraph B M)
    {b' : Fin B} {m' : Fin M} (h : G.hasEdge b' m') :
    (channelAllocLoop N addDecision selectBeam m steps G).hasEdge b' m' := by
  induction steps generalizing G with
  | zero => exact h
  | succ s ih =>
    change (if addDecision G m then
      if G.beamChannelDegree (selectBeam G m) < N then
        channelAllocLoop N addDecision selectBeam m s (G.addEdge (selectBeam G m) m)
      else G
    else G).hasEdge b' m'
    split_ifs
    · exact ih (G.addEdge (selectBeam G m) m) (hasEdge_addEdge_of_hasEdge G _ m h)
    · exact h
    · exact h

private lemma repairedGraphGenerationAux_eq_of_lt {B M : ℕ} (N : ℕ)
    (addDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) {m : Fin M}
    (hSkip : ∀ m' : Fin M, m'.1 < m.1 → addDecision G₀ m' = false)
    (k : ℕ) (hk : k ≤ M) (hkm : k ≤ m.1) :
    repairedGraphGenerationAux N addDecision selectBeam G₀ k hk = G₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change channelAllocLoop N addDecision selectBeam ⟨k, hk⟩ B
      (repairedGraphGenerationAux N addDecision selectBeam G₀ k (by omega)) = G₀
    rw [ih (by omega) (by omega)]
    have hlt : (⟨k, hk⟩ : Fin M).1 < m.1 := by
      dsimp only
      omega
    exact channelAllocLoop_eq_of_false N addDecision selectBeam ⟨k, hk⟩ B G₀
      (hSkip ⟨k, hk⟩ hlt)

private lemma repairedGraphGenerationAux_hasEdge_mono {B M : ℕ} (N : ℕ)
    (addDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) {k₀ : ℕ} (hk₀ : k₀ ≤ M)
    {b' : Fin B} {m' : Fin M}
    (hStart : (repairedGraphGenerationAux N addDecision selectBeam G₀ k₀ hk₀).hasEdge b' m')
    (k : ℕ) (hk : k ≤ M) (hkGe : k₀ ≤ k) :
    (repairedGraphGenerationAux N addDecision selectBeam G₀ k hk).hasEdge b' m' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkGe
  induction d with
  | zero => exact hStart
  | succ d ih =>
    change (channelAllocLoop N addDecision selectBeam ⟨k₀ + d, hk⟩ B
      (repairedGraphGenerationAux N addDecision selectBeam G₀ (k₀ + d) (by omega))).hasEdge b' m'
    exact channelAllocLoop_hasEdge_mono N addDecision selectBeam ⟨k₀ + d, hk⟩ B _
      (ih (by omega) (Nat.le_add_right k₀ d))

/-- Explicit counterexample on `B = 2, M = 2, N = 2`: when channel `0` rejects edge addition
(`addDecision G 0 = false`) and channel `1` requests beam `0` (`addDecision G 1 = true`),
`literalAlgorithm1` exits at `m = 0` with `0` edges, whereas `repairedGraphGeneration` allocates
edge `(0, 1)` while maintaining `beamChannelDegree b ≤ 2` for every beam `b`. -/
theorem erratum_literalAlgorithm1_skips_channels :
    let addDecision : BeamChannelGraph 2 2 → Fin 2 → Bool := fun _ m ↦ decide (m.val = 1)
    let selectBeam : BeamChannelGraph 2 2 → Fin 2 → Fin 2 := fun _ _ ↦ ⟨0, by decide⟩
    let G₀ := emptyGraph 2 2
    let GLit := literalAlgorithm1 2 addDecision selectBeam G₀
    let GRep := repairedGraphGeneration 2 addDecision selectBeam G₀
    GLit.edgeCount = 0 ∧ ¬ GLit.hasEdge 0 1 ∧
    GRep.hasEdge 0 1 ∧ GRep.edgeCount = 1 ∧
    (∀ b : Fin 2, GRep.beamChannelDegree b ≤ 2) := by
  intro addDecision selectBeam G₀ GLit GRep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [GLit, G₀, addDecision, selectBeam]
    decide
  · dsimp only [GLit, G₀, addDecision, selectBeam]
    decide
  · dsimp only [GRep, G₀, addDecision, selectBeam]
    decide
  · dsimp only [GRep, G₀, addDecision, selectBeam]
    decide
  · exact repairedGraphGeneration_empty_degree_le 2 addDecision selectBeam

/-- Repaired channel-loop reachability and degree safety: if `G₀` satisfies
`G₀.beamChannelDegree b ≤ N` for all `b`, earlier channels `m' < m` reject edge addition, and
channel `m` requests an eligible beam `selectBeam G₀ m`, then `repairedGraphGeneration` adds
edge `(selectBeam G₀ m, m)` and preserves `beamChannelDegree b ≤ N` across all beams `b`. -/
theorem repairedGraphGeneration_allocates_channel {B M : ℕ} (N : ℕ)
    (addDecision : BeamChannelGraph B M → Fin M → Bool)
    (selectBeam : BeamChannelGraph B M → Fin M → Fin B)
    (G₀ : BeamChannelGraph B M) (hInit : ∀ b, G₀.beamChannelDegree b ≤ N)
    (m : Fin M) (hSkip : ∀ m' : Fin M, m'.1 < m.1 → addDecision G₀ m' = false)
    (hAdd : addDecision G₀ m = true) (hDeg : G₀.beamChannelDegree (selectBeam G₀ m) < N) :
    (repairedGraphGeneration N addDecision selectBeam G₀).hasEdge (selectBeam G₀ m) m ∧
    ∀ b, (repairedGraphGeneration N addDecision selectBeam G₀).beamChannelDegree b ≤ N := by
  have hBPos : 0 < B := Fin.pos (selectBeam G₀ m)
  obtain ⟨B', hB⟩ : ∃ B', B = B' + 1 := ⟨B - 1, (Nat.sub_add_cancel hBPos).symm⟩
  have hmSuccLe : m.1 + 1 ≤ M := m.isLt
  have hStep :
      (repairedGraphGenerationAux N addDecision selectBeam G₀ (m.1 + 1) hmSuccLe).hasEdge
        (selectBeam G₀ m) m := by
    change (channelAllocLoop N addDecision selectBeam ⟨m.1, hmSuccLe⟩ B
      (repairedGraphGenerationAux N addDecision selectBeam G₀ m.1 (by omega))).hasEdge
      (selectBeam G₀ m) m
    rw [repairedGraphGenerationAux_eq_of_lt N addDecision selectBeam G₀ hSkip m.1
      (by omega) le_rfl]
    have hmEq : (⟨m.1, hmSuccLe⟩ : Fin M) = m := Fin.ext rfl
    have hLoop :
        channelAllocLoop N addDecision selectBeam m B G₀ =
          channelAllocLoop N addDecision selectBeam m (B' + 1) G₀ :=
      congrArg (fun n ↦ channelAllocLoop N addDecision selectBeam m n G₀) hB
    rw [hmEq, hLoop]
    change (if addDecision G₀ m then
      if G₀.beamChannelDegree (selectBeam G₀ m) < N then
        channelAllocLoop N addDecision selectBeam m B' (G₀.addEdge (selectBeam G₀ m) m)
      else G₀
    else G₀).hasEdge (selectBeam G₀ m) m
    split_ifs
    exact channelAllocLoop_hasEdge_mono N addDecision selectBeam m B'
      (G₀.addEdge (selectBeam G₀ m) m)
      ((hasEdge_addEdge_iff G₀ (selectBeam G₀ m) m (selectBeam G₀ m) m).mpr (Or.inl ⟨rfl, rfl⟩))
  have hEdge :
      (repairedGraphGeneration N addDecision selectBeam G₀).hasEdge (selectBeam G₀ m) m :=
    repairedGraphGenerationAux_hasEdge_mono N addDecision selectBeam G₀ hmSuccLe hStep
      M le_rfl hmSuccLe
  exact ⟨hEdge, repairedGraphGeneration_degree_le N addDecision selectBeam G₀ hInit⟩

end SequentialChannelAllocation

/-! ### 4. Waiting Clock Post-Transmission Check Shift -/

section WaitingClockShift

/-- Explicit counterexample on `q0 = 10`, constant rate `10`, and `slotLen = 1`: the buffer
empties at completion slot `k = 1` (`q 0 = 10 ≠ 0` and `q 1 = 0`), yet `waitingClock q 1 1 = 0 ≠ 1`,
whereas `preSlotWaitingClock q 1 1 = 1`. -/
theorem erratum_waitingClock_off_by_one_slot :
    let rate : ℕ → ℝ := fun _ ↦ 10
    let q : ℕ → ℝ := queueTrajectory 10 rate 1
    q 0 = 10 ∧ q 0 ≠ 0 ∧ q 1 = 0 ∧
    (∃ h : ∃ t, q t = 0, completionSlot q h = 1) ∧
    (∃ h : ∃ t ≥ 0, q t = 0, bufferLatency 0 q h = 1) ∧
    waitingClock q 1 1 = 0 ∧ waitingClock q 1 1 ≠ 1 ∧
    preSlotWaitingClock q 1 1 = 1 := by
  intro rate q
  have h0 : q 0 = 10 := rfl
  have h0Ne : q 0 ≠ 0 := by rw [h0]; norm_num
  have h1 : q 1 = 0 := by
    change remainingQueue (q 0) (rate 0) 1 = 0
    rw [h0, remainingQueue_apply]
    norm_num [rate]
  have hComp : completionSlot q ⟨1, h1⟩ = 1 := by
    refine le_antisymm (completionSlot_le_of_eq_zero ⟨1, h1⟩ h1) ?_
    by_contra hlt
    have hlt1 : completionSlot q ⟨1, h1⟩ < 1 := Nat.lt_of_not_ge hlt
    have hk0 : completionSlot q ⟨1, h1⟩ = 0 := Nat.lt_one_iff.mp hlt1
    have hspec := completionSlot_spec q ⟨1, h1⟩
    rw [hk0, h0] at hspec
    norm_num at hspec
  have hLat : bufferLatency 0 q ⟨1, Nat.zero_le 1, h1⟩ = 1 := by
    rw [bufferLatency_eq_completionSlot q ⟨1, Nat.zero_le 1, h1⟩ ⟨1, h1⟩, hComp]
  have hWait : waitingClock q 1 1 = 0 := by
    rw [waitingClock_succ, ite_eq_right (not_not.mpr h1), waitingClock_zero]
  have hPre : preSlotWaitingClock q 1 1 = 1 := by
    rw [preSlotWaitingClock_succ, ite_eq_left h0Ne, preSlotWaitingClock_zero, zero_add]
  refine ⟨h0, h0Ne, h1, ⟨⟨1, h1⟩, hComp⟩, ⟨⟨1, Nat.zero_le 1, h1⟩, hLat⟩,
    hWait, ?_, hPre⟩
  rw [hWait]
  norm_num

/-- Repaired waiting-clock completion identity: whenever `1 ≤ k`, `q j ≠ 0` for all `j < k`, and
`q k = 0`, `preSlotWaitingClock q ΔT k` equals `(k : ℝ) * ΔT` (and `(k : ℝ)` when `ΔT = 1`),
agreeing with both `completionSlot` and `bufferLatency 0`. -/
theorem repaired_preSlotWaitingClock_eq_completion_mul (q : ℕ → ℝ) (ΔT : ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hpos : ∀ j < k, q j ≠ 0) (hk0 : q k = 0) :
    preSlotWaitingClock q ΔT k = (k : ℝ) * ΔT ∧
    preSlotWaitingClock q 1 k = (k : ℝ) ∧
    preSlotWaitingClock q ΔT k = waitingClock q ΔT k + ΔT ∧
    (∃ h : ∃ t, q t = 0,
      completionSlot q h = k ∧
      preSlotWaitingClock q ΔT (completionSlot q h) = (completionSlot q h : ℝ) * ΔT) ∧
    (∃ h : ∃ t ≥ 0, q t = 0,
      bufferLatency 0 q h = k ∧
      preSlotWaitingClock q ΔT (bufferLatency 0 q h) = (bufferLatency 0 q h : ℝ) * ΔT) := by
  have hMul : preSlotWaitingClock q ΔT k = (k : ℝ) * ΔT :=
    preSlotWaitingClock_eq_mul ΔT hpos
  have hOne : preSlotWaitingClock q 1 k = (k : ℝ) := by
    rw [preSlotWaitingClock_eq_mul 1 hpos, mul_one]
  have hAdd : preSlotWaitingClock q ΔT k = waitingClock q ΔT k + ΔT :=
    preSlotWaitingClock_eq_waitingClock_add ΔT hk1 hpos hk0
  have hComp : completionSlot q ⟨k, hk0⟩ = k := by
    refine le_antisymm (completionSlot_le_of_eq_zero ⟨k, hk0⟩ hk0) ?_
    by_contra hlt
    exact hpos _ (Nat.lt_of_not_ge hlt) (completionSlot_spec q ⟨k, hk0⟩)
  have hLat : bufferLatency 0 q ⟨k, Nat.zero_le k, hk0⟩ = k := by
    rw [bufferLatency_eq_completionSlot q ⟨k, Nat.zero_le k, hk0⟩ ⟨k, hk0⟩, hComp]
  refine ⟨hMul, hOne, hAdd, ⟨⟨k, hk0⟩, hComp, ?_⟩, ⟨⟨k, Nat.zero_le k, hk0⟩, hLat, ?_⟩⟩
  · rw [hComp, hMul]
  · rw [hLat, hMul]

end WaitingClockShift

end Papers.arxiv_2411_09600
