module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Yang Zhang, Feng-Lian Dong, Zhi-Wei
   Wei, Yan-Ru Wang, Ze-Jin Xu, Wei-Kun Chen, Yu-Hong Dai, "Distributed Recursion Revisited",
   arXiv:2411.09554, https://arxiv.org/abs/2411.09554. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_09554/README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ExactPenalty
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2411_09554.Network
public import TauCeti.Combinatorics.Network.SetFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Pooling Formulations `(P)`, `(F)`, `(mcf)`, and Exact Penalty Programs `(F^p)`, `(P^p)`

This module formalizes the mathematical programming formulations of the standard pooling problem
from Zhang et al. (`arXiv:2411.09554`, Sections 2.1, 2.2, 3.1, and 3.3):

1. **Multicommodity network flow relaxation `(mcf)`**: `Network.IsLinearFlowFeasible` capturing
   flow conservation at pools and node/arc capacities, with bridges to `TauCeti.SetFlow`,
   `TauCeti.Network`, and `Optimization.NonlinearProgram` (`mcfHardProgram`).
2. **Classic P-formulation `(P)`**: both the full form `Network.IsPFullFeasible` (with output
   quality variables `α_{jk}`) and the eliminated form `Network.IsPFeasible`, together with their
   equivalence under `∀ j k, λ^{\min}_{jk} ≤ λ^{\max}_{jk}` and smooth `ContDiff ℝ ⊤` NLP
   representation `toNLP_P`.
3. **Pure-flow formulation `(F)`**: `Network.poolQuality` (`q_{ℓk}(y)`), `Network.IsFFeasible`,
   `toNLP_F`, and exact feasibility/objective equivalence between `(P)` and `(F)`.
4. **Penalty formulations `(F^p)` and `(P^p)`**: `Network.IsFPenaltyFeasible`,
   `Network.IsPPenaltyFeasible`, `fpObjective`, their mutual equivalence, direct bridges to
   `Optimization.ineqSlackPenaltyMaxProgram` (`toNLP_F_penalty`, `toNLP_P_penalty`,
   `slackTupleEquiv`), the exact penalty local-maximization theorem under LICQ, and the universal
   absence of feasible local minimizers for positive penalty weights.

## Main declarations

* `Network.IsLinearFlowFeasible`, `mcfHardProgram`, `Network.toTauCetiNetwork`,
  `Network.IsLinearFlowFeasible.toSetFlow`: `(mcf)` feasibility, `TauCeti` bridges, and bounds.
* `Network.IsPFullFeasible`, `Network.IsPFeasible`,
  `Network.isPFeasible_iff_exists_isPFullFeasible`, `pHardProgram`, `toNLP_P`: full and reduced
  `(P)` formulations and $C^\infty$ NLP bridge.
* `Network.poolQuality`, `Network.IsFFeasible`, `toNLP_F`,
  `Network.isFFeasible_iff_exists_isPFeasible`, `Network.isFFeasible_iff_exists_isPFullFeasible`,
  `Network.sSup_fObjective_eq_sSup_pObjective`: `(F)` and its exact equivalence with `(P)`.
* `Network.IsFPenaltyFeasible`, `Network.IsPPenaltyFeasible`, `fpObjective`,
  `Network.isFPenaltyFeasible_iff_exists_isPPenaltyFeasible`, `slackTupleEquiv`,
  `toNLP_F_penalty`, `toNLP_P_penalty`, `isLocalMaxOn_pPenalty_of_hasLICQ`,
  `not_isLocalMinOn_pPenalty`, `not_isLocalMinOn_fPenalty`: `(F^p)`, `(P^p)`, slack bridges,
  and exact penalty optimality/non-minimality theorems.

## Source correspondence

Compiled source `arXiv:2411.09554` (`section_problem-arXiv.tex`, `section_analysis-arXiv.tex`):
* `\label{prob:pooling-P}`, `\label{cons:flow-conservation}`–`\label{cons:material-balance-j-ub}`:
  `Network.IsPFullFeasible`, `Network.IsPFeasible`, `toNLP_P`.
* `\label{mcf}` and `\label{def:quality}`: `Network.IsLinearFlowFeasible`, `mcfHardProgram`,
  `Network.poolQuality`.
* Section 3.1: `Network.IsFFeasible`, `toNLP_F`, `(P) ↔ (F)`.
* Section 3.3:
  `Network.IsFPenaltyFeasible`, `Network.IsPPenaltyFeasible`, `(F^p) ↔ (P^p)`, exact penalty
  local maximization transfer, and non-existence of local minimizers.

## Formalization Notes

* Section 3.3 (`section_analysis-arXiv.tex:335`) states that under mild conditions a local minimum
  of `(P)` is a local minimum of `(P^p)`; both `(P)` and `(P^p)` are maximization programs and
  `(P^p)` admits no feasible local minimizers whenever any penalty weight is positive. See
  `Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2411_09554

open Finset Optimization

/-! ### 1. Linear Network Flow Constraints `(mcf)` and `TauCeti` Bridges -/

section FlowZeroHelpers

variable {I L J K : Type*} [Fintype J] [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- When pool outflow vanishes under nonnegative flows, every outgoing pool arc has zero flow. -/
theorem flowLJ_eq_zero_of_poolOutflow_eq_zero (N : Network I L J K) {y : N.Arc → ℝ}
    (hy : 0 ≤ y) {l : L} (hz : N.poolOutflow y l = 0) (j : J) : N.flowLJ y l j = 0 := by
  have hsum : ∑ r : J, N.flowLJ y l r = 0 := by simpa [Network.poolOutflow_def] using hz
  exact (sum_eq_zero_iff_of_nonneg fun r _ ↦ N.flowLJ_nonneg hy l r).1 hsum j (mem_univ j)

end FlowZeroHelpers

section LinearFlow

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Linear multicommodity network flow constraints `(mcf)` of the pooling problem: pool flow
conservation, input/pool/output node capacity bounds, and arc flow bounds `0 ≤ y e ≤ arcCap`. -/
def Network.IsLinearFlowFeasible (N : Network I L J K) (y : N.Arc → ℝ) : Prop :=
  (∀ l : L, N.poolInflow y l = N.poolOutflow y l) ∧
    (∀ i : I, N.inputOutflow y i ≤ N.nodeCap (.input i)) ∧
    (∀ l : L, N.poolOutflow y l ≤ N.nodeCap (.pool l)) ∧
    (∀ j : J, N.outputInflow y j ≤ N.nodeCap (.output j)) ∧
    (∀ e : N.Arc, 0 ≤ y e ∧ y e ≤ N.arcCap e.1)

theorem Network.isLinearFlowFeasible_def (N : Network I L J K) (y : N.Arc → ℝ) :
    N.IsLinearFlowFeasible y =
      ((∀ l : L, N.poolInflow y l = N.poolOutflow y l) ∧
        (∀ i : I, N.inputOutflow y i ≤ N.nodeCap (.input i)) ∧
        (∀ l : L, N.poolOutflow y l ≤ N.nodeCap (.pool l)) ∧
        (∀ j : J, N.outputInflow y j ≤ N.nodeCap (.output j)) ∧
        (∀ e : N.Arc, 0 ≤ y e ∧ y e ≤ N.arcCap e.1)) := rfl

@[simp, grind =] theorem Network.isLinearFlowFeasible_iff (N : Network I L J K) (y : N.Arc → ℝ) :
    N.IsLinearFlowFeasible y ↔
      (∀ l : L, N.poolInflow y l = N.poolOutflow y l) ∧
        (∀ i : I, N.inputOutflow y i ≤ N.nodeCap (.input i)) ∧
        (∀ l : L, N.poolOutflow y l ≤ N.nodeCap (.pool l)) ∧
        (∀ j : J, N.outputInflow y j ≤ N.nodeCap (.output j)) ∧
        (∀ e : N.Arc, 0 ≤ y e ∧ y e ≤ N.arcCap e.1) := Iff.rfl

namespace Network.IsLinearFlowFeasible

variable {N : Network I L J K} {y : N.Arc → ℝ}

theorem conserve (h : N.IsLinearFlowFeasible y) (l : L) : N.poolInflow y l = N.poolOutflow y l :=
  h.1 l
theorem inputOutflow_le (h : N.IsLinearFlowFeasible y) (i : I) :
    N.inputOutflow y i ≤ N.nodeCap (.input i) := h.2.1 i
theorem poolOutflow_le (h : N.IsLinearFlowFeasible y) (l : L) :
    N.poolOutflow y l ≤ N.nodeCap (.pool l) := h.2.2.1 l
theorem outputInflow_le (h : N.IsLinearFlowFeasible y) (j : J) :
    N.outputInflow y j ≤ N.nodeCap (.output j) := h.2.2.2.1 j
theorem arc_nonneg (h : N.IsLinearFlowFeasible y) (e : N.Arc) : 0 ≤ y e := (h.2.2.2.2 e).1
theorem nonneg (h : N.IsLinearFlowFeasible y) : 0 ≤ y := fun e ↦ h.arc_nonneg e
theorem le_arcCap (h : N.IsLinearFlowFeasible y) (e : N.Arc) : y e ≤ N.arcCap e.1 :=
  (h.2.2.2.2 e).2

/-- When pool outflow vanishes under linear feasibility, every incoming pool arc has zero flow. -/
theorem flowIL_eq_zero_of_poolOutflow_eq_zero (h : N.IsLinearFlowFeasible y) {l : L}
    (hz : N.poolOutflow y l = 0) (i : I) : N.flowIL y i l = 0 := by
  have hsum : ∑ s : I, N.flowIL y s l = 0 := by
    simpa [Network.poolInflow_def] using (h.conserve l).trans hz
  exact (sum_eq_zero_iff_of_nonneg fun s _ ↦ N.flowIL_nonneg h.nonneg s l).1 hsum i (mem_univ i)

/-- The zero flow is linearly feasible for every well-posed pooling network. -/
theorem zero (hN : N.IsWellPosed) : N.IsLinearFlowFeasible 0 :=
  ⟨fun l ↦ by simp, fun i ↦ by simpa using hN.nodeCap_nonneg (.input i),
    fun l ↦ by simpa using hN.nodeCap_nonneg (.pool l),
    fun j ↦ by simpa using hN.nodeCap_nonneg (.output j),
    fun e ↦ ⟨le_rfl, hN.arcCap_nonneg e.2⟩⟩

/-- Convert a linear feasible flow into a `TauCeti.SetFlow` between inputs and outputs. -/
noncomputable def toSetFlow (h : N.IsLinearFlowFeasible y) :
    TauCeti.SetFlow (V := Vertex I L J) (Q := N.Hom)
      (cap := fun _ _ (e : N.Hom _ _) ↦ N.arcCap e.1.1)
      (Finset.univ.image Vertex.input) (Finset.univ.image Vertex.output) where
  toFun := N.toAssignment y
  mem_Icc := ⟨N.toAssignment_nonneg h.nonneg, fun _ _ e ↦ h.le_arcCap e.1⟩
  conserve v hvI hvJ := by
    cases v with
    | input i => exact absurd (mem_image_of_mem _ (mem_univ i)) hvI
    | pool l => exact (N.poolInflow_eq_poolOutflow_iff_excessAt_eq_zero y l).1 (h.conserve l)
    | output j => exact absurd (mem_image_of_mem _ (mem_univ j)) hvJ
  excessAt_nonpos a ha := by
    obtain ⟨i, _, rfl⟩ := mem_image.1 ha
    rw [N.excessAt_input_eq]
    exact neg_nonpos.2 (N.inputOutflow_nonneg h.nonneg i)
  excessAt_nonneg b hb := by
    obtain ⟨j, _, rfl⟩ := mem_image.1 hb
    rw [N.excessAt_output_eq]
    exact N.outputInflow_nonneg h.nonneg j

end Network.IsLinearFlowFeasible

/-- Canonical `TauCeti.Network` induced by a well-posed pooling network via arc capacities. -/
noncomputable def Network.toTauCetiNetwork (N : Network I L J K) (hN : N.IsWellPosed) :
    TauCeti.Network ℝ (Vertex I L J) :=
  TauCeti.Network.ofCapacity N.Hom (fun _ _ e ↦ N.arcCap e.1.1) fun e ↦ hN.arcCap_nonneg e.1.2

/-- Upper bound on `N.objective y` over all linearly feasible flows of a pooling network. -/
theorem Network.bddAbove_objective_linearFlow (N : Network I L J K) :
    BddAbove (N.objective '' {y | N.IsLinearFlowFeasible y}) := by
  refine ⟨∑ e : N.Arc, |N.arcWeight e.1| * max (N.arcCap e.1) 0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [N.objective_def]
  refine sum_le_sum fun e _ ↦ ?_
  calc N.arcWeight e.1 * y e
      ≤ |N.arcWeight e.1| * y e := mul_le_mul_of_nonneg_right (le_abs_self _) (hy.arc_nonneg e)
    _ ≤ |N.arcWeight e.1| * max (N.arcCap e.1) 0 :=
        mul_le_mul_of_nonneg_left ((hy.le_arcCap e).trans (le_max_left _ _)) (abs_nonneg _)

/-- Smooth `Optimization.NonlinearProgram` representing the linear hard constraints `(mcf)`
together with the pooling objective `N.objective`. -/
noncomputable def mcfHardProgram (N : Network I L J K) :
    NonlinearProgram (N.Arc → ℝ) L (I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) where
  obj := N.objective
  eqCon := fun l y ↦ N.poolInflow y l - N.poolOutflow y l
  ineqCon := Sum.elim (fun i y ↦ N.nodeCap (.input i) - N.inputOutflow y i)
    (Sum.elim (fun l y ↦ N.nodeCap (.pool l) - N.poolOutflow y l)
      (Sum.elim (fun j y ↦ N.nodeCap (.output j) - N.outputInflow y j)
        (Sum.elim (fun e y ↦ y e) (fun e y ↦ N.arcCap e.1 - y e))))

theorem mcfHardProgram_obj (N : Network I L J K) : (mcfHardProgram N).obj = N.objective := rfl

@[simp, grind =] theorem mcfHardProgram_obj_apply (N : Network I L J K) (y : N.Arc → ℝ) :
    (mcfHardProgram N).obj y = N.objective y := rfl

@[simp, grind =] theorem mcfHardProgram_eqCon_apply (N : Network I L J K) (l : L)
    (y : N.Arc → ℝ) :
    (mcfHardProgram N).eqCon l y = N.poolInflow y l - N.poolOutflow y l := rfl

@[simp, grind =] theorem mcfHardProgram_ineqCon_inl (N : Network I L J K) (i : I)
    (y : N.Arc → ℝ) :
    (mcfHardProgram N).ineqCon (.inl i) y = N.nodeCap (.input i) - N.inputOutflow y i := rfl

@[simp, grind =] theorem mcfHardProgram_ineqCon_inr_inl (N : Network I L J K) (l : L)
    (y : N.Arc → ℝ) :
    (mcfHardProgram N).ineqCon (.inr (.inl l)) y = N.nodeCap (.pool l) - N.poolOutflow y l := rfl

@[simp, grind =] theorem mcfHardProgram_ineqCon_inr_inr_inl (N : Network I L J K) (j : J)
    (y : N.Arc → ℝ) :
    (mcfHardProgram N).ineqCon (.inr (.inr (.inl j))) y =
      N.nodeCap (.output j) - N.outputInflow y j := rfl

@[simp, grind =] theorem mcfHardProgram_ineqCon_inr_inr_inr_inl (N : Network I L J K)
    (e : N.Arc) (y : N.Arc → ℝ) :
    (mcfHardProgram N).ineqCon (.inr (.inr (.inr (.inl e)))) y = y e := rfl

@[simp, grind =] theorem mcfHardProgram_ineqCon_inr_inr_inr_inr (N : Network I L J K)
    (e : N.Arc) (y : N.Arc → ℝ) :
    (mcfHardProgram N).ineqCon (.inr (.inr (.inr (.inr e)))) y = N.arcCap e.1 - y e := rfl

@[grind =] theorem isFeasible_mcfHardProgram_iff (N : Network I L J K) (y : N.Arc → ℝ) :
    (mcfHardProgram N).IsFeasible y ↔ N.IsLinearFlowFeasible y := by
  simp only [NonlinearProgram.isFeasible_iff, mcfHardProgram, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, sub_eq_zero, sub_nonneg, Network.isLinearFlowFeasible_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, fun e ↦ ⟨h5 e, h6 e⟩⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun e ↦ (h5 e).1, fun e ↦ (h5 e).2⟩⟩

/-- Every constraint and the objective of `mcfHardProgram N` are `C^∞` on `N.Arc → ℝ`. -/
theorem contDiff_mcfHardProgram (N : Network I L J K) :
    ContDiff ℝ ⊤ (mcfHardProgram N).obj ∧
      (∀ l, ContDiff ℝ ⊤ ((mcfHardProgram N).eqCon l)) ∧
      (∀ c, ContDiff ℝ ⊤ ((mcfHardProgram N).ineqCon c)) := by
  refine ⟨N.contDiff_objective, fun l ↦ (N.contDiff_poolInflow l).sub (N.contDiff_poolOutflow l),
    ?_⟩
  rintro (i | l | j | e | e)
  · exact contDiff_const.sub (N.contDiff_inputOutflow i)
  · exact contDiff_const.sub (N.contDiff_poolOutflow l)
  · exact contDiff_const.sub (N.contDiff_outputInflow j)
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) e).contDiff
  · exact contDiff_const.sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) e).contDiff

end LinearFlow

/-! ### 2. P-Formulations `(P)` (Full and Reduced) and Smooth NLP Bridge -/

section PFormulation

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Full P-formulation `(P)` feasibility predicate with pool qualities `αL : L → K → ℝ` and
output qualities `αJ : J → K → ℝ`, matching `\eqref{cons:flow-conservation}`–
`\eqref{cons:capacity-arc}`. -/
def Network.IsPFullFeasible (N : Network I L J K) (y : N.Arc → ℝ)
    (αL : L → K → ℝ) (αJ : J → K → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l = αL l k * N.poolOutflow y l) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, αL l k * N.flowLJ y l j = αJ j k * N.outputInflow y j) ∧
    (∀ j k, N.outputMinQuality j k ≤ αJ j k ∧ αJ j k ≤ N.outputMaxQuality j k)

theorem Network.isPFullFeasible_def (N : Network I L J K) (y : N.Arc → ℝ)
    (αL : L → K → ℝ) (αJ : J → K → ℝ) :
    N.IsPFullFeasible y αL αJ =
      (N.IsLinearFlowFeasible y ∧
        (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l = αL l k * N.poolOutflow y l) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, αL l k * N.flowLJ y l j = αJ j k * N.outputInflow y j) ∧
        (∀ j k, N.outputMinQuality j k ≤ αJ j k ∧ αJ j k ≤ N.outputMaxQuality j k)) := rfl

@[simp, grind =] theorem Network.isPFullFeasible_iff (N : Network I L J K) (y : N.Arc → ℝ)
    (αL : L → K → ℝ) (αJ : J → K → ℝ) :
    N.IsPFullFeasible y αL αJ ↔
      N.IsLinearFlowFeasible y ∧
        (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l = αL l k * N.poolOutflow y l) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, αL l k * N.flowLJ y l j = αJ j k * N.outputInflow y j) ∧
        (∀ j k, N.outputMinQuality j k ≤ αJ j k ∧ αJ j k ≤ N.outputMaxQuality j k) := Iff.rfl

/-- Reduced P-formulation `(P)` feasibility predicate with output quality variables `αJ`
eliminated into `\eqref{cons:material-balance-j-lb}` and `\eqref{cons:material-balance-j-ub}`. -/
def Network.IsPFeasible (N : Network I L J K) (y : N.Arc → ℝ) (αL : L → K → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l = αL l k * N.poolOutflow y l) ∧
    (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
        ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, αL l k * N.flowLJ y l j) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, αL l k * N.flowLJ y l j ≤ N.outputMaxQuality j k * N.outputInflow y j)

theorem Network.isPFeasible_def (N : Network I L J K) (y : N.Arc → ℝ) (αL : L → K → ℝ) :
    N.IsPFeasible y αL =
      (N.IsLinearFlowFeasible y ∧
        (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l = αL l k * N.poolOutflow y l) ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
            ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, αL l k * N.flowLJ y l j) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, αL l k * N.flowLJ y l j ≤ N.outputMaxQuality j k * N.outputInflow y j)) :=
  rfl

@[simp, grind =] theorem Network.isPFeasible_iff (N : Network I L J K) (y : N.Arc → ℝ)
    (αL : L → K → ℝ) :
    N.IsPFeasible y αL ↔
      N.IsLinearFlowFeasible y ∧
        (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l = αL l k * N.poolOutflow y l) ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
            ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, αL l k * N.flowLJ y l j) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, αL l k * N.flowLJ y l j ≤ N.outputMaxQuality j k * N.outputInflow y j) :=
  Iff.rfl

/-- Projecting output quality variables `αJ` out of full `(P)` yields reduced `(P)`. -/
theorem Network.IsPFullFeasible.to_isPFeasible {N : Network I L J K} {y : N.Arc → ℝ}
    {αL : L → K → ℝ} {αJ : J → K → ℝ} (h : N.IsPFullFeasible y αL αJ) :
    N.IsPFeasible y αL := by
  refine ⟨h.1, h.2.1, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · rw [h.2.2.1 j k]
    exact mul_le_mul_of_nonneg_right (h.2.2.2 j k).1 (N.outputInflow_nonneg h.1.nonneg j)
  · rw [h.2.2.1 j k]
    exact mul_le_mul_of_nonneg_right (h.2.2.2 j k).2 (N.outputInflow_nonneg h.1.nonneg j)

/-- Lifting a reduced `(P)` feasible solution `(y, αL)` back to full `(P)` when
`λ^{\min}_{jk} ≤ λ^{\max}_{jk}` for all `j, k`. -/
theorem Network.IsPFeasible.exists_isPFullFeasible {N : Network I L J K} {y : N.Arc → ℝ}
    {αL : L → K → ℝ} (h : N.IsPFeasible y αL)
    (hbounds : ∀ j k, N.outputMinQuality j k ≤ N.outputMaxQuality j k) :
    ∃ αJ : J → K → ℝ, N.IsPFullFeasible y αL αJ := by
  classical
  let αJ : J → K → ℝ := fun j k ↦
    if 0 < N.outputInflow y j then
      (∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, αL l k * N.flowLJ y l j) / N.outputInflow y j
    else N.outputMinQuality j k
  refine ⟨αJ, h.1, h.2.1, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · by_cases hj : 0 < N.outputInflow y j
    · simp only [αJ, ite_eq_left hj, div_mul_cancel₀ _ hj.ne']
    · have h0 : N.outputInflow y j = 0 :=
        le_antisymm (not_lt.1 hj) (N.outputInflow_nonneg h.1.nonneg j)
      have hij : ∀ i : I, N.flowIJ y i j = 0 := fun i ↦ by
        have hsum : ∑ i' : I, N.flowIJ y i' j + ∑ l : L, N.flowLJ y l j = 0 := by
          simpa [Network.outputInflow_def] using h0
        have hsumIJ : ∑ i' : I, N.flowIJ y i' j = 0 := by
          linarith [Finset.sum_nonneg (s := (Finset.univ : Finset I))
              fun i' _ ↦ N.flowIJ_nonneg h.1.nonneg i' j,
            Finset.sum_nonneg (s := (Finset.univ : Finset L))
              fun l _ ↦ N.flowLJ_nonneg h.1.nonneg l j]
        exact (sum_eq_zero_iff_of_nonneg fun i' _ ↦ N.flowIJ_nonneg h.1.nonneg i' j).1
          hsumIJ i (mem_univ i)
      have hlj : ∀ l : L, N.flowLJ y l j = 0 := fun l ↦ by
        have hsum : ∑ i : I, N.flowIJ y i j + ∑ l' : L, N.flowLJ y l' j = 0 := by
          simpa [Network.outputInflow_def] using h0
        have hsumLJ : ∑ l' : L, N.flowLJ y l' j = 0 := by
          linarith [Finset.sum_nonneg (s := (Finset.univ : Finset I))
              fun i _ ↦ N.flowIJ_nonneg h.1.nonneg i j,
            Finset.sum_nonneg (s := (Finset.univ : Finset L))
              fun l' _ ↦ N.flowLJ_nonneg h.1.nonneg l' j]
        exact (sum_eq_zero_iff_of_nonneg fun l' _ ↦ N.flowLJ_nonneg h.1.nonneg l' j).1
          hsumLJ l (mem_univ l)
      simp [h0, hij, hlj]
  · by_cases hj : 0 < N.outputInflow y j
    · simp only [αJ, ite_eq_left hj]
      exact ⟨(le_div_iff₀ hj).2 (h.2.2.1 j k), (div_le_iff₀ hj).2 (h.2.2.2 j k)⟩
    · simp only [αJ, ite_eq_right hj]; exact ⟨le_rfl, hbounds j k⟩

/-- Equivalence between reduced `(P)` feasibility and existence of output qualities `αJ` making
full `(P)` feasible when `λ^{\min}_{jk} ≤ λ^{\max}_{jk}`. -/
theorem Network.isPFeasible_iff_exists_isPFullFeasible {N : Network I L J K} {y : N.Arc → ℝ}
    {αL : L → K → ℝ} (hbounds : ∀ j k, N.outputMinQuality j k ≤ N.outputMaxQuality j k) :
    N.IsPFeasible y αL ↔ ∃ αJ : J → K → ℝ, N.IsPFullFeasible y αL αJ :=
  ⟨fun h ↦ h.exists_isPFullFeasible hbounds, fun ⟨_, h⟩ ↦ h.to_isPFeasible⟩

/-- Smooth hard-constraint NLP on `(y, αL)` for `(P)`: `(mcf)` constraints plus pool material
balance `\eqref{cons:material-balance-ell}`. -/
noncomputable def pHardProgram (N : Network I L J K) :
    NonlinearProgram ((N.Arc → ℝ) × (L → K → ℝ)) (L ⊕ (L × K))
      (I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) where
  obj := fun z ↦ N.objective z.1
  eqCon := Sum.elim (fun l z ↦ (mcfHardProgram N).eqCon l z.1)
    (fun lk z ↦ (∑ i : I, N.inputQuality i lk.2 * N.flowIL z.1 i lk.1) -
      z.2 lk.1 lk.2 * N.poolOutflow z.1 lk.1)
  ineqCon := fun c z ↦ (mcfHardProgram N).ineqCon c z.1

/-- Lower and upper output quality balance inequalities `(9)` and `(10)` on `(y, αL)`, written in
`0 ≤ g` convention for `toNLP_P` and `(P^p)`. -/
noncomputable def pOutputBalanceIneq (N : Network I L J K) :
    (J × K) ⊕ (J × K) → ((N.Arc → ℝ) × (L → K → ℝ)) → ℝ :=
  Sum.elim
    (fun jk z ↦ (∑ i : I, N.inputQuality i jk.2 * N.flowIJ z.1 i jk.1 +
        ∑ l : L, z.2 l jk.2 * N.flowLJ z.1 l jk.1) -
      N.outputMinQuality jk.1 jk.2 * N.outputInflow z.1 jk.1)
    (fun jk z ↦ N.outputMaxQuality jk.1 jk.2 * N.outputInflow z.1 jk.1 -
      (∑ i : I, N.inputQuality i jk.2 * N.flowIJ z.1 i jk.1 +
        ∑ l : L, z.2 l jk.2 * N.flowLJ z.1 l jk.1))

/-- Smooth `Optimization.NonlinearProgram` representing reduced `(P)` as
`(pHardProgram N).combine Empty.elim (pOutputBalanceIneq N)`. -/
noncomputable def toNLP_P (N : Network I L J K) :
    NonlinearProgram ((N.Arc → ℝ) × (L → K → ℝ)) ((L ⊕ (L × K)) ⊕ Empty)
      ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K))) :=
  (pHardProgram N).combine Empty.elim (pOutputBalanceIneq N)

theorem toNLP_P_obj (N : Network I L J K) (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    (toNLP_P N).obj z = N.objective z.1 := rfl

@[grind =] theorem isFeasible_toNLP_P_iff (N : Network I L J K)
    (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    (toNLP_P N).IsFeasible z ↔ N.IsPFeasible z.1 z.2 := by
  simp only [toNLP_P, NonlinearProgram.isFeasible_iff, pHardProgram, pOutputBalanceIneq,
    NonlinearProgram.combine_eqCon, NonlinearProgram.combine_ineqCon]
  constructor
  · rintro ⟨heq, hineq⟩
    have hmcf : N.IsLinearFlowFeasible z.1 := (isFeasible_mcfHardProgram_iff N z.1).1
      ⟨fun l ↦ heq (Sum.inl (Sum.inl l)), fun c ↦ hineq (Sum.inl c)⟩
    refine ⟨hmcf, fun l k ↦ sub_eq_zero.1 (heq (Sum.inl (Sum.inr (l, k)))),
      fun j k ↦ sub_nonneg.1 (hineq (Sum.inr (Sum.inl (j, k)))),
      fun j k ↦ sub_nonneg.1 (hineq (Sum.inr (Sum.inr (j, k))))⟩
  · intro h
    have hmcf := (isFeasible_mcfHardProgram_iff N z.1).2 h.1
    refine ⟨fun i ↦ match i with
        | Sum.inl (Sum.inl l) => hmcf.1 l
        | Sum.inl (Sum.inr (l, k)) => sub_eq_zero.2 (h.2.1 l k)
        | Sum.inr e => e.elim,
      fun j ↦ match j with
        | Sum.inl c => hmcf.2 c
        | Sum.inr (Sum.inl (j, k)) => sub_nonneg.2 (h.2.2.1 j k)
        | Sum.inr (Sum.inr (j, k)) => sub_nonneg.2 (h.2.2.2 j k)⟩

@[simp, grind =] theorem pHardProgram_obj_apply (N : Network I L J K)
    (z : (N.Arc → ℝ) × (L → K → ℝ)) : (pHardProgram N).obj z = N.objective z.1 := rfl

@[simp, grind =] theorem pHardProgram_eqCon_inl (N : Network I L J K) (l : L)
    (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    (pHardProgram N).eqCon (.inl l) z = (mcfHardProgram N).eqCon l z.1 := rfl

@[simp, grind =] theorem pHardProgram_eqCon_inr (N : Network I L J K) (lk : L × K)
    (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    (pHardProgram N).eqCon (.inr lk) z =
      (∑ i : I, N.inputQuality i lk.2 * N.flowIL z.1 i lk.1) -
        z.2 lk.1 lk.2 * N.poolOutflow z.1 lk.1 := rfl

@[simp, grind =] theorem pHardProgram_ineqCon_apply (N : Network I L J K)
    (c : I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    (pHardProgram N).ineqCon c z = (mcfHardProgram N).ineqCon c z.1 := rfl

@[simp, grind =] theorem toNLP_P_obj_apply (N : Network I L J K)
    (z : (N.Arc → ℝ) × (L → K → ℝ)) : (toNLP_P N).obj z = N.objective z.1 := rfl

@[simp, grind =] theorem toNLP_P_eqCon_inl (N : Network I L J K) (i : L ⊕ (L × K))
    (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    (toNLP_P N).eqCon (.inl i) z = (pHardProgram N).eqCon i z := rfl

@[simp, grind =] theorem toNLP_P_ineqCon_inl (N : Network I L J K)
    (c : I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    (toNLP_P N).ineqCon (.inl c) z = (pHardProgram N).ineqCon c z := rfl

@[simp, grind =] theorem toNLP_P_ineqCon_inr (N : Network I L J K) (p : (J × K) ⊕ (J × K))
    (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    (toNLP_P N).ineqCon (.inr p) z = pOutputBalanceIneq N p z := rfl

section PContDiff

variable [Fintype K]

omit [DecidableEq L] in
private theorem contDiff_pAlphaProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : L) (k : K) : ContDiff ℝ ⊤ (fun z : E × (L → K → ℝ) ↦ z.2 l k) := by
  let pL : (E × (L → K → ℝ)) →L[ℝ] (L → K → ℝ) := ContinuousLinearMap.snd ℝ E (L → K → ℝ)
  let p1 : (L → K → ℝ) →L[ℝ] (K → ℝ) := ContinuousLinearMap.proj l
  let p2 : (K → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  exact ((p2.comp p1).comp pL).contDiff

/-- Every objective and constraint function of `pHardProgram N` and `pOutputBalanceIneq N` is
`C^∞` on `(N.Arc → ℝ) × (L → K → ℝ)`. -/
theorem contDiff_pHardProgram_and_outputBalance (N : Network I L J K) :
    ContDiff ℝ ⊤ (pHardProgram N).obj ∧
      (∀ i, ContDiff ℝ ⊤ ((pHardProgram N).eqCon i)) ∧
      (∀ j, ContDiff ℝ ⊤ ((pHardProgram N).ineqCon j)) ∧
      (∀ p, ContDiff ℝ ⊤ (pOutputBalanceIneq N p)) := by
  have hfst : ContDiff ℝ ⊤ (Prod.fst : (N.Arc → ℝ) × (L → K → ℝ) → N.Arc → ℝ) :=
    (ContinuousLinearMap.fst ℝ (N.Arc → ℝ) (L → K → ℝ)).contDiff
  obtain ⟨hmObj, hmEq, hmIneq⟩ := contDiff_mcfHardProgram N
  refine ⟨hmObj.comp hfst, ?_, fun c ↦ (hmIneq c).comp hfst, ?_⟩
  · rintro (l | ⟨l, k⟩)
    · exact (hmEq l).comp hfst
    · refine (ContDiff.sum fun i _ ↦ contDiff_const.mul ((N.contDiff_flowIL i l).comp hfst)).sub
        ((contDiff_pAlphaProj (E := N.Arc → ℝ) l k).mul ((N.contDiff_poolOutflow l).comp hfst))
  · rintro (⟨j, k⟩ | ⟨j, k⟩)
    · refine ((ContDiff.sum fun i _ ↦ contDiff_const.mul ((N.contDiff_flowIJ i j).comp hfst)).add
          (ContDiff.sum fun l _ ↦
            (contDiff_pAlphaProj (E := N.Arc → ℝ) l k).mul
              ((N.contDiff_flowLJ l j).comp hfst))).sub
        (contDiff_const.mul ((N.contDiff_outputInflow j).comp hfst))
    · refine (contDiff_const.mul ((N.contDiff_outputInflow j).comp hfst)).sub
        ((ContDiff.sum fun i _ ↦ contDiff_const.mul ((N.contDiff_flowIJ i j).comp hfst)).add
          (ContDiff.sum fun l _ ↦
            (contDiff_pAlphaProj (E := N.Arc → ℝ) l k).mul
              ((N.contDiff_flowLJ l j).comp hfst)))

/-- The objective and all constraints of `toNLP_P N` are `C^∞` everywhere. -/
theorem contDiff_toNLP_P (N : Network I L J K) :
    ContDiff ℝ ⊤ (toNLP_P N).obj ∧
      (∀ i, ContDiff ℝ ⊤ ((toNLP_P N).eqCon i)) ∧
      (∀ j, ContDiff ℝ ⊤ ((toNLP_P N).ineqCon j)) := by
  obtain ⟨hO, hE, hI, hB⟩ := contDiff_pHardProgram_and_outputBalance N
  refine ⟨hO, fun i ↦ match i with | Sum.inl i => hE i | Sum.inr i => i.elim,
    fun j ↦ match j with | Sum.inl j => hI j | Sum.inr j => hB j⟩

end PContDiff

end PFormulation

section POutputBalanceAPI

variable {I L J K : Type*} [Fintype I] [Fintype L]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

@[simp, grind =] theorem pOutputBalanceIneq_inl (N : Network I L J K) (jk : J × K)
    (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    pOutputBalanceIneq N (.inl jk) z =
      (∑ i : I, N.inputQuality i jk.2 * N.flowIJ z.1 i jk.1 +
          ∑ l : L, z.2 l jk.2 * N.flowLJ z.1 l jk.1) -
        N.outputMinQuality jk.1 jk.2 * N.outputInflow z.1 jk.1 := rfl

@[simp, grind =] theorem pOutputBalanceIneq_inr (N : Network I L J K) (jk : J × K)
    (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    pOutputBalanceIneq N (.inr jk) z =
      N.outputMaxQuality jk.1 jk.2 * N.outputInflow z.1 jk.1 -
        (∑ i : I, N.inputQuality i jk.2 * N.flowIJ z.1 i jk.1 +
          ∑ l : L, z.2 l jk.2 * N.flowLJ z.1 l jk.1) := rfl

end POutputBalanceAPI

/-! ### 3. Pure-Flow Formulation `(F)` and Equivalence with `(P)` -/

section PoolQualityDef

variable {I L J K : Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Induced pool attribute quality `q_{ℓk}(y)` from `\eqref{def:quality}`: weighted average of
incoming input qualities when `0 < poolOutflow y l`, and `0` otherwise. -/
noncomputable def Network.poolQuality (N : Network I L J K) (y : N.Arc → ℝ) (l : L) (k : K) : ℝ :=
  if 0 < N.poolOutflow y l then
    (∑ i : I, N.inputQuality i k * N.flowIL y i l) / N.poolOutflow y l
  else 0

theorem Network.poolQuality_def (N : Network I L J K) (y : N.Arc → ℝ) (l : L) (k : K) :
    N.poolQuality y l k = if 0 < N.poolOutflow y l then
      (∑ i : I, N.inputQuality i k * N.flowIL y i l) / N.poolOutflow y l else 0 := rfl

@[simp] theorem Network.poolQuality_of_pos (N : Network I L J K) {y : N.Arc → ℝ} {l : L}
    (h : 0 < N.poolOutflow y l) (k : K) :
    N.poolQuality y l k = (∑ i : I, N.inputQuality i k * N.flowIL y i l) / N.poolOutflow y l :=
  ite_eq_left h

@[simp] theorem Network.poolQuality_of_not_pos (N : Network I L J K) {y : N.Arc → ℝ} {l : L}
    (h : ¬ 0 < N.poolOutflow y l) (k : K) : N.poolQuality y l k = 0 := ite_eq_right h

end PoolQualityDef

section FFormulation

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Material balance at pool `l` holds automatically for `N.poolQuality y` under linear
feasibility. -/
theorem Network.poolQuality_mul_poolOutflow {N : Network I L J K} {y : N.Arc → ℝ}
    (h : N.IsLinearFlowFeasible y) (l : L) (k : K) :
    N.poolQuality y l k * N.poolOutflow y l = ∑ i : I, N.inputQuality i k * N.flowIL y i l := by
  by_cases hp : 0 < N.poolOutflow y l
  · rw [N.poolQuality_of_pos hp k, div_mul_cancel₀ _ hp.ne']
  · have hz : N.poolOutflow y l = 0 :=
      le_antisymm (not_lt.1 hp) (N.poolOutflow_nonneg h.nonneg l)
    rw [hz, mul_zero, sum_eq_zero fun i _ ↦ ?_]
    rw [h.flowIL_eq_zero_of_poolOutflow_eq_zero hz i, mul_zero]

/-- On every linearly feasible flow, any quality matrix `αL` satisfying `(P)`'s pool material
balance agrees with `N.poolQuality y` on all outgoing arcs `flowLJ y l j`. -/
theorem Network.IsPFeasible.alpha_mul_flowLJ_eq_poolQuality_mul_flowLJ {N : Network I L J K}
    {y : N.Arc → ℝ} {αL : L → K → ℝ} (h : N.IsPFeasible y αL) (l : L) (j : J) (k : K) :
    αL l k * N.flowLJ y l j = N.poolQuality y l k * N.flowLJ y l j := by
  by_cases hp : 0 < N.poolOutflow y l
  · have hα : αL l k = N.poolQuality y l k := by
      rw [N.poolQuality_of_pos hp k, eq_div_iff hp.ne']; exact (h.2.1 l k).symm
    rw [hα]
  · have hz : N.poolOutflow y l = 0 :=
      le_antisymm (not_lt.1 hp) (N.poolOutflow_nonneg h.1.nonneg l)
    rw [flowLJ_eq_zero_of_poolOutflow_eq_zero N h.1.nonneg hz j, mul_zero, mul_zero]

/-- Pure-flow NLP formulation `(F)` feasibility predicate, eliminating
both `αL` and `αJ` via `q_{ℓk}(y)`. -/
def Network.IsFFeasible (N : Network I L J K) (y : N.Arc → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
        ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
          ∑ l : L, N.poolQuality y l k * N.flowLJ y l j) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, N.poolQuality y l k * N.flowLJ y l j ≤
      N.outputMaxQuality j k * N.outputInflow y j)

theorem Network.isFFeasible_def (N : Network I L J K) (y : N.Arc → ℝ) :
    N.IsFFeasible y =
      (N.IsLinearFlowFeasible y ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
            ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
              ∑ l : L, N.poolQuality y l k * N.flowLJ y l j) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, N.poolQuality y l k * N.flowLJ y l j ≤
          N.outputMaxQuality j k * N.outputInflow y j)) := rfl

@[simp, grind =] theorem Network.isFFeasible_iff (N : Network I L J K) (y : N.Arc → ℝ) :
    N.IsFFeasible y ↔
      N.IsLinearFlowFeasible y ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
            ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
              ∑ l : L, N.poolQuality y l k * N.flowLJ y l j) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, N.poolQuality y l k * N.flowLJ y l j ≤
          N.outputMaxQuality j k * N.outputInflow y j) := Iff.rfl

/-- Penalized output quality inequalities `(17)` and `(18)` on `y : N.Arc → ℝ` in `(F)`. -/
noncomputable def fOutputBalanceIneq (N : Network I L J K) :
    (J × K) ⊕ (J × K) → (N.Arc → ℝ) → ℝ :=
  Sum.elim
    (fun jk y ↦ (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
        ∑ l : L, N.poolQuality y l jk.2 * N.flowLJ y l jk.1) -
      N.outputMinQuality jk.1 jk.2 * N.outputInflow y jk.1)
    (fun jk y ↦ N.outputMaxQuality jk.1 jk.2 * N.outputInflow y jk.1 -
      (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
        ∑ l : L, N.poolQuality y l jk.2 * N.flowLJ y l jk.1))

/-- `Optimization.NonlinearProgram` realizing `(F)` on `N.Arc → ℝ` as
`(mcfHardProgram N).combine Empty.elim (fOutputBalanceIneq N)`. -/
noncomputable def toNLP_F (N : Network I L J K) :
    NonlinearProgram (N.Arc → ℝ) (L ⊕ Empty)
      ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K))) :=
  (mcfHardProgram N).combine Empty.elim (fOutputBalanceIneq N)

theorem toNLP_F_obj (N : Network I L J K) (y : N.Arc → ℝ) :
    (toNLP_F N).obj y = N.objective y := rfl

@[grind =] theorem isFeasible_toNLP_F_iff (N : Network I L J K) (y : N.Arc → ℝ) :
    (toNLP_F N).IsFeasible y ↔ N.IsFFeasible y := by
  simp only [toNLP_F, NonlinearProgram.isFeasible_combine_iff, isFeasible_mcfHardProgram_iff,
    fOutputBalanceIneq, Network.isFFeasible_iff]
  constructor
  · rintro ⟨hmcf, _, hbal⟩
    exact ⟨hmcf, fun j k ↦ sub_nonneg.1 (hbal (Sum.inl (j, k))),
      fun j k ↦ sub_nonneg.1 (hbal (Sum.inr (j, k)))⟩
  · intro h
    exact ⟨h.1, isEmptyElim, fun p ↦ match p with
      | Sum.inl (j, k) => sub_nonneg.2 (h.2.1 j k)
      | Sum.inr (j, k) => sub_nonneg.2 (h.2.2 j k)⟩

/-- Every feasible solution `(y, αL)` of reduced `(P)` yields a feasible flow `y` of `(F)`. -/
theorem Network.IsPFeasible.to_isFFeasible {N : Network I L J K} {y : N.Arc → ℝ}
    {αL : L → K → ℝ} (h : N.IsPFeasible y αL) : N.IsFFeasible y := by
  refine ⟨h.1, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · have hsum : ∑ l : L, N.poolQuality y l k * N.flowLJ y l j =
        ∑ l : L, αL l k * N.flowLJ y l j :=
      sum_congr rfl fun l _ ↦ (h.alpha_mul_flowLJ_eq_poolQuality_mul_flowLJ l j k).symm
    rw [hsum]; exact h.2.2.1 j k
  · have hsum : ∑ l : L, N.poolQuality y l k * N.flowLJ y l j =
        ∑ l : L, αL l k * N.flowLJ y l j :=
      sum_congr rfl fun l _ ↦ (h.alpha_mul_flowLJ_eq_poolQuality_mul_flowLJ l j k).symm
    rw [hsum]; exact h.2.2.2 j k

/-- Every feasible flow `y` of `(F)` lifts to a feasible solution `(y, N.poolQuality y)` of
reduced `(P)`. -/
theorem Network.IsFFeasible.to_isPFeasible {N : Network I L J K} {y : N.Arc → ℝ}
    (h : N.IsFFeasible y) : N.IsPFeasible y (N.poolQuality y) :=
  ⟨h.1, fun l k ↦ (N.poolQuality_mul_poolOutflow h.1 l k).symm, h.2.1, h.2.2⟩

/-- Projection equivalence between `(F)` and reduced `(P)`. -/
theorem Network.isFFeasible_iff_exists_isPFeasible (N : Network I L J K) (y : N.Arc → ℝ) :
    N.IsFFeasible y ↔ ∃ αL : L → K → ℝ, N.IsPFeasible y αL :=
  ⟨fun h ↦ ⟨N.poolQuality y, h.to_isPFeasible⟩, fun ⟨_, h⟩ ↦ h.to_isFFeasible⟩

/-- Projection equivalence between `(F)` and full `(P)` when output bounds satisfy
`λ^{\min}_{jk} ≤ λ^{\max}_{jk}`. -/
theorem Network.isFFeasible_iff_exists_isPFullFeasible (N : Network I L J K) (y : N.Arc → ℝ)
    (hbounds : ∀ j k, N.outputMinQuality j k ≤ N.outputMaxQuality j k) :
    N.IsFFeasible y ↔ ∃ (αL : L → K → ℝ) (αJ : J → K → ℝ), N.IsPFullFeasible y αL αJ := by
  rw [N.isFFeasible_iff_exists_isPFeasible]
  exact ⟨fun ⟨αL, h⟩ ↦ let ⟨αJ, hfull⟩ := h.exists_isPFullFeasible hbounds; ⟨αL, αJ, hfull⟩,
    fun ⟨αL, _, hfull⟩ ↦ ⟨αL, hfull.to_isPFeasible⟩⟩

/-- Every `(F)`-feasible flow is feasible for the `(mcf)` relaxation, with objective bounded by the
`(mcf)` supremum. -/
theorem Network.sSup_fObjective_le_sSup_mcf (N : Network I L J K)
    (hne : ∃ y, N.IsFFeasible y) :
    sSup {v | ∃ y, N.IsFFeasible y ∧ N.objective y = v} ≤
      sSup {v | ∃ y, N.IsLinearFlowFeasible y ∧ N.objective y = v} := by
  obtain ⟨y₀, hy₀⟩ := hne
  exact csSup_le ⟨N.objective y₀, y₀, hy₀, rfl⟩ fun v ⟨y, hy, hv⟩ ↦
    hv ▸ le_csSup (N.bddAbove_objective_linearFlow) ⟨y, hy.1, rfl⟩

/-- `(P)` and `(F)` have the exact same global optimal objective value (`sSup`). -/
theorem Network.sSup_fObjective_eq_sSup_pObjective (N : Network I L J K) :
    sSup {v | ∃ y, N.IsFFeasible y ∧ N.objective y = v} =
      sSup {v | ∃ y αL, N.IsPFeasible y αL ∧ N.objective y = v} := by
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, N.isFFeasible_iff_exists_isPFeasible]
  exact ⟨fun ⟨y, ⟨αL, h⟩, hv⟩ ↦ ⟨y, αL, h, hv⟩,
    fun ⟨y, αL, h, hv⟩ ↦ ⟨y, ⟨αL, h⟩, hv⟩⟩

/-- Global maximizer correspondence between `(F)` and `(P)`. -/
theorem Network.isMaxOn_f_iff_isMaxOn_p (N : Network I L J K) (y : N.Arc → ℝ) :
    IsMaxOn N.objective {z | N.IsFFeasible z} y ↔
      ∃ αL, IsMaxOn (fun z : (N.Arc → ℝ) × (L → K → ℝ) ↦ N.objective z.1)
        {z | N.IsPFeasible z.1 z.2} (y, αL) := by
  constructor
  · intro hy
    refine ⟨N.poolQuality y, fun ⟨z, β⟩ hz ↦ @hy z hz.to_isFFeasible⟩
  · rintro ⟨αL, hz⟩ w hw
    exact @hz (w, N.poolQuality w) hw.to_isPFeasible

/-- Global maximality in `(F)` transfers to `(y, N.poolQuality y)` in `(P)` (and conversely). -/
theorem Network.isMaxOn_p_poolQuality_iff (N : Network I L J K) (y : N.Arc → ℝ) :
    IsMaxOn (fun z : (N.Arc → ℝ) × (L → K → ℝ) ↦ N.objective z.1)
        {z | N.IsPFeasible z.1 z.2} (y, N.poolQuality y) ↔
      IsMaxOn N.objective {z | N.IsFFeasible z} y :=
  ⟨fun h w hw ↦ @h (w, N.poolQuality w) hw.to_isPFeasible,
    fun h ⟨w, _⟩ hw ↦ @h w hw.to_isFFeasible⟩

end FFormulation

/-! ### 4. Penalty Formulations `(F^p)` and `(P^p)` and Exact Penalty Theorems -/

section PenaltyObj

variable {I L J K : Type*} [Fintype J] [Fintype K]

/-- Objective of the penalized pure-flow formulation `(F^p)`. -/
noncomputable def fpObjective (N : Network I L J K) (μ ν : J → K → ℝ)
    (y : N.Arc → ℝ) (sMin sMax : J → K → ℝ) : ℝ :=
  N.objective y - ∑ j : J, ∑ k : K, (μ j k * sMin j k + ν j k * sMax j k)

theorem fpObjective_def (N : Network I L J K) (μ ν : J → K → ℝ)
    (y : N.Arc → ℝ) (sMin sMax : J → K → ℝ) :
    fpObjective N μ ν y sMin sMax =
      N.objective y - ∑ j : J, ∑ k : K, (μ j k * sMin j k + ν j k * sMax j k) := rfl

@[simp, grind =] theorem fpObjective_zero (N : Network I L J K) (μ ν : J → K → ℝ)
    (y : N.Arc → ℝ) : fpObjective N μ ν y 0 0 = N.objective y := by
  simp [fpObjective_def]

end PenaltyObj

section PenaltyFeasibility

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Feasibility predicate of `(F^p)`. -/
def Network.IsFPenaltyFeasible (N : Network I L J K) (y : N.Arc → ℝ)
    (sMin sMax : J → K → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ j k, 0 ≤ sMin j k ∧ 0 ≤ sMax j k) ∧
    (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
        ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
          ∑ l : L, N.poolQuality y l k * N.flowLJ y l j + sMin j k) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, N.poolQuality y l k * N.flowLJ y l j - sMax j k ≤
      N.outputMaxQuality j k * N.outputInflow y j)

theorem Network.isFPenaltyFeasible_def (N : Network I L J K) (y : N.Arc → ℝ)
    (sMin sMax : J → K → ℝ) :
    N.IsFPenaltyFeasible y sMin sMax =
      (N.IsLinearFlowFeasible y ∧
        (∀ j k, 0 ≤ sMin j k ∧ 0 ≤ sMax j k) ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
            ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
              ∑ l : L, N.poolQuality y l k * N.flowLJ y l j + sMin j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, N.poolQuality y l k * N.flowLJ y l j - sMax j k ≤
          N.outputMaxQuality j k * N.outputInflow y j)) := rfl

@[simp, grind =] theorem Network.isFPenaltyFeasible_zero_iff (N : Network I L J K)
    (y : N.Arc → ℝ) : N.IsFPenaltyFeasible y 0 0 ↔ N.IsFFeasible y := by
  simp [Network.isFPenaltyFeasible_def]

/-- Feasibility predicate of `(P^p)`. -/
def Network.IsPPenaltyFeasible (N : Network I L J K) (y : N.Arc → ℝ) (αL : L → K → ℝ)
    (sMin sMax : J → K → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l = αL l k * N.poolOutflow y l) ∧
    (∀ j k, 0 ≤ sMin j k ∧ 0 ≤ sMax j k) ∧
    (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
        ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
          ∑ l : L, αL l k * N.flowLJ y l j + sMin j k) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, αL l k * N.flowLJ y l j - sMax j k ≤
      N.outputMaxQuality j k * N.outputInflow y j)

theorem Network.isPPenaltyFeasible_def (N : Network I L J K) (y : N.Arc → ℝ) (αL : L → K → ℝ)
    (sMin sMax : J → K → ℝ) :
    N.IsPPenaltyFeasible y αL sMin sMax =
      (N.IsLinearFlowFeasible y ∧
        (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l = αL l k * N.poolOutflow y l) ∧
        (∀ j k, 0 ≤ sMin j k ∧ 0 ≤ sMax j k) ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
            ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
              ∑ l : L, αL l k * N.flowLJ y l j + sMin j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, αL l k * N.flowLJ y l j - sMax j k ≤
          N.outputMaxQuality j k * N.outputInflow y j)) := rfl

@[simp, grind =] theorem Network.isPPenaltyFeasible_zero_iff (N : Network I L J K)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) : N.IsPPenaltyFeasible y αL 0 0 ↔ N.IsPFeasible y αL := by
  simp [Network.isPPenaltyFeasible_def]

/-- Projecting `(P^p)` onto `(y, sMin, sMax)` yields `(F^p)` feasibility. -/
theorem Network.IsPPenaltyFeasible.to_isFPenaltyFeasible {N : Network I L J K} {y : N.Arc → ℝ}
    {αL sMin sMax} (h : N.IsPPenaltyFeasible y αL sMin sMax) :
    N.IsFPenaltyFeasible y sMin sMax := by
  have helper : ∀ l j k, αL l k * N.flowLJ y l j = N.poolQuality y l k * N.flowLJ y l j := by
    intro l j k
    by_cases hp : 0 < N.poolOutflow y l
    · have hα : αL l k = N.poolQuality y l k := by
        rw [N.poolQuality_of_pos hp k, eq_div_iff hp.ne']; exact (h.2.1 l k).symm
      rw [hα]
    · have hz : N.poolOutflow y l = 0 :=
        le_antisymm (not_lt.1 hp) (N.poolOutflow_nonneg h.1.nonneg l)
      rw [flowLJ_eq_zero_of_poolOutflow_eq_zero N h.1.nonneg hz j, mul_zero, mul_zero]
  refine ⟨h.1, h.2.2.1, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · have hsum : ∑ l : L, N.poolQuality y l k * N.flowLJ y l j =
        ∑ l : L, αL l k * N.flowLJ y l j := sum_congr rfl fun l _ ↦ (helper l j k).symm
    rw [hsum]; exact h.2.2.2.1 j k
  · have hsum : ∑ l : L, N.poolQuality y l k * N.flowLJ y l j =
        ∑ l : L, αL l k * N.flowLJ y l j := sum_congr rfl fun l _ ↦ (helper l j k).symm
    rw [hsum]; exact h.2.2.2.2 j k

/-- Lifting `(F^p)` to `(P^p)` via `αL = N.poolQuality y`. -/
theorem Network.IsFPenaltyFeasible.to_isPPenaltyFeasible {N : Network I L J K} {y : N.Arc → ℝ}
    {sMin sMax} (h : N.IsFPenaltyFeasible y sMin sMax) :
    N.IsPPenaltyFeasible y (N.poolQuality y) sMin sMax :=
  ⟨h.1, fun l k ↦ (N.poolQuality_mul_poolOutflow h.1 l k).symm, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Exact projection equivalence between `(F^p)` and `(P^p)`. -/
theorem Network.isFPenaltyFeasible_iff_exists_isPPenaltyFeasible (N : Network I L J K)
    (y : N.Arc → ℝ) (sMin sMax : J → K → ℝ) :
    N.IsFPenaltyFeasible y sMin sMax ↔ ∃ αL, N.IsPPenaltyFeasible y αL sMin sMax :=
  ⟨fun h ↦ ⟨N.poolQuality y, h.to_isPPenaltyFeasible⟩,
    fun ⟨_, h⟩ ↦ h.to_isFPenaltyFeasible⟩

end PenaltyFeasibility

section PenaltySupEquiv

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Equality of optimal objective values (`sSup`) between `(F^p)` and `(P^p)`. -/
theorem Network.sSup_fpObjective_eq_sSup_ppObjective (N : Network I L J K) (μ ν : J → K → ℝ) :
    sSup {v | ∃ y sMin sMax, N.IsFPenaltyFeasible y sMin sMax ∧
        fpObjective N μ ν y sMin sMax = v} =
      sSup {v | ∃ y αL sMin sMax, N.IsPPenaltyFeasible y αL sMin sMax ∧
        fpObjective N μ ν y sMin sMax = v} := by
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, N.isFPenaltyFeasible_iff_exists_isPPenaltyFeasible]
  exact ⟨fun ⟨y, sMin, sMax, ⟨αL, h⟩, hv⟩ ↦ ⟨y, αL, sMin, sMax, h, hv⟩,
    fun ⟨y, αL, sMin, sMax, h, hv⟩ ↦ ⟨y, sMin, sMax, ⟨αL, h⟩, hv⟩⟩

end PenaltySupEquiv

section SlackEquiv

variable {J K : Type*}

/-- Combine `(μ, ν)` into a single penalty vector over `(J × K) ⊕ (J × K)`. -/
def combinePenaltyWeights (μ ν : J → K → ℝ) : (J × K) ⊕ (J × K) → ℝ :=
  Sum.elim (Function.uncurry μ) (Function.uncurry ν)

@[simp, grind =] theorem combinePenaltyWeights_inl (μ ν : J → K → ℝ) (jk : J × K) :
    combinePenaltyWeights μ ν (.inl jk) = μ jk.1 jk.2 := rfl

@[simp, grind =] theorem combinePenaltyWeights_inr (μ ν : J → K → ℝ) (jk : J × K) :
    combinePenaltyWeights μ ν (.inr jk) = ν jk.1 jk.2 := rfl

/-- Combine `(sMin, sMax)` into a single slack vector over `(J × K) ⊕ (J × K)`. -/
def combineSlacks (sMin sMax : J → K → ℝ) : (J × K) ⊕ (J × K) → ℝ :=
  Sum.elim (Function.uncurry sMin) (Function.uncurry sMax)

/-- Linear homeomorphism identifying `E × (J → K → ℝ) × (J → K → ℝ)` with
`E × ((J × K) ⊕ (J × K) → ℝ)`. -/
noncomputable def slackTupleEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × (J → K → ℝ) × (J → K → ℝ)) ≃L[ℝ] (E × (((J × K) ⊕ (J × K)) → ℝ)) where
  toFun p := (p.1, combineSlacks p.2.1 p.2.2)
  invFun p := (p.1, (fun j k ↦ p.2 (Sum.inl (j, k)), fun j k ↦ p.2 (Sum.inr (j, k))))
  map_add' _ _ := Prod.ext rfl (by ext (⟨j, k⟩ | ⟨j, k⟩) <;> rfl)
  map_smul' _ _ := Prod.ext rfl (by ext (⟨j, k⟩ | ⟨j, k⟩) <;> rfl)
  left_inv _ := Prod.ext rfl (Prod.ext rfl rfl)
  right_inv _ := Prod.ext rfl (by ext (⟨j, k⟩ | ⟨j, k⟩) <;> rfl)
  continuous_toFun := Continuous.prodMk continuous_fst (continuous_pi fun c ↦ match c with
    | Sum.inl (j, k) => by
        change Continuous (fun p : E × (J → K → ℝ) × (J → K → ℝ) ↦ p.2.1 j k)
        fun_prop
    | Sum.inr (j, k) => by
        change Continuous (fun p : E × (J → K → ℝ) × (J → K → ℝ) ↦ p.2.2 j k)
        fun_prop)
  continuous_invFun := Continuous.prodMk continuous_fst (Continuous.prodMk
    (continuous_pi fun j ↦ continuous_pi fun k ↦
      (continuous_apply (Sum.inl (j, k))).comp continuous_snd)
    (continuous_pi fun j ↦ continuous_pi fun k ↦
      (continuous_apply (Sum.inr (j, k))).comp continuous_snd))

@[simp] theorem slackTupleEquiv_apply_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (sMin sMax : J → K → ℝ) :
    (slackTupleEquiv (J := J) (K := K) E (x, sMin, sMax)).1 = x := rfl

@[simp] theorem slackTupleEquiv_apply_snd_inl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (sMin sMax : J → K → ℝ) (j : J) (k : K) :
    (slackTupleEquiv (J := J) (K := K) E (x, sMin, sMax)).2 (Sum.inl (j, k)) = sMin j k := rfl

@[simp] theorem slackTupleEquiv_apply_snd_inr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (sMin sMax : J → K → ℝ) (j : J) (k : K) :
    (slackTupleEquiv (J := J) (K := K) E (x, sMin, sMax)).2 (Sum.inr (j, k)) = sMax j k := rfl

@[simp] theorem slackTupleEquiv_symm_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E × (((J × K) ⊕ (J × K)) → ℝ)) :
    ((slackTupleEquiv (J := J) (K := K) E).symm p).1 = p.1 := rfl

@[simp] theorem slackTupleEquiv_symm_snd_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E × (((J × K) ⊕ (J × K)) → ℝ)) :
    ((slackTupleEquiv (J := J) (K := K) E).symm p).2.1 = fun j k ↦ p.2 (Sum.inl (j, k)) := rfl

@[simp] theorem slackTupleEquiv_symm_snd_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E × (((J × K) ⊕ (J × K)) → ℝ)) :
    ((slackTupleEquiv (J := J) (K := K) E).symm p).2.2 = fun j k ↦ p.2 (Sum.inr (j, k)) := rfl

end SlackEquiv

section PenaltyBridges

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- The `(F^p)` formulation expressed directly via `Optimization.ineqSlackPenaltyMaxProgram`. -/
noncomputable def toNLP_F_penalty (N : Network I L J K) (μ ν : J → K → ℝ) :
    NonlinearProgram ((N.Arc → ℝ) × (((J × K) ⊕ (J × K)) → ℝ)) L
      ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K)) ⊕ ((J × K) ⊕ (J × K))) :=
  ineqSlackPenaltyMaxProgram (mcfHardProgram N) (fOutputBalanceIneq N)
    (combinePenaltyWeights μ ν)

/-- The `(P^p)` formulation expressed directly via `Optimization.ineqSlackPenaltyMaxProgram`. -/
noncomputable def toNLP_P_penalty (N : Network I L J K) (μ ν : J → K → ℝ) :
    NonlinearProgram (((N.Arc → ℝ) × (L → K → ℝ)) × (((J × K) ⊕ (J × K)) → ℝ))
      (L ⊕ (L × K))
      ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K)) ⊕ ((J × K) ⊕ (J × K))) :=
  ineqSlackPenaltyMaxProgram (pHardProgram N) (pOutputBalanceIneq N)
    (combinePenaltyWeights μ ν)

/-- Objective matching between `fpObjective` and `toNLP_F_penalty`. -/
theorem toNLP_F_penalty_obj_eq (N : Network I L J K) (μ ν : J → K → ℝ)
    (y : N.Arc → ℝ) (sMin sMax : J → K → ℝ) :
    (toNLP_F_penalty N μ ν).obj (slackTupleEquiv (N.Arc → ℝ) (y, sMin, sMax)) =
      fpObjective N μ ν y sMin sMax := by
  simp only [toNLP_F_penalty, ineqSlackPenaltyMaxProgram_obj, mcfHardProgram_obj,
    slackTupleEquiv_apply_fst, slackTupleEquiv_apply_snd_inl, slackTupleEquiv_apply_snd_inr,
    Fintype.sum_sum_type, Fintype.sum_prod_type, combinePenaltyWeights, Sum.elim_inl, Sum.elim_inr,
    Function.uncurry_apply_pair, fpObjective_def, sum_add_distrib]

/-- Objective matching between `fpObjective` and `toNLP_P_penalty`. -/
theorem toNLP_P_penalty_obj_eq (N : Network I L J K) (μ ν : J → K → ℝ)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) (sMin sMax : J → K → ℝ) :
    (toNLP_P_penalty N μ ν).obj
        (slackTupleEquiv ((N.Arc → ℝ) × (L → K → ℝ)) ((y, αL), sMin, sMax)) =
      fpObjective N μ ν y sMin sMax := by
  simp only [toNLP_P_penalty, ineqSlackPenaltyMaxProgram_obj, pHardProgram,
    slackTupleEquiv_apply_fst, slackTupleEquiv_apply_snd_inl, slackTupleEquiv_apply_snd_inr,
    Fintype.sum_sum_type, Fintype.sum_prod_type, combinePenaltyWeights, Sum.elim_inl, Sum.elim_inr,
    Function.uncurry_apply_pair, fpObjective_def, sum_add_distrib]

/-- Feasibility equivalence between `toNLP_F_penalty` and `Network.IsFPenaltyFeasible`. -/
theorem isFeasible_toNLP_F_penalty_iff (N : Network I L J K) (μ ν : J → K → ℝ)
    (y : N.Arc → ℝ) (sMin sMax : J → K → ℝ) :
    (toNLP_F_penalty N μ ν).IsFeasible (slackTupleEquiv (N.Arc → ℝ) (y, sMin, sMax)) ↔
      N.IsFPenaltyFeasible y sMin sMax := by
  rw [toNLP_F_penalty, isFeasible_ineqSlackPenaltyMaxProgram_iff, isFeasible_mcfHardProgram_iff]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, fOutputBalanceIneq, Prod.forall,
    Network.isFPenaltyFeasible_def, slackTupleEquiv_apply_fst, slackTupleEquiv_apply_snd_inl,
    slackTupleEquiv_apply_snd_inr]
  constructor
  · rintro ⟨hmcf, ⟨hs1, hs2⟩, hb1, hb2⟩
    refine ⟨hmcf, fun j k ↦ ⟨hs1 j k, hs2 j k⟩, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · linarith [hb1 j k]
    · linarith [hb2 j k]
  · rintro ⟨hmcf, hs, hb1, hb2⟩
    refine ⟨hmcf, ⟨fun j k ↦ (hs j k).1, fun j k ↦ (hs j k).2⟩, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · linarith [hb1 j k]
    · linarith [hb2 j k]

/-- Feasibility equivalence between `toNLP_P_penalty` and `Network.IsPPenaltyFeasible`. -/
theorem isFeasible_toNLP_P_penalty_iff (N : Network I L J K) (μ ν : J → K → ℝ)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) (sMin sMax : J → K → ℝ) :
    (toNLP_P_penalty N μ ν).IsFeasible
        (slackTupleEquiv ((N.Arc → ℝ) × (L → K → ℝ)) ((y, αL), sMin, sMax)) ↔
      N.IsPPenaltyFeasible y αL sMin sMax := by
  rw [toNLP_P_penalty, isFeasible_ineqSlackPenaltyMaxProgram_iff, NonlinearProgram.isFeasible_iff]
  simp only [pHardProgram, pOutputBalanceIneq, Network.isPPenaltyFeasible_def,
    slackTupleEquiv_apply_fst]
  constructor
  · rintro ⟨⟨heq, hineq⟩, hs, hb⟩
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall,
      slackTupleEquiv_apply_snd_inl, slackTupleEquiv_apply_snd_inr] at heq hs hb
    have hmcf : N.IsLinearFlowFeasible y :=
      (isFeasible_mcfHardProgram_iff N y).1 ⟨heq.1, hineq⟩
    refine ⟨hmcf, fun l k ↦ sub_eq_zero.1 (heq.2 l k),
      fun j k ↦ ⟨hs.1 j k, hs.2 j k⟩, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · linarith [hb.1 j k]
    · linarith [hb.2 j k]
  · rintro ⟨hmcf, hbalL, hs, hb1, hb2⟩
    have hmcf' := (isFeasible_mcfHardProgram_iff N y).2 hmcf
    refine ⟨⟨fun i ↦ ?_, hmcf'.2⟩, ?_, ?_⟩
    · rcases i with l | ⟨l, k⟩
      · exact hmcf'.1 l
      · exact sub_eq_zero.2 (hbalL l k)
    · rintro (⟨j, k⟩ | ⟨j, k⟩)
      · exact (hs j k).1
      · exact (hs j k).2
    · rintro (⟨j, k⟩ | ⟨j, k⟩)
      · dsimp; linarith [hb1 j k]
      · dsimp; linarith [hb2 j k]

/-- General `toNLP_F_penalty` feasibility characterization on arbitrary `(y, s)` coordinates. -/
theorem isFeasible_toNLP_F_penalty_raw_iff (N : Network I L J K) (μ ν : J → K → ℝ)
    (z : (N.Arc → ℝ) × (((J × K) ⊕ (J × K)) → ℝ)) :
    (toNLP_F_penalty N μ ν).IsFeasible z ↔
      N.IsFPenaltyFeasible z.1 (fun j k ↦ z.2 (Sum.inl (j, k)))
        (fun j k ↦ z.2 (Sum.inr (j, k))) := by
  let sMin : J → K → ℝ := fun j k ↦ z.2 (Sum.inl (j, k))
  let sMax : J → K → ℝ := fun j k ↦ z.2 (Sum.inr (j, k))
  have heq : slackTupleEquiv (N.Arc → ℝ) (z.1, sMin, sMax) = z := by
    refine Prod.ext rfl ?_
    ext (⟨j, k⟩ | ⟨j, k⟩) <;> rfl
  rw [← heq]
  exact isFeasible_toNLP_F_penalty_iff N μ ν z.1 sMin sMax

/-- General `toNLP_P_penalty` feasibility characterization on `((y, αL), s)` coordinates. -/
theorem isFeasible_toNLP_P_penalty_raw_iff (N : Network I L J K) (μ ν : J → K → ℝ)
    (z : ((N.Arc → ℝ) × (L → K → ℝ)) × (((J × K) ⊕ (J × K)) → ℝ)) :
    (toNLP_P_penalty N μ ν).IsFeasible z ↔
      N.IsPPenaltyFeasible z.1.1 z.1.2 (fun j k ↦ z.2 (Sum.inl (j, k)))
        (fun j k ↦ z.2 (Sum.inr (j, k))) := by
  let sMin : J → K → ℝ := fun j k ↦ z.2 (Sum.inl (j, k))
  let sMax : J → K → ℝ := fun j k ↦ z.2 (Sum.inr (j, k))
  have heq : slackTupleEquiv ((N.Arc → ℝ) × (L → K → ℝ)) (z.1, sMin, sMax) = z := by
    refine Prod.ext rfl ?_
    ext (⟨j, k⟩ | ⟨j, k⟩) <;> rfl
  rw [← heq]
  exact isFeasible_toNLP_P_penalty_iff N μ ν z.1.1 z.1.2 sMin sMax

private theorem pHardProgram_combine_eq_toNLP_P (N : Network I L J K) :
    (⟨(pHardProgram N).obj, (pHardProgram N).eqCon,
        Sum.elim (pHardProgram N).ineqCon (pOutputBalanceIneq N)⟩ :
      NonlinearProgram ((N.Arc → ℝ) × (L → K → ℝ)) (L ⊕ (L × K))
        ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K)))).HasLICQ =
      fun z ↦ (toNLP_P N).HasLICQ z := by
  funext z
  let P1 : NonlinearProgram ((N.Arc → ℝ) × (L → K → ℝ)) (L ⊕ (L × K))
      ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K))) :=
    ⟨(pHardProgram N).obj, (pHardProgram N).eqCon,
      Sum.elim (pHardProgram N).ineqCon (pOutputBalanceIneq N)⟩
  change P1.HasLICQ z = (toNLP_P N).HasLICQ z
  let e : (L ⊕ (L × K)) ⊕ {j // P1.ineqCon j z = 0} ≃
      ((L ⊕ (L × K)) ⊕ Empty) ⊕ {j // (toNLP_P N).ineqCon j z = 0} :=
    Equiv.sumCongr (Equiv.sumEmpty (L ⊕ (L × K)) Empty).symm (Equiv.refl _)
  have hcomp : Sum.elim (fun i ↦ fderiv ℝ ((toNLP_P N).eqCon i) z)
        (fun j : {j // (toNLP_P N).ineqCon j z = 0} ↦ fderiv ℝ ((toNLP_P N).ineqCon j.1) z) ∘ e =
      Sum.elim (fun i ↦ fderiv ℝ (P1.eqCon i) z)
        (fun j : {j // P1.ineqCon j z = 0} ↦ fderiv ℝ (P1.ineqCon j.1) z) := by
    funext k
    rcases k with i | j <;> rfl
  rw [NonlinearProgram.hasLICQ_iff, NonlinearProgram.hasLICQ_iff]
  exact propext (linearIndependent_equiv' e hcomp)

/-- **Exact penalty theorem for `(P)` and `(P^p)` (Section 3.3, repaired maximization form)**:
if `(y, αL)` is a feasible local maximizer of `(P)` satisfying LICQ (`toNLP_P`), then `(P)^-` admits
unique KKT multipliers `(μKkt, lamKkt)` at `(y, αL)`, and whenever `μ_{jk}` strictly exceeds the
lower-bound multiplier and `ν_{jk}` strictly exceeds the upper-bound multiplier, `((y, αL), 0, 0)`
is a local maximizer of `(P^p)` on its feasible set. -/
theorem isLocalMaxOn_pPenalty_of_hasLICQ (N : Network I L J K) {y : N.Arc → ℝ}
    {αL : L → K → ℝ} (hfeas : N.IsPFeasible y αL)
    (hmax : IsLocalMaxOn (fun z : (N.Arc → ℝ) × (L → K → ℝ) ↦ N.objective z.1)
      {z | N.IsPFeasible z.1 z.2} (y, αL))
    (hlicq : (toNLP_P N).HasLICQ (y, αL)) :
    ∃! p : ((L ⊕ (L × K)) → ℝ) × (((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K))) → ℝ),
      (⟨(pHardProgram N).obj, (pHardProgram N).eqCon,
        Sum.elim (pHardProgram N).ineqCon (pOutputBalanceIneq N)⟩ :
        NonlinearProgram ((N.Arc → ℝ) × (L → K → ℝ)) (L ⊕ (L × K))
          ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K)))).neg.IsKKTPoint (y, αL)
          p.1 p.2 ∧
      ∀ (μ ν : J → K → ℝ),
        (∀ j k, p.2 (Sum.inr (Sum.inl (j, k))) < μ j k) →
        (∀ j k, p.2 (Sum.inr (Sum.inr (j, k))) < ν j k) →
        IsLocalMaxOn (fun z : ((N.Arc → ℝ) × (L → K → ℝ)) × (J → K → ℝ) × (J → K → ℝ) ↦
            fpObjective N μ ν z.1.1 z.2.1 z.2.2)
          {z | N.IsPPenaltyFeasible z.1.1 z.1.2 z.2.1 z.2.2} ((y, αL), 0, 0) := by
  obtain ⟨hO, hE, hI, hB⟩ := contDiff_pHardProgram_and_outputBalance N
  have hxHard : (pHardProgram N).IsFeasible (y, αL) := by
    rw [NonlinearProgram.isFeasible_iff]
    have hmcf := (isFeasible_mcfHardProgram_iff N y).2 hfeas.1
    exact ⟨fun i ↦ match i with
        | Sum.inl l => hmcf.1 l
        | Sum.inr (l, k) => sub_eq_zero.2 (hfeas.2.1 l k),
      hmcf.2⟩
  have hgPen : ∀ p, 0 ≤ pOutputBalanceIneq N p (y, αL) := by
    rintro (⟨j, k⟩ | ⟨j, k⟩)
    · exact sub_nonneg.2 (hfeas.2.2.1 j k)
    · exact sub_nonneg.2 (hfeas.2.2.2 j k)
  have hmaxSet : IsLocalMaxOn (pHardProgram N).obj
      {z | (pHardProgram N).IsFeasible z ∧ ∀ p, 0 ≤ pOutputBalanceIneq N p z} (y, αL) := by
    have hset : {z | (pHardProgram N).IsFeasible z ∧ ∀ p, 0 ≤ pOutputBalanceIneq N p z} =
        {z | N.IsPFeasible z.1 z.2} := by
      ext z
      have hfeas_z := isFeasible_toNLP_P_iff N z
      rw [toNLP_P, NonlinearProgram.isFeasible_combine_iff] at hfeas_z
      simp only [Set.mem_ofPred_eq]
      rw [← hfeas_z]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, isEmptyElim, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hset]
    exact hmax
  have hlicq' : (⟨(pHardProgram N).obj, (pHardProgram N).eqCon,
        Sum.elim (pHardProgram N).ineqCon (pOutputBalanceIneq N)⟩ :
      NonlinearProgram ((N.Arc → ℝ) × (L → K → ℝ)) (L ⊕ (L × K))
        ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K)))).HasLICQ (y, αL) := by
    rw [pHardProgram_combine_eq_toNLP_P]; exact hlicq
  obtain ⟨p, ⟨hkkt, hpen⟩, huniq⟩ :=
    Optimization.isLocalMaxOn_ineqSlackPenaltyMaxProgram_of_contDiffAt_hasLICQ
      (pHardProgram N) (pOutputBalanceIneq N) hxHard hgPen hmaxSet
      (hO.of_le le_top).contDiffAt (fun i ↦ ((hE i).of_le le_top).contDiffAt)
      (fun j ↦ ((hI j).of_le le_top).contDiffAt)
      (fun j ↦ ((hB j).of_le le_top).contDiffAt) hlicq'
  refine ⟨p, ⟨hkkt, fun μ ν hμ hν ↦ ?_⟩, fun q ⟨hqkkt, hqpen⟩ ↦ huniq q ⟨hqkkt, fun w hw ↦ ?_⟩⟩
  · have hν_comb : ∀ c, p.2 (Sum.inr c) < combinePenaltyWeights μ ν c := by
      rintro (⟨j, k⟩ | ⟨j, k⟩)
      · exact hμ j k
      · exact hν j k
    have hslack := hpen (combinePenaltyWeights μ ν) hν_comb
    let e := slackTupleEquiv (J := J) (K := K) ((N.Arc → ℝ) × (L → K → ℝ))
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hslack ⊢
    have hcont : ContinuousAt e ((y, αL), 0, 0) := e.continuous.continuousAt
    have he0 : e ((y, αL), 0, 0) = ((y, αL), 0) := by
      refine Prod.ext rfl ?_
      funext c; rcases c with ⟨j, k⟩ | ⟨j, k⟩ <;> rfl
    filter_upwards [(he0 ▸ hcont.tendsto).eventually hslack] with z hz hfz
    have hfz' : (toNLP_P_penalty N μ ν).IsFeasible (e z) :=
      (isFeasible_toNLP_P_penalty_iff N μ ν z.1.1 z.1.2 z.2.1 z.2.2).2 hfz
    have hle : (toNLP_P_penalty N μ ν).obj (e z) ≤ (toNLP_P_penalty N μ ν).obj ((y, αL), 0) :=
      hz hfz'
    have hobj1 : (toNLP_P_penalty N μ ν).obj (e z) = fpObjective N μ ν z.1.1 z.2.1 z.2.2 :=
      toNLP_P_penalty_obj_eq N μ ν z.1.1 z.1.2 z.2.1 z.2.2
    have hobj0 : (toNLP_P_penalty N μ ν).obj ((y, αL), 0) = fpObjective N μ ν y 0 0 := by
      simp [toNLP_P_penalty]
    linarith
  · have hqp := hqpen (fun j k ↦ w (Sum.inl (j, k))) (fun j k ↦ w (Sum.inr (j, k)))
      (fun j k ↦ hw (Sum.inl (j, k))) (fun j k ↦ hw (Sum.inr (j, k)))
    let e := slackTupleEquiv (J := J) (K := K) ((N.Arc → ℝ) × (L → K → ℝ))
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hqp ⊢
    have hesymm0 : e.symm ((y, αL), 0) = ((y, αL), 0, 0) := by
      dsimp [e, slackTupleEquiv]; rfl
    filter_upwards [(hesymm0 ▸ e.symm.continuous.continuousAt.tendsto).eventually hqp] with z hz hfz
    have hw_eq : combinePenaltyWeights (fun j k ↦ w (Sum.inl (j, k)))
        (fun j k ↦ w (Sum.inr (j, k))) = w := by
      ext (⟨j, k⟩ | ⟨j, k⟩) <;> rfl
    have hfz' : N.IsPPenaltyFeasible (e.symm z).1.1 (e.symm z).1.2 (e.symm z).2.1
        (e.symm z).2.2 := by
      rw [← hw_eq] at hfz
      simpa only [e, slackTupleEquiv_symm_fst, slackTupleEquiv_symm_snd_fst,
        slackTupleEquiv_symm_snd_snd] using (isFeasible_toNLP_P_penalty_raw_iff N _ _ z).1 hfz
    have hle := hz hfz'
    have hobjz : fpObjective N (fun j k ↦ w (Sum.inl (j, k))) (fun j k ↦ w (Sum.inr (j, k)))
        (e.symm z).1.1 (e.symm z).2.1 (e.symm z).2.2 =
        (ineqSlackPenaltyMaxProgram (pHardProgram N) (pOutputBalanceIneq N) w).obj z := by
      rw [← hw_eq, ← toNLP_P_penalty_obj_eq, show e (e.symm z) = z from e.apply_symm_apply z]
      rfl
    have hobj0 : fpObjective N (fun j k ↦ w (Sum.inl (j, k))) (fun j k ↦ w (Sum.inr (j, k)))
        y 0 0 = (ineqSlackPenaltyMaxProgram (pHardProgram N) (pOutputBalanceIneq N) w).obj
        ((y, αL), 0) := by
      simp
    linarith

/-- **No feasible local minimizers for `(P^p)`**: whenever any penalty weight `μ_{jk} > 0` or
`ν_{jk} > 0`, no feasible point of `(P^p)` is a local minimizer. -/
theorem not_isLocalMinOn_pPenalty (N : Network I L J K) {μ ν : J → K → ℝ}
    (hpos : ∃ j k, 0 < μ j k ∨ 0 < ν j k) {y : N.Arc → ℝ} {αL : L → K → ℝ}
    {sMin sMax : J → K → ℝ} (hfeas : N.IsPPenaltyFeasible y αL sMin sMax) :
    ¬ IsLocalMinOn (fun z : ((N.Arc → ℝ) × (L → K → ℝ)) × (J → K → ℝ) × (J → K → ℝ) ↦
        fpObjective N μ ν z.1.1 z.2.1 z.2.2)
      {z | N.IsPPenaltyFeasible z.1.1 z.1.2 z.2.1 z.2.2} ((y, αL), sMin, sMax) := by
  have hpos' : ∃ c, 0 < combinePenaltyWeights μ ν c := by
    obtain ⟨j, k, hjk | hjk⟩ := hpos
    · exact ⟨Sum.inl (j, k), hjk⟩
    · exact ⟨Sum.inr (j, k), hjk⟩
  let e := slackTupleEquiv (J := J) (K := K) ((N.Arc → ℝ) × (L → K → ℝ))
  have hfeas' : (toNLP_P_penalty N μ ν).IsFeasible (e ((y, αL), sMin, sMax)) :=
    (isFeasible_toNLP_P_penalty_iff N μ ν y αL sMin sMax).2 hfeas
  have hnot := Optimization.not_isLocalMinOn_ineqSlackPenaltyMaxProgram
    (pHardProgram N) (pOutputBalanceIneq N) (combinePenaltyWeights μ ν) hpos' hfeas'
  intro hmin
  apply hnot
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  have hesymm : e.symm (e ((y, αL), sMin, sMax)) = ((y, αL), sMin, sMax) :=
    e.symm_apply_apply _
  filter_upwards [(hesymm ▸ e.symm.continuous.continuousAt.tendsto).eventually hmin] with w hw hfw
  have hfw' : N.IsPPenaltyFeasible (e.symm w).1.1 (e.symm w).1.2 (e.symm w).2.1
      (e.symm w).2.2 := by
    simpa only [e, slackTupleEquiv_symm_fst, slackTupleEquiv_symm_snd_fst,
      slackTupleEquiv_symm_snd_snd] using (isFeasible_toNLP_P_penalty_raw_iff N μ ν w).1 hfw
  have hle := hw hfw'
  have hobjw : fpObjective N μ ν (e.symm w).1.1 (e.symm w).2.1 (e.symm w).2.2 =
      (toNLP_P_penalty N μ ν).obj w := by
    rw [← toNLP_P_penalty_obj_eq N μ ν (e.symm w).1.1 (e.symm w).1.2
      (e.symm w).2.1 (e.symm w).2.2, e.apply_symm_apply]
  have hobj0 : fpObjective N μ ν y sMin sMax =
      (toNLP_P_penalty N μ ν).obj (e ((y, αL), sMin, sMax)) :=
    (toNLP_P_penalty_obj_eq N μ ν y αL sMin sMax).symm
  change (toNLP_P_penalty N μ ν).obj (e ((y, αL), sMin, sMax)) ≤ (toNLP_P_penalty N μ ν).obj w
  linarith

/-- **No feasible local minimizers for `(F^p)`**: whenever any penalty weight `μ_{jk} > 0` or
`ν_{jk} > 0`, no feasible point of `(F^p)` is a local minimizer. -/
theorem not_isLocalMinOn_fPenalty (N : Network I L J K) {μ ν : J → K → ℝ}
    (hpos : ∃ j k, 0 < μ j k ∨ 0 < ν j k) {y : N.Arc → ℝ} {sMin sMax : J → K → ℝ}
    (hfeas : N.IsFPenaltyFeasible y sMin sMax) :
    ¬ IsLocalMinOn (fun z : (N.Arc → ℝ) × (J → K → ℝ) × (J → K → ℝ) ↦
        fpObjective N μ ν z.1 z.2.1 z.2.2)
      {z | N.IsFPenaltyFeasible z.1 z.2.1 z.2.2} (y, sMin, sMax) := by
  have hpos' : ∃ c, 0 < combinePenaltyWeights μ ν c := by
    obtain ⟨j, k, hjk | hjk⟩ := hpos
    · exact ⟨Sum.inl (j, k), hjk⟩
    · exact ⟨Sum.inr (j, k), hjk⟩
  let e := slackTupleEquiv (J := J) (K := K) (N.Arc → ℝ)
  have hfeas' : (toNLP_F_penalty N μ ν).IsFeasible (e (y, sMin, sMax)) :=
    (isFeasible_toNLP_F_penalty_iff N μ ν y sMin sMax).2 hfeas
  have hnot := Optimization.not_isLocalMinOn_ineqSlackPenaltyMaxProgram
    (mcfHardProgram N) (fOutputBalanceIneq N) (combinePenaltyWeights μ ν) hpos' hfeas'
  intro hmin
  apply hnot
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  have hesymm : e.symm (e (y, sMin, sMax)) = (y, sMin, sMax) := e.symm_apply_apply _
  filter_upwards [(hesymm ▸ e.symm.continuous.continuousAt.tendsto).eventually hmin] with w hw hfw
  have hfw' : N.IsFPenaltyFeasible (e.symm w).1 (e.symm w).2.1 (e.symm w).2.2 := by
    simpa only [e, slackTupleEquiv_symm_fst, slackTupleEquiv_symm_snd_fst,
      slackTupleEquiv_symm_snd_snd] using (isFeasible_toNLP_F_penalty_raw_iff N μ ν w).1 hfw
  have hle := hw hfw'
  have hobjw : fpObjective N μ ν (e.symm w).1 (e.symm w).2.1 (e.symm w).2.2 =
      (toNLP_F_penalty N μ ν).obj w := by
    rw [← toNLP_F_penalty_obj_eq N μ ν (e.symm w).1 (e.symm w).2.1 (e.symm w).2.2,
      e.apply_symm_apply]
  have hobj0 : fpObjective N μ ν y sMin sMax =
      (toNLP_F_penalty N μ ν).obj (e (y, sMin, sMax)) :=
    (toNLP_F_penalty_obj_eq N μ ν y sMin sMax).symm
  change (toNLP_F_penalty N μ ν).obj (e (y, sMin, sMax)) ≤ (toNLP_F_penalty N μ ν).obj w
  linarith

end PenaltyBridges

end Papers.arxiv_2411_09554
