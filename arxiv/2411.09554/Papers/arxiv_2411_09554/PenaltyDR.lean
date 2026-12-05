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

public import Papers.arxiv_2411_09554.Equivalence

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Penalty Distributed Recursion `(PSLP(y^t))` and Intended-Domain Pooling Witness

This module formalizes Section 3.3 of Zhang et al.
(`arXiv:2411.09554`) together with a non-degenerate intended-domain pooling witness:

1. **Penalty SLP subproblem `(PSLP(y^t))` (`\eqref{prob:pooling-F-PSLP}`)**:
   - `Network.IsPSLPFeasible` with nonnegative slack variables `sMin`, `sMax` relaxing
     `\eqref{yPSLP:material-balance-j-lb}` and `\eqref{yPSLP:material-balance-j-ub}`.
   - `pslpBalanceIneq` and `toNLP_PSLP` via `Optimization.ineqSlackPenaltyMaxProgram`, plus the
     `sigmaApprox` formulation remark (`isPSLPFeasible_iff_sigmaApprox`).
2. **Properties and remarks (`section_analysis-arXiv.tex:376–412`)**:
   - Zero-slack restriction to `(SLP-F(y^t))` and `(DR(y^t))` (`isPSLPFeasible_zero_iff`,
     `isPSLPFeasible_zero_iff_dr`).
   - Universal feasibility of `(PSLP(y^t))` on any linearly feasible flow via minimal nonnegative
     slacks (`exists_isPSLPFeasible_of_isLinearFlowFeasible`, `exists_isPSLPFeasible`), linear
     feasibility preservation (`Network.IsPSLPFeasible.to_isLinearFlowFeasible`), and minimal-slack
     violation characterization at optimal iterates.
   - Objective dominance over `(SLP-F(y^t))` and `(DR(y^t))` (`sSup_slpf_le_sSup_pslp`,
     `sSup_dr_le_sSup_pslp`, `obj_slpf_le_pslp_of_isMaxOn`), plus a strict separation witness
     (`exists_pslp_strictly_better_than_dr`).
   - Algorithm 4 (`alg:PSLP-y`) fixed-point soundness (`pslp_fixed_point_isFeasible`) and the
     matched penalty parameter update `pslpMatchedUpdate`.
3. **Non-degenerate intended-domain pooling witness (`haverlyNetwork`)**:
   - Explicit 2-input, 1-pool, 1-output pooling network with `poolOutflow > 0`, global optimality
     in `(P)` and `(F)`, `HasLICQ` on `toNLP_P`, unique KKT multipliers for `(P)^-`, and
     application of `isLocalMaxOn_pPenalty_of_hasLICQ` yielding local maximization of `(P^p)` at
     `((haverlyYStar, haverlyAlphaStar), 0, 0)`.

## Main declarations

* `Network.IsPSLPFeasible`, `pslpBalanceIneq`, `toNLP_PSLP`: `(PSLP(y^t))` subproblem.
* `isPSLPFeasible_zero_iff`, `exists_isPSLPFeasible`, `sSup_slpf_le_sSup_pslp`,
  `sSup_dr_le_sSup_pslp`, `obj_slpf_le_pslp_of_isMaxOn`, `pslp_fixed_point_isFeasible`,
  `exists_pslp_strictly_better_than_dr`: properties and comparisons of `(PSLP)` vs `(DR)`.
* `haverlyNetwork`, `haverlyYStar`, `haverlyAlphaStar`, `haverly_isMaxOn_P`, `haverly_hasLICQ`,
  `haverly_isLocalMaxOn_pPenalty`: non-degenerate pooling witness exercising LICQ and exact
  penalty local maximization.

## Source correspondence

Compiled source `arXiv:2411.09554` (`section_analysis-arXiv.tex`, Section 3.3):
* `\label{prob:pooling-F-PSLP}`,
  `\label{yPSLP:material-balance-j-ub}`: `Network.IsPSLPFeasible`, `toNLP_PSLP`.
* `\label{alg:PSLP-y}` and Remarks 1–2 (`section_analysis-arXiv.tex:383–412`):
  `isPSLPFeasible_zero_iff`, `sSup_dr_le_sSup_pslp`, `pslp_fixed_point_isFeasible`,
  `pslpMatchedUpdate`.

## Formalization Notes

* The verbatim update lines in Algorithm 4 (`section_analysis-arXiv.tex:394–395`) swap `μ_{jk}`
  and `ν_{jk}` relative to `(PSLP(y^t))`; see `Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2411_09554

open Finset Optimization

/-! ### 1. Penalty SLP Subproblem `(PSLP(y^t))` -/

section PSLPDef

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Feasibility predicate of the penalty SLP subproblem `(PSLP(y^t))`
(`\eqref{prob:pooling-F-PSLP}`), with nonnegative slacks `sMin` and `sMax` relaxing
`\eqref{yPSLP:material-balance-j-lb}` and `\eqref{yPSLP:material-balance-j-ub}`. -/
def Network.IsPSLPFeasible (N : Network I L J K) (yt y : N.Arc → ℝ)
    (sMin sMax : J → K → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ j k, 0 ≤ sMin j k ∧ 0 ≤ sMax j k) ∧
    (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
      ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k +
        sMin j k) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k -
        sMax j k ≤
      N.outputMaxQuality j k * N.outputInflow y j)

theorem Network.isPSLPFeasible_def (N : Network I L J K) (yt y : N.Arc → ℝ)
    (sMin sMax : J → K → ℝ) :
    N.IsPSLPFeasible yt y sMin sMax =
      (N.IsLinearFlowFeasible y ∧
        (∀ j k, 0 ≤ sMin j k ∧ 0 ≤ sMax j k) ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k +
            sMin j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k -
            sMax j k ≤
          N.outputMaxQuality j k * N.outputInflow y j)) := rfl

@[simp, grind =] theorem Network.isPSLPFeasible_iff (N : Network I L J K) (yt y : N.Arc → ℝ)
    (sMin sMax : J → K → ℝ) :
    N.IsPSLPFeasible yt y sMin sMax ↔
      N.IsLinearFlowFeasible y ∧
        (∀ j k, 0 ≤ sMin j k ∧ 0 ≤ sMax j k) ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k +
            sMin j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k -
            sMax j k ≤
          N.outputMaxQuality j k * N.outputInflow y j) := Iff.rfl

/-- Every iterate of `(PSLP(y^t))` satisfies the linear multicommodity network flow constraints
`(mcf)` (`section_analysis-arXiv.tex:410–411`). -/
theorem Network.IsPSLPFeasible.to_isLinearFlowFeasible {N : Network I L J K} {yt y : N.Arc → ℝ}
    {sMin sMax : J → K → ℝ} (h : N.IsPSLPFeasible yt y sMin sMax) :
    N.IsLinearFlowFeasible y := h.1

/-- Linearized output balance inequalities in `(SLP-F(y^t))`, formatted in `0 ≤ g` form for
`Optimization.ineqSlackPenaltyMaxProgram`. -/
noncomputable def pslpBalanceIneq (N : Network I L J K) (yt : N.Arc → ℝ) :
    (J × K) ⊕ (J × K) → (N.Arc → ℝ) → ℝ :=
  Sum.elim
    (fun jk y ↦ (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
        ∑ l : L, tauApprox N yt y l jk.1 jk.2) -
      N.outputMinQuality jk.1 jk.2 * N.outputInflow y jk.1)
    (fun jk y ↦ N.outputMaxQuality jk.1 jk.2 * N.outputInflow y jk.1 -
      (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
        ∑ l : L, tauApprox N yt y l jk.1 jk.2))

/-- Remark 1 (`section_analysis-arXiv.tex:405–407`): `(PSLP(y^t))` is equivalently the penalty
version of `(DR(y^t))` obtained by relaxing `\eqref{DR:material-balance-j-lb}` and
`\eqref{DR:material-balance-j-ub}` with slacks `sMin, sMax ≥ 0`. -/
theorem isPSLPFeasible_iff_sigmaApprox (N : Network I L J K) (yt y : N.Arc → ℝ)
    (sMin sMax : J → K → ℝ) :
    N.IsPSLPFeasible yt y sMin sMax ↔
      N.IsLinearFlowFeasible y ∧
        (∀ j k, 0 ≤ sMin j k ∧ 0 ≤ sMax j k) ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApprox N yt y l j k + sMin j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApprox N yt y l j k - sMax j k ≤
          N.outputMaxQuality j k * N.outputInflow y j) := by
  simp [Network.isPSLPFeasible_iff, sigmaApprox_eq_tauApprox]

end PSLPDef

section PSLPNLPBridge

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- `(PSLP(y^t))` expressed directly via `Optimization.ineqSlackPenaltyMaxProgram`. -/
noncomputable def toNLP_PSLP (N : Network I L J K) (μ ν : J → K → ℝ) (yt : N.Arc → ℝ) :
    NonlinearProgram ((N.Arc → ℝ) × (((J × K) ⊕ (J × K)) → ℝ)) L
      ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K)) ⊕ ((J × K) ⊕ (J × K))) :=
  ineqSlackPenaltyMaxProgram (mcfHardProgram N) (pslpBalanceIneq N yt)
    (combinePenaltyWeights μ ν)

/-- Objective matching between `toNLP_PSLP` and `fpObjective`. -/
theorem toNLP_PSLP_obj_eq (N : Network I L J K) (μ ν : J → K → ℝ) (yt y : N.Arc → ℝ)
    (sMin sMax : J → K → ℝ) :
    (toNLP_PSLP N μ ν yt).obj (slackTupleEquiv (N.Arc → ℝ) (y, sMin, sMax)) =
      fpObjective N μ ν y sMin sMax := by
  simp only [toNLP_PSLP, ineqSlackPenaltyMaxProgram_obj, mcfHardProgram_obj,
    slackTupleEquiv_apply_fst, slackTupleEquiv_apply_snd_inl, slackTupleEquiv_apply_snd_inr,
    Fintype.sum_sum_type, Fintype.sum_prod_type, combinePenaltyWeights_inl,
    combinePenaltyWeights_inr, fpObjective_def, sum_add_distrib]

/-- Feasibility equivalence between `toNLP_PSLP` and `Network.IsPSLPFeasible`. -/
theorem isFeasible_toNLP_PSLP_iff (N : Network I L J K) (μ ν : J → K → ℝ)
    (yt y : N.Arc → ℝ) (sMin sMax : J → K → ℝ) :
    (toNLP_PSLP N μ ν yt).IsFeasible (slackTupleEquiv (N.Arc → ℝ) (y, sMin, sMax)) ↔
      N.IsPSLPFeasible yt y sMin sMax := by
  rw [toNLP_PSLP, isFeasible_ineqSlackPenaltyMaxProgram_iff, isFeasible_mcfHardProgram_iff]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, pslpBalanceIneq, Prod.forall,
    Network.isPSLPFeasible_iff, slackTupleEquiv_apply_fst, slackTupleEquiv_apply_snd_inl,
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

end PSLPNLPBridge

/-! ### 2. Properties, Objective Dominance, and Algorithm 4 Soundness -/

section PSLPProperties

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Remark 2 (`section_analysis-arXiv.tex:408`): restricting `(PSLP(y^t))` to zero slacks
recovers `(SLP-F(y^t))`. -/
@[grind =] theorem isPSLPFeasible_zero_iff (N : Network I L J K) (yt y : N.Arc → ℝ) :
    N.IsPSLPFeasible yt y 0 0 ↔ N.IsSLPF_Feasible yt y := by
  simp [Network.isPSLPFeasible_iff, Network.isSLPF_Feasible_iff]

/-- Zero-slack `(PSLP(y^t))` also equals `(DR(y^t))`. -/
theorem isPSLPFeasible_zero_iff_dr (N : Network I L J K) (yt y : N.Arc → ℝ) :
    N.IsPSLPFeasible yt y 0 0 ↔ N.IsDRFeasible yt y := by
  rw [isPSLPFeasible_zero_iff, isDRFeasible_iff_isSLPF_Feasible]

theorem Network.IsSLPF_Feasible.to_isPSLPFeasible_zero {N : Network I L J K} {yt y : N.Arc → ℝ}
    (h : N.IsSLPF_Feasible yt y) : N.IsPSLPFeasible yt y 0 0 :=
  (isPSLPFeasible_zero_iff N yt y).2 h

theorem Network.IsDRFeasible.to_isPSLPFeasible_zero {N : Network I L J K} {yt y : N.Arc → ℝ}
    (h : N.IsDRFeasible yt y) : N.IsPSLPFeasible yt y 0 0 :=
  (isPSLPFeasible_zero_iff_dr N yt y).2 h

/-- Minimal lower-bound slack attaining feasibility in `(PSLP(y^t))`. -/
noncomputable def minimalLowerSlack (N : Network I L J K) (yt y : N.Arc → ℝ)
    (j : J) (k : K) : ℝ :=
  max (N.outputMinQuality j k * N.outputInflow y j -
    (∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k)) 0

/-- Minimal upper-bound slack attaining feasibility in `(PSLP(y^t))`. -/
noncomputable def minimalUpperSlack (N : Network I L J K) (yt y : N.Arc → ℝ)
    (j : J) (k : K) : ℝ :=
  max ((∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k) -
    N.outputMaxQuality j k * N.outputInflow y j) 0

theorem minimalLowerSlack_nonneg (N : Network I L J K) (yt y : N.Arc → ℝ) (j : J) (k : K) :
    0 ≤ minimalLowerSlack N yt y j k := le_max_right _ _

theorem minimalUpperSlack_nonneg (N : Network I L J K) (yt y : N.Arc → ℝ) (j : J) (k : K) :
    0 ≤ minimalUpperSlack N yt y j k := le_max_right _ _

/-- Any linearly feasible flow `y` becomes feasible for `(PSLP(y^t))` under the minimal slacks
`minimalLowerSlack` and `minimalUpperSlack`. -/
theorem isPSLPFeasible_minimalSlack {N : Network I L J K} (yt : N.Arc → ℝ) {y : N.Arc → ℝ}
    (hy : N.IsLinearFlowFeasible y) :
    N.IsPSLPFeasible yt y (minimalLowerSlack N yt y) (minimalUpperSlack N yt y) := by
  refine ⟨hy, fun j k ↦ ⟨le_max_right _ _, le_max_right _ _⟩, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · dsimp [minimalLowerSlack]
    linarith [le_max_left (N.outputMinQuality j k * N.outputInflow y j -
      (∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k)) 0]
  · dsimp [minimalUpperSlack]
    linarith [le_max_left ((∑ i : I, N.inputQuality i k * N.flowIJ y i j +
      ∑ l : L, tauApprox N yt y l j k) - N.outputMaxQuality j k * N.outputInflow y j) 0]

/-- Every linearly feasible flow lifts to a feasible solution of `(PSLP(y^t))`. -/
theorem exists_isPSLPFeasible_of_isLinearFlowFeasible (N : Network I L J K) (yt : N.Arc → ℝ)
    {y : N.Arc → ℝ} (hy : N.IsLinearFlowFeasible y) :
    ∃ sMin sMax, N.IsPSLPFeasible yt y sMin sMax :=
  ⟨minimalLowerSlack N yt y, minimalUpperSlack N yt y, isPSLPFeasible_minimalSlack yt hy⟩

/-- Every well-posed pooling network admits a feasible solution of `(PSLP(y^t))` for any `y^t`. -/
theorem exists_isPSLPFeasible {N : Network I L J K} (hN : N.IsWellPosed) (yt : N.Arc → ℝ) :
    ∃ y sMin sMax, N.IsPSLPFeasible yt y sMin sMax :=
  ⟨0, _, _, isPSLPFeasible_minimalSlack yt (Network.IsLinearFlowFeasible.zero hN)⟩

/-- For any `(PSLP)`-feasible `(y, sMin, sMax)` with `sMin = 0` and `sMax = 0`, `y` is feasible
for `(SLP-F(y^t))` and `(DR(y^t))`; conversely, at a fixed point `y^{t+1} = y^t` with
`s^{t+1} = 0`, Algorithm 4 (`alg:PSLP-y:390–392`) terminates with a feasible solution of `(F)`
and `(P)`. -/
theorem pslp_fixed_point_isFeasible (N : Network I L J K) (ySeq : ℕ → N.Arc → ℝ)
    (sMinSeq sMaxSeq : ℕ → J → K → ℝ) (t : ℕ)
    (hstep : N.IsPSLPFeasible (ySeq t) (ySeq (t + 1)) (sMinSeq (t + 1)) (sMaxSeq (t + 1)))
    (hsMin : sMinSeq (t + 1) = 0) (hsMax : sMaxSeq (t + 1) = 0)
    (hfix : ySeq (t + 1) = ySeq t) :
    N.IsFFeasible (ySeq (t + 1)) ∧
      N.IsPFeasible (ySeq (t + 1)) (N.poolQuality (ySeq (t + 1))) := by
  rw [hsMin, hsMax, hfix, isPSLPFeasible_zero_iff] at hstep
  have hf : N.IsFFeasible (ySeq (t + 1)) := by
    rw [hfix]; exact isFFeasible_of_isSLPF_Feasible_self N hstep
  exact ⟨hf, hf.to_isPFeasible⟩

end PSLPProperties

section PSLPObjSmall

variable {I L J K : Type*} [Fintype J] [Fintype K]

/-- Under nonnegative penalty weights `0 ≤ μ, ν`, the `(PSLP)` objective never exceeds
`N.objective y`. -/
theorem fpObjective_le_objective (N : Network I L J K) {μ ν : J → K → ℝ}
    (hμ : ∀ j k, 0 ≤ μ j k) (hν : ∀ j k, 0 ≤ ν j k) {y : N.Arc → ℝ}
    {sMin sMax : J → K → ℝ} (hs : ∀ j k, 0 ≤ sMin j k ∧ 0 ≤ sMax j k) :
    fpObjective N μ ν y sMin sMax ≤ N.objective y := by
  rw [fpObjective_def]
  have hpen : 0 ≤ ∑ j : J, ∑ k : K, (μ j k * sMin j k + ν j k * sMax j k) :=
    sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦
      add_nonneg (mul_nonneg (hμ j k) (hs j k).1) (mul_nonneg (hν j k) (hs j k).2)
  linarith

end PSLPObjSmall

section PSLPObjAndBounds

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Under nonnegative penalty weights, the set of feasible `(PSLP(y^t))` objective values is
bounded above. -/
theorem bddAbove_pslpObjective (N : Network I L J K) {μ ν : J → K → ℝ}
    (hμ : ∀ j k, 0 ≤ μ j k) (hν : ∀ j k, 0 ≤ ν j k) (yt : N.Arc → ℝ) :
    BddAbove {v | ∃ y sMin sMax, N.IsPSLPFeasible yt y sMin sMax ∧
      fpObjective N μ ν y sMin sMax = v} := by
  obtain ⟨M, hM⟩ := N.bddAbove_objective_linearFlow
  refine ⟨M, ?_⟩
  rintro v ⟨y, sMin, sMax, hfeas, rfl⟩
  have hle1 := fpObjective_le_objective N hμ hν (y := y) hfeas.2.1
  have hle2 : N.objective y ≤ M := hM ⟨y, hfeas.1, rfl⟩
  exact hle1.trans hle2

/-- At any `(PSLP)`-feasible `(y, sMin, sMax)` with `0 ≤ μ, ν`, replacing arbitrary slacks by
the minimal slacks cannot decrease the objective. -/
theorem fpObjective_le_minimalSlack (N : Network I L J K) {μ ν : J → K → ℝ}
    (hμ : ∀ j k, 0 ≤ μ j k) (hν : ∀ j k, 0 ≤ ν j k) {yt y : N.Arc → ℝ}
    {sMin sMax : J → K → ℝ} (hfeas : N.IsPSLPFeasible yt y sMin sMax) :
    fpObjective N μ ν y sMin sMax ≤
      fpObjective N μ ν y (minimalLowerSlack N yt y) (minimalUpperSlack N yt y) := by
  rw [fpObjective_def, fpObjective_def]
  refine sub_le_sub_left (sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦ ?_) _
  have hs1 : minimalLowerSlack N yt y j k ≤ sMin j k := by
    refine max_le ?_ (hfeas.2.1 j k).1
    linarith [hfeas.2.2.1 j k]
  have hs2 : minimalUpperSlack N yt y j k ≤ sMax j k := by
    refine max_le ?_ (hfeas.2.1 j k).2
    linarith [hfeas.2.2.2 j k]
  exact add_le_add (mul_le_mul_of_nonneg_left hs1 (hμ j k))
    (mul_le_mul_of_nonneg_left hs2 (hν j k))

/-- At an optimal `(PSLP(y^t))` iterate under strictly positive penalty weights `0 < μ, ν`,
the optimal slack variables equal `minimalLowerSlack` and `minimalUpperSlack`. -/
theorem minimalLowerSlack_eq_of_isMaxOn (N : Network I L J K) {μ ν : J → K → ℝ}
    (hμ : ∀ j k, 0 < μ j k) (hν : ∀ j k, 0 < ν j k) {yt y : N.Arc → ℝ}
    {sMin sMax : J → K → ℝ}
    (hmax : IsMaxOn (fun z : (N.Arc → ℝ) × (J → K → ℝ) × (J → K → ℝ) ↦
        fpObjective N μ ν z.1 z.2.1 z.2.2)
      {z | N.IsPSLPFeasible yt z.1 z.2.1 z.2.2} (y, sMin, sMax))
    (hfeas : N.IsPSLPFeasible yt y sMin sMax) :
    sMin = minimalLowerSlack N yt y ∧ sMax = minimalUpperSlack N yt y := by
  have hmem : (y, minimalLowerSlack N yt y, minimalUpperSlack N yt y) ∈
      {z | N.IsPSLPFeasible yt z.1 z.2.1 z.2.2} :=
    isPSLPFeasible_minimalSlack yt hfeas.1
  have hle : fpObjective N μ ν y (minimalLowerSlack N yt y) (minimalUpperSlack N yt y) ≤
      fpObjective N μ ν y sMin sMax :=
    hmax hmem
  have hge := fpObjective_le_minimalSlack N (fun j k ↦ (hμ j k).le) (fun j k ↦ (hν j k).le) hfeas
  have heq : fpObjective N μ ν y sMin sMax =
      fpObjective N μ ν y (minimalLowerSlack N yt y) (minimalUpperSlack N yt y) :=
    le_antisymm hge hle
  have hs1 : ∀ j k, minimalLowerSlack N yt y j k ≤ sMin j k := fun j k ↦
    max_le (by linarith [hfeas.2.2.1 j k]) (hfeas.2.1 j k).1
  have hs2 : ∀ j k, minimalUpperSlack N yt y j k ≤ sMax j k := fun j k ↦
    max_le (by linarith [hfeas.2.2.2 j k]) (hfeas.2.1 j k).2
  have hdiff : ∑ j : J, ∑ k : K,
      (μ j k * (sMin j k - minimalLowerSlack N yt y j k) +
        ν j k * (sMax j k - minimalUpperSlack N yt y j k)) = 0 := by
    have hsum : ∑ j : J, ∑ k : K, (μ j k * sMin j k + ν j k * sMax j k) =
        ∑ j : J, ∑ k : K, (μ j k * minimalLowerSlack N yt y j k +
          ν j k * minimalUpperSlack N yt y j k) := by
      rw [fpObjective_def, fpObjective_def] at heq; linarith
    simp only [mul_sub]
    calc ∑ j : J, ∑ k : K, (μ j k * sMin j k - μ j k * minimalLowerSlack N yt y j k +
            (ν j k * sMax j k - ν j k * minimalUpperSlack N yt y j k))
        = ∑ j : J, ∑ k : K, ((μ j k * sMin j k + ν j k * sMax j k) -
            (μ j k * minimalLowerSlack N yt y j k + ν j k * minimalUpperSlack N yt y j k)) :=
          sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
      _ = (∑ j : J, ∑ k : K, (μ j k * sMin j k + ν j k * sMax j k)) -
            ∑ j : J, ∑ k : K, (μ j k * minimalLowerSlack N yt y j k +
              ν j k * minimalUpperSlack N yt y j k) := by
          simp only [sum_sub_distrib]
      _ = 0 := sub_eq_zero.2 hsum
  have hterm : ∀ j ∈ (univ : Finset J), ∑ k : K,
      (μ j k * (sMin j k - minimalLowerSlack N yt y j k) +
        ν j k * (sMax j k - minimalUpperSlack N yt y j k)) = 0 :=
    (sum_eq_zero_iff_of_nonneg fun j _ ↦ sum_nonneg fun k _ ↦
      add_nonneg (mul_nonneg (hμ j k).le (sub_nonneg.2 (hs1 j k)))
        (mul_nonneg (hν j k).le (sub_nonneg.2 (hs2 j k)))).1 hdiff
  have hjk : ∀ j k, μ j k * (sMin j k - minimalLowerSlack N yt y j k) +
      ν j k * (sMax j k - minimalUpperSlack N yt y j k) = 0 := fun j k ↦
    (sum_eq_zero_iff_of_nonneg fun k' _ ↦
      add_nonneg (mul_nonneg (hμ j k').le (sub_nonneg.2 (hs1 j k')))
        (mul_nonneg (hν j k').le (sub_nonneg.2 (hs2 j k')))).1
      (hterm j (mem_univ j)) k (mem_univ k)
  refine ⟨funext fun j ↦ funext fun k ↦ ?_, funext fun j ↦ funext fun k ↦ ?_⟩
  · have hadd := add_eq_zero_iff_of_nonneg
      (mul_nonneg (hμ j k).le (sub_nonneg.2 (hs1 j k)))
      (mul_nonneg (hν j k).le (sub_nonneg.2 (hs2 j k))) |>.1 (hjk j k)
    have hz := (mul_eq_zero.1 hadd.1).resolve_left (hμ j k).ne'
    linarith
  · have hadd := add_eq_zero_iff_of_nonneg
      (mul_nonneg (hμ j k).le (sub_nonneg.2 (hs1 j k)))
      (mul_nonneg (hν j k).le (sub_nonneg.2 (hs2 j k))) |>.1 (hjk j k)
    have hz := (mul_eq_zero.1 hadd.2).resolve_left (hν j k).ne'
    linarith

/-- Consequently, under `0 < μ, ν`, at an optimal `(PSLP(y^t))` iterate, `0 < sMin j k` iff the
lower-bound linearized constraint is strictly violated (`N.outputMinQuality j k * ... > ...`). -/
theorem sMin_pos_iff_of_isMaxOn (N : Network I L J K) {μ ν : J → K → ℝ}
    (hμ : ∀ j k, 0 < μ j k) (hν : ∀ j k, 0 < ν j k) {yt y : N.Arc → ℝ}
    {sMin sMax : J → K → ℝ}
    (hmax : IsMaxOn (fun z : (N.Arc → ℝ) × (J → K → ℝ) × (J → K → ℝ) ↦
        fpObjective N μ ν z.1 z.2.1 z.2.2)
      {z | N.IsPSLPFeasible yt z.1 z.2.1 z.2.2} (y, sMin, sMax))
    (hfeas : N.IsPSLPFeasible yt y sMin sMax) (j : J) (k : K) :
    0 < sMin j k ↔
      ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k <
        N.outputMinQuality j k * N.outputInflow y j := by
  have hs := (minimalLowerSlack_eq_of_isMaxOn N hμ hν hmax hfeas).1
  rw [hs, minimalLowerSlack, lt_max_iff]
  simp [sub_pos]

/-- Under `0 < μ, ν`, at an optimal `(PSLP(y^t))` iterate, `0 < sMax j k` iff the upper-bound
linearized constraint is strictly violated. -/
theorem sMax_pos_iff_of_isMaxOn (N : Network I L J K) {μ ν : J → K → ℝ}
    (hμ : ∀ j k, 0 < μ j k) (hν : ∀ j k, 0 < ν j k) {yt y : N.Arc → ℝ}
    {sMin sMax : J → K → ℝ}
    (hmax : IsMaxOn (fun z : (N.Arc → ℝ) × (J → K → ℝ) × (J → K → ℝ) ↦
        fpObjective N μ ν z.1 z.2.1 z.2.2)
      {z | N.IsPSLPFeasible yt z.1 z.2.1 z.2.2} (y, sMin, sMax))
    (hfeas : N.IsPSLPFeasible yt y sMin sMax) (j : J) (k : K) :
    0 < sMax j k ↔
      N.outputMaxQuality j k * N.outputInflow y j <
        ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k := by
  have hs := (minimalLowerSlack_eq_of_isMaxOn N hμ hν hmax hfeas).2
  rw [hs, minimalUpperSlack, lt_max_iff]
  simp [sub_pos]

/-- **Remark 2 (`section_analysis-arXiv.tex:408–411`, vs `SLP-F`)**: when `(SLP-F(y^t))` is
feasible and `0 ≤ μ, ν`, the optimal objective value of `(PSLP(y^t))` is at least that of
`(SLP-F(y^t))`. -/
theorem sSup_slpf_le_sSup_pslp (N : Network I L J K) {μ ν : J → K → ℝ}
    (hμ : ∀ j k, 0 ≤ μ j k) (hν : ∀ j k, 0 ≤ ν j k) (yt : N.Arc → ℝ)
    (hne : ∃ y, N.IsSLPF_Feasible yt y) :
    sSup {v | ∃ y, N.IsSLPF_Feasible yt y ∧ N.objective y = v} ≤
      sSup {v | ∃ y sMin sMax, N.IsPSLPFeasible yt y sMin sMax ∧
        fpObjective N μ ν y sMin sMax = v} := by
  obtain ⟨y₀, hy₀⟩ := hne
  refine csSup_le ⟨N.objective y₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_csSup (bddAbove_pslpObjective N hμ hν yt) ?_
  exact ⟨y, 0, 0, hy.to_isPSLPFeasible_zero, fpObjective_zero N μ ν y⟩

/-- **Remark 2 (`section_analysis-arXiv.tex:408–411`, vs `DR`)**: when `(DR(y^t))` is feasible
and `0 ≤ μ, ν`, the optimal objective value of `(PSLP(y^t))` is at least that of `(DR(y^t))`. -/
theorem sSup_dr_le_sSup_pslp (N : Network I L J K) {μ ν : J → K → ℝ}
    (hμ : ∀ j k, 0 ≤ μ j k) (hν : ∀ j k, 0 ≤ ν j k) (yt : N.Arc → ℝ)
    (hne : ∃ y, N.IsDRFeasible yt y) :
    sSup {v | ∃ y, N.IsDRFeasible yt y ∧ N.objective y = v} ≤
      sSup {v | ∃ y sMin sMax, N.IsPSLPFeasible yt y sMin sMax ∧
        fpObjective N μ ν y sMin sMax = v} := by
  rw [sSup_dr_eq_sSup_slpf]
  exact sSup_slpf_le_sSup_pslp N hμ hν yt (by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, (isDRFeasible_iff_isSLPF_Feasible N yt y).1 hy⟩)

/-- Pointwise comparison at a `(PSLP(y^t))` maximizer: any feasible iterate `yD` of `(SLP-F(y^t))`
(or `(DR(y^t))`) has `N.objective yD ≤ fpObjective N μ ν yP sMin sMax`. -/
theorem obj_slpf_le_pslp_of_isMaxOn (N : Network I L J K) (μ ν : J → K → ℝ)
    {yt yP yD : N.Arc → ℝ} {sMin sMax : J → K → ℝ}
    (hmax : IsMaxOn (fun z : (N.Arc → ℝ) × (J → K → ℝ) × (J → K → ℝ) ↦
        fpObjective N μ ν z.1 z.2.1 z.2.2)
      {z | N.IsPSLPFeasible yt z.1 z.2.1 z.2.2} (yP, sMin, sMax))
    (hD : N.IsSLPF_Feasible yt yD) :
    N.objective yD ≤ fpObjective N μ ν yP sMin sMax := by
  have hmem : (yD, (0 : J → K → ℝ), (0 : J → K → ℝ)) ∈
      {z | N.IsPSLPFeasible yt z.1 z.2.1 z.2.2} :=
    hD.to_isPSLPFeasible_zero
  simpa [fpObjective_zero] using hmax hmem

/-- Consequently, under `0 ≤ μ, ν`, the flow objective `N.objective yP` of any `(PSLP(y^t))`
maximizer dominates every `(DR(y^t))`-feasible flow `yD`. -/
theorem obj_slpf_le_y_pslp_of_isMaxOn (N : Network I L J K) {μ ν : J → K → ℝ}
    (hμ : ∀ j k, 0 ≤ μ j k) (hν : ∀ j k, 0 ≤ ν j k)
    {yt yP yD : N.Arc → ℝ} {sMin sMax : J → K → ℝ}
    (hP : N.IsPSLPFeasible yt yP sMin sMax)
    (hmax : IsMaxOn (fun z : (N.Arc → ℝ) × (J → K → ℝ) × (J → K → ℝ) ↦
        fpObjective N μ ν z.1 z.2.1 z.2.2)
      {z | N.IsPSLPFeasible yt z.1 z.2.1 z.2.2} (yP, sMin, sMax))
    (hD : N.IsDRFeasible yt yD) :
    N.objective yD ≤ N.objective yP := by
  have hD' := (isDRFeasible_iff_isSLPF_Feasible N yt yD).1 hD
  exact (obj_slpf_le_pslp_of_isMaxOn N μ ν hmax hD').trans
    (fpObjective_le_objective N hμ hν (y := yP) hP.2.1)

end PSLPObjAndBounds

section PSLPUpdate

variable {J K : Type*}

/-- Matched penalty parameter update corresponding to `(PSLP(y^t))`
(`section_analysis-arXiv.tex:377–378`): multiply `μ_{jk}` by `δ` when `sMin_{jk} > 0`
(violating the lower-bound constraint penalized by `μ_{jk}`) and multiply `ν_{jk}` by `δ` when
`sMax_{jk} > 0` (violating the upper-bound constraint penalized by `ν_{jk}`). -/
noncomputable def pslpMatchedUpdate (δ : ℝ) (sMin sMax μ ν : J → K → ℝ) :
    (J → K → ℝ) × (J → K → ℝ) :=
  (fun j k ↦ if 0 < sMin j k then δ * μ j k else μ j k,
   fun j k ↦ if 0 < sMax j k then δ * ν j k else ν j k)

theorem pslpMatchedUpdate_fst (δ : ℝ) (sMin sMax μ ν : J → K → ℝ) (j : J) (k : K) :
    (pslpMatchedUpdate δ sMin sMax μ ν).1 j k =
      if 0 < sMin j k then δ * μ j k else μ j k := rfl

theorem pslpMatchedUpdate_snd (δ : ℝ) (sMin sMax μ ν : J → K → ℝ) (j : J) (k : K) :
    (pslpMatchedUpdate δ sMin sMax μ ν).2 j k =
      if 0 < sMax j k then δ * ν j k else ν j k := rfl

theorem pslpMatchedUpdate_pos {δ : ℝ} (hδ : 0 < δ) (sMin sMax : J → K → ℝ)
    {μ ν : J → K → ℝ} (hμ : ∀ j k, 0 < μ j k) (hν : ∀ j k, 0 < ν j k) :
    (∀ j k, 0 < (pslpMatchedUpdate δ sMin sMax μ ν).1 j k) ∧
      (∀ j k, 0 < (pslpMatchedUpdate δ sMin sMax μ ν).2 j k) :=
  ⟨fun j k ↦ by
    dsimp [pslpMatchedUpdate]
    split_ifs <;> [exact mul_pos hδ (hμ j k); exact hμ j k],
   fun j k ↦ by
    dsimp [pslpMatchedUpdate]
    split_ifs <;> [exact mul_pos hδ (hν j k); exact hν j k]⟩

theorem pslpMatchedUpdate_le {δ : ℝ} (hδ : 1 ≤ δ) (sMin sMax : J → K → ℝ)
    {μ ν : J → K → ℝ} (hμ : ∀ j k, 0 ≤ μ j k) (hν : ∀ j k, 0 ≤ ν j k) :
    (∀ j k, μ j k ≤ (pslpMatchedUpdate δ sMin sMax μ ν).1 j k) ∧
      (∀ j k, ν j k ≤ (pslpMatchedUpdate δ sMin sMax μ ν).2 j k) :=
  ⟨fun j k ↦ by
    dsimp [pslpMatchedUpdate]
    split_ifs
    · calc μ j k = 1 * μ j k := (one_mul _).symm
        _ ≤ δ * μ j k := mul_le_mul_of_nonneg_right hδ (hμ j k)
    · exact le_rfl,
   fun j k ↦ by
    dsimp [pslpMatchedUpdate]
    split_ifs
    · calc ν j k = 1 * ν j k := (one_mul _).symm
        _ ≤ δ * ν j k := mul_le_mul_of_nonneg_right hδ (hν j k)
    · exact le_rfl⟩

end PSLPUpdate

/-! ### 3. Strict Separation Witness (`PSLP` vs `DR` / `SLP-F`) -/

section PSLPSeparation

/-- **Strict objective advantage of `(PSLP)` over `(DR)` / `(SLP-F)`
(`section_analysis-arXiv.tex:409`)**:
there exists a well-posed 2-input, 1-pool, 1-output pooling network `N`, a base point `yt` with
strictly positive pool outflow `0 < poolOutflow yt 0`, and positive penalty weights `μ = ν = 1`
such that `(PSLP(yt))` achieves optimal value `5 > 7/2`, strictly exceeding the optimal value
`7/2` of `(DR(yt))` and `(SLP-F(yt))`. Moreover, at `yt = 0`, `(DR(0))` admits only `y = 0`
(objective `0`) while `(PSLP(0))` achieves objective `5`. -/
theorem exists_pslp_strictly_better_than_dr :
    ∃ (N : Network (Fin 2) (Fin 1) (Fin 1) (Fin 1)) (yt yP : N.Arc → ℝ)
      (sMin sMax μ ν : Fin 1 → Fin 1 → ℝ),
      N.IsWellPosed ∧
      0 < N.poolOutflow yt 0 ∧
      (∀ j k, 0 < μ j k ∧ 0 < ν j k) ∧
      N.IsPSLPFeasible yt yP sMin sMax ∧
      (∀ yD, N.IsDRFeasible yt yD → N.objective yD < fpObjective N μ ν yP sMin sMax) ∧
      (∀ yD, N.IsDRFeasible 0 yD → N.objective yD = 0) ∧
      N.IsPSLPFeasible 0 yP sMin sMax ∧
      0 < fpObjective N μ ν yP sMin sMax := by
  let a0 : CandidateArc (Fin 2) (Fin 1) (Fin 1) := .inToPool 0 0
  let a1 : CandidateArc (Fin 2) (Fin 1) (Fin 1) := .inToPool 1 0
  let b0 : CandidateArc (Fin 2) (Fin 1) (Fin 1) := .poolToOut 0 0
  let N : Network (Fin 2) (Fin 1) (Fin 1) (Fin 1) := {
    arcs := {a0, a1, b0}
    nodeCap := fun _ ↦ 1
    arcCap := fun _ ↦ 1
    arcWeight := fun a ↦ if a = a0 then 0 else if a = a1 then -5 else 6
    inputQuality := fun i _ ↦ if i = 0 then 0 else 2
    outputMinQuality := fun _ _ ↦ 1
    outputMaxQuality := fun _ _ ↦ 2
  }
  let yP : N.Arc → ℝ := fun e ↦ if e.1 = a0 ∨ e.1 = b0 then 1 else 0
  let sMin : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let sMax : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let μ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let ν : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have ha0 : a0 ∈ N.arcs := by simp [N]
  have ha1 : a1 ∈ N.arcs := by simp [N]
  have hb0 : b0 ∈ N.arcs := by simp [N]
  have ha0a1 : a0 ≠ a1 := by decide
  have ha0b0 : a0 ≠ b0 := by decide
  have ha1b0 : a1 ≠ b0 := by decide
  have hnIJ : ∀ i : Fin 2, CandidateArc.inToOut i 0 ∉ N.arcs := fun i ↦ by fin_cases i <;> decide
  have hyP_a0 : N.flowIL yP 0 0 = 1 := by
    rw [N.flowIL_of_mem yP ha0]; dsimp [yP]; simp [a0]
  have hyP_a1 : N.flowIL yP 1 0 = 0 := by
    rw [N.flowIL_of_mem yP ha1]; dsimp [yP]; rw [ite_eq_right]
    rintro (h | h) <;> [exact ha0a1 h.symm; exact ha1b0 h]
  have hyP_b0 : N.flowLJ yP 0 0 = 1 := by
    rw [N.flowLJ_of_mem yP hb0]; dsimp [yP]; simp [b0]
  have hyP_IJ : ∀ i : Fin 2, N.flowIJ yP i 0 = 0 := fun i ↦ N.flowIJ_of_notMem yP (hnIJ i)
  have houtP : N.poolOutflow yP 0 = 1 := by
    simp [Network.poolOutflow_def, hyP_b0]
  have hpP : 0 < N.poolOutflow yP 0 := by rw [houtP]; exact zero_lt_one
  have hWell : N.IsWellPosed :=
    ⟨fun _ ↦ zero_le_one, fun _ _ ↦ zero_le_one, fun _ _ ↦ by norm_num [N]⟩
  have hlinP : N.IsLinearFlowFeasible yP := by
    refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun j ↦ ?_, fun e ↦ ?_⟩
    · fin_cases l
      simp [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two,
        hyP_a0, hyP_a1, hyP_b0]
    · fin_cases i <;> simp [Network.inputOutflow_def, hyP_a0, hyP_a1, N]
    · fin_cases l; simp [Network.poolOutflow_def, hyP_b0, N]
    · fin_cases j; simp [Network.outputInflow_def, hyP_b0, N]
    · dsimp [yP, N]; split_ifs <;> norm_num
  have hsigma : ∀ y, sigmaApprox N yP y 0 0 0 = 2 * N.flowIL y 1 0 := fun y ↦ by
    have hq : N.poolQuality yP 0 0 = 0 := by
      rw [N.poolQuality_of_pos hpP 0, houtP, Fin.sum_univ_two, hyP_a0, hyP_a1]
      simp [N]
    rw [sigmaApprox_of_pos N hpP, hq, houtP, Fin.sum_univ_two, hyP_b0]
    simp [N]
  have htau_P : ∀ y, tauApprox N yP y 0 0 0 = 2 * N.flowIL y 1 0 := fun y ↦ by
    rw [← sigmaApprox_eq_tauApprox]; exact hsigma y
  have htau_0 : ∀ y, tauApprox N 0 y 0 0 0 = 0 := fun y ↦ by
    rw [tauApprox_of_not_pos N (by simp : ¬ 0 < N.poolOutflow 0 0)]
  have ho_eq : N.outputInflow yP 0 = 1 := by
    simp [Network.outputInflow_def, hyP_b0, hyP_IJ 0, hyP_IJ 1]
  have hpslpP : N.IsPSLPFeasible yP yP sMin sMax := by
    refine ⟨hlinP, fun j k ↦ by dsimp [sMin, sMax]; norm_num, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · fin_cases j; fin_cases k
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta, htau_P, hyP_a1]
      rw [hyP_IJ 0, hyP_IJ 1, ho_eq]
      dsimp [N, sMin]; norm_num
    · fin_cases j; fin_cases k
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta, htau_P, hyP_a1]
      rw [hyP_IJ 0, hyP_IJ 1, ho_eq]
      dsimp [N, sMax]; norm_num
  have hpslp0 : N.IsPSLPFeasible 0 yP sMin sMax := by
    refine ⟨hlinP, fun j k ↦ by dsimp [sMin, sMax]; norm_num, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · fin_cases j; fin_cases k
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta, htau_0]
      rw [hyP_IJ 0, hyP_IJ 1, ho_eq]
      dsimp [N, sMin]; norm_num
    · fin_cases j; fin_cases k
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta, htau_0]
      rw [hyP_IJ 0, hyP_IJ 1, ho_eq]
      dsimp [N, sMax]; norm_num
  have hobj_formula : ∀ y : N.Arc → ℝ,
      N.objective y = -5 * N.flowIL y 1 0 + 6 * N.flowLJ y 0 0 := fun y ↦ by
    rw [N.objective_eq_sum]
    have hIJ : ∀ i : Fin 2, N.flowIJ y i 0 = 0 := fun i ↦ N.flowIJ_of_notMem y (hnIJ i)
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, hIJ 0, hIJ 1, mul_zero, add_zero]
    have hwa0 : N.arcWeight (.inToPool 0 0) = 0 := by simp [N, a0]
    have hwa1 : N.arcWeight (.inToPool 1 0) = -5 := by simp [N, a0, a1, ha0a1.symm]
    have hwb0 : N.arcWeight (.poolToOut 0 0) = 6 := by
      simp [N, a0, a1, b0, ha0b0.symm, ha1b0.symm]
    rw [hwa0, hwa1, hwb0]; ring
  have hfpP : fpObjective N μ ν yP sMin sMax = 5 := by
    rw [fpObjective_def, hobj_formula, hyP_a1, hyP_b0]
    simp [μ, ν, sMin, sMax]; norm_num
  refine ⟨N, yP, yP, sMin, sMax, μ, ν, hWell, hpP, fun j k ↦ ⟨zero_lt_one, zero_lt_one⟩,
    hpslpP, ?_, ?_, hpslp0, by rw [hfpP]; norm_num⟩
  · intro yD hDR
    have hcons : N.flowIL yD 0 0 + N.flowIL yD 1 0 = N.flowLJ yD 0 0 := by
      have h := hDR.1.conserve 0
      simpa [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two] using h
    have hcap : N.flowLJ yD 0 0 ≤ 1 := by
      have h := hDR.1.outputInflow_le 0
      have hIJ : ∀ i : Fin 2, N.flowIJ yD i 0 = 0 := fun i ↦ N.flowIJ_of_notMem yD (hnIJ i)
      simpa [Network.outputInflow_def, Fin.sum_univ_two, hIJ 0, hIJ 1, N] using h
    have hlb := hDR.2.1 0 0
    have hIJ : ∀ i : Fin 2, N.flowIJ yD i 0 = 0 := fun i ↦ N.flowIJ_of_notMem yD (hnIJ i)
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, hIJ 0, hIJ 1, mul_zero, add_zero, zero_add,
      hsigma] at hlb
    have ho : N.outputInflow yD 0 = N.flowLJ yD 0 0 := by
      simp [Network.outputInflow_def, Fin.sum_univ_two, hIJ 0, hIJ 1]
    rw [ho] at hlb
    have hl : N.outputMinQuality 0 0 = 1 := rfl
    rw [hl, one_mul] at hlb
    rw [hobj_formula, hfpP]
    linarith
  · intro yD hDR
    have hlb := hDR.2.1 0 0
    have hIJ : ∀ i : Fin 2, N.flowIJ yD i 0 = 0 := fun i ↦ N.flowIJ_of_notMem yD (hnIJ i)
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, hIJ 0, hIJ 1, mul_zero, add_zero,
      sigmaApprox_of_not_pos N (by simp : ¬ 0 < N.poolOutflow 0 0)] at hlb
    have ho : N.outputInflow yD 0 = N.flowLJ yD 0 0 := by
      simp [Network.outputInflow_def, Fin.sum_univ_two, hIJ 0, hIJ 1]
    rw [ho] at hlb
    have hl : N.outputMinQuality 0 0 = 1 := rfl
    rw [hl, one_mul] at hlb
    have hLJ0 : N.flowLJ yD 0 0 = 0 :=
      le_antisymm hlb (N.flowLJ_nonneg hDR.1.nonneg 0 0)
    have hcons : N.flowIL yD 0 0 + N.flowIL yD 1 0 = N.flowLJ yD 0 0 := by
      have h := hDR.1.conserve 0
      simpa [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two] using h
    have ha1_0 : N.flowIL yD 1 0 = 0 := by
      have h0 := N.flowIL_nonneg hDR.1.nonneg 0 0
      have h1 := N.flowIL_nonneg hDR.1.nonneg 1 0
      linarith
    rw [hobj_formula, hLJ0, ha1_0]; ring

end PSLPSeparation

/-! ### 4. Non-Degenerate Intended-Domain Pooling Witness (`haverlyNetwork`) -/

section HaverlyWitness

/-- Candidate input-to-pool arc `(0, 0)` in `haverlyNetwork`. -/
abbrev havA0 : CandidateArc (Fin 2) (Fin 1) (Fin 1) := .inToPool 0 0
/-- Candidate input-to-pool arc `(1, 0)` in `haverlyNetwork`. -/
abbrev havA1 : CandidateArc (Fin 2) (Fin 1) (Fin 1) := .inToPool 1 0
/-- Candidate pool-to-output arc `(0, 0)` in `haverlyNetwork`. -/
abbrev havB0 : CandidateArc (Fin 2) (Fin 1) (Fin 1) := .poolToOut 0 0

theorem havA0_def : havA0 = CandidateArc.inToPool 0 0 := rfl
theorem havA1_def : havA1 = CandidateArc.inToPool 1 0 := rfl
theorem havB0_def : havB0 = CandidateArc.poolToOut 0 0 := rfl

/-- Non-degenerate Haverly-style 2-input, 1-pool, 1-output pooling network with input sulfur
qualities `(1, 3)`, output specification `[0, 2]`, output demand cap `2`, and unit arc weights
`(-3, -1, 5)`. -/
def haverlyNetwork : Network (Fin 2) (Fin 1) (Fin 1) (Fin 1) where
  arcs := {havA0, havA1, havB0}
  nodeCap
    | .input _ => 10
    | .pool _ => 10
    | .output _ => 2
  arcCap _ := 10
  arcWeight a := if a = havA0 then -3 else if a = havA1 then -1 else 5
  inputQuality i _ := if i = 0 then 1 else 3
  outputMinQuality _ _ := 0
  outputMaxQuality _ _ := 2

theorem havA0_mem : havA0 ∈ haverlyNetwork.arcs := by simp [haverlyNetwork]
theorem havA1_mem : havA1 ∈ haverlyNetwork.arcs := by simp [haverlyNetwork]
theorem havB0_mem : havB0 ∈ haverlyNetwork.arcs := by simp [haverlyNetwork]
theorem havA0_ne_A1 : havA0 ≠ havA1 := by decide
theorem havA0_ne_B0 : havA0 ≠ havB0 := by decide
theorem havA1_ne_B0 : havA1 ≠ havB0 := by decide
theorem havIJ_notMem (i : Fin 2) : CandidateArc.inToOut i 0 ∉ haverlyNetwork.arcs := by
  intro h; simp only [haverlyNetwork, mem_insert, mem_singleton] at h
  rcases h with h | h | h <;> cases h

/-- Optimal flow vector `(1, 1, 2)` on `haverlyNetwork`. -/
noncomputable def haverlyYStar : haverlyNetwork.Arc → ℝ :=
  fun e ↦ if e.1 = havB0 then 2 else 1

/-- Optimal pool attribute quality `α* = 2` on `haverlyNetwork`. -/
def haverlyAlphaStar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2

theorem haverlyNetwork_isWellPosed : haverlyNetwork.IsWellPosed :=
  ⟨fun v ↦ by cases v <;> norm_num [haverlyNetwork], fun _ _ ↦ by norm_num [haverlyNetwork],
    fun _ _ ↦ by norm_num [haverlyNetwork]⟩

@[simp] theorem haverlyYStar_flowIL_0 : haverlyNetwork.flowIL haverlyYStar 0 0 = 1 := by
  rw [haverlyNetwork.flowIL_of_mem _ havA0_mem]
  exact ite_eq_right havA0_ne_B0

@[simp] theorem haverlyYStar_flowIL_1 : haverlyNetwork.flowIL haverlyYStar 1 0 = 1 := by
  rw [haverlyNetwork.flowIL_of_mem _ havA1_mem]
  exact ite_eq_right havA1_ne_B0

@[simp] theorem haverlyYStar_flowLJ : haverlyNetwork.flowLJ haverlyYStar 0 0 = 2 := by
  rw [haverlyNetwork.flowLJ_of_mem _ havB0_mem]
  exact ite_eq_left rfl

@[simp] theorem haverlyYStar_flowIJ (i : Fin 2) : haverlyNetwork.flowIJ haverlyYStar i 0 = 0 :=
  haverlyNetwork.flowIJ_of_notMem _ (havIJ_notMem i)

@[simp] theorem haverly_poolOutflow_eq : haverlyNetwork.poolOutflow haverlyYStar 0 = 2 := by
  simp [Network.poolOutflow_def]

theorem haverly_poolOutflow_pos : 0 < haverlyNetwork.poolOutflow haverlyYStar 0 := by
  rw [haverly_poolOutflow_eq]; norm_num

theorem haverly_poolQuality_eq : haverlyNetwork.poolQuality haverlyYStar 0 0 = 2 := by
  rw [haverlyNetwork.poolQuality_of_pos haverly_poolOutflow_pos, haverly_poolOutflow_eq,
    Fin.sum_univ_two]
  simp only [haverlyYStar_flowIL_0, haverlyYStar_flowIL_1]
  norm_num [haverlyNetwork]

theorem haverly_objective_eq : haverlyNetwork.objective haverlyYStar = 6 := by
  rw [haverlyNetwork.objective_eq_sum]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, haverlyYStar_flowIL_0, haverlyYStar_flowIL_1,
    haverlyYStar_flowLJ, haverlyYStar_flowIJ, mul_zero, add_zero]
  have hw0 : haverlyNetwork.arcWeight (.inToPool 0 0) = -3 := by simp [haverlyNetwork]
  have hw1 : haverlyNetwork.arcWeight (.inToPool 1 0) = -1 := by
    simp [haverlyNetwork, havA0_ne_A1.symm]
  have hw2 : haverlyNetwork.arcWeight (.poolToOut 0 0) = 5 := by
    simp [haverlyNetwork, havA0_ne_B0.symm, havA1_ne_B0.symm]
  rw [hw0, hw1, hw2]; ring

theorem haverly_isLinearFlowFeasible : haverlyNetwork.IsLinearFlowFeasible haverlyYStar := by
  refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun j ↦ ?_, fun e ↦ ?_⟩
  · fin_cases l
    simp only [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.zero_eta, haverlyYStar_flowIL_0, haverlyYStar_flowIL_1, haverlyYStar_flowLJ]
    norm_num
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hi with rfl | rfl
    · simp only [Network.inputOutflow_def, Fin.sum_univ_one, haverlyYStar_flowIL_0,
        haverlyYStar_flowIJ, add_zero]
      norm_num [haverlyNetwork]
    · simp only [Network.inputOutflow_def, Fin.sum_univ_one, haverlyYStar_flowIL_1,
        haverlyYStar_flowIJ, add_zero]
      norm_num [haverlyNetwork]
  · fin_cases l
    simp only [Network.poolOutflow_def, Fin.sum_univ_one, Fin.zero_eta, haverlyYStar_flowLJ]
    norm_num [haverlyNetwork]
  · fin_cases j
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
      haverlyYStar_flowIJ, haverlyYStar_flowLJ, add_zero, zero_add]
    norm_num [haverlyNetwork]
  · dsimp [haverlyYStar, haverlyNetwork]; split_ifs <;> norm_num

theorem haverly_isPFeasible : haverlyNetwork.IsPFeasible haverlyYStar haverlyAlphaStar := by
  refine ⟨haverly_isLinearFlowFeasible, fun l k ↦ ?_, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · fin_cases l; fin_cases k
    simp only [Fin.sum_univ_two, Fin.zero_eta, haverlyYStar_flowIL_0, haverlyYStar_flowIL_1,
      haverlyAlphaStar, haverly_poolOutflow_eq]
    norm_num [haverlyNetwork]
  · fin_cases j; fin_cases k
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
      haverlyYStar_flowIJ, haverlyYStar_flowLJ, add_zero, zero_add, haverlyAlphaStar]
    norm_num [haverlyNetwork]
  · fin_cases j; fin_cases k
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
      haverlyYStar_flowIJ, haverlyYStar_flowLJ, add_zero, zero_add, haverlyAlphaStar]
    norm_num [haverlyNetwork]

theorem haverly_isFFeasible : haverlyNetwork.IsFFeasible haverlyYStar :=
  haverly_isPFeasible.to_isFFeasible

private lemma haverly_objective_le_six {y : haverlyNetwork.Arc → ℝ}
    {αL : Fin 1 → Fin 1 → ℝ} (hfeas : haverlyNetwork.IsPFeasible y αL) :
    haverlyNetwork.objective y ≤ 6 := by
  have hcons : haverlyNetwork.flowIL y 0 0 + haverlyNetwork.flowIL y 1 0 =
      haverlyNetwork.flowLJ y 0 0 := by
    have h := hfeas.1.conserve 0
    simpa [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two] using h
  have hcap : haverlyNetwork.flowLJ y 0 0 ≤ 2 := by
    have h := hfeas.1.outputInflow_le 0
    have hIJ : ∀ i : Fin 2, haverlyNetwork.flowIJ y i 0 = 0 :=
      fun i ↦ haverlyNetwork.flowIJ_of_notMem y (havIJ_notMem i)
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, hIJ 0, hIJ 1] at h
    simpa [haverlyNetwork] using h
  have hbal := hfeas.2.1 0 0
  have hub := hfeas.2.2.2 0 0
  have hIJ : ∀ i : Fin 2, haverlyNetwork.flowIJ y i 0 = 0 :=
    fun i ↦ haverlyNetwork.flowIJ_of_notMem y (havIJ_notMem i)
  have hbal' : haverlyNetwork.flowIL y 0 0 + 3 * haverlyNetwork.flowIL y 1 0 =
      αL 0 0 * haverlyNetwork.flowLJ y 0 0 := by
    simp only [Network.poolOutflow_def, Fin.sum_univ_two, Fin.sum_univ_one] at hbal
    simpa [haverlyNetwork] using hbal
  have hub' : αL 0 0 * haverlyNetwork.flowLJ y 0 0 ≤ 2 * haverlyNetwork.flowLJ y 0 0 := by
    simp only [Network.outputInflow_def, Fin.sum_univ_two, Fin.sum_univ_one, hIJ 0, hIJ 1] at hub
    simpa [haverlyNetwork] using hub
  have hobj : haverlyNetwork.objective y =
      2 * haverlyNetwork.flowIL y 0 0 + 4 * haverlyNetwork.flowIL y 1 0 := by
    rw [haverlyNetwork.objective_eq_sum]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, hIJ 0, hIJ 1, mul_zero, add_zero]
    have hw0 : haverlyNetwork.arcWeight (.inToPool 0 0) = -3 := by simp [haverlyNetwork]
    have hw1 : haverlyNetwork.arcWeight (.inToPool 1 0) = -1 := by
      simp [haverlyNetwork, havA0_ne_A1.symm]
    have hw2 : haverlyNetwork.arcWeight (.poolToOut 0 0) = 5 := by
      simp [haverlyNetwork, havA0_ne_B0.symm, havA1_ne_B0.symm]
    rw [hw0, hw1, hw2]; linarith [hcons]
  linarith

/-- Global optimality of `(haverlyYStar, haverlyAlphaStar)` for `(P)` on `haverlyNetwork`. -/
theorem haverly_isMaxOn_P :
    IsMaxOn (fun z : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        haverlyNetwork.objective z.1)
      {z | haverlyNetwork.IsPFeasible z.1 z.2} (haverlyYStar, haverlyAlphaStar) := by
  rintro ⟨y, αL⟩ hy
  simpa [haverly_objective_eq] using haverly_objective_le_six hy

/-- Global optimality of `haverlyYStar` for `(F)` on `haverlyNetwork`. -/
theorem haverly_isMaxOn_F :
    IsMaxOn haverlyNetwork.objective {y | haverlyNetwork.IsFFeasible y} haverlyYStar :=
  fun _ hy ↦ by simpa [haverly_objective_eq] using haverly_objective_le_six hy.to_isPFeasible

private noncomputable def havV0 : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
  (Pi.single ⟨havA0, havA0_mem⟩ 1, 0)
private noncomputable def havV1 : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
  (Pi.single ⟨havA1, havA1_mem⟩ 1, 0)
private noncomputable def havV2 : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
  (Pi.single ⟨havB0, havB0_mem⟩ 1, 0)
private def havV3 : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
  (0, fun _ _ ↦ 1)

private lemma hav_decomp (v : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    v = v.1 ⟨havA0, havA0_mem⟩ • havV0 + v.1 ⟨havA1, havA1_mem⟩ • havV1 +
      v.1 ⟨havB0, havB0_mem⟩ • havV2 + v.2 0 0 • havV3 := by
  refine Prod.ext ?_ ?_
  · ext ⟨a, ha⟩
    have ha' : a = havA0 ∨ a = havA1 ∨ a = havB0 := by simpa [haverlyNetwork] using ha
    rcases ha' with rfl | rfl | rfl <;>
      simp [havV0, havV1, havV2, havV3, havA0_ne_A1.symm,
        havA0_ne_B0, havA0_ne_B0.symm, havA1_ne_B0, havA1_ne_B0.symm]
  · ext l k; fin_cases l; fin_cases k
    simp [havV0, havV1, havV2, havV3]

private lemma hav_dual_eq_zero_iff
    (L : StrongDual ℝ ((haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ))) :
    L = 0 ↔ L havV0 = 0 ∧ L havV1 = 0 ∧ L havV2 = 0 ∧ L havV3 = 0 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
  refine ContinuousLinearMap.ext fun v ↦ ?_
  conv_lhs => rw [hav_decomp v]
  simp [map_add, map_smul, h0, h1, h2, h3]

private lemma hav_flowIL_havV (e : haverlyNetwork.Arc) (i : Fin 2) :
    haverlyNetwork.flowIL (Pi.single e (1 : ℝ)) i 0 =
      if e.1 = CandidateArc.inToPool i 0 then 1 else 0 := by
  by_cases ha : CandidateArc.inToPool i 0 ∈ haverlyNetwork.arcs
  · rw [haverlyNetwork.flowIL_of_mem _ ha, Pi.single_apply]
    by_cases he : e = ⟨CandidateArc.inToPool i 0, ha⟩
    · subst he; simp
    · rw [ite_eq_right (fun h ↦ he h.symm), ite_eq_right (fun h ↦ he (Subtype.ext h))]
  · rw [haverlyNetwork.flowIL_of_notMem _ ha]
    rw [ite_eq_right (fun h ↦ ha (by rw [← h]; exact e.2))]

private lemma hav_flowLJ_havV (e : haverlyNetwork.Arc) :
    haverlyNetwork.flowLJ (Pi.single e (1 : ℝ)) 0 0 =
      if e.1 = havB0 then 1 else 0 := by
  rw [haverlyNetwork.flowLJ_of_mem _ havB0_mem, Pi.single_apply]
  by_cases he : e = ⟨havB0, havB0_mem⟩
  · subst he; simp [havB0]
  · rw [ite_eq_right (fun h ↦ he h.symm), ite_eq_right (fun h ↦ he (Subtype.ext h))]

private lemma hav_fderiv_poolBal (z : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    HasFDerivAt (fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        (∑ i : Fin 2, haverlyNetwork.inputQuality i 0 * haverlyNetwork.flowIL w.1 i 0) -
          w.2 0 0 * haverlyNetwork.poolOutflow w.1 0)
      ((∑ i : Fin 2, haverlyNetwork.inputQuality i 0 •
          ((haverlyNetwork.flowILCLM i 0).comp
            (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) -
        (z.2 0 0 • ((haverlyNetwork.poolOutflowCLM 0).comp
            (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))) +
          haverlyNetwork.poolOutflow z.1 0 •
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ) (0 : Fin 1))).comp
              (ContinuousLinearMap.snd ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))))) z := by
  have h1 : HasFDerivAt (fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
      ∑ i : Fin 2, haverlyNetwork.inputQuality i 0 * haverlyNetwork.flowIL w.1 i 0)
      (∑ i : Fin 2, haverlyNetwork.inputQuality i 0 •
        ((haverlyNetwork.flowILCLM i 0).comp
          (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) z :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((haverlyNetwork.hasFDerivAt_flowIL i 0 z.1).comp z hasFDerivAt_fst).const_mul _
  have h2a : HasFDerivAt (fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦ w.2 0 0)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ) (0 : Fin 1))).comp
        (ContinuousLinearMap.snd ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))) z :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ) (0 : Fin 1))).comp
      (ContinuousLinearMap.snd ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))).hasFDerivAt
  have h2b : HasFDerivAt (fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
      haverlyNetwork.poolOutflow w.1 0)
      ((haverlyNetwork.poolOutflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))) z :=
    (haverlyNetwork.hasFDerivAt_poolOutflow 0 z.1).comp z hasFDerivAt_fst
  exact h1.fun_sub (h2a.fun_mul h2b)

private lemma hav_fderiv_pOutUB (z : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    HasFDerivAt (pOutputBalanceIneq haverlyNetwork (Sum.inr (0, 0)))
      ((haverlyNetwork.outputMaxQuality 0 0 •
          ((haverlyNetwork.outputInflowCLM 0).comp
            (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) -
        ((∑ i : Fin 2, haverlyNetwork.inputQuality i 0 •
            ((haverlyNetwork.flowIJCLM i 0).comp
              (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) +
          (z.2 0 0 • ((haverlyNetwork.flowLJCLM 0 0).comp
              (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))) +
            haverlyNetwork.flowLJ z.1 0 0 •
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ)
                  (0 : Fin 1))).comp
                (ContinuousLinearMap.snd ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))))) z := by
  have heq : pOutputBalanceIneq haverlyNetwork (Sum.inr (0, 0)) =
      fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        haverlyNetwork.outputMaxQuality 0 0 * haverlyNetwork.outputInflow w.1 0 -
          ((∑ i : Fin 2, haverlyNetwork.inputQuality i 0 * haverlyNetwork.flowIJ w.1 i 0) +
            w.2 0 0 * haverlyNetwork.flowLJ w.1 0 0) := by
    ext w; simp
  rw [heq]
  have h1 : HasFDerivAt (fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
      haverlyNetwork.outputMaxQuality 0 0 * haverlyNetwork.outputInflow w.1 0)
      (haverlyNetwork.outputMaxQuality 0 0 •
        ((haverlyNetwork.outputInflowCLM 0).comp
          (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) z :=
    ((haverlyNetwork.hasFDerivAt_outputInflow 0 z.1).comp z hasFDerivAt_fst).const_mul _
  have h2a : HasFDerivAt (fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
      ∑ i : Fin 2, haverlyNetwork.inputQuality i 0 * haverlyNetwork.flowIJ w.1 i 0)
      (∑ i : Fin 2, haverlyNetwork.inputQuality i 0 •
        ((haverlyNetwork.flowIJCLM i 0).comp
          (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) z :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((haverlyNetwork.hasFDerivAt_flowIJ i 0 z.1).comp z hasFDerivAt_fst).const_mul _
  have h2b := hasFDerivAt_bilinearTerm haverlyNetwork 0 0 0 z
  exact h1.fun_sub (h2a.fun_add h2b)

private lemma hav_activeSet_eq :
    ∀ j, j ∉ (toNLP_P haverlyNetwork).activeSet (haverlyYStar, haverlyAlphaStar) ↔
      j ≠ Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))) ∧ j ≠ Sum.inr (Sum.inr (0, 0)) := by
  intro j
  rw [NonlinearProgram.mem_activeSet_iff]
  rcases j with (i | l | j | e | e) | (⟨j, k⟩ | ⟨j, k⟩)
  · fin_cases i
    · simp [Network.inputOutflow_def]
      norm_num [haverlyNetwork]
    · simp [Network.inputOutflow_def]
      norm_num [haverlyNetwork]
  · fin_cases l
    simp
    norm_num [haverlyNetwork]
  · fin_cases j
    simp [Network.outputInflow_def]
    norm_num [haverlyNetwork]
  · rcases e with ⟨a, ha⟩
    have ha' : a = havA0 ∨ a = havA1 ∨ a = havB0 := by simpa [haverlyNetwork] using ha
    rcases ha' with rfl | rfl | rfl
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inl, haverlyYStar, havA0_ne_B0, ↓reduceIte]
      norm_num
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inl, haverlyYStar, havA1_ne_B0, ↓reduceIte]
      norm_num
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inl, haverlyYStar, ↓reduceIte]
      norm_num
  · rcases e with ⟨a, ha⟩
    have ha' : a = havA0 ∨ a = havA1 ∨ a = havB0 := by simpa [haverlyNetwork] using ha
    rcases ha' with rfl | rfl | rfl
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inr, haverlyYStar, havA0_ne_B0, ↓reduceIte]
      norm_num [haverlyNetwork]
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inr, haverlyYStar, havA1_ne_B0, ↓reduceIte]
      norm_num [haverlyNetwork]
    · simp only [toNLP_P_ineqCon_inl, pHardProgram_ineqCon_apply,
        mcfHardProgram_ineqCon_inr_inr_inr_inr, haverlyYStar, ↓reduceIte]
      norm_num [haverlyNetwork]
  · fin_cases j; fin_cases k
    simp [Network.outputInflow_def, haverlyAlphaStar]
    norm_num [haverlyNetwork]
  · fin_cases j; fin_cases k
    simp [Network.outputInflow_def, haverlyAlphaStar]
    norm_num [haverlyNetwork]

/-- The optimal solution `(haverlyYStar, haverlyAlphaStar)` satisfies the Linear Independence
Constraint Qualification (`HasLICQ`) on `toNLP_P haverlyNetwork`: the 4 active constraints
(pool flow conservation, pool material balance, output demand cap, and output upper quality bound)
have linearly independent gradients. -/
theorem haverly_hasLICQ :
    (toNLP_P haverlyNetwork).HasLICQ (haverlyYStar, haverlyAlphaStar) := by
  rw [(toNLP_P haverlyNetwork).hasLICQ_iff_forall_sum_eq_zero]
  intro μ lam hzero hsum
  let z := (haverlyYStar, haverlyAlphaStar)
  have hlam : ∀ j, j ≠ Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))) →
      j ≠ Sum.inr (Sum.inr (0, 0)) → lam j = 0 := fun j h1 h2 ↦
    hzero j ((hav_activeSet_eq j).2 ⟨h1, h2⟩)
  have hsum' : μ (Sum.inl (Sum.inl 0)) •
        fderiv ℝ ((toNLP_P haverlyNetwork).eqCon (Sum.inl (Sum.inl 0))) z +
      μ (Sum.inl (Sum.inr (0, 0))) •
        fderiv ℝ ((toNLP_P haverlyNetwork).eqCon (Sum.inl (Sum.inr (0, 0)))) z +
      lam (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) •
        fderiv ℝ ((toNLP_P haverlyNetwork).ineqCon
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z +
      lam (Sum.inr (Sum.inr (0, 0))) •
        fderiv ℝ ((toNLP_P haverlyNetwork).ineqCon (Sum.inr (Sum.inr (0, 0)))) z = 0 := by
    have hE1 : ∑ i, μ i • fderiv ℝ ((toNLP_P haverlyNetwork).eqCon i) z =
        μ (Sum.inl (Sum.inl 0)) •
          fderiv ℝ ((toNLP_P haverlyNetwork).eqCon (Sum.inl (Sum.inl 0))) z +
        μ (Sum.inl (Sum.inr (0, 0))) •
          fderiv ℝ ((toNLP_P haverlyNetwork).eqCon (Sum.inl (Sum.inr (0, 0)))) z := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_empty,
        add_zero]
    have h1 : ∀ i : Fin 2, lam (Sum.inl (Sum.inl i)) = 0 := fun i ↦
      hlam _ (by simp) (by simp)
    have h2 : ∀ l : Fin 1, lam (Sum.inl (Sum.inr (Sum.inl l))) = 0 := fun l ↦
      hlam _ (by simp) (by simp)
    have h3 : ∀ e : haverlyNetwork.Arc,
        lam (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))) = 0 := fun e ↦
      hlam _ (by simp) (by simp)
    have h4 : ∀ e : haverlyNetwork.Arc,
        lam (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))) = 0 := fun e ↦
      hlam _ (by simp) (by simp)
    have h5 : ∀ jk : Fin 1 × Fin 1, lam (Sum.inr (Sum.inl jk)) = 0 := fun jk ↦
      hlam _ (by simp) (by simp)
    have hI1 : ∑ j, lam j • fderiv ℝ ((toNLP_P haverlyNetwork).ineqCon j) z =
        lam (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) •
          fderiv ℝ ((toNLP_P haverlyNetwork).ineqCon
            (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z +
        lam (Sum.inr (Sum.inr (0, 0))) •
          fderiv ℝ ((toNLP_P haverlyNetwork).ineqCon (Sum.inr (Sum.inr (0, 0)))) z := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one,
        h1, h2, h3, h4, h5, zero_smul, Finset.sum_const_zero, add_zero, zero_add]
    rw [hE1, hI1] at hsum
    abel_nf at hsum ⊢
    exact hsum
  have hd_cons : fderiv ℝ ((toNLP_P haverlyNetwork).eqCon (Sum.inl (Sum.inl 0))) z =
      (haverlyNetwork.poolInflowCLM 0 - haverlyNetwork.poolOutflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : (toNLP_P haverlyNetwork).eqCon (Sum.inl (Sum.inl 0)) =
        fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          haverlyNetwork.poolInflow w.1 0 - haverlyNetwork.poolOutflow w.1 0 := rfl
    rw [h]
    exact (((haverlyNetwork.hasFDerivAt_poolInflow 0 z.1).fun_sub
      (haverlyNetwork.hasFDerivAt_poolOutflow 0 z.1)).comp z hasFDerivAt_fst).fderiv
  have hd_bal : fderiv ℝ ((toNLP_P haverlyNetwork).eqCon (Sum.inl (Sum.inr (0, 0)))) z =
      (∑ i : Fin 2, haverlyNetwork.inputQuality i 0 •
          ((haverlyNetwork.flowILCLM i 0).comp
            (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) -
        (z.2 0 0 • ((haverlyNetwork.poolOutflowCLM 0).comp
            (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ))) +
          haverlyNetwork.poolOutflow z.1 0 •
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℝ) (0 : Fin 1))).comp
              (ContinuousLinearMap.snd ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)))) :=
    (hav_fderiv_poolBal z).fderiv
  have hd_out : fderiv ℝ ((toNLP_P haverlyNetwork).ineqCon
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z =
      -(haverlyNetwork.outputInflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : (toNLP_P haverlyNetwork).ineqCon (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) =
        fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          haverlyNetwork.nodeCap (.output 0) - haverlyNetwork.outputInflow w.1 0 := rfl
    rw [h]
    exact (((haverlyNetwork.hasFDerivAt_outputInflow 0 z.1).comp z hasFDerivAt_fst).const_sub
      _).fderiv
  have hd_ub : fderiv ℝ ((toNLP_P haverlyNetwork).ineqCon (Sum.inr (Sum.inr (0, 0)))) z =
      _ := (hav_fderiv_pOutUB z).fderiv
  have hv := (hav_dual_eq_zero_iff _).1 hsum'
  have ev0 := hv.1; have ev1 := hv.2.1; have ev2 := hv.2.2.1; have ev3 := hv.2.2.2
  simp only [add_apply, smul_apply, hd_cons, hd_bal, hd_out, hd_ub, sub_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    Network.poolInflowCLM_apply, Network.poolOutflowCLM_apply, Network.outputInflowCLM_apply,
    Network.flowILCLM_apply, Network.flowIJCLM_apply, Network.flowLJCLM_apply,
    havV0, havV1, havV2, havV3, hav_flowIL_havV, hav_flowLJ_havV, Network.poolInflow_def,
    Network.poolOutflow_def, Network.outputInflow_def, Network.flowIL_zero, Network.flowLJ_zero,
    Network.flowIJ_zero, Fin.sum_univ_two, Fin.sum_univ_one, havA0, havA1, havB0, havA0_ne_A1,
    havA0_ne_A1.symm, havA0_ne_B0, havA0_ne_B0.symm, havA1_ne_B0, havA1_ne_B0.symm, smul_eq_mul,
    haverlyNetwork.flowIJ_of_notMem _ (havIJ_notMem 0),
    haverlyNetwork.flowIJ_of_notMem _ (havIJ_notMem 1), z, haverlyAlphaStar] at ev0 ev1 ev2 ev3
  norm_num [haverlyNetwork, haverlyYStar_flowLJ] at ev0 ev1 ev2 ev3
  have hμ1 : μ (Sum.inl (Sum.inl 0)) = 0 := by linarith
  have hμ2 : μ (Sum.inl (Sum.inr (0, 0))) = 0 := by linarith
  have hl1 : lam (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) = 0 := by linarith
  have hl2 : lam (Sum.inr (Sum.inr (0, 0))) = 0 := by linarith
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · rcases i with (l | ⟨l, k⟩) | e
    · fin_cases l; exact hμ1
    · fin_cases l; fin_cases k; exact hμ2
    · exact e.elim
  · by_cases h1 : j = Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))
    · subst h1; exact hl1
    · by_cases h2 : j = Sum.inr (Sum.inr (0, 0))
      · subst h2; exact hl2
      · exact hlam j h1 h2

/-- Unique equality KKT multipliers for `(P)^-` on `haverlyNetwork`: `μ = (4, -1)`. -/
def havKKTEqMult : Fin 1 ⊕ (Fin 1 × Fin 1) → ℝ
  | .inl _ => 4
  | .inr _ => -1

/-- Unique inequality KKT multipliers for `(P)^-` on `haverlyNetwork`: `λ_out = 3`, `λ_ub = 1`,
and `0` elsewhere. -/
def havKKTIneqMult :
    (Fin 2 ⊕ Fin 1 ⊕ Fin 1 ⊕ haverlyNetwork.Arc ⊕ haverlyNetwork.Arc) ⊕
      ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) → ℝ
  | .inl (.inr (.inr (.inl _))) => 3
  | .inr (.inr _) => 1
  | _ => 0

theorem haverly_isKKTPoint_neg :
    (⟨(pHardProgram haverlyNetwork).obj, (pHardProgram haverlyNetwork).eqCon,
      Sum.elim (pHardProgram haverlyNetwork).ineqCon (pOutputBalanceIneq haverlyNetwork)⟩ :
      NonlinearProgram ((haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ))
        (Fin 1 ⊕ (Fin 1 × Fin 1))
        ((Fin 2 ⊕ Fin 1 ⊕ Fin 1 ⊕ haverlyNetwork.Arc ⊕ haverlyNetwork.Arc) ⊕
          ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)))).neg.IsKKTPoint
      (haverlyYStar, haverlyAlphaStar) havKKTEqMult havKKTIneqMult := by
  let P1 : NonlinearProgram ((haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ))
      (Fin 1 ⊕ (Fin 1 × Fin 1))
      ((Fin 2 ⊕ Fin 1 ⊕ Fin 1 ⊕ haverlyNetwork.Arc ⊕ haverlyNetwork.Arc) ⊕
        ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1))) :=
    ⟨(pHardProgram haverlyNetwork).obj, (pHardProgram haverlyNetwork).eqCon,
      Sum.elim (pHardProgram haverlyNetwork).ineqCon (pOutputBalanceIneq haverlyNetwork)⟩
  let z := (haverlyYStar, haverlyAlphaStar)
  have hfeasP1 : P1.neg.IsFeasible z := by
    have hz := (isFeasible_toNLP_P_iff haverlyNetwork z).2 haverly_isPFeasible
    rw [NonlinearProgram.isFeasible_iff] at hz ⊢
    exact ⟨fun i ↦ hz.1 (Sum.inl i), hz.2⟩
  have hdual : ∀ j, 0 ≤ havKKTIneqMult j := by
    rintro ((i | l | j | e | e) | (jk | jk)) <;> simp [havKKTIneqMult]
  have hcompl : ∀ j, havKKTIneqMult j * P1.neg.ineqCon j z = 0 := by
    rintro ((i | l | j | e | e) | (⟨j, k⟩ | ⟨j, k⟩))
    · simp [havKKTIneqMult]
    · simp [havKKTIneqMult]
    · obtain rfl := Subsingleton.elim j 0
      simp [havKKTIneqMult, P1, Network.outputInflow_def, z]
      norm_num [haverlyNetwork]
    · simp [havKKTIneqMult]
    · simp [havKKTIneqMult]
    · simp [havKKTIneqMult]
    · obtain rfl := Subsingleton.elim j 0
      obtain rfl := Subsingleton.elim k 0
      simp [havKKTIneqMult, P1, Network.outputInflow_def, haverlyAlphaStar, z]
      norm_num [haverlyNetwork]
  have hd_obj : fderiv ℝ P1.neg.obj z =
      -(haverlyNetwork.objectiveCLM).comp
        (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : P1.neg.obj = fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        -haverlyNetwork.objective w.1 := rfl
    rw [h]
    exact (((haverlyNetwork.hasFDerivAt_objective z.1).comp z hasFDerivAt_fst).neg).fderiv
  have hd_cons : fderiv ℝ (P1.neg.eqCon (Sum.inl 0)) z =
      (haverlyNetwork.poolInflowCLM 0 - haverlyNetwork.poolOutflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : P1.neg.eqCon (Sum.inl 0) =
        fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          haverlyNetwork.poolInflow w.1 0 - haverlyNetwork.poolOutflow w.1 0 := rfl
    rw [h]
    exact (((haverlyNetwork.hasFDerivAt_poolInflow 0 z.1).fun_sub
      (haverlyNetwork.hasFDerivAt_poolOutflow 0 z.1)).comp z hasFDerivAt_fst).fderiv
  have hd_bal : fderiv ℝ (P1.neg.eqCon (Sum.inr (0, 0))) z = _ := (hav_fderiv_poolBal z).fderiv
  have hd_out : fderiv ℝ (P1.neg.ineqCon (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z =
      -(haverlyNetwork.outputInflowCLM 0).comp
        (ContinuousLinearMap.fst ℝ (haverlyNetwork.Arc → ℝ) (Fin 1 → Fin 1 → ℝ)) := by
    have h : P1.neg.ineqCon (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0)))) =
        fun w : (haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
          haverlyNetwork.nodeCap (.output 0) - haverlyNetwork.outputInflow w.1 0 := rfl
    rw [h]
    exact (((haverlyNetwork.hasFDerivAt_outputInflow 0 z.1).comp z hasFDerivAt_fst).const_sub
      _).fderiv
  have hd_ub : fderiv ℝ (P1.neg.ineqCon (Sum.inr (Sum.inr (0, 0)))) z = _ :=
    (hav_fderiv_pOutUB z).fderiv
  have hstat : fderiv ℝ P1.neg.obj z -
      (∑ i, havKKTEqMult i • fderiv ℝ (P1.neg.eqCon i) z) -
      (∑ j, havKKTIneqMult j • fderiv ℝ (P1.neg.ineqCon j) z) = 0 := by
    have hE : ∑ i, havKKTEqMult i • fderiv ℝ (P1.neg.eqCon i) z =
        (4 : ℝ) • fderiv ℝ (P1.neg.eqCon (Sum.inl 0)) z +
          (-1 : ℝ) • fderiv ℝ (P1.neg.eqCon (Sum.inr (0, 0))) z := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, havKKTEqMult]
    have hI : ∑ j, havKKTIneqMult j • fderiv ℝ (P1.neg.ineqCon j) z =
        (3 : ℝ) • fderiv ℝ (P1.neg.ineqCon (Sum.inl (Sum.inr (Sum.inr (Sum.inl 0))))) z +
          (1 : ℝ) • fderiv ℝ (P1.neg.ineqCon (Sum.inr (Sum.inr (0, 0)))) z := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, havKKTIneqMult,
        zero_smul, Finset.sum_const_zero, add_zero, zero_add]
    rw [hE, hI, hd_obj, hd_cons, hd_bal, hd_out, hd_ub]
    rw [hav_dual_eq_zero_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [sub_apply, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
        Network.objectiveCLM_apply, Network.poolInflowCLM_apply, Network.poolOutflowCLM_apply,
        Network.outputInflowCLM_apply, Network.flowILCLM_apply, Network.flowIJCLM_apply,
        Network.flowLJCLM_apply, havV0, havV1, havV2, havV3, Network.objective_eq_sum,
        Network.poolInflow_def, Network.poolOutflow_def, Network.outputInflow_def,
        Network.flowIL_zero, Network.flowLJ_zero, Network.flowIJ_zero,
        hav_flowIL_havV, hav_flowLJ_havV, Fin.sum_univ_two, Fin.sum_univ_one,
        havA0, havA1, havB0, havA0_ne_A1, havA0_ne_A1.symm, havA0_ne_B0, havA0_ne_B0.symm,
        havA1_ne_B0, havA1_ne_B0.symm, smul_eq_mul,
        haverlyNetwork.flowIJ_of_notMem _ (havIJ_notMem 0),
        haverlyNetwork.flowIJ_of_notMem _ (havIJ_notMem 1), z, haverlyAlphaStar]
      norm_num [haverlyNetwork, haverlyYStar_flowLJ]
  exact ⟨hfeasP1, hdual, hcompl, hstat⟩

/-- Applying `isLocalMaxOn_pPenalty_of_hasLICQ` to `haverlyNetwork` at
`(haverlyYStar, haverlyAlphaStar)` shows that for any penalty weights `μ > 0` and `ν > 1`
(exceeding the KKT multipliers `0` and `1`), `((haverlyYStar, haverlyAlphaStar), 0, 0)` is a local
maximizer of `(P^p)`. -/
theorem haverly_isLocalMaxOn_pPenalty {μ ν : Fin 1 → Fin 1 → ℝ}
    (hμ : 0 < μ 0 0) (hν : 1 < ν 0 0) :
    IsLocalMaxOn
      (fun z : ((haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) ×
          (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        fpObjective haverlyNetwork μ ν z.1.1 z.2.1 z.2.2)
      {z | haverlyNetwork.IsPPenaltyFeasible z.1.1 z.1.2 z.2.1 z.2.2}
      ((haverlyYStar, haverlyAlphaStar), 0, 0) := by
  obtain ⟨p, ⟨hkkt, hpen⟩, huniq⟩ := isLocalMaxOn_pPenalty_of_hasLICQ haverlyNetwork
    haverly_isPFeasible haverly_isMaxOn_P.isLocalMaxOn haverly_hasLICQ
  have hlicqP1 :
      (⟨(pHardProgram haverlyNetwork).obj, (pHardProgram haverlyNetwork).eqCon,
        Sum.elim (pHardProgram haverlyNetwork).ineqCon (pOutputBalanceIneq haverlyNetwork)⟩ :
        NonlinearProgram ((haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ))
          (Fin 1 ⊕ (Fin 1 × Fin 1))
          ((Fin 2 ⊕ Fin 1 ⊕ Fin 1 ⊕ haverlyNetwork.Arc ⊕ haverlyNetwork.Arc) ⊕
            ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)))).neg.HasLICQ
        (haverlyYStar, haverlyAlphaStar) := by
    let P1 : NonlinearProgram ((haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ))
        (Fin 1 ⊕ (Fin 1 × Fin 1))
        ((Fin 2 ⊕ Fin 1 ⊕ Fin 1 ⊕ haverlyNetwork.Arc ⊕ haverlyNetwork.Arc) ⊕
          ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1))) :=
      ⟨(pHardProgram haverlyNetwork).obj, (pHardProgram haverlyNetwork).eqCon,
        Sum.elim (pHardProgram haverlyNetwork).ineqCon (pOutputBalanceIneq haverlyNetwork)⟩
    let e : (Fin 1 ⊕ (Fin 1 × Fin 1)) ⊕ {j // P1.ineqCon j (haverlyYStar, haverlyAlphaStar) = 0} ≃
        ((Fin 1 ⊕ (Fin 1 × Fin 1)) ⊕ Empty) ⊕
          {j // (toNLP_P haverlyNetwork).ineqCon j (haverlyYStar, haverlyAlphaStar) = 0} :=
      Equiv.sumCongr (Equiv.sumEmpty (Fin 1 ⊕ (Fin 1 × Fin 1)) Empty).symm (Equiv.refl _)
    have hcomp : Sum.elim
          (fun i ↦ fderiv ℝ ((toNLP_P haverlyNetwork).eqCon i) (haverlyYStar, haverlyAlphaStar))
          (fun j : {j // (toNLP_P haverlyNetwork).ineqCon j (haverlyYStar, haverlyAlphaStar) = 0} ↦
            fderiv ℝ ((toNLP_P haverlyNetwork).ineqCon j.1) (haverlyYStar, haverlyAlphaStar)) ∘ e =
        Sum.elim
          (fun i ↦ fderiv ℝ (P1.eqCon i) (haverlyYStar, haverlyAlphaStar))
          (fun j : {j // P1.ineqCon j (haverlyYStar, haverlyAlphaStar) = 0} ↦
            fderiv ℝ (P1.ineqCon j.1) (haverlyYStar, haverlyAlphaStar)) := by
      funext k; rcases k with i | j <;> rfl
    change P1.neg.HasLICQ (haverlyYStar, haverlyAlphaStar)
    rw [NonlinearProgram.hasLICQ_neg_iff, NonlinearProgram.hasLICQ_iff]
    exact (linearIndependent_equiv' e hcomp).2 haverly_hasLICQ
  obtain ⟨_, hlam⟩ := hkkt.unique_multipliers_of_hasLICQ hlicqP1 haverly_isKKTPoint_neg
  refine hpen μ ν (fun j k ↦ ?_) (fun j k ↦ ?_)
  · fin_cases j; fin_cases k
    rw [hlam]
    simpa [havKKTIneqMult] using hμ
  · fin_cases j; fin_cases k
    rw [hlam]
    simpa [havKKTIneqMult] using hν

/-- On `haverlyNetwork`, `(haverlyYStar, haverlyAlphaStar, 0, 0)` is NOT a local minimizer of
`(P^p)` for positive penalty weights `μ > 0, ν > 0`. -/
theorem haverly_not_isLocalMinOn_pPenalty {μ ν : Fin 1 → Fin 1 → ℝ}
    (hpos : 0 < μ 0 0 ∨ 0 < ν 0 0) :
    ¬ IsLocalMinOn
      (fun z : ((haverlyNetwork.Arc → ℝ) × (Fin 1 → Fin 1 → ℝ)) ×
          (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦
        fpObjective haverlyNetwork μ ν z.1.1 z.2.1 z.2.2)
      {z | haverlyNetwork.IsPPenaltyFeasible z.1.1 z.1.2 z.2.1 z.2.2}
      ((haverlyYStar, haverlyAlphaStar), 0, 0) :=
  not_isLocalMinOn_pPenalty haverlyNetwork ⟨0, 0, hpos⟩
    ((haverlyNetwork.isPPenaltyFeasible_zero_iff haverlyYStar haverlyAlphaStar).2
      haverly_isPFeasible)

end HaverlyWitness

end Papers.arxiv_2411_09554
