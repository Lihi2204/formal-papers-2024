module
/- Source paper attribution (adapted work):
   Adapted from Jake Buzhardt, Phanindra Tallapragada (https://arxiv.org/abs/2409.04468);
   copyright (c) 2024 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2409_04468/README.md. -/
/-
Source paper attribution (adapted work):
- Title: Controlled fluid transport by the collective motion of microrotors
- Authors: Jake Buzhardt, Phanindra Tallapragada
- Source: arXiv:2409.04468 (v1), https://arxiv.org/abs/2409.04468
- Copyright © 2024 Jake Buzhardt and Phanindra Tallapragada, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  preprint; nothing herein implies endorsement by the original authors.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Papers.arxiv_2409_04468.PolynomialChaos
/-!
# Moment-Tracking Optimal Control and Differential Dynamic Programming

This module formalizes Section 3.2 (`Optimal control formulation`) and Appendix A (`Differential
Dynamic Programming`) of Jake Buzhardt and Phanindra Tallapragada, *Controlled fluid transport by
the collective motion of microrotors* (`arXiv:2409.04468v1`), under standard Lean axioms:

* Quadratic moment-tracking stage and terminal losses `Dynamics.momentStageLoss` and
  `Dynamics.momentTerminalLoss`, positive-semidefinite nonnegativity, positive-definite zero-loss
  iff characterizations, and the finite-horizon objective `Dynamics.horizonStageSum` along
  `Dynamics.stateRollout` and `Dynamics.rolledOutOutput`.
* Backward Bellman value recursion `Dynamics.bellmanStep` and `Dynamics.bellmanCostToGo`,
  boundedness-below of stagewise infima, global open-loop lower bounds, and closed-loop dynamic
  programming optimality via `Dynamics.feedbackStateRollout` and `Dynamics.feedbackControlSeq`.
* DDP action-value `Dynamics.ddpActionValue`, derivative blocks `Dynamics.ddpQX`, `Dynamics.ddpQu`,
  `Dynamics.ddpQXX`, `Dynamics.ddpQuu`, `Dynamics.ddpQXu`, the exact `C^2` chain-rule theorem
  `Dynamics.ddpActionValue_partials_eq_blocks`, quadratic model `Dynamics.ddpQuadModel`, unique
  minimizer `Dynamics.ddpOptimalDeltaU`, Riccati value reduction, and strict line-search descent for
  `Dynamics.ddpLineSearchControl` on `\alpha \in (0, 2)`.
* Exact first and second partial derivatives of `Dynamics.GPCBasis.mean`, `Dynamics.GPCBasis.cov`,
  and diagonal-weight `Dynamics.momentStageLoss`, together with the zero-target Hessian agreement
  theorem and Gaussian Hermite counterexamples for the printed formulas in Appendix A.1.

## Main declarations

* `Dynamics.momentStageLoss`, `Dynamics.momentTerminalLoss`, `Dynamics.momentStageLoss_nonneg`,
  `Dynamics.momentTerminalLoss_nonneg`, `Dynamics.momentStageLoss_eq_zero_iff`,
  `Dynamics.momentTerminalLoss_eq_zero_iff`, `Dynamics.horizonStageSum`,
  `Dynamics.horizonStageSum_congr_control`, `Dynamics.horizonStageSum_nonneg`
* `Dynamics.bellmanStep`, `Dynamics.bellmanCostToGo`, `Dynamics.bddBelow_bellmanCostToGo_range`,
  `Dynamics.bellmanCostToGo_nonneg`, `Dynamics.bellmanCostToGo_zero_le_horizonStageSum`,
  `Dynamics.feedbackStateRollout`, `Dynamics.feedbackControlSeq`,
  `Dynamics.feedbackControlSeq_optimal_of_bellman`
* `Dynamics.ddpActionValue`, `Dynamics.ddpQX`, `Dynamics.ddpQu`, `Dynamics.ddpQXX`,
  `Dynamics.ddpQuu`, `Dynamics.ddpQXu`, `Dynamics.ddpActionValue_partials_eq_blocks`,
  `Dynamics.ddpQuadModel`, `Dynamics.ddpOptimalDeltaU`, `Dynamics.ddpLineSearchControl`,
  `Dynamics.ddpQuadModel_sub_optimal`, `Dynamics.ddpQuadModel_optimal_le`,
  `Dynamics.ddpQuadModel_optimal_lt_of_ne`, `Dynamics.ddpQuadModel_optimal_eq`,
  `Dynamics.ddpQuadModel_lineSearch_zero_eq`, `Dynamics.ddpQuadModel_lineSearch_zero_neg`
* `Dynamics.firstPartial`, `Dynamics.secondPartial`, `Dynamics.updateGPCState`,
  `Dynamics.GPCBasis.hasDerivAt_mean_updateGPCState`,
  `Dynamics.GPCBasis.hasDerivAt_second_mean_updateGPCState`, `Dynamics.GPCBasis.covFirstPartial`,
  `Dynamics.GPCBasis.hasDerivAt_cov_updateGPCState`, `Dynamics.GPCBasis.covSecondPartial`,
  `Dynamics.GPCBasis.hasDerivAt_second_cov_updateGPCState`,
  `Dynamics.hasDerivAt_momentStageLoss_diagonal_state`,
  `Dynamics.secondPartial_momentStageLoss_diagonal_state`,
  `Dynamics.deriv_firstPartial_momentStageLoss_control_eq_zero`,
  `Dynamics.firstPartial_momentStageLoss_control`, `Dynamics.secondPartial_momentStageLoss_control`,
  `Dynamics.printedDiagLossGradX`, `Dynamics.printedDiagLossHessXX`,
  `Dynamics.secondPartial_momentStageLoss_eq_printedDiagLossHessXX_of_zero_or_linear`,
  `Dynamics.planarGPCMomentMap`, `Dynamics.disproof_printed_eq_lX_on_gaussianHermite`,
  `Dynamics.disproof_printed_eq_lXX_on_gaussianHermite`

## Source correspondence

- `main.tex`:
  - `\label{sec:gpc_optimalcontrol}`, `\label{eq:disc_dyn2}` (lines 373–400):
    `Dynamics.momentStageLoss`, `Dynamics.momentTerminalLoss`, `Dynamics.horizonStageSum`.
  - `\label{sec:ddp}`, `\label{eq:ddp_qgrads}` (lines 678–710): `Dynamics.bellmanStep`,
    `Dynamics.bellmanCostToGo`, `Dynamics.feedbackControlSeq_optimal_of_bellman`,
    `Dynamics.ddpActionValue_partials_eq_blocks`, `Dynamics.ddpQuadModel_sub_optimal`,
    `Dynamics.ddpQuadModel_optimal_eq`, `Dynamics.ddpQuadModel_lineSearch_zero_neg`.
  - Appendix A.1, `\label{eq:lXX}` (lines 766–783):
    `Dynamics.hasDerivAt_momentStageLoss_diagonal_state`,
    `Dynamics.secondPartial_momentStageLoss_diagonal_state`, `Dynamics.printedDiagLossGradX`,
    `Dynamics.printedDiagLossHessXX`,
    `Dynamics.secondPartial_momentStageLoss_eq_printedDiagLossHessXX_of_zero_or_linear`,
    `Dynamics.disproof_printed_eq_lX_on_gaussianHermite`,
    `Dynamics.disproof_printed_eq_lXX_on_gaussianHermite`.

## Formalization Notes

Appendix A.1 contains two statement discrepancies in `\label{eq:lX}` and `\label{eq:lXX}`:
1. Display `\label{eq:lX}` omits the factor `M_j(X)` in its first term; the exact derivative is
   `\sum_j (2 S_{jj} M_j(X) \frac{\partial M_j}{\partial X_i} -
   2 S_{jj} y_{\mathrm{ref}, j} \frac{\partial M_j}{\partial X_i})`
   (`Dynamics.hasDerivAt_momentStageLoss_diagonal_state`), whereas the printed formula evaluates to
   `0.004 \ne 0` at a target-mean state on `gaussianHermiteGPCBasis 2 3`
   (`Dynamics.disproof_printed_eq_lX_on_gaussianHermite`).
2. Display `\label{eq:lXX}` multiplies `\frac{\partial^2 M_k}{\partial X_i \partial X_j}` by
   `M_k(X)` rather than `M_k(X) - y_{\mathrm{ref}, k}`
   (`Dynamics.secondPartial_momentStageLoss_diagonal_state`). The two expressions agree whenever
   `y_{\mathrm{ref}, k} = 0` on all nonlinear moment components, as in Sections 4 and 6
   (`Dynamics.secondPartial_momentStageLoss_eq_printedDiagLossHessXX_of_zero_or_linear`), and
   differ by `-0.0001` along the first Hermite mode when target variances equal `0.025`
   (`Dynamics.disproof_printed_eq_lXX_on_gaussianHermite`).
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2409_04468

open PaperLib.Dynamics

/-! ### Moment-Tracking Quadratic Costs and Discrete-Time Horizon Objective -/

section MomentTrackingCosts

variable {XType m nc : Type*} [Fintype m] [Fintype nc]

/-- In-horizon quadratic moment-tracking and control-effort stage cost
`l(X, u) = (M(X) - y_{\mathrm{ref}})^T S (M(X) - y_{\mathrm{ref}}) + u^T R u`. -/
def momentStageLoss (M : XType → m → ℝ) (yRef : m → ℝ) (S : Matrix m m ℝ) (R : Matrix nc nc ℝ)
    (X : XType) (u : nc → ℝ) : ℝ :=
  dotProduct (M X - yRef) (S *ᵥ (M X - yRef)) + dotProduct u (R *ᵥ u)
lemma momentStageLoss_def (M : XType → m → ℝ) (yRef : m → ℝ) (S : Matrix m m ℝ)
    (R : Matrix nc nc ℝ) (X : XType) (u : nc → ℝ) :
    momentStageLoss M yRef S R X u =
      dotProduct (M X - yRef) (S *ᵥ (M X - yRef)) + dotProduct u (R *ᵥ u) := rfl

omit [Fintype nc] in
/-- Terminal quadratic moment-tracking cost
`l_H(X) = (M(X) - y_{\mathrm{ref}})^T S_H (M(X) - y_{\mathrm{ref}})`. -/
def momentTerminalLoss (M : XType → m → ℝ) (yRef : m → ℝ) (SH : Matrix m m ℝ) (X : XType) : ℝ :=
  dotProduct (M X - yRef) (SH *ᵥ (M X - yRef))
omit [Fintype nc] in
lemma momentTerminalLoss_def (M : XType → m → ℝ) (yRef : m → ℝ) (SH : Matrix m m ℝ) (X : XType) :
    momentTerminalLoss M yRef SH X = dotProduct (M X - yRef) (SH *ᵥ (M X - yRef)) := rfl

/-- Decomposition of `momentStageLoss` into `momentTerminalLoss` with weight `S` plus `u^T R u`. -/
theorem momentStageLoss_eq_add (M : XType → m → ℝ) (yRef : m → ℝ) (S : Matrix m m ℝ)
    (R : Matrix nc nc ℝ) (X : XType) (u : nc → ℝ) :
    momentStageLoss M yRef S R X u = momentTerminalLoss M yRef S X + dotProduct u (R *ᵥ u) := rfl

@[simp, grind =] lemma momentStageLoss_zero_control (M : XType → m → ℝ) (yRef : m → ℝ)
    (S : Matrix m m ℝ) (R : Matrix nc nc ℝ) (X : XType) :
    momentStageLoss M yRef S R X 0 = momentTerminalLoss M yRef S X := by
  simp [momentStageLoss_def, momentTerminalLoss_def]

omit [Fintype nc] in
/-- Nonnegativity of `momentTerminalLoss` under positive semidefiniteness of `SH`. -/
theorem momentTerminalLoss_nonneg {M : XType → m → ℝ} {yRef : m → ℝ} {SH : Matrix m m ℝ}
    (hSH : SH.PosSemidef) (X : XType) : 0 ≤ momentTerminalLoss M yRef SH X := by
  simpa [momentTerminalLoss_def] using hSH.dotProduct_mulVec_nonneg (M X - yRef)

/-- Nonnegativity of `momentStageLoss` under positive semidefiniteness of `S` and `R`. -/
theorem momentStageLoss_nonneg {M : XType → m → ℝ} {yRef : m → ℝ} {S : Matrix m m ℝ}
    {R : Matrix nc nc ℝ} (hS : S.PosSemidef) (hR : R.PosSemidef) (X : XType) (u : nc → ℝ) :
    0 ≤ momentStageLoss M yRef S R X u :=
  add_nonneg (momentTerminalLoss_nonneg hS X) (by simpa using hR.dotProduct_mulVec_nonneg u)

omit [Fintype nc] in
/-- Under positive definiteness of `SH`, `momentTerminalLoss` vanishes iff `M X = yRef`. -/
theorem momentTerminalLoss_eq_zero_iff {M : XType → m → ℝ} {yRef : m → ℝ} {SH : Matrix m m ℝ}
    (hSH : SH.PosDef) (X : XType) : momentTerminalLoss M yRef SH X = 0 ↔ M X = yRef := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ by simp [momentTerminalLoss_def, hEq]⟩
  by_contra hne
  exact (by simpa [momentTerminalLoss_def] using
    hSH.dotProduct_mulVec_pos (sub_ne_zero.mpr hne) : 0 < momentTerminalLoss M yRef SH X).ne' h0

/-- Under positive definiteness of `S` and `R`, `momentStageLoss` vanishes iff `M X = yRef` and
`u = 0`. -/
theorem momentStageLoss_eq_zero_iff {M : XType → m → ℝ} {yRef : m → ℝ} {S : Matrix m m ℝ}
    {R : Matrix nc nc ℝ} (hS : S.PosDef) (hR : R.PosDef) (X : XType) (u : nc → ℝ) :
    momentStageLoss M yRef S R X u = 0 ↔ M X = yRef ∧ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hM, hu⟩ ↦ by simp [momentStageLoss_def, hM, hu]⟩
  have h1 : 0 ≤ momentTerminalLoss M yRef S X := momentTerminalLoss_nonneg hS.posSemidef X
  have h2 : 0 ≤ dotProduct u (R *ᵥ u) := by simpa using hR.posSemidef.dotProduct_mulVec_nonneg u
  rw [momentStageLoss_eq_add] at h0
  refine ⟨(momentTerminalLoss_eq_zero_iff hS X).mp (by linarith), ?_⟩
  by_contra hne
  exact (by simpa using hR.dotProduct_mulVec_pos hne : 0 < dotProduct u (R *ᵥ u)).ne' (by linarith)

end MomentTrackingCosts

/-! ### Discrete-Time Horizon Objective and Bellman Dynamic Programming Optimality -/

section BellmanOptimality

variable {S U : Type*}

/-- Discrete-time finite-horizon cumulative objective
`\sum_{t=0}^{H-1} l_t(X_t, u_t) + l_H(X_H)` evaluated along `Dynamics.stateRollout F X₀ u`. -/
def horizonStageSum (F : ℕ → S → U → S) (l : ℕ → S → U → ℝ) (lH : S → ℝ)
    (H : ℕ) (X₀ : S) (u : ℕ → U) : ℝ :=
  (∑ t ∈ Finset.range H, l t (stateRollout F X₀ u t) (u t)) + lH (stateRollout F X₀ u H)
lemma horizonStageSum_def (F : ℕ → S → U → S) (l : ℕ → S → U → ℝ) (lH : S → ℝ)
    (H : ℕ) (X₀ : S) (u : ℕ → U) :
    horizonStageSum F l lH H X₀ u =
      (∑ t ∈ Finset.range H, l t (stateRollout F X₀ u t) (u t)) +
        lH (stateRollout F X₀ u H) := rfl

@[simp, grind =] lemma horizonStageSum_zero (F : ℕ → S → U → S) (l : ℕ → S → U → ℝ)
    (lH : S → ℝ) (X₀ : S) (u : ℕ → U) : horizonStageSum F l lH 0 X₀ u = lH X₀ := by
  simp [horizonStageSum_def]

/-- Representation of `horizonStageSum` via `Dynamics.rolledOutOutput` along the horizon. -/
theorem horizonStageSum_eq_sum_rolledOutOutput (F : ℕ → S → U → S) (l : ℕ → S → U → ℝ)
    (lH : S → ℝ) (H : ℕ) (X₀ : S) (u : ℕ → U) :
    horizonStageSum F l lH H X₀ u =
      (∑ t ∈ Finset.range H, rolledOutOutput l F X₀ u t) + lH (stateRollout F X₀ u H) := rfl

/-- Strict causality of `horizonStageSum`: the `H`-step cumulative objective depends only on the
control inputs `u t` at times `t < H`. -/
theorem horizonStageSum_congr_control {F : ℕ → S → U → S} {l : ℕ → S → U → ℝ} {lH : S → ℝ}
    {H : ℕ} {X₀ : S} {u₁ u₂ : ℕ → U} (hu : ∀ t < H, u₁ t = u₂ t) :
    horizonStageSum F l lH H X₀ u₁ = horizonStageSum F l lH H X₀ u₂ := by
  rw [horizonStageSum_eq_sum_rolledOutOutput, horizonStageSum_eq_sum_rolledOutOutput]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ rolledOutOutput_congr_control fun s hs ↦ ?_
    exact hu s (Nat.lt_of_le_of_lt hs (Finset.mem_range.mp ht))
  · exact congrArg lH (stateRollout_congr_control hu)

/-- Nonnegativity of `horizonStageSum` whenever all stage and terminal costs are nonnegative. -/
theorem horizonStageSum_nonneg (F : ℕ → S → U → S) {l : ℕ → S → U → ℝ} {lH : S → ℝ}
    (hl : ∀ t X u, 0 ≤ l t X u) (hlH : ∀ X, 0 ≤ lH X) (H : ℕ) (X₀ : S) (u : ℕ → U) :
    0 ≤ horizonStageSum F l lH H X₀ u :=
  add_nonneg (Finset.sum_nonneg fun t _ ↦ hl t _ _) (hlH _)

/-- One-step Bellman dynamic programming operator
`(\mathcal{T} V')(X) = \inf_u \{ l(X, u) + V'(F(X, u)) \}`. -/
noncomputable def bellmanStep (F : S → U → S) (l : S → U → ℝ) (Vnext : S → ℝ) (X : S) : ℝ :=
  sInf (Set.range fun u ↦ l X u + Vnext (F X u))
lemma bellmanStep_def (F : S → U → S) (l : S → U → ℝ) (Vnext : S → ℝ) (X : S) :
    bellmanStep F l Vnext X = sInf (Set.range fun u ↦ l X u + Vnext (F X u)) := rfl

/-- Backward Bellman value recursion `V(X_t, t)` on horizon `H`: equals `lH X` at `t = H` (and for
`H ≤ t`), and satisfies `V_t(X) = \inf_u \{ l_t(X, u) + V_{t+1}(F_t(X, u)) \}` for `t < H`. -/
noncomputable def bellmanCostToGo (F : ℕ → S → U → S) (l : ℕ → S → U → ℝ)
    (lH : S → ℝ) (H t : ℕ) (X : S) : ℝ :=
  Nat.rec (motive := fun _ ↦ S → ℝ) lH
    (fun r V Y ↦ bellmanStep (F (H - (r + 1))) (l (H - (r + 1))) V Y) (H - t) X
lemma bellmanCostToGo_def (F : ℕ → S → U → S) (l : ℕ → S → U → ℝ)
    (lH : S → ℝ) (H t : ℕ) (X : S) :
    bellmanCostToGo F l lH H t X =
      Nat.rec (motive := fun _ ↦ S → ℝ) lH
        (fun r V Y ↦ bellmanStep (F (H - (r + 1))) (l (H - (r + 1))) V Y) (H - t) X := rfl

@[simp, grind =] theorem bellmanCostToGo_terminal (F : ℕ → S → U → S) (l : ℕ → S → U → ℝ)
    (lH : S → ℝ) (H : ℕ) (X : S) : bellmanCostToGo F l lH H H X = lH X := by
  simp [bellmanCostToGo_def]

/-- Backward Bellman dynamic programming equation for `t < H`. -/
theorem bellmanCostToGo_of_lt (F : ℕ → S → U → S) (l : ℕ → S → U → ℝ) (lH : S → ℝ)
    {H t : ℕ} (ht : t < H) (X : S) :
    bellmanCostToGo F l lH H t X =
      bellmanStep (F t) (l t) (bellmanCostToGo F l lH H (t + 1)) X := by
  have hsub : H - t = (H - (t + 1)) + 1 := by omega
  have hidx : H - ((H - (t + 1)) + 1) = t := by omega
  nth_rw 1 [bellmanCostToGo_def]; rw [hsub]; dsimp only; rw [hidx]; rfl

private lemma bellmanRec_bddBelow [Nonempty U] (F : ℕ → S → U → S)
    {l : ℕ → S → U → ℝ} {lH : S → ℝ}
    (hl : ∀ t, ∃ c, ∀ X u, c ≤ l t X u) (hlH : ∃ cH, ∀ X, cH ≤ lH X) (H r : ℕ) :
    ∃ C, ∀ X, C ≤ Nat.rec (motive := fun _ ↦ S → ℝ) lH
      (fun k V Y ↦ bellmanStep (F (H - (k + 1))) (l (H - (k + 1))) V Y) r X := by
  induction r with
  | zero => exact hlH
  | succ r ih =>
    obtain ⟨c, hc⟩ := hl (H - (r + 1)); obtain ⟨C, hC⟩ := ih
    refine ⟨c + C, fun X ↦ le_csInf (Set.range_nonempty _) ?_⟩
    rintro _ ⟨u, rfl⟩; exact add_le_add (hc X u) (hC _)

/-- Uniform lower bounds on `l` and `lH` guarantee `BddBelow` of every Bellman minimization set. -/
theorem bddBelow_bellmanCostToGo_range [Nonempty U] (F : ℕ → S → U → S)
    {l : ℕ → S → U → ℝ} {lH : S → ℝ}
    (hl : ∀ t, ∃ c, ∀ X u, c ≤ l t X u) (hlH : ∃ cH, ∀ X, cH ≤ lH X) (H t : ℕ) (X : S) :
    BddBelow (Set.range fun u ↦ l t X u + bellmanCostToGo F l lH H (t + 1) (F t X u)) := by
  obtain ⟨c, hc⟩ := hl t
  obtain ⟨C, hC⟩ := bellmanRec_bddBelow F hl hlH H (H - (t + 1))
  refine ⟨c + C, ?_⟩; rintro _ ⟨u, rfl⟩; exact add_le_add (hc X u) (hC (F t X u))

/-- One-step Bellman optimality inequality for `t < H` under boundedness-below of `l` and `lH`. -/
theorem bellmanCostToGo_le_step [Nonempty U] (F : ℕ → S → U → S)
    {l : ℕ → S → U → ℝ} {lH : S → ℝ}
    (hl : ∀ t, ∃ c, ∀ X u, c ≤ l t X u) (hlH : ∃ cH, ∀ X, cH ≤ lH X)
    {H t : ℕ} (ht : t < H) (X : S) (u : U) :
    bellmanCostToGo F l lH H t X ≤
      l t X u + bellmanCostToGo F l lH H (t + 1) (F t X u) := by
  rw [bellmanCostToGo_of_lt F l lH ht X, bellmanStep_def]
  exact csInf_le (bddBelow_bellmanCostToGo_range F hl hlH H t X) ⟨u, rfl⟩

/-- Nonnegativity of `bellmanCostToGo` for nonnegative stage and terminal costs. -/
theorem bellmanCostToGo_nonneg [Nonempty U] (F : ℕ → S → U → S)
    {l : ℕ → S → U → ℝ} {lH : S → ℝ}
    (hl : ∀ t X u, 0 ≤ l t X u) (hlH : ∀ X, 0 ≤ lH X) (H t : ℕ) (X : S) :
    0 ≤ bellmanCostToGo F l lH H t X := by
  rw [bellmanCostToGo_def]
  induction H - t generalizing X with
  | zero => exact hlH X
  | succ r ih =>
    refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨u, rfl⟩; exact add_nonneg (hl _ X u) (ih _)

/-- Bellman dynamic programming lower bound: when `l` and `lH` are bounded below, the initial
cost-to-go `bellmanCostToGo F l lH H 0 X₀` bounds `horizonStageSum F l lH H X₀ u` below
across all control sequences `u : ℕ → U`. -/
theorem bellmanCostToGo_zero_le_horizonStageSum [Nonempty U] (F : ℕ → S → U → S)
    {l : ℕ → S → U → ℝ} {lH : S → ℝ}
    (hl : ∀ t, ∃ c, ∀ X u, c ≤ l t X u) (hlH : ∃ cH, ∀ X, cH ≤ lH X)
    (H : ℕ) (X₀ : S) (u : ℕ → U) :
    bellmanCostToGo F l lH H 0 X₀ ≤ horizonStageSum F l lH H X₀ u := by
  have hstep : ∀ t ∈ Finset.range H,
      bellmanCostToGo F l lH H t (stateRollout F X₀ u t) -
        bellmanCostToGo F l lH H (t + 1) (stateRollout F X₀ u (t + 1)) ≤
      l t (stateRollout F X₀ u t) (u t) := by
    intro t ht
    have hle := bellmanCostToGo_le_step F hl hlH (Finset.mem_range.mp ht)
      (stateRollout F X₀ u t) (u t)
    rw [stateRollout_succ]; linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub' (fun t ↦ bellmanCostToGo F l lH H t (stateRollout F X₀ u t)) H,
    stateRollout_zero, bellmanCostToGo_terminal] at hsum
  rw [horizonStageSum_def]; linarith

/-- Nonnegative-cost specialization of the Bellman lower bound. -/
theorem bellmanCostToGo_zero_le_horizonStageSum_of_nonneg [Nonempty U] (F : ℕ → S → U → S)
    {l : ℕ → S → U → ℝ} {lH : S → ℝ}
    (hl : ∀ t X u, 0 ≤ l t X u) (hlH : ∀ X, 0 ≤ lH X) (H : ℕ) (X₀ : S) (u : ℕ → U) :
    bellmanCostToGo F l lH H 0 X₀ ≤ horizonStageSum F l lH H X₀ u :=
  bellmanCostToGo_zero_le_horizonStageSum F (fun t ↦ ⟨0, hl t⟩) ⟨0, hlH⟩ H X₀ u

/-- Closed-loop state trajectory generated by a state-feedback policy `π : ℕ → S → U` from `X₀`. -/
def feedbackStateRollout (F : ℕ → S → U → S) (π : ℕ → S → U) (X₀ : S) : ℕ → S
  | 0 => X₀
  | k + 1 => F k (feedbackStateRollout F π X₀ k) (π k (feedbackStateRollout F π X₀ k))

@[simp, grind =] lemma feedbackStateRollout_zero (F : ℕ → S → U → S) (π : ℕ → S → U) (X₀ : S) :
    feedbackStateRollout F π X₀ 0 = X₀ := rfl
@[simp, grind =] lemma feedbackStateRollout_succ (F : ℕ → S → U → S) (π : ℕ → S → U)
    (X₀ : S) (k : ℕ) :
    feedbackStateRollout F π X₀ (k + 1) =
      F k (feedbackStateRollout F π X₀ k) (π k (feedbackStateRollout F π X₀ k)) := rfl

/-- Open-loop control sequence realized by executing a feedback policy `π : ℕ → S → U` from `X₀`. -/
def feedbackControlSeq (F : ℕ → S → U → S) (π : ℕ → S → U) (X₀ : S) (k : ℕ) : U :=
  π k (feedbackStateRollout F π X₀ k)
lemma feedbackControlSeq_def (F : ℕ → S → U → S) (π : ℕ → S → U) (X₀ : S) (k : ℕ) :
    feedbackControlSeq F π X₀ k = π k (feedbackStateRollout F π X₀ k) := rfl

@[simp, grind =] theorem stateRollout_feedbackControlSeq (F : ℕ → S → U → S)
    (π : ℕ → S → U) (X₀ : S) :
    stateRollout F X₀ (feedbackControlSeq F π X₀) = feedbackStateRollout F π X₀ := by
  ext k; induction k with
  | zero => rfl
  | succ k ih => rw [stateRollout_succ, feedbackStateRollout_succ, feedbackControlSeq_def, ih]

/-- Dynamic programming verification theorem: if a feedback policy `π : ℕ → S → U` attains the
stagewise Bellman value along its closed-loop trajectory for every `t < H`, then its cumulative
cost equals `bellmanCostToGo F l lH H 0 X₀` and is globally minimal among all open-loop controls
and all closed-loop feedback policies. -/
theorem feedbackControlSeq_optimal_of_bellman [Nonempty U] (F : ℕ → S → U → S)
    {l : ℕ → S → U → ℝ} {lH : S → ℝ}
    (hl : ∀ t, ∃ c, ∀ X u, c ≤ l t X u) (hlH : ∃ cH, ∀ X, cH ≤ lH X)
    {H : ℕ} {X₀ : S} {π : ℕ → S → U}
    (hπ : ∀ t < H,
      bellmanCostToGo F l lH H t (feedbackStateRollout F π X₀ t) =
        l t (feedbackStateRollout F π X₀ t) (π t (feedbackStateRollout F π X₀ t)) +
          bellmanCostToGo F l lH H (t + 1)
            (F t (feedbackStateRollout F π X₀ t) (π t (feedbackStateRollout F π X₀ t)))) :
    horizonStageSum F l lH H X₀ (feedbackControlSeq F π X₀) =
        bellmanCostToGo F l lH H 0 X₀ ∧
      (∀ u : ℕ → U,
        horizonStageSum F l lH H X₀ (feedbackControlSeq F π X₀) ≤
          horizonStageSum F l lH H X₀ u) ∧
      (∀ π' : ℕ → S → U,
        horizonStageSum F l lH H X₀ (feedbackControlSeq F π X₀) ≤
          horizonStageSum F l lH H X₀ (feedbackControlSeq F π' X₀)) := by
  have hval : horizonStageSum F l lH H X₀ (feedbackControlSeq F π X₀) =
      bellmanCostToGo F l lH H 0 X₀ := by
    have htel : ∀ t ∈ Finset.range H,
        l t (feedbackStateRollout F π X₀ t) (feedbackControlSeq F π X₀ t) =
          bellmanCostToGo F l lH H t (feedbackStateRollout F π X₀ t) -
            bellmanCostToGo F l lH H (t + 1) (feedbackStateRollout F π X₀ (t + 1)) := by
      intro t ht; have h := hπ t (Finset.mem_range.mp ht)
      rw [feedbackStateRollout_succ, feedbackControlSeq_def]; linarith
    rw [horizonStageSum_def, stateRollout_feedbackControlSeq, Finset.sum_congr rfl htel,
      Finset.sum_range_sub' (fun t ↦ bellmanCostToGo F l lH H t (feedbackStateRollout F π X₀ t)) H,
      feedbackStateRollout_zero, bellmanCostToGo_terminal]; ring
  exact ⟨hval, fun u ↦ hval ▸ bellmanCostToGo_zero_le_horizonStageSum F hl hlH H X₀ u,
    fun π' ↦ hval ▸
      bellmanCostToGo_zero_le_horizonStageSum F hl hlH H X₀ (feedbackControlSeq F π' X₀)⟩

end BellmanOptimality

/-! ### DDP Quadratic Expansion, Chain-Rule Derivatives, and Optimal Control Update -/

section DDPBlocks

/-- Action-value function `Q(X, u) = l(X, u) + V'(F(X, u))` differentiated in DDP backward
passes. -/
def ddpActionValue {S U : Type*} (l : S → U → ℝ) (F : S → U → S)
    (Vnext : S → ℝ) (X : S) (u : U) : ℝ := l X u + Vnext (F X u)
lemma ddpActionValue_def {S U : Type*} (l : S → U → ℝ) (F : S → U → S)
    (Vnext : S → ℝ) (X : S) (u : U) : ddpActionValue l F Vnext X u = l X u + Vnext (F X u) := rfl

variable {n nc : Type*} [Fintype n]

/-- DDP state-gradient block `Q_X = l_X + F_X^T V'_X`. -/
def ddpQX (lX : n → ℝ) (FX : Matrix n n ℝ) (VnextX : n → ℝ) : n → ℝ := lX + FXᵀ *ᵥ VnextX
lemma ddpQX_def (lX : n → ℝ) (FX : Matrix n n ℝ) (VnextX : n → ℝ) :
    ddpQX lX FX VnextX = lX + FXᵀ *ᵥ VnextX := rfl
@[simp, grind =] lemma ddpQX_apply (lX : n → ℝ) (FX : Matrix n n ℝ) (VnextX : n → ℝ) (a : n) :
    ddpQX lX FX VnextX a = lX a + ∑ k, FX k a * VnextX k := by simp [ddpQX_def, mulVec, dotProduct]

/-- DDP control-gradient block `Q_u = l_u + F_u^T V'_X`. -/
def ddpQu (lu : nc → ℝ) (Fu : Matrix n nc ℝ) (VnextX : n → ℝ) : nc → ℝ := lu + Fuᵀ *ᵥ VnextX
lemma ddpQu_def (lu : nc → ℝ) (Fu : Matrix n nc ℝ) (VnextX : n → ℝ) :
    ddpQu lu Fu VnextX = lu + Fuᵀ *ᵥ VnextX := rfl
@[simp, grind =] lemma ddpQu_apply (lu : nc → ℝ) (Fu : Matrix n nc ℝ) (VnextX : n → ℝ) (g : nc) :
    ddpQu lu Fu VnextX g = lu g + ∑ k, Fu k g * VnextX k := by simp [ddpQu_def, mulVec, dotProduct]

/-- DDP state-Hessian block `Q_{XX} = l_{XX} + F_X^T V'_{XX} F_X + V'_X \cdot F_{XX}`. -/
def ddpQXX (lXX : Matrix n n ℝ) (FX : Matrix n n ℝ) (VnextXX : Matrix n n ℝ)
    (VnextX : n → ℝ) (FXX : n → Matrix n n ℝ) : Matrix n n ℝ :=
  lXX + FXᵀ * VnextXX * FX + Matrix.of fun a b ↦ ∑ k, VnextX k * FXX k a b
lemma ddpQXX_def (lXX : Matrix n n ℝ) (FX : Matrix n n ℝ) (VnextXX : Matrix n n ℝ)
    (VnextX : n → ℝ) (FXX : n → Matrix n n ℝ) :
    ddpQXX lXX FX VnextXX VnextX FXX =
      lXX + FXᵀ * VnextXX * FX + Matrix.of fun a b ↦ ∑ k, VnextX k * FXX k a b := rfl
@[simp, grind =] lemma ddpQXX_apply (lXX : Matrix n n ℝ) (FX : Matrix n n ℝ)
    (VnextXX : Matrix n n ℝ) (VnextX : n → ℝ) (FXX : n → Matrix n n ℝ) (a b : n) :
    ddpQXX lXX FX VnextXX VnextX FXX a b =
      lXX a b + (FXᵀ * VnextXX * FX) a b + ∑ k, VnextX k * FXX k a b := by simp [ddpQXX_def]

/-- DDP control-Hessian block `Q_{uu} = l_{uu} + F_u^T V'_{XX} F_u + V'_X \cdot F_{uu}`. -/
def ddpQuu (luu : Matrix nc nc ℝ) (Fu : Matrix n nc ℝ) (VnextXX : Matrix n n ℝ)
    (VnextX : n → ℝ) (Fuu : n → Matrix nc nc ℝ) : Matrix nc nc ℝ :=
  luu + Fuᵀ * VnextXX * Fu + Matrix.of fun g h ↦ ∑ k, VnextX k * Fuu k g h
lemma ddpQuu_def (luu : Matrix nc nc ℝ) (Fu : Matrix n nc ℝ) (VnextXX : Matrix n n ℝ)
    (VnextX : n → ℝ) (Fuu : n → Matrix nc nc ℝ) :
    ddpQuu luu Fu VnextXX VnextX Fuu =
      luu + Fuᵀ * VnextXX * Fu + Matrix.of fun g h ↦ ∑ k, VnextX k * Fuu k g h := rfl
@[simp, grind =] lemma ddpQuu_apply (luu : Matrix nc nc ℝ) (Fu : Matrix n nc ℝ)
    (VnextXX : Matrix n n ℝ) (VnextX : n → ℝ) (Fuu : n → Matrix nc nc ℝ) (g h : nc) :
    ddpQuu luu Fu VnextXX VnextX Fuu g h =
      luu g h + (Fuᵀ * VnextXX * Fu) g h + ∑ k, VnextX k * Fuu k g h := by simp [ddpQuu_def]

/-- DDP mixed state-control second-derivative block
`Q_{Xu} = l_{Xu} + F_X^T V'_{XX} F_u + V'_X \cdot F_{Xu}`. -/
def ddpQXu (lXu : Matrix n nc ℝ) (FX : Matrix n n ℝ) (Fu : Matrix n nc ℝ)
    (VnextXX : Matrix n n ℝ) (VnextX : n → ℝ) (FXu : n → Matrix n nc ℝ) : Matrix n nc ℝ :=
  lXu + FXᵀ * VnextXX * Fu + Matrix.of fun a g ↦ ∑ k, VnextX k * FXu k a g
lemma ddpQXu_def (lXu : Matrix n nc ℝ) (FX : Matrix n n ℝ) (Fu : Matrix n nc ℝ)
    (VnextXX : Matrix n n ℝ) (VnextX : n → ℝ) (FXu : n → Matrix n nc ℝ) :
    ddpQXu lXu FX Fu VnextXX VnextX FXu =
      lXu + FXᵀ * VnextXX * Fu + Matrix.of fun a g ↦ ∑ k, VnextX k * FXu k a g := rfl
@[simp, grind =] lemma ddpQXu_apply (lXu : Matrix n nc ℝ) (FX : Matrix n n ℝ)
    (Fu : Matrix n nc ℝ) (VnextXX : Matrix n n ℝ) (VnextX : n → ℝ)
    (FXu : n → Matrix n nc ℝ) (a : n) (g : nc) :
    ddpQXu lXu FX Fu VnextXX VnextX FXu a g =
      lXu a g + (FXᵀ * VnextXX * Fu) a g + ∑ k, VnextX k * FXu k a g := by simp [ddpQXu_def]

/-- Second-order DDP action-value perturbation model
`Q(\delta X, \delta u) = Q_X \cdot \delta X + Q_u \cdot \delta u + \delta X^T Q_{Xu} \delta u +
\tfrac{1}{2} \delta X^T Q_{XX} \delta X + \tfrac{1}{2} \delta u^T Q_{uu} \delta u`. -/
noncomputable def ddpQuadModel [Fintype nc] (QX : n → ℝ) (Qu : nc → ℝ) (QXX : Matrix n n ℝ)
    (Quu : Matrix nc nc ℝ) (QXu : Matrix n nc ℝ) (δX : n → ℝ) (δu : nc → ℝ) : ℝ :=
  dotProduct QX δX + dotProduct Qu δu + dotProduct δX (QXu *ᵥ δu) +
    (1 / 2 : ℝ) * dotProduct δX (QXX *ᵥ δX) + (1 / 2 : ℝ) * dotProduct δu (Quu *ᵥ δu)
lemma ddpQuadModel_def [Fintype nc] (QX : n → ℝ) (Qu : nc → ℝ) (QXX : Matrix n n ℝ)
    (Quu : Matrix nc nc ℝ) (QXu : Matrix n nc ℝ) (δX : n → ℝ) (δu : nc → ℝ) :
    ddpQuadModel QX Qu QXX Quu QXu δX δu =
      dotProduct QX δX + dotProduct Qu δu + dotProduct δX (QXu *ᵥ δu) +
        (1 / 2 : ℝ) * dotProduct δX (QXX *ᵥ δX) + (1 / 2 : ℝ) * dotProduct δu (Quu *ᵥ δu) := rfl

@[simp, grind =] lemma ddpQuadModel_zero [Fintype nc] (QX : n → ℝ) (Qu : nc → ℝ)
    (QXX : Matrix n n ℝ) (Quu : Matrix nc nc ℝ) (QXu : Matrix n nc ℝ) :
    ddpQuadModel QX Qu QXX Quu QXu 0 0 = 0 := by simp [ddpQuadModel_def]

end DDPBlocks

section DDPChainRuleAndModel

private def coordProjCLM {n : Type*} (k : n) : (n → ℝ) →L[ℝ] ℝ :=
  { toFun := fun y ↦ y k, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, cont := continuous_apply k }

private lemma clm_apply_pi_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (L : (n → ℝ) →L[ℝ] ℝ) (y : n → ℝ) : L y = ∑ k : n, y k * L (Pi.single k 1) := by
  have hy : y = ∑ k : n, y k • Pi.single k (1 : ℝ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]

section CalculusHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_line (x v : E) : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

private lemma deriv_line_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x : E} (hg : DifferentiableAt ℝ g x) (v : E) :
    deriv (fun t : ℝ ↦ g (x + t • v)) 0 = fderiv ℝ g x v := by
  have hg0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  exact (hg0.comp_hasDerivAt 0 (hasDerivAt_line x v)).deriv

private lemma differentiable_fderiv_apply {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v : E) :
    Differentiable ℝ (fun x ↦ fderiv ℝ g x v) :=
  (((ContinuousLinearMap.apply ℝ ℝ v).contDiff).comp (hg.fderiv_right le_rfl)).differentiable
    one_ne_zero

private lemma hasDerivAt_second_line {g : E → ℝ} (hg : ContDiff ℝ 2 g) (p v w : E) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦ g ((p + s • w) + t • v)) 0)
      (deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ g ((p + s • w) + t • v)) 0) 0) 0 := by
  have heq : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ g ((p + s • w) + t • v)) 0) =
      fun s : ℝ ↦ fderiv ℝ g (p + s • w) v :=
    funext fun _ ↦ deriv_line_eq_fderiv (hg.differentiable two_ne_zero _) v
  have hdiff := (HasFDerivAt.comp_hasDerivAt (l := fun x ↦ fderiv ℝ g x v) 0
    (differentiable_fderiv_apply hg v (p + (0 : ℝ) • w)).hasFDerivAt
    (hasDerivAt_line p w)).differentiableAt
  rw [heq] at *; exact hdiff.hasDerivAt

end CalculusHelpers

private lemma general_ddp_first_deriv {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {L : E → ℝ} {G : E → n → ℝ} {Vnext : (n → ℝ) → ℝ}
    (hL : ContDiff ℝ 2 L) (hG : ContDiff ℝ 2 G) (hV : ContDiff ℝ 2 Vnext) (p v : E) :
    deriv (fun t : ℝ ↦ L (p + t • v) + Vnext (G (p + t • v))) 0 =
      deriv (fun t : ℝ ↦ L (p + t • v)) 0 +
        ∑ k : n, deriv (fun t : ℝ ↦ G (p + t • v) k) 0 *
          deriv (fun t : ℝ ↦ Vnext (G p + t • Pi.single k 1)) 0 := by
  have hdL := hL.differentiable two_ne_zero
  have hdG := hG.differentiable two_ne_zero
  have hdV := hV.differentiable two_ne_zero
  have h1 : HasDerivAt (fun t : ℝ ↦ L (p + t • v)) (fderiv ℝ L p v) 0 := by
    have h0 : HasFDerivAt L (fderiv ℝ L p) (p + (0 : ℝ) • v) := by simpa using (hdL p).hasFDerivAt
    exact h0.comp_hasDerivAt 0 (hasDerivAt_line p v)
  have hGl : HasDerivAt (fun t : ℝ ↦ G (p + t • v)) (fderiv ℝ G p v) 0 := by
    have h0 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by simpa using (hdG p).hasFDerivAt
    exact h0.comp_hasDerivAt 0 (hasDerivAt_line p v)
  have hV0 : HasFDerivAt Vnext (fderiv ℝ Vnext (G p)) (G (p + (0 : ℝ) • v)) := by
    simpa using (hdV (G p)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ Vnext (G (p + t • v)))
      (fderiv ℝ Vnext (G p) (fderiv ℝ G p v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := Vnext) 0 hV0 hGl
  have h12 : HasDerivAt (fun t : ℝ ↦ L (p + t • v) + Vnext (G (p + t • v)))
      (fderiv ℝ L p v + fderiv ℝ Vnext (G p) (fderiv ℝ G p v)) 0 := h1.add h2
  rw [h12.deriv, h1.deriv, clm_apply_pi_eq_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp : HasDerivAt (fun t : ℝ ↦ G (p + t • v) k) (fderiv ℝ G p v k) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := coordProjCLM k) 0 (coordProjCLM k).hasFDerivAt hGl
  rw [hp.deriv, deriv_line_eq_fderiv (hdV (G p)) (Pi.single k 1)]

private lemma general_ddp_second_deriv {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {L : E → ℝ} {G : E → n → ℝ} {Vnext : (n → ℝ) → ℝ}
    (hL : ContDiff ℝ 2 L) (hG : ContDiff ℝ 2 G) (hV : ContDiff ℝ 2 Vnext) (p v w : E) :
    deriv (fun s : ℝ ↦
        deriv (fun t : ℝ ↦ L ((p + s • w) + t • v) + Vnext (G ((p + s • w) + t • v))) 0) 0 =
      deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ L ((p + s • w) + t • v)) 0) 0 +
        (∑ m : n, ∑ k : n,
          deriv (fun t : ℝ ↦ G (p + t • v) k) 0 *
            (deriv (fun r : ℝ ↦
              deriv (fun t : ℝ ↦ Vnext ((G p + r • Pi.single m 1) + t • Pi.single k 1)) 0) 0 *
            deriv (fun s : ℝ ↦ G (p + s • w) m) 0)) +
        ∑ k : n,
          deriv (fun t : ℝ ↦ Vnext (G p + t • Pi.single k 1)) 0 *
            deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G ((p + s • w) + t • v) k) 0) 0 := by
  have hdG := hG.differentiable two_ne_zero
  have hdV := hV.differentiable two_ne_zero
  have hfun : (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ L ((p + s • w) + t • v) + Vnext (G ((p + s • w) + t • v))) 0) =
      fun s : ℝ ↦ deriv (fun t : ℝ ↦ L ((p + s • w) + t • v)) 0 +
        ∑ k : n, deriv (fun t : ℝ ↦ G ((p + s • w) + t • v) k) 0 *
          deriv (fun t : ℝ ↦ Vnext (G (p + s • w) + t • Pi.single k 1)) 0 :=
    funext fun s ↦ general_ddp_first_deriv hL hG hV (p + s • w) v
  rw [hfun]
  have hdSum : ∀ k : n, HasDerivAt
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G ((p + s • w) + t • v) k) 0 *
        deriv (fun t : ℝ ↦ Vnext (G (p + s • w) + t • Pi.single k 1)) 0)
      (deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G ((p + s • w) + t • v) k) 0) 0 *
          deriv (fun t : ℝ ↦ Vnext (G p + t • Pi.single k 1)) 0 +
        deriv (fun t : ℝ ↦ G (p + t • v) k) 0 *
          ∑ m : n, deriv (fun s : ℝ ↦ G (p + s • w) m) 0 *
            deriv (fun r : ℝ ↦
              deriv (fun t : ℝ ↦ Vnext ((G p + r • Pi.single m 1) + t • Pi.single k 1)) 0) 0)
      0 := by
    intro k
    have hGk : ContDiff ℝ 2 (fun q ↦ G q k) := (coordProjCLM k).contDiff.comp hG
    have hd_factor1 := hasDerivAt_second_line hGk p v w
    let ψ : (n → ℝ) → ℝ := fun y ↦ fderiv ℝ Vnext y (Pi.single k 1)
    have hdψ := differentiable_fderiv_apply hV (Pi.single k 1)
    have hdp0 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • w) := by simpa using (hdG p).hasFDerivAt
    have hGline : HasDerivAt (fun s : ℝ ↦ G (p + s • w)) (fderiv ℝ G p w) 0 :=
      hdp0.comp_hasDerivAt 0 (hasDerivAt_line p w)
    have hdψ0 : HasFDerivAt ψ (fderiv ℝ ψ (G p)) (G (p + (0 : ℝ) • w)) := by
      simpa using (hdψ (G p)).hasFDerivAt
    have hd_factor2_raw : HasDerivAt (fun s : ℝ ↦ ψ (G (p + s • w)))
        (fderiv ℝ ψ (G p) (fderiv ℝ G p w)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := ψ) 0 hdψ0 hGline
    have heq2 : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ Vnext (G (p + s • w) + t • Pi.single k 1)) 0) =
        fun s : ℝ ↦ ψ (G (p + s • w)) :=
      funext fun _ ↦ deriv_line_eq_fderiv (hdV _) (Pi.single k 1)
    have hval2 : fderiv ℝ ψ (G p) (fderiv ℝ G p w) =
        ∑ m : n, deriv (fun s : ℝ ↦ G (p + s • w) m) 0 *
          deriv (fun r : ℝ ↦
            deriv (fun t : ℝ ↦ Vnext ((G p + r • Pi.single m 1) + t • Pi.single k 1)) 0) 0 := by
      rw [clm_apply_pi_eq_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hψ_m : fderiv ℝ ψ (G p) (Pi.single m 1) =
          deriv (fun r : ℝ ↦
            deriv (fun t : ℝ ↦ Vnext ((G p + r • Pi.single m 1) + t • Pi.single k 1)) 0) 0 := by
        rw [← deriv_line_eq_fderiv (hdψ (G p)) (Pi.single m 1)]
        congr 1; ext r; exact (deriv_line_eq_fderiv (hdV _) (Pi.single k 1)).symm
      have hpm : HasDerivAt (fun s : ℝ ↦ G (p + s • w) m) (fderiv ℝ G p w m) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := coordProjCLM m) 0 (coordProjCLM m).hasFDerivAt hGline
      rw [hpm.deriv, hψ_m]
    have hd_factor2 : HasDerivAt
        (fun s : ℝ ↦ deriv (fun t : ℝ ↦ Vnext (G (p + s • w) + t • Pi.single k 1)) 0)
        (∑ m : n, deriv (fun s : ℝ ↦ G (p + s • w) m) 0 *
          deriv (fun r : ℝ ↦
            deriv (fun t : ℝ ↦ Vnext ((G p + r • Pi.single m 1) + t • Pi.single k 1)) 0) 0)
        0 := by rw [heq2, ← hval2]; exact hd_factor2_raw
    exact (hd_factor1.mul hd_factor2).congr_deriv (by simp)
  have htot : HasDerivAt
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ L ((p + s • w) + t • v)) 0 +
        ∑ k : n, deriv (fun t : ℝ ↦ G ((p + s • w) + t • v) k) 0 *
          deriv (fun t : ℝ ↦ Vnext (G (p + s • w) + t • Pi.single k 1)) 0)
      (deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ L ((p + s • w) + t • v)) 0) 0 +
        ∑ k : n,
          (deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G ((p + s • w) + t • v) k) 0) 0 *
              deriv (fun t : ℝ ↦ Vnext (G p + t • Pi.single k 1)) 0 +
            deriv (fun t : ℝ ↦ G (p + t • v) k) 0 *
              ∑ m : n, deriv (fun s : ℝ ↦ G (p + s • w) m) 0 *
                deriv (fun r : ℝ ↦
                  deriv (fun t : ℝ ↦
                    Vnext ((G p + r • Pi.single m 1) + t • Pi.single k 1)) 0) 0))
      0 := (hasDerivAt_second_line hL p v w).add (HasDerivAt.fun_sum fun k _ ↦ hdSum k)
  rw [htot.deriv]; simp_rw [Finset.mul_sum, Finset.sum_add_distrib]
  rw [add_assoc]; congr 1; rw [add_comm]; congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · exact Finset.sum_congr rfl fun k _ ↦ by ring

variable {n nc : Type*} [Fintype n] [Fintype nc] [DecidableEq nc]

/-- Exact first- and second-order multivariate chain-rule identities for the DDP action-value
function `Q(X, u) = l(X, u) + V'(F(X, u))`. -/
theorem ddpActionValue_partials_eq_blocks [DecidableEq n]
    {l : (n → ℝ) → (nc → ℝ) → ℝ} {F : (n → ℝ) → (nc → ℝ) → (n → ℝ)} {Vnext : (n → ℝ) → ℝ}
    (hl : ContDiff ℝ 2 (Function.uncurry l)) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hV : ContDiff ℝ 2 Vnext) (X : n → ℝ) (u : nc → ℝ) :
    let Q := ddpActionValue l F Vnext
    let lX : n → ℝ := fun a ↦ deriv (fun t : ℝ ↦ l (X + t • Pi.single a 1) u) 0
    let lu : nc → ℝ := fun g ↦ deriv (fun t : ℝ ↦ l X (u + t • Pi.single g 1)) 0
    let FX := Matrix.of fun k a ↦ deriv (fun t : ℝ ↦ F (X + t • Pi.single a 1) u k) 0
    let Fu := Matrix.of fun k g ↦ deriv (fun t : ℝ ↦ F X (u + t • Pi.single g 1) k) 0
    let VnextX : n → ℝ := fun k ↦ deriv (fun t : ℝ ↦ Vnext (F X u + t • Pi.single k 1)) 0
    let VnextXX := Matrix.of fun k m ↦ deriv (fun r : ℝ ↦
      deriv (fun t : ℝ ↦ Vnext ((F X u + r • Pi.single m 1) + t • Pi.single k 1)) 0) 0
    let lXX := Matrix.of fun a b ↦ deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ l ((X + s • Pi.single b 1) + t • Pi.single a 1) u) 0) 0
    let luu := Matrix.of fun g h ↦ deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ l X ((u + s • Pi.single h 1) + t • Pi.single g 1)) 0) 0
    let lXu := Matrix.of fun a g ↦ deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ l (X + t • Pi.single a 1) (u + s • Pi.single g 1)) 0) 0
    let FXX : n → Matrix n n ℝ := fun k ↦ Matrix.of fun a b ↦ deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ F ((X + s • Pi.single b 1) + t • Pi.single a 1) u k) 0) 0
    let Fuu : n → Matrix nc nc ℝ := fun k ↦ Matrix.of fun g h ↦ deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ F X ((u + s • Pi.single h 1) + t • Pi.single g 1) k) 0) 0
    let FXu : n → Matrix n nc ℝ := fun k ↦ Matrix.of fun a g ↦ deriv (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ F (X + t • Pi.single a 1) (u + s • Pi.single g 1) k) 0) 0
    ((fun a ↦ deriv (fun t : ℝ ↦ Q (X + t • Pi.single a 1) u) 0) = ddpQX lX FX VnextX) ∧
    ((fun g ↦ deriv (fun t : ℝ ↦ Q X (u + t • Pi.single g 1)) 0) = ddpQu lu Fu VnextX) ∧
    (Matrix.of (fun a b ↦ deriv (fun s : ℝ ↦
        deriv (fun t : ℝ ↦ Q ((X + s • Pi.single b 1) + t • Pi.single a 1) u) 0) 0) =
      ddpQXX lXX FX VnextXX VnextX FXX) ∧
    (Matrix.of (fun g h ↦ deriv (fun s : ℝ ↦
        deriv (fun t : ℝ ↦ Q X ((u + s • Pi.single h 1) + t • Pi.single g 1)) 0) 0) =
      ddpQuu luu Fu VnextXX VnextX Fuu) ∧
    (Matrix.of (fun a g ↦ deriv (fun s : ℝ ↦
        deriv (fun t : ℝ ↦ Q (X + t • Pi.single a 1) (u + s • Pi.single g 1)) 0) 0) =
      ddpQXu lXu FX Fu VnextXX VnextX FXu) := by
  intro Q lX lu FX Fu VnextX VnextXX lXX luu lXu FXX Fuu FXu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a; simpa [Q, ddpActionValue_def, lX, FX, VnextX, ddpQX_apply] using
      general_ddp_first_deriv hl hF hV (X, u) (Pi.single a 1, 0)
  · ext g; simpa [Q, ddpActionValue_def, lu, Fu, VnextX, ddpQu_apply] using
      general_ddp_first_deriv hl hF hV (X, u) (0, Pi.single g 1)
  · ext a b; simpa [Q, ddpActionValue_def, lXX, FX, VnextX, VnextXX, FXX, ddpQXX_apply,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc] using
      general_ddp_second_deriv hl hF hV (X, u) (Pi.single a 1, 0) (Pi.single b 1, 0)
  · ext g h; simpa [Q, ddpActionValue_def, luu, Fu, VnextX, VnextXX, Fuu, ddpQuu_apply,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc] using
      general_ddp_second_deriv hl hF hV (X, u) (0, Pi.single g 1) (0, Pi.single h 1)
  · ext a g; simpa [Q, ddpActionValue_def, lXu, FX, Fu, VnextX, VnextXX, FXu, ddpQXu_apply,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc] using
      general_ddp_second_deriv hl hF hV (X, u) (Pi.single a 1, 0) (0, Pi.single g 1)

/-- Locally optimal DDP control perturbation
`\delta u^*(\delta X) = -Q_{uu}^{-1}(Q_u + Q_{Xu}^T \delta X)`. -/
noncomputable def ddpOptimalDeltaU (Qu : nc → ℝ) (Quu : Matrix nc nc ℝ)
    (QXu : Matrix n nc ℝ) (δX : n → ℝ) : nc → ℝ :=
  -(Quu⁻¹ *ᵥ (Qu + QXuᵀ *ᵥ δX))
lemma ddpOptimalDeltaU_def (Qu : nc → ℝ) (Quu : Matrix nc nc ℝ)
    (QXu : Matrix n nc ℝ) (δX : n → ℝ) :
    ddpOptimalDeltaU Qu Quu QXu δX = -(Quu⁻¹ *ᵥ (Qu + QXuᵀ *ᵥ δX)) := rfl

/-- Updated DDP control policy with stepsize parameter `\alpha`:
`u_{\mathrm{new}} = u - \alpha Q_{uu}^{-1} Q_u - Q_{uu}^{-1} Q_{Xu}^T \delta X`. -/
noncomputable def ddpLineSearchControl (α : ℝ) (u Qu : nc → ℝ) (Quu : Matrix nc nc ℝ)
    (QXu : Matrix n nc ℝ) (δX : n → ℝ) : nc → ℝ :=
  u - α • (Quu⁻¹ *ᵥ Qu) - Quu⁻¹ *ᵥ (QXuᵀ *ᵥ δX)
lemma ddpLineSearchControl_def (α : ℝ) (u Qu : nc → ℝ) (Quu : Matrix nc nc ℝ)
    (QXu : Matrix n nc ℝ) (δX : n → ℝ) :
    ddpLineSearchControl α u Qu Quu QXu δX =
      u - α • (Quu⁻¹ *ᵥ Qu) - Quu⁻¹ *ᵥ (QXuᵀ *ᵥ δX) := rfl

/-- At unit stepsize `\alpha = 1`, `ddpLineSearchControl` equals `u + ddpOptimalDeltaU`. -/
theorem ddpLineSearchControl_one (u Qu : nc → ℝ) (Quu : Matrix nc nc ℝ)
    (QXu : Matrix n nc ℝ) (δX : n → ℝ) :
    ddpLineSearchControl 1 u Qu Quu QXu δX = u + ddpOptimalDeltaU Qu Quu QXu δX := by
  ext g; simp [ddpLineSearchControl_def, ddpOptimalDeltaU_def, mulVec_add]; ring

omit [DecidableEq nc] in
private lemma dotProduct_mulVec_eq (M : Matrix n nc ℝ) (v : n → ℝ) (w : nc → ℝ) :
    dotProduct v (M *ᵥ w) = dotProduct (Mᵀ *ᵥ v) w := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Fintype n] in
private lemma posDef_mulVec_inv {A : Matrix nc nc ℝ} (hA : A.PosDef) (v : nc → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    one_mulVec]

omit [Fintype n] [DecidableEq nc] in
private lemma posDef_dotProduct_mulVec_comm {A : Matrix nc nc ℝ} (hA : A.PosDef) (v w : nc → ℝ) :
    dotProduct v (A *ᵥ w) = dotProduct w (A *ᵥ v) := by
  have hsymm : Aᵀ = A := hA.isHermitian.eq
  rw [dotProduct_mulVec_eq, hsymm, dotProduct_comm]

/-- Completion of squares for `ddpQuadModel` with respect to `\delta u` under `Quu.PosDef`. -/
theorem ddpQuadModel_sub_optimal (QX : n → ℝ) (Qu : nc → ℝ) (QXX : Matrix n n ℝ)
    {Quu : Matrix nc nc ℝ} (hQuu : Quu.PosDef) (QXu : Matrix n nc ℝ) (δX : n → ℝ) (δu : nc → ℝ) :
    ddpQuadModel QX Qu QXX Quu QXu δX δu -
        ddpQuadModel QX Qu QXX Quu QXu δX (ddpOptimalDeltaU Qu Quu QXu δX) =
      (1 / 2 : ℝ) * dotProduct (δu - ddpOptimalDeltaU Qu Quu QXu δX)
        (Quu *ᵥ (δu - ddpOptimalDeltaU Qu Quu QXu δX)) := by
  let uStar := ddpOptimalDeltaU Qu Quu QXu δX
  let Δ := δu - uStar
  let g := Qu + QXuᵀ *ᵥ δX
  have hQuu_uStar : Quu *ᵥ uStar = -g := by
    dsimp only [uStar, g]; rw [ddpOptimalDeltaU_def, mulVec_neg, posDef_mulVec_inv hQuu]
  have hδu : δu = uStar + Δ := (add_sub_cancel uStar δu).symm
  have hlin : ∀ v : nc → ℝ, dotProduct Qu v + dotProduct δX (QXu *ᵥ v) = dotProduct g v := by
    intro v; dsimp only [g]; rw [add_dotProduct, dotProduct_mulVec_eq]
  change ddpQuadModel QX Qu QXX Quu QXu δX δu - ddpQuadModel QX Qu QXX Quu QXu δX uStar =
    (1 / 2 : ℝ) * dotProduct Δ (Quu *ᵥ Δ)
  rw [ddpQuadModel_def, ddpQuadModel_def]
  have h1 : dotProduct Qu δu + dotProduct δX (QXu *ᵥ δu) =
      dotProduct g uStar + dotProduct g Δ := by rw [hlin δu, hδu, dotProduct_add]
  have h2 := hlin uStar
  have h3 : dotProduct δu (Quu *ᵥ δu) =
      dotProduct uStar (Quu *ᵥ uStar) + 2 * dotProduct Δ (Quu *ᵥ uStar) +
        dotProduct Δ (Quu *ᵥ Δ) := by
    rw [hδu, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      posDef_dotProduct_mulVec_comm hQuu uStar Δ]; ring
  have h4 : dotProduct Δ (Quu *ᵥ uStar) = -dotProduct g Δ := by
    rw [hQuu_uStar, dotProduct_neg, dotProduct_comm]
  linarith

/-- Global optimality of `ddpOptimalDeltaU` for `ddpQuadModel` under `Quu.PosDef`. -/
theorem ddpQuadModel_optimal_le (QX : n → ℝ) (Qu : nc → ℝ) (QXX : Matrix n n ℝ)
    {Quu : Matrix nc nc ℝ} (hQuu : Quu.PosDef) (QXu : Matrix n nc ℝ) (δX : n → ℝ) (δu : nc → ℝ) :
    ddpQuadModel QX Qu QXX Quu QXu δX (ddpOptimalDeltaU Qu Quu QXu δX) ≤
      ddpQuadModel QX Qu QXX Quu QXu δX δu := by
  have hsub := ddpQuadModel_sub_optimal QX Qu QXX hQuu QXu δX δu
  have hnn : 0 ≤ dotProduct (δu - ddpOptimalDeltaU Qu Quu QXu δX)
      (Quu *ᵥ (δu - ddpOptimalDeltaU Qu Quu QXu δX)) := by
    simpa using hQuu.posSemidef.dotProduct_mulVec_nonneg (δu - ddpOptimalDeltaU Qu Quu QXu δX)
  linarith

/-- Strict global optimality of `ddpOptimalDeltaU` whenever `\delta u \ne \delta u^*(\delta X)`. -/
theorem ddpQuadModel_optimal_lt_of_ne (QX : n → ℝ) (Qu : nc → ℝ) (QXX : Matrix n n ℝ)
    {Quu : Matrix nc nc ℝ} (hQuu : Quu.PosDef) (QXu : Matrix n nc ℝ) (δX : n → ℝ) {δu : nc → ℝ}
    (hne : δu ≠ ddpOptimalDeltaU Qu Quu QXu δX) :
    ddpQuadModel QX Qu QXX Quu QXu δX (ddpOptimalDeltaU Qu Quu QXu δX) <
      ddpQuadModel QX Qu QXX Quu QXu δX δu := by
  have hsub := ddpQuadModel_sub_optimal QX Qu QXX hQuu QXu δX δu
  have hpos : 0 < dotProduct (δu - ddpOptimalDeltaU Qu Quu QXu δX)
      (Quu *ᵥ (δu - ddpOptimalDeltaU Qu Quu QXu δX)) := by
    simpa using hQuu.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Backward Riccati-DDP value-model reduction upon substituting `ddpOptimalDeltaU`. -/
theorem ddpQuadModel_optimal_eq (QX : n → ℝ) (Qu : nc → ℝ) (QXX : Matrix n n ℝ)
    {Quu : Matrix nc nc ℝ} (hQuu : Quu.PosDef) (QXu : Matrix n nc ℝ) (δX : n → ℝ) :
    ddpQuadModel QX Qu QXX Quu QXu δX (ddpOptimalDeltaU Qu Quu QXu δX) =
      -(1 / 2 : ℝ) * dotProduct Qu (Quu⁻¹ *ᵥ Qu) +
        dotProduct (QX - QXu *ᵥ (Quu⁻¹ *ᵥ Qu)) δX +
        (1 / 2 : ℝ) * dotProduct δX ((QXX - QXu * Quu⁻¹ * QXuᵀ) *ᵥ δX) := by
  let g := Qu + QXuᵀ *ᵥ δX
  let uStar := ddpOptimalDeltaU Qu Quu QXu δX
  have hQuu_uStar : Quu *ᵥ uStar = -g := by
    dsimp only [uStar, g]; rw [ddpOptimalDeltaU_def, mulVec_neg, posDef_mulVec_inv hQuu]
  have hlin : dotProduct Qu uStar + dotProduct δX (QXu *ᵥ uStar) =
      -dotProduct g (Quu⁻¹ *ᵥ g) := by
    have h1 : dotProduct Qu uStar + dotProduct δX (QXu *ᵥ uStar) = dotProduct g uStar := by
      dsimp only [g]; rw [add_dotProduct, dotProduct_mulVec_eq]
    rw [h1]; dsimp only [uStar]; rw [ddpOptimalDeltaU_def, dotProduct_neg]
  have hquad_u : dotProduct uStar (Quu *ᵥ uStar) = dotProduct g (Quu⁻¹ *ᵥ g) := by
    rw [hQuu_uStar, dotProduct_neg]; dsimp only [uStar]
    rw [ddpOptimalDeltaU_def, neg_dotProduct, neg_neg, dotProduct_comm]
  have hg_expand : dotProduct g (Quu⁻¹ *ᵥ g) =
      dotProduct Qu (Quu⁻¹ *ᵥ Qu) + 2 * dotProduct (QXu *ᵥ (Quu⁻¹ *ᵥ Qu)) δX +
        dotProduct δX ((QXu * Quu⁻¹ * QXuᵀ) *ᵥ δX) := by
    dsimp only [g]; rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have hcross2 : dotProduct (QXuᵀ *ᵥ δX) (Quu⁻¹ *ᵥ Qu) =
        dotProduct (QXu *ᵥ (Quu⁻¹ *ᵥ Qu)) δX := by
      rw [dotProduct_comm, dotProduct_mulVec_eq, transpose_transpose]
    have hcross1 : dotProduct Qu (Quu⁻¹ *ᵥ (QXuᵀ *ᵥ δX)) =
        dotProduct (QXu *ᵥ (Quu⁻¹ *ᵥ Qu)) δX := by
      rw [posDef_dotProduct_mulVec_comm hQuu.inv Qu (QXuᵀ *ᵥ δX), hcross2]
    have hschur : dotProduct (QXuᵀ *ᵥ δX) (Quu⁻¹ *ᵥ (QXuᵀ *ᵥ δX)) =
        dotProduct δX ((QXu * Quu⁻¹ * QXuᵀ) *ᵥ δX) := by
      rw [← dotProduct_mulVec_eq, mulVec_mulVec, mulVec_mulVec]
    rw [hcross1, hcross2, hschur]; ring
  change ddpQuadModel QX Qu QXX Quu QXu δX uStar = _
  rw [ddpQuadModel_def, add_assoc (dotProduct QX δX), hlin, hquad_u, hg_expand, sub_dotProduct,
    sub_mulVec, dotProduct_sub]; ring

/-- Exact quadratic cost variation along the feedforward DDP line-search step at `\delta X = 0`. -/
theorem ddpQuadModel_lineSearch_zero_eq (α : ℝ) (u : nc → ℝ) (QX : n → ℝ) (Qu : nc → ℝ)
    (QXX : Matrix n n ℝ) {Quu : Matrix nc nc ℝ} (hQuu : Quu.PosDef) (QXu : Matrix n nc ℝ) :
    ddpQuadModel QX Qu QXX Quu QXu 0 (ddpLineSearchControl α u Qu Quu QXu 0 - u) =
      -α * (1 - α / 2) * dotProduct Qu (Quu⁻¹ *ᵥ Qu) := by
  have hstep : ddpLineSearchControl α u Qu Quu QXu 0 - u = -(α • (Quu⁻¹ *ᵥ Qu)) := by
    ext g; simp [ddpLineSearchControl_def]
  rw [hstep, ddpQuadModel_def]
  simp only [dotProduct_zero, zero_dotProduct, mul_zero, add_zero, zero_add, dotProduct_neg,
    dotProduct_smul, smul_eq_mul, mulVec_neg, mulVec_smul, neg_dotProduct, smul_dotProduct,
    posDef_mulVec_inv hQuu]
  rw [dotProduct_comm (Quu⁻¹ *ᵥ Qu) Qu]; ring

/-- Strict DDP line-search descent guarantee for `\alpha \in (0, 2)` and `Qu \ne 0`. -/
theorem ddpQuadModel_lineSearch_zero_neg {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 2) (u : nc → ℝ)
    (QX : n → ℝ) {Qu : nc → ℝ} (hQu : Qu ≠ 0) (QXX : Matrix n n ℝ)
    {Quu : Matrix nc nc ℝ} (hQuu : Quu.PosDef) (QXu : Matrix n nc ℝ) :
    ddpQuadModel QX Qu QXX Quu QXu 0 (ddpLineSearchControl α u Qu Quu QXu 0 - u) < 0 := by
  rw [ddpQuadModel_lineSearch_zero_eq α u QX Qu QXX hQuu QXu]
  have hInvPos : 0 < dotProduct Qu (Quu⁻¹ *ᵥ Qu) := by
    simpa using hQuu.inv.dotProduct_mulVec_pos hQu
  have hcoeff : -α * (1 - α / 2) < 0 := by have := hα.1; have := hα.2; nlinarith
  exact mul_neg_of_neg_of_pos hcoeff hInvPos

end DDPChainRuleAndModel

/-! ### Polynomial Chaos Moment Derivatives, Repaired Loss Gradients, and Source Discrepancies -/

section CoordinatePartials

/-- First coordinate partial derivative `\partial g / \partial X_i` via `Function.update`. -/
noncomputable def firstPartial {n : Type*} [DecidableEq n] (g : (n → ℝ) → ℝ)
    (X : n → ℝ) (i : n) : ℝ := deriv (fun ξ ↦ g (Function.update X i ξ)) (X i)
lemma firstPartial_def {n : Type*} [DecidableEq n] (g : (n → ℝ) → ℝ) (X : n → ℝ) (i : n) :
    firstPartial g X i = deriv (fun ξ ↦ g (Function.update X i ξ)) (X i) := rfl

/-- Second coordinate partial derivative `\partial^2 g / (\partial X_i \partial X_j)`. -/
noncomputable def secondPartial {n : Type*} [DecidableEq n] (g : (n → ℝ) → ℝ)
    (X : n → ℝ) (i j : n) : ℝ := deriv (fun η ↦ firstPartial g (Function.update X j η) i) (X j)
lemma secondPartial_def {n : Type*} [DecidableEq n] (g : (n → ℝ) → ℝ) (X : n → ℝ) (i j : n) :
    secondPartial g X i j = deriv (fun η ↦ firstPartial g (Function.update X j η) i) (X j) := rfl

private lemma update_eq_add_smul_single {n : Type*} [DecidableEq n]
    (X : n → ℝ) (i : n) (ξ : ℝ) :
    Function.update X i ξ = X + (ξ - X i) • Pi.single i (1 : ℝ) := by
  ext k; by_cases hki : k = i
  · subst hki; simp
  · simp [hki]

private lemma hasDerivAt_update_pi {n : Type*} [Finite n] [DecidableEq n]
    (X : n → ℝ) (i : n) (ξ₀ : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Function.update X i ξ) (Pi.single i 1) ξ₀ := by
  cases nonempty_fintype n
  have hfun : (fun ξ : ℝ ↦ Function.update X i ξ) =
      fun ξ : ℝ ↦ X + (ξ - X i) • Pi.single i (1 : ℝ) :=
    funext (update_eq_add_smul_single X i)
  rw [hfun]
  simpa using (((hasDerivAt_id ξ₀).sub_const (X i)).smul_const (Pi.single i (1 : ℝ))).const_add X

private lemma hasDerivAt_firstPartial {n : Type*} [Finite n] [DecidableEq n]
    {g : (n → ℝ) → ℝ} {X : n → ℝ} (hg : DifferentiableAt ℝ g X) (i : n) :
    HasDerivAt (fun ξ ↦ g (Function.update X i ξ)) (firstPartial g X i) (X i) := by
  cases nonempty_fintype n
  have hg0 : HasFDerivAt g (fderiv ℝ g X) (Function.update X i (X i)) := by
    simpa only [Function.update_eq_self] using hg.hasFDerivAt
  have hd : HasDerivAt (fun ξ ↦ g (Function.update X i ξ))
      (fderiv ℝ g X (Pi.single i 1)) (X i) :=
    HasFDerivAt.comp_hasDerivAt (l := g) (X i) hg0 (hasDerivAt_update_pi X i (X i))
  rwa [firstPartial_def, hd.deriv]

private lemma hasDerivAt_secondPartial {n : Type*} [Fintype n] [DecidableEq n]
    {g : (n → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (X : n → ℝ) (i j : n) :
    HasDerivAt (fun η ↦ firstPartial g (Function.update X j η) i)
      (secondPartial g X i j) (X j) := by
  have heq : ∀ Y : n → ℝ, firstPartial g Y i = fderiv ℝ g Y (Pi.single i 1) := fun Y ↦ by
    have hdY := hasDerivAt_firstPartial (hg.differentiable two_ne_zero Y) i
    have hg0 : HasFDerivAt g (fderiv ℝ g Y) (Function.update Y i (Y i)) := by
      simpa only [Function.update_eq_self] using (hg.differentiable two_ne_zero Y).hasFDerivAt
    exact hdY.unique (HasFDerivAt.comp_hasDerivAt (l := g) (Y i) hg0
      (hasDerivAt_update_pi Y i (Y i)))
  have hdf := differentiable_fderiv_apply hg (Pi.single i 1)
  have hf0 : HasFDerivAt (fun Y ↦ fderiv ℝ g Y (Pi.single i 1))
      (fderiv ℝ (fun Y ↦ fderiv ℝ g Y (Pi.single i 1)) X) (Function.update X j (X j)) := by
    simpa only [Function.update_eq_self] using (hdf X).hasFDerivAt
  have hcomp : HasDerivAt (fun η ↦ fderiv ℝ g (Function.update X j η) (Pi.single i 1))
      (fderiv ℝ (fun Y ↦ fderiv ℝ g Y (Pi.single i 1)) X (Pi.single j 1)) (X j) :=
    HasFDerivAt.comp_hasDerivAt (l := fun Y ↦ fderiv ℝ g Y (Pi.single i 1)) (X j) hf0
      (hasDerivAt_update_pi X j (X j))
  have hfun : (fun η ↦ firstPartial g (Function.update X j η) i) =
      fun η ↦ fderiv ℝ g (Function.update X j η) (Pi.single i 1) :=
    funext fun η ↦ heq (Function.update X j η)
  rw [secondPartial_def, hfun, hcomp.deriv]; exact hcomp

end CoordinatePartials

section GPCMomentPartials

/-- Perturbation of entry `(a, b)` of a modal gPC state array `X : ι → κ → ℝ` to `ξ : ℝ`. -/
def updateGPCState {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : ι → κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) : ι → κ → ℝ :=
  Function.update X a (Function.update (X a) b ξ)
lemma updateGPCState_def {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : ι → κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) :
    updateGPCState X a b ξ = Function.update X a (Function.update (X a) b ξ) := rfl

@[simp, grind =] lemma updateGPCState_apply {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : ι → κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) (i : ι) (k : κ) :
    updateGPCState X a b ξ i k = if i = a ∧ k = b then ξ else X i k := by
  by_cases hia : i = a <;> by_cases hkb : k = b <;> simp [updateGPCState_def, hia, hkb]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]

/-- Exact first partial derivative of `B.mean X i` with respect to modal coefficient `X a b`. -/
theorem GPCBasis.hasDerivAt_mean_updateGPCState (B : GPCBasis μ κ) (X : ι → κ → ℝ)
    (i a : ι) (b : κ) :
    HasDerivAt (fun ξ ↦ B.mean (updateGPCState X a b ξ) i)
      (if i = a ∧ b = B.zeroIdx then 1 else 0) (X a b) := by
  have hfun : (fun ξ ↦ B.mean (updateGPCState X a b ξ) i) =
      fun ξ ↦ if i = a ∧ b = B.zeroIdx then ξ else X i B.zeroIdx := by
    ext ξ; rw [B.mean_def, updateGPCState_apply]; simp [eq_comm (a := B.zeroIdx)]
  rw [hfun]
  split_ifs
  · exact hasDerivAt_id (X a b)
  · exact hasDerivAt_const (X a b) (X i B.zeroIdx)

/-- Every second partial derivative of `B.mean X i` with respect to modal coefficients vanishes. -/
theorem GPCBasis.hasDerivAt_second_mean_updateGPCState (B : GPCBasis μ κ) (X : ι → κ → ℝ)
    (i a : ι) (b : κ) (c : ι) (d : κ) :
    HasDerivAt
      (fun η ↦ deriv (fun ξ ↦ B.mean (updateGPCState (updateGPCState X c d η) a b ξ) i)
        (updateGPCState X c d η a b)) 0 (X c d) := by
  have hfun : (fun η ↦ deriv (fun ξ ↦ B.mean (updateGPCState (updateGPCState X c d η) a b ξ) i)
      (updateGPCState X c d η a b)) =
      fun _ ↦ if i = a ∧ b = B.zeroIdx then (1 : ℝ) else 0 :=
    funext fun η ↦ (B.hasDerivAt_mean_updateGPCState (updateGPCState X c d η) i a b).deriv
  rw [hfun]; exact hasDerivAt_const (X c d) _

/-- Closed-form first partial derivative `\partial (B.\mathrm{cov}\, X\, p\, q) / \partial X_{ab}`
of the gPC covariance matrix with respect to modal coefficient `X a b`. -/
noncomputable def GPCBasis.covFirstPartial (B : GPCBasis μ κ) (X : ι → κ → ℝ)
    (p q a : ι) (b : κ) : ℝ :=
  if b = B.zeroIdx then 0
  else ((if p = a then X q b else 0) + (if q = a then X p b else 0)) * B.normSq b
lemma GPCBasis.covFirstPartial_def (B : GPCBasis μ κ) (X : ι → κ → ℝ) (p q a : ι) (b : κ) :
    B.covFirstPartial X p q a b =
      if b = B.zeroIdx then 0
      else ((if p = a then X q b else 0) + (if q = a then X p b else 0)) * B.normSq b := rfl

/-- Exact `HasDerivAt` formula for `B.cov X p q` with respect to modal coefficient `X a b`. -/
theorem GPCBasis.hasDerivAt_cov_updateGPCState (B : GPCBasis μ κ) (X : ι → κ → ℝ)
    (p q a : ι) (b : κ) :
    HasDerivAt (fun ξ ↦ B.cov (updateGPCState X a b ξ) p q)
      (B.covFirstPartial X p q a b) (X a b) := by
  have hfun : (fun ξ ↦ B.cov (updateGPCState X a b ξ) p q) =
      fun ξ ↦ ∑ k ∈ Finset.univ.erase B.zeroIdx,
        updateGPCState X a b ξ p k * updateGPCState X a b ξ q k * B.normSq k :=
    funext fun ξ ↦ B.cov_eq_sum_erase _ p q
  rw [hfun, GPCBasis.covFirstPartial_def]
  by_cases hb : b = B.zeroIdx
  · rw [ite_eq_left hb]
    have hconst : (fun ξ ↦ ∑ k ∈ Finset.univ.erase B.zeroIdx,
        updateGPCState X a b ξ p k * updateGPCState X a b ξ q k * B.normSq k) =
        fun _ ↦ ∑ k ∈ Finset.univ.erase B.zeroIdx, X p k * X q k * B.normSq k := by
      ext ξ; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkb : k ≠ b := hb ▸ (Finset.mem_erase.mp hk).1; simp [hkb]
    rw [hconst]; exact hasDerivAt_const (X a b) _
  · rw [ite_eq_right hb]
    have hterm : ∀ k ∈ Finset.univ.erase B.zeroIdx,
        HasDerivAt (fun ξ ↦ updateGPCState X a b ξ p k * updateGPCState X a b ξ q k * B.normSq k)
          (if k = b then
            ((if p = a then X q b else 0) + (if q = a then X p b else 0)) * B.normSq b
          else 0) (X a b) := by
      intro k _
      by_cases hkb : k = b
      · subst hkb; rw [ite_eq_left rfl]
        have heq : (fun ξ ↦ updateGPCState X a k ξ p k * updateGPCState X a k ξ q k * B.normSq k) =
            fun ξ ↦ ((if p = a then ξ else X p k) * (if q = a then ξ else X q k)) * B.normSq k := by
          ext ξ; simp
        rw [heq]
        have hc : ∀ u : ι, HasDerivAt (fun ξ ↦ if u = a then ξ else X u k)
            (if u = a then 1 else 0) (X a k) ∧
            (if u = a then X a k else X u k) = X u k := fun u ↦ by
          by_cases hua : u = a
          · subst hua; simp only [↓reduceIte]; exact ⟨hasDerivAt_id _, trivial⟩
          · simp only [hua, ↓reduceIte]; exact ⟨hasDerivAt_const _ _, trivial⟩
        have hprod : HasDerivAt
            (fun ξ ↦ ((if p = a then ξ else X p k) * (if q = a then ξ else X q k)) * B.normSq k)
            (((if p = a then 1 else 0) * (if q = a then X a k else X q k) +
              (if p = a then X a k else X p k) * (if q = a then 1 else 0)) * B.normSq k)
            (X a k) := ((hc p).1.mul (hc q).1).mul_const (B.normSq k)
        refine hprod.congr_deriv ?_
        rw [(hc p).2, (hc q).2]; split_ifs <;> ring
      · rw [ite_eq_right hkb]
        have hc : (fun ξ ↦ updateGPCState X a b ξ p k * updateGPCState X a b ξ q k * B.normSq k) =
            fun _ ↦ X p k * X q k * B.normSq k := by ext ξ; simp [hkb]
        rw [hc]; exact hasDerivAt_const (X a b) _
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; exact ite_eq_right hkb
    · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩))

/-- Closed-form second partial derivative
`\partial^2 (B.\mathrm{cov}\, X\, p\, q) / (\partial X_{ab}\, \partial X_{cd})`. -/
noncomputable def GPCBasis.covSecondPartial (B : GPCBasis μ κ)
    (p q a : ι) (b : κ) (c : ι) (d : κ) : ℝ :=
  if b = B.zeroIdx then 0
  else (if b = d then (if p = a ∧ q = c then 1 else 0) + (if q = a ∧ p = c then 1 else 0)
    else 0) * B.normSq b
lemma GPCBasis.covSecondPartial_def (B : GPCBasis μ κ)
    (p q a : ι) (b : κ) (c : ι) (d : κ) :
    B.covSecondPartial p q a b c d =
      if b = B.zeroIdx then 0
      else (if b = d then (if p = a ∧ q = c then 1 else 0) + (if q = a ∧ p = c then 1 else 0)
        else 0) * B.normSq b := rfl

/-- Exact `HasDerivAt` formula for the second partial derivative of `B.cov X p q`. -/
theorem GPCBasis.hasDerivAt_second_cov_updateGPCState (B : GPCBasis μ κ) (X : ι → κ → ℝ)
    (p q a : ι) (b : κ) (c : ι) (d : κ) :
    HasDerivAt
      (fun η ↦ deriv (fun ξ ↦ B.cov (updateGPCState (updateGPCState X c d η) a b ξ) p q)
        (updateGPCState X c d η a b))
      (B.covSecondPartial p q a b c d) (X c d) := by
  have hfun : (fun η ↦ deriv (fun ξ ↦ B.cov (updateGPCState (updateGPCState X c d η) a b ξ) p q)
      (updateGPCState X c d η a b)) =
      fun η ↦ B.covFirstPartial (updateGPCState X c d η) p q a b :=
    funext fun η ↦ (B.hasDerivAt_cov_updateGPCState (updateGPCState X c d η) p q a b).deriv
  rw [hfun, GPCBasis.covSecondPartial_def]
  by_cases hb : b = B.zeroIdx
  · simp only [GPCBasis.covFirstPartial_def, hb, ↓reduceIte]; exact hasDerivAt_const (X c d) 0
  · simp only [GPCBasis.covFirstPartial_def, hb, ↓reduceIte]
    have haux : ∀ u v : ι, HasDerivAt
        (fun η ↦ if u = a then updateGPCState X c d η v b else 0)
        (if b = d then if u = a ∧ v = c then 1 else 0 else 0) (X c d) := fun u v ↦ by
      by_cases hua : u = a <;> by_cases hvc : v = c <;> by_cases hbd : b = d <;>
        simp only [updateGPCState_apply, hua, hvc, hbd, and_self, and_false, false_and, ↓reduceIte]
      · exact hasDerivAt_id (X c d)
      all_goals exact hasDerivAt_const (X c d) _
    have h12 : HasDerivAt
        (fun η ↦ ((if p = a then updateGPCState X c d η q b else 0) +
          (if q = a then updateGPCState X c d η p b else 0)) * B.normSq b)
        (((if b = d then if p = a ∧ q = c then 1 else 0 else 0) +
          (if b = d then if q = a ∧ p = c then 1 else 0 else 0)) * B.normSq b) (X c d) :=
      ((haux p q).add (haux q p)).mul_const (B.normSq b)
    refine h12.congr_deriv ?_
    split_ifs <;> ring

/-- Strict positivity of the diagonal variance second partial derivative: for `b ≠ B.zeroIdx`,
`B.covSecondPartial p p p b p b = 2 * B.normSq b > 0`. -/
theorem GPCBasis.covSecondPartial_diag_eq_and_pos (B : GPCBasis μ κ) (p : ι)
    {b : κ} (hb : b ≠ B.zeroIdx) :
    B.covSecondPartial p p p b p b = 2 * B.normSq b ∧ 0 < B.covSecondPartial p p p b p b := by
  have heq : B.covSecondPartial p p p b p b = 2 * B.normSq b := by
    simp only [GPCBasis.covSecondPartial_def, hb, ↓reduceIte, and_self]; ring
  exact ⟨heq, heq ▸ mul_pos zero_lt_two (B.normSq_pos b)⟩

end GPCMomentPartials

/-! #### Repaired Diagonal-Weight Loss Derivatives and Control Gradients -/

section RepairedLossDerivatives

private lemma momentStageLoss_diagonal_eq {XType m nc : Type*} [Fintype m] [DecidableEq m]
    [Fintype nc] (M : XType → m → ℝ) (yRef s : m → ℝ) (R : Matrix nc nc ℝ)
    (X : XType) (u : nc → ℝ) :
    momentStageLoss M yRef (Matrix.diagonal s) R X u =
      (∑ j : m, s j * (M X j - yRef j) ^ 2) + dotProduct u (R *ᵥ u) := by
  simp only [momentStageLoss_def, dotProduct, mulVec_diagonal, Pi.sub_apply]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact first state partial derivative of `momentStageLoss` for diagonal weight `Matrix.diagonal`
(repaired form of `\label{eq:lX}` retaining the factor `M_j(X)` in the leading term). -/
theorem hasDerivAt_momentStageLoss_diagonal_state {m n nc : Type*}
    [Fintype m] [DecidableEq m] [Finite n] [DecidableEq n] [Fintype nc]
    {M : (n → ℝ) → m → ℝ} (yRef s : m → ℝ) (R : Matrix nc nc ℝ)
    {X : n → ℝ} (hM : ∀ j, DifferentiableAt ℝ (fun Y ↦ M Y j) X) (u : nc → ℝ) (i : n) :
    HasDerivAt (fun ξ ↦ momentStageLoss M yRef (Matrix.diagonal s) R (Function.update X i ξ) u)
      (∑ j, (2 * s j * M X j * deriv (fun ξ ↦ M (Function.update X i ξ) j) (X i) -
        2 * s j * yRef j * deriv (fun ξ ↦ M (Function.update X i ξ) j) (X i))) (X i) := by
  have hfun : (fun ξ ↦ momentStageLoss M yRef (Matrix.diagonal s) R (Function.update X i ξ) u) =
      fun ξ ↦ (∑ j : m, s j * ((M (Function.update X i ξ) j - yRef j) *
        (M (Function.update X i ξ) j - yRef j))) + dotProduct u (R *ᵥ u) := by
    ext ξ; rw [momentStageLoss_diagonal_eq]; simp only [sq]
  rw [hfun]
  have hterm : ∀ j ∈ (Finset.univ : Finset m),
      HasDerivAt (fun ξ ↦ s j * ((M (Function.update X i ξ) j - yRef j) *
          (M (Function.update X i ξ) j - yRef j)))
        (2 * s j * M X j * deriv (fun ξ ↦ M (Function.update X i ξ) j) (X i) -
          2 * s j * yRef j * deriv (fun ξ ↦ M (Function.update X i ξ) j) (X i)) (X i) := by
    intro j _
    have hsub : HasDerivAt (fun ξ ↦ M (Function.update X i ξ) j - yRef j)
        (firstPartial (fun Y ↦ M Y j) X i) (X i) :=
      (hasDerivAt_firstPartial (hM j) i).sub_const (yRef j)
    have hsq : HasDerivAt (fun ξ ↦ s j * ((M (Function.update X i ξ) j - yRef j) *
          (M (Function.update X i ξ) j - yRef j)))
        (s j * (firstPartial (fun Y ↦ M Y j) X i * (M (Function.update X i (X i)) j - yRef j) +
          (M (Function.update X i (X i)) j - yRef j) * firstPartial (fun Y ↦ M Y j) X i))
        (X i) := (hsub.mul hsub).const_mul (s j)
    refine hsq.congr_deriv ?_
    simp only [Function.update_eq_self, firstPartial_def]; ring
  exact (HasDerivAt.fun_sum hterm).add_const (dotProduct u (R *ᵥ u))

/-- Factored form `∑ j, 2 * s j * (M X j - yRef j) * ∂M_j/∂X_i` of the exact first state partial
derivative of diagonal-weight `momentStageLoss`. -/
theorem firstPartial_momentStageLoss_diagonal_state {m n nc : Type*}
    [Fintype m] [DecidableEq m] [Finite n] [DecidableEq n] [Fintype nc]
    {M : (n → ℝ) → m → ℝ} (yRef s : m → ℝ) (R : Matrix nc nc ℝ)
    {X : n → ℝ} (hM : ∀ j, DifferentiableAt ℝ (fun Y ↦ M Y j) X) (u : nc → ℝ) (i : n) :
    firstPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u) X i =
      ∑ j, 2 * s j * (M X j - yRef j) * firstPartial (fun Y ↦ M Y j) X i := by
  rw [firstPartial_def, (hasDerivAt_momentStageLoss_diagonal_state yRef s R hM u i).deriv]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [firstPartial_def (fun Y ↦ M Y j)]; ring

/-- Exact second state partial derivative of diagonal-weight `momentStageLoss` (repaired form of
`\label{eq:lXX}` multiplying `\partial^2 M_k / (\partial X_i \partial X_j)` by `M X k - yRef k`). -/
theorem secondPartial_momentStageLoss_diagonal_state {m n nc : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype nc]
    {M : (n → ℝ) → m → ℝ} (yRef s : m → ℝ) (R : Matrix nc nc ℝ)
    (hM : ∀ k, ContDiff ℝ 2 (fun Y ↦ M Y k)) (X : n → ℝ) (u : nc → ℝ) (i j : n) :
    secondPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u) X i j =
      ∑ k, 2 * s k * (secondPartial (fun Y ↦ M Y k) X i j * (M X k - yRef k) +
        firstPartial (fun Y ↦ M Y k) X i * firstPartial (fun Y ↦ M Y k) X j) := by
  rw [secondPartial_def]
  have hfun : (fun η ↦ firstPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u)
      (Function.update X j η) i) =
      fun η ↦ ∑ k, 2 * s k * (M (Function.update X j η) k - yRef k) *
        firstPartial (fun Y ↦ M Y k) (Function.update X j η) i :=
    funext fun η ↦ firstPartial_momentStageLoss_diagonal_state yRef s R
      (fun k ↦ (hM k).differentiable two_ne_zero _) u i
  rw [hfun]
  have hterm : ∀ k ∈ (Finset.univ : Finset m),
      HasDerivAt (fun η ↦ (2 * s k * (M (Function.update X j η) k - yRef k)) *
          firstPartial (fun Y ↦ M Y k) (Function.update X j η) i)
        (2 * s k * (secondPartial (fun Y ↦ M Y k) X i j * (M X k - yRef k) +
          firstPartial (fun Y ↦ M Y k) X i * firstPartial (fun Y ↦ M Y k) X j)) (X j) := by
    intro k _
    have h1 : HasDerivAt (fun η ↦ 2 * s k * (M (Function.update X j η) k - yRef k))
        (2 * s k * firstPartial (fun Y ↦ M Y k) X j) (X j) :=
      ((hasDerivAt_firstPartial ((hM k).differentiable two_ne_zero X) j).sub_const
        (yRef k)).const_mul (2 * s k)
    have h2 := hasDerivAt_secondPartial (hM k) X i j
    have h12 : HasDerivAt (fun η ↦ (2 * s k * (M (Function.update X j η) k - yRef k)) *
          firstPartial (fun Y ↦ M Y k) (Function.update X j η) i)
        ((2 * s k * firstPartial (fun Y ↦ M Y k) X j) *
            firstPartial (fun Y ↦ M Y k) (Function.update X j (X j)) i +
          (2 * s k * (M (Function.update X j (X j)) k - yRef k)) *
            secondPartial (fun Y ↦ M Y k) X i j) (X j) := h1.mul h2
    refine h12.congr_deriv ?_
    simp only [Function.update_eq_self]; ring
  exact (HasDerivAt.fun_sum hterm).deriv

/-- Mixed state-control second partial derivative of `momentStageLoss` vanishes identically. -/
theorem deriv_firstPartial_momentStageLoss_control_eq_zero {m n nc : Type*}
    [Fintype m] [DecidableEq n] [Fintype nc] [DecidableEq nc]
    (M : (n → ℝ) → m → ℝ) (yRef : m → ℝ) (S : Matrix m m ℝ) (R : Matrix nc nc ℝ)
    (X : n → ℝ) (u : nc → ℝ) (i : n) (g : nc) :
    deriv (fun η ↦
      firstPartial (fun Y ↦ momentStageLoss M yRef S R Y (Function.update u g η)) X i)
      (u g) = 0 := by
  have hconst : (fun η ↦
      firstPartial (fun Y ↦ momentStageLoss M yRef S R Y (Function.update u g η)) X i) =
      fun _ ↦ firstPartial (momentTerminalLoss M yRef S) X i := by
    ext η; simp only [firstPartial_def, momentStageLoss_eq_add, deriv_add_const]
  rw [hconst, deriv_const]

section ControlLossDerivatives

variable {XType m nc : Type*} [Fintype m] [Fintype nc] [DecidableEq nc]

/-- For symmetric `R`, the control partial derivative of `momentStageLoss` equals `2 • (R *ᵥ u)`. -/
theorem hasDerivAt_momentStageLoss_control (M : XType → m → ℝ) (yRef : m → ℝ)
    (S : Matrix m m ℝ) {R : Matrix nc nc ℝ} (hR : R.IsSymm) (X : XType) (u : nc → ℝ) (g : nc) :
    HasDerivAt (fun η ↦ momentStageLoss M yRef S R X (Function.update u g η))
      ((2 • (R *ᵥ u)) g) (u g) := by
  let eg : nc → ℝ := Pi.single g 1
  have hquad : (fun η ↦ momentStageLoss M yRef S R X (Function.update u g η)) =
      fun η ↦ (momentTerminalLoss M yRef S X + dotProduct u (R *ᵥ u)) +
        ((2 * (R *ᵥ u) g) * (η - u g) + R g g * ((η - u g) * (η - u g))) := by
    ext η; rw [momentStageLoss_eq_add, update_eq_add_smul_single u g η]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h1 : dotProduct eg (R *ᵥ u) = (R *ᵥ u) g := by simp [eg]
    have h2 : dotProduct u (R *ᵥ eg) = (R *ᵥ u) g := by
      rw [dotProduct_mulVec_eq, hR.eq]; simp [eg]
    have h3 : dotProduct eg (R *ᵥ eg) = R g g := by simp [eg]
    rw [h1, h2, h3]; ring
  rw [hquad]
  have hd : HasDerivAt (fun η : ℝ ↦ η - u g) 1 (u g) := (hasDerivAt_id (u g)).sub_const (u g)
  have hlin : HasDerivAt (fun η : ℝ ↦ (2 * (R *ᵥ u) g) * (η - u g)) (2 * (R *ᵥ u) g * 1) (u g) :=
    hd.const_mul (2 * (R *ᵥ u) g)
  have hsq : HasDerivAt (fun η : ℝ ↦ R g g * ((η - u g) * (η - u g)))
      (R g g * (1 * (u g - u g) + (u g - u g) * 1)) (u g) := (hd.mul hd).const_mul (R g g)
  have htot : HasDerivAt
      (fun η : ℝ ↦ (momentTerminalLoss M yRef S X + dotProduct u (R *ᵥ u)) +
        ((2 * (R *ᵥ u) g) * (η - u g) + R g g * ((η - u g) * (η - u g))))
      (2 * (R *ᵥ u) g * 1 + R g g * (1 * (u g - u g) + (u g - u g) * 1)) (u g) :=
    (hlin.add hsq).const_add _
  exact htot.congr_deriv (by simp [Pi.smul_apply])

/-- Vector form `firstPartial_u l(X, u) = 2 • (R *ᵥ u)` for symmetric `R`. -/
theorem firstPartial_momentStageLoss_control (M : XType → m → ℝ) (yRef : m → ℝ)
    (S : Matrix m m ℝ) {R : Matrix nc nc ℝ} (hR : R.IsSymm) (X : XType) (u : nc → ℝ) :
    (fun g ↦ firstPartial (fun v ↦ momentStageLoss M yRef S R X v) u g) = 2 • (R *ᵥ u) :=
  funext fun g ↦ (hasDerivAt_momentStageLoss_control M yRef S hR X u g).deriv

/-- Control Hessian `∂²l / ∂u² = 2 • R` of `momentStageLoss` for symmetric `R`. -/
theorem secondPartial_momentStageLoss_control (M : XType → m → ℝ) (yRef : m → ℝ)
    (S : Matrix m m ℝ) {R : Matrix nc nc ℝ} (hR : R.IsSymm) (X : XType) (u : nc → ℝ) :
    Matrix.of (fun g h ↦ secondPartial (fun v ↦ momentStageLoss M yRef S R X v) u g h) =
      2 • R := by
  ext g h; rw [Matrix.of_apply, secondPartial_def]
  have hfun : (fun η ↦ firstPartial (fun v ↦ momentStageLoss M yRef S R X v)
      (Function.update u h η) g) =
      fun η ↦ ∑ l : nc, 2 * R g l * Function.update u h η l := by
    ext η
    rw [congrFun (firstPartial_momentStageLoss_control M yRef S hR X (Function.update u h η)) g]
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hfun]
  have hterm : ∀ l ∈ (Finset.univ : Finset nc),
      HasDerivAt (fun η ↦ 2 * R g l * Function.update u h η l)
        (if l = h then 2 * R g h else 0) (u h) := fun l _ ↦ by
    by_cases hlh : l = h
    · subst hlh; simp only [Function.update_self, ↓reduceIte]
      simpa using (hasDerivAt_id (u l)).const_mul (2 * R g l)
    · simp only [Function.update_of_ne hlh, hlh, ↓reduceIte]; exact hasDerivAt_const (u h) _
  rw [(HasDerivAt.fun_sum hterm).deriv, Finset.sum_eq_single h]
  · simp
  · intro l _ hlh; exact ite_eq_right hlh
  · intro hh; exact False.elim (hh (Finset.mem_univ h))

end ControlLossDerivatives

end RepairedLossDerivatives

/-! #### Printed Loss-Derivative Expressions, Zero-Target Agreement, and Hermite Counterexamples -/

section ErrataAndCounterexamples

/-- Expression printed on the right-hand side of `\label{eq:lX}` in Appendix A.1. -/
noncomputable def printedDiagLossGradX {m n : Type*} [Fintype m] [DecidableEq n]
    (M : (n → ℝ) → m → ℝ) (yRef s : m → ℝ) (X : n → ℝ) (i : n) : ℝ :=
  ∑ j, (2 * s j * firstPartial (fun Y ↦ M Y j) X i -
    2 * s j * yRef j * firstPartial (fun Y ↦ M Y j) X i)
lemma printedDiagLossGradX_def {m n : Type*} [Fintype m] [DecidableEq n]
    (M : (n → ℝ) → m → ℝ) (yRef s : m → ℝ) (X : n → ℝ) (i : n) :
    printedDiagLossGradX M yRef s X i =
      ∑ j, (2 * s j * firstPartial (fun Y ↦ M Y j) X i -
        2 * s j * yRef j * firstPartial (fun Y ↦ M Y j) X i) := rfl

/-- Expression printed on the right-hand side of `\label{eq:lXX}` in Appendix A.1. -/
noncomputable def printedDiagLossHessXX {m n : Type*} [Fintype m] [DecidableEq n]
    (M : (n → ℝ) → m → ℝ) (s : m → ℝ) (X : n → ℝ) (i j : n) : ℝ :=
  ∑ k, 2 * s k * (secondPartial (fun Y ↦ M Y k) X i j * M X k +
    firstPartial (fun Y ↦ M Y k) X i * firstPartial (fun Y ↦ M Y k) X j)
lemma printedDiagLossHessXX_def {m n : Type*} [Fintype m] [DecidableEq n]
    (M : (n → ℝ) → m → ℝ) (s : m → ℝ) (X : n → ℝ) (i j : n) :
    printedDiagLossHessXX M s X i j =
      ∑ k, 2 * s k * (secondPartial (fun Y ↦ M Y k) X i j * M X k +
        firstPartial (fun Y ↦ M Y k) X i * firstPartial (fun Y ↦ M Y k) X j) := rfl

/-- Agreement theorem for `\label{eq:lXX}`: whenever every moment component satisfies
`yRef k = 0` or `secondPartial (fun Y ↦ M Y k) X i j = 0`, `printedDiagLossHessXX` coincides with
the exact second partial derivative of `momentStageLoss`. -/
theorem secondPartial_momentStageLoss_eq_printedDiagLossHessXX_of_zero_or_linear
    {m n nc : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype nc]
    {M : (n → ℝ) → m → ℝ} (yRef s : m → ℝ) (R : Matrix nc nc ℝ)
    (hM : ∀ k, ContDiff ℝ 2 (fun Y ↦ M Y k)) (X : n → ℝ) (u : nc → ℝ) (i j : n)
    (hAgree : ∀ k, yRef k = 0 ∨ secondPartial (fun Y ↦ M Y k) X i j = 0) :
    secondPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u) X i j =
      printedDiagLossHessXX M s X i j := by
  rw [secondPartial_momentStageLoss_diagonal_state yRef s R hM X u i j, printedDiagLossHessXX_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases hAgree k with hy | h2
  · rw [hy, sub_zero]
  · rw [h2]; ring

/-- Planar four-component moment map `M(X) = [\mu_1, \mu_2, \sigma_{11}, \sigma_{22}]^T` used in
Sections 4 and 6 on flattened gPC modal vectors `X : Fin 2 × κ → ℝ`. -/
noncomputable def planarGPCMomentMap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (X : Fin 2 × κ → ℝ) : Fin 4 → ℝ :=
  ![B.mean (Function.curry X) 0, B.mean (Function.curry X) 1,
    B.cov (Function.curry X) 0 0, B.cov (Function.curry X) 1 1]
lemma planarGPCMomentMap_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Type*} [Fintype κ] (B : GPCBasis μ κ) (X : Fin 2 × κ → ℝ) :
    planarGPCMomentMap B X =
      ![B.mean (Function.curry X) 0, B.mean (Function.curry X) 1,
        B.cov (Function.curry X) 0 0, B.cov (Function.curry X) 1 1] := rfl

private lemma curry_update_eq_updateGPCState {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : ι × κ → ℝ) (a : ι) (b : κ) (ξ : ℝ) :
    Function.curry (Function.update X (a, b) ξ) = updateGPCState (Function.curry X) a b ξ := by
  ext i k; by_cases hia : i = a <;> by_cases hkb : k = b <;>
    simp [Function.curry, Function.update, hia, hkb]

section CurryBridges

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ ι : Type*} [Fintype κ]

private lemma contDiff_mean_curry [Fintype ι] (B : GPCBasis μ κ) (i : ι) :
    ContDiff ℝ 2 (fun Y : ι × κ → ℝ ↦ B.mean (Function.curry Y) i) := by
  have heq : (fun Y : ι × κ → ℝ ↦ B.mean (Function.curry Y) i) = coordProjCLM (i, B.zeroIdx) :=
    funext fun Y ↦ B.mean_def (Function.curry Y) i
  rw [heq]; exact (coordProjCLM (i, B.zeroIdx)).contDiff

private lemma contDiff_cov_curry [Fintype ι] (B : GPCBasis μ κ) (p q : ι) :
    ContDiff ℝ 2 (fun Y : ι × κ → ℝ ↦ B.cov (Function.curry Y) p q) := by
  classical
  have heq : (fun Y : ι × κ → ℝ ↦ B.cov (Function.curry Y) p q) =
      fun Y ↦ ∑ k ∈ Finset.univ.erase B.zeroIdx, Y (p, k) * Y (q, k) * B.normSq k :=
    funext fun Y ↦ B.cov_eq_sum_erase (Function.curry Y) p q
  rw [heq]; refine ContDiff.sum fun k _ ↦ ?_
  exact (((coordProjCLM (p, k)).contDiff).mul ((coordProjCLM (q, k)).contDiff)).mul contDiff_const

private lemma contDiff_planarGPCMomentMap (B : GPCBasis μ κ) (k : Fin 4) :
    ContDiff ℝ 2 (fun Y : Fin 2 × κ → ℝ ↦ planarGPCMomentMap B Y k) := by
  fin_cases k
  · exact contDiff_mean_curry B 0
  · exact contDiff_mean_curry B 1
  · exact contDiff_cov_curry B 0 0
  · exact contDiff_cov_curry B 1 1

private lemma firstPartial_mean_curry [DecidableEq κ] [DecidableEq ι]
    (B : GPCBasis μ κ) (X : ι × κ → ℝ) (i a : ι) (b : κ) :
    firstPartial (fun Y ↦ B.mean (Function.curry Y) i) X (a, b) =
      if i = a ∧ b = B.zeroIdx then 1 else 0 := by
  rw [firstPartial_def]
  have hfun : (fun ξ ↦ B.mean (Function.curry (Function.update X (a, b) ξ)) i) =
      fun ξ ↦ B.mean (updateGPCState (Function.curry X) a b ξ) i :=
    funext fun ξ ↦ by rw [curry_update_eq_updateGPCState]
  rw [hfun]; exact (B.hasDerivAt_mean_updateGPCState (Function.curry X) i a b).deriv

private lemma secondPartial_mean_curry [DecidableEq κ] [DecidableEq ι]
    (B : GPCBasis μ κ) (X : ι × κ → ℝ) (i a : ι) (b : κ) (c : ι) (d : κ) :
    secondPartial (fun Y ↦ B.mean (Function.curry Y) i) X (a, b) (c, d) = 0 := by
  rw [secondPartial_def]
  have hfun : (fun η ↦ firstPartial (fun Y ↦ B.mean (Function.curry Y) i)
      (Function.update X (c, d) η) (a, b)) =
      fun _ ↦ if i = a ∧ b = B.zeroIdx then (1 : ℝ) else 0 :=
    funext fun η ↦ firstPartial_mean_curry B (Function.update X (c, d) η) i a b
  rw [hfun, deriv_const]

private lemma firstPartial_cov_curry [DecidableEq κ] [DecidableEq ι]
    (B : GPCBasis μ κ) (X : ι × κ → ℝ) (p q a : ι) (b : κ) :
    firstPartial (fun Y ↦ B.cov (Function.curry Y) p q) X (a, b) =
      B.covFirstPartial (Function.curry X) p q a b := by
  rw [firstPartial_def]
  have hfun : (fun ξ ↦ B.cov (Function.curry (Function.update X (a, b) ξ)) p q) =
      fun ξ ↦ B.cov (updateGPCState (Function.curry X) a b ξ) p q :=
    funext fun ξ ↦ by rw [curry_update_eq_updateGPCState]
  rw [hfun]; exact (B.hasDerivAt_cov_updateGPCState (Function.curry X) p q a b).deriv

private lemma secondPartial_cov_curry [DecidableEq κ] [DecidableEq ι]
    (B : GPCBasis μ κ) (X : ι × κ → ℝ) (p q a : ι) (b : κ) (c : ι) (d : κ) :
    secondPartial (fun Y ↦ B.cov (Function.curry Y) p q) X (a, b) (c, d) =
      B.covSecondPartial p q a b c d := by
  rw [secondPartial_def]
  have hfun : (fun η ↦ firstPartial (fun Y ↦ B.cov (Function.curry Y) p q)
      (Function.update X (c, d) η) (a, b)) =
      fun η ↦ deriv (fun ξ ↦
        B.cov (updateGPCState (updateGPCState (Function.curry X) c d η) a b ξ) p q)
        (updateGPCState (Function.curry X) c d η a b) := by
    ext η; rw [firstPartial_cov_curry, curry_update_eq_updateGPCState,
      (B.hasDerivAt_cov_updateGPCState (updateGPCState (Function.curry X) c d η) p q a b).deriv]
  rw [hfun]; exact (B.hasDerivAt_second_cov_updateGPCState (Function.curry X) p q a b c d).deriv

end CurryBridges

/-- Disproof of the printed gradient formula `\label{eq:lX}` on `gaussianHermiteGPCBasis 2 3`
with Section 4 weights `s = ![0.001, 0.001, 0.001, 0.001]`, `R = 1`, and target `yRef = ![-1, -1,
0, 0]`: at any isotropic Gaussian state `X` with target mean `![-1, -1]`, the true partial
derivative with respect to `X (0, B.zeroIdx)` is `0`, whereas `printedDiagLossGradX` evaluates to
`0.004 \ne 0`. -/
theorem disproof_printed_eq_lX_on_gaussianHermite (σ : ℝ) (u : Fin 1 → ℝ) :
    let B := gaussianHermiteGPCBasis 2 3
    let M := planarGPCMomentMap B
    let s : Fin 4 → ℝ := ![0.001, 0.001, 0.001, 0.001]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let yRef : Fin 4 → ℝ := ![-1, -1, 0, 0]
    let X : Fin 2 × BoundedMultiIndex 2 3 → ℝ :=
      Function.uncurry (isotropicGaussianStateCoeffs (d := 2) (r := 3) (by decide) ![-1, -1] σ)
    B.mean (Function.curry X) = ![-1, -1] ∧
      firstPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u)
        X (0, B.zeroIdx) = 0 ∧
      printedDiagLossGradX M yRef s X (0, B.zeroIdx) = 0.004 ∧
      firstPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u)
        X (0, B.zeroIdx) ≠ printedDiagLossGradX M yRef s X (0, B.zeroIdx) := by
  intro B M s R yRef X
  have hmean : B.mean (Function.curry X) = ![-1, -1] :=
    mean_isotropicGaussianStateCoeffs (d := 2) (r := 3) (by decide) ![-1, -1] σ
  have hp0 : firstPartial (fun Y ↦ M Y 0) X (0, B.zeroIdx) = 1 := by
    simpa [M, planarGPCMomentMap_def] using firstPartial_mean_curry B X 0 0 B.zeroIdx
  have hp1 : firstPartial (fun Y ↦ M Y 1) X (0, B.zeroIdx) = 0 := by
    simpa [M, planarGPCMomentMap_def] using firstPartial_mean_curry B X 1 0 B.zeroIdx
  have hp2 : firstPartial (fun Y ↦ M Y 2) X (0, B.zeroIdx) = 0 := by
    simpa [M, planarGPCMomentMap_def, GPCBasis.covFirstPartial_def] using
      firstPartial_cov_curry B X 0 0 0 B.zeroIdx
  have hp3 : firstPartial (fun Y ↦ M Y 3) X (0, B.zeroIdx) = 0 := by
    simpa [M, planarGPCMomentMap_def, GPCBasis.covFirstPartial_def] using
      firstPartial_cov_curry B X 1 1 0 B.zeroIdx
  have hM0 : M X 0 = -1 := by
    change B.mean (Function.curry X) 0 = -1; rw [hmean]; rfl
  have htrue : firstPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u)
      X (0, B.zeroIdx) = 0 := by
    rw [firstPartial_momentStageLoss_diagonal_state yRef s R
      (fun j ↦ (contDiff_planarGPCMomentMap B j).differentiable two_ne_zero X) u (0, B.zeroIdx),
      Fin.sum_univ_four, hp0, hp1, hp2, hp3]
    change 2 * s 0 * (M X 0 - yRef 0) * 1 + 2 * s 1 * (M X 1 - yRef 1) * 0 +
      2 * s 2 * (M X 2 - yRef 2) * 0 + 2 * s 3 * (M X 3 - yRef 3) * 0 = 0
    rw [hM0]; norm_num [s, yRef]
  have hprint : printedDiagLossGradX M yRef s X (0, B.zeroIdx) = 0.004 := by
    rw [printedDiagLossGradX_def, Fin.sum_univ_four, hp0, hp1, hp2, hp3]; norm_num [s, yRef]
  exact ⟨hmean, htrue, hprint, by rw [htrue, hprint]; norm_num⟩

/-- Disproof of the printed Hessian formula `\label{eq:lXX}` on `gaussianHermiteGPCBasis 2 3`
when the target variance is positive (`yRef = ![-1, -1, 0.025, 0.025]`): along the first Hermite
mode `α = coordBoundedMultiIndex (by decide) 0`, `α ≠ B.zeroIdx` and the true second diagonal
partial derivative differs from `printedDiagLossHessXX` by `-0.0001 ≠ 0` at every state `X`. -/
theorem disproof_printed_eq_lXX_on_gaussianHermite
    (X : Fin 2 × BoundedMultiIndex 2 3 → ℝ) (u : Fin 1 → ℝ) :
    let B := gaussianHermiteGPCBasis 2 3
    let M := planarGPCMomentMap B
    let s : Fin 4 → ℝ := ![0.001, 0.001, 0.001, 0.001]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let yRef : Fin 4 → ℝ := ![-1, -1, 0.025, 0.025]
    let α : BoundedMultiIndex 2 3 := coordBoundedMultiIndex (d := 2) (r := 3) (by decide) 0
    α ≠ B.zeroIdx ∧
      secondPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u)
          X (0, α) (0, α) -
        printedDiagLossHessXX M s X (0, α) (0, α) = -0.0001 ∧
      secondPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u)
          X (0, α) (0, α) ≠
        printedDiagLossHessXX M s X (0, α) (0, α) := by
  intro B M s R yRef α
  have hα_ne : α ≠ B.zeroIdx := by
    rw [gaussianHermiteGPCBasis_zeroIdx]
    intro h; have h0 := congrFun (congrArg Subtype.val h) 0; simp [α] at h0
  have hnorm : B.normSq α = 1 := by
    rw [gaussianHermiteGPCBasis_normSq, Fin.prod_univ_two]; simp [α]
  have hs0 : secondPartial (fun Y ↦ M Y 0) X (0, α) (0, α) = 0 := by
    simpa [M, planarGPCMomentMap_def] using secondPartial_mean_curry B X 0 0 α 0 α
  have hs1 : secondPartial (fun Y ↦ M Y 1) X (0, α) (0, α) = 0 := by
    simpa [M, planarGPCMomentMap_def] using secondPartial_mean_curry B X 1 0 α 0 α
  have hs2 : secondPartial (fun Y ↦ M Y 2) X (0, α) (0, α) = 2 := by
    change secondPartial (fun Y ↦ B.cov (Function.curry Y) 0 0) X (0, α) (0, α) = 2
    rw [secondPartial_cov_curry]
    simp only [GPCBasis.covSecondPartial_def, hα_ne, ↓reduceIte, and_self, hnorm]; norm_num
  have hs3 : secondPartial (fun Y ↦ M Y 3) X (0, α) (0, α) = 0 := by
    simpa [M, planarGPCMomentMap_def, GPCBasis.covSecondPartial_def, hα_ne] using
      secondPartial_cov_curry B X 1 1 0 α 0 α
  have hdiff : secondPartial (fun Y ↦ momentStageLoss M yRef (Matrix.diagonal s) R Y u)
        X (0, α) (0, α) -
      printedDiagLossHessXX M s X (0, α) (0, α) = -0.0001 := by
    rw [secondPartial_momentStageLoss_diagonal_state yRef s R (contDiff_planarGPCMomentMap B)
      X u (0, α) (0, α), printedDiagLossHessXX_def, Fin.sum_univ_four, Fin.sum_univ_four,
      hs0, hs1, hs2, hs3]
    norm_num [s, yRef]; ring
  exact ⟨hα_ne, hdiff, fun heq ↦ by linarith⟩

end ErrataAndCounterexamples

end Papers.arxiv_2409_04468
