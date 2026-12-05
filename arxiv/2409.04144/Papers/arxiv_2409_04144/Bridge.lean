module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongdan Li, Yawen Sun, Huanshui Zhang, "A
   General Method for Optimal Decentralized Control with Current State/Output Feedback
   Strategy", arXiv:2409.04144 (arXiv:2409.04144v1), https://arxiv.org/abs/2409.04144v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2409_04144.AlgorithmAndExamples
public import Papers.arxiv_2409_04144.OutputFeedback
public import Papers.arxiv_2409_04144.StateFeedbackStationarity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Cross-Section Bridges, Output-to-State Reduction, and 4D Example Synthesis

This module provides cross-module mathematical bridges unifying the state-feedback stationarity
analysis, forward/backward Riccati and Kronecker vectorization, Algorithm 1 least-squares solver,
output-feedback optimality theory, and the 4D benchmark example of Hongdan Li, Yawen Sun, and
Huanshui Zhang, *A General Method for Optimal Decentralized Control with Current State/Output
Feedback Strategy* (`arXiv:2409.04144v1`, CC BY 4.0), under standard Lean axioms.

## Main declarations

- **State-feedback ↔ Riccati / Kronecker / Algorithm 1 bridges**:
  - `Papers.arxiv_2409_04144.backwardRiccati_eq_linearBackwardRiccati`:
    identification of the block-diagonal backward Riccati recursion with `linearBackwardRiccati`.
  - `Papers.arxiv_2409_04144.decentralized_steadyState_backward_eq_forward`,
    `Papers.arxiv_2409_04144.decentralized_steadyState_riccati_convergence`:
    Remark 2 equivalence and convergence of forward and backward Riccati sequences for constant
    decentralized gains.
  - `Papers.arxiv_2409_04144.decentralized_kroneckerSysMat_mulVec_eq_rhs_iff`,
    `Papers.arxiv_2409_04144.lsResidual_decentralized_eq_zero_iff`,
    `Papers.arxiv_2409_04144.isStepOptimalDecentralizedGain_iff_lsResidual_eq_zero`:
    equivalence between single-step decentralized optimality / coupled stationarity, the Kronecker
    linear system, and exact zeros of `lsResidual`.
  - `Papers.arxiv_2409_04144.tendsto_decentralized_alg1OuterSeq`:
    superlinear convergence of Algorithm 1 outer iterates to the unique stage-`k` optimal gain pair
    when the block Kronecker matrix is injective.
- **Output-feedback ↔ state-feedback reduction**:
  - `Papers.arxiv_2409_04144.outputFeedbackGain_eq_decentralizedGain`,
    `Papers.arxiv_2409_04144.outputTrajectory_eq_decentralizedTrajectory`,
    `Papers.arxiv_2409_04144.outputCost_eq_decentralizedCost`,
    `Papers.arxiv_2409_04144.outputBackwardRiccati_eq_backwardRiccati`,
    `Papers.arxiv_2409_04144.outputUpsilonMat_eq_upsilonMat`,
    `Papers.arxiv_2409_04144.outputMMat_eq_mMat`,
    `Papers.arxiv_2409_04144.outputOuterProd_eq_stateOuterProd`,
    `Papers.arxiv_2409_04144.outputOptExpr₁_eq_decentralizedStationarity₁_mul`,
    `Papers.arxiv_2409_04144.outputOptExpr₂_eq_decentralizedStationarity₂_mul`.
- **4D Section 4 benchmark bridges**:
  - `Papers.arxiv_2409_04144.example_backwardRiccati_eq_forwardRiccati`,
    `Papers.arxiv_2409_04144.example_step_zero_stationarity_iff_kronecker`,
    `Papers.arxiv_2409_04144.exampleAlg1_residual_antitone`,
    `Papers.arxiv_2409_04144.example_intended_domain_joint_witness`.

## Source correspondence

Compiled source `arXivdecentralized08.tex` (`arXiv:2409.04144v1`):
- Remark 2 and Section 3.2:
  `backwardRiccati_eq_linearBackwardRiccati`,
  `decentralized_steadyState_backward_eq_forward`,
  `decentralized_steadyState_riccati_convergence`,
  `decentralized_kroneckerSysMat_mulVec_eq_rhs_iff`,
  `lsResidual_decentralized_eq_zero_iff`, `tendsto_decentralized_alg1OuterSeq`.
- Section 3.3 (`\label{o1}`–`\label{o3.5}`):
  `outputFeedbackGain_eq_decentralizedGain`, `outputTrajectory_eq_decentralizedTrajectory`,
  `outputCost_eq_decentralizedCost`, `outputBackwardRiccati_eq_backwardRiccati`,
  `outputOptExpr₁_eq_decentralizedStationarity₁_mul`,
  `outputOptExpr₂_eq_decentralizedStationarity₂_mul`.
- Section 4 (4D benchmark example):
  `example_backwardRiccati_eq_forwardRiccati`,
  `example_step_zero_stationarity_iff_kronecker`, `exampleAlg1_residual_antitone`,
  `example_intended_domain_joint_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2409_04144

/-! ### 1. State-feedback Riccati, Kronecker, and Algorithm 1 bridges -/

section StateFeedbackAndKroneckerBridge

variable {n₁ n₂ m₁ m₂ : Type*} [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂]

/-- The block-diagonal backward Riccati recursion `backwardRiccati` coincides with
`linearBackwardRiccati` evaluated at `k ↦ decentralizedGain (K₁ k) (K₂ k)`. -/
theorem backwardRiccati_eq_linearBackwardRiccati (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (N k : ℕ) :
    backwardRiccati A B Q R Pf K₁ K₂ N k =
      linearBackwardRiccati A B Q R (fun j ↦ decentralizedGain (K₁ j) (K₂ j)) Pf N k := by
  suffices h : ∀ d k, N + 1 - k = d →
      backwardRiccati A B Q R Pf K₁ K₂ N k =
        linearBackwardRiccati A B Q R (fun j ↦ decentralizedGain (K₁ j) (K₂ j)) Pf N k from
    h (N + 1 - k) k rfl
  intro d; induction d with
  | zero =>
    intro k hk
    have hgt : N < k := by omega
    rw [backwardRiccati_of_lt A B Q R Pf K₁ K₂ hgt,
      linearBackwardRiccati_of_lt A B Q R _ Pf hgt]
  | succ d ih =>
    intro k hk
    have hle : k ≤ N := by omega
    rw [backwardRiccati_step A B Q R Pf K₁ K₂ hle,
      linearBackwardRiccati_step A B Q R _ Pf hle,
      riccatiStep_def, ih (k + 1) (by omega)]

/-- Forward/backward Riccati equality: for constant decentralized gains `(G₁, G₂)`,
`backwardRiccati` at horizon `N` and stage `k` equals `forwardRiccati` run for `N + 1 - k` steps
from the same terminal matrix `Pf`. -/
theorem decentralized_steadyState_backward_eq_forward
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (G₁ : Matrix m₁ n₁ ℝ) (G₂ : Matrix m₂ n₂ ℝ)
    (N k : ℕ) :
    backwardRiccati A B Q R Pf (fun _ ↦ G₁) (fun _ ↦ G₂) N k =
      forwardRiccati A B Q R (fun _ ↦ decentralizedGain G₁ G₂) Pf (N + 1 - k) := by
  rw [backwardRiccati_eq_linearBackwardRiccati, linearBackwardRiccati_const_eq_forwardRiccati]

/-- Asymptotic steady-state consistency: under a stabilizing constant decentralized gain `(G₁, G₂)`
with closed-loop powers `(A + B * diag(G₁, G₂)) ^ m → 0`, both `forwardRiccati` (from any `P₀`)
and `backwardRiccati` (as horizon `N → ∞`) converge entrywise to the unique steady-state ARE
solution `Pstar`. -/
theorem decentralized_steadyState_riccati_convergence [DecidableEq n₁] [DecidableEq n₂]
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {G₁ : Matrix m₁ n₁ ℝ} {G₂ : Matrix m₂ n₂ ℝ}
    (P₀ Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) {Pstar : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hARE : IsSteadyStateARE A B Q R (decentralizedGain G₁ G₂) Pstar)
    (hF : ∀ i j, Filter.Tendsto
      (fun m : ℕ ↦ ((A + B * decentralizedGain G₁ G₂) ^ m) i j) Filter.atTop (nhds 0))
    (k : ℕ) (i j : n₁ ⊕ n₂) :
    Filter.Tendsto
        (fun m ↦ forwardRiccati A B Q R (fun _ ↦ decentralizedGain G₁ G₂) P₀ m i j)
        Filter.atTop (nhds (Pstar i j)) ∧
      Filter.Tendsto
        (fun N ↦ backwardRiccati A B Q R Pf (fun _ ↦ G₁) (fun _ ↦ G₂) N k i j)
        Filter.atTop (nhds (Pstar i j)) := by
  refine ⟨tendsto_forwardRiccati_of_isSteadyStateARE P₀ hARE hF i j, ?_⟩
  have hbw : ∀ N, backwardRiccati A B Q R Pf (fun _ ↦ G₁) (fun _ ↦ G₂) N k i j =
      linearBackwardRiccati A B Q R (fun _ ↦ decentralizedGain G₁ G₂) Pf N k i j := fun N ↦
    congrArg (fun M : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ ↦ M i j)
      (backwardRiccati_eq_linearBackwardRiccati A B Q R Pf (fun _ ↦ G₁) (fun _ ↦ G₂) N k)
  simp_rw [hbw]
  exact tendsto_linearBackwardRiccati_of_isSteadyStateARE Pf hARE hF k i j

omit [Fintype n₁] [Fintype n₂] in
private lemma stateOuterProd₂₂_isSymm (x : n₁ ⊕ n₂ → ℝ) : (stateOuterProd₂₂ x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, stateOuterProd₂₂_apply, mul_comm]

/-- Equivalence between vanishing of both coupled stationarity residuals
`(decentralizedStationarity₁, decentralizedStationarity₂)` at stage `k` and the block Kronecker
linear system `\bar{A}(k) \bar{x}(k) = \bar{b}(k)`. -/
theorem decentralized_kroneckerSysMat_mulVec_eq_rhs_iff
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (k : ℕ) :
    let xk := decentralizedTrajectory A B K₁ K₂ x₀ k
    let Pnext := backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)
    let Υ := upsilonMat B R Pnext
    let M := mMat B A Pnext
    let X := stateOuterProd xk
    kroneckerSysMatOfBlocks X Υ *ᵥ gainStack (K₁ k) (K₂ k) = kroneckerSysRhsOfBlocks X M ↔
      decentralizedStationarity₁ A B Q R Pf N x₀ K₁ K₂ k = 0 ∧
        decentralizedStationarity₂ A B Q R Pf N x₀ K₁ K₂ k = 0 := by
  dsimp only
  rw [kroneckerSysMatOfBlocks_def, kroneckerSysRhsOfBlocks_def,
    decentralizedStationarity₁_def, decentralizedStationarity₂_def,
    toBlocks₁₁_stateOuterProd, toBlocks₁₂_stateOuterProd, toBlocks₂₂_stateOuterProd]
  exact kroneckerSysMat_mulVec_eq_rhs_iff
    (stateOuterProd₁₁ (decentralizedTrajectory A B K₁ K₂ x₀ k))
    (stateOuterProd₁₂ (decentralizedTrajectory A B K₁ K₂ x₀ k))
    (stateOuterProd₂₂_isSymm (decentralizedTrajectory A B K₁ K₂ x₀ k))
    (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))).toBlocks₁₁
    (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))).toBlocks₁₂
    (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))).toBlocks₂₂
    (mMat B A (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))).toBlocks₁₁
    (mMat B A (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))).toBlocks₁₂
    (mMat B A (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))).toBlocks₂₁
    (mMat B A (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))).toBlocks₂₂
    (K₁ k) (K₂ k)

/-- Exact residual equivalence linking `lsResidual` of the block Kronecker linear system and the
coupled decentralized stationarity residuals at stage `k`. -/
theorem lsResidual_decentralized_eq_zero_iff
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ)
    (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) (k : ℕ) :
    lsResidual
        (kroneckerSysMatOfBlocks (stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k))
          (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))))
        (kroneckerSysRhsOfBlocks (stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k))
          (mMat B A (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))))
        (gainStack (K₁ k) (K₂ k)) = 0 ↔
      decentralizedStationarity₁ A B Q R Pf N x₀ K₁ K₂ k = 0 ∧
        decentralizedStationarity₂ A B Q R Pf N x₀ K₁ K₂ k = 0 := by
  rw [lsResidual_eq_zero_iff]
  exact decentralized_kroneckerSysMat_mulVec_eq_rhs_iff A B Q R Pf N x₀ K₁ K₂ k

/-- Under $Q, R, P_f \succeq 0$, single-step optimality of `(K₁, K₂)` holds if and only if the
Kronecker least-squares residual `lsResidual` vanishes at every stage `k ≤ N`. -/
theorem isStepOptimalDecentralizedGain_iff_lsResidual_eq_zero
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁ : ℕ → Matrix m₁ n₁ ℝ) (K₂ : ℕ → Matrix m₂ n₂ ℝ) :
    IsStepOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂ ↔
      ∀ k ≤ N,
        lsResidual
            (kroneckerSysMatOfBlocks (stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k))
              (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))))
            (kroneckerSysRhsOfBlocks (stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k))
              (mMat B A (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))))
            (gainStack (K₁ k) (K₂ k)) = 0 := by
  rw [isStepOptimalDecentralizedGain_iff_stationarity hQ hR hPf]
  exact forall₂_congr fun k _ ↦
    (lsResidual_decentralized_eq_zero_iff A B Q R Pf N x₀ K₁ K₂ k).symm

/-- Stage-`k` least-squares iterative convergence theorem: when `k ≤ N`, `(K₁, K₂)` is a
step-optimal decentralized gain schedule under `Q, R, Pf ≥ 0`, `Rbar` is positive definite, and the
Kronecker matrix `\bar{A}(k)` is injective, `alg1OuterSeq` converges superlinearly to
`gainStack (K₁ k) (K₂ k)` from every initial iterate `x₀₀`. -/
theorem tendsto_decentralized_alg1OuterSeq [DecidableEq n₁] [DecidableEq n₂]
    [DecidableEq m₁] [DecidableEq m₂]
    {A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ}
    {Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    {Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hPf : Pf.PosSemidef)
    {N k : ℕ} (hk : k ≤ N) {x₀ : n₁ ⊕ n₂ → ℝ}
    {K₁ : ℕ → Matrix m₁ n₁ ℝ} {K₂ : ℕ → Matrix m₂ n₂ ℝ}
    (hstep : IsStepOptimalDecentralizedGain A B Q R Pf N x₀ K₁ K₂)
    {Rbar : Matrix ((n₁ × m₁) ⊕ (n₂ × m₂)) ((n₁ × m₁) ⊕ (n₂ × m₂)) ℝ}
    (hRbar : Rbar.PosDef)
    (hInj : Function.Injective
      (kroneckerSysMatOfBlocks (stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k))
        (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1)))).mulVec)
    (x₀₀ : (n₁ × m₁) ⊕ (n₂ × m₂) → ℝ) :
    Filter.Tendsto
      (fun i ↦ alg1OuterSeq
        (kroneckerSysMatOfBlocks (stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k))
          (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))))
        (kroneckerSysRhsOfBlocks (stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k))
          (mMat B A (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))))
        Rbar x₀₀ i)
      Filter.atTop (nhds (gainStack (K₁ k) (K₂ k))) := by
  have hstat := (isStepOptimalDecentralizedGain_iff_stationarity hQ hR hPf N x₀ K₁ K₂).mp hstep k hk
  have hsol :
      kroneckerSysMatOfBlocks (stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k))
          (upsilonMat B R (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))) *ᵥ
          gainStack (K₁ k) (K₂ k) =
        kroneckerSysRhsOfBlocks (stateOuterProd (decentralizedTrajectory A B K₁ K₂ x₀ k))
          (mMat B A (backwardRiccati A B Q R Pf K₁ K₂ N (k + 1))) :=
    (decentralized_kroneckerSysMat_mulVec_eq_rhs_iff A B Q R Pf N x₀ K₁ K₂ k).mpr hstat
  exact tendsto_alg1OuterSeq hsol hInj hRbar x₀₀

end StateFeedbackAndKroneckerBridge

/-! ### 2. Output-feedback to decentralized state-feedback reduction -/

section OutputToStateBridge

section OutputBasicIds

variable {n₁ n₂ m₁ m₂ p₁ p₂ : Type*}

/-- Output feedback effective gain `K^y H` equals the decentralized state-feedback gain
`decentralizedGain (K₁y * H₁) (K₂y * H₂)`. -/
theorem outputFeedbackGain_eq_decentralizedGain [Fintype p₁] [Fintype p₂]
    (K₁y : Matrix m₁ p₁ ℝ) (K₂y : Matrix m₂ p₂ ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) :
    outputFeedbackGain K₁y K₂y H₁ H₂ = decentralizedGain (K₁y * H₁) (K₂y * H₂) := by
  rw [outputFeedbackGain_eq_fromBlocks, decentralizedGain_def]

/-- Identification of `outputUpsilonMat` and `upsilonMat`. -/
theorem outputUpsilonMat_eq_upsilonMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputUpsilonMat B R Pnext = upsilonMat B R Pnext := by
  rw [outputUpsilonMat_def, upsilonMat_def]

/-- Identification of `outputMMat` and `mMat`. -/
theorem outputMMat_eq_mMat [Fintype n₁] [Fintype n₂]
    (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ) (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (Pnext : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    outputMMat B A Pnext = mMat B A Pnext := by
  rw [outputMMat_def, mMat_def]

/-- Identification of `outputOuterProd` and `stateOuterProd`. -/
theorem outputOuterProd_eq_stateOuterProd (x : n₁ ⊕ n₂ → ℝ) :
    outputOuterProd x = stateOuterProd x := by
  rw [outputOuterProd_def, stateOuterProd_def]

end OutputBasicIds

variable {n₁ n₂ m₁ m₂ p₁ p₂ : Type*}
variable [Fintype n₁] [Fintype n₂] [Fintype m₁] [Fintype m₂] [Fintype p₁] [Fintype p₂]

/-- Closed-loop trajectory under output-feedback gains `(K₁y, K₂y)` equals
`decentralizedTrajectory` with induced state-feedback gains `(fun k ↦ K₁y k * H₁,
fun k ↦ K₂y k * H₂)`. -/
theorem outputTrajectory_eq_decentralizedTrajectory
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    outputTrajectory A B H₁ H₂ K₁y K₂y x₀ =
      decentralizedTrajectory A B (fun k ↦ K₁y k * H₁) (fun k ↦ K₂y k * H₂) x₀ := by
  funext k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [outputTrajectory_succ, decentralizedTrajectory_succ,
      outputFeedbackGain_eq_decentralizedGain, ih]

/-- Finite-horizon output-feedback cost equals `decentralizedCost` under the induced state-feedback
gains `(fun k ↦ K₁y k * H₁, fun k ↦ K₂y k * H₂)`. -/
theorem outputCost_eq_decentralizedCost
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (N : ℕ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (x₀ : n₁ ⊕ n₂ → ℝ) :
    outputCost A B Q R Pf H₁ H₂ N K₁y K₂y x₀ =
      decentralizedCost A B Q R Pf N (fun k ↦ K₁y k * H₁) (fun k ↦ K₂y k * H₂) x₀ := by
  rw [outputCost_eq_sum, decentralizedCost_eq_sum]
  have htraj := outputTrajectory_eq_decentralizedTrajectory A B H₁ H₂ K₁y K₂y x₀
  simp only [htraj, outputFeedbackGain_eq_decentralizedGain, decentralizedControl_apply]

/-- Output-feedback backward Riccati matrix `outputBackwardRiccati` coincides with
`backwardRiccati` evaluated along the induced gains `(fun k ↦ K₁y k * H₁, fun k ↦ K₂y k * H₂)`. -/
theorem outputBackwardRiccati_eq_backwardRiccati
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ)
    (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ) (N : ℕ)
    (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) :
    outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y k =
      backwardRiccati A B Q R Pf (fun j ↦ K₁y j * H₁) (fun j ↦ K₂y j * H₂) N k := by
  suffices h : ∀ d k, N + 1 - k = d →
      outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y k =
        backwardRiccati A B Q R Pf (fun j ↦ K₁y j * H₁) (fun j ↦ K₂y j * H₂) N k from
    h (N + 1 - k) k rfl
  intro d; induction d with
  | zero =>
    intro k hk
    have hgt : N < k := by omega
    rw [outputBackwardRiccati_of_gt A B Q R Pf H₁ H₂ N K₁y K₂y (by omega),
      backwardRiccati_of_lt A B Q R Pf _ _ hgt]
  | succ d ih =>
    intro k hk
    have hle : k ≤ N := by omega
    rw [outputBackwardRiccati_step A B Q R Pf H₁ H₂ N K₁y K₂y hle, outputRiccatiStep_def,
      backwardRiccati_step A B Q R Pf _ _ hle, outputFeedbackGain_eq_decentralizedGain,
      ih (k + 1) (by omega)]

/-- The first output-feedback optimality residual equals the first state-feedback stationarity
residual (evaluated at induced gains `fun j ↦ Kᵢy j * Hᵢ`) right-multiplied by `H₁ᵀ`. -/
theorem outputOptExpr₁_eq_decentralizedStationarity₁_mul
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) :
    outputOptExpr₁
        (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
        (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
        H₁ H₂ (K₁y k) (K₂y k)
        (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) =
      decentralizedStationarity₁ A B Q R Pf N x₀
        (fun j ↦ K₁y j * H₁) (fun j ↦ K₂y j * H₂) k * H₁ᵀ := by
  rw [outputOptExpr₁_def, decentralizedStationarity₁_def,
    outputBackwardRiccati_eq_backwardRiccati, outputUpsilonMat_eq_upsilonMat, outputMMat_eq_mMat,
    outputTrajectory_eq_decentralizedTrajectory, outputOuterProd_eq_stateOuterProd,
    toBlocks₁₁_stateOuterProd, toBlocks₁₂_stateOuterProd]
  simp only [Matrix.add_mul, Matrix.mul_assoc]

/-- The second output-feedback optimality residual equals the second state-feedback stationarity
residual (evaluated at induced gains `fun j ↦ Kᵢy j * Hᵢ`) right-multiplied by `H₂ᵀ`. -/
theorem outputOptExpr₂_eq_decentralizedStationarity₂_mul
    (A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (B : Matrix (n₁ ⊕ n₂) (m₁ ⊕ m₂) ℝ)
    (Q : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (R : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ)
    (Pf : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (H₁ : Matrix p₁ n₁ ℝ) (H₂ : Matrix p₂ n₂ ℝ)
    (N : ℕ) (x₀ : n₁ ⊕ n₂ → ℝ) (K₁y : ℕ → Matrix m₁ p₁ ℝ) (K₂y : ℕ → Matrix m₂ p₂ ℝ) (k : ℕ) :
    outputOptExpr₂
        (outputUpsilonMat B R (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
        (outputMMat B A (outputBackwardRiccati A B Q R Pf H₁ H₂ N K₁y K₂y (k + 1)))
        H₁ H₂ (K₁y k) (K₂y k)
        (outputOuterProd (outputTrajectory A B H₁ H₂ K₁y K₂y x₀ k)) =
      decentralizedStationarity₂ A B Q R Pf N x₀
        (fun j ↦ K₁y j * H₁) (fun j ↦ K₂y j * H₂) k * H₂ᵀ := by
  rw [outputOptExpr₂_def, decentralizedStationarity₂_def,
    outputBackwardRiccati_eq_backwardRiccati, outputUpsilonMat_eq_upsilonMat, outputMMat_eq_mMat,
    outputTrajectory_eq_decentralizedTrajectory, outputOuterProd_eq_stateOuterProd,
    toBlocks₁₂_stateOuterProd, toBlocks₂₂_stateOuterProd]
  simp only [Matrix.add_mul, Matrix.mul_assoc]
  abel

end OutputToStateBridge

/-! ### 3. Section 4 4D benchmark example bridges -/

section FourDimBenchmarkBridge

/-- On the 4D benchmark system (`exampleABlock`, `exampleBBlock`, `exampleQBlock`,
`exampleRBlock`, `exampleP₀Block`), backward Riccati evaluation under constant decentralized gains
`(G₁, G₂)` equals forward Riccati evaluation from `exampleP₀Block`. -/
theorem example_backwardRiccati_eq_forwardRiccati
    (G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ) (N k : ℕ) :
    backwardRiccati exampleABlock exampleBBlock exampleQBlock exampleRBlock exampleP₀Block
        (fun _ ↦ G₁) (fun _ ↦ G₂) N k =
      forwardRiccati exampleABlock exampleBBlock exampleQBlock exampleRBlock
        (fun _ ↦ decentralizedGain G₁ G₂) exampleP₀Block (N + 1 - k) :=
  decentralized_steadyState_backward_eq_forward
    exampleABlock exampleBBlock exampleQBlock exampleRBlock exampleP₀Block G₁ G₂ N k

private lemma exampleQBlock_posDef : exampleQBlock.PosDef := by
  rw [exampleQBlock_def]; exact exampleQ_posDef.submatrix finSumFinEquiv.injective

private lemma exampleRBlock_posDef : exampleRBlock.PosDef := by
  rw [exampleRBlock_def]; exact exampleR_posDef.submatrix finSumFinEquiv.injective

private lemma exampleP₀Block_posDef : exampleP₀Block.PosDef := by
  rw [exampleP₀Block_def]; exact exampleP₀_posDef.submatrix finSumFinEquiv.injective

/-- At `k = 0`, `N = 0` on the 4D benchmark example, solving `\bar{A}(0) \bar{x}(0) = \bar{b}(0)`
with `\bar{A}(0) = exampleBarA₀`, `\bar{b}(0) = exampleBarb₀` is equivalent to global optimality
of the constant gain `(G₁, G₂)` for horizon `N = 0`. -/
theorem example_step_zero_stationarity_iff_kronecker
    (G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    exampleBarA₀ *ᵥ gainStack G₁ G₂ = exampleBarb₀ ↔
      IsOptimalDecentralizedGain exampleABlock exampleBBlock exampleQBlock exampleRBlock
        exampleP₀Block 0 examplex₀Block (fun _ ↦ G₁) (fun _ ↦ G₂) := by
  have hopt := isOptimalDecentralizedGain_zero_iff (A := exampleABlock) (B := exampleBBlock)
    exampleQBlock_posDef.posSemidef exampleRBlock_posDef.posSemidef exampleP₀Block_posDef.posSemidef
    examplex₀Block (fun _ ↦ G₁) (fun _ ↦ G₂)
  have hst := decentralized_kroneckerSysMat_mulVec_eq_rhs_iff
    exampleABlock exampleBBlock exampleQBlock exampleRBlock exampleP₀Block
    0 examplex₀Block (fun _ ↦ G₁) (fun _ ↦ G₂) 0
  have hbarA :
      kroneckerSysMatOfBlocks
          (stateOuterProd (decentralizedTrajectory exampleABlock exampleBBlock
            (fun _ ↦ G₁) (fun _ ↦ G₂) examplex₀Block 0))
          (upsilonMat exampleBBlock exampleRBlock
            (backwardRiccati exampleABlock exampleBBlock exampleQBlock exampleRBlock
              exampleP₀Block (fun _ ↦ G₁) (fun _ ↦ G₂) 0 1)) = exampleBarA₀ := by
    rw [decentralizedTrajectory_zero, backwardRiccati_terminal, exampleBarA₀_def,
      exampleX₀_def, exampleΥ₀_def, stateOuterProd_def, upsilonMat_def]
  have hbarb :
      kroneckerSysRhsOfBlocks
          (stateOuterProd (decentralizedTrajectory exampleABlock exampleBBlock
            (fun _ ↦ G₁) (fun _ ↦ G₂) examplex₀Block 0))
          (mMat exampleBBlock exampleABlock
            (backwardRiccati exampleABlock exampleBBlock exampleQBlock exampleRBlock
              exampleP₀Block (fun _ ↦ G₁) (fun _ ↦ G₂) 0 1)) = exampleBarb₀ := by
    rw [decentralizedTrajectory_zero, backwardRiccati_terminal, exampleBarb₀_def,
      exampleX₀_def, stateOuterProd_def, mMat_def]
  dsimp only at hst
  rw [hbarA, hbarb] at hst
  rw [hst, decentralizedStationarity₁_def, decentralizedStationarity₂_def,
    decentralizedTrajectory_zero, backwardRiccati_terminal, hopt]

/-- On the 4D benchmark example, least-squares iterative descent (`alg1OuterSeq` on `exampleBarA₀`,
`exampleBarb₀`) with any positive-definite regularization `Rbar` produces monotonically
nonincreasing residuals for any starting vector `w₀`. -/
theorem exampleAlg1_residual_antitone
    {Rbar : Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ} (hRbar : Rbar.PosDef)
    (w₀ : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ) :
    Antitone (fun i ↦ lsResidual exampleBarA₀ exampleBarb₀
      (alg1OuterSeq exampleBarA₀ exampleBarb₀ Rbar w₀ i)) :=
  lsResidual_alg1OuterSeq_antitone exampleBarA₀ exampleBarb₀ hRbar w₀

/-- Combined intended-domain witness uniting the 4D benchmark matrices, forward Riccati
positivity, singularity of `\bar{A}(0)`, regularization invertibility, and exact `N = 0` global
optimality equivalence with the Kronecker linear system. -/
theorem example_intended_domain_joint_witness :
    exampleQBlock.PosDef ∧ exampleRBlock.PosDef ∧ exampleP₀Block.PosDef ∧
      exampleΥ₀.PosDef ∧ exampleBarA₀.PosSemidef ∧
      (∃ w ≠ 0, exampleBarA₀ *ᵥ w = 0) ∧
      ((alg1Matrix exampleBarA₀ 1).PosDef ∧ IsUnit (alg1Matrix exampleBarA₀ 1)) ∧
      (∀ G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ,
        exampleBarA₀ *ᵥ gainStack G₁ G₂ = exampleBarb₀ ↔
          IsOptimalDecentralizedGain exampleABlock exampleBBlock exampleQBlock exampleRBlock
            exampleP₀Block 0 examplex₀Block (fun _ ↦ G₁) (fun _ ↦ G₂)) :=
  ⟨exampleQBlock_posDef, exampleRBlock_posDef, exampleP₀Block_posDef,
    exampleΥ₀_posDef, exampleBarA₀_posSemidef, exists_ne_zero_exampleBarA₀_mulVec_eq_zero,
    exampleAlg1Matrix₀_posDef Matrix.PosDef.one,
    example_step_zero_stationarity_iff_kronecker⟩

end FourDimBenchmarkBridge

end Papers.arxiv_2409_04144
