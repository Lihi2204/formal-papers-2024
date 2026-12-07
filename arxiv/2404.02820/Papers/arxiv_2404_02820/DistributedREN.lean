module

/- Source paper attribution (adapted work):
   Adapted from: Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo Ferrari-Trecate,
   "Optimal distributed control with stability guarantees by training a network of neural
   closed-loop maps", arXiv:2404.02820v2, https://arxiv.org/abs/2404.02820v2.
   Copyright (c) 2024 Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo
   Ferrari-Trecate, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_02820.NetworkedREN

import Mathlib.Data.Finset.Fold

/-!
# Distributed Neighbor-to-Neighbor Networked REN Controllers and Sparse-Graph Benchmark

This module unifies the unconstrained networked Recurrent Equilibrium Network (REN) parametrization
(`Papers.arxiv_2404_02820.NetworkedREN`) with the neighbor-to-neighbor Internal-Model Control (IMC)
implementation (`Papers.arxiv_2404_02820.NetworkedController`) from Danilo Saccani, Leonardo
Massai, Luca Furieri, and Giancarlo Ferrari-Trecate, *Optimal distributed control with stability
guarantees by training a network of neural closed-loop maps* (`arXiv:2404.02820v2`), proved under
standard Lean axioms, and instantiates the complete theory on a non-complete 3-agent sparse
path-graph nonlinear ReLU-REN benchmark.

Specifically, we establish two main components:

1. **Strictly-causal-readout free RENs and unconstrained Optimal Distributed Control (ODC)
   synthesis**: whenever each local free REN parameter satisfies `D₁₂ = 0` and `N₂₂ = 0`—captured
   without constraints by the 7-field bundle `Papers.arxiv_2404_02820.RENStrictlyCausalParam`—each
   local sub-operator `Papers.arxiv_2404_02820.renFreeSubOp` has strictly causal readout
   (`Papers.arxiv_2404_02820.hasStrictlyCausalReadout_renFreeSubOp`),
   `Papers.arxiv_2404_02820.networkedRENOp` coincides identically with
   `Papers.arxiv_2404_02820.strictlyCausalInterconnectedOp`
   (`Papers.arxiv_2404_02820.networkedRENOp_eq_strictlyCausalInterconnectedOp`), and the
   neighbor-to-neighbor feedback policy `Papers.arxiv_2404_02820.distributedRENPolicy` satisfies
   `Papers.arxiv_2404_02820.IsODCFeasible` for all unconstrained neural and gain parameters
   `(θ, b)` while reproducing the exact closed-loop state and control maps of centralized Neur-SLS
   feedback (`Papers.arxiv_2404_02820.thm_distributedREN_isODCFeasible`,
   `Papers.arxiv_2404_02820.closedLoop_distributedRENPolicy_eq_networkedREN`).
2. **Non-complete 3-agent sparse path-graph nonlinear ReLU-REN benchmark**: on the undirected path
   graph `0 — 1 — 2` (`Papers.arxiv_2404_02820.pathGraph3`, with `¬ pathGraph3.Adj 0 2` and a
   causal non-distributed separator
   `Papers.arxiv_2404_02820.exists_causal_not_isDistributedPolicy_pathGraph3`), we construct a
   contractive coupled nonlinear saturation plant `Papers.arxiv_2404_02820.pathSatLocalMap`, a
   graph-sparse interconnection `Papers.arxiv_2404_02820.pathBenchmarkInterconnection` with nonempty
   active and inactive input index sets and strictly positive local gains
   `Papers.arxiv_2404_02820.etaGain_pos_pathBenchmark`, and an explicit ReLU-REN parameter
   `Papers.arxiv_2404_02820.pathBenchmarkParam` generating a nonzero ODC-feasible distributed policy
   (`Papers.arxiv_2404_02820.sparsePathBenchmark_nonvacuity`).

## Main declarations

- **Strictly-causal-readout free RENs and distributed ODC synthesis**:
  `Papers.arxiv_2404_02820.hasStrictlyCausalReadout_renFreeSubOp`,
  `Papers.arxiv_2404_02820.networkedRENOp_eq_strictlyCausalInterconnectedOp`,
  `Papers.arxiv_2404_02820.isODCFeasible_distributedIMCPolicy_renFreeSubOp`,
  `Papers.arxiv_2404_02820.RENStrictlyCausalParam`,
  `Papers.arxiv_2404_02820.RENStrictlyCausalParam.toFreeParam`,
  `Papers.arxiv_2404_02820.hasStrictlyCausalReadout_toFreeParam`,
  `Papers.arxiv_2404_02820.distributedRENPolicy`,
  `Papers.arxiv_2404_02820.closedLoop_distributedRENPolicy_eq_networkedREN`,
  `Papers.arxiv_2404_02820.thm_distributedREN_isODCFeasible`.
- **Non-complete 3-agent sparse path-graph ReLU-REN benchmark**:
  `Papers.arxiv_2404_02820.pathGraph3`, `Papers.arxiv_2404_02820.pathGraph3_adj_01`,
  `Papers.arxiv_2404_02820.pathGraph3_adj_12`, `Papers.arxiv_2404_02820.not_pathGraph3_adj_02`,
  `Papers.arxiv_2404_02820.exists_causal_not_isDistributedPolicy_pathGraph3`,
  `Papers.arxiv_2404_02820.pathSatLocalMap`,
  `Papers.arxiv_2404_02820.isOpenLoopL2Plant_pathSatLocalMap`,
  `Papers.arxiv_2404_02820.pathBenchmarkInterconnection`,
  `Papers.arxiv_2404_02820.respectsGraph_pathBenchmark`,
  `Papers.arxiv_2404_02820.isBlockDiag_mVw_pathBenchmark`,
  `Papers.arxiv_2404_02820.satisfiesInputRouting_mVw_pathBenchmark`,
  `Papers.arxiv_2404_02820.satisfiesOutputOrtho_mUz_pathBenchmark`,
  `Papers.arxiv_2404_02820.activeInputIndices_nonempty_pathBenchmark`,
  `Papers.arxiv_2404_02820.inactiveInputIndices_nonempty_pathBenchmark`,
  `Papers.arxiv_2404_02820.etaGain_pos_pathBenchmark`,
  `Papers.arxiv_2404_02820.pathBenchmarkParam`,
  `Papers.arxiv_2404_02820.isODCFeasible_pathBenchmark_witness`,
  `Papers.arxiv_2404_02820.sparsePathBenchmark_nonvacuity`.

## Source correspondence

- `Main_v1.tex` (`arXiv:2404.02820v2`):
  - Section II.B (`\label{eq:distributed_constraint}`, `\label{eq:NLPproblem}`,
    `\label{seq:costODC}`, `\label{seq:distrConstr}`, `\label{seq:globalStab}`):
    `Papers.arxiv_2404_02820.exists_causal_not_isDistributedPolicy_pathGraph3`,
    `Papers.arxiv_2404_02820.isODCFeasible_distributedIMCPolicy_renFreeSubOp`,
    `Papers.arxiv_2404_02820.thm_distributedREN_isODCFeasible`.
  - Section III.A (`\label{sec:InterconOper}`, `\eqref{eq:nonlinsuboperlocal}`,
    `\eqref{eq:interconnUE}`, Fig. 2 `\label{fig:localContr}`, Proposition 1 `\label{propstab}`):
    `Papers.arxiv_2404_02820.networkedRENOp_eq_strictlyCausalInterconnectedOp`,
    `Papers.arxiv_2404_02820.distributedRENPolicy`,
    `Papers.arxiv_2404_02820.closedLoop_distributedRENPolicy_eq_networkedREN`.
  - Section III.B (`\eqref{eq:singleREN}`, Assumption 2 `\label{ass2}`, Remark 4, Theorem 1
    `\label{thm:param}`, `\eqref{eq:paramthm}`, `\eqref{eq:pesithm}`, Algorithm 1
    `\label{alg:training}`): `Papers.arxiv_2404_02820.hasStrictlyCausalReadout_renFreeSubOp`,
    `Papers.arxiv_2404_02820.RENStrictlyCausalParam`,
    `Papers.arxiv_2404_02820.thm_distributedREN_isODCFeasible`.
  - Section IV (sparse distributed nonlinear benchmark instantiating `\eqref{eq:nonlinsyslocal}`,
    `\eqref{eq:NLPproblem}`, and Theorem 1): `Papers.arxiv_2404_02820.pathGraph3`,
    `Papers.arxiv_2404_02820.pathSatLocalMap`,
    `Papers.arxiv_2404_02820.pathBenchmarkInterconnection`,
    `Papers.arxiv_2404_02820.pathBenchmarkParam`,
    `Papers.arxiv_2404_02820.sparsePathBenchmark_nonvacuity`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02820

open scoped BigOperators Matrix

/-! ### 1. Strictly-Causal-Readout Free RENs and Distributed ODC Feasibility -/

section StrictlyCausalREN

/-- Whenever a free REN parameter bundle `θ` has zero input-to-neuron matrix `θ.D₁₂ = 0` and zero
raw feedthrough matrix `θ.N₂₂ = 0`, the induced state-space sub-operator `renFreeSubOp θ γ σ` has
strictly causal readout for all gain bounds `γ` and scalar activations `σ`. -/
theorem hasStrictlyCausalReadout_renFreeSubOp {c s : ℕ} {ι_v ι_z : Type*}
    [Fintype ι_v] [Fintype ι_z] (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) (σ : ℝ → ℝ)
    (hD₁₂ : θ.D₁₂ = 0) (hN₂₂ : θ.N₂₂ = 0) :
    HasStrictlyCausalReadout (renFreeSubOp θ γ σ) := by
  have hWD₁₂ : (renFreeWeights θ γ).D₁₂ = 0 := by
    by_cases hγ : 0 < γ
    · rw [renFreeWeights_D₁₂ θ hγ, hD₁₂]
    · rw [renFreeWeights_of_nonpos θ (not_lt.mp hγ), RENWeights.zero_D₁₂]
  have hWD₂₂ : (renFreeWeights θ γ).D₂₂ = 0 := by
    by_cases hγ : 0 < γ
    · rw [renFreeWeights_D₂₂ θ hγ, hN₂₂, smul_zero]
    · rw [renFreeWeights_of_nonpos θ (not_lt.mp hγ), RENWeights.zero_D₂₂]
  rw [hasStrictlyCausalReadout_def]
  intro ξ v₁ v₂
  rw [renFreeSubOp_def, RENWeights.toSubOp_readout, RENWeights.toSubOp_readout,
    RENWeights.neuronEq_def, RENWeights.neuronEq_def, hWD₁₂, hWD₂₂]
  simp only [Matrix.zero_mulVec]

/-- When every local free REN parameter satisfies `(θ i).D₁₂ = 0` and `(θ i).N₂₂ = 0`, the
coupled networked REN operator `networkedRENOp M γ_R σ θ b` coincides identically with the
recursive strictly causal interconnection `strictlyCausalInterconnectedOp`. -/
theorem networkedRENOp_eq_strictlyCausalInterconnectedOp
    {N : ℕ} {nDim mDim qDim rDim cDim sDim : Fin N → ℕ}
    (M : InterconnectionMatrices nDim mDim qDim rDim)
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (rDim i)))
    (b : Fin N → ℝ) (hSC_θ : ∀ i : Fin N, (θ i).D₁₂ = 0 ∧ (θ i).N₂₂ = 0) :
    networkedRENOp M γ_R σ θ b =
      strictlyCausalInterconnectedOp
        (fun i ↦ renFreeSubOp (θ i) (etaGain M γ_R b i) σ) 0 M :=
  eq_strictlyCausalInterconnectedOp_of_isInterconnectionRealization
    (fun i ↦ hasStrictlyCausalReadout_renFreeSubOp (θ i) (etaGain M γ_R b i) σ
      (hSC_θ i).1 (hSC_θ i).2)
    (isInterconnectionRealization_networkedRENOp M h_vw h_uz hγ_R hσ θ b)

/-- Distributed ODC feasibility and closed-loop equivalence of `distributedIMCPolicy` for free REN
sub-operators satisfying `(θ i).D₁₂ = 0` and `(θ i).N₂₂ = 0`: under open-loop $\mathcal{L}_2$
plant stability, `RespectsGraph G M`, block-diagonal input routing `M.mVw`, and `M.mUz = 1`, the
distributed IMC policy is ODC-feasible and reproduces the exact closed-loop state and control maps
of `neurSLSPolicy (globalPlantOp f) (networkedRENOp M γ_R σ θ b)`. -/
theorem isODCFeasible_distributedIMCPolicy_renFreeSubOp
    {N : ℕ} {G : SimpleGraph (Fin N)} {nDim mDim qDim cDim sDim : Fin N → ℕ}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i))}
    {M : InterconnectionMatrices nDim mDim qDim mDim}
    (hF : IsOpenLoopL2Plant (globalPlantOp f))
    (hGraph : RespectsGraph G M) (hVw : IsBlockDiag M.mVw)
    (h_vw : SatisfiesInputRouting M.mVw) (hUz : M.mUz = 1)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENFreeParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (mDim i)))
    (b : Fin N → ℝ) (hSC_θ : ∀ i : Fin N, (θ i).D₁₂ = 0 ∧ (θ i).N₂₂ = 0) :
    let K := distributedIMCPolicy (globalPlantOp f)
      (fun i ↦ renFreeSubOp (θ i) (etaGain M γ_R b i) σ) 0 M
    let R := networkedRENOp M γ_R σ θ b
    IsODCFeasible G f K ∧
      closedLoopStateMap (globalPlantOp f) K =
        closedLoopStateMap (globalPlantOp f) (neurSLSPolicy (globalPlantOp f) R) ∧
      closedLoopControlMap (globalPlantOp f) K =
        closedLoopControlMap (globalPlantOp f) (neurSLSPolicy (globalPlantOp f) R) ∧
      closedLoopControlMap (globalPlantOp f) K = R := by
  intro K R
  have hSC : ∀ i : Fin N,
      HasStrictlyCausalReadout (renFreeSubOp (θ i) (etaGain M γ_R b i) σ) :=
    fun i ↦ hasStrictlyCausalReadout_renFreeSubOp (θ i) (etaGain M γ_R b i) σ
      (hSC_θ i).1 (hSC_θ i).2
  have hDiss : ∀ i : Fin N,
      IsDissipativeSubOp (renFreeSubOp (θ i) (etaGain M γ_R b i) σ) (etaGain M γ_R b i)
        (fun ξ_i ↦ ξ_i ⬝ᵥ (renFreeLyapunovP (θ i) (etaGain M γ_R b i) *ᵥ ξ_i)) :=
    fun i ↦ isDissipativeSubOp_renFreeSubOp (θ i) (etaGain M γ_R b i) hσ
  have h_uz : SatisfiesOutputOrtho M.mUz := hUz ▸ (satisfiesOutputOrtho_one mDim).2
  have hLMI : SatisfiesInterconnectionLMI M (alphaWeight M b) (etaGain M γ_R b) γ_R :=
    satisfiesInterconnectionLMI_etaGain M h_vw h_uz hγ_R b
  have hFeas : IsODCFeasible G f K :=
    isODCFeasible_distributedIMCPolicy 0 hF hDiss hSC hGraph hVw hUz
      ⟨alphaWeight M b, alphaWeight_nonneg M b, hLMI⟩
  obtain ⟨hEqX, hEqU⟩ :=
    closedLoop_distributedIMCPolicy_eq_neurSLSPolicy 0 hF.isStrictlyCausalPlant hSC hUz
  have hR_eq : R = strictlyCausalInterconnectedOp
      (fun i ↦ renFreeSubOp (θ i) (etaGain M γ_R b i) σ) 0 M :=
    networkedRENOp_eq_strictlyCausalInterconnectedOp M h_vw h_uz hγ_R hσ θ b hSC_θ
  rw [← hR_eq] at hEqX hEqU
  have hCtrlR : closedLoopControlMap (globalPlantOp f) K = R :=
    hEqU.trans (closedLoopControlMap_neurSLSPolicy_eq hF.isStrictlyCausalPlant
      (isCausalOp_networkedRENOp M γ_R σ θ b))
  exact ⟨hFeas, hEqX, hEqU, hCtrlR⟩

/-- Unconstrained real parameter bundle for a strictly-causal-readout free Recurrent Equilibrium
Network with hidden-state dimension `c`, neuron count `s`, input index type `ι_v`, and output index
type `ι_z`, comprising the seven free matrices `(X, Y₁, Y₁₁, dLambda, B₂E, C₂, D₂₁)` with
input-to-neuron and direct-feedthrough terms structurally zero. -/
@[ext]
structure RENStrictlyCausalParam (c s : ℕ) (ι_v ι_z : Type*) where
  /-- Unconstrained factor `X` in the composite positive-definite dissipation matrix `H`. -/
  X : Matrix ((Fin c ⊕ Fin s) ⊕ Fin c) ((Fin c ⊕ Fin s) ⊕ Fin c) ℝ
  /-- Unconstrained skew-symmetry generator `Y₁ ∈ ℝ^{c × c}` in `E`. -/
  Y₁ : Matrix (Fin c) (Fin c) ℝ
  /-- Unconstrained skew-symmetry generator `Y₁₁ ∈ ℝ^{s × s}` in `D₁₁`. -/
  Y₁₁ : Matrix (Fin s) (Fin s) ℝ
  /-- Unconstrained log-multiplier vector `dLambda ∈ ℝ^s` defining `diag(exp(dLambda))`. -/
  dLambda : Fin s → ℝ
  /-- Unconstrained scaled input-to-state matrix `B₂E = E B₂ ∈ ℝ^{c × |ι_v|}`. -/
  B₂E : Matrix (Fin c) ι_v ℝ
  /-- Unconstrained state-to-output matrix `C₂ ∈ ℝ^{|ι_z| × c}`. -/
  C₂ : Matrix ι_z (Fin c) ℝ
  /-- Unconstrained activated-neuron-to-output matrix `D₂₁ ∈ ℝ^{|ι_z| × s}`. -/
  D₂₁ : Matrix ι_z (Fin s) ℝ

section ParamAPI

variable {c s : ℕ} {ι_v ι_z : Type*}

/-- Zero parameter bundle for `RENStrictlyCausalParam`. -/
instance instZeroRENStrictlyCausalParam : Zero (RENStrictlyCausalParam c s ι_v ι_z) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Default `Inhabited` instance for `RENStrictlyCausalParam`, inhabited by `0`. -/
instance instInhabitedRENStrictlyCausalParam : Inhabited (RENStrictlyCausalParam c s ι_v ι_z) :=
  ⟨0⟩

/-- Canonical embedding of `RENStrictlyCausalParam` into `RENFreeParam` setting `D₁₂ := 0` and
`N₂₂ := 0` so that the induced REN sub-operator has strictly causal readout. -/
def RENStrictlyCausalParam.toFreeParam (θ : RENStrictlyCausalParam c s ι_v ι_z) :
    RENFreeParam c s ι_v ι_z where
  X := θ.X
  Y₁ := θ.Y₁
  Y₁₁ := θ.Y₁₁
  dLambda := θ.dLambda
  B₂E := θ.B₂E
  D₁₂ := 0
  C₂ := θ.C₂
  D₂₁ := θ.D₂₁
  N₂₂ := 0

/-- Definitional expansion of `RENStrictlyCausalParam.toFreeParam`. -/
theorem RENStrictlyCausalParam.toFreeParam_def (θ : RENStrictlyCausalParam c s ι_v ι_z) :
    θ.toFreeParam =
      { X := θ.X, Y₁ := θ.Y₁, Y₁₁ := θ.Y₁₁, dLambda := θ.dLambda,
        B₂E := θ.B₂E, D₁₂ := 0, C₂ := θ.C₂, D₂₁ := θ.D₂₁, N₂₂ := 0 } := rfl

@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_X
    (θ : RENStrictlyCausalParam c s ι_v ι_z) : θ.toFreeParam.X = θ.X := rfl
@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_Y₁
    (θ : RENStrictlyCausalParam c s ι_v ι_z) : θ.toFreeParam.Y₁ = θ.Y₁ := rfl
@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_Y₁₁
    (θ : RENStrictlyCausalParam c s ι_v ι_z) : θ.toFreeParam.Y₁₁ = θ.Y₁₁ := rfl
@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_dLambda
    (θ : RENStrictlyCausalParam c s ι_v ι_z) : θ.toFreeParam.dLambda = θ.dLambda := rfl
@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_B₂E
    (θ : RENStrictlyCausalParam c s ι_v ι_z) : θ.toFreeParam.B₂E = θ.B₂E := rfl
@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_D₁₂
    (θ : RENStrictlyCausalParam c s ι_v ι_z) : θ.toFreeParam.D₁₂ = 0 := rfl
@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_C₂
    (θ : RENStrictlyCausalParam c s ι_v ι_z) : θ.toFreeParam.C₂ = θ.C₂ := rfl
@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_D₂₁
    (θ : RENStrictlyCausalParam c s ι_v ι_z) : θ.toFreeParam.D₂₁ = θ.D₂₁ := rfl
@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_N₂₂
    (θ : RENStrictlyCausalParam c s ι_v ι_z) : θ.toFreeParam.N₂₂ = 0 := rfl
@[simp, grind =] theorem RENStrictlyCausalParam.toFreeParam_zero :
    (0 : RENStrictlyCausalParam c s ι_v ι_z).toFreeParam = 0 := rfl

/-- Every local REN sub-operator generated by `RENStrictlyCausalParam.toFreeParam` has strictly
causal readout for all gain bounds `γ` and scalar activations `σ`. -/
theorem hasStrictlyCausalReadout_toFreeParam [Fintype ι_v] [Fintype ι_z]
    (θ : RENStrictlyCausalParam c s ι_v ι_z) (γ : ℝ) (σ : ℝ → ℝ) :
    HasStrictlyCausalReadout (renFreeSubOp θ.toFreeParam γ σ) :=
  hasStrictlyCausalReadout_renFreeSubOp θ.toFreeParam γ σ rfl rfl

end ParamAPI

section DistributedSynthesis

variable {N : ℕ} {G : SimpleGraph (Fin N)} {nDim mDim qDim cDim sDim : Fin N → ℕ}

/-- Neighbor-to-neighbor distributed state-feedback policy synthesized by interconnecting `N`
strictly-causal-readout free-parametrized local RENs `(θ i).toFreeParam` with local gains
`etaGain M γ_R b i` from zero initial hidden states via `distributedIMCPolicy`. -/
noncomputable def distributedRENPolicy
    (f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i)))
    (M : InterconnectionMatrices nDim mDim qDim mDim) (γ_R : ℝ) (σ : ℝ → ℝ)
    (θ : ∀ i : Fin N, RENStrictlyCausalParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (mDim i)))
    (b : Fin N → ℝ) :
    (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) :=
  distributedIMCPolicy (globalPlantOp f)
    (fun i ↦ renFreeSubOp (θ i).toFreeParam (etaGain M γ_R b i) σ) 0 M

/-- Definitional expansion of `distributedRENPolicy`. -/
theorem distributedRENPolicy_def
    (f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i)))
    (M : InterconnectionMatrices nDim mDim qDim mDim) (γ_R : ℝ) (σ : ℝ → ℝ)
    (θ : ∀ i : Fin N, RENStrictlyCausalParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (mDim i)))
    (b : Fin N → ℝ) :
    distributedRENPolicy f M γ_R σ θ b =
      distributedIMCPolicy (globalPlantOp f)
        (fun i ↦ renFreeSubOp (θ i).toFreeParam (etaGain M γ_R b i) σ) 0 M := rfl

/-- Exact closed-loop state and control map equivalence between the neighbor-to-neighbor policy
`distributedRENPolicy f M γ_R σ θ b` and centralized Neur-SLS feedback driven by
`networkedRENOp M γ_R σ (fun i ↦ (θ i).toFreeParam) b`. -/
theorem closedLoop_distributedRENPolicy_eq_networkedREN
    (f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i)))
    {M : InterconnectionMatrices nDim mDim qDim mDim}
    (h_vw : SatisfiesInputRouting M.mVw) (hUz : M.mUz = 1)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENStrictlyCausalParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (mDim i)))
    (b : Fin N → ℝ) :
    let K := distributedRENPolicy f M γ_R σ θ b
    let R := networkedRENOp M γ_R σ (fun i ↦ (θ i).toFreeParam) b
    closedLoopStateMap (globalPlantOp f) K =
        closedLoopStateMap (globalPlantOp f) (neurSLSPolicy (globalPlantOp f) R) ∧
      closedLoopControlMap (globalPlantOp f) K =
        closedLoopControlMap (globalPlantOp f) (neurSLSPolicy (globalPlantOp f) R) ∧
      closedLoopControlMap (globalPlantOp f) K = R := by
  intro K R
  have hF_sc : IsStrictlyCausalPlant (globalPlantOp f) := isStrictlyCausalPlant_globalPlantOp f
  have hSC : ∀ i : Fin N,
      HasStrictlyCausalReadout (renFreeSubOp (θ i).toFreeParam (etaGain M γ_R b i) σ) :=
    fun i ↦ hasStrictlyCausalReadout_toFreeParam (θ i) (etaGain M γ_R b i) σ
  obtain ⟨hEqX, hEqU⟩ := closedLoop_distributedIMCPolicy_eq_neurSLSPolicy 0 hF_sc hSC hUz
  have h_uz : SatisfiesOutputOrtho M.mUz := hUz ▸ (satisfiesOutputOrtho_one mDim).2
  have hR_eq : R = strictlyCausalInterconnectedOp
      (fun i ↦ renFreeSubOp (θ i).toFreeParam (etaGain M γ_R b i) σ) 0 M :=
    networkedRENOp_eq_strictlyCausalInterconnectedOp M h_vw h_uz hγ_R hσ
      (fun i ↦ (θ i).toFreeParam) b fun _ ↦ ⟨rfl, rfl⟩
  rw [← distributedRENPolicy_def, ← hR_eq] at hEqX hEqU
  have hCtrlR : closedLoopControlMap (globalPlantOp f) K = R :=
    hEqU.trans (closedLoopControlMap_neurSLSPolicy_eq hF_sc
      (isCausalOp_networkedRENOp M γ_R σ (fun i ↦ (θ i).toFreeParam) b))
  exact ⟨hEqX, hEqU, hCtrlR⟩

/-- **Unconstrained Optimal Distributed Control (ODC) synthesis via networked RENs**: for any
open-loop $\mathcal{L}_2$-stable distributed plant `globalPlantOp f`, any graph-sparse
interconnection `M` satisfying `RespectsGraph G M`, `IsBlockDiag M.mVw`,
`SatisfiesInputRouting M.mVw`, and `M.mUz = 1`, any `0 < γ_R`, and any `[0, 1]`-slope-restricted
activation `σ`, the neighbor-to-neighbor policy `distributedRENPolicy f M γ_R σ θ b` is
ODC-feasible (`IsODCFeasible G f`), achieves closed-loop disturbance-to-control $\mathcal{L}_2$-gain
at most `γ_R`, reproduces the closed-loop state and control maps of `networkedRENOp`, and ensures
nonnegative expected finite-horizon cost for **all** unconstrained parameters `θ` and `b`. -/
theorem thm_distributedREN_isODCFeasible
    {f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i))}
    {M : InterconnectionMatrices nDim mDim qDim mDim}
    (hF : IsOpenLoopL2Plant (globalPlantOp f))
    (hGraph : RespectsGraph G M) (hVw : IsBlockDiag M.mVw)
    (h_vw : SatisfiesInputRouting M.mVw) (hUz : M.mUz = 1)
    {γ_R : ℝ} (hγ_R : 0 < γ_R) {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (θ : ∀ i : Fin N, RENStrictlyCausalParam (cDim i) (sDim i) (Fin (qDim i)) (Fin (mDim i)))
    (b : Fin N → ℝ) :
    let K := distributedRENPolicy f M γ_R σ θ b
    let R := networkedRENOp M γ_R σ (fun i ↦ (θ i).toFreeParam) b
    IsODCFeasible G f K ∧
      HasL2GainLE R γ_R ∧
      closedLoopStateMap (globalPlantOp f) K =
        closedLoopStateMap (globalPlantOp f) (neurSLSPolicy (globalPlantOp f) R) ∧
      closedLoopControlMap (globalPlantOp f) K =
        closedLoopControlMap (globalPlantOp f) (neurSLSPolicy (globalPlantOp f) R) ∧
      closedLoopControlMap (globalPlantOp f) K = R ∧
      ∀ (𝒟 : MeasureTheory.Measure (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))))
        (T : ℕ)
        (ℓ : (Fin (T + 1) → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
          (Fin (T + 1) → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) → ℝ),
        (∀ xT uT, 0 ≤ ℓ xT uT) → 0 ≤ expectedFiniteHorizonLoss (globalPlantOp f) K 𝒟 T ℓ := by
  intro K R
  have h_uz : SatisfiesOutputOrtho M.mUz := hUz ▸ (satisfiesOutputOrtho_one mDim).2
  obtain ⟨hFeas, hEqX, hEqU, hCtrlR⟩ :=
    isODCFeasible_distributedIMCPolicy_renFreeSubOp hF hGraph hVw h_vw hUz hγ_R hσ
      (fun i ↦ (θ i).toFreeParam) b fun _ ↦ ⟨rfl, rfl⟩
  have hGain : HasL2GainLE R γ_R :=
    (thm_freeParam_networkedREN M h_vw h_uz hγ_R hσ (fun i ↦ (θ i).toFreeParam) b).2.1
  exact ⟨hFeas, hGain, hEqX, hEqU, hCtrlR,
    fun 𝒟 T ℓ hℓ ↦ expectedFiniteHorizonLoss_nonneg (globalPlantOp f) K 𝒟 T hℓ⟩

end DistributedSynthesis

end StrictlyCausalREN

/-! ### 2. Non-Complete 3-Agent Sparse Path-Graph Nonlinear ReLU-REN Benchmark -/

section SparsePathBenchmark

/-- Undirected 3-agent path communication graph `0 — 1 — 2` on `Fin 3`, where two agents
communicate if and only if their indices differ by `1`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization of `pathGraph3`. -/
theorem pathGraph3_adj_iff (i j : Fin 3) :
    pathGraph3.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

/-- Decidable adjacency relation on `pathGraph3`. -/
instance instDecidableRelPathGraph3Adj : DecidableRel pathGraph3.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

/-- Agents `0` and `1` are adjacent in `pathGraph3`. -/
theorem pathGraph3_adj_01 : pathGraph3.Adj 0 1 := Or.inl rfl

/-- Agents `1` and `2` are adjacent in `pathGraph3`. -/
theorem pathGraph3_adj_12 : pathGraph3.Adj 1 2 := Or.inl rfl

/-- Agents `0` and `2` are **not** adjacent in `pathGraph3`, witnessing that the closed
neighborhood of agent `0` is a strict subset `{0, 1} ⊂ {0, 1, 2}`. -/
theorem not_pathGraph3_adj_02 : ¬ pathGraph3.Adj 0 2 := by
  rw [pathGraph3_adj_iff]; decide

/-- Non-vacuity of `IsDistributedPolicy pathGraph3`: there exists a causal state-feedback policy on
the 3-agent scalar network that violates neighbor-to-neighbor locality on `pathGraph3` because
agent `0` reads the non-neighbor state of agent `2`. -/
theorem exists_causal_not_isDistributedPolicy_pathGraph3 :
    ∃ K : (ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1)) →
        (ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1)) →
        (ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1)),
      IsCausalFeedbackPolicy K ∧ ¬ IsDistributedPolicy pathGraph3 K := by
  let K : (ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1)) →
      (ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1)) →
      (ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1)) :=
    fun x _ t ↦ WithLp.toLp 2 fun p ↦ if p.1 = 0 then (x t).ofLp ⟨2, 0⟩ else 0
  have hCaus : IsCausalFeedbackPolicy K := by
    rw [isCausalFeedbackPolicy_def]
    intro x₁ x₂ _ _ t hx _
    dsimp only [K]
    rw [hx t le_rfl]
  refine ⟨K, hCaus, fun hDist ↦ ?_⟩
  rw [isDistributedPolicy_def] at hDist
  let x₁ : ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1) := 0
  let x₂ : ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1) :=
    fun _ ↦ WithLp.toLp 2 fun p ↦ if p.1 = 2 then 1 else 0
  have hxNbr : ∀ s, sliceNbr pathGraph3 (x₁ s) 0 = sliceNbr pathGraph3 (x₂ s) 0 := fun s ↦ by
    refine (sliceNbr_eq_iff pathGraph3).mpr fun j hj ↦ ?_
    have hj2 : j ≠ 2 := by
      rintro rfl
      rcases hj with h20 | hadj
      · exact absurd h20 (by decide)
      · exact not_pathGraph3_adj_02 hadj
    ext k
    simp [x₁, x₂, hj2]
  have hEq := hDist 0 x₁ x₂ 0 0 0 hxNbr (fun _ ↦ rfl)
  have h01 : (0 : ℝ) = 1 := by
    simpa [K, x₁, x₂] using congr_fun (congr_arg WithLp.ofLp hEq) 0
  norm_num at h01

/-- Coupled nonlinear 3-agent local state-transition map on `pathGraph3` (`nDim = mDim = 1`),
where each agent `i` sums neighboring states across `NbrCoord pathGraph3 (fun _ ↦ 1) i`, applies
the smooth saturation `(1 / 12) * (z / (1 + z ^ 2))`, and adds local control `uLoc`. -/
noncomputable def pathSatLocalMap (i : Fin 3)
    (xNbr : EuclideanSpace ℝ (NbrCoord pathGraph3 (fun _ ↦ 1) i))
    (uLoc : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  let z : ℝ := ∑ q : NbrCoord pathGraph3 (fun _ ↦ 1) i, xNbr q
  WithLp.toLp 2 fun k ↦ (1 / 12 : ℝ) * (z / (1 + z ^ 2)) + uLoc k

/-- Open-loop $\mathcal{L}_2$-stability of the coupled 3-agent nonlinear saturation plant on
`pathGraph3`, proved via `isOpenLoopL2Plant_of_contractive_step` with contraction factor `1 / 4`. -/
theorem isOpenLoopL2Plant_pathSatLocalMap :
    IsOpenLoopL2Plant (globalPlantOp pathSatLocalMap) := by
  refine isOpenLoopL2Plant_of_contractive_step
    (isStrictlyCausalPlant_globalPlantOp pathSatLocalMap)
    (fun x u ↦ globalPlantOp_zero pathSatLocalMap x u)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) (L := 1)
    fun x u t ↦ ?_
  let g : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦
    let z : ℝ := ∑ q : NbrCoord pathGraph3 (fun _ ↦ 1) i, sliceNbr pathGraph3 (x t) i q
    WithLp.toLp 2 fun _ ↦ (1 / 12 : ℝ) * (z / (1 + z ^ 2))
  have hDecomp : globalPlantOp pathSatLocalMap x u (t + 1) = stackVec g + u t := by
    ext ⟨i, k⟩; fin_cases k; simp [globalPlantOp_succ, pathSatLocalMap, g]
  have hgi (i : Fin 3) : ‖g i‖ ^ 2 ≤ (1 / 48 : ℝ) * ‖x t‖ ^ 2 := by
    set xNbr := sliceNbr pathGraph3 (x t) i
    set z : ℝ := ∑ q : NbrCoord pathGraph3 (fun _ ↦ 1) i, xNbr q
    have hcard_nat : Fintype.card (NbrCoord pathGraph3 (fun _ ↦ 1) i) ≤ 3 := by
      calc Fintype.card (NbrCoord pathGraph3 (fun _ ↦ 1) i)
          ≤ Fintype.card (Σ _ : Fin 3, Fin 1) :=
            Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = 3 := by simp
    have hcard : (Fintype.card (NbrCoord pathGraph3 (fun _ ↦ 1) i) : ℝ) ≤ 3 := by
      exact_mod_cast hcard_nat
    have hz_cs : z ^ 2 ≤ 3 * ‖x t‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun _ : NbrCoord pathGraph3 (fun _ ↦ 1) i ↦ (1 : ℝ)) (g := fun q ↦ xNbr q)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        at hcs
      have hxn : (∑ q : NbrCoord pathGraph3 (fun _ ↦ 1) i, (xNbr q) ^ 2) ≤ ‖x t‖ ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq xNbr]
        exact norm_sliceNbr_sq_le pathGraph3 (x t) i
      exact hcs.trans (mul_le_mul hcard hxn
        (Finset.sum_nonneg fun q _ ↦ sq_nonneg (xNbr q)) (by norm_num))
    have hz_sat : (z / (1 + z ^ 2)) ^ 2 ≤ z ^ 2 := by
      rw [div_pow]
      exact div_le_self (sq_nonneg z) (by nlinarith [sq_nonneg z])
    calc ‖g i‖ ^ 2 = (1 / 144 : ℝ) * (z / (1 + z ^ 2)) ^ 2 := by
            simp [g, xNbr, z, EuclideanSpace.real_norm_sq_eq]; ring
      _ ≤ (1 / 144 : ℝ) * (3 * ‖x t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hz_sat.trans hz_cs) (by norm_num)
      _ = (1 / 48 : ℝ) * ‖x t‖ ^ 2 := by ring
  have hg_sq : ‖stackVec g‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖x t‖) ^ 2 := by
    rw [norm_stackVec_sq, Fin.sum_univ_three]
    linarith [hgi 0, hgi 1, hgi 2, sq_nonneg ‖x t‖]
  have hg_le : ‖stackVec g‖ ≤ (1 / 4 : ℝ) * ‖x t‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hg_sq
  rw [hDecomp, one_mul]
  exact (norm_add_le _ _).trans (add_le_add hg_le le_rfl)

/-- Graph-sparse 3-agent interconnection matrices on `pathGraph3` (`nDim = mDim = rDim = 1`,
`qDim = 2`), routing each agent's local reconstructed disturbance into input channel `0` (`mVw`)
and summing adjacent neighbors' outputs along `0 — 1 — 2` into input channel `1` (`mVz`), with
identity control readout `mUz = 1`. -/
def pathBenchmarkInterconnection :
    InterconnectionMatrices (fun _ : Fin 3 ↦ 1) (fun _ : Fin 3 ↦ 1)
      (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 1) where
  mVz := Matrix.of fun p q ↦ if (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2 = 1 then 1 else 0
  mVw := Matrix.of fun p ℓ ↦ if p.1 = ℓ.1 ∧ p.2 = 0 then 1 else 0
  mUz := 1

@[simp, grind =] theorem pathBenchmarkInterconnection_mVz_apply
    (p : Σ _ : Fin 3, Fin 2) (q : Σ _ : Fin 3, Fin 1) :
    pathBenchmarkInterconnection.mVz p q =
      if (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2 = 1 then 1 else 0 := rfl

@[simp, grind =] theorem pathBenchmarkInterconnection_mVw_apply
    (p : Σ _ : Fin 3, Fin 2) (ℓ : Σ _ : Fin 3, Fin 1) :
    pathBenchmarkInterconnection.mVw p ℓ = if p.1 = ℓ.1 ∧ p.2 = 0 then 1 else 0 := rfl

@[simp, grind =] theorem pathBenchmarkInterconnection_mUz :
    pathBenchmarkInterconnection.mUz = 1 := rfl

/-- `pathBenchmarkInterconnection` respects the sparsity of `pathGraph3`, with unit neighbor
couplings along `0 — 1 — 2` and identically zero coupling between non-adjacent agents `0` and `2`.
-/
theorem respectsGraph_pathBenchmark :
    RespectsGraph pathGraph3 pathBenchmarkInterconnection ∧
      pathBenchmarkInterconnection.mVz ⟨0, 1⟩ ⟨1, 0⟩ = 1 ∧
      pathBenchmarkInterconnection.mVz ⟨1, 1⟩ ⟨2, 0⟩ = 1 ∧
      (∀ (a : Fin 2) (b : Fin 1), pathBenchmarkInterconnection.mVz ⟨0, a⟩ ⟨2, b⟩ = 0) ∧
      (∀ (a : Fin 2) (b : Fin 1), pathBenchmarkInterconnection.mVz ⟨2, a⟩ ⟨0, b⟩ = 0) := by
  refine ⟨?_, by simp, by simp, fun a b ↦ by simp, fun a b ↦ by simp⟩
  rw [respectsGraph_def]
  refine ⟨fun i a j b hnot ↦ ?_, fun i a j b hnot ↦ ?_, fun i a j b hnot ↦ ?_⟩
  · rw [pathBenchmarkInterconnection_mVz_apply, ite_eq_right_iff]
    exact fun ⟨hadj, _⟩ ↦ absurd (Or.inr hadj) hnot
  · rw [pathBenchmarkInterconnection_mVw_apply, ite_eq_right_iff]
    exact fun ⟨hij, _⟩ ↦ absurd (Or.inl hij.symm) hnot
  · rw [pathBenchmarkInterconnection_mUz]
    exact Matrix.one_apply_ne fun h ↦ hnot (Or.inl (congr_arg Sigma.fst h).symm)

/-- `pathBenchmarkInterconnection.mVw` is block-diagonal across the 3 subsystems. -/
theorem isBlockDiag_mVw_pathBenchmark : IsBlockDiag pathBenchmarkInterconnection.mVw := by
  rw [isBlockDiag_def]; intro i a j b hji
  rw [pathBenchmarkInterconnection_mVw_apply, ite_eq_right_iff]
  exact fun ⟨hij, _⟩ ↦ absurd hij.symm hji

/-- `pathBenchmarkInterconnection.mVw` satisfies the permutation-embedding input-routing condition.
-/
theorem satisfiesInputRouting_mVw_pathBenchmark :
    SatisfiesInputRouting pathBenchmarkInterconnection.mVw := by
  rw [satisfiesInputRouting_iff_exists_embedding]
  let ι : (Σ _ : Fin 3, Fin 1) ↪ (Σ _ : Fin 3, Fin 2) :=
    ⟨fun ℓ ↦ ⟨ℓ.1, 0⟩, fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h ↦ by
      cases h; congr; exact Subsingleton.elim k₁ k₂⟩
  refine ⟨ι, fun ⟨i, a⟩ ⟨i', k⟩ ↦ ?_⟩
  rw [pathBenchmarkInterconnection_mVw_apply]
  change (if i = i' ∧ a = 0 then (1 : ℝ) else 0) =
    if (⟨i, a⟩ : Σ _ : Fin 3, Fin 2) = ⟨i', 0⟩ then 1 else 0
  by_cases h : i = i' ∧ a = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]
    rw [eq_comm, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd ⟨rfl, rfl⟩ h

/-- `pathBenchmarkInterconnection.mUz` has mutually orthogonal columns. -/
theorem satisfiesOutputOrtho_mUz_pathBenchmark :
    SatisfiesOutputOrtho pathBenchmarkInterconnection.mUz :=
  (satisfiesOutputOrtho_one (fun _ : Fin 3 ↦ 1)).2

private lemma mVw_mulVec_one_pathBenchmark (i : Fin 3) (a : Fin 2) :
    (pathBenchmarkInterconnection.mVw *ᵥ 1) ⟨i, a⟩ = if a = 0 then 1 else 0 := by
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Fintype.sum_sigma,
    Fin.sum_univ_one, pathBenchmarkInterconnection_mVw_apply]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha]

/-- Every agent `i : Fin 3` has a nonempty active input index set
`activeInputIndices pathBenchmarkInterconnection.mVw i` (containing channel `0`). -/
theorem activeInputIndices_nonempty_pathBenchmark (i : Fin 3) :
    (activeInputIndices pathBenchmarkInterconnection.mVw i).Nonempty :=
  ⟨⟨i, 0⟩, mem_activeInputIndices.mpr ⟨rfl, by simp [mVw_mulVec_one_pathBenchmark]⟩⟩

/-- Every agent `i : Fin 3` has a nonempty inactive input index set
`inactiveInputIndices pathBenchmarkInterconnection.mVw i` (containing channel `1`). -/
theorem inactiveInputIndices_nonempty_pathBenchmark (i : Fin 3) :
    (inactiveInputIndices pathBenchmarkInterconnection.mVw i).Nonempty :=
  ⟨⟨i, 1⟩, mem_inactiveInputIndices.mpr ⟨rfl, by simp [mVw_mulVec_one_pathBenchmark]⟩⟩

/-- Every local $\mathcal{L}_2$-gain `etaGain pathBenchmarkInterconnection 1 b i` is strictly
positive across all free gain vectors `b : Fin 3 → ℝ` and agents `i : Fin 3`. -/
theorem etaGain_pos_pathBenchmark (b : Fin 3 → ℝ) (i : Fin 3) :
    0 < etaGain pathBenchmarkInterconnection 1 b i := by
  have hout : i ∈ outConnectedNodes pathBenchmarkInterconnection.mVw :=
    mem_outConnectedNodes.mpr (activeInputIndices_nonempty_pathBenchmark i)
  have hmaxOut : 1 ≤ maxOutputDiag pathBenchmarkInterconnection.mUz i := by
    rw [maxOutputDiag_def, pathBenchmarkInterconnection_mUz]
    exact (Finset.le_fold_max 1).2
      (Or.inr ⟨⟨i, 0⟩, mem_subOpOutputIndices.mpr rfl, by simp⟩)
  have hmaxCol : 0 ≤ maxColSumZ pathBenchmarkInterconnection.mVz i := by
    rw [maxColSumZ_def]
    exact (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hα : 0 < alphaWeight pathBenchmarkInterconnection b i := by
    rw [alphaWeight_def]
    linarith [sq_nonneg (b i)]
  exact etaGain_pos pathBenchmarkInterconnection zero_lt_one hα (Or.inl hout)

/-- Concrete strictly-causal-readout ReLU-REN parameter tuple on `pathGraph3` (`c = s = 2`,
`q = 2`, `m = 1`), routing local input channel `0` to `![1, 0]` via `B₂E` and reading out hidden
state coordinate `0` via `C₂` with `D₂₁ = 0`. -/
def pathBenchmarkParam : ∀ _ : Fin 3, RENStrictlyCausalParam 2 2 (Fin 2) (Fin 1) := fun _ ↦
  { X := 0
    Y₁ := 0
    Y₁₁ := 0
    dLambda := 0
    B₂E := Matrix.of fun k a ↦ if k = 0 ∧ a = 0 then 1 else 0
    C₂ := Matrix.of fun _ k ↦ if k = 0 then 1 else 0
    D₂₁ := 0 }

private lemma networkedRENOp_pathBenchmarkParam_ne_zero :
    networkedRENOp pathBenchmarkInterconnection 1 reluAct
      (fun i ↦ (pathBenchmarkParam i).toFreeParam) 0 ≠ 0 := by
  let M := pathBenchmarkInterconnection
  let θ : ∀ _ : Fin 3, RENFreeParam 2 2 (Fin 2) (Fin 1) :=
    fun i ↦ (pathBenchmarkParam i).toFreeParam
  let subOps := fun i : Fin 3 ↦ renFreeSubOp (θ i) (etaGain M 1 0 i) reluAct
  have hR_eq : networkedRENOp M 1 reluAct θ 0 = strictlyCausalInterconnectedOp subOps 0 M :=
    networkedRENOp_eq_strictlyCausalInterconnectedOp M satisfiesInputRouting_mVw_pathBenchmark
      satisfiesOutputOrtho_mUz_pathBenchmark zero_lt_one isSlopeRestricted01_reluAct θ 0
      fun _ ↦ ⟨rfl, rfl⟩
  let wImp : ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1) := fun t ↦
    match t with
    | 0 => WithLp.toLp 2 fun ℓ ↦ if ℓ.1 = 0 then 1 else 0
    | _ + 1 => 0
  have hread (i : Fin 3) (ξ : Fin 2 → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
      ((subOps i).readout ξ v).ofLp = fun _ ↦ ξ 0 := by
    have hγi : 0 < etaGain M 1 0 i := etaGain_pos_pathBenchmark 0 i
    dsimp only [subOps]
    rw [renFreeSubOp_def, RENWeights.toSubOp_readout, renFreeWeights_C₂ (θ i) hγi,
      renFreeWeights_D₂₁ (θ i) hγi, renFreeWeights_D₂₂ (θ i) hγi]
    have hD21 : (θ i).D₂₁ = 0 := rfl
    have hN22 : (θ i).N₂₂ = 0 := rfl
    rw [hD21, hN22, smul_zero, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, add_zero]
    ext l; fin_cases l
    simp [θ, pathBenchmarkParam, Matrix.mulVec, dotProduct]
  have hz0 : (strictlyCausalLocalOut subOps 0 M wImp 0).ofLp = 0 := by
    ext ⟨i, l⟩; fin_cases l
    rw [strictlyCausalLocalOut_def, stackVec_def, strictlyCausalStateTraj_zero]
    exact congr_fun (hread i 0 0) 0
  let v₀ := sliceVec (strictlyCausalLocalIn subOps 0 M wImp 0) 0
  have hv₀ : v₀.ofLp = fun a : Fin 2 ↦ if a = 0 then 1 else 0 := by
    ext a
    dsimp only [v₀]
    rw [sliceVec_def, strictlyCausalLocalIn_def, hz0, Matrix.mulVec_zero, zero_add]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_one, M,
      pathBenchmarkInterconnection_mVw_apply, wImp]
    fin_cases a <;> simp
  have hγ0 : 0 < etaGain M 1 0 0 := etaGain_pos_pathBenchmark 0 0
  let ξ₁ : Fin 2 → ℝ := strictlyCausalStateTraj subOps 0 M wImp 1 0
  have hξ₁_eq : ξ₁ = (renFreeWeights (θ 0) (etaGain M 1 0 0)).B₂ *ᵥ v₀.ofLp := by
    dsimp only [ξ₁]
    rw [strictlyCausalStateTraj_succ, strictlyCausalStateTraj_zero]
    dsimp only [subOps]
    rw [renFreeSubOp_def, RENWeights.toSubOp_step, RENWeights.neuronEq_def,
      renFreeWeights_D₁₂ (θ 0) hγ0]
    have hD12 : (θ 0).D₁₂ = 0 := rfl
    have hrelu0 : reluAct ∘ (0 : Fin 2 → ℝ) = 0 := funext fun _ ↦ reluAct_zero
    simp only [hD12, Pi.zero_apply, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero, zero_add,
      renEquilibrium_zero, hrelu0]
    rfl
  have hB2E_v₀ : (θ 0).B₂E *ᵥ v₀.ofLp = fun k : Fin 2 ↦ if k = 0 then 1 else 0 := by
    ext k; rw [hv₀]
    fin_cases k <;> simp [θ, pathBenchmarkParam, Matrix.mulVec, dotProduct]
  have hB2E_ne : (θ 0).B₂E *ᵥ v₀.ofLp ≠ 0 := fun h0 ↦ by
    have h10 := congr_fun h0 0
    rw [hB2E_v₀] at h10
    norm_num at h10
  have hdot_pos := dotProduct_renFreeWeights_B₂_pos (θ 0) hγ0 hB2E_ne
  rw [← hξ₁_eq, hB2E_v₀] at hdot_pos
  have hξ₁0_pos : 0 < ξ₁ 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hdot_pos
  have hu1_pos : 0 < (strictlyCausalInterconnectedOp subOps 0 M wImp 1).ofLp ⟨0, 0⟩ := by
    rw [strictlyCausalInterconnectedOp_def]
    have hmUz : M.mUz = 1 := rfl
    rw [hmUz]
    simp only [WithLp.ofLp_toLp, Matrix.one_mulVec, strictlyCausalLocalOut_def, stackVec_def]
    have hr := congr_fun (hread 0 ξ₁ 0) 0
    dsimp only at hr
    rwa [hr]
  intro hZero
  rw [hR_eq] at hZero
  have h0 : (strictlyCausalInterconnectedOp subOps 0 M wImp 1).ofLp ⟨0, 0⟩ = 0 := by
    simp [hZero]
  linarith

/-- Concrete non-trivial witness on the 3-agent sparse path benchmark: the ReLU-REN policy
`distributedRENPolicy pathSatLocalMap pathBenchmarkInterconnection 1 reluAct pathBenchmarkParam 0`
is ODC-feasible on `pathGraph3` and generates a strictly nonzero closed-loop disturbance-to-control
operator (`closedLoopControlMap ≠ 0`), hence is itself a nonzero policy (`K₀ ≠ 0`). -/
theorem isODCFeasible_pathBenchmark_witness :
    let K₀ := distributedRENPolicy pathSatLocalMap pathBenchmarkInterconnection 1 reluAct
      pathBenchmarkParam 0
    IsODCFeasible pathGraph3 pathSatLocalMap K₀ ∧
      closedLoopControlMap (globalPlantOp pathSatLocalMap) K₀ ≠ 0 ∧
      K₀ ≠ 0 := by
  intro K₀
  obtain ⟨hFeas, _, _, _, hCtrlR, _⟩ :=
    thm_distributedREN_isODCFeasible isOpenLoopL2Plant_pathSatLocalMap
      respectsGraph_pathBenchmark.1 isBlockDiag_mVw_pathBenchmark
      satisfiesInputRouting_mVw_pathBenchmark pathBenchmarkInterconnection_mUz
      zero_lt_one isSlopeRestricted01_reluAct pathBenchmarkParam 0
  have hCtrlNe : closedLoopControlMap (globalPlantOp pathSatLocalMap) K₀ ≠ 0 := by
    rw [hCtrlR]
    exact networkedRENOp_pathBenchmarkParam_ne_zero
  have hK₀Ne : K₀ ≠ 0 := fun hZero ↦
    hCtrlNe (by rw [hZero]; exact funext (closedLoopControlMap_zero _))
  exact ⟨hFeas, hCtrlNe, hK₀Ne⟩

/-- **Comprehensive non-vacuity theorem for the 3-agent sparse path-graph nonlinear ReLU-REN
benchmark**: simultaneously certifies
1. non-completeness of `pathGraph3` (`0 — 1 — 2`, `¬ pathGraph3.Adj 0 2`) and existence of a causal
   policy failing `IsDistributedPolicy pathGraph3`;
2. open-loop $\mathcal{L}_2$-stability of the coupled nonlinear plant `pathSatLocalMap`, graph
   sparsity and routing/orthogonality of `pathBenchmarkInterconnection`, nonemptiness of both
   `activeInputIndices` and `inactiveInputIndices`, and strict positivity of `etaGain` at all nodes;
3. universal unconstrained LMI satisfaction, $\mathcal{L}_2$-gain `≤ 1`, and closed-loop Neur-SLS
   $\mathcal{L}_2$-stability across **all** `θ : ∀ _ : Fin 3, RENFreeParam 2 2 (Fin 2) (Fin 1)` and
   `b : Fin 3 → ℝ`;
4. universal unconstrained ODC feasibility and closed-loop equivalence across **all**
   `θ_sc : ∀ _ : Fin 3, RENStrictlyCausalParam 2 2 (Fin 2) (Fin 1)` and `b : Fin 3 → ℝ`; and
5. existence of the explicit ODC-feasible ReLU-REN policy `K₀ ≠ 0` with nonzero closed-loop control
   map. -/
theorem sparsePathBenchmark_nonvacuity :
    (pathGraph3.Adj 0 1 ∧ pathGraph3.Adj 1 2 ∧ ¬ pathGraph3.Adj 0 2) ∧
    (∃ K : (ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1)) →
        (ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1)) →
        (ℕ → EuclideanSpace ℝ (Σ _ : Fin 3, Fin 1)),
      IsCausalFeedbackPolicy K ∧ ¬ IsDistributedPolicy pathGraph3 K) ∧
    IsOpenLoopL2Plant (globalPlantOp pathSatLocalMap) ∧
    RespectsGraph pathGraph3 pathBenchmarkInterconnection ∧
    IsBlockDiag pathBenchmarkInterconnection.mVw ∧
    SatisfiesInputRouting pathBenchmarkInterconnection.mVw ∧
    SatisfiesOutputOrtho pathBenchmarkInterconnection.mUz ∧
    (∀ i : Fin 3, (activeInputIndices pathBenchmarkInterconnection.mVw i).Nonempty ∧
      (inactiveInputIndices pathBenchmarkInterconnection.mVw i).Nonempty) ∧
    (∀ (b : Fin 3 → ℝ) (i : Fin 3), 0 < etaGain pathBenchmarkInterconnection 1 b i) ∧
    (∀ (θ : ∀ _ : Fin 3, RENFreeParam 2 2 (Fin 2) (Fin 1)) (b : Fin 3 → ℝ),
      let R := networkedRENOp pathBenchmarkInterconnection 1 reluAct θ b
      let K_sls := neurSLSPolicy (globalPlantOp pathSatLocalMap) R
      SatisfiesInterconnectionLMI pathBenchmarkInterconnection
          (alphaWeight pathBenchmarkInterconnection b)
          (etaGain pathBenchmarkInterconnection 1 b) 1 ∧
        HasL2GainLE R 1 ∧
        IsL2StableOp R ∧
        IsCausalFeedbackPolicy K_sls ∧
        IsL2StableOp (closedLoopStateMap (globalPlantOp pathSatLocalMap) K_sls) ∧
        IsL2StableOp (closedLoopControlMap (globalPlantOp pathSatLocalMap) K_sls)) ∧
    (∀ (θ_sc : ∀ _ : Fin 3, RENStrictlyCausalParam 2 2 (Fin 2) (Fin 1)) (b : Fin 3 → ℝ),
      let K := distributedRENPolicy pathSatLocalMap pathBenchmarkInterconnection 1 reluAct θ_sc b
      let R :=
        networkedRENOp pathBenchmarkInterconnection 1 reluAct (fun i ↦ (θ_sc i).toFreeParam) b
      IsODCFeasible pathGraph3 pathSatLocalMap K ∧
        HasL2GainLE R 1 ∧
        closedLoopStateMap (globalPlantOp pathSatLocalMap) K =
          closedLoopStateMap (globalPlantOp pathSatLocalMap)
            (neurSLSPolicy (globalPlantOp pathSatLocalMap) R) ∧
        closedLoopControlMap (globalPlantOp pathSatLocalMap) K = R) ∧
    (let K₀ := distributedRENPolicy pathSatLocalMap pathBenchmarkInterconnection 1 reluAct
        pathBenchmarkParam 0;
      IsODCFeasible pathGraph3 pathSatLocalMap K₀ ∧
        closedLoopControlMap (globalPlantOp pathSatLocalMap) K₀ ≠ 0 ∧
        K₀ ≠ 0) := by
  refine ⟨⟨pathGraph3_adj_01, pathGraph3_adj_12, not_pathGraph3_adj_02⟩,
    exists_causal_not_isDistributedPolicy_pathGraph3,
    isOpenLoopL2Plant_pathSatLocalMap,
    respectsGraph_pathBenchmark.1,
    isBlockDiag_mVw_pathBenchmark,
    satisfiesInputRouting_mVw_pathBenchmark,
    satisfiesOutputOrtho_mUz_pathBenchmark,
    fun i ↦ ⟨activeInputIndices_nonempty_pathBenchmark i,
      inactiveInputIndices_nonempty_pathBenchmark i⟩,
    etaGain_pos_pathBenchmark,
    fun θ b ↦ ?_,
    fun θ_sc b ↦ ?_,
    isODCFeasible_pathBenchmark_witness⟩
  · obtain ⟨hLMI, hGain, hStab⟩ :=
      thm_freeParam_networkedREN pathBenchmarkInterconnection
        satisfiesInputRouting_mVw_pathBenchmark satisfiesOutputOrtho_mUz_pathBenchmark
        zero_lt_one isSlopeRestricted01_reluAct θ b
    obtain ⟨hCaus, hStabX, hStabU, _⟩ :=
      thm_closedLoop_l2Stable_networkedREN isOpenLoopL2Plant_pathSatLocalMap
        pathBenchmarkInterconnection satisfiesInputRouting_mVw_pathBenchmark
        satisfiesOutputOrtho_mUz_pathBenchmark zero_lt_one isSlopeRestricted01_reluAct θ b
    exact ⟨hLMI, hGain, hStab, hCaus, hStabX, hStabU⟩
  · obtain ⟨hFeas, hGain, hEqX, _, hCtrlR, _⟩ :=
      thm_distributedREN_isODCFeasible isOpenLoopL2Plant_pathSatLocalMap
        respectsGraph_pathBenchmark.1 isBlockDiag_mVw_pathBenchmark
        satisfiesInputRouting_mVw_pathBenchmark pathBenchmarkInterconnection_mUz
        zero_lt_one isSlopeRestricted01_reluAct θ_sc b
    exact ⟨hFeas, hGain, hEqX, hCtrlR⟩

end SparsePathBenchmark

end Papers.arxiv_2404_02820
