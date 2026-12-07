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

public import Papers.arxiv_2404_02820.DistributedSystem
public import Papers.arxiv_2404_02820.EquilibriumNetwork
public import Papers.arxiv_2404_02820.InterconnectionLMI

/-!
# Networked Sub-Operator Controllers, Dissipative Stability, and Distributed Implementation

This module formalizes the networked controller synthesis, dissipative $\mathcal{L}_2$-stability
analysis, neighbor-to-neighbor distributed implementation, unconstrained dissipative family theorem,
and operator-level counterexamples of Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo
Ferrari-Trecate, *Optimal distributed control with stability guarantees by training a network of
neural closed-loop maps* (`arXiv:2404.02820v2`), under standard Lean axioms.

## Main declarations

- **Sub-operator bridges**: `Papers.arxiv_2404_02820.SubOperator.isCausalOp_eval`,
  `Papers.arxiv_2404_02820.SubOperator.isStrictlyCausalOp_stateTraj`,
  `Papers.arxiv_2404_02820.IsDissipativeSubOp.isL2StableOp`,
  `Papers.arxiv_2404_02820.IsDissipativeSubOp.hasL2GainLE_of_storage_eq_zero`,
  `Papers.arxiv_2404_02820.isCausalOp_renFreeSubOp_eval`,
  `Papers.arxiv_2404_02820.hasL2GainLE_renFreeSubOp`,
  `Papers.arxiv_2404_02820.isL2StableOp_renFreeSubOp`.
- **Interconnected realizations**: `Papers.arxiv_2404_02820.IsInterconnectionRealization`,
  `Papers.arxiv_2404_02820.HasStrictlyCausalReadout`,
  `Papers.arxiv_2404_02820.strictlyCausalStateTraj`,
  `Papers.arxiv_2404_02820.strictlyCausalLocalOut`,
  `Papers.arxiv_2404_02820.strictlyCausalLocalIn`,
  `Papers.arxiv_2404_02820.strictlyCausalInterconnectedOp`,
  `Papers.arxiv_2404_02820.isInterconnectionRealization_strictlyCausalInterconnectedOp`,
  `Papers.arxiv_2404_02820.eq_strictlyCausalInterconnectedOp_of_isInterconnectionRealization`.
- **Composite dissipativity & closed-loop stability**: `Papers.arxiv_2404_02820.compositeStorage`,
  `Papers.arxiv_2404_02820.interconnection_sum_norm_sq_le`,
  `Papers.arxiv_2404_02820.interconnection_hasL2GainLE`,
  `Papers.arxiv_2404_02820.interconnection_isL2StableOp`,
  `Papers.arxiv_2404_02820.prop_closedLoop_l2Stable_of_lmi`.
- **Distributed topology & IMC implementation**: `Papers.arxiv_2404_02820.RespectsGraph`,
  `Papers.arxiv_2404_02820.IsBlockDiag`, `Papers.arxiv_2404_02820.RespectsGraph.sliceVec_mVz_congr`,
  `Papers.arxiv_2404_02820.RespectsGraph.sliceVec_mVw_congr`,
  `Papers.arxiv_2404_02820.RespectsGraph.sliceVec_mUz_congr`,
  `Papers.arxiv_2404_02820.distributedIMCPolicy`,
  `Papers.arxiv_2404_02820.isCausalFeedbackPolicy_distributedIMCPolicy`,
  `Papers.arxiv_2404_02820.isDistributedPolicy_distributedIMCPolicy`,
  `Papers.arxiv_2404_02820.closedLoop_distributedIMCPolicy_eq_neurSLSPolicy`,
  `Papers.arxiv_2404_02820.isODCFeasible_distributedIMCPolicy`.
- **Parametrized dissipative families**: `Papers.arxiv_2404_02820.thm_param_dissipative_family`,
  `Papers.arxiv_2404_02820.thm_param_dissipative_family_hasL2GainLE`,
  `Papers.arxiv_2404_02820.thm_param_dissipative_family_closedLoop`,
  `Papers.arxiv_2404_02820.thm_param_dissipative_family_isODCFeasible`.
- **Operator-level counterexamples**:
  `Papers.arxiv_2404_02820.errata_operator_not_l2Stable_u_partition`,
  `Papers.arxiv_2404_02820.errata_operator_exceeds_gain_unmaximized_h`.

## Source correspondence

From `Main_v1.tex` (`arXiv:2404.02820v2`):
- **Section III.A** (`\label{sec:InterconOper}`, `\eqref{eq:nonlinsuboperlocal}`,
  `\eqref{eq:diss}`, `\eqref{eq:supplyREN}`, `\eqref{eq:interconnUE}`,
  `\eqref{eq:performanceSupply}`, Fig. 1 `\label{fig:interconnectionREN}`,
  Fig. 2 `\label{fig:localContr}`, Proposition 1 `\label{propstab}`,
  `\eqref{eq:conditionL22}`, `\eqref{eq:dissipativityInterconnection}`, lines 310–469):
  `Papers.arxiv_2404_02820.SubOperator.isCausalOp_eval`,
  `Papers.arxiv_2404_02820.IsDissipativeSubOp.isL2StableOp`,
  `Papers.arxiv_2404_02820.IsInterconnectionRealization`,
  `Papers.arxiv_2404_02820.strictlyCausalInterconnectedOp`,
  `Papers.arxiv_2404_02820.compositeStorage`,
  `Papers.arxiv_2404_02820.interconnection_sum_norm_sq_le`,
  `Papers.arxiv_2404_02820.interconnection_hasL2GainLE`,
  `Papers.arxiv_2404_02820.interconnection_isL2StableOp`,
  `Papers.arxiv_2404_02820.prop_closedLoop_l2Stable_of_lmi`,
  `Papers.arxiv_2404_02820.RespectsGraph`, `Papers.arxiv_2404_02820.distributedIMCPolicy`,
  `Papers.arxiv_2404_02820.isDistributedPolicy_distributedIMCPolicy`,
  `Papers.arxiv_2404_02820.isODCFeasible_distributedIMCPolicy`.
- **Section III.B** (Remark 4 line 676, Theorem 1 `\label{thm:param}`, `\eqref{eq:paramthm}`,
  `\eqref{eq:pesithm}`, lines 697–718):
  `Papers.arxiv_2404_02820.hasL2GainLE_renFreeSubOp`,
  `Papers.arxiv_2404_02820.isL2StableOp_renFreeSubOp`,
  `Papers.arxiv_2404_02820.thm_param_dissipative_family`,
  `Papers.arxiv_2404_02820.thm_param_dissipative_family_closedLoop`,
  `Papers.arxiv_2404_02820.thm_param_dissipative_family_isODCFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02820

open scoped BigOperators Matrix

/-! ### 1. Bridges from State-Space Sub-Operators to Causal and $\mathcal{L}_2$-Stable Operators -/

section SubOperatorBridges

/-- Every state-space sub-operator defines a causal input-output sequence operator from any initial
state `ξ₀`. -/
theorem SubOperator.isCausalOp_eval {Ξ V Z : Type*} (S : SubOperator Ξ V Z) (ξ₀ : Ξ) :
    IsCausalOp (S.eval ξ₀) := by
  rw [isCausalOp_def]; exact fun _ _ _ h ↦ S.eval_congr ξ₀ h

/-- The internal state trajectory map `S.stateTraj ξ₀` of any state-space sub-operator is strictly
causal in the input sequence. -/
theorem SubOperator.isStrictlyCausalOp_stateTraj {Ξ V Z : Type*} (S : SubOperator Ξ V Z)
    (ξ₀ : Ξ) : IsStrictlyCausalOp (S.stateTraj ξ₀) := by
  rw [isStrictlyCausalOp_def]; exact fun _ _ _ h ↦ S.stateTraj_congr ξ₀ h

section EuclideanSubOperator

variable {Ξ ι_v ι_z : Type*} [Fintype ι_v] [Fintype ι_z]

/-- Every dissipative state-space sub-operator induces an $\mathcal{L}_2$-stable sequence operator
`S.eval ξ₀` from any initial state `ξ₀`. -/
theorem IsDissipativeSubOp.isL2StableOp
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) (ξ₀ : Ξ) : IsL2StableOp (S.eval ξ₀) := by
  rw [isL2StableOp_def]
  exact ⟨S.isCausalOp_eval ξ₀, fun _ hv ↦ hS.memℓp_eval ξ₀ hv⟩

/-- A dissipative state-space sub-operator initialized at `ξ₀` with `storage ξ₀ = 0` has finite
$\mathcal{L}_2$-gain at most `γ`. -/
theorem IsDissipativeSubOp.hasL2GainLE_of_storage_eq_zero
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) {ξ₀ : Ξ} (hξ₀ : storage ξ₀ = 0) :
    HasL2GainLE (S.eval ξ₀) γ := by
  rw [hasL2GainLE_def]
  exact ⟨S.isCausalOp_eval ξ₀, hS.sum_norm_eval_sq_le_of_storage_eq_zero hξ₀⟩

end EuclideanSubOperator

section FreeRENBridges

variable {c s : ℕ} {ι_v ι_z : Type*} [Fintype ι_v] [Fintype ι_z]

/-- Causality of the sequence operator induced by the unconstrained free REN sub-operator
`renFreeSubOp θ γ σ` from any initial hidden state `ξ₀`. -/
theorem isCausalOp_renFreeSubOp_eval (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) (σ : ℝ → ℝ)
    (ξ₀ : Fin c → ℝ) : IsCausalOp ((renFreeSubOp θ γ σ).eval ξ₀) :=
  (renFreeSubOp θ γ σ).isCausalOp_eval ξ₀

/-- Starting from zero hidden state `0`, the unconstrained free REN sub-operator
`renFreeSubOp θ γ σ` has finite $\mathcal{L}_2$-gain at most `γ` for every `[0, 1]`-slope-restricted
activation `σ`. -/
theorem hasL2GainLE_renFreeSubOp (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ)
    {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) :
    HasL2GainLE ((renFreeSubOp θ γ σ).eval 0) γ :=
  (isDissipativeSubOp_renFreeSubOp θ γ hσ).hasL2GainLE_of_storage_eq_zero
    (by simp only [Matrix.mulVec_zero, dotProduct_zero])

/-- From any initial hidden state `ξ₀`, `renFreeSubOp θ γ σ` induces an $\mathcal{L}_2$-stable
sequence operator for every `[0, 1]`-slope-restricted activation `σ`. -/
theorem isL2StableOp_renFreeSubOp (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ)
    {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) (ξ₀ : Fin c → ℝ) :
    IsL2StableOp ((renFreeSubOp θ γ σ).eval ξ₀) :=
  (isDissipativeSubOp_renFreeSubOp θ γ hσ).isL2StableOp ξ₀

end FreeRENBridges

end SubOperatorBridges

/-! ### 2. Interconnected Sub-Operator Realizations and Strictly Causal Interconnections -/

section InterconnectionRealization

/-- A state-space sub-operator `S` has *strictly causal readout* (absence of direct feedthrough) if
its output `S.readout ξ v` depends only on the internal state `ξ` and is independent of `v`. -/
def HasStrictlyCausalReadout {Ξ V Z : Type*} (S : SubOperator Ξ V Z) : Prop :=
  ∀ ξ v₁ v₂, S.readout ξ v₁ = S.readout ξ v₂

theorem hasStrictlyCausalReadout_def {Ξ V Z : Type*} (S : SubOperator Ξ V Z) :
    HasStrictlyCausalReadout S ↔ ∀ ξ v₁ v₂, S.readout ξ v₁ = S.readout ξ v₂ := Iff.rfl

/-- Under `HasStrictlyCausalReadout S`, `S.eval ξ₀` is a strictly causal sequence operator. -/
theorem HasStrictlyCausalReadout.isStrictlyCausalOp_eval {Ξ V Z : Type*} {S : SubOperator Ξ V Z}
    (hS : HasStrictlyCausalReadout S) (ξ₀ : Ξ) : IsStrictlyCausalOp (S.eval ξ₀) := by
  rw [isStrictlyCausalOp_def]
  intro v₁ v₂ t h
  rw [SubOperator.eval_def, SubOperator.eval_def, S.stateTraj_congr ξ₀ h]
  exact hS _ _ _

section NetworkRealization

variable {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ} {Ξ : Fin N → Type*}

/-- Predicate asserting that a causal operator `R` from stacked exogenous disturbances $\widehat{w}$
to stacked controls $u$ is realized by interconnecting `N` local state-space sub-operators `subOps`
from initial states `ξ₀` via the coupling matrices `M = (mVz, mVw, mUz)`. -/
def IsInterconnectionRealization
    (subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (rDim i))))
    (ξ₀ : ∀ i : Fin N, Ξ i) (M : InterconnectionMatrices nDim mDim qDim rDim)
    (R : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))) : Prop :=
  IsCausalOp R ∧
    ∀ wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)),
      ∃ (v : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i)))
        (z : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i))),
        ∀ t : ℕ,
          (v t).ofLp = M.mVz *ᵥ (z t).ofLp + M.mVw *ᵥ (wHat t).ofLp ∧
          (R wHat t).ofLp = M.mUz *ᵥ (z t).ofLp ∧
          ∀ i : Fin N, sliceVec (z t) i = (subOps i).eval (ξ₀ i) (fun s ↦ sliceVec (v s) i) t

theorem isInterconnectionRealization_def
    (subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (rDim i))))
    (ξ₀ : ∀ i : Fin N, Ξ i) (M : InterconnectionMatrices nDim mDim qDim rDim)
    (R : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))) :
    IsInterconnectionRealization subOps ξ₀ M R ↔
      IsCausalOp R ∧
        ∀ wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)),
          ∃ (v : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i)))
            (z : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i))),
            ∀ t : ℕ,
              (v t).ofLp = M.mVz *ᵥ (z t).ofLp + M.mVw *ᵥ (wHat t).ofLp ∧
              (R wHat t).ofLp = M.mUz *ᵥ (z t).ofLp ∧
              ∀ i : Fin N,
                sliceVec (z t) i = (subOps i).eval (ξ₀ i) (fun s ↦ sliceVec (v s) i) t :=
  Iff.rfl

/-- Causality projection of `IsInterconnectionRealization`. -/
theorem IsInterconnectionRealization.isCausalOp
    {subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (rDim i)))}
    {ξ₀ : ∀ i : Fin N, Ξ i} {M : InterconnectionMatrices nDim mDim qDim rDim}
    {R : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))}
    (hR : IsInterconnectionRealization subOps ξ₀ M R) : IsCausalOp R :=
  hR.1

/-- Equivalence between the componentwise coupling equations of `IsInterconnectionRealization` and
the stacked block-matrix equation `[v; u] = M.barM *ᵥ [z; wHat]`. -/
theorem isInterconnectionRealization_iff_barM
    (subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (rDim i))))
    (ξ₀ : ∀ i : Fin N, Ξ i) (M : InterconnectionMatrices nDim mDim qDim rDim)
    (R : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))) :
    IsInterconnectionRealization subOps ξ₀ M R ↔
      IsCausalOp R ∧
        ∀ wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)),
          ∃ (v : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i)))
            (z : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i))),
            ∀ t : ℕ,
              Sum.elim (v t).ofLp (R wHat t).ofLp =
                M.barM *ᵥ Sum.elim (z t).ofLp (wHat t).ofLp ∧
              ∀ i : Fin N,
                sliceVec (z t) i = (subOps i).eval (ξ₀ i) (fun s ↦ sliceVec (v s) i) t := by
  rw [isInterconnectionRealization_def]
  refine and_congr_right' (forall_congr' fun wHat ↦ exists_congr fun v ↦ exists_congr fun z ↦
    forall_congr' fun t ↦ ?_)
  rw [InterconnectionMatrices.barM_mulVec_elim]
  refine ⟨fun ⟨hv, hu, hz⟩ ↦ ⟨by rw [hv, hu], hz⟩, fun ⟨hsum, hz⟩ ↦
    ⟨funext fun p ↦ by simpa using congr_fun hsum (Sum.inl p),
     funext fun q ↦ by simpa using congr_fun hsum (Sum.inr q), hz⟩⟩

section StrictlyCausalDefs

variable
  (subOps : ∀ i : Fin N,
    SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (rDim i))))
  (ξ₀ : ∀ i : Fin N, Ξ i) (M : InterconnectionMatrices nDim mDim qDim rDim)

/-- Coupled internal state trajectory `ξ_t` of `N` interconnected sub-operators evaluated at `0` in
their readout maps, starting from `ξ₀` under exogenous sequence `wHat`. -/
def strictlyCausalStateTraj
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) : ℕ → ∀ i : Fin N, Ξ i
  | 0 => ξ₀
  | t + 1 =>
    let ξt := strictlyCausalStateTraj wHat t
    let zt := stackVec fun j ↦ (subOps j).readout (ξt j) 0
    let vt : EuclideanSpace ℝ (Σ j : Fin N, Fin (qDim j)) :=
      WithLp.toLp 2 (M.mVz *ᵥ zt.ofLp + M.mVw *ᵥ (wHat t).ofLp)
    fun i ↦ (subOps i).step (ξt i) (sliceVec vt i)

/-- Stacked local output sequence $z_t = \mathrm{col}_i(\chi^{[i]}(\xi_t^{[i]}, 0))$ along
`strictlyCausalStateTraj`. -/
def strictlyCausalLocalOut
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i)) :=
  stackVec fun i ↦ (subOps i).readout (strictlyCausalStateTraj subOps ξ₀ M wHat t i) 0

/-- Stacked local input sequence $v_t = M_{vz} z_t + M_{vw} \widehat{w}_t$ along
`strictlyCausalStateTraj`. -/
def strictlyCausalLocalIn
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i)) :=
  WithLp.toLp 2
    (M.mVz *ᵥ (strictlyCausalLocalOut subOps ξ₀ M wHat t).ofLp + M.mVw *ᵥ (wHat t).ofLp)

/-- Interconnected sequence operator $\mathcal{R}(\widehat{\mathbf{w}})_t = M_{uz} z_t$ generated
recursively on `t : ℕ` from `subOps`, initial states `ξ₀`, and coupling matrices `M`. -/
def strictlyCausalInterconnectedOp
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)) :=
  WithLp.toLp 2 (M.mUz *ᵥ (strictlyCausalLocalOut subOps ξ₀ M wHat t).ofLp)

@[simp, grind =]
theorem strictlyCausalStateTraj_zero
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) :
    strictlyCausalStateTraj subOps ξ₀ M wHat 0 = ξ₀ := rfl

@[simp, grind =]
theorem strictlyCausalStateTraj_succ
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) (i : Fin N) :
    strictlyCausalStateTraj subOps ξ₀ M wHat (t + 1) i =
      (subOps i).step (strictlyCausalStateTraj subOps ξ₀ M wHat t i)
        (sliceVec (strictlyCausalLocalIn subOps ξ₀ M wHat t) i) := rfl

theorem strictlyCausalLocalOut_def
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    strictlyCausalLocalOut subOps ξ₀ M wHat t =
      stackVec fun i ↦ (subOps i).readout (strictlyCausalStateTraj subOps ξ₀ M wHat t i) 0 := rfl

theorem strictlyCausalLocalIn_def
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    strictlyCausalLocalIn subOps ξ₀ M wHat t =
      WithLp.toLp 2
        (M.mVz *ᵥ (strictlyCausalLocalOut subOps ξ₀ M wHat t).ofLp + M.mVw *ᵥ (wHat t).ofLp) := rfl

theorem strictlyCausalInterconnectedOp_def
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) :
    strictlyCausalInterconnectedOp subOps ξ₀ M wHat t =
      WithLp.toLp 2 (M.mUz *ᵥ (strictlyCausalLocalOut subOps ξ₀ M wHat t).ofLp) := rfl

/-- Each component of `strictlyCausalStateTraj` coincides with the local sub-operator state
trajectory driven by `sliceVec (strictlyCausalLocalIn ...) i`. -/
theorem strictlyCausalStateTraj_eq_subOp_stateTraj
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (t : ℕ) (i : Fin N) :
    strictlyCausalStateTraj subOps ξ₀ M wHat t i =
      (subOps i).stateTraj (ξ₀ i)
        (fun s ↦ sliceVec (strictlyCausalLocalIn subOps ξ₀ M wHat s) i) t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

/-- Strict causality of `strictlyCausalStateTraj` with respect to the exogenous sequence `wHat`. -/
theorem strictlyCausalStateTraj_congr
    {w₁ w₂ : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))} {t : ℕ}
    (hw : ∀ s < t, w₁ s = w₂ s) :
    strictlyCausalStateTraj subOps ξ₀ M w₁ t = strictlyCausalStateTraj subOps ξ₀ M w₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih fun s hs ↦ hw s (Nat.lt_succ_of_lt hs)
    have hout : strictlyCausalLocalOut subOps ξ₀ M w₁ t =
        strictlyCausalLocalOut subOps ξ₀ M w₂ t := by
      rw [strictlyCausalLocalOut_def, strictlyCausalLocalOut_def, hprev]
    have hin : strictlyCausalLocalIn subOps ξ₀ M w₁ t =
        strictlyCausalLocalIn subOps ξ₀ M w₂ t := by
      rw [strictlyCausalLocalIn_def, strictlyCausalLocalIn_def, hout, hw t (Nat.lt_succ_self t)]
    funext i; simp only [strictlyCausalStateTraj_succ, hprev, hin]

/-- `strictlyCausalInterconnectedOp` is a strictly causal sequence operator. -/
theorem isStrictlyCausalOp_strictlyCausalInterconnectedOp :
    IsStrictlyCausalOp (strictlyCausalInterconnectedOp subOps ξ₀ M) := by
  rw [isStrictlyCausalOp_def]; intro w₁ w₂ t hw
  have hst := strictlyCausalStateTraj_congr subOps ξ₀ M hw
  simp only [strictlyCausalInterconnectedOp_def, strictlyCausalLocalOut_def, hst]

/-- `strictlyCausalInterconnectedOp` is a causal sequence operator. -/
theorem isCausalOp_strictlyCausalInterconnectedOp :
    IsCausalOp (strictlyCausalInterconnectedOp subOps ξ₀ M) :=
  (isStrictlyCausalOp_strictlyCausalInterconnectedOp subOps ξ₀ M).isCausalOp

/-- Whenever every local sub-operator has strictly causal readout, `strictlyCausalInterconnectedOp`
satisfies `IsInterconnectionRealization subOps ξ₀ M`. -/
theorem isInterconnectionRealization_strictlyCausalInterconnectedOp
    (hSC : ∀ i : Fin N, HasStrictlyCausalReadout (subOps i)) :
    IsInterconnectionRealization subOps ξ₀ M (strictlyCausalInterconnectedOp subOps ξ₀ M) := by
  rw [isInterconnectionRealization_def]
  refine ⟨isCausalOp_strictlyCausalInterconnectedOp subOps ξ₀ M, fun wHat ↦
    ⟨strictlyCausalLocalIn subOps ξ₀ M wHat, strictlyCausalLocalOut subOps ξ₀ M wHat, fun t ↦
      ⟨rfl, rfl, fun i ↦ ?_⟩⟩⟩
  rw [strictlyCausalLocalOut_def, sliceVec_stackVec, SubOperator.eval_def,
    ← strictlyCausalStateTraj_eq_subOp_stateTraj]
  exact hSC i _ _ _

end StrictlyCausalDefs

/-- Uniqueness of internal signals `(v, z)` for interconnected sub-operators with strictly causal
readout. -/
theorem eq_strictlyCausalLocalSignals_of_realization
    {subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (rDim i)))}
    {ξ₀ : ∀ i : Fin N, Ξ i} {M : InterconnectionMatrices nDim mDim qDim rDim}
    {wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))}
    {v : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i))}
    {z : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i))}
    (hSC : ∀ i : Fin N, HasStrictlyCausalReadout (subOps i))
    (hvz : ∀ t : ℕ,
      (v t).ofLp = M.mVz *ᵥ (z t).ofLp + M.mVw *ᵥ (wHat t).ofLp ∧
      ∀ i : Fin N, sliceVec (z t) i = (subOps i).eval (ξ₀ i) (fun s ↦ sliceVec (v s) i) t) :
    v = strictlyCausalLocalIn subOps ξ₀ M wHat ∧
      z = strictlyCausalLocalOut subOps ξ₀ M wHat := by
  have hstate : ∀ t : ℕ, ∀ i : Fin N,
      (subOps i).stateTraj (ξ₀ i) (fun s ↦ sliceVec (v s) i) t =
        strictlyCausalStateTraj subOps ξ₀ M wHat t i := by
    intro t; induction t with
    | zero => intro i; simp
    | succ t ih =>
      have hzt : z t = strictlyCausalLocalOut subOps ξ₀ M wHat t := by
        refine ext_sliceVec fun j ↦ ?_
        rw [(hvz t).2 j, SubOperator.eval_def, ih j, strictlyCausalLocalOut_def, sliceVec_stackVec]
        exact hSC j _ _ _
      have hvt : v t = strictlyCausalLocalIn subOps ξ₀ M wHat t := by
        rw [strictlyCausalLocalIn_def]; ext p
        exact congr_fun ((hvz t).1.trans (by rw [hzt])) p
      intro i; rw [SubOperator.stateTraj_succ, ih i, hvt, strictlyCausalStateTraj_succ]
  have hz_eq : z = strictlyCausalLocalOut subOps ξ₀ M wHat := by
    funext t; refine ext_sliceVec fun i ↦ ?_
    rw [(hvz t).2 i, SubOperator.eval_def, hstate t i, strictlyCausalLocalOut_def,
      sliceVec_stackVec]
    exact hSC i _ _ _
  refine ⟨funext fun t ↦ ?_, hz_eq⟩
  rw [strictlyCausalLocalIn_def]; ext p
  exact congr_fun ((hvz t).1.trans (by rw [hz_eq])) p

/-- **Uniqueness of strictly causal interconnection realizations**: when every local sub-operator
satisfies `HasStrictlyCausalReadout`, any operator `R` satisfying
`IsInterconnectionRealization subOps ξ₀ M R` equals `strictlyCausalInterconnectedOp subOps ξ₀ M`. -/
theorem eq_strictlyCausalInterconnectedOp_of_isInterconnectionRealization
    {subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (rDim i)))}
    {ξ₀ : ∀ i : Fin N, Ξ i} {M : InterconnectionMatrices nDim mDim qDim rDim}
    {R : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))}
    (hSC : ∀ i : Fin N, HasStrictlyCausalReadout (subOps i))
    (hR : IsInterconnectionRealization subOps ξ₀ M R) :
    R = strictlyCausalInterconnectedOp subOps ξ₀ M := by
  rw [isInterconnectionRealization_def] at hR
  funext wHat t
  obtain ⟨v, z, hvz⟩ := hR.2 wHat
  have ⟨_, hz_eq⟩ := eq_strictlyCausalLocalSignals_of_realization hSC
    (wHat := wHat) (v := v) (z := z) fun s ↦ ⟨(hvz s).1, (hvz s).2.2⟩
  rw [strictlyCausalInterconnectedOp_def]; ext q
  exact congr_fun ((hvz t).2.1.trans (by rw [hz_eq])) q

end NetworkRealization

end InterconnectionRealization

/-! ### 3. Composite Storage Dissipativity and Closed-Loop $\mathcal{L}_2$-Stability -/

section CompositeDissipativity

/-- Weighted composite storage function $V(\xi) = \sum_{i=1}^N \alpha^{[i]} V^{[i]}(\xi^{[i]})$
aggregating local storage functions across `N` sub-operators. -/
def compositeStorage {N : ℕ} {Ξ : Fin N → Type*} (α : Fin N → ℝ)
    (storage : ∀ i : Fin N, Ξ i → ℝ) (ξ : ∀ i : Fin N, Ξ i) : ℝ :=
  ∑ i : Fin N, α i * storage i (ξ i)

theorem compositeStorage_def {N : ℕ} {Ξ : Fin N → Type*} (α : Fin N → ℝ)
    (storage : ∀ i : Fin N, Ξ i → ℝ) (ξ : ∀ i : Fin N, Ξ i) :
    compositeStorage α storage ξ = ∑ i : Fin N, α i * storage i (ξ i) := rfl

/-- Nonnegativity of `compositeStorage` under nonnegative weights `α` and nonnegative local storage
functions. -/
theorem compositeStorage_nonneg {N : ℕ} {Ξ : Fin N → Type*} {α : Fin N → ℝ}
    {storage : ∀ i : Fin N, Ξ i → ℝ} (hα : ∀ i : Fin N, 0 ≤ α i)
    (hV : ∀ (i : Fin N) (ξ_i : Ξ i), 0 ≤ storage i ξ_i) (ξ : ∀ i : Fin N, Ξ i) :
    0 ≤ compositeStorage α storage ξ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hV i (ξ i))

/-- `compositeStorage` vanishes at `ξ₀` whenever every local storage function vanishes at `ξ₀ i`. -/
theorem compositeStorage_eq_zero {N : ℕ} {Ξ : Fin N → Type*} (α : Fin N → ℝ)
    {storage : ∀ i : Fin N, Ξ i → ℝ} {ξ₀ : ∀ i : Fin N, Ξ i}
    (hξ₀ : ∀ i : Fin N, storage i (ξ₀ i) = 0) :
    compositeStorage α storage ξ₀ = 0 := by
  rw [compositeStorage_def]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hξ₀ i, mul_zero]

private lemma euclidean_dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ (sq (x.ofLp k)).symm

private lemma sum_slice_sq_eq_norm_sliceVec_sq {N : ℕ} {d : Fin N → ℕ}
    (x : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))) (i : Fin N) :
    (∑ a : Fin (d i), (x.ofLp ⟨i, a⟩) ^ 2) = ‖sliceVec x i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

section InterconnectionStability

variable {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ} {Ξ : Fin N → Type*}
  {subOps : ∀ i : Fin N,
    SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (rDim i)))}
  {ξ₀ : ∀ i : Fin N, Ξ i} {α γ : Fin N → ℝ} {storage : ∀ i : Fin N, Ξ i → ℝ}
  {M : InterconnectionMatrices nDim mDim qDim rDim}
  {R : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
    (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))}
  {γ_R : ℝ}

/-- Pointwise supply-rate domination under `SatisfiesInterconnectionLMI`: for coupled Euclidean
vectors `(v, z, wHat, u)` satisfying `v = M.mVz *ᵥ z + M.mVw *ᵥ wHat` and `u = M.mUz *ᵥ z`, the
`α`-weighted sum of local supply rates is bounded above by `γ_R ^ 2 * ‖wHat‖ ^ 2 - ‖u‖ ^ 2`. -/
theorem weighted_supply_le_perf_supply_of_lmi
    {v : EuclideanSpace ℝ (Σ i : Fin N, Fin (qDim i))}
    {z : EuclideanSpace ℝ (Σ i : Fin N, Fin (rDim i))}
    {wHat : EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))}
    {u : EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))}
    (hLMI : SatisfiesInterconnectionLMI M α γ γ_R)
    (hv : v.ofLp = M.mVz *ᵥ z.ofLp + M.mVw *ᵥ wHat.ofLp)
    (hu : u.ofLp = M.mUz *ᵥ z.ofLp) :
    (∑ i : Fin N, α i * ((γ i) ^ 2 * ‖sliceVec v i‖ ^ 2 - ‖sliceVec z i‖ ^ 2)) ≤
      γ_R ^ 2 * ‖wHat‖ ^ 2 - ‖u‖ ^ 2 := by
  have hsup := (satisfiesInterconnectionLMI_iff_supply_le M α γ γ_R).mp hLMI z.ofLp wHat.ofLp
  dsimp only at hsup
  rw [← hv, ← hu, euclidean_dotProduct_self_eq_norm_sq, euclidean_dotProduct_self_eq_norm_sq]
    at hsup
  simpa only [sum_slice_sq_eq_norm_sliceVec_sq] using hsup

/-- **Composite finite-horizon energy inequality**: if each `subOps i` is dissipative with gain
`γ i` and storage `storage i`, `R` satisfies `IsInterconnectionRealization subOps ξ₀ M R`, `0 ≤ α i`
for all `i`, and `SatisfiesInterconnectionLMI M α γ γ_R` holds, then every finite-horizon output
energy of `R` is bounded by `compositeStorage α storage ξ₀ + γ_R ^ 2` times the input energy. -/
theorem interconnection_sum_norm_sq_le
    (hDiss : ∀ i : Fin N, IsDissipativeSubOp (subOps i) (γ i) (storage i))
    (hReal : IsInterconnectionRealization subOps ξ₀ M R)
    (hα : ∀ i : Fin N, 0 ≤ α i)
    (hLMI : SatisfiesInterconnectionLMI M α γ γ_R)
    (wHat : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ‖R wHat t‖ ^ 2 ≤
      compositeStorage α storage ξ₀ +
        γ_R ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖wHat t‖ ^ 2 := by
  rw [isInterconnectionRealization_def] at hReal
  obtain ⟨v, z, hvz⟩ := hReal.2 wHat
  let ξTraj : ℕ → ∀ i : Fin N, Ξ i :=
    fun t i ↦ (subOps i).stateTraj (ξ₀ i) (fun s ↦ sliceVec (v s) i) t
  have hstep : ∀ t : ℕ,
      compositeStorage α storage (ξTraj (t + 1)) - compositeStorage α storage (ξTraj t) ≤
        γ_R ^ 2 * ‖wHat t‖ ^ 2 - ‖R wHat t‖ ^ 2 := by
    intro t; obtain ⟨hvt, hut, hzt⟩ := hvz t
    have hloc : compositeStorage α storage (ξTraj (t + 1)) - compositeStorage α storage (ξTraj t) ≤
        ∑ i : Fin N, α i * ((γ i) ^ 2 * ‖sliceVec (v t) i‖ ^ 2 - ‖sliceVec (z t) i‖ ^ 2) := by
      rw [compositeStorage_def, compositeStorage_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ (hα i)
      have hi := (hDiss i).storage_stateTraj_succ_sub_le (ξ₀ i) (fun s ↦ sliceVec (v s) i) t
      rwa [← hzt i] at hi
    exact hloc.trans (weighted_supply_le_perf_supply_of_lmi hLMI hvt hut)
  have htel :
      ∑ t ∈ Finset.range (T + 1),
          (compositeStorage α storage (ξTraj (t + 1)) - compositeStorage α storage (ξTraj t)) ≤
        ∑ t ∈ Finset.range (T + 1), (γ_R ^ 2 * ‖wHat t‖ ^ 2 - ‖R wHat t‖ ^ 2) :=
    Finset.sum_le_sum fun t _ ↦ hstep t
  have h0 : ξTraj 0 = ξ₀ := funext fun i ↦ (subOps i).stateTraj_zero (ξ₀ i) _
  rw [Finset.sum_range_sub (fun t ↦ compositeStorage α storage (ξTraj t)) (T + 1), h0,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at htel
  have hVT : 0 ≤ compositeStorage α storage (ξTraj (T + 1)) :=
    compositeStorage_nonneg hα (fun i ↦ (hDiss i).storage_nonneg) (ξTraj (T + 1))
  linarith

/-- Whenever all local storage functions vanish at `ξ₀`, an interconnected realization satisfying
`SatisfiesInterconnectionLMI M α γ γ_R` has global $\mathcal{L}_2$-gain at most `γ_R`. -/
theorem interconnection_hasL2GainLE
    (hDiss : ∀ i : Fin N, IsDissipativeSubOp (subOps i) (γ i) (storage i))
    (hReal : IsInterconnectionRealization subOps ξ₀ M R)
    (hα : ∀ i : Fin N, 0 ≤ α i)
    (hLMI : SatisfiesInterconnectionLMI M α γ γ_R)
    (hξ₀ : ∀ i : Fin N, storage i (ξ₀ i) = 0) :
    HasL2GainLE R γ_R := by
  rw [hasL2GainLE_def]
  refine ⟨hReal.isCausalOp, fun wHat T ↦ ?_⟩
  have h := interconnection_sum_norm_sq_le hDiss hReal hα hLMI wHat T
  rwa [compositeStorage_eq_zero α hξ₀, zero_add] at h

/-- From any initial state tuple `ξ₀`, an interconnected realization of dissipative sub-operators
satisfying `SatisfiesInterconnectionLMI M α γ γ_R` with `0 ≤ α i` is $\mathcal{L}_2$-stable. -/
theorem interconnection_isL2StableOp
    (hDiss : ∀ i : Fin N, IsDissipativeSubOp (subOps i) (γ i) (storage i))
    (hReal : IsInterconnectionRealization subOps ξ₀ M R)
    (hα : ∀ i : Fin N, 0 ≤ α i)
    (hLMI : SatisfiesInterconnectionLMI M α γ γ_R) :
    IsL2StableOp R := by
  rw [isL2StableOp_def]
  refine ⟨hReal.isCausalOp, fun wHat hw ↦ ?_⟩
  have hsw : Summable fun t : ℕ ↦ ‖wHat t‖ ^ 2 := memℓp_two_iff_summable.mp hw
  refine memℓp_gen'
    (C := compositeStorage α storage ξ₀ + γ_R ^ 2 * ∑' t : ℕ, ‖wHat t‖ ^ 2) fun s ↦ ?_
  let T : ℕ := s.sup id
  have hsT : s ⊆ Finset.range (T + 1) := fun t ht ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
  have hbound :
      ∑ t ∈ s, ‖R wHat t‖ ^ 2 ≤
        compositeStorage α storage ξ₀ + γ_R ^ 2 * ∑' t : ℕ, ‖wHat t‖ ^ 2 := by
    calc
      ∑ t ∈ s, ‖R wHat t‖ ^ 2
        ≤ ∑ t ∈ Finset.range (T + 1), ‖R wHat t‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsT fun _ _ _ ↦ sq_nonneg _
      _ ≤ compositeStorage α storage ξ₀ +
            γ_R ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖wHat t‖ ^ 2 :=
          interconnection_sum_norm_sq_le hDiss hReal hα hLMI wHat T
      _ ≤ compositeStorage α storage ξ₀ + γ_R ^ 2 * ∑' t : ℕ, ‖wHat t‖ ^ 2 := by
          gcongr
          exact hsw.sum_le_tsum (Finset.range (T + 1)) fun _ _ ↦ sq_nonneg _
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hbound

/-- **Closed-loop $\mathcal{L}_2$-stability under the interconnection LMI**: for an open-loop
$\mathcal{L}_2$-stable plant `F`, if `R` realizes an interconnection of dissipative local
sub-operators `subOps` via `M` and there exist nonnegative weights `α : Fin N → ℝ` satisfying
`SatisfiesInterconnectionLMI M α γ γ_R`, then both closed-loop maps
`closedLoopStateMap F (neurSLSPolicy F R)` and `closedLoopControlMap F (neurSLSPolicy F R)` are
$\mathcal{L}_2$-stable. -/
theorem prop_closedLoop_l2Stable_of_lmi
    {F : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))}
    (hF : IsOpenLoopL2Plant F)
    (hDiss : ∀ i : Fin N, IsDissipativeSubOp (subOps i) (γ i) (storage i))
    (hReal : IsInterconnectionRealization subOps ξ₀ M R)
    (hLMI : ∃ α : Fin N → ℝ, (∀ i : Fin N, 0 ≤ α i) ∧ SatisfiesInterconnectionLMI M α γ γ_R) :
    IsL2StableOp (closedLoopStateMap F (neurSLSPolicy F R)) ∧
      IsL2StableOp (closedLoopControlMap F (neurSLSPolicy F R)) := by
  obtain ⟨α, hα, hM⟩ := hLMI
  exact (neurSLS_sufficiency hF (interconnection_isL2StableOp hDiss hReal hα hM)).2

end InterconnectionStability

end CompositeDissipativity

/-! ### 4. Distributed Topology and Neighbor-to-Neighbor Implementation -/

section DistributedTopology

/-- Graph-sparsity condition requiring every row block `i` of `M.mVz`, `M.mVw`, and `M.mUz` to
vanish outside $\mathcal{N}_i = \{i\} \cup \{j \mid G.\mathrm{Adj}\ i\ j\}$. -/
def RespectsGraph {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) (M : InterconnectionMatrices nDim mDim qDim rDim) : Prop :=
  (∀ i a j b, ¬(j = i ∨ G.Adj i j) → M.mVz ⟨i, a⟩ ⟨j, b⟩ = 0) ∧
    (∀ i a j b, ¬(j = i ∨ G.Adj i j) → M.mVw ⟨i, a⟩ ⟨j, b⟩ = 0) ∧
    (∀ i a j b, ¬(j = i ∨ G.Adj i j) → M.mUz ⟨i, a⟩ ⟨j, b⟩ = 0)

theorem respectsGraph_def {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) (M : InterconnectionMatrices nDim mDim qDim rDim) :
    RespectsGraph G M ↔
      (∀ i a j b, ¬(j = i ∨ G.Adj i j) → M.mVz ⟨i, a⟩ ⟨j, b⟩ = 0) ∧
        (∀ i a j b, ¬(j = i ∨ G.Adj i j) → M.mVw ⟨i, a⟩ ⟨j, b⟩ = 0) ∧
        (∀ i a j b, ¬(j = i ∨ G.Adj i j) → M.mUz ⟨i, a⟩ ⟨j, b⟩ = 0) :=
  Iff.rfl

/-- Block-diagonal sparsity condition on a partitioned matrix `A`: all off-diagonal subsystem
blocks (`j ≠ i`) vanish. -/
def IsBlockDiag {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (A : Matrix (Σ i : Fin N, Fin (d₁ i)) (Σ j : Fin N, Fin (d₂ j)) ℝ) : Prop :=
  ∀ i a j b, j ≠ i → A ⟨i, a⟩ ⟨j, b⟩ = 0

theorem isBlockDiag_def {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (A : Matrix (Σ i : Fin N, Fin (d₁ i)) (Σ j : Fin N, Fin (d₂ j)) ℝ) :
    IsBlockDiag A ↔ ∀ i a j b, j ≠ i → A ⟨i, a⟩ ⟨j, b⟩ = 0 := Iff.rfl

/-- The identity matrix on stacked subsystem coordinates is block-diagonal. -/
theorem isBlockDiag_one {N : ℕ} (d : Fin N → ℕ) :
    IsBlockDiag (1 : Matrix (Σ i : Fin N, Fin (d i)) (Σ i : Fin N, Fin (d i)) ℝ) := by
  rw [isBlockDiag_def]; intro i a j b hji
  exact Matrix.one_apply_ne fun h ↦ hji (congr_arg Sigma.fst h).symm

private lemma sliceVec_mulVec_congr_of_nbr_sparse {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    (G : SimpleGraph (Fin N))
    {A : Matrix (Σ i : Fin N, Fin (d₁ i)) (Σ j : Fin N, Fin (d₂ j)) ℝ}
    (hA : ∀ i a j b, ¬(j = i ∨ G.Adj i j) → A ⟨i, a⟩ ⟨j, b⟩ = 0)
    {x₁ x₂ : EuclideanSpace ℝ (Σ j : Fin N, Fin (d₂ j))} {i : Fin N}
    (hx : sliceNbr G x₁ i = sliceNbr G x₂ i) :
    sliceVec (WithLp.toLp 2 (A *ᵥ x₁.ofLp)) i = sliceVec (WithLp.toLp 2 (A *ᵥ x₂.ofLp)) i := by
  have hnbr := (sliceNbr_eq_iff G).mp hx
  ext a; simp only [sliceVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun ⟨j, b⟩ _ ↦ ?_
  by_cases hj : j = i ∨ G.Adj i j
  · have hjb : x₁.ofLp ⟨j, b⟩ = x₂.ofLp ⟨j, b⟩ := by
      simpa using congr_fun (congr_arg WithLp.ofLp (hnbr j hj)) b
    rw [hjb]
  · rw [hA i a j b hj, zero_mul, zero_mul]

/-- Block-diagonal matrices act purely locally on each subsystem slice `sliceVec · i`. -/
theorem IsBlockDiag.sliceVec_mulVec_congr {N : ℕ} {d₁ d₂ : Fin N → ℕ}
    {A : Matrix (Σ i : Fin N, Fin (d₁ i)) (Σ j : Fin N, Fin (d₂ j)) ℝ}
    (hA : IsBlockDiag A) {x₁ x₂ : EuclideanSpace ℝ (Σ j : Fin N, Fin (d₂ j))} {i : Fin N}
    (hx : sliceVec x₁ i = sliceVec x₂ i) :
    sliceVec (WithLp.toLp 2 (A *ᵥ x₁.ofLp)) i = sliceVec (WithLp.toLp 2 (A *ᵥ x₂.ofLp)) i := by
  rw [isBlockDiag_def] at hA
  ext a; simp only [sliceVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun ⟨j, b⟩ _ ↦ ?_
  by_cases hj : j = i
  · subst hj
    have hjb : x₁.ofLp ⟨j, b⟩ = x₂.ofLp ⟨j, b⟩ := by
      simpa using congr_fun (congr_arg WithLp.ofLp hx) b
    rw [hjb]
  · rw [hA i a j b hj, zero_mul, zero_mul]

section GraphCongr

variable {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ} {G : SimpleGraph (Fin N)}
  {M : InterconnectionMatrices nDim mDim qDim rDim}

/-- Neighbor-locality of `M.mVz`: under `RespectsGraph G M`, the `i`-th subsystem slice of
`M.mVz *ᵥ z` depends only on `sliceNbr G z i`. -/
theorem RespectsGraph.sliceVec_mVz_congr
    {z₁ z₂ : EuclideanSpace ℝ (Σ j : Fin N, Fin (rDim j))} {i : Fin N}
    (hM : RespectsGraph G M) (hz : sliceNbr G z₁ i = sliceNbr G z₂ i) :
    sliceVec (WithLp.toLp 2 (M.mVz *ᵥ z₁.ofLp)) i =
      sliceVec (WithLp.toLp 2 (M.mVz *ᵥ z₂.ofLp)) i :=
  sliceVec_mulVec_congr_of_nbr_sparse G hM.1 hz

/-- Neighbor-locality of `M.mVw`: under `RespectsGraph G M`, the `i`-th subsystem slice of
`M.mVw *ᵥ wHat` depends only on `sliceNbr G wHat i`. -/
theorem RespectsGraph.sliceVec_mVw_congr
    {w₁ w₂ : EuclideanSpace ℝ (Σ j : Fin N, Fin (nDim j))} {i : Fin N}
    (hM : RespectsGraph G M) (hw : sliceNbr G w₁ i = sliceNbr G w₂ i) :
    sliceVec (WithLp.toLp 2 (M.mVw *ᵥ w₁.ofLp)) i =
      sliceVec (WithLp.toLp 2 (M.mVw *ᵥ w₂.ofLp)) i :=
  sliceVec_mulVec_congr_of_nbr_sparse G hM.2.1 hw

/-- Neighbor-locality of `M.mUz`: under `RespectsGraph G M`, the `i`-th subsystem slice of
`M.mUz *ᵥ z` depends only on `sliceNbr G z i`. -/
theorem RespectsGraph.sliceVec_mUz_congr
    {z₁ z₂ : EuclideanSpace ℝ (Σ j : Fin N, Fin (rDim j))} {i : Fin N}
    (hM : RespectsGraph G M) (hz : sliceNbr G z₁ i = sliceNbr G z₂ i) :
    sliceVec (WithLp.toLp 2 (M.mUz *ᵥ z₁.ofLp)) i =
      sliceVec (WithLp.toLp 2 (M.mUz *ᵥ z₂.ofLp)) i :=
  sliceVec_mulVec_congr_of_nbr_sparse G hM.2.2 hz

/-- Combined neighbor-locality of the local sub-operator input equation
$v = M_{vz} z + M_{vw} \widehat{w}$ under `RespectsGraph G M`. -/
theorem RespectsGraph.sliceVec_localInput_congr
    {z₁ z₂ : EuclideanSpace ℝ (Σ j : Fin N, Fin (rDim j))}
    {w₁ w₂ : EuclideanSpace ℝ (Σ j : Fin N, Fin (nDim j))} {i : Fin N}
    (hM : RespectsGraph G M)
    (hz : sliceNbr G z₁ i = sliceNbr G z₂ i) (hw : sliceNbr G w₁ i = sliceNbr G w₂ i) :
    sliceVec (WithLp.toLp 2 (M.mVz *ᵥ z₁.ofLp + M.mVw *ᵥ w₁.ofLp)) i =
      sliceVec (WithLp.toLp 2 (M.mVz *ᵥ z₂.ofLp + M.mVw *ᵥ w₂.ofLp)) i := by
  have hadd : ∀ (a b : (Σ j : Fin N, Fin (qDim j)) → ℝ),
      (WithLp.toLp 2 (a + b) : EuclideanSpace ℝ (Σ j : Fin N, Fin (qDim j))) =
        WithLp.toLp 2 a + WithLp.toLp 2 b := fun _ _ ↦ rfl
  rw [hadd, hadd, sliceVec_add, sliceVec_add, hM.sliceVec_mVz_congr hz, hM.sliceVec_mVw_congr hw]

end GraphCongr

section DistributedIMC

variable {N : ℕ} {nDim mDim qDim : Fin N → ℕ} {Ξ : Fin N → Type*}

/-- Distributed Internal-Model Control (IMC) feedback policy $(\mathbf{x}, \mathbf{u}) \mapsto
\mathbf{u}_{\mathrm{out}}$ where each local controller `i` reconstructs $\widehat{w}_t$, forms
$v_t^{[i]} = (M_{vz} u_t + M_{vw} \widehat{w}_t)^{[i]}$ from neighbor control actions and local
disturbances, evaluates `subOps i`, and aggregates via $M_{uz}$. -/
def distributedIMCPolicy
    (F : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))))
    (subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (mDim i))))
    (ξ₀ : ∀ i : Fin N, Ξ i)
    (M : InterconnectionMatrices nDim mDim qDim mDim)
    (x : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (u : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))
    (t : ℕ) : EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)) :=
  let v : ℕ → EuclideanSpace ℝ (Σ j : Fin N, Fin (qDim j)) := fun s ↦
    WithLp.toLp 2 (M.mVz *ᵥ (u s).ofLp + M.mVw *ᵥ (reconstructedDisturbance F x u s).ofLp)
  let zt : EuclideanSpace ℝ (Σ j : Fin N, Fin (mDim j)) :=
    stackVec fun j ↦ (subOps j).eval (ξ₀ j) (fun s ↦ sliceVec (v s) j) t
  WithLp.toLp 2 (M.mUz *ᵥ zt.ofLp)

theorem distributedIMCPolicy_def
    (F : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))))
    (subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (mDim i))))
    (ξ₀ : ∀ i : Fin N, Ξ i) (M : InterconnectionMatrices nDim mDim qDim mDim)
    (x : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (u : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) (t : ℕ) :
    distributedIMCPolicy F subOps ξ₀ M x u t =
      WithLp.toLp 2 (M.mUz *ᵥ
        (stackVec fun j ↦ (subOps j).eval (ξ₀ j)
          (fun s ↦ sliceVec (WithLp.toLp 2
            (M.mVz *ᵥ (u s).ofLp + M.mVw *ᵥ (reconstructedDisturbance F x u s).ofLp)) j) t).ofLp) :=
  rfl

/-- Whenever the plant `F` is strictly causal and each local sub-operator has strictly causal
readout, `distributedIMCPolicy F subOps ξ₀ M` is a causal state-feedback policy. -/
theorem isCausalFeedbackPolicy_distributedIMCPolicy
    {F : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))}
    {subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (mDim i)))}
    (ξ₀ : ∀ i : Fin N, Ξ i) (M : InterconnectionMatrices nDim mDim qDim mDim)
    (hF : IsStrictlyCausalPlant F)
    (hSC : ∀ i : Fin N, HasStrictlyCausalReadout (subOps i)) :
    IsCausalFeedbackPolicy (distributedIMCPolicy F subOps ξ₀ M) := by
  rw [isCausalFeedbackPolicy_def]; intro x₁ x₂ u₁ u₂ t hx hu
  rw [distributedIMCPolicy_def, distributedIMCPolicy_def]; congr 2
  have hzt : (stackVec fun j ↦ (subOps j).eval (ξ₀ j)
      (fun s ↦ sliceVec (WithLp.toLp 2
        (M.mVz *ᵥ (u₁ s).ofLp + M.mVw *ᵥ (reconstructedDisturbance F x₁ u₁ s).ofLp)) j) t) =
      (stackVec fun j ↦ (subOps j).eval (ξ₀ j)
      (fun s ↦ sliceVec (WithLp.toLp 2
        (M.mVz *ᵥ (u₂ s).ofLp + M.mVw *ᵥ (reconstructedDisturbance F x₂ u₂ s).ofLp)) j) t) := by
    congr 1; funext j
    refine (hSC j).isStrictlyCausalOp_eval (ξ₀ j) _ _ t fun s hs ↦ ?_
    have hw := reconstructedDisturbance_congr hF s le_rfl
      (fun r hr ↦ hx r (hr.trans hs.le)) (fun r hr ↦ hu r (hr.trans hs))
    rw [hu s hs, hw]
  rw [hzt]

/-- Under `RespectsGraph G M`, block-diagonal `M.mVw`, and block-diagonal `M.mUz` (in particular
`M.mUz = 1`), `distributedIMCPolicy (globalPlantOp f) subOps ξ₀ M` satisfies the distributed
neighbor-to-neighbor communication constraint `IsDistributedPolicy G`. -/
theorem isDistributedPolicy_distributedIMCPolicy
    {M : InterconnectionMatrices nDim mDim qDim mDim} (G : SimpleGraph (Fin N))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i)))
    (subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (mDim i))))
    (ξ₀ : ∀ i : Fin N, Ξ i)
    (hGraph : RespectsGraph G M) (hVw : IsBlockDiag M.mVw) (hUz : IsBlockDiag M.mUz) :
    IsDistributedPolicy G (distributedIMCPolicy (globalPlantOp f) subOps ξ₀ M) := by
  rw [isDistributedPolicy_def]; intro i x₁ x₂ u₁ u₂ t hx hu
  rw [distributedIMCPolicy_def, distributedIMCPolicy_def]
  refine hUz.sliceVec_mulVec_congr ?_
  rw [sliceVec_stackVec, sliceVec_stackVec]
  have hv_eq :
      (fun s ↦ sliceVec (WithLp.toLp 2
        (M.mVz *ᵥ (u₁ s).ofLp +
          M.mVw *ᵥ (reconstructedDisturbance (globalPlantOp f) x₁ u₁ s).ofLp)) i) =
      (fun s ↦ sliceVec (WithLp.toLp 2
        (M.mVz *ᵥ (u₂ s).ofLp +
          M.mVw *ᵥ (reconstructedDisturbance (globalPlantOp f) x₂ u₂ s).ofLp)) i) := by
    funext s
    have hadd : ∀ (a b : (Σ j : Fin N, Fin (qDim j)) → ℝ),
        (WithLp.toLp 2 (a + b) : EuclideanSpace ℝ (Σ j : Fin N, Fin (qDim j))) =
          WithLp.toLp 2 a + WithLp.toLp 2 b := fun _ _ ↦ rfl
    rw [hadd, hadd, sliceVec_add, sliceVec_add, hGraph.sliceVec_mVz_congr (hu s),
      hVw.sliceVec_mulVec_congr (sliceVec_reconstructedDisturbance_globalPlantOp_congr f hx hu s)]
  rw [hv_eq]

/-- When `M.mUz = 1`, `F` is strictly causal, and each local sub-operator has strictly causal
readout, `distributedIMCPolicy F subOps ξ₀ M` generates the exact same closed-loop state and
control maps as `neurSLSPolicy F (strictlyCausalInterconnectedOp subOps ξ₀ M)`. -/
theorem closedLoop_distributedIMCPolicy_eq_neurSLSPolicy
    {F : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))}
    {subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (mDim i)))}
    {M : InterconnectionMatrices nDim mDim qDim mDim} (ξ₀ : ∀ i : Fin N, Ξ i)
    (hF : IsStrictlyCausalPlant F)
    (hSC : ∀ i : Fin N, HasStrictlyCausalReadout (subOps i))
    (hUz : M.mUz = 1) :
    closedLoopStateMap F (distributedIMCPolicy F subOps ξ₀ M) =
        closedLoopStateMap F (neurSLSPolicy F (strictlyCausalInterconnectedOp subOps ξ₀ M)) ∧
      closedLoopControlMap F (distributedIMCPolicy F subOps ξ₀ M) =
        closedLoopControlMap F (neurSLSPolicy F (strictlyCausalInterconnectedOp subOps ξ₀ M)) := by
  let R₀ := strictlyCausalInterconnectedOp subOps ξ₀ M
  let K_SLS := neurSLSPolicy F R₀
  let K_IMC := distributedIMCPolicy F subOps ξ₀ M
  have hCausR₀ : IsCausalOp R₀ := isCausalOp_strictlyCausalInterconnectedOp subOps ξ₀ M
  have hCausIMC : IsCausalFeedbackPolicy K_IMC :=
    isCausalFeedbackPolicy_distributedIMCPolicy ξ₀ M hF hSC
  have hpair : ∀ w : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)),
      closedLoopStateMap F K_SLS w = closedLoopStateMap F K_IMC w ∧
        closedLoopControlMap F K_SLS w = closedLoopControlMap F K_IMC w := by
    intro w
    let x := closedLoopStateMap F K_SLS w
    let u := closedLoopControlMap F K_SLS w
    have hx : x = F x u + w := closedLoopStateMap_eq hF K_SLS w
    have hwHat : reconstructedDisturbance F x u = w :=
      reconstructedDisturbance_closedLoop hF K_SLS w
    have hu_R₀ : u = R₀ w := closedLoopControlMap_neurSLSPolicy hF hCausR₀ w
    have hu_z : ∀ s : ℕ, u s = strictlyCausalLocalOut subOps ξ₀ M w s := by
      intro s; rw [hu_R₀]; ext p
      change (M.mUz *ᵥ (strictlyCausalLocalOut subOps ξ₀ M w s).ofLp) p = _
      rw [hUz, Matrix.one_mulVec]
    have hv_eq : ∀ s : ℕ,
        (WithLp.toLp 2
          (M.mVz *ᵥ (u s).ofLp + M.mVw *ᵥ (reconstructedDisturbance F x u s).ofLp) :
            EuclideanSpace ℝ (Σ j : Fin N, Fin (qDim j))) =
          strictlyCausalLocalIn subOps ξ₀ M w s := by
      intro s; rw [hu_z s, hwHat, strictlyCausalLocalIn_def]
    have hu_IMC : u = K_IMC x u := by
      funext t; dsimp only [K_IMC]
      rw [distributedIMCPolicy_def, hUz, Matrix.one_mulVec]
      simp_rw [hv_eq]
      rw [hu_z t]; refine ext_sliceVec fun i ↦ ?_
      rw [strictlyCausalLocalOut_def, sliceVec_stackVec, sliceVec_stackVec, SubOperator.eval_def,
        ← strictlyCausalStateTraj_eq_subOp_stateTraj]
      exact hSC i _ _ _
    exact eq_closedLoopMaps_of_eq hF hCausIMC hx hu_IMC
  exact ⟨funext fun w ↦ ((hpair w).1).symm, funext fun w ↦ ((hpair w).2).symm⟩

/-- **Optimal Distributed Control (ODC) feasibility of `distributedIMCPolicy`**: under open-loop
$\mathcal{L}_2$ plant stability, dissipative local sub-operators with strictly causal readouts,
`RespectsGraph G M`, block-diagonal `M.mVw`, `M.mUz = 1`, and existence of nonnegative storage
weights satisfying `SatisfiesInterconnectionLMI M α γ γ_R`, the policy
`distributedIMCPolicy (globalPlantOp f) subOps ξ₀ M` satisfies `IsODCFeasible G f`. -/
theorem isODCFeasible_distributedIMCPolicy
    {G : SimpleGraph (Fin N)}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i))}
    {subOps : ∀ i : Fin N,
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (mDim i)))}
    {γ : Fin N → ℝ} {storage : ∀ i : Fin N, Ξ i → ℝ}
    {M : InterconnectionMatrices nDim mDim qDim mDim} {γ_R : ℝ}
    (ξ₀ : ∀ i : Fin N, Ξ i)
    (hF : IsOpenLoopL2Plant (globalPlantOp f))
    (hDiss : ∀ i : Fin N, IsDissipativeSubOp (subOps i) (γ i) (storage i))
    (hSC : ∀ i : Fin N, HasStrictlyCausalReadout (subOps i))
    (hGraph : RespectsGraph G M) (hVw : IsBlockDiag M.mVw) (hUz : M.mUz = 1)
    (hLMI : ∃ α : Fin N → ℝ, (∀ i : Fin N, 0 ≤ α i) ∧ SatisfiesInterconnectionLMI M α γ γ_R) :
    IsODCFeasible G f (distributedIMCPolicy (globalPlantOp f) subOps ξ₀ M) := by
  rw [isODCFeasible_def]
  have hUzDiag : IsBlockDiag M.mUz := by rw [hUz]; exact isBlockDiag_one mDim
  have hReal := isInterconnectionRealization_strictlyCausalInterconnectedOp subOps ξ₀ M hSC
  obtain ⟨hStabX, hStabU⟩ := prop_closedLoop_l2Stable_of_lmi hF hDiss hReal hLMI
  obtain ⟨hEqX, hEqU⟩ := closedLoop_distributedIMCPolicy_eq_neurSLSPolicy ξ₀ hF.1 hSC hUz
  rw [← hEqX] at hStabX; rw [← hEqU] at hStabU
  exact ⟨isCausalFeedbackPolicy_distributedIMCPolicy ξ₀ M hF.1 hSC,
    isDistributedPolicy_distributedIMCPolicy G f subOps ξ₀ hGraph hVw hUzDiag, hStabX, hStabU⟩

end DistributedIMC

end DistributedTopology

/-! ### 5. Unconstrained Gain Parametrization for General Dissipative Sub-Operator Families -/

section DissipativeFamilies

section GeneralDims

variable {N : ℕ} {nDim mDim qDim rDim : Fin N → ℕ} {Θ Ξ : Fin N → Type*}
  {subOps : ∀ i : Fin N, Θ i → ℝ →
    SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (rDim i)))}
  {storage : ∀ i : Fin N, Θ i → ℝ → Ξ i → ℝ}
  {M : InterconnectionMatrices nDim mDim qDim rDim} {γ_R : ℝ}
  {ξ₀ : ∀ i : Fin N, Ξ i}
  {R : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
    (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))}

/-- **Free gain parametrization for dissipative sub-operator families**: for any family `subOps`
whose members `subOps i θ_i γ_i` are dissipative with gain `γ_i`, and any interconnection `M`
satisfying `SatisfiesInputRouting M.mVw` and `SatisfiesOutputOrtho M.mUz`, setting
`γ_i = etaGain M γ_R b i` (`0 < γ_R`) satisfies `SatisfiesInterconnectionLMI` and guarantees
$\mathcal{L}_2$-stability of every realization `R` for all unconstrained parameters `θ` and `b`. -/
theorem thm_param_dissipative_family
    (hDiss : ∀ (i : Fin N) (θ_i : Θ i) (γ_i : ℝ),
      IsDissipativeSubOp (subOps i θ_i γ_i) γ_i (storage i θ_i γ_i))
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    (hγ_R : 0 < γ_R) (θ : ∀ i : Fin N, Θ i) (b : Fin N → ℝ)
    (hReal : IsInterconnectionRealization
      (fun i ↦ subOps i (θ i) (etaGain M γ_R b i)) ξ₀ M R) :
    SatisfiesInterconnectionLMI M (alphaWeight M b) (etaGain M γ_R b) γ_R ∧
      IsL2StableOp R := by
  have hLMI := satisfiesInterconnectionLMI_etaGain M h_vw h_uz hγ_R b
  exact ⟨hLMI, interconnection_isL2StableOp
    (fun i ↦ hDiss i (θ i) (etaGain M γ_R b i)) hReal (alphaWeight_nonneg M b) hLMI⟩

/-- Zero-initial-storage $\mathcal{L}_2$-gain bound `HasL2GainLE R γ_R` for any dissipative
sub-operator family evaluated at `etaGain M γ_R b`. -/
theorem thm_param_dissipative_family_hasL2GainLE
    (hDiss : ∀ (i : Fin N) (θ_i : Θ i) (γ_i : ℝ),
      IsDissipativeSubOp (subOps i θ_i γ_i) γ_i (storage i θ_i γ_i))
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    (hγ_R : 0 < γ_R) (θ : ∀ i : Fin N, Θ i) (b : Fin N → ℝ)
    (hReal : IsInterconnectionRealization
      (fun i ↦ subOps i (θ i) (etaGain M γ_R b i)) ξ₀ M R)
    (hξ₀ : ∀ i : Fin N, storage i (θ i) (etaGain M γ_R b i) (ξ₀ i) = 0) :
    HasL2GainLE R γ_R :=
  interconnection_hasL2GainLE (fun i ↦ hDiss i (θ i) (etaGain M γ_R b i)) hReal
    (alphaWeight_nonneg M b) (satisfiesInterconnectionLMI_etaGain M h_vw h_uz hγ_R b) hξ₀

/-- Closed-loop state and control $\mathcal{L}_2$-stability for any dissipative sub-operator family
evaluated at `etaGain M γ_R b` across all unconstrained parameters `(θ, b)`. -/
theorem thm_param_dissipative_family_closedLoop
    {F : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))}
    (hF : IsOpenLoopL2Plant F)
    (hDiss : ∀ (i : Fin N) (θ_i : Θ i) (γ_i : ℝ),
      IsDissipativeSubOp (subOps i θ_i γ_i) γ_i (storage i θ_i γ_i))
    (h_vw : SatisfiesInputRouting M.mVw) (h_uz : SatisfiesOutputOrtho M.mUz)
    (hγ_R : 0 < γ_R) (θ : ∀ i : Fin N, Θ i) (b : Fin N → ℝ)
    (hReal : IsInterconnectionRealization
      (fun i ↦ subOps i (θ i) (etaGain M γ_R b i)) ξ₀ M R) :
    IsL2StableOp (closedLoopStateMap F (neurSLSPolicy F R)) ∧
      IsL2StableOp (closedLoopControlMap F (neurSLSPolicy F R)) :=
  prop_closedLoop_l2Stable_of_lmi hF (fun i ↦ hDiss i (θ i) (etaGain M γ_R b i)) hReal
    ⟨alphaWeight M b, alphaWeight_nonneg M b,
      satisfiesInterconnectionLMI_etaGain M h_vw h_uz hγ_R b⟩

end GeneralDims

/-- Unconditional ODC feasibility of `distributedIMCPolicy` for any strictly causal dissipative
sub-operator family evaluated at `etaGain M γ_R b` under `RespectsGraph G M`, block-diagonal
`M.mVw` satisfying `SatisfiesInputRouting`, and `M.mUz = 1`. -/
theorem thm_param_dissipative_family_isODCFeasible {N : ℕ} {nDim mDim qDim : Fin N → ℕ}
    {Θ Ξ : Fin N → Type*} {G : SimpleGraph (Fin N)}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i))}
    {subOps : ∀ i : Fin N, Θ i → ℝ →
      SubOperator (Ξ i) (EuclideanSpace ℝ (Fin (qDim i))) (EuclideanSpace ℝ (Fin (mDim i)))}
    {storage : ∀ i : Fin N, Θ i → ℝ → Ξ i → ℝ}
    {M : InterconnectionMatrices nDim mDim qDim mDim} {γ_R : ℝ}
    (hF : IsOpenLoopL2Plant (globalPlantOp f))
    (hDiss : ∀ (i : Fin N) (θ_i : Θ i) (γ_i : ℝ),
      IsDissipativeSubOp (subOps i θ_i γ_i) γ_i (storage i θ_i γ_i))
    (hSC : ∀ (i : Fin N) (θ_i : Θ i) (γ_i : ℝ), HasStrictlyCausalReadout (subOps i θ_i γ_i))
    (hGraph : RespectsGraph G M) (hVw : IsBlockDiag M.mVw)
    (h_vw : SatisfiesInputRouting M.mVw) (hUz : M.mUz = 1)
    (hγ_R : 0 < γ_R)
    (θ : ∀ i : Fin N, Θ i) (b : Fin N → ℝ) (ξ₀ : ∀ i : Fin N, Ξ i) :
    IsODCFeasible G f
      (distributedIMCPolicy (globalPlantOp f)
        (fun i ↦ subOps i (θ i) (etaGain M γ_R b i)) ξ₀ M) :=
  isODCFeasible_distributedIMCPolicy ξ₀ hF
    (fun i ↦ hDiss i (θ i) (etaGain M γ_R b i))
    (fun i ↦ hSC i (θ i) (etaGain M γ_R b i))
    hGraph hVw hUz
    ⟨alphaWeight M b, alphaWeight_nonneg M b,
      satisfiesInterconnectionLMI_etaGain M h_vw
        (hUz ▸ (satisfiesOutputOrtho_one mDim).2) hγ_R b⟩

end DissipativeFamilies

/-! ### 6. Operator-Level Counterexamples for Gain-Parametrization Statement Discrepancies -/

section OperatorCounterexamples

private def errataLinearSubOpZero (γ₀ : ℝ) :
    SubOperator (Fin 1 → ℝ) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) where
  step _ v := fun _ ↦ γ₀ * v 1
  readout ξ _ := WithLp.toLp 2 ξ

private def errataZeroSubOpOne :
    SubOperator (Fin 1 → ℝ) (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) where
  step _ _ := 0
  readout _ _ := 0

private lemma isDissipativeSubOp_errataLinearSubOpZero (γ₀ : ℝ) :
    IsDissipativeSubOp (errataLinearSubOpZero γ₀) γ₀ (fun ξ ↦ (ξ 0) ^ 2) := by
  rw [isDissipativeSubOp_def]
  refine ⟨fun ξ ↦ sq_nonneg (ξ 0), fun ξ v ↦ ?_⟩
  rw [supplyRateL2_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_one]
  dsimp only [errataLinearSubOpZero]
  nlinarith [sq_nonneg (γ₀ * v.ofLp 0)]

private lemma isDissipativeSubOp_errataZeroSubOpOne (γ₁ : ℝ) :
    IsDissipativeSubOp errataZeroSubOpOne γ₁ (fun _ ↦ 0) := by
  rw [isDissipativeSubOp_def]
  refine ⟨fun _ ↦ le_rfl, fun _ v ↦ ?_⟩
  rw [supplyRateL2_def]
  dsimp only [errataZeroSubOpOne]
  rw [norm_zero]
  nlinarith [mul_nonneg (sq_nonneg γ₁) (sq_nonneg ‖v‖)]

private def errataUPartitionSubOps (γ : Fin 2 → ℝ) :
    ∀ i : Fin 2, SubOperator (Fin 1 → ℝ)
      (EuclideanSpace ℝ (Fin (![2, 1] i))) (EuclideanSpace ℝ (Fin (![1, 2] i)))
  | ⟨0, _⟩ => errataLinearSubOpZero (γ 0)
  | ⟨1, _⟩ => errataZeroSubOpOne

private def errataUPartitionStorage : ∀ _ : Fin 2, (Fin 1 → ℝ) → ℝ
  | ⟨0, _⟩ => fun ξ ↦ (ξ 0) ^ 2
  | ⟨1, _⟩ => fun _ ↦ 0

private lemma isDissipativeSubOp_errataUPartition (γ : Fin 2 → ℝ) (i : Fin 2) :
    IsDissipativeSubOp (errataUPartitionSubOps γ i) (γ i) (errataUPartitionStorage i) := by
  fin_cases i
  · exact isDissipativeSubOp_errataLinearSubOpZero (γ 0)
  · exact isDissipativeSubOp_errataZeroSubOpOne (γ 1)

private lemma hasStrictlyCausalReadout_errataUPartition (γ : Fin 2 → ℝ) (i : Fin 2) :
    HasStrictlyCausalReadout (errataUPartitionSubOps γ i) := by
  fin_cases i <;> exact fun _ _ _ ↦ rfl

private lemma not_isL2StableOp_errataUPartition
    {M : InterconnectionMatrices ![1, 1] ![1, 2] ![2, 1] ![1, 2]} {γ : Fin 2 → ℝ}
    (hmVw0 : M.mVw ⟨0, ⟨1, by decide⟩⟩ ⟨0, ⟨0, by decide⟩⟩ = 1)
    (hmVw1 : M.mVw ⟨0, ⟨1, by decide⟩⟩ ⟨1, ⟨0, by decide⟩⟩ = 0)
    (hmVz : M.mVz ⟨0, ⟨1, by decide⟩⟩ ⟨0, ⟨0, by decide⟩⟩ = 10)
    (hmUz : M.mUz = 1) (hγ0_sq : (γ 0) ^ 2 = 1 / 12) :
    ¬ IsL2StableOp (strictlyCausalInterconnectedOp (errataUPartitionSubOps γ) 0 M) := by
  let RBad := strictlyCausalInterconnectedOp (errataUPartitionSubOps γ) 0 M
  let v01 : Σ k : Fin 2, Fin (![2, 1] k) := ⟨0, ⟨1, by decide⟩⟩
  let z00 : Σ k : Fin 2, Fin (![1, 2] k) := ⟨0, ⟨0, by decide⟩⟩
  let z10 : Σ k : Fin 2, Fin (![1, 2] k) := ⟨1, ⟨0, by decide⟩⟩
  let z11 : Σ k : Fin 2, Fin (![1, 2] k) := ⟨1, ⟨1, by decide⟩⟩
  let w0 : Σ k : Fin 2, Fin (![1, 1] k) := ⟨0, ⟨0, by decide⟩⟩
  let w1 : Σ k : Fin 2, Fin (![1, 1] k) := ⟨1, ⟨0, by decide⟩⟩
  have sum_r (f : (Σ k : Fin 2, Fin (![1, 2] k)) → ℝ) : (∑ q, f q) = f z00 + f z10 + f z11 := by
    rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h0 : (∑ b : Fin (![1, 2] 0), f ⟨0, b⟩) = f z00 := Fin.sum_univ_one fun b ↦ f ⟨0, b⟩
    have h1 : (∑ b : Fin (![1, 2] 1), f ⟨1, b⟩) = f z10 + f z11 := Fin.sum_univ_two fun b ↦ f ⟨1, b⟩
    rw [h0, h1, add_assoc]
  have sum_n (f : (Σ k : Fin 2, Fin (![1, 1] k)) → ℝ) : (∑ ℓ, f ℓ) = f w0 + f w1 := by
    rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h0 : (∑ a : Fin (![1, 1] 0), f ⟨0, a⟩) = f w0 := Fin.sum_univ_one fun a ↦ f ⟨0, a⟩
    have h1 : (∑ a : Fin (![1, 1] 1), f ⟨1, a⟩) = f w1 := Fin.sum_univ_one fun a ↦ f ⟨1, a⟩
    rw [h0, h1]
  let wImp : ℕ → EuclideanSpace ℝ (Σ i : Fin 2, Fin (![1, 1] i)) := fun t ↦
    match t with
    | 0 => WithLp.toLp 2 fun ℓ ↦ if ℓ.1 = 0 then 1 else 0
    | _ + 1 => 0
  have hwImp_mem : Memℓp wImp 2 := by
    rw [memℓp_two_iff_summable]
    refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
    cases t with
    | zero => exact absurd (Finset.mem_singleton_self 0) ht
    | succ t => simp [wImp]
  let a : ℕ → ℝ := fun t ↦ strictlyCausalStateTraj (errataUPartitionSubOps γ) 0 M wImp t 0 0
  have ha1 : a 1 = γ 0 := by
    have hz0 : (strictlyCausalLocalOut (errataUPartitionSubOps γ) 0 M wImp 0).ofLp = 0 := by
      ext ⟨i, b⟩; fin_cases i <;> fin_cases b <;> rfl
    have hv0 : (strictlyCausalLocalIn (errataUPartitionSubOps γ) 0 M wImp 0).ofLp v01 = 1 := by
      rw [strictlyCausalLocalIn_def, hz0]
      simp only [Matrix.mulVec_zero, zero_add, Matrix.mulVec, dotProduct, sum_n]
      rw [show v01 = ⟨0, ⟨1, by decide⟩⟩ from rfl, show w0 = ⟨0, ⟨0, by decide⟩⟩ from rfl,
        show w1 = ⟨1, ⟨0, by decide⟩⟩ from rfl, hmVw0, hmVw1]
      simp [wImp]
    change γ 0 * (strictlyCausalLocalIn (errataUPartitionSubOps γ) 0 M wImp 0).ofLp v01 = γ 0
    rw [hv0, mul_one]
  have ha_step (k : ℕ) : a (k + 2) = (10 * γ 0) * a (k + 1) := by
    have hv_k : (strictlyCausalLocalIn (errataUPartitionSubOps γ) 0 M wImp (k + 1)).ofLp v01 =
        10 * a (k + 1) := by
      rw [strictlyCausalLocalIn_def]
      have hw_zero : (wImp (k + 1)).ofLp = 0 := rfl
      have hz00 : (strictlyCausalLocalOut (errataUPartitionSubOps γ) 0 M wImp (k + 1)).ofLp z00 =
          a (k + 1) := rfl
      have hz10 : (strictlyCausalLocalOut (errataUPartitionSubOps γ) 0 M wImp (k + 1)).ofLp z10 =
          0 := rfl
      have hz11 : (strictlyCausalLocalOut (errataUPartitionSubOps γ) 0 M wImp (k + 1)).ofLp z11 =
          0 := rfl
      change (M.mVz *ᵥ (strictlyCausalLocalOut (errataUPartitionSubOps γ) 0 M wImp (k + 1)).ofLp +
        M.mVw *ᵥ (wImp (k + 1)).ofLp) v01 = 10 * a (k + 1)
      rw [hw_zero, Matrix.mulVec_zero, add_zero]
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_r, hz00, hz10, hz11, show v01 = ⟨0, ⟨1, by decide⟩⟩ from rfl,
        show z00 = ⟨0, ⟨0, by decide⟩⟩ from rfl, hmVz]
      ring
    change γ 0 * (strictlyCausalLocalIn (errataUPartitionSubOps γ) 0 M wImp (k + 1)).ofLp v01 = _
    rw [hv_k]; ring
  have ha_sq_ge (k : ℕ) : (1 / 12 : ℝ) ≤ (a (k + 1)) ^ 2 := by
    induction k with
    | zero => rw [ha1, hγ0_sq]
    | succ k ih => rw [ha_step k, mul_pow, mul_pow, hγ0_sq]; nlinarith
  have hout_ge (k : ℕ) : (1 / 12 : ℝ) ≤ ‖RBad wImp (k + 1)‖ ^ 2 := by
    let u00 : Σ i : Fin 2, Fin (![1, 2] i) := ⟨0, ⟨0, by decide⟩⟩
    have hcoord : (RBad wImp (k + 1)).ofLp u00 = a (k + 1) := by
      change (M.mUz *ᵥ
        (strictlyCausalLocalOut (errataUPartitionSubOps γ) 0 M wImp (k + 1)).ofLp) u00 = _
      rw [hmUz, Matrix.one_mulVec]; rfl
    refine (ha_sq_ge k).trans ?_
    rw [EuclideanSpace.real_norm_sq_eq, ← hcoord]
    exact Finset.single_le_sum (fun p _ ↦ sq_nonneg ((RBad wImp (k + 1)).ofLp p))
      (Finset.mem_univ u00)
  intro hStab; rw [isL2StableOp_def] at hStab
  have hsum : Summable fun t : ℕ ↦ ‖RBad wImp t‖ ^ 2 :=
    memℓp_two_iff_summable.mp (hStab.2 wImp hwImp_mem)
  let S : ℝ := ∑' t : ℕ, ‖RBad wImp t‖ ^ 2
  obtain ⟨K, hK⟩ := exists_nat_gt (12 * S)
  have hK_le : (K : ℝ) * (1 / 12 : ℝ) ≤ S :=
    calc (K : ℝ) * (1 / 12 : ℝ) = ∑ _ ∈ Finset.range K, (1 / 12 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range K, ‖RBad wImp (k + 1)‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hout_ge k
      _ ≤ ∑ t ∈ Finset.range (K + 1), ‖RBad wImp t‖ ^ 2 := by
          rw [Finset.sum_range_succ']; linarith [sq_nonneg ‖RBad wImp 0‖]
      _ ≤ S := hsum.sum_le_tsum (Finset.range (K + 1)) fun _ _ ↦ sq_nonneg _
  linarith

/-- **Operator-level counterexample for partitioning by control-output indices**: on the `N = 2`
network with `nDim = ![1, 1]`, `mDim = ![1, 2]`, `qDim = ![2, 1]`, `rDim = ![1, 2]`, `γ_R = 1`, and
`b = 0`, there exist genuine strictly causal dissipative `SubOperator`s satisfying all standing
assumptions whose interconnected operator `RBad` under the `mDim`-partitioned gains `γ_u` fails to
be $\mathcal{L}_2$-stable (`¬ IsL2StableOp RBad` on a finite-support impulse input), whereas
evaluating the same dissipative family at `etaGain M 1 0` yields an $\mathcal{L}_2$-stable
operator with global $\mathcal{L}_2$-gain at most `1`. -/
theorem errata_operator_not_l2Stable_u_partition :
    let nDim : Fin 2 → ℕ := ![1, 1]
    let mDim : Fin 2 → ℕ := ![1, 2]
    let qDim : Fin 2 → ℕ := ![2, 1]
    let rDim : Fin 2 → ℕ := ![1, 2]
    let M : InterconnectionMatrices nDim mDim qDim rDim :=
      { mVz := Matrix.of fun p q ↦
          if q.1 = 0 ∧ q.2.1 = 0 then
            if p.1 = 0 ∧ p.2.1 = 0 then 1 else if p.1 = 0 ∧ p.2.1 = 1 then 10 else 0
          else 0
        mVw := Matrix.of fun p ℓ ↦
          if ℓ.1 = 0 then
            if p.1 = 0 ∧ p.2.1 = 1 then 1 else 0
          else
            if p.1 = 1 ∧ p.2.1 = 0 then 1 else 0
        mUz := 1 }
    let uSubOpIndices : Fin 2 → Finset (Σ k : Fin 2, Fin (qDim k)) := fun i ↦
      Finset.univ.filter fun p ↦ ((blockFinEquiv mDim).symm (blockFinEquiv qDim p)).1 = i
    let uActive : Fin 2 → Finset (Σ k : Fin 2, Fin (qDim k)) := fun i ↦
      (uSubOpIndices i).filter fun k ↦ (M.mVw *ᵥ 1) k = 1
    let uInactive : Fin 2 → Finset (Σ k : Fin 2, Fin (qDim k)) := fun i ↦
      (uSubOpIndices i).filter fun k ↦ (M.mVw *ᵥ 1) k = 0
    let γ_u : Fin 2 → ℝ := fun i ↦
      if (uActive i).Nonempty then
        let bound1 := (1 : ℝ) ^ 2 /
          (((uActive i).fold max 0 fun j ↦ ∑ k, |M.mVz j k|) * (1 : ℝ) ^ 2 + 1)
        let rinact := (uInactive i).fold max 0 fun j ↦ ∑ k, |M.mVz j k|
        if rinact = 0 then Real.sqrt (bound1 / alphaWeight M 0 i)
        else Real.sqrt (min bound1 (1 / rinact) / alphaWeight M 0 i)
      else
        Real.sqrt (1 / (alphaWeight M 0 i *
          ((uInactive i).fold max 0 fun j ↦ ∑ k, |M.mVz j k|)))
    ∃ (subOpsFam : ∀ i : Fin 2, ℝ →
        SubOperator (Fin 1 → ℝ) (EuclideanSpace ℝ (Fin (qDim i)))
          (EuclideanSpace ℝ (Fin (rDim i))))
      (storage : Fin 2 → (Fin 1 → ℝ) → ℝ),
      let RBad := strictlyCausalInterconnectedOp (fun i ↦ subOpsFam i (γ_u i)) 0 M
      let RGood := strictlyCausalInterconnectedOp (fun i ↦ subOpsFam i (etaGain M 1 0 i)) 0 M
      (∀ i, nDim i ≤ qDim i) ∧
      (∀ i, mDim i ≤ rDim i) ∧
      SatisfiesInputRouting M.mVw ∧
      SatisfiesOutputOrtho M.mUz ∧
      (∀ i γ_i, HasStrictlyCausalReadout (subOpsFam i γ_i)) ∧
      (∀ i γ_i, IsDissipativeSubOp (subOpsFam i γ_i) γ_i (storage i)) ∧
      IsInterconnectionRealization (fun i ↦ subOpsFam i (γ_u i)) 0 M RBad ∧
      ¬ SatisfiesInterconnectionLMI M (alphaWeight M 0) γ_u 1 ∧
      ¬ IsL2StableOp RBad ∧
      IsL2StableOp RGood ∧
      HasL2GainLE RGood 1 := by
  intro nDim mDim qDim rDim M uSubOpIndices uActive uInactive γ_u
  obtain ⟨hnq, hmr, _, _, h_vw, h_uz, hnotLMI, hgoodLMI⟩ := errata_lmi_fails_u_index_partition
  refine ⟨fun i γ_i ↦ errataUPartitionSubOps (fun _ ↦ γ_i) i, errataUPartitionStorage, ?_⟩
  dsimp only
  have hSubEq : ∀ γ : Fin 2 → ℝ,
      (fun i ↦ errataUPartitionSubOps (fun _ ↦ γ i) i) = errataUPartitionSubOps γ := by
    intro γ; funext i; fin_cases i <;> rfl
  let RBad := strictlyCausalInterconnectedOp (errataUPartitionSubOps γ_u) 0 M
  let RGood := strictlyCausalInterconnectedOp (errataUPartitionSubOps (etaGain M 1 0)) 0 M
  have hRealBad : IsInterconnectionRealization (errataUPartitionSubOps γ_u) 0 M RBad :=
    isInterconnectionRealization_strictlyCausalInterconnectedOp _ 0 M
      (hasStrictlyCausalReadout_errataUPartition γ_u)
  have hRealGood : IsInterconnectionRealization (errataUPartitionSubOps (etaGain M 1 0)) 0 M
      RGood :=
    isInterconnectionRealization_strictlyCausalInterconnectedOp _ 0 M
      (hasStrictlyCausalReadout_errataUPartition (etaGain M 1 0))
  have hGainGood : HasL2GainLE RGood 1 :=
    interconnection_hasL2GainLE (isDissipativeSubOp_errataUPartition (etaGain M 1 0)) hRealGood
      (alphaWeight_nonneg M 0) hgoodLMI (fun i ↦ by fin_cases i <;> simp [errataUPartitionStorage])
  simp_rw [hSubEq]
  refine ⟨hnq, hmr, h_vw, h_uz,
    fun i γ_i ↦ hasStrictlyCausalReadout_errataUPartition (fun _ ↦ γ_i) i,
    fun i γ_i ↦ isDissipativeSubOp_errataUPartition (fun _ ↦ γ_i) i,
    hRealBad, hnotLMI, ?_, hGainGood.isL2StableOp, hGainGood⟩
  let v00 : Σ k : Fin 2, Fin (qDim k) := ⟨0, ⟨0, by decide⟩⟩
  let v01 : Σ k : Fin 2, Fin (qDim k) := ⟨0, ⟨1, by decide⟩⟩
  let v10 : Σ k : Fin 2, Fin (qDim k) := ⟨1, ⟨0, by decide⟩⟩
  let z00 : Σ k : Fin 2, Fin (rDim k) := ⟨0, ⟨0, by decide⟩⟩
  let z10 : Σ k : Fin 2, Fin (rDim k) := ⟨1, ⟨0, by decide⟩⟩
  let z11 : Σ k : Fin 2, Fin (rDim k) := ⟨1, ⟨1, by decide⟩⟩
  let w0 : Σ k : Fin 2, Fin (nDim k) := ⟨0, ⟨0, by decide⟩⟩
  let w1 : Σ k : Fin 2, Fin (nDim k) := ⟨1, ⟨0, by decide⟩⟩
  have sum_q : ∀ f : (Σ k : Fin 2, Fin (qDim k)) → ℝ, (∑ p, f p) = f v00 + f v01 + f v10 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h0 : (∑ a : Fin (qDim 0), f ⟨0, a⟩) = f v00 + f v01 := Fin.sum_univ_two fun a ↦ f ⟨0, a⟩
    have h1 : (∑ a : Fin (qDim 1), f ⟨1, a⟩) = f v10 := Fin.sum_univ_one fun a ↦ f ⟨1, a⟩
    rw [h0, h1, add_assoc]
  have sum_r : ∀ f : (Σ k : Fin 2, Fin (rDim k)) → ℝ, (∑ q, f q) = f z00 + f z10 + f z11 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h0 : (∑ b : Fin (rDim 0), f ⟨0, b⟩) = f z00 := Fin.sum_univ_one fun b ↦ f ⟨0, b⟩
    have h1 : (∑ b : Fin (rDim 1), f ⟨1, b⟩) = f z10 + f z11 := Fin.sum_univ_two fun b ↦ f ⟨1, b⟩
    rw [h0, h1, add_assoc]
  have sum_n : ∀ f : (Σ k : Fin 2, Fin (nDim k)) → ℝ, (∑ ℓ, f ℓ) = f w0 + f w1 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h0 : (∑ a : Fin (nDim 0), f ⟨0, a⟩) = f w0 := Fin.sum_univ_one fun a ↦ f ⟨0, a⟩
    have h1 : (∑ a : Fin (nDim 1), f ⟨1, a⟩) = f w1 := Fin.sum_univ_one fun a ↦ f ⟨1, a⟩
    rw [h0, h1]
  have hMvw1_00 : (M.mVw *ᵥ 1) v00 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, sum_n]; simp [M, v00, w0, w1]
  have huSub0 : uSubOpIndices 0 = {v00} := by
    ext ⟨ip, ap⟩
    simp only [uSubOpIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hval := congr_arg Fin.val
        (Equiv.apply_symm_apply (blockFinEquiv mDim) (blockFinEquiv qDim ⟨ip, ap⟩))
      rcases u : (blockFinEquiv mDim).symm (blockFinEquiv qDim ⟨ip, ap⟩) with ⟨iu, au⟩
      rw [u] at h hval; dsimp at h; subst h
      have hau : au.1 = 0 := by have := au.2; simp [mDim] at this; omega
      rw [val_blockFinEquiv_apply, val_blockFinEquiv_apply] at hval
      fin_cases ip <;> fin_cases ap <;> simp [mDim, qDim, hau, v00] at hval ⊢
    · intro hp; rw [hp]
      have h0 : blockFinEquiv qDim v00 = blockFinEquiv mDim ⟨0, ⟨0, by decide⟩⟩ := by
        ext; simp [v00, val_blockFinEquiv_apply]
      rw [h0, Equiv.symm_apply_apply]
  have huAct0 : uActive 0 = ∅ := by
    ext p; simp only [uActive, Finset.mem_filter, huSub0, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro rfl; rw [hMvw1_00]; norm_num
  have huInact0 : uInactive 0 = {v00} := by
    ext p; simp only [uInactive, Finset.mem_filter, huSub0, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro rfl; exact hMvw1_00
  have hγu0_sq : (γ_u 0) ^ 2 = 1 / 12 := by
    have hnot : ¬ (uActive 0).Nonempty := by simp [huAct0]
    have hrow00 : (∑ k : Σ i : Fin 2, Fin (rDim i), |M.mVz v00 k|) = 1 := by
      rw [sum_r]; simp [M, v00, z00, z10, z11]
    have hfold : ((uInactive 0).fold max 0 fun j ↦ ∑ k, |M.mVz j k|) = 1 := by
      rw [huInact0, Finset.fold_singleton, hrow00]; norm_num
    have hsubz0 : subOpOutputIndices rDim 0 = {z00} := by
      ext ⟨ik, ak⟩; simp only [mem_subOpOutputIndices, Finset.mem_singleton]
      fin_cases ik
      · fin_cases ak; simp [z00]
      · exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases congr_arg Sigma.fst h)⟩
    have hmaxOut : maxOutputDiag M.mUz 0 = 1 := by
      rw [maxOutputDiag_def, hsubz0, Finset.fold_singleton]; simp [M]
    have hcol00 : (∑ k : Σ i : Fin 2, Fin (qDim i), |M.mVz k z00|) = 11 := by
      rw [sum_q]; simp [M, v00, v01, v10, z00]; norm_num
    have hmaxCol : maxColSumZ M.mVz 0 = 11 := by
      rw [maxColSumZ_def, hsubz0, Finset.fold_singleton, hcol00]; norm_num
    have hα0 : alphaWeight M 0 0 = 12 := by rw [alphaWeight_def, hmaxOut, hmaxCol]; norm_num
    simp only [γ_u, hnot, ↓reduceIte, hfold, hα0, mul_one]
    exact Real.sq_sqrt (by positivity)
  exact not_isL2StableOp_errataUPartition rfl rfl rfl rfl hγu0_sq

private def errataDelaySubOp (γ₀ : ℝ) :
    SubOperator (Fin 1 → ℝ) (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) where
  step _ v := fun _ ↦ γ₀ * v 0
  readout ξ _ := WithLp.toLp 2 ![0, ξ 0]

private def errataDelayFamily (γ₀ : ℝ) :
    ∀ i : Fin 1, SubOperator (Fin 1 → ℝ)
      (EuclideanSpace ℝ (Fin (![1] i))) (EuclideanSpace ℝ (Fin (![2] i)))
  | ⟨0, _⟩ => errataDelaySubOp γ₀

private lemma isDissipativeSubOp_errataDelaySubOp (γ₀ : ℝ) :
    IsDissipativeSubOp (errataDelaySubOp γ₀) γ₀ (fun ξ ↦ (ξ 0) ^ 2) := by
  rw [isDissipativeSubOp_def]
  refine ⟨fun ξ ↦ sq_nonneg (ξ 0), fun ξ v ↦ ?_⟩
  rw [supplyRateL2_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [errataDelaySubOp, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linarith

private lemma isDissipativeSubOp_errataDelayFamily (γ : Fin 1 → ℝ) (i : Fin 1) :
    IsDissipativeSubOp (errataDelayFamily (γ i) i) (γ i) (fun ξ ↦ (ξ 0) ^ 2) := by
  fin_cases i; exact isDissipativeSubOp_errataDelaySubOp (γ 0)

private lemma hasStrictlyCausalReadout_errataDelayFamily (γ : Fin 1 → ℝ) (i : Fin 1) :
    HasStrictlyCausalReadout (errataDelayFamily (γ i) i) := by
  fin_cases i; exact fun _ _ _ ↦ rfl

/-- **Operator-level counterexample for unmaximized output weight $H = M_{uz}^\top M_{uz}$**: on
the `N = 1` network with `nDim = ![1]`, `mDim = ![1]`, `qDim = ![1]`, `rDim = ![2]`, `M.mVz = 0`,
`M.mVw = 1`, `M.mUz` having row `[0, 2]` ($H = \mathrm{diag}(0, 4)$), `γ_R = 1`, and `b = 0`, using
constant `1` instead of `maxOutputDiag M.mUz 0 = 4` in the storage weight yields local gain `γ = 1`
for which a genuine strictly causal dissipative `SubOperator` violates the prescribed global
$\mathcal{L}_2$-gain bound `1` (`¬ HasL2GainLE RBad 1`, producing output energy `4` on unit input
energy `1`), whereas `etaGain M 1 0` guarantees `HasL2GainLE RGood 1`. -/
theorem errata_operator_exceeds_gain_unmaximized_h :
    let nDim : Fin 1 → ℕ := ![1]
    let mDim : Fin 1 → ℕ := ![1]
    let qDim : Fin 1 → ℕ := ![1]
    let rDim : Fin 1 → ℕ := ![2]
    let M : InterconnectionMatrices nDim mDim qDim rDim :=
      { mVz := 0
        mVw := 1
        mUz := Matrix.of fun _ q ↦ if q.2.1 = 0 then 0 else 2 }
    let αUnmax : Fin 1 → ℝ := fun i ↦ 1 + maxColSumZ M.mVz i + (0 : ℝ) ^ 2
    let γUnmax : Fin 1 → ℝ := fun _ ↦ 1
    ∃ (subOpsFam : ∀ i : Fin 1, ℝ →
        SubOperator (Fin 1 → ℝ) (EuclideanSpace ℝ (Fin (qDim i)))
          (EuclideanSpace ℝ (Fin (rDim i))))
      (storage : Fin 1 → (Fin 1 → ℝ) → ℝ),
      let RBad := strictlyCausalInterconnectedOp (fun i ↦ subOpsFam i (γUnmax i)) 0 M
      let RGood := strictlyCausalInterconnectedOp (fun i ↦ subOpsFam i (etaGain M 1 0 i)) 0 M
      (∀ i, nDim i ≤ qDim i) ∧
      (∀ i, mDim i ≤ rDim i) ∧
      SatisfiesInputRouting M.mVw ∧
      SatisfiesOutputOrtho M.mUz ∧
      (∀ i γ_i, HasStrictlyCausalReadout (subOpsFam i γ_i)) ∧
      (∀ i γ_i, IsDissipativeSubOp (subOpsFam i γ_i) γ_i (storage i)) ∧
      (∀ i, storage i 0 = 0) ∧
      IsInterconnectionRealization (fun i ↦ subOpsFam i (γUnmax i)) 0 M RBad ∧
      ¬ SatisfiesInterconnectionLMI M αUnmax γUnmax 1 ∧
      ¬ HasL2GainLE RBad 1 ∧
      HasL2GainLE RGood 1 := by
  intro nDim mDim qDim rDim M αUnmax γUnmax
  obtain ⟨hnq, hmr, h_vw, _, h_uz, hnotLMI_all, _, hgoodLMI⟩ := errata_lmi_fails_unmaximized_h
  refine ⟨fun i γ_i ↦ errataDelayFamily γ_i i, fun _ ξ ↦ (ξ 0) ^ 2, ?_⟩
  dsimp only
  let subBad := fun i : Fin 1 ↦ errataDelayFamily (γUnmax i) i
  let subGood := fun i : Fin 1 ↦ errataDelayFamily (etaGain M 1 0 i) i
  let RBad := strictlyCausalInterconnectedOp subBad 0 M
  let RGood := strictlyCausalInterconnectedOp subGood 0 M
  have hRealBad : IsInterconnectionRealization subBad 0 M RBad :=
    isInterconnectionRealization_strictlyCausalInterconnectedOp _ 0 M
      (hasStrictlyCausalReadout_errataDelayFamily γUnmax)
  have hRealGood : IsInterconnectionRealization subGood 0 M RGood :=
    isInterconnectionRealization_strictlyCausalInterconnectedOp _ 0 M
      (hasStrictlyCausalReadout_errataDelayFamily (etaGain M 1 0))
  have hGainGood : HasL2GainLE RGood 1 :=
    interconnection_hasL2GainLE (isDissipativeSubOp_errataDelayFamily (etaGain M 1 0)) hRealGood
      (alphaWeight_nonneg M 0) hgoodLMI (fun _ ↦ by norm_num)
  refine ⟨hnq, hmr, h_vw, h_uz,
    fun i γ_i ↦ hasStrictlyCausalReadout_errataDelayFamily (fun _ ↦ γ_i) i,
    fun i γ_i ↦ isDissipativeSubOp_errataDelayFamily (fun _ ↦ γ_i) i,
    fun _ ↦ by norm_num, hRealBad, hnotLMI_all γUnmax, ?_, hGainGood⟩
  intro hGainBad
  rw [hasL2GainLE_def] at hGainBad
  let v0 : Σ i : Fin 1, Fin (qDim i) := ⟨0, ⟨0, by decide⟩⟩
  let z0 : Σ i : Fin 1, Fin (rDim i) := ⟨0, ⟨0, by decide⟩⟩
  let z1 : Σ i : Fin 1, Fin (rDim i) := ⟨0, ⟨1, by decide⟩⟩
  let u0 : Σ i : Fin 1, Fin (mDim i) := ⟨0, ⟨0, by decide⟩⟩
  let w0 : Σ i : Fin 1, Fin (nDim i) := ⟨0, ⟨0, by decide⟩⟩
  have sum_m : ∀ f : (Σ k : Fin 1, Fin (mDim k)) → ℝ, (∑ p, f p) = f u0 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_one]
    exact Fin.sum_univ_one fun a ↦ f ⟨0, a⟩
  have sum_r : ∀ f : (Σ k : Fin 1, Fin (rDim k)) → ℝ, (∑ q, f q) = f z0 + f z1 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_one]
    exact Fin.sum_univ_two fun b ↦ f ⟨0, b⟩
  have sum_n : ∀ f : (Σ k : Fin 1, Fin (nDim k)) → ℝ, (∑ ℓ, f ℓ) = f w0 := by
    intro f; rw [Fintype.sum_sigma, Fin.sum_univ_one]
    exact Fin.sum_univ_one fun a ↦ f ⟨0, a⟩
  let wImp : ℕ → EuclideanSpace ℝ (Σ i : Fin 1, Fin (nDim i)) := fun t ↦
    match t with
    | 0 => WithLp.toLp 2 fun _ ↦ 1
    | _ + 1 => 0
  have hbound := hGainBad.2 wImp 1
  have hw0 : ‖wImp 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_n]; simp [wImp, w0]
  have hw1 : ‖wImp 1‖ ^ 2 = 0 := by simp [wImp]
  have hst1 : strictlyCausalStateTraj subBad 0 M wImp 1 0 0 = 1 := by
    have hz0 : (strictlyCausalLocalOut subBad 0 M wImp 0).ofLp = 0 := by
      ext ⟨i, b⟩; fin_cases i; fin_cases b <;> rfl
    have hv0 : (strictlyCausalLocalIn subBad 0 M wImp 0).ofLp v0 = 1 := by
      rw [strictlyCausalLocalIn_def, hz0]
      simp only [Matrix.mulVec_zero, zero_add, Matrix.mulVec, dotProduct, sum_n]
      simp [M, wImp, v0, w0]
    change 1 * (strictlyCausalLocalIn subBad 0 M wImp 0).ofLp v0 = 1
    rw [hv0, one_mul]
  have hu1 : (RBad wImp 1).ofLp u0 = 2 := by
    change (M.mUz *ᵥ (strictlyCausalLocalOut subBad 0 M wImp 1).ofLp) u0 = 2
    have hz10 : (strictlyCausalLocalOut subBad 0 M wImp 1).ofLp z0 = 0 := rfl
    have hz11 : (strictlyCausalLocalOut subBad 0 M wImp 1).ofLp z1 =
        strictlyCausalStateTraj subBad 0 M wImp 1 0 0 := rfl
    simp only [Matrix.mulVec, dotProduct, sum_r, hz10, hz11, hst1]
    simp [M, u0, z0, z1]
  have hnorm_u1 : ‖RBad wImp 1‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_m, hu1]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    hw0, hw1, hnorm_u1] at hbound
  linarith [sq_nonneg ‖RBad wImp 0‖]

end OperatorCounterexamples

end Papers.arxiv_2404_02820
