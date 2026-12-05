module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Optimal Sensor and Actuator Selection for Factored Markov Decision Processes:
   Complexity, Approximability and Algorithms", arXiv:2407.07310 (v3),
   https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_07310.ComplexityFramework
public import Papers.arxiv_2407_07310.MDPVertexGadget

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Three-Layer Set Cover Reductions for Factored MDP Sensor and Actuator Selection

Formalizes the three-layer `SetCover` reductions to `fMDP-SS`, `POMDP-SS`, and `fMDP-AS` for
`arXiv:2407.07310v3`:

1. **Semantic 3-Layer Factored MDPs (`reductionFactoredMDP`, `reductionActuatorFactoredMDP`)**:
   $N = m + n + L_3$ four-state gadget coordinates with bitwise masked-OR Layer-2 rewards,
   conjunctive Layer-3 rewards, and both layered-cost and uniform-cost `SensorSelectionProblem`
   (with uniform initial belief `halfAB` per coordinate) and `ActuatorSelectionProblem` (with
   deterministic initial state $s_0 = A$ across all coordinates, `Section 2.2` line 217 and
   `Appendix B.2` lines 586, 603–609) instantiations.
2. **Compact Polynomial-Time Reductions & Semantic Equivalence**: polynomial-time computable
   `SetCoverDecisionInstance → CompactSensorInstance` and `CompactActuatorInstance` reductions
   (factoring shared dynamics via `mkReductionCompactDynamics`, covering both 3-layer
   $L_3 = 2(k+n+1)n^d$ and compact $N = m + n + 1$ scaled-Layer-3 variants) and exact
   componentwise preservation of the underlying factored MDP components
   (`mkReductionCompactMDP_equiv`, `mkReductionCompactActuator_equiv`).

## Main declarations

* `Papers.arxiv_2407_07310.reductionFactoredMDP`,
  `reductionActuatorFactoredMDP`,
  `reductionSensorProblem`, `reductionUniformSensorProblem`,
  `reductionActuatorProblem`, `reductionUniformActuatorProblem`
* `Papers.arxiv_2407_07310.mkReductionCompactDynamics`,
  `mkReductionCompactMDP`, `mkReductionCompactSensor`, `mkReductionCompactActuator`
* `Papers.arxiv_2407_07310.setCoverToCompactSensor3Layer`,
  `setCoverToCompactSensor3LayerUniform`, `setCoverToCompactSensorScaled`
* `Papers.arxiv_2407_07310.setCoverToCompactActuator3Layer`,
  `setCoverToCompactActuator3LayerUniform`, `setCoverToCompactActuatorScaled`
* `Papers.arxiv_2407_07310.computableInPolyTime_setCoverToCompactSensor3Layer`,
  `computableInPolyTime_setCoverToCompactActuator3Layer`
* `Papers.arxiv_2407_07310.mkReductionCompactMDP_equiv`,
  `Papers.arxiv_2407_07310.mkReductionCompactActuator_equiv`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1 and Appendix B.2,
  lines 321–376 and 583–609, `Figure 3` / `fmdp_setcover.pdf`, `Equation (3)`), with
  deterministic initial state $s_0 = A$ (`Section 2.2`, line 217; `Appendix B.2`, line 586) for
  `fMDP-AS`.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2407_07310
open scoped BigOperators ENNReal NNReal
open Computability

/-! ### Section 1: Semantic 3-Layer SetCover Factored MDP and Selection Problems -/

/-- Total number of state and action coordinates $N = m + n + L_3$ in the 3-layer reduction. -/
@[expose] def reductionNumVars (H : SetCoverInstance) (L₃ : ℕ) : ℕ := H.numSets + H.numElems + L₃
@[grind =] lemma reductionNumVars_def (H : SetCoverInstance) (L₃ : ℕ) :
    reductionNumVars H L₃ = H.numSets + H.numElems + L₃ := rfl

/-- Layer-1 coordinate index $j \in \{0, \dots, m - 1\}$ corresponding to subset $S_j$. -/
@[expose] def layer1Idx (H : SetCoverInstance) (L₃ : ℕ) (j : Fin H.numSets) :
    Fin (reductionNumVars H L₃) :=
  ⟨j.1, by dsimp [reductionNumVars]; omega⟩
/-- Layer-2 coordinate index $m + v$ corresponding to universe element $u_v$. -/
@[expose] def layer2Idx (H : SetCoverInstance) (L₃ : ℕ) (v : Fin H.numElems) :
    Fin (reductionNumVars H L₃) :=
  ⟨H.numSets + v.1, by dsimp [reductionNumVars]; omega⟩
/-- Layer-3 coordinate index $m + n + \ell$ for copy $\ell \in \{0, \dots, L_3-1\}$. -/
@[expose] def layer3Idx (H : SetCoverInstance) (L₃ : ℕ) (ℓ : Fin L₃) :
    Fin (reductionNumVars H L₃) :=
  ⟨H.numSets + H.numElems + ℓ.1, by dsimp [reductionNumVars]; omega⟩

@[simp] lemma layer1Idx_val (H : SetCoverInstance) (L₃ : ℕ) (j : Fin H.numSets) :
    (layer1Idx H L₃ j).1 = j.1 := rfl
@[simp] lemma layer2Idx_val (H : SetCoverInstance) (L₃ : ℕ) (v : Fin H.numElems) :
    (layer2Idx H L₃ v).1 = H.numSets + v.1 := rfl
@[simp] lemma layer3Idx_val (H : SetCoverInstance) (L₃ : ℕ) (ℓ : Fin L₃) :
    (layer3Idx H L₃ ℓ).1 = H.numSets + H.numElems + ℓ.1 := rfl

/-- Embedding of Layer-1 indices `Fin H.numSets` into `Fin (reductionNumVars H L₃)`. -/
@[expose] def layer1Emb (H : SetCoverInstance) (L₃ : ℕ) :
    Fin H.numSets ↪ Fin (reductionNumVars H L₃) where
  toFun := layer1Idx H L₃
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)
/-- Embedding of Layer-2 indices `Fin H.numElems` into `Fin (reductionNumVars H L₃)`. -/
@[expose] def layer2Emb (H : SetCoverInstance) (L₃ : ℕ) :
    Fin H.numElems ↪ Fin (reductionNumVars H L₃) where
  toFun := layer2Idx H L₃
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
/-- Embedding of Layer-3 indices `Fin L₃` into `Fin (reductionNumVars H L₃)`. -/
@[expose] def layer3Emb (H : SetCoverInstance) (L₃ : ℕ) :
    Fin L₃ ↪ Fin (reductionNumVars H L₃) where
  toFun := layer3Idx H L₃
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

lemma layer1Emb_apply (H : SetCoverInstance) (L₃ : ℕ) (j : Fin H.numSets) :
    layer1Emb H L₃ j = layer1Idx H L₃ j := rfl
lemma layer2Emb_apply (H : SetCoverInstance) (L₃ : ℕ) (v : Fin H.numElems) :
    layer2Emb H L₃ v = layer2Idx H L₃ v := rfl
lemma layer3Emb_apply (H : SetCoverInstance) (L₃ : ℕ) (ℓ : Fin L₃) :
    layer3Emb H L₃ ℓ = layer3Idx H L₃ ℓ := rfl

lemma layer1Idx_ne_layer2Idx (H : SetCoverInstance) (L₃ : ℕ) (j : Fin H.numSets)
    (v : Fin H.numElems) : layer1Idx H L₃ j ≠ layer2Idx H L₃ v := fun h ↦ by
  have := congrArg Fin.val h; dsimp at this; omega
lemma layer1Idx_ne_layer3Idx (H : SetCoverInstance) (L₃ : ℕ) (j : Fin H.numSets) (ℓ : Fin L₃) :
    layer1Idx H L₃ j ≠ layer3Idx H L₃ ℓ := fun h ↦ by
  have := congrArg Fin.val h; dsimp at this; omega
lemma layer2Idx_ne_layer3Idx (H : SetCoverInstance) (L₃ : ℕ) (v : Fin H.numElems) (ℓ : Fin L₃) :
    layer2Idx H L₃ v ≠ layer3Idx H L₃ ℓ := fun h ↦ by
  have := congrArg Fin.val h; dsimp at this; omega

/-- Equivalence partitioning `Fin (reductionNumVars H L₃)` into Layers 1, 2, and 3. -/
@[expose] def reductionCoordEquiv (H : SetCoverInstance) (L₃ : ℕ) :
    Fin H.numSets ⊕ Fin H.numElems ⊕ Fin L₃ ≃ Fin (reductionNumVars H L₃) where
  toFun
    | .inl j => layer1Idx H L₃ j
    | .inr (.inl v) => layer2Idx H L₃ v
    | .inr (.inr ℓ) => layer3Idx H L₃ ℓ
  invFun i :=
    if h1 : i.1 < H.numSets then .inl ⟨i.1, h1⟩
    else if h2 : i.1 < H.numSets + H.numElems then .inr (.inl ⟨i.1 - H.numSets, by omega⟩)
    else .inr (.inr ⟨i.1 - (H.numSets + H.numElems), by
      have := i.2; dsimp [reductionNumVars] at this; omega⟩)
  left_inv x := by
    rcases x with j | v | ℓ
    · simp [j.2]
    · simp [show ¬(H.numSets + v.1 < H.numSets) by omega,
        show H.numSets + v.1 < H.numSets + H.numElems by omega]
    · simp [show ¬(H.numSets + H.numElems + ℓ.1 < H.numSets) by omega,
        show ¬(H.numSets + H.numElems + ℓ.1 < H.numSets + H.numElems) by omega]
  right_inv i := by dsimp only; split_ifs <;> apply Fin.ext <;> dsimp <;> omega

lemma sum_reductionCoord {M : Type*} [AddCommMonoid M] (H : SetCoverInstance) (L₃ : ℕ)
    (f : Fin (reductionNumVars H L₃) → M) :
    (∑ i : Fin (reductionNumVars H L₃), f i) =
      (∑ j : Fin H.numSets, f (layer1Idx H L₃ j)) +
        (∑ v : Fin H.numElems, f (layer2Idx H L₃ v)) + ∑ ℓ : Fin L₃, f (layer3Idx H L₃ ℓ) := by
  rw [← (reductionCoordEquiv H L₃).sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    add_assoc]; rfl

/-- Subset indices $j \in \{0, \dots, m - 1\}$ whose set $S_j$ contains element $v$. -/
@[expose] def coveringSets (H : SetCoverInstance) (v : Fin H.numElems) : Finset (Fin H.numSets) :=
  Finset.univ.filter fun j ↦ v ∈ H.sets j
@[simp, grind =] lemma mem_coveringSets_iff {H : SetCoverInstance} {v : Fin H.numElems}
    {j : Fin H.numSets} : j ∈ coveringSets H v ↔ v ∈ H.sets j := by simp [coveringSets]

/-- Masked 4-bit state $\tilde{s}_{m+v} = (\bigvee_{j : v \in S_j} s_j) \wedge (0010)$ for Layer 2.
-/
@[expose] def tildeBits (H : SetCoverInstance) (L₃ : ℕ)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) (v : Fin H.numElems) : Fin 4 → Bool :=
  maskedOrC (coveringSets H v) fun j ↦ s (layer1Idx H L₃ j)

@[grind =] lemma tildeBits_eq_fourBitC_iff (H : SetCoverInstance) (L₃ : ℕ)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) (v : Fin H.numElems) :
    tildeBits H L₃ s v = fourBitC ↔ ∃ j : Fin H.numSets, v ∈ H.sets j ∧ s (layer1Idx H L₃ j) = .C :=
  by simp [tildeBits]

/-- Layer-2 coordinate reward: `R` if $\tilde{s}_{m+v} = 0010$, else `0`. -/
@[expose] def reductionLayer2Reward (H : SetCoverInstance) (L₃ : ℕ) (R : ℝ)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) (v : Fin H.numElems) : ℝ :=
  if tildeBits H L₃ s v = fourBitC then R else 0

lemma reductionLayer2Reward_eq_ite (H : SetCoverInstance) (L₃ : ℕ) (R : ℝ)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) (v : Fin H.numElems) :
    reductionLayer2Reward H L₃ R s v =
      if (∃ j : Fin H.numSets, v ∈ H.sets j ∧ s (layer1Idx H L₃ j) = .C) then R else 0 := by
  classical simp [reductionLayer2Reward, tildeBits_eq_fourBitC_iff]

/-- Layer-3 coordinate reward: `w₃` if every $\tilde{s}_{m+v} = 0010$, else `0`. -/
@[expose] def reductionLayer3Reward (H : SetCoverInstance) (L₃ : ℕ) (w₃ : ℝ)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) : ℝ :=
  if (∀ v : Fin H.numElems, tildeBits H L₃ s v = fourBitC) then w₃ else 0

lemma reductionLayer3Reward_eq_ite (H : SetCoverInstance) (L₃ : ℕ) (w₃ : ℝ)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex) :
    reductionLayer3Reward H L₃ w₃ s =
      if (∀ v : Fin H.numElems, ∃ j : Fin H.numSets, v ∈ H.sets j ∧ s (layer1Idx H L₃ j) = .C)
      then w₃ else 0 := by
  classical simp [reductionLayer3Reward, tildeBits_eq_fourBitC_iff]

lemma reductionLayer3Reward_eq_bitwiseAnd (H : SetCoverInstance) (hne : 1 ≤ H.numElems) (L₃ : ℕ)
    (w₃ : ℝ) (s : Fin (reductionNumVars H L₃) → GadgetVertex) :
    reductionLayer3Reward H L₃ w₃ s =
      if fourBitFinsetAnd Finset.univ (tildeBits H L₃ s) = fourBitC then w₃ else 0 := by
  classical
  have hiff : fourBitFinsetAnd Finset.univ (tildeBits H L₃ s) = fourBitC ↔
      ∀ v : Fin H.numElems, tildeBits H L₃ s v = fourBitC :=
    (finsetAnd_maskedOrC_eq_fourBitC_iff (Finset.univ : Finset (Fin H.numElems))
      ⟨⟨0, hne⟩, Finset.mem_univ _⟩ (coveringSets H) (fun j ↦ s (layer1Idx H L₃ j))).trans
      (by simp [tildeBits])
  simp only [reductionLayer3Reward, hiff]

/-- Total additive factored reward $\sum_{i=1}^N \mathcal{R}_i(\mathbf{s}, \mathbf{a})$. -/
@[expose] def reductionReward (H : SetCoverInstance) (L₃ : ℕ) (R δ w₃ : ℝ)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex)
    (a : Fin (reductionNumVars H L₃) → Fin 3) : ℝ :=
  (∑ j : Fin H.numSets, gadgetReward R δ (s (layer1Idx H L₃ j)) (a (layer1Idx H L₃ j))) +
    (∑ v : Fin H.numElems, reductionLayer2Reward H L₃ R s v) +
    ∑ _ℓ : Fin L₃, reductionLayer3Reward H L₃ w₃ s

lemma reductionReward_def (H : SetCoverInstance) (L₃ : ℕ) (R δ w₃ : ℝ)
    (s : Fin (reductionNumVars H L₃) → GadgetVertex)
    (a : Fin (reductionNumVars H L₃) → Fin 3) :
    reductionReward H L₃ R δ w₃ s a =
      (∑ j : Fin H.numSets, gadgetReward R δ (s (layer1Idx H L₃ j)) (a (layer1Idx H L₃ j))) +
        (∑ v : Fin H.numElems, reductionLayer2Reward H L₃ R s v) +
        (L₃ : ℝ) * reductionLayer3Reward H L₃ w₃ s := by
  simp [reductionReward]

/-- Semantic 3-layer `FactoredMDP` $\mathcal{M}^*$ associated to a `SetCoverInstance`. -/
@[expose] noncomputable def reductionFactoredMDP (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) : FactoredMDP where
  numStateVars := reductionNumVars H L₃; StateVar := fun _ ↦ GadgetVertex
  instFintypeStateVar := fun _ ↦ inferInstance; instNonemptyStateVar := fun _ ↦ inferInstance
  numActionVars := reductionNumVars H L₃; ActionVar := fun _ ↦ Fin 3
  instFintypeActionVar := fun _ ↦ inferInstance; instNonemptyActionVar := fun _ ↦ inferInstance
  transition := fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i)
  reward := reductionReward H L₃ R δ w₃; discount := γ
  discount_nonneg := hγ₀; discount_lt_one := hγ₁
  initialBelief := piPMF fun _ ↦ halfAB

lemma reductionFactoredMDP_def (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) :
    reductionFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃ =
      { numStateVars := reductionNumVars H L₃, StateVar := fun _ ↦ GadgetVertex,
        instFintypeStateVar := fun _ ↦ inferInstance, instNonemptyStateVar := fun _ ↦ inferInstance,
        numActionVars := reductionNumVars H L₃, ActionVar := fun _ ↦ Fin 3,
        instFintypeActionVar := fun _ ↦ inferInstance,
        instNonemptyActionVar := fun _ ↦ inferInstance,
        transition := fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i),
        reward := reductionReward H L₃ R δ w₃, discount := γ,
        discount_nonneg := hγ₀, discount_lt_one := hγ₁,
        initialBelief := piPMF fun _ ↦ halfAB } := rfl

/-- Semantic 3-layer `FactoredMDP` $\mathcal{M}^*$ associated to a `SetCoverInstance` for
actuator selection, with deterministic initial state $s_0 = A$ (`Appendix B.2`, lines 586,
603–609). -/
@[expose] noncomputable def reductionActuatorFactoredMDP (H : SetCoverInstance) (R δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) : FactoredMDP where
  numStateVars := reductionNumVars H L₃; StateVar := fun _ ↦ GadgetVertex
  instFintypeStateVar := fun _ ↦ inferInstance; instNonemptyStateVar := fun _ ↦ inferInstance
  numActionVars := reductionNumVars H L₃; ActionVar := fun _ ↦ Fin 3
  instFintypeActionVar := fun _ ↦ inferInstance; instNonemptyActionVar := fun _ ↦ inferInstance
  transition := fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i)
  reward := reductionReward H L₃ R δ w₃; discount := γ
  discount_nonneg := hγ₀; discount_lt_one := hγ₁
  initialBelief := PMF.pure fun _ ↦ .A

lemma reductionActuatorFactoredMDP_def (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) :
    reductionActuatorFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃ =
      { numStateVars := reductionNumVars H L₃, StateVar := fun _ ↦ GadgetVertex,
        instFintypeStateVar := fun _ ↦ inferInstance,
        instNonemptyStateVar := fun _ ↦ inferInstance,
        numActionVars := reductionNumVars H L₃, ActionVar := fun _ ↦ Fin 3,
        instFintypeActionVar := fun _ ↦ inferInstance,
        instNonemptyActionVar := fun _ ↦ inferInstance,
        transition := fun s a ↦ piPMF fun i ↦ gadgetTransition (s i) (a i),
        reward := reductionReward H L₃ R δ w₃, discount := γ,
        discount_nonneg := hγ₀, discount_lt_one := hγ₁,
        initialBelief := PMF.pure fun _ ↦ .A } := rfl

/-- Positive real budget encoding integer cardinality bound `k : ℕ` (`k` for `k ≥ 1`, `1/2` for
`k = 0`, ensuring `0 < reductionBudget k` while preserving `card ≤ k` for all `k : ℕ`). -/
@[expose] noncomputable def reductionBudget (k : ℕ) : ℝ := if k = 0 then 1 / 2 else (k : ℝ)
lemma reductionBudget_def (k : ℕ) :
    reductionBudget k = if k = 0 then 1 / 2 else (k : ℝ) := rfl
lemma reductionBudget_pos (k : ℕ) : 0 < reductionBudget k := by
  dsimp only [reductionBudget]; split_ifs with hk
  · norm_num
  · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
@[simp] lemma reductionBudget_of_pos {k : ℕ} (hk : 0 < k) : reductionBudget k = (k : ℝ) := by
  simp [reductionBudget, hk.ne']

/-- Layered installation cost: `1` on Layer 1 (`i < m`) and `k + 1` on Layers 2 and 3 (`i ≥ m`). -/
@[expose] def reductionLayerCost (H : SetCoverInstance) (L₃ k : ℕ)
    (i : Fin (reductionNumVars H L₃)) : ℝ :=
  if i.1 < H.numSets then 1 else (k : ℝ) + 1
lemma reductionLayerCost_def (H : SetCoverInstance) (L₃ k : ℕ)
    (i : Fin (reductionNumVars H L₃)) :
    reductionLayerCost H L₃ k i = if i.1 < H.numSets then 1 else (k : ℝ) + 1 := rfl
lemma reductionLayerCost_nonneg (H : SetCoverInstance) (L₃ k : ℕ)
    (i : Fin (reductionNumVars H L₃)) : 0 ≤ reductionLayerCost H L₃ k i := by
  dsimp only [reductionLayerCost]; split_ifs <;> positivity

/-- Semantic 3-layer `SensorSelectionProblem` with layered sensor costs (`1` on Layer 1, `k + 1` on
Layers 2–3). -/
@[expose] noncomputable def reductionSensorProblem (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) : SensorSelectionProblem where
  mdp := reductionFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃; numSensors := reductionNumVars H L₃
  SensorObs := fun _ ↦ GadgetVertex; instFintypeSensorObs := fun _ ↦ inferInstance
  instNonemptySensorObs := fun _ ↦ inferInstance; sensorKernel := fun i s ↦ PMF.pure (s i)
  sensorCost := reductionLayerCost H L₃ k; sensorCost_nonneg := reductionLayerCost_nonneg H L₃ k
  budget := reductionBudget k; budget_pos := reductionBudget_pos k

lemma reductionSensorProblem_def (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) :
    reductionSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k =
      { mdp := reductionFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃, numSensors := reductionNumVars H L₃,
        SensorObs := fun _ ↦ GadgetVertex, instFintypeSensorObs := fun _ ↦ inferInstance,
        instNonemptySensorObs := fun _ ↦ inferInstance, sensorKernel := fun i s ↦ PMF.pure (s i),
        sensorCost := reductionLayerCost H L₃ k,
        sensorCost_nonneg := reductionLayerCost_nonneg H L₃ k,
        budget := reductionBudget k, budget_pos := reductionBudget_pos k } := rfl

/-- Semantic 3-layer `SensorSelectionProblem` with uniform unit sensor cost `1` on all `N` sensors.
-/
@[expose] noncomputable def reductionUniformSensorProblem (H : SetCoverInstance) (R δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) : SensorSelectionProblem where
  mdp := reductionFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃; numSensors := reductionNumVars H L₃
  SensorObs := fun _ ↦ GadgetVertex; instFintypeSensorObs := fun _ ↦ inferInstance
  instNonemptySensorObs := fun _ ↦ inferInstance; sensorKernel := fun i s ↦ PMF.pure (s i)
  sensorCost := fun _ ↦ 1; sensorCost_nonneg := fun _ ↦ zero_le_one
  budget := reductionBudget k; budget_pos := reductionBudget_pos k

lemma reductionUniformSensorProblem_def (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) :
    reductionUniformSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k =
      { mdp := reductionFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃, numSensors := reductionNumVars H L₃,
        SensorObs := fun _ ↦ GadgetVertex, instFintypeSensorObs := fun _ ↦ inferInstance,
        instNonemptySensorObs := fun _ ↦ inferInstance, sensorKernel := fun i s ↦ PMF.pure (s i),
        sensorCost := fun _ ↦ 1, sensorCost_nonneg := fun _ ↦ zero_le_one,
        budget := reductionBudget k, budget_pos := reductionBudget_pos k } := rfl

/-- Semantic 3-layer `ActuatorSelectionProblem` with layered actuator costs (`1` on Layer 1, `k + 1`
on Layers 2–3), deterministic initial state $s_0 = A$, and default action `0`. -/
@[expose] noncomputable def reductionActuatorProblem (H : SetCoverInstance) (R δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) : ActuatorSelectionProblem where
  mdp := reductionActuatorFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃
  initState := fun _ ↦ .A
  initialBelief_eq := rfl
  defaultAction := fun _ ↦ (0 : Fin 3)
  actuatorCost := reductionLayerCost H L₃ k
  actuatorCost_nonneg := reductionLayerCost_nonneg H L₃ k
  budget := reductionBudget k; budget_pos := reductionBudget_pos k

lemma reductionActuatorProblem_def (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) :
    reductionActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k =
      { mdp := reductionActuatorFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃,
        initState := fun _ ↦ .A,
        initialBelief_eq := rfl,
        defaultAction := fun _ ↦ (0 : Fin 3),
        actuatorCost := reductionLayerCost H L₃ k,
        actuatorCost_nonneg := reductionLayerCost_nonneg H L₃ k,
        budget := reductionBudget k, budget_pos := reductionBudget_pos k } := rfl

/-- Semantic 3-layer `ActuatorSelectionProblem` with uniform unit actuator cost `1` on all `N`
actuators, deterministic initial state $s_0 = A$, and default action `0`. -/
@[expose] noncomputable def reductionUniformActuatorProblem (H : SetCoverInstance) (R δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) : ActuatorSelectionProblem where
  mdp := reductionActuatorFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃
  initState := fun _ ↦ .A
  initialBelief_eq := rfl
  defaultAction := fun _ ↦ (0 : Fin 3)
  actuatorCost := fun _ ↦ 1; actuatorCost_nonneg := fun _ ↦ zero_le_one
  budget := reductionBudget k; budget_pos := reductionBudget_pos k

lemma reductionUniformActuatorProblem_def (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) :
    reductionUniformActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k =
      { mdp := reductionActuatorFactoredMDP H R δ γ hγ₀ hγ₁ L₃ w₃,
        initState := fun _ ↦ .A,
        initialBelief_eq := rfl,
        defaultAction := fun _ ↦ (0 : Fin 3),
        actuatorCost := fun _ ↦ 1, actuatorCost_nonneg := fun _ ↦ zero_le_one,
        budget := reductionBudget k, budget_pos := reductionBudget_pos k } := rfl

@[simp] lemma reductionUniformSensor_optReturn_eq (H : SetCoverInstance) (R δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ)
    (Γ : Finset (Fin (reductionNumVars H L₃))) :
    (reductionUniformSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn Γ =
      (reductionSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn Γ := rfl

@[simp] lemma reductionUniformActuator_optReturn_eq (H : SetCoverInstance) (R δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ)
    (ϒ : Finset (Fin (reductionNumVars H L₃))) :
    (reductionUniformActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn ϒ =
      (reductionActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).optReturn ϒ := rfl

private lemma card_le_iff_cast_le_reductionBudget (c k : ℕ) :
    (c : ℝ) ≤ reductionBudget k ↔ c ≤ k := by
  dsimp only [reductionBudget]; split_ifs with hk
  · subst hk; constructor
    · intro h; by_contra hc
      have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
      linarith
    · intro h; simp [Nat.le_zero.mp h]
  · exact Nat.cast_le

private lemma sum_layerCost_le_budget_iff (H : SetCoverInstance) (L₃ k : ℕ)
    (Γ : Finset (Fin (reductionNumVars H L₃))) :
    (∑ i ∈ Γ, reductionLayerCost H L₃ k i) ≤ reductionBudget k ↔
      (∀ i ∈ Γ, i.1 < H.numSets) ∧ Γ.card ≤ k := by
  have hsum_of : (∀ i ∈ Γ, i.1 < H.numSets) →
      (∑ i ∈ Γ, reductionLayerCost H L₃ k i) = (Γ.card : ℝ) := fun hall ↦ by
    rw [Finset.sum_congr rfl (g :=
      fun _ ↦ (1 : ℝ)) fun i hi ↦ by simp [reductionLayerCost, hall i hi],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨fun h ↦ ?_, fun ⟨hall, hcard⟩ ↦
    (hsum_of hall) ▸ (card_le_iff_cast_le_reductionBudget Γ.card k).mpr hcard⟩
  have hall : ∀ i ∈ Γ, i.1 < H.numSets := fun i hi ↦ by
    by_contra hge
    have hsingle := Finset.single_le_sum (fun j _ ↦ reductionLayerCost_nonneg H L₃ k j) hi
    have hcost : reductionLayerCost H L₃ k i = (k : ℝ) + 1 := by simp [reductionLayerCost, hge]
    dsimp only [reductionBudget] at h; split_ifs at h with hk <;> [subst hk; skip] <;> linarith
  exact ⟨hall, (card_le_iff_cast_le_reductionBudget Γ.card k).mp ((hsum_of hall) ▸ h)⟩

theorem reductionSensor_isFeasible_iff (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) (Γ : Finset (Fin (reductionNumVars H L₃))) :
    (reductionSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).IsFeasible Γ ↔
      (∀ i ∈ Γ, i.1 < H.numSets) ∧ Γ.card ≤ k :=
  sum_layerCost_le_budget_iff H L₃ k Γ

@[simp] theorem reductionUniformSensor_isFeasible_iff (H : SetCoverInstance) (R δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ)
    (Γ : Finset (Fin (reductionNumVars H L₃))) :
    (reductionUniformSensorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).IsFeasible Γ ↔ Γ.card ≤ k := by
  change (∑ _i ∈ Γ, (1 : ℝ)) ≤ reductionBudget k ↔ _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact card_le_iff_cast_le_reductionBudget Γ.card k

theorem reductionActuator_isFeasible_iff (H : SetCoverInstance) (R δ γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ) (Γ : Finset (Fin (reductionNumVars H L₃))) :
    (reductionActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).IsFeasible Γ ↔
      (∀ i ∈ Γ, i.1 < H.numSets) ∧ Γ.card ≤ k :=
  sum_layerCost_le_budget_iff H L₃ k Γ

@[simp] theorem reductionUniformActuator_isFeasible_iff (H : SetCoverInstance) (R δ γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L₃ : ℕ) (w₃ : ℝ) (k : ℕ)
    (Γ : Finset (Fin (reductionNumVars H L₃))) :
    (reductionUniformActuatorProblem H R δ γ hγ₀ hγ₁ L₃ w₃ k).IsFeasible Γ ↔ Γ.card ≤ k := by
  change (∑ _i ∈ Γ, (1 : ℝ)) ≤ reductionBudget k ↔ _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact card_le_iff_cast_le_reductionBudget Γ.card k

/-! ### Section 2: Compact Polynomial-Time Reductions and Semantic Equivalence -/

/-- Flattened 48-entry Boolean transition table for a single 4-state, 3-action gadget vertex. -/
@[expose] def transBitTable : List Bool :=
  [true, true, false, false, false, false, true, false, false, false, false, true,
   true, true, false, false, false, false, false, true, false, false, true, false,
   false, false, true, false, false, false, true, false, false, false, true, false,
   false, false, false, true, false, false, false, true, false, false, false, true]

/-- Flattened 12-entry indicator table of positive local rewards (`+R`) for a gadget vertex. -/
@[expose] def posRewardTable : List Bool :=
  [false, true, false, false, false, true, true, true, true, false, false, false]

/-- Flattened 12-entry indicator table of negative local rewards (`-(1+δ)R`) for a gadget vertex. -/
@[expose] def negRewardTable : List Bool :=
  [false, false, true, false, true, false, false, false, false, true, true, true]

/-- Disjunctive state-clause literals `[(j, 2) | v ∈ S_j]` encoding $\tilde{s}_{m+v} = 0010$. -/
@[expose] def coverDisj (H : SetCoverInstance) (v : ℕ) : List (ℕ × ℕ) :=
  ((List.range H.numSets).filter fun j ↦
    (setCoverBits H).getD (j * H.numElems + v) false).map fun j ↦ (j, 2)

/-- Parametric compact DBN + additive-clause dynamics and rewards for the 3-layer Set Cover
`FactoredMDP` with `R = 1` and `γ = 1 / 2`. -/
@[expose] def mkReductionCompactDynamics (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ) :
    CompactFactoredDynamics :=
  let N := reductionNumVars H L₃
  { numStateVars := N
    stateCardMinusOne := (List.range N).map fun _ ↦ 3
    numActionVars := N
    actionCardMinusOne := (List.range N).map fun _ ↦ 2
    actParent := []
    transWeights := (List.range (48 * N)).map fun idx ↦
      if transBitTable.getD (idx % 48) false then 1 else 0
    rewardDenMinusOne := 0
    localRewardPos := (List.range (12 * H.numSets)).map fun idx ↦
      if posRewardTable.getD (idx % 12) false then 1 else 0
    localRewardNeg := (List.range (12 * H.numSets)).map fun idx ↦
      if negRewardTable.getD (idx % 12) false then δNat + 1 else 0
    clauseRewards := ((List.range H.numElems).map fun v ↦ (1, [coverDisj H v])) ++
      List.replicate L₃ (w₃Nat, (List.range H.numElems).map (coverDisj H))
    discountNum := 1
    discountDenExtra := 0 }

/-- Parametric compact DBN + additive-clause encoding of the 3-layer Set Cover `FactoredMDP`
with `R = 1`, `γ = 1 / 2`, and uniform initial belief over `{A, B}^N`. -/
@[expose] def mkReductionCompactMDP (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ) :
    CompactFactoredMDP :=
  { toCompactFactoredDynamics := mkReductionCompactDynamics H L₃ w₃Nat δNat
    initWeights := (List.range (4 * reductionNumVars H L₃)).map fun idx ↦
      if idx % 4 < 2 then 1 else 0 }

/-- Parametric compact sensor-selection reduction instance (`uniform = false` gives layered costs,
`uniform = true` gives unit costs). -/
@[expose] def mkReductionCompactSensor (H : SetCoverInstance) (k L₃ w₃Nat δNat : ℕ)
    (uniform : Bool) : CompactSensorInstance :=
  let N := reductionNumVars H L₃
  { mdp := mkReductionCompactMDP H L₃ w₃Nat δNat
    numSensors := N
    sensorTargetVar := []
    sensorCostNums := (List.range N).map fun i ↦
      if uniform || decide (i < H.numSets) then 2 else 2 * k + 2
    costDenMinusOne := 1
    budgetNumMinusOne := 2 * k - 1 }

/-- Parametric compact actuator-selection reduction instance with deterministic initial state
`s₀ = A` (`initStateVals := []`, so each coordinate defaults to `0`, mapping to `GadgetVertex.A`).
-/
@[expose] def mkReductionCompactActuator (H : SetCoverInstance) (k L₃ w₃Nat δNat : ℕ)
    (uniform : Bool) : CompactActuatorInstance :=
  let N := reductionNumVars H L₃
  { mdp := mkReductionCompactDynamics H L₃ w₃Nat δNat
    initStateVals := []
    defaultActionVals := []
    actuatorCostNums := (List.range N).map fun i ↦
      if uniform || decide (i < H.numSets) then 2 else 2 * k + 2
    costDenMinusOne := 1
    budgetNumMinusOne := 2 * k - 1 }

/-- Layer-3 copy count $L_3(H, k) = 2(k + n + 1)n^d$ for the 3-layer uniform-reward reduction. -/
@[expose] def reductionL3Count (d : ℕ) (I : SetCoverDecisionInstance) : ℕ :=
  2 * (I.2 + I.1.numElems + 1) * I.1.numElems ^ d

/-- Scaled Layer-3 weight $W_3(H, k) = 2(k + n + 1)(m + n + 1)^d$ for the $N = m + n + 1$
reduction. -/
@[expose] def reductionScaledWeight (d : ℕ) (I : SetCoverDecisionInstance) : ℕ :=
  2 * (I.2 + I.1.numElems + 1) * (I.1.numSets + I.1.numElems + 1) ^ d

/-- 3-layer `SetCover` to `CompactSensorInstance` reduction with layered costs. -/
@[expose] def setCoverToCompactSensor3Layer (d : ℕ) (I : SetCoverDecisionInstance) :
    CompactSensorInstance :=
  let L₃ := reductionL3Count d I
  mkReductionCompactSensor I.1 I.2 L₃ 1 (2 * reductionNumVars I.1 L₃) false

lemma setCoverToCompactSensor3Layer_def (d : ℕ) (I : SetCoverDecisionInstance) :
    setCoverToCompactSensor3Layer d I =
      mkReductionCompactSensor I.1 I.2 (reductionL3Count d I) 1
        (2 * reductionNumVars I.1 (reductionL3Count d I)) false := rfl

/-- 3-layer `SetCover` to `CompactSensorInstance` reduction with uniform unit sensor costs. -/
@[expose] def setCoverToCompactSensor3LayerUniform (d : ℕ) (I : SetCoverDecisionInstance) :
    CompactSensorInstance :=
  let L₃ := reductionL3Count d I
  mkReductionCompactSensor I.1 I.2 L₃ 1 (2 * reductionNumVars I.1 L₃) true

lemma setCoverToCompactSensor3LayerUniform_def (d : ℕ) (I : SetCoverDecisionInstance) :
    setCoverToCompactSensor3LayerUniform d I =
      mkReductionCompactSensor I.1 I.2 (reductionL3Count d I) 1
        (2 * reductionNumVars I.1 (reductionL3Count d I)) true := rfl

/-- Compact $N = m + n + 1$ uniform-cost scaled-Layer-3 `CompactSensorInstance` reduction. -/
@[expose] def setCoverToCompactSensorScaled (d : ℕ) (I : SetCoverDecisionInstance) :
    CompactSensorInstance :=
  let W₃ := reductionScaledWeight d I
  mkReductionCompactSensor I.1 I.2 1 W₃ (2 * (I.1.numSets + I.1.numElems + W₃)) true

lemma setCoverToCompactSensorScaled_def (d : ℕ) (I : SetCoverDecisionInstance) :
    setCoverToCompactSensorScaled d I =
      mkReductionCompactSensor I.1 I.2 1 (reductionScaledWeight d I)
        (2 * (I.1.numSets + I.1.numElems + reductionScaledWeight d I)) true := rfl

/-- 3-layer `SetCover` to `CompactActuatorInstance` reduction with layered costs. -/
@[expose] def setCoverToCompactActuator3Layer (d : ℕ) (I : SetCoverDecisionInstance) :
    CompactActuatorInstance :=
  let L₃ := reductionL3Count d I
  mkReductionCompactActuator I.1 I.2 L₃ 1 (2 * reductionNumVars I.1 L₃) false

lemma setCoverToCompactActuator3Layer_def (d : ℕ) (I : SetCoverDecisionInstance) :
    setCoverToCompactActuator3Layer d I =
      mkReductionCompactActuator I.1 I.2 (reductionL3Count d I) 1
        (2 * reductionNumVars I.1 (reductionL3Count d I)) false := rfl

/-- 3-layer `SetCover` to `CompactActuatorInstance` reduction with uniform unit actuator costs. -/
@[expose] def setCoverToCompactActuator3LayerUniform (d : ℕ) (I : SetCoverDecisionInstance) :
    CompactActuatorInstance :=
  let L₃ := reductionL3Count d I
  mkReductionCompactActuator I.1 I.2 L₃ 1 (2 * reductionNumVars I.1 L₃) true

lemma setCoverToCompactActuator3LayerUniform_def (d : ℕ) (I : SetCoverDecisionInstance) :
    setCoverToCompactActuator3LayerUniform d I =
      mkReductionCompactActuator I.1 I.2 (reductionL3Count d I) 1
        (2 * reductionNumVars I.1 (reductionL3Count d I)) true := rfl

/-- Compact $N = m + n + 1$ uniform-cost scaled-Layer-3 `CompactActuatorInstance` reduction. -/
@[expose] def setCoverToCompactActuatorScaled (d : ℕ) (I : SetCoverDecisionInstance) :
    CompactActuatorInstance :=
  let W₃ := reductionScaledWeight d I
  mkReductionCompactActuator I.1 I.2 1 W₃ (2 * (I.1.numSets + I.1.numElems + W₃)) true

lemma setCoverToCompactActuatorScaled_def (d : ℕ) (I : SetCoverDecisionInstance) :
    setCoverToCompactActuatorScaled d I =
      mkReductionCompactActuator I.1 I.2 1 (reductionScaledWeight d I)
        (2 * (I.1.numSets + I.1.numElems + reductionScaledWeight d I)) true := rfl

section PolyTimeReductions
private lemma polyNumSets :
    ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numSets) :=
  (computableInPolyTime_fst encodeSetCover unaryUnit).comp computableInPolyTime_numSets_setCover

private lemma polyNumElems :
    ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numElems) :=
  (computableInPolyTime_fst encodeSetCover unaryUnit).comp computableInPolyTime_numElems_setCover

private lemma polyAddU {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma polyMulConstU {α αΓ : Type} {ea : α → List αΓ} [Finite αΓ] (c : ℕ) {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ c * f x) :=
  ((computableInPolyTime_const ea unaryUnit c).prodMk hf).comp computableInPolyTime_mul_unary

private lemma polyPowU {α αΓ : Type} {ea : α → List αΓ} [Finite αΓ] {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ∀ d : ℕ, ComputableInPolyTime ea unaryUnit (fun x ↦ f x ^ d)
  | 0 => computableInPolyTime_const ea unaryUnit 1
  | d + 1 => (((polyPowU hf d).prodMk hf).comp computableInPolyTime_mul_unary).of_eq
      fun x ↦ by simp [Nat.pow_succ]

private lemma flatMap_map_filter {α β γ : Type*} (xs : List α) (p : α → Bool) (f : α → β)
    (g : β → List γ) :
    ((xs.filter p).map f).flatMap g = xs.flatMap fun x ↦ if p x then g (f x) else [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp, ih]

private lemma flatMap_replicate_eq_range {α β : Type*} (n : ℕ) (c : α) (f : α → List β) :
    (List.replicate n c).flatMap f = (List.range n).flatMap fun _ ↦ f c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.range_succ, List.flatMap_append, ih]; simp

private lemma poly_mkReductionCompactDynamics {L₃ w₃ δ : SetCoverDecisionInstance → ℕ}
    (hL₃ : ComputableInPolyTime encodeSetCoverDecision unaryUnit L₃)
    (hw₃ : ComputableInPolyTime encodeSetCoverDecision unaryUnit w₃)
    (hδ : ComputableInPolyTime encodeSetCoverDecision unaryUnit δ) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactFactoredDynamics
      (fun I ↦ mkReductionCompactDynamics I.1 (L₃ I) (w₃ I) (δ I)) := by
  let ea := encodeSetCoverDecision; let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hH := computableInPolyTime_fst encodeSetCover unaryUnit
  have hN := polyAddU (polyAddU polyNumSets polyNumElems) hL₃
  have hSC := computableInPolyTime_encodeNatList_map_range hN
    (computableInPolyTime_const enc1 unaryUnit 3)
  have hAC := computableInPolyTime_encodeNatList_map_range hN
    (computableInPolyTime_const enc1 unaryUnit 2)
  have hNil := computableInPolyTime_const ea (id : List Bool → List Bool) (encodeNatList [])
  have hTable : ∀ (tbl : List Bool) (modC : ℕ) (valT : SetCoverDecisionInstance × ℕ → ℕ),
      ComputableInPolyTime enc1 unaryUnit valT →
      ComputableInPolyTime enc1 unaryUnit
        (fun p ↦ if tbl.getD (p.2 % modC) false then valT p else 0) := fun tbl modC valT hV ↦
    ComputableInPolyTime.ite
      (((computableInPolyTime_const enc1 id tbl).prodMk
        (((computableInPolyTime_snd ea unaryUnit).prodMk
          (computableInPolyTime_const enc1 unaryUnit modC)).comp
            computableInPolyTime_mod_unary)).comp computableInPolyTime_list_getD)
      hV (computableInPolyTime_const enc1 unaryUnit 0)
  have hTW := computableInPolyTime_encodeNatList_map_range (polyMulConstU 48 hN)
    (hTable transBitTable 48 _ (computableInPolyTime_const enc1 unaryUnit 1))
  have hRP := computableInPolyTime_encodeNatList_map_range (polyMulConstU 12 polyNumSets)
    (hTable posRewardTable 12 _ (computableInPolyTime_const enc1 unaryUnit 1))
  have hRN : ComputableInPolyTime ea id (fun I ↦
      encodeNatList ((List.range (12 * I.1.numSets)).map
        fun idx ↦ if negRewardTable.getD (idx % 12) false then δ I + 1 else 0)) :=
    (computableInPolyTime_encodeNatList_map_range (polyMulConstU 12 polyNumSets)
      (hTable negRewardTable 12 _ (((computableInPolyTime_fst ea unaryUnit).comp hδ).comp
        computableInPolyTime_succ_unary))).of_eq fun _ ↦ rfl
  have hH2 := ((computableInPolyTime_fst enc1 unaryUnit).comp
    (computableInPolyTime_fst ea unaryUnit)).comp hH
  have hj2 := computableInPolyTime_snd enc1 unaryUnit
  have hv2 := (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_snd ea unaryUnit)
  have hMem2 : ComputableInPolyTime enc2 encodeBool
      (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦
        (setCoverBits q.1.1.1).getD (q.2 * q.1.1.1.numElems + q.1.2) false) :=
    ((hH2.comp computableInPolyTime_bits_setCover).prodMk
      (polyAddU ((hj2.prodMk (hH2.comp computableInPolyTime_numElems_setCover)).comp
        computableInPolyTime_mul_unary) hv2)).comp computableInPolyTime_list_getD
  have hLit2 : ComputableInPolyTime enc2 id (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦
      if (setCoverBits q.1.1.1).getD (q.2 * q.1.1.1.numElems + q.1.2) false then
        encodeClauseLit (q.2, 2) else []) :=
    ComputableInPolyTime.ite hMem2
      (computableInPolyTime_append_bool (hj2.comp computableInPolyTime_encodeUnaryNat)
        (computableInPolyTime_const enc2 id (encodeUnaryNat 2)))
      (computableInPolyTime_const enc2 id [])
  have hDisj : ComputableInPolyTime enc1 id
      (fun p : SetCoverDecisionInstance × ℕ ↦ encodeClauseDisj (coverDisj p.1.1 p.2)) :=
    ((((computableInPolyTime_fst ea unaryUnit).comp polyNumSets).build_flatMap_bool hLit2).comp
      computableInPolyTime_escapeBoolList).of_eq fun ⟨I, v⟩ ↦ by
        simp [encodeClauseDisj_def, coverDisj, flatMap_map_filter, encodeClauseLit_def]
  have hSingle2 : ComputableInPolyTime enc1 id
      (fun p : SetCoverDecisionInstance × ℕ ↦ encodeSingleClause (1, [coverDisj p.1.1 p.2])) :=
    (computableInPolyTime_append_bool (computableInPolyTime_const enc1 id (encodeUnaryNat 1))
      (hDisj.comp computableInPolyTime_escapeBoolList)).of_eq fun ⟨I, v⟩ ↦ by
        simp [encodeSingleClause_def, encodeClauseDisjList_def]
  have hSingle3 : ComputableInPolyTime ea id (fun I ↦
      encodeSingleClause (w₃ I, (List.range I.1.numElems).map (coverDisj I.1))) :=
    (computableInPolyTime_append_bool (hw₃.comp computableInPolyTime_encodeUnaryNat)
      ((polyNumElems.build_flatMap_bool hDisj).comp computableInPolyTime_escapeBoolList)).of_eq
        fun I ↦ by simp [encodeSingleClause_def, encodeClauseDisjList_def, List.flatMap_map]
  have hCR : ComputableInPolyTime ea id
      (fun I ↦ encodeClauseRewards
        (mkReductionCompactDynamics I.1 (L₃ I) (w₃ I) (δ I)).clauseRewards) :=
    ((computableInPolyTime_append_bool (polyNumElems.build_flatMap_bool hSingle2)
      (hL₃.build_flatMap_bool ((computableInPolyTime_fst ea unaryUnit).comp hSingle3))).comp
        computableInPolyTime_escapeBoolList).of_eq fun I ↦ by
          simp [encodeClauseRewards_def, mkReductionCompactDynamics, List.flatMap_append,
            List.flatMap_map, flatMap_replicate_eq_range]
  have u0 := computableInPolyTime_const ea id (encodeUnaryNat 0)
  have u1 := computableInPolyTime_const ea id (encodeUnaryNat 1)
  have hNu := hN.comp computableInPolyTime_encodeUnaryNat
  exact computableInPolyTime_of_bool_encode
    (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_append_bool
        hNu hSC) hNu) hAC) hNil) hTW) u0) hRP) hRN) hCR) u1) u0) fun _ ↦ rfl

private lemma poly_mkReductionCompactMDP {L₃ w₃ δ : SetCoverDecisionInstance → ℕ}
    (hL₃ : ComputableInPolyTime encodeSetCoverDecision unaryUnit L₃)
    (hw₃ : ComputableInPolyTime encodeSetCoverDecision unaryUnit w₃)
    (hδ : ComputableInPolyTime encodeSetCoverDecision unaryUnit δ) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactFactoredMDP
      (fun I ↦ mkReductionCompactMDP I.1 (L₃ I) (w₃ I) (δ I)) := by
  let ea := encodeSetCoverDecision; let enc1 := encodeProdList ea unaryUnit
  have hN := polyAddU (polyAddU polyNumSets polyNumElems) hL₃
  have hIW : ComputableInPolyTime ea id (fun I ↦
      encodeNatList ((List.range (4 * reductionNumVars I.1 (L₃ I))).map
        fun idx ↦ if idx % 4 < 2 then 1 else 0)) :=
    (computableInPolyTime_encodeNatList_map_range (polyMulConstU 4 hN)
      (ComputableInPolyTime.ite
        ((((computableInPolyTime_snd ea unaryUnit).prodMk
          (computableInPolyTime_const enc1 unaryUnit 4)).comp
            computableInPolyTime_mod_unary).prodMk
          (computableInPolyTime_const enc1 unaryUnit 2) |>.comp computableInPolyTime_lt_unary)
        (computableInPolyTime_const enc1 unaryUnit 1)
        (computableInPolyTime_const enc1 unaryUnit 0))).of_eq fun _ ↦ by
          simp only [Function.comp_apply, decide_eq_true_eq]; rfl
  exact computableInPolyTime_of_bool_encode
    (computableInPolyTime_append_bool
      (computableInPolyTime_to_bool_encode (poly_mkReductionCompactDynamics hL₃ hw₃ hδ)) hIW)
    fun _ ↦ rfl

private lemma poly_reductionCostAndBudget {L₃ : SetCoverDecisionInstance → ℕ}
    (hL₃ : ComputableInPolyTime encodeSetCoverDecision unaryUnit L₃) (uniform : Bool) :
    let ea := encodeSetCoverDecision
    ComputableInPolyTime ea id (fun I ↦
      encodeNatList ((List.range (reductionNumVars I.1 (L₃ I))).map
        fun i ↦ if uniform || decide (i < I.1.numSets) then 2 else 2 * I.2 + 2)) ∧
    ComputableInPolyTime ea id (fun I ↦ encodeUnaryNat (2 * I.2 - 1)) := by
  let ea := encodeSetCoverDecision; let enc1 := encodeProdList ea unaryUnit
  have hk := computableInPolyTime_snd encodeSetCover unaryUnit
  have hN := polyAddU (polyAddU polyNumSets polyNumElems) hL₃
  have h2k := polyMulConstU 2 hk
  refine ⟨computableInPolyTime_encodeNatList_map_range hN (ComputableInPolyTime.ite
    ((computableInPolyTime_const enc1 encodeBool uniform).or (((computableInPolyTime_snd ea
      unaryUnit).prodMk ((computableInPolyTime_fst ea unaryUnit).comp polyNumSets)).comp
        computableInPolyTime_lt_unary))
    (computableInPolyTime_const enc1 unaryUnit 2)
    (((((computableInPolyTime_fst ea unaryUnit).comp h2k).comp
      computableInPolyTime_succ_unary).comp computableInPolyTime_succ_unary))),
    ((h2k.prodMk (computableInPolyTime_const ea unaryUnit 1)).comp
      computableInPolyTime_sub_unary).comp computableInPolyTime_encodeUnaryNat⟩

private lemma poly_mkReductionCompactSensor {L₃ w₃ δ : SetCoverDecisionInstance → ℕ}
    (hL₃ : ComputableInPolyTime encodeSetCoverDecision unaryUnit L₃)
    (hw₃ : ComputableInPolyTime encodeSetCoverDecision unaryUnit w₃)
    (hδ : ComputableInPolyTime encodeSetCoverDecision unaryUnit δ) (uniform : Bool) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactSensor
      (fun I ↦ mkReductionCompactSensor I.1 I.2 (L₃ I) (w₃ I) (δ I) uniform) := by
  let ea := encodeSetCoverDecision
  have hN := polyAddU (polyAddU polyNumSets polyNumElems) hL₃
  obtain ⟨hCost, hBud⟩ := poly_reductionCostAndBudget hL₃ uniform
  exact computableInPolyTime_of_bool_encode
    (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_append_bool
        (computableInPolyTime_to_bool_encode (poly_mkReductionCompactMDP hL₃ hw₃ hδ))
        (hN.comp computableInPolyTime_encodeUnaryNat))
        (computableInPolyTime_const ea id (encodeNatList []))) hCost)
        (computableInPolyTime_const ea id (encodeUnaryNat 1))) hBud) fun _ ↦ rfl

private lemma poly_mkReductionCompactActuator {L₃ w₃ δ : SetCoverDecisionInstance → ℕ}
    (hL₃ : ComputableInPolyTime encodeSetCoverDecision unaryUnit L₃)
    (hw₃ : ComputableInPolyTime encodeSetCoverDecision unaryUnit w₃)
    (hδ : ComputableInPolyTime encodeSetCoverDecision unaryUnit δ) (uniform : Bool) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactActuator
      (fun I ↦ mkReductionCompactActuator I.1 I.2 (L₃ I) (w₃ I) (δ I) uniform) := by
  let ea := encodeSetCoverDecision
  have hNil := computableInPolyTime_const ea id (encodeNatList [])
  obtain ⟨hCost, hBud⟩ := poly_reductionCostAndBudget hL₃ uniform
  exact computableInPolyTime_of_bool_encode
    (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_append_bool (computableInPolyTime_append_bool
      (computableInPolyTime_append_bool
        (computableInPolyTime_to_bool_encode (poly_mkReductionCompactDynamics hL₃ hw₃ hδ))
        hNil) hNil) hCost)
        (computableInPolyTime_const ea id (encodeUnaryNat 1))) hBud) fun _ ↦ rfl

private lemma poly_twoMulKPlusNPlus1MulPow {f : SetCoverDecisionInstance → ℕ}
    (hf : ComputableInPolyTime encodeSetCoverDecision unaryUnit f) (d : ℕ) :
    ComputableInPolyTime encodeSetCoverDecision unaryUnit
      (fun I ↦ 2 * (I.2 + I.1.numElems + 1) * f I ^ d) :=
  ((polyMulConstU 2 ((polyAddU (computableInPolyTime_snd encodeSetCover unaryUnit)
    polyNumElems).comp computableInPolyTime_succ_unary)).prodMk (polyPowU hf d)).comp
      computableInPolyTime_mul_unary

private lemma poly_reductionL3Count (d : ℕ) :
    ComputableInPolyTime encodeSetCoverDecision unaryUnit (reductionL3Count d) :=
  poly_twoMulKPlusNPlus1MulPow polyNumElems d

private lemma poly_reductionScaledWeight (d : ℕ) :
    ComputableInPolyTime encodeSetCoverDecision unaryUnit (reductionScaledWeight d) :=
  poly_twoMulKPlusNPlus1MulPow ((polyAddU polyNumSets polyNumElems).comp
    computableInPolyTime_succ_unary) d

private lemma poly_twoMulPlus {g : SetCoverDecisionInstance → ℕ}
    (hg : ComputableInPolyTime encodeSetCoverDecision unaryUnit g) :
    ComputableInPolyTime encodeSetCoverDecision unaryUnit
      (fun I ↦ 2 * (I.1.numSets + I.1.numElems + g I)) :=
  polyMulConstU 2 (polyAddU (polyAddU polyNumSets polyNumElems) hg)

theorem computableInPolyTime_setCoverToCompactSensor3Layer (d : ℕ) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactSensor
      (setCoverToCompactSensor3Layer d) :=
  poly_mkReductionCompactSensor (poly_reductionL3Count d)
    (computableInPolyTime_const _ unaryUnit 1) (poly_twoMulPlus (poly_reductionL3Count d)) false

theorem computableInPolyTime_setCoverToCompactSensor3LayerUniform (d : ℕ) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactSensor
      (setCoverToCompactSensor3LayerUniform d) :=
  poly_mkReductionCompactSensor (poly_reductionL3Count d)
    (computableInPolyTime_const _ unaryUnit 1) (poly_twoMulPlus (poly_reductionL3Count d)) true

theorem computableInPolyTime_setCoverToCompactSensorScaled (d : ℕ) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactSensor
      (setCoverToCompactSensorScaled d) :=
  poly_mkReductionCompactSensor (computableInPolyTime_const _ unaryUnit 1)
    (poly_reductionScaledWeight d) (poly_twoMulPlus (poly_reductionScaledWeight d)) true

theorem computableInPolyTime_setCoverToCompactActuator3Layer (d : ℕ) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactActuator
      (setCoverToCompactActuator3Layer d) :=
  poly_mkReductionCompactActuator (poly_reductionL3Count d)
    (computableInPolyTime_const _ unaryUnit 1) (poly_twoMulPlus (poly_reductionL3Count d)) false

theorem computableInPolyTime_setCoverToCompactActuator3LayerUniform (d : ℕ) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactActuator
      (setCoverToCompactActuator3LayerUniform d) :=
  poly_mkReductionCompactActuator (poly_reductionL3Count d)
    (computableInPolyTime_const _ unaryUnit 1) (poly_twoMulPlus (poly_reductionL3Count d)) true

theorem computableInPolyTime_setCoverToCompactActuatorScaled (d : ℕ) :
    ComputableInPolyTime encodeSetCoverDecision encodeCompactActuator
      (setCoverToCompactActuatorScaled d) :=
  poly_mkReductionCompactActuator (computableInPolyTime_const _ unaryUnit 1)
    (poly_reductionScaledWeight d) (poly_twoMulPlus (poly_reductionScaledWeight d)) true
end PolyTimeReductions

section SemanticEquivalence
/-- Equivalence identifying `Fin 4` with the 4-state gadget vertex set `{A, B, C, D}`. -/
@[expose] def fin4EquivGadget : Fin 4 ≃ GadgetVertex where
  toFun | 0 => .A | 1 => .B | 2 => .C | 3 => .D
  invFun | .A => 0 | .B => 1 | .C => 2 | .D => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by cases s <;> rfl

private lemma getD_map_range_aux {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl

private lemma getD_map_range_ge {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : n ≤ k) :
    ((List.range n).map f).getD k d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hk)]; rfl

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

/-- Coordinatewise `PMF.map` commutes with product distribution construction `piPMF`. -/
lemma piPMF_map_piCongrRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (e : ∀ i, α i ≃ β i) (p : ∀ i, PMF (α i)) (q : ∀ i, PMF (β i))
    (hpq : ∀ i, q i = (p i).map (e i)) :
    piPMF q = (piPMF p).map (Equiv.piCongrRight e) := by
  ext y; rw [PMF.map_apply, tsum_eq_single ((Equiv.piCongrRight e).symm y)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, piPMF_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hpq i, PMF.map_apply, tsum_eq_single ((e i).symm (y i))]
    · simp
    · intro a ha; have hne : y i ≠ e i a := fun h ↦ ha (by simp [h]); simp [hne]
  · intro x hx; have hne : y ≠ Equiv.piCongrRight e x := fun h ↦ hx (by simp [h]); simp [hne]

private lemma finiteWeightPMF_map_finCongr {c₁ c₂ : ℕ} (h : c₁ + 1 = c₂ + 1)
    (w₁ : Fin (c₁ + 1) → ℕ) (w₂ : Fin (c₂ + 1) → ℕ)
    (fb₁ : Fin (c₁ + 1)) (fb₂ : Fin (c₂ + 1))
    (hw : ∀ x : Fin (c₁ + 1), w₁ x = w₂ (finCongr h x))
    (hfb : finCongr h fb₁ = fb₂) :
    (finiteWeightPMF w₁ fb₁).map (finCongr h) = finiteWeightPMF w₂ fb₂ := by
  have hc : c₁ = c₂ := Nat.succ.inj h; subst hc
  have hw' : w₁ = w₂ := funext fun x ↦ by simpa using hw x
  have hfb' : fb₁ = fb₂ := by simpa using hfb
  subst hw'; subst hfb'; simpa using PMF.map_id (finiteWeightPMF w₁ fb₁)

private lemma single_initPMF_map :
    halfAB = (finiteWeightPMF (fun s : Fin 4 ↦ if s.1 < 2 then 1 else 0) 0).map
      fin4EquivGadget := by
  have hsum : (∑ x : Fin 4, (if x.1 < 2 then 1 else 0)) = 2 := by decide
  ext v; rw [PMF.map_apply, tsum_eq_single (fin4EquivGadget.symm v)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rw [finiteWeightPMF_apply_of_ne_zero _ _ (by rw [hsum]; decide), hsum]
    cases v <;> simp [fin4EquivGadget]
  · intro x hx; have hne : v ≠ fin4EquivGadget x := fun h ↦ hx (by simp [h]); simp [hne]

private def transNum (si : Fin 4) (ai : Fin 3) (s' : Fin 4) : ℕ :=
  if (si.1 < 2 ∧ ai.1 = 0 ∧ s'.1 < 2) ∨
     ((si.1 = 0 ∧ ai.1 = 1) ∨ (si.1 = 1 ∧ ai.1 = 2) ∨ si.1 = 2) ∧ s'.1 = 2 ∨
     ((si.1 = 0 ∧ ai.1 = 2) ∨ (si.1 = 1 ∧ ai.1 = 1) ∨ si.1 = 3) ∧ s'.1 = 3
  then 1 else 0

private lemma single_transPMF_map (si : Fin 4) (ai : Fin 3) :
    gadgetTransition (fin4EquivGadget si) ai =
      (finiteWeightPMF (fun s' : Fin 4 ↦
        if transBitTable.getD ((si.1 * 3 + ai.1) * 4 + s'.1) false then 1 else 0) si).map
        fin4EquivGadget := by
  have htab : ∀ (u : Fin 4) (a : Fin 3) (s' : Fin 4),
      (if transBitTable.getD ((u.1 * 3 + a.1) * 4 + s'.1) false then 1 else 0) =
        transNum u a s' := by decide
  have hsum : ∀ (u : Fin 4) (a : Fin 3),
      (∑ s' : Fin 4, transNum u a s') = if u.1 < 2 ∧ a.1 = 0 then 2 else 1 := by decide
  have hne : ∀ (u : Fin 4) (a : Fin 3), (∑ s' : Fin 4, transNum u a s') ≠ 0 := by decide
  rw [show (fun s' : Fin 4 ↦
    if transBitTable.getD ((si.1 * 3 + ai.1) * 4 + s'.1) false then 1 else 0) =
    transNum si ai from funext (htab si ai)]
  ext v; rw [PMF.map_apply, tsum_eq_single (fin4EquivGadget.symm v)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rw [finiteWeightPMF_apply_of_ne_zero _ _ (hne si ai), hsum si ai]
    fin_cases si <;> fin_cases ai <;> cases v <;> simp [fin4EquivGadget, transNum]
  · intro x hx; have hne' : v ≠ fin4EquivGadget x := fun h ↦ hx (by simp [h]); simp [hne']

private lemma single_localReward_eq (δNat : ℕ) (si : Fin 4) (ai : Fin 3) :
    ((if posRewardTable.getD (si.1 * 3 + ai.1) false then (1 : ℝ) else 0) -
      (if negRewardTable.getD (si.1 * 3 + ai.1) false then ((δNat + 1 : ℕ) : ℝ) else 0)) / 1 =
      gadgetReward 1 (δNat : ℝ) (fin4EquivGadget si) ai := by
  fin_cases si <;> fin_cases ai <;> simp [fin4EquivGadget, posRewardTable, negRewardTable] <;> ring

/-- Local state, action, and parent-action cardinalities in `mkReductionCompactMDP`. -/
lemma mkReductionCompactMDP_cards {H : SetCoverInstance} {L₃ w₃Nat δNat : ℕ} {i : ℕ}
    (hi : i < reductionNumVars H L₃) :
    (mkReductionCompactMDP H L₃ w₃Nat δNat).stateCard i = 4 ∧
      (mkReductionCompactMDP H L₃ w₃Nat δNat).actionCard i = 3 ∧
      (mkReductionCompactMDP H L₃ w₃Nat δNat).parentActCard i = 3 := by
  have h1 : (mkReductionCompactMDP H L₃ w₃Nat δNat).stateCard i = 4 := by
    rw [CompactFactoredMDP.stateCard_def]; exact congrArg (· + 1) (getD_map_range_aux _ _ _ hi)
  have h2 : (mkReductionCompactMDP H L₃ w₃Nat δNat).actionCard i = 3 := by
    rw [CompactFactoredMDP.actionCard_def]
    exact congrArg (· + 1) (getD_map_range_aux _ _ _ hi)
  refine ⟨h1, h2, ?_⟩
  rw [CompactFactoredMDP.parentActCard_def, CompactFactoredMDP.parentActIdx_def]
  have hp : (mkReductionCompactMDP H L₃ w₃Nat δNat).actParent.getD i i = i := rfl
  rw [hp]; change (if i < reductionNumVars H L₃ then
    (mkReductionCompactMDP H L₃ w₃Nat δNat).actionCard i else 1) = 3
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), h2]

/-- State-space equivalence between `mkReductionCompactMDP` and `Fin N → GadgetVertex`. -/
@[expose] noncomputable def mkCompactStateEquiv (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ) :
    (mkReductionCompactMDP H L₃ w₃Nat δNat).toFactoredMDP.StateSpace ≃
      (Fin (reductionNumVars H L₃) → GadgetVertex) :=
  Equiv.piCongrRight fun i ↦ (finCongr (mkReductionCompactMDP_cards i.2).1).trans fin4EquivGadget

/-- Action-space equivalence between `mkReductionCompactMDP` and `Fin N → Fin 3`. -/
@[expose] noncomputable def mkCompactActionEquiv (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ) :
    (mkReductionCompactMDP H L₃ w₃Nat δNat).toFactoredMDP.ActionSpace ≃
      (Fin (reductionNumVars H L₃) → Fin 3) :=
  Equiv.piCongrRight fun j ↦ finCongr (mkReductionCompactMDP_cards j.2).2.1

private lemma mkCompact_localActVal (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ)
    (a : (mkReductionCompactMDP H L₃ w₃Nat δNat).toFactoredMDP.ActionSpace)
    (i : Fin (reductionNumVars H L₃)) :
    (mkReductionCompactMDP H L₃ w₃Nat δNat).localActVal a i =
      (mkCompactActionEquiv H L₃ w₃Nat δNat a i).1 := by
  have hp : (mkReductionCompactMDP H L₃ w₃Nat δNat).actParent.getD i.1 i.1 = i.1 := rfl
  have hlt : i.1 < (mkReductionCompactMDP H L₃ w₃Nat δNat).numActionVars := i.2
  refine (CompactFactoredMDP.localActVal_def (mkReductionCompactMDP H L₃ w₃Nat δNat) a i).trans ?_
  rw [CompactFactoredMDP.parentActIdx_def]
  simp only [hp, hlt, ↓reduceDIte]; rfl

private lemma any_coverDisj_iff (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ)
    (s : (mkReductionCompactMDP H L₃ w₃Nat δNat).toFactoredMDP.StateSpace) (v : Fin H.numElems) :
    ((coverDisj H v.1).any fun p ↦
      decide (∃ h : p.1 < (mkReductionCompactMDP H L₃ w₃Nat δNat).numStateVars,
        (s ⟨p.1, h⟩).1 = p.2)) = true ↔
      tildeBits H L₃ (mkCompactStateEquiv H L₃ w₃Nat δNat s) v = fourBitC := by
  simp only [coverDisj, List.any_map, List.any_filter, List.any_eq_true, List.mem_range,
    Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, tildeBits_eq_fourBitC_iff]
  constructor
  · rintro ⟨j, hj, hbit, ⟨hN, hs⟩⟩; rw [setCoverBits_getD_entry H ⟨j, hj⟩ v] at hbit
    refine ⟨⟨j, hj⟩, of_decide_eq_true hbit, ?_⟩
    have hfin : finCongr (mkReductionCompactMDP_cards hN).1 (s ⟨j, hN⟩) = (2 : Fin 4) :=
      Fin.ext hs
    change fin4EquivGadget (finCongr (mkReductionCompactMDP_cards hN).1 (s ⟨j, hN⟩)) = .C
    rw [hfin]; rfl
  · rintro ⟨j, hv, hsC⟩; have hN : j.1 < (mkReductionCompactMDP H L₃ w₃Nat δNat).numStateVars :=
      (layer1Idx H L₃ j).2
    refine ⟨j.1, j.2, ?_, hN, ?_⟩
    · rw [setCoverBits_getD_entry H j v]; exact decide_eq_true hv
    · have h2 : fin4EquivGadget (finCongr (mkReductionCompactMDP_cards hN).1 (s ⟨j.1, hN⟩)) =
          fin4EquivGadget 2 := hsC
      exact congrArg Fin.val (fin4EquivGadget.injective h2)

private lemma mkReductionCompactMDP_init_eq (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ) :
    (piPMF fun _ : Fin (reductionNumVars H L₃) ↦ halfAB) =
      (mkReductionCompactMDP H L₃ w₃Nat δNat).toFactoredMDP.initialBelief.map
        (mkCompactStateEquiv H L₃ w₃Nat δNat) := by
  let M := mkReductionCompactMDP H L₃ w₃Nat δNat
  rw [CompactFactoredMDP.toFactoredMDP_initialBelief]
  refine piPMF_map_piCongrRight _ M.localInitBelief (fun _ ↦ halfAB) fun i ↦ ?_
  have hc := (mkReductionCompactMDP_cards (H := H) (L₃ := L₃) (w₃Nat := w₃Nat) (δNat := δNat)
    i.2).1
  have hoff : (∑ k ∈ Finset.range i.1, M.stateCard k) = 4 * i.1 := by
    trans ∑ _k ∈ Finset.range i.1, 4
    · exact Finset.sum_congr rfl fun k hk ↦
        (mkReductionCompactMDP_cards (Nat.lt_trans (Finset.mem_range.mp hk) i.2)).1
    · simp [Nat.mul_comm]
  have hcomp : (M.localInitBelief i).map ((finCongr hc).trans fin4EquivGadget) =
      ((M.localInitBelief i).map (finCongr hc)).map fin4EquivGadget := by rw [PMF.map_comp]; rfl
  rw [single_initPMF_map, hcomp]; congr 1
  rw [CompactFactoredMDP.localInitBelief_def]; symm
  refine finiteWeightPMF_map_finCongr hc _ (fun s : Fin 4 ↦ if s.1 < 2 then 1 else 0)
    _ (0 : Fin 4) (fun x ↦ ?_) (Fin.ext rfl)
  have hx4 : x.1 < 4 := hc ▸ x.2
  have hi_lt : i.1 < reductionNumVars H L₃ := i.2
  have hlt : 4 * i.1 + x.1 < 4 * reductionNumVars H L₃ := by omega
  rw [hoff]; change ((List.range (4 * reductionNumVars H L₃)).map
    (fun idx ↦ if idx % 4 < 2 then 1 else 0)).getD (4 * i.1 + x.1) 0 = _
  rw [getD_map_range_aux _ _ _ hlt, show (4 * i.1 + x.1) % 4 = x.1 by omega]; rfl

private lemma mkReductionCompactMDP_trans_eq (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ) :
    let M := mkReductionCompactMDP H L₃ w₃Nat δNat
    let eS := mkCompactStateEquiv H L₃ w₃Nat δNat
    let eA := mkCompactActionEquiv H L₃ w₃Nat δNat
    ∀ s a, (piPMF fun i ↦ gadgetTransition (eS s i) (eA a i)) =
      (M.toFactoredMDP.transition s a).map eS := by
  intro M eS eA s a; rw [CompactFactoredMDP.toFactoredMDP_transition]
  refine piPMF_map_piCongrRight _ (fun i ↦ M.localTransition i (s i) (M.localActVal a i))
    (fun i ↦ gadgetTransition (eS s i) (eA a i)) fun i ↦ ?_
  have hcards := mkReductionCompactMDP_cards (H := H) (L₃ := L₃) (w₃Nat := w₃Nat) (δNat := δNat) i.2
  have hc := hcards.1; have hp := hcards.2.2
  have hoff : (∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k * M.stateCard k) =
      48 * i.1 := by
    trans ∑ _k ∈ Finset.range i.1, 48
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hck := mkReductionCompactMDP_cards (H := H) (L₃ := L₃) (w₃Nat := w₃Nat) (δNat := δNat)
        (Nat.lt_trans (Finset.mem_range.mp hk) i.2)
      rw [hck.1, hck.2.2]
    · simp [Nat.mul_comm]
  let si : Fin 4 := finCongr hc (s i); let ai : Fin 3 := eA a i
  have hcomp : (M.localTransition i (s i) (M.localActVal a i)).map
      ((finCongr hc).trans fin4EquivGadget) =
      ((M.localTransition i (s i) (M.localActVal a i)).map (finCongr hc)).map fin4EquivGadget := by
    rw [PMF.map_comp]; rfl
  change gadgetTransition (fin4EquivGadget si) ai = _
  rw [single_transPMF_map si ai, hcomp]; congr 1
  have hloc : M.localTransition i (s i) (M.localActVal a i) =
      finiteWeightPMF (fun s' : Fin (M.stateCard i.1) ↦
        M.transWeights.getD ((∑ k ∈ Finset.range i.1,
          M.stateCard k * M.parentActCard k * M.stateCard k) +
            ((s i).1 * M.parentActCard i.1 + M.localActVal a i) * M.stateCard i.1 + s'.1) 0)
        (s i) :=
    CompactFactoredMDP.localTransition_def M i (s i) (M.localActVal a i)
  rw [hloc]
  refine (finiteWeightPMF_map_finCongr hc _ _ _ _ (fun x ↦ ?_) (Fin.ext rfl)).symm
  have hsi : (s i).1 = si.1 := rfl; have hx4 : x.1 < 4 := hc ▸ x.2
  have hinner : (si.1 * 3 + ai.1) * 4 + x.1 < 48 := by have := si.2; have := ai.2; omega
  have hi_lt : i.1 < reductionNumVars H L₃ := i.2
  have hlt : 48 * i.1 + (si.1 * 3 + ai.1) * 4 + x.1 < 48 * reductionNumVars H L₃ := by omega
  have hidx : (∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k * M.stateCard k) +
      ((s i).1 * M.parentActCard i.1 + M.localActVal a i) * M.stateCard i.1 + x.1 =
      48 * i.1 + (si.1 * 3 + ai.1) * 4 + x.1 := by
    rw [hoff, hsi, hp, mkCompact_localActVal H L₃ w₃Nat δNat a i, hc]
  rw [hidx]; change ((List.range (48 * reductionNumVars H L₃)).map
    (fun idx ↦ if transBitTable.getD (idx % 48) false then 1 else 0)).getD _ 0 = _
  rw [getD_map_range_aux _ _ _ hlt,
    show (48 * i.1 + (si.1 * 3 + ai.1) * 4 + x.1) % 48 = (si.1 * 3 + ai.1) * 4 + x.1 by omega]
  rfl

private lemma mkReductionCompactMDP_rew_eq (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ) :
    let M := mkReductionCompactMDP H L₃ w₃Nat δNat
    let eS := mkCompactStateEquiv H L₃ w₃Nat δNat
    let eA := mkCompactActionEquiv H L₃ w₃Nat δNat
    ∀ s a, reductionReward H L₃ 1 (δNat : ℝ) (w₃Nat : ℝ) (eS s) (eA a) =
      M.toFactoredMDP.reward s a := by
  intro M eS eA s a; rw [reductionReward_def, CompactFactoredMDP.toFactoredMDP_reward]
  have heval : M.evalReward s a =
      (∑ i : Fin M.numStateVars,
        let idx := (∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k) +
          (s i).1 * M.parentActCard i.1 + M.localActVal a i
        ((M.localRewardPos.getD idx 0 : ℝ) - (M.localRewardNeg.getD idx 0 : ℝ)) /
          M.rewardDenom) +
      ((M.clauseRewards.map fun c ↦
        if M.evalStateClause s c.2 then (c.1 : ℝ) / M.rewardDenom else 0).sum) :=
    CompactFactoredMDP.evalReward_def M s a
  have hden : M.rewardDenom = 1 := by
    rw [CompactFactoredMDP.rewardDenom_def]
    norm_num [M, mkReductionCompactMDP, mkReductionCompactDynamics]
  have hlocal : (∑ i : Fin M.numStateVars,
      let idx := (∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k) +
        (s i).1 * M.parentActCard i.1 + M.localActVal a i
      ((M.localRewardPos.getD idx 0 : ℝ) - (M.localRewardNeg.getD idx 0 : ℝ)) / M.rewardDenom) =
      ∑ j : Fin H.numSets, gadgetReward 1 (δNat : ℝ) (eS s (layer1Idx H L₃ j))
        (eA a (layer1Idx H L₃ j)) := by
    have hterm : ∀ i : Fin M.numStateVars,
        let idx := (∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k) +
          (s i).1 * M.parentActCard i.1 + M.localActVal a i
        ((M.localRewardPos.getD idx 0 : ℝ) - (M.localRewardNeg.getD idx 0 : ℝ)) / M.rewardDenom =
          if i.1 < H.numSets then gadgetReward 1 (δNat : ℝ) (eS s ⟨i.1, i.2⟩)
            (eA a ⟨i.1, i.2⟩) else 0 := by
      intro i; have hcards := mkReductionCompactMDP_cards (H := H) (L₃ := L₃) (w₃Nat := w₃Nat)
        (δNat := δNat) i.2
      have hc := hcards.1; have hp := hcards.2.2
      have hoff : (∑ k ∈ Finset.range i.1, M.stateCard k * M.parentActCard k) = 12 * i.1 := by
        trans ∑ _k ∈ Finset.range i.1, 12
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hck := mkReductionCompactMDP_cards (H := H) (L₃ := L₃) (w₃Nat := w₃Nat)
            (δNat := δNat) (Nat.lt_trans (Finset.mem_range.mp hk) i.2)
          rw [hck.1, hck.2.2]
        · simp [Nat.mul_comm]
      let si : Fin 4 := finCongr hc (s i); let ai : Fin 3 := eA a ⟨i.1, i.2⟩
      have hsi : (s i).1 = si.1 := rfl
      have hinner : si.1 * 3 + ai.1 < 12 := by have := si.2; have := ai.2; omega
      have hact : M.localActVal a i = ai.1 := mkCompact_localActVal H L₃ w₃Nat δNat a ⟨i.1, i.2⟩
      dsimp only; rw [hoff, hp, hact, hsi, hden]
      by_cases hi : i.1 < H.numSets
      · simp only [hi, ↓reduceIte]
        have hlt : 12 * i.1 + si.1 * 3 + ai.1 < 12 * H.numSets := by omega
        have hmod : (12 * i.1 + si.1 * 3 + ai.1) % 12 = si.1 * 3 + ai.1 := by omega
        have hpos : M.localRewardPos.getD (12 * i.1 + si.1 * 3 + ai.1) 0 =
            if posRewardTable.getD (si.1 * 3 + ai.1) false then 1 else 0 := by
          change ((List.range (12 * H.numSets)).map _).getD _ 0 = _
          rw [getD_map_range_aux _ _ _ hlt, hmod]
        have hneg : M.localRewardNeg.getD (12 * i.1 + si.1 * 3 + ai.1) 0 =
            if negRewardTable.getD (si.1 * 3 + ai.1) false then δNat + 1 else 0 := by
          change ((List.range (12 * H.numSets)).map _).getD _ 0 = _
          rw [getD_map_range_aux _ _ _ hlt, hmod]
        rw [hpos, hneg]
        change _ = gadgetReward 1 (δNat : ℝ) (fin4EquivGadget si) ai
        rw [← single_localReward_eq δNat si ai]; congr 1; congr 1 <;> (split_ifs <;> simp)
      · simp only [hi, ↓reduceIte]
        have hge : 12 * H.numSets ≤ 12 * i.1 + si.1 * 3 + ai.1 := by omega
        rw [show M.localRewardPos.getD (12 * i.1 + si.1 * 3 + ai.1) 0 = 0 from
          getD_map_range_ge _ _ _ hge, show M.localRewardNeg.getD (12 * i.1 + si.1 * 3 + ai.1) 0 = 0
          from getD_map_range_ge _ _ _ hge]
        simp
    change (∑ i : Fin (reductionNumVars H L₃), _) = _
    rw [Finset.sum_congr rfl fun i _ ↦ hterm ⟨i.1, i.2⟩, sum_reductionCoord]
    rw [Finset.sum_congr rfl (g := fun j ↦ gadgetReward 1 (δNat : ℝ) (eS s (layer1Idx H L₃ j))
        (eA a (layer1Idx H L₃ j))) fun j _ ↦ by
        simp only [layer1Idx_val, j.2, ↓reduceIte]
        exact congrArg₂ (gadgetReward 1 (δNat : ℝ))
          (congrArg (eS s) (Fin.ext rfl)) (congrArg (eA a) (Fin.ext rfl)),
      Finset.sum_eq_zero (f := fun v ↦ if (layer2Idx H L₃ v).1 < H.numSets then
        gadgetReward 1 (δNat : ℝ) (eS s (layer2Idx H L₃ v)) (eA a (layer2Idx H L₃ v)) else 0)
        fun v _ ↦ by simp [show ¬(H.numSets + v.1 < H.numSets) by omega],
      Finset.sum_eq_zero (f := fun ℓ ↦ if (layer3Idx H L₃ ℓ).1 < H.numSets then
        gadgetReward 1 (δNat : ℝ) (eS s (layer3Idx H L₃ ℓ)) (eA a (layer3Idx H L₃ ℓ)) else 0)
        fun ℓ _ ↦ by simp [show ¬(H.numSets + H.numElems + ℓ.1 < H.numSets) by omega],
      add_zero, add_zero]
  have hclauses : (M.clauseRewards.map fun c ↦
      if M.evalStateClause s c.2 then (c.1 : ℝ) / M.rewardDenom else 0).sum =
      (∑ v : Fin H.numElems, reductionLayer2Reward H L₃ 1 (eS s) v) +
        (L₃ : ℝ) * reductionLayer3Reward H L₃ (w₃Nat : ℝ) (eS s) := by
    have hcr : M.clauseRewards = ((List.range H.numElems).map fun v ↦ (1, [coverDisj H v])) ++
        List.replicate L₃ (w₃Nat, (List.range H.numElems).map (coverDisj H)) := rfl
    rw [hcr, List.map_append, List.sum_append, List.map_map, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, hden]; congr 1
    · rw [list_sum_map_range]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcl : M.evalStateClause s [coverDisj H v.1] = true ↔
          tildeBits H L₃ (eS s) v = fourBitC := by
        rw [CompactFactoredMDP.evalStateClause_def M s [coverDisj H v.1],
          List.all_cons, List.all_nil, Bool.and_true]
        exact any_coverDisj_iff H L₃ w₃Nat δNat s v
      simp only [Function.comp_apply, reductionLayer2Reward, div_one, Nat.cast_one, hcl]
    · congr 1
      have hcl3 : M.evalStateClause s ((List.range H.numElems).map (coverDisj H)) = true ↔
          ∀ v : Fin H.numElems, tildeBits H L₃ (eS s) v = fourBitC := by
        rw [CompactFactoredMDP.evalStateClause_def M s ((List.range H.numElems).map (coverDisj H))]
        simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply]
        exact ⟨fun hall v ↦ (any_coverDisj_iff H L₃ w₃Nat δNat s v).mp (hall v.1 v.2),
          fun hall v hv ↦ (any_coverDisj_iff H L₃ w₃Nat δNat s ⟨v, hv⟩).mpr (hall ⟨v, hv⟩)⟩
      simp only [reductionLayer3Reward, div_one, hcl3]
  rw [heval, hlocal, hclauses, add_assoc]

/-- Exact componentwise semantic equivalence between `mkReductionCompactMDP` and the
3-layer `SetCover` factored MDP `reductionFactoredMDP`. -/
lemma mkReductionCompactMDP_equiv (H : SetCoverInstance) (L₃ w₃Nat δNat : ℕ) :
    let M := mkReductionCompactMDP H L₃ w₃Nat δNat
    let eS := mkCompactStateEquiv H L₃ w₃Nat δNat
    let eA := mkCompactActionEquiv H L₃ w₃Nat δNat
    (M.toFactoredMDP.discount = (1 / 2 : ℝ)) ∧
    ((piPMF fun _ : Fin (reductionNumVars H L₃) ↦ halfAB) = M.toFactoredMDP.initialBelief.map eS) ∧
    (∀ s a, (piPMF fun i ↦ gadgetTransition (eS s i) (eA a i)) =
      (M.toFactoredMDP.transition s a).map eS) ∧
    (∀ s a, reductionReward H L₃ 1 (δNat : ℝ) (w₃Nat : ℝ) (eS s) (eA a) =
      M.toFactoredMDP.reward s a) := by
  refine ⟨?_, mkReductionCompactMDP_init_eq H L₃ w₃Nat δNat,
    mkReductionCompactMDP_trans_eq H L₃ w₃Nat δNat, mkReductionCompactMDP_rew_eq H L₃ w₃Nat δNat⟩
  rw [CompactFactoredMDP.toFactoredMDP_discount, CompactFactoredMDP.discountVal_def]
  simp [mkReductionCompactMDP, mkReductionCompactDynamics]; norm_num

/-- Exact componentwise semantic equivalence between `mkReductionCompactActuator` and the
3-layer `SetCover` actuator-selection factored MDP `reductionActuatorFactoredMDP` (with
deterministic initial state $s_0 = A$). -/
lemma mkReductionCompactActuator_equiv (H : SetCoverInstance) (k L₃ w₃Nat δNat : ℕ)
    (uniform : Bool) :
    let I := mkReductionCompactActuator H k L₃ w₃Nat δNat uniform
    let eS := mkCompactStateEquiv H L₃ w₃Nat δNat
    let eA := mkCompactActionEquiv H L₃ w₃Nat δNat
    (I.toFactoredMDP.discount = (1 / 2 : ℝ)) ∧
    ((PMF.pure fun _ : Fin (reductionNumVars H L₃) ↦ GadgetVertex.A) =
      I.toFactoredMDP.initialBelief.map eS) ∧
    (∀ s a, (piPMF fun i ↦ gadgetTransition (eS s i) (eA a i)) =
      (I.toFactoredMDP.transition s a).map eS) ∧
    (∀ s a, reductionReward H L₃ 1 (δNat : ℝ) (w₃Nat : ℝ) (eS s) (eA a) =
      I.toFactoredMDP.reward s a) := by
  refine ⟨?_, ?_, mkReductionCompactMDP_trans_eq H L₃ w₃Nat δNat,
    mkReductionCompactMDP_rew_eq H L₃ w₃Nat δNat⟩
  · rw [CompactActuatorInstance.toFactoredMDP_discount, CompactFactoredDynamics.discountVal_def]
    simp [mkReductionCompactActuator, mkReductionCompactDynamics]; norm_num
  · let s₀ : (mkReductionCompactMDP H L₃ w₃Nat δNat).toFactoredMDP.StateSpace :=
      (mkReductionCompactActuator H k L₃ w₃Nat δNat uniform).initState
    have hinit :
        (mkReductionCompactActuator H k L₃ w₃Nat δNat uniform).toFactoredMDP.initialBelief =
          PMF.pure s₀ := rfl
    rw [hinit, PMF.pure_map]; congr 1
end SemanticEquivalence
end Papers.arxiv_2407_07310
