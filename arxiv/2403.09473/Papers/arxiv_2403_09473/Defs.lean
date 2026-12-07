module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Couthures, Thomas Mongaillard,
   Vineeth S. Varma, Samson Lasaulce, Irinel-Constantin Morărescu, "Analysis of a continuous
   opinion and discrete action dynamics model coupled with an external dynamics" (compiled title:
   "Analysis of a continuous opinion and discrete action dynamics model coupled with an external
   observation dynamics"), arXiv:2403.09473v3, https://arxiv.org/abs/2403.09473, DOI:
   https://doi.org/10.23919/ECC64448.2024.10591291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Coupled CODA and External Observation Dynamics: Model Definitions

Model definitions and foundational APIs for the discrete-time continuous opinion and discrete
action (CODA) multi-agent dynamics coupled with a linear pollution observation signal
(`arXiv:2403.09473v3`, `main_arxiv.tex`).

## Main declarations

- **In-neighborhood finset and binary actions**:
  `Dynamics.inNeighborFinset`, `Dynamics.IsBinaryAction`.
- **Hysteretic opinion and environment quantizers**:
  `Dynamics.initOpinionAction`, `Dynamics.opinionActionStep`,
  `Dynamics.initEnvAction`, `Dynamics.envActionStep`.
- **Action partitions and neighbor counts**:
  `Dynamics.posAgentFinset`, `Dynamics.negAgentFinset`, `Dynamics.posCount`, `Dynamics.negCount`,
  `Dynamics.posNeighborFinset`, `Dynamics.negNeighborFinset`,
  `Dynamics.posNeighborCount`, `Dynamics.negNeighborCount`.
- **Emissions and pollution dynamics**:
  `Dynamics.agentEmission`, `Dynamics.pollutionStep`,
  `Dynamics.pollutionStep_eq_posCount_negCount`.
- **Cubic opinion map, effective field, and CODA opinion step**:
  `Dynamics.cubicOpinionMap`, `Dynamics.effectiveField`, `Dynamics.opinionStep`,
  `Dynamics.opinionStep_eq_cubicOpinionMap`.
- **Off-border assumption, trajectories, state-space map, and asymptotic predicates**:
  `Dynamics.IsOffBorderInitial`, `Dynamics.decoupledState`, `Dynamics.decoupledOpinion`,
  `Dynamics.decoupledAction`, `Dynamics.decoupledEffectiveField`, `Dynamics.coupledFullStep`,
  `Dynamics.coupledState`, `Dynamics.coupledOpinion`, `Dynamics.coupledAction`,
  `Dynamics.coupledPollution`, `Dynamics.coupledEnvAction`, `Dynamics.coupledEffectiveField`,
  `Dynamics.coupledMap`, `Dynamics.coupledMap_iterate_eq_of_nonzero_and_ne`,
  `Dynamics.IsEventuallyConstant`, `Dynamics.IsStationarySeq`, `Dynamics.ConvergesToLimitCycle`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2403.09473v3`):
  - Section 2:
    - In-neighborhood $\mathcal{N}_i$ and in-degree $n_i$: `Dynamics.inNeighborFinset`,
      `Dynamics.card_inNeighborFinset`.
    - Binary action set $\{-1, 1\}$ and hysteretic opinion quantizer $q_i(k)$:
      `Dynamics.IsBinaryAction`, `Dynamics.initOpinionAction`, `Dynamics.opinionActionStep`.
    - Agent emissions: `Dynamics.agentEmission`.
    - Pollution dynamics: `Dynamics.pollutionStep`.
    - Observation signal quantizer $q_p(k)$: `Dynamics.initEnvAction`, `Dynamics.envActionStep`.
    - CODA opinion dynamics: `Dynamics.opinionStep`.
    - Action partitions $\mathcal{N}^+(k), \mathcal{N}^-(k), \mathcal{N}_i^+(k), \mathcal{N}_i^-(k)$
      and counts $n^+(k), n^-(k), n_i^+(k), n_i^-(k)$: `Dynamics.posAgentFinset`,
      `Dynamics.negAgentFinset`, `Dynamics.posCount`, `Dynamics.negCount`,
      `Dynamics.posNeighborFinset`, `Dynamics.negNeighborFinset`, `Dynamics.posNeighborCount`,
      `Dynamics.negNeighborCount`.
  - Section 3:
    - Standing Assumption 1: `Dynamics.IsOffBorderInitial`.
    - Effective field $f_i(k)$ and rewritten CODA update: `Dynamics.effectiveField`,
      `Dynamics.cubicOpinionMap`, `Dynamics.opinionStep_eq_cubicOpinionMap`.
    - Rewritten pollution update: `Dynamics.pollutionStep_eq_posCount_negCount`.
    - Stationarity and convergence to a limit cycle of length $m$:
      `Dynamics.IsEventuallyConstant`, `Dynamics.IsStationarySeq`, `Dynamics.ConvergesToLimitCycle`.

## Formalization Notes

None in Section 2 model definitions or Standing Assumption 1.
-/

@[expose] public section

namespace Papers.arxiv_2403_09473

namespace Dynamics

open Finset

section InNeighborhood

variable {V : Type*} [Fintype V]

/-- The finset of in-neighbors `{j | G.Adj j i}` influencing agent `i` in the interaction digraph
`G`. -/
noncomputable def inNeighborFinset (G : Digraph V) (i : V) : Finset V := by
  classical exact Finset.univ.filter (fun j ↦ G.Adj j i)

/-- Definitional unfolding of `Dynamics.inNeighborFinset`. -/
lemma inNeighborFinset_def (G : Digraph V) (i : V) :
    inNeighborFinset G i = @Finset.filter V (fun j ↦ G.Adj j i) (Classical.decPred _)
      Finset.univ := rfl

@[simp, grind =]
theorem mem_inNeighborFinset {G : Digraph V} {i j : V} :
    j ∈ inNeighborFinset G i ↔ G.Adj j i := by
  classical simp [inNeighborFinset]

@[simp]
theorem coe_inNeighborFinset (G : Digraph V) (i : V) :
    (inNeighborFinset G i : Set V) = G.inNeighborSet i := by
  ext j; simp

@[simp, grind =]
theorem card_inNeighborFinset (G : Digraph V) (i : V) :
    #(inNeighborFinset G i) = G.inDegree i := by
  rw [← Set.ncard_coe_finset, coe_inNeighborFinset, Digraph.inDegree_eq_ncard]

/-- An agent `i` has a nonempty in-neighborhood if and only if its in-degree is positive. -/
theorem inNeighborFinset_nonempty_iff {G : Digraph V} {i : V} :
    (inNeighborFinset G i).Nonempty ↔ 0 < G.inDegree i := by
  rw [← Finset.card_pos, card_inNeighborFinset]

end InNeighborhood

section BinaryAction
/-- Predicate expressing that `a : ℝ` belongs to the binary action set `{-1, 1}`. -/
def IsBinaryAction (a : ℝ) : Prop := a = 1 ∨ a = -1
/-- Definitional unfolding of `Dynamics.IsBinaryAction`. -/
lemma isBinaryAction_def (a : ℝ) : IsBinaryAction a = (a = 1 ∨ a = -1) := rfl
@[grind =] theorem isBinaryAction_iff {a : ℝ} : IsBinaryAction a ↔ a = 1 ∨ a = -1 := .rfl
@[simp] theorem isBinaryAction_one : IsBinaryAction 1 := .inl rfl
@[simp] theorem isBinaryAction_neg_one : IsBinaryAction (-1) := .inr rfl
/-- Any binary action `a ∈ {-1, 1}` satisfies `|a| = 1`. -/
theorem IsBinaryAction.abs_eq_one {a : ℝ} (ha : IsBinaryAction a) : |a| = 1 := by
  rcases ha with rfl | rfl <;> norm_num
/-- Any binary action `a ∈ {-1, 1}` satisfies `a ^ 2 = 1`. -/
theorem IsBinaryAction.sq_eq_one {a : ℝ} (ha : IsBinaryAction a) : a ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num
/-- Any binary action lies in `[-1, 1]`. -/
theorem IsBinaryAction.mem_Icc {a : ℝ} (ha : IsBinaryAction a) : a ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases ha with rfl | rfl <;> constructor <;> norm_num
/-- A binary action is nonzero. -/
theorem IsBinaryAction.ne_zero {a : ℝ} (ha : IsBinaryAction a) : a ≠ 0 := by
  rcases ha with rfl | rfl <;> norm_num
/-- For a binary action `a`, `a = -1` holds if and only if `a ≠ 1`. -/
theorem IsBinaryAction.eq_neg_one_iff_ne_one {a : ℝ} (ha : IsBinaryAction a) :
    a = -1 ↔ a ≠ 1 := by
  rcases ha with rfl | rfl <;> norm_num
/-- For a binary action `a`, `a = 1` holds if and only if `a ≠ -1`. -/
theorem IsBinaryAction.eq_one_iff_ne_neg_one {a : ℝ} (ha : IsBinaryAction a) :
    a = 1 ↔ a ≠ -1 := by
  rcases ha with rfl | rfl <;> norm_num
/-- Negation preserves binary actions. -/
theorem IsBinaryAction.neg {a : ℝ} (ha : IsBinaryAction a) : IsBinaryAction (-a) := by
  rcases ha with rfl | rfl <;> simp
end BinaryAction

section Quantizers
/-- Initial opinion quantizer assigning `1` when `0 ≤ θ₀` and `-1` when `θ₀ < 0`. -/
noncomputable def initOpinionAction (θ₀ : ℝ) : ℝ := if 0 ≤ θ₀ then 1 else -1
/-- Definitional unfolding of `Dynamics.initOpinionAction`. -/
lemma initOpinionAction_def (θ₀ : ℝ) :
    initOpinionAction θ₀ = if 0 ≤ θ₀ then 1 else -1 := rfl
@[simp] theorem isBinaryAction_initOpinionAction (θ₀ : ℝ) :
    IsBinaryAction (initOpinionAction θ₀) := by rw [initOpinionAction_def]; split_ifs <;> simp
/-- If `0 ≤ θ₀`, then `initOpinionAction θ₀ = 1`. -/
theorem initOpinionAction_of_nonneg {θ₀ : ℝ} (hθ : 0 ≤ θ₀) : initOpinionAction θ₀ = 1 :=
  ite_eq_left hθ
/-- If `0 < θ₀`, then `initOpinionAction θ₀ = 1`. -/
theorem initOpinionAction_of_pos {θ₀ : ℝ} (hθ : 0 < θ₀) : initOpinionAction θ₀ = 1 :=
  initOpinionAction_of_nonneg hθ.le
/-- If `θ₀ < 0`, then `initOpinionAction θ₀ = -1`. -/
theorem initOpinionAction_of_neg {θ₀ : ℝ} (hθ : θ₀ < 0) : initOpinionAction θ₀ = -1 :=
  ite_eq_right (not_le.mpr hθ)
/-- `initOpinionAction θ₀ = 1` if and only if `0 ≤ θ₀`. -/
theorem initOpinionAction_eq_one_iff {θ₀ : ℝ} : initOpinionAction θ₀ = 1 ↔ 0 ≤ θ₀ := by
  rw [initOpinionAction_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h
/-- `initOpinionAction θ₀ = -1` if and only if `θ₀ < 0`. -/
theorem initOpinionAction_eq_neg_one_iff {θ₀ : ℝ} : initOpinionAction θ₀ = -1 ↔ θ₀ < 0 := by
  rw [initOpinionAction_def]; split_ifs with h
  · exact iff_of_false (by norm_num) (not_lt.mpr h)
  · exact iff_of_true rfl (lt_of_not_ge h)
/-- When `θ₀ ≠ 0`, `initOpinionAction θ₀ = 1` if and only if `0 < θ₀`. -/
theorem initOpinionAction_eq_one_iff_of_ne_zero {θ₀ : ℝ} (hθ : θ₀ ≠ 0) :
    initOpinionAction θ₀ = 1 ↔ 0 < θ₀ := by
  rw [initOpinionAction_eq_one_iff, le_iff_lt_or_eq]
  exact ⟨fun h ↦ h.resolve_right hθ.symm, .inl⟩
/-- When `θ₀ ≠ 0`, `initOpinionAction θ₀ = -1` if and only if `θ₀ ≤ 0`. -/
theorem initOpinionAction_eq_neg_one_iff_of_ne_zero {θ₀ : ℝ} (hθ : θ₀ ≠ 0) :
    initOpinionAction θ₀ = -1 ↔ θ₀ ≤ 0 := by
  rw [initOpinionAction_eq_neg_one_iff, le_iff_lt_or_eq]
  exact ⟨.inl, fun h ↦ h.resolve_right hθ⟩

/-- Hysteretic opinion quantizer at positive time: outputs `1` for `0 < θ`, `-1` for `θ < 0`, and
retains the previous action `qPrev` when `θ = 0`. -/
noncomputable def opinionActionStep (qPrev θ : ℝ) : ℝ :=
  if 0 < θ then 1 else if θ < 0 then -1 else qPrev
/-- Definitional unfolding of `Dynamics.opinionActionStep`. -/
lemma opinionActionStep_def (qPrev θ : ℝ) :
    opinionActionStep qPrev θ = if 0 < θ then 1 else if θ < 0 then -1 else qPrev := rfl
/-- If `0 < θ`, then `opinionActionStep qPrev θ = 1`. -/
theorem opinionActionStep_of_pos (qPrev : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    opinionActionStep qPrev θ = 1 := ite_eq_left hθ
/-- If `θ < 0`, then `opinionActionStep qPrev θ = -1`. -/
theorem opinionActionStep_of_neg (qPrev : ℝ) {θ : ℝ} (hθ : θ < 0) :
    opinionActionStep qPrev θ = -1 := by
  rw [opinionActionStep_def, ite_eq_right (not_lt.mpr hθ.le), ite_eq_left hθ]
@[simp] theorem opinionActionStep_zero (qPrev : ℝ) : opinionActionStep qPrev 0 = qPrev := by
  simp [opinionActionStep_def]
/-- `opinionActionStep qPrev θ` is a binary action whenever `qPrev` is a binary action. -/
theorem IsBinaryAction.opinionActionStep {qPrev : ℝ} (hq : IsBinaryAction qPrev) (θ : ℝ) :
    IsBinaryAction (Dynamics.opinionActionStep qPrev θ) := by
  rw [opinionActionStep_def]; split_ifs
  · exact isBinaryAction_one
  · exact isBinaryAction_neg_one
  · exact hq
/-- Characterization of `opinionActionStep qPrev θ = 1` for a binary previous action `qPrev`. -/
theorem IsBinaryAction.opinionActionStep_eq_one_iff {qPrev : ℝ} (hq : IsBinaryAction qPrev)
    (θ : ℝ) :
    Dynamics.opinionActionStep qPrev θ = 1 ↔ 0 < θ ∨ (θ = 0 ∧ qPrev = 1) := by
  rcases hq with rfl | rfl <;> rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [opinionActionStep_of_neg _ hlt]
    exact iff_of_false (by norm_num) (by rintro (h | ⟨rfl, _⟩) <;> linarith)
  · simp
  · rw [opinionActionStep_of_pos _ hgt]; exact iff_of_true rfl (.inl hgt)
  · rw [opinionActionStep_of_neg _ hlt]
    exact iff_of_false (by norm_num) (by rintro (h | ⟨rfl, _⟩) <;> linarith)
  · simp
  · rw [opinionActionStep_of_pos _ hgt]; exact iff_of_true rfl (.inl hgt)
/-- Characterization of `opinionActionStep qPrev θ = -1` for a binary previous action `qPrev`. -/
theorem IsBinaryAction.opinionActionStep_eq_neg_one_iff {qPrev : ℝ} (hq : IsBinaryAction qPrev)
    (θ : ℝ) :
    Dynamics.opinionActionStep qPrev θ = -1 ↔ θ < 0 ∨ (θ = 0 ∧ qPrev = -1) := by
  rcases hq with rfl | rfl <;> rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [opinionActionStep_of_neg _ hlt]; exact iff_of_true rfl (.inl hlt)
  · simp
  · rw [opinionActionStep_of_pos _ hgt]
    exact iff_of_false (by norm_num) (by rintro (h | ⟨rfl, _⟩) <;> linarith)
  · rw [opinionActionStep_of_neg _ hlt]; exact iff_of_true rfl (.inl hlt)
  · simp
  · rw [opinionActionStep_of_pos _ hgt]
    exact iff_of_false (by norm_num) (by rintro (h | ⟨rfl, _⟩) <;> linarith)
/-- Away from `0`, `opinionActionStep qPrev θ` agrees with `initOpinionAction θ`. -/
theorem opinionActionStep_eq_initOpinionAction_of_ne_zero (qPrev : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    opinionActionStep qPrev θ = initOpinionAction θ := by
  rcases lt_or_gt_of_ne hθ with hlt | hgt
  · rw [opinionActionStep_of_neg qPrev hlt, initOpinionAction_of_neg hlt]
  · rw [opinionActionStep_of_pos qPrev hgt, initOpinionAction_of_pos hgt]

/-- Initial environment observation quantizer relative to threshold `pbar`: assigns `-1` when
`pbar < p₀` and `1` when `p₀ ≤ pbar`. -/
noncomputable def initEnvAction (pbar p₀ : ℝ) : ℝ := if pbar < p₀ then -1 else 1
/-- Definitional unfolding of `Dynamics.initEnvAction`. -/
lemma initEnvAction_def (pbar p₀ : ℝ) :
    initEnvAction pbar p₀ = if pbar < p₀ then -1 else 1 := rfl
@[simp] theorem isBinaryAction_initEnvAction (pbar p₀ : ℝ) :
    IsBinaryAction (initEnvAction pbar p₀) := by rw [initEnvAction_def]; split_ifs <;> simp
/-- If `pbar < p₀`, then `initEnvAction pbar p₀ = -1`. -/
theorem initEnvAction_of_gt {pbar p₀ : ℝ} (hp : pbar < p₀) : initEnvAction pbar p₀ = -1 :=
  ite_eq_left hp
/-- If `p₀ ≤ pbar`, then `initEnvAction pbar p₀ = 1`. -/
theorem initEnvAction_of_le {pbar p₀ : ℝ} (hp : p₀ ≤ pbar) : initEnvAction pbar p₀ = 1 :=
  ite_eq_right (not_lt.mpr hp)
/-- If `p₀ < pbar`, then `initEnvAction pbar p₀ = 1`. -/
theorem initEnvAction_of_lt {pbar p₀ : ℝ} (hp : p₀ < pbar) : initEnvAction pbar p₀ = 1 :=
  initEnvAction_of_le hp.le
/-- `initEnvAction pbar p₀ = -1` if and only if `pbar < p₀`. -/
theorem initEnvAction_eq_neg_one_iff {pbar p₀ : ℝ} :
    initEnvAction pbar p₀ = -1 ↔ pbar < p₀ := by
  rw [initEnvAction_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h
/-- `initEnvAction pbar p₀ = 1` if and only if `p₀ ≤ pbar`. -/
theorem initEnvAction_eq_one_iff {pbar p₀ : ℝ} :
    initEnvAction pbar p₀ = 1 ↔ p₀ ≤ pbar := by
  rw [initEnvAction_def]; split_ifs with h
  · exact iff_of_false (by norm_num) (not_le.mpr h)
  · exact iff_of_true rfl (le_of_not_gt h)
/-- When `p₀ ≠ pbar`, `initEnvAction pbar p₀ = -1` if and only if `pbar ≤ p₀`. -/
theorem initEnvAction_eq_neg_one_iff_of_ne {pbar p₀ : ℝ} (hp : p₀ ≠ pbar) :
    initEnvAction pbar p₀ = -1 ↔ pbar ≤ p₀ := by
  rw [initEnvAction_eq_neg_one_iff, le_iff_lt_or_eq]
  exact ⟨.inl, fun h ↦ h.resolve_right hp.symm⟩
/-- When `p₀ ≠ pbar`, `initEnvAction pbar p₀ = 1` if and only if `p₀ < pbar`. -/
theorem initEnvAction_eq_one_iff_of_ne {pbar p₀ : ℝ} (hp : p₀ ≠ pbar) :
    initEnvAction pbar p₀ = 1 ↔ p₀ < pbar := by
  rw [initEnvAction_eq_one_iff, le_iff_lt_or_eq]
  exact ⟨fun h ↦ h.resolve_right hp, .inl⟩

/-- Hysteretic environment observation quantizer at positive time: outputs `-1` when `pbar < p`,
`1` when `p < pbar`, and retains `qpPrev` when `p = pbar`. -/
noncomputable def envActionStep (pbar qpPrev p : ℝ) : ℝ :=
  if pbar < p then -1 else if p < pbar then 1 else qpPrev
/-- Definitional unfolding of `Dynamics.envActionStep`. -/
lemma envActionStep_def (pbar qpPrev p : ℝ) :
    envActionStep pbar qpPrev p = if pbar < p then -1 else if p < pbar then 1 else qpPrev := rfl
/-- If `pbar < p`, then `envActionStep pbar qpPrev p = -1`. -/
theorem envActionStep_of_gt (pbar qpPrev : ℝ) {p : ℝ} (hp : pbar < p) :
    envActionStep pbar qpPrev p = -1 := ite_eq_left hp
/-- If `p < pbar`, then `envActionStep pbar qpPrev p = 1`. -/
theorem envActionStep_of_lt (pbar qpPrev : ℝ) {p : ℝ} (hp : p < pbar) :
    envActionStep pbar qpPrev p = 1 := by
  rw [envActionStep_def, ite_eq_right (not_lt.mpr hp.le), ite_eq_left hp]
@[simp] theorem envActionStep_self (pbar qpPrev : ℝ) : envActionStep pbar qpPrev pbar = qpPrev := by
  simp [envActionStep_def]
/-- `envActionStep pbar qpPrev p` is a binary action whenever `qpPrev` is a binary action. -/
theorem IsBinaryAction.envActionStep (pbar : ℝ) {qpPrev : ℝ} (hqp : IsBinaryAction qpPrev)
    (p : ℝ) :
    IsBinaryAction (Dynamics.envActionStep pbar qpPrev p) := by
  rw [envActionStep_def]; split_ifs
  · exact isBinaryAction_neg_one
  · exact isBinaryAction_one
  · exact hqp
/-- Characterization of `envActionStep pbar qpPrev p = -1` for a binary previous observation
`qpPrev`. -/
theorem IsBinaryAction.envActionStep_eq_neg_one_iff (pbar : ℝ) {qpPrev : ℝ}
    (hqp : IsBinaryAction qpPrev) (p : ℝ) :
    Dynamics.envActionStep pbar qpPrev p = -1 ↔ pbar < p ∨ (p = pbar ∧ qpPrev = -1) := by
  rcases hqp with rfl | rfl <;> rcases lt_trichotomy p pbar with hlt | rfl | hgt
  · rw [envActionStep_of_lt _ _ hlt]
    exact iff_of_false (by norm_num) (by rintro (h | ⟨rfl, _⟩) <;> linarith)
  · simp
  · rw [envActionStep_of_gt _ _ hgt]; exact iff_of_true rfl (.inl hgt)
  · rw [envActionStep_of_lt _ _ hlt]
    exact iff_of_false (by norm_num) (by rintro (h | ⟨rfl, _⟩) <;> linarith)
  · simp
  · rw [envActionStep_of_gt _ _ hgt]; exact iff_of_true rfl (.inl hgt)
/-- Characterization of `envActionStep pbar qpPrev p = 1` for a binary previous observation
`qpPrev`. -/
theorem IsBinaryAction.envActionStep_eq_one_iff (pbar : ℝ) {qpPrev : ℝ}
    (hqp : IsBinaryAction qpPrev) (p : ℝ) :
    Dynamics.envActionStep pbar qpPrev p = 1 ↔ p < pbar ∨ (p = pbar ∧ qpPrev = 1) := by
  rcases hqp with rfl | rfl <;> rcases lt_trichotomy p pbar with hlt | rfl | hgt
  · rw [envActionStep_of_lt _ _ hlt]; exact iff_of_true rfl (.inl hlt)
  · simp
  · rw [envActionStep_of_gt _ _ hgt]
    exact iff_of_false (by norm_num) (by rintro (h | ⟨rfl, _⟩) <;> linarith)
  · rw [envActionStep_of_lt _ _ hlt]; exact iff_of_true rfl (.inl hlt)
  · simp
  · rw [envActionStep_of_gt _ _ hgt]
    exact iff_of_false (by norm_num) (by rintro (h | ⟨rfl, _⟩) <;> linarith)
/-- Away from the threshold `pbar`, `envActionStep pbar qpPrev p` agrees with
`initEnvAction pbar p`. -/
theorem envActionStep_eq_initEnvAction_of_ne (pbar qpPrev : ℝ) {p : ℝ} (hp : p ≠ pbar) :
    envActionStep pbar qpPrev p = initEnvAction pbar p := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · rw [envActionStep_of_lt pbar qpPrev hlt, initEnvAction_of_lt hlt]
  · rw [envActionStep_of_gt pbar qpPrev hgt, initEnvAction_of_gt hgt]
end Quantizers

section ActionPartitions
variable {V : Type*} [Fintype V]

/-- The finset of agents playing action `1` under action profile `q`. -/
noncomputable def posAgentFinset (q : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter (fun i ↦ q i = 1)
/-- Definitional unfolding of `Dynamics.posAgentFinset`. -/
lemma posAgentFinset_def (q : V → ℝ) :
    posAgentFinset q = @Finset.filter V (fun i ↦ q i = 1) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_posAgentFinset {q : V → ℝ} {i : V} :
    i ∈ posAgentFinset q ↔ q i = 1 := by classical simp [posAgentFinset]

/-- The finset of agents playing action `-1` under action profile `q`. -/
noncomputable def negAgentFinset (q : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter (fun i ↦ q i = -1)
/-- Definitional unfolding of `Dynamics.negAgentFinset`. -/
lemma negAgentFinset_def (q : V → ℝ) :
    negAgentFinset q = @Finset.filter V (fun i ↦ q i = -1) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_negAgentFinset {q : V → ℝ} {i : V} :
    i ∈ negAgentFinset q ↔ q i = -1 := by classical simp [negAgentFinset]

/-- Number of agents playing action `1` under action profile `q`. -/
noncomputable def posCount (q : V → ℝ) : ℕ := #(posAgentFinset q)
/-- Definitional unfolding of `Dynamics.posCount`. -/
lemma posCount_def (q : V → ℝ) : posCount q = #(posAgentFinset q) := rfl
@[simp] theorem card_posAgentFinset (q : V → ℝ) : #(posAgentFinset q) = posCount q := rfl

/-- Number of agents playing action `-1` under action profile `q`. -/
noncomputable def negCount (q : V → ℝ) : ℕ := #(negAgentFinset q)
/-- Definitional unfolding of `Dynamics.negCount`. -/
lemma negCount_def (q : V → ℝ) : negCount q = #(negAgentFinset q) := rfl
@[simp] theorem card_negAgentFinset (q : V → ℝ) : #(negAgentFinset q) = negCount q := rfl

/-- The finset of in-neighbors of `i` playing action `1` under `q`. -/
noncomputable def posNeighborFinset (G : Digraph V) (q : V → ℝ) (i : V) : Finset V := by
  classical exact inNeighborFinset G i ∩ posAgentFinset q
/-- Definitional unfolding of `Dynamics.posNeighborFinset`. -/
lemma posNeighborFinset_def (G : Digraph V) (q : V → ℝ) (i : V) :
    posNeighborFinset G q i = by classical exact inNeighborFinset G i ∩ posAgentFinset q := rfl
@[simp, grind =] theorem mem_posNeighborFinset {G : Digraph V} {q : V → ℝ} {i j : V} :
    j ∈ posNeighborFinset G q i ↔ G.Adj j i ∧ q j = 1 := by classical simp [posNeighborFinset]

/-- The finset of in-neighbors of `i` playing action `-1` under `q`. -/
noncomputable def negNeighborFinset (G : Digraph V) (q : V → ℝ) (i : V) : Finset V := by
  classical exact inNeighborFinset G i ∩ negAgentFinset q
/-- Definitional unfolding of `Dynamics.negNeighborFinset`. -/
lemma negNeighborFinset_def (G : Digraph V) (q : V → ℝ) (i : V) :
    negNeighborFinset G q i = by classical exact inNeighborFinset G i ∩ negAgentFinset q := rfl
@[simp, grind =] theorem mem_negNeighborFinset {G : Digraph V} {q : V → ℝ} {i j : V} :
    j ∈ negNeighborFinset G q i ↔ G.Adj j i ∧ q j = -1 := by classical simp [negNeighborFinset]

/-- Number of in-neighbors of `i` playing action `1` under `q`. -/
noncomputable def posNeighborCount (G : Digraph V) (q : V → ℝ) (i : V) : ℕ :=
  #(posNeighborFinset G q i)
/-- Definitional unfolding of `Dynamics.posNeighborCount`. -/
lemma posNeighborCount_def (G : Digraph V) (q : V → ℝ) (i : V) :
    posNeighborCount G q i = #(posNeighborFinset G q i) := rfl
@[simp] theorem card_posNeighborFinset (G : Digraph V) (q : V → ℝ) (i : V) :
    #(posNeighborFinset G q i) = posNeighborCount G q i := rfl

/-- Number of in-neighbors of `i` playing action `-1` under `q`. -/
noncomputable def negNeighborCount (G : Digraph V) (q : V → ℝ) (i : V) : ℕ :=
  #(negNeighborFinset G q i)
/-- Definitional unfolding of `Dynamics.negNeighborCount`. -/
lemma negNeighborCount_def (G : Digraph V) (q : V → ℝ) (i : V) :
    negNeighborCount G q i = #(negNeighborFinset G q i) := rfl
@[simp] theorem card_negNeighborFinset (G : Digraph V) (q : V → ℝ) (i : V) :
    #(negNeighborFinset G q i) = negNeighborCount G q i := rfl

private lemma agentFinset_disjoint_and_union [DecidableEq V] (q : V → ℝ)
    (hq : ∀ j, IsBinaryAction (q j)) :
    Disjoint (posAgentFinset q) (negAgentFinset q) ∧
      posAgentFinset q ∪ negAgentFinset q = Finset.univ := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro j hj1 hj2; rw [mem_posAgentFinset] at hj1; rw [mem_negAgentFinset] at hj2; linarith
  · ext j; simp only [mem_union, mem_posAgentFinset, mem_negAgentFinset, mem_univ, iff_true]
    exact hq j

/-- For any binary action profile `q`, the counts of `1` and `-1` agents sum to `Fintype.card V`.
-/
theorem posCount_add_negCount_eq_card {q : V → ℝ} (hq : ∀ j, IsBinaryAction (q j)) :
    posCount q + negCount q = Fintype.card V := by
  classical
  obtain ⟨hdisj, hunion⟩ := agentFinset_disjoint_and_union q hq
  rw [← card_posAgentFinset, ← card_negAgentFinset, ← Finset.card_union_of_disjoint hdisj,
    hunion, Finset.card_univ]

private lemma inNeighbor_disjoint_and_union [DecidableEq V] (G : Digraph V) {q : V → ℝ} (i : V)
    (hqN : ∀ j ∈ inNeighborFinset G i, IsBinaryAction (q j)) :
    Disjoint (posNeighborFinset G q i) (negNeighborFinset G q i) ∧
      posNeighborFinset G q i ∪ negNeighborFinset G q i = inNeighborFinset G i := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro j hj1 hj2; rw [mem_posNeighborFinset] at hj1; rw [mem_negNeighborFinset] at hj2; linarith
  · ext j
    simp only [mem_union, mem_posNeighborFinset, mem_negNeighborFinset, mem_inNeighborFinset]
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
    rcases hqN j (mem_inNeighborFinset.mpr h) with h1 | h2
    · exact .inl ⟨h, h1⟩
    · exact .inr ⟨h, h2⟩

/-- For any agent `i` whose in-neighbors play binary actions, `posNeighborCount + negNeighborCount`
equals `G.inDegree i`. -/
theorem posNeighborCount_add_negNeighborCount_eq_inDegree (G : Digraph V) {q : V → ℝ} (i : V)
    (hqN : ∀ j ∈ inNeighborFinset G i, IsBinaryAction (q j)) :
    posNeighborCount G q i + negNeighborCount G q i = G.inDegree i := by
  classical
  obtain ⟨hdisj, hunion⟩ := inNeighbor_disjoint_and_union G i hqN
  rw [← card_posNeighborFinset, ← card_negNeighborFinset, ← Finset.card_union_of_disjoint hdisj,
    hunion, card_inNeighborFinset]

/-- Real-valued difference `n_i^+ - n_i^- = 2 * n_i^+ - n_i` whenever `i`'s in-neighbors play
binary actions. -/
theorem posNeighborCount_sub_negNeighborCount_eq (G : Digraph V) {q : V → ℝ} (i : V)
    (hqN : ∀ j ∈ inNeighborFinset G i, IsBinaryAction (q j)) :
    (posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ) =
      2 * (posNeighborCount G q i : ℝ) - (G.inDegree i : ℝ) := by
  have hsum : (posNeighborCount G q i : ℝ) + (negNeighborCount G q i : ℝ) = (G.inDegree i : ℝ) :=
    mod_cast posNeighborCount_add_negNeighborCount_eq_inDegree G i hqN
  linarith

/-- Sum of neighbor actions `∑ j ∈ inNeighborFinset G i, q j` expressed as `n_i^+ - n_i^-`. -/
theorem sum_inNeighborFinset_action_eq (G : Digraph V) {q : V → ℝ} (i : V)
    (hqN : ∀ j ∈ inNeighborFinset G i, IsBinaryAction (q j)) :
    ∑ j ∈ inNeighborFinset G i, q j =
      (posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ) := by
  classical
  obtain ⟨hdisj, hunion⟩ := inNeighbor_disjoint_and_union G i hqN
  rw [← hunion, Finset.sum_union hdisj]
  have hpos : ∑ j ∈ posNeighborFinset G q i, q j = (posNeighborCount G q i : ℝ) := by
    calc ∑ j ∈ posNeighborFinset G q i, q j
        = ∑ _j ∈ posNeighborFinset G q i, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ (mem_posNeighborFinset.mp hj).2
      _ = (posNeighborCount G q i : ℝ) := by simp
  have hneg : ∑ j ∈ negNeighborFinset G q i, q j = -(negNeighborCount G q i : ℝ) := by
    calc ∑ j ∈ negNeighborFinset G q i, q j
        = ∑ _j ∈ negNeighborFinset G q i, (-1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ (mem_negNeighborFinset.mp hj).2
      _ = -(negNeighborCount G q i : ℝ) := by simp
  rw [hpos, hneg, sub_eq_add_neg]
end ActionPartitions

section PollutionDynamics
variable {V : Type*}

/-- Emission generated by an agent playing action `qi`: `emax` when `qi = 1` and `emin` otherwise.
-/
noncomputable def agentEmission (emin emax qi : ℝ) : ℝ := if qi = 1 then emax else emin
/-- Definitional unfolding of `Dynamics.agentEmission`. -/
lemma agentEmission_def (emin emax qi : ℝ) :
    agentEmission emin emax qi = if qi = 1 then emax else emin := rfl
@[simp] theorem agentEmission_one (emin emax : ℝ) : agentEmission emin emax 1 = emax :=
  ite_eq_left rfl
@[simp] theorem agentEmission_neg_one (emin emax : ℝ) : agentEmission emin emax (-1) = emin :=
  ite_eq_right (by norm_num)
/-- When `emin ≤ emax`, any binary action produces an emission in `[emin, emax]`. -/
theorem IsBinaryAction.agentEmission_mem_Icc {qi : ℝ} (hqi : IsBinaryAction qi)
    {emin emax : ℝ} (he : emin ≤ emax) : agentEmission emin emax qi ∈ Set.Icc emin emax := by
  rcases hqi with rfl | rfl <;> simp [he]

variable [Fintype V]

/-- One step of the external pollution dynamics `p ↦ γ * p + ∑ i, e_i(q_i)`. -/
noncomputable def pollutionStep (γ emin emax : ℝ) (q : V → ℝ) (p : ℝ) : ℝ :=
  γ * p + ∑ i : V, agentEmission emin emax (q i)
/-- Definitional unfolding of `Dynamics.pollutionStep`. -/
lemma pollutionStep_def (γ emin emax : ℝ) (q : V → ℝ) (p : ℝ) :
    pollutionStep γ emin emax q p = γ * p + ∑ i : V, agentEmission emin emax (q i) := rfl

/-- Rewritten pollution dynamics in terms of the action counts `n^+` and `n^-`. -/
theorem pollutionStep_eq_posCount_negCount (γ emin emax : ℝ) {q : V → ℝ}
    (hq : ∀ i, IsBinaryAction (q i)) (p : ℝ) :
    pollutionStep γ emin emax q p =
      γ * p + (posCount q : ℝ) * emax + (negCount q : ℝ) * emin := by
  classical
  obtain ⟨hdisj, hunion⟩ := agentFinset_disjoint_and_union q hq
  have hsum : ∑ i : V, agentEmission emin emax (q i) =
      (posCount q : ℝ) * emax + (negCount q : ℝ) * emin := by
    rw [← hunion, Finset.sum_union hdisj]
    have hpos : ∑ i ∈ posAgentFinset q, agentEmission emin emax (q i) =
        (posCount q : ℝ) * emax := by
      calc ∑ i ∈ posAgentFinset q, agentEmission emin emax (q i)
          = ∑ _i ∈ posAgentFinset q, emax := Finset.sum_congr rfl fun i hi ↦ by
            rw [mem_posAgentFinset.mp hi, agentEmission_one]
        _ = (posCount q : ℝ) * emax := by simp
    have hneg : ∑ i ∈ negAgentFinset q, agentEmission emin emax (q i) =
        (negCount q : ℝ) * emin := by
      calc ∑ i ∈ negAgentFinset q, agentEmission emin emax (q i)
          = ∑ _i ∈ negAgentFinset q, emin := Finset.sum_congr rfl fun i hi ↦ by
            rw [mem_negAgentFinset.mp hi, agentEmission_neg_one]
        _ = (negCount q : ℝ) * emin := by simp
    rw [hpos, hneg]
  rw [pollutionStep_def, hsum, add_assoc]

/-- Pollution update when every agent plays `1`. -/
theorem pollutionStep_const_one (γ emin emax : ℝ) {q : V → ℝ} (hq : ∀ i, q i = 1) (p : ℝ) :
    pollutionStep γ emin emax q p = γ * p + (Fintype.card V : ℝ) * emax := by
  rw [pollutionStep_def]
  have hsum : ∑ i : V, agentEmission emin emax (q i) = (Fintype.card V : ℝ) * emax := by
    calc ∑ i : V, agentEmission emin emax (q i)
        = ∑ _i : V, emax := Finset.sum_congr rfl fun i _ ↦ by rw [hq i, agentEmission_one]
      _ = (Fintype.card V : ℝ) * emax := by simp
  rw [hsum]

/-- Pollution update when every agent plays `-1`. -/
theorem pollutionStep_const_neg_one (γ emin emax : ℝ) {q : V → ℝ} (hq : ∀ i, q i = -1)
    (p : ℝ) :
    pollutionStep γ emin emax q p = γ * p + (Fintype.card V : ℝ) * emin := by
  rw [pollutionStep_def]
  have hsum : ∑ i : V, agentEmission emin emax (q i) = (Fintype.card V : ℝ) * emin := by
    calc ∑ i : V, agentEmission emin emax (q i)
        = ∑ _i : V, emin := Finset.sum_congr rfl fun i _ ↦ by rw [hq i, agentEmission_neg_one]
      _ = (Fintype.card V : ℝ) * emin := by simp
  rw [hsum]

/-- Upper bound on the pollution update under `emin ≤ emax` and binary actions. -/
theorem pollutionStep_le (γ : ℝ) {emin emax : ℝ} (he : emin ≤ emax) {q : V → ℝ}
    (hq : ∀ i, IsBinaryAction (q i)) (p : ℝ) :
    pollutionStep γ emin emax q p ≤ γ * p + (Fintype.card V : ℝ) * emax := by
  rw [pollutionStep_eq_posCount_negCount γ emin emax hq p]
  have hcard : (posCount q : ℝ) + (negCount q : ℝ) = (Fintype.card V : ℝ) :=
    mod_cast posCount_add_negCount_eq_card hq
  have hmul : (negCount q : ℝ) * emin ≤ (negCount q : ℝ) * emax :=
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  calc γ * p + (posCount q : ℝ) * emax + (negCount q : ℝ) * emin
      ≤ γ * p + (posCount q : ℝ) * emax + (negCount q : ℝ) * emax := by linarith
    _ = γ * p + ((posCount q : ℝ) + (negCount q : ℝ)) * emax := by ring
    _ = γ * p + (Fintype.card V : ℝ) * emax := by rw [hcard]

/-- Lower bound on the pollution update under `emin ≤ emax` and binary actions. -/
theorem le_pollutionStep (γ : ℝ) {emin emax : ℝ} (he : emin ≤ emax) {q : V → ℝ}
    (hq : ∀ i, IsBinaryAction (q i)) (p : ℝ) :
    γ * p + (Fintype.card V : ℝ) * emin ≤ pollutionStep γ emin emax q p := by
  rw [pollutionStep_eq_posCount_negCount γ emin emax hq p]
  have hcard : (posCount q : ℝ) + (negCount q : ℝ) = (Fintype.card V : ℝ) :=
    mod_cast posCount_add_negCount_eq_card hq
  have hmul : (posCount q : ℝ) * emin ≤ (posCount q : ℝ) * emax :=
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  calc γ * p + (Fintype.card V : ℝ) * emin
      = γ * p + ((posCount q : ℝ) + (negCount q : ℝ)) * emin := by rw [hcard]
    _ = γ * p + (posCount q : ℝ) * emin + (negCount q : ℝ) * emin := by ring
    _ ≤ γ * p + (posCount q : ℝ) * emax + (negCount q : ℝ) * emin := by linarith
end PollutionDynamics

section OpinionDynamics

/-- One-dimensional cubic CODA opinion update map `x ↦ x + (1 - x ^ 2) * (f - x)`. -/
def cubicOpinionMap (f x : ℝ) : ℝ := x + (1 - x ^ 2) * (f - x)

/-- Definitional unfolding of `Dynamics.cubicOpinionMap`. -/
lemma cubicOpinionMap_def (f x : ℝ) : cubicOpinionMap f x = x + (1 - x ^ 2) * (f - x) := rfl

@[simp]
theorem cubicOpinionMap_one_right (f : ℝ) : cubicOpinionMap f 1 = 1 := by
  simp [cubicOpinionMap_def]

@[simp]
theorem cubicOpinionMap_neg_one_right (f : ℝ) : cubicOpinionMap f (-1) = -1 := by
  simp [cubicOpinionMap_def]

@[simp]
theorem cubicOpinionMap_zero_right (f : ℝ) : cubicOpinionMap f 0 = f := by
  simp [cubicOpinionMap_def]

@[simp]
theorem cubicOpinionMap_self (f : ℝ) : cubicOpinionMap f f = f := by
  simp [cubicOpinionMap_def]

/-- Increment `cubicOpinionMap f x - x = (1 - x ^ 2) * (f - x)`. -/
theorem cubicOpinionMap_sub_self (f x : ℝ) :
    cubicOpinionMap f x - x = (1 - x ^ 2) * (f - x) := by
  rw [cubicOpinionMap_def]; ring

/-- Gap contraction identity `f - cubicOpinionMap f x = x ^ 2 * (f - x)`. -/
theorem sub_cubicOpinionMap (f x : ℝ) : f - cubicOpinionMap f x = x ^ 2 * (f - x) := by
  rw [cubicOpinionMap_def]; ring

/-- Distance to `1` when targeting `f = 1`. -/
theorem one_sub_cubicOpinionMap_one (x : ℝ) :
    1 - cubicOpinionMap 1 x = x ^ 2 * (1 - x) :=
  sub_cubicOpinionMap 1 x

/-- Distance to `-1` when targeting `f = -1`. -/
theorem cubicOpinionMap_neg_one_add_one (x : ℝ) :
    cubicOpinionMap (-1) x + 1 = x ^ 2 * (1 + x) := by
  rw [cubicOpinionMap_def]; ring

/-- Odd symmetry of `cubicOpinionMap`. -/
theorem cubicOpinionMap_neg (f x : ℝ) :
    cubicOpinionMap (-f) (-x) = -cubicOpinionMap f x := by
  simp only [cubicOpinionMap_def]; ring

/-- Invariance of `[-1, 1]` under `cubicOpinionMap f` whenever `f ∈ [-1, 1]`. -/
theorem cubicOpinionMap_mem_Icc {f x : ℝ} (hf : f ∈ Set.Icc (-1 : ℝ) 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    cubicOpinionMap f x ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : 1 - cubicOpinionMap f x = (1 - x) * ((1 - f) * (1 + x) + x ^ 2) := by
    rw [cubicOpinionMap_def]; ring
  have h2 : cubicOpinionMap f x + 1 = (1 + x) * ((1 + f) * (1 - x) + x ^ 2) := by
    rw [cubicOpinionMap_def]; ring
  have hhi : 0 ≤ 1 - cubicOpinionMap f x := by
    rw [h1]
    exact mul_nonneg (sub_nonneg.mpr hx.2)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hf.2) (by linarith [hx.1])) (sq_nonneg x))
  have hlo : 0 ≤ cubicOpinionMap f x + 1 := by
    rw [h2]
    exact mul_nonneg (by linarith [hx.1])
      (add_nonneg (mul_nonneg (by linarith [hf.1]) (sub_nonneg.mpr hx.2)) (sq_nonneg x))
  exact ⟨by linarith, by linarith⟩

/-- Invariance of `(-1, 1)` under `cubicOpinionMap f` when `f ∈ [-1, 1]`, `x ∈ (-1, 1)`, and
`x ≠ 0`. -/
theorem cubicOpinionMap_mem_Ioo_of_ne_zero {f x : ℝ} (hf : f ∈ Set.Icc (-1 : ℝ) 1)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    cubicOpinionMap f x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 : 1 - cubicOpinionMap f x = (1 - x) * ((1 - f) * (1 + x) + x ^ 2) := by
    rw [cubicOpinionMap_def]; ring
  have h2 : cubicOpinionMap f x + 1 = (1 + x) * ((1 + f) * (1 - x) + x ^ 2) := by
    rw [cubicOpinionMap_def]; ring
  have hhi : 0 < 1 - cubicOpinionMap f x := by
    rw [h1]
    exact mul_pos (sub_pos.mpr hx.2)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hf.2) (by linarith [hx.1]))
        (sq_pos_of_ne_zero hx0))
  have hlo : 0 < cubicOpinionMap f x + 1 := by
    rw [h2]
    exact mul_pos (by linarith [hx.1])
      (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hf.1]) (sub_pos.mpr hx.2).le)
        (sq_pos_of_ne_zero hx0))
  exact ⟨by linarith, by linarith⟩

/-- Invariance of `(-1, 1)` under `cubicOpinionMap f` when both `f` and `x` lie in `(-1, 1)`. -/
theorem cubicOpinionMap_mem_Ioo_of_abs_lt_one {f x : ℝ} (hf : f ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    cubicOpinionMap f x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 : 1 - cubicOpinionMap f x = (1 - x) * ((1 - f) * (1 + x) + x ^ 2) := by
    rw [cubicOpinionMap_def]; ring
  have h2 : cubicOpinionMap f x + 1 = (1 + x) * ((1 + f) * (1 - x) + x ^ 2) := by
    rw [cubicOpinionMap_def]; ring
  have hhi : 0 < 1 - cubicOpinionMap f x := by
    rw [h1]
    exact mul_pos (sub_pos.mpr hx.2)
      (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hf.2) (by linarith [hx.1])) (sq_nonneg x))
  have hlo : 0 < cubicOpinionMap f x + 1 := by
    rw [h2]
    exact mul_pos (by linarith [hx.1])
      (add_pos_of_pos_of_nonneg (mul_pos (by linarith [hf.1]) (sub_pos.mpr hx.2)) (sq_nonneg x))
  exact ⟨by linarith, by linarith⟩

variable {V : Type*} [Fintype V]

/-- Effective target field `f_i` driving agent `i`'s opinion update from neighbor actions `q` and
the external observation signal `qp`. -/
noncomputable def effectiveField (G : Digraph V) (β : ℝ) (q : V → ℝ) (qp : ℝ) (i : V) : ℝ :=
  (1 - β) * (((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) /
    (G.inDegree i : ℝ)) + β * qp

/-- Definitional unfolding of `Dynamics.effectiveField`. -/
lemma effectiveField_def (G : Digraph V) (β : ℝ) (q : V → ℝ) (qp : ℝ) (i : V) :
    effectiveField G β q qp i =
      (1 - β) * (((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) /
        (G.inDegree i : ℝ)) + β * qp := rfl

/-- Expression of `effectiveField` using `2 * n_i^+ - n_i` in the numerator. -/
theorem effectiveField_eq_two_mul_posNeighborCount (G : Digraph V) (β : ℝ) {q : V → ℝ}
    (qp : ℝ) (i : V) (hqN : ∀ j ∈ inNeighborFinset G i, IsBinaryAction (q j)) :
    effectiveField G β q qp i =
      (1 - β) * ((2 * (posNeighborCount G q i : ℝ) - (G.inDegree i : ℝ)) /
        (G.inDegree i : ℝ)) + β * qp := by
  rw [effectiveField_def, posNeighborCount_sub_negNeighborCount_eq G i hqN]

/-- For `0 ≤ β ≤ 1`, binary in-neighbor actions, and binary `qp`, the effective field lies in
`[-1, 1]`. -/
theorem effectiveField_mem_Icc (G : Digraph V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {q : V → ℝ} {qp : ℝ} (i : V) (hqN : ∀ j ∈ inNeighborFinset G i, IsBinaryAction (q j))
    (hqp : IsBinaryAction qp) :
    effectiveField G β q qp i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [effectiveField_def]
  have hsum : (posNeighborCount G q i : ℝ) + (negNeighborCount G q i : ℝ) = (G.inDegree i : ℝ) :=
    mod_cast posNeighborCount_add_negNeighborCount_eq_inDegree G i hqN
  have hpos_nn : (0 : ℝ) ≤ (posNeighborCount G q i : ℝ) := Nat.cast_nonneg _
  have hneg_nn : (0 : ℝ) ≤ (negNeighborCount G q i : ℝ) := Nat.cast_nonneg _
  have hdeg_nn : (0 : ℝ) ≤ (G.inDegree i : ℝ) := Nat.cast_nonneg _
  have havg_Icc :
      ((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) / (G.inDegree i : ℝ) ∈
        Set.Icc (-1 : ℝ) 1 := by
    by_cases hdeg : (G.inDegree i : ℝ) = 0
    · simp [hdeg]
    · have hdeg_pos : 0 < (G.inDegree i : ℝ) := lt_of_le_of_ne hdeg_nn (Ne.symm hdeg)
      constructor
      · rw [le_div_iff₀ hdeg_pos]; linarith
      · rw [div_le_one hdeg_pos]; linarith
  have hqp_Icc : qp ∈ Set.Icc (-1 : ℝ) 1 := hqp.mem_Icc
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  constructor <;> nlinarith [havg_Icc.1, havg_Icc.2, hqp_Icc.1, hqp_Icc.2]

/-- One step of the CODA opinion update for agent `i`. -/
noncomputable def opinionStep (G : Digraph V) (β : ℝ) (θ q : V → ℝ) (qp : ℝ) (i : V) : ℝ :=
  θ i + (1 - (θ i) ^ 2) * (β * (qp - θ i) +
    (1 - β) * (1 / (G.inDegree i : ℝ)) * ∑ j ∈ inNeighborFinset G i, (q j - θ i))

/-- Definitional unfolding of `Dynamics.opinionStep`. -/
lemma opinionStep_def (G : Digraph V) (β : ℝ) (θ q : V → ℝ) (qp : ℝ) (i : V) :
    opinionStep G β θ q qp i = θ i + (1 - (θ i) ^ 2) * (β * (qp - θ i) +
      (1 - β) * (1 / (G.inDegree i : ℝ)) * ∑ j ∈ inNeighborFinset G i, (q j - θ i)) := rfl

@[simp]
theorem opinionStep_of_eq_one (G : Digraph V) (β : ℝ) {θ : V → ℝ} (q : V → ℝ) (qp : ℝ)
    {i : V} (hθ : θ i = 1) :
    opinionStep G β θ q qp i = 1 := by
  simp [opinionStep_def, hθ]

@[simp]
theorem opinionStep_of_eq_neg_one (G : Digraph V) (β : ℝ) {θ : V → ℝ} (q : V → ℝ) (qp : ℝ)
    {i : V} (hθ : θ i = -1) :
    opinionStep G β θ q qp i = -1 := by
  simp [opinionStep_def, hθ]

/-- Equivalence of `opinionStep` with `cubicOpinionMap (effectiveField G β q qp i) (θ i)` when
`0 < G.inDegree i` and all in-neighbors of `i` play binary actions. -/
theorem opinionStep_eq_cubicOpinionMap (G : Digraph V) (β : ℝ) (θ : V → ℝ) {q : V → ℝ}
    (qp : ℝ) {i : V} (hdeg : 0 < G.inDegree i)
    (hqN : ∀ j ∈ inNeighborFinset G i, IsBinaryAction (q j)) :
    opinionStep G β θ q qp i = cubicOpinionMap (effectiveField G β q qp i) (θ i) := by
  have hdeg_ne : (G.inDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have hsum : ∑ j ∈ inNeighborFinset G i, (q j - θ i) =
      ((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) -
        (G.inDegree i : ℝ) * θ i := by
    rw [Finset.sum_sub_distrib, sum_inNeighborFinset_action_eq G i hqN, Finset.sum_const,
      card_inNeighborFinset, nsmul_eq_mul]
  rw [opinionStep_def, hsum, cubicOpinionMap_def, effectiveField_def]
  congr 1
  congr 1
  field_simp [hdeg_ne]
  ring

end OpinionDynamics

section OffBorderAndTrajectories

/-- Standing Assumption 1: every initial opinion lies in `(-1, 1) \ {0}` and the initial
pollution level satisfies `p₀ ≠ pbar`. -/
def IsOffBorderInitial {V : Type*} (pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ) : Prop :=
  (∀ i : V, θ₀ i ∈ Set.Ioo (-1 : ℝ) 1 ∧ θ₀ i ≠ 0) ∧ p₀ ≠ pbar

/-- Definitional unfolding of `Dynamics.IsOffBorderInitial`. -/
lemma isOffBorderInitial_def {V : Type*} (pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ) :
    IsOffBorderInitial pbar θ₀ p₀ =
      ((∀ i : V, θ₀ i ∈ Set.Ioo (-1 : ℝ) 1 ∧ θ₀ i ≠ 0) ∧ p₀ ≠ pbar) := rfl

@[simp, grind =]
theorem isOffBorderInitial_iff {V : Type*} {pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ} :
    IsOffBorderInitial pbar θ₀ p₀ ↔
      (∀ i : V, θ₀ i ∈ Set.Ioo (-1 : ℝ) 1 ∧ θ₀ i ≠ 0) ∧ p₀ ≠ pbar := .rfl

/-- Under `IsOffBorderInitial`, every agent's initial opinion lies in `(-1, 1)`. -/
theorem IsOffBorderInitial.mem_Ioo {V : Type*} {pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ}
    (h : IsOffBorderInitial pbar θ₀ p₀) (i : V) :
    θ₀ i ∈ Set.Ioo (-1 : ℝ) 1 := (h.1 i).1

/-- Under `IsOffBorderInitial`, every agent's initial opinion lies in `[-1, 1]`. -/
theorem IsOffBorderInitial.mem_Icc {V : Type*} {pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ}
    (h : IsOffBorderInitial pbar θ₀ p₀) (i : V) :
    θ₀ i ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self (h.1 i).1

/-- Under `IsOffBorderInitial`, every agent's initial opinion is nonzero. -/
theorem IsOffBorderInitial.opinion_ne_zero {V : Type*} {pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ}
    (h : IsOffBorderInitial pbar θ₀ p₀) (i : V) :
    θ₀ i ≠ 0 := (h.1 i).2

/-- Under `IsOffBorderInitial`, the initial pollution level differs from `pbar`. -/
theorem IsOffBorderInitial.pollution_ne {V : Type*} {pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ}
    (h : IsOffBorderInitial pbar θ₀ p₀) :
    p₀ ≠ pbar := h.2

variable {V : Type*} [Fintype V]

/-- Combined opinion-and-action trajectory driven by an exogenous observation sequence
`qp : ℕ → ℝ`. -/
noncomputable def decoupledState (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) :
    ℕ → (V → ℝ) × (V → ℝ)
  | 0 => (θ₀, fun i ↦ initOpinionAction (θ₀ i))
  | k + 1 =>
    let st := decoupledState G β qp θ₀ k
    let θ' := opinionStep G β st.1 st.2 (qp k)
    (θ', fun i ↦ opinionActionStep (st.2 i) (θ' i))

/-- Decoupled opinion profile at time `k`. -/
noncomputable def decoupledOpinion (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ)
    (k : ℕ) : V → ℝ :=
  (decoupledState G β qp θ₀ k).1

/-- Decoupled action profile at time `k`. -/
noncomputable def decoupledAction (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ)
    (k : ℕ) : V → ℝ :=
  (decoupledState G β qp θ₀ k).2

/-- Effective field for agent `i` at time `k` along the decoupled trajectory. -/
noncomputable def decoupledEffectiveField (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ)
    (k : ℕ) (i : V) : ℝ :=
  effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i

@[simp]
theorem decoupledOpinion_zero (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) :
    decoupledOpinion G β qp θ₀ 0 = θ₀ := rfl

@[simp]
theorem decoupledState_zero (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) :
    decoupledState G β qp θ₀ 0 = (θ₀, fun i ↦ initOpinionAction (θ₀ i)) := rfl

@[simp]
theorem decoupledState_succ (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) (k : ℕ) :
    decoupledState G β qp θ₀ (k + 1) =
      (opinionStep G β (decoupledState G β qp θ₀ k).1 (decoupledState G β qp θ₀ k).2 (qp k),
        fun i ↦ opinionActionStep ((decoupledState G β qp θ₀ k).2 i)
          (opinionStep G β (decoupledState G β qp θ₀ k).1
            (decoupledState G β qp θ₀ k).2 (qp k) i)) := rfl

@[simp]
theorem decoupledOpinion_succ (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) (k : ℕ) :
    decoupledOpinion G β qp θ₀ (k + 1) =
      opinionStep G β (decoupledOpinion G β qp θ₀ k) (decoupledAction G β qp θ₀ k) (qp k) := rfl

@[simp]
theorem decoupledAction_zero (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) (i : V) :
    decoupledAction G β qp θ₀ 0 i = initOpinionAction (θ₀ i) := rfl

@[simp]
theorem decoupledAction_succ (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) (k : ℕ)
    (i : V) :
    decoupledAction G β qp θ₀ (k + 1) i =
      opinionActionStep (decoupledAction G β qp θ₀ k i) (decoupledOpinion G β qp θ₀ (k + 1) i) :=
  rfl

@[simp]
theorem decoupledEffectiveField_eq (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) (k : ℕ)
    (i : V) :
    decoupledEffectiveField G β qp θ₀ k i =
      effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i := rfl

/-- Definitional unfolding of `Dynamics.decoupledOpinion`. -/
lemma decoupledOpinion_def (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) (k : ℕ) :
    decoupledOpinion G β qp θ₀ k = (decoupledState G β qp θ₀ k).1 := rfl

/-- Definitional unfolding of `Dynamics.decoupledAction`. -/
lemma decoupledAction_def (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) (k : ℕ) :
    decoupledAction G β qp θ₀ k = (decoupledState G β qp θ₀ k).2 := rfl

/-- Definitional unfolding of `Dynamics.decoupledEffectiveField`. -/
lemma decoupledEffectiveField_def (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) (k : ℕ)
    (i : V) :
    decoupledEffectiveField G β qp θ₀ k i =
      effectiveField G β (decoupledAction G β qp θ₀ k) (qp k) i := rfl

@[simp]
theorem isBinaryAction_decoupledAction (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ)
    (k : ℕ) (i : V) :
    IsBinaryAction (decoupledAction G β qp θ₀ k i) := by
  induction k with
  | zero => exact isBinaryAction_initOpinionAction (θ₀ i)
  | succ k ih => exact ih.opinionActionStep _

/-- Rewritten decoupled opinion step using `cubicOpinionMap` and `decoupledEffectiveField`. -/
theorem decoupledOpinion_succ_eq_cubicOpinionMap (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ)
    (θ₀ : V → ℝ) (k : ℕ) {i : V} (hdeg : 0 < G.inDegree i) :
    decoupledOpinion G β qp θ₀ (k + 1) i =
      cubicOpinionMap (decoupledEffectiveField G β qp θ₀ k i)
        (decoupledOpinion G β qp θ₀ k i) := by
  rw [decoupledOpinion_succ, decoupledEffectiveField_eq]
  exact opinionStep_eq_cubicOpinionMap G β _ (qp k) hdeg
    fun j _ ↦ isBinaryAction_decoupledAction G β qp θ₀ k j

/-- Extreme initial opinions `θ₀ i ∈ {-1, 1}` remain fixed for all `k` in the decoupled model.
-/
theorem decoupledOpinion_eq_init_of_mem_pair (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ)
    {θ₀ : V → ℝ} {i : V} (hθ : θ₀ i = 1 ∨ θ₀ i = -1) (k : ℕ) :
    decoupledOpinion G β qp θ₀ k i = θ₀ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [decoupledOpinion_succ]
    rcases hθ with h1 | h2
    · rw [opinionStep_of_eq_one G β _ (qp k) (ih.trans h1), h1]
    · rw [opinionStep_of_eq_neg_one G β _ (qp k) (ih.trans h2), h2]

/-- Invariance of `[-1, 1]` along the decoupled opinion trajectory. -/
theorem decoupledOpinion_mem_Icc (G : Digraph V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {qp : ℕ → ℝ} (hqp : ∀ k, IsBinaryAction (qp k)) {θ₀ : V → ℝ} {i : V}
    (hdeg : 0 < G.inDegree i) (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    decoupledOpinion G β qp θ₀ k i ∈ Set.Icc (-1 : ℝ) 1 := by
  induction k with
  | zero => simpa using hθ
  | succ k ih =>
    rw [decoupledOpinion_succ_eq_cubicOpinionMap G β qp θ₀ k hdeg]
    refine cubicOpinionMap_mem_Icc ?_ ih
    exact effectiveField_mem_Icc G hβ0 hβ1 i
      (fun j _ ↦ isBinaryAction_decoupledAction G β qp θ₀ k j) (hqp k)

/-- If `decoupledAction` equals `1`, the corresponding opinion is nonnegative. -/
theorem decoupledAction_eq_one_imp_nonneg {G : Digraph V} {β : ℝ} {qp : ℕ → ℝ} {θ₀ : V → ℝ}
    {k : ℕ} {i : V} (hq : decoupledAction G β qp θ₀ k i = 1) :
    0 ≤ decoupledOpinion G β qp θ₀ k i := by
  cases k with
  | zero =>
    rw [decoupledAction_zero, initOpinionAction_eq_one_iff] at hq
    simpa using hq
  | succ k =>
    rw [decoupledAction_succ] at hq
    by_contra hlt
    rw [not_le] at hlt
    rw [opinionActionStep_of_neg _ hlt] at hq
    norm_num at hq

/-- If `decoupledAction` equals `-1`, the corresponding opinion is nonpositive. -/
theorem decoupledAction_eq_neg_one_imp_nonpos {G : Digraph V} {β : ℝ} {qp : ℕ → ℝ}
    {θ₀ : V → ℝ} {k : ℕ} {i : V} (hq : decoupledAction G β qp θ₀ k i = -1) :
    decoupledOpinion G β qp θ₀ k i ≤ 0 := by
  cases k with
  | zero =>
    rw [decoupledAction_zero, initOpinionAction_eq_neg_one_iff] at hq
    exact hq.le
  | succ k =>
    rw [decoupledAction_succ] at hq
    by_contra hgt
    rw [not_le] at hgt
    rw [opinionActionStep_of_pos _ hgt] at hq
    norm_num at hq

/-- A strictly positive decoupled opinion forces `decoupledAction` to equal `1`. -/
theorem decoupledAction_eq_one_of_pos {G : Digraph V} {β : ℝ} {qp : ℕ → ℝ} {θ₀ : V → ℝ}
    {k : ℕ} {i : V} (hθ : 0 < decoupledOpinion G β qp θ₀ k i) :
    decoupledAction G β qp θ₀ k i = 1 := by
  cases k with
  | zero => exact initOpinionAction_of_pos hθ
  | succ k => exact opinionActionStep_of_pos _ hθ

/-- A strictly negative decoupled opinion forces `decoupledAction` to equal `-1`. -/
theorem decoupledAction_eq_neg_one_of_neg {G : Digraph V} {β : ℝ} {qp : ℕ → ℝ} {θ₀ : V → ℝ}
    {k : ℕ} {i : V} (hθ : decoupledOpinion G β qp θ₀ k i < 0) :
    decoupledAction G β qp θ₀ k i = -1 := by
  cases k with
  | zero => exact initOpinionAction_of_neg hθ
  | succ k => exact opinionActionStep_of_neg _ hθ

/-- Single coupled step on `(θ, q, p, qp)`. -/
noncomputable def coupledFullStep (G : Digraph V) (β γ emin emax pbar : ℝ)
    (st : (V → ℝ) × (V → ℝ) × ℝ × ℝ) : (V → ℝ) × (V → ℝ) × ℝ × ℝ :=
  let θ := st.1
  let q := st.2.1
  let p := st.2.2.1
  let qp := st.2.2.2
  let θ' := opinionStep G β θ q qp
  let q' := fun i ↦ opinionActionStep (q i) (θ' i)
  let p' := pollutionStep γ emin emax q p
  let qp' := envActionStep pbar qp p'
  (θ', q', p', qp')

/-- Full coupled state `(θ(k), q(k), p(k), qp(k))` at time `k`. -/
noncomputable def coupledState (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) : ℕ → (V → ℝ) × (V → ℝ) × ℝ × ℝ
  | 0 => (θ₀, fun i ↦ initOpinionAction (θ₀ i), p₀, initEnvAction pbar p₀)
  | k + 1 => coupledFullStep G β γ emin emax pbar (coupledState G β γ emin emax pbar θ₀ p₀ k)

/-- Coupled opinion profile `θ(k)` at time `k`. -/
noncomputable def coupledOpinion (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) (k : ℕ) : V → ℝ :=
  (coupledState G β γ emin emax pbar θ₀ p₀ k).1

/-- Coupled action profile `q(k)` at time `k`. -/
noncomputable def coupledAction (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) (k : ℕ) : V → ℝ :=
  (coupledState G β γ emin emax pbar θ₀ p₀ k).2.1

/-- Coupled pollution state `p(k)` at time `k`. -/
noncomputable def coupledPollution (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) (k : ℕ) : ℝ :=
  (coupledState G β γ emin emax pbar θ₀ p₀ k).2.2.1

/-- Coupled environment observation action `q_p(k)` at time `k`. -/
noncomputable def coupledEnvAction (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) (k : ℕ) : ℝ :=
  (coupledState G β γ emin emax pbar θ₀ p₀ k).2.2.2

/-- Effective field `f_i(k)` along the coupled trajectory. -/
noncomputable def coupledEffectiveField (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) (k : ℕ) (i : V) : ℝ :=
  effectiveField G β (coupledAction G β γ emin emax pbar θ₀ p₀ k)
    (coupledEnvAction G β γ emin emax pbar θ₀ p₀ k) i

@[simp]
theorem coupledOpinion_zero (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ 0 = θ₀ := rfl

@[simp]
theorem coupledOpinion_succ (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (k : ℕ) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) =
      opinionStep G β (coupledOpinion G β γ emin emax pbar θ₀ p₀ k)
        (coupledAction G β γ emin emax pbar θ₀ p₀ k)
        (coupledEnvAction G β γ emin emax pbar θ₀ p₀ k) := rfl

@[simp]
theorem coupledAction_zero (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (i : V) :
    coupledAction G β γ emin emax pbar θ₀ p₀ 0 i = initOpinionAction (θ₀ i) := rfl

@[simp]
theorem coupledAction_succ (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (k : ℕ) (i : V) :
    coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i =
      opinionActionStep (coupledAction G β γ emin emax pbar θ₀ p₀ k i)
        (coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i) := rfl

@[simp]
theorem coupledPollution_zero (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) :
    coupledPollution G β γ emin emax pbar θ₀ p₀ 0 = p₀ := rfl

@[simp]
theorem coupledPollution_succ (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (k : ℕ) :
    coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) =
      pollutionStep γ emin emax (coupledAction G β γ emin emax pbar θ₀ p₀ k)
        (coupledPollution G β γ emin emax pbar θ₀ p₀ k) := rfl

@[simp]
theorem coupledEnvAction_zero (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) :
    coupledEnvAction G β γ emin emax pbar θ₀ p₀ 0 = initEnvAction pbar p₀ := rfl

@[simp]
theorem coupledEnvAction_succ (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (k : ℕ) :
    coupledEnvAction G β γ emin emax pbar θ₀ p₀ (k + 1) =
      envActionStep pbar (coupledEnvAction G β γ emin emax pbar θ₀ p₀ k)
        (coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1)) := rfl

@[simp]
theorem coupledEffectiveField_eq (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) (k : ℕ) (i : V) :
    coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i =
      effectiveField G β (coupledAction G β γ emin emax pbar θ₀ p₀ k)
        (coupledEnvAction G β γ emin emax pbar θ₀ p₀ k) i := rfl

/-- Definitional unfolding of `Dynamics.coupledOpinion`. -/
lemma coupledOpinion_def (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (k : ℕ) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ k =
      (coupledState G β γ emin emax pbar θ₀ p₀ k).1 := rfl

/-- Definitional unfolding of `Dynamics.coupledAction`. -/
lemma coupledAction_def (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (k : ℕ) :
    coupledAction G β γ emin emax pbar θ₀ p₀ k =
      (coupledState G β γ emin emax pbar θ₀ p₀ k).2.1 := rfl

/-- Definitional unfolding of `Dynamics.coupledPollution`. -/
lemma coupledPollution_def (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (k : ℕ) :
    coupledPollution G β γ emin emax pbar θ₀ p₀ k =
      (coupledState G β γ emin emax pbar θ₀ p₀ k).2.2.1 := rfl

/-- Definitional unfolding of `Dynamics.coupledEnvAction`. -/
lemma coupledEnvAction_def (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (k : ℕ) :
    coupledEnvAction G β γ emin emax pbar θ₀ p₀ k =
      (coupledState G β γ emin emax pbar θ₀ p₀ k).2.2.2 := rfl

/-- Definitional unfolding of `Dynamics.coupledEffectiveField`. -/
lemma coupledEffectiveField_def (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) (k : ℕ) (i : V) :
    coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i =
      effectiveField G β (coupledAction G β γ emin emax pbar θ₀ p₀ k)
        (coupledEnvAction G β γ emin emax pbar θ₀ p₀ k) i := rfl

/-- Definitional unfolding of `Dynamics.coupledFullStep`. -/
lemma coupledFullStep_def (G : Digraph V) (β γ emin emax pbar : ℝ)
    (st : (V → ℝ) × (V → ℝ) × ℝ × ℝ) :
    coupledFullStep G β γ emin emax pbar st =
      (opinionStep G β st.1 st.2.1 st.2.2.2,
        fun i ↦ opinionActionStep (st.2.1 i) (opinionStep G β st.1 st.2.1 st.2.2.2 i),
        pollutionStep γ emin emax st.2.1 st.2.2.1,
        envActionStep pbar st.2.2.2 (pollutionStep γ emin emax st.2.1 st.2.2.1)) := rfl

@[simp]
theorem coupledState_zero (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ) :
    coupledState G β γ emin emax pbar θ₀ p₀ 0 =
      (θ₀, fun i ↦ initOpinionAction (θ₀ i), p₀, initEnvAction pbar p₀) := rfl

@[simp]
theorem coupledState_succ (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    (k : ℕ) :
    coupledState G β γ emin emax pbar θ₀ p₀ (k + 1) =
      coupledFullStep G β γ emin emax pbar (coupledState G β γ emin emax pbar θ₀ p₀ k) := rfl

@[simp]
theorem isBinaryAction_coupledAction (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) (k : ℕ) (i : V) :
    IsBinaryAction (coupledAction G β γ emin emax pbar θ₀ p₀ k i) := by
  induction k with
  | zero => exact isBinaryAction_initOpinionAction (θ₀ i)
  | succ k ih => exact ih.opinionActionStep _

@[simp]
theorem isBinaryAction_coupledEnvAction (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ)
    (p₀ : ℝ) (k : ℕ) :
    IsBinaryAction (coupledEnvAction G β γ emin emax pbar θ₀ p₀ k) := by
  induction k with
  | zero => exact isBinaryAction_initEnvAction pbar p₀
  | succ k ih => exact ih.envActionStep pbar _

private lemma coupledState_fst_snd_eq_decoupledState (G : Digraph V) (β γ emin emax pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ) (k : ℕ) :
    ((coupledState G β γ emin emax pbar θ₀ p₀ k).1,
      (coupledState G β γ emin emax pbar θ₀ p₀ k).2.1) =
      decoupledState G β (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ k =
        decoupledOpinion G β (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ k :=
      congrArg Prod.fst ih
    have h2 : coupledAction G β γ emin emax pbar θ₀ p₀ k =
        decoupledAction G β (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ k :=
      congrArg Prod.snd ih
    ext i
    · change coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i =
        decoupledOpinion G β (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ (k + 1) i
      rw [coupledOpinion_succ, decoupledOpinion_succ, h1, h2]
    · change coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i =
        decoupledAction G β (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ (k + 1) i
      rw [coupledAction_succ, decoupledAction_succ, coupledOpinion_succ, decoupledOpinion_succ,
        h1, h2]

/-- The coupled opinion trajectory coincides with the decoupled opinion trajectory driven by
`coupledEnvAction`. -/
theorem coupledOpinion_eq_decoupledOpinion (G : Digraph V) (β γ emin emax pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ) (k : ℕ) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ k =
      decoupledOpinion G β (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ k :=
  congrArg Prod.fst (coupledState_fst_snd_eq_decoupledState G β γ emin emax pbar θ₀ p₀ k)

/-- The coupled action trajectory coincides with the decoupled action trajectory driven by
`coupledEnvAction`. -/
theorem coupledAction_eq_decoupledAction (G : Digraph V) (β γ emin emax pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ) (k : ℕ) :
    coupledAction G β γ emin emax pbar θ₀ p₀ k =
      decoupledAction G β (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ k :=
  congrArg Prod.snd (coupledState_fst_snd_eq_decoupledState G β γ emin emax pbar θ₀ p₀ k)

/-- The coupled effective field coincides with the decoupled effective field driven by
`coupledEnvAction`. -/
theorem coupledEffectiveField_eq_decoupledEffectiveField (G : Digraph V) (β γ emin emax pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ) (k : ℕ) (i : V) :
    coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i =
      decoupledEffectiveField G β (coupledEnvAction G β γ emin emax pbar θ₀ p₀) θ₀ k i := by
  rw [coupledEffectiveField_eq, decoupledEffectiveField_eq,
    coupledAction_eq_decoupledAction]

/-- Rewritten coupled opinion step using `cubicOpinionMap` and `coupledEffectiveField`. -/
theorem coupledOpinion_succ_eq_cubicOpinionMap (G : Digraph V) (β γ emin emax pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ) (k : ℕ) {i : V} (hdeg : 0 < G.inDegree i) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i =
      cubicOpinionMap (coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i)
        (coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) := by
  rw [coupledOpinion_eq_decoupledOpinion, coupledOpinion_eq_decoupledOpinion,
    coupledEffectiveField_eq_decoupledEffectiveField]
  exact decoupledOpinion_succ_eq_cubicOpinionMap G β _ θ₀ k hdeg

/-- Extreme initial opinions `θ₀ i ∈ {-1, 1}` remain fixed along the coupled trajectory. -/
theorem coupledOpinion_eq_init_of_mem_pair (G : Digraph V) (β γ emin emax pbar : ℝ)
    {θ₀ : V → ℝ} (p₀ : ℝ) {i : V} (hθ : θ₀ i = 1 ∨ θ₀ i = -1) (k : ℕ) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ k i = θ₀ i := by
  rw [coupledOpinion_eq_decoupledOpinion]
  exact decoupledOpinion_eq_init_of_mem_pair G β _ hθ k

/-- Invariance of `[-1, 1]` along the coupled opinion trajectory. -/
theorem coupledOpinion_mem_Icc (G : Digraph V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (p₀ : ℝ) {i : V} (hdeg : 0 < G.inDegree i)
    (hθ : θ₀ i ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [coupledOpinion_eq_decoupledOpinion]
  exact decoupledOpinion_mem_Icc G hβ0 hβ1
    (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀) hdeg hθ k

/-- If `coupledEnvAction` equals `1`, then `coupledPollution ≤ pbar`. -/
theorem coupledEnvAction_eq_one_imp_le {G : Digraph V} {β γ emin emax pbar : ℝ}
    {θ₀ : V → ℝ} {p₀ : ℝ} {k : ℕ}
    (hqp : coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1) :
    coupledPollution G β γ emin emax pbar θ₀ p₀ k ≤ pbar := by
  cases k with
  | zero => rw [coupledEnvAction_zero, initEnvAction_eq_one_iff] at hqp; simpa using hqp
  | succ k =>
    rw [coupledEnvAction_succ] at hqp
    by_contra hgt; rw [not_le] at hgt; rw [envActionStep_of_gt _ _ hgt] at hqp; norm_num at hqp

/-- If `coupledEnvAction` equals `-1`, then `pbar ≤ coupledPollution`. -/
theorem coupledEnvAction_eq_neg_one_imp_ge {G : Digraph V} {β γ emin emax pbar : ℝ}
    {θ₀ : V → ℝ} {p₀ : ℝ} {k : ℕ}
    (hqp : coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = -1) :
    pbar ≤ coupledPollution G β γ emin emax pbar θ₀ p₀ k := by
  cases k with
  | zero => rw [coupledEnvAction_zero, initEnvAction_eq_neg_one_iff] at hqp; exact hqp.le
  | succ k =>
    rw [coupledEnvAction_succ] at hqp
    by_contra hlt; rw [not_le] at hlt; rw [envActionStep_of_lt _ _ hlt] at hqp; norm_num at hqp

/-- Strict inequality `coupledPollution < pbar` forces `coupledEnvAction = 1`. -/
theorem coupledEnvAction_eq_one_of_lt {G : Digraph V} {β γ emin emax pbar : ℝ}
    {θ₀ : V → ℝ} {p₀ : ℝ} {k : ℕ}
    (hp : coupledPollution G β γ emin emax pbar θ₀ p₀ k < pbar) :
    coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1 := by
  cases k with | zero => exact initEnvAction_of_lt hp | succ k => exact envActionStep_of_lt _ _ hp

/-- Strict inequality `pbar < coupledPollution` forces `coupledEnvAction = -1`. -/
theorem coupledEnvAction_eq_neg_one_of_gt {G : Digraph V} {β γ emin emax pbar : ℝ}
    {θ₀ : V → ℝ} {p₀ : ℝ} {k : ℕ}
    (hp : pbar < coupledPollution G β γ emin emax pbar θ₀ p₀ k) :
    coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = -1 := by
  cases k with | zero => exact initEnvAction_of_gt hp | succ k => exact envActionStep_of_gt _ _ hp

/-- If `coupledAction` equals `1`, the corresponding coupled opinion is nonnegative. -/
theorem coupledAction_eq_one_imp_nonneg {G : Digraph V} {β γ emin emax pbar : ℝ}
    {θ₀ : V → ℝ} {p₀ : ℝ} {k : ℕ} {i : V}
    (hq : coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) :
    0 ≤ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i := by
  rw [coupledAction_eq_decoupledAction] at hq
  rw [coupledOpinion_eq_decoupledOpinion]
  exact decoupledAction_eq_one_imp_nonneg hq

/-- If `coupledAction` equals `-1`, the corresponding coupled opinion is nonpositive. -/
theorem coupledAction_eq_neg_one_imp_nonpos {G : Digraph V} {β γ emin emax pbar : ℝ}
    {θ₀ : V → ℝ} {p₀ : ℝ} {k : ℕ} {i : V}
    (hq : coupledAction G β γ emin emax pbar θ₀ p₀ k i = -1) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ≤ 0 := by
  rw [coupledAction_eq_decoupledAction] at hq
  rw [coupledOpinion_eq_decoupledOpinion]
  exact decoupledAction_eq_neg_one_imp_nonpos hq

/-- A strictly positive coupled opinion forces `coupledAction` to equal `1`. -/
theorem coupledAction_eq_one_of_pos {G : Digraph V} {β γ emin emax pbar : ℝ}
    {θ₀ : V → ℝ} {p₀ : ℝ} {k : ℕ} {i : V}
    (hθ : 0 < coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) :
    coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1 := by
  rw [coupledOpinion_eq_decoupledOpinion] at hθ
  rw [coupledAction_eq_decoupledAction]
  exact decoupledAction_eq_one_of_pos hθ

/-- A strictly negative coupled opinion forces `coupledAction` to equal `-1`. -/
theorem coupledAction_eq_neg_one_of_neg {G : Digraph V} {β γ emin emax pbar : ℝ}
    {θ₀ : V → ℝ} {p₀ : ℝ} {k : ℕ} {i : V}
    (hθ : coupledOpinion G β γ emin emax pbar θ₀ p₀ k i < 0) :
    coupledAction G β γ emin emax pbar θ₀ p₀ k i = -1 := by
  rw [coupledOpinion_eq_decoupledOpinion] at hθ
  rw [coupledAction_eq_decoupledAction]
  exact decoupledAction_eq_neg_one_of_neg hθ

/-- Ambient state-space map on `(V → ℝ) × ℝ` representing one coupled step away from the
quantizer switching surfaces `θ_i = 0` and `p = pbar`. -/
noncomputable def coupledMap (G : Digraph V) (β γ emin emax pbar : ℝ)
    (st : (V → ℝ) × ℝ) : (V → ℝ) × ℝ :=
  (opinionStep G β st.1 (fun i ↦ initOpinionAction (st.1 i)) (initEnvAction pbar st.2),
    pollutionStep γ emin emax (fun i ↦ initOpinionAction (st.1 i)) st.2)

/-- Definitional unfolding of `Dynamics.coupledMap`. -/
lemma coupledMap_def (G : Digraph V) (β γ emin emax pbar : ℝ) (st : (V → ℝ) × ℝ) :
    coupledMap G β γ emin emax pbar st =
      (opinionStep G β st.1 (fun i ↦ initOpinionAction (st.1 i)) (initEnvAction pbar st.2),
        pollutionStep γ emin emax (fun i ↦ initOpinionAction (st.1 i)) st.2) := rfl

@[simp]
theorem coupledMap_fst (G : Digraph V) (β γ emin emax pbar : ℝ) (st : (V → ℝ) × ℝ) :
    (coupledMap G β γ emin emax pbar st).1 =
      opinionStep G β st.1 (fun i ↦ initOpinionAction (st.1 i)) (initEnvAction pbar st.2) := rfl

@[simp]
theorem coupledMap_snd (G : Digraph V) (β γ emin emax pbar : ℝ) (st : (V → ℝ) × ℝ) :
    (coupledMap G β γ emin emax pbar st).2 =
      pollutionStep γ emin emax (fun i ↦ initOpinionAction (st.1 i)) st.2 := rfl

/-- Along any prefix avoiding the switching surfaces `θ_i = 0` and `p = pbar`, iterates of
`coupledMap` agree with `(coupledOpinion, coupledPollution)`. -/
theorem coupledMap_iterate_eq_of_nonzero_and_ne (G : Digraph V) (β γ emin emax pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ) (k : ℕ)
    (hns : ∀ m < k,
      (∀ i, coupledOpinion G β γ emin emax pbar θ₀ p₀ m i ≠ 0) ∧
        coupledPollution G β γ emin emax pbar θ₀ p₀ m ≠ pbar) :
    (coupledMap G β γ emin emax pbar)^[k] (θ₀, p₀) =
      (coupledOpinion G β γ emin emax pbar θ₀ p₀ k,
        coupledPollution G β γ emin emax pbar θ₀ p₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hns_prev : ∀ m < k,
        (∀ i, coupledOpinion G β γ emin emax pbar θ₀ p₀ m i ≠ 0) ∧
          coupledPollution G β γ emin emax pbar θ₀ p₀ m ≠ pbar :=
      fun m hm ↦ hns m (Nat.lt_succ_of_lt hm)
    have hprev := ih hns_prev
    have hk := hns k (Nat.lt_succ_self k)
    have hq_eq : coupledAction G β γ emin emax pbar θ₀ p₀ k =
        fun i ↦ initOpinionAction (coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) := by
      ext i
      cases k with
      | zero => rfl
      | succ m =>
        rw [coupledAction_succ]
        exact opinionActionStep_eq_initOpinionAction_of_ne_zero _ (hk.1 i)
    have hqp_eq : coupledEnvAction G β γ emin emax pbar θ₀ p₀ k =
        initEnvAction pbar (coupledPollution G β γ emin emax pbar θ₀ p₀ k) := by
      cases k with
      | zero => rfl
      | succ m =>
        rw [coupledEnvAction_succ]
        exact envActionStep_eq_initEnvAction_of_ne pbar _ hk.2
    rw [Function.iterate_succ_apply', hprev]
    ext
    · rw [coupledMap_fst, coupledOpinion_succ, hq_eq, hqp_eq]
    · rw [coupledMap_snd, coupledPollution_succ, hq_eq]

end OffBorderAndTrajectories

section Asymptotics

/-- A sequence `u : ℕ → α` is eventually constant with value `a` if `u k = a` for all
sufficiently large `k`. -/
def IsEventuallyConstant {α : Type*} (u : ℕ → α) (a : α) : Prop :=
  ∀ᶠ k in Filter.atTop, u k = a

/-- Definitional unfolding of `Dynamics.IsEventuallyConstant`. -/
lemma isEventuallyConstant_def {α : Type*} (u : ℕ → α) (a : α) :
    IsEventuallyConstant u a = ∀ᶠ k in Filter.atTop, u k = a := rfl

@[simp, grind =]
theorem isEventuallyConstant_iff {α : Type*} {u : ℕ → α} {a : α} :
    IsEventuallyConstant u a ↔ ∀ᶠ k in Filter.atTop, u k = a := .rfl

/-- Explicit index characterization of eventual constancy. -/
theorem isEventuallyConstant_iff_exists_forall_ge {α : Type*} {u : ℕ → α} {a : α} :
    IsEventuallyConstant u a ↔ ∃ K : ℕ, ∀ k ≥ K, u k = a :=
  Filter.eventually_atTop

/-- A sequence `u : ℕ → α` is stationary if it is eventually constant with some limit `a`. -/
def IsStationarySeq {α : Type*} (u : ℕ → α) : Prop := ∃ a, IsEventuallyConstant u a

/-- Definitional unfolding of `Dynamics.IsStationarySeq`. -/
lemma isStationarySeq_def {α : Type*} (u : ℕ → α) :
    IsStationarySeq u = ∃ a, IsEventuallyConstant u a := rfl

@[simp, grind =]
theorem isStationarySeq_iff {α : Type*} {u : ℕ → α} :
    IsStationarySeq u ↔ ∃ a, ∀ᶠ k in Filter.atTop, u k = a := .rfl

/-- Eventual constancy with explicit limit `a` implies stationarity. -/
theorem IsEventuallyConstant.isStationarySeq {α : Type*} {u : ℕ → α} {a : α}
    (h : IsEventuallyConstant u a) : IsStationarySeq u := ⟨a, h⟩

/-- A real sequence `x` converges to a limit cycle `(c : Fin m → ℝ)` of length `m` if each residue
subsequence `k ↦ x (m * k + r)` converges to `c r`. -/
def ConvergesToLimitCycle (x : ℕ → ℝ) (m : ℕ) (c : Fin m → ℝ) : Prop :=
  ∀ r : Fin m, Filter.Tendsto (fun k ↦ x (m * k + r.1)) Filter.atTop (nhds (c r))

/-- Definitional unfolding of `Dynamics.ConvergesToLimitCycle`. -/
lemma convergesToLimitCycle_def (x : ℕ → ℝ) (m : ℕ) (c : Fin m → ℝ) :
    ConvergesToLimitCycle x m c =
      ∀ r : Fin m, Filter.Tendsto (fun k ↦ x (m * k + r.1)) Filter.atTop (nhds (c r)) := rfl

@[simp, grind =]
theorem convergesToLimitCycle_iff {x : ℕ → ℝ} {m : ℕ} {c : Fin m → ℝ} :
    ConvergesToLimitCycle x m c ↔
      ∀ r : Fin m, Filter.Tendsto (fun k ↦ x (m * k + r.1)) Filter.atTop (nhds (c r)) := .rfl

end Asymptotics

end Dynamics

end Papers.arxiv_2403_09473

