module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Gabriel González, Praful
   Gagrani, "Identifying Self-Amplifying Hypergraph Structures through Mathematical
   Optimization", arXiv:2412.15776 (v2), https://arxiv.org/abs/2412.15776. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiDirected
public import PaperLib.Optimization.Fractional.GeneralizedDinkelbach
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Self-Amplifying Subhypergraphs and the Maximal Amplification Factor: Core Definitions

This module formalizes the foundational definitions of Blanco, González, and Gagrani,
*Identifying Self-Amplifying Hypergraph Structures through Mathematical Optimization*
(`arXiv:2412.15776v2`, Section 2) on top of the canonical multi-directed hypergraph carrier
`MultiDirectedHypergraph V A` and the generalized fractional programming objective
`Optimization.Fractional.genFracObj` under standard Lean axioms.

## Main declarations

- `IsDrainNode`, `IsAmplifyingNode`: depletion ($\Phi^{\mathrm{net}}(x)_v < 0$) and net-amplifying
  ($0 < \Phi^{\mathrm{net}}(x)_v$) node predicates under an arc-intensity vector.
- `IsArcSelfSufficient`, `IsEntitySelfSufficient`, `IsSelfSufficient`: hyperarc self-sufficiency
  $(A^a)$, entity self-sufficiency $(A^v)$, and combined self-sufficiency on a node subset
  $M \subseteq \mathcal{N}'$.
- `IsNetPosRealizable`, `IsSelfAmplifying`, `IsMinimallySelfAmplifying`, `amplificationCore`:
  net-positive realizability, self-amplifying and minimally self-amplifying subhypergraphs, and the
  restricted stoichiometric core matrix $\mathbb{Q}|_{M, \cdot}$.
- `IsGrowthTrajectory`, `IsProportionalGrowth`, `isGrowthTrajectory_pow_smul_iff`: discrete-time
  output-to-input amplification trajectories and constant-factor proportional growth
  $x^{t+1} = \alpha x^t$.
- `posIntensitySet`, `nodeAmpRatio`, `ampFactor`, `maxAmpFactor`, `ampFactorReal`: extended-real
  (`ℝ≥0∞`) and real-valued (`ℝ`) amplification factors $\alpha(\mathcal{H}', M; x)$ and the
  Maximal Amplification Factor (MAF) $\alpha(\mathcal{H}', M)$, together with scale invariance,
  ambient-positivity equivalence, and positivity bridges under entity self-sufficiency.

## Source correspondence

- `arXiv:2412.15776v2`, Section 2:
  - Definitions 2.1–2.4 (directed multi-hypergraphs, input/output/net incidence matrices
    $\mathbb{S}, \mathbb{T}, \mathbb{Q}$, drain/amplifying nodes, subhypergraphs, and
    $M$-restricted subhypergraphs $\mathcal{H}'|_M$): represented directly on
    `MultiDirectedHypergraph`, `inMult`, `outMult`, `netMult`, `inMatrix`, `outMatrix`, `netMatrix`,
    `inFlow`, `outFlow`, `netFlow`, `IsSubhypergraph`, `induceNodes`, plus `IsDrainNode` and
    `IsAmplifyingNode`.
  - Definition 2.5 (Self-Amplifying Subhypergraph, $(A^a)$, $(A^v)$): `IsArcSelfSufficient`,
    `IsEntitySelfSufficient`, `IsSelfSufficient`, `IsNetPosRealizable`, `IsSelfAmplifying`,
    `IsMinimallySelfAmplifying`, `amplificationCore`.
  - Section 2.2 discrete-time amplification dynamics: `IsGrowthTrajectory`, `IsProportionalGrowth`,
    `isGrowthTrajectory_pow_smul_iff`.
  - Definition 2.6 (Amplification Factor and Maximal Amplification Factor): `nodeAmpRatio`,
    `ampFactor`, `maxAmpFactor`, `ampFactorReal`, `maxAmpFactor_eq_sSup_allPos`,
    `ampFactor_eq_ofReal_ampFactorReal`.
-/

public section

open scoped ENNReal Finset Matrix

namespace Papers.arxiv_2412_15776

section Preliminaries

variable {V A : Type*}

/-- A node `v` is a *drain node* of `H` under intensity vector `x` if its net flow is strictly
negative (`H.netFlow x v < 0`). -/
def IsDrainNode (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) : Prop :=
  H.netFlow x v < 0

theorem isDrainNode_def (H : MultiDirectedHypergraph V A) (x : A → ℝ) :
    IsDrainNode H x = fun v ↦ H.netFlow x v < 0 := by rfl

@[simp, grind =]
theorem isDrainNode_iff {H : MultiDirectedHypergraph V A} {x : A → ℝ} {v : V} :
    IsDrainNode H x v ↔ H.netFlow x v < 0 := Iff.rfl

/-- A node `v` is an *amplifying node* of `H` under intensity vector `x` if its net flow is
strictly positive (`0 < H.netFlow x v`). -/
def IsAmplifyingNode (H : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) : Prop :=
  0 < H.netFlow x v

theorem isAmplifyingNode_def (H : MultiDirectedHypergraph V A) (x : A → ℝ) :
    IsAmplifyingNode H x = fun v ↦ 0 < H.netFlow x v := by rfl

@[simp, grind =]
theorem isAmplifyingNode_iff {H : MultiDirectedHypergraph V A} {x : A → ℝ} {v : V} :
    IsAmplifyingNode H x v ↔ 0 < H.netFlow x v := Iff.rfl

/-- *Hyperarc self-sufficiency* (`(A^a)`): every active hyperarc `a ∈ H'.arcs` has at least one
target node in `M` (`0 < H'.outMult v a`) and at least one source node in `M`
(`0 < H'.inMult v' a`). -/
def IsArcSelfSufficient (H' : MultiDirectedHypergraph V A) (M : Finset V) : Prop :=
  ∀ a ∈ H'.arcs, (∃ v ∈ M, 0 < H'.outMult v a) ∧ (∃ v' ∈ M, 0 < H'.inMult v' a)

theorem isArcSelfSufficient_def (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    IsArcSelfSufficient H' M =
      (∀ a ∈ H'.arcs, (∃ v ∈ M, 0 < H'.outMult v a) ∧ (∃ v' ∈ M, 0 < H'.inMult v' a)) := by rfl

@[simp, grind =]
theorem isArcSelfSufficient_iff {H' : MultiDirectedHypergraph V A} {M : Finset V} :
    IsArcSelfSufficient H' M ↔
      ∀ a ∈ H'.arcs, (∃ v ∈ M, 0 < H'.outMult v a) ∧ (∃ v' ∈ M, 0 < H'.inMult v' a) := Iff.rfl

/-- *Entity (node) self-sufficiency* (`(A^v)`): every node `v ∈ M` appears with positive output
multiplicity in at least one active hyperarc `a ∈ H'.arcs` and with positive input multiplicity in
at least one active hyperarc `a' ∈ H'.arcs`. -/
def IsEntitySelfSufficient (H' : MultiDirectedHypergraph V A) (M : Finset V) : Prop :=
  ∀ v ∈ M, (∃ a ∈ H'.arcs, 0 < H'.outMult v a) ∧ (∃ a' ∈ H'.arcs, 0 < H'.inMult v a')

theorem isEntitySelfSufficient_def (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    IsEntitySelfSufficient H' M =
      (∀ v ∈ M, (∃ a ∈ H'.arcs, 0 < H'.outMult v a) ∧
        (∃ a' ∈ H'.arcs, 0 < H'.inMult v a')) := by rfl

@[simp, grind =]
theorem isEntitySelfSufficient_iff {H' : MultiDirectedHypergraph V A} {M : Finset V} :
    IsEntitySelfSufficient H' M ↔
      ∀ v ∈ M, (∃ a ∈ H'.arcs, 0 < H'.outMult v a) ∧ (∃ a' ∈ H'.arcs, 0 < H'.inMult v a') := Iff.rfl

/-- Combined *self-sufficiency* of a subhypergraph `H'` with respect to a node subset `M`:
`M ⊆ H'.nodes`, `IsArcSelfSufficient H' M`, and `IsEntitySelfSufficient H' M`. -/
def IsSelfSufficient (H' : MultiDirectedHypergraph V A) (M : Finset V) : Prop :=
  M ⊆ H'.nodes ∧ IsArcSelfSufficient H' M ∧ IsEntitySelfSufficient H' M

theorem isSelfSufficient_def (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    IsSelfSufficient H' M =
      (M ⊆ H'.nodes ∧ IsArcSelfSufficient H' M ∧ IsEntitySelfSufficient H' M) := by rfl

@[simp, grind =]
theorem isSelfSufficient_iff {H' : MultiDirectedHypergraph V A} {M : Finset V} :
    IsSelfSufficient H' M ↔
      M ⊆ H'.nodes ∧ IsArcSelfSufficient H' M ∧ IsEntitySelfSufficient H' M := Iff.rfl

theorem IsSelfSufficient.subset_nodes {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (h : IsSelfSufficient H' M) : M ⊆ H'.nodes := h.1

theorem IsSelfSufficient.arcSelfSufficient {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (h : IsSelfSufficient H' M) : IsArcSelfSufficient H' M := h.2.1

theorem IsSelfSufficient.entitySelfSufficient {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (h : IsSelfSufficient H' M) : IsEntitySelfSufficient H' M := h.2.2

/-- When `M` is nonempty and `IsEntitySelfSufficient H' M` holds, `H'.arcs` is nonempty. -/
theorem IsEntitySelfSufficient.arcs_nonempty {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) (h : IsEntitySelfSufficient H' M) : H'.arcs.Nonempty := by
  rcases hM with ⟨v, hv⟩
  rcases (h v hv).1 with ⟨a, ha, _⟩
  exact ⟨a, ha⟩

/-- *Net-positive realizability* of `H'` on `M`: there exists an arc-intensity vector `x : A → ℝ`
strictly positive on `H'.arcs` such that `0 < H'.netFlow x v` for every `v ∈ M`. -/
def IsNetPosRealizable (H' : MultiDirectedHypergraph V A) (M : Finset V) : Prop :=
  ∃ x : A → ℝ, (∀ a ∈ H'.arcs, 0 < x a) ∧ ∀ v ∈ M, 0 < H'.netFlow x v

theorem isNetPosRealizable_def (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    IsNetPosRealizable H' M =
      (∃ x : A → ℝ, (∀ a ∈ H'.arcs, 0 < x a) ∧ ∀ v ∈ M, 0 < H'.netFlow x v) := by rfl

@[simp, grind =]
theorem isNetPosRealizable_iff {H' : MultiDirectedHypergraph V A} {M : Finset V} :
    IsNetPosRealizable H' M ↔
      ∃ x : A → ℝ, (∀ a ∈ H'.arcs, 0 < x a) ∧ ∀ v ∈ M, 0 < H'.netFlow x v := Iff.rfl

/-- Net-positive realizability on `H'.arcs` is equivalent to net-positive realizability using an
intensity vector strictly positive on the entire ambient index type `A`. -/
theorem isNetPosRealizable_iff_exists_all_pos (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    IsNetPosRealizable H' M ↔ ∃ x : A → ℝ, (∀ a : A, 0 < x a) ∧ ∀ v ∈ M, 0 < H'.netFlow x v := by
  rw [isNetPosRealizable_iff, H'.exists_pos_netFlow_iff_exists_nonneg,
    H'.exists_pos_all_netFlow_iff_exists_nonneg]

/-- Net-positive realizability is equivalent to existence of a nonnegative intensity vector on
`H'.arcs` achieving strictly positive net flow on `M`. -/
theorem isNetPosRealizable_iff_exists_nonneg (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    IsNetPosRealizable H' M ↔
      ∃ x : A → ℝ, (∀ a ∈ H'.arcs, 0 ≤ x a) ∧ ∀ v ∈ M, 0 < H'.netFlow x v :=
  H'.exists_pos_netFlow_iff_exists_nonneg M

/-- Gordan–Stiemke–Farkas dual characterization of `IsNetPosRealizable H' M`: net-positive
realizability holds iff `M` admits no nonzero nonnegative sub-conservation weight vector `y`. -/
theorem isNetPosRealizable_iff_not_exists_semipos_conservation
    (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    IsNetPosRealizable H' M ↔
      ¬ ∃ y : V → ℝ, (∀ v ∈ M, 0 ≤ y v) ∧ (∃ v ∈ M, 0 < y v) ∧
          ∀ a ∈ H'.arcs, ∑ v ∈ M, y v * (H'.netMult v a : ℝ) ≤ 0 :=
  H'.exists_pos_netFlow_iff_not_exists_semipos_conservation M

/-- `H'` is a *self-amplifying subhypergraph* of `H` with respect to `M` if `H' ≤ H`, `H'` is
self-sufficient on `M`, and `H'` is net-positive realizable on `M`. -/
def IsSelfAmplifying (H H' : MultiDirectedHypergraph V A) (M : Finset V) : Prop :=
  H' ≤ H ∧ IsSelfSufficient H' M ∧ IsNetPosRealizable H' M

theorem isSelfAmplifying_def (H H' : MultiDirectedHypergraph V A) (M : Finset V) :
    IsSelfAmplifying H H' M =
      (H' ≤ H ∧ IsSelfSufficient H' M ∧ IsNetPosRealizable H' M) := by rfl

@[simp, grind =]
theorem isSelfAmplifying_iff {H H' : MultiDirectedHypergraph V A} {M : Finset V} :
    IsSelfAmplifying H H' M ↔ H' ≤ H ∧ IsSelfSufficient H' M ∧ IsNetPosRealizable H' M := Iff.rfl

theorem IsSelfAmplifying.le {H H' : MultiDirectedHypergraph V A} {M : Finset V}
    (h : IsSelfAmplifying H H' M) : H' ≤ H := h.1

theorem IsSelfAmplifying.selfSufficient {H H' : MultiDirectedHypergraph V A} {M : Finset V}
    (h : IsSelfAmplifying H H' M) : IsSelfSufficient H' M := h.2.1

theorem IsSelfAmplifying.netPosRealizable {H H' : MultiDirectedHypergraph V A} {M : Finset V}
    (h : IsSelfAmplifying H H' M) : IsNetPosRealizable H' M := h.2.2

/-- A subhypergraph `H'` of `H` is *minimally self-amplifying* on a nonempty node set `M` if
`H'` is self-amplifying on `M` and its `M`-restricted subhypergraph contains no proper
nonempty self-amplifying subhypergraph `(H'', M'')` (with `M'' ⊆ M`, `H'' ≤ H'`, and either
`H''.arcs ≠ H'.arcs` or `M'' ≠ M`). -/
def IsMinimallySelfAmplifying (H H' : MultiDirectedHypergraph V A) (M : Finset V) : Prop :=
  M.Nonempty ∧ IsSelfAmplifying H H' M ∧
    ∀ (H'' : MultiDirectedHypergraph V A) (M'' : Finset V),
      M''.Nonempty → M'' ⊆ M → IsSelfAmplifying H' H'' M'' →
        H''.arcs = H'.arcs ∧ M'' = M

theorem isMinimallySelfAmplifying_def (H H' : MultiDirectedHypergraph V A) (M : Finset V) :
    IsMinimallySelfAmplifying H H' M =
      (M.Nonempty ∧ IsSelfAmplifying H H' M ∧
        ∀ (H'' : MultiDirectedHypergraph V A) (M'' : Finset V),
          M''.Nonempty → M'' ⊆ M → IsSelfAmplifying H' H'' M'' →
            H''.arcs = H'.arcs ∧ M'' = M) := by rfl

@[simp, grind =]
theorem isMinimallySelfAmplifying_iff {H H' : MultiDirectedHypergraph V A} {M : Finset V} :
    IsMinimallySelfAmplifying H H' M ↔
      M.Nonempty ∧ IsSelfAmplifying H H' M ∧
        ∀ (H'' : MultiDirectedHypergraph V A) (M'' : Finset V),
          M''.Nonempty → M'' ⊆ M → IsSelfAmplifying H' H'' M'' →
            H''.arcs = H'.arcs ∧ M'' = M := Iff.rfl

/-- The *amplification core* matrix `ℚ|_{M, ·} : Matrix M H'.arcs ℤ` associated with `(H', M)`,
restricting rows of `H'.netMatrix ℤ` to `M` and columns to `H'.arcs`. -/
noncomputable def amplificationCore (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    Matrix M H'.arcs ℤ :=
  Matrix.of fun v a ↦ H'.netMult v.1 a.1

theorem amplificationCore_def (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    amplificationCore H' M = Matrix.of fun v a ↦ H'.netMult v.1 a.1 := by rfl

@[simp, grind =]
theorem amplificationCore_apply (H' : MultiDirectedHypergraph V A) (M : Finset V)
    (v : M) (a : H'.arcs) : amplificationCore H' M v a = H'.netMult v.1 a.1 := by rfl

end Preliminaries

section DynamicsAndAmplificationFactor

variable {V A : Type*}

/-- A discrete-time intensity sequence `xSeq : ℕ → A → ℝ` is an *output-to-input growth
trajectory* of `H'` on `M` if every iterate is nonnegative on `H'.arcs` and the output of `M` at
step `t` covers the input of `M` at step `t + 1` (`𝕋_M x^t ≥ 𝕊_M x^{t+1}`). -/
def IsGrowthTrajectory (H' : MultiDirectedHypergraph V A) (M : Finset V) (xSeq : ℕ → A → ℝ) :
    Prop :=
  (∀ t, ∀ a ∈ H'.arcs, 0 ≤ xSeq t a) ∧
    ∀ t, ∀ v ∈ M, H'.inFlow (xSeq (t + 1)) v ≤ H'.outFlow (xSeq t) v

theorem isGrowthTrajectory_def (H' : MultiDirectedHypergraph V A) (M : Finset V)
    (xSeq : ℕ → A → ℝ) :
    IsGrowthTrajectory H' M xSeq =
      ((∀ t, ∀ a ∈ H'.arcs, 0 ≤ xSeq t a) ∧
        ∀ t, ∀ v ∈ M, H'.inFlow (xSeq (t + 1)) v ≤ H'.outFlow (xSeq t) v) := by rfl

@[simp, grind =]
theorem isGrowthTrajectory_iff {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {xSeq : ℕ → A → ℝ} :
    IsGrowthTrajectory H' M xSeq ↔
      (∀ t, ∀ a ∈ H'.arcs, 0 ≤ xSeq t a) ∧
        ∀ t, ∀ v ∈ M, H'.inFlow (xSeq (t + 1)) v ≤ H'.outFlow (xSeq t) v := Iff.rfl

/-- Single-step *proportional growth condition* `𝕋_M x₀ ≥ α 𝕊_M x₀` for initial nonnegative
intensity `x₀` and scalar factor `0 ≤ α`. -/
def IsProportionalGrowth (H' : MultiDirectedHypergraph V A) (M : Finset V)
    (x₀ : A → ℝ) (α : ℝ) : Prop :=
  (∀ a ∈ H'.arcs, 0 ≤ x₀ a) ∧ 0 ≤ α ∧ ∀ v ∈ M, α * H'.inFlow x₀ v ≤ H'.outFlow x₀ v

theorem isProportionalGrowth_def (H' : MultiDirectedHypergraph V A) (M : Finset V)
    (x₀ : A → ℝ) (α : ℝ) :
    IsProportionalGrowth H' M x₀ α =
      ((∀ a ∈ H'.arcs, 0 ≤ x₀ a) ∧ 0 ≤ α ∧ ∀ v ∈ M, α * H'.inFlow x₀ v ≤ H'.outFlow x₀ v) := by rfl

@[simp, grind =]
theorem isProportionalGrowth_iff {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {x₀ : A → ℝ} {α : ℝ} :
    IsProportionalGrowth H' M x₀ α ↔
      (∀ a ∈ H'.arcs, 0 ≤ x₀ a) ∧ 0 ≤ α ∧ ∀ v ∈ M, α * H'.inFlow x₀ v ≤ H'.outFlow x₀ v := Iff.rfl

/-- For `0 < α` and `x₀ ≥ 0` on `H'.arcs`, the geometric sequence `x^t = α^t • x₀` satisfies
`IsGrowthTrajectory H' M` if and only if `(x₀, α)` satisfies `IsProportionalGrowth H' M x₀ α`. -/
theorem isGrowthTrajectory_pow_smul_iff {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {x₀ : A → ℝ} {α : ℝ} (hα : 0 < α) (hx₀ : ∀ a ∈ H'.arcs, 0 ≤ x₀ a) :
    IsGrowthTrajectory H' M (fun t ↦ (α ^ t) • x₀) ↔ IsProportionalGrowth H' M x₀ α := by
  rw [isGrowthTrajectory_iff, isProportionalGrowth_iff]
  refine ⟨fun ⟨_, hstep⟩ ↦ ⟨hx₀, hα.le, fun v hv ↦ ?_⟩, fun ⟨_, _, hprop⟩ ↦ ⟨?_, fun t v hv ↦ ?_⟩⟩
  · have h0 := hstep 0 v hv
    simpa [pow_zero, pow_one, one_smul, H'.inFlow_smul] using h0
  · intro t a ha
    exact mul_nonneg (pow_nonneg hα.le t) (hx₀ a ha)
  · rw [pow_succ, ← smul_smul, H'.inFlow_smul, H'.inFlow_smul, H'.outFlow_smul]
    linarith [mul_le_mul_of_nonneg_left (hprop v hv) (pow_nonneg hα.le t)]

/-- The cone `{x : A → ℝ | ∀ a ∈ H'.arcs, 0 < x a}` of strictly positive arc-intensity vectors on
`H'.arcs`. -/
def posIntensitySet (H' : MultiDirectedHypergraph V A) : Set (A → ℝ) :=
  {x : A → ℝ | ∀ a ∈ H'.arcs, 0 < x a}

theorem posIntensitySet_def (H' : MultiDirectedHypergraph V A) :
    posIntensitySet H' = {x : A → ℝ | ∀ a ∈ H'.arcs, 0 < x a} := by rfl

@[simp, grind =]
theorem mem_posIntensitySet_iff {H' : MultiDirectedHypergraph V A} {x : A → ℝ} :
    x ∈ posIntensitySet H' ↔ ∀ a ∈ H'.arcs, 0 < x a := Iff.rfl

theorem unit_mem_posIntensitySet (H' : MultiDirectedHypergraph V A) :
    (fun _ : A ↦ (1 : ℝ)) ∈ posIntensitySet H' :=
  fun _ _ ↦ zero_lt_one

/-- Pointwise extended-real amplification ratio `ENNReal.ofReal (outFlow) / ENNReal.ofReal (inFlow)`
at node `v` under intensity vector `x`. -/
noncomputable def nodeAmpRatio (H' : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) : ℝ≥0∞ :=
  ENNReal.ofReal (H'.outFlow x v) / ENNReal.ofReal (H'.inFlow x v)

theorem nodeAmpRatio_def (H' : MultiDirectedHypergraph V A) :
    nodeAmpRatio H' = fun x v ↦
      ENNReal.ofReal (H'.outFlow x v) / ENNReal.ofReal (H'.inFlow x v) := by rfl

@[simp, grind =]
theorem nodeAmpRatio_apply (H' : MultiDirectedHypergraph V A) (x : A → ℝ) (v : V) :
    nodeAmpRatio H' x v =
      ENNReal.ofReal (H'.outFlow x v) / ENNReal.ofReal (H'.inFlow x v) := by rfl

/-- The extended-real *amplification factor* `α(H', M; x) = inf_{v ∈ M} nodeAmpRatio H' x v` of
`H'` over `M` under intensity vector `x`. -/
noncomputable def ampFactor (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ) : ℝ≥0∞ :=
  M.inf (nodeAmpRatio H' x)

theorem ampFactor_def (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    ampFactor H' M = fun x ↦ M.inf (nodeAmpRatio H' x) := by rfl

@[simp, grind =]
theorem ampFactor_apply (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ) :
    ampFactor H' M x = M.inf (nodeAmpRatio H' x) := by rfl

/-- Active-arc congruence for `nodeAmpRatio`. -/
theorem nodeAmpRatio_congr {H' : MultiDirectedHypergraph V A} {x y : A → ℝ}
    (hxy : ∀ a ∈ H'.arcs, x a = y a) (v : V) :
    nodeAmpRatio H' x v = nodeAmpRatio H' y v := by
  rw [nodeAmpRatio_apply, nodeAmpRatio_apply, H'.outFlow_congr hxy, H'.inFlow_congr hxy]

/-- Active-arc congruence for `ampFactor`. -/
theorem ampFactor_congr {H' : MultiDirectedHypergraph V A} {M : Finset V} {x y : A → ℝ}
    (hxy : ∀ a ∈ H'.arcs, x a = y a) :
    ampFactor H' M x = ampFactor H' M y := by
  rw [ampFactor_apply, ampFactor_apply]
  exact Finset.inf_congr rfl fun v _ ↦ nodeAmpRatio_congr hxy v

/-- Positive scalar homogeneity of `nodeAmpRatio`. -/
theorem nodeAmpRatio_smul {H' : MultiDirectedHypergraph V A} {c : ℝ} (hc : 0 < c)
    (x : A → ℝ) (v : V) : nodeAmpRatio H' (c • x) v = nodeAmpRatio H' x v := by
  rw [nodeAmpRatio_apply, nodeAmpRatio_apply, H'.outFlow_smul, H'.inFlow_smul,
    ENNReal.ofReal_mul hc.le, ENNReal.ofReal_mul hc.le]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top

/-- Positive scalar homogeneity of `ampFactor`: `α(H', M; c • x) = α(H', M; x)` for `0 < c`. -/
theorem ampFactor_smul {H' : MultiDirectedHypergraph V A} {M : Finset V} {c : ℝ} (hc : 0 < c)
    (x : A → ℝ) : ampFactor H' M (c • x) = ampFactor H' M x := by
  rw [ampFactor_apply, ampFactor_apply]
  exact Finset.inf_congr rfl fun v _ ↦ nodeAmpRatio_smul hc x v

/-- The *Maximal Amplification Factor* (MAF) `α(H', M) ∈ ℝ≥0∞`, defined as the supremum of
`ampFactor H' M x` over all strictly positive intensity vectors `x ∈ posIntensitySet H'`. -/
noncomputable def maxAmpFactor (H' : MultiDirectedHypergraph V A) (M : Finset V) : ℝ≥0∞ :=
  sSup (ampFactor H' M '' posIntensitySet H')

theorem maxAmpFactor_def (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    maxAmpFactor H' M = sSup (ampFactor H' M '' posIntensitySet H') := by rfl

theorem le_maxAmpFactor {H' : MultiDirectedHypergraph V A} {M : Finset V} {x : A → ℝ}
    (hx : x ∈ posIntensitySet H') : ampFactor H' M x ≤ maxAmpFactor H' M :=
  le_sSup ⟨x, hx, rfl⟩

/-- Optimizing over `x` strictly positive on `H'.arcs` yields the exact same MAF as optimizing over
`x` strictly positive on the entire ambient type `A`. -/
theorem maxAmpFactor_eq_sSup_allPos (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    maxAmpFactor H' M = sSup (ampFactor H' M '' {x : A → ℝ | ∀ a : A, 0 < x a}) := by
  classical
  rw [maxAmpFactor_def]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    let x' : A → ℝ := fun a ↦ if a ∈ H'.arcs then x a else 1
    have hx' : ∀ a : A, 0 < x' a := fun a ↦ by
      simp only [x']; split_ifs with ha
      · exact hx a ha
      · exact zero_lt_one
    have hcongr : ampFactor H' M x = ampFactor H' M x' :=
      ampFactor_congr fun a ha ↦ by simp [x', ha]
    rw [hcongr]
    exact le_sSup ⟨x', hx', rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_sSup ⟨x, fun a _ ↦ hx a, rfl⟩

/-- Real-valued amplification factor `ampFactorReal H' M x = min_{v ∈ M} (outFlow / inFlow)`,
instantiating `Optimization.Fractional.genFracObj` with numerators `outFlow` and denominators
`inFlow`. -/
noncomputable def ampFactorReal (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ) : ℝ :=
  Optimization.Fractional.genFracObj M (fun v y ↦ H'.outFlow y v) (fun v y ↦ H'.inFlow y v) x

theorem ampFactorReal_def (H' : MultiDirectedHypergraph V A) (M : Finset V) :
    ampFactorReal H' M = Optimization.Fractional.genFracObj M
      (fun v y ↦ H'.outFlow y v) (fun v y ↦ H'.inFlow y v) := by rfl

@[simp, grind =]
theorem ampFactorReal_apply (H' : MultiDirectedHypergraph V A) (M : Finset V) (x : A → ℝ) :
    ampFactorReal H' M x = Optimization.Fractional.genFracObj M
      (fun v y ↦ H'.outFlow y v) (fun v y ↦ H'.inFlow y v) x := by rfl

/-- Whenever `M` is nonempty, `x ≥ 0` on `H'.arcs`, and `0 < H'.inFlow x v` for all `v ∈ M`, the
real amplification factor is nonnegative and casts via `ENNReal.ofReal` to `ampFactor H' M x`. -/
theorem ampFactor_eq_ofReal_ampFactorReal {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) {x : A → ℝ} (hx : ∀ a ∈ H'.arcs, 0 ≤ x a)
    (hin : ∀ v ∈ M, 0 < H'.inFlow x v) :
    0 ≤ ampFactorReal H' M x ∧ ampFactor H' M x = ENNReal.ofReal (ampFactorReal H' M x) := by
  have hnn : 0 ≤ ampFactorReal H' M x := by
    rw [ampFactorReal_apply, Optimization.Fractional.le_genFracObj_iff_forall_mem hM]
    exact fun v hv ↦ div_nonneg (H'.outFlow_nonneg hx v) (hin v hv).le
  refine ⟨hnn, ?_⟩
  rw [ampFactor_apply, ← Finset.inf'_eq_inf hM, ampFactorReal_apply,
    Optimization.Fractional.genFracObj_eq_inf' hM]
  apply le_antisymm
  · obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf' hM (fun v ↦ H'.outFlow x v / H'.inFlow x v)
    rw [heq]
    refine (Finset.inf'_le (nodeAmpRatio H' x) hv).trans ?_
    rw [nodeAmpRatio_apply, ENNReal.ofReal_div_of_pos (hin v hv)]
  · rw [Finset.le_inf'_iff]
    intro v hv
    rw [nodeAmpRatio_apply, ← ENNReal.ofReal_div_of_pos (hin v hv)]
    exact ENNReal.ofReal_le_ofReal (Finset.inf'_le _ hv)

/-- Under entity self-sufficiency on `M`, every `x ∈ posIntensitySet H'` induces strictly positive
input flow at every node `v ∈ M`. -/
theorem IsEntitySelfSufficient.inFlow_pos {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hent : IsEntitySelfSufficient H' M) {x : A → ℝ} (hx : x ∈ posIntensitySet H')
    {v : V} (hv : v ∈ M) : 0 < H'.inFlow x v := by
  rcases (hent v hv).2 with ⟨a, ha, hmult⟩
  rw [H'.inFlow_def]
  exact Finset.sum_pos'
    (fun b hb ↦ mul_nonneg (Nat.cast_nonneg _) (hx b hb).le)
    ⟨a, ha, mul_pos (Nat.cast_pos.mpr hmult) (hx a ha)⟩

/-- Under entity self-sufficiency on `M`, every `x ∈ posIntensitySet H'` induces strictly positive
output flow at every node `v ∈ M`. -/
theorem IsEntitySelfSufficient.outFlow_pos {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hent : IsEntitySelfSufficient H' M) {x : A → ℝ} (hx : x ∈ posIntensitySet H')
    {v : V} (hv : v ∈ M) : 0 < H'.outFlow x v := by
  rcases (hent v hv).1 with ⟨a, ha, hmult⟩
  rw [H'.outFlow_def]
  exact Finset.sum_pos'
    (fun b hb ↦ mul_nonneg (Nat.cast_nonneg _) (hx b hb).le)
    ⟨a, ha, mul_pos (Nat.cast_pos.mpr hmult) (hx a ha)⟩

/-- Under entity self-sufficiency on nonempty `M`, every `x ∈ posIntensitySet H'` yields
`0 < ampFactorReal H' M x` and `ampFactor H' M x = ENNReal.ofReal (ampFactorReal H' M x)`. -/
theorem IsEntitySelfSufficient.ampFactorReal_pos {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) (hent : IsEntitySelfSufficient H' M) {x : A → ℝ}
    (hx : x ∈ posIntensitySet H') :
    0 < ampFactorReal H' M x ∧ ampFactor H' M x = ENNReal.ofReal (ampFactorReal H' M x) := by
  have hpos : 0 < ampFactorReal H' M x := by
    rw [ampFactorReal_apply, Optimization.Fractional.lt_genFracObj_iff_forall_mem hM]
    exact fun v hv ↦ div_pos (hent.outFlow_pos hx hv) (hent.inFlow_pos hx hv)
  exact ⟨hpos, (ampFactor_eq_ofReal_ampFactorReal hM (fun a ha ↦ (hx a ha).le)
    fun v hv ↦ hent.inFlow_pos hx hv).2⟩

end DynamicsAndAmplificationFactor

end Papers.arxiv_2412_15776
