module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, Michael Herty, Jiehong Liu,
   Chiara Segala, "The turnpike property for high-dimensional interacting agent systems in
   discrete time", arXiv:2404.06134 (v1), https://arxiv.org/abs/2404.06134. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrete-Time Multi-Agent Optimal Control: Definitions and Turnpike Predicates

Core definitions, norms, explicit-Euler multi-agent dynamics, running and finite-horizon costs,
static equilibrium predicates, strict dissipativity, cheap controllability, and the interior
turnpike property for discrete-time interacting agent systems on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2404_06134.AgentState`, `Papers.arxiv_2404_06134.constAgentState`: multi-agent
  state configuration `(Fin N → EuclideanSpace ℝ (Fin d))` and uniform consensus configuration.
- `Papers.arxiv_2404_06134.agentNormSq`, `Papers.arxiv_2404_06134.agentNorm`,
  `Papers.arxiv_2404_06134.agentNorm_eq_piLp_norm`, `Papers.arxiv_2404_06134.discreteLyapunov`:
  squared and Euclidean multi-agent norms `‖·‖_N` and discrete Lyapunov functional `L_N`.
- `Papers.arxiv_2404_06134.IsBoundedKernel`, `Papers.arxiv_2404_06134.IsSymmetricKernel`:
  uniform boundedness (`|P x y| ≤ C_P` with `0 ≤ C_P`) and symmetry predicates on pairwise
  interaction kernels.
- `Papers.arxiv_2404_06134.agentDrift`, `Papers.arxiv_2404_06134.eulerStep`,
  `Papers.arxiv_2404_06134.eulerTrajectory`: explicit-Euler multi-agent dynamics realized via
  `Dynamics.stateRollout`.
- `Papers.arxiv_2404_06134.runningCost`, `Papers.arxiv_2404_06134.discreteCost`,
  `Papers.arxiv_2404_06134.optimalValue`, `Papers.arxiv_2404_06134.IsOptimalControl`,
  `Papers.arxiv_2404_06134.supplyRate`, `Papers.arxiv_2404_06134.IsStationaryPair`: running
  tracking-plus-Tikhonov cost `g`, discrete objective `J_N`, optimal value `v_N`, supply rate `ω`,
  and static equilibrium predicate.
- `Papers.arxiv_2404_06134.HasInteriorTurnpikeDecay`,
  `Papers.arxiv_2404_06134.IsStrictlyDissipative`,
  `Papers.arxiv_2404_06134.IsCheaplyControllable`: interior turnpike property, strict
  dissipativity, and cheap control condition.

## Source correspondence

In `arXiv:2404.06134v1`:
- Section 2, Eqs. (3)--(6): `AgentState`, `constAgentState`, `agentNormSq`, `agentNorm`,
  `IsBoundedKernel` (uniform kernel bound `|P(x, y)| ≤ C_P` generalizing Eq. (5)), `agentDrift`,
  `eulerStep`, `eulerTrajectory`.
- Section 2, Eqs. (7)--(12): `runningCost`, `discreteCost`, `optimalValue`, `IsOptimalControl`,
  `IsStationaryPair`.
- Section 2, Definition 2.1 / Eq. (14): `HasInteriorTurnpikeDecay`.
- Section 3.1, Definition 3.1: `supplyRate`, `IsStrictlyDissipative`.
- Section 3.2, Definition 3.2 / Eq. (16): `IsCheaplyControllable`.
- Section 3.3, Lemma 3.3 / Eq. (28): `discreteLyapunov`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06134

/-! ### 1. Multi-agent states and norms -/

section AgentSpace

/-- State or control configuration of `N` agents in `EuclideanSpace ℝ (Fin d)`. -/
abbrev AgentState (d N : ℕ) : Type := Fin N → EuclideanSpace ℝ (Fin d)

/-- Uniform consensus configuration where every agent occupies `ψBar : EuclideanSpace ℝ (Fin d)`. -/
def constAgentState {d : ℕ} (N : ℕ) (ψBar : EuclideanSpace ℝ (Fin d)) : AgentState d N :=
  fun _ ↦ ψBar

/-- Definitional unfolding of `constAgentState`. -/
theorem constAgentState_def {d : ℕ} (N : ℕ) (ψBar : EuclideanSpace ℝ (Fin d)) :
    constAgentState N ψBar = fun _ ↦ ψBar := rfl

/-- Pointwise evaluation of `constAgentState`. -/
@[simp, grind =]
lemma constAgentState_apply {d : ℕ} (N : ℕ) (ψBar : EuclideanSpace ℝ (Fin d)) (k : Fin N) :
    constAgentState N ψBar k = ψBar := rfl

/-- Squared multi-agent Euclidean norm `‖ψ‖_N^2 = ∑_{k=1}^N ‖ψ_k‖^2`. -/
noncomputable def agentNormSq {d N : ℕ} (ψ : AgentState d N) : ℝ :=
  ∑ k : Fin N, ‖ψ k‖ ^ 2

/-- Definitional unfolding of `agentNormSq`. -/
theorem agentNormSq_def {d N : ℕ} (ψ : AgentState d N) :
    agentNormSq ψ = ∑ k : Fin N, ‖ψ k‖ ^ 2 := rfl

/-- Pointwise evaluation of `agentNormSq`. -/
@[simp, grind =]
lemma agentNormSq_apply {d N : ℕ} (ψ : AgentState d N) :
    agentNormSq ψ = ∑ k : Fin N, ‖ψ k‖ ^ 2 := rfl

/-- Non-negativity of `agentNormSq`. -/
lemma agentNormSq_nonneg {d N : ℕ} (ψ : AgentState d N) : 0 ≤ agentNormSq ψ := by
  rw [agentNormSq_def]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- `agentNormSq` vanishes at the zero configuration. -/
lemma agentNormSq_zero {d N : ℕ} : agentNormSq (0 : AgentState d N) = 0 := by
  simp

/-- Multi-agent Euclidean norm `‖ψ‖_N = √(∑_{k=1}^N ‖ψ_k‖^2)`. -/
noncomputable def agentNorm {d N : ℕ} (ψ : AgentState d N) : ℝ :=
  Real.sqrt (agentNormSq ψ)

/-- Definitional unfolding of `agentNorm`. -/
theorem agentNorm_def {d N : ℕ} (ψ : AgentState d N) :
    agentNorm ψ = Real.sqrt (agentNormSq ψ) := rfl

/-- Non-negativity of `agentNorm`. -/
lemma agentNorm_nonneg {d N : ℕ} (ψ : AgentState d N) : 0 ≤ agentNorm ψ :=
  Real.sqrt_nonneg _

/-- The square of `agentNorm ψ` equals `agentNormSq ψ`. -/
@[simp]
lemma agentNorm_sq {d N : ℕ} (ψ : AgentState d N) : agentNorm ψ ^ 2 = agentNormSq ψ :=
  Real.sq_sqrt (agentNormSq_nonneg ψ)

/-- `agentNorm` vanishes at the zero configuration. -/
@[simp]
lemma agentNorm_zero {d N : ℕ} : agentNorm (0 : AgentState d N) = 0 := by
  simp [agentNorm_def]

/-- `agentNorm` agrees with the canonical `PiLp 2` norm on `Fin N → EuclideanSpace ℝ (Fin d)`. -/
theorem agentNorm_eq_piLp_norm {d N : ℕ} (ψ : AgentState d N) :
    agentNorm ψ = ‖(WithLp.toLp 2 ψ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))‖ := by
  have hsq :
      ‖(WithLp.toLp 2 ψ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)))‖ ^ 2 =
        agentNormSq ψ := by
    rw [PiLp.norm_sq_eq_of_L2, agentNormSq_def]
  rw [agentNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Discrete Lyapunov functional `L_N(ψ) = (1 / N) * ‖ψ - \bar{ψ}‖_N^2`. -/
noncomputable def discreteLyapunov {d : ℕ} (N : ℕ) (ψBar : EuclideanSpace ℝ (Fin d))
    (ψ : AgentState d N) : ℝ :=
  (1 / (N : ℝ)) * agentNormSq (ψ - constAgentState N ψBar)

/-- Definitional unfolding of `discreteLyapunov`. -/
theorem discreteLyapunov_def {d : ℕ} (N : ℕ) (ψBar : EuclideanSpace ℝ (Fin d))
    (ψ : AgentState d N) :
    discreteLyapunov N ψBar ψ = (1 / (N : ℝ)) * agentNormSq (ψ - constAgentState N ψBar) := rfl

/-- Non-negativity of `discreteLyapunov`. -/
lemma discreteLyapunov_nonneg {d : ℕ} (N : ℕ) (ψBar : EuclideanSpace ℝ (Fin d))
    (ψ : AgentState d N) : 0 ≤ discreteLyapunov N ψBar ψ := by
  rw [discreteLyapunov_def]
  exact mul_nonneg (by positivity) (agentNormSq_nonneg _)

end AgentSpace

/-! ### 2. Interaction kernels and explicit-Euler multi-agent dynamics -/

section DynamicsDef

open PaperLib

/-- Uniform boundedness `|P(x, y)| ≤ C_P` with `0 ≤ C_P` for an interaction kernel `P`. -/
def IsBoundedKernel {d : ℕ} (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (C_P : ℝ) : Prop :=
  0 ≤ C_P ∧ ∀ x y : EuclideanSpace ℝ (Fin d), |P x y| ≤ C_P

/-- Characterization of `IsBoundedKernel`. -/
@[simp, grind =]
lemma isBoundedKernel_iff {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (C_P : ℝ) :
    IsBoundedKernel P C_P ↔ 0 ≤ C_P ∧ ∀ x y : EuclideanSpace ℝ (Fin d), |P x y| ≤ C_P :=
  Iff.rfl

/-- Symmetry `P(x, y) = P(y, x)` for an interaction kernel `P`. -/
def IsSymmetricKernel {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), P x y = P y x

/-- Characterization of `IsSymmetricKernel`. -/
@[simp, grind =]
lemma isSymmetricKernel_iff {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSymmetricKernel P ↔ ∀ x y : EuclideanSpace ℝ (Fin d), P x y = P y x :=
  Iff.rfl

/-- Controlled multi-agent interaction vector field
`f_k(ψ, u) = (1 / N) ∑_{l=1}^N P(ψ_k, ψ_l)(ψ_l - ψ_k) + u_k`. -/
noncomputable def agentDrift {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ u : AgentState d N) : AgentState d N :=
  fun k ↦ (1 / (N : ℝ)) • ∑ l : Fin N, P (ψ k) (ψ l) • (ψ l - ψ k) + u k

/-- Definitional unfolding of `agentDrift`. -/
theorem agentDrift_def {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ u : AgentState d N) :
    agentDrift P ψ u =
      fun k ↦ (1 / (N : ℝ)) • ∑ l : Fin N, P (ψ k) (ψ l) • (ψ l - ψ k) + u k := rfl

/-- Pointwise evaluation of `agentDrift`. -/
@[simp, grind =]
lemma agentDrift_apply {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ u : AgentState d N) (k : Fin N) :
    agentDrift P ψ u k = (1 / (N : ℝ)) • ∑ l : Fin N, P (ψ k) (ψ l) • (ψ l - ψ k) + u k := rfl

/-- One explicit-Euler time step `ψ^{i+1} = ψ^i + h • agentDrift P ψ^i u^i`. -/
noncomputable def eulerStep {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (ψ u : AgentState d N) : AgentState d N :=
  ψ + h • agentDrift P ψ u

/-- Definitional unfolding of `eulerStep`. -/
theorem eulerStep_def {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (ψ u : AgentState d N) :
    eulerStep P h ψ u = ψ + h • agentDrift P ψ u := rfl

/-- Pointwise evaluation of `eulerStep`. -/
@[simp, grind =]
lemma eulerStep_apply {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (ψ u : AgentState d N) (k : Fin N) :
    eulerStep P h ψ u k = ψ k + h • agentDrift P ψ u k := rfl

/-- Discrete-time explicit-Euler multi-agent trajectory generated from initial state `ψ₀` and
control sequence `u : ℕ → AgentState d N`, built on `Dynamics.stateRollout`. -/
noncomputable def eulerTrajectory {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) : ℕ → AgentState d N :=
  Dynamics.stateRollout (fun _ ψ v ↦ eulerStep P h ψ v) ψ₀ u

/-- Definitional unfolding of `eulerTrajectory`. -/
theorem eulerTrajectory_def {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) :
    eulerTrajectory P h ψ₀ u = Dynamics.stateRollout (fun _ ψ v ↦ eulerStep P h ψ v) ψ₀ u :=
  rfl

/-- At step `0`, `eulerTrajectory P h ψ₀ u 0` equals `ψ₀`. -/
@[simp, grind =]
lemma eulerTrajectory_zero {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) :
    eulerTrajectory P h ψ₀ u 0 = ψ₀ := rfl

/-- One-step transition of `eulerTrajectory`. -/
@[simp, grind =]
lemma eulerTrajectory_succ {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) (i : ℕ) :
    eulerTrajectory P h ψ₀ u (i + 1) = eulerStep P h (eulerTrajectory P h ψ₀ u i) (u i) := rfl

/-- Markov semigroup time-shift for `eulerTrajectory`. -/
theorem eulerTrajectory_add {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) (m n : ℕ) :
    eulerTrajectory P h ψ₀ u (m + n) =
      eulerTrajectory P h (eulerTrajectory P h ψ₀ u m) (fun k ↦ u (m + k)) n :=
  Dynamics.stateRollout_add (fun _ ψ v ↦ eulerStep P h ψ v) ψ₀ u m n

/-- Strict causality of `eulerTrajectory`: step `i` depends only on controls at times `t < i`. -/
theorem eulerTrajectory_congr_control {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (ψ₀ : AgentState d N) {u₁ u₂ : ℕ → AgentState d N} {i : ℕ}
    (hu : ∀ t < i, u₁ t = u₂ t) :
    eulerTrajectory P h ψ₀ u₁ i = eulerTrajectory P h ψ₀ u₂ i :=
  Dynamics.stateRollout_congr_control hu

end DynamicsDef

/-! ### 3. Running cost, finite-horizon objective, optimal value, and turnpike predicates -/

section ObjectiveAndPredicates

/-- Running tracking-plus-Tikhonov cost
`g(ψ, u) = (1 / N) (‖ψ - \bar{ψ}‖_N^2 + γ ‖u‖_N^2)`. -/
noncomputable def runningCost {d N : ℕ} (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d))
    (ψ u : AgentState d N) : ℝ :=
  (1 / (N : ℝ)) * (agentNormSq (ψ - constAgentState N ψBar) + γ * agentNormSq u)

/-- Definitional unfolding of `runningCost`. -/
theorem runningCost_def {d N : ℕ} (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d))
    (ψ u : AgentState d N) :
    runningCost γ ψBar ψ u =
      (1 / (N : ℝ)) * (agentNormSq (ψ - constAgentState N ψBar) + γ * agentNormSq u) := rfl

/-- Finite-horizon discrete cost functional
`J_N^{(h, t_0, T)}(ψ, u) = ∑_{i=0}^{M-1} h g(ψ^i, u^i)` along `ψ = eulerTrajectory P h ψ₀ u`. -/
noncomputable def discreteCost {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ) (M : ℕ)
    (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) : ℝ :=
  ∑ i ∈ Finset.range M, h * runningCost γ ψBar (eulerTrajectory P h ψ₀ u i) (u i)

/-- Definitional unfolding of `discreteCost`. -/
theorem discreteCost_def {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ) (M : ℕ)
    (ψ₀ : AgentState d N) (u : ℕ → AgentState d N) :
    discreteCost P γ ψBar h M ψ₀ u =
      ∑ i ∈ Finset.range M, h * runningCost γ ψBar (eulerTrajectory P h ψ₀ u i) (u i) := rfl

/-- Optimal value `v_N^{(h, t_0, T)}(ψ^0) = inf_u J_N^{(h, t_0, T)}(ψ, u)`. -/
noncomputable def optimalValue {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ) (M : ℕ)
    (ψ₀ : AgentState d N) : ℝ :=
  sInf (Set.range fun u : ℕ → AgentState d N ↦ discreteCost P γ ψBar h M ψ₀ u)

/-- Definitional unfolding of `optimalValue`. -/
theorem optimalValue_def {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ) (M : ℕ)
    (ψ₀ : AgentState d N) :
    optimalValue P γ ψBar h M ψ₀ =
      sInf (Set.range fun u : ℕ → AgentState d N ↦ discreteCost P γ ψBar h M ψ₀ u) := rfl

/-- Predicate asserting that `uOpt` minimizes `discreteCost P γ ψBar h M ψ₀`. -/
def IsOptimalControl {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ) (M : ℕ)
    (ψ₀ : AgentState d N) (uOpt : ℕ → AgentState d N) : Prop :=
  discreteCost P γ ψBar h M ψ₀ uOpt = optimalValue P γ ψBar h M ψ₀

/-- Characterization of `IsOptimalControl`. -/
@[simp, grind =]
lemma isOptimalControl_iff {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ) (M : ℕ)
    (ψ₀ : AgentState d N) (uOpt : ℕ → AgentState d N) :
    IsOptimalControl P γ ψBar h M ψ₀ uOpt ↔
      discreteCost P γ ψBar h M ψ₀ uOpt = optimalValue P γ ψBar h M ψ₀ :=
  Iff.rfl

/-- Stationary dynamics constraint `agentDrift P ψStat uStat = 0` for the static problem. -/
def IsStationaryPair {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψStat uStat : AgentState d N) : Prop :=
  agentDrift P ψStat uStat = 0

/-- Characterization of `IsStationaryPair`. -/
@[simp, grind =]
lemma isStationaryPair_iff {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψStat uStat : AgentState d N) :
    IsStationaryPair P ψStat uStat ↔ agentDrift P ψStat uStat = 0 :=
  Iff.rfl

/-- Supply rate `ω(ψ, u) = g(ψ, u) - g(\bar{ψ}, 0)` relative to the static equilibrium. -/
noncomputable def supplyRate {d N : ℕ} (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d))
    (ψ u : AgentState d N) : ℝ :=
  runningCost γ ψBar ψ u - runningCost γ ψBar (constAgentState N ψBar) 0

/-- Definitional unfolding of `supplyRate`. -/
theorem supplyRate_def {d N : ℕ} (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d))
    (ψ u : AgentState d N) :
    supplyRate γ ψBar ψ u =
      runningCost γ ψBar ψ u - runningCost γ ψBar (constAgentState N ψBar) 0 := rfl

/-- Turnpike property with interior decay (Definition 2.1, Eq. (14)):
for every horizon `T > t₀` with `T - t₀ = M * h` and every optimal control `uOpt`,
`∑_{i = ⌊(1 - λ) M⌋}^{M - 1} h α(‖ψ^i - \bar{ψ}‖_N + ‖u^i‖_N) ≤ C₁`, where `α` is
monotone non-decreasing on `[0, ∞)` with `α(0) = 0` and `α(x) > 0` for `x > 0`. -/
def HasInteriorTurnpikeDecay {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (ψ₀ : AgentState d N) (C₁ lam : ℝ) (α : ℝ → ℝ) : Prop :=
  0 < C₁ ∧ 0 < lam ∧ lam < 1 ∧ MonotoneOn α (Set.Ici 0) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ α x) ∧ (∀ x : ℝ, 0 < x → 0 < α x) ∧ α 0 = 0 ∧
    ∀ (t₀ T : ℝ) (M : ℕ) (uOpt : ℕ → AgentState d N),
      t₀ < T → T - t₀ = (M : ℝ) * h → IsOptimalControl P γ ψBar h M ψ₀ uOpt →
      ∑ i ∈ Finset.Ico ⌊(1 - lam) * (M : ℝ)⌋₊ M,
        h * α (agentNorm (eulerTrajectory P h ψ₀ uOpt i - constAgentState N ψBar) +
          agentNorm (uOpt i)) ≤ C₁

/-- Strict dissipativity property with bounded storage function `S` and comparison function `α`:
`S(ψ) + h ω(ψ, u) ≥ S(eulerStep P h ψ u) + h α(‖ψ - \bar{ψ}‖_N + ‖u‖_N)`. -/
def IsStrictlyDissipative {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (S : AgentState d N → ℝ) (α : ℝ → ℝ) : Prop :=
  (∃ B : ℝ, ∀ ψ : AgentState d N, |S ψ| ≤ B) ∧
    ContinuousOn α (Set.Ici 0) ∧ MonotoneOn α (Set.Ici 0) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ α x) ∧ α 0 = 0 ∧
    ∀ ψ u : AgentState d N,
      S (eulerStep P h ψ u) +
        h * α (agentNorm (ψ - constAgentState N ψBar) + agentNorm u) ≤
        S ψ + h * supplyRate γ ψBar ψ u

/-- Cheap control condition (Eq. `(12)`):
`v_N^{(h, t_0, T)}(ψ^0) ≤ C₀ α(‖ψ^0 - \bar{ψ}‖_N) + ε₀ + S(ψ^M) - S(ψ^0)`
for all `t₀ < T` with `T - t₀ = M * h`, all initial states `ψ₀`, and optimal controls `uOpt`. -/
def IsCheaplyControllable {d N : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (ψBar : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (C₀ ε₀ : ℝ) (S : AgentState d N → ℝ) (α : ℝ → ℝ) : Prop :=
  0 < C₀ ∧ 0 ≤ ε₀ ∧
    ∀ (t₀ T : ℝ) (M : ℕ) (ψ₀ : AgentState d N) (uOpt : ℕ → AgentState d N),
      t₀ < T → T - t₀ = (M : ℝ) * h → IsOptimalControl P γ ψBar h M ψ₀ uOpt →
      optimalValue P γ ψBar h M ψ₀ ≤
        C₀ * α (agentNorm (ψ₀ - constAgentState N ψBar)) + ε₀ +
          S (eulerTrajectory P h ψ₀ uOpt M) - S ψ₀

end ObjectiveAndPredicates

end Papers.arxiv_2404_06134
