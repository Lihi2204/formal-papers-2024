/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Aravind, Debasish Chatterjee, Ashish
   Cherukuri, "Distributed alternating gradient descent for convex semi-infinite programs over a
   network", arXiv:2408.11937, https://arxiv.org/abs/2408.11937. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Core Definitions for Distributed Alternating Gradient Descent on Convex SIPs

Foundational structures and definitions for distributed convex semi-infinite programming over
time-varying directed networks (`arXiv:2408.11937`, Sections 1–3.1):

- **Time-varying communication network** (`S1_Pre_Network.tex`): `TimeVaryingNetwork`,
  `TimeVaryingNetwork.edgeSet`, `TimeVaryingNetwork.inNeighbors`,
  `TimeVaryingNetwork.transitionMatrix`, `IsStronglyConnectedGraph`, `NetworkAssumptions`
  (`(G1)`–`(G3)`), `HasSelfLoops`, `consensusScaleConst` (`Γ`), `consensusDecayRate` (`γ`), and
  `uncondDecayRate`.
- **Distributed convex semi-infinite program** (`S2_Notations.tex`, `S2_Problem_Statement.tex`):
  `DistConvexSIP`, `DistConvexSIP.totalObj` (`F`), `DistConvexSIP.maxConstraint` (`f̄`),
  `DistConvexSIP.feasibleSet` (`𝔽`), `DistConvexSIP.levelSet` (`𝕃_α(f)`),
  `DistConvexSIP.activeConstraintSet` (`𝕌*(x)`), `DistConvexSIP.optimizerSet` (`𝕏*`),
  `DistConvexSIP.diameter` (`R`), `IsConvexSIPProblem` (`(1a)`–`(1d)`), `RegularityAssumptions`
  (`(A1)`–`(A3)`), and `maxGradBound` (`H_𝕏`).
- **Distributed Alternating Gradient Descent (Algorithm 1)** (`S3_Algorithm.tex`): `feasTol`
  (`η_k`), `outerStepSize` (`t_k`), `polyakStepSize` (`t̄^ℓ_{ik}`), `averagingWindow` (`𝕃`),
  `innerBall` (`𝔹^k_i`), `DAGDExecution`, `DAGDExecution.networkAvg` (`x̂^k`), and
  `DAGDExecution.output` (`x̄^K_i`).

## Main declarations

- `Papers.«arxiv-2408.11937».TimeVaryingNetwork`,
  `Papers.«arxiv-2408.11937».TimeVaryingNetwork.transitionMatrix`,
  `Papers.«arxiv-2408.11937».NetworkAssumptions`, `Papers.«arxiv-2408.11937».HasSelfLoops`.
- `Papers.«arxiv-2408.11937».DistConvexSIP`, `Papers.«arxiv-2408.11937».IsConvexSIPProblem`,
  `Papers.«arxiv-2408.11937».RegularityAssumptions`.
- `Papers.«arxiv-2408.11937».feasTol`, `Papers.«arxiv-2408.11937».outerStepSize`,
  `Papers.«arxiv-2408.11937».polyakStepSize`, `Papers.«arxiv-2408.11937».averagingWindow`,
  `Papers.«arxiv-2408.11937».innerBall`, `Papers.«arxiv-2408.11937».DAGDExecution`.

## Source correspondence

Read against `arXiv:2408.11937`:
- `S1_Pre_Network.tex`: `\label{asmp:graph}` (`(G1)`, `(G2)`, `(G3)`), network transition
  matrix `φ(t, s)`.
- `S2_Notations.tex`, `S2_Problem_Statement.tex`: `\eqref{eq:sip_central}`, `\label{asmp:data}`
  (`(A1)`, `(A2)`, `(A3)`).
- `S3_Algorithm.tex`: `\label{algo:dis_com}` (Algorithm 1), `\label{rem:projection}`.

## Design notes

- `NetworkAssumptions` captures `(G1)`–`(G3)` verbatim; the self-loop condition `HasSelfLoops`
  (`a^k_{ii} ≥ ε`) required for `lem:graph_flow` is defined separately so both the verbatim
  assumption and the self-loop repair can be stated explicitly.
-/

@[expose] public section

open Set BigOperators Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2408_11937

/-! ### 1. Time-varying directed network and graph assumptions -/

/-- A time-varying weighted directed network on `V` computational nodes indexed by `Fin V`, with
adjacency/weight matrix `A k` at outer iteration `k ≥ 1`. -/
@[ext]
structure TimeVaryingNetwork (V : ℕ) where
  /-- Communication weight matrix `A^k ∈ ℝ^{V × V}` at time `k ≥ 1`. -/
  A : ℕ → Matrix (Fin V) (Fin V) ℝ

namespace TimeVaryingNetwork

/-- Directed edge set `ℰ^k = {(i, j) | a^k_{ij} > 0}` at time `k`. -/
def edgeSet {V : ℕ} (net : TimeVaryingNetwork V) (k : ℕ) : Set (Fin V × Fin V) :=
  {p | 0 < net.A k p.1 p.2}

/-- Definitional unfolding of `edgeSet`. -/
theorem edgeSet_def {V : ℕ} (net : TimeVaryingNetwork V) (k : ℕ) :
    net.edgeSet k = {p | 0 < net.A k p.1 p.2} := rfl

@[simp]
theorem mem_edgeSet_iff {V : ℕ} (net : TimeVaryingNetwork V) (k : ℕ) (p : Fin V × Fin V) :
    p ∈ net.edgeSet k ↔ 0 < net.A k p.1 p.2 := Iff.rfl

/-- Set of in-neighbors `𝒩^k_i = {j ∈ [V] | a^k_{ij} > 0}` sending information to node `i` at
time `k`. -/
noncomputable def inNeighbors {V : ℕ} (net : TimeVaryingNetwork V) (k : ℕ) (i : Fin V) :
    Finset (Fin V) :=
  Finset.univ.filter fun j ↦ 0 < net.A k i j

/-- Definitional unfolding of `inNeighbors`. -/
theorem inNeighbors_def {V : ℕ} (net : TimeVaryingNetwork V) (k : ℕ) (i : Fin V) :
    net.inNeighbors k i = Finset.univ.filter fun j ↦ 0 < net.A k i j := rfl

@[simp]
theorem mem_inNeighbors_iff {V : ℕ} (net : TimeVaryingNetwork V) (k : ℕ) (i j : Fin V) :
    j ∈ net.inNeighbors k i ↔ 0 < net.A k i j := by
  simp [inNeighbors_def]

/-- Network transition matrix `φ(t, s) = A^t A^{t-1} ⋯ A^s` for `t ≥ s ≥ 1` (with `φ(s, s) = A^s`
and `φ(t, s) = 1` when `t < s`). -/
def transitionMatrix {V : ℕ} (net : TimeVaryingNetwork V) : ℕ → ℕ → Matrix (Fin V) (Fin V) ℝ
  | 0, _ => 1
  | t + 1, s =>
    if t + 1 < s then 1
    else if t + 1 = s then net.A s
    else net.A (t + 1) * transitionMatrix net t s

/-- Definitional unfolding of `transitionMatrix` at `0`. -/
@[simp]
theorem transitionMatrix_zero {V : ℕ} (net : TimeVaryingNetwork V) (s : ℕ) :
    net.transitionMatrix 0 s = 1 := rfl

/-- When `t < s`, `transitionMatrix net t s = 1`. -/
theorem transitionMatrix_of_lt {V : ℕ} (net : TimeVaryingNetwork V) {t s : ℕ} (hts : t < s) :
    net.transitionMatrix t s = 1 := by
  cases t with
  | zero => rfl
  | succ m => simp [transitionMatrix, hts]

/-- At `t = s ≥ 1`, `transitionMatrix net s s = net.A s`. -/
@[simp]
theorem transitionMatrix_self {V : ℕ} (net : TimeVaryingNetwork V) {s : ℕ} (hs : 1 ≤ s) :
    net.transitionMatrix s s = net.A s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp [transitionMatrix]

/-- One-step left multiplication recurrence `φ(t + 1, s) = A^{t+1} * φ(t, s)` for `s ≤ t`. -/
theorem transitionMatrix_succ {V : ℕ} (net : TimeVaryingNetwork V) {t s : ℕ} (hst : s ≤ t) :
    net.transitionMatrix (t + 1) s = net.A (t + 1) * net.transitionMatrix t s := by
  have hnotlt : ¬ (t + 1 < s) := by omega
  have hne : t + 1 ≠ s := by omega
  simp [transitionMatrix, hnotlt, hne]

end TimeVaryingNetwork

/-- A directed graph `([V], E)` is strongly connected if every ordered pair `(i, j)` of vertices
is connected by a directed path in `E`. -/
def IsStronglyConnectedGraph (V : ℕ) (E : Set (Fin V × Fin V)) : Prop :=
  ∀ i j : Fin V, Relation.ReflTransGen (fun u v ↦ (u, v) ∈ E) i j

/-- Definitional unfolding of `IsStronglyConnectedGraph`. -/
theorem isStronglyConnectedGraph_def (V : ℕ) (E : Set (Fin V × Fin V)) :
    IsStronglyConnectedGraph V E =
      ∀ i j : Fin V, Relation.ReflTransGen (fun u v ↦ (u, v) ∈ E) i j := rfl

/-- Graph assumptions `(G1)`–`(G3)` from Assumption 1 (`\label{asmp:graph}`):
- `(G1)`: Each `A^k` (`k ≥ 1`) is doubly stochastic.
- `(G2)`: There exists `0 < ε < 1` such that `a^k_{ij} > 0 → a^k_{ij} ≥ ε`.
- `(G3)`: There exists `T > 0` such that the `T`-step union graph `([V], ⋃_{τ=0}^{T-1} ℰ^{k+τ})`
  is strongly connected for every `k ≥ 1`. -/
def NetworkAssumptions {V : ℕ} (net : TimeVaryingNetwork V) (ε : ℝ) (T : ℕ) : Prop :=
  (∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) ∧
    (0 < ε ∧ ε < 1 ∧ ∀ k ≥ 1, ∀ i j : Fin V, 0 < net.A k i j → ε ≤ net.A k i j) ∧
    (0 < T ∧ ∀ k ≥ 1, IsStronglyConnectedGraph V (⋃ τ ∈ Finset.range T, net.edgeSet (k + τ)))

/-- Definitional unfolding of `NetworkAssumptions`. -/
theorem networkAssumptions_def {V : ℕ} (net : TimeVaryingNetwork V) (ε : ℝ) (T : ℕ) :
    NetworkAssumptions net ε T =
      ((∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) ∧
        (0 < ε ∧ ε < 1 ∧ ∀ k ≥ 1, ∀ i j : Fin V, 0 < net.A k i j → ε ≤ net.A k i j) ∧
        (0 < T ∧
          ∀ k ≥ 1, IsStronglyConnectedGraph V (⋃ τ ∈ Finset.range T, net.edgeSet (k + τ)))) := rfl

/-- Self-loop condition `a^k_{ii} ≥ ε` for all nodes `i` and times `k ≥ 1`. -/
def HasSelfLoops {V : ℕ} (net : TimeVaryingNetwork V) (ε : ℝ) : Prop :=
  ∀ k ≥ 1, ∀ i : Fin V, ε ≤ net.A k i i

/-- Definitional unfolding of `HasSelfLoops`. -/
theorem hasSelfLoops_def {V : ℕ} (net : TimeVaryingNetwork V) (ε : ℝ) :
    HasSelfLoops net ε = ∀ k ≥ 1, ∀ i : Fin V, ε ≤ net.A k i i := rfl

/-- Consensus prefactor `Γ = (1 - ε / (4 V²))^{-2}` in Lemma `lem:graph_flow`. -/
noncomputable def consensusScaleConst (V : ℕ) (ε : ℝ) : ℝ :=
  (1 - ε / (4 * (V : ℝ) ^ 2)) ^ (-2 : ℝ)

/-- Definitional unfolding of `consensusScaleConst`. -/
theorem consensusScaleConst_def (V : ℕ) (ε : ℝ) :
    consensusScaleConst V ε = (1 - ε / (4 * (V : ℝ) ^ 2)) ^ (-2 : ℝ) := rfl

/-- Consensus geometric decay factor `γ = (1 - ε / (4 V²))^{1 / T}` in Lemma `lem:graph_flow`. -/
noncomputable def consensusDecayRate (V : ℕ) (ε : ℝ) (T : ℕ) : ℝ :=
  (1 - ε / (4 * (V : ℝ) ^ 2)) ^ ((1 : ℝ) / (T : ℝ))

/-- Definitional unfolding of `consensusDecayRate`. -/
theorem consensusDecayRate_def (V : ℕ) (ε : ℝ) (T : ℕ) :
    consensusDecayRate V ε T = (1 - ε / (4 * (V : ℝ) ^ 2)) ^ ((1 : ℝ) / (T : ℝ)) := rfl

/-- Unconditional geometric decay factor `γ_uncond = (1 - ε / V³)^{1 / T}` valid for all
`V ≥ 1` and `T ≥ 1` under `NetworkAssumptions` and `HasSelfLoops`. -/
noncomputable def uncondDecayRate (V : ℕ) (ε : ℝ) (T : ℕ) : ℝ :=
  (1 - ε / (V : ℝ) ^ 3) ^ ((1 : ℝ) / (T : ℝ))

/-- Definitional unfolding of `uncondDecayRate`. -/
theorem uncondDecayRate_def (V : ℕ) (ε : ℝ) (T : ℕ) :
    uncondDecayRate V ε T = (1 - ε / (V : ℝ) ^ 3) ^ ((1 : ℝ) / (T : ℝ)) := rfl

/-! ### 2. Distributed convex semi-infinite program and regularity assumptions -/

/-- A distributed convex semi-infinite program over `V` nodes in ambient space `ℝ^n` with
constraint index space `ℝ^m` (`\eqref{eq:sip_central}`). -/
@[ext]
structure DistConvexSIP (V n m : ℕ) where
  /-- Decision domain `𝕏 ⊂ ℝ^n`. -/
  X : Set (EuclideanSpace ℝ (Fin n))
  /-- Local objective functions `F_i : ℝ^n → ℝ` for `i ∈ Fin V`. -/
  F : Fin V → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Constraint index set `𝕌 ⊂ ℝ^m`. -/
  Uset : Set (EuclideanSpace ℝ (Fin m))
  /-- Semi-infinite constraint function `f : ℝ^n × ℝ^m → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Selected subgradient oracle `ζ_{i, x} ∈ ∂F_i(x)` used at Step 4 of Algorithm 1. -/
  ζ : Fin V → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)

namespace DistConvexSIP

/-- Global objective function `F(x) = ∑_{i=1}^V F_i(x)`. -/
def totalObj {V n m : ℕ} (P : DistConvexSIP V n m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin V, P.F i x

/-- Definitional unfolding of `totalObj`. -/
theorem totalObj_def {V n m : ℕ} (P : DistConvexSIP V n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.totalObj x = ∑ i : Fin V, P.F i x := rfl

/-- Worst-case constraint function `f̄(x) = sup_{u ∈ 𝕌} f(x, u)` via `Optimization.supEnvelope`. -/
noncomputable def maxConstraint {V n m : ℕ} (P : DistConvexSIP V n m)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.supEnvelope P.Uset (fun u y ↦ P.f y u) x

/-- Definitional unfolding of `maxConstraint`. -/
theorem maxConstraint_def {V n m : ℕ} (P : DistConvexSIP V n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.maxConstraint x = Optimization.supEnvelope P.Uset (fun u y ↦ P.f y u) x := rfl

/-- Feasible set `𝔽 = {x ∈ 𝕏 | ∀ u ∈ 𝕌, f(x, u) ≤ 0}` of problem `\eqref{eq:sip_central}`. -/
def feasibleSet {V n m : ℕ} (P : DistConvexSIP V n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.X | ∀ u ∈ P.Uset, P.f x u ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {V n m : ℕ} (P : DistConvexSIP V n m) :
    P.feasibleSet = {x ∈ P.X | ∀ u ∈ P.Uset, P.f x u ≤ 0} := rfl

@[simp]
theorem mem_feasibleSet_iff {V n m : ℕ} (P : DistConvexSIP V n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasibleSet ↔ x ∈ P.X ∧ ∀ u ∈ P.Uset, P.f x u ≤ 0 := Iff.rfl

/-- Marginal `α`-level set `𝕃_α(f) = {x ∈ 𝕏 | f̄(x) = α}`. -/
def levelSet {V n m : ℕ} (P : DistConvexSIP V n m) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.X | P.maxConstraint x = α}

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def {V n m : ℕ} (P : DistConvexSIP V n m) (α : ℝ) :
    P.levelSet α = {x ∈ P.X | P.maxConstraint x = α} := rfl

@[simp]
theorem mem_levelSet_iff {V n m : ℕ} (P : DistConvexSIP V n m) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.levelSet α ↔ x ∈ P.X ∧ P.maxConstraint x = α := Iff.rfl

/-- Active constraint index set `𝕌*(x) = argmax_{u ∈ 𝕌} f(x, u)` via
`Optimization.activeSupSet`. -/
def activeConstraintSet {V n m : ℕ} (P : DistConvexSIP V n m)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  Optimization.activeSupSet P.Uset (fun u y ↦ P.f y u) x

/-- Definitional unfolding of `activeConstraintSet`. -/
theorem activeConstraintSet_def {V n m : ℕ} (P : DistConvexSIP V n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.activeConstraintSet x = Optimization.activeSupSet P.Uset (fun u y ↦ P.f y u) x := rfl

@[simp]
theorem mem_activeConstraintSet_iff {V n m : ℕ} (P : DistConvexSIP V n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ P.activeConstraintSet x ↔ u ∈ P.Uset ∧ P.f x u = P.maxConstraint x := Iff.rfl

/-- Global optimizer set `𝕏* = argmin_{x ∈ 𝔽} F(x)`. -/
def optimizerSet {V n m : ℕ} (P : DistConvexSIP V n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {xStar ∈ P.feasibleSet | IsMinOn P.totalObj P.feasibleSet xStar}

/-- Definitional unfolding of `optimizerSet`. -/
theorem optimizerSet_def {V n m : ℕ} (P : DistConvexSIP V n m) :
    P.optimizerSet = {xStar ∈ P.feasibleSet | IsMinOn P.totalObj P.feasibleSet xStar} := rfl

@[simp]
theorem mem_optimizerSet_iff {V n m : ℕ} (P : DistConvexSIP V n m)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    xStar ∈ P.optimizerSet ↔ xStar ∈ P.feasibleSet ∧ IsMinOn P.totalObj P.feasibleSet xStar :=
  Iff.rfl

/-- Domain diameter `R = diam(𝕏)` in `(\ref{eq:sip_central}a)`. -/
noncomputable def diameter {V n m : ℕ} (P : DistConvexSIP V n m) : ℝ :=
  Metric.diam P.X

/-- Definitional unfolding of `diameter`. -/
theorem diameter_def {V n m : ℕ} (P : DistConvexSIP V n m) :
    P.diameter = Metric.diam P.X := rfl

end DistConvexSIP

/-- Problem data conditions `(\ref{eq:sip_central}a)`–`(\ref{eq:sip_central}d)`:
- `(a)`: `𝕏` has nonempty interior, is compact, and is convex.
- `(b)`: Each `F_i` is convex on `𝕏` and `ζ_{i, x} ∈ ∂_𝕏 F_i(x)` for every `x ∈ 𝕏`.
- `(c)`: `𝕌` is nonempty and compact.
- `(d)`: `f` is continuous on `𝕏 × 𝕌`, and for each `u ∈ 𝕌`, `x ↦ f(x, u)` is convex and
  continuously differentiable (`C^1`) in `x`. -/
def IsConvexSIPProblem {V n m : ℕ} (P : DistConvexSIP V n m) : Prop :=
  ((interior P.X).Nonempty ∧ IsCompact P.X ∧ Convex ℝ P.X) ∧
    (∀ i : Fin V, ConvexOn ℝ P.X (P.F i) ∧
      ∀ x ∈ P.X, P.ζ i x ∈ Optimization.subdiffOn P.X (P.F i) x) ∧
    (P.Uset.Nonempty ∧ IsCompact P.Uset) ∧
    (ContinuousOn (Function.uncurry P.f) (P.X ×ˢ P.Uset) ∧
      ∀ u ∈ P.Uset, ConvexOn ℝ Set.univ (fun x ↦ P.f x u) ∧
        Differentiable ℝ (fun x ↦ P.f x u) ∧
        Continuous (fun x ↦ gradient (fun y ↦ P.f y u) x))

/-- Definitional unfolding of `IsConvexSIPProblem`. -/
theorem isConvexSIPProblem_def {V n m : ℕ} (P : DistConvexSIP V n m) :
    IsConvexSIPProblem P =
      (((interior P.X).Nonempty ∧ IsCompact P.X ∧ Convex ℝ P.X) ∧
        (∀ i : Fin V,
          ConvexOn ℝ P.X (P.F i) ∧ ∀ x ∈ P.X, P.ζ i x ∈ Optimization.subdiffOn P.X (P.F i) x) ∧
        (P.Uset.Nonempty ∧ IsCompact P.Uset) ∧
        (ContinuousOn (Function.uncurry P.f) (P.X ×ˢ P.Uset) ∧
          ∀ u ∈ P.Uset, ConvexOn ℝ Set.univ (fun x ↦ P.f x u) ∧
            Differentiable ℝ (fun x ↦ P.f x u) ∧
            Continuous (fun x ↦ gradient (fun y ↦ P.f y u) x))) := rfl

/-- Regularity assumptions `(A1)`–`(A3)` from Assumption 2 (`\label{asmp:data}`):
- `(A1)`: Strict feasibility (Slater's condition): `∃ x̄ ∈ 𝔽, ∀ u ∈ 𝕌, f(x̄, u) < 0`.
- `(A2)`: Uniform bound `F_𝕏` on subgradient norms `‖ζ_{i, x}‖ ≤ F_𝕏` across `i ∈ [V], x ∈ 𝕏`.
- `(A3)`: Uniform bound `G_𝕏` on constraint gradient norms `‖∇_x f(x, u)‖ ≤ G_𝕏` across
  `x ∈ 𝕏, u ∈ 𝕌`. -/
def RegularityAssumptions {V n m : ℕ} (P : DistConvexSIP V n m) (F_X G_X : ℝ) : Prop :=
  (∃ xBar ∈ P.feasibleSet, ∀ u ∈ P.Uset, P.f xBar u < 0) ∧
    (0 ≤ F_X ∧ ∀ i : Fin V, ∀ x ∈ P.X, ‖P.ζ i x‖ ≤ F_X) ∧
    (0 ≤ G_X ∧ ∀ x ∈ P.X, ∀ u ∈ P.Uset, ‖gradient (fun y ↦ P.f y u) x‖ ≤ G_X)

/-- Definitional unfolding of `RegularityAssumptions`. -/
theorem regularityAssumptions_def {V n m : ℕ} (P : DistConvexSIP V n m) (F_X G_X : ℝ) :
    RegularityAssumptions P F_X G_X =
      ((∃ xBar ∈ P.feasibleSet, ∀ u ∈ P.Uset, P.f xBar u < 0) ∧
        (0 ≤ F_X ∧ ∀ i : Fin V, ∀ x ∈ P.X, ‖P.ζ i x‖ ≤ F_X) ∧
        (0 ≤ G_X ∧ ∀ x ∈ P.X, ∀ u ∈ P.Uset, ‖gradient (fun y ↦ P.f y u) x‖ ≤ G_X)) := rfl

/-- Combined first-order bound `H_𝕏 = max {F_𝕏, G_𝕏}` in Assumption `(A3)`. -/
def maxGradBound (F_X G_X : ℝ) : ℝ := max F_X G_X

/-- Definitional unfolding of `maxGradBound`. -/
theorem maxGradBound_def (F_X G_X : ℝ) : maxGradBound F_X G_X = max F_X G_X := rfl

/-! ### 3. Algorithm 1: Distributed Alternating Gradient Descent -/

/-- Feasibility tolerance sequence `η_k = 1 / √k` in Algorithm 1. -/
noncomputable def feasTol (k : ℕ) : ℝ := 1 / Real.sqrt (k : ℝ)

/-- Definitional unfolding of `feasTol`. -/
theorem feasTol_def (k : ℕ) : feasTol k = 1 / Real.sqrt (k : ℝ) := rfl

/-- Outer subgradient descent stepsize sequence `t_k = R / √k` in Algorithm 1. -/
noncomputable def outerStepSize (R : ℝ) (k : ℕ) : ℝ := R / Real.sqrt (k : ℝ)

/-- Definitional unfolding of `outerStepSize`. -/
theorem outerStepSize_def (R : ℝ) (k : ℕ) : outerStepSize R k = R / Real.sqrt (k : ℝ) := rfl

/-- Polyak inner stepsize `t̄^ℓ_{ik} = f(z̄^{k,ℓ}_i, ū^{k,ℓ}_i) / ‖∇_x f(z̄^{k,ℓ}_i, ū^{k,ℓ}_i)‖²`
at Step 9 of Algorithm 1. -/
noncomputable def polyakStepSize {V n m : ℕ} (P : DistConvexSIP V n m)
    (z : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.f z u / ‖gradient (fun y ↦ P.f y u) z‖ ^ 2

/-- Definitional unfolding of `polyakStepSize`. -/
theorem polyakStepSize_def {V n m : ℕ} (P : DistConvexSIP V n m)
    (z : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    polyakStepSize P z u = P.f z u / ‖gradient (fun y ↦ P.f y u) z‖ ^ 2 := rfl

/-- Ergodic averaging window `𝕃 = {⌊K / 2⌋, ⌊K / 2⌋ + 1, ..., K}` in Algorithm 1. -/
def averagingWindow (K : ℕ) : Finset ℕ := Finset.Icc (K / 2) K

/-- Definitional unfolding of `averagingWindow`. -/
theorem averagingWindow_def (K : ℕ) : averagingWindow K = Finset.Icc (K / 2) K := rfl

@[simp]
theorem mem_averagingWindow_iff (K k : ℕ) : k ∈ averagingWindow K ↔ K / 2 ≤ k ∧ k ≤ K :=
  Finset.mem_Icc

/-- Closed Euclidean ball `𝔹^k_i = {x ∈ 𝕏 | ‖x - z^k_i‖ ≤ t_k F_𝕏 + η_k / G_0}` around `z^k_i`
defined at Step 7 of Algorithm 1. -/
def innerBall {V n m : ℕ} (P : DistConvexSIP V n m) (z : EuclideanSpace ℝ (Fin n))
    (t_k η_k F_X G_0 : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.X | ‖x - z‖ ≤ t_k * F_X + η_k / G_0}

/-- Definitional unfolding of `innerBall`. -/
theorem innerBall_def {V n m : ℕ} (P : DistConvexSIP V n m) (z : EuclideanSpace ℝ (Fin n))
    (t_k η_k F_X G_0 : ℝ) :
    innerBall P z t_k η_k F_X G_0 = {x ∈ P.X | ‖x - z‖ ≤ t_k * F_X + η_k / G_0} := rfl

@[simp]
theorem mem_innerBall_iff {V n m : ℕ} (P : DistConvexSIP V n m) (z : EuclideanSpace ℝ (Fin n))
    (t_k η_k F_X G_0 : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ innerBall P z t_k η_k F_X G_0 ↔ x ∈ P.X ∧ ‖x - z‖ ≤ t_k * F_X + η_k / G_0 := Iff.rfl

/-- An execution trace of Distributed Alternating Gradient Descent (Algorithm 1,
`\label{algo:dis_com}`) over `K` outer iterations on `(P, net)` with subgradient bound `F_X` and
level-set gradient lower bound `G_0`. Inner iteration counts `θ i k` record the number of Polyak
gradient steps executed at node `i` during outer iteration `k` (`θ i k = 0` when the outer
iterate `z^k_i` already satisfies `f(z^k_i, u^k_i) ≤ η_{k+1}`). -/
structure DAGDExecution {V n m : ℕ} (P : DistConvexSIP V n m) (net : TimeVaryingNetwork V)
    (F_X G_0 : ℝ) (K : ℕ) where
  /-- Node estimates `x^k_i` for `k ≥ 1`. -/
  x : ℕ → Fin V → EuclideanSpace ℝ (Fin n)
  /-- Consensus weighted averages `y^k_i = ∑_{j=1}^V a^k_{ij} x^k_j`. -/
  y : ℕ → Fin V → EuclideanSpace ℝ (Fin n)
  /-- Outer projected subgradient iterates `z^k_i = P_𝕏(y^k_i - t_k ζ_{i, y^k_i})`. -/
  z : ℕ → Fin V → EuclideanSpace ℝ (Fin n)
  /-- Active constraint indices `u^k_i ∈ argmax_{u ∈ 𝕌} f(z^k_i, u)`. -/
  u : ℕ → Fin V → EuclideanSpace ℝ (Fin m)
  /-- Number of inner Polyak steps `θ_{ik}` taken by node `i` at outer iteration `k`. -/
  θ : Fin V → ℕ → ℕ
  /-- Inner loop iterates `z̄^{k, ℓ}_i` for `ℓ ≥ 1`. -/
  zbar : Fin V → ℕ → ℕ → EuclideanSpace ℝ (Fin n)
  /-- Active constraint indices `ū^{k, ℓ}_i ∈ argmax_{u ∈ 𝕌} f(z̄^{k, ℓ}_i, u)` for `ℓ ≥ 1`. -/
  ubar : Fin V → ℕ → ℕ → EuclideanSpace ℝ (Fin m)
  /-- Initialization `x^1_i ∈ 𝕏` for all nodes `i`. -/
  init_mem : ∀ i : Fin V, x 1 i ∈ P.X
  /-- Step 3 consensus combination `y^k_i = ∑_{j} a^k_{ij} x^k_j` for `1 ≤ k ≤ K`. -/
  consensus_step : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V,
    y k i = ∑ j : Fin V, net.A k i j • x k j
  /-- Step 4 outer projected subgradient descent `z^k_i = P_𝕏(y^k_i - t_k ζ_{i, y^k_i})`. -/
  outer_step : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V,
    z k i = Optimization.metricProj P.X
      (y k i - outerStepSize P.diameter k • P.ζ i (y k i))
  /-- Step 5 worst-case constraint index `u^k_i ∈ 𝕌*(z^k_i)`. -/
  outer_active : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V,
    u k i ∈ P.activeConstraintSet (z k i)
  /-- Step 6 inner loop initialization `z̄^{k, 1}_i = z^k_i`. -/
  inner_init_z : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V, zbar i k 1 = z k i
  /-- Step 6 inner loop initialization `ū^{k, 1}_i = u^k_i`. -/
  inner_init_u : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V, ubar i k 1 = u k i
  /-- Step 8 while-loop violation condition `f(z̄^{k, ℓ}_i, ū^{k, ℓ}_i) > η_{k+1}` for
  `1 ≤ ℓ ≤ θ_{ik}`. -/
  inner_guard : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V, ∀ ℓ ∈ Finset.Icc 1 (θ i k),
    feasTol (k + 1) < P.f (zbar i k ℓ) (ubar i k ℓ)
  /-- Steps 9–10 projected Polyak gradient step onto `𝔹^k_i` for `1 ≤ ℓ ≤ θ_{ik}`. -/
  inner_step : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V, ∀ ℓ ∈ Finset.Icc 1 (θ i k),
    zbar i k (ℓ + 1) = Optimization.metricProj
      (innerBall P (z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0)
      (zbar i k ℓ - polyakStepSize P (zbar i k ℓ) (ubar i k ℓ) •
        gradient (fun w ↦ P.f w (ubar i k ℓ)) (zbar i k ℓ))
  /-- Step 11 active constraint index `ū^{k, ℓ+1}_i ∈ 𝕌*(z̄^{k, ℓ+1}_i)` for `1 ≤ ℓ ≤ θ_{ik}`. -/
  inner_active : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V, ∀ ℓ ∈ Finset.Icc 1 (θ i k),
    ubar i k (ℓ + 1) ∈ P.activeConstraintSet (zbar i k (ℓ + 1))
  /-- Termination condition `f(z̄^{k, θ_{ik}+1}_i, ū^{k, θ_{ik}+1}_i) ≤ η_{k+1}` upon exiting
  the while loop. -/
  inner_exit : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V,
    P.f (zbar i k (θ i k + 1)) (ubar i k (θ i k + 1)) ≤ feasTol (k + 1)
  /-- Step 12 outer iterate update `x^{k+1}_i = z̄^{k, θ_{ik}+1}_i`. -/
  next_iterate : ∀ k ∈ Finset.Icc 1 K, ∀ i : Fin V,
    x (k + 1) i = zbar i k (θ i k + 1)

namespace DAGDExecution

/-- Network-wide average of node estimates `x̂^k = (1 / V) ∑_{i=1}^V x^k_i`
(`\eqref{eq:avg-estimate}`). -/
noncomputable def networkAvg {V n m : ℕ} {P : DistConvexSIP V n m} {net : TimeVaryingNetwork V}
    {F_X G_0 : ℝ} {K : ℕ} (exec : DAGDExecution P net F_X G_0 K) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  ((V : ℝ))⁻¹ • ∑ i : Fin V, exec.x k i

/-- Definitional unfolding of `networkAvg`. -/
theorem networkAvg_def {V n m : ℕ} {P : DistConvexSIP V n m} {net : TimeVaryingNetwork V}
    {F_X G_0 : ℝ} {K : ℕ} (exec : DAGDExecution P net F_X G_0 K) (k : ℕ) :
    exec.networkAvg k = ((V : ℝ))⁻¹ • ∑ i : Fin V, exec.x k i := rfl

/-- Returned ergodic estimate `x̄^K_i = (∑_{k ∈ 𝕃} t_k)^{-1} ∑_{k ∈ 𝕃} t_k x^{k+1}_i` at node `i`
(Step 14 of Algorithm 1). -/
noncomputable def output {V n m : ℕ} {P : DistConvexSIP V n m} {net : TimeVaryingNetwork V}
    {F_X G_0 : ℝ} {K : ℕ} (exec : DAGDExecution P net F_X G_0 K) (i : Fin V) :
    EuclideanSpace ℝ (Fin n) :=
  (∑ k ∈ averagingWindow K, outerStepSize P.diameter k)⁻¹ •
    ∑ k ∈ averagingWindow K, outerStepSize P.diameter k • exec.x (k + 1) i

/-- Definitional unfolding of `output`. -/
theorem output_def {V n m : ℕ} {P : DistConvexSIP V n m} {net : TimeVaryingNetwork V}
    {F_X G_0 : ℝ} {K : ℕ} (exec : DAGDExecution P net F_X G_0 K) (i : Fin V) :
    exec.output i =
      (∑ k ∈ averagingWindow K, outerStepSize P.diameter k)⁻¹ •
        ∑ k ∈ averagingWindow K, outerStepSize P.diameter k • exec.x (k + 1) i := rfl

end DAGDExecution

end Papers.arxiv_2408_11937
