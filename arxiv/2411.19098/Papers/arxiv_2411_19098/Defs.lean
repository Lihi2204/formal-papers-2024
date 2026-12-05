module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Li, Owen Li, "A Simple and Fast
   Algorithm for Fair Cuts", arXiv:2411.19098, https://arxiv.org/abs/2411.19098. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Fair Cuts (`arXiv:2411.19098`)

Core graph, flow, cut, residual graph, fair cut, matrix norm, and congestion approximator
definitions for Jason Li and Owen Li, *A Simple and Fast Algorithm for Fair Cuts*
(`arXiv:2411.19098`, Sections 1.1 and 3).

## Main definitions

- `DirGraph`, `UndirGraph`, `UndirGraph.toDirGraph`, `UndirGraph.ofNat`: directed and undirected
  capacitated graphs, bridging to `Cslib.WeightedCut.IsMultigraph` and
  `Cslib.WeightedCut.cutWeight`.
- `DirGraph.cutCap`, `IsCut`, `IsSTCut`: directed cut capacity and `(s, t)`-cuts.
- `IsNonnegFlow`, `HasCongestion`, `IsFeasibleFlow`, `IsAntiParallelFree`, `IsFeasibleSimpleFlow`,
  `cancelAntiParallel`, `netOutflow`, `netFlowAcross`, `IsDemand`, `RoutesDemand`, `stDemand`,
  `IsSTFlowOfValue`, `IsSTFlow`, `IsRoutableDemand`: network flow and demand definitions.
- `residualGraph`, `IsResidualGraph`, `augmentUndirFlow`: residual graphs and flow augmentation
  with anti-parallel cancellation.
- `IsFairCut`: Definition 2 (`main.tex:107-112`) of an `α`-fair `(s, t)`-cut.
- `vecLinftyNorm`, `linftyOpNorm`, `IsRightStochastic`, `nnz`, `colSparsity`, `capDiag`,
  `divergenceMatrix`, `optCongestion`, `IsCongestionApproximator`: Section 3 matrix and
  congestion-approximator notions (`main.tex:236, 247-260`).

## Main results

- `DirGraph.isSubmodular_cutCap`: submodularity of the directed cut function (`main.tex:103`),
  expressed directly via `Cslib.Algorithms.Lean.Submodular.IsSubmodular`.
- `sum_netOutflow_eq_netFlowAcross`: flow conservation across cuts.
- `residualGraph_le_two_mul`: every residual graph of an undirected graph `G` satisfies
  `G' ≤ 2 • G↔` (`main.tex:260`).
- `isFairCut_iff_netFlow`, `IsFairCut.cutCap_le_mul_cutCap`: net-flow characterization and
  approximate min-cut bound for fair cuts.
-/

public section

namespace Papers.arxiv_2411_19098

open scoped BigOperators Matrix ENNReal NNReal

/-! ### 1. Directed and undirected capacitated graphs -/

/-- A directed graph with nonnegative real arc capacities `c(u, v)` (`main.tex:95-97`). -/
@[ext]
public structure DirGraph (V : Type*) where
  /-- Nonnegative arc capacity from `u` to `v`. -/
  cap : V → V → ℝ
  /-- All arc capacities are nonnegative. -/
  cap_nonneg : ∀ u v, 0 ≤ cap u v

/-- An undirected graph with symmetric nonnegative edge capacities and no self-loops
(`main.tex:95-97`). -/
@[ext]
public structure UndirGraph (V : Type*) where
  /-- Symmetric nonnegative edge capacity between `u` and `v`. -/
  cap : V → V → ℝ
  /-- All edge capacities are nonnegative. -/
  cap_nonneg : ∀ u v, 0 ≤ cap u v
  /-- Capacities are symmetric: `c(u, v) = c(v, u)`. -/
  cap_symm : ∀ u v, cap u v = cap v u
  /-- No self-loops: `c(u, u) = 0`. -/
  cap_self : ∀ u, cap u u = 0

/-- The bidirected graph `G↔` obtained from an undirected graph `G` by replacing each edge with
bidirectional arcs of the same capacity (`main.tex:95`). -/
public def UndirGraph.toDirGraph {V : Type*} (G : UndirGraph V) : DirGraph V where
  cap := G.cap
  cap_nonneg := G.cap_nonneg

/-- Capacity of the bidirected graph equals the undirected capacity. -/
@[simp]
public theorem UndirGraph.toDirGraph_cap {V : Type*} (G : UndirGraph V) (u v : V) :
    G.toDirGraph.cap u v = G.cap u v := by
  rfl

/-- Build an undirected real-capacitated graph from an integral-capacity multigraph
`Cslib.WeightedCut.IsMultigraph W` (`main.tex:97`). -/
public def UndirGraph.ofNat {V : Type*} (W : V → V → ℕ)
    (hW : Cslib.WeightedCut.IsMultigraph W) : UndirGraph V where
  cap u v := (W u v : ℝ)
  cap_nonneg u v := Nat.cast_nonneg (W u v)
  cap_symm u v := by exact_mod_cast hW.1 u v
  cap_self u := by exact_mod_cast hW.2 u

/-- Capacity of `UndirGraph.ofNat W hW` at `(u, v)` is `(W u v : ℝ)`. -/
@[simp]
public theorem UndirGraph.ofNat_cap {V : Type*} (W : V → V → ℕ)
    (hW : Cslib.WeightedCut.IsMultigraph W) (u v : V) :
    (UndirGraph.ofNat W hW).cap u v = (W u v : ℝ) := by
  rfl

/-- A directed graph `G'` is a subgraph of `G` (`G' ≤ G`) if `c_{G'}(u, v) ≤ c_G(u, v)` for all
`(u, v) ∈ V × V` (`main.tex:258`). -/
public def DirGraph.IsSubgraph {V : Type*} (G' G : DirGraph V) : Prop :=
  ∀ u v, G'.cap u v ≤ G.cap u v

/-- Characterization of `DirGraph.IsSubgraph`. -/
public theorem DirGraph.isSubgraph_iff {V : Type*} {G' G : DirGraph V} :
    G'.IsSubgraph G ↔ ∀ u v, G'.cap u v ≤ G.cap u v :=
  Iff.rfl

/-- Scale all arc capacities of a directed graph by a nonnegative factor `c`. -/
public def DirGraph.scale {V : Type*} (c : ℝ) (hc : 0 ≤ c) (G : DirGraph V) : DirGraph V where
  cap u v := c * G.cap u v
  cap_nonneg u v := mul_nonneg hc (G.cap_nonneg u v)

/-- Capacity of `G.scale c hc` at `(u, v)` is `c * G.cap u v`. -/
@[simp]
public theorem DirGraph.scale_cap {V : Type*} (c : ℝ) (hc : 0 ≤ c) (G : DirGraph V) (u v : V) :
    (G.scale c hc).cap u v = c * G.cap u v := by
  rfl

/-- Number of positive-capacity directed arcs in `G`. -/
public noncomputable def DirGraph.arcCount {V : Type*} [Fintype V] (G : DirGraph V) : ℕ :=
  let _ := Classical.decPred fun e : V × V ↦ 0 < G.cap e.1 e.2
  (Finset.univ.filter fun e : V × V ↦ 0 < G.cap e.1 e.2).card

/-- `DirGraph.arcCount` equals the cardinality of the filtered positive-capacity arcs under any
`DecidablePred` instance. -/
public theorem DirGraph.arcCount_eq_card_filter {V : Type*} [Fintype V] (G : DirGraph V)
    [DecidablePred fun e : V × V ↦ 0 < G.cap e.1 e.2] :
    G.arcCount = (Finset.univ.filter fun e : V × V ↦ 0 < G.cap e.1 e.2).card := by
  unfold DirGraph.arcCount
  dsimp only
  congr 1
  ext e
  simp

/-- Every positive capacity of `G` is at least `1` (e.g., integral capacities, `main.tex:97`). -/
public def UndirGraph.HasMinCapOne {V : Type*} (G : UndirGraph V) : Prop :=
  ∀ u v, G.cap u v = 0 ∨ 1 ≤ G.cap u v

/-- Characterization of `UndirGraph.HasMinCapOne`. -/
public theorem UndirGraph.hasMinCapOne_iff {V : Type*} {G : UndirGraph V} :
    G.HasMinCapOne ↔ ∀ u v, G.cap u v = 0 ∨ 1 ≤ G.cap u v :=
  Iff.rfl

/-- Every integral-capacity undirected graph has minimum positive capacity at least `1`. -/
public theorem UndirGraph.hasMinCapOne_ofNat {V : Type*} (W : V → V → ℕ)
    (hW : Cslib.WeightedCut.IsMultigraph W) :
    (UndirGraph.ofNat W hW).HasMinCapOne := by
  intro u v
  rw [UndirGraph.ofNat_cap]
  rcases Nat.eq_zero_or_pos (W u v) with h0 | hpos
  · left
    simp [h0]
  · right
    have h1 : (1 : ℕ) ≤ W u v := hpos
    exact_mod_cast h1

/-- Integral capacities bounded polynomially by `n ^ d` (`main.tex:97`). -/
public def HasPolyCaps {V : Type*} [Fintype V] (W : V → V → ℕ) (d : ℕ) : Prop :=
  ∀ u v, W u v ≤ (Fintype.card V) ^ d

/-- Characterization of `HasPolyCaps`. -/
public theorem hasPolyCaps_iff {V : Type*} [Fintype V] {W : V → V → ℕ} {d : ℕ} :
    HasPolyCaps W d ↔ ∀ u v, W u v ≤ (Fintype.card V) ^ d :=
  Iff.rfl

/-! ### 2. Cuts, cut capacity, and submodularity -/

section Cuts

variable {V : Type*}

/-- An `(s, t)`-cut is a vertex subset `S` containing `s` and excluding `t` (`main.tex:103`). -/
public def IsSTCut (s t : V) (S : Finset V) : Prop :=
  s ∈ S ∧ t ∉ S

/-- Characterization of `IsSTCut`. -/
public theorem isSTCut_iff {s t : V} {S : Finset V} :
    IsSTCut s t S ↔ s ∈ S ∧ t ∉ S :=
  Iff.rfl

/-- The singleton `{s}` is an `(s, t)`-cut whenever `s ≠ t`. -/
public theorem isSTCut_singleton {s t : V} (hst : s ≠ t) : IsSTCut s t {s} :=
  ⟨Finset.mem_singleton_self s, by simp [hst.symm]⟩

/-- The union of two `(s, t)`-cuts is an `(s, t)`-cut. -/
public theorem IsSTCut.union [DecidableEq V] {s t : V} {A B : Finset V}
    (hA : IsSTCut s t A) (hB : IsSTCut s t B) : IsSTCut s t (A ∪ B) :=
  ⟨Finset.mem_union_left B hA.1, by simp [hA.2, hB.2]⟩

/-- The intersection of two `(s, t)`-cuts is an `(s, t)`-cut. -/
public theorem IsSTCut.inter [DecidableEq V] {s t : V} {A B : Finset V}
    (hA : IsSTCut s t A) (hB : IsSTCut s t B) : IsSTCut s t (A ∩ B) :=
  ⟨Finset.mem_inter.2 ⟨hA.1, hB.1⟩, fun h ↦ hA.2 (Finset.mem_inter.1 h).1⟩

/-- A bipartition `(S, V \ S)` is a cut when both sides are nonempty (`main.tex:103`). -/
public def IsCut [Fintype V] (S : Finset V) : Prop :=
  Cslib.WeightedCut.IsNonTrivialCut S

/-- Characterization of `IsCut`. -/
public theorem isCut_iff [Fintype V] {S : Finset V} :
    IsCut S ↔ S.Nonempty ∧ S ≠ Finset.univ :=
  Iff.rfl

/-- Every `(s, t)`-cut is a nontrivial cut. -/
public theorem IsSTCut.isCut [Fintype V] {s t : V} {S : Finset V} (hS : IsSTCut s t S) :
    IsCut S :=
  ⟨⟨s, hS.1⟩, fun huniv ↦ hS.2 (huniv ▸ Finset.mem_univ t)⟩

variable [Fintype V] [DecidableEq V]

/-- Directed cut capacity `c_G(∂⃗ S) = ∑_{u ∈ S, v ∉ S} c_G(u, v)`, reusing
`Cslib.WeightedCut.cutWeight` (`main.tex:95, 103`). -/
public def DirGraph.cutCap (G : DirGraph V) (S : Finset V) : ℝ :=
  Cslib.WeightedCut.cutWeight G.cap S

/-- Unfolding lemma for `DirGraph.cutCap` in terms of `Finset.univ \ S`. -/
public theorem DirGraph.cutCap_eq_sum (G : DirGraph V) (S : Finset V) :
    G.cutCap S = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, G.cap u v := by
  rfl

/-- Cut capacity equals the sum over `Sᶜ`. -/
public theorem DirGraph.cutCap_eq_sum_compl (G : DirGraph V) (S : Finset V) :
    G.cutCap S = ∑ u ∈ S, ∑ v ∈ Sᶜ, G.cap u v := by
  simp only [DirGraph.cutCap_eq_sum, Finset.compl_eq_univ_sdiff]

/-- Cut capacity equals the indicator sum over all ordered pairs `(u, v)`. -/
public theorem DirGraph.cutCap_eq_sum_ite (G : DirGraph V) (S : Finset V) :
    G.cutCap S = ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then G.cap u v else 0 := by
  rw [DirGraph.cutCap_eq_sum]
  calc
    ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, G.cap u v
      = ∑ u ∈ S, ∑ v : V, if v ∉ S then G.cap u v else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext v
          simp
    _ = ∑ u : V, if u ∈ S then (∑ v : V, if v ∉ S then G.cap u v else 0) else 0 := by
          rw [← Finset.sum_filter]
          simp
    _ = ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then G.cap u v else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hu : u ∈ S
          · simp [hu]
          · simp [hu]

/-- Every directed cut capacity is nonnegative. -/
public theorem DirGraph.cutCap_nonneg (G : DirGraph V) (S : Finset V) : 0 ≤ G.cutCap S :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ G.cap_nonneg _ _

/-- The empty set has zero cut capacity. -/
@[simp]
public theorem DirGraph.cutCap_empty (G : DirGraph V) : G.cutCap ∅ = 0 := by
  simp [DirGraph.cutCap_eq_sum]

/-- The full vertex set has zero cut capacity. -/
@[simp]
public theorem DirGraph.cutCap_univ (G : DirGraph V) : G.cutCap Finset.univ = 0 := by
  simp [DirGraph.cutCap_eq_sum]

/-- Cut capacity is monotone in the directed graph. -/
public theorem DirGraph.cutCap_mono {G' G : DirGraph V} (h : G'.IsSubgraph G) (S : Finset V) :
    G'.cutCap S ≤ G.cutCap S :=
  Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ h u v

/-- Cut capacity scales homogeneously with `DirGraph.scale`. -/
public theorem DirGraph.cutCap_scale {c : ℝ} (hc : 0 ≤ c) (G : DirGraph V) (S : Finset V) :
    (G.scale c hc).cutCap S = c * G.cutCap S := by
  simp only [DirGraph.cutCap_eq_sum, DirGraph.scale_cap, ← Finset.mul_sum]

/-- For an integral-capacity undirected graph, `cutCap` agrees with the cast of
`Cslib.WeightedCut.cutWeight`. -/
public theorem UndirGraph.cutCap_ofNat (W : V → V → ℕ)
    (hW : Cslib.WeightedCut.IsMultigraph W) (S : Finset V) :
    (UndirGraph.ofNat W hW).toDirGraph.cutCap S =
      ((Cslib.WeightedCut.cutWeight W S : ℕ) : ℝ) := by
  rw [DirGraph.cutCap_eq_sum, Cslib.WeightedCut.cutWeight]
  push_cast
  rfl

/-- Submodularity of the directed cut function (`main.tex:103`):
`c_G(∂⃗(A ∪ B)) + c_G(∂⃗(A ∩ B)) ≤ c_G(∂⃗ A) + c_G(∂⃗ B)`. -/
public theorem DirGraph.cutCap_submodular (G : DirGraph V) (A B : Finset V) :
    G.cutCap (A ∪ B) + G.cutCap (A ∩ B) ≤ G.cutCap A + G.cutCap B := by
  simp only [DirGraph.cutCap_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  have hnn : 0 ≤ G.cap u v := G.cap_nonneg u v
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;>
    by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
    simp [huA, huB, hvA, hvB] <;> linarith

/-- The directed cut function is submodular in the sense of
`Cslib.Algorithms.Lean.Submodular.IsSubmodular` (`main.tex:103`). -/
public theorem DirGraph.isSubmodular_cutCap (G : DirGraph V) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular G.cutCap :=
  fun A B ↦ G.cutCap_submodular A B

end Cuts

/-! ### 3. Flows, congestion, demands, and residual graphs -/

section Flows

variable {V : Type*}

/-- A flow `f : V → V → ℝ` is nonnegative (`main.tex:99`). -/
public def IsNonnegFlow (f : V → V → ℝ) : Prop :=
  ∀ u v, 0 ≤ f u v

/-- Characterization of `IsNonnegFlow`. -/
public theorem isNonnegFlow_iff {f : V → V → ℝ} : IsNonnegFlow f ↔ ∀ u v, 0 ≤ f u v :=
  Iff.rfl

/-- A flow `f` has congestion at most `κ` in directed graph `G` (`main.tex:99`). -/
public def HasCongestion (G : DirGraph V) (κ : ℝ) (f : V → V → ℝ) : Prop :=
  0 ≤ κ ∧ IsNonnegFlow f ∧ ∀ u v, f u v ≤ κ * G.cap u v

/-- Characterization of `HasCongestion`. -/
public theorem hasCongestion_iff {G : DirGraph V} {κ : ℝ} {f : V → V → ℝ} :
    HasCongestion G κ f ↔ 0 ≤ κ ∧ IsNonnegFlow f ∧ ∀ u v, f u v ≤ κ * G.cap u v :=
  Iff.rfl

/-- A flow `f` is feasible in `G` if its congestion is at most `1` (`main.tex:99`). -/
public def IsFeasibleFlow (G : DirGraph V) (f : V → V → ℝ) : Prop :=
  HasCongestion G 1 f

/-- Characterization of `IsFeasibleFlow`. -/
public theorem isFeasibleFlow_iff {G : DirGraph V} {f : V → V → ℝ} :
    IsFeasibleFlow G f ↔ (∀ u v, 0 ≤ f u v) ∧ ∀ u v, f u v ≤ G.cap u v := by
  simp only [IsFeasibleFlow, HasCongestion, IsNonnegFlow, one_mul, zero_le_one, true_and]

/-- A flow has no simultaneous positive flow on anti-parallel arcs. -/
public def IsAntiParallelFree (f : V → V → ℝ) : Prop :=
  ∀ u v, f u v = 0 ∨ f v u = 0

/-- Characterization of `IsAntiParallelFree`. -/
public theorem isAntiParallelFree_iff {f : V → V → ℝ} :
    IsAntiParallelFree f ↔ ∀ u v, f u v = 0 ∨ f v u = 0 :=
  Iff.rfl

/-- A feasible undirected flow with anti-parallel cancellation (`min(f(u,v), f(v,u)) = 0`). -/
public def IsFeasibleSimpleFlow (G : UndirGraph V) (f : V → V → ℝ) : Prop :=
  IsFeasibleFlow G.toDirGraph f ∧ IsAntiParallelFree f

/-- Characterization of `IsFeasibleSimpleFlow`. -/
public theorem isFeasibleSimpleFlow_iff {G : UndirGraph V} {f : V → V → ℝ} :
    IsFeasibleSimpleFlow G f ↔ IsFeasibleFlow G.toDirGraph f ∧ IsAntiParallelFree f :=
  Iff.rfl

/-- Cancel anti-parallel flow: replace `(f(u, v), f(v, u))` by
`(max 0 (f(u, v) - f(v, u)), max 0 (f(v, u) - f(u, v)))`. -/
public def cancelAntiParallel (f : V → V → ℝ) : V → V → ℝ :=
  fun u v ↦ max 0 (f u v - f v u)

/-- `cancelAntiParallel f` is nonnegative. -/
public theorem isNonnegFlow_cancelAntiParallel (f : V → V → ℝ) :
    IsNonnegFlow (cancelAntiParallel f) :=
  fun _ _ ↦ le_max_left 0 _

/-- `cancelAntiParallel f` is anti-parallel-free. -/
public theorem isAntiParallelFree_cancelAntiParallel (f : V → V → ℝ) :
    IsAntiParallelFree (cancelAntiParallel f) := by
  intro u v
  unfold cancelAntiParallel
  rcases le_total (f u v) (f v u) with h | h
  · left
    exact max_eq_left (sub_nonpos.2 h)
  · right
    exact max_eq_left (sub_nonpos.2 h)

/-- Cancelling anti-parallel flows preserves the net skew flow `f(u, v) - f(v, u)` on every pair. -/
public theorem cancelAntiParallel_sub_rev (f : V → V → ℝ) (u v : V) :
    cancelAntiParallel f u v - cancelAntiParallel f v u = f u v - f v u := by
  unfold cancelAntiParallel
  rcases le_total (f u v) (f v u) with h | h
  · rw [max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]
    ring
  · rw [max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h)]
    ring

/-- If `f` is already nonnegative and anti-parallel-free, `cancelAntiParallel f = f`. -/
public theorem cancelAntiParallel_eq_self {f : V → V → ℝ}
    (hnn : IsNonnegFlow f) (hap : IsAntiParallelFree f) :
    cancelAntiParallel f = f := by
  funext u v
  unfold cancelAntiParallel
  rcases hap u v with h0 | h0
  · rw [h0, zero_sub]
    exact max_eq_left (neg_nonpos.2 (hnn v u))
  · rw [h0, sub_zero]
    exact max_eq_right (hnn u v)

/-- Monotonicity of `HasCongestion` in the congestion parameter `κ`. -/
public theorem HasCongestion.mono_congestion {G : DirGraph V} {κ₁ κ₂ : ℝ} {f : V → V → ℝ}
    (hf : HasCongestion G κ₁ f) (hκ : κ₁ ≤ κ₂) : HasCongestion G κ₂ f :=
  ⟨hf.1.trans hκ, hf.2.1, fun u v ↦ (hf.2.2 u v).trans
    (mul_le_mul_of_nonneg_right hκ (G.cap_nonneg u v))⟩

/-- Monotonicity of `HasCongestion` in the directed graph. -/
public theorem HasCongestion.mono_graph {G' G : DirGraph V} {κ : ℝ} {f : V → V → ℝ}
    (hf : HasCongestion G' κ f) (hG : G'.IsSubgraph G) : HasCongestion G κ f :=
  ⟨hf.1, hf.2.1, fun u v ↦ (hf.2.2 u v).trans (mul_le_mul_of_nonneg_left (hG u v) hf.1)⟩

/-- Adding two flows adds their congestion bounds. -/
public theorem HasCongestion.add {G : DirGraph V} {κ₁ κ₂ : ℝ} {f₁ f₂ : V → V → ℝ}
    (h₁ : HasCongestion G κ₁ f₁) (h₂ : HasCongestion G κ₂ f₂) :
    HasCongestion G (κ₁ + κ₂) (fun u v ↦ f₁ u v + f₂ u v) :=
  ⟨add_nonneg h₁.1 h₂.1, fun u v ↦ add_nonneg (h₁.2.1 u v) (h₂.2.1 u v), fun u v ↦ by
    calc f₁ u v + f₂ u v ≤ κ₁ * G.cap u v + κ₂ * G.cap u v :=
          add_le_add (h₁.2.2 u v) (h₂.2.2 u v)
      _ = (κ₁ + κ₂) * G.cap u v := by ring⟩

/-- Scaling a flow by `c ≥ 0` scales its congestion by `c`. -/
public theorem HasCongestion.smul {G : DirGraph V} {κ c : ℝ} {f : V → V → ℝ}
    (hc : 0 ≤ c) (hf : HasCongestion G κ f) :
    HasCongestion G (c * κ) (fun u v ↦ c * f u v) :=
  ⟨mul_nonneg hc hf.1, fun u v ↦ mul_nonneg hc (hf.2.1 u v), fun u v ↦ by
    calc c * f u v ≤ c * (κ * G.cap u v) := mul_le_mul_of_nonneg_left (hf.2.2 u v) hc
      _ = (c * κ) * G.cap u v := by ring⟩

/-- The zero flow has congestion `0`. -/
public theorem hasCongestion_zero (G : DirGraph V) :
    HasCongestion G 0 (fun _ _ ↦ 0) :=
  ⟨le_rfl, fun _ _ ↦ le_rfl, fun u v ↦ by simp⟩

/-- The zero flow is a feasible simple flow in every undirected graph. -/
public theorem isFeasibleSimpleFlow_zero (G : UndirGraph V) :
    IsFeasibleSimpleFlow G (fun _ _ ↦ 0) :=
  ⟨(hasCongestion_zero G.toDirGraph).mono_congestion zero_le_one, fun _ _ ↦ Or.inl rfl⟩

/-- If `f` is feasible in `G` and `G.cap u v = 0`, then `f u v = 0`. -/
public theorem HasCongestion.eq_zero_of_cap_eq_zero {G : DirGraph V} {κ : ℝ} {f : V → V → ℝ}
    (hf : HasCongestion G κ f) {u v : V} (h0 : G.cap u v = 0) : f u v = 0 := by
  have hle := hf.2.2 u v
  rw [h0, mul_zero] at hle
  exact le_antisymm hle (hf.2.1 u v)

/-- The residual graph `G'` of a directed graph `G` with respect to a flow `f`, with arc capacities
`c_{G'}(u, v) = c_G(u, v) - f(u, v) + f(v, u)` (`main.tex:101`). -/
public def residualGraph (G : DirGraph V) (f : V → V → ℝ) (hf : IsFeasibleFlow G f) :
    DirGraph V where
  cap u v := G.cap u v - f u v + f v u
  cap_nonneg u v := by
    have h1 : f u v ≤ G.cap u v := by simpa using hf.2.2 u v
    have h2 : 0 ≤ f v u := hf.2.1 v u
    linarith

/-- Capacity of `residualGraph G f hf` at `(u, v)`. -/
@[simp]
public theorem residualGraph_cap (G : DirGraph V) (f : V → V → ℝ) (hf : IsFeasibleFlow G f)
    (u v : V) :
    (residualGraph G f hf).cap u v = G.cap u v - f u v + f v u := by
  rfl

/-- Predicate stating that `G'` is a residual graph of undirected graph `G`
(`main.tex:101, 150`). -/
public def IsResidualGraph (G : UndirGraph V) (G' : DirGraph V) : Prop :=
  ∃ (f : V → V → ℝ) (hf : IsFeasibleFlow G.toDirGraph f), G' = residualGraph G.toDirGraph f hf

/-- Characterization of `IsResidualGraph`. -/
public theorem isResidualGraph_iff {G : UndirGraph V} {G' : DirGraph V} :
    IsResidualGraph G G' ↔
      ∃ (f : V → V → ℝ) (hf : IsFeasibleFlow G.toDirGraph f),
        G' = residualGraph G.toDirGraph f hf :=
  Iff.rfl

/-- Every residual graph of an undirected graph `G` satisfies `G' ≤ 2 • G↔` (`main.tex:260`). -/
public theorem residualGraph_le_two_mul {G : UndirGraph V} {G' : DirGraph V}
    (hres : IsResidualGraph G G') :
    G'.IsSubgraph (G.toDirGraph.scale 2 (by norm_num)) := by
  rcases hres with ⟨f, hf, rfl⟩
  intro u v
  simp only [residualGraph_cap, DirGraph.scale_cap, UndirGraph.toDirGraph_cap]
  have h1 : 0 ≤ f u v := hf.2.1 u v
  have h2 : f v u ≤ G.cap v u := by simpa using hf.2.2 v u
  rw [G.cap_symm v u] at h2
  linarith

/-- Adding a residual flow `h` (feasible in the residual graph of `G` w.r.t. `f`) to `f` with
anti-parallel cancellation. -/
public def augmentUndirFlow (f h : V → V → ℝ) : V → V → ℝ :=
  cancelAntiParallel (fun u v ↦ f u v + h u v)

/-- `augmentUndirFlow f h` preserves the additive skew net flow on every arc pair. -/
public theorem augmentUndirFlow_sub_rev (f h : V → V → ℝ) (u v : V) :
    augmentUndirFlow f h u v - augmentUndirFlow f h v u =
      (f u v - f v u) + (h u v - h v u) := by
  unfold augmentUndirFlow
  rw [cancelAntiParallel_sub_rev]
  ring

/-- Adding a feasible residual flow in a subgraph `G_sub ≤ G` (for `f` restricted to `G_sub`)
yields a feasible simple flow in `G`. -/
public theorem isFeasibleSimpleFlow_augmentUndirFlow
    {G : UndirGraph V} {f h : V → V → ℝ}
    (hh_nn : IsNonnegFlow h)
    (hh_cap : ∀ u v, h u v ≤ G.cap u v - f u v + f v u) :
    IsFeasibleSimpleFlow G (augmentUndirFlow f h) := by
  refine ⟨⟨zero_le_one, isNonnegFlow_cancelAntiParallel _, fun u v ↦ ?_⟩,
    isAntiParallelFree_cancelAntiParallel _⟩
  rw [one_mul, UndirGraph.toDirGraph_cap]
  unfold augmentUndirFlow cancelAntiParallel
  apply max_le (G.cap_nonneg u v)
  have h1 : h u v ≤ G.cap u v - f u v + f v u := hh_cap u v
  have h2 : 0 ≤ h v u := hh_nn v u
  linarith

/-- On any pair where `h u v = 0` and `h v u = 0`, `augmentUndirFlow f h` agrees with `f`
(when `f` is feasible and anti-parallel-free). -/
public theorem augmentUndirFlow_eq_of_zero {G : UndirGraph V} {f h : V → V → ℝ}
    (hf : IsFeasibleSimpleFlow G f) {u v : V} (h1 : h u v = 0) (h2 : h v u = 0) :
    augmentUndirFlow f h u v = f u v := by
  unfold augmentUndirFlow cancelAntiParallel
  dsimp only
  rw [h1, h2, add_zero, add_zero]
  exact congrFun (congrFun (cancelAntiParallel_eq_self hf.1.2.1 hf.2) u) v

/-- The `(s, t)`-demand vector `τ (1_s - 1_t)` (`main.tex:99`). -/
public def stDemand [DecidableEq V] (s t : V) (τ : ℝ) : V → ℝ :=
  fun v ↦ (if v = s then τ else 0) - (if v = t then τ else 0)

/-- Evaluation lemma for `stDemand`. -/
@[simp]
public theorem stDemand_apply [DecidableEq V] (s t : V) (τ : ℝ) (v : V) :
    stDemand s t τ v = (if v = s then τ else 0) - (if v = t then τ else 0) := by
  rfl

/-- The sum of `stDemand s t τ` over any `(s, t)`-cut `S` is `τ`. -/
public theorem sum_stDemand_of_isSTCut [DecidableEq V] {s t : V} {S : Finset V}
    (hS : IsSTCut s t S) (τ : ℝ) :
    ∑ v ∈ S, stDemand s t τ v = τ := by
  simp [stDemand, Finset.sum_sub_distrib, hS.1, hS.2]

variable [Fintype V]

/-- Net flow leaving vertex `v`: `∑_w f(v, w) - ∑_u f(u, v)` (`main.tex:99`). -/
public def netOutflow (f : V → V → ℝ) (v : V) : ℝ :=
  (∑ w : V, f v w) - (∑ u : V, f u v)

/-- Unfolding lemma for `netOutflow`. -/
public theorem netOutflow_eq (f : V → V → ℝ) (v : V) :
    netOutflow f v = (∑ w : V, f v w) - (∑ u : V, f u v) := by
  rfl

/-- `netOutflow` depends only on the skew part `f(u, v) - f(v, u)`. -/
public theorem netOutflow_eq_sum_sub (f : V → V → ℝ) (v : V) :
    netOutflow f v = ∑ w : V, (f v w - f w v) := by
  simp [netOutflow, Finset.sum_sub_distrib]

/-- The sum of `netOutflow` over all vertices is always `0`. -/
public theorem sum_netOutflow (f : V → V → ℝ) : ∑ v : V, netOutflow f v = 0 := by
  simp only [netOutflow, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

/-- `netOutflow` is additive in the flow. -/
public theorem netOutflow_add (f g : V → V → ℝ) (v : V) :
    netOutflow (fun u w ↦ f u w + g u w) v = netOutflow f v + netOutflow g v := by
  simp only [netOutflow, Finset.sum_add_distrib]
  ring

/-- `netOutflow` scales linearly with the flow. -/
public theorem netOutflow_smul (c : ℝ) (f : V → V → ℝ) (v : V) :
    netOutflow (fun u w ↦ c * f u w) v = c * netOutflow f v := by
  simp only [netOutflow, ← Finset.mul_sum]
  ring

/-- `cancelAntiParallel` preserves `netOutflow`. -/
public theorem netOutflow_cancelAntiParallel (f : V → V → ℝ) (v : V) :
    netOutflow (cancelAntiParallel f) v = netOutflow f v := by
  simp only [netOutflow_eq_sum_sub, cancelAntiParallel_sub_rev]

/-- `augmentUndirFlow` adds `netOutflow`s. -/
public theorem netOutflow_augmentUndirFlow (f h : V → V → ℝ) (v : V) :
    netOutflow (augmentUndirFlow f h) v = netOutflow f v + netOutflow h v := by
  unfold augmentUndirFlow
  rw [netOutflow_cancelAntiParallel, netOutflow_add]

/-- Net flow sent by `f` across a cut `(S, V \ S)` (`main.tex:189, 192`). -/
public def netFlowAcross [DecidableEq V] (f : V → V → ℝ) (S : Finset V) : ℝ :=
  (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v) - (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, f u v)

/-- `netFlowAcross` equals the sum of `f u v - f v u` over `(u, v) ∈ S × (V \ S)`. -/
public theorem netFlowAcross_eq_sum_sub [DecidableEq V] (f : V → V → ℝ) (S : Finset V) :
    netFlowAcross f S = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v - f v u) := by
  unfold netFlowAcross
  rw [Finset.sum_comm (s := Finset.univ \ S) (t := S)]
  simp only [Finset.sum_sub_distrib]

/-- Flow conservation across a cut: `∑_{v ∈ S} netOutflow f v = netFlowAcross f S`. -/
public theorem sum_netOutflow_eq_netFlowAcross [DecidableEq V] (f : V → V → ℝ) (S : Finset V) :
    ∑ v ∈ S, netOutflow f v = netFlowAcross f S := by
  rw [netFlowAcross_eq_sum_sub]
  simp only [netOutflow_eq_sum_sub]
  have hsplit : ∀ u : V, ∑ w : V, (f u w - f w u) =
      (∑ w ∈ S, (f u w - f w u)) + (∑ w ∈ Finset.univ \ S, (f u w - f w u)) := by
    intro u
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hcancel : ∑ u ∈ S, ∑ w ∈ S, (f u w - f w u) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := S) (t := S)]
    exact sub_self _
  rw [hcancel, zero_add]

/-- For a flow `f` with congestion `κ` in `G`, `|netFlowAcross f S| ≤ κ * c_G(∂⃗ S)` (when `G`
is symmetric, i.e. undirected). -/
public theorem abs_netFlowAcross_le_of_hasCongestion [DecidableEq V]
    {G : UndirGraph V} {κ : ℝ} {f : V → V → ℝ}
    (hf : HasCongestion G.toDirGraph κ f) (S : Finset V) :
    |netFlowAcross f S| ≤ κ * G.toDirGraph.cutCap S := by
  rw [netFlowAcross_eq_sum_sub, DirGraph.cutCap_eq_sum, Finset.mul_sum]
  calc
    |∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v - f v u)|
      ≤ ∑ u ∈ S, |∑ v ∈ Finset.univ \ S, (f u v - f v u)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, |f u v - f v u| :=
          Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, κ * G.cap u v := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          have h1 : 0 ≤ f u v := hf.2.1 u v
          have h2 : 0 ≤ f v u := hf.2.1 v u
          have h3 : f u v ≤ κ * G.cap u v := hf.2.2 u v
          have h4 : f v u ≤ κ * G.cap u v := by
            simpa [G.cap_symm v u] using hf.2.2 v u
          rw [abs_le]
          constructor <;> linarith
    _ = ∑ u ∈ S, κ * ∑ v ∈ Finset.univ \ S, G.cap u v := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]

/-- A vector `d : V → ℝ` is a demand if `∑_v d_v = 0` (`main.tex:99`). -/
public def IsDemand (d : V → ℝ) : Prop :=
  ∑ v : V, d v = 0

/-- Characterization of `IsDemand`. -/
public theorem isDemand_iff {d : V → ℝ} : IsDemand d ↔ ∑ v : V, d v = 0 :=
  Iff.rfl

/-- A flow `f` routes (satisfies) demand `d` if `netOutflow f v = d v` for all `v`
(`main.tex:99`). -/
public def RoutesDemand (f : V → V → ℝ) (d : V → ℝ) : Prop :=
  ∀ v : V, netOutflow f v = d v

/-- Characterization of `RoutesDemand`. -/
public theorem routesDemand_iff {f : V → V → ℝ} {d : V → ℝ} :
    RoutesDemand f d ↔ ∀ v : V, netOutflow f v = d v :=
  Iff.rfl

/-- Any demand routed by a flow sums to `0`. -/
public theorem RoutesDemand.isDemand {f : V → V → ℝ} {d : V → ℝ} (h : RoutesDemand f d) :
    IsDemand d := by
  unfold IsDemand
  rw [Finset.sum_congr rfl fun v _ ↦ (h v).symm]
  exact sum_netOutflow f

/-- `stDemand s t τ` is always a valid demand. -/
public theorem isDemand_stDemand [DecidableEq V] (s t : V) (τ : ℝ) :
    IsDemand (stDemand s t τ) := by
  simp [IsDemand, stDemand]

/-- A flow is an `(s, t)`-flow of value `τ` if it routes `τ (1_s - 1_t)` (`main.tex:99`). -/
public def IsSTFlowOfValue [DecidableEq V] (s t : V) (τ : ℝ) (f : V → V → ℝ) : Prop :=
  RoutesDemand f (stDemand s t τ)

/-- Characterization of `IsSTFlowOfValue`. -/
public theorem isSTFlowOfValue_iff [DecidableEq V] {s t : V} {τ : ℝ} {f : V → V → ℝ} :
    IsSTFlowOfValue s t τ f ↔ RoutesDemand f (stDemand s t τ) :=
  Iff.rfl

/-- A flow is an `(s, t)`-flow if it is an `(s, t)`-flow of some value `τ` (`main.tex:99`). -/
public def IsSTFlow [DecidableEq V] (s t : V) (f : V → V → ℝ) : Prop :=
  ∃ τ : ℝ, IsSTFlowOfValue s t τ f

/-- Characterization of `IsSTFlow`. -/
public theorem isSTFlow_iff [DecidableEq V] {s t : V} {f : V → V → ℝ} :
    IsSTFlow s t f ↔ ∃ τ : ℝ, IsSTFlowOfValue s t τ f :=
  Iff.rfl

/-- A demand `d` is routable in undirected graph `G` if there exists a finite-congestion flow
in `G↔` routing `d`. -/
public def IsRoutableDemand (G : UndirGraph V) (d : V → ℝ) : Prop :=
  ∃ (κ : ℝ) (f : V → V → ℝ), HasCongestion G.toDirGraph κ f ∧ RoutesDemand f d

/-- Characterization of `IsRoutableDemand`. -/
public theorem isRoutableDemand_iff {G : UndirGraph V} {d : V → ℝ} :
    IsRoutableDemand G d ↔
      ∃ (κ : ℝ) (f : V → V → ℝ), HasCongestion G.toDirGraph κ f ∧ RoutesDemand f d :=
  Iff.rfl

/-- Any routable demand is a valid demand (`∑_v d_v = 0`). -/
public theorem IsRoutableDemand.isDemand {G : UndirGraph V} {d : V → ℝ}
    (h : IsRoutableDemand G d) : IsDemand d := by
  rcases h with ⟨_, _, _, hr⟩
  exact hr.isDemand

/-- For any zero-capacity cut `S` of `G` and any routable demand `d`, `∑_{v ∈ S} d_v = 0`. -/
public theorem IsRoutableDemand.sum_eq_zero_of_cutCap_eq_zero [DecidableEq V]
    {G : UndirGraph V} {d : V → ℝ} (hd : IsRoutableDemand G d) {S : Finset V}
    (h0 : G.toDirGraph.cutCap S = 0) :
    ∑ v ∈ S, d v = 0 := by
  rcases hd with ⟨κ, f, hf, hr⟩
  have hsum : ∑ v ∈ S, d v = netFlowAcross f S := by
    rw [Finset.sum_congr rfl fun v _ ↦ (hr v).symm]
    exact sum_netOutflow_eq_netFlowAcross f S
  have habs := abs_netFlowAcross_le_of_hasCongestion hf S
  rw [h0, mul_zero] at habs
  rw [hsum]
  exact abs_nonpos_iff.1 habs

/-- The difference of two routable demands in an undirected graph `G` is routable in `G`. -/
public theorem IsRoutableDemand.sub {G : UndirGraph V} {d₁ d₂ : V → ℝ}
    (h₁ : IsRoutableDemand G d₁) (h₂ : IsRoutableDemand G d₂) :
    IsRoutableDemand G (d₁ - d₂) := by
  rcases h₁ with ⟨κ₁, f₁, hf₁, hr₁⟩
  rcases h₂ with ⟨κ₂, f₂, hf₂, hr₂⟩
  refine ⟨κ₁ + κ₂, fun u v ↦ f₁ u v + f₂ v u, ?_, ?_⟩
  · refine ⟨add_nonneg hf₁.1 hf₂.1, fun u v ↦ add_nonneg (hf₁.2.1 u v) (hf₂.2.1 v u),
      fun u v ↦ ?_⟩
    dsimp only
    rw [UndirGraph.toDirGraph_cap]
    have ha : f₁ u v ≤ κ₁ * G.cap u v := hf₁.2.2 u v
    have hb : f₂ v u ≤ κ₂ * G.cap u v := by simpa [G.cap_symm v u] using hf₂.2.2 v u
    linarith
  · intro v
    have hrev : netOutflow (fun u w ↦ f₂ w u) v = -netOutflow f₂ v := by
      simp [netOutflow]
    rw [netOutflow_add, hrev, hr₁ v, hr₂ v]
    simp [sub_eq_add_neg]

end Flows

/-! ### 4. Fair cuts (Definition 2, `main.tex:107-112`) -/

section FairCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Definition 2 (`main.tex:107-112`)**: For `α ≥ 1`, an `(s, t)`-cut `(S, V \ S)` is an
`α`-fair `(s, t)`-cut in undirected graph `G` if there exists a feasible simple `(s, t)`-flow `f`
in `G` such that `f(u, v) ≥ (1 / α) * c_G(u, v)` for every arc `(u, v) ∈ ∂⃗ S`. -/
public def IsFairCut (G : UndirGraph V) (s t : V) (α : ℝ) (S : Finset V) : Prop :=
  IsSTCut s t S ∧ 1 ≤ α ∧
    ∃ f : V → V → ℝ, IsFeasibleSimpleFlow G f ∧ IsSTFlow s t f ∧
      ∀ u ∈ S, ∀ v ∉ S, (1 / α) * G.cap u v ≤ f u v

/-- Characterization of `IsFairCut`. -/
public theorem isFairCut_iff (G : UndirGraph V) (s t : V) (α : ℝ) (S : Finset V) :
    IsFairCut G s t α S ↔
      IsSTCut s t S ∧ 1 ≤ α ∧
        ∃ f : V → V → ℝ, IsFeasibleSimpleFlow G f ∧ IsSTFlow s t f ∧
          ∀ u ∈ S, ∀ v ∉ S, (1 / α) * G.cap u v ≤ f u v :=
  Iff.rfl

/-- Equivalent net-flow characterization of `IsFairCut`: requiring a feasible flow `f` whose net
forward flow `f(u, v) - f(v, u)` across every arc `(u, v) ∈ ∂⃗ S` is at least
`(1 / α) c_G(u, v)`. -/
public theorem isFairCut_iff_netFlow (G : UndirGraph V) (s t : V) (α : ℝ) (S : Finset V) :
    IsFairCut G s t α S ↔
      IsSTCut s t S ∧ 1 ≤ α ∧
        ∃ f : V → V → ℝ, IsFeasibleFlow G.toDirGraph f ∧ IsSTFlow s t f ∧
          ∀ u ∈ S, ∀ v ∉ S, (1 / α) * G.cap u v ≤ f u v - f v u := by
  constructor
  · rintro ⟨hS, hα, f, hf, hst, hfair⟩
    refine ⟨hS, hα, f, hf.1, hst, fun u hu v hv ↦ ?_⟩
    rcases hf.2 u v with h0 | h0
    · have hfair' := hfair u hu v hv
      have hα_pos : 0 < α := by linarith
      have hcap_le : G.cap u v ≤ 0 := by
        have : (1 / α) * G.cap u v ≤ 0 := h0 ▸ hfair'
        nlinarith [one_div_pos.2 hα_pos]
      have hcap0 : G.cap u v = 0 := le_antisymm hcap_le (G.cap_nonneg u v)
      have hvu0 : f v u = 0 := hf.1.eq_zero_of_cap_eq_zero (by simpa [G.cap_symm] using hcap0)
      rw [hcap0, h0, hvu0]
      simp
    · rw [h0, sub_zero]
      exact hfair u hu v hv
  · rintro ⟨hS, hα, f, hf, hst, hfair⟩
    refine ⟨hS, hα, cancelAntiParallel f, ?_, ?_, fun u hu v hv ↦ ?_⟩
    · refine ⟨⟨zero_le_one, isNonnegFlow_cancelAntiParallel f, fun u v ↦ ?_⟩,
        isAntiParallelFree_cancelAntiParallel f⟩
      rw [one_mul, UndirGraph.toDirGraph_cap]
      unfold cancelAntiParallel
      apply max_le (G.cap_nonneg u v)
      have h1 : f u v ≤ G.cap u v := by simpa using hf.2.2 u v
      have h2 : 0 ≤ f v u := hf.2.1 v u
      linarith
    · rcases hst with ⟨τ, hτ⟩
      refine ⟨τ, fun v ↦ ?_⟩
      rw [netOutflow_cancelAntiParallel]
      exact hτ v
    · exact (hfair u hu v hv).trans (le_max_right 0 _)

/-- Monotonicity of `IsFairCut` in `α`: if `1 ≤ α ≤ β`, every `α`-fair cut is `β`-fair. -/
public theorem IsFairCut.mono {G : UndirGraph V} {s t : V} {α β : ℝ} {S : Finset V}
    (h : IsFairCut G s t α S) (hαβ : α ≤ β) : IsFairCut G s t β S := by
  rcases h with ⟨hS, hα, f, hf, hst, hfair⟩
  refine ⟨hS, hα.trans hαβ, f, hf, hst, fun u hu v hv ↦ ?_⟩
  have hα_pos : 0 < α := by linarith
  have hdiv : 1 / β ≤ 1 / α := one_div_le_one_div_of_le hα_pos hαβ
  exact (mul_le_mul_of_nonneg_right hdiv (G.cap_nonneg u v)).trans (hfair u hu v hv)

/-- Every `α`-fair `(s, t)`-cut is an `α`-approximate `(s, t)`-min-cut: its capacity is at most
`α` times the capacity of any `(s, t)`-cut `T`. -/
public theorem IsFairCut.cutCap_le_mul_cutCap {G : UndirGraph V} {s t : V} {α : ℝ}
    {S T : Finset V} (hS : IsFairCut G s t α S) (hT : IsSTCut s t T) :
    G.toDirGraph.cutCap S ≤ α * G.toDirGraph.cutCap T := by
  rw [isFairCut_iff_netFlow] at hS
  rcases hS with ⟨hSst, hα, f, hf, ⟨τ, hτ⟩, hfair⟩
  have hSval : (1 / α) * G.toDirGraph.cutCap S ≤ τ := by
    rw [DirGraph.cutCap_eq_sum, Finset.mul_sum]
    have hsum : ∑ v ∈ S, stDemand s t τ v = netFlowAcross f S := by
      rw [Finset.sum_congr rfl fun v _ ↦ (hτ v).symm]
      exact sum_netOutflow_eq_netFlowAcross f S
    rw [sum_stDemand_of_isSTCut hSst] at hsum
    rw [hsum, netFlowAcross_eq_sum_sub]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ hfair u hu v (Finset.mem_sdiff.1 hv).2
  have hTval : τ ≤ G.toDirGraph.cutCap T := by
    have hsum : ∑ v ∈ T, stDemand s t τ v = netFlowAcross f T := by
      rw [Finset.sum_congr rfl fun v _ ↦ (hτ v).symm]
      exact sum_netOutflow_eq_netFlowAcross f T
    rw [sum_stDemand_of_isSTCut hT] at hsum
    have habs := abs_netFlowAcross_le_of_hasCongestion hf T
    rw [one_mul, ← hsum] at habs
    exact (le_abs_self τ).trans habs
  have hα_pos : 0 < α := by linarith
  have hmul := mul_le_mul_of_nonneg_left (hSval.trans hTval) (le_of_lt hα_pos)
  rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hα_pos), one_mul] at hmul

end FairCut

/-! ### 5. Section 3 matrix preliminaries and congestion approximators -/

section MatrixPrelims

variable {V ι μ κ : Type*}

/-- The real vector `ℓ_∞` norm `max_i |v i|` on `ι → ℝ`, matching Mathlib's `Pi` norm. -/
public noncomputable def vecLinftyNorm [Fintype ι] (v : ι → ℝ) : ℝ :=
  ‖v‖

/-- The induced `ℓ_∞ → ℓ_∞` matrix operator norm `max_i ∑_j |A i j|`, matching Mathlib's
`Matrix.linftyOpNormedAddCommGroup` (`main.tex:236`). -/
public noncomputable def linftyOpNorm [Fintype ι] [Fintype μ] (A : Matrix ι μ ℝ) : ℝ :=
  (((Finset.univ.sup fun i : ι ↦ ∑ j : μ, ‖A i j‖₊) : ℝ≥0) : ℝ)

/-- `vecLinftyNorm` is always nonnegative. -/
@[simp]
public theorem vecLinftyNorm_nonneg [Fintype ι] (v : ι → ℝ) : 0 ≤ vecLinftyNorm v :=
  norm_nonneg v

/-- `vecLinftyNorm v ≤ c` iff `|v i| ≤ c` for all `i` (when `0 ≤ c`). -/
public theorem vecLinftyNorm_le_iff [Fintype ι] {v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    vecLinftyNorm v ≤ c ↔ ∀ i, |v i| ≤ c := by
  simp only [vecLinftyNorm, pi_norm_le_iff_of_nonneg hc, Real.norm_eq_abs]

/-- Each entry's absolute value is bounded by `vecLinftyNorm`. -/
public theorem abs_le_vecLinftyNorm [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ vecLinftyNorm v := by
  simpa [vecLinftyNorm, Real.norm_eq_abs] using norm_le_pi_norm v i

/-- `linftyOpNorm` agrees with Mathlib's `Matrix.linftyOpNormedAddCommGroup` norm. -/
public theorem linftyOpNorm_eq_matrix_norm [Fintype ι] [Fintype μ] (A : Matrix ι μ ℝ) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := μ) (α := ℝ)
    linftyOpNorm A = ‖A‖ := by
  dsimp only
  rw [linftyOpNorm, Matrix.linfty_opNorm_def]

/-- `linftyOpNorm` is always nonnegative. -/
@[simp]
public theorem linftyOpNorm_nonneg [Fintype ι] [Fintype μ] (A : Matrix ι μ ℝ) :
    0 ≤ linftyOpNorm A :=
  NNReal.coe_nonneg _

/-- `linftyOpNorm A ≤ c` iff every row `ℓ¹` norm is at most `c` (when `0 ≤ c`). -/
public theorem linftyOpNorm_le_iff [Fintype ι] [Fintype μ] {A : Matrix ι μ ℝ} {c : ℝ}
    (hc : 0 ≤ c) :
    linftyOpNorm A ≤ c ↔ ∀ i : ι, ∑ j : μ, |A i j| ≤ c := by
  rw [linftyOpNorm]
  let c' : ℝ≥0 := ⟨c, hc⟩
  have h1 : (((Finset.univ.sup fun i : ι ↦ ∑ j : μ, ‖A i j‖₊) : ℝ≥0) : ℝ) ≤ (c' : ℝ) ↔
      (Finset.univ.sup fun i : ι ↦ ∑ j : μ, ‖A i j‖₊) ≤ c' :=
    NNReal.coe_le_coe
  rw [show c = (c' : ℝ) from rfl, h1, Finset.sup_le_iff]
  constructor
  · intro h i
    have hi : ((∑ j : μ, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ (c' : ℝ) :=
      NNReal.coe_le_coe.2 (h i (Finset.mem_univ i))
    simpa [NNReal.coe_sum, Real.norm_eq_abs] using hi
  · intro h i _
    rw [← NNReal.coe_le_coe]
    simpa [NNReal.coe_sum, Real.norm_eq_abs] using h i

/-- Right-stochastic matrices `Δ_k^m ⊆ ℝ^{m × k}`: entrywise nonnegative with each row summing
to `1` (`main.tex:236`). -/
public def IsRightStochastic [Fintype κ] (X : Matrix μ κ ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j : κ, X i j = 1

/-- Characterization of `IsRightStochastic`. -/
public theorem isRightStochastic_iff [Fintype κ] {X : Matrix μ κ ℝ} :
    IsRightStochastic X ↔ (∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j : κ, X i j = 1 :=
  Iff.rfl

/-- Number of nonzero entries `nnz(A)` of a matrix `A` (`main.tex:236`). -/
public noncomputable def nnz [Fintype ι] [Fintype μ] (A : Matrix ι μ ℝ) : ℕ :=
  let _ := Classical.decPred fun p : ι × μ ↦ A p.1 p.2 ≠ 0
  (Finset.univ.filter fun p : ι × μ ↦ A p.1 p.2 ≠ 0).card

/-- `nnz A` equals the cardinality of nonzero entries under any `DecidablePred` instance. -/
public theorem nnz_eq_card_filter [Fintype ι] [Fintype μ] (A : Matrix ι μ ℝ)
    [DecidablePred fun p : ι × μ ↦ A p.1 p.2 ≠ 0] :
    nnz A = (Finset.univ.filter fun p : ι × μ ↦ A p.1 p.2 ≠ 0).card := by
  unfold nnz
  dsimp only
  congr 1
  ext p
  simp

/-- Maximum number of nonzero entries in any column of `R` (`main.tex:342`). -/
public noncomputable def colSparsity [Fintype ι] [Fintype V] (R : Matrix ι V ℝ) : ℕ :=
  Finset.univ.sup fun v : V ↦
    let _ := Classical.decPred fun i : ι ↦ R i v ≠ 0
    (Finset.univ.filter fun i : ι ↦ R i v ≠ 0).card

/-- Every column of `R` has at most `colSparsity R` nonzero entries, under any `DecidablePred`. -/
public theorem card_col_nonzero_le_colSparsity [Fintype ι] [Fintype V] (R : Matrix ι V ℝ) (v : V)
    [DecidablePred fun i : ι ↦ R i v ≠ 0] :
    (Finset.univ.filter fun i : ι ↦ R i v ≠ 0).card ≤ colSparsity R := by
  unfold colSparsity
  refine le_trans (le_of_eq ?_)
    (Finset.le_sup (f := fun w : V ↦
      let _ := Classical.decPred fun i : ι ↦ R i w ≠ 0
      (Finset.univ.filter fun i : ι ↦ R i w ≠ 0).card) (Finset.mem_univ v))
  dsimp only
  congr 1
  ext i
  simp

/-- Scaling a matrix cannot increase its column sparsity. -/
public theorem colSparsity_smul_le [Fintype ι] [Fintype V] (c : ℝ) (R : Matrix ι V ℝ) :
    colSparsity (c • R) ≤ colSparsity R := by
  classical
  unfold colSparsity
  refine Finset.sup_mono_fun fun v _ ↦ ?_
  dsimp only
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.smul_apply,
    smul_eq_mul] at hi ⊢
  exact right_ne_zero_of_mul hi

/-- The diagonal capacity matrix `C_G ∈ ℝ^{(V × V) × (V × V)}` with diagonal entry
`c_G(u, v)` at arc `(u, v)` (`main.tex:247`). -/
public def capDiag [DecidableEq V] (G : DirGraph V) : Matrix (V × V) (V × V) ℝ :=
  Matrix.diagonal fun e : V × V ↦ G.cap e.1 e.2

/-- The discrete divergence operator `D_G ∈ ℝ^{V × (V × V)}` whose column `(u, v)` is
`1_u - 1_v`, mapping a flow vector `C_G f` to its routed demand (`main.tex:247`). -/
public def divergenceMatrix (V : Type*) [DecidableEq V] : Matrix V (V × V) ℝ :=
  Matrix.of fun v e ↦ (if v = e.1 then (1 : ℝ) else 0) - (if v = e.2 then (1 : ℝ) else 0)

/-- Entry formula for `divergenceMatrix V * capDiag G`. -/
public theorem divergenceMatrix_mul_capDiag_apply [Fintype V] [DecidableEq V]
    (G : DirGraph V) (v : V) (e : V × V) :
    (divergenceMatrix V * capDiag G) v e =
      ((if v = e.1 then (1 : ℝ) else 0) - (if v = e.2 then (1 : ℝ) else 0)) * G.cap e.1 e.2 := by
  simp [divergenceMatrix, capDiag, Matrix.mul_diagonal]

/-- Applying `D_G C_G` to a congestion vector `f : V × V → ℝ` produces the net outflow of the
actual flow `(u, v) ↦ c_G(u, v) * f(u, v)` (`main.tex:247`). -/
public theorem divergenceMatrix_mul_capDiag_mulVec [Fintype V] [DecidableEq V]
    (G : DirGraph V) (f : V × V → ℝ) (v : V) :
    ((divergenceMatrix V * capDiag G) *ᵥ f) v =
      netOutflow (fun u w ↦ G.cap u w * f (u, w)) v := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [divergenceMatrix_mul_capDiag_apply, sub_mul, one_mul, zero_mul,
    ite_mul, Finset.sum_sub_distrib]
  have h1 : ∑ u : V, ∑ w : V, (if v = u then G.cap u w * f (u, w) else 0) =
      ∑ w : V, G.cap v w * f (v, w) := by
    have hpull : ∀ u : V, ∑ w : V, (if v = u then G.cap u w * f (u, w) else 0) =
        if v = u then ∑ w : V, G.cap u w * f (u, w) else 0 := by
      intro u
      by_cases h : v = u <;> simp [h]
    simp_rw [hpull]
    simp
  have h2 : ∑ u : V, ∑ w : V, (if v = w then G.cap u w * f (u, w) else 0) =
      ∑ u : V, G.cap u v * f (u, v) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  rw [h1, h2]
  rfl

/-- Every vector in the image of `D_G C_G` sums to `0` (is a valid demand). -/
public theorem isDemand_divergenceMatrix_mul_capDiag_mulVec [Fintype V] [DecidableEq V]
    (G : DirGraph V) (f : V × V → ℝ) :
    IsDemand ((divergenceMatrix V * capDiag G) *ᵥ f) := by
  unfold IsDemand
  simp_rw [divergenceMatrix_mul_capDiag_mulVec]
  exact sum_netOutflow _

/-- Optimal congestion `OPT_G(d) ∈ ℝ≥0∞` of routing a demand `d` in undirected graph `G`
(`main.tex:249`). Equal to `⊤` when `d` is not routable in `G`. -/
public noncomputable def optCongestion [Fintype V] (G : UndirGraph V) (d : V → ℝ) : ℝ≥0∞ :=
  ⨅ (κ : ℝ≥0) (_ : ∃ f : V → V → ℝ, HasCongestion G.toDirGraph κ f ∧ RoutesDemand f d),
    (κ : ℝ≥0∞)

/-- An `α`-congestion approximator `R ∈ ℝ^{ι × V}` for an undirected graph `G` (`main.tex:249`):
`‖R d‖_∞ ≤ OPT_G(d) ≤ α ‖R d‖_∞` for every routable demand `d`, expressed without totalization
artifacts on disconnected graphs. -/
public structure IsCongestionApproximator [Fintype V] [Fintype ι]
    (G : UndirGraph V) (α : ℝ) (R : Matrix ι V ℝ) : Prop where
  /-- Approximation factor satisfies `1 ≤ α`. -/
  one_le_alpha : 1 ≤ α
  /-- Lower bound: `‖R d‖_∞ ≤ κ` for every flow routing `d` with congestion `κ`. -/
  lower_bound : ∀ (d : V → ℝ) (κ : ℝ) (f : V → V → ℝ),
    HasCongestion G.toDirGraph κ f → RoutesDemand f d →
    vecLinftyNorm (R *ᵥ d) ≤ κ
  /-- Upper bound: every routable demand `d` can be routed in `G` with congestion at most
  `α ‖R d‖_∞`. -/
  upper_bound : ∀ (d : V → ℝ), IsRoutableDemand G d →
    ∃ f : V → V → ℝ,
      HasCongestion G.toDirGraph (α * vecLinftyNorm (R *ᵥ d)) f ∧ RoutesDemand f d

/-- An `α`-congestion approximator satisfies the exact extended-real sandwich inequality
`‖R d‖_∞ ≤ OPT_G(d) ≤ α ‖R d‖_∞` for every routable demand `d` (`main.tex:249`). -/
public theorem IsCongestionApproximator.optCongestion_bounds [Fintype V] [Fintype ι]
    {G : UndirGraph V} {α : ℝ} {R : Matrix ι V ℝ} (hR : IsCongestionApproximator G α R)
    {d : V → ℝ} (hd : IsRoutableDemand G d) :
    ENNReal.ofReal (vecLinftyNorm (R *ᵥ d)) ≤ optCongestion G d ∧
      optCongestion G d ≤ ENNReal.ofReal (α * vecLinftyNorm (R *ᵥ d)) := by
  constructor
  · unfold optCongestion
    refine le_iInf fun κ ↦ le_iInf fun ⟨f, hf, hr⟩ ↦ ?_
    have hle := hR.lower_bound d κ f hf hr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  · rcases hR.upper_bound d hd with ⟨f, hf, hr⟩
    have hnn : 0 ≤ α * vecLinftyNorm (R *ᵥ d) :=
      mul_nonneg (by linarith [hR.one_le_alpha]) (vecLinftyNorm_nonneg _)
    let κ₀ : ℝ≥0 := ⟨α * vecLinftyNorm (R *ᵥ d), hnn⟩
    have hcoe : (κ₀ : ℝ≥0∞) = ENNReal.ofReal (α * vecLinftyNorm (R *ᵥ d)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hnn]
      rfl
    rw [← hcoe]
    exact iInf₂_le κ₀ ⟨f, hf, hr⟩

end MatrixPrelims

end Papers.arxiv_2411_19098
