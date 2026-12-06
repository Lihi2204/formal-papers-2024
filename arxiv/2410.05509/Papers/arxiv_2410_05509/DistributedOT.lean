module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, Emmanuel Moulay,
   Patrick Coirault, and Jérôme Le Ny, "An ADMM-Based Approach to Quadratically-Regularized
   Distributed Optimal Transport on Graphs", arXiv:2410.05509 (IEEE.tex, 2025-07-06),
   https://arxiv.org/abs/2410.05509. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quadratically-Regularized Distributed Optimal Transport on Strongly Connected Digraphs

This module formalizes the graph optimal transport (minimum-cost flow) problem, its decentralized
consensus reformulation, quadratic regularization, existence and uniqueness of optimal plans,
$\gamma \to 0^+$ value convergence, and undirected Laplacian kernel characterization on strongly
connected directed graphs for Yacine Mokhtari, Emmanuel Moulay, Patrick Coirault, and Jérôme Le Ny,
*"An ADMM-Based Approach to Quadratically-Regularized Distributed Optimal Transport on Graphs"*,
`arXiv:2410.05509` (`IEEE.tex`, 2025-07-06), Section II and
Section III-B (Step 3 Laplacian consensus).

## Main declarations

- **Digraph arcs, neighbor sets, and negative divergence**:
  `Papers.arxiv_2410_05509.GraphArc`, `Papers.arxiv_2410_05509.outNeighbors`,
  `Papers.arxiv_2410_05509.inNeighbors`, `Papers.arxiv_2410_05509.undirNeighbors`,
  `Papers.arxiv_2410_05509.negDiv`, `Papers.arxiv_2410_05509.negDiv_eq_sum_neighbors`,
  `Papers.arxiv_2410_05509.sum_negDiv_eq_zero`, `Papers.arxiv_2410_05509.IsProbDist`,
  `Papers.arxiv_2410_05509.netDemand`.
- **Minimum-cost flow / $1$-Wasserstein problem and local cost decomposition**:
  `Papers.arxiv_2410_05509.InCapBox`, `Papers.arxiv_2410_05509.InNonnegBox`,
  `Papers.arxiv_2410_05509.minCostFlowFeasible`,
  `Papers.arxiv_2410_05509.minCostFlowFeasibleUncap`,
  `Papers.arxiv_2410_05509.totalTransportCost`, `Papers.arxiv_2410_05509.localArcCost`,
  `Papers.arxiv_2410_05509.sum_localArcCost_eq_totalTransportCost`,
  `Papers.arxiv_2410_05509.wasserstein1`, `Papers.arxiv_2410_05509.IsMinCostFlowOptimal`,
  `Papers.arxiv_2410_05509.exists_isMinCostFlowOptimal`.
- **Decentralized optimal transport, quadratic regularization, and $\gamma \to 0^+$ limit**:
  `Papers.arxiv_2410_05509.decentralizedOTFeasible`,
  `Papers.arxiv_2410_05509.decentralizedOTFeasibleUncap`,
  `Papers.arxiv_2410_05509.forall_eq_of_isStronglyConnected_of_adj_eq`,
  `Papers.arxiv_2410_05509.mem_decentralizedOTFeasible_iff_of_isStronglyConnected`,
  `Papers.arxiv_2410_05509.sInf_decentralized_eq_wasserstein1`,
  `Papers.arxiv_2410_05509.regDecentralizedObj`,
  `Papers.arxiv_2410_05509.regDecentralizedObjScaled`,
  `Papers.arxiv_2410_05509.regWasserstein1`,
  `Papers.arxiv_2410_05509.IsRegDecentralizedOTOptimal`,
  `Papers.arxiv_2410_05509.IsRegDecentralizedOTOptimalUncap`,
  `Papers.arxiv_2410_05509.exists_isRegDecentralizedOTOptimal`,
  `Papers.arxiv_2410_05509.exists_isRegDecentralizedOTOptimalUncap`,
  `Papers.arxiv_2410_05509.subsingleton_isRegDecentralizedOTOptimal`,
  `Papers.arxiv_2410_05509.subsingleton_isRegDecentralizedOTOptimalUncap`,
  `Papers.arxiv_2410_05509.tendsto_regWasserstein1_nhdsGT_zero`,
  `Papers.arxiv_2410_05509.regConsensusObj`,
  `Papers.arxiv_2410_05509.regConsensusVal`,
  `Papers.arxiv_2410_05509.IsRegConsensusOptimal`,
  `Papers.arxiv_2410_05509.exists_isRegConsensusOptimal`,
  `Papers.arxiv_2410_05509.subsingleton_isRegConsensusOptimal`.
- **Symmetrized digraph Laplacian**:
  `Papers.arxiv_2410_05509.lapMatrix_toSimpleGraphInclusive_mulVec_apply`,
  `Papers.arxiv_2410_05509.lapMatrix_toSimpleGraphInclusive_mulVec_eq_zero_iff`.

## Source correspondence

- `IEEE.tex` Section II (lines 241–278): `GraphArc`, `outNeighbors`,
  `inNeighbors`, `undirNeighbors`, `IsProbDist`, `netDemand`, and `negDiv`.
- `IEEE.tex` Eq. `(2)` (`min-cost-flow`), `Assumption 1`, and
  `Remark 2.1` (lines 257–301): `minCostFlowFeasible`, `totalTransportCost`, `wasserstein1`,
  `IsMinCostFlowOptimal`, and `exists_isMinCostFlowOptimal`.
- `IEEE.tex` Section II-A, `(decentralized)`, Eq. `(3)` (`R.D.OT`), `Remark 2.2`, and
  `Remark 2.3` Eq. `(4)` (lines 305–390):
  `localArcCost`, `sum_localArcCost_eq_totalTransportCost`, `decentralizedOTFeasible`,
  `sInf_decentralized_eq_wasserstein1`, `regDecentralizedObj`, `regDecentralizedObjScaled`,
  `regWasserstein1`, `exists_isRegDecentralizedOTOptimal`,
  `subsingleton_isRegDecentralizedOTOptimal`, and `tendsto_regWasserstein1_nhdsGT_zero`.
- `IEEE.tex` `Remark 3.4` (lines 888–895): `minCostFlowFeasibleUncap`,
  `decentralizedOTFeasibleUncap`, `IsRegDecentralizedOTOptimalUncap`,
  `exists_isRegDecentralizedOTOptimalUncap`, and `subsingleton_isRegDecentralizedOTOptimalUncap`.
- `IEEE.tex` `Remark 3.5` (lines 897–899) and Eq. `(1)` (lines 159–162):
  `regConsensusObj`, `regConsensusVal`, `IsRegConsensusOptimal`,
  `exists_isRegConsensusOptimal`, and `subsingleton_isRegConsensusOptimal`.
- `IEEE.tex` Section III-B Step 3 Laplacian consensus (lines 868–877):
  `lapMatrix_toSimpleGraphInclusive_mulVec_apply` and
  `lapMatrix_toSimpleGraphInclusive_mulVec_eq_zero_iff`.

## Formalization Notes

- Following Section II-A (`IEEE.tex` line 367), `regDecentralizedObj` uses the unrescaled
  parameter $\gamma$, while `regDecentralizedObjScaled` records the initial $\gamma / |V|$
  scaling (`regDecentralizedObjScaled_eq_regDecentralizedObj`).
-/

public section

open Filter Finset Matrix Relation Set Topology

namespace Papers.arxiv_2410_05509

/-! ### 1. Directed Graph Arcs, Neighborhoods, and Negative Divergence -/

section DigraphOperators

variable {V : Type*}

/-- Directed arcs $(i, j) \in \mathcal{A}$ of a digraph $D$. -/
@[ext]
structure GraphArc (D : Digraph V) where
  /-- Source vertex $i$ of the directed arc $(i, j)$. -/
  src : V
  /-- Target vertex $j$ of the directed arc $(i, j)$. -/
  dst : V
  /-- Directed adjacency proof `D.Adj src dst`. -/
  adj : D.Adj src dst

/-- Decidable equality on directed arcs `GraphArc D`. -/
instance instDecidableEqGraphArc [DecidableEq V] (D : Digraph V) :
    DecidableEq (GraphArc D) :=
  fun a b ↦
    if h1 : a.src = b.src then
      if h2 : a.dst = b.dst then
        isTrue (GraphArc.ext h1 h2)
      else isFalse (fun h ↦ h2 (congrArg GraphArc.dst h))
    else isFalse (fun h ↦ h1 (congrArg GraphArc.src h))

/-- `Fintype` instance on directed arcs `GraphArc D`. -/
instance instFintypeGraphArc [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype (GraphArc D) :=
  Fintype.ofEquiv {e : V × V // D.Adj e.1 e.2}
    { toFun := fun e ↦ ⟨e.1.1, e.1.2, e.2⟩
      invFun := fun e ↦ ⟨(e.src, e.dst), e.adj⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

section FiniteGraph

variable [Fintype V] (D : Digraph V) [DecidableRel D.Adj]

/-- Outgoing neighborhood $N^+(i) = \{j \in V \mid (i, j) \in \mathcal{A}\}$. -/
def outNeighbors (i : V) : Finset V :=
  Finset.univ.filter (fun j ↦ D.Adj i j)

/-- Incoming neighborhood $N^-(i) = \{j \in V \mid (j, i) \in \mathcal{A}\}$. -/
def inNeighbors (i : V) : Finset V :=
  Finset.univ.filter (fun j ↦ D.Adj j i)

/-- Symmetrized neighborhood $N^+(i) \cup N^-(i)$ of a vertex $i \in V$. -/
def undirNeighbors [DecidableEq V] (i : V) : Finset V :=
  outNeighbors D i ∪ inNeighbors D i

@[simp]
theorem mem_outNeighbors_iff {i j : V} : j ∈ outNeighbors D i ↔ D.Adj i j := by
  simp [outNeighbors]

@[simp]
theorem mem_inNeighbors_iff {i j : V} : j ∈ inNeighbors D i ↔ D.Adj j i := by
  simp [inNeighbors]

@[simp]
theorem mem_undirNeighbors_iff [DecidableEq V] {i j : V} :
    j ∈ undirNeighbors D i ↔ D.Adj i j ∨ D.Adj j i := by
  simp [undirNeighbors]

end FiniteGraph

section Divergence

/-- Negative divergence operator
$\mathrm{div}(\boldsymbol{\pi})_i = \sum_{j \in N^+(i)} \pi_{ij} -
\sum_{j \in N^-(i)} \pi_{ji}$ on a finite directed graph. -/
def negDiv [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (π : GraphArc D → ℝ) (i : V) : ℝ :=
  (∑ e : GraphArc D, if e.src = i then π e else 0) -
    (∑ e : GraphArc D, if e.dst = i then π e else 0)

/-- Definitional formula for `Papers.arxiv_2410_05509.negDiv`. -/
theorem negDiv_def [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (π : GraphArc D → ℝ) (i : V) :
    negDiv D π i =
      (∑ e : GraphArc D, if e.src = i then π e else 0) -
        (∑ e : GraphArc D, if e.dst = i then π e else 0) := by
  delta negDiv; rfl

@[simp]
theorem negDiv_zero [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (i : V) :
    negDiv D 0 i = 0 := by
  simp [negDiv]

@[simp]
theorem negDiv_add [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (π₁ π₂ : GraphArc D → ℝ) (i : V) :
    negDiv D (π₁ + π₂) i = negDiv D π₁ i + negDiv D π₂ i := by
  simp only [negDiv, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
  ring

@[simp]
theorem negDiv_sub [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (π₁ π₂ : GraphArc D → ℝ) (i : V) :
    negDiv D (π₁ - π₂) i = negDiv D π₁ i - negDiv D π₂ i := by
  have h1 : (∑ e : GraphArc D, if e.src = i then (π₁ - π₂) e else 0) =
      (∑ e : GraphArc D, if e.src = i then π₁ e else 0) -
        (∑ e : GraphArc D, if e.src = i then π₂ e else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  have h2 : (∑ e : GraphArc D, if e.dst = i then (π₁ - π₂) e else 0) =
      (∑ e : GraphArc D, if e.dst = i then π₁ e else 0) -
        (∑ e : GraphArc D, if e.dst = i then π₂ e else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  rw [negDiv_def, negDiv_def, negDiv_def, h1, h2]
  ring

@[simp]
theorem negDiv_smul [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (r : ℝ) (π : GraphArc D → ℝ) (i : V) :
    negDiv D (r • π) i = r * negDiv D π i := by
  have h1 : (∑ e : GraphArc D, if e.src = i then (r • π) e else 0) =
      r * ∑ e : GraphArc D, if e.src = i then π e else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  have h2 : (∑ e : GraphArc D, if e.dst = i then (r • π) e else 0) =
      r * ∑ e : GraphArc D, if e.dst = i then π e else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  rw [negDiv_def, negDiv_def, h1, h2]
  ring

/-- Equivalence of `negDiv` with the explicit sums over $N^+(i)$ and $N^-(i)$. -/
theorem negDiv_eq_sum_neighbors [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (π : GraphArc D → ℝ) (i : V) :
    negDiv D π i =
      (∑ j ∈ outNeighbors D i, if h : D.Adj i j then π ⟨i, j, h⟩ else 0) -
        (∑ j ∈ inNeighbors D i, if h : D.Adj j i then π ⟨j, i, h⟩ else 0) := by
  have hout : (∑ e : GraphArc D, if e.src = i then π e else 0) =
      ∑ j ∈ outNeighbors D i, if h : D.Adj i j then π ⟨i, j, h⟩ else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ ↦ e.dst) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      exact (mem_outNeighbors_iff D).mpr (he.2 ▸ e.adj)
    · intro e₁ he₁ e₂ he₂ h12
      rw [Finset.mem_filter] at he₁ he₂
      exact GraphArc.ext (he₁.2.trans he₂.2.symm) h12
    · intro j hj
      have hadj : D.Adj i j := (mem_outNeighbors_iff D).mp hj
      exact ⟨⟨i, j, hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro e he
      rw [Finset.mem_filter] at he
      have hadj : D.Adj i e.dst := he.2 ▸ e.adj
      split_ifs
      congr 1
      exact GraphArc.ext he.2 rfl
  have hin : (∑ e : GraphArc D, if e.dst = i then π e else 0) =
      ∑ j ∈ inNeighbors D i, if h : D.Adj j i then π ⟨j, i, h⟩ else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ ↦ e.src) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      exact (mem_inNeighbors_iff D).mpr (he.2 ▸ e.adj)
    · intro e₁ he₁ e₂ he₂ h12
      rw [Finset.mem_filter] at he₁ he₂
      exact GraphArc.ext h12 (he₁.2.trans he₂.2.symm)
    · intro j hj
      have hadj : D.Adj j i := (mem_inNeighbors_iff D).mp hj
      exact ⟨⟨j, i, hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro e he
      rw [Finset.mem_filter] at he
      have hadj : D.Adj e.src i := he.2 ▸ e.adj
      split_ifs
      congr 1
      exact GraphArc.ext rfl he.2
  rw [negDiv_def, hout, hin]

/-- Flow conservation across all vertices: $\sum_{i \in V} \mathrm{div}(\boldsymbol{\pi})_i
= 0$. -/
theorem sum_negDiv_eq_zero [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (π : GraphArc D → ℝ) :
    ∑ i : V, negDiv D π i = 0 := by
  simp only [negDiv, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  simp

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun b' hb' ↦ hf b' (Finset.mem_insert_of_mem hb'))

private lemma continuous_negDiv [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (i : V) : Continuous (fun π : GraphArc D → ℝ ↦ negDiv D π i) := by
  unfold negDiv
  refine Continuous.sub (continuous_sum_finset fun e _ ↦ ?_)
    (continuous_sum_finset fun e _ ↦ ?_)
  · split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

/-- Discrete probability distribution $\boldsymbol{\rho} \in \mathbb{R}_+^{|V|}$ with
$\sum_{i \in V} \rho_i = 1$. -/
def IsProbDist [Fintype V] (ρ : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ ρ i) ∧ ∑ i : V, ρ i = 1

/-- Definitional formula for `Papers.arxiv_2410_05509.IsProbDist`. -/
theorem isProbDist_def [Fintype V] (ρ : V → ℝ) :
    IsProbDist ρ = ((∀ i : V, 0 ≤ ρ i) ∧ ∑ i : V, ρ i = 1) := by
  delta IsProbDist; rfl

@[grind =]
theorem isProbDist_iff [Fintype V] {ρ : V → ℝ} :
    IsProbDist ρ ↔ (∀ i : V, 0 ≤ ρ i) ∧ ∑ i : V, ρ i = 1 := by
  delta IsProbDist; rfl

/-- Net supply-demand imbalance $\boldsymbol{\rho} = \boldsymbol{\rho}^0 - \boldsymbol{\rho}^\infty$
at each vertex. -/
def netDemand (ρ0 ρInf : V → ℝ) (i : V) : ℝ :=
  ρ0 i - ρInf i

/-- Definitional formula for `Papers.arxiv_2410_05509.netDemand`. -/
theorem netDemand_def (ρ0 ρInf : V → ℝ) (i : V) :
    netDemand ρ0 ρInf i = ρ0 i - ρInf i := by
  delta netDemand; rfl

@[grind =]
theorem netDemand_apply (ρ0 ρInf : V → ℝ) (i : V) :
    netDemand ρ0 ρInf i = ρ0 i - ρInf i := by
  delta netDemand; rfl

/-- Total net imbalance vanishes for any two probability distributions $\boldsymbol{\rho}^0,
\boldsymbol{\rho}^\infty$. -/
theorem sum_netDemand_eq_zero [Fintype V] {ρ0 ρInf : V → ℝ}
    (h0 : IsProbDist ρ0) (hInf : IsProbDist ρInf) :
    ∑ i : V, netDemand ρ0 ρInf i = 0 := by
  simp [netDemand, Finset.sum_sub_distrib, h0.2, hInf.2]

end Divergence

end DigraphOperators

/-! ### 2. Minimum-Cost Flow ($1$-Wasserstein) and Local Cost Decomposition -/

section OptimalTransportFormulation

variable {V : Type*}

/-- Componentwise box capacity constraint $\boldsymbol{0} \le \boldsymbol{\pi} \le
\boldsymbol{\pi}^c$. -/
def InCapBox {D : Digraph V} (πCap : GraphArc D → ℝ) (π : GraphArc D → ℝ) : Prop :=
  ∀ e : GraphArc D, 0 ≤ π e ∧ π e ≤ πCap e

/-- Definitional formula for `Papers.arxiv_2410_05509.InCapBox`. -/
theorem inCapBox_def {D : Digraph V} (πCap : GraphArc D → ℝ) (π : GraphArc D → ℝ) :
    InCapBox πCap π = ∀ e : GraphArc D, 0 ≤ π e ∧ π e ≤ πCap e := by
  delta InCapBox; rfl

@[grind =]
theorem inCapBox_iff {D : Digraph V} {πCap : GraphArc D → ℝ} {π : GraphArc D → ℝ} :
    InCapBox πCap π ↔ ∀ e : GraphArc D, 0 ≤ π e ∧ π e ≤ πCap e := by
  delta InCapBox; rfl

/-- Uncapacitated nonnegativity constraint $\boldsymbol{\pi} \ge \boldsymbol{0}$ (corresponding
to $\boldsymbol{\pi}^c = +\infty$). -/
def InNonnegBox {D : Digraph V} (π : GraphArc D → ℝ) : Prop :=
  ∀ e : GraphArc D, 0 ≤ π e

/-- Definitional formula for `Papers.arxiv_2410_05509.InNonnegBox`. -/
theorem inNonnegBox_def {D : Digraph V} (π : GraphArc D → ℝ) :
    InNonnegBox π = ∀ e : GraphArc D, 0 ≤ π e := by
  delta InNonnegBox; rfl

@[grind =]
theorem inNonnegBox_iff {D : Digraph V} {π : GraphArc D → ℝ} :
    InNonnegBox π ↔ ∀ e : GraphArc D, 0 ≤ π e := by
  delta InNonnegBox; rfl

theorem InCapBox.inNonnegBox {D : Digraph V} {πCap π : GraphArc D → ℝ} (h : InCapBox πCap π) :
    InNonnegBox π := fun e ↦ (h e).1

theorem convex_inCapBox {D : Digraph V} (πCap : GraphArc D → ℝ) :
    Convex ℝ {π : GraphArc D → ℝ | InCapBox πCap π} := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab e
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁ e).1) (mul_nonneg hb (h₂ e).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * π₁ e + b * π₂ e ≤ a * πCap e + b * πCap e :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁ e).2 ha)
            (mul_le_mul_of_nonneg_left (h₂ e).2 hb)
      _ = πCap e := by rw [← add_mul, hab, one_mul]

theorem convex_inNonnegBox {D : Digraph V} :
    Convex ℝ {π : GraphArc D → ℝ | InNonnegBox π} := by
  intro π₁ h₁ π₂ h₂ a b ha hb _ e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (h₁ e)) (mul_nonneg hb (h₂ e))

section TransportCost

variable [Fintype V]

/-- Total transportation cost $\sum_{(i, j) \in \mathcal{A}} c_{ij} \pi_{ij}$. -/
def totalTransportCost (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (π : GraphArc D → ℝ) : ℝ :=
  ∑ e : GraphArc D, c e * π e

/-- Definitional formula for `Papers.arxiv_2410_05509.totalTransportCost`. -/
theorem totalTransportCost_def (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (π : GraphArc D → ℝ) :
    totalTransportCost D c π = ∑ e : GraphArc D, c e * π e := by
  delta totalTransportCost
  exact (rfl : (∑ e : GraphArc D, c e * π e) = _)

end TransportCost

section FiniteOT

variable [Fintype V] [DecidableEq V]

/-- Feasible set of the capacitated minimum-cost flow / $1$-Wasserstein problem:
$\{\boldsymbol{\pi} \in [\boldsymbol{0}, \boldsymbol{\pi}^c] \mid \forall i \in V,\,
\mathrm{div}(\boldsymbol{\pi})_i = \rho^0_i - \rho^\infty_i\}$. -/
def minCostFlowFeasible (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ)
    (πCap : GraphArc D → ℝ) : Set (GraphArc D → ℝ) :=
  {π | InCapBox πCap π ∧ ∀ i : V, negDiv D π i = netDemand ρ0 ρInf i}

/-- Definitional formula for `Papers.arxiv_2410_05509.minCostFlowFeasible`. -/
theorem minCostFlowFeasible_def (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ)
    (πCap : GraphArc D → ℝ) :
    minCostFlowFeasible D ρ0 ρInf πCap =
      {π | InCapBox πCap π ∧ ∀ i : V, negDiv D π i = netDemand ρ0 ρInf i} := by
  delta minCostFlowFeasible; rfl

@[grind =]
theorem mem_minCostFlowFeasible_iff {D : Digraph V} [DecidableRel D.Adj] {ρ0 ρInf : V → ℝ}
    {πCap : GraphArc D → ℝ} {π : GraphArc D → ℝ} :
    π ∈ minCostFlowFeasible D ρ0 ρInf πCap ↔
      InCapBox πCap π ∧ ∀ i : V, negDiv D π i = netDemand ρ0 ρInf i := by
  delta minCostFlowFeasible; rfl

/-- Feasible set of the uncapacitated minimum-cost flow problem
($\boldsymbol{\pi}^c = +\infty$). -/
def minCostFlowFeasibleUncap (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ) :
    Set (GraphArc D → ℝ) :=
  {π | InNonnegBox π ∧ ∀ i : V, negDiv D π i = netDemand ρ0 ρInf i}

/-- Definitional formula for `Papers.arxiv_2410_05509.minCostFlowFeasibleUncap`. -/
theorem minCostFlowFeasibleUncap_def (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ) :
    minCostFlowFeasibleUncap D ρ0 ρInf =
      {π | InNonnegBox π ∧ ∀ i : V, negDiv D π i = netDemand ρ0 ρInf i} := by
  delta minCostFlowFeasibleUncap; rfl

@[grind =]
theorem mem_minCostFlowFeasibleUncap_iff {D : Digraph V} [DecidableRel D.Adj] {ρ0 ρInf : V → ℝ}
    {π : GraphArc D → ℝ} :
    π ∈ minCostFlowFeasibleUncap D ρ0 ρInf ↔
      InNonnegBox π ∧ ∀ i : V, negDiv D π i = netDemand ρ0 ρInf i := by
  delta minCostFlowFeasibleUncap; rfl

/-- Local node objective $f_i(\boldsymbol{\pi}) = \sum_{j \in N^+(i)} c_{ij} \pi_{ij}$
assigning outgoing arc costs to agent $i \in V$. -/
def localArcCost (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ) (i : V)
    (π : GraphArc D → ℝ) : ℝ :=
  ∑ e : GraphArc D, if e.src = i then c e * π e else 0

/-- Definitional formula for `Papers.arxiv_2410_05509.localArcCost`. -/
theorem localArcCost_def (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ) (i : V)
    (π : GraphArc D → ℝ) :
    localArcCost D c i π = ∑ e : GraphArc D, if e.src = i then c e * π e else 0 := by
  delta localArcCost
  exact (rfl : (∑ e : GraphArc D, if e.src = i then c e * π e else 0) = _)

/-- Decomposition of total transportation cost across agents:
$\sum_{i \in V} f_i(\boldsymbol{\pi}) = \sum_{(i, j) \in \mathcal{A}} c_{ij} \pi_{ij}$. -/
theorem sum_localArcCost_eq_totalTransportCost (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (π : GraphArc D → ℝ) :
    ∑ i : V, localArcCost D c i π = totalTransportCost D c π := by
  simp only [localArcCost, totalTransportCost]
  rw [Finset.sum_comm (f := fun i e ↦ if e.src = i then c e * π e else 0)]
  simp

/-- Graph $1$-Wasserstein distance $\mathcal{W}_1(\boldsymbol{\rho}^0, \boldsymbol{\rho}^\infty)$
defined as the infimum transportation cost over `minCostFlowFeasible`. -/
noncomputable def wasserstein1 (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) : ℝ :=
  sInf (totalTransportCost D c '' minCostFlowFeasible D ρ0 ρInf πCap)

/-- Definitional formula for `Papers.arxiv_2410_05509.wasserstein1`. -/
theorem wasserstein1_def (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) :
    wasserstein1 D c ρ0 ρInf πCap =
      sInf (totalTransportCost D c '' minCostFlowFeasible D ρ0 ρInf πCap) := by
  delta wasserstein1
  exact (rfl : sInf (totalTransportCost D c '' minCostFlowFeasible D ρ0 ρInf πCap) = _)

/-- Optimality predicate for the capacitated minimum-cost flow / $1$-Wasserstein problem. -/
def IsMinCostFlowOptimal (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (πStar : GraphArc D → ℝ) : Prop :=
  πStar ∈ minCostFlowFeasible D ρ0 ρInf πCap ∧
    ∀ π ∈ minCostFlowFeasible D ρ0 ρInf πCap,
      totalTransportCost D c πStar ≤ totalTransportCost D c π

/-- Definitional formula for `Papers.arxiv_2410_05509.IsMinCostFlowOptimal`. -/
theorem isMinCostFlowOptimal_def (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (πStar : GraphArc D → ℝ) :
    IsMinCostFlowOptimal D c ρ0 ρInf πCap πStar =
      (πStar ∈ minCostFlowFeasible D ρ0 ρInf πCap ∧
        ∀ π ∈ minCostFlowFeasible D ρ0 ρInf πCap,
          totalTransportCost D c πStar ≤ totalTransportCost D c π) := by
  delta IsMinCostFlowOptimal
  exact (rfl : (_ ∧ ∀ π ∈ minCostFlowFeasible D ρ0 ρInf πCap,
    totalTransportCost D c πStar ≤ totalTransportCost D c π) = _)

@[grind =]
theorem isMinCostFlowOptimal_iff {D : Digraph V} [DecidableRel D.Adj] {c : GraphArc D → ℝ}
    {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {πStar : GraphArc D → ℝ} :
    IsMinCostFlowOptimal D c ρ0 ρInf πCap πStar ↔
      πStar ∈ minCostFlowFeasible D ρ0 ρInf πCap ∧
        ∀ π ∈ minCostFlowFeasible D ρ0 ρInf πCap,
          totalTransportCost D c πStar ≤ totalTransportCost D c π := by
  delta IsMinCostFlowOptimal; rfl

theorem isCompact_minCostFlowFeasible (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ)
    (πCap : GraphArc D → ℝ) :
    IsCompact (minCostFlowFeasible D ρ0 ρInf πCap) := by
  have hbox : {π : GraphArc D → ℝ | InCapBox πCap π} =
      Set.pi Set.univ fun e ↦ Icc 0 (πCap e) := by
    ext π
    simp only [Set.mem_ofPred_eq, inCapBox_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc]
  have hcomp_box : IsCompact {π : GraphArc D → ℝ | InCapBox πCap π} := by
    rw [hbox]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed_div : IsClosed
      {π : GraphArc D → ℝ | ∀ i : V, negDiv D π i = netDemand ρ0 ρInf i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (continuous_negDiv D i) continuous_const
  have heq : minCostFlowFeasible D ρ0 ρInf πCap =
      {π | InCapBox πCap π} ∩ {π | ∀ i : V, negDiv D π i = netDemand ρ0 ρInf i} := rfl
  rw [heq]
  exact hcomp_box.inter_right hclosed_div

/-- Existence of an optimal solution to the capacitated minimum-cost flow problem under
feasibility (`Assumption 1`), achieving `wasserstein1`. -/
theorem exists_isMinCostFlowOptimal {D : Digraph V} [DecidableRel D.Adj] {ρ0 ρInf : V → ℝ}
    {πCap : GraphArc D → ℝ} (c : GraphArc D → ℝ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty) :
    ∃ πStar : GraphArc D → ℝ,
      IsMinCostFlowOptimal D c ρ0 ρInf πCap πStar ∧
        totalTransportCost D c πStar = wasserstein1 D c ρ0 ρInf πCap := by
  have hcont : ContinuousOn (totalTransportCost D c) (minCostFlowFeasible D ρ0 ρInf πCap) := by
    unfold totalTransportCost
    fun_prop
  obtain ⟨πStar, hmem, hmin⟩ :=
    (isCompact_minCostFlowFeasible D ρ0 ρInf πCap).exists_isMinOn hFeas hcont
  refine ⟨πStar, ⟨hmem, fun π hπ ↦ hmin hπ⟩, ?_⟩
  rw [wasserstein1_def]
  exact le_antisymm
    (le_csInf (hFeas.image _) (by rintro _ ⟨π, hπ, rfl⟩; exact hmin hπ))
    (csInf_le ⟨totalTransportCost D c πStar, by rintro _ ⟨π, hπ, rfl⟩; exact hmin hπ⟩
      ⟨πStar, hmem, rfl⟩)

end FiniteOT

end OptimalTransportFormulation

/-! ### 3. Decentralized Reformulation, Quadratic Regularization, and $\gamma \to 0^+$ Limit -/

section DecentralizedOT

variable {V : Type*}

/-- On a strongly connected digraph (`@Quiver.IsStronglyConnected V ⟨D.AdjHom⟩`), any function
constant along directed arcs is globally constant across all vertices. -/
theorem forall_eq_of_isStronglyConnected_of_adj_eq {D : Digraph V}
    (hSC : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) {α : Type*} {x : V → α}
    (hadj : ∀ i j : V, D.Adj i j → x i = x j) (i j : V) : x i = x j := by
  have hreach : ReflTransGen D.Adj i j := (Digraph.isStronglyConnected_iff.mp hSC) i j
  induction hreach with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hadj _ _ h)

variable [Fintype V] [DecidableEq V]

/-- Feasible set of the decentralized optimal transport formulation with local agent copies
$(\boldsymbol{\pi}^i)_{i \in V}$ satisfying box bounds, local divergence constraints, and
arcwise consensus $\boldsymbol{\pi}^i = \boldsymbol{\pi}^j$ for $(i, j) \in \mathcal{A}$. -/
def decentralizedOTFeasible (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ)
    (πCap : GraphArc D → ℝ) : Set (V → GraphArc D → ℝ) :=
  {π | (∀ i : V, InCapBox πCap (π i)) ∧
    (∀ i : V, negDiv D (π i) i = netDemand ρ0 ρInf i) ∧
    (∀ i j : V, D.Adj i j → π i = π j)}

/-- Definitional formula for `Papers.arxiv_2410_05509.decentralizedOTFeasible`. -/
theorem decentralizedOTFeasible_def (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ)
    (πCap : GraphArc D → ℝ) :
    decentralizedOTFeasible D ρ0 ρInf πCap =
      {π | (∀ i : V, InCapBox πCap (π i)) ∧
        (∀ i : V, negDiv D (π i) i = netDemand ρ0 ρInf i) ∧
        (∀ i j : V, D.Adj i j → π i = π j)} := by
  delta decentralizedOTFeasible; rfl

@[grind =]
theorem mem_decentralizedOTFeasible_iff {D : Digraph V} [DecidableRel D.Adj] {ρ0 ρInf : V → ℝ}
    {πCap : GraphArc D → ℝ} {π : V → GraphArc D → ℝ} :
    π ∈ decentralizedOTFeasible D ρ0 ρInf πCap ↔
      (∀ i : V, InCapBox πCap (π i)) ∧
        (∀ i : V, negDiv D (π i) i = netDemand ρ0 ρInf i) ∧
        (∀ i j : V, D.Adj i j → π i = π j) := by
  delta decentralizedOTFeasible; rfl

/-- Uncapacitated decentralized optimal transport feasible set ($\boldsymbol{\pi}^c = +\infty$). -/
def decentralizedOTFeasibleUncap (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ) :
    Set (V → GraphArc D → ℝ) :=
  {π | (∀ i : V, InNonnegBox (π i)) ∧
    (∀ i : V, negDiv D (π i) i = netDemand ρ0 ρInf i) ∧
    (∀ i j : V, D.Adj i j → π i = π j)}

/-- Definitional formula for `Papers.arxiv_2410_05509.decentralizedOTFeasibleUncap`. -/
theorem decentralizedOTFeasibleUncap_def (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ) :
    decentralizedOTFeasibleUncap D ρ0 ρInf =
      {π | (∀ i : V, InNonnegBox (π i)) ∧
        (∀ i : V, negDiv D (π i) i = netDemand ρ0 ρInf i) ∧
        (∀ i j : V, D.Adj i j → π i = π j)} := by
  delta decentralizedOTFeasibleUncap; rfl

@[grind =]
theorem mem_decentralizedOTFeasibleUncap_iff {D : Digraph V} [DecidableRel D.Adj] {ρ0 ρInf : V → ℝ}
    {π : V → GraphArc D → ℝ} :
    π ∈ decentralizedOTFeasibleUncap D ρ0 ρInf ↔
      (∀ i : V, InNonnegBox (π i)) ∧
        (∀ i : V, negDiv D (π i) i = netDemand ρ0 ρInf i) ∧
        (∀ i j : V, D.Adj i j → π i = π j) := by
  delta decentralizedOTFeasibleUncap; rfl

/-- Equivalence between `decentralizedOTFeasible` and uniform copies of `minCostFlowFeasible`
on a strongly connected digraph. -/
theorem mem_decentralizedOTFeasible_iff_of_isStronglyConnected {D : Digraph V}
    [DecidableRel D.Adj] (hSC : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) {ρ0 ρInf : V → ℝ}
    {πCap : GraphArc D → ℝ} {π : V → GraphArc D → ℝ} :
    π ∈ decentralizedOTFeasible D ρ0 ρInf πCap ↔
      ∃ π₀ ∈ minCostFlowFeasible D ρ0 ρInf πCap, ∀ i : V, π i = π₀ := by
  refine ⟨fun ⟨hbox, hdiv, hadj⟩ ↦ ?_, ?_⟩
  · by_cases hV : Nonempty V
    · obtain ⟨i₀⟩ := hV
      have hconst : ∀ i : V, π i = π i₀ := fun i ↦
        forall_eq_of_isStronglyConnected_of_adj_eq hSC hadj i i₀
      refine ⟨π i₀, ⟨hbox i₀, fun i ↦ ?_⟩, hconst⟩
      rw [← hconst i]
      exact hdiv i
    · exact ⟨fun _ ↦ 0, ⟨fun e ↦ False.elim (hV ⟨e.src⟩), fun i ↦ False.elim (hV ⟨i⟩)⟩,
        fun i ↦ False.elim (hV ⟨i⟩)⟩
  · rintro ⟨π₀, ⟨hbox, hdiv⟩, hconst⟩
    exact ⟨fun i ↦ hconst i ▸ hbox, fun i ↦ hconst i ▸ hdiv i,
      fun i j _ ↦ (hconst i).trans (hconst j).symm⟩

/-- Equivalence between `decentralizedOTFeasibleUncap` and uniform copies of
`minCostFlowFeasibleUncap` on a strongly connected digraph. -/
theorem mem_decentralizedOTFeasibleUncap_iff_of_isStronglyConnected {D : Digraph V}
    [DecidableRel D.Adj] (hSC : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) {ρ0 ρInf : V → ℝ}
    {π : V → GraphArc D → ℝ} :
    π ∈ decentralizedOTFeasibleUncap D ρ0 ρInf ↔
      ∃ π₀ ∈ minCostFlowFeasibleUncap D ρ0 ρInf, ∀ i : V, π i = π₀ := by
  refine ⟨fun ⟨hbox, hdiv, hadj⟩ ↦ ?_, ?_⟩
  · by_cases hV : Nonempty V
    · obtain ⟨i₀⟩ := hV
      have hconst : ∀ i : V, π i = π i₀ := fun i ↦
        forall_eq_of_isStronglyConnected_of_adj_eq hSC hadj i i₀
      refine ⟨π i₀, ⟨hbox i₀, fun i ↦ ?_⟩, hconst⟩
      rw [← hconst i]
      exact hdiv i
    · exact ⟨fun _ ↦ 0, ⟨fun e ↦ False.elim (hV ⟨e.src⟩), fun i ↦ False.elim (hV ⟨i⟩)⟩,
        fun i ↦ False.elim (hV ⟨i⟩)⟩
  · rintro ⟨π₀, ⟨hbox, hdiv⟩, hconst⟩
    exact ⟨fun i ↦ hconst i ▸ hbox, fun i ↦ hconst i ▸ hdiv i,
      fun i j _ ↦ (hconst i).trans (hconst j).symm⟩

/-- Equivalence of the unregularized decentralized problem with $\mathcal{W}_1(\boldsymbol{\rho}^0,
\boldsymbol{\rho}^\infty)$ on a strongly connected digraph. -/
theorem sInf_decentralized_eq_wasserstein1 {D : Digraph V} [DecidableRel D.Adj]
    (hSC : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) (c : GraphArc D → ℝ) (ρ0 ρInf : V → ℝ)
    (πCap : GraphArc D → ℝ) :
    sInf ((fun π : V → GraphArc D → ℝ ↦ ∑ i : V, localArcCost D c i (π i)) ''
      decentralizedOTFeasible D ρ0 ρInf πCap) = wasserstein1 D c ρ0 ρInf πCap := by
  rw [wasserstein1_def]
  congr 1
  ext r
  constructor
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨π₀, hπ₀, hconst⟩ := (mem_decentralizedOTFeasible_iff_of_isStronglyConnected hSC).mp hπ
    refine ⟨π₀, hπ₀, ?_⟩
    simp only [hconst, sum_localArcCost_eq_totalTransportCost]
  · rintro ⟨π₀, hπ₀, rfl⟩
    refine ⟨fun _ ↦ π₀, (mem_decentralizedOTFeasible_iff_of_isStronglyConnected hSC).mpr
      ⟨π₀, hπ₀, fun _ ↦ rfl⟩, ?_⟩
    exact sum_localArcCost_eq_totalTransportCost D c π₀

/-- Quadratically regularized decentralized objective
$\sum_{i \in V} \left(f_i(\boldsymbol{\pi}^i) + \frac{\gamma}{2}\|\boldsymbol{\pi}^i\|^2\right)$
(with unrescaled parameter $\gamma$ as in Section III). -/
noncomputable def regDecentralizedObj (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (γ : ℝ) (π : V → GraphArc D → ℝ) : ℝ :=
  ∑ i : V, (localArcCost D c i (π i) + (γ / 2) * ∑ e : GraphArc D, (π i e) ^ 2)

/-- Definitional formula for `Papers.arxiv_2410_05509.regDecentralizedObj`. -/
theorem regDecentralizedObj_def (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (γ : ℝ) (π : V → GraphArc D → ℝ) :
    regDecentralizedObj D c γ π =
      ∑ i : V, (localArcCost D c i (π i) + (γ / 2) * ∑ e : GraphArc D, (π i e) ^ 2) := by
  delta regDecentralizedObj
  exact (rfl : (∑ i : V, (localArcCost D c i (π i) + (γ / 2) * ∑ e : GraphArc D, (π i e) ^ 2)) =
    _)

/-- $|V|$-rescaled quadratically regularized decentralized objective
$\sum_{i \in V} \left(f_i(\boldsymbol{\pi}^i) + \frac{\gamma}{2|V|}\|\boldsymbol{\pi}^i\|^2\right)$
(from the initial formulation in Section II-A before redefining
$\gamma \leftarrow \gamma / |V|$). -/
noncomputable def regDecentralizedObjScaled (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (γ : ℝ) (π : V → GraphArc D → ℝ) : ℝ :=
  ∑ i : V,
    (localArcCost D c i (π i) +
      (γ / (2 * (Fintype.card V : ℝ))) * ∑ e : GraphArc D, (π i e) ^ 2)

/-- Exact correspondence between the $|V|$-rescaled objective and `regDecentralizedObj` under
rescaling $\gamma \mapsto \gamma / |V|$. -/
theorem regDecentralizedObjScaled_eq_regDecentralizedObj (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (γ : ℝ) (π : V → GraphArc D → ℝ) :
    regDecentralizedObjScaled D c γ π = regDecentralizedObj D c (γ / Fintype.card V) π := by
  simp only [regDecentralizedObjScaled, regDecentralizedObj]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (localArcCost D c i (π i) + ·) (by ring)

/-- Regularized graph $1$-Wasserstein value $\mathcal{W}_1^\gamma(\boldsymbol{\rho}^0,
\boldsymbol{\rho}^\infty)$. -/
noncomputable def regWasserstein1 (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ : ℝ) : ℝ :=
  sInf (regDecentralizedObj D c γ '' decentralizedOTFeasible D ρ0 ρInf πCap)

/-- Definitional formula for `Papers.arxiv_2410_05509.regWasserstein1`. -/
theorem regWasserstein1_def (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ : ℝ) :
    regWasserstein1 D c ρ0 ρInf πCap γ =
      sInf (regDecentralizedObj D c γ '' decentralizedOTFeasible D ρ0 ρInf πCap) := by
  delta regWasserstein1
  exact (rfl : sInf (regDecentralizedObj D c γ '' decentralizedOTFeasible D ρ0 ρInf πCap) = _)

/-- Optimality predicate for the capacitated quadratically regularized decentralized OT problem. -/
def IsRegDecentralizedOTOptimal (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ : ℝ) (πStar : V → GraphArc D → ℝ) : Prop :=
  πStar ∈ decentralizedOTFeasible D ρ0 ρInf πCap ∧
    ∀ π ∈ decentralizedOTFeasible D ρ0 ρInf πCap,
      regDecentralizedObj D c γ πStar ≤ regDecentralizedObj D c γ π

/-- Definitional formula for `Papers.arxiv_2410_05509.IsRegDecentralizedOTOptimal`. -/
theorem isRegDecentralizedOTOptimal_def (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ : ℝ) (πStar : V → GraphArc D → ℝ) :
    IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ πStar =
      (πStar ∈ decentralizedOTFeasible D ρ0 ρInf πCap ∧
        ∀ π ∈ decentralizedOTFeasible D ρ0 ρInf πCap,
          regDecentralizedObj D c γ πStar ≤ regDecentralizedObj D c γ π) := by
  delta IsRegDecentralizedOTOptimal
  exact (rfl : (_ ∧ ∀ π ∈ decentralizedOTFeasible D ρ0 ρInf πCap,
    regDecentralizedObj D c γ πStar ≤ regDecentralizedObj D c γ π) = _)

@[grind =]
theorem isRegDecentralizedOTOptimal_iff {D : Digraph V} [DecidableRel D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ : ℝ}
    {πStar : V → GraphArc D → ℝ} :
    IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ πStar ↔
      πStar ∈ decentralizedOTFeasible D ρ0 ρInf πCap ∧
        ∀ π ∈ decentralizedOTFeasible D ρ0 ρInf πCap,
          regDecentralizedObj D c γ πStar ≤ regDecentralizedObj D c γ π := by
  delta IsRegDecentralizedOTOptimal; rfl

/-- Optimality predicate for the uncapacitated quadratically regularized decentralized OT problem
($\boldsymbol{\pi}^c = +\infty$). -/
def IsRegDecentralizedOTOptimalUncap (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (ρ0 ρInf : V → ℝ) (γ : ℝ) (πStar : V → GraphArc D → ℝ) : Prop :=
  πStar ∈ decentralizedOTFeasibleUncap D ρ0 ρInf ∧
    ∀ π ∈ decentralizedOTFeasibleUncap D ρ0 ρInf,
      regDecentralizedObj D c γ πStar ≤ regDecentralizedObj D c γ π

/-- Definitional formula for `Papers.arxiv_2410_05509.IsRegDecentralizedOTOptimalUncap`. -/
theorem isRegDecentralizedOTOptimalUncap_def (D : Digraph V) [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) (ρ0 ρInf : V → ℝ) (γ : ℝ) (πStar : V → GraphArc D → ℝ) :
    IsRegDecentralizedOTOptimalUncap D c ρ0 ρInf γ πStar =
      (πStar ∈ decentralizedOTFeasibleUncap D ρ0 ρInf ∧
        ∀ π ∈ decentralizedOTFeasibleUncap D ρ0 ρInf,
          regDecentralizedObj D c γ πStar ≤ regDecentralizedObj D c γ π) := by
  delta IsRegDecentralizedOTOptimalUncap
  exact (rfl : (_ ∧ ∀ π ∈ decentralizedOTFeasibleUncap D ρ0 ρInf,
    regDecentralizedObj D c γ πStar ≤ regDecentralizedObj D c γ π) = _)

@[grind =]
theorem isRegDecentralizedOTOptimalUncap_iff {D : Digraph V} [DecidableRel D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {γ : ℝ} {πStar : V → GraphArc D → ℝ} :
    IsRegDecentralizedOTOptimalUncap D c ρ0 ρInf γ πStar ↔
      πStar ∈ decentralizedOTFeasibleUncap D ρ0 ρInf ∧
        ∀ π ∈ decentralizedOTFeasibleUncap D ρ0 ρInf,
          regDecentralizedObj D c γ πStar ≤ regDecentralizedObj D c γ π := by
  delta IsRegDecentralizedOTOptimalUncap; rfl

theorem convex_decentralizedOTFeasible (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ)
    (πCap : GraphArc D → ℝ) :
    Convex ℝ (decentralizedOTFeasible D ρ0 ρInf πCap) := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab
  refine ⟨fun i ↦ convex_inCapBox πCap (h₁.1 i) (h₂.1 i) ha hb hab, fun i ↦ ?_, fun i j hadj ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, negDiv_add, negDiv_smul, h₁.2.1 i, h₂.2.1 i]
    calc a * netDemand ρ0 ρInf i + b * netDemand ρ0 ρInf i =
          (a + b) * netDemand ρ0 ρInf i := by ring
      _ = netDemand ρ0 ρInf i := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, h₁.2.2 i j hadj, h₂.2.2 i j hadj]

theorem convex_decentralizedOTFeasibleUncap (D : Digraph V) [DecidableRel D.Adj]
    (ρ0 ρInf : V → ℝ) :
    Convex ℝ (decentralizedOTFeasibleUncap D ρ0 ρInf) := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab
  refine ⟨fun i ↦ convex_inNonnegBox (h₁.1 i) (h₂.1 i) ha hb hab, fun i ↦ ?_, fun i j hadj ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, negDiv_add, negDiv_smul, h₁.2.1 i, h₂.2.1 i]
    calc a * netDemand ρ0 ρInf i + b * netDemand ρ0 ρInf i =
          (a + b) * netDemand ρ0 ρInf i := by ring
      _ = netDemand ρ0 ρInf i := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, h₁.2.2 i j hadj, h₂.2.2 i j hadj]

theorem isCompact_decentralizedOTFeasible (D : Digraph V) [DecidableRel D.Adj] (ρ0 ρInf : V → ℝ)
    (πCap : GraphArc D → ℝ) :
    IsCompact (decentralizedOTFeasible D ρ0 ρInf πCap) := by
  have hbox : {π : V → GraphArc D → ℝ | ∀ i : V, InCapBox πCap (π i)} =
      Set.pi Set.univ fun _ : V ↦ Set.pi Set.univ fun e : GraphArc D ↦ Icc 0 (πCap e) := by
    ext π
    simp only [Set.mem_ofPred_eq, inCapBox_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc]
  have hcomp_box : IsCompact {π : V → GraphArc D → ℝ | ∀ i : V, InCapBox πCap (π i)} := by
    rw [hbox]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed_div : IsClosed
      {π : V → GraphArc D → ℝ | ∀ i : V, negDiv D (π i) i = netDemand ρ0 ρInf i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_eq ((continuous_negDiv D i).comp (continuous_apply i)) continuous_const
  have hclosed_adj : IsClosed {π : V → GraphArc D → ℝ | ∀ i j : V, D.Adj i j → π i = π j} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply i) (continuous_apply j)
  have heq : decentralizedOTFeasible D ρ0 ρInf πCap =
      {π | ∀ i, InCapBox πCap (π i)} ∩
        ({π | ∀ i, negDiv D (π i) i = netDemand ρ0 ρInf i} ∩
          {π | ∀ i j, D.Adj i j → π i = π j}) := by
    ext π; simp [decentralizedOTFeasible]
  rw [heq]
  exact hcomp_box.inter_right (hclosed_div.inter hclosed_adj)

theorem isClosed_decentralizedOTFeasibleUncap (D : Digraph V) [DecidableRel D.Adj]
    (ρ0 ρInf : V → ℝ) :
    IsClosed (decentralizedOTFeasibleUncap D ρ0 ρInf) := by
  have hclosed_box : IsClosed {π : V → GraphArc D → ℝ | ∀ i : V, InNonnegBox (π i)} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    change IsClosed {π : V → GraphArc D → ℝ | ∀ e : GraphArc D, 0 ≤ π i e}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun e ↦
      isClosed_le continuous_const ((continuous_apply e).comp (continuous_apply i))
  have hclosed_div : IsClosed
      {π : V → GraphArc D → ℝ | ∀ i : V, negDiv D (π i) i = netDemand ρ0 ρInf i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_eq ((continuous_negDiv D i).comp (continuous_apply i)) continuous_const
  have hclosed_adj : IsClosed {π : V → GraphArc D → ℝ | ∀ i j : V, D.Adj i j → π i = π j} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply i) (continuous_apply j)
  have heq : decentralizedOTFeasibleUncap D ρ0 ρInf =
      {π | ∀ i, InNonnegBox (π i)} ∩
        ({π | ∀ i, negDiv D (π i) i = netDemand ρ0 ρInf i} ∩
          {π | ∀ i j, D.Adj i j → π i = π j}) := by
    ext π; simp [decentralizedOTFeasibleUncap]
  rw [heq]
  exact hclosed_box.inter (hclosed_div.inter hclosed_adj)

theorem continuous_regDecentralizedObj (D : Digraph V) [DecidableRel D.Adj] (c : GraphArc D → ℝ)
    (γ : ℝ) :
    Continuous (regDecentralizedObj D c γ) := by
  unfold regDecentralizedObj localArcCost
  refine continuous_sum_finset fun i _ ↦ Continuous.add ?_ (by fun_prop)
  refine continuous_sum_finset fun e _ ↦ ?_
  have hc : Continuous (fun π : V → GraphArc D → ℝ ↦ c e * π i e) := by fun_prop
  split_ifs
  · exact hc
  · exact continuous_const

/-- Existence of an optimal solution to the capacitated quadratically regularized decentralized OT
problem under feasibility (`Assumption 1`), achieving `regWasserstein1`. -/
theorem exists_isRegDecentralizedOTOptimal {D : Digraph V} [DecidableRel D.Adj] {ρ0 ρInf : V → ℝ}
    {πCap : GraphArc D → ℝ} (c : GraphArc D → ℝ) (γ : ℝ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty) :
    ∃ πStar : V → GraphArc D → ℝ,
      IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ πStar ∧
        regDecentralizedObj D c γ πStar = regWasserstein1 D c ρ0 ρInf πCap γ := by
  obtain ⟨π₀, hπ₀⟩ := hFeas
  have hDecFeas : (decentralizedOTFeasible D ρ0 ρInf πCap).Nonempty :=
    ⟨fun _ ↦ π₀, ⟨fun _ ↦ hπ₀.1, fun i ↦ hπ₀.2 i, fun _ _ _ ↦ rfl⟩⟩
  obtain ⟨πStar, hmem, hmin⟩ := (isCompact_decentralizedOTFeasible D ρ0 ρInf πCap).exists_isMinOn
    hDecFeas (continuous_regDecentralizedObj D c γ).continuousOn
  refine ⟨πStar, ⟨hmem, fun π hπ ↦ hmin hπ⟩, ?_⟩
  rw [regWasserstein1_def]
  exact le_antisymm
    (le_csInf (hDecFeas.image _) (by rintro _ ⟨π, hπ, rfl⟩; exact hmin hπ))
    (csInf_le ⟨regDecentralizedObj D c γ πStar, by rintro _ ⟨π, hπ, rfl⟩; exact hmin hπ⟩
      ⟨πStar, hmem, rfl⟩)

/-- Existence of an optimal solution to the uncapacitated quadratically regularized decentralized OT
problem when $\gamma > 0$, $c \ge 0$, and the uncapacitated flow problem is feasible (`Remark 3.4`
for $\boldsymbol{\pi}^c = +\infty$). -/
theorem exists_isRegDecentralizedOTOptimalUncap {D : Digraph V} [DecidableRel D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {γ : ℝ} (hc : ∀ e : GraphArc D, 0 ≤ c e) (hγ : 0 < γ)
    (hFeas : (minCostFlowFeasibleUncap D ρ0 ρInf).Nonempty) :
    ∃ πStar : V → GraphArc D → ℝ,
      IsRegDecentralizedOTOptimalUncap D c ρ0 ρInf γ πStar := by
  obtain ⟨π₀, hπ₀⟩ := hFeas
  let y₀ : V → GraphArc D → ℝ := fun _ ↦ π₀
  have hy₀ : y₀ ∈ decentralizedOTFeasibleUncap D ρ0 ρInf :=
    ⟨fun _ ↦ hπ₀.1, fun i ↦ hπ₀.2 i, fun _ _ _ ↦ rfl⟩
  let M : ℝ := regDecentralizedObj D c γ y₀
  let B : ℝ := Real.sqrt (2 * max 0 M / γ)
  let S : Set (V → GraphArc D → ℝ) :=
    decentralizedOTFeasibleUncap D ρ0 ρInf ∩
      (Set.pi Set.univ fun _ : V ↦ Set.pi Set.univ fun _ : GraphArc D ↦ Icc 0 B)
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left
      (isClosed_decentralizedOTFeasibleUncap D ρ0 ρInf)
  have hy₀_mem : y₀ ∈ S := by
    refine ⟨hy₀, fun i _ e _ ↦ ⟨hπ₀.1 e, ?_⟩⟩
    have hsq_le : (π₀ e) ^ 2 ≤ 2 * max 0 M / γ := by
      have hterm : (γ / 2) * (π₀ e) ^ 2 ≤ M := by
        have hloc_nn : ∀ j : V, 0 ≤ localArcCost D c j π₀ := fun j ↦
          Finset.sum_nonneg fun e' _ ↦ by
            split_ifs
            · exact mul_nonneg (hc e') (hπ₀.1 e')
            · exact le_rfl
        have hsum_nn : ∀ j : V, 0 ≤ localArcCost D c j π₀ +
            (γ / 2) * ∑ e' : GraphArc D, (π₀ e') ^ 2 := fun j ↦
          add_nonneg (hloc_nn j) (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hle_i : localArcCost D c i π₀ + (γ / 2) * ∑ e' : GraphArc D, (π₀ e') ^ 2 ≤ M :=
          Finset.single_le_sum (fun j _ ↦ hsum_nn j) (Finset.mem_univ i)
        have hle_e : (π₀ e) ^ 2 ≤ ∑ e' : GraphArc D, (π₀ e') ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
        nlinarith [hloc_nn i]
      rw [le_div_iff₀ hγ]
      linarith [le_max_right (0 : ℝ) M]
    simpa [B, Real.sqrt_sq (hπ₀.1 e)] using Real.sqrt_le_sqrt hsq_le
  obtain ⟨πStar, hπStar_S, hπStar_min⟩ := hS_comp.exists_isMinOn ⟨y₀, hy₀_mem⟩
    (continuous_regDecentralizedObj D c γ).continuousOn
  refine ⟨πStar, hπStar_S.1, fun π hπ ↦ ?_⟩
  by_cases hleM : regDecentralizedObj D c γ π ≤ M
  · refine hπStar_min ⟨hπ, fun i _ e _ ↦ ⟨hπ.1 i e, ?_⟩⟩
    have hsq_le : (π i e) ^ 2 ≤ 2 * max 0 M / γ := by
      have hterm : (γ / 2) * (π i e) ^ 2 ≤ M := by
        have hloc_nn : ∀ j : V, 0 ≤ localArcCost D c j (π j) := fun j ↦
          Finset.sum_nonneg fun e' _ ↦ by
            split_ifs
            · exact mul_nonneg (hc e') (hπ.1 j e')
            · exact le_rfl
        have hsum_nn : ∀ j : V, 0 ≤ localArcCost D c j (π j) +
            (γ / 2) * ∑ e' : GraphArc D, (π j e') ^ 2 := fun j ↦
          add_nonneg (hloc_nn j) (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hle_i : localArcCost D c i (π i) + (γ / 2) * ∑ e' : GraphArc D, (π i e') ^ 2 ≤
            regDecentralizedObj D c γ π :=
          Finset.single_le_sum (fun j _ ↦ hsum_nn j) (Finset.mem_univ i)
        have hle_e : (π i e) ^ 2 ≤ ∑ e' : GraphArc D, (π i e') ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
        nlinarith [hloc_nn i]
      rw [le_div_iff₀ hγ]
      linarith [le_max_right (0 : ℝ) M]
    simpa [B, Real.sqrt_sq (hπ.1 i e)] using Real.sqrt_le_sqrt hsq_le
  · push Not at hleM
    exact (hπStar_min hy₀_mem).trans hleM.le

private lemma regDecentralizedObj_strict_midpoint {D : Digraph V} [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) {γ : ℝ} (hγ : 0 < γ) {π₁ π₂ : V → GraphArc D → ℝ} (hne : π₁ ≠ π₂) :
    regDecentralizedObj D c γ ((1 / 2 : ℝ) • (π₁ + π₂)) <
      (1 / 2 : ℝ) * regDecentralizedObj D c γ π₁ + (1 / 2 : ℝ) * regDecentralizedObj D c γ π₂ := by
  have hdiff : ((1 / 2 : ℝ) * regDecentralizedObj D c γ π₁ +
      (1 / 2 : ℝ) * regDecentralizedObj D c γ π₂) -
      regDecentralizedObj D c γ ((1 / 2 : ℝ) • (π₁ + π₂)) =
      (γ / 8) * ∑ i : V, ∑ e : GraphArc D, (π₁ i e - π₂ i e) ^ 2 := by
    simp only [regDecentralizedObj, localArcCost, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  have hex : ∃ i : V, ∃ e : GraphArc D, π₁ i e ≠ π₂ i e := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i ↦ funext fun e ↦ hall i e)
  obtain ⟨i₀, e₀, hne₀⟩ := hex
  have hsq_pos : 0 < ∑ i : V, ∑ e : GraphArc D, (π₁ i e - π₂ i e) ^ 2 := by
    have hle_i : ∑ e : GraphArc D, (π₁ i₀ e - π₂ i₀ e) ^ 2 ≤
        ∑ i : V, ∑ e : GraphArc D, (π₁ i e - π₂ i e) ^ 2 :=
      Finset.single_le_sum (f := fun i : V ↦ ∑ e : GraphArc D, (π₁ i e - π₂ i e) ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    have hle_e : (π₁ i₀ e₀ - π₂ i₀ e₀) ^ 2 ≤ ∑ e : GraphArc D, (π₁ i₀ e - π₂ i₀ e) ^ 2 :=
      Finset.single_le_sum (f := fun e : GraphArc D ↦ (π₁ i₀ e - π₂ i₀ e) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne₀)) (hle_e.trans hle_i)
  have hpos : 0 < (γ / 8) * ∑ i : V, ∑ e : GraphArc D, (π₁ i e - π₂ i e) ^ 2 := by positivity
  linarith

/-- Uniqueness of the optimal solution to the capacitated quadratically regularized decentralized
OT problem when $\gamma > 0$. -/
theorem subsingleton_isRegDecentralizedOTOptimal {D : Digraph V} [DecidableRel D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ : ℝ} (hγ : 0 < γ) :
    Set.Subsingleton {πStar | IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ πStar} := by
  intro π₁ h₁ π₂ h₂
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • (π₁ + π₂) ∈ decentralizedOTFeasible D ρ0 ρInf πCap := by
    simpa [smul_add] using
      convex_decentralizedOTFeasible D ρ0 ρInf πCap h₁.1 h₂.1 (by norm_num) (by norm_num)
        (by norm_num)
  have hlt := regDecentralizedObj_strict_midpoint c hγ hne
  have hle₁ := h₁.2 _ hmid_mem
  have hle₂ := h₂.2 _ hmid_mem
  linarith

/-- Uniqueness of the optimal solution to the uncapacitated quadratically regularized decentralized
OT problem when $\gamma > 0$. -/
theorem subsingleton_isRegDecentralizedOTOptimalUncap {D : Digraph V} [DecidableRel D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {γ : ℝ} (hγ : 0 < γ) :
    Set.Subsingleton {πStar | IsRegDecentralizedOTOptimalUncap D c ρ0 ρInf γ πStar} := by
  intro π₁ h₁ π₂ h₂
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • (π₁ + π₂) ∈ decentralizedOTFeasibleUncap D ρ0 ρInf := by
    simpa [smul_add] using
      convex_decentralizedOTFeasibleUncap D ρ0 ρInf h₁.1 h₂.1 (by norm_num) (by norm_num)
        (by norm_num)
  have hlt := regDecentralizedObj_strict_midpoint c hγ hne
  have hle₁ := h₁.2 _ hmid_mem
  have hle₂ := h₂.2 _ hmid_mem
  linarith

/-- Convergence of the regularized $1$-Wasserstein value $\mathcal{W}_1^\gamma(\boldsymbol{\rho}^0,
\boldsymbol{\rho}^\infty) \to \mathcal{W}_1(\boldsymbol{\rho}^0, \boldsymbol{\rho}^\infty)$ as
$\gamma \to 0^+$ on a strongly connected digraph (`Remark 2.3`, Eq. `(4)`). -/
theorem tendsto_regWasserstein1_nhdsGT_zero {D : Digraph V} [DecidableRel D.Adj]
    (hSC : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) (c : GraphArc D → ℝ) {ρ0 ρInf : V → ℝ}
    {πCap : GraphArc D → ℝ} (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty) :
    Tendsto (regWasserstein1 D c ρ0 ρInf πCap) (𝓝[>] 0) (𝓝 (wasserstein1 D c ρ0 ρInf πCap)) := by
  obtain ⟨πStar, hOpt, hW1⟩ := exists_isMinCostFlowOptimal c hFeas
  let C : ℝ := (1 / 2 : ℝ) * ∑ _ : V, ∑ e : GraphArc D, (πStar e) ^ 2
  have hDecStar : (fun _ : V ↦ πStar) ∈ decentralizedOTFeasible D ρ0 ρInf πCap :=
    (mem_decentralizedOTFeasible_iff_of_isStronglyConnected hSC).mpr ⟨πStar, hOpt.1, fun _ ↦ rfl⟩
  have hlow : ∀ᶠ γ : ℝ in 𝓝[>] 0,
      wasserstein1 D c ρ0 ρInf πCap ≤ regWasserstein1 D c ρ0 ρInf πCap γ := by
    refine mem_of_superset self_mem_nhdsWithin fun γ (hγ : γ ∈ Set.Ioi 0) ↦ ?_
    change wasserstein1 D c ρ0 ρInf πCap ≤ regWasserstein1 D c ρ0 ρInf πCap γ
    obtain ⟨πγ, hγOpt, hγVal⟩ := exists_isRegDecentralizedOTOptimal c γ hFeas
    obtain ⟨π₀, hπ₀, hconst⟩ :=
      (mem_decentralizedOTFeasible_iff_of_isStronglyConnected hSC).mp hγOpt.1
    rw [← hW1, ← hγVal]
    have hγ_pos : 0 < γ := hγ
    have hquad_nn : 0 ≤ ∑ i : V, (γ / 2) * ∑ e : GraphArc D, (πγ i e) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hobj_eq : regDecentralizedObj D c γ πγ =
        totalTransportCost D c π₀ + ∑ i : V, (γ / 2) * ∑ e : GraphArc D, (πγ i e) ^ 2 := by
      simp only [regDecentralizedObj, Finset.sum_add_distrib, hconst,
        sum_localArcCost_eq_totalTransportCost]
    linarith [hOpt.2 π₀ hπ₀]
  have hhigh : ∀ᶠ γ : ℝ in 𝓝[>] 0,
      regWasserstein1 D c ρ0 ρInf πCap γ ≤ wasserstein1 D c ρ0 ρInf πCap + γ * C := by
    refine mem_of_superset self_mem_nhdsWithin fun γ _ ↦ ?_
    change regWasserstein1 D c ρ0 ρInf πCap γ ≤ wasserstein1 D c ρ0 ρInf πCap + γ * C
    obtain ⟨πγ, hγOpt, hγVal⟩ := exists_isRegDecentralizedOTOptimal c γ hFeas
    rw [← hW1, ← hγVal]
    have hle := hγOpt.2 (fun _ ↦ πStar) hDecStar
    have hval : regDecentralizedObj D c γ (fun _ : V ↦ πStar) =
        totalTransportCost D c πStar + γ * C := by
      simp only [regDecentralizedObj, Finset.sum_add_distrib,
        sum_localArcCost_eq_totalTransportCost, C, ← Finset.mul_sum]
      ring
    linarith
  have hlim_up : Tendsto (fun γ : ℝ ↦ wasserstein1 D c ρ0 ρInf πCap + γ * C) (𝓝[>] 0)
      (𝓝 (wasserstein1 D c ρ0 ρInf πCap + (0 : ℝ) * C)) :=
    (tendsto_const_nhds (x := wasserstein1 D c ρ0 ρInf πCap)).add
      (continuousWithinAt_id.mul (tendsto_const_nhds (x := C)))
  rw [zero_mul, add_zero] at hlim_up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlow hhigh

end DecentralizedOT

section GeneralConsensus

variable {V : Type*} [Fintype V]

/-- Regularized decentralized objective for general local objectives $f_i$ (`Remark 3.5`,
`IEEE.tex` lines 897–899):
$\sum_{i \in V} \left(f_i(\boldsymbol{\pi}^i) + \frac{\gamma}{2}\|\boldsymbol{\pi}^i\|^2\right)$. -/
noncomputable def regConsensusObj (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (γ : ℝ) (π : V → GraphArc D → ℝ) : ℝ :=
  ∑ i : V, (f i (π i) + (γ / 2) * ∑ e : GraphArc D, (π i e) ^ 2)

/-- Definitional formula for `Papers.arxiv_2410_05509.regConsensusObj`. -/
theorem regConsensusObj_def (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (γ : ℝ) (π : V → GraphArc D → ℝ) :
    regConsensusObj D f γ π =
      ∑ i : V, (f i (π i) + (γ / 2) * ∑ e : GraphArc D, (π i e) ^ 2) := by
  delta regConsensusObj; rfl

variable [DecidableEq V]

/-- Optimal value of the regularized consensus problem for general local objectives $f_i$
over `decentralizedOTFeasible`. -/
noncomputable def regConsensusVal (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ : ℝ) : ℝ :=
  sInf (regConsensusObj D f γ '' decentralizedOTFeasible D ρ0 ρInf πCap)

/-- Definitional formula for `Papers.arxiv_2410_05509.regConsensusVal`. -/
theorem regConsensusVal_def (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ) (γ : ℝ) :
    regConsensusVal D f ρ0 ρInf πCap γ =
      sInf (regConsensusObj D f γ '' decentralizedOTFeasible D ρ0 ρInf πCap) := by
  delta regConsensusVal; rfl

/-- Optimality predicate for the regularized consensus problem with general local objectives
$f_i$ (`Remark 3.5`). -/
def IsRegConsensusOptimal (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ)
    (γ : ℝ) (πStar : V → GraphArc D → ℝ) : Prop :=
  πStar ∈ decentralizedOTFeasible D ρ0 ρInf πCap ∧
    ∀ π ∈ decentralizedOTFeasible D ρ0 ρInf πCap,
      regConsensusObj D f γ πStar ≤ regConsensusObj D f γ π

/-- Definitional formula for `Papers.arxiv_2410_05509.IsRegConsensusOptimal`. -/
theorem isRegConsensusOptimal_def (D : Digraph V) [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (ρ0 ρInf : V → ℝ) (πCap : GraphArc D → ℝ)
    (γ : ℝ) (πStar : V → GraphArc D → ℝ) :
    IsRegConsensusOptimal D f ρ0 ρInf πCap γ πStar =
      (πStar ∈ decentralizedOTFeasible D ρ0 ρInf πCap ∧
        ∀ π ∈ decentralizedOTFeasible D ρ0 ρInf πCap,
          regConsensusObj D f γ πStar ≤ regConsensusObj D f γ π) := by
  delta IsRegConsensusOptimal; rfl

@[grind =]
theorem isRegConsensusOptimal_iff {D : Digraph V} [DecidableRel D.Adj]
    {f : V → (GraphArc D → ℝ) → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ}
    {γ : ℝ} {πStar : V → GraphArc D → ℝ} :
    IsRegConsensusOptimal D f ρ0 ρInf πCap γ πStar ↔
      πStar ∈ decentralizedOTFeasible D ρ0 ρInf πCap ∧
        ∀ π ∈ decentralizedOTFeasible D ρ0 ρInf πCap,
          regConsensusObj D f γ πStar ≤ regConsensusObj D f γ π := by
  delta IsRegConsensusOptimal; rfl

/-- Existence of an optimal solution to the capacitated regularized consensus problem for
arbitrary convex local objectives $f_i$ under feasibility (`Assumption 1`). -/
theorem exists_isRegConsensusOptimal {D : Digraph V} [DecidableRel D.Adj]
    {f : V → (GraphArc D → ℝ) → ℝ} (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} (γ : ℝ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty) :
    ∃ πStar : V → GraphArc D → ℝ,
      IsRegConsensusOptimal D f ρ0 ρInf πCap γ πStar ∧
        regConsensusObj D f γ πStar = regConsensusVal D f ρ0 ρInf πCap γ := by
  obtain ⟨π₀, hπ₀⟩ := hFeas
  have hne : (decentralizedOTFeasible D ρ0 ρInf πCap).Nonempty :=
    ⟨fun _ ↦ π₀, fun _ ↦ hπ₀.1, fun _ ↦ hπ₀.2 _, fun _ _ _ ↦ rfl⟩
  have hcont_f : ∀ i : V, Continuous (f i) := fun i ↦ (hf i).locallyLipschitz.continuous
  have hcont : Continuous (regConsensusObj D f γ) := by
    unfold regConsensusObj
    refine continuous_sum_finset fun i _ ↦ ?_
    exact ((hcont_f i).comp (continuous_apply i)).add
      ((continuous_sum_finset fun e _ ↦
        ((continuous_apply e).comp (continuous_apply i)).pow 2).const_mul (γ / 2))
  obtain ⟨πStar, hmem, hmin⟩ :=
    (isCompact_decentralizedOTFeasible D ρ0 ρInf πCap).exists_isMinOn hne hcont.continuousOn
  refine ⟨πStar, ⟨hmem, fun π hπ ↦ hmin hπ⟩, ?_⟩
  rw [regConsensusVal_def]
  exact le_antisymm
    (le_csInf (hne.image _) (by rintro _ ⟨π, hπ, rfl⟩; exact hmin hπ))
    (csInf_le ⟨regConsensusObj D f γ πStar, by rintro _ ⟨π, hπ, rfl⟩; exact hmin hπ⟩
      ⟨πStar, hmem, rfl⟩)

/-- Uniqueness of the optimal consensus solution for convex local objectives $f_i$ when
$\gamma > 0$. -/
theorem subsingleton_isRegConsensusOptimal {D : Digraph V} [DecidableRel D.Adj]
    {f : V → (GraphArc D → ℝ) → ℝ} (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ : ℝ} (hγ : 0 < γ) :
    Set.Subsingleton {πStar | IsRegConsensusOptimal D f ρ0 ρInf πCap γ πStar} := by
  intro π₁ h₁ π₂ h₂
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • (π₁ + π₂) ∈ decentralizedOTFeasible D ρ0 ρInf πCap := by
    simpa [smul_add] using
      (convex_decentralizedOTFeasible D ρ0 ρInf πCap) h₁.1 h₂.1
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlt : regConsensusObj D f γ ((1 / 2 : ℝ) • (π₁ + π₂)) <
      (1 / 2 : ℝ) * regConsensusObj D f γ π₁ + (1 / 2 : ℝ) * regConsensusObj D f γ π₂ := by
    have hex : ∃ i e, π₁ i e ≠ π₂ i e := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i ↦ funext fun e ↦ hall i e)
    obtain ⟨i₀, e₀, hne₀⟩ := hex
    simp only [regConsensusObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hfi : f i (((1 / 2 : ℝ) • (π₁ + π₂)) i) ≤
          (1 / 2 : ℝ) * f i (π₁ i) + (1 / 2 : ℝ) * f i (π₂ i) := by
        have harg : ((1 / 2 : ℝ) • (π₁ + π₂)) i = (1 / 2 : ℝ) • π₁ i + (1 / 2 : ℝ) • π₂ i := by
          ext e; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        rw [harg]
        simpa [smul_eq_mul] using (hf i).2 (mem_univ _) (mem_univ _)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hq : (γ / 2) * ∑ e : GraphArc D, (((1 / 2 : ℝ) • (π₁ + π₂)) i e) ^ 2 ≤
          (1 / 2 : ℝ) * ((γ / 2) * ∑ e : GraphArc D, (π₁ i e) ^ 2) +
            (1 / 2 : ℝ) * ((γ / 2) * ∑ e : GraphArc D, (π₂ i e) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have hsq : 0 ≤ (γ / 8) * (π₁ i e - π₂ i e) ^ 2 := by positivity
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        linarith
      simp only [← Finset.mul_sum]
      linarith
    · have hfi : f i₀ (((1 / 2 : ℝ) • (π₁ + π₂)) i₀) ≤
          (1 / 2 : ℝ) * f i₀ (π₁ i₀) + (1 / 2 : ℝ) * f i₀ (π₂ i₀) := by
        have harg : ((1 / 2 : ℝ) • (π₁ + π₂)) i₀ =
            (1 / 2 : ℝ) • π₁ i₀ + (1 / 2 : ℝ) • π₂ i₀ := by
          ext e; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        rw [harg]
        simpa [smul_eq_mul] using (hf i₀).2 (mem_univ _) (mem_univ _)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hq : (γ / 2) * ∑ e : GraphArc D, (((1 / 2 : ℝ) • (π₁ + π₂)) i₀ e) ^ 2 <
          (1 / 2 : ℝ) * ((γ / 2) * ∑ e : GraphArc D, (π₁ i₀ e) ^ 2) +
            (1 / 2 : ℝ) * ((γ / 2) * ∑ e : GraphArc D, (π₂ i₀ e) ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
        · have hsq : 0 ≤ (γ / 8) * (π₁ i₀ e - π₂ i₀ e) ^ 2 := by positivity
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          linarith
        · have hsq : 0 < (γ / 8) * (π₁ i₀ e₀ - π₂ i₀ e₀) ^ 2 :=
            mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne₀))
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          linarith
      simp only [← Finset.mul_sum]
      linarith
  linarith [h₁.2 _ hmid_mem, h₂.2 _ hmid_mem]

end GeneralConsensus

/-! ### 4. Symmetrized Digraph Laplacian Kernel Characterization -/

section DigraphLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row formula for the Laplacian matrix of the orientation-forgetting simple graph
`D.toSimpleGraphInclusive`:
$(L x)_i = \sum_{j \in N^+(i) \cup N^-(i)} (x_i - x_j)$. -/
theorem lapMatrix_toSimpleGraphInclusive_mulVec_apply (D : Digraph V) [DecidableRel D.Adj]
    [DecidableRel D.toSimpleGraphInclusive.Adj] (x : V → ℝ) (i : V) :
    (D.toSimpleGraphInclusive.lapMatrix ℝ *ᵥ x) i =
      ∑ j ∈ undirNeighbors D i, (x i - x j) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j (hj_undir : j ∈ undirNeighbors D i) hj_not ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset, Digraph.toSimpleGraphInclusive] at hj
    exact (mem_undirNeighbors_iff D).mpr hj.2
  · rw [SimpleGraph.mem_neighborFinset, Digraph.toSimpleGraphInclusive] at hj_not
    by_cases hij : i = j
    · subst hij; simp
    · exfalso
      apply hj_not
      refine ⟨hij, ?_⟩
      by_cases hadj : D.Adj i j
      · exact Or.inl hadj
      · exact Or.inr (((mem_undirNeighbors_iff D).mp hj_undir).resolve_left hadj)

/-- On a strongly connected digraph (`@Quiver.IsStronglyConnected V ⟨D.AdjHom⟩`), the Laplacian
matrix of `D.toSimpleGraphInclusive` has kernel consisting solely of constant vectors:
$L x = 0 \iff \forall i, j \in V,\; x_i = x_j$. -/
theorem lapMatrix_toSimpleGraphInclusive_mulVec_eq_zero_iff (D : Digraph V)
    [DecidableRel D.toSimpleGraphInclusive.Adj] (hSC : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩)
    (x : V → ℝ) :
    D.toSimpleGraphInclusive.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ i j : V, x i = x j := by
  rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj]
  refine ⟨fun hadj i j ↦ forall_eq_of_isStronglyConnected_of_adj_eq hSC (fun u v huv ↦ ?_) i j,
    fun hconst i j _ ↦ hconst i j⟩
  by_cases huv_eq : u = v
  · subst huv_eq; rfl
  · exact hadj u v ⟨huv_eq, Or.inl huv⟩

end DigraphLaplacian

end Papers.arxiv_2410_05509
