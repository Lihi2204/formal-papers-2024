module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, Philipp Baumann, Olivier
   Goldschmidt, Yiqing Zhang, "A Fast and Effective Breakpoints Heuristic Algorithm for the
   Quadratic Knapsack Problem", arXiv:2408.12183v2, https://arxiv.org/abs/2408.12183v2, DOI:
   https://doi.org/10.1016/j.ejor.2024.12.019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Knapsack Problem: Core Graph Carrier, Objectives, and Relaxations

This module defines the directed-graph model of the Quadratic Knapsack Problem (`QKPInstance`),
its subset and binary objectives, feasibility and optimality predicates, Lagrangian relaxation,
weighted out-degrees, symmetric pairwise utilities for greedy updates, and concrete benchmark
instances on `Fin 3` and `Fin 4`.

## Main declarations

- `Papers.arxiv_2408_12183.QKPInstance`, `Papers.arxiv_2408_12183.QKPInstance.ofOriented`,
  `two_mul_pairUtilSum_ofOriented`: loopless directed graph QKP instances with
  nonnegative pairwise arc utilities, sign-unrestricted singleton utilities, nonnegative node costs,
  and undirected-to-oriented objective equivalence.
- `Papers.arxiv_2408_12183.pairUtilSum`, `Papers.arxiv_2408_12183.diagUtilSum`,
  `costSum`, `qkpObj`: set utilities `C(D₁, D₂)`, `U(S)`,
  `q(S)`, and quadratic objective `C(S, S) + U(S)`.
- `Papers.arxiv_2408_12183.IsQKPFeasible`, `Papers.arxiv_2408_12183.IsQKPOptimal`,
  `Papers.arxiv_2408_12183.qkpOptVal`: budget-constrained QKP feasibility, optimality, and optimal
  value `f(B)`.
- `Papers.arxiv_2408_12183.lagrangianObj`, `Papers.arxiv_2408_12183.lagrangianRelaxation`,
  `Papers.arxiv_2408_12183.relaxedQKPObj`, `Papers.arxiv_2408_12183.IsRelaxedQKPOpt`,
  `Papers.arxiv_2408_12183.relaxedQKPVal`: Lagrangian relaxation `L_B(λ)` and unbudgeted
  `λ`-QKP relaxation `g(λ)`.
- `Papers.arxiv_2408_12183.outWeightedDeg`, `Papers.arxiv_2408_12183.outWeightedDegSum`,
  `Papers.arxiv_2408_12183.weightedDeg`, `Papers.arxiv_2408_12183.nodeExcessWeight`,
  `symmPairUtil`, `outWeightedDegSum_eq_pairUtilSum_add_compl`,
  `Papers.arxiv_2408_12183.sum_weightedDeg_eq_two_mul_pairUtilSum`: weighted out-degree `d_i^+`,
  undirected weighted degree, `d^+(S) = C(S, S) + C(S, Sᶜ)`, node excess weights
  `w_i(λ) = d_i^+ + u_{ii} - λ q_i`, and exact marginal insertion/deletion formulas.
- `Papers.arxiv_2408_12183.indicatorVec`, `Papers.arxiv_2408_12183.supportFinset`,
  `Papers.arxiv_2408_12183.qkpBinaryObj`: bridges between subsets `Finset V` and binary vectors.
- `Papers.arxiv_2408_12183.erratumWitnessInst`, `Papers.arxiv_2408_12183.mixedSignInst`,
  `Papers.arxiv_2408_12183.sparseFinFourInst`: concrete intended-domain benchmark instances.

## Source correspondence

Corresponds to Section 1, Section 3 (`\label{sec:prelim}`, `\label{eqn:QKP}`,
`\label{eqn:lambda-QKP}`, `\label{eqn:C(S,S)}`), and the marginal utility formulas in
Section 4 and Section 7 of Hochbaum–Baumann–Goldschmidt–Zhang (`arXiv:2408.12183`).
-/

@[expose] public section

namespace Papers.arxiv_2408_12183

open Finset

/-! ### Core QKP instance carrier and undirected orientation constructor -/

section Carrier

/-- A directed-graph instance of the Quadratic Knapsack Problem on vertex type `V`: a loopless
digraph `(V, A)` with nonnegative pairwise arc utilities `pairUtil`, sign-unrestricted singleton
node utilities `diagUtil`, and nonnegative node costs `cost`. -/
@[ext]
structure QKPInstance (V : Type*) where
  /-- Directed loopless interaction graph `(V, A)`. -/
  graph : Digraph V
  /-- Self-loops `(i, i)` are absent from the graph. -/
  loopless : graph.IsLoopless
  /-- Pairwise utility `u_{ij}` associated with `(i, j)`. -/
  pairUtil : V → V → ℝ
  /-- Pairwise utilities are nonnegative. -/
  pairUtil_nonneg : ∀ i j, 0 ≤ pairUtil i j
  /-- Singleton utility `u_{ii}` (unrestricted in sign). -/
  diagUtil : V → ℝ
  /-- Node cost `q_i`. -/
  cost : V → ℝ
  /-- Node costs are nonnegative. -/
  cost_nonneg : ∀ i, 0 ≤ cost i

/-- Construct an oriented QKP instance from an undirected simple graph `G` and a linear order on `V`
by orienting every edge `{i, j}` from `i` to `j` with `i < j`. -/
def QKPInstance.ofOriented {V : Type*} (G : SimpleGraph V) [LinearOrder V]
    (u : V → V → ℝ) (hu : ∀ i j, 0 ≤ u i j) (diagUtil cost : V → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) : QKPInstance V where
  graph := ⟨fun i j ↦ G.Adj i j ∧ i < j⟩
  loopless := fun _ ⟨_, hlt⟩ ↦ lt_irrefl _ hlt
  pairUtil := u
  pairUtil_nonneg := hu
  diagUtil := diagUtil
  cost := cost
  cost_nonneg := hcost

@[simp, grind =]
lemma QKPInstance.ofOriented_adj {V : Type*} (G : SimpleGraph V) [LinearOrder V]
    (u : V → V → ℝ) (hu : ∀ i j, 0 ≤ u i j) (diagUtil cost : V → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (i j : V) :
    (QKPInstance.ofOriented G u hu diagUtil cost hcost).graph.Adj i j ↔ G.Adj i j ∧ i < j :=
  Iff.rfl

@[simp, grind =]
lemma QKPInstance.ofOriented_pairUtil {V : Type*} (G : SimpleGraph V) [LinearOrder V]
    (u : V → V → ℝ) (hu : ∀ i j, 0 ≤ u i j) (diagUtil cost : V → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (i j : V) :
    (QKPInstance.ofOriented G u hu diagUtil cost hcost).pairUtil i j = u i j :=
  rfl

@[simp, grind =]
lemma QKPInstance.ofOriented_diagUtil {V : Type*} (G : SimpleGraph V) [LinearOrder V]
    (u : V → V → ℝ) (hu : ∀ i j, 0 ≤ u i j) (diagUtil cost : V → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (i : V) :
    (QKPInstance.ofOriented G u hu diagUtil cost hcost).diagUtil i = diagUtil i :=
  rfl

@[simp, grind =]
lemma QKPInstance.ofOriented_cost {V : Type*} (G : SimpleGraph V) [LinearOrder V]
    (u : V → V → ℝ) (hu : ∀ i j, 0 ≤ u i j) (diagUtil cost : V → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (i : V) :
    (QKPInstance.ofOriented G u hu diagUtil cost hcost).cost i = cost i :=
  rfl

/-- The digraph constructed by `QKPInstance.ofOriented` is asymmetric (oriented). -/
theorem isOriented_ofOriented_graph {V : Type*} (G : SimpleGraph V) [LinearOrder V]
    (u : V → V → ℝ) (hu : ∀ i j, 0 ≤ u i j) (diagUtil cost : V → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) :
    (QKPInstance.ofOriented G u hu diagUtil cost hcost).graph.IsOriented :=
  fun _ _ ⟨_, hij⟩ ⟨_, hji⟩ ↦ lt_asymm hij hji

/-- The digraph constructed by `QKPInstance.ofOriented` is a `Digraph.IsOrientationOf G`. -/
theorem isOrientationOf_ofOriented_graph {V : Type*} (G : SimpleGraph V) [LinearOrder V]
    (u : V → V → ℝ) (hu : ∀ i j, 0 ≤ u i j) (diagUtil cost : V → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) :
    (QKPInstance.ofOriented G u hu diagUtil cost hcost).graph.IsOrientationOf G := by
  refine ⟨isOriented_ofOriented_graph G u hu diagUtil cost hcost, ?_⟩
  ext i j
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    QKPInstance.ofOriented_adj]
  refine ⟨fun ⟨_, hor⟩ ↦ hor.elim And.left fun ⟨hji, _⟩ ↦ hji.symm, fun hij ↦ ?_⟩
  refine ⟨hij.ne, ?_⟩
  rcases lt_or_gt_of_ne hij.ne with hlt | hgt
  · exact Or.inl ⟨hij, hlt⟩
  · exact Or.inr ⟨hij.symm, hgt⟩

end Carrier

/-! ### Set sums and the QKP objective -/

section SetFunctions

variable {V : Type*}

/-- Sum of pairwise utilities `C(D₁, D₂) = ∑_{i ∈ D₁, j ∈ D₂, (i, j) ∈ A} u_{ij}` of arcs
directed from `D₁` to `D₂`. -/
noncomputable def pairUtilSum (inst : QKPInstance V) (D₁ D₂ : Finset V) : ℝ := by
  classical
  exact ∑ i ∈ D₁, ∑ j ∈ D₂, if inst.graph.Adj i j then inst.pairUtil i j else 0

lemma pairUtilSum_def (inst : QKPInstance V) (D₁ D₂ : Finset V) :
    pairUtilSum inst D₁ D₂ =
      by classical exact ∑ i ∈ D₁, ∑ j ∈ D₂, if inst.graph.Adj i j then inst.pairUtil i j else 0 :=
  rfl

/-- Explicit decidable-adjacency evaluation of `pairUtilSum`. -/
theorem pairUtilSum_eq_sum (inst : QKPInstance V) [DecidableRel inst.graph.Adj]
    (D₁ D₂ : Finset V) :
    pairUtilSum inst D₁ D₂ =
      ∑ i ∈ D₁, ∑ j ∈ D₂, if inst.graph.Adj i j then inst.pairUtil i j else 0 := by
  rw [pairUtilSum_def]
  congr!

@[simp]
lemma pairUtilSum_empty_left (inst : QKPInstance V) (D₂ : Finset V) :
    pairUtilSum inst ∅ D₂ = 0 := by
  rw [pairUtilSum_def, sum_empty]

@[simp]
lemma pairUtilSum_empty_right (inst : QKPInstance V) (D₁ : Finset V) :
    pairUtilSum inst D₁ ∅ = 0 := by
  simp [pairUtilSum_def]

@[simp]
lemma pairUtilSum_singleton_self (inst : QKPInstance V) (i : V) :
    pairUtilSum inst {i} {i} = 0 := by
  classical
  simp [pairUtilSum_eq_sum, inst.loopless i]

/-- Pairwise utility sums are always nonnegative. -/
theorem pairUtilSum_nonneg (inst : QKPInstance V) (D₁ D₂ : Finset V) :
    0 ≤ pairUtilSum inst D₁ D₂ := by
  classical
  rw [pairUtilSum_eq_sum]
  refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact inst.pairUtil_nonneg i j
  · exact le_rfl

/-- Pairwise utility sums are monotone in both subset arguments. -/
theorem pairUtilSum_mono (inst : QKPInstance V) {D₁ D₁' D₂ D₂' : Finset V}
    (h₁ : D₁ ⊆ D₁') (h₂ : D₂ ⊆ D₂') :
    pairUtilSum inst D₁ D₂ ≤ pairUtilSum inst D₁' D₂' := by
  classical
  rw [pairUtilSum_eq_sum, pairUtilSum_eq_sum]
  have hf_nn : ∀ i j : V, 0 ≤ if inst.graph.Adj i j then inst.pairUtil i j else 0 := fun i j ↦ by
    split_ifs
    · exact inst.pairUtil_nonneg i j
    · exact le_rfl
  calc ∑ i ∈ D₁, ∑ j ∈ D₂, (if inst.graph.Adj i j then inst.pairUtil i j else 0)
      ≤ ∑ i ∈ D₁', ∑ j ∈ D₂, (if inst.graph.Adj i j then inst.pairUtil i j else 0) :=
        sum_le_sum_of_subset_of_nonneg h₁ fun i _ _ ↦ sum_nonneg fun j _ ↦ hf_nn i j
    _ ≤ ∑ i ∈ D₁', ∑ j ∈ D₂', (if inst.graph.Adj i j then inst.pairUtil i j else 0) :=
        sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg h₂ fun j _ _ ↦ hf_nn i j

/-- Sum of singleton utilities `U(S) = ∑_{i ∈ S} u_{ii}`. -/
def diagUtilSum (inst : QKPInstance V) (S : Finset V) : ℝ :=
  ∑ i ∈ S, inst.diagUtil i

lemma diagUtilSum_def (inst : QKPInstance V) (S : Finset V) :
    diagUtilSum inst S = ∑ i ∈ S, inst.diagUtil i := rfl

@[simp, grind =]
lemma diagUtilSum_empty (inst : QKPInstance V) : diagUtilSum inst ∅ = 0 := by
  rw [diagUtilSum_def, sum_empty]

@[simp]
lemma diagUtilSum_insert [DecidableEq V] (inst : QKPInstance V) {i : V} {S : Finset V}
    (hi : i ∉ S) :
    diagUtilSum inst (insert i S) = inst.diagUtil i + diagUtilSum inst S := by
  rw [diagUtilSum_def, diagUtilSum_def, sum_insert hi]

/-- Sum of node costs `q(S) = ∑_{i ∈ S} q_i`. -/
def costSum (inst : QKPInstance V) (S : Finset V) : ℝ :=
  ∑ i ∈ S, inst.cost i

lemma costSum_def (inst : QKPInstance V) (S : Finset V) :
    costSum inst S = ∑ i ∈ S, inst.cost i := rfl

@[simp, grind =]
lemma costSum_empty (inst : QKPInstance V) : costSum inst ∅ = 0 := by
  rw [costSum_def, sum_empty]

@[simp]
lemma costSum_insert [DecidableEq V] (inst : QKPInstance V) {i : V} {S : Finset V}
    (hi : i ∉ S) :
    costSum inst (insert i S) = inst.cost i + costSum inst S := by
  rw [costSum_def, costSum_def, sum_insert hi]

/-- Total node cost is nonnegative. -/
theorem costSum_nonneg (inst : QKPInstance V) (S : Finset V) : 0 ≤ costSum inst S :=
  sum_nonneg fun i _ ↦ inst.cost_nonneg i

/-- Total node cost is monotone under subset inclusion. -/
theorem costSum_mono (inst : QKPInstance V) {S T : Finset V} (h : S ⊆ T) :
    costSum inst S ≤ costSum inst T :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ inst.cost_nonneg i

/-- QKP objective `C(S, S) + U(S)` for a node subset `S`. -/
noncomputable def qkpObj (inst : QKPInstance V) (S : Finset V) : ℝ :=
  pairUtilSum inst S S + diagUtilSum inst S

lemma qkpObj_def (inst : QKPInstance V) (S : Finset V) :
    qkpObj inst S = pairUtilSum inst S S + diagUtilSum inst S := rfl

@[simp, grind =]
lemma qkpObj_empty (inst : QKPInstance V) : qkpObj inst ∅ = 0 := by
  rw [qkpObj_def, pairUtilSum_empty_left, diagUtilSum_empty, add_zero]

/-- For any simple graph `G` with symmetric pairwise utilities `u i j = u j i`, twice
`pairUtilSum` on the oriented QKP instance `QKPInstance.ofOriented G u ...` equals the
ordered-pair sum over undirected adjacencies `G.Adj i j` in `S`. -/
theorem two_mul_pairUtilSum_ofOriented (G : SimpleGraph V) [LinearOrder V]
    [DecidableRel G.Adj] (u : V → V → ℝ) (hu : ∀ i j, 0 ≤ u i j) (hu_symm : ∀ i j, u i j = u j i)
    (diagUtil cost : V → ℝ) (hcost : ∀ i, 0 ≤ cost i) (S : Finset V) :
    2 * pairUtilSum (QKPInstance.ofOriented G u hu diagUtil cost hcost) S S =
      ∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then u i j else 0 := by
  classical
  rw [pairUtilSum_eq_sum]
  have hswap : (∑ i ∈ S, ∑ j ∈ S,
      if (QKPInstance.ofOriented G u hu diagUtil cost hcost).graph.Adj i j then
        (QKPInstance.ofOriented G u hu diagUtil cost hcost).pairUtil i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, if G.Adj j i ∧ j < i then u i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hu_symm j i]
  have hsplit : ∀ i j : V,
      (if G.Adj i j ∧ i < j then u i j else 0) +
        (if G.Adj j i ∧ j < i then u i j else 0) =
      if G.Adj i j then u i j else 0 := fun i j ↦ by
    by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := hadj.symm
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hadj, hlt, hlt.not_gt]
      · exact absurd hadj (G.loopless.irrefl i)
      · simp [hadj, hadj', hgt, hgt.not_gt]
    · have hadj' : ¬G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  calc 2 * ∑ i ∈ S, ∑ j ∈ S,
        (if (QKPInstance.ofOriented G u hu diagUtil cost hcost).graph.Adj i j then
          (QKPInstance.ofOriented G u hu diagUtil cost hcost).pairUtil i j else 0)
      = (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j ∧ i < j then u i j else 0) +
          (∑ i ∈ S, ∑ j ∈ S, if G.Adj j i ∧ j < i then u i j else 0) := by
        rw [two_mul]
        congr 1
        simp
    _ = ∑ i ∈ S, ∑ j ∈ S,
          ((if G.Adj i j ∧ i < j then u i j else 0) +
            (if G.Adj j i ∧ j < i then u i j else 0)) := by
        simp_rw [← Finset.sum_add_distrib]
    _ = ∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then u i j else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j

end SetFunctions

/-! ### QKP feasibility, optimality, and Lagrangian / relaxed problems -/

section Optimization

variable {V : Type*}

/-- Feasibility predicate for QKP at budget `B`: total cost `q(S) ≤ B`. -/
def IsQKPFeasible (inst : QKPInstance V) (B : ℝ) (S : Finset V) : Prop :=
  costSum inst S ≤ B

lemma isQKPFeasible_def (inst : QKPInstance V) (B : ℝ) (S : Finset V) :
    IsQKPFeasible inst B S = (costSum inst S ≤ B) := rfl

@[simp, grind =]
lemma isQKPFeasible_iff (inst : QKPInstance V) (B : ℝ) (S : Finset V) :
    IsQKPFeasible inst B S ↔ costSum inst S ≤ B := Iff.rfl

/-- The empty subset is feasible for every nonnegative budget `0 ≤ B`. -/
theorem isQKPFeasible_empty {inst : QKPInstance V} {B : ℝ} (hB : 0 ≤ B) :
    IsQKPFeasible inst B ∅ := by
  simpa using hB

/-- Monotonicity of QKP feasibility in the budget `B`. -/
theorem IsQKPFeasible.mono_budget {inst : QKPInstance V} {B₁ B₂ : ℝ} {S : Finset V}
    (h : IsQKPFeasible inst B₁ S) (hB : B₁ ≤ B₂) : IsQKPFeasible inst B₂ S :=
  h.trans hB

/-- Optimality predicate for QKP at budget `B`: `S` is feasible and maximizes `qkpObj` over
all feasible subsets `T : Finset V`. -/
def IsQKPOptimal (inst : QKPInstance V) (B : ℝ) (S : Finset V) : Prop :=
  IsQKPFeasible inst B S ∧ ∀ T : Finset V, IsQKPFeasible inst B T → qkpObj inst T ≤ qkpObj inst S

lemma isQKPOptimal_def (inst : QKPInstance V) (B : ℝ) (S : Finset V) :
    IsQKPOptimal inst B S =
      (IsQKPFeasible inst B S ∧
        ∀ T : Finset V, IsQKPFeasible inst B T → qkpObj inst T ≤ qkpObj inst S) :=
  rfl

@[simp, grind =]
lemma isQKPOptimal_iff (inst : QKPInstance V) (B : ℝ) (S : Finset V) :
    IsQKPOptimal inst B S ↔
      IsQKPFeasible inst B S ∧
        ∀ T : Finset V, IsQKPFeasible inst B T → qkpObj inst T ≤ qkpObj inst S :=
  Iff.rfl

/-- Optimal objective value `f(B)` of QKP at budget `B`, defined as `sSup` over all feasible
subsets. Meaningful whenever `0 ≤ B` (so `∅` is feasible). -/
noncomputable def qkpOptVal (inst : QKPInstance V) (B : ℝ) : ℝ :=
  sSup (qkpObj inst '' {S : Finset V | IsQKPFeasible inst B S})

lemma qkpOptVal_def (inst : QKPInstance V) (B : ℝ) :
    qkpOptVal inst B = sSup (qkpObj inst '' {S : Finset V | IsQKPFeasible inst B S}) := rfl

/-- An upper bound on all feasible subsets bounds `qkpOptVal inst B` whenever `0 ≤ B`. -/
theorem qkpOptVal_le_of_forall (inst : QKPInstance V) {B M : ℝ} (hB : 0 ≤ B)
    (hM : ∀ S : Finset V, IsQKPFeasible inst B S → qkpObj inst S ≤ M) :
    qkpOptVal inst B ≤ M :=
  csSup_le ⟨0, ∅, isQKPFeasible_empty hB, qkpObj_empty inst⟩ fun _ ⟨S, hS, heq⟩ ↦
    heq ▸ hM S hS

section FiniteV

variable [Finite V]

/-- Every QKP with nonnegative budget `0 ≤ B` on a finite vertex set attains an optimal solution. -/
theorem exists_isQKPOptimal (inst : QKPInstance V) {B : ℝ} (hB : 0 ≤ B) :
    ∃ S : Finset V, IsQKPOptimal inst B S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let feas : Finset (Finset V) := univ.filter fun S ↦ IsQKPFeasible inst B S
  have hne : feas.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, isQKPFeasible_empty hB⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image feas (qkpObj inst) hne
  exact ⟨S, (mem_filter.mp hS).2, fun T hT ↦ hmax T (mem_filter.mpr ⟨mem_univ _, hT⟩)⟩

private lemma bddAbove_qkpObj_feasible (inst : QKPInstance V) (B : ℝ) :
    BddAbove (qkpObj inst '' {S : Finset V | IsQKPFeasible inst B S}) :=
  (Set.toFinite _).bddAbove

/-- Any feasible subset has QKP objective at most `qkpOptVal inst B`. -/
theorem qkpObj_le_qkpOptVal (inst : QKPInstance V) {B : ℝ} {S : Finset V}
    (hS : IsQKPFeasible inst B S) : qkpObj inst S ≤ qkpOptVal inst B :=
  le_csSup (bddAbove_qkpObj_feasible inst B) ⟨S, hS, rfl⟩

/-- Every QKP-optimal subset attains `qkpOptVal inst B`. -/
theorem IsQKPOptimal.qkpObj_eq_qkpOptVal {inst : QKPInstance V} {B : ℝ} {S : Finset V}
    (hS : IsQKPOptimal inst B S) : qkpObj inst S = qkpOptVal inst B := by
  refine le_antisymm (qkpObj_le_qkpOptVal inst hS.1) ?_
  exact csSup_le ⟨qkpObj inst S, S, hS.1, rfl⟩ fun _ ⟨T, hT, heq⟩ ↦ heq ▸ hS.2 T hT

/-- A subset is QKP-optimal at budget `B` iff it is feasible and attains `qkpOptVal inst B`. -/
theorem isQKPOptimal_iff_qkpObj_eq_qkpOptVal (inst : QKPInstance V) (B : ℝ) (S : Finset V) :
    IsQKPOptimal inst B S ↔ IsQKPFeasible inst B S ∧ qkpObj inst S = qkpOptVal inst B :=
  ⟨fun hS ↦ ⟨hS.1, hS.qkpObj_eq_qkpOptVal⟩,
    fun ⟨hS, heq⟩ ↦ ⟨hS, fun _ hT ↦ heq.symm ▸ qkpObj_le_qkpOptVal inst hT⟩⟩

/-- For any `0 ≤ B`, `0 ≤ qkpOptVal inst B`. -/
theorem qkpOptVal_nonneg (inst : QKPInstance V) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ qkpOptVal inst B := by
  simpa using qkpObj_le_qkpOptVal inst (isQKPFeasible_empty hB)

/-- Monotonicity of `qkpOptVal inst` in nonnegative budgets `B₁ ≤ B₂`. -/
theorem qkpOptVal_mono (inst : QKPInstance V) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hle : B₁ ≤ B₂) :
    qkpOptVal inst B₁ ≤ qkpOptVal inst B₂ :=
  qkpOptVal_le_of_forall inst hB₁ fun _ hS ↦ qkpObj_le_qkpOptVal inst (hS.mono_budget hle)

end FiniteV

/-- Lagrangian objective `qkpObj inst S + lam * (B - costSum inst S)` for fixed budget `B`
and multiplier `lam`. -/
noncomputable def lagrangianObj (inst : QKPInstance V) (B lam : ℝ) (S : Finset V) : ℝ :=
  qkpObj inst S + lam * (B - costSum inst S)

lemma lagrangianObj_def (inst : QKPInstance V) (B lam : ℝ) (S : Finset V) :
    lagrangianObj inst B lam S = qkpObj inst S + lam * (B - costSum inst S) := rfl

/-- Unbudgeted `λ`-QKP objective `C(S, S) + U(S) - λ q(S)`. -/
noncomputable def relaxedQKPObj (inst : QKPInstance V) (lam : ℝ) (S : Finset V) : ℝ :=
  qkpObj inst S - lam * costSum inst S

lemma relaxedQKPObj_def (inst : QKPInstance V) (lam : ℝ) (S : Finset V) :
    relaxedQKPObj inst lam S = qkpObj inst S - lam * costSum inst S := rfl

@[simp, grind =]
lemma relaxedQKPObj_empty (inst : QKPInstance V) (lam : ℝ) :
    relaxedQKPObj inst lam ∅ = 0 := by
  rw [relaxedQKPObj_def, qkpObj_empty, costSum_empty, mul_zero, sub_zero]

/-- Identity relating `lagrangianObj` and `relaxedQKPObj`: `L_B(λ; S) = g(λ; S) + λ B`. -/
theorem lagrangianObj_eq_relaxedQKPObj_add (inst : QKPInstance V) (B lam : ℝ) (S : Finset V) :
    lagrangianObj inst B lam S = relaxedQKPObj inst lam S + lam * B := by
  rw [lagrangianObj_def, relaxedQKPObj_def]
  ring

/-- Lagrangian relaxation value `L_B(λ) = max_{S ⊆ V} (qkpObj S + λ (B - q(S)))`. -/
noncomputable def lagrangianRelaxation (inst : QKPInstance V) (B lam : ℝ) : ℝ :=
  sSup (Set.range (lagrangianObj inst B lam))

lemma lagrangianRelaxation_def (inst : QKPInstance V) (B lam : ℝ) :
    lagrangianRelaxation inst B lam = sSup (Set.range (lagrangianObj inst B lam)) := rfl

/-- Predicate asserting that `S` maximizes `relaxedQKPObj inst lam` over all subsets of `V`. -/
def IsRelaxedQKPOpt (inst : QKPInstance V) (lam : ℝ) (S : Finset V) : Prop :=
  ∀ T : Finset V, relaxedQKPObj inst lam T ≤ relaxedQKPObj inst lam S

lemma isRelaxedQKPOpt_def (inst : QKPInstance V) (lam : ℝ) (S : Finset V) :
    IsRelaxedQKPOpt inst lam S =
      (∀ T : Finset V, relaxedQKPObj inst lam T ≤ relaxedQKPObj inst lam S) := rfl

@[simp, grind =]
lemma isRelaxedQKPOpt_iff (inst : QKPInstance V) (lam : ℝ) (S : Finset V) :
    IsRelaxedQKPOpt inst lam S ↔
      ∀ T : Finset V, relaxedQKPObj inst lam T ≤ relaxedQKPObj inst lam S := Iff.rfl

/-- Optimal value `g(λ)` of the unbudgeted `λ`-QKP relaxation. -/
noncomputable def relaxedQKPVal (inst : QKPInstance V) (lam : ℝ) : ℝ :=
  sSup (Set.range (relaxedQKPObj inst lam))

lemma relaxedQKPVal_def (inst : QKPInstance V) (lam : ℝ) :
    relaxedQKPVal inst lam = sSup (Set.range (relaxedQKPObj inst lam)) := rfl

section FiniteRelaxed

variable [Finite V]

/-- For every multiplier `λ`, `relaxedQKPObj inst λ` attains a global maximum on `Finset V`. -/
theorem exists_isRelaxedQKPOpt (inst : QKPInstance V) (lam : ℝ) :
    ∃ S : Finset V, IsRelaxedQKPOpt inst lam S := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, -, hmax⟩ := exists_max_image (univ : Finset (Finset V)) (relaxedQKPObj inst lam)
    ⟨∅, mem_univ _⟩
  exact ⟨S, fun T ↦ hmax T (mem_univ T)⟩

private lemma bddAbove_range_relaxedQKPObj (inst : QKPInstance V) (lam : ℝ) :
    BddAbove (Set.range (relaxedQKPObj inst lam)) :=
  (Set.toFinite _).bddAbove

private lemma bddAbove_range_lagrangianObj (inst : QKPInstance V) (B lam : ℝ) :
    BddAbove (Set.range (lagrangianObj inst B lam)) :=
  (Set.toFinite _).bddAbove

/-- Any subset `S` has `relaxedQKPObj inst lam S ≤ relaxedQKPVal inst lam`. -/
theorem relaxedQKPObj_le_relaxedQKPVal (inst : QKPInstance V) (lam : ℝ) (S : Finset V) :
    relaxedQKPObj inst lam S ≤ relaxedQKPVal inst lam :=
  le_csSup (bddAbove_range_relaxedQKPObj inst lam) ⟨S, rfl⟩

/-- `0 ≤ relaxedQKPVal inst lam` since `∅` achieves objective `0`. -/
theorem relaxedQKPVal_nonneg (inst : QKPInstance V) (lam : ℝ) :
    0 ≤ relaxedQKPVal inst lam := by
  simpa using relaxedQKPObj_le_relaxedQKPVal inst lam ∅

/-- Every `λ`-QKP maximizer attains `relaxedQKPVal inst lam`. -/
theorem IsRelaxedQKPOpt.relaxedQKPObj_eq_relaxedQKPVal {inst : QKPInstance V} {lam : ℝ}
    {S : Finset V} (hS : IsRelaxedQKPOpt inst lam S) :
    relaxedQKPObj inst lam S = relaxedQKPVal inst lam := by
  refine le_antisymm (relaxedQKPObj_le_relaxedQKPVal inst lam S) ?_
  exact csSup_le ⟨relaxedQKPObj inst lam S, S, rfl⟩ fun _ ⟨T, hT⟩ ↦ hT ▸ hS T

/-- A subset maximizes `relaxedQKPObj inst lam` iff its value equals `relaxedQKPVal inst lam`. -/
theorem isRelaxedQKPOpt_iff_relaxedQKPObj_eq_relaxedQKPVal (inst : QKPInstance V) (lam : ℝ)
    (S : Finset V) :
    IsRelaxedQKPOpt inst lam S ↔ relaxedQKPObj inst lam S = relaxedQKPVal inst lam :=
  ⟨IsRelaxedQKPOpt.relaxedQKPObj_eq_relaxedQKPVal,
    fun heq T ↦ heq.symm ▸ relaxedQKPObj_le_relaxedQKPVal inst lam T⟩

/-- Identity `L_B(λ) = g(λ) + λ B`. -/
theorem lagrangianRelaxation_eq_relaxedQKPVal_add (inst : QKPInstance V) (B lam : ℝ) :
    lagrangianRelaxation inst B lam = relaxedQKPVal inst lam + lam * B := by
  obtain ⟨S, hS⟩ := exists_isRelaxedQKPOpt inst lam
  have hS_lag : ∀ T : Finset V, lagrangianObj inst B lam T ≤ lagrangianObj inst B lam S := by
    intro T
    rw [lagrangianObj_eq_relaxedQKPObj_add, lagrangianObj_eq_relaxedQKPObj_add]
    exact add_le_add_left (hS T) _
  have hl : lagrangianRelaxation inst B lam = lagrangianObj inst B lam S := by
    refine le_antisymm ?_ (le_csSup (bddAbove_range_lagrangianObj inst B lam) ⟨S, rfl⟩)
    exact csSup_le ⟨lagrangianObj inst B lam S, S, rfl⟩ fun _ ⟨T, hT⟩ ↦ hT ▸ hS_lag T
  rw [hl, lagrangianObj_eq_relaxedQKPObj_add, hS.relaxedQKPObj_eq_relaxedQKPVal]

/-- Any subset `S` has `lagrangianObj inst B lam S ≤ lagrangianRelaxation inst B lam`. -/
theorem lagrangianObj_le_lagrangianRelaxation (inst : QKPInstance V) (B lam : ℝ) (S : Finset V) :
    lagrangianObj inst B lam S ≤ lagrangianRelaxation inst B lam :=
  le_csSup (bddAbove_range_lagrangianObj inst B lam) ⟨S, rfl⟩

end FiniteRelaxed

end Optimization

/-! ### Weighted out-degrees, excess weights, and marginal utilities -/

section DegreesAndMarginals

variable {V : Type*}

/-- Weighted out-degree `d_i^+ = ∑_{j : (i, j) ∈ A} u_{ij}` of node `i`. -/
noncomputable def outWeightedDeg [Fintype V] (inst : QKPInstance V) (i : V) : ℝ := by
  classical exact ∑ j : V, if inst.graph.Adj i j then inst.pairUtil i j else 0

lemma outWeightedDeg_def [Fintype V] (inst : QKPInstance V) (i : V) :
    outWeightedDeg inst i =
      by classical exact ∑ j : V, if inst.graph.Adj i j then inst.pairUtil i j else 0 := rfl

/-- Explicit decidable-adjacency evaluation of `outWeightedDeg`. -/
theorem outWeightedDeg_eq_sum [Fintype V] (inst : QKPInstance V) [DecidableRel inst.graph.Adj]
    (i : V) :
    outWeightedDeg inst i = ∑ j : V, if inst.graph.Adj i j then inst.pairUtil i j else 0 := by
  rw [outWeightedDeg_def]
  congr!

/-- Weighted out-degrees are nonnegative. -/
theorem outWeightedDeg_nonneg [Fintype V] (inst : QKPInstance V) (i : V) :
    0 ≤ outWeightedDeg inst i := by
  classical
  rw [outWeightedDeg_eq_sum]
  refine sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact inst.pairUtil_nonneg i j
  · exact le_rfl

/-- Total weighted out-degree `d^+(S) = ∑_{i ∈ S} d_i^+` of a node subset `S`. -/
noncomputable def outWeightedDegSum [Fintype V] (inst : QKPInstance V) (S : Finset V) : ℝ :=
  ∑ i ∈ S, outWeightedDeg inst i

lemma outWeightedDegSum_def [Fintype V] (inst : QKPInstance V) (S : Finset V) :
    outWeightedDegSum inst S = ∑ i ∈ S, outWeightedDeg inst i := rfl

/-- Out-degree cut decomposition `d^+(S) = C(S, S) + C(S, Sᶜ)` for every `S : Finset V`. -/
theorem outWeightedDegSum_eq_pairUtilSum_add_compl [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) (S : Finset V) :
    outWeightedDegSum inst S = pairUtilSum inst S S + pairUtilSum inst S Sᶜ := by
  classical
  rw [outWeightedDegSum_def, pairUtilSum_eq_sum, pairUtilSum_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [outWeightedDeg_eq_sum, sum_add_sum_compl S]

/-- Node excess weight `w_i(λ) = d_i^+ + u_{ii} - λ q_i` in the `s`-excess formulation. -/
noncomputable def nodeExcessWeight [Fintype V] (inst : QKPInstance V) (lam : ℝ) (i : V) : ℝ :=
  outWeightedDeg inst i + inst.diagUtil i - lam * inst.cost i

lemma nodeExcessWeight_def [Fintype V] (inst : QKPInstance V) (lam : ℝ) (i : V) :
    nodeExcessWeight inst lam i =
      outWeightedDeg inst i + inst.diagUtil i - lam * inst.cost i := rfl

/-- Antitonicity of node excess weights in `λ`: if `λ₁ ≤ λ₂`, then `w_i(λ₂) ≤ w_i(λ₁)`. -/
theorem nodeExcessWeight_anti [Fintype V] (inst : QKPInstance V) {lam₁ lam₂ : ℝ}
    (hle : lam₁ ≤ lam₂) (i : V) :
    nodeExcessWeight inst lam₂ i ≤ nodeExcessWeight inst lam₁ i := by
  rw [nodeExcessWeight_def, nodeExcessWeight_def]
  have hmul : lam₁ * inst.cost i ≤ lam₂ * inst.cost i :=
    mul_le_mul_of_nonneg_right hle (inst.cost_nonneg i)
  linarith

/-- Symmetric pairwise interaction utility between `i` and `j`:
`u_{ij}` (if `(i, j) ∈ A`) `+ u_{ji}` (if `(j, i) ∈ A`). For oriented digraphs `(i, j)` and
`(j, i)` are mutually exclusive, reducing to the single undirected weight between `{i, j}`. -/
noncomputable def symmPairUtil (inst : QKPInstance V) (i j : V) : ℝ := by
  classical
  exact (if inst.graph.Adj i j then inst.pairUtil i j else 0) +
    (if inst.graph.Adj j i then inst.pairUtil j i else 0)

lemma symmPairUtil_def (inst : QKPInstance V) (i j : V) :
    symmPairUtil inst i j =
      by
        classical
        exact (if inst.graph.Adj i j then inst.pairUtil i j else 0) +
          (if inst.graph.Adj j i then inst.pairUtil j i else 0) :=
  rfl

/-- Explicit decidable-adjacency evaluation of `symmPairUtil`. -/
theorem symmPairUtil_eq_ite (inst : QKPInstance V) [DecidableRel inst.graph.Adj] (i j : V) :
    symmPairUtil inst i j =
      (if inst.graph.Adj i j then inst.pairUtil i j else 0) +
        (if inst.graph.Adj j i then inst.pairUtil j i else 0) := by
  rw [symmPairUtil_def]
  congr!

/-- Symmetry of `symmPairUtil inst i j`. -/
theorem symmPairUtil_comm (inst : QKPInstance V) (i j : V) :
    symmPairUtil inst i j = symmPairUtil inst j i := by
  classical
  rw [symmPairUtil_eq_ite, symmPairUtil_eq_ite, add_comm]

/-- Nonnegativity of `symmPairUtil inst i j`. -/
theorem symmPairUtil_nonneg (inst : QKPInstance V) (i j : V) :
    0 ≤ symmPairUtil inst i j := by
  classical
  rw [symmPairUtil_eq_ite]
  refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact inst.pairUtil_nonneg _ _ | exact le_rfl

/-- Diagonal vanishing of `symmPairUtil` from `inst.loopless`. -/
@[simp]
theorem symmPairUtil_self (inst : QKPInstance V) (i : V) :
    symmPairUtil inst i i = 0 := by
  classical
  simp [symmPairUtil_eq_ite, inst.loopless i]

/-- On an oriented QKP instance (`graph.IsOriented`), `symmPairUtil` equals the single arc
utility in whichever direction exists, and `0` otherwise. -/
theorem symmPairUtil_of_isOriented (inst : QKPInstance V) [DecidableRel inst.graph.Adj]
    (hor : inst.graph.IsOriented) (i j : V) :
    symmPairUtil inst i j =
      if inst.graph.Adj i j then inst.pairUtil i j
      else if inst.graph.Adj j i then inst.pairUtil j i else 0 := by
  rw [symmPairUtil_eq_ite]
  by_cases hij : inst.graph.Adj i j
  · have hji : ¬inst.graph.Adj j i := hor hij
    simp [hij, hji]
  · by_cases hji : inst.graph.Adj j i <;> simp [hij, hji]

/-- Undirected weighted degree `∑ j, symmPairUtil inst i j` of node `i`, summing the pairwise
utilities of all arcs incident to `i` in either direction. -/
noncomputable def weightedDeg [Fintype V] (inst : QKPInstance V) (i : V) : ℝ :=
  ∑ j : V, symmPairUtil inst i j

lemma weightedDeg_def [Fintype V] (inst : QKPInstance V) (i : V) :
    weightedDeg inst i = ∑ j : V, symmPairUtil inst i j := rfl

/-- Weighted degrees are nonnegative. -/
theorem weightedDeg_nonneg [Fintype V] (inst : QKPInstance V) (i : V) :
    0 ≤ weightedDeg inst i :=
  Finset.sum_nonneg fun j _ ↦ symmPairUtil_nonneg inst i j

/-- Outgoing weighted degree `outWeightedDeg inst i` never exceeds undirected
`weightedDeg inst i`. -/
theorem outWeightedDeg_le_weightedDeg [Fintype V] (inst : QKPInstance V) (i : V) :
    outWeightedDeg inst i ≤ weightedDeg inst i := by
  classical
  rw [outWeightedDeg_eq_sum, weightedDeg_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [symmPairUtil_eq_ite]
  refine le_add_of_nonneg_right ?_
  split_ifs
  · exact inst.pairUtil_nonneg j i
  · exact le_rfl

/-- Handshaking identity: summing `weightedDeg inst i` over all vertices equals twice the total
pairwise utility `pairUtilSum inst univ univ`. -/
theorem sum_weightedDeg_eq_two_mul_pairUtilSum [Fintype V] (inst : QKPInstance V) :
    ∑ i : V, weightedDeg inst i = 2 * pairUtilSum inst Finset.univ Finset.univ := by
  classical
  simp_rw [weightedDeg_def, symmPairUtil_eq_ite, Finset.sum_add_distrib]
  rw [pairUtilSum_eq_sum, Finset.sum_comm (f := fun i j ↦
    if inst.graph.Adj j i then inst.pairUtil j i else 0)]
  ring

/-- Exact change in `pairUtilSum inst S S` upon inserting a fresh vertex `i ∉ S`. -/
theorem pairUtilSum_insert [DecidableEq V] (inst : QKPInstance V) {i : V} {S : Finset V}
    (hi : i ∉ S) :
    pairUtilSum inst (insert i S) (insert i S) =
      pairUtilSum inst S S + ∑ j ∈ S, symmPairUtil inst i j := by
  classical
  simp only [pairUtilSum_eq_sum, symmPairUtil_eq_ite]
  rw [sum_insert hi]
  simp_rw [sum_insert hi, sum_add_distrib]
  have hself : (if inst.graph.Adj i i then inst.pairUtil i i else 0) = 0 := by
    simp [inst.loopless i]
  rw [hself, zero_add]
  have hswap : (∑ j ∈ S, if inst.graph.Adj j i then inst.pairUtil j i else 0) =
      ∑ j ∈ S, if inst.graph.Adj j i then inst.pairUtil j i else 0 := rfl
  rw [hswap]
  ring

/-- Exact change in `qkpObj inst S` upon inserting a fresh vertex `i ∉ S`. -/
theorem qkpObj_insert [DecidableEq V] (inst : QKPInstance V) {i : V} {S : Finset V}
    (hi : i ∉ S) :
    qkpObj inst (insert i S) =
      qkpObj inst S + inst.diagUtil i + ∑ j ∈ S, symmPairUtil inst i j := by
  rw [qkpObj_def, qkpObj_def, pairUtilSum_insert inst hi, diagUtilSum_insert inst hi]
  ring

/-- Exact change in `qkpObj inst S` upon removing a vertex `i ∈ S`. -/
theorem qkpObj_erase [DecidableEq V] (inst : QKPInstance V) {i : V} {S : Finset V}
    (hi : i ∈ S) :
    qkpObj inst (S.erase i) =
      qkpObj inst S - (inst.diagUtil i + ∑ j ∈ S.erase i, symmPairUtil inst i j) := by
  have hins := qkpObj_insert inst (notMem_erase i S)
  rw [insert_erase hi] at hins
  linarith

/-- Deleting `i` from `S` leaves the sum of `symmPairUtil inst i j` unchanged because
`symmPairUtil inst i i = 0`. -/
theorem sum_symmPairUtil_erase [DecidableEq V] (inst : QKPInstance V) (i : V) (S : Finset V) :
    ∑ j ∈ S.erase i, symmPairUtil inst i j = ∑ j ∈ S, symmPairUtil inst i j := by
  by_cases hi : i ∈ S
  · have h := add_sum_erase S (fun j ↦ symmPairUtil inst i j) hi
    rw [symmPairUtil_self, zero_add] at h
    exact h
  · rw [erase_eq_of_notMem hi]

/-- Exact change in `relaxedQKPObj inst lam S` upon inserting a fresh vertex `i ∉ S`. -/
theorem relaxedQKPObj_insert [DecidableEq V] (inst : QKPInstance V) (lam : ℝ) {i : V}
    {S : Finset V} (hi : i ∉ S) :
    relaxedQKPObj inst lam (insert i S) =
      relaxedQKPObj inst lam S +
        (inst.diagUtil i + ∑ j ∈ S, symmPairUtil inst i j - lam * inst.cost i) := by
  rw [relaxedQKPObj_def, relaxedQKPObj_def, qkpObj_insert inst hi, costSum_insert inst hi]
  ring

/-- Exact change in `relaxedQKPObj inst lam S` upon removing a vertex `i ∈ S`. -/
theorem relaxedQKPObj_erase [DecidableEq V] (inst : QKPInstance V) (lam : ℝ) {i : V}
    {S : Finset V} (hi : i ∈ S) :
    relaxedQKPObj inst lam (S.erase i) =
      relaxedQKPObj inst lam S -
        (inst.diagUtil i + ∑ j ∈ S.erase i, symmPairUtil inst i j - lam * inst.cost i) := by
  have hins := relaxedQKPObj_insert inst lam (notMem_erase i S)
  rw [insert_erase hi] at hins
  linarith

end DegreesAndMarginals

/-! ### Binary-vector bridges -/

section BinaryBridge

variable {V : Type*}

/-- Characteristic binary vector `1` on `S` and `0` outside `S`. -/
noncomputable def indicatorVec [DecidableEq V] (S : Finset V) (i : V) : ℝ :=
  if i ∈ S then 1 else 0

lemma indicatorVec_def [DecidableEq V] (S : Finset V) (i : V) :
    indicatorVec S i = if i ∈ S then 1 else 0 := rfl

@[simp, grind =]
lemma indicatorVec_of_mem [DecidableEq V] {S : Finset V} {i : V} (hi : i ∈ S) :
    indicatorVec S i = 1 := by
  simp [indicatorVec_def, hi]

@[simp, grind =]
lemma indicatorVec_of_notMem [DecidableEq V] {S : Finset V} {i : V} (hi : i ∉ S) :
    indicatorVec S i = 0 := by
  simp [indicatorVec_def, hi]

/-- Predicate asserting that `x : α → ℝ` is `{0, 1}`-valued. -/
def IsBinaryVec {α : Type*} (x : α → ℝ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

/-- Every `indicatorVec S` is binary (`IsBinaryVec`). -/
theorem isBinaryVec_indicatorVec [DecidableEq V] (S : Finset V) :
    IsBinaryVec (indicatorVec S) := fun i ↦ by
  by_cases hi : i ∈ S
  · exact Or.inr (indicatorVec_of_mem hi)
  · exact Or.inl (indicatorVec_of_notMem hi)

/-- Support subset `{i ∈ univ | x i = 1}` of a binary vector `x : V → ℝ`. -/
noncomputable def supportFinset [Fintype V] (x : V → ℝ) : Finset V := by
  classical exact univ.filter fun i ↦ x i = 1

lemma supportFinset_def [Fintype V] (x : V → ℝ) :
    supportFinset x = by classical exact univ.filter fun i ↦ x i = 1 := rfl

@[simp, grind =]
lemma mem_supportFinset_iff [Fintype V] {x : V → ℝ} {i : V} :
    i ∈ supportFinset x ↔ x i = 1 := by
  classical simp [supportFinset_def]

@[simp]
lemma supportFinset_indicatorVec [Fintype V] [DecidableEq V] (S : Finset V) :
    supportFinset (indicatorVec S) = S := by
  ext i
  rw [mem_supportFinset_iff]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi]

/-- Recover a binary vector `x` as `indicatorVec (supportFinset x)`. -/
theorem indicatorVec_supportFinset [Fintype V] [DecidableEq V] {x : V → ℝ}
    (hx : IsBinaryVec x) :
    indicatorVec (supportFinset x) = x := by
  ext i
  rcases hx i with h0 | h1
  · have hnot : i ∉ supportFinset x := fun hm ↦
      zero_ne_one (h0.symm.trans (mem_supportFinset_iff.mp hm))
    rw [indicatorVec_of_notMem hnot, h0]
  · rw [indicatorVec_of_mem (mem_supportFinset_iff.mpr h1), h1]

/-- Quadratic binary objective `∑_{(i, j) ∈ A} u_{ij} x_i x_j + ∑_{i ∈ V} u_{ii} x_i` on
vectors `x : V → ℝ`. -/
noncomputable def qkpBinaryObj [Fintype V] (inst : QKPInstance V) (x : V → ℝ) : ℝ := by
  classical
  exact (∑ i : V, ∑ j : V, if inst.graph.Adj i j then inst.pairUtil i j * x i * x j else 0) +
    ∑ i : V, inst.diagUtil i * x i

lemma qkpBinaryObj_def [Fintype V] (inst : QKPInstance V) (x : V → ℝ) :
    qkpBinaryObj inst x =
      by
        classical
        exact (∑ i : V, ∑ j : V,
            if inst.graph.Adj i j then inst.pairUtil i j * x i * x j else 0) +
          ∑ i : V, inst.diagUtil i * x i :=
  rfl

/-- Evaluating `qkpBinaryObj` on `indicatorVec S` recovers `qkpObj inst S`. -/
@[simp]
theorem qkpBinaryObj_indicatorVec [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (S : Finset V) :
    qkpBinaryObj inst (indicatorVec S) = qkpObj inst S := by
  classical
  rw [qkpBinaryObj_def, qkpObj_def, pairUtilSum_eq_sum, diagUtilSum_def]
  congr 1
  · rw [← sum_filter_add_sum_filter_not univ (fun i ↦ i ∈ S)]
    have hzero_i : ∑ i ∈ univ.filter (fun i ↦ i ∉ S),
        ∑ j : V, (if inst.graph.Adj i j then
          inst.pairUtil i j * indicatorVec S i * indicatorVec S j else 0) = 0 :=
      sum_eq_zero fun i hi ↦ sum_eq_zero fun j _ ↦ by
        simp [(mem_filter.mp hi).2]
    rw [hzero_i, add_zero]
    have hfilt : univ.filter (fun i ↦ i ∈ S) = S := by ext i; simp
    rw [hfilt]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← sum_filter_add_sum_filter_not univ (fun j ↦ j ∈ S)]
    have hzero_j : ∑ j ∈ univ.filter (fun j ↦ j ∉ S),
        (if inst.graph.Adj i j then
          inst.pairUtil i j * indicatorVec S i * indicatorVec S j else 0) = 0 :=
      sum_eq_zero fun j hj ↦ by simp [(mem_filter.mp hj).2]
    rw [hzero_j, add_zero, hfilt]
    refine sum_congr rfl fun j hj ↦ ?_
    simp [hi, hj]
  · rw [← sum_filter_add_sum_filter_not univ (fun i ↦ i ∈ S)]
    have hzero : ∑ i ∈ univ.filter (fun i ↦ i ∉ S), inst.diagUtil i * indicatorVec S i = 0 :=
      sum_eq_zero fun i hi ↦ by simp [(mem_filter.mp hi).2]
    rw [hzero, add_zero]
    have hfilt : univ.filter (fun i ↦ i ∈ S) = S := by ext i; simp
    rw [hfilt]
    refine sum_congr rfl fun i hi ↦ by simp [hi]

/-- Cost pairing `∑ i, q_i * indicatorVec S i` equals `costSum inst S`. -/
@[simp]
theorem sum_cost_mul_indicatorVec [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (S : Finset V) :
    (∑ i : V, inst.cost i * indicatorVec S i) = costSum inst S := by
  rw [costSum_def, ← sum_filter_add_sum_filter_not univ (fun i ↦ i ∈ S)]
  have hzero : ∑ i ∈ univ.filter (fun i ↦ i ∉ S), inst.cost i * indicatorVec S i = 0 :=
    sum_eq_zero fun i hi ↦ by simp [(mem_filter.mp hi).2]
  rw [hzero, add_zero]
  have hfilt : univ.filter (fun i ↦ i ∈ S) = S := by ext i; simp
  rw [hfilt]
  exact sum_congr rfl fun i hi ↦ by simp [hi]

/-- Evaluating `qkpBinaryObj` on any binary vector `x` recovers `qkpObj inst (supportFinset x)`. -/
theorem qkpBinaryObj_of_isBinaryVec [Fintype V] (inst : QKPInstance V) {x : V → ℝ}
    (hx : IsBinaryVec x) :
    qkpBinaryObj inst x = qkpObj inst (supportFinset x) := by
  classical
  conv_lhs => rw [← indicatorVec_supportFinset hx]
  exact qkpBinaryObj_indicatorVec inst (supportFinset x)

/-- Cost pairing on any binary vector `x` equals `costSum inst (supportFinset x)`. -/
theorem sum_cost_mul_of_isBinaryVec [Fintype V] (inst : QKPInstance V) {x : V → ℝ}
    (hx : IsBinaryVec x) :
    (∑ i : V, inst.cost i * x i) = costSum inst (supportFinset x) := by
  classical
  conv_lhs => rw [← indicatorVec_supportFinset hx]
  exact sum_cost_mul_indicatorVec inst (supportFinset x)

end BinaryBridge

/-! ### Concrete intended-domain instances and sanity benchmarks -/

section ConcreteInstances

/-- Oriented complete graph on `Fin 3` with unit arc weights `u_{ij} = 1`, unit singletons
`u_{ii} = 1`, and unit costs `q_i = 1`. Used as a concrete witness in source discrepancies
analysis. -/
def erratumWitnessInst : QKPInstance (Fin 3) :=
  QKPInstance.ofOriented ⊤ (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one)

lemma erratumWitnessInst_def :
    erratumWitnessInst = QKPInstance.ofOriented ⊤ (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one) := rfl

@[simp, grind =]
lemma erratumWitnessInst_adj (i j : Fin 3) :
    erratumWitnessInst.graph.Adj i j ↔ i < j := by
  simp only [erratumWitnessInst_def, QKPInstance.ofOriented_adj, SimpleGraph.top_adj, ne_eq]
  exact ⟨And.right, fun h ↦ ⟨ne_of_lt h, h⟩⟩

@[simp, grind =]
lemma erratumWitnessInst_pairUtil (i j : Fin 3) :
    erratumWitnessInst.pairUtil i j = 1 := rfl

@[simp, grind =]
lemma erratumWitnessInst_diagUtil (i : Fin 3) :
    erratumWitnessInst.diagUtil i = 1 := rfl

@[simp, grind =]
lemma erratumWitnessInst_cost (i : Fin 3) :
    erratumWitnessInst.cost i = 1 := rfl

/-- Directed mixed-sign 3-node benchmark instance: oriented `K_3` with arc utilities
`u_{01} = 1, u_{02} = 4, u_{12} = 1`, mixed-sign singleton utilities `u_{00} = 3, u_{11} = -1,
u_{22} = 0`, and positive costs `q = (1, 1, 2)`. Realizes all `4 = n + 1` nested breakpoints
`∅ ⊂ {0} ⊂ {0, 2} ⊂ {0, 1, 2}`. -/
def mixedSignInst : QKPInstance (Fin 3) :=
  QKPInstance.ofOriented ⊤
    (fun i j ↦ match i, j with
      | 0, 1 => 1
      | 0, 2 => 4
      | 1, 2 => 1
      | _, _ => 0)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun i ↦ match i with | 0 => 3 | 1 => -1 | 2 => 0)
    (fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 2)
    (fun i ↦ by fin_cases i <;> norm_num)

lemma mixedSignInst_def :
    mixedSignInst =
      QKPInstance.ofOriented ⊤
        (fun i j ↦ match i, j with
          | 0, 1 => 1
          | 0, 2 => 4
          | 1, 2 => 1
          | _, _ => 0)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
        (fun i ↦ match i with | 0 => 3 | 1 => -1 | 2 => 0)
        (fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 2)
        (fun i ↦ by fin_cases i <;> norm_num) := rfl

@[simp, grind =]
lemma mixedSignInst_adj (i j : Fin 3) :
    mixedSignInst.graph.Adj i j ↔ i < j := by
  simp only [mixedSignInst_def, QKPInstance.ofOriented_adj, SimpleGraph.top_adj, ne_eq]
  exact ⟨And.right, fun h ↦ ⟨ne_of_lt h, h⟩⟩

@[simp, grind =]
lemma mixedSignInst_pairUtil (i j : Fin 3) :
    mixedSignInst.pairUtil i j =
      match i, j with
      | 0, 1 => 1
      | 0, 2 => 4
      | 1, 2 => 1
      | _, _ => 0 := rfl

@[simp, grind =]
lemma mixedSignInst_diagUtil (i : Fin 3) :
    mixedSignInst.diagUtil i = match i with | 0 => 3 | 1 => -1 | 2 => 0 := rfl

@[simp, grind =]
lemma mixedSignInst_cost (i : Fin 3) :
    mixedSignInst.cost i = match i with | 0 => 1 | 1 => 1 | 2 => 2 := rfl

/-- Disconnected 4-node sparse QKP instance consisting of two isolated pairs `(0, 1)` (utility `6`)
and `(2, 3)` (utility `4`), zero singleton utilities (`u_{ii} = 0`), and costs `(1, 1, 2, 2)`. -/
def sparseFinFourInst : QKPInstance (Fin 4) :=
  QKPInstance.ofOriented
    (SimpleGraph.fromRel fun i j : Fin 4 ↦ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3))
    (fun i j ↦ match i, j with
      | 0, 1 => 6
      | 2, 3 => 4
      | _, _ => 0)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun _ ↦ 0)
    (fun i ↦ if (i : ℕ) < 2 then 1 else 2)
    (fun i ↦ by fin_cases i <;> norm_num)

lemma sparseFinFourInst_def :
    sparseFinFourInst =
      QKPInstance.ofOriented
        (SimpleGraph.fromRel fun i j : Fin 4 ↦ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3))
        (fun i j ↦ match i, j with
          | 0, 1 => 6
          | 2, 3 => 4
          | _, _ => 0)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
        (fun _ ↦ 0)
        (fun i ↦ if (i : ℕ) < 2 then 1 else 2)
        (fun i ↦ by fin_cases i <;> norm_num) := rfl

@[simp, grind =]
lemma sparseFinFourInst_adj (i j : Fin 4) :
    sparseFinFourInst.graph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) := by
  simp only [sparseFinFourInst_def, QKPInstance.ofOriented_adj, SimpleGraph.fromRel_adj, ne_eq]
  constructor
  · rintro ⟨⟨_, h | h⟩, hlt⟩
    · exact h
    · exfalso
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hlt <;> decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨⟨by decide, ?_⟩, by decide⟩
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)

@[simp, grind =]
lemma sparseFinFourInst_pairUtil (i j : Fin 4) :
    sparseFinFourInst.pairUtil i j =
      match i, j with
      | 0, 1 => 6
      | 2, 3 => 4
      | _, _ => 0 := rfl

@[simp, grind =]
lemma sparseFinFourInst_diagUtil (i : Fin 4) :
    sparseFinFourInst.diagUtil i = 0 := rfl

@[simp, grind =]
lemma sparseFinFourInst_cost (i : Fin 4) :
    sparseFinFourInst.cost i = if (i : ℕ) < 2 then 1 else 2 := rfl

private lemma erratumWitnessInst_pairUtilSum (S : Finset (Fin 3)) :
    pairUtilSum erratumWitnessInst S S =
      ∑ i ∈ S, ∑ j ∈ S, if i < j then (1 : ℝ) else 0 := by
  classical
  rw [pairUtilSum_eq_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by simp

/-- Sanity evaluation of `erratumWitnessInst`: total cost equals cardinality `S.card`,
and full set `Finset.univ` achieves `qkpObj erratumWitnessInst Finset.univ = 6`. -/
theorem erratumWitnessInst_sanity :
    (∀ S : Finset (Fin 3), costSum erratumWitnessInst S = (S.card : ℝ)) ∧
      qkpObj erratumWitnessInst Finset.univ = 6 := by
  refine ⟨fun S ↦ ?_, ?_⟩
  · simp [costSum_def]
  · rw [qkpObj_def, erratumWitnessInst_pairUtilSum, diagUtilSum_def]
    simp only [erratumWitnessInst_diagUtil, Fin.sum_univ_three, Fin.isValue]
    norm_num

/-- Sanity evaluation of `mixedSignInst` and `sparseFinFourInst` confirming positive, negative,
zero singletons and disconnected-component quadratic objectives. -/
theorem mixedSign_and_sparseFinFour_sanity :
    qkpObj mixedSignInst {0} = 3 ∧
      qkpObj mixedSignInst {0, 2} = 7 ∧
      qkpObj mixedSignInst Finset.univ = 8 ∧
      qkpObj sparseFinFourInst {0, 1} = 6 ∧
      qkpObj sparseFinFourInst {2, 3} = 4 ∧
      qkpObj sparseFinFourInst Finset.univ = 10 := by
  classical
  have h1 : pairUtilSum mixedSignInst {0} {0} = 0 := pairUtilSum_singleton_self _ 0
  have h02 : pairUtilSum mixedSignInst {0, 2} {0, 2} = 4 := by
    rw [pairUtilSum_eq_sum, Finset.sum_pair (by decide)]
    simp
  have hu3 : pairUtilSum mixedSignInst Finset.univ Finset.univ = 6 := by
    rw [pairUtilSum_eq_sum, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, mixedSignInst_adj, mixedSignInst_pairUtil]
    norm_num
  have h01 : pairUtilSum sparseFinFourInst {0, 1} {0, 1} = 6 := by
    rw [pairUtilSum_eq_sum, Finset.sum_pair (by decide)]
    simp
  have h23 : pairUtilSum sparseFinFourInst {2, 3} {2, 3} = 4 := by
    rw [pairUtilSum_eq_sum, Finset.sum_pair (by decide)]
    simp
  have hu4 : pairUtilSum sparseFinFourInst Finset.univ Finset.univ = 10 := by
    rw [pairUtilSum_eq_sum, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, sparseFinFourInst_adj, sparseFinFourInst_pairUtil]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qkpObj_def, h1, zero_add, diagUtilSum_def]
    simp
  · rw [qkpObj_def, h02, diagUtilSum_def, Finset.sum_pair (by decide)]
    simp only [mixedSignInst_diagUtil]
    norm_num
  · rw [qkpObj_def, hu3, diagUtilSum_def, Fin.sum_univ_three]
    simp only [mixedSignInst_diagUtil]
    norm_num
  · rw [qkpObj_def, h01, diagUtilSum_def, Finset.sum_pair (by decide)]
    simp
  · rw [qkpObj_def, h23, diagUtilSum_def, Finset.sum_pair (by decide)]
    simp
  · rw [qkpObj_def, hu4, diagUtilSum_def, Fin.sum_univ_four]
    simp

end ConcreteInstances

end Papers.arxiv_2408_12183
