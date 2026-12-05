module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rayan Harfouche, Giovanni Piccioli, and Lenka Zdeborová, "Integer Traffic Assignment Problem:
Algorithms and Insights on Random Graphs", arXiv:2405.10763 (v1), https://arxiv.org/abs/2405.10763,
DOI 10.1103/PhysRevE.111.014316 (Physical Review E 111.1, 2025: 014316). Original paper copyright
(c) 2024 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import Mathlib.Algebra.BigOperators.Field

/-!
# Core Definitions for ITAP and TAP

This module formalizes the foundational mathematical objects and identities of the Integer Traffic
Assignment Problem (ITAP) and its continuous relaxation, the Traffic Assignment Problem (TAP), from
Sections 1.2 and 1.3 of Harfouche, Piccioli, and Zdeborová (`arXiv:2405.10763v1`):

- Simple-path edge indicators (`pathEdgeIndicator`), edge-set injectivity of simple paths
  (`path_edges_toFinset_injective`), configuration edge flows (`configEdgeFlow`), congestion
  energy (`energy`), leave-one-out flows (`leaveOneOutFlow`), marginal energy (`marginalEnergy`),
  and the leave-one-out energy decomposition (`energy_decomp`, `energy_update_sub`).
- Joint Gibbs measure (`gibbsWeight`, `gibbsPartition`, `gibbsProb`, `walkGibbsProb`), uniform
  behavior at zero inverse temperature (`gibbsProb_zero_beta_uniform`), conditional single-path
  Gibbs distribution (`condGibbsWeight`, `condGibbsPartition`, `condGibbsProb`), and conditional
  factorization (`gibbsProb_eq_marginal_mul_condGibbsProb`).
- Origin-destination demand matrices (`demandMatrixOfOD`), continuous and integer path flows
  (`TapPathFlow`, `ItapPathFlow`), correspondence between `M`-tuple simple-path configurations and
  integer path flows (`itapPathFlowOfConfig`, `exists_config_of_itapPathFlow`), positive-flow path
  support counts (`supportPathCount`, `itapSupportPathCount`, `itapSupportPathCount_le_demand`,
  `exists_tapPathFlow_supportPathCount_eq_card`), convexity of TAP feasible edge flows
  (`isTapFeasibleEdgeFlow_convex`), local and global optimality (`IsTapLocalMin`, `IsTapGlobalMin`,
  `IsItapGlobalMin`, `isTapGlobalMin_itap_le`), and an explicit non-degenerate witness on `C_4`
  (`c4TapWitness`).

## Main declarations

- `Papers.arxiv_2405_10763.pathEdgeIndicator`
- `Papers.arxiv_2405_10763.path_edges_toFinset_injective`
- `Papers.arxiv_2405_10763.configEdgeFlow`
- `Papers.arxiv_2405_10763.energy`
- `Papers.arxiv_2405_10763.leaveOneOutFlow`
- `Papers.arxiv_2405_10763.marginalEnergy`
- `Papers.arxiv_2405_10763.energy_decomp`
- `Papers.arxiv_2405_10763.energy_update_sub`
- `Papers.arxiv_2405_10763.gibbsWeight`
- `Papers.arxiv_2405_10763.gibbsPartition`
- `Papers.arxiv_2405_10763.gibbsProb`
- `Papers.arxiv_2405_10763.walkGibbsProb`
- `Papers.arxiv_2405_10763.condGibbsWeight`
- `Papers.arxiv_2405_10763.condGibbsPartition`
- `Papers.arxiv_2405_10763.condGibbsProb`
- `Papers.arxiv_2405_10763.gibbsProb_eq_marginal_mul_condGibbsProb`
- `Papers.arxiv_2405_10763.demandMatrixOfOD`
- `Papers.arxiv_2405_10763.TapPathFlow`
- `Papers.arxiv_2405_10763.ItapPathFlow`
- `Papers.arxiv_2405_10763.itapPathFlowOfConfig`
- `Papers.arxiv_2405_10763.exists_config_of_itapPathFlow`
- `Papers.arxiv_2405_10763.IsTapFeasibleEdgeFlow`
- `Papers.arxiv_2405_10763.supportPathCount`
- `Papers.arxiv_2405_10763.itapSupportPathCount`
- `Papers.arxiv_2405_10763.IsTapLocalMin`
- `Papers.arxiv_2405_10763.IsTapGlobalMin`
- `Papers.arxiv_2405_10763.IsItapGlobalMin`
- `Papers.arxiv_2405_10763.isTapFeasibleEdgeFlow_convex`
- `Papers.arxiv_2405_10763.c4TapWitness`

## Source correspondence

From `main.tex` (`arXiv:2405.10763v1`, Sections 1.2–1.3):
- `\eqref{eq:energy}`: `Papers.arxiv_2405_10763.energy`,
  `Papers.arxiv_2405_10763.configEdgeFlow`
- `\eqref{eq:gibbs_measure}`: `Papers.arxiv_2405_10763.gibbsWeight`,
  `Papers.arxiv_2405_10763.gibbsPartition`, `Papers.arxiv_2405_10763.gibbsProb`,
  `Papers.arxiv_2405_10763.walkGibbsProb`,
  `Papers.arxiv_2405_10763.gibbsProb_zero_beta_uniform`
- `\eqref{eq:energy_decomp}`: `Papers.arxiv_2405_10763.leaveOneOutFlow`,
  `Papers.arxiv_2405_10763.marginalEnergy`, `Papers.arxiv_2405_10763.energy_decomp`,
  `Papers.arxiv_2405_10763.energy_update_sub`
- `\eqref{eq:conditional_gibbs}`: `Papers.arxiv_2405_10763.condGibbsWeight`,
  `Papers.arxiv_2405_10763.condGibbsPartition`, `Papers.arxiv_2405_10763.condGibbsProb`,
  `Papers.arxiv_2405_10763.gibbsProb_eq_marginal_mul_condGibbsProb`
- `\eqref{eq:TAP_ITAP_formal}`: `Papers.arxiv_2405_10763.demandMatrixOfOD`,
  `Papers.arxiv_2405_10763.TapPathFlow`, `Papers.arxiv_2405_10763.ItapPathFlow`,
  `Papers.arxiv_2405_10763.itapPathFlowOfConfig`,
  `Papers.arxiv_2405_10763.exists_config_of_itapPathFlow`,
  `Papers.arxiv_2405_10763.supportPathCount`,
  `Papers.arxiv_2405_10763.itapSupportPathCount`,
  `Papers.arxiv_2405_10763.itapSupportPathCount_le_demand`,
  `Papers.arxiv_2405_10763.exists_tapPathFlow_supportPathCount_eq_card`
- `\label{def:tap_local_min}`: `Papers.arxiv_2405_10763.IsTapFeasibleEdgeFlow`,
  `Papers.arxiv_2405_10763.IsTapLocalMin`, `Papers.arxiv_2405_10763.IsTapGlobalMin`,
  `Papers.arxiv_2405_10763.IsItapGlobalMin`,
  `Papers.arxiv_2405_10763.isTapGlobalMin_itap_le`,
  `Papers.arxiv_2405_10763.isTapFeasibleEdgeFlow_convex`

## Formalization Notes

None.
-/

@[expose] public section

open Finset

/-! ### Path edge indicators and distinctness of simple paths by edge sets -/

/-- Edge indicator `1_{e ∈ p}` of a simple path `p` from `u` to `v` in `G` on an undirected
edge `e : Sym2 V`, equal to `1` if `e` lies in `(p : G.Walk u v).edges` and `0` otherwise. -/
noncomputable def Papers.arxiv_2405_10763.pathEdgeIndicator
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Path u v) (e : Sym2 V) : ℝ := by
  classical exact if e ∈ (p : G.Walk u v).edges then 1 else 0

open Papers.arxiv_2405_10763

theorem Papers.arxiv_2405_10763.pathEdgeIndicator_def
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Path u v) (e : Sym2 V) :
    pathEdgeIndicator p e = by
      classical exact if e ∈ (p : G.Walk u v).edges then 1 else 0 := rfl

theorem Papers.arxiv_2405_10763.pathEdgeIndicator_eq_ite
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Path u v) (e : Sym2 V)
    [Decidable (e ∈ (p : G.Walk u v).edges)] :
    pathEdgeIndicator p e = if e ∈ (p : G.Walk u v).edges then 1 else 0 := by
  rw [pathEdgeIndicator_def]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
theorem Papers.arxiv_2405_10763.pathEdgeIndicator_of_mem
    {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Path u v} {e : Sym2 V}
    (he : e ∈ (p : G.Walk u v).edges) :
    pathEdgeIndicator p e = 1 := by
  rw [pathEdgeIndicator_def]
  simp [he]

@[simp]
theorem Papers.arxiv_2405_10763.pathEdgeIndicator_of_notMem
    {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Path u v} {e : Sym2 V}
    (he : e ∉ (p : G.Walk u v).edges) :
    pathEdgeIndicator p e = 0 := by
  rw [pathEdgeIndicator_def]
  simp [he]

theorem Papers.arxiv_2405_10763.pathEdgeIndicator_nonneg
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Path u v) (e : Sym2 V) :
    0 ≤ pathEdgeIndicator p e := by
  rw [pathEdgeIndicator_def]
  split_ifs <;> norm_num

theorem Papers.arxiv_2405_10763.pathEdgeIndicator_le_one
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Path u v) (e : Sym2 V) :
    pathEdgeIndicator p e ≤ 1 := by
  rw [pathEdgeIndicator_def]
  split_ifs <;> norm_num

theorem Papers.arxiv_2405_10763.pathEdgeIndicator_eq_zero_of_notMem_edgeFinset
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (p : G.Path u v) {e : Sym2 V} (he : e ∉ G.edgeFinset) :
    pathEdgeIndicator p e = 0 := by
  refine pathEdgeIndicator_of_notMem fun hmem ↦ he ?_
  exact G.mem_edgeFinset.mpr (SimpleGraph.Walk.edges_subset_edgeSet _ hmem)

theorem Papers.arxiv_2405_10763.sum_pathEdgeIndicator_eq_length
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (p : G.Path u v) :
    ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e = ((p : G.Walk u v).length : ℝ) := by
  classical
  have hfilter :
      G.edgeFinset.filter (fun e ↦ e ∈ (p : G.Walk u v).edges) =
        (p : G.Walk u v).edges.toFinset := by
    ext e
    simp only [Finset.mem_filter, G.mem_edgeFinset, List.mem_toFinset, and_iff_right_iff_imp]
    exact fun hmem ↦ SimpleGraph.Walk.edges_subset_edgeSet _ hmem
  calc
    ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e
      = ∑ e ∈ G.edgeFinset, if e ∈ (p : G.Walk u v).edges then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ pathEdgeIndicator_eq_ite p e
    _ = ((G.edgeFinset.filter (fun e ↦ e ∈ (p : G.Walk u v).edges)).card : ℝ) := by
          simp [Finset.sum_boole]
    _ = (((p : G.Walk u v).edges.toFinset).card : ℝ) := by rw [hfilter]
    _ = ((p : G.Walk u v).edges.length : ℝ) := by
          rw [List.toFinset_card_of_nodup p.isTrail.edges_nodup]
    _ = ((p : G.Walk u v).length : ℝ) := by rw [SimpleGraph.Walk.length_edges]

private lemma Papers.arxiv_2405_10763.walk_eq_of_isPath_of_edges_toFinset_eq
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (h : p.edges.toFinset = q.edges.toFinset) : p = q := by
  induction p with
  | @nil u =>
    cases q with
    | nil => rfl
    | @cons _ v' _ hadj q' =>
      have hmem : s(u, v') ∈ (SimpleGraph.Walk.cons hadj q').edges.toFinset := by simp
      rw [← h] at hmem
      simp at hmem
  | @cons u w v hadj p' ih =>
    have hp' : p'.IsPath := hp.of_cons
    have hu_notMem_p' : u ∉ p'.support := (SimpleGraph.Walk.cons_isPath_iff hadj p').mp hp |>.2
    cases q with
    | nil =>
      have hmem : s(u, w) ∈ (SimpleGraph.Walk.cons hadj p').edges.toFinset := by simp
      rw [h] at hmem
      simp at hmem
    | @cons _ w' _ hadj_q q' =>
      have hq' : q'.IsPath := hq.of_cons
      have hu_notMem_q' : u ∉ q'.support :=
        (SimpleGraph.Walk.cons_isPath_iff hadj_q q').mp hq |>.2
      have hmem_q : s(u, w) ∈ (SimpleGraph.Walk.cons hadj_q q').edges := by
        rw [← List.mem_toFinset, ← h, List.mem_toFinset]
        simp
      rcases List.mem_cons.mp hmem_q with heq | hmem_q'
      · have hw_eq : w = w' := by
          rcases Sym2.eq_iff.mp heq with ⟨_, hww'⟩ | ⟨huw', _⟩
          · exact hww'
          · exact False.elim (hadj_q.ne huw')
        subst hw_eq
        have hnot_p' : s(u, w) ∉ p'.edges.toFinset := by
          rw [List.mem_toFinset]
          exact fun hm ↦ hu_notMem_p' (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hm)
        have hnot_q' : s(u, w) ∉ q'.edges.toFinset := by
          rw [List.mem_toFinset]
          exact fun hm ↦ hu_notMem_q' (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hm)
        have hsub : p'.edges.toFinset = q'.edges.toFinset := by
          have h1 : insert s(u, w) p'.edges.toFinset = insert s(u, w) q'.edges.toFinset := by
            simpa using h
          have h2 := congrArg (fun s ↦ s.erase s(u, w)) h1
          simpa [Finset.erase_insert hnot_p', Finset.erase_insert hnot_q'] using h2
        rw [ih hp' hq' hsub]
      · exact False.elim (hu_notMem_q' (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem_q'))

/-- Two simple paths in `G` with the same endpoints and the same edge finset are equal. -/
theorem Papers.arxiv_2405_10763.path_edges_toFinset_injective
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V} :
    Function.Injective (fun p : G.Path u v ↦ (p : G.Walk u v).edges.toFinset) := by
  intro p q h
  exact Subtype.ext (walk_eq_of_isPath_of_edges_toFinset_eq p.isPath q.isPath h)

/-- Two simple paths in `G` with the same endpoints and equal edge indicators on all edges are
equal. -/
theorem Papers.arxiv_2405_10763.path_eq_of_pathEdgeIndicator_eq
    {V : Type*} {G : SimpleGraph V} {u v : V} {p q : G.Path u v}
    (h : ∀ e : Sym2 V, pathEdgeIndicator p e = pathEdgeIndicator q e) : p = q := by
  classical
  refine path_edges_toFinset_injective ?_
  ext e
  simp only [List.mem_toFinset]
  by_cases hp : e ∈ (p : G.Walk u v).edges <;> by_cases hq : e ∈ (q : G.Walk u v).edges
  · exact iff_of_true hp hq
  · have heq := h e
    rw [pathEdgeIndicator_of_mem hp, pathEdgeIndicator_of_notMem hq] at heq
    norm_num at heq
  · have heq := h e
    rw [pathEdgeIndicator_of_notMem hp, pathEdgeIndicator_of_mem hq] at heq
    norm_num at heq
  · exact iff_of_false hp hq

/-! ### ITAP configurations, edge flows, energy, and leave-one-out decomposition -/

/-- Edge flow `I_e = ∑ μ, 1_{e ∈ π^μ}` induced on edge `e` by an `M`-tuple of simple paths `π`
for origin-destination pairs `od`. -/
noncomputable def Papers.arxiv_2405_10763.configEdgeFlow
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (e : Sym2 V) : ℝ :=
  ∑ μ : Fin M, pathEdgeIndicator (π μ) e

theorem Papers.arxiv_2405_10763.configEdgeFlow_def
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (e : Sym2 V) :
    configEdgeFlow π e = ∑ μ : Fin M, pathEdgeIndicator (π μ) e := rfl

theorem Papers.arxiv_2405_10763.configEdgeFlow_nonneg
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (e : Sym2 V) :
    0 ≤ configEdgeFlow π e :=
  Finset.sum_nonneg fun μ _ ↦ pathEdgeIndicator_nonneg (π μ) e

theorem Papers.arxiv_2405_10763.configEdgeFlow_eq_zero_of_notMem_edgeFinset
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) {e : Sym2 V} (he : e ∉ G.edgeFinset) :
    configEdgeFlow π e = 0 :=
  Finset.sum_eq_zero fun μ _ ↦ pathEdgeIndicator_eq_zero_of_notMem_edgeFinset (π μ) he

theorem Papers.arxiv_2405_10763.sum_configEdgeFlow_eq_sum_length
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    ∑ e ∈ G.edgeFinset, configEdgeFlow π e =
      ∑ μ : Fin M, ((π μ : G.Walk (od μ).1 (od μ).2).length : ℝ) := by
  simp_rw [configEdgeFlow_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ sum_pathEdgeIndicator_eq_length (π μ)

/-- Total edge congestion energy `H(I) = ∑ e ∈ G.edgeFinset, φ (I e)` for a cost nonlinearity
`φ : ℝ → ℝ` and edge flow `I : Sym2 V → ℝ`. -/
def Papers.arxiv_2405_10763.energy
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (I : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, φ (I e)

theorem Papers.arxiv_2405_10763.energy_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (I : Sym2 V → ℝ) :
    energy G φ I = ∑ e ∈ G.edgeFinset, φ (I e) := rfl

/-- Leave-one-out edge flow `I_e^{\ν} = ∑ μ ≠ ν, 1_{e ∈ π^μ}` obtained by removing path `ν`
from the configuration `π`. -/
noncomputable def Papers.arxiv_2405_10763.leaveOneOutFlow
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) (e : Sym2 V) : ℝ :=
  ∑ μ ∈ Finset.univ.erase ν, pathEdgeIndicator (π μ) e

theorem Papers.arxiv_2405_10763.leaveOneOutFlow_def
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) (e : Sym2 V) :
    leaveOneOutFlow π ν e = ∑ μ ∈ Finset.univ.erase ν, pathEdgeIndicator (π μ) e := rfl

theorem Papers.arxiv_2405_10763.leaveOneOutFlow_nonneg
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) (e : Sym2 V) :
    0 ≤ leaveOneOutFlow π ν e :=
  Finset.sum_nonneg fun μ _ ↦ pathEdgeIndicator_nonneg (π μ) e

theorem Papers.arxiv_2405_10763.configEdgeFlow_eq_leaveOneOut_add
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) (e : Sym2 V) :
    configEdgeFlow π e = leaveOneOutFlow π ν e + pathEdgeIndicator (π ν) e := by
  rw [configEdgeFlow_def, leaveOneOutFlow_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ ν),
    add_comm]

@[simp]
theorem Papers.arxiv_2405_10763.leaveOneOutFlow_update
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M)
    (p : G.Path (od ν).1 (od ν).2) :
    leaveOneOutFlow (Function.update π ν p) ν = leaveOneOutFlow π ν := by
  ext e
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]

/-- Marginal energy `ΔH(p; I⁻) = ∑ e ∈ G.edgeFinset, 1_{e ∈ p} (φ(I⁻_e + 1) - φ(I⁻_e))`
incurred by adding one unit of flow along simple path `p` to background flow `Iminus`. -/
noncomputable def Papers.arxiv_2405_10763.marginalEnergy
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) : ℝ :=
  ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e * (φ (Iminus e + 1) - φ (Iminus e))

theorem Papers.arxiv_2405_10763.marginalEnergy_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) :
    marginalEnergy G φ Iminus p =
      ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e * (φ (Iminus e + 1) - φ (Iminus e)) := rfl

/-- Leave-one-out energy decomposition `H(I(π)) = H(I^{\ν}(π)) + ΔH(π^ν; I^{\ν}(π))`. -/
theorem Papers.arxiv_2405_10763.energy_decomp
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) :
    energy G φ (configEdgeFlow π) =
      energy G φ (leaveOneOutFlow π ν) +
        marginalEnergy G φ (leaveOneOutFlow π ν) (π ν) := by
  classical
  rw [energy_def, energy_def, marginalEnergy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [configEdgeFlow_eq_leaveOneOut_add π ν e]
  by_cases he : e ∈ (π ν : G.Walk (od ν).1 (od ν).2).edges
  · simp [he]
  · simp [he]

/-- Energy difference when updating a single path `π^ν` to `p`, expressed purely in terms of the
marginal energy `ΔH`. -/
theorem Papers.arxiv_2405_10763.energy_update_sub
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M)
    (p : G.Path (od ν).1 (od ν).2) :
    energy G φ (configEdgeFlow (Function.update π ν p)) -
        energy G φ (configEdgeFlow π) =
      marginalEnergy G φ (leaveOneOutFlow π ν) p -
        marginalEnergy G φ (leaveOneOutFlow π ν) (π ν) := by
  have h1 := energy_decomp G φ (Function.update π ν p) ν
  rw [leaveOneOutFlow_update, Function.update_self] at h1
  have h2 := energy_decomp G φ π ν
  linarith

/-! ### Gibbs measure and conditional Gibbs distribution -/

/-- Scoped low-priority `Fintype` instance on `G.Path x y` for finite graphs without requiring a
computable `DecidableEq V` instance. -/
@[instance 10]
noncomputable scoped instance Papers.arxiv_2405_10763.instFintypePath
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Fintype (G.Path x y) := by
  classical exact inferInstance

private lemma Papers.arxiv_2405_10763.sum_path_congr_fintype
    {V : Type*} {G : SimpleGraph V} {x y : V} {M : Type*} [AddCommMonoid M]
    (inst₁ inst₂ : Fintype (G.Path x y)) (f : G.Path x y → M) :
    @Finset.sum _ _ _ (@Finset.univ _ inst₁) f =
      @Finset.sum _ _ _ (@Finset.univ _ inst₂) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂
  rfl

/-- Unnormalized Gibbs weight `exp (-β * H(I(π)))` of a simple-path configuration `π` at
inverse temperature `β`. -/
noncomputable def Papers.arxiv_2405_10763.gibbsWeight
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) : ℝ :=
  Real.exp (-β * energy G φ (configEdgeFlow π))

theorem Papers.arxiv_2405_10763.gibbsWeight_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    gibbsWeight G φ β π = Real.exp (-β * energy G φ (configEdgeFlow π)) := rfl

theorem Papers.arxiv_2405_10763.gibbsWeight_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    0 < gibbsWeight G φ β π :=
  Real.exp_pos _

/-- Gibbs partition function `Z(β, od) = ∑ π, exp (-β * H(I(π)))` summed over all `M`-tuples of
simple paths `π` connecting the origin-destination pairs `od`. -/
noncomputable def Papers.arxiv_2405_10763.gibbsPartition
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} (od : Fin M → V × V) : ℝ :=
  ∑ π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2, gibbsWeight G φ β π

theorem Papers.arxiv_2405_10763.gibbsPartition_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} (od : Fin M → V × V) :
    gibbsPartition G φ β od =
      ∑ π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2, gibbsWeight G φ β π := rfl

theorem Papers.arxiv_2405_10763.gibbsPartition_nonneg
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} (od : Fin M → V × V) :
    0 ≤ gibbsPartition G φ β od :=
  Finset.sum_nonneg fun π _ ↦ (gibbsWeight_pos G φ β π).le

theorem Papers.arxiv_2405_10763.gibbsPartition_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (hconn : ∀ μ : Fin M, Nonempty (G.Path (od μ).1 (od μ).2)) :
    0 < gibbsPartition G φ β od :=
  Finset.sum_pos (fun π _ ↦ gibbsWeight_pos G φ β π)
    ⟨fun μ ↦ Classical.choice (hconn μ), Finset.mem_univ _⟩

/-- Joint Gibbs probability `P_β(π | od) = exp (-β * H(I(π))) / Z(β, od)` on simple-path
configurations `π`. -/
noncomputable def Papers.arxiv_2405_10763.gibbsProb
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) : ℝ :=
  gibbsWeight G φ β π / gibbsPartition G φ β od

theorem Papers.arxiv_2405_10763.gibbsProb_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    gibbsProb G φ β π = gibbsWeight G φ β π / gibbsPartition G φ β od := rfl

theorem Papers.arxiv_2405_10763.gibbsProb_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    0 < gibbsProb G φ β π :=
  div_pos (gibbsWeight_pos G φ β π) (gibbsPartition_pos G φ β (fun μ ↦ ⟨π μ⟩))

theorem Papers.arxiv_2405_10763.sum_gibbsProb_eq_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} (od : Fin M → V × V)
    (hconn : ∀ μ : Fin M, Nonempty (G.Path (od μ).1 (od μ).2)) :
    ∑ π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2, gibbsProb G φ β π = 1 := by
  simp_rw [gibbsProb_def]
  rw [← Finset.sum_div, ← gibbsPartition_def]
  exact div_self (gibbsPartition_pos G φ β hconn).ne'

/-- At zero inverse temperature `β = 0`, the joint Gibbs distribution is uniform over all
simple-path configurations connecting `od`. -/
theorem Papers.arxiv_2405_10763.gibbsProb_zero_beta_uniform
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    gibbsProb G φ 0 π =
      1 / (Fintype.card (∀ μ : Fin M, G.Path (od μ).1 (od μ).2) : ℝ) := by
  rw [gibbsProb_def, gibbsWeight_def, gibbsPartition_def]
  simp [gibbsWeight_def]

/-- Edge indicator `1_{e ∈ w}` for a general graph walk `w : G.Walk u v`. -/
noncomputable def Papers.arxiv_2405_10763.walkEdgeIndicator
    {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (e : Sym2 V) : ℝ := by
  classical exact if e ∈ w.edges then 1 else 0

@[simp]
theorem Papers.arxiv_2405_10763.walkEdgeIndicator_coe_path
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Path u v) (e : Sym2 V) :
    walkEdgeIndicator (p : G.Walk u v) e = pathEdgeIndicator p e := rfl

/-- Total edge flow `∑ μ, 1_{e ∈ w^μ}` induced by a tuple of general endpoint-constrained
walks `w`. -/
noncomputable def Papers.arxiv_2405_10763.walkConfigEdgeFlow
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (w : ∀ μ : Fin M, G.Walk (od μ).1 (od μ).2) (e : Sym2 V) : ℝ :=
  ∑ μ : Fin M, walkEdgeIndicator (w μ) e

@[simp]
theorem Papers.arxiv_2405_10763.walkConfigEdgeFlow_coe_path
    {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (e : Sym2 V) :
    walkConfigEdgeFlow (fun μ ↦ (π μ : G.Walk (od μ).1 (od μ).2)) e = configEdgeFlow π e := rfl

/-- Joint Gibbs measure `P_β` on general endpoint-constrained walk configurations `w`, featuring
the explicit self-avoiding walk indicator `∏ μ, 1_{w^μ is a SAW}`. -/
noncomputable def Papers.arxiv_2405_10763.walkGibbsProb
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (w : ∀ μ : Fin M, G.Walk (od μ).1 (od μ).2) : ℝ := by
  classical
  exact (Real.exp (-β * energy G φ (walkConfigEdgeFlow w)) / gibbsPartition G φ β od) *
    ∏ μ : Fin M, if (w μ).IsPath then (1 : ℝ) else 0

theorem Papers.arxiv_2405_10763.walkGibbsProb_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (w : ∀ μ : Fin M, G.Walk (od μ).1 (od μ).2) :
    walkGibbsProb G φ β w = by
      classical
      exact (Real.exp (-β * energy G φ (walkConfigEdgeFlow w)) / gibbsPartition G φ β od) *
        ∏ μ : Fin M, if (w μ).IsPath then (1 : ℝ) else 0 := rfl

theorem Papers.arxiv_2405_10763.walkGibbsProb_nonneg
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (w : ∀ μ : Fin M, G.Walk (od μ).1 (od μ).2) :
    0 ≤ walkGibbsProb G φ β w := by
  classical
  rw [walkGibbsProb_def]
  refine mul_nonneg (div_nonneg (Real.exp_pos _).le (gibbsPartition_nonneg G φ β od)) ?_
  refine Finset.prod_nonneg fun μ _ ↦ ?_
  split_ifs <;> norm_num

theorem Papers.arxiv_2405_10763.walkGibbsProb_of_isPath
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (w : ∀ μ : Fin M, G.Walk (od μ).1 (od μ).2)
    (hw : ∀ μ : Fin M, (w μ).IsPath) :
    walkGibbsProb G φ β w = gibbsProb G φ β (fun μ ↦ ⟨w μ, hw μ⟩) := by
  classical
  have hprod : (∏ μ : Fin M, if (w μ).IsPath then (1 : ℝ) else 0) = 1 :=
    Finset.prod_eq_one fun μ _ ↦ by simp [hw μ]
  have hflow : walkConfigEdgeFlow w = configEdgeFlow (fun μ ↦ ⟨w μ, hw μ⟩) := rfl
  rw [walkGibbsProb_def, hprod, mul_one, hflow, gibbsProb_def, gibbsWeight_def]

theorem Papers.arxiv_2405_10763.walkGibbsProb_of_not_isPath
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (w : ∀ μ : Fin M, G.Walk (od μ).1 (od μ).2)
    (hw : ¬ ∀ μ : Fin M, (w μ).IsPath) :
    walkGibbsProb G φ β w = 0 := by
  classical
  push Not at hw
  obtain ⟨μ₀, hμ₀⟩ := hw
  have hprod : (∏ μ : Fin M, if (w μ).IsPath then (1 : ℝ) else 0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ μ₀) (by simp [hμ₀])
  rw [walkGibbsProb_def, hprod, mul_zero]

/-- Unnormalized conditional Gibbs weight `exp (-β * ΔH(p; I⁻))` for a single simple path `p`
given background edge flow `Iminus`. -/
noncomputable def Papers.arxiv_2405_10763.condGibbsWeight
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) : ℝ :=
  Real.exp (-β * marginalEnergy G φ Iminus p)

theorem Papers.arxiv_2405_10763.condGibbsWeight_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) :
    condGibbsWeight G φ β Iminus p = Real.exp (-β * marginalEnergy G φ Iminus p) := rfl

theorem Papers.arxiv_2405_10763.condGibbsWeight_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) :
    0 < condGibbsWeight G φ β Iminus p :=
  Real.exp_pos _

/-- Conditional Gibbs normalization constant `Z^ν(β, I⁻, u, v) = ∑ p, exp (-β * ΔH(p; I⁻))`
summed over all simple paths `p` from `u` to `v`. -/
noncomputable def Papers.arxiv_2405_10763.condGibbsPartition
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) (u v : V) : ℝ :=
  ∑ p : G.Path u v, condGibbsWeight G φ β Iminus p

theorem Papers.arxiv_2405_10763.condGibbsPartition_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) (u v : V) :
    condGibbsPartition G φ β Iminus u v = ∑ p : G.Path u v, condGibbsWeight G φ β Iminus p := rfl

theorem Papers.arxiv_2405_10763.condGibbsPartition_nonneg
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) (u v : V) :
    0 ≤ condGibbsPartition G φ β Iminus u v :=
  Finset.sum_nonneg fun p _ ↦ (condGibbsWeight_pos G φ β Iminus p).le

theorem Papers.arxiv_2405_10763.condGibbsPartition_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) {u v : V}
    (hconn : Nonempty (G.Path u v)) :
    0 < condGibbsPartition G φ β Iminus u v :=
  Finset.sum_pos (fun p _ ↦ condGibbsWeight_pos G φ β Iminus p)
    ⟨Classical.choice hconn, Finset.mem_univ _⟩

/-- Conditional Gibbs probability `P_β(p | I⁻) = exp (-β * ΔH(p; I⁻)) / Z^ν(β, I⁻, u, v)`
of choosing simple path `p` from `u` to `v` given the leave-one-out flow `Iminus`. -/
noncomputable def Papers.arxiv_2405_10763.condGibbsProb
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) : ℝ :=
  condGibbsWeight G φ β Iminus p / condGibbsPartition G φ β Iminus u v

theorem Papers.arxiv_2405_10763.condGibbsProb_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) :
    condGibbsProb G φ β Iminus p =
      condGibbsWeight G φ β Iminus p / condGibbsPartition G φ β Iminus u v := rfl

theorem Papers.arxiv_2405_10763.condGibbsProb_pos
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) :
    0 < condGibbsProb G φ β Iminus p :=
  div_pos (condGibbsWeight_pos G φ β Iminus p) (condGibbsPartition_pos G φ β Iminus ⟨p⟩)

theorem Papers.arxiv_2405_10763.sum_condGibbsProb_eq_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) (Iminus : Sym2 V → ℝ) (u v : V)
    (hconn : Nonempty (G.Path u v)) :
    ∑ p : G.Path u v, condGibbsProb G φ β Iminus p = 1 := by
  simp_rw [condGibbsProb_def]
  rw [← Finset.sum_div, ← condGibbsPartition_def]
  exact div_self (condGibbsPartition_pos G φ β Iminus hconn).ne'

/-- Disintegration of the joint Gibbs measure into the marginal probability of all paths other
than `ν` multiplied by the conditional Gibbs probability of path `ν`. -/
theorem Papers.arxiv_2405_10763.gibbsProb_eq_marginal_mul_condGibbsProb
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (β : ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) :
    gibbsProb G φ β π =
      (∑ p : G.Path (od ν).1 (od ν).2, gibbsProb G φ β (Function.update π ν p)) *
        condGibbsProb G φ β (leaveOneOutFlow π ν) (π ν) := by
  have hweight : ∀ p : G.Path (od ν).1 (od ν).2,
      gibbsWeight G φ β (Function.update π ν p) =
        Real.exp (-β * energy G φ (leaveOneOutFlow π ν)) *
          condGibbsWeight G φ β (leaveOneOutFlow π ν) p := by
    intro p
    rw [gibbsWeight_def, condGibbsWeight_def, energy_decomp G φ (Function.update π ν p) ν,
      leaveOneOutFlow_update, Function.update_self, mul_add, Real.exp_add]
  have hpi : gibbsWeight G φ β π =
      Real.exp (-β * energy G φ (leaveOneOutFlow π ν)) *
        condGibbsWeight G φ β (leaveOneOutFlow π ν) (π ν) := by
    simpa [Function.update_eq_self] using hweight (π ν)
  have hmarge :
      (∑ p : G.Path (od ν).1 (od ν).2, gibbsProb G φ β (Function.update π ν p)) =
        (Real.exp (-β * energy G φ (leaveOneOutFlow π ν)) *
          condGibbsPartition G φ β (leaveOneOutFlow π ν) (od ν).1 (od ν).2) /
          gibbsPartition G φ β od := by
    simp_rw [gibbsProb_def, hweight]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← condGibbsPartition_def]
  have hZpos : condGibbsPartition G φ β (leaveOneOutFlow π ν) (od ν).1 (od ν).2 ≠ 0 :=
    (condGibbsPartition_pos G φ β (leaveOneOutFlow π ν) ⟨π ν⟩).ne'
  rw [hmarge, condGibbsProb_def, gibbsProb_def, hpi]
  field_simp [hZpos]

/-! ### Demand matrices, TAP and ITAP path flows, support counts, and optimality -/

/-- Origin-destination demand matrix `D_{xy}` counting the number of commuter indices `μ : Fin M`
with `od μ = (x, y)`. -/
noncomputable def Papers.arxiv_2405_10763.demandMatrixOfOD
    {V : Type*} {M : ℕ} (od : Fin M → V × V) (x y : V) : ℕ := by
  classical exact #{μ : Fin M | od μ = (x, y)}

theorem Papers.arxiv_2405_10763.demandMatrixOfOD_def
    {V : Type*} {M : ℕ} (od : Fin M → V × V) (x y : V) :
    demandMatrixOfOD od x y = by classical exact #{μ : Fin M | od μ = (x, y)} := rfl

theorem Papers.arxiv_2405_10763.sum_demandMatrixOfOD
    {V : Type*} [Fintype V] {M : ℕ} (od : Fin M → V × V) :
    ∑ x : V, ∑ y : V, demandMatrixOfOD od x y = M := by
  classical
  have hcard :
      (Finset.univ : Finset (Fin M)).card =
        ∑ p ∈ (Finset.univ : Finset (V × V)), #{μ : Fin M | od μ = p} :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  calc
    ∑ x : V, ∑ y : V, demandMatrixOfOD od x y
      = ∑ p : V × V, #{μ : Fin M | od μ = p} := by
          simp_rw [demandMatrixOfOD_def]
          rw [← Fintype.sum_prod_type']
    _ = (Finset.univ : Finset (Fin M)).card := hcard.symm
    _ = M := Finset.card_fin M

/-- Continuous Traffic Assignment Problem (TAP) path-flow assignment on `G` for demand matrix
`D : V → V → ℝ`, consisting of nonnegative flows on simple paths summing to `D x y` for every
origin-destination pair `(x, y)`. -/
@[ext]
structure Papers.arxiv_2405_10763.TapPathFlow
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) where
  /-- Flow carried by simple path `p` from `x` to `y`. -/
  flow : ∀ x y : V, G.Path x y → ℝ
  /-- Nonnegativity of every path flow. -/
  nonneg : ∀ x y p, 0 ≤ flow x y p
  /-- Demand conservation for every origin-destination pair `(x, y)`. -/
  demand_eq : ∀ x y, ∑ p : G.Path x y, flow x y p = D x y

theorem Papers.arxiv_2405_10763.TapPathFlow.sum_flow_eq
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (x y : V) [inst : Fintype (G.Path x y)] :
    ∑ p : G.Path x y, h.flow x y p = D x y := by
  rw [sum_path_congr_fintype inst (instFintypePath G x y)]
  exact h.demand_eq x y

/-- Total TAP edge flow `I_e = ∑ x, ∑ y, ∑ p, 1_{e ∈ p} h_{xy}(p)` induced by `h`. -/
noncomputable def Papers.arxiv_2405_10763.TapPathFlow.edgeFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (e : Sym2 V) : ℝ :=
  ∑ x : V, ∑ y : V, ∑ p : G.Path x y, pathEdgeIndicator p e * h.flow x y p

theorem Papers.arxiv_2405_10763.TapPathFlow.edgeFlow_def
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (e : Sym2 V) :
    h.edgeFlow e = ∑ x : V, ∑ y : V, ∑ p : G.Path x y, pathEdgeIndicator p e * h.flow x y p := rfl

theorem Papers.arxiv_2405_10763.TapPathFlow.edgeFlow_nonneg
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (e : Sym2 V) :
    0 ≤ h.edgeFlow e := by
  rw [TapPathFlow.edgeFlow_def]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun p _ ↦ ?_
  exact mul_nonneg (pathEdgeIndicator_nonneg p e) (h.nonneg x y p)

theorem Papers.arxiv_2405_10763.TapPathFlow.edgeFlow_eq_zero_of_notMem_edgeFinset
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) {e : Sym2 V} (he : e ∉ G.edgeFinset) :
    h.edgeFlow e = 0 := by
  simp [TapPathFlow.edgeFlow_def, pathEdgeIndicator_eq_zero_of_notMem_edgeFinset _ he]

theorem Papers.arxiv_2405_10763.TapPathFlow.sum_edgeFlow_eq
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) :
    ∑ e ∈ G.edgeFinset, h.edgeFlow e =
      ∑ x : V, ∑ y : V, ∑ p : G.Path x y,
        ((p : G.Walk x y).length : ℝ) * h.flow x y p := by
  simp_rw [TapPathFlow.edgeFlow_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_mul, sum_pathEdgeIndicator_eq_length]

/-- Integer Traffic Assignment Problem (ITAP) path-flow assignment on `G` for integer demand
matrix `D : V → V → ℕ`, assigning nonnegative integer flows to simple paths summing to `D x y`. -/
@[ext]
structure Papers.arxiv_2405_10763.ItapPathFlow
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℕ) where
  /-- Integer flow carried by simple path `p` from `x` to `y`. -/
  flow : ∀ x y : V, G.Path x y → ℕ
  /-- Integer demand conservation for every origin-destination pair `(x, y)`. -/
  demand_eq : ∀ x y, ∑ p : G.Path x y, flow x y p = D x y

theorem Papers.arxiv_2405_10763.ItapPathFlow.sum_flow_eq
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : ItapPathFlow G D) (x y : V) [inst : Fintype (G.Path x y)] :
    ∑ p : G.Path x y, h.flow x y p = D x y := by
  rw [sum_path_congr_fintype inst (instFintypePath G x y)]
  exact h.demand_eq x y

/-- Relaxation embedding of an integer ITAP path flow into a continuous TAP path flow. -/
noncomputable def Papers.arxiv_2405_10763.ItapPathFlow.toTapPathFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : ItapPathFlow G D) : TapPathFlow G (fun x y ↦ (D x y : ℝ)) where
  flow x y p := (h.flow x y p : ℝ)
  nonneg x y p := Nat.cast_nonneg _
  demand_eq x y := by exact_mod_cast h.demand_eq x y

@[simp]
theorem Papers.arxiv_2405_10763.ItapPathFlow.toTapPathFlow_flow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : ItapPathFlow G D) (x y : V) (p : G.Path x y) :
    h.toTapPathFlow.flow x y p = (h.flow x y p : ℝ) := rfl

/-- Total edge flow induced by an integer ITAP path flow `h`. -/
noncomputable def Papers.arxiv_2405_10763.ItapPathFlow.edgeFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : ItapPathFlow G D) (e : Sym2 V) : ℝ :=
  ∑ x : V, ∑ y : V, ∑ p : G.Path x y, pathEdgeIndicator p e * (h.flow x y p : ℝ)

theorem Papers.arxiv_2405_10763.ItapPathFlow.edgeFlow_def
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : ItapPathFlow G D) (e : Sym2 V) :
    h.edgeFlow e =
      ∑ x : V, ∑ y : V, ∑ p : G.Path x y, pathEdgeIndicator p e * (h.flow x y p : ℝ) := rfl

@[simp]
theorem Papers.arxiv_2405_10763.ItapPathFlow.edgeFlow_toTapPathFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : ItapPathFlow G D) (e : Sym2 V) :
    h.toTapPathFlow.edgeFlow e = h.edgeFlow e := rfl

private def Papers.arxiv_2405_10763.pathCast
    {V : Type*} {G : SimpleGraph V} {x₁ y₁ x₂ y₂ : V}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : G.Path x₁ y₁) : G.Path x₂ y₂ :=
  ⟨p.1.copy hx hy, (SimpleGraph.Walk.isPath_copy p.1 hx hy).mpr p.2⟩

private lemma Papers.arxiv_2405_10763.sigma_path_eq_iff
    {V : Type*} {G : SimpleGraph V} {x₁ y₁ x₂ y₂ : V}
    {p : G.Path x₁ y₁} {q : G.Path x₂ y₂} :
    (⟨x₁, y₁, p⟩ : (a : V) × (b : V) × G.Path a b) = ⟨x₂, y₂, q⟩ ↔
      ∃ (hx : x₁ = x₂) (hy : y₁ = y₂), pathCast hx hy p = q := by
  constructor
  · rintro ⟨⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma Papers.arxiv_2405_10763.pathEdgeIndicator_congr_sigma
    {V : Type*} {G : SimpleGraph V} {x₁ y₁ x₂ y₂ : V}
    {p : G.Path x₁ y₁} {q : G.Path x₂ y₂}
    (h : (⟨x₁, y₁, p⟩ : (a : V) × (b : V) × G.Path a b) = ⟨x₂, y₂, q⟩) (e : Sym2 V) :
    pathEdgeIndicator p e = pathEdgeIndicator q e := by
  rcases h with ⟨⟩
  rfl

/-- Integer path-flow assignment `ItapPathFlow G (demandMatrixOfOD od)` obtained by counting
how many commuters in configuration `π` follow each simple path. -/
noncomputable def Papers.arxiv_2405_10763.itapPathFlowOfConfig
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V)
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    ItapPathFlow G (demandMatrixOfOD od) where
  flow x y p := by
    classical
    exact #{μ : Fin M |
      (⟨(od μ).1, (od μ).2, π μ⟩ : (a : V) × (b : V) × G.Path a b) = ⟨x, y, p⟩}
  demand_eq x y := by
    classical
    rw [demandMatrixOfOD_def]
    let f : {μ : Fin M // od μ = (x, y)} → G.Path x y :=
      fun z ↦ pathCast (congrArg Prod.fst z.2) (congrArg Prod.snd z.2) (π z.1)
    have hfib : ∀ p : G.Path x y,
        #{μ : Fin M | (⟨(od μ).1, (od μ).2, π μ⟩ : (a : V) × (b : V) × G.Path a b) = ⟨x, y, p⟩} =
          #{z : {μ : Fin M // od μ = (x, y)} | f z = p} := by
      intro p
      refine Finset.card_bij
        (fun μ hμ ↦ ⟨μ, by
          obtain ⟨hx, hy, _⟩ := sigma_path_eq_iff.mp (Finset.mem_filter.mp hμ).2
          exact Prod.ext hx hy⟩)
        (fun μ hμ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
          obtain ⟨hx, hy, hp⟩ := sigma_path_eq_iff.mp hμ
          exact hp)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨μ, hμ⟩ hz ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact ⟨μ, sigma_path_eq_iff.mpr ⟨congrArg Prod.fst hμ, congrArg Prod.snd hμ, hz⟩, rfl⟩)
    simp_rw [hfib]
    have hsum :
        (Finset.univ : Finset {μ : Fin M // od μ = (x, y)}).card =
          ∑ p ∈ (Finset.univ : Finset (G.Path x y)),
            #{z : {μ : Fin M // od μ = (x, y)} | f z = p} :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    rw [← hsum, Finset.card_univ, Fintype.card_subtype]

theorem Papers.arxiv_2405_10763.itapPathFlowOfConfig_flow
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V)
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (x y : V) (p : G.Path x y) :
    (itapPathFlowOfConfig od π).flow x y p = by
      classical
      exact #{μ : Fin M |
        (⟨(od μ).1, (od μ).2, π μ⟩ : (a : V) × (b : V) × G.Path a b) = ⟨x, y, p⟩} := rfl

theorem Papers.arxiv_2405_10763.itapPathFlowOfConfig_edgeFlow
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V)
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (e : Sym2 V) :
    (itapPathFlowOfConfig od π).edgeFlow e = configEdgeFlow π e := by
  classical
  rw [ItapPathFlow.edgeFlow_def, configEdgeFlow_def]
  simp_rw [itapPathFlowOfConfig_flow]
  let g : Fin M → (a : V) × (b : V) × G.Path a b := fun μ ↦ ⟨(od μ).1, (od μ).2, π μ⟩
  have hterm : ∀ q : (a : V) × (b : V) × G.Path a b,
      pathEdgeIndicator q.2.2 e * (#{μ : Fin M | g μ = q} : ℝ) =
        ∑ μ ∈ Finset.univ.filter (fun μ ↦ g μ = q), pathEdgeIndicator (π μ) e := by
    rintro ⟨x, y, p⟩
    have hcongr :
        ∑ μ ∈ Finset.univ.filter (fun μ ↦ g μ = ⟨x, y, p⟩), pathEdgeIndicator (π μ) e =
          ∑ _μ ∈ Finset.univ.filter (fun μ ↦ g μ = ⟨x, y, p⟩), pathEdgeIndicator p e :=
      Finset.sum_congr rfl fun μ hμ ↦
        pathEdgeIndicator_congr_sigma (Finset.mem_filter.mp hμ).2 e
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfib :
      (∑ q ∈ (Finset.univ : Finset ((a : V) × (b : V) × G.Path a b)),
        ∑ μ ∈ Finset.univ.filter (fun μ ↦ g μ = q), pathEdgeIndicator (π μ) e) =
        ∑ μ : Fin M, pathEdgeIndicator (π μ) e :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [← hfib]
  simp_rw [← hterm]
  have hsig1 :
      (∑ x : V, ∑ y : V, ∑ p : G.Path x y,
        pathEdgeIndicator p e * (#{μ : Fin M | g μ = ⟨x, y, p⟩} : ℝ)) =
        ∑ x : V, ∑ yp : (y : V) × G.Path x y,
          pathEdgeIndicator yp.2 e * (#{μ : Fin M | g μ = ⟨x, yp.1, yp.2⟩} : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ (Fintype.sum_sigma' _).symm
  rw [hsig1, ← Fintype.sum_sigma']

private lemma Papers.arxiv_2405_10763.sigma_fst_cast_eq
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} {od : Fin M → V × V} {D : V → V → ℕ} (h : ItapPathFlow G D)
    (ψ : ∀ z : V × V, {μ : Fin M // od μ = z} ≃ (q : G.Path z.1 z.2) × Fin (h.flow z.1 z.2 q))
    {u v : V × V} (huv : u = v) (μ : Fin M) (hu : od μ = u) :
    pathCast (congrArg Prod.fst huv) (congrArg Prod.snd huv) (ψ u ⟨μ, hu⟩).1 =
      (ψ v ⟨μ, hu.trans huv⟩).1 := by
  cases huv
  rfl

private lemma Papers.arxiv_2405_10763.sigma_fst_eq_of_mem
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} {od : Fin M → V × V} {D : V → V → ℕ} (h : ItapPathFlow G D)
    (ψ : ∀ z : V × V, {μ : Fin M // od μ = z} ≃ (q : G.Path z.1 z.2) × Fin (h.flow z.1 z.2 q))
    {μ : Fin M} {x y : V} {p : G.Path x y}
    (hμ : (⟨(od μ).1, (od μ).2, (ψ (od μ) ⟨μ, rfl⟩).1⟩ :
      (a : V) × (b : V) × G.Path a b) = ⟨x, y, p⟩)
    (hxy : od μ = (x, y)) :
    (ψ (x, y) ⟨μ, hxy⟩).1 = p := by
  obtain ⟨_, _, hp⟩ := sigma_path_eq_iff.mp hμ
  exact (sigma_fst_cast_eq h ψ hxy μ rfl).symm.trans hp

private def Papers.arxiv_2405_10763.sigmaSndCast
    {α : Type*} (β : α → Type*) {a₁ a₂ : α} (h : a₁ = a₂) (b : β a₁) : β a₂ :=
  h ▸ b

private lemma Papers.arxiv_2405_10763.sigmaSndCast_apply_eq
    {α : Type*} (β : α → Type*) {a₁ : α} (b : β a₁)
    (z : (a : α) × β a) (hz : z = ⟨a₁, b⟩) (h1 : z.1 = a₁) :
    sigmaSndCast β h1 z.2 = b := by
  cases hz
  rfl

/-- Every integer path flow `h : ItapPathFlow G (demandMatrixOfOD od)` is realized by an
`M`-tuple simple-path configuration `π` preserving both path flows and edge flows. -/
theorem Papers.arxiv_2405_10763.exists_config_of_itapPathFlow
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} (od : Fin M → V × V)
    (h : ItapPathFlow G (demandMatrixOfOD od)) :
    ∃ π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2,
      itapPathFlowOfConfig od π = h ∧ configEdgeFlow π = h.edgeFlow := by
  classical
  have hcard : ∀ z : V × V,
      Fintype.card {μ : Fin M // od μ = z} =
        Fintype.card ((p : G.Path z.1 z.2) × Fin (h.flow z.1 z.2 p)) := by
    rintro ⟨x, y⟩
    rw [Fintype.card_subtype, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    have hdem := h.demand_eq x y
    rw [demandMatrixOfOD_def] at hdem
    rw [← hdem]
  let ψ : ∀ z : V × V, {μ : Fin M // od μ = z} ≃ (p : G.Path z.1 z.2) × Fin (h.flow z.1 z.2 p) :=
    fun z ↦ Fintype.equivOfCardEq (hcard z)
  let π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2 :=
    fun μ ↦ (ψ (od μ) ⟨μ, rfl⟩).1
  have hflow : itapPathFlowOfConfig od π = h := by
    ext x y p
    rw [itapPathFlowOfConfig_flow]
    let β : G.Path x y → Type := fun q ↦ Fin (h.flow x y q)
    have hbij :
        #{μ : Fin M | (⟨(od μ).1, (od μ).2, π μ⟩ : (a : V) × (b : V) × G.Path a b) = ⟨x, y, p⟩} =
          Fintype.card (Fin (h.flow x y p)) := by
      refine Finset.card_bij
        (fun μ hμ ↦ ?_)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ ?_)
        (fun i _ ↦ ?_)
      · have hxy : od μ = (x, y) := by
          obtain ⟨hx, hy, _⟩ := sigma_path_eq_iff.mp (Finset.mem_filter.mp hμ).2
          exact Prod.ext hx hy
        exact sigmaSndCast β (sigma_fst_eq_of_mem h ψ (Finset.mem_filter.mp hμ).2 hxy)
          (ψ (x, y) ⟨μ, hxy⟩).2
      · have hxy₁ : od μ₁ = (x, y) := by
          obtain ⟨hx₁, hy₁, _⟩ := sigma_path_eq_iff.mp (Finset.mem_filter.mp hμ₁).2
          exact Prod.ext hx₁ hy₁
        have hxy₂ : od μ₂ = (x, y) := by
          obtain ⟨hx₂, hy₂, _⟩ := sigma_path_eq_iff.mp (Finset.mem_filter.mp hμ₂).2
          exact Prod.ext hx₂ hy₂
        have hfst₁ := sigma_fst_eq_of_mem h ψ (Finset.mem_filter.mp hμ₁).2 hxy₁
        have hfst₂ := sigma_fst_eq_of_mem h ψ (Finset.mem_filter.mp hμ₂).2 hxy₂
        have hsnd₁ : HEq (ψ (x, y) ⟨μ₁, hxy₁⟩).2
            (sigmaSndCast β hfst₁ (ψ (x, y) ⟨μ₁, hxy₁⟩).2) := by
          cases hfst₁
          exact HEq.rfl
        have hsnd₂ : HEq (ψ (x, y) ⟨μ₂, hxy₂⟩).2
            (sigmaSndCast β hfst₂ (ψ (x, y) ⟨μ₂, hxy₂⟩).2) := by
          cases hfst₂
          exact HEq.rfl
        have hsig : ψ (x, y) ⟨μ₁, hxy₁⟩ = ψ (x, y) ⟨μ₂, hxy₂⟩ :=
          Sigma.ext (hfst₁.trans hfst₂.symm) (hsnd₁.trans (heq_of_eq heq |>.trans hsnd₂.symm))
        exact congrArg Subtype.val ((ψ (x, y)).injective hsig)
      · let z := (ψ (x, y)).symm ⟨p, i⟩
        have hψ : ψ (x, y) z = ⟨p, i⟩ := (ψ (x, y)).apply_symm_apply ⟨p, i⟩
        have hfst : (ψ (x, y) z).1 = p := congrArg Sigma.fst hψ
        have hp_cast :
            pathCast (congrArg Prod.fst z.2) (congrArg Prod.snd z.2) (π z.1) = p :=
          (sigma_fst_cast_eq h ψ z.2 z.1 rfl).trans hfst
        have hsig :
            (⟨(od z.1).1, (od z.1).2, π z.1⟩ : (a : V) × (b : V) × G.Path a b) = ⟨x, y, p⟩ :=
          sigma_path_eq_iff.mpr ⟨congrArg Prod.fst z.2, congrArg Prod.snd z.2, hp_cast⟩
        refine ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig⟩, ?_⟩
        exact sigmaSndCast_apply_eq β i (ψ (x, y) z) hψ _
    simpa [Fintype.card_fin] using hbij
  refine ⟨π, hflow, ?_⟩
  ext e
  rw [← itapPathFlowOfConfig_edgeFlow od π e, hflow]

/-- Predicate stating that an edge flow `I : Sym2 V → ℝ` is TAP-feasible for graph `G` and demand
matrix `D`, i.e., induced by some continuous `TapPathFlow G D`. -/
def Papers.arxiv_2405_10763.IsTapFeasibleEdgeFlow
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (I : Sym2 V → ℝ) : Prop :=
  ∃ h : TapPathFlow G D, I = h.edgeFlow

theorem Papers.arxiv_2405_10763.IsTapFeasibleEdgeFlow_def
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (I : Sym2 V → ℝ) :
    IsTapFeasibleEdgeFlow G D I ↔ ∃ h : TapPathFlow G D, I = h.edgeFlow := Iff.rfl

/-- Predicate stating that an edge flow `I : Sym2 V → ℝ` is ITAP-feasible for graph `G` and
integer demand matrix `D`, i.e., induced by some integer `ItapPathFlow G D`. -/
def Papers.arxiv_2405_10763.IsItapFeasibleEdgeFlow
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℕ) (I : Sym2 V → ℝ) : Prop :=
  ∃ h : ItapPathFlow G D, I = h.edgeFlow

theorem Papers.arxiv_2405_10763.IsItapFeasibleEdgeFlow_def
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℕ) (I : Sym2 V → ℝ) :
    IsItapFeasibleEdgeFlow G D I ↔ ∃ h : ItapPathFlow G D, I = h.edgeFlow := Iff.rfl

theorem Papers.arxiv_2405_10763.IsItapFeasibleEdgeFlow.isTapFeasibleEdgeFlow
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {D : V → V → ℕ} {I : Sym2 V → ℝ}
    (h : IsItapFeasibleEdgeFlow G D I) :
    IsTapFeasibleEdgeFlow G (fun x y ↦ (D x y : ℝ)) I := by
  obtain ⟨hItap, rfl⟩ := h
  exact ⟨hItap.toTapPathFlow, rfl⟩

/-- Number `R_{xy}` of simple paths from `x` to `y` carrying strictly positive flow in a TAP
path-flow assignment `h`. -/
noncomputable def Papers.arxiv_2405_10763.supportPathCount
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (x y : V) : ℕ := by
  classical exact #{p : G.Path x y | 0 < h.flow x y p}

theorem Papers.arxiv_2405_10763.supportPathCount_def
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (x y : V) :
    supportPathCount h x y = by classical exact #{p : G.Path x y | 0 < h.flow x y p} := rfl

theorem Papers.arxiv_2405_10763.supportPathCount_le_card
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℝ}
    (h : TapPathFlow G D) (x y : V) [inst : Fintype (G.Path x y)] :
    supportPathCount h x y ≤ Fintype.card (G.Path x y) := by
  classical
  rw [supportPathCount_def]
  obtain rfl := Subsingleton.elim inst (instFintypePath G x y)
  exact Finset.card_filter_le _ _

/-- Number `R_{xy}` of simple paths from `x` to `y` carrying strictly positive integer flow in an
ITAP path-flow assignment `h`. -/
noncomputable def Papers.arxiv_2405_10763.itapSupportPathCount
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : ItapPathFlow G D) (x y : V) : ℕ := by
  classical exact #{p : G.Path x y | 0 < h.flow x y p}

theorem Papers.arxiv_2405_10763.itapSupportPathCount_def
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : ItapPathFlow G D) (x y : V) :
    itapSupportPathCount h x y = by
      classical exact #{p : G.Path x y | 0 < h.flow x y p} := rfl

/-- In any ITAP path-flow assignment, the number `R_{xy}` of active paths from `x` to `y` is at
most the integer demand `D x y`. -/
theorem Papers.arxiv_2405_10763.itapSupportPathCount_le_demand
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {D : V → V → ℕ}
    (h : ItapPathFlow G D) (x y : V) :
    itapSupportPathCount h x y ≤ D x y := by
  classical
  rw [itapSupportPathCount_def]
  calc
    #{p : G.Path x y | 0 < h.flow x y p}
      = ∑ _p ∈ Finset.univ.filter (fun p : G.Path x y ↦ 0 < h.flow x y p), 1 := by simp
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : G.Path x y ↦ 0 < h.flow x y p), h.flow x y p :=
        Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p : G.Path x y, h.flow x y p :=
        Finset.sum_le_univ_sum_of_nonneg fun p ↦ Nat.zero_le _
    _ = D x y := h.demand_eq x y

/-- In TAP, whenever demands are nonnegative, every positive-demand pair is connected by a path,
and `0 < D x₀ y₀`, uniform path-splitting realizes `R_{x₀ y₀} = |Π_{x₀ y₀}|`. -/
theorem Papers.arxiv_2405_10763.exists_tapPathFlow_supportPathCount_eq_card
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) (hD_nonneg : ∀ x y : V, 0 ≤ D x y)
    (hD_conn : ∀ x y : V, 0 < D x y → Nonempty (G.Path x y))
    {x₀ y₀ : V} (hx₀y₀ : 0 < D x₀ y₀) [inst : Fintype (G.Path x₀ y₀)] :
    ∃ h : TapPathFlow G D, supportPathCount h x₀ y₀ = Fintype.card (G.Path x₀ y₀) := by
  classical
  obtain rfl := Subsingleton.elim inst (instFintypePath G x₀ y₀)
  let flowFun : ∀ x y : V, G.Path x y → ℝ := fun x y _ ↦
    if 0 < D x y then D x y / (Fintype.card (G.Path x y) : ℝ) else 0
  have hnonneg : ∀ x y p, 0 ≤ flowFun x y p := by
    intro x y p
    dsimp only [flowFun]
    split_ifs
    · exact div_nonneg (hD_nonneg x y) (Nat.cast_nonneg _)
    · exact le_rfl
  have hdemand : ∀ x y, ∑ p : G.Path x y, flowFun x y p = D x y := by
    intro x y
    dsimp only [flowFun]
    split_ifs with hpos
    · have : Nonempty (G.Path x y) := hD_conn x y hpos
      have hcard_ne : (Fintype.card (G.Path x y) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]
    · simp only [Finset.sum_const_zero]
      exact (le_antisymm (not_lt.mp hpos) (hD_nonneg x y)).symm
  let h : TapPathFlow G D := ⟨flowFun, hnonneg, hdemand⟩
  refine ⟨h, ?_⟩
  rw [supportPathCount_def]
  have : Nonempty (G.Path x₀ y₀) := hD_conn x₀ y₀ hx₀y₀
  have hcard_pos : (0 : ℝ) < (Fintype.card (G.Path x₀ y₀) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpos_p : ∀ p : G.Path x₀ y₀, 0 < h.flow x₀ y₀ p := by
    intro p
    dsimp only [h, flowFun]
    simp [hx₀y₀, div_pos hx₀y₀ hcard_pos]
  have hfilt :
      Finset.univ.filter (fun p : G.Path x₀ y₀ ↦ 0 < h.flow x₀ y₀ p) = Finset.univ :=
    Finset.filter_true_of_mem fun p _ ↦ hpos_p p
  rw [hfilt, Finset.card_univ]

/-- Local minimum of the congestion energy `H` over TAP feasible edge flows: for every TAP
feasible edge flow `I'`, moving sufficiently little along `I' - I` does not decrease `H`. -/
def Papers.arxiv_2405_10763.IsTapLocalMin
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (D : V → V → ℝ) (I : Sym2 V → ℝ) : Prop :=
  IsTapFeasibleEdgeFlow G D I ∧
    ∀ I', IsTapFeasibleEdgeFlow G D I' →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ energy G φ I ≤ energy G φ (fun e ↦ ε * I' e + (1 - ε) * I e)

theorem Papers.arxiv_2405_10763.IsTapLocalMin_def
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (D : V → V → ℝ) (I : Sym2 V → ℝ) :
    IsTapLocalMin G φ D I ↔
      IsTapFeasibleEdgeFlow G D I ∧
        ∀ I', IsTapFeasibleEdgeFlow G D I' →
          ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
            energy G φ I ≤ energy G φ (fun e ↦ ε * I' e + (1 - ε) * I e) := Iff.rfl

/-- Global minimum of the congestion energy `H` over TAP feasible edge flows. -/
def Papers.arxiv_2405_10763.IsTapGlobalMin
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (D : V → V → ℝ) (I : Sym2 V → ℝ) : Prop :=
  IsTapFeasibleEdgeFlow G D I ∧
    ∀ I', IsTapFeasibleEdgeFlow G D I' → energy G φ I ≤ energy G φ I'

theorem Papers.arxiv_2405_10763.IsTapGlobalMin_def
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (D : V → V → ℝ) (I : Sym2 V → ℝ) :
    IsTapGlobalMin G φ D I ↔
      IsTapFeasibleEdgeFlow G D I ∧
        ∀ I', IsTapFeasibleEdgeFlow G D I' → energy G φ I ≤ energy G φ I' := Iff.rfl

/-- Global minimum of the congestion energy `H` over ITAP feasible edge flows. -/
def Papers.arxiv_2405_10763.IsItapGlobalMin
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (D : V → V → ℕ) (I : Sym2 V → ℝ) : Prop :=
  IsItapFeasibleEdgeFlow G D I ∧
    ∀ I', IsItapFeasibleEdgeFlow G D I' → energy G φ I ≤ energy G φ I'

theorem Papers.arxiv_2405_10763.IsItapGlobalMin_def
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (D : V → V → ℕ) (I : Sym2 V → ℝ) :
    IsItapGlobalMin G φ D I ↔
      IsItapFeasibleEdgeFlow G D I ∧
        ∀ I', IsItapFeasibleEdgeFlow G D I' → energy G φ I ≤ energy G φ I' := Iff.rfl

/-- Every TAP global minimum is a TAP local minimum. -/
theorem Papers.arxiv_2405_10763.IsTapGlobalMin.isTapLocalMin
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} {D : V → V → ℝ} {I : Sym2 V → ℝ}
    (h : IsTapGlobalMin G φ D I) : IsTapLocalMin G φ D I := by
  refine ⟨h.1, fun I' hI' ↦ ⟨1, zero_lt_one, le_rfl, ?_⟩⟩
  simpa using h.2 I' hI'

/-- Relaxation inequality `H_TAP ≤ H_ITAP`: the global minimum energy of TAP is at most the
energy of any ITAP feasible edge flow (and in particular any ITAP global minimum). -/
theorem Papers.arxiv_2405_10763.isTapGlobalMin_itap_le
    {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {φ : ℝ → ℝ} {D : V → V → ℕ} {I_tap I_itap : Sym2 V → ℝ}
    (htap : IsTapGlobalMin G φ (fun x y ↦ (D x y : ℝ)) I_tap)
    (hitap : IsItapFeasibleEdgeFlow G D I_itap) :
    energy G φ I_tap ≤ energy G φ I_itap :=
  htap.2 I_itap hitap.isTapFeasibleEdgeFlow

/-- The set of TAP feasible edge flows `{I | IsTapFeasibleEdgeFlow G D I}` is convex. -/
theorem Papers.arxiv_2405_10763.isTapFeasibleEdgeFlow_convex
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : V → V → ℝ) :
    Convex ℝ {I : Sym2 V → ℝ | IsTapFeasibleEdgeFlow G D I} := by
  rintro I₁ ⟨h₁, rfl⟩ I₂ ⟨h₂, rfl⟩ a b ha hb hab
  refine ⟨{
    flow := fun x y p ↦ a * h₁.flow x y p + b * h₂.flow x y p
    nonneg := fun x y p ↦
      add_nonneg (mul_nonneg ha (h₁.nonneg x y p)) (mul_nonneg hb (h₂.nonneg x y p))
    demand_eq := fun x y ↦ by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₁.demand_eq, h₂.demand_eq, ← add_mul,
        hab, one_mul]
  }, ?_⟩
  ext e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, TapPathFlow.edgeFlow_def]
  simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm, ← Finset.mul_sum]

private def Papers.arxiv_2405_10763.c4Path012 : (SimpleGraph.cycleGraph 4).Path 0 2 :=
  ⟨@SimpleGraph.Walk.cons _ _ 0 1 2 (by decide)
    (@SimpleGraph.Walk.cons _ _ 1 2 2 (by decide) SimpleGraph.Walk.nil),
    by simp [SimpleGraph.Walk.cons_isPath_iff]⟩

private def Papers.arxiv_2405_10763.c4Path032 : (SimpleGraph.cycleGraph 4).Path 0 2 :=
  ⟨@SimpleGraph.Walk.cons _ _ 0 3 2 (by decide)
    (@SimpleGraph.Walk.cons _ _ 3 2 2 (by decide) SimpleGraph.Walk.nil),
    by simp [SimpleGraph.Walk.cons_isPath_iff]⟩

private lemma Papers.arxiv_2405_10763.c4Path_0_2_eq (p : (SimpleGraph.cycleGraph 4).Path 0 2) :
    p = c4Path012 ∨ p = c4Path032 := by
  rcases p with ⟨w, hw⟩
  cases w with
  | @cons _ v₁ _ hadj₁ w₁ =>
    cases w₁ with
    | nil => exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2) hadj₁)
    | @cons _ v₂ _ hadj₂ w₂ =>
      have h0_not : (0 : Fin 4) ∉ (SimpleGraph.Walk.cons hadj₂ w₂).support :=
        (SimpleGraph.Walk.cons_isPath_iff hadj₁ _).mp hw |>.2
      have hw₂ : w₂.IsPath := hw.of_cons.of_cons
      fin_cases v₁
      · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 0) hadj₁)
      · fin_cases v₂
        · exact False.elim (h0_not (by simp))
        · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 1 1) hadj₂)
        · obtain rfl : w₂ = SimpleGraph.Walk.nil :=
            Subtype.ext_iff.mp (SimpleGraph.Path.loop_eq ⟨w₂, hw₂⟩)
          exact Or.inl rfl
        · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 1 3) hadj₂)
      · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2) hadj₁)
      · fin_cases v₂
        · exact False.elim (h0_not (by simp))
        · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 3 1) hadj₂)
        · obtain rfl : w₂ = SimpleGraph.Walk.nil :=
            Subtype.ext_iff.mp (SimpleGraph.Path.loop_eq ⟨w₂, hw₂⟩)
          exact Or.inr rfl
        · exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 3 3) hadj₂)

/-- Non-degenerate intended-domain witness on the 4-cycle `C_4` (`SimpleGraph.cycleGraph 4`) with
unit demand `D 0 2 = 1`, jointly inhabiting `TapPathFlow`, `ItapPathFlow`,
`IsTapFeasibleEdgeFlow`, and `IsItapFeasibleEdgeFlow`, and exhibiting continuous path splitting
with `supportPathCount hTap 0 2 = 2 > 1 = D 0 2`. -/
theorem Papers.arxiv_2405_10763.c4TapWitness :
    let D : Fin 4 → Fin 4 → ℕ := fun x y ↦ if x = 0 ∧ y = 2 then 1 else 0
    let DR : Fin 4 → Fin 4 → ℝ := fun x y ↦ (D x y : ℝ)
    ∃ (hTap : TapPathFlow (SimpleGraph.cycleGraph 4) DR)
      (hItap : ItapPathFlow (SimpleGraph.cycleGraph 4) D),
      IsTapFeasibleEdgeFlow (SimpleGraph.cycleGraph 4) DR hTap.edgeFlow ∧
      IsItapFeasibleEdgeFlow (SimpleGraph.cycleGraph 4) D hItap.edgeFlow ∧
      DR 0 2 = 1 ∧
      supportPathCount hTap 0 2 = 2 ∧
      itapSupportPathCount hItap 0 2 = 1 := by
  intro D DR
  have hp_ne : c4Path012 ≠ c4Path032 := by
    intro h
    have hsnd := congrArg (fun p : (SimpleGraph.cycleGraph 4).Path 0 2 ↦ p.1.snd) h
    simp [c4Path012, c4Path032] at hsnd
  have huniv :
      (Finset.univ : Finset ((SimpleGraph.cycleGraph 4).Path 0 2)) = {c4Path012, c4Path032} := by
    ext p
    simp [c4Path_0_2_eq p]
  have hcard : Fintype.card ((SimpleGraph.cycleGraph 4).Path 0 2) = 2 := by
    rw [← Finset.card_univ, huniv, Finset.card_pair hp_ne]
  have hDR_nonneg : ∀ x y : Fin 4, 0 ≤ DR x y := fun x y ↦ Nat.cast_nonneg _
  have hDR_conn : ∀ x y : Fin 4, 0 < DR x y → Nonempty ((SimpleGraph.cycleGraph 4).Path x y) := by
    intro x y hpos
    dsimp only [DR, D] at hpos
    split_ifs at hpos with hxy
    · obtain ⟨rfl, rfl⟩ := hxy
      exact ⟨c4Path012⟩
    · norm_num at hpos
  have hDR02 : 0 < DR 0 2 := by norm_num [DR, D]
  obtain ⟨hTap, hsupp⟩ :=
    exists_tapPathFlow_supportPathCount_eq_card
      (SimpleGraph.cycleGraph 4) DR hDR_nonneg hDR_conn hDR02
  let hItap : ItapPathFlow (SimpleGraph.cycleGraph 4) D := {
    flow := fun x y p ↦
      if hx : x = 0 then if hy : y = 2 then if p = hx ▸ hy ▸ c4Path012 then 1 else 0 else 0 else 0
    demand_eq := fun x y ↦ by
      by_cases hx : x = 0
      · subst hx
        by_cases hy : y = 2
        · subst hy
          have hsum :
              ∑ p : (SimpleGraph.cycleGraph 4).Path 0 2, (if p = c4Path012 then 1 else 0) = 1 := by
            have hcongr :
                (∑ p : (SimpleGraph.cycleGraph 4).Path 0 2, (if p = c4Path012 then 1 else 0)) =
                  ∑ p ∈ ({c4Path012, c4Path032} : Finset ((SimpleGraph.cycleGraph 4).Path 0 2)),
                    (if p = c4Path012 then 1 else 0) := by
              rw [sum_path_congr_fintype _ inferInstance, huniv]
            rw [hcongr, Finset.sum_pair hp_ne]
            simp [hp_ne.symm]
          simp only [↓reduceDIte]
          rw [hsum]
          simp [D]
        · simp [D, hy]
      · simp [D, hx]
  }
  refine ⟨hTap, hItap, ⟨hTap, rfl⟩, ⟨hItap, rfl⟩, by norm_num [DR, D], hsupp.trans hcard, ?_⟩
  have hle := itapSupportPathCount_le_demand hItap 0 2
  have hD02 : D 0 2 = 1 := rfl
  rw [hD02] at hle
  have hge : 1 ≤ itapSupportPathCount hItap 0 2 := by
    classical
    rw [itapSupportPathCount_def]
    refine Finset.card_pos.mpr ⟨c4Path012, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [hItap]
  omega

end
