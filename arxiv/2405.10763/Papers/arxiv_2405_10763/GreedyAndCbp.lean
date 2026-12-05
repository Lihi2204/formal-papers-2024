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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2405_10763.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Greedy Algorithm and Finite-Temperature Conditional Belief Propagation for ITAP

Formalization of the greedy coordinate-descent algorithm, bipartite factor graph and directed-edge
flow conservation laws, and finite-temperature BP change of variables from Sections 2.1–2.2 and
Appendices A–B of Harfouche, Piccioli, and Zdeborová (`arXiv:2405.10763v1`). (The zero-temperature
min-sum CBP limit and Yeung–Saad equivalence live in `Papers.arxiv_2405_10763.YeungCbp`.)

## Main declarations

- Greedy descent: `Papers.arxiv_2405_10763.marginalEdgeWeight`,
  `Papers.arxiv_2405_10763.IsSinglePathLocalMin`, `Papers.arxiv_2405_10763.greedyStep`,
  `Papers.arxiv_2405_10763.greedySweep`, `Papers.arxiv_2405_10763.greedyAlgorithm`, and
  `Papers.arxiv_2405_10763.greedyAlgorithm_isSinglePathLocalMin`.
- Factor graph & directed flow: `Papers.arxiv_2405_10763.cbpFactorGraph`,
  `Papers.arxiv_2405_10763.cbpFactorGraph_isAcyclic`,
  `Papers.arxiv_2405_10763.dirEdgeIndicator`,
  `Papers.arxiv_2405_10763.dirEdgeIndicator_add_symm_le_one`,
  `Papers.arxiv_2405_10763.sum_dirEdgeIndicator_source_out`,
  `Papers.arxiv_2405_10763.sum_dirEdgeIndicator_source_in`,
  `Papers.arxiv_2405_10763.sum_dirEdgeIndicator_target_in`,
  `Papers.arxiv_2405_10763.sum_dirEdgeIndicator_target_out`,
  `Papers.arxiv_2405_10763.sum_dirEdgeIndicator_internal`, and
  `Papers.arxiv_2405_10763.sum_marginalEdgeWeight_mul_dirEdgeIndicator_eq`.
- Finite-`β` BP: `Papers.arxiv_2405_10763.bpChiUpdate00`,
  `Papers.arxiv_2405_10763.bpChiUpdate10`, `Papers.arxiv_2405_10763.bpChiUpdate01`,
  `Papers.arxiv_2405_10763.bpZOfChi`, `Papers.arxiv_2405_10763.bpZTildeOfChi`,
  `Papers.arxiv_2405_10763.bpZUpdate`, `Papers.arxiv_2405_10763.bpZTildeUpdate`,
  `Papers.arxiv_2405_10763.bpZUpdate_of_chi`,
  `Papers.arxiv_2405_10763.bpZTildeUpdate_of_chi`, and
  `Papers.arxiv_2405_10763.bpZTildeUpdate_printed_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2405.10763v1`): Section 2.1 &
`\label{alg:greedy_algorithm}` (`greedyAlgorithm_isSinglePathLocalMin`); Section 2.2, Appendix B &
`\label{fig:factor_graph}` (`cbpFactorGraph_isAcyclic`, flow conservation,
`sum_marginalEdgeWeight_mul_dirEdgeIndicator_eq`); `\eqref{BP_chi}`–`\eqref{eq:ztildeupdate}`
(`bpZUpdate_of_chi`, `bpZTildeUpdate_of_chi`, `bpZTildeUpdate_printed_counterexample`).

## Formalization Notes

In `arXiv:2405.10763v1` (Appendix B, `\eqref{eq:ztildeupdate}`), the displayed fixed-point update
for `\tilde{z}^\nu_{i \to j}` omits `e^{-\beta H^\nu_{ji}}` in both branches
(`i \notin \{s^\nu, e^\nu\}` and `i = e^\nu`), although `\eqref{eq:changeofvariable}` and
`\eqref{BP_chi}` require this factor
(which is present as `+ H^\nu_{ji}` in both branches of `\eqref{eq:BP_b}`). `bpZTildeUpdate`
restores this factor (`bpZTildeUpdate_of_chi`), and `bpZTildeUpdate_printed_counterexample` gives an
explicit 4-cycle witness refuting the unadjusted formula in both branches.
-/

@[expose] public section

open Finset Papers.arxiv_2405_10763

/-! ### Section 1: Greedy algorithm and coordinate-wise optimality -/

/-- Marginal congestion edge weight `φ(I⁻_e + 1) - φ(I⁻_e)` seen by a single path when all
other paths induce background edge flow `Iminus`. -/
def Papers.arxiv_2405_10763.marginalEdgeWeight
    {V : Type*} (φ : ℝ → ℝ) (Iminus : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  φ (Iminus e + 1) - φ (Iminus e)

theorem Papers.arxiv_2405_10763.marginalEdgeWeight_def
    {V : Type*} (φ : ℝ → ℝ) (Iminus : Sym2 V → ℝ) (e : Sym2 V) :
    marginalEdgeWeight φ Iminus e = φ (Iminus e + 1) - φ (Iminus e) := rfl

/-- When `φ` is monotone nondecreasing on `[0, ∞)` and the background flow `Iminus e` is
nonnegative, the marginal edge weight `marginalEdgeWeight φ Iminus e` is nonnegative. -/
theorem Papers.arxiv_2405_10763.marginalEdgeWeight_nonneg
    {V : Type*} {φ : ℝ → ℝ} {Iminus : Sym2 V → ℝ}
    (hφ : MonotoneOn φ (Set.Ici 0)) (e : Sym2 V) (hI : 0 ≤ Iminus e) :
    0 ≤ marginalEdgeWeight φ Iminus e :=
  sub_nonneg.mpr (hφ hI (show (0 : ℝ) ≤ Iminus e + 1 by linarith) (by linarith))

theorem Papers.arxiv_2405_10763.marginalEnergy_eq_sum_marginalEdgeWeight
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) :
    marginalEnergy G φ Iminus p =
      ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e * marginalEdgeWeight φ Iminus e := by
  rw [marginalEnergy_def]; simp_rw [marginalEdgeWeight_def]

/-- Marginal energy `ΔH(p; I⁻)` equals the total weight of simple path `p` under the edge
weights `marginalEdgeWeight φ Iminus`. -/
theorem Papers.arxiv_2405_10763.marginalEnergy_eq_sum_edges
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (Iminus : Sym2 V → ℝ) {u v : V} (p : G.Path u v) :
    marginalEnergy G φ Iminus p =
      ((p : G.Walk u v).edges.map (marginalEdgeWeight φ Iminus)).sum := by
  classical
  rw [marginalEnergy_eq_sum_marginalEdgeWeight]
  have hfilter : G.edgeFinset.filter (fun e ↦ e ∈ (p : G.Walk u v).edges) =
      (p : G.Walk u v).edges.toFinset := by
    ext e
    simp only [Finset.mem_filter, G.mem_edgeFinset, List.mem_toFinset, and_iff_right_iff_imp]
    exact fun hmem ↦ SimpleGraph.Walk.edges_subset_edgeSet _ hmem
  calc
    ∑ e ∈ G.edgeFinset, pathEdgeIndicator p e * marginalEdgeWeight φ Iminus e
      = ∑ e ∈ G.edgeFinset,
          if e ∈ (p : G.Walk u v).edges then marginalEdgeWeight φ Iminus e else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by rw [pathEdgeIndicator_eq_ite]; split_ifs <;> simp
    _ = ∑ e ∈ (p : G.Walk u v).edges.toFinset, marginalEdgeWeight φ Iminus e := by
          rw [← Finset.sum_filter, hfilter]
    _ = ((p : G.Walk u v).edges.map (marginalEdgeWeight φ Iminus)).sum :=
          List.sum_toFinset (marginalEdgeWeight φ Iminus) p.isTrail.edges_nodup

/-- Predicate stating that an `M`-tuple of simple paths `π` is a single-path local minimum of the
congestion energy `H`, i.e., no single path `π ν` can be replaced to strictly decrease `H`. -/
def Papers.arxiv_2405_10763.IsSinglePathLocalMin
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) : Prop :=
  ∀ (ν : Fin M) (p : G.Path (od ν).1 (od ν).2),
    energy G φ (configEdgeFlow π) ≤ energy G φ (configEdgeFlow (Function.update π ν p))

theorem Papers.arxiv_2405_10763.IsSinglePathLocalMin_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    IsSinglePathLocalMin G φ π ↔
      ∀ (ν : Fin M) (p : G.Path (od ν).1 (od ν).2),
        energy G φ (configEdgeFlow π) ≤
          energy G φ (configEdgeFlow (Function.update π ν p)) := Iff.rfl

/-- A configuration `π` is a single-path local minimum of `H` if and only if every path `π ν`
minimizes the marginal energy `ΔH(·; I^{\ν}(π))` among all simple paths from `(od ν).1` to
`(od ν).2`. -/
theorem Papers.arxiv_2405_10763.isSinglePathLocalMin_iff_marginalEnergy
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    IsSinglePathLocalMin G φ π ↔
      ∀ (ν : Fin M) (p : G.Path (od ν).1 (od ν).2),
        marginalEnergy G φ (leaveOneOutFlow π ν) (π ν) ≤
          marginalEnergy G φ (leaveOneOutFlow π ν) p := by
  rw [IsSinglePathLocalMin_def]
  refine forall₂_congr fun ν p ↦ ?_
  have hsub := energy_update_sub G φ π ν p
  constructor <;> intro h <;> linarith

/-- Equivalence between single-path local minimality and each `π ν` being a shortest simple path
under the marginal edge weights `marginalEdgeWeight φ (leaveOneOutFlow π ν)`. -/
theorem Papers.arxiv_2405_10763.isSinglePathLocalMin_iff_shortestPath
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    IsSinglePathLocalMin G φ π ↔
      ∀ (ν : Fin M) (p : G.Path (od ν).1 (od ν).2),
        ((π ν : G.Walk (od ν).1 (od ν).2).edges.map
          (marginalEdgeWeight φ (leaveOneOutFlow π ν))).sum ≤
        ((p : G.Walk (od ν).1 (od ν).2).edges.map
          (marginalEdgeWeight φ (leaveOneOutFlow π ν))).sum := by
  rw [isSinglePathLocalMin_iff_marginalEnergy]; simp_rw [marginalEnergy_eq_sum_edges]

/-- Single-coordinate greedy step: if `π ν` already minimizes `marginalEnergy`,
keep `π` unchanged; otherwise update coordinate `ν` to a simple path minimizing
`marginalEnergy G φ (leaveOneOutFlow π ν)`. -/
noncomputable def Papers.arxiv_2405_10763.greedyStep
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) :
    ∀ μ : Fin M, G.Path (od μ).1 (od μ).2 := by
  classical
  exact if ∀ q : G.Path (od ν).1 (od ν).2,
      marginalEnergy G φ (leaveOneOutFlow π ν) (π ν) ≤
        marginalEnergy G φ (leaveOneOutFlow π ν) q
    then π
    else Function.update π ν
      (Classical.choose (Finset.exists_min_image
        (Finset.univ : Finset (G.Path (od ν).1 (od ν).2))
        (fun q ↦ marginalEnergy G φ (leaveOneOutFlow π ν) q)
        ⟨π ν, Finset.mem_univ _⟩))

theorem Papers.arxiv_2405_10763.greedyStep_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) :
    greedyStep G φ π ν = by
      classical
      exact if ∀ q : G.Path (od ν).1 (od ν).2,
          marginalEnergy G φ (leaveOneOutFlow π ν) (π ν) ≤
            marginalEnergy G φ (leaveOneOutFlow π ν) q
        then π
        else Function.update π ν
          (Classical.choose (Finset.exists_min_image
            (Finset.univ : Finset (G.Path (od ν).1 (od ν).2))
            (fun q ↦ marginalEnergy G φ (leaveOneOutFlow π ν) q)
            ⟨π ν, Finset.mem_univ _⟩)) := rfl

private lemma Papers.arxiv_2405_10763.greedyStep_eq_update
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) :
    ∃ p : G.Path (od ν).1 (od ν).2,
      greedyStep G φ π ν = Function.update π ν p ∧
      ∀ q : G.Path (od ν).1 (od ν).2,
        marginalEnergy G φ (leaveOneOutFlow π ν) p ≤
          marginalEnergy G φ (leaveOneOutFlow π ν) q := by
  classical
  rw [greedyStep_def]
  split_ifs with hmin
  · exact ⟨π ν, (Function.update_eq_self ν π).symm, hmin⟩
  · exact ⟨_, rfl, fun q ↦ (Classical.choose_spec (Finset.exists_min_image
      (Finset.univ : Finset (G.Path (od ν).1 (od ν).2))
      (fun r ↦ marginalEnergy G φ (leaveOneOutFlow π ν) r)
      ⟨π ν, Finset.mem_univ _⟩)).2 q (Finset.mem_univ q)⟩

theorem Papers.arxiv_2405_10763.greedyStep_eq_self_of_isMin
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M)
    (hmin : ∀ q : G.Path (od ν).1 (od ν).2,
      marginalEnergy G φ (leaveOneOutFlow π ν) (π ν) ≤
        marginalEnergy G φ (leaveOneOutFlow π ν) q) :
    greedyStep G φ π ν = π := by classical rw [greedyStep_def]; simp [hmin]

/-- A single coordinate-wise greedy update never increases the congestion energy `H`. -/
theorem Papers.arxiv_2405_10763.energy_greedyStep_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M) :
    energy G φ (configEdgeFlow (greedyStep G φ π ν)) ≤ energy G φ (configEdgeFlow π) := by
  obtain ⟨p, hp_eq, hp_min⟩ := greedyStep_eq_update G φ π ν
  rw [hp_eq]
  linarith [energy_update_sub G φ π ν p, hp_min (π ν)]

/-- If path `π ν` does not minimize `marginalEnergy G φ (leaveOneOutFlow π ν)`, then `greedyStep`
strictly decreases the congestion energy `H`. -/
theorem Papers.arxiv_2405_10763.energy_greedyStep_lt_of_not_isMin
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (ν : Fin M)
    (hnot : ¬ ∀ q : G.Path (od ν).1 (od ν).2,
      marginalEnergy G φ (leaveOneOutFlow π ν) (π ν) ≤
        marginalEnergy G φ (leaveOneOutFlow π ν) q) :
    energy G φ (configEdgeFlow (greedyStep G φ π ν)) < energy G φ (configEdgeFlow π) := by
  push Not at hnot
  obtain ⟨q₀, hq₀⟩ := hnot
  obtain ⟨p, hp_eq, hp_min⟩ := greedyStep_eq_update G φ π ν
  rw [hp_eq]
  linarith [energy_update_sub G φ π ν p, hp_min q₀]

/-- One full greedy sweep sequentially updates paths `ν = 0, ..., M - 1` via `greedyStep`. -/
noncomputable def Papers.arxiv_2405_10763.greedySweep
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    ∀ μ : Fin M, G.Path (od μ).1 (od μ).2 :=
  Fin.foldl M (fun acc ν ↦ greedyStep G φ acc ν) π

theorem Papers.arxiv_2405_10763.greedySweep_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    greedySweep G φ π = Fin.foldl M (fun acc ν ↦ greedyStep G φ acc ν) π := rfl

private lemma Papers.arxiv_2405_10763.energy_foldl_greedyStep_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (n : ℕ) {M : ℕ} {od : Fin M → V × V}
    (f : Fin n → Fin M) (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    energy G φ (configEdgeFlow (Fin.foldl n (fun acc i ↦ greedyStep G φ acc (f i)) π)) ≤
      energy G φ (configEdgeFlow π) := by
  induction n generalizing π with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ]
    exact (ih (fun i ↦ f i.succ) (greedyStep G φ π (f 0))).trans
      (energy_greedyStep_le G φ π (f 0))

/-- A full greedy sweep never increases the congestion energy `H`. -/
theorem Papers.arxiv_2405_10763.energy_greedySweep_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    energy G φ (configEdgeFlow (greedySweep G φ π)) ≤ energy G φ (configEdgeFlow π) := by
  rw [greedySweep_def]; exact energy_foldl_greedyStep_le G φ M id π

private lemma Papers.arxiv_2405_10763.foldl_greedyStep_eq_self
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (n : ℕ) {M : ℕ} {od : Fin M → V × V}
    (f : Fin n → Fin M) (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2)
    (hmin : ∀ i : Fin n, ∀ q : G.Path (od (f i)).1 (od (f i)).2,
      marginalEnergy G φ (leaveOneOutFlow π (f i)) (π (f i)) ≤
        marginalEnergy G φ (leaveOneOutFlow π (f i)) q) :
    Fin.foldl n (fun acc i ↦ greedyStep G φ acc (f i)) π = π := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, greedyStep_eq_self_of_isMin G φ π (f 0) (hmin 0)]
    exact ih (fun i ↦ f i.succ) (fun i ↦ hmin i.succ)

/-- A single-path local minimum is a fixed point of `greedySweep`. -/
theorem Papers.arxiv_2405_10763.greedySweep_eq_self_of_isSinglePathLocalMin
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (hmin : IsSinglePathLocalMin G φ π) :
    greedySweep G φ π = π := by
  rw [greedySweep_def]; rw [isSinglePathLocalMin_iff_marginalEnergy] at hmin
  exact foldl_greedyStep_eq_self G φ M id π hmin

private lemma Papers.arxiv_2405_10763.energy_foldl_greedyStep_lt
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (n : ℕ) {M : ℕ} {od : Fin M → V × V}
    (f : Fin n → Fin M) (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2)
    (hnot : ¬ ∀ i : Fin n, ∀ q : G.Path (od (f i)).1 (od (f i)).2,
      marginalEnergy G φ (leaveOneOutFlow π (f i)) (π (f i)) ≤
        marginalEnergy G φ (leaveOneOutFlow π (f i)) q) :
    energy G φ (configEdgeFlow (Fin.foldl n (fun acc i ↦ greedyStep G φ acc (f i)) π)) <
      energy G φ (configEdgeFlow π) := by
  induction n with
  | zero => exact False.elim (hnot (fun i ↦ Fin.elim0 i))
  | succ n ih =>
    rw [Fin.foldl_succ]
    by_cases h0 : ∀ q : G.Path (od (f 0)).1 (od (f 0)).2,
        marginalEnergy G φ (leaveOneOutFlow π (f 0)) (π (f 0)) ≤
          marginalEnergy G φ (leaveOneOutFlow π (f 0)) q
    · rw [greedyStep_eq_self_of_isMin G φ π (f 0) h0]
      exact ih (fun i ↦ f i.succ) fun hsucc ↦ hnot fun i ↦ Fin.cases h0 hsucc i
    · exact (energy_foldl_greedyStep_le G φ n (fun i ↦ f i.succ)
        (greedyStep G φ π (f 0))).trans_lt
        (energy_greedyStep_lt_of_not_isMin G φ π (f 0) h0)

/-- If `π` is not a single-path local minimum, then one full sweep `greedySweep` strictly
decreases the congestion energy `H`. -/
theorem Papers.arxiv_2405_10763.energy_greedySweep_lt_of_not_isSinglePathLocalMin
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (hnot : ¬ IsSinglePathLocalMin G φ π) :
    energy G φ (configEdgeFlow (greedySweep G φ π)) < energy G φ (configEdgeFlow π) := by
  rw [greedySweep_def]; rw [isSinglePathLocalMin_iff_marginalEnergy] at hnot
  exact energy_foldl_greedyStep_lt G φ M id π hnot

/-- Whenever a full greedy sweep leaves the congestion energy unchanged, `π` is a single-path
local minimum of `H`. -/
theorem Papers.arxiv_2405_10763.isSinglePathLocalMin_of_energy_greedySweep_eq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2)
    (heq : energy G φ (configEdgeFlow (greedySweep G φ π)) = energy G φ (configEdgeFlow π)) :
    IsSinglePathLocalMin G φ π := by
  by_contra hnot; linarith [energy_greedySweep_lt_of_not_isSinglePathLocalMin G φ π hnot]

/-- Greedy algorithm iterating `greedySweep` for at most
`Fintype.card (∀ μ : Fin M, G.Path (od μ).1 (od μ).2)` sweeps from initial configuration `π`. -/
noncomputable def Papers.arxiv_2405_10763.greedyAlgorithm
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    ∀ μ : Fin M, G.Path (od μ).1 (od μ).2 :=
  (greedySweep G φ)^[Fintype.card (∀ μ : Fin M, G.Path (od μ).1 (od μ).2)] π

theorem Papers.arxiv_2405_10763.greedyAlgorithm_def
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    greedyAlgorithm G φ π =
      (greedySweep G φ)^[Fintype.card (∀ μ : Fin M, G.Path (od μ).1 (od μ).2)] π := rfl

private lemma Papers.arxiv_2405_10763.energy_iterate_greedySweep_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) (k : ℕ) :
    energy G φ (configEdgeFlow ((greedySweep G φ)^[k] π)) ≤ energy G φ (configEdgeFlow π) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (energy_greedySweep_le G φ ((greedySweep G φ)^[k] π)).trans ih

/-- The greedy algorithm never increases the congestion energy `H`. -/
theorem Papers.arxiv_2405_10763.energy_greedyAlgorithm_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    energy G φ (configEdgeFlow (greedyAlgorithm G φ π)) ≤ energy G φ (configEdgeFlow π) := by
  rw [greedyAlgorithm_def]; exact energy_iterate_greedySweep_le G φ π _

private lemma Papers.arxiv_2405_10763.iterate_greedySweep_add_of_isSinglePathLocalMin
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    {π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2}
    (hmin : IsSinglePathLocalMin G φ π) (m : ℕ) : (greedySweep G φ)^[m] π = π := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    exact greedySweep_eq_self_of_isSinglePathLocalMin G φ π hmin

/-- Finite termination of the greedy algorithm: iterating `greedySweep` for
`Fintype.card (∀ μ : Fin M, G.Path (od μ).1 (od μ).2)` sweeps always reaches a single-path local
minimum of `H`. -/
theorem Papers.arxiv_2405_10763.greedyAlgorithm_isSinglePathLocalMin
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) {M : ℕ} {od : Fin M → V × V}
    (π : ∀ μ : Fin M, G.Path (od μ).1 (od μ).2) :
    IsSinglePathLocalMin G φ (greedyAlgorithm G φ π) := by
  rw [greedyAlgorithm_def]
  set K : ℕ := Fintype.card (∀ μ : Fin M, G.Path (od μ).1 (od μ).2)
  by_contra hnot
  have hnot_le : ∀ k ≤ K, ¬ IsSinglePathLocalMin G φ ((greedySweep G φ)^[k] π) := by
    intro k hk hmin_k
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, add_comm, Function.iterate_add_apply,
      iterate_greedySweep_add_of_isSinglePathLocalMin G φ hmin_k m] at hnot
    exact hnot hmin_k
  have hstep : ∀ k ≤ K,
      energy G φ (configEdgeFlow ((greedySweep G φ)^[k + 1] π)) <
        energy G φ (configEdgeFlow ((greedySweep G φ)^[k] π)) := fun k hk ↦ by
    rw [Function.iterate_succ_apply']
    exact energy_greedySweep_lt_of_not_isSinglePathLocalMin G φ
      ((greedySweep G φ)^[k] π) (hnot_le k hk)
  have hlt_of_lt : ∀ a b : ℕ, a < b → b ≤ K →
      energy G φ (configEdgeFlow ((greedySweep G φ)^[b] π)) <
        energy G φ (configEdgeFlow ((greedySweep G φ)^[a] π)) := by
    intro a b hab hb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction m with
    | zero => exact hstep a (by omega)
    | succ m ih => exact (hstep (a + m + 1) (by omega)).trans (ih (by omega) (by omega))
  have hinj : Function.Injective (fun i : Fin (K + 1) ↦ (greedySweep G φ)^[i.1] π) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ (hij ▸ hlt_of_lt i.1 j.1 hlt (Nat.lt_succ_iff.mp j.isLt))
    · exact lt_irrefl _ (hij ▸ hlt_of_lt j.1 i.1 hgt (Nat.lt_succ_iff.mp i.isLt))
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hcard
  omega

/-! ### Section 2: Factor graph and directed edge variables -/

/-- Bipartite factor graph associated with `G`, with factor nodes `Sum.inl v` at vertices
`v : V`, variable nodes `Sum.inr e` at undirected edges `e : G.edgeSet`, and an edge between
`Sum.inl v` and `Sum.inr e` whenever `v ∈ (e : Sym2 V)`. -/
def Papers.arxiv_2405_10763.cbpFactorGraph
    {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with v | e <;> rcases y with w | f <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with v | e <;> exact h⟩

@[simp] theorem Papers.arxiv_2405_10763.cbpFactorGraph_adj_inl_inr
    {V : Type*} (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    (cbpFactorGraph G).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp] theorem Papers.arxiv_2405_10763.cbpFactorGraph_adj_inr_inl
    {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) (v : V) :
    (cbpFactorGraph G).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp] theorem Papers.arxiv_2405_10763.cbpFactorGraph_adj_inl_inl
    {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬ (cbpFactorGraph G).Adj (Sum.inl u) (Sum.inl v) := not_false

@[simp] theorem Papers.arxiv_2405_10763.cbpFactorGraph_adj_inr_inr
    {V : Type*} (G : SimpleGraph V) (e f : G.edgeSet) :
    ¬ (cbpFactorGraph G).Adj (Sum.inr e) (Sum.inr f) := not_false

/-- The factor graph `cbpFactorGraph G` is bipartite with parts `V` (factor nodes) and
`G.edgeSet` (edge variable nodes). -/
theorem Papers.arxiv_2405_10763.cbpFactorGraph_isBipartite
    {V : Type*} (G : SimpleGraph V) : (cbpFactorGraph G).IsBipartite := by
  refine ⟨⟨Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1), ?_⟩⟩
  rintro (v | e) (w | f) h <;> simp at h ⊢

private lemma Papers.arxiv_2405_10763.edge_eq_mk_of_ne_mem
    {V : Type*} {G : SimpleGraph V} {e : G.edgeSet} {u v : V}
    (hne : u ≠ v) (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)) : (e : Sym2 V) = s(u, v) := by
  rcases e with ⟨⟨a, b⟩, he⟩; simp only [Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | exact False.elim (hne rfl) | rfl | exact Sym2.eq_swap

private lemma Papers.arxiv_2405_10763.factorPath_to_graphPath
    {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) {u v : V} (p : (cbpFactorGraph G).Walk (Sum.inl u) (Sum.inl v)),
      p.length ≤ n → p.IsPath →
      ∃ pG : G.Walk u v, pG.IsPath ∧
        (∀ w : V, w ∈ pG.support → Sum.inl w ∈ p.support) ∧
        (∀ d ∈ pG.edges, ∃ hd : d ∈ G.edgeSet, Sum.inr ⟨d, hd⟩ ∈ p.support)
  | 0, u, v, p, hlen, _ => by
    cases p with
    | nil => exact ⟨.nil, .nil, fun w hw ↦ by simpa using hw, fun d hd ↦ by simp at hd⟩
    | cons _ _ => simp at hlen
  | n + 1, u, v, p, hlen, hp => by
    cases p with
    | nil => exact ⟨.nil, .nil, fun w hw ↦ by simpa using hw, fun d hd ↦ by simp at hd⟩
    | @cons _ y _ h₁ p₁ =>
      cases y with
      | inl u' => simp at h₁
      | inr e =>
        cases p₁ with
        | @cons _ z _ h₂ p₂ =>
          cases z with
          | inr f => simp at h₂
          | inl u' =>
            have hu_not_mem : Sum.inl u ∉ p₂.support := fun hmem ↦
              (List.nodup_cons.mp (by simpa using hp.support_nodup :
                (Sum.inl u :: Sum.inr e :: p₂.support).Nodup)).1 (List.mem_cons_of_mem _ hmem)
            have hu_ne : u ≠ u' := fun h ↦ hu_not_mem (h ▸ p₂.start_mem_support)
            have he_eq : (e : Sym2 V) = s(u, u') := edge_eq_mk_of_ne_mem hu_ne h₁ h₂
            have hadjG : G.Adj u u' := by rw [← G.mem_edgeSet, ← he_eq]; exact e.2
            obtain ⟨pG₂, hpG₂_path, hpG₂_supp, hpG₂_edges⟩ :=
              factorPath_to_graphPath n p₂ (by simp at hlen; omega) hp.of_cons.of_cons
            refine ⟨SimpleGraph.Walk.cons hadjG pG₂,
              (SimpleGraph.Walk.cons_isPath_iff hadjG pG₂).mpr
                ⟨hpG₂_path, fun h ↦ hu_not_mem (hpG₂_supp u h)⟩,
              fun w hw ↦ ?_, fun d hd ↦ ?_⟩
            · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
              rcases hw with rfl | hw
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (hpG₂_supp w hw))
            · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hd
              rcases hd with rfl | hd
              · refine ⟨G.mem_edgeSet.mpr hadjG, ?_⟩
                rw [(Subtype.ext he_eq.symm :
                  (⟨s(u, u'), G.mem_edgeSet.mpr hadjG⟩ : G.edgeSet) = e)]; simp
              · obtain ⟨hd_mem, hd_supp⟩ := hpG₂_edges d hd; exact ⟨hd_mem, by simp [hd_supp]⟩

/-- If `G` is acyclic (a forest), then its bipartite factor graph `cbpFactorGraph G` is also
acyclic. -/
theorem Papers.arxiv_2405_10763.cbpFactorGraph_isAcyclic
    {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    (cbpFactorGraph G).IsAcyclic := by
  classical
  intro x c hc
  have hex : ∃ v : V, Sum.inl v ∈ c.support := by
    cases x with
    | inl v => exact ⟨v, c.start_mem_support⟩
    | inr e => cases c with
      | nil => exact False.elim (hc.ne_nil rfl)
      | @cons _ y _ hadj _ => cases y with | inl v => exact ⟨v, by simp⟩ | inr f => simp at hadj
  obtain ⟨v, hv_mem⟩ := hex
  let c₁ := c.rotate (Sum.inl v) hv_mem
  have hc₁ : c₁.IsCycle := hc.rotate hv_mem
  cases h_c₁ : c₁ with
  | nil => exact hc₁.ne_nil h_c₁
  | @cons _ y _ h₁ w₁ =>
    rw [h_c₁] at hc₁
    cases y with
    | inl u => simp at h₁
    | inr e =>
      cases h_w₁ : w₁ with
      | @cons _ z _ h₂ w₂ =>
        rw [h_w₁] at hc₁
        cases z with
        | inr f => simp at h₂
        | inl v' =>
          have hv_ne : v ≠ v' := by
            rintro rfl
            have htrail := hc₁.isTrail
            simp only [SimpleGraph.Walk.isTrail_cons, SimpleGraph.Walk.edges_cons,
              List.mem_cons, not_or] at htrail
            exact htrail.2.1 Sym2.eq_swap
          have he_eq : (e : Sym2 V) = s(v, v') := edge_eq_mk_of_ne_mem hv_ne h₁ h₂
          have hadjG : G.Adj v v' := by rw [← G.mem_edgeSet, ← he_eq]; exact e.2
          have he_not_w₂ : Sum.inr e ∉ w₂.support :=
            (List.nodup_cons.mp (by simpa using hc₁.support_nodup)).1
          obtain ⟨pG₂, hpG₂_path, _, hpG₂_edges⟩ :=
            factorPath_to_graphPath w₂.length w₂ le_rfl hc₁.isPath_tail.of_cons
          have hs_notMem : s(v, v') ∉ pG₂.edges := fun hs_mem ↦ by
            obtain ⟨hd_mem, hd_supp⟩ := hpG₂_edges s(v, v') hs_mem
            rw [(Subtype.ext he_eq.symm : (⟨s(v, v'), hd_mem⟩ : G.edgeSet) = e)] at hd_supp
            exact he_not_w₂ hd_supp
          exact hG (SimpleGraph.Walk.cons hadjG pG₂)
            ((pG₂.cons_isCycle_iff hadjG).mpr ⟨hpG₂_path, hs_notMem⟩)

/-- Directed edge indicator `σ_{i → j}(p) = 1_{i → j ∈ p}` of a simple path `p` from `s` to
`t` in `G`, equal to `1` if `[i, j]` is a contiguous infix of `(p : G.Walk s t).support` and
`0` otherwise. -/
noncomputable def Papers.arxiv_2405_10763.dirEdgeIndicator
    {V : Type*} (G : SimpleGraph V) {s t : V} (p : G.Path s t) (i j : V) : ℝ := by
  classical exact if [i, j] <:+: (p : G.Walk s t).support then 1 else 0

theorem Papers.arxiv_2405_10763.dirEdgeIndicator_def
    {V : Type*} (G : SimpleGraph V) {s t : V} (p : G.Path s t) (i j : V) :
    dirEdgeIndicator G p i j = by
      classical exact if [i, j] <:+: (p : G.Walk s t).support then 1 else 0 := rfl

theorem Papers.arxiv_2405_10763.dirEdgeIndicator_eq_ite
    {V : Type*} (G : SimpleGraph V) {s t : V} (p : G.Path s t) (i j : V)
    [Decidable ([i, j] <:+: (p : G.Walk s t).support)] :
    dirEdgeIndicator G p i j = if [i, j] <:+: (p : G.Walk s t).support then 1 else 0 := by
  rw [dirEdgeIndicator_def]; exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
theorem Papers.arxiv_2405_10763.dirEdgeIndicator_of_infix
    {V : Type*} (G : SimpleGraph V) {s t : V} {p : G.Path s t} {i j : V}
    (hij : [i, j] <:+: (p : G.Walk s t).support) :
    dirEdgeIndicator G p i j = 1 := by rw [dirEdgeIndicator_def]; simp [hij]

@[simp]
theorem Papers.arxiv_2405_10763.dirEdgeIndicator_of_not_infix
    {V : Type*} (G : SimpleGraph V) {s t : V} {p : G.Path s t} {i j : V}
    (hij : ¬ ([i, j] <:+: (p : G.Walk s t).support)) :
    dirEdgeIndicator G p i j = 0 := by rw [dirEdgeIndicator_def]; simp [hij]

theorem Papers.arxiv_2405_10763.dirEdgeIndicator_nonneg
    {V : Type*} (G : SimpleGraph V) {s t : V} (p : G.Path s t) (i j : V) :
    0 ≤ dirEdgeIndicator G p i j := by rw [dirEdgeIndicator_def]; split_ifs <;> norm_num

theorem Papers.arxiv_2405_10763.dirEdgeIndicator_le_one
    {V : Type*} (G : SimpleGraph V) {s t : V} (p : G.Path s t) (i j : V) :
    dirEdgeIndicator G p i j ≤ 1 := by rw [dirEdgeIndicator_def]; split_ifs <;> norm_num

theorem Papers.arxiv_2405_10763.dirEdgeIndicator_reverse
    {V : Type*} (G : SimpleGraph V) {s t : V} (p : G.Path s t) (i j : V) :
    dirEdgeIndicator G p.reverse j i = dirEdgeIndicator G p i j := by
  classical
  rw [dirEdgeIndicator_eq_ite, dirEdgeIndicator_eq_ite]
  have hrev : [j, i] <:+: (p.reverse : G.Walk t s).support ↔
      [i, j] <:+: (p : G.Walk s t).support := by
    change [j, i] <:+: (p : G.Walk s t).reverse.support ↔ _
    rw [SimpleGraph.Walk.support_reverse, ← List.reverse_infix]; simp
  simp only [hrev]

private lemma Papers.arxiv_2405_10763.not_sublist_symm_of_nodup
    {α : Type*} {l : List α} (hl : l.Nodup) {a b : α} (hab : a ≠ b)
    (hs1 : [a, b].Sublist l) (hs2 : [b, a].Sublist l) : False := by
  induction l with
  | nil => cases hs1
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    cases hs1 with
    | cons _ hs1' =>
      cases hs2 with
      | cons _ hs2' => exact ih hl.2 hs1' hs2'
      | cons_cons _ _ => exact hl.1 (hs1'.subset (by simp))
    | cons_cons _ _ =>
      cases hs2 with
      | cons _ hs2' => exact hl.1 (hs2'.subset (by simp))
      | cons_cons _ _ => exact hab rfl

private lemma Papers.arxiv_2405_10763.not_infix_symm_of_nodup
    {α : Type*} {l : List α} (hl : l.Nodup) {a b : α} (hab : a ≠ b)
    (h1 : [a, b] <:+: l) (h2 : [b, a] <:+: l) : False :=
  not_sublist_symm_of_nodup hl hab h1.sublist h2.sublist

/-- For any simple path `p`, `dirEdgeIndicator G p i j + dirEdgeIndicator G p j i` equals the
undirected edge indicator `pathEdgeIndicator p s(i, j)`. -/
theorem Papers.arxiv_2405_10763.dirEdgeIndicator_add_symm_eq_pathEdgeIndicator
    {V : Type*} (G : SimpleGraph V) {s t : V} (p : G.Path s t) (i j : V) :
    dirEdgeIndicator G p i j + dirEdgeIndicator G p j i = pathEdgeIndicator p s(i, j) := by
  classical
  by_cases h1 : [i, j] <:+: (p : G.Walk s t).support
  · have h2 : ¬ ([j, i] <:+: (p : G.Walk s t).support) := fun h2 ↦
      not_infix_symm_of_nodup p.isPath.support_nodup
        (SimpleGraph.Walk.adj_of_infix_support h1).ne h1 h2
    rw [dirEdgeIndicator_of_infix G h1, dirEdgeIndicator_of_not_infix G h2,
      pathEdgeIndicator_of_mem (SimpleGraph.Walk.infix_support_iff_mem_edges.mp (Or.inl h1)),
      add_zero]
  · by_cases h2 : [j, i] <:+: (p : G.Walk s t).support
    · rw [dirEdgeIndicator_of_not_infix G h1, dirEdgeIndicator_of_infix G h2,
        pathEdgeIndicator_of_mem (SimpleGraph.Walk.infix_support_iff_mem_edges.mp (Or.inr h2)),
        zero_add]
    · have hedge : s(i, j) ∉ (p : G.Walk s t).edges := by
        rw [← SimpleGraph.Walk.infix_support_iff_mem_edges]; exact not_or.mpr ⟨h1, h2⟩
      rw [dirEdgeIndicator_of_not_infix G h1, dirEdgeIndicator_of_not_infix G h2,
        pathEdgeIndicator_of_notMem hedge, add_zero]

/-- No-backtracking constraint: a simple path `p` traverses at most one of the two opposite
directed edges `i → j` and `j → i`. -/
theorem Papers.arxiv_2405_10763.dirEdgeIndicator_add_symm_le_one
    {V : Type*} (G : SimpleGraph V) {s t : V} (p : G.Path s t) (i j : V) :
    dirEdgeIndicator G p i j + dirEdgeIndicator G p j i ≤ 1 := by
  rw [dirEdgeIndicator_add_symm_eq_pathEdgeIndicator]; exact pathEdgeIndicator_le_one p s(i, j)

private lemma Papers.arxiv_2405_10763.eq_of_mem_of_nodup_map
    {α β : Type*} {f : α → β} {l : List α} (hl : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (hl.1 (hxy ▸ List.mem_map_of_mem hy'))
    · exact False.elim (hl.1 (hxy.symm ▸ List.mem_map_of_mem hx'))
    · exact ih hl.2 hx' hy'

private lemma Papers.arxiv_2405_10763.sum_dirEdgeIndicator_out_eq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (p : G.Path s t) (i : V) :
    ∑ j ∈ G.neighborFinset i, dirEdgeIndicator G p i j =
      by classical exact if i ∈ (p : G.Walk s t).darts.map (·.fst) then 1 else 0 := by
  classical
  let w := (p : G.Walk s t)
  have hnodup_fst : (w.darts.map (·.fst)).Nodup := by
    have hsupp := p.isPath.support_nodup
    rw [← SimpleGraph.Walk.map_fst_darts_append w, List.nodup_append] at hsupp; exact hsupp.1
  split_ifs with hi
  · obtain ⟨d, hd_mem, hd_fst⟩ := List.mem_map.mp hi
    let j₀ := d.snd
    have hadj₀ : G.Adj i j₀ := hd_fst ▸ d.adj
    have hj₀_ind : dirEdgeIndicator G p i j₀ = 1 := by
      refine dirEdgeIndicator_of_infix G ?_
      rw [← SimpleGraph.Walk.mem_darts_iff_infix_support hadj₀]
      exact (SimpleGraph.Dart.ext _ _ (Prod.ext hd_fst rfl) : d = ⟨(i, j₀), hadj₀⟩) ▸ hd_mem
    refine (Finset.sum_eq_single j₀ (fun j hj hne ↦ ?_)
      (fun h ↦ False.elim (h ((G.mem_neighborFinset i j₀).mpr hadj₀)))).trans hj₀_ind
    refine dirEdgeIndicator_of_not_infix G fun hinf ↦ ?_
    exact hne (congrArg (fun x : G.Dart ↦ x.snd) (eq_of_mem_of_nodup_map hnodup_fst
      ((SimpleGraph.Walk.mem_darts_iff_infix_support
        ((G.mem_neighborFinset i j).mp hj)).mpr hinf) hd_mem hd_fst.symm))
  · exact Finset.sum_eq_zero fun j hj ↦ dirEdgeIndicator_of_not_infix G fun hinf ↦
      hi (List.mem_map_of_mem ((SimpleGraph.Walk.mem_darts_iff_infix_support
        ((G.mem_neighborFinset i j).mp hj)).mpr hinf))

private lemma Papers.arxiv_2405_10763.sum_dirEdgeIndicator_in_eq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (p : G.Path s t) (i : V) :
    ∑ k ∈ G.neighborFinset i, dirEdgeIndicator G p k i =
      by classical exact if i ∈ (p : G.Walk s t).darts.map (·.snd) then 1 else 0 := by
  classical
  have hrev_sum : ∑ k ∈ G.neighborFinset i, dirEdgeIndicator G p k i =
      ∑ k ∈ G.neighborFinset i, dirEdgeIndicator G p.reverse i k :=
    Finset.sum_congr rfl fun k _ ↦ (dirEdgeIndicator_reverse G p k i).symm
  rw [hrev_sum, sum_dirEdgeIndicator_out_eq G p.reverse i]
  have hmap : (p.reverse : G.Walk t s).darts.map (·.fst) =
      ((p : G.Walk s t).darts.map (·.snd)).reverse := by
    have h1 := SimpleGraph.Walk.map_fst_darts_append (p.reverse : G.Walk t s)
    change (p : G.Walk s t).reverse.darts.map (·.fst) ++ [s] =
      (p : G.Walk s t).reverse.support at h1
    rw [SimpleGraph.Walk.support_reverse, ← SimpleGraph.Walk.cons_map_snd_darts (p : G.Walk s t),
      List.reverse_cons] at h1
    exact List.append_cancel_right h1
  simp only [hmap, List.mem_reverse]

/-- Outgoing flow conservation at the source `s`: when `s ≠ t`, a simple path `p : G.Path s t`
uses exactly one outgoing directed edge from `s`. -/
theorem Papers.arxiv_2405_10763.sum_dirEdgeIndicator_source_out
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (hst : s ≠ t) (p : G.Path s t) :
    ∑ j ∈ G.neighborFinset s, dirEdgeIndicator G p s j = 1 := by
  classical
  rw [sum_dirEdgeIndicator_out_eq]
  have hs_mem : s ∈ (p : G.Walk s t).darts.map (·.fst) := by
    have hmem := (p : G.Walk s t).start_mem_support
    rw [← SimpleGraph.Walk.map_fst_darts_append (p : G.Walk s t), List.mem_append] at hmem
    exact hmem.resolve_right (by simp [hst])
  simp [hs_mem]

/-- Incoming flow conservation at the source `s`: no simple path `p : G.Path s t` enters `s`
along a directed edge. -/
theorem Papers.arxiv_2405_10763.sum_dirEdgeIndicator_source_in
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (p : G.Path s t) :
    ∑ k ∈ G.neighborFinset s, dirEdgeIndicator G p k s = 0 := by
  classical
  rw [sum_dirEdgeIndicator_in_eq]
  have hs_not : s ∉ (p : G.Walk s t).darts.map (·.snd) := by
    have hnodup := p.isPath.support_nodup
    rw [← SimpleGraph.Walk.cons_map_snd_darts (p : G.Walk s t), List.nodup_cons] at hnodup
    exact hnodup.1
  simp [hs_not]

/-- Incoming flow conservation at the target `t`: when `s ≠ t`, a simple path `p : G.Path s t`
enters `t` along exactly one incoming directed edge. -/
theorem Papers.arxiv_2405_10763.sum_dirEdgeIndicator_target_in
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (hst : s ≠ t) (p : G.Path s t) :
    ∑ k ∈ G.neighborFinset t, dirEdgeIndicator G p k t = 1 := by
  classical
  rw [sum_dirEdgeIndicator_in_eq]
  have ht_mem : t ∈ (p : G.Walk s t).darts.map (·.snd) := by
    have hmem := (p : G.Walk s t).end_mem_support
    rw [← SimpleGraph.Walk.cons_map_snd_darts (p : G.Walk s t), List.mem_cons] at hmem
    exact hmem.resolve_left hst.symm
  simp [ht_mem]

/-- Outgoing flow conservation at the target `t`: no simple path `p : G.Path s t` leaves `t`
along a directed edge. -/
theorem Papers.arxiv_2405_10763.sum_dirEdgeIndicator_target_out
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (p : G.Path s t) :
    ∑ j ∈ G.neighborFinset t, dirEdgeIndicator G p t j = 0 := by
  classical
  rw [sum_dirEdgeIndicator_out_eq]
  have ht_not : t ∉ (p : G.Walk s t).darts.map (·.fst) := by
    have hnodup := p.isPath.support_nodup
    rw [← SimpleGraph.Walk.map_fst_darts_append (p : G.Walk s t), List.nodup_append] at hnodup
    exact fun ht_mem ↦ hnodup.2.2 t ht_mem t (by simp) rfl
  simp [ht_not]

/-- Flow conservation and self-avoidance at internal vertices `i ∉ {s, t}`: the incoming
directed-edge sum equals the outgoing directed-edge sum and lies in `{0, 1}`. -/
theorem Papers.arxiv_2405_10763.sum_dirEdgeIndicator_internal
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t i : V} (his : i ≠ s) (hit : i ≠ t) (p : G.Path s t) :
    (∑ k ∈ G.neighborFinset i, dirEdgeIndicator G p k i =
      ∑ j ∈ G.neighborFinset i, dirEdgeIndicator G p i j) ∧
    (∑ j ∈ G.neighborFinset i, dirEdgeIndicator G p i j = 0 ∨
      ∑ j ∈ G.neighborFinset i, dirEdgeIndicator G p i j = 1) := by
  classical
  rw [sum_dirEdgeIndicator_in_eq, sum_dirEdgeIndicator_out_eq]
  have hiff : i ∈ (p : G.Walk s t).darts.map (·.snd) ↔
      i ∈ (p : G.Walk s t).darts.map (·.fst) := by
    have hs1 : i ∈ (p : G.Walk s t).support ↔ i ∈ (p : G.Walk s t).darts.map (·.snd) := by
      rw [← SimpleGraph.Walk.cons_map_snd_darts (p : G.Walk s t), List.mem_cons]; simp [his]
    have hs2 : i ∈ (p : G.Walk s t).support ↔ i ∈ (p : G.Walk s t).darts.map (·.fst) := by
      rw [← SimpleGraph.Walk.map_fst_darts_append (p : G.Walk s t), List.mem_append]; simp [hit]
    exact hs1.symm.trans hs2
  by_cases hi : i ∈ (p : G.Walk s t).darts.map (·.fst)
  · simp [hi, hiff.mpr hi]
  · simp [hi, mt hiff.mp hi]

/-- At an internal vertex `i ∉ {s, t}`, if a simple path `p` enters `i` from `k` and leaves `i`
to `l`, then `k ≠ l` (no backtracking). -/
theorem Papers.arxiv_2405_10763.dirEdgeIndicator_internal_ne
    {V : Type*} (G : SimpleGraph V) {s t i k l : V} (p : G.Path s t)
    (hki : dirEdgeIndicator G p k i = 1) (hil : dirEdgeIndicator G p i l = 1) : k ≠ l := by
  rintro rfl
  have h1 : [k, i] <:+: (p : G.Walk s t).support := by
    by_contra hnot; rw [dirEdgeIndicator_of_not_infix G hnot] at hki; norm_num at hki
  have h2 : [i, k] <:+: (p : G.Walk s t).support := by
    by_contra hnot; rw [dirEdgeIndicator_of_not_infix G hnot] at hil; norm_num at hil
  exact not_infix_symm_of_nodup p.isPath.support_nodup
    (SimpleGraph.Walk.adj_of_infix_support h1).ne h1 h2

/-- Directed-edge representation of the marginal energy `ΔH(p; I⁻)`: summing
`marginalEdgeWeight φ Iminus s(i, j) * dirEdgeIndicator G p i j` over all directed edges `(i, j)`
equals `marginalEnergy G φ Iminus p`. -/
theorem Papers.arxiv_2405_10763.sum_marginalEdgeWeight_mul_dirEdgeIndicator_eq
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ) (Iminus : Sym2 V → ℝ) {s t : V} (p : G.Path s t) :
    ∑ i : V, ∑ j ∈ G.neighborFinset i,
      marginalEdgeWeight φ Iminus s(i, j) * dirEdgeIndicator G p i j =
      marginalEnergy G φ Iminus p := by
  classical
  let f : V → V → ℝ := fun i j ↦ marginalEdgeWeight φ Iminus s(i, j) * dirEdgeIndicator G p i j
  have hdart : ∑ i : V, ∑ j ∈ G.neighborFinset i, f i j = ∑ d : G.Dart, f d.fst d.snd := by
    simp_rw [← Finset.sum_coe_sort (G.neighborFinset _)]; rw [← Fintype.sum_sigma']
    refine Finset.sum_bij'
      (fun (x : (i : V) × {j : V // j ∈ G.neighborFinset i}) _ ↦
        (⟨(x.1, x.2.1), (G.mem_neighborFinset x.1 x.2.1).mp x.2.2⟩ : G.Dart))
      (fun (d : G.Dart) _ ↦
        (⟨d.fst, ⟨d.snd, (G.mem_neighborFinset d.fst d.snd).mpr d.adj⟩⟩ :
          (i : V) × {j : V // j ∈ G.neighborFinset i}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨_, ⟨_, _⟩⟩ _ ↦ rfl) (fun ⟨⟨_, _⟩, _⟩ _ ↦ rfl) (fun ⟨_, ⟨_, _⟩⟩ _ ↦ rfl)
  have hfib : ∑ d : G.Dart, f d.fst d.snd = ∑ e ∈ G.edgeFinset,
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f d.fst d.snd :=
    (Finset.sum_fiberwise_of_maps_to (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem) _).symm
  rw [hdart, hfib, marginalEnergy_eq_sum_marginalEdgeWeight]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    let d₀ : G.Dart := ⟨(u, v), G.mem_edgeFinset.mp he⟩
    have hfiber : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} :=
      d₀.edge_fiber
    rw [hfiber, Finset.sum_pair d₀.symm_ne.symm]
    change f u v + f v u = pathEdgeIndicator p s(u, v) * marginalEdgeWeight φ Iminus s(u, v)
    dsimp only [f]
    rw [Sym2.eq_swap (a := v) (b := u), ← mul_add,
      dirEdgeIndicator_add_symm_eq_pathEdgeIndicator, mul_comm]

/-! ### Section 3: Finite-`β` BP equations, change of variables, and zero-temperature CBP -/

/-- Finite-temperature BP message update `χ_{i → j}(0, 0)` at inverse temperature `β` and marginal
edge costs `H : Sym2 V → ℝ`. -/
noncomputable def Papers.arxiv_2405_10763.bpChiUpdate00
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (H : Sym2 V → ℝ) (s t : V) (Z : ℝ) (χ00 χ10 χ01 : V → V → ℝ) (i j : V) : ℝ := by
  classical
  exact
    let N := (G.neighborFinset i).erase j
    if i = s then
      (1 / Z) * ∑ k ∈ N, Real.exp (-β * H s(s, k)) * χ01 k s * ∏ l ∈ N.erase k, χ00 l s
    else if i = t then
      (1 / Z) * ∑ k ∈ N, χ10 k t * ∏ l ∈ N.erase k, χ00 l t
    else
      (1 / Z) * (∏ k ∈ N, χ00 k i + ∑ k ∈ N, ∑ l ∈ N.erase k,
        Real.exp (-β * H s(i, l)) * χ10 k i * χ01 l i * ∏ r ∈ (N.erase k).erase l, χ00 r i)

/-- Finite-temperature BP message update `χ_{i → j}(1, 0)`. -/
noncomputable def Papers.arxiv_2405_10763.bpChiUpdate10
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (H : Sym2 V → ℝ) (s t : V) (Z : ℝ) (χ00 χ10 : V → V → ℝ) (i j : V) : ℝ := by
  classical
  exact
    let N := (G.neighborFinset i).erase j
    if i = s then Real.exp (-β * H s(s, j)) * (1 / Z) * ∏ k ∈ N, χ00 k s
    else if i = t then 0
    else (Real.exp (-β * H s(i, j)) / Z) * ∑ k ∈ N, χ10 k i * ∏ l ∈ N.erase k, χ00 l i

/-- Finite-temperature BP message update `χ_{i → j}(0, 1)`. -/
noncomputable def Papers.arxiv_2405_10763.bpChiUpdate01
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (H : Sym2 V → ℝ) (s t : V) (Z : ℝ) (χ00 χ01 : V → V → ℝ) (i j : V) : ℝ := by
  classical
  exact
    let N := (G.neighborFinset i).erase j
    if i = s then 0
    else if i = t then (1 / Z) * ∏ k ∈ N, χ00 k t
    else (1 / Z) * ∑ k ∈ N, Real.exp (-β * H s(i, k)) * χ01 k i * ∏ l ∈ N.erase k, χ00 l i

/-- Change-of-variables ratio `z_{i → j} = χ_{i → j}(1, 0) / χ_{i → j}(0, 0)`. -/
noncomputable def Papers.arxiv_2405_10763.bpZOfChi (χ00 χ10 : ℝ) : ℝ := χ10 / χ00

theorem Papers.arxiv_2405_10763.bpZOfChi_def (χ00 χ10 : ℝ) :
    bpZOfChi χ00 χ10 = χ10 / χ00 := rfl

/-- Change-of-variables ratio `zTilde_{i → j} = (χ_{i → j}(0, 1) / χ_{i → j}(0, 0)) e^{-β H_{ji}}`.
-/
noncomputable def Papers.arxiv_2405_10763.bpZTildeOfChi (β Hji χ00 χ01 : ℝ) : ℝ :=
  (χ01 / χ00) * Real.exp (-β * Hji)

theorem Papers.arxiv_2405_10763.bpZTildeOfChi_def (β Hji χ00 χ01 : ℝ) :
    bpZTildeOfChi β Hji χ00 χ01 = (χ01 / χ00) * Real.exp (-β * Hji) := rfl

/-- Normalized finite-temperature BP fixed-point update for `z_{i → j}`. -/
noncomputable def Papers.arxiv_2405_10763.bpZUpdate
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (H : Sym2 V → ℝ) (s t : V) (z zTilde : V → V → ℝ) (i j : V) : ℝ := by
  classical
  exact
    let N := (G.neighborFinset i).erase j
    if i = s then Real.exp (-β * H s(s, j)) / ∑ k ∈ N, zTilde k s
    else if i = t then 0
    else (Real.exp (-β * H s(i, j)) * ∑ k ∈ N, z k i) /
      (1 + ∑ k ∈ N, ∑ l ∈ N.erase k, z k i * zTilde l i)

/-- Normalized finite-temperature BP fixed-point update for `zTilde_{i → j}` induced by the
`χ`-message equations and change of variables. -/
noncomputable def Papers.arxiv_2405_10763.bpZTildeUpdate
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (H : Sym2 V → ℝ) (s t : V) (z zTilde : V → V → ℝ) (i j : V) : ℝ := by
  classical
  exact
    let N := (G.neighborFinset i).erase j
    if i = s then 0
    else if i = t then Real.exp (-β * H s(j, t)) / ∑ k ∈ N, z k t
    else (Real.exp (-β * H s(j, i)) * ∑ k ∈ N, zTilde k i) /
      (1 + ∑ k ∈ N, ∑ l ∈ N.erase k, z k i * zTilde l i)

private lemma Papers.arxiv_2405_10763.sum_mul_prod_erase_eq
    {V : Type*} [DecidableEq V] (N : Finset V) (f g q : V → ℝ)
    (hf : ∀ k ∈ N, f k ≠ 0) (hq : ∀ k ∈ N, q k = g k / f k) :
    ∑ k ∈ N, g k * ∏ l ∈ N.erase k, f l = (∑ k ∈ N, q k) * ∏ l ∈ N, f l := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfk := hf k hk
  rw [hq k hk, ← Finset.mul_prod_erase N f hk]
  field_simp

private lemma Papers.arxiv_2405_10763.sum_sum_mul_prod_erase_erase_eq
    {V : Type*} [DecidableEq V] (N : Finset V) (f g h q r : V → ℝ)
    (hf : ∀ k ∈ N, f k ≠ 0) (hq : ∀ k ∈ N, q k = g k / f k) (hr : ∀ l ∈ N, r l = h l / f l) :
    ∑ k ∈ N, ∑ l ∈ N.erase k, g k * h l * ∏ m ∈ (N.erase k).erase l, f m =
      (∑ k ∈ N, ∑ l ∈ N.erase k, q k * r l) * ∏ m ∈ N, f m := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlN : l ∈ N := Finset.mem_of_mem_erase hl
  have hfk := hf k hk; have hfl := hf l hlN
  have hprod : f k * f l * ∏ m ∈ (N.erase k).erase l, f m = ∏ m ∈ N, f m := by
    rw [mul_assoc, Finset.mul_prod_erase (N.erase k) f hl, Finset.mul_prod_erase N f hk]
  rw [hq k hk, hr l hlN, ← hprod]
  field_simp

private lemma Papers.arxiv_2405_10763.bp_boundary_ratio_eq
    {V : Type*} [DecidableEq V] (N : Finset V) (Z w : ℝ) (χ00 num : V → ℝ)
    (hχ00 : ∀ k ∈ N, χ00 k ≠ 0)
    (hnum : ∑ k ∈ N, num k * ∏ l ∈ N.erase k, χ00 l =
      (∑ k ∈ N, num k / χ00 k) * ∏ k ∈ N, χ00 k)
    (h00 : (1 / Z) * ∑ k ∈ N, num k * ∏ l ∈ N.erase k, χ00 l ≠ 0) :
    w * (((1 / Z) * ∏ k ∈ N, χ00 k) /
        ((1 / Z) * ∑ k ∈ N, num k * ∏ l ∈ N.erase k, χ00 l)) =
      w / ∑ k ∈ N, num k / χ00 k := by
  have hP : ∏ k ∈ N, χ00 k ≠ 0 := Finset.prod_ne_zero_iff.mpr hχ00
  have hZ : Z ≠ 0 := by rintro rfl; simp at h00
  have hsum : ∑ k ∈ N, num k / χ00 k ≠ 0 := fun h0 ↦ h00 (by rw [hnum, h0, zero_mul, mul_zero])
  rw [hnum]; field_simp

private lemma Papers.arxiv_2405_10763.bp_internal_ratio_eq
    {V : Type*} [DecidableEq V] (N : Finset V) (β Z w : ℝ) (H : V → ℝ)
    (χ00 χ10 χ01 z zTilde num : V → ℝ) (hχ00 : ∀ k ∈ N, χ00 k ≠ 0)
    (hz : ∀ k ∈ N, z k = bpZOfChi (χ00 k) (χ10 k))
    (hzTilde : ∀ k ∈ N, zTilde k = bpZTildeOfChi β (H k) (χ00 k) (χ01 k))
    (hnum : ∑ k ∈ N, num k * ∏ l ∈ N.erase k, χ00 l =
      (∑ k ∈ N, num k / χ00 k) * ∏ k ∈ N, χ00 k)
    (h00 : (1 / Z) * (∏ k ∈ N, χ00 k + ∑ k ∈ N, ∑ l ∈ N.erase k,
        Real.exp (-β * H l) * χ10 k * χ01 l * ∏ r ∈ (N.erase k).erase l, χ00 r) ≠ 0) :
    w * (((1 / Z) * ∑ k ∈ N, num k * ∏ l ∈ N.erase k, χ00 l) /
        ((1 / Z) * (∏ k ∈ N, χ00 k + ∑ k ∈ N, ∑ l ∈ N.erase k,
          Real.exp (-β * H l) * χ10 k * χ01 l * ∏ r ∈ (N.erase k).erase l, χ00 r))) =
      (w * ∑ k ∈ N, num k / χ00 k) /
        (1 + ∑ k ∈ N, ∑ l ∈ N.erase k, z k * zTilde l) := by
  have hP : ∏ k ∈ N, χ00 k ≠ 0 := Finset.prod_ne_zero_iff.mpr hχ00
  have hzTN : ∀ k ∈ N, zTilde k = (Real.exp (-β * H k) * χ01 k) / χ00 k := fun k hk ↦ by
    rw [hzTilde k hk, bpZTildeOfChi_def, div_mul_eq_mul_div, mul_comm (χ01 k)]
  have hrew : ∑ k ∈ N, ∑ l ∈ N.erase k,
      Real.exp (-β * H l) * χ10 k * χ01 l * ∏ r ∈ (N.erase k).erase l, χ00 r =
      ∑ k ∈ N, ∑ l ∈ N.erase k,
        χ10 k * (Real.exp (-β * H l) * χ01 l) * ∏ r ∈ (N.erase k).erase l, χ00 r :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hden : (∏ k ∈ N, χ00 k + ∑ k ∈ N, ∑ l ∈ N.erase k,
      Real.exp (-β * H l) * χ10 k * χ01 l * ∏ r ∈ (N.erase k).erase l, χ00 r) =
      (1 + ∑ k ∈ N, ∑ l ∈ N.erase k, z k * zTilde l) * ∏ k ∈ N, χ00 k := by
    rw [hrew, sum_sum_mul_prod_erase_erase_eq N χ00 χ10 (fun l ↦ Real.exp (-β * H l) * χ01 l)
      z zTilde hχ00 hz hzTN]
    ring
  have hZ : Z ≠ 0 := by rintro rfl; simp at h00
  have hdenom : 1 + ∑ k ∈ N, ∑ l ∈ N.erase k, z k * zTilde l ≠ 0 := fun h0 ↦
    h00 (by rw [hden, h0, zero_mul, mul_zero])
  rw [hnum, hden]; field_simp

/-- Under the BP change of variables, the partition normalization `Z_{i → j}` cancels in
`bpChiUpdate10 / bpChiUpdate00`, yielding `bpZUpdate`. -/
theorem Papers.arxiv_2405_10763.bpZUpdate_of_chi
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (H : Sym2 V → ℝ) {s t : V} (hst : s ≠ t) (Z : ℝ)
    (χ00 χ10 χ01 z zTilde : V → V → ℝ) (i j : V)
    (hχ00 : ∀ k ∈ G.neighborFinset i, k ≠ j → χ00 k i ≠ 0)
    (hz : ∀ k ∈ G.neighborFinset i, k ≠ j → z k i = bpZOfChi (χ00 k i) (χ10 k i))
    (hzTilde : ∀ k ∈ G.neighborFinset i, k ≠ j →
      zTilde k i = bpZTildeOfChi β (H s(i, k)) (χ00 k i) (χ01 k i))
    (h00 : i ≠ t → bpChiUpdate00 G β H s t Z χ00 χ10 χ01 i j ≠ 0) :
    bpZOfChi (bpChiUpdate00 G β H s t Z χ00 χ10 χ01 i j)
      (bpChiUpdate10 G β H s t Z χ00 χ10 i j) = bpZUpdate G β H s t z zTilde i j := by
  classical
  let N := (G.neighborFinset i).erase j
  have hχN : ∀ k ∈ N, χ00 k i ≠ 0 :=
    fun k hk ↦ hχ00 k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  have hzTN : ∀ k ∈ N, zTilde k i = (Real.exp (-β * H s(i, k)) * χ01 k i) / χ00 k i :=
    fun k hk ↦ by
      rw [hzTilde k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk), bpZTildeOfChi_def,
        div_mul_eq_mul_div, mul_comm (χ01 k i)]
  rw [bpZOfChi_def, bpChiUpdate00, bpChiUpdate10, bpZUpdate]
  by_cases his : i = s
  · subst his
    have h00s := h00 hst; simp only [bpChiUpdate00, ite_true] at h00s
    have hcongr : ∑ k ∈ N, zTilde k i =
        ∑ k ∈ N, (Real.exp (-β * H s(i, k)) * χ01 k i) / χ00 k i := Finset.sum_congr rfl hzTN
    have hnum := sum_mul_prod_erase_eq N (fun k ↦ χ00 k i)
      (fun k ↦ Real.exp (-β * H s(i, k)) * χ01 k i) (fun k ↦ zTilde k i) hχN hzTN
    simp only [ite_true]; rw [hcongr, mul_assoc, mul_div_assoc]
    exact bp_boundary_ratio_eq N Z (Real.exp (-β * H s(i, j))) (fun k ↦ χ00 k i)
      (fun k ↦ Real.exp (-β * H s(i, k)) * χ01 k i) hχN (hcongr ▸ hnum) h00s
  · by_cases hit : i = t
    · subst hit; simp [his]
    · have h00i := h00 hit; simp only [bpChiUpdate00, his, hit, ite_false] at h00i
      have hzN : ∀ k ∈ N, z k i = χ10 k i / χ00 k i :=
        fun k hk ↦ hz k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
      have hcongr : ∑ k ∈ N, z k i = ∑ k ∈ N, χ10 k i / χ00 k i := Finset.sum_congr rfl hzN
      have hnum := sum_mul_prod_erase_eq N (fun k ↦ χ00 k i) (fun k ↦ χ10 k i)
        (fun k ↦ z k i) hχN hzN
      simp only [his, hit, ite_false]
      rw [hcongr, div_eq_mul_one_div (Real.exp (-β * H s(i, j))), mul_assoc, mul_div_assoc]
      exact bp_internal_ratio_eq N β Z (Real.exp (-β * H s(i, j))) (fun k ↦ H s(i, k))
        (fun k ↦ χ00 k i) (fun k ↦ χ10 k i) (fun k ↦ χ01 k i) (fun k ↦ z k i)
        (fun k ↦ zTilde k i) (fun k ↦ χ10 k i) hχN hzN (fun k hk ↦
          hzTilde k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
        (hcongr ▸ hnum) h00i

/-- Under the BP change of variables, the partition normalization `Z_{i → j}` cancels in
`(bpChiUpdate01 / bpChiUpdate00) * exp(-β H_{ji})`, yielding `bpZTildeUpdate`. -/
theorem Papers.arxiv_2405_10763.bpZTildeUpdate_of_chi
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (H : Sym2 V → ℝ) (s t : V) (Z : ℝ)
    (χ00 χ10 χ01 z zTilde : V → V → ℝ) (i j : V)
    (hχ00 : ∀ k ∈ G.neighborFinset i, k ≠ j → χ00 k i ≠ 0)
    (hz : ∀ k ∈ G.neighborFinset i, k ≠ j → z k i = bpZOfChi (χ00 k i) (χ10 k i))
    (hzTilde : ∀ k ∈ G.neighborFinset i, k ≠ j →
      zTilde k i = bpZTildeOfChi β (H s(i, k)) (χ00 k i) (χ01 k i))
    (h00 : i ≠ s → bpChiUpdate00 G β H s t Z χ00 χ10 χ01 i j ≠ 0) :
    bpZTildeOfChi β (H s(j, i)) (bpChiUpdate00 G β H s t Z χ00 χ10 χ01 i j)
      (bpChiUpdate01 G β H s t Z χ00 χ01 i j) = bpZTildeUpdate G β H s t z zTilde i j := by
  classical
  let N := (G.neighborFinset i).erase j
  have hχN : ∀ k ∈ N, χ00 k i ≠ 0 :=
    fun k hk ↦ hχ00 k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  have hzN : ∀ k ∈ N, z k i = χ10 k i / χ00 k i :=
    fun k hk ↦ hz k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  rw [bpZTildeOfChi_def, bpChiUpdate00, bpChiUpdate01, bpZTildeUpdate]
  by_cases his : i = s
  · subst his; simp
  · have h00i := h00 his
    by_cases hit : i = t
    · subst hit; simp only [bpChiUpdate00, his, ite_false, ite_true] at h00i
      have hcongr : ∑ k ∈ N, z k i = ∑ k ∈ N, χ10 k i / χ00 k i := Finset.sum_congr rfl hzN
      have hnum := sum_mul_prod_erase_eq N (fun k ↦ χ00 k i) (fun k ↦ χ10 k i)
        (fun k ↦ z k i) hχN hzN
      simp only [his, ite_false, ite_true]; rw [hcongr, mul_comm _ (Real.exp _)]
      exact bp_boundary_ratio_eq N Z (Real.exp (-β * H s(j, i))) (fun k ↦ χ00 k i)
        (fun k ↦ χ10 k i) hχN (hcongr ▸ hnum) h00i
    · simp only [bpChiUpdate00, his, hit, ite_false] at h00i
      have hzTN : ∀ k ∈ N, zTilde k i = (Real.exp (-β * H s(i, k)) * χ01 k i) / χ00 k i :=
        fun k hk ↦ by
          rw [hzTilde k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk),
            bpZTildeOfChi_def, div_mul_eq_mul_div, mul_comm (χ01 k i)]
      have hcongr : ∑ k ∈ N, zTilde k i =
          ∑ k ∈ N, (Real.exp (-β * H s(i, k)) * χ01 k i) / χ00 k i := Finset.sum_congr rfl hzTN
      have hnum := sum_mul_prod_erase_eq N (fun k ↦ χ00 k i)
        (fun k ↦ Real.exp (-β * H s(i, k)) * χ01 k i) (fun k ↦ zTilde k i) hχN hzTN
      simp only [his, hit, ite_false]; rw [hcongr, mul_comm _ (Real.exp _)]
      exact bp_internal_ratio_eq N β Z (Real.exp (-β * H s(j, i))) (fun k ↦ H s(i, k))
        (fun k ↦ χ00 k i) (fun k ↦ χ10 k i) (fun k ↦ χ01 k i) (fun k ↦ z k i)
        (fun k ↦ zTilde k i) (fun k ↦ Real.exp (-β * H s(i, k)) * χ01 k i) hχN hzN
        (fun k hk ↦ hzTilde k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
        (hcongr ▸ hnum) h00i

/-- Counterexample on `SimpleGraph.cycleGraph 4` showing that omitting `exp (-β * H_{ji})` from
either the internal-node branch or the target-node branch of the normalized `zTilde` update
disagrees with the ratio induced by the `χ`-message equations and change of variables. -/
theorem Papers.arxiv_2405_10763.bpZTildeUpdate_printed_counterexample :
    let G := SimpleGraph.cycleGraph 4
    let β : ℝ := 1
    let H : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
    let s : Fin 4 := 0
    let t : Fin 4 := 2
    let Z : ℝ := 1
    let χ00 : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
    let χ10 : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
    let χ01 : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
    let z : Fin 4 → Fin 4 → ℝ := fun k i ↦ bpZOfChi (χ00 k i) (χ10 k i)
    let zTilde : Fin 4 → Fin 4 → ℝ :=
      fun k i ↦ bpZTildeOfChi β (H s(i, k)) (χ00 k i) (χ01 k i)
    let unadjustedZTilde : Fin 4 → Fin 4 → ℝ := fun i j ↦
      let N := (G.neighborFinset i).erase j
      if i = s then 0
      else if i = t then 1 / ∑ k ∈ N, z k t
      else (∑ k ∈ N, zTilde k i) / (1 + ∑ k ∈ N, ∑ l ∈ N.erase k, z k i * zTilde l i)
    (∀ i j : Fin 4,
      bpZTildeOfChi β (H s(j, i)) (bpChiUpdate00 G β H s t Z χ00 χ10 χ01 i j)
        (bpChiUpdate01 G β H s t Z χ00 χ01 i j) = bpZTildeUpdate G β H s t z zTilde i j) ∧
      bpZTildeUpdate G β H s t z zTilde 1 2 = Real.exp (-2) ∧
      unadjustedZTilde 1 2 = Real.exp (-1) ∧
      bpZTildeUpdate G β H s t z zTilde 1 2 ≠ unadjustedZTilde 1 2 ∧
      bpZTildeUpdate G β H s t z zTilde 2 1 = Real.exp (-1) ∧
      unadjustedZTilde 2 1 = 1 ∧
      bpZTildeUpdate G β H s t z zTilde 2 1 ≠ unadjustedZTilde 2 1 := by
  intro G β H s t Z χ00 χ10 χ01 z zTilde unadjustedZTilde
  have hz_eq : ∀ k i : Fin 4, z k i = 1 := fun k i ↦ by
    simp [z, bpZOfChi, χ00, χ10]
  have hzT_eq : ∀ k i : Fin 4, zTilde k i = Real.exp (-1) := fun k i ↦ by
    simp [zTilde, bpZTildeOfChi, β, H, χ00, χ01]
  have hN12 : ∀ (inst : DecidableEq (Fin 4)),
      @Finset.erase (Fin 4) inst (G.neighborFinset 1) 2 = {0} := fun inst ↦ by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 4)
    decide
  have hN12_erase : ∀ (inst : DecidableEq (Fin 4)),
      @Finset.erase (Fin 4) inst ({0} : Finset (Fin 4)) 0 = ∅ := fun inst ↦ by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 4)
    decide
  have hN21 : ∀ (inst : DecidableEq (Fin 4)),
      @Finset.erase (Fin 4) inst (G.neighborFinset 2) 1 = {3} := fun inst ↦ by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 4)
    decide
  have hcompat : ∀ i j : Fin 4,
      bpZTildeOfChi β (H s(j, i)) (bpChiUpdate00 G β H s t Z χ00 χ10 χ01 i j)
        (bpChiUpdate01 G β H s t Z χ00 χ01 i j) = bpZTildeUpdate G β H s t z zTilde i j := by
    intro i j
    refine bpZTildeUpdate_of_chi G β H s t Z χ00 χ10 χ01 z zTilde i j
      (fun _ _ _ ↦ one_ne_zero) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun his ↦ ?_
    rw [bpChiUpdate00]
    have hdec : (fun a b : Fin 4 ↦ Classical.propDecidable (a = b)) = instDecidableEqFin 4 :=
      Subsingleton.elim _ _
    rw [hdec]
    split_ifs with his' hit
    · exact False.elim (his his')
    · subst hit
      have hne : ((G.neighborFinset 2).erase j).Nonempty := by
        fin_cases j <;> decide
      have hpos : 0 < ∑ _k ∈ (G.neighborFinset 2).erase j, (1 : ℝ) :=
        Finset.sum_pos (fun _ _ ↦ zero_lt_one) hne
      simpa [t, Z, χ00, χ10] using hpos.ne'
    · have hprod1 : ∏ k ∈ (G.neighborFinset i).erase j, χ00 k i = 1 :=
        Finset.prod_eq_one fun _ _ ↦ rfl
      have hsum_nn : 0 ≤ ∑ k ∈ (G.neighborFinset i).erase j,
          ∑ l ∈ ((G.neighborFinset i).erase j).erase k,
            Real.exp (-β * H s(i, l)) * χ10 k i * χ01 l i *
              ∏ r ∈ (((G.neighborFinset i).erase j).erase k).erase l, χ00 r i := by
        refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
        have hpr : 0 ≤ ∏ r ∈ (((G.neighborFinset i).erase j).erase k).erase l, χ00 r i :=
          Finset.prod_nonneg fun _ _ ↦ zero_le_one
        positivity
      have hpos : 0 < (1 / Z) * (∏ k ∈ (G.neighborFinset i).erase j, χ00 k i +
          ∑ k ∈ (G.neighborFinset i).erase j,
            ∑ l ∈ ((G.neighborFinset i).erase j).erase k,
              Real.exp (-β * H s(i, l)) * χ10 k i * χ01 l i *
                ∏ r ∈ (((G.neighborFinset i).erase j).erase k).erase l, χ00 r i) := by
        rw [hprod1]
        have hZ1 : 1 / Z = 1 := by simp [Z]
        rw [hZ1, one_mul]
        linarith
      exact hpos.ne'
  have htrue12 : bpZTildeUpdate G β H s t z zTilde 1 2 = Real.exp (-2) := by
    rw [bpZTildeUpdate]
    dsimp only [s, t]
    split_ifs with h10 h12
    · exact absurd h10 (by decide)
    · exact absurd h12 (by decide)
    · rw [hN12]
      simp only [Finset.sum_singleton, hN12_erase, Finset.sum_empty, add_zero, div_one,
        hzT_eq, H]
      rw [mul_comm, ← Real.exp_add]
      norm_num [β]
  have hprint12 : unadjustedZTilde 1 2 = Real.exp (-1) := by
    dsimp only [unadjustedZTilde, s, t]
    split_ifs with h10 h12
    · exact absurd h10 (by decide)
    · exact absurd h12 (by decide)
    · rw [hN12]
      simp [hN12_erase, hzT_eq]
  have htrue21 : bpZTildeUpdate G β H s t z zTilde 2 1 = Real.exp (-1) := by
    rw [bpZTildeUpdate]
    dsimp only [s, t]
    split_ifs with h20 h22
    · exact absurd h20 (by decide)
    · rw [hN21]
      simp [hz_eq, β, H]
    · exact absurd rfl h22
  have hprint21 : unadjustedZTilde 2 1 = 1 := by
    dsimp only [unadjustedZTilde, s, t]
    split_ifs with h20 h22
    · exact absurd h20 (by decide)
    · rw [hN21]
      simp [hz_eq]
    · exact absurd rfl h22
  refine ⟨hcompat, htrue12, hprint12, ?_, htrue21, hprint21, ?_⟩
  · rw [htrue12, hprint12]
    intro h
    have := Real.exp_injective h
    norm_num at this
  · rw [htrue21, hprint21]
    intro h
    have := Real.exp_injective (h.trans Real.exp_zero.symm)
    norm_num at this

end
