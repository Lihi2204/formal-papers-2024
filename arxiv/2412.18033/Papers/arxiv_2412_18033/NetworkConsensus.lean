module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Aghajan, Miguel Jimenez-Aparicio,
   Michael E. Ropp, Jorge I. Poveda, "Distributed Priority-Based Load Shedding over Time-Varying
   Communication Networks", arXiv:2412.18033, https://arxiv.org/abs/2412.18033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Varying Network Consensus and Discrete-Time Stability (`arxiv-2412.18033`)

Lean 4 formalization (under standard Lean axioms) of the communication-network assumptions,
Metropolis–Hastings mixing matrix construction, deterministic Robbins–Siegmund convergence lemma,
consensus contraction bounds, and discrete-time dissipative boundedness lemma from Section II-A
and Section IV of Adel Aghajan, Miguel Jimenez-Aparicio, Michael E. Ropp, and Jorge I. Poveda,
*Distributed Priority-Based Load Shedding over Time-Varying Communication Networks*
(`arXiv:2412.18033`).

## Main declarations

- **Threshold Graphs and Persistent `B`-Connectivity (Section II-A & Section IV-A)**:
  - `Papers.arxiv_2412_18033.thresholdGraph`: directed `γ`-threshold communication graph.
  - `Papers.arxiv_2412_18033.HasSpanningRootedTree`: existence of a root reaching every node.
  - `Papers.arxiv_2412_18033.IsBConnected`: persistent `B`-connectivity for `t > 0`.
  - `Papers.arxiv_2412_18033.IsMixingMatrixSeq`: doubly stochastic, uniform self-loop, and
    persistently `B`-connected directed mixing matrix sequence.
- **Metropolis–Hastings Mixing Matrices (Section IV-B)**:
  - `Papers.arxiv_2412_18033.metropolisHastingsMatrix`,
    `Papers.arxiv_2412_18033.metropolisHastingsMatrix_mem_doublyStochastic`,
    `Papers.arxiv_2412_18033.isMixingMatrixSeq_metropolisHastings`,
    `Papers.arxiv_2412_18033.isMixingMatrixSeq_directedCycle3`: Metropolis–Hastings edge
    weights, verification that persistently `B`-connected graphs yield a valid mixing matrix
    sequence, and an asymmetric directed `3`-cycle example.
- **Deterministic Robbins–Siegmund and Dissipative Boundedness (Section IV-A & Appendix)**:
  - `Papers.arxiv_2412_18033.robbins_siegmund_deterministic`: deterministic Robbins–Siegmund
    sequence convergence.
  - `Papers.arxiv_2412_18033.bounded_of_dissipative_step`: uniform boundedness of one-sided
    dissipative discrete-time trajectories under `ℓ¹` perturbations.
- **Consensus Contraction and Rate Bounds (Section IV-A)**:
  - `Papers.arxiv_2412_18033.vecMean`, `Papers.arxiv_2412_18033.vecOsc`,
    `Papers.arxiv_2412_18033.vecMean_doublyStochastic_mulVec`,
    `Papers.arxiv_2412_18033.abs_sub_vecMean_le_vecOsc`: vector mean preservation and oscillation
    bounds.
  - `Papers.arxiv_2412_18033.exists_geometric_consensus_bound`,
    `Papers.arxiv_2412_18033.tendsto_and_summable_mul_sub_vecMean`,
    `Papers.arxiv_2412_18033.exists_linear_stepsize_consensus_rate`,
    `Papers.arxiv_2412_18033.exists_harmonic_stepsize_consensus_rate`,
    `Papers.arxiv_2412_18033.counterexample_consensus_linear_rate_without_stepsize_regularity`:
    geometric consensus convolution bound, square-summable step-size convergence and weighted
    summability, `O(η(t))` consensus rate under step-size regularity and for `η(t) = 1 / (t +
    1)`, and a strictly positive Robbins–Monro two-node counterexample without step-size
    regularity.
-/

namespace Papers.arxiv_2412_18033

open Filter Finset Matrix Topology

public section

/-! ### 1. Threshold Graphs and Persistent `B`-Connectivity -/

/-- The directed `γ`-threshold communication graph of a matrix `W` (Section II-A &
Section IV-A), with directed edge `(j, i)` whenever `γ < W i j`. -/
def thresholdGraph {Reg : Type*} (W : Matrix Reg Reg ℝ) (γ : ℝ) : Reg → Reg → Prop :=
  fun j i ↦ γ < W i j

@[simp]
theorem thresholdGraph_adj {Reg : Type*} (W : Matrix Reg Reg ℝ) (γ : ℝ) (j i : Reg) :
    thresholdGraph W γ j i ↔ γ < W i j :=
  Iff.rfl

/-- A directed graph `E` on `Reg` has a spanning rooted tree if there exists a root `r` from
which every vertex `v` is reachable along directed edges of `E`. -/
def HasSpanningRootedTree {Reg : Type*} (E : Reg → Reg → Prop) : Prop :=
  ∃ r : Reg, ∀ v : Reg, Relation.ReflTransGen E r v

theorem hasSpanningRootedTree_def {Reg : Type*} (E : Reg → Reg → Prop) :
    HasSpanningRootedTree E ↔ ∃ r : Reg, ∀ v : Reg, Relation.ReflTransGen E r v :=
  Iff.rfl

/-- Persistent `B`-connectivity of a time-varying communication network `G` (Assumption 2): over
every block `[t * B + 1, (t + 1) * B]` with `B > 0` and `t > 0`,
the union graph is connected. -/
def IsBConnected {Reg : Type*} (G : ℕ → SimpleGraph Reg) (B : ℕ) : Prop :=
  0 < B ∧ ∀ t : ℕ, 0 < t → (⨆ τ ∈ Finset.Icc (t * B + 1) ((t + 1) * B), G τ).Connected

theorem isBConnected_def {Reg : Type*} (G : ℕ → SimpleGraph Reg) (B : ℕ) :
    IsBConnected G B ↔
      0 < B ∧ ∀ t : ℕ, 0 < t → (⨆ τ ∈ Finset.Icc (t * B + 1) ((t + 1) * B), G τ).Connected :=
  Iff.rfl

/-- Regularity and persistent `B`-connectivity conditions for a sequence of mixing matrices
`W` (Assumption 6): each `W t` is doubly stochastic, every self-loop weight exceeds `γ ∈ (0, 1)`,
and the union of the directed `γ`-threshold graphs over `[t * B + 1, (t + 1) * B]` has a
spanning rooted tree for all `t > 0`. -/
def IsMixingMatrixSeq {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (W : ℕ → Matrix Reg Reg ℝ) (γ : ℝ) (B : ℕ) : Prop :=
  0 < γ ∧ γ < 1 ∧ 0 < B ∧
    (∀ t : ℕ, W t ∈ doublyStochastic ℝ Reg) ∧
    (∀ t : ℕ, ∀ i : Reg, γ < W t i i) ∧
    (∀ t : ℕ, 0 < t →
      HasSpanningRootedTree
        (fun j i ↦ ∃ τ ∈ Finset.Icc (t * B + 1) ((t + 1) * B), thresholdGraph (W τ) γ j i))

theorem isMixingMatrixSeq_def {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (W : ℕ → Matrix Reg Reg ℝ) (γ : ℝ) (B : ℕ) :
    IsMixingMatrixSeq W γ B ↔
      0 < γ ∧ γ < 1 ∧ 0 < B ∧
        (∀ t : ℕ, W t ∈ doublyStochastic ℝ Reg) ∧
        (∀ t : ℕ, ∀ i : Reg, γ < W t i i) ∧
        (∀ t : ℕ, 0 < t →
          HasSpanningRootedTree
            (fun j i ↦ ∃ τ ∈ Finset.Icc (t * B + 1) ((t + 1) * B),
              thresholdGraph (W τ) γ j i)) :=
  Iff.rfl

/-! ### 2. Metropolis–Hastings Mixing Matrix Construction -/

/-- The symmetric Metropolis–Hastings consensus weight matrix associated with a finite simple
graph `G` (Section IV-B). -/
noncomputable def metropolisHastingsMatrix {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (G : SimpleGraph Reg) [DecidableRel G.Adj] : Matrix Reg Reg ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      1 - ∑ k ∈ Finset.univ.erase i,
        (if G.Adj i k then 1 / ((max (G.degree i) (G.degree k) : ℝ) + 1) else 0)
    else
      if G.Adj i j then 1 / ((max (G.degree i) (G.degree j) : ℝ) + 1) else 0

@[simp]
theorem metropolisHastingsMatrix_apply_self {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (G : SimpleGraph Reg) [DecidableRel G.Adj] (i : Reg) :
    metropolisHastingsMatrix G i i =
      1 - ∑ k ∈ Finset.univ.erase i,
        (if G.Adj i k then 1 / ((max (G.degree i) (G.degree k) : ℝ) + 1) else 0) := by
  simp [metropolisHastingsMatrix]

@[simp]
theorem metropolisHastingsMatrix_apply_of_ne {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (G : SimpleGraph Reg) [DecidableRel G.Adj] {i j : Reg} (hij : i ≠ j) :
    metropolisHastingsMatrix G i j =
      if G.Adj i j then 1 / ((max (G.degree i) (G.degree j) : ℝ) + 1) else 0 := by
  simp [metropolisHastingsMatrix, hij]

/-- The Metropolis–Hastings matrix of any simple graph is symmetric. -/
theorem metropolisHastingsMatrix_isSymm {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (G : SimpleGraph Reg) [DecidableRel G.Adj] :
    (metropolisHastingsMatrix G).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, metropolisHastingsMatrix_apply_of_ne G hij,
      metropolisHastingsMatrix_apply_of_ne G hji]
    by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := (G.adj_comm i j).mp hadj
      simp only [hadj, hadj', ↓reduceIte]
      rw [max_comm]
    · have hadj' : ¬ G.Adj j i := fun h ↦ hadj ((G.adj_comm i j).mpr h)
      simp [hadj, hadj']

private lemma sum_offDiag_metropolisHastings_le {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (G : SimpleGraph Reg) [DecidableRel G.Adj] (i : Reg) :
    ∑ k ∈ Finset.univ.erase i,
      (if G.Adj i k then 1 / ((max (G.degree i) (G.degree k) : ℝ) + 1) else 0) ≤
        (G.degree i : ℝ) / ((G.degree i : ℝ) + 1) := by
  have hterm : ∀ k ∈ Finset.univ.erase i,
      (if G.Adj i k then 1 / ((max (G.degree i) (G.degree k) : ℝ) + 1) else 0) ≤
        if G.Adj i k then 1 / ((G.degree i : ℝ) + 1) else 0 := by
    intro k _
    split_ifs with hadj
    · have hmax : (G.degree i : ℝ) + 1 ≤ (max (G.degree i) (G.degree k) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.le_max_left _ _) 1
      exact one_div_le_one_div_of_le (by positivity) hmax
    · exact le_rfl
  calc
    ∑ k ∈ Finset.univ.erase i,
        (if G.Adj i k then 1 / ((max (G.degree i) (G.degree k) : ℝ) + 1) else 0)
      ≤ ∑ k ∈ Finset.univ.erase i, if G.Adj i k then 1 / ((G.degree i : ℝ) + 1) else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ k ∈ (Finset.univ.erase i).filter (G.Adj i), 1 / ((G.degree i : ℝ) + 1) := by
        rw [Finset.sum_filter]
    _ = (((Finset.univ.erase i).filter (G.Adj i)).card : ℝ) * (1 / ((G.degree i : ℝ) + 1)) := by
        simp
    _ = (G.degree i : ℝ) / ((G.degree i : ℝ) + 1) := by
        have hfilt : (Finset.univ.erase i).filter (G.Adj i) = G.neighborFinset i := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
        rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, div_eq_mul_inv]
        ring

/-- Every entry of the Metropolis–Hastings matrix is nonnegative. -/
theorem metropolisHastingsMatrix_nonneg {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (G : SimpleGraph Reg) [DecidableRel G.Adj] (i j : Reg) :
    0 ≤ metropolisHastingsMatrix G i j := by
  by_cases hij : i = j
  · subst hij
    rw [metropolisHastingsMatrix_apply_self]
    have hsum := sum_offDiag_metropolisHastings_le G i
    have hpos : (0 : ℝ) < (G.degree i : ℝ) + 1 := by positivity
    have hlt : (G.degree i : ℝ) / ((G.degree i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    linarith
  · rw [metropolisHastingsMatrix_apply_of_ne G hij]
    split_ifs <;> positivity

/-- Every diagonal entry of the Metropolis–Hastings matrix is at least `1 / |Reg|`. -/
theorem metropolisHastingsMatrix_diag_ge {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (G : SimpleGraph Reg) [DecidableRel G.Adj] (i : Reg) :
    (1 : ℝ) / Fintype.card Reg ≤ metropolisHastingsMatrix G i i := by
  rw [metropolisHastingsMatrix_apply_self]
  have hsum := sum_offDiag_metropolisHastings_le G i
  have hdeg : (G.degree i : ℝ) + 1 ≤ Fintype.card Reg := by
    exact_mod_cast Nat.succ_le_of_lt (G.degree_lt_card_verts i)
  have hpos : (0 : ℝ) < (G.degree i : ℝ) + 1 := by positivity
  have hdiv : 1 - (G.degree i : ℝ) / ((G.degree i : ℝ) + 1) = 1 / ((G.degree i : ℝ) + 1) := by
    field_simp [hpos.ne']
    ring
  have hinv : (1 : ℝ) / Fintype.card Reg ≤ 1 / ((G.degree i : ℝ) + 1) :=
    one_div_le_one_div_of_le hpos hdeg
  linarith

/-- Every edge entry of the Metropolis–Hastings matrix is at least `1 / |Reg|`. -/
theorem metropolisHastingsMatrix_adj_ge {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (G : SimpleGraph Reg) [DecidableRel G.Adj] {i j : Reg} (hadj : G.Adj i j) :
    (1 : ℝ) / Fintype.card Reg ≤ metropolisHastingsMatrix G i j := by
  simp only [metropolisHastingsMatrix_apply_of_ne G (G.ne_of_adj hadj), hadj, ↓reduceIte]
  have hmax : (max (G.degree i) (G.degree j) : ℝ) + 1 ≤ Fintype.card Reg := by
    have hlt : max (G.degree i) (G.degree j) < Fintype.card Reg :=
      max_lt (G.degree_lt_card_verts i) (G.degree_lt_card_verts j)
    exact_mod_cast Nat.succ_le_of_lt hlt
  exact one_div_le_one_div_of_le (by positivity) hmax

/-- The Metropolis–Hastings matrix of any finite simple graph is doubly stochastic. -/
theorem metropolisHastingsMatrix_mem_doublyStochastic {Reg : Type*} [Fintype Reg]
    [DecidableEq Reg] (G : SimpleGraph Reg) [DecidableRel G.Adj] :
    metropolisHastingsMatrix G ∈ doublyStochastic ℝ Reg := by
  rw [mem_doublyStochastic]
  refine ⟨metropolisHastingsMatrix_nonneg G, ?_, ?_⟩
  · ext i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      metropolisHastingsMatrix_apply_self]
    have herase : ∑ j ∈ Finset.univ.erase i, metropolisHastingsMatrix G i j =
        ∑ k ∈ Finset.univ.erase i,
          (if G.Adj i k then 1 / ((max (G.degree i) (G.degree k) : ℝ) + 1) else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact metropolisHastingsMatrix_apply_of_ne G (Finset.ne_of_mem_erase hj).symm
    linarith
  · ext j
    simp only [vecMul, dotProduct, Pi.one_apply, one_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hsymm : ∀ i, metropolisHastingsMatrix G i j = metropolisHastingsMatrix G j i := fun i ↦
      congrFun (congrFun (metropolisHastingsMatrix_isSymm G) j) i
    simp_rw [hsymm]
    rw [metropolisHastingsMatrix_apply_self]
    have herase : ∑ i ∈ Finset.univ.erase j, metropolisHastingsMatrix G j i =
        ∑ k ∈ Finset.univ.erase j,
          (if G.Adj j k then 1 / ((max (G.degree j) (G.degree k) : ℝ) + 1) else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact metropolisHastingsMatrix_apply_of_ne G (Finset.ne_of_mem_erase hi).symm
    linarith

/-- Every edge of `G` belongs to the directed `γ`-threshold graph of
`metropolisHastingsMatrix G` for `γ = 1 / (2 * |Reg| + 2)`. -/
theorem le_thresholdGraph_metropolisHastingsMatrix {Reg : Type*} [Fintype Reg]
    [DecidableEq Reg] (G : SimpleGraph Reg) [DecidableRel G.Adj] {j i : Reg} (hadj : G.Adj j i) :
    thresholdGraph (metropolisHastingsMatrix G) (1 / (2 * (Fintype.card Reg : ℝ) + 2)) j i := by
  have hcard : (0 : ℝ) < Fintype.card Reg := by
    have : Nonempty Reg := ⟨i⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hγ : 1 / (2 * (Fintype.card Reg : ℝ) + 2) < (1 : ℝ) / Fintype.card Reg :=
    one_div_lt_one_div_of_lt hcard (by linarith)
  exact lt_of_lt_of_le hγ (metropolisHastingsMatrix_adj_ge G ((G.adj_comm j i).mp hadj))

/-- A persistently `B`-connected network `G` yields a valid mixing matrix sequence via the
Metropolis–Hastings construction (Section IV-B). -/
theorem isMixingMatrixSeq_metropolisHastings {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    [Nonempty Reg] (G : ℕ → SimpleGraph Reg) [∀ t, DecidableRel (G t).Adj] {B : ℕ}
    (hG : IsBConnected G B) :
    IsMixingMatrixSeq (fun t ↦ metropolisHastingsMatrix (G t))
      (1 / (2 * (Fintype.card Reg : ℝ) + 2)) B := by
  have hcard : (0 : ℝ) < Fintype.card Reg := Nat.cast_pos.mpr Fintype.card_pos
  have hγ : 1 / (2 * (Fintype.card Reg : ℝ) + 2) < (1 : ℝ) / Fintype.card Reg :=
    one_div_lt_one_div_of_lt hcard (by linarith)
  refine ⟨by positivity, ?_, hG.1, ?_, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · intro t
    exact metropolisHastingsMatrix_mem_doublyStochastic (G t)
  · intro t i
    exact lt_of_lt_of_le hγ (metropolisHastingsMatrix_diag_ge (G t) i)
  · intro t ht
    let r₀ : Reg := Classical.arbitrary Reg
    refine ⟨r₀, fun v ↦ ?_⟩
    obtain ⟨w⟩ := (hG.2 t ht).preconnected r₀ v
    have hwalk : ∀ {a b : Reg},
        (⨆ τ ∈ Finset.Icc (t * B + 1) ((t + 1) * B), G τ).Walk a b →
          Relation.ReflTransGen
            (fun j i ↦ ∃ τ ∈ Finset.Icc (t * B + 1) ((t + 1) * B),
              thresholdGraph (metropolisHastingsMatrix (G τ))
                (1 / (2 * (Fintype.card Reg : ℝ) + 2)) j i) a b := by
      intro a b w'
      induction w' with
      | nil => exact Relation.ReflTransGen.refl
      | @cons a b c hadj _ ih =>
        simp only [SimpleGraph.iSup_adj] at hadj
        rcases hadj with ⟨τ, hτ, hadj_τ⟩
        exact Relation.ReflTransGen.head
          ⟨τ, hτ, le_thresholdGraph_metropolisHastingsMatrix (G τ) hadj_τ⟩ ih
    exact hwalk w

/-- Non-vacuity example for asymmetric directed mixing networks: the constant `3`-cycle doubly
stochastic matrix `W = (1 / 2) • I₃ + (1 / 2) • P_cycle` satisfies `IsMixingMatrixSeq W (1 / 4) 1`
while its `γ`-threshold graph is strictly directed (not symmetric). -/
theorem isMixingMatrixSeq_directedCycle3 :
    let W : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦
      Matrix.of fun i j ↦ if i = j ∨ i = j + 1 then (1 / 2 : ℝ) else 0
    IsMixingMatrixSeq W (1 / 4) 1 ∧
      ∃ t i j, thresholdGraph (W t) (1 / 4) j i ∧ ¬ thresholdGraph (W t) (1 / 4) i j := by
  intro W
  refine ⟨⟨by norm_num, by norm_num, Nat.zero_lt_one, ?_, ?_, ?_⟩, 0, 1, 0, ?_, ?_⟩
  · intro _
    rw [mem_doublyStochastic]
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W]
    · ext i; fin_cases i <;> simp [W, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · ext j; fin_cases j <;> simp [W, vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro _ i; fin_cases i <;> simp [W] <;> norm_num
  · intro t _
    refine ⟨0, fun v ↦ ?_⟩
    have h01 : ∃ τ ∈ Finset.Icc (t * 1 + 1) ((t + 1) * 1), thresholdGraph (W τ) (1 / 4) 0 1 :=
      ⟨t * 1 + 1, Finset.left_mem_Icc.mpr (by omega), by simp [W]; norm_num⟩
    have h12 : ∃ τ ∈ Finset.Icc (t * 1 + 1) ((t + 1) * 1), thresholdGraph (W τ) (1 / 4) 1 2 :=
      ⟨t * 1 + 1, Finset.left_mem_Icc.mpr (by omega), by simp [W]; norm_num⟩
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
  · simp [W]; norm_num
  · simp [W]

/-! ### 3. Deterministic Robbins–Siegmund Sequence Convergence -/

/-- Deterministic Robbins–Siegmund convergence lemma (Proposition 2):
if `V, a, b, c ≥ 0` satisfy `V (t + 1) ≤ (1 + a t) * V t - b t + c t` with `Summable a` and
`Summable c`, then `V t` converges to a nonnegative limit and `Summable b`. -/
theorem robbins_siegmund_deterministic {V a b c : ℕ → ℝ}
    (hV : ∀ t, 0 ≤ V t) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hc : ∀ t, 0 ≤ c t)
    (hrec : ∀ t, V (t + 1) ≤ (1 + a t) * V t - b t + c t)
    (ha_sum : Summable a) (hc_sum : Summable c) :
    (∃ L : ℝ, 0 ≤ L ∧ Tendsto V atTop (𝓝 L)) ∧ Summable b := by
  let Q : ℕ → ℝ := fun t ↦ ∏ k ∈ Finset.range t, (1 + a k)
  let P : ℕ → ℝ := fun t ↦ ∏ k ∈ Finset.range t, (1 + a k)⁻¹
  let MQ : ℝ := Real.exp (∑' k, a k)
  have hQ_pos : ∀ t, 0 < Q t := fun t ↦
    Finset.prod_pos fun k _ ↦ by linarith [ha k]
  have hP_pos : ∀ t, 0 < P t := fun t ↦
    Finset.prod_pos fun k _ ↦ inv_pos.mpr (by linarith [ha k])
  have hPQ : ∀ t, Q t * P t = 1 := fun t ↦ by
    simp only [Q, P, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ ↦ mul_inv_cancel₀ (by linarith [ha k])
  have hQ_le_MQ : ∀ t, Q t ≤ MQ := by
    intro t
    have hQ_exp : Q t ≤ Real.exp (∑ k ∈ Finset.range t, a k) := by
      induction t with
      | zero => simp [Q]
      | succ t ih =>
        simp only [Q, Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
        exact mul_le_mul ih (by linarith [Real.add_one_le_exp (a t)])
          (by linarith [ha t]) (Real.exp_nonneg _)
    exact le_trans hQ_exp (Real.exp_le_exp.mpr (ha_sum.sum_le_tsum _ (fun k _ ↦ ha k)))
  have hP_le_one : ∀ t, P t ≤ 1 := by
    intro t
    induction t with
    | zero => simp [P]
    | succ t ih =>
      simp only [P, Finset.prod_range_succ]
      calc
        (∏ x ∈ Finset.range t, (1 + a x)⁻¹) * (1 + a t)⁻¹
          ≤ 1 * 1 := mul_le_mul ih (inv_le_one_of_one_le₀ (by linarith [ha t]))
            (inv_nonneg.mpr (by linarith [ha t])) zero_le_one
        _ = 1 := mul_one 1
  have hMQ_inv_le_P : ∀ t, MQ⁻¹ ≤ P t := by
    intro t
    have h1 : MQ⁻¹ ≤ (Q t)⁻¹ := inv_anti₀ (hQ_pos t) (hQ_le_MQ t)
    have h2 : P t = (Q t)⁻¹ := eq_inv_of_mul_eq_one_right (hPQ t)
    linarith
  let Bsum : ℕ → ℝ := fun t ↦ ∑ k ∈ Finset.range t, P (k + 1) * b k
  let Csum : ℕ → ℝ := fun t ↦ ∑ k ∈ Finset.range t, c k
  let S : ℕ → ℝ := fun t ↦ P t * V t + Bsum t - Csum t
  have hS_anti : Antitone S := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have hP_succ : P (t + 1) = P t * (1 + a t)⁻¹ := by
      simp only [P, Finset.prod_range_succ]
    have hP_mul : P (t + 1) * (1 + a t) = P t := by
      rw [hP_succ, mul_assoc, inv_mul_cancel₀ (by linarith [ha t]), mul_one]
    have hstep : P (t + 1) * V (t + 1) ≤ P t * V t - P (t + 1) * b t + c t := by
      calc
        P (t + 1) * V (t + 1)
          ≤ P (t + 1) * ((1 + a t) * V t - b t + c t) :=
            mul_le_mul_of_nonneg_left (hrec t) (hP_pos (t + 1)).le
        _ = (P (t + 1) * (1 + a t)) * V t - P (t + 1) * b t + P (t + 1) * c t := by ring
        _ = P t * V t - P (t + 1) * b t + P (t + 1) * c t := by rw [hP_mul]
        _ ≤ P t * V t - P (t + 1) * b t + 1 * c t :=
            add_le_add_right (mul_le_mul_of_nonneg_right (hP_le_one (t + 1)) (hc t)) _
        _ = P t * V t - P (t + 1) * b t + c t := by ring
    simp only [S, Bsum, Csum, Finset.sum_range_succ]
    linarith
  have hB_nonneg : ∀ t, 0 ≤ Bsum t := fun t ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP_pos (k + 1)).le (hb k)
  have hC_le : ∀ t, Csum t ≤ ∑' k, c k := fun t ↦
    hc_sum.sum_le_tsum _ (fun k _ ↦ hc k)
  have hS_bdd : BddBelow (Set.range S) := by
    refine ⟨-(∑' k, c k), ?_⟩
    rintro _ ⟨t, rfl⟩
    have hPV : 0 ≤ P t * V t := mul_nonneg (hP_pos t).le (hV t)
    have hBt : 0 ≤ Bsum t := hB_nonneg t
    have hCt : Csum t ≤ ∑' k, c k := hC_le t
    simp only [S]
    linarith
  have hS_tendsto : Tendsto S atTop (𝓝 (⨅ t, S t)) := tendsto_atTop_ciInf hS_anti hS_bdd
  have hPb_sum : Summable (fun k ↦ P (k + 1) * b k) := by
    refine summable_of_sum_range_le (c := S 0 + ∑' k, c k)
      (fun k ↦ mul_nonneg (hP_pos (k + 1)).le (hb k)) ?_
    intro t
    have hSt_le : S t ≤ S 0 := hS_anti (Nat.zero_le t)
    have hPV : 0 ≤ P t * V t := mul_nonneg (hP_pos t).le (hV t)
    have hCt : Csum t ≤ ∑' k, c k := hC_le t
    change Bsum t ≤ S 0 + ∑' k, c k
    simp only [S] at hSt_le
    linarith
  have hb_sum : Summable b := by
    refine Summable.of_nonneg_of_le hb (fun k ↦ ?_) (hPb_sum.mul_left MQ)
    have h1 : MQ⁻¹ * b k ≤ P (k + 1) * b k :=
      mul_le_mul_of_nonneg_right (hMQ_inv_le_P (k + 1)) (hb k)
    have hMQ_pos : 0 < MQ := Real.exp_pos _
    calc
      b k = MQ * (MQ⁻¹ * b k) := by field_simp [hMQ_pos.ne']
      _ ≤ MQ * (P (k + 1) * b k) := mul_le_mul_of_nonneg_left h1 hMQ_pos.le
  have hPV_tendsto : Tendsto (fun t ↦ P t * V t) atTop
      (𝓝 ((⨅ t, S t) - (∑' k, P (k + 1) * b k) + (∑' k, c k))) := by
    have heq : (fun t ↦ P t * V t) = fun t ↦ S t - Bsum t + Csum t := by
      ext t; dsimp [S]; ring
    rw [heq]
    exact (hS_tendsto.sub hPb_sum.tendsto_sum_tsum_nat).add hc_sum.tendsto_sum_tsum_nat
  have hQ_mono : Monotone Q := by
    refine monotone_nat_of_le_succ fun t ↦ ?_
    simp only [Q, Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hQ_pos t).le (by linarith [ha t])
  have hQ_bdd : BddAbove (Set.range Q) := by
    refine ⟨MQ, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hQ_le_MQ t
  have hQ_tendsto : Tendsto Q atTop (𝓝 (⨆ t, Q t)) := tendsto_atTop_ciSup hQ_mono hQ_bdd
  have hV_tendsto : Tendsto V atTop
      (𝓝 ((⨆ t, Q t) * ((⨅ t, S t) - (∑' k, P (k + 1) * b k) + (∑' k, c k)))) := by
    have heq : V = fun t ↦ Q t * (P t * V t) := by
      ext t
      rw [← mul_assoc, hPQ t, one_mul]
    rw [heq]
    exact hQ_tendsto.mul hPV_tendsto
  refine ⟨⟨_, ?_, hV_tendsto⟩, hb_sum⟩
  exact ge_of_tendsto' hV_tendsto hV

/-! ### 4. Discrete-Time Boundedness Lemma -/

/-- Uniform boundedness of discrete-time one-sided dissipative dynamics under `ℓ¹` perturbations
(Lemma 5). -/
theorem bounded_of_dissipative_step {u η w : ℕ → ℝ} {H : ℝ → ℝ} {zStar Mη MH Ω : ℝ}
    (hη_nonneg : ∀ t, 0 ≤ η t) (hη_bdd : ∀ t, η t ≤ Mη)
    (hH_bdd : ∀ z, |H z| ≤ MH) (hdiss : ∀ z, 0 ≤ (z - zStar) * H z)
    (hw_sum : ∀ N, ∑ t ∈ Finset.range N, |w t| ≤ Ω)
    (hrec : ∀ t, u (t + 1) = u t - η t * H (u t) + w t) :
    ∃ B : ℝ, ∀ t, |u t| ≤ B := by
  have hMη_nonneg : 0 ≤ Mη := le_trans (hη_nonneg 0) (hη_bdd 0)
  have hMH_nonneg : 0 ≤ MH := le_trans (abs_nonneg (H 0)) (hH_bdd 0)
  let U : ℝ := max (u 0) (zStar + Mη * MH)
  let L : ℝ := min (u 0) (zStar - Mη * MH)
  have hstep_abs : ∀ t, |η t * H (u t)| ≤ Mη * MH := fun t ↦ by
    rw [abs_mul, abs_of_nonneg (hη_nonneg t)]
    exact mul_le_mul (hη_bdd t) (hH_bdd (u t)) (abs_nonneg _) hMη_nonneg
  have hupper : ∀ t, u t ≤ U + ∑ k ∈ Finset.range t, |w k| := by
    intro t
    induction t with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact le_max_left _ _
    | succ t ih =>
      rw [hrec t, Finset.sum_range_succ]
      have hwt : w t ≤ |w t| := le_abs_self (w t)
      by_cases hgt : zStar < u t
      · have hH_nonneg : 0 ≤ H (u t) :=
          nonneg_of_mul_nonneg_right (hdiss (u t)) (sub_pos.mpr hgt)
        have hstep : 0 ≤ η t * H (u t) := mul_nonneg (hη_nonneg t) hH_nonneg
        linarith
      · push Not at hgt
        have hstep : -(η t * H (u t)) ≤ Mη * MH := le_trans (neg_le_abs _) (hstep_abs t)
        have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range t, |w k| :=
          Finset.sum_nonneg fun k _ ↦ abs_nonneg _
        have hzU : zStar + Mη * MH ≤ U := le_max_right _ _
        linarith
  have hlower : ∀ t, L - ∑ k ∈ Finset.range t, |w k| ≤ u t := by
    intro t
    induction t with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      exact min_le_left _ _
    | succ t ih =>
      rw [hrec t, Finset.sum_range_succ]
      have hwt : -|w t| ≤ w t := neg_abs_le (w t)
      by_cases hlt : u t < zStar
      · have hH_nonpos : H (u t) ≤ 0 :=
          nonpos_of_mul_nonneg_right (hdiss (u t)) (sub_neg.mpr hlt)
        have hstep : η t * H (u t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hη_nonneg t) hH_nonpos
        linarith
      · push Not at hlt
        have hstep : η t * H (u t) ≤ Mη * MH := le_of_abs_le (hstep_abs t)
        have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range t, |w k| :=
          Finset.sum_nonneg fun k _ ↦ abs_nonneg _
        have hLz : L ≤ zStar - Mη * MH := min_le_right _ _
        linarith
  refine ⟨max (U + Ω) (-(L - Ω)), fun t ↦ ?_⟩
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := hlower t
    have h2 := hw_sum t
    have h3 : -(L - Ω) ≤ max (U + Ω) (-(L - Ω)) := le_max_right _ _
    linarith
  · have h1 := hupper t
    have h2 := hw_sum t
    have h3 : U + Ω ≤ max (U + Ω) (-(L - Ω)) := le_max_left _ _
    linarith

/-! ### 5. Consensus Contraction and Rate Bounds -/

/-- Arithmetic mean `(1 / n) ∑ i, v i` of a vector `v : Reg → ℝ` (Section IV-A). -/
@[expose] noncomputable def vecMean {Reg : Type*} [Fintype Reg] (v : Reg → ℝ) : ℝ :=
  (∑ i, v i) / (Fintype.card Reg : ℝ)

theorem vecMean_def {Reg : Type*} [Fintype Reg] (v : Reg → ℝ) :
    vecMean v = (∑ i, v i) / (Fintype.card Reg : ℝ) :=
  rfl

/-- Oscillation `max_i v i - min_i v i` of a vector `v : Reg → ℝ` on a nonempty finite index
set. -/
@[expose] noncomputable def vecOsc {Reg : Type*} [Fintype Reg] [Nonempty Reg] (v : Reg → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v

theorem vecOsc_def {Reg : Type*} [Fintype Reg] [Nonempty Reg] (v : Reg → ℝ) :
    vecOsc v = Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v :=
  rfl

/-- Multiplication by a doubly stochastic matrix preserves the vector arithmetic mean. -/
@[simp]
theorem vecMean_doublyStochastic_mulVec {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    {W : Matrix Reg Reg ℝ} (hW : W ∈ doublyStochastic ℝ Reg) (v : Reg → ℝ) :
    vecMean (W *ᵥ v) = vecMean v := by
  simp [vecMean, sum_mulVec_of_mem_doublyStochastic hW]

/-- Every coordinate's deviation from `vecMean v` is bounded by the vector oscillation
`vecOsc v`. -/
theorem abs_sub_vecMean_le_vecOsc {Reg : Type*} [Fintype Reg] [Nonempty Reg]
    (v : Reg → ℝ) (i : Reg) :
    |v i - vecMean v| ≤ vecOsc v := by
  let m := Finset.univ.inf' Finset.univ_nonempty v
  let M := Finset.univ.sup' Finset.univ_nonempty v
  have hcard : (0 : ℝ) < Fintype.card Reg := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_lo : (Fintype.card Reg : ℝ) * m ≤ ∑ j, v j := by
    have hconst : (∑ _j : Reg, m) = (Fintype.card Reg : ℝ) * m := by simp
    exact hconst ▸ Finset.sum_le_sum fun j _ ↦ Finset.inf'_le v (Finset.mem_univ j)
  have hsum_hi : ∑ j, v j ≤ (Fintype.card Reg : ℝ) * M := by
    have hconst : (∑ _j : Reg, M) = (Fintype.card Reg : ℝ) * M := by simp
    exact hconst ▸ Finset.sum_le_sum fun j _ ↦ Finset.le_sup' v (Finset.mem_univ j)
  have hmean_lo : m ≤ vecMean v := (le_div_iff₀ hcard).mpr (by simpa [mul_comm] using hsum_lo)
  have hmean_hi : vecMean v ≤ M := (div_le_iff₀ hcard).mpr (by simpa [mul_comm] using hsum_hi)
  have hvi_lo : m ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
  have hvi_hi : v i ≤ M := Finset.le_sup' v (Finset.mem_univ i)
  rw [abs_le, vecOsc]
  exact ⟨by linarith, by linarith⟩

private noncomputable def transMat {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (W : ℕ → Matrix Reg Reg ℝ) (a : ℕ) : ℕ → Matrix Reg Reg ℝ
  | 0 => 1
  | k + 1 => W (a + k) * transMat W a k

private lemma transMat_mem_doublyStochastic {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    {W : ℕ → Matrix Reg Reg ℝ} (hW : ∀ t, W t ∈ doublyStochastic ℝ Reg) (a k : ℕ) :
    transMat W a k ∈ doublyStochastic ℝ Reg := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih => exact Submonoid.mul_mem _ (hW (a + k)) ih

private lemma transMat_add {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (W : ℕ → Matrix Reg Reg ℝ) (a k m : ℕ) :
    transMat W a (k + m) = transMat W (a + k) m * transMat W a k := by
  induction m with
  | zero => simp [transMat]
  | succ m ih =>
    rw [← Nat.add_assoc, transMat, transMat, ih, ← Matrix.mul_assoc, Nat.add_assoc]

private lemma transMat_step_ge {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    {W : ℕ → Matrix Reg Reg ℝ} (hW : ∀ t, W t ∈ doublyStochastic ℝ Reg)
    (a k : ℕ) (i r j : Reg) :
    W (a + k) i r * transMat W a k r j ≤ transMat W a (k + 1) i j := by
  simp only [transMat, Matrix.mul_apply]
  refine Finset.single_le_sum (f := fun u ↦ W (a + k) i u * transMat W a k u j)
    (fun u _ ↦ ?_) (Finset.mem_univ r)
  exact mul_nonneg (nonneg_of_mem_doublyStochastic (hW (a + k)))
    (nonneg_of_mem_doublyStochastic (transMat_mem_doublyStochastic hW a k))

private lemma transMat_add_entry_ge {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    {W : ℕ → Matrix Reg Reg ℝ} (hW : ∀ t, W t ∈ doublyStochastic ℝ Reg)
    (a k m : ℕ) (i r j : Reg) :
    transMat W (a + k) m i r * transMat W a k r j ≤ transMat W a (k + m) i j := by
  rw [transMat_add, Matrix.mul_apply]
  refine Finset.single_le_sum
    (f := fun u ↦ transMat W (a + k) m i u * transMat W a k u j)
    (fun u _ ↦ ?_) (Finset.mem_univ r)
  exact mul_nonneg
    (nonneg_of_mem_doublyStochastic (transMat_mem_doublyStochastic hW (a + k) m))
    (nonneg_of_mem_doublyStochastic (transMat_mem_doublyStochastic hW a k))

private lemma transMat_diag_ge_pow {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    {W : ℕ → Matrix Reg Reg ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hW : ∀ t, W t ∈ doublyStochastic ℝ Reg) (hdiag : ∀ t i, γ < W t i i)
    (a d : ℕ) (i : Reg) :
    γ ^ d ≤ transMat W a d i i := by
  induction d with
  | zero => simp [transMat]
  | succ d ih =>
    rw [pow_succ']
    calc
      γ * γ ^ d ≤ W (a + d) i i * transMat W a d i i :=
        mul_le_mul (hdiag (a + d) i).le ih (pow_nonneg hγ.le d) (by linarith [hdiag (a + d) i])
      _ ≤ transMat W a (d + 1) i i := transMat_step_ge hW a d i i i

private lemma transMat_block_edge {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    {W : ℕ → Matrix Reg Reg ℝ} {γ : ℝ} {B : ℕ}
    (hmix : IsMixingMatrixSeq W γ B) (r₀ : ℕ)
    {S : Finset Reg} (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    ∃ r ∈ S, ∃ i ∉ S,
      (γ / (Fintype.card Reg : ℝ) ^ 2) ^ (2 * B + 1) ≤ transMat W r₀ (2 * B + 1) i r := by
  have : Nonempty Reg := ⟨hSne.choose⟩
  rcases hmix with ⟨hγ0, hγ1, hB, hW, hdiag, hconn⟩
  have hn_pos : (0 : ℝ) < Fintype.card Reg := Nat.cast_pos.mpr Fintype.card_pos
  let γ' : ℝ := γ / (Fintype.card Reg : ℝ) ^ 2
  have hγ'0 : 0 < γ' := div_pos hγ0 (sq_pos_of_pos hn_pos)
  have hγ'_le : γ' ≤ γ := div_le_self hγ0.le (by
    have h1 : (1 : ℝ) ≤ Fintype.card Reg := by exact_mod_cast Fintype.card_pos
    nlinarith)
  have hdiag' : ∀ t i, γ' < W t i i := fun t i ↦ lt_of_le_of_lt hγ'_le (hdiag t i)
  let m := r₀ / B + 1
  let E_union : Reg → Reg → Prop := fun j i ↦
    ∃ τ ∈ Finset.Icc (m * B + 1) ((m + 1) * B), thresholdGraph (W τ) γ j i
  have hcomp : ((S : Set Reg)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]; exact fun h ↦ hSnu (Finset.coe_eq_univ.mp h)
  rcases hconn m (Nat.succ_pos _) with ⟨root, hroot⟩
  have hcross_pred : ∀ (Q : Reg → Prop) {a b : Reg},
      Relation.ReflTransGen E_union a b → Q a → ¬ Q b →
      ∃ x, Q x ∧ ∃ y, ¬ Q y ∧ E_union x y := by
    intro Q a b p; induction p with
    | refl => intro ha hb; exact absurd ha hb
    | @tail b c _ hcb ih =>
      intro ha hb; by_cases hc : Q b
      · exact ⟨b, hc, c, hb, hcb⟩
      · exact ih ha hc
  have hexists_edge : ∃ r ∈ S, ∃ i ∉ S, ∃ τ ∈ Finset.Icc (m * B + 1) ((m + 1) * B),
      γ' ≤ W τ i r := by
    by_cases hrootS : root ∈ S
    · rcases hcomp with ⟨v, hv⟩
      rcases hcross_pred (· ∈ S) (hroot v) hrootS hv with ⟨r, hr, i, hi, τ, hτ, hadj_τ⟩
      exact ⟨r, hr, i, hi, τ, hτ, le_trans hγ'_le (le_of_lt hadj_τ)⟩
    · rcases hSne with ⟨v, hv⟩
      rcases hcross_pred (· ∉ S) (hroot v) hrootS (not_not.mpr hv) with
        ⟨u, hu, w, hw, τ, hτ, hadj_τ⟩
      have hw : w ∈ S := not_not.mp hw
      rcases mem_doublyStochastic.mp (hW τ) with ⟨hnonneg, hrow, hcol⟩
      have hrow_sum : ∀ a, ∑ b : Reg, W τ a b = 1 := fun a ↦ by
        simpa [mulVec, dotProduct] using congrFun hrow a
      have hcol_sum : ∀ b, ∑ a : Reg, W τ a b = 1 := fun b ↦ by
        simpa [vecMul, dotProduct] using congrFun hcol b
      have hsplit_col : ∑ b ∈ S, ∑ a : Reg, W τ a b =
          (∑ b ∈ S, ∑ a ∈ Finset.univ \ S, W τ a b) + ∑ b ∈ S, ∑ a ∈ S, W τ a b := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_sdiff (Finset.subset_univ S)).symm
      have hsplit_row : ∑ a ∈ S, ∑ b : Reg, W τ a b =
          (∑ a ∈ S, ∑ b ∈ Finset.univ \ S, W τ a b) + ∑ a ∈ S, ∑ b ∈ S, W τ a b := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_sdiff (Finset.subset_univ S)).symm
      have hcut_eq : ∑ b ∈ S, ∑ a ∈ Finset.univ \ S, W τ a b =
          ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, W τ a b := by
        have hdiag_eq : ∑ b ∈ S, ∑ a ∈ S, W τ a b = ∑ a ∈ S, ∑ b ∈ S, W τ a b := Finset.sum_comm
        linarith [show ∑ b ∈ S, ∑ a : Reg, W τ a b = (S.card : ℝ) by simp [hcol_sum],
          show ∑ a ∈ S, ∑ b : Reg, W τ a b = (S.card : ℝ) by simp [hrow_sum]]
      have hcut_gt : γ < ∑ b ∈ S, ∑ a ∈ Finset.univ \ S, W τ a b := by
        rw [hcut_eq]
        have hu_mem : u ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        have h1 : W τ w u ≤ ∑ b ∈ Finset.univ \ S, W τ w b :=
          Finset.single_le_sum (fun b _ ↦ hnonneg w b) hu_mem
        have h2 : ∑ b ∈ Finset.univ \ S, W τ w b ≤ ∑ a ∈ S, ∑ b ∈ Finset.univ \ S, W τ a b :=
          Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnonneg a b) hw
        exact lt_of_lt_of_le hadj_τ (le_trans h1 h2)
      by_contra hno
      push Not at hno
      have hle_cut : ∑ b ∈ S, ∑ a ∈ Finset.univ \ S, W τ a b ≤ γ := by
        calc ∑ b ∈ S, ∑ a ∈ Finset.univ \ S, W τ a b
            ≤ ∑ _b ∈ S, ((Finset.univ \ S).card : ℝ) * γ' :=
              Finset.sum_le_sum fun b hb ↦ by
                calc ∑ a ∈ Finset.univ \ S, W τ a b
                    ≤ ∑ _a ∈ Finset.univ \ S, γ' :=
                      Finset.sum_le_sum fun a ha ↦
                        (hno b hb a (Finset.mem_sdiff.mp ha).2 τ hτ).le
                  _ = ((Finset.univ \ S).card : ℝ) * γ' := by simp
          _ = (S.card : ℝ) * ((Finset.univ \ S).card : ℝ) * γ' := by simp [mul_assoc]
          _ ≤ (Fintype.card Reg : ℝ) * (Fintype.card Reg : ℝ) * γ' := by
              have hS_le : (S.card : ℝ) ≤ Fintype.card Reg :=
                by exact_mod_cast Finset.card_le_univ S
              have hSc_le : ((Finset.univ \ S).card : ℝ) ≤ Fintype.card Reg :=
                by exact_mod_cast Finset.card_le_univ (Finset.univ \ S)
              gcongr
          _ = γ := by dsimp [γ']; field_simp [hn_pos.ne']
      linarith
  rcases hexists_edge with ⟨r, hr, i, hi, τ, hτ, hWri_le⟩
  rw [Finset.mem_Icc] at hτ
  have hr₀_lt_mB : r₀ < (r₀ / B + 1) * B := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ r₀ hB
  have hmB_le : (r₀ / B + 1) * B ≤ r₀ + B := by
    have hdiv : (r₀ / B) * B ≤ r₀ := Nat.div_mul_le_self r₀ B
    rw [Nat.add_mul, one_mul]; linarith
  have hτ_hi : τ ≤ (r₀ / B + 1) * B + B := by
    have heq : (m + 1) * B = (r₀ / B + 1) * B + B := by dsimp [m]; ring
    linarith [hτ.2]
  have hr₀_le_τ : r₀ ≤ τ := le_trans hr₀_lt_mB.le (le_trans (Nat.le_succ _) hτ.1)
  have hτ_le : τ ≤ r₀ + 2 * B := by
    rw [Nat.two_mul, ← Nat.add_assoc]
    exact le_trans hτ_hi (Nat.add_le_add_right hmB_le B)
  let s := τ - r₀
  have hs_le : s ≤ 2 * B := Nat.sub_le_of_le_add (by linarith)
  have hτ_eq : r₀ + s = τ := Nat.add_sub_of_le hr₀_le_τ
  have h2B1_eq : 2 * B + 1 = (s + 1) + (2 * B - s) := by omega
  have hstep1 : γ' ^ (s + 1) ≤ transMat W r₀ (s + 1) i r := by
    rw [pow_succ']
    calc γ' * γ' ^ s ≤ W (r₀ + s) i r * transMat W r₀ s r r :=
          mul_le_mul (hτ_eq ▸ hWri_le) (transMat_diag_ge_pow hγ'0 hW hdiag' r₀ s r)
            (pow_nonneg hγ'0.le s) (by linarith [hτ_eq ▸ hWri_le, hγ'0])
      _ ≤ transMat W r₀ (s + 1) i r := transMat_step_ge hW r₀ s i r r
  have hstep2 : γ' ^ (2 * B + 1) ≤ transMat W r₀ (2 * B + 1) i r := by
    rw [h2B1_eq, pow_add, mul_comm (γ' ^ (s + 1))]
    calc γ' ^ (2 * B - s) * γ' ^ (s + 1)
        ≤ transMat W (r₀ + (s + 1)) (2 * B - s) i i * transMat W r₀ (s + 1) i r :=
          mul_le_mul (transMat_diag_ge_pow hγ'0 hW hdiag' _ _ i) hstep1 (pow_nonneg hγ'0.le _)
            (nonneg_of_mem_doublyStochastic (transMat_mem_doublyStochastic hW _ _))
      _ ≤ transMat W r₀ ((s + 1) + (2 * B - s)) i r :=
          transMat_add_entry_ge hW r₀ (s + 1) (2 * B - s) i i r
  exact ⟨r, hr, i, hi, hstep2⟩

private lemma transMat_block_pos {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    {W : ℕ → Matrix Reg Reg ℝ} {γ : ℝ} {B : ℕ}
    (hmix : IsMixingMatrixSeq W γ B) (hn : 2 ≤ Fintype.card Reg) (a : ℕ) (i j : Reg) :
    (γ / (Fintype.card Reg : ℝ) ^ 2) ^ ((2 * B + 1) * (Fintype.card Reg - 1)) ≤
      transMat W a ((2 * B + 1) * (Fintype.card Reg - 1)) i j := by
  have hn_pos : (0 : ℝ) < Fintype.card Reg := by
    have : 0 < Fintype.card Reg := by omega
    exact Nat.cast_pos.mpr this
  let γ' : ℝ := γ / (Fintype.card Reg : ℝ) ^ 2
  have hγ'0 : 0 < γ' := div_pos hmix.1 (sq_pos_of_pos hn_pos)
  have hγ'_le : γ' ≤ γ := by
    have hsq1 : (1 : ℝ) ≤ (Fintype.card Reg : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ Fintype.card Reg := by exact_mod_cast (by omega : 1 ≤ Fintype.card Reg)
      nlinarith
    exact div_le_self hmix.1.le hsq1
  have hdiag' : ∀ t u, γ' < W t u u := fun t u ↦ lt_of_le_of_lt hγ'_le (hmix.2.2.2.2.1 t u)
  let L₀ : ℕ := 2 * B + 1
  let reach : ℕ → Finset Reg := fun k ↦
    Finset.univ.filter fun u ↦ γ' ^ (L₀ * k) ≤ transMat W a (L₀ * k) u j
  have hcard_ge : ∀ k, min (Fintype.card Reg) (k + 1) ≤ (reach k).card := by
    intro k
    induction k with
    | zero =>
      have hj : j ∈ reach 0 := by simp [reach, transMat]
      exact Nat.le_trans (Nat.min_le_right _ _) (Finset.card_pos.mpr ⟨j, hj⟩)
    | succ k ih =>
      have hsub : reach k ⊆ reach (k + 1) := by
        intro u hu
        simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hmul : L₀ * (k + 1) = L₀ * k + L₀ := by ring
        rw [hmul, pow_add, mul_comm (γ' ^ (L₀ * k))]
        calc
          γ' ^ L₀ * γ' ^ (L₀ * k)
            ≤ transMat W (a + L₀ * k) L₀ u u * transMat W a (L₀ * k) u j :=
              mul_le_mul (transMat_diag_ge_pow hγ'0 hmix.2.2.2.1 hdiag' _ _ u) hu
                (pow_nonneg hγ'0.le _)
                (nonneg_of_mem_doublyStochastic
                  (transMat_mem_doublyStochastic hmix.2.2.2.1 _ _))
          _ ≤ transMat W a (L₀ * k + L₀) u j :=
              transMat_add_entry_ge hmix.2.2.2.1 a (L₀ * k) L₀ u u j
      by_cases hfull : reach k = Finset.univ
      · have hfull' : reach (k + 1) = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (hfull ▸ Finset.mem_univ x)
        simp [hfull']
      · have hne : (reach k).Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le (Nat.lt_min.mpr ⟨by omega, Nat.succ_pos _⟩) ih)
        rcases transMat_block_edge hmix (a + L₀ * k) hne hfull with ⟨r, hr, u, hu, hedge⟩
        have hu_in : u ∈ reach (k + 1) := by
          simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have hmul : L₀ * (k + 1) = L₀ * k + L₀ := by ring
          rw [hmul, pow_add, mul_comm (γ' ^ (L₀ * k))]
          calc
            γ' ^ L₀ * γ' ^ (L₀ * k)
              ≤ transMat W (a + L₀ * k) L₀ u r * transMat W a (L₀ * k) r j :=
                mul_le_mul hedge hr (pow_nonneg hγ'0.le _)
                  (nonneg_of_mem_doublyStochastic
                    (transMat_mem_doublyStochastic hmix.2.2.2.1 _ _))
            _ ≤ transMat W a (L₀ * k + L₀) u j :=
                transMat_add_entry_ge hmix.2.2.2.1 a (L₀ * k) L₀ u r j
        have hlt_card : (reach k).card < (reach (k + 1)).card :=
          Finset.card_lt_card ⟨hsub, fun hle ↦ hu (hle hu_in)⟩
        have hmin : min (Fintype.card Reg) (k + 1) < Fintype.card Reg := by
          have hle : (reach k).card < Fintype.card Reg :=
            lt_of_le_of_ne (Finset.card_le_univ _) (fun h ↦ hfull (Finset.eq_univ_of_card _ h))
          exact lt_of_le_of_lt ih hle
        have hmin_eq : min (Fintype.card Reg) (k + 1) = k + 1 :=
          min_eq_right (Nat.le_of_lt ((min_lt_iff.mp hmin).resolve_left (lt_irrefl _)))
        rw [hmin_eq] at ih
        exact le_trans (Nat.min_le_right _ _) (Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt_card))
  have hreach_univ : reach (Fintype.card Reg - 1) = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    have h := hcard_ge (Fintype.card Reg - 1)
    have heq : min (Fintype.card Reg) (Fintype.card Reg - 1 + 1) = Fintype.card Reg := by
      rw [Nat.sub_add_cancel (by omega), min_self]
    rwa [heq] at h
  have hi : i ∈ reach (Fintype.card Reg - 1) := by rw [hreach_univ]; exact Finset.mem_univ i
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi

private lemma vecOsc_nonneg {Reg : Type*} [Fintype Reg] [Nonempty Reg] (v : Reg → ℝ) :
    0 ≤ vecOsc v := by
  rcases Classical.arbitrary Reg with i₀
  exact sub_nonneg.mpr ((Finset.inf'_le v (Finset.mem_univ i₀)).trans
    (Finset.le_sup' v (Finset.mem_univ i₀)))

private lemma vecOsc_add_le {Reg : Type*} [Fintype Reg] [Nonempty Reg] (u w : Reg → ℝ) :
    vecOsc (u + w) ≤ vecOsc u + vecOsc w := by
  simp only [vecOsc, Pi.add_apply]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i + w i) ≤
      Finset.univ.sup' Finset.univ_nonempty u + Finset.univ.sup' Finset.univ_nonempty w := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact add_le_add (Finset.le_sup' u (Finset.mem_univ i)) (Finset.le_sup' w (Finset.mem_univ i))
  have hinf : Finset.univ.inf' Finset.univ_nonempty u + Finset.univ.inf' Finset.univ_nonempty w ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i + w i) := by
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    exact add_le_add (Finset.inf'_le u (Finset.mem_univ i)) (Finset.inf'_le w (Finset.mem_univ i))
  linarith

private lemma vecOsc_sum_le {Reg ι : Type*} [Fintype Reg] [Nonempty Reg]
    (s : Finset ι) (f : ι → Reg → ℝ) :
    vecOsc (∑ k ∈ s, f k) ≤ ∑ k ∈ s, vecOsc (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecOsc]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine le_trans (vecOsc_add_le (f a) (∑ x ∈ s, f x)) ?_
    gcongr

private lemma vecOsc_neg_smul_le {Reg : Type*} [Fintype Reg] [Nonempty Reg]
    {c My : ℝ} (hc : 0 ≤ c) {y : Reg → ℝ} (hy : ∀ i, |y i| ≤ My) :
    vecOsc (-(c • y)) ≤ 2 * My * c := by
  simp only [vecOsc, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -(c * y i)) ≤ c * My := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have h1 : -My ≤ y i := le_trans (neg_le_neg (hy i)) (neg_abs_le (y i))
    nlinarith
  have hinf : -(c * My) ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ -(c * y i)) := by
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have h1 : y i ≤ My := le_trans (le_abs_self (y i)) (hy i)
    nlinarith
  linarith

private lemma vecOsc_doublyStochastic_mulVec_le {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    [Nonempty Reg] {P : Matrix Reg Reg ℝ} (hP : P ∈ doublyStochastic ℝ Reg) (v : Reg → ℝ) :
    vecOsc (P *ᵥ v) ≤ vecOsc v := by
  let m := Finset.univ.inf' Finset.univ_nonempty v
  let M := Finset.univ.sup' Finset.univ_nonempty v
  have hsup : Finset.univ.sup' Finset.univ_nonempty (P *ᵥ v) ≤ M := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simp only [mulVec, dotProduct]
    calc
      ∑ j, P i j * v j ≤ ∑ j, P i j * M :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' v (Finset.mem_univ j)) (nonneg_of_mem_doublyStochastic hP)
      _ = (∑ j, P i j) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [sum_row_of_mem_doublyStochastic hP i, one_mul]
  have hinf : m ≤ Finset.univ.inf' Finset.univ_nonempty (P *ᵥ v) := by
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    simp only [mulVec, dotProduct]
    calc
      m = (∑ j, P i j) * m := by rw [sum_row_of_mem_doublyStochastic hP i, one_mul]
      _ = ∑ j, P i j * m := Finset.sum_mul _ _ _
      _ ≤ ∑ j, P i j * v j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.inf'_le v (Finset.mem_univ j)) (nonneg_of_mem_doublyStochastic hP)
  simp only [vecOsc]
  linarith

private lemma vecOsc_strict_contraction {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    [Nonempty Reg] {P : Matrix Reg Reg ℝ} (hP : P ∈ doublyStochastic ℝ Reg)
    {δ : ℝ} (hδ_le : ∀ i j, δ ≤ P i j) (v : Reg → ℝ) :
    vecOsc (P *ᵥ v) ≤ max (1 - (Fintype.card Reg : ℝ) * δ) (1 / 2) * vecOsc v := by
  let m := Finset.univ.inf' Finset.univ_nonempty v
  let M := Finset.univ.sup' Finset.univ_nonempty v
  let n : ℝ := Fintype.card Reg
  have hupper : ∀ i, (P *ᵥ v) i ≤ (1 - n * δ) * M + δ * ∑ j, v j := by
    intro i
    have hsplit : (P *ᵥ v) i = ∑ j, (P i j - δ) * v j + δ * ∑ j, v j := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_coeff : ∑ j, (P i j - δ) = 1 - n * δ := by
      rw [Finset.sum_sub_distrib, sum_row_of_mem_doublyStochastic hP i]
      simp [n]
    rw [hsplit]
    have hle : ∑ j, (P i j - δ) * v j ≤ (∑ j, (P i j - δ)) * M := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' v (Finset.mem_univ j)) (sub_nonneg.mpr (hδ_le i j))
    rw [hsum_coeff] at hle
    linarith
  have hlower : ∀ i, (1 - n * δ) * m + δ * ∑ j, v j ≤ (P *ᵥ v) i := by
    intro i
    have hsplit : (P *ᵥ v) i = ∑ j, (P i j - δ) * v j + δ * ∑ j, v j := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_coeff : ∑ j, (P i j - δ) = 1 - n * δ := by
      rw [Finset.sum_sub_distrib, sum_row_of_mem_doublyStochastic hP i]
      simp [n]
    rw [hsplit]
    have hle : (∑ j, (P i j - δ)) * m ≤ ∑ j, (P i j - δ) * v j := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le v (Finset.mem_univ j)) (sub_nonneg.mpr (hδ_le i j))
    rw [hsum_coeff] at hle
    linarith
  have hsup : Finset.univ.sup' Finset.univ_nonempty (P *ᵥ v) ≤ (1 - n * δ) * M + δ * ∑ j, v j :=
    Finset.sup'_le _ _ fun i _ ↦ hupper i
  have hinf : (1 - n * δ) * m + δ * ∑ j, v j ≤ Finset.univ.inf' Finset.univ_nonempty (P *ᵥ v) :=
    Finset.le_inf' _ _ fun i _ ↦ hlower i
  have hosc : vecOsc (P *ᵥ v) ≤ (1 - n * δ) * vecOsc v := by
    simp only [vecOsc]
    linarith
  exact le_trans hosc (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecOsc_nonneg v))

private lemma x_add_eq_transMat {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    {W : ℕ → Matrix Reg Reg ℝ} {x y : ℕ → Reg → ℝ} {η : ℕ → ℝ}
    (hstep : ∀ t, x (t + 1) = W t *ᵥ x t - η t • y t) (a d : ℕ) :
    x (a + d) = transMat W a d *ᵥ x a -
      ∑ m ∈ Finset.range d, transMat W (a + m + 1) (d - 1 - m) *ᵥ (η (a + m) • y (a + m)) := by
  induction d with
  | zero => simp [transMat]
  | succ d ih =>
    rw [← Nat.add_assoc, hstep (a + d), ih,
      sub_eq_add_neg (transMat W a d *ᵥ x a), sub_eq_add_neg _ (η (a + d) • y (a + d)),
      Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    have hsum : W (a + d) *ᵥ
        ∑ m ∈ Finset.range d, transMat W (a + m + 1) (d - 1 - m) *ᵥ (η (a + m) • y (a + m)) =
        ∑ m ∈ Finset.range d, transMat W (a + m + 1) (d - m) *ᵥ (η (a + m) • y (a + m)) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [Matrix.mulVec_mulVec]
      have hd : d - m = (d - 1 - m) + 1 := by omega
      have ha : a + d = (a + m + 1) + (d - 1 - m) := by omega
      rw [hd, transMat, ha]
    rw [hsum, ← transMat, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, transMat, Matrix.one_mulVec, sub_eq_add_neg]
    abel

/-- Geometric consensus contraction bound for persistently `B`-connected doubly stochastic
dynamics with bounded perturbations (Lemma 4, geometric form). -/
theorem exists_geometric_consensus_bound {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    [Nonempty Reg] {W : ℕ → Matrix Reg Reg ℝ} {γ : ℝ} {B : ℕ}
    (hmix : IsMixingMatrixSeq W γ B) {y : ℕ → Reg → ℝ} {My : ℝ}
    (hy : ∀ t i, |y t i| ≤ My) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    {x : ℕ → Reg → ℝ} (hstep : ∀ t, x (t + 1) = W t *ᵥ x t - η t • y t) :
    ∃ C₀ C₁ ρ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ t i, |x t i - vecMean (x t)| ≤
        C₀ * ρ ^ t + C₁ * ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * η s := by
  by_cases hcard : Fintype.card Reg ≤ 1
  · have hsub : Subsingleton Reg := Fintype.card_le_one_iff_subsingleton.mp hcard
    refine ⟨0, 0, 1 / 2, le_rfl, le_rfl, by norm_num, by norm_num, fun t i ↦ ?_⟩
    have hmean : vecMean (x t) = x t i := by
      have hcard1 : Fintype.card Reg = 1 := le_antisymm hcard Fintype.card_pos
      simp [vecMean, hcard1, Fintype.sum_subsingleton _ i]
    simp [hmean]
  · push Not at hcard
    have hn : 2 ≤ Fintype.card Reg := hcard
    let L : ℕ := (2 * B + 1) * (Fintype.card Reg - 1)
    have hL_pos : 0 < L := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hL_real : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
    let δ : ℝ := (γ / (Fintype.card Reg : ℝ) ^ 2) ^ L
    have hδ_pos : 0 < δ :=
      pow_pos (div_pos hmix.1 (sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos))) L
    let q : ℝ := max (1 - (Fintype.card Reg : ℝ) * δ) (1 / 2)
    have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hq_lt_one : q < 1 := by
      have hn_pos : (0 : ℝ) < Fintype.card Reg := Nat.cast_pos.mpr Fintype.card_pos
      exact max_lt (by nlinarith) (by norm_num)
    let ρ : ℝ := q ^ ((1 : ℝ) / (L : ℝ))
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hq_pos _
    have hρ_lt_one : ρ < 1 := Real.rpow_lt_one hq_pos.le hq_lt_one (by positivity)
    have hρ_pow_L : ρ ^ L = q := by
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hL_real.ne',
        Real.rpow_one]
    have hblock_osc : ∀ a k v, vecOsc (transMat W a (k * L) *ᵥ v) ≤ q ^ k * vecOsc v := by
      intro a k v
      induction k with
      | zero => simp [transMat]
      | succ k ih =>
        have hmul : (k + 1) * L = k * L + L := by ring
        rw [hmul, transMat_add, ← Matrix.mulVec_mulVec, pow_succ']
        have h1 : vecOsc (transMat W (a + k * L) L *ᵥ (transMat W a (k * L) *ᵥ v)) ≤
            q * vecOsc (transMat W a (k * L) *ᵥ v) :=
          vecOsc_strict_contraction
            (transMat_mem_doublyStochastic hmix.2.2.2.1 (a + k * L) L)
            (transMat_block_pos hmix hn (a + k * L)) (transMat W a (k * L) *ᵥ v)
        have h2 : q * vecOsc (transMat W a (k * L) *ᵥ v) ≤ q * q ^ k * vecOsc v := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ih hq_pos.le
        exact le_trans h1 h2
    have htrans_osc : ∀ a d v, vecOsc (transMat W a d *ᵥ v) ≤ q⁻¹ * ρ ^ d * vecOsc v := by
      intro a d v
      have hdiv : d / L * L + d % L = d := by linarith [Nat.div_add_mod d L]
      have h1 : vecOsc (transMat W a d *ᵥ v) ≤ vecOsc (transMat W a (d / L * L) *ᵥ v) := by
        conv_lhs => rw [← hdiv]
        rw [transMat_add, ← Matrix.mulVec_mulVec]
        exact vecOsc_doublyStochastic_mulVec_le
          (transMat_mem_doublyStochastic hmix.2.2.2.1 _ _) _
      have h2 := le_trans h1 (hblock_osc a (d / L) v)
      have hd_le : d ≤ (d / L + 1) * L := by
        have hrem : d % L < L := Nat.mod_lt d hL_pos
        rw [Nat.add_mul, one_mul]
        omega
      have hpow_le : q ^ (d / L + 1) ≤ ρ ^ d := by
        calc
          q ^ (d / L + 1) = (ρ ^ L) ^ (d / L + 1) := by rw [hρ_pow_L]
          _ = ρ ^ ((d / L + 1) * L) := by rw [← pow_mul, mul_comm]
          _ ≤ ρ ^ d := pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le hd_le
      have hqk_le : q ^ (d / L) ≤ q⁻¹ * ρ ^ d := by
        rw [pow_succ'] at hpow_le
        calc
          q ^ (d / L) = q⁻¹ * (q * q ^ (d / L)) := by field_simp [hq_pos.ne']
          _ ≤ q⁻¹ * ρ ^ d := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hq_pos.le)
      exact le_trans h2 (mul_le_mul_of_nonneg_right hqk_le (vecOsc_nonneg v))
    have hMy_nonneg : 0 ≤ My := le_trans (abs_nonneg (y 0 (Classical.arbitrary Reg))) (hy 0 _)
    have hC₁_nonneg : 0 ≤ q⁻¹ * (2 * My) := by positivity
    refine ⟨q⁻¹ * vecOsc (x 0), q⁻¹ * (2 * My), ρ,
      mul_nonneg (inv_nonneg.mpr hq_pos.le) (vecOsc_nonneg _),
      hC₁_nonneg, hρ_pos, hρ_lt_one, fun t i ↦ ?_⟩
    refine le_trans (abs_sub_vecMean_le_vecOsc (x t) i) ?_
    have hxt : x t = transMat W 0 t *ᵥ x 0 +
        ∑ s ∈ Finset.range t,
          transMat W (s + 1) (t - 1 - s) *ᵥ (-(η s • y s)) := by
      have h0 := x_add_eq_transMat hstep 0 t
      simp only [Nat.zero_add, sub_eq_add_neg, ← Finset.sum_neg_distrib] at h0
      simpa only [Matrix.mulVec_neg] using h0
    rw [hxt]
    calc
      vecOsc (transMat W 0 t *ᵥ x 0 +
          ∑ s ∈ Finset.range t, transMat W (s + 1) (t - 1 - s) *ᵥ (-(η s • y s)))
        ≤ vecOsc (transMat W 0 t *ᵥ x 0) +
            vecOsc (∑ s ∈ Finset.range t, transMat W (s + 1) (t - 1 - s) *ᵥ (-(η s • y s))) :=
          vecOsc_add_le _ _
      _ ≤ q⁻¹ * ρ ^ t * vecOsc (x 0) +
            ∑ s ∈ Finset.range t, vecOsc (transMat W (s + 1) (t - 1 - s) *ᵥ (-(η s • y s))) :=
          add_le_add (htrans_osc 0 t (x 0)) (vecOsc_sum_le _ _)
      _ ≤ q⁻¹ * ρ ^ t * vecOsc (x 0) +
            ∑ s ∈ Finset.range t, q⁻¹ * ρ ^ (t - 1 - s) * (2 * My * η s) := by
          gcongr with s _
          exact le_trans (htrans_osc (s + 1) (t - 1 - s) (-(η s • y s)))
            (mul_le_mul_of_nonneg_left (vecOsc_neg_smul_le (hη s) (hy s)) (by positivity))
      _ = (q⁻¹ * vecOsc (x 0)) * ρ ^ t +
            (q⁻¹ * (2 * My)) * ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * η s := by
          rw [Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Under square-summable nonnegative step sizes, consensus deviations converge to `0` and
their step-size-weighted series are summable. -/
theorem tendsto_and_summable_mul_sub_vecMean {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    [Nonempty Reg] {W : ℕ → Matrix Reg Reg ℝ} {γ : ℝ} {B : ℕ}
    (hmix : IsMixingMatrixSeq W γ B) {y : ℕ → Reg → ℝ} {My : ℝ}
    (hy : ∀ t i, |y t i| ≤ My) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hη_sq : Summable (fun t ↦ η t ^ 2))
    {x : ℕ → Reg → ℝ} (hstep : ∀ t, x (t + 1) = W t *ᵥ x t - η t • y t) :
    (∀ i, Tendsto (fun t ↦ x t i - vecMean (x t)) atTop (𝓝 0)) ∧
      (∀ i, Summable (fun t ↦ η t * |x t i - vecMean (x t)|)) := by
  rcases exists_geometric_consensus_bound hmix hy hη hstep with
    ⟨C₀, C₁, ρ, hC₀, hC₁, hρ0, hρ1, hbound⟩
  let conv : ℕ → ℝ := fun t ↦ ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * η s
  have hconv_nonneg : ∀ t, 0 ≤ conv t := fun t ↦
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hρ0.le _) (hη s)
  have hconv_succ : ∀ t, conv (t + 1) = ρ * conv t + η t := by
    intro t
    simp only [conv, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hidx : t - s = (t - 1 - s) + 1 := by omega
    rw [hidx, pow_succ']
    ring
  have hconv_sq_sum : Summable (fun t ↦ conv t ^ 2) := by
    let ε : ℝ := (1 - ρ ^ 2) / (2 * ρ ^ 2)
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
    have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    let r : ℝ := ρ ^ 2 * (1 + ε)
    have hr_lt : r < 1 := by
      dsimp [r, ε]
      field_simp [hρ2_pos.ne']
      linarith
    let K : ℝ := 1 + ε⁻¹
    have hK_pos : 0 < K := by positivity
    have hstep_sq : ∀ t, conv (t + 1) ^ 2 ≤ r * conv t ^ 2 + K * η t ^ 2 := by
      intro t
      rw [hconv_succ t]
      have hsq : 0 ≤ (ε * (ρ * conv t) - η t) ^ 2 := sq_nonneg _
      have hyoung : (ρ * conv t + η t) ^ 2 ≤ (1 + ε) * (ρ * conv t) ^ 2 + K * η t ^ 2 := by
        dsimp [K]
        have hmul : 0 ≤ ε * ((1 + ε) * (ρ * conv t) ^ 2 + (1 + ε⁻¹) * η t ^ 2 -
            (ρ * conv t + η t) ^ 2) := by
          have hid : ε * ((1 + ε) * (ρ * conv t) ^ 2 + (1 + ε⁻¹) * η t ^ 2 -
              (ρ * conv t + η t) ^ 2) = (ε * (ρ * conv t) - η t) ^ 2 := by
            field_simp [hε_pos.ne']
            ring
          rw [hid]
          exact hsq
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hε_pos)
      calc
        (ρ * conv t + η t) ^ 2 ≤ (1 + ε) * (ρ * conv t) ^ 2 + K * η t ^ 2 := hyoung
        _ = r * conv t ^ 2 + K * η t ^ 2 := by dsimp [r]; ring
    have hr1 : 0 < 1 - r := sub_pos.mpr hr_lt
    refine summable_of_sum_range_le (c := (K * ∑' t, η t ^ 2) / (1 - r))
      (fun t ↦ sq_nonneg _) fun N ↦ ?_
    have hsum_le : ∑ t ∈ Finset.range N, conv (t + 1) ^ 2 ≤
        r * ∑ t ∈ Finset.range N, conv t ^ 2 + K * ∑ t ∈ Finset.range N, η t ^ 2 := by
      calc
        ∑ t ∈ Finset.range N, conv (t + 1) ^ 2
          ≤ ∑ t ∈ Finset.range N, (r * conv t ^ 2 + K * η t ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ hstep_sq t
        _ = r * ∑ t ∈ Finset.range N, conv t ^ 2 + K * ∑ t ∈ Finset.range N, η t ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hshift : ∑ t ∈ Finset.range N, conv t ^ 2 ≤ ∑ t ∈ Finset.range N, conv (t + 1) ^ 2 := by
      cases N with
      | zero => simp
      | succ N =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        have h0 : conv 0 ^ 2 = 0 := by simp [conv]
        have hN : 0 ≤ conv (N + 1) ^ 2 := sq_nonneg _
        linarith
    have hη_le : ∑ t ∈ Finset.range N, η t ^ 2 ≤ ∑' t, η t ^ 2 :=
      hη_sq.sum_le_tsum _ (fun t _ ↦ sq_nonneg _)
    rw [le_div_iff₀ hr1]
    nlinarith
  have hconv_tendsto : Tendsto conv atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun t ↦ conv t ^ 2) atTop (𝓝 0) := hconv_sq_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hsq0 ⊢
    intro ε hε
    rcases hsq0 (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun t ht ↦ ?_⟩
    have h1 := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hconv_nonneg t)]
    nlinarith [hconv_nonneg t]
  have hpow_tendsto : Tendsto (fun t ↦ ρ ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim : Tendsto (fun t ↦ C₀ * ρ ^ t + C₁ * conv t) atTop (𝓝 0) := by
      simpa using (hpow_tendsto.const_mul C₀).add (hconv_tendsto.const_mul C₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun t ↦ abs_nonneg _) (fun t ↦ hbound t i)
  · have hρ2_sum : Summable (fun t ↦ (ρ ^ 2) ^ t) :=
      summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)
    have hη_pow_sum : Summable (fun t ↦ η t * ρ ^ t) := by
      refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hη t) (pow_nonneg hρ0.le t))
        (fun t ↦ ?_) ((hη_sq.add hρ2_sum).mul_left (1 / 2))
      have hsq : 0 ≤ (η t - ρ ^ t) ^ 2 := sq_nonneg _
      have hpow2 : (ρ ^ t) ^ 2 = (ρ ^ 2) ^ t := by rw [← pow_mul, mul_comm, pow_mul]
      nlinarith
    have hη_conv_sum : Summable (fun t ↦ η t * conv t) := by
      refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hη t) (hconv_nonneg t))
        (fun t ↦ ?_) ((hη_sq.add hconv_sq_sum).mul_left (1 / 2))
      have hsq : 0 ≤ (η t - conv t) ^ 2 := sq_nonneg _
      nlinarith
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (hη t) (abs_nonneg _))
      (fun t ↦ ?_)
      ((hη_pow_sum.mul_left C₀).add (hη_conv_sum.mul_left C₁))
    calc
      η t * |x t i - vecMean (x t)|
        ≤ η t * (C₀ * ρ ^ t + C₁ * conv t) :=
          mul_le_mul_of_nonneg_left (hbound t i) (hη t)
      _ = C₀ * (η t * ρ ^ t) + C₁ * (η t * conv t) := by ring

/-- `O(η(t))` consensus rate bound (Lemma 4) under asymptotic step-size regularity
`∀ r > 1, ∃ N, ∀ t ≥ N, η t ≤ r * η (t + 1)` (satisfied by diminishing step sizes such as
`η(t) = 1 / (t + 1)`). -/
theorem exists_linear_stepsize_consensus_rate {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    [Nonempty Reg] {W : ℕ → Matrix Reg Reg ℝ} {γ : ℝ} {B : ℕ}
    (hmix : IsMixingMatrixSeq W γ B) {y : ℕ → Reg → ℝ} {My : ℝ}
    (hy : ∀ t i, |y t i| ≤ My) {η : ℕ → ℝ} (hη_pos : ∀ t, 0 < η t)
    {x : ℕ → Reg → ℝ} (hstep : ∀ t, x (t + 1) = W t *ᵥ x t - η t • y t)
    (hreg : ∀ r : ℝ, 1 < r → ∃ N : ℕ, ∀ t ≥ N, η t ≤ r * η (t + 1)) :
    ∃ ν > 0, ∀ t > 0, ∀ i, |x t i - vecMean (x t)| ≤ ν * η t := by
  rcases exists_geometric_consensus_bound hmix hy (fun t ↦ (hη_pos t).le) hstep with
    ⟨C₀, C₁, ρ, hC₀, hC₁, hρ0, hρ1, hbound⟩
  let r : ℝ := (1 + ρ⁻¹) / 2
  have hinv_gt : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  have hr_gt : 1 < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hrρ_lt : r * ρ < 1 := by
    dsimp [r]
    calc
      (1 + ρ⁻¹) / 2 * ρ = (ρ + 1) / 2 := by field_simp [hρ0.ne']
      _ < 1 := by linarith
  have hrρ_nonneg : 0 ≤ r * ρ := mul_nonneg hr_pos.le hρ0.le
  rcases hreg r hr_gt with ⟨N, hN⟩
  let S : Finset ℕ := Finset.range (N + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  let Mη : ℝ := S.sup' hS_ne η
  let mη : ℝ := S.inf' hS_ne η
  have hmη_pos : 0 < mη := by
    rcases Finset.exists_mem_eq_inf' hS_ne η with ⟨t₀, _, ht₀⟩
    dsimp [mη]; rw [ht₀]; exact hη_pos t₀
  have hMη_ge : ∀ s ≤ N, η s ≤ Mη := fun s hs ↦
    Finset.le_sup' η (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
  have hmη_le : ∀ s ≤ N, mη ≤ η s := fun s hs ↦
    Finset.inf'_le η (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
  let K₀ : ℝ := max 1 (Mη / mη)
  have hK₀_ge_one : 1 ≤ K₀ := le_max_left _ _
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK₀_ge_one
  have hη_tail : ∀ k ≥ N, ∀ d : ℕ, η k ≤ r ^ d * η (k + d) := by
    intro k hk d; induction d with
    | zero => simp
    | succ d ih =>
      calc η k ≤ r ^ d * η (k + d) := ih
        _ ≤ r ^ d * (r * η (k + d + 1)) :=
          mul_le_mul_of_nonneg_left (hN (k + d) (by omega)) (pow_nonneg hr_pos.le d)
        _ = r ^ (d + 1) * η (k + (d + 1)) := by rw [pow_succ', ← Nat.add_assoc]; ring
  have hη_back : ∀ s t : ℕ, s ≤ t → η s ≤ K₀ * r ^ (t - s) * η t := by
    intro s t hst
    by_cases hsN : N ≤ s
    · have htail := hη_tail s hsN (t - s)
      rw [Nat.add_sub_of_le hst] at htail
      calc η s ≤ 1 * (r ^ (t - s) * η t) := by simpa using htail
        _ ≤ K₀ * (r ^ (t - s) * η t) :=
          mul_le_mul_of_nonneg_right hK₀_ge_one (mul_nonneg (pow_nonneg hr_pos.le _) (hη_pos t).le)
        _ = K₀ * r ^ (t - s) * η t := by ring
    · have hs_le : s ≤ N := by omega
      have hK_ratio : ∀ u ≤ N, η s ≤ K₀ * η u := fun u hu ↦ by
        have h1 : η s ≤ Mη := hMη_ge s hs_le
        have h2 : mη ≤ η u := hmη_le u hu
        have h3 : Mη ≤ (Mη / mη) * η u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hmη_pos]
          exact mul_le_mul_of_nonneg_left h2 (le_trans (hη_pos s).le h1)
        exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hη_pos u).le))
      by_cases htN : N ≤ t
      · have htail := hη_tail N le_rfl (t - N)
        rw [Nat.add_sub_of_le htN] at htail
        have hpow_le : r ^ (t - N) ≤ r ^ (t - s) := pow_le_pow_right₀ hr_gt.le (by omega)
        calc η s ≤ K₀ * η N := hK_ratio N le_rfl
          _ ≤ K₀ * (r ^ (t - N) * η t) := mul_le_mul_of_nonneg_left htail hK₀_pos.le
          _ ≤ K₀ * (r ^ (t - s) * η t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (hη_pos t).le) hK₀_pos.le
          _ = K₀ * r ^ (t - s) * η t := by ring
      · have hr_pow : 1 ≤ r ^ (t - s) := one_le_pow₀ hr_gt.le
        calc η s ≤ K₀ * η t := hK_ratio t (by omega)
          _ = K₀ * 1 * η t := by ring
          _ ≤ K₀ * r ^ (t - s) * η t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_pow hK₀_pos.le) (hη_pos t).le
  have hpow_le : ∀ t, ρ ^ t ≤ ((η 0)⁻¹ * K₀) * η t := by
    intro t
    have h0 := hη_back 0 t (Nat.zero_le t)
    rw [Nat.sub_zero] at h0
    have hrρ_pow : (r * ρ) ^ t ≤ 1 := pow_le_one₀ hrρ_nonneg hrρ_lt.le
    calc ρ ^ t = (η 0)⁻¹ * (ρ ^ t * η 0) := by field_simp [(hη_pos 0).ne']
      _ ≤ (η 0)⁻¹ * (ρ ^ t * (K₀ * r ^ t * η t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (pow_nonneg hρ0.le t))
          (inv_nonneg.mpr (hη_pos 0).le)
      _ = (η 0)⁻¹ * K₀ * ((r * ρ) ^ t * η t) := by rw [mul_pow]; ring
      _ ≤ (η 0)⁻¹ * K₀ * (1 * η t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrρ_pow (hη_pos t).le)
          (mul_nonneg (inv_nonneg.mpr (hη_pos 0).le) hK₀_pos.le)
      _ = ((η 0)⁻¹ * K₀) * η t := by ring
  have hconv_le : ∀ t, ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * η s ≤
      (K₀ * r / (1 - r * ρ)) * η t := by
    intro t
    have hgeom : (1 - r * ρ) * ∑ s ∈ Finset.range t, (r * ρ) ^ (t - 1 - s) ≤ 1 := by
      induction t with
      | zero => simp
      | succ t ih =>
        have hsub : ∀ s, t + 1 - 1 - s = t - s := fun s ↦ by omega
        simp_rw [hsub]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
        have hshift : ∑ s ∈ Finset.range t, (r * ρ) ^ (t - s) =
            (r * ρ) * ∑ s ∈ Finset.range t, (r * ρ) ^ (t - 1 - s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [Finset.mem_range] at hs
          rw [show t - s = (t - 1 - s) + 1 by omega, pow_succ']
        rw [hshift]
        nlinarith [hrρ_nonneg, hrρ_lt]
    have hsum1 : ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * η s ≤
        ∑ s ∈ Finset.range t, (K₀ * r * (r * ρ) ^ (t - 1 - s)) * η t := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hback := hη_back s t hs.le
      rw [show t - s = (t - 1 - s) + 1 by omega, pow_succ'] at hback
      calc ρ ^ (t - 1 - s) * η s ≤ ρ ^ (t - 1 - s) * (K₀ * (r * r ^ (t - 1 - s)) * η t) :=
          mul_le_mul_of_nonneg_left hback (pow_nonneg hρ0.le _)
        _ = (K₀ * r * (r * ρ) ^ (t - 1 - s)) * η t := by rw [mul_pow]; ring
    have hgeom_div : ∑ s ∈ Finset.range t, (r * ρ) ^ (t - 1 - s) ≤ (1 - r * ρ)⁻¹ := by
      simpa using (le_inv_mul_iff₀ (sub_pos.mpr hrρ_lt)).mpr hgeom
    calc ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * η s
        ≤ ∑ s ∈ Finset.range t, (K₀ * r * (r * ρ) ^ (t - 1 - s)) * η t := hsum1
      _ = (K₀ * r) * ((∑ s ∈ Finset.range t, (r * ρ) ^ (t - 1 - s)) * η t) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ (K₀ * r) * ((1 - r * ρ)⁻¹ * η t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom_div (hη_pos t).le)
            (mul_nonneg hK₀_pos.le hr_pos.le)
      _ = (K₀ * r / (1 - r * ρ)) * η t := by rw [div_eq_mul_inv]; ring
  let ν : ℝ := max 1 (C₀ * ((η 0)⁻¹ * K₀) + C₁ * (K₀ * r / (1 - r * ρ)))
  refine ⟨ν, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t _ i ↦ ?_⟩
  calc |x t i - vecMean (x t)|
      ≤ C₀ * ρ ^ t + C₁ * ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * η s := hbound t i
    _ ≤ C₀ * (((η 0)⁻¹ * K₀) * η t) + C₁ * ((K₀ * r / (1 - r * ρ)) * η t) :=
      add_le_add (mul_le_mul_of_nonneg_left (hpow_le t) hC₀)
        (mul_le_mul_of_nonneg_left (hconv_le t) hC₁)
    _ = (C₀ * ((η 0)⁻¹ * K₀) + C₁ * (K₀ * r / (1 - r * ρ))) * η t := by ring
    _ ≤ ν * η t := mul_le_mul_of_nonneg_right (le_max_right _ _) (hη_pos t).le

/-- Verification that the canonical harmonic step size `η(t) = 1 / (t + 1)` satisfies the
step-size regularity condition of `exists_linear_stepsize_consensus_rate`. -/
theorem harmonicStepsize_linear_regularity :
    ∀ r : ℝ, 1 < r → ∃ N : ℕ, ∀ t ≥ N,
      (1 : ℝ) / ((t : ℝ) + 1) ≤ r * ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + 1)) := by
  intro r hr
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - 1))
  refine ⟨N, fun t ht ↦ ?_⟩
  have h1 : 1 / (r - 1) < (t : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le ht)
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have h2 : 1 < ((t : ℝ) + 1) * (r - 1) := (div_lt_iff₀ hr1).mp h1
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

/-- Unconditional `O(1 / (t + 1))` consensus rate for the canonical harmonic step size
`η(t) = 1 / (t + 1)` used in the paper's experiments (Section V-B). -/
theorem exists_harmonic_stepsize_consensus_rate {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    [Nonempty Reg] {W : ℕ → Matrix Reg Reg ℝ} {γ : ℝ} {B : ℕ}
    (hmix : IsMixingMatrixSeq W γ B) {y : ℕ → Reg → ℝ} {My : ℝ}
    (hy : ∀ t i, |y t i| ≤ My) {x : ℕ → Reg → ℝ}
    (hstep : ∀ t, x (t + 1) = W t *ᵥ x t - ((1 : ℝ) / ((t : ℝ) + 1)) • y t) :
    ∃ ν > 0, ∀ t > 0, ∀ i, |x t i - vecMean (x t)| ≤ ν * ((1 : ℝ) / ((t : ℝ) + 1)) :=
  exists_linear_stepsize_consensus_rate hmix hy (fun t ↦ by positivity) hstep
    harmonicStepsize_linear_regularity

/-- Two-node counterexample showing that the linear rate `|x_i(t) - \bar{x}(t)| ≤ ν η(t)` in
Lemma 4 fails without step-size regularity even when `η` is strictly positive and satisfies
all of Assumption 7 (`¬ Summable η` and `Summable (fun t ↦ η t ^ 2)`). -/
theorem counterexample_consensus_linear_rate_without_stepsize_regularity :
    let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
    let η : ℕ → ℝ := fun t ↦ if Even t then (1 / 4 : ℝ) ^ t else 1 / ((t : ℝ) + 1)
    let y : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
    let x : ℕ → Fin 2 → ℝ := fun t i ↦ if i = 0 then (1 / 2 : ℝ) ^ t else -((1 / 2 : ℝ) ^ t)
    IsMixingMatrixSeq W (1 / 8) 1 ∧
      (∀ t i, |y t i| ≤ 0) ∧ (∀ t, 0 < η t) ∧ ¬ Summable η ∧ Summable (fun t ↦ η t ^ 2) ∧
      (∀ t, x (t + 1) = W t *ᵥ x t - η t • y t) ∧
      ∀ ν > 0, ¬ (∀ t > 0, ∀ i, |x t i - vecMean (x t)| ≤ ν * η t) := by
  intro W η y x
  have hη_pos : ∀ t, 0 < η t := fun t ↦ by dsimp [η]; split_ifs <;> positivity
  have hη_not_sum : ¬ Summable η := by
    intro hsum
    have hodd : Summable (fun k : ℕ ↦ η (2 * k + 1)) :=
      hsum.comp_injective (fun a b h ↦ by omega)
    have hodd_eq : (fun k : ℕ ↦ η (2 * k + 1)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ := by
      ext k
      have hnot : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      simp only [η, hnot, ↓reduceIte]
      push_cast
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hodd_eq] at hodd
    exact Real.not_summable_natCast_inv
      ((summable_nat_add_iff 1).mp (by simpa using hodd.mul_left (2 : ℝ)))
  have hη_sq_sum : Summable (fun t ↦ η t ^ 2) := by
    have hpow4 : ∀ n : ℕ, (n : ℝ) + 1 ≤ (4 : ℝ) ^ n := by
      intro n; induction n with
      | zero => norm_num
      | succ n ih =>
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        push_cast; rw [pow_succ]; linarith
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable (fun t : ℕ ↦ (1 / ((t : ℝ) + 1)) ^ 2) :=
      ((summable_nat_add_iff 1).mpr hp).congr fun t ↦ by simp [Nat.cast_add, Nat.cast_one]
    refine Summable.of_nonneg_of_le (fun t ↦ sq_nonneg _) (fun t ↦ ?_) hshift
    have hle_harm : η t ≤ 1 / ((t : ℝ) + 1) := by
      dsimp [η]; split_ifs
      · rw [one_div, one_div, inv_pow]; exact inv_anti₀ (by positivity) (hpow4 t)
      · exact le_rfl
    exact sq_le_sq' (by linarith [hη_pos t]) hle_harm
  refine ⟨?_, fun _ _ ↦ by simp [y], hη_pos, hη_not_sum, hη_sq_sum, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, Nat.zero_lt_one, ?_, ?_, ?_⟩
    · intro _
      rw [mem_doublyStochastic]
      refine ⟨fun i j ↦ ?_, ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
      · ext i; fin_cases i <;> simp [W, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
      · ext j; fin_cases j <;> simp [W, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
    · intro _ i; fin_cases i <;> simp [W] <;> norm_num
    · intro t _
      refine ⟨0, fun v ↦ ?_⟩
      have h01 : ∃ τ ∈ Finset.Icc (t * 1 + 1) ((t + 1) * 1), thresholdGraph (W τ) (1 / 8) 0 1 :=
        ⟨t * 1 + 1, Finset.left_mem_Icc.mpr (by omega), by simp [W]; norm_num⟩
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h01
  · intro t
    have hy0 : y t = 0 := rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [hy0, smul_zero, sub_zero]
    ext i; fin_cases i
    · simp [x, W, mulVec, dotProduct, Fin.sum_univ_two, pow_succ]; ring
    · simp [x, W, mulVec, dotProduct, Fin.sum_univ_two, h10, pow_succ]; ring
  · intro ν _ hrate
    obtain ⟨k, hk⟩ := exists_nat_gt ν
    let t : ℕ := 2 * (k + 1)
    have h0 := hrate t (by dsimp [t]; omega) 0
    have hmean : vecMean (x t) = 0 := by simp [vecMean, x, Fin.sum_univ_two]
    rw [hmean, sub_zero, abs_of_pos (by dsimp [x]; positivity)] at h0
    have hη_even : η t = (1 / 4 : ℝ) ^ t := by simp [η, t, even_two_mul (k + 1)]
    have hpow_eq : (1 / 4 : ℝ) ^ t = (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t := by
      rw [← mul_pow]; norm_num
    rw [hη_even, hpow_eq] at h0
    have hx0 : x t 0 = (1 / 2 : ℝ) ^ t := rfl
    rw [hx0] at h0
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
    have hdiv : 1 ≤ ν * (1 / 2 : ℝ) ^ t := by
      calc (1 : ℝ) = (1 / 2 : ℝ) ^ t / (1 / 2 : ℝ) ^ t := (div_self hpos.ne').symm
        _ ≤ (ν * ((1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t)) / (1 / 2 : ℝ) ^ t :=
          div_le_div_of_nonneg_right h0 hpos.le
        _ = ν * (1 / 2 : ℝ) ^ t := by field_simp [hpos.ne']
    have h2t : (2 : ℝ) ^ t ≤ ν := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)] at hdiv
      exact hdiv
    have hlt_pow : (k : ℝ) < (2 : ℝ) ^ t := by
      exact_mod_cast lt_trans (show k < t by dsimp [t]; omega) Nat.lt_two_pow_self
    linarith

end

end Papers.arxiv_2412_18033
