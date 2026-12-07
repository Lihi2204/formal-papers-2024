module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
   "Global minimization of a minimum of a finite collection of functions", arXiv:2412.04625,
   https://arxiv.org/abs/2412.04625v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_04625.LocalOptimality

/-!
# DAG Interpretation, Oracle Complexity Models, Simulator LP, and Biconvex Reformulation

This module formalizes the directed acyclic graph (DAG) transition model, sink local-optimality
tightness, sink-seeking directed paths in induced complement subdigraphs, the nine-piece simplex
example and graph visualizations, the black-box oracle time-complexity framework and interior-point
power-law specialization, the abstract simulator value-assignment linear program, the biconvex
standard-simplex reformulation with alternating-minimization steps, and permutation-based
enumeration traces from Sections 3.3, 3.4, and 4.0 of Guillaume Van Dessel and François Glineur,
*"Global minimization of a minimum of a finite collection of functions"* (`arXiv:2412.04625v1`),
proved under standard Lean axioms.

## Main declarations

- **DAG transition model, acyclicity, sinks, and complement walks**:
  `SubproblemOracle.minPiece_pieceMin_le_pieceOpt`,
  `SubproblemOracle.pieceOpt_le_minPiece_add_of_mem_activeSet`, `IsStrictActiveImproving`,
  `uloDigraph`, `isLoopless_uloDigraph`, `minPiece_pieceMin_lt_of_transGen`,
  `pieceOpt_lt_of_transGen`, `isAcyclic_uloDigraph`, `subOutdeg`,
  `induce_outDegree_eq_subOutdeg`, `exactActiveSet_and_pieceOpt_of_outDegree_eq_zero`,
  `isLocalMin_pieceMin_of_outDegree_eq_zero`, `exists_directed_walk_to_sink_in_complement`.
- **Nine-piece simplex realization and unrepaired-table impossibility**:
  `not_exists_table4_unrepaired`, `table4RepairedProblem`,
  `hasConvexContinuousPieces_table4RepairedProblem`, `table4RepairedFullOracle`,
  `table4RepairedOracle`, `pieceMin_table4RepairedOracle`, `pieceOpt_table4RepairedOracle`,
  `eq_single_of_mem_fullFeasible_table4Repaired`, `optReal_table4RepairedOracle`,
  `activeSet_table4RepairedProblem`, `isStrictActiveImproving_table4RepairedOracle`,
  `not_uloDigraph_adj_table4Repaired_zero_seven`, `uloDigraph_adj_table4Repaired_iff`,
  `isSink_uloDigraph_table4Repaired_iff`, `induce_uloDigraph_table4Repaired_adj_iff`,
  `subOutdeg_table4Repaired_eq_zero_iff`.
- **Oracle time-complexity models and abstract simulator value-assignment LP**:
  `IsIncreasingOracleCost`, `oracleCost_card_lt_of_ssubset_univ`, `enumRunTime`, `uloRunTime`,
  `sum_phaseA_eq_sum_sdiff`, `constraintSet_union_recurrence`, `powerLawCost`,
  `powerLawCost_pos`, `strictMono_powerLawCost`, `isIncreasingOracleCost_powerLawCost`,
  `gammaES`, `gammaULO`, `enumRunTime_powerLawCost`, `uloRunTime_powerLawCost`, `gammaES_pos`,
  `perfRatio`, `perfRatio_lt_one_iff`, `normalizedPerfRatio`,
  `normalizedPerfRatio_eq_mean_perfRatio`, `simLowerBoundGap`,
  `two_mul_arcCount_le_of_isAcyclic`, `IsAbstractAssignFeasible`,
  `exists_optimal_abstractAssignLP`, `nonempty_abstractAssignFeasible_iff_isAcyclic`.
- **Simplex biconvex formulation, alternating minimization, and enumeration traces**:
  `simplexBiconvexObj`, `isLeast_image_simplexSet_simplexBiconvexObj`,
  `optVal_eq_iInf_simplexBiconvexObj`, `isMinOn_simplexBiconvexObj_single_of_mem_exactActiveSet`,
  `isMinOn_simplexBiconvexObj_pieceMin`, `enumPermTrace`, `enumPermTrace_full_sweep`,
  `enumPermTrace_full_sweep_eq_of_perm`.

## Source correspondence

- Section 3.3 (`interacttfssample.tex:666–758`, Remark 3):
  `IsStrictActiveImproving`, `uloDigraph`, `minPiece_pieceMin_lt_of_transGen`,
  `isAcyclic_uloDigraph`, `subOutdeg`, `exists_directed_walk_to_sink_in_complement`,
  `not_exists_table4_unrepaired`, `table4RepairedProblem`, `uloDigraph_adj_table4Repaired_iff`,
  `induce_uloDigraph_table4Repaired_adj_iff`.
- Section 3.4 (Assumption 2, Eq. (50)–(52), `interacttfssample.tex:764–906`):
  `IsIncreasingOracleCost`, `enumRunTime`, `uloRunTime`, `constraintSet_union_recurrence`,
  `powerLawCost`, `gammaES`, `gammaULO`, `perfRatio`, `normalizedPerfRatio`, `simLowerBoundGap`,
  `IsAbstractAssignFeasible`, `exists_optimal_abstractAssignLP`.
- Section 4.0 (biconvex simplex formulation and Eq. (55), `interacttfssample.tex:1039–1041`):
  `simplexBiconvexObj`, `optVal_eq_iInf_simplexBiconvexObj`,
  `isMinOn_simplexBiconvexObj_single_of_mem_exactActiveSet`,
  `isMinOn_simplexBiconvexObj_pieceMin`, `enumPermTrace`, `enumPermTrace_full_sweep`.

## Formalization Notes

- Section 3.3, Table 4 (`interacttfssample.tex:680–701` in `arXiv:2412.04625v1`): row $i = 2$ lists
  $f^{(4)}(x^*(2)) = 5/2$ while row $i = 4$ lists $\nu^{(4)} = 3$. Because
  $x^*(2) \in \mathcal{X} \cap \mathcal{D}^{([m])}$ and $\nu^{(4)}$ is the minimum of $f^{(4)}$
  over $\mathcal{X} \cap \mathcal{D}^{([m])}$, every instance must satisfy
  $\nu^{(4)} \le f^{(4)}(x^*(2))$, so those two values cannot simultaneously occur
  (`not_exists_table4_unrepaired`). Replacing that single off-diagonal entry by
  $f^{(4)}(x^*(2)) = 61/20 \in (3, 16/5)$ yields a smooth linear nine-piece `(MS)` instance on
  $\Delta^9$ (`table4RepairedProblem`) matching all optimal values $\nu^{(i)}$, all $\rho$-active
  sets $\mathcal{A}_\rho(x^*(i))$ across $\rho \in [0, 1/10]$, and both digraphs
  (Figures 3 and 4, `interacttfssample.tex:705–754`).
-/

public section

open Filter Set Function Relation
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2412_04625

/-! ### 1. Candidate Transition Digraph, Acyclicity, Sinks, and Complement Walks -/

namespace SubproblemOracle

variable {d n m : ℕ} [NeZero n] {P : MSProblem d n m} (O : SubproblemOracle P)

/-- At every piece minimizer $x^*(i)$, the full objective $F(x^*(i)) = \min_{k \in [n]}
f^{(k)}(x^*(i))$ never exceeds $\nu^{(i)} = f^{(i)}(x^*(i))$. -/
theorem minPiece_pieceMin_le_pieceOpt (i : Fin n) :
    P.minPiece (O.pieceMin i) ≤ O.pieceOpt i :=
  P.minPiece_le_piece i (O.pieceMin i)

/-- If $i_+ \in \mathcal{A}_\rho(x^*(i))$, then
$F(x^*(i_+)) \le \nu^{(i_+)} \le f^{(i_+)}(x^*(i)) \le F(x^*(i)) + \rho \le \nu^{(i)} + \rho$. -/
theorem pieceOpt_le_minPiece_add_of_mem_activeSet {ρ : ℝ} {i iPlus : Fin n}
    (hi : iPlus ∈ P.activeSet ρ (O.pieceMin i)) :
    P.minPiece (O.pieceMin iPlus) ≤ O.pieceOpt iPlus ∧
      O.pieceOpt iPlus ≤ P.piece iPlus (O.pieceMin i) ∧
      P.piece iPlus (O.pieceMin i) ≤ P.minPiece (O.pieceMin i) + ρ ∧
      P.minPiece (O.pieceMin i) + ρ ≤ O.pieceOpt i + ρ :=
  ⟨O.minPiece_pieceMin_le_pieceOpt iPlus, O.pieceOpt_le iPlus (O.pieceMin_mem i),
    P.mem_activeSet_iff.mp hi, by linarith [O.minPiece_pieceMin_le_pieceOpt i]⟩

end SubproblemOracle

/-- Strict active-piece improvement condition: whenever $i_+ \in \mathcal{A}_\rho(x^*(i))$ with
$i_+ \neq i$, optimizing piece $i_+$ strictly improves upon $F(x^*(i))$, i.e.
$\nu^{(i_+)} < F(x^*(i))$. -/
def IsStrictActiveImproving {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) : Prop :=
  ∀ i iPlus : Fin n, iPlus ∈ P.activeSet ρ (O.pieceMin i) → iPlus ≠ i →
    O.pieceOpt iPlus < P.minPiece (O.pieceMin i)

/-- Definitional unfolding of `IsStrictActiveImproving`. -/
theorem isStrictActiveImproving_def {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) :
    IsStrictActiveImproving O ρ ↔
      ∀ i iPlus : Fin n, iPlus ∈ P.activeSet ρ (O.pieceMin i) → iPlus ≠ i →
        O.pieceOpt iPlus < P.minPiece (O.pieceMin i) :=
  by rfl

/-- Logical characterization of `IsStrictActiveImproving`. -/
@[simp, grind =]
theorem isStrictActiveImproving_iff {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    {O : SubproblemOracle P} {ρ : ℝ} :
    IsStrictActiveImproving O ρ ↔
      ∀ i iPlus : Fin n, iPlus ∈ P.activeSet ρ (O.pieceMin i) → iPlus ≠ i →
        O.pieceOpt iPlus < P.minPiece (O.pieceMin i) := by rfl

/-- Candidate transition digraph $G([n], E)$ whose directed arcs $(i, i_+)$ record distinct
$\rho$-active candidate transitions $i_+ \in \mathcal{A}_\rho(x^*(i)) \setminus \{i\}$. -/
def uloDigraph {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) : Digraph (Fin n) where
  Adj i iPlus := iPlus ∈ P.activeSet ρ (O.pieceMin i) ∧ iPlus ≠ i

/-- Definitional unfolding of `uloDigraph`. -/
theorem uloDigraph_def {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) :
    uloDigraph O ρ = ⟨fun i iPlus ↦ iPlus ∈ P.activeSet ρ (O.pieceMin i) ∧ iPlus ≠ i⟩ :=
  by rfl

/-- Adjacency characterization for `uloDigraph`. -/
@[simp, grind =]
theorem uloDigraph_adj {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) (i iPlus : Fin n) :
    (uloDigraph O ρ).Adj i iPlus ↔ iPlus ∈ P.activeSet ρ (O.pieceMin i) ∧ iPlus ≠ i :=
  by rfl

/-- `uloDigraph O ρ` has no self-loops for any oracle `O` and tolerance `ρ`. -/
theorem isLoopless_uloDigraph {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) :
    (uloDigraph O ρ).IsLoopless := by
  intro _ h
  rw [uloDigraph_adj O ρ] at h
  exact h.2 rfl

/-- Under `IsStrictActiveImproving O ρ`, every single directed arc $(i, j)$ in `uloDigraph O ρ`
satisfies $F(x^*(j)) \le \nu^{(j)} < F(x^*(i)) \le \nu^{(i)}$. -/
theorem minPiece_and_pieceOpt_lt_of_uloDigraph_adj {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    {O : SubproblemOracle P} {ρ : ℝ} (hImp : IsStrictActiveImproving O ρ) {i j : Fin n}
    (hadj : (uloDigraph O ρ).Adj i j) :
    P.minPiece (O.pieceMin j) ≤ O.pieceOpt j ∧
      O.pieceOpt j < P.minPiece (O.pieceMin i) ∧
      P.minPiece (O.pieceMin i) ≤ O.pieceOpt i :=
  ⟨O.minPiece_pieceMin_le_pieceOpt j, hImp i j hadj.1 hadj.2, O.minPiece_pieceMin_le_pieceOpt i⟩

/-- Under `IsStrictActiveImproving O ρ`, positive-length reachability in `uloDigraph O ρ` strictly
decreases $F(x^*(\cdot))$. -/
theorem minPiece_pieceMin_lt_of_transGen {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    {O : SubproblemOracle P} {ρ : ℝ} (hImp : IsStrictActiveImproving O ρ) {i j : Fin n}
    (htr : TransGen (uloDigraph O ρ).Adj i j) :
    P.minPiece (O.pieceMin j) < P.minPiece (O.pieceMin i) := by
  induction htr with
  | single hadj =>
    exact (O.minPiece_pieceMin_le_pieceOpt _).trans_lt (hImp _ _ hadj.1 hadj.2)
  | tail _ hadj ih =>
    exact ((O.minPiece_pieceMin_le_pieceOpt _).trans_lt (hImp _ _ hadj.1 hadj.2)).trans ih

/-- Under `IsStrictActiveImproving O ρ`, positive-length reachability in `uloDigraph O ρ` strictly
decreases $\nu^{(\cdot)}$. -/
theorem pieceOpt_lt_of_transGen {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    {O : SubproblemOracle P} {ρ : ℝ} (hImp : IsStrictActiveImproving O ρ) {i j : Fin n}
    (htr : TransGen (uloDigraph O ρ).Adj i j) :
    O.pieceOpt j < O.pieceOpt i := by
  induction htr with
  | single hadj =>
    exact (hImp _ _ hadj.1 hadj.2).trans_le (O.minPiece_pieceMin_le_pieceOpt _)
  | tail _ hadj ih =>
    exact ((hImp _ _ hadj.1 hadj.2).trans_le (O.minPiece_pieceMin_le_pieceOpt _)).trans ih

/-- **Acyclicity of the transition digraph**: under `IsStrictActiveImproving O ρ`,
`uloDigraph O ρ` is a directed acyclic graph (`Digraph.IsAcyclic`). -/
theorem isAcyclic_uloDigraph {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    {O : SubproblemOracle P} {ρ : ℝ} (hImp : IsStrictActiveImproving O ρ) :
    (uloDigraph O ρ).IsAcyclic :=
  fun _ hii ↦ lt_irrefl _ (minPiece_pieceMin_lt_of_transGen hImp hii)

/-- Every induced subdigraph of `uloDigraph O ρ` is acyclic under `IsStrictActiveImproving O ρ`. -/
theorem isAcyclic_induce_uloDigraph {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    {O : SubproblemOracle P} {ρ : ℝ} (hImp : IsStrictActiveImproving O ρ) (W : Set (Fin n)) :
    ((uloDigraph O ρ).induce W).IsAcyclic :=
  (isAcyclic_uloDigraph hImp).induce W

/-- Under `IsStrictActiveImproving O ρ`, if $F(x^*(i)) \le \nu^{(j)}$ with $j \neq i$, then there
is no directed arc $i \to j$ in `uloDigraph O ρ` and $f^{(j)}(x^*(i)) > F(x^*(i)) + \rho$. -/
theorem not_adj_and_gt_add_of_minPiece_le_pieceOpt {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    {O : SubproblemOracle P} {ρ : ℝ} (hImp : IsStrictActiveImproving O ρ) {i j : Fin n}
    (hne : j ≠ i) (hle : P.minPiece (O.pieceMin i) ≤ O.pieceOpt j) :
    ¬ (uloDigraph O ρ).Adj i j ∧ P.minPiece (O.pieceMin i) + ρ < P.piece j (O.pieceMin i) := by
  have hnot_act : j ∉ P.activeSet ρ (O.pieceMin i) := fun hj ↦
    (not_lt_of_ge hle) (hImp i j hj hne)
  refine ⟨fun hadj ↦ hnot_act hadj.1, ?_⟩
  by_contra hle_add
  exact hnot_act (P.mem_activeSet_iff.mpr (not_lt.mp hle_add))

/-- Outdegree $|\{i_+ \in W \mid (i, i_+) \in E\}|$ of node $i$ toward vertex subset $W \subseteq
[n]$ in `uloDigraph O ρ`. -/
noncomputable def subOutdeg {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) (W : Finset (Fin n)) (i : Fin n) : ℕ := by
  classical
  exact (W.filter fun iPlus ↦ (uloDigraph O ρ).Adj i iPlus).card

/-- Definitional characterization of `subOutdeg`. -/
theorem subOutdeg_def {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) (W : Finset (Fin n)) (i : Fin n)
    [DecidablePred fun iPlus ↦ (uloDigraph O ρ).Adj i iPlus] :
    subOutdeg O ρ W i = (W.filter fun iPlus ↦ (uloDigraph O ρ).Adj i iPlus).card := by
  let _ := O
  dsimp [subOutdeg]; congr

/-- Outdegree in the induced subdigraph `((uloDigraph O ρ).induce (W : Set (Fin n)))` coincides
with `subOutdeg O ρ W`. -/
theorem induce_outDegree_eq_subOutdeg {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) (W : Finset (Fin n)) {i : Fin n} (hi : i ∈ W) :
    ((uloDigraph O ρ).induce (W : Set (Fin n))).outDegree ⟨i, hi⟩ = subOutdeg O ρ W i := by
  classical
  rw [Digraph.outDegree_eq_card_filter, subOutdeg]
  refine Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj] at hw
      exact Finset.mem_filter.mpr ⟨w.2, hw⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ by
      obtain ⟨hjW, hadj⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, hjW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Digraph.induce_adj.mpr hadj⟩,
        rfl⟩)

/-- On `Finset.univ`, `subOutdeg O ρ Finset.univ i` equals `(uloDigraph O ρ).outDegree i`. -/
@[simp]
theorem subOutdeg_univ_eq_outDegree {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) (i : Fin n) :
    subOutdeg O ρ Finset.univ i = (uloDigraph O ρ).outDegree i := by
  classical
  let _ := O
  rw [subOutdeg, Digraph.outDegree_eq_card_filter]

/-- `subOutdeg O ρ W i = 0` holds iff `⟨i, hi⟩` is a sink in `(uloDigraph O ρ).induce W`. -/
theorem subOutdeg_eq_zero_iff_isSink_induce {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (ρ : ℝ) (W : Finset (Fin n)) {i : Fin n} (hi : i ∈ W) :
    subOutdeg O ρ W i = 0 ↔
      ((uloDigraph O ρ).induce (W : Set (Fin n))).IsSink ⟨i, hi⟩ := by
  rw [← induce_outDegree_eq_subOutdeg O ρ W hi, Digraph.isSink_iff_outDegree_eq_zero]

/-- **Sink tightness**: if $\rho \ge 0$ and `i` is a sink of `uloDigraph O ρ` (equivalently
`(uloDigraph O ρ).outDegree i = 0`), then $\mathcal{A}_\rho(x^*(i)) = \{i\}$,
$\mathcal{A}(x^*(i)) = \{i\}$, and $\nu^{(i)} = F(x^*(i))$. -/
theorem exactActiveSet_and_pieceOpt_of_outDegree_eq_zero {d n m : ℕ} [NeZero n]
    {P : MSProblem d n m} (O : SubproblemOracle P) {ρ : ℝ} (hρ : 0 ≤ ρ) {i : Fin n}
    (hout : (uloDigraph O ρ).outDegree i = 0) :
    P.activeSet ρ (O.pieceMin i) = {i} ∧
      P.exactActiveSet (O.pieceMin i) = {i} ∧
      O.pieceOpt i = P.minPiece (O.pieceMin i) := by
  have hsink : (uloDigraph O ρ).IsSink i := Digraph.isSink_iff_outDegree_eq_zero.mpr hout
  have hsub_act : P.activeSet ρ (O.pieceMin i) ⊆ {i} := fun j hj ↦ by
    rw [Finset.mem_singleton]
    by_contra hne
    exact hsink j ⟨hj, hne⟩
  have hsub_ex : P.exactActiveSet (O.pieceMin i) ⊆ {i} :=
    (P.exactActiveSet_subset_activeSet hρ (O.pieceMin i)).trans hsub_act
  obtain ⟨k, hk⟩ := P.exactActiveSet_nonempty (O.pieceMin i)
  have hki : k = i := Finset.mem_singleton.mp (hsub_ex hk)
  have hi_ex : i ∈ P.exactActiveSet (O.pieceMin i) := hki ▸ hk
  have hi_act : i ∈ P.activeSet ρ (O.pieceMin i) :=
    P.exactActiveSet_subset_activeSet hρ (O.pieceMin i) hi_ex
  exact ⟨Finset.Subset.antisymm hsub_act (Finset.singleton_subset_iff.mpr hi_act),
    Finset.Subset.antisymm hsub_ex (Finset.singleton_subset_iff.mpr hi_ex),
    P.mem_exactActiveSet_iff.mp hi_ex⟩

/-- **Sink local optimality**: if $\rho \ge 0$, every piece is continuous on $\mathcal{X}$, and
`(uloDigraph O ρ).outDegree i = 0` (i.e. `Digraph.IsSink (uloDigraph O ρ) i`), then $x^*(i)$ is a
local minimum of `P`, $\mathcal{A}(x^*(i)) = \{i\}$, and $\nu^{(i)} = F(x^*(i))$. -/
theorem isLocalMin_pieceMin_of_outDegree_eq_zero {d n m : ℕ} [NeZero n]
    {P : MSProblem d n m} (O : SubproblemOracle P)
    (hcont : ∀ k, ContinuousOn (P.piece k) P.baseSet) {ρ : ℝ} (hρ : 0 ≤ ρ) {i : Fin n}
    (hout : (uloDigraph O ρ).outDegree i = 0) :
    P.IsLocalMin (O.pieceMin i) ∧
      P.exactActiveSet (O.pieceMin i) = {i} ∧
      O.pieceOpt i = P.minPiece (O.pieceMin i) := by
  obtain ⟨hact, hex, hopt⟩ := exactActiveSet_and_pieceOpt_of_outDegree_eq_zero O hρ hout
  refine ⟨(O.isLocalMin_pieceMin_of_forall_activeSet_pieceOpt_ge hcont hρ fun j hj ↦ ?_).1,
    hex, hopt⟩
  rw [hact, Finset.mem_singleton] at hj
  subst hj; exact le_rfl

/-- `Digraph.IsSink` form of `isLocalMin_pieceMin_of_outDegree_eq_zero`. -/
theorem isLocalMin_pieceMin_of_isSink {d n m : ℕ} [NeZero n]
    {P : MSProblem d n m} (O : SubproblemOracle P)
    (hcont : ∀ k, ContinuousOn (P.piece k) P.baseSet) {ρ : ℝ} (hρ : 0 ≤ ρ) {i : Fin n}
    (hsink : (uloDigraph O ρ).IsSink i) :
    P.IsLocalMin (O.pieceMin i) ∧
      P.exactActiveSet (O.pieceMin i) = {i} ∧
      O.pieceOpt i = P.minPiece (O.pieceMin i) :=
  isLocalMin_pieceMin_of_outDegree_eq_zero O hcont hρ
    (Digraph.isSink_iff_outDegree_eq_zero.mp hsink)

/-- **Existence of sink-terminating directed walks in $G[[n] \setminus H]$**: under
`IsStrictActiveImproving O ρ`, from any starting piece $\hat{i} \in [n] \setminus H$ there exists a
simple directed path `p` in the induced subdigraph on $[n] \setminus H$ ending at a sink
$i^* \in [n] \setminus H$ (`subOutdeg O ρ (Finset.univ \ H) iStar = 0`) along which every step
strictly decreases both $\nu^{(\cdot)}$ and $F(x^*(\cdot))$ and visits pairwise-distinct vertices in
$[n] \setminus H$. -/
theorem exists_directed_walk_to_sink_in_complement {d n m : ℕ} [NeZero n]
    {P : MSProblem d n m} {O : SubproblemOracle P} {ρ : ℝ}
    (hImp : IsStrictActiveImproving O ρ) (H : Finset (Fin n)) {iHat : Fin n}
    (hiHat : iHat ∈ Finset.univ \ H) :
    ∃ (iStar : Fin n) (hiStar : iStar ∈ Finset.univ \ H)
      (p : TauCeti.ArrowWalk
        (((uloDigraph O ρ).induce ((Finset.univ \ H : Finset (Fin n)) : Set (Fin n))).AdjHom)
        ⟨iHat, hiHat⟩ ⟨iStar, hiStar⟩),
      p.IsPath ∧
      (p.vertices.map Subtype.val).Nodup ∧
      (∀ u ∈ p.vertices.map Subtype.val, u ∈ Finset.univ \ H) ∧
      (p.vertices.map Subtype.val).IsChain (fun u v ↦
        (uloDigraph O ρ).Adj u v ∧
          O.pieceOpt v < O.pieceOpt u ∧
          P.minPiece (O.pieceMin v) < P.minPiece (O.pieceMin u)) ∧
      ((uloDigraph O ρ).induce ((Finset.univ \ H : Finset (Fin n)) : Set (Fin n))).IsSink
        ⟨iStar, hiStar⟩ ∧
      subOutdeg O ρ (Finset.univ \ H) iStar = 0 := by
  let W : Finset (Fin n) := Finset.univ \ H
  let GSub : Digraph (W : Set (Fin n)) := (uloDigraph O ρ).induce (W : Set (Fin n))
  have hAcycSub : GSub.IsAcyclic := isAcyclic_induce_uloDigraph hImp (W : Set (Fin n))
  let v₀ : (W : Set (Fin n)) := ⟨iHat, hiHat⟩
  let R : Set (W : Set (Fin n)) := {v | ReflTransGen GSub.Adj v₀ v}
  have : IsTrans (W : Set (Fin n)) (flip (TransGen GSub.Adj)) :=
    ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen GSub.Adj)) := ⟨hAcycSub⟩
  have hwf : WellFounded (flip (TransGen GSub.Adj)) :=
    Finite.wellFounded_of_trans_of_irrefl (flip (TransGen GSub.Adj))
  obtain ⟨vStar, hvStarR, hmin⟩ := hwf.has_min R ⟨v₀, ReflTransGen.refl⟩
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvStarR
  have hpPath : p.IsPath := hAcycSub.isPath_arrowWalk p
  have hpNodup : (p.vertices.map Subtype.val).Nodup :=
    ((TauCeti.ArrowWalk.isPath_def p).mp hpPath).map Subtype.val_injective
  have hsink : GSub.IsSink vStar := fun w hvw ↦
    hmin w (hvStarR.tail hvw) (TransGen.single hvw)
  have hchain_sub : p.vertices.IsChain GSub.Adj := Digraph.isChain_vertices p
  have hchain_val : (p.vertices.map Subtype.val).IsChain (fun u v ↦
      (uloDigraph O ρ).Adj u v ∧
        O.pieceOpt v < O.pieceOpt u ∧
        P.minPiece (O.pieceMin v) < P.minPiece (O.pieceMin u)) := by
    refine (List.isChain_map_of_isChain Subtype.val ?_ hchain_sub)
    intro a b hab
    have hadj : (uloDigraph O ρ).Adj a.1 b.1 := Digraph.induce_adj.mp hab
    have hlt := minPiece_and_pieceOpt_lt_of_uloDigraph_adj hImp hadj
    exact ⟨hadj, hlt.2.1.trans_le hlt.2.2, hlt.1.trans_lt hlt.2.1⟩
  refine ⟨vStar.1, vStar.2, p, hpPath, hpNodup, ?_, hchain_val, hsink,
    (subOutdeg_eq_zero_iff_isSink_induce O ρ W vStar.2).mpr hsink⟩
  intro u hu
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
  exact x.2

/-! ### 2. Nine-Piece Simplex Realization and Unrepaired-Table Impossibility -/

/-- **Impossibility of the unrepaired nine-piece table entry**: for every dimension $d$, constraint
count $m$, problem `P : MSProblem d 9 m`, and global subproblem oracle `O : SubproblemOracle P`,
it is impossible to have both $f^{(4)}(x^*(2)) = 5/2$ (`P.piece 3 (O.pieceMin 1) = 5 / 2`) and
$\nu^{(4)} = 3$ (`O.pieceOpt 3 = 3`). -/
theorem not_exists_table4_unrepaired :
    ¬ ∃ (d m : ℕ) (P : MSProblem d 9 m) (O : SubproblemOracle P),
      P.piece 3 (O.pieceMin 1) = (5 / 2 : ℝ) ∧ O.pieceOpt 3 = 3 := by
  rintro ⟨_, _, P, O, hp, hopt⟩
  have hle : O.pieceOpt 3 ≤ P.piece 3 (O.pieceMin 1) := O.pieceOpt_le 3 (O.pieceMin_mem 1)
  linarith

/-- Vector of piece optimal values $\nu = (5/2, 16/5, 2, 3, 7/3, 6, 6, 5/2, 4)$ on `Fin 9`. -/
noncomputable def table4PieceOptVec (i : Fin 9) : ℝ :=
  match i.1 with
  | 0 => 5 / 2
  | 1 => 16 / 5
  | 2 => 2
  | 3 => 3
  | 4 => 7 / 3
  | 5 => 6
  | 6 => 6
  | 7 => 5 / 2
  | _ => 4

/-- Repaired $9 \times 9$ coefficient matrix $V(\rho)_{i, j} = f^{(j)}(e_i)$ for $\rho \in
[0, 1/10]$, matching every active entry and optimal value of the nine-piece example with the
single repair $V_{1, 3} = 61/20 \in (3, 16/5)$ and $10$ on non-active off-diagonal entries. -/
noncomputable def table4RepairedMatrix (ρ : ℝ) (i j : Fin 9) : ℝ :=
  match i.1, j.1 with
  | 0, 0 => 5 / 2
  | 1, 1 => 16 / 5
  | 1, 3 => 61 / 20
  | 2, 2 => 2
  | 3, 2 => 8 / 3
  | 3, 3 => 3
  | 3, 4 => 8 / 3
  | 4, 4 => 7 / 3
  | 5, 3 => 9 / 2
  | 5, 5 => 6
  | 5, 8 => 9 / 2 - ρ / 3
  | 6, 0 => 4
  | 6, 1 => 4
  | 6, 2 => 4
  | 6, 6 => 6
  | 7, 7 => 5 / 2
  | 8, 8 => 4
  | _, _ => 10

/-- Repaired nine-piece linear `(MS)` problem on the standard simplex $\mathcal{X} = \Delta^9
\subseteq \mathbb{R}^9$ with $m = 1$ affine constraint $\langle \mathbf{1}_9, x \rangle - 1 \le 0$
and linear pieces $f^{(j)}(x) = \sum_{i \in \mathrm{Fin}\,9} V(\rho)_{i, j} x_i$. -/
@[expose]
noncomputable def table4RepairedProblem (ρ : ℝ) : MSProblem 9 9 1 where
  baseSet := simplexSet 9
  piece j x := ∑ i : Fin 9, table4RepairedMatrix ρ i j * x i
  constraint _ x := ⟪onesVec 9, x⟫_ℝ - 1

/-- Base set of `table4RepairedProblem ρ`. -/
theorem table4RepairedProblem_baseSet (ρ : ℝ) :
    (table4RepairedProblem ρ).baseSet = simplexSet 9 := by rfl

/-- Piece evaluation of `table4RepairedProblem ρ`. -/
theorem table4RepairedProblem_piece (ρ : ℝ) (j : Fin 9) (x : EuclideanSpace ℝ (Fin 9)) :
    (table4RepairedProblem ρ).piece j x = ∑ i : Fin 9, table4RepairedMatrix ρ i j * x i := by
  rfl

/-- Constraint evaluation of `table4RepairedProblem ρ`. -/
theorem table4RepairedProblem_constraint (ρ : ℝ) (k : Fin 1) (x : EuclideanSpace ℝ (Fin 9)) :
    (table4RepairedProblem ρ).constraint k x = ⟪onesVec 9, x⟫_ℝ - 1 := by rfl

/-- Every relaxed or full feasible set of `table4RepairedProblem ρ` coincides with `simplexSet 9`.
-/
@[simp]
theorem feasibleSet_table4RepairedProblem (ρ : ℝ) (S : Finset (Fin 1)) :
    (table4RepairedProblem ρ).feasibleSet S = simplexSet 9 := by
  ext x
  simp only [MSProblem.mem_feasibleSet_iff, table4RepairedProblem, mem_simplexSet_iff]
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun _ _ ↦ by linarith [hx.1]⟩⟩

/-- The full feasible set of `table4RepairedProblem ρ` equals `simplexSet 9`. -/
@[simp]
theorem fullFeasible_table4RepairedProblem (ρ : ℝ) :
    (table4RepairedProblem ρ).fullFeasible = simplexSet 9 :=
  feasibleSet_table4RepairedProblem ρ Finset.univ

/-- Standard basis vector $e_i \in \mathbb{R}^N$ belongs to `simplexSet N`. -/
theorem single_one_mem_simplexSet {N : ℕ} (i : Fin N) :
    EuclideanSpace.single i (1 : ℝ) ∈ simplexSet N := by
  rw [mem_simplexSet_iff, inner_onesVec_left]
  refine ⟨?_, fun j ↦ ?_⟩
  · simp
  · by_cases h : j = i <;> simp [h]

@[simp]
private lemma piece_table4Repaired_single (ρ : ℝ) (i j : Fin 9) :
    (table4RepairedProblem ρ).piece j (EuclideanSpace.single i (1 : ℝ)) =
      table4RepairedMatrix ρ i j := by
  simp [table4RepairedProblem]

@[simp]
private lemma table4RepairedMatrix_diag (ρ : ℝ) (j : Fin 9) :
    table4RepairedMatrix ρ j j = table4PieceOptVec j := by
  fin_cases j <;> rfl

private lemma table4RepairedMatrix_gt_diag {ρ : ℝ} (hρ₁ : ρ ≤ 1 / 10) {i j : Fin 9}
    (hne : i ≠ j) :
    table4PieceOptVec j < table4RepairedMatrix ρ i j := by
  fin_cases i <;> fin_cases j <;> simp at hne <;>
    simp [table4PieceOptVec, table4RepairedMatrix] <;> linarith

private lemma table4RepairedMatrix_ge_diag {ρ : ℝ} (hρ₁ : ρ ≤ 1 / 10) (i j : Fin 9) :
    table4PieceOptVec j ≤ table4RepairedMatrix ρ i j := by
  by_cases h : i = j
  · subst h; exact (table4RepairedMatrix_diag ρ i).symm.le
  · exact (table4RepairedMatrix_gt_diag hρ₁ h).le

private lemma table4_piece_ge_opt {ρ : ℝ} (hρ₁ : ρ ≤ 1 / 10) (j : Fin 9)
    {x : EuclideanSpace ℝ (Fin 9)} (hx : x ∈ simplexSet 9) :
    table4PieceOptVec j ≤ (table4RepairedProblem ρ).piece j x := by
  obtain ⟨hsum, hnonneg⟩ := mem_simplexSet_iff.mp hx
  rw [inner_onesVec_left] at hsum
  calc table4PieceOptVec j = ∑ i : Fin 9, table4PieceOptVec j * x i := by
        rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ i : Fin 9, table4RepairedMatrix ρ i j * x i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (table4RepairedMatrix_ge_diag hρ₁ i j) (hnonneg i)

/-- `table4RepairedProblem ρ` has convex continuous (linear) pieces on all of $\mathbb{R}^9$. -/
theorem hasConvexContinuousPieces_table4RepairedProblem (ρ : ℝ) :
    HasConvexContinuousPieces (table4RepairedProblem ρ) := by
  intro j
  let L : EuclideanSpace ℝ (Fin 9) →L[ℝ] ℝ :=
    ∑ i : Fin 9, table4RepairedMatrix ρ i j • EuclideanSpace.proj i
  have hL : (table4RepairedProblem ρ).piece j = L := by
    ext x; simp [L, table4RepairedProblem, smul_eq_mul]
  refine ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩
  · rw [hL]; exact L.continuous.continuousOn
  · rw [hL]
    exact ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp [map_add, map_smul, smul_eq_mul]⟩

/-- Least-index piece in a nonempty subset $H \subseteq \mathrm{Fin}\,9$ attaining the minimum of
`table4PieceOptVec` over $H$. -/
noncomputable def table4BestPieceIn (H : Finset (Fin 9)) (hH : H.Nonempty) : Fin 9 := by
  classical
  let bestVal := H.inf' hH table4PieceOptVec
  let M := H.filter fun j ↦ table4PieceOptVec j = bestVal
  have hM : M.Nonempty := by
    obtain ⟨j, hjH, hjEq⟩ := Finset.exists_mem_eq_inf' hH table4PieceOptVec
    exact ⟨j, Finset.mem_filter.mpr ⟨hjH, hjEq.symm⟩⟩
  exact M.min' hM

private lemma table4BestPieceIn_mem_and_eq {H : Finset (Fin 9)} (hH : H.Nonempty) :
    table4BestPieceIn H hH ∈ H ∧
      table4PieceOptVec (table4BestPieceIn H hH) = H.inf' hH table4PieceOptVec := by
  classical
  have hmem := Finset.min'_mem
    (H.filter fun j ↦ table4PieceOptVec j = H.inf' hH table4PieceOptVec)
    (by
      obtain ⟨j, hjH, hjEq⟩ := Finset.exists_mem_eq_inf' hH table4PieceOptVec
      exact ⟨j, Finset.mem_filter.mpr ⟨hjH, hjEq.symm⟩⟩)
  exact Finset.mem_filter.mp hmem

@[simp]
private lemma table4BestPieceIn_singleton (i : Fin 9) :
    table4BestPieceIn {i} (Finset.singleton_nonempty i) = i :=
  Finset.mem_singleton.mp (table4BestPieceIn_mem_and_eq (Finset.singleton_nonempty i)).1

/-- Explicit deterministic `FullSubproblemOracle` for `table4RepairedProblem ρ` ($\rho \le 1/10$),
mapping any nonempty subset $H \subseteq \mathrm{Fin}\,9$ to the standard basis vertex $e_{j^*}$ of
the least-index optimal piece $j^* \in \arg\min_{j \in H} \nu^{(j)}$. -/
noncomputable def table4RepairedFullOracle {ρ : ℝ} (hρ₁ : ρ ≤ 1 / 10) :
    FullSubproblemOracle (table4RepairedProblem ρ) where
  minimizer H _ :=
    if hH : H.Nonempty then EuclideanSpace.single (table4BestPieceIn H hH) (1 : ℝ)
    else EuclideanSpace.single 0 (1 : ℝ)
  minimizer_mem := by
    intro H hH S
    rw [feasibleSet_table4RepairedProblem]
    simp only [hH, ↓reduceDIte]
    exact single_one_mem_simplexSet _
  minimizer_le := by
    intro H hH S x hx
    rw [feasibleSet_table4RepairedProblem] at hx
    simp only [hH, ↓reduceDIte]
    obtain ⟨hjH, hjVal⟩ := table4BestPieceIn_mem_and_eq hH
    set jStar := table4BestPieceIn H hH
    have lhs_le : (H.inf' hH fun j ↦
        (table4RepairedProblem ρ).piece j (EuclideanSpace.single jStar 1)) ≤
        table4PieceOptVec jStar := by
      calc (H.inf' hH fun j ↦
            (table4RepairedProblem ρ).piece j (EuclideanSpace.single jStar 1))
          ≤ (table4RepairedProblem ρ).piece jStar (EuclideanSpace.single jStar 1) :=
            Finset.inf'_le _ hjH
        _ = table4PieceOptVec jStar := by simp
    refine lhs_le.trans (Finset.le_inf' hH _ fun j hj ↦ ?_)
    calc table4PieceOptVec jStar = H.inf' hH table4PieceOptVec := hjVal
      _ ≤ table4PieceOptVec j := Finset.inf'_le table4PieceOptVec hj
      _ ≤ (table4RepairedProblem ρ).piece j x := table4_piece_ge_opt hρ₁ j hx

/-- Underlying `SubproblemOracle` for `table4RepairedProblem ρ` ($\rho \le 1/10$). -/
noncomputable def table4RepairedOracle {ρ : ℝ} (hρ₁ : ρ ≤ 1 / 10) :
    SubproblemOracle (table4RepairedProblem ρ) :=
  (table4RepairedFullOracle hρ₁).toSubproblemOracle

/-- Every piece minimizer `pieceMin i` of `table4RepairedOracle` is the standard basis vector
`EuclideanSpace.single i 1`. -/
@[simp]
theorem pieceMin_table4RepairedOracle {ρ : ℝ} (hρ₁ : ρ ≤ 1 / 10) (i : Fin 9) :
    (table4RepairedOracle hρ₁).pieceMin i = EuclideanSpace.single i (1 : ℝ) := by
  rw [SubproblemOracle.pieceMin_def]
  change (table4RepairedFullOracle hρ₁).minimizer {i} Finset.univ = EuclideanSpace.single i (1 : ℝ)
  simp [table4RepairedFullOracle]

/-- Optimal piece values `pieceOpt i` of `table4RepairedOracle` match
$\nu = (5/2, 16/5, 2, 3, 7/3, 6, 6, 5/2, 4)$. -/
@[simp]
theorem pieceOpt_table4RepairedOracle {ρ : ℝ} (hρ₁ : ρ ≤ 1 / 10) (i : Fin 9) :
    (table4RepairedOracle hρ₁).pieceOpt i = table4PieceOptVec i := by
  rw [SubproblemOracle.pieceOpt_def, pieceMin_table4RepairedOracle]
  simp

/-- **Strict uniqueness of piece minimizers**: for $\rho \le 1/10$, `EuclideanSpace.single j 1` is
the unique minimizer of piece `j` on `(table4RepairedProblem ρ).fullFeasible`. -/
theorem eq_single_of_mem_fullFeasible_table4Repaired {ρ : ℝ} (hρ₁ : ρ ≤ 1 / 10) (j : Fin 9)
    {x : EuclideanSpace ℝ (Fin 9)} (hx : x ∈ (table4RepairedProblem ρ).fullFeasible)
    (hle : (table4RepairedProblem ρ).piece j x ≤ table4PieceOptVec j) :
    x = EuclideanSpace.single j (1 : ℝ) := by
  rw [fullFeasible_table4RepairedProblem, mem_simplexSet_iff, inner_onesVec_left] at hx
  obtain ⟨hsum, hnonneg⟩ := hx
  have hzero_off : ∀ i : Fin 9, i ≠ j → x i = 0 := fun i hne ↦ by
    by_contra hxi_ne
    have hxi_pos : 0 < x i := lt_of_le_of_ne (hnonneg i) (Ne.symm hxi_ne)
    have hgap : 0 < (table4RepairedMatrix ρ i j - table4PieceOptVec j) * x i :=
      mul_pos (sub_pos.mpr (table4RepairedMatrix_gt_diag hρ₁ hne)) hxi_pos
    have hterm_nonneg : ∀ k : Fin 9,
        0 ≤ (table4RepairedMatrix ρ k j - table4PieceOptVec j) * x k := fun k ↦
      mul_nonneg (sub_nonneg.mpr (table4RepairedMatrix_ge_diag hρ₁ k j)) (hnonneg k)
    have hsum_pos : 0 < ∑ k : Fin 9, (table4RepairedMatrix ρ k j - table4PieceOptVec j) * x k :=
      lt_of_lt_of_le hgap (Finset.single_le_sum (fun k _ ↦ hterm_nonneg k) (Finset.mem_univ i))
    have hident : (∑ k : Fin 9, (table4RepairedMatrix ρ k j - table4PieceOptVec j) * x k) =
        (table4RepairedProblem ρ).piece j x - table4PieceOptVec j := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one,
        table4RepairedProblem]
    linarith
  have hxj : x j = 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ x i) (Finset.mem_univ j)
    have herase : ∑ i ∈ Finset.univ.erase j, x i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero_off i (Finset.ne_of_mem_erase hi)
    linarith
  ext i
  by_cases hi : i = j
  · subst hi; simp [hxj]
  · simp [hzero_off i hi, hi]

private lemma optReal_eq_inf'_pieceOpt {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) :
    O.optReal = Finset.univ.inf' Finset.univ_nonempty O.pieceOpt := by
  rw [← EReal.coe_eq_coe_iff, O.coe_optReal, P.optVal_eq_iInf_pieceVal]
  refine le_antisymm ?_ (le_iInf fun i ↦ ?_)
  · obtain ⟨i₀, _, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty O.pieceOpt
    rw [heq, O.coe_pieceOpt i₀]
    exact iInf_le _ i₀
  · rw [← O.coe_pieceOpt i, EReal.coe_le_coe_iff]
    exact Finset.inf'_le O.pieceOpt (Finset.mem_univ i)

/-- Global optimal value $F^* = \nu^{(3)} = 2$ (`0`-indexed `pieceOpt 2 = 2`) for
`table4RepairedProblem ρ` ($\rho \le 1/10$). -/
@[simp]
theorem optReal_table4RepairedOracle {ρ : ℝ} (hρ₁ : ρ ≤ 1 / 10) :
    (table4RepairedOracle hρ₁).optReal = 2 := by
  rw [optReal_eq_inf'_pieceOpt]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
  · exact (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 9))).trans_eq (by simp [table4PieceOptVec])
  · rw [pieceOpt_table4RepairedOracle]
    fin_cases i <;> norm_num [table4PieceOptVec]

/-- Explicit $\rho$-active sets `{0}, {3}, {2}, {2, 4}, {4}, {3, 8}, {0, 1, 2}, {7}, {8}`
(`1`-indexed `{1}, {4}, {3}, {3, 5}, {5}, {4, 9}, {1, 2, 3}, {8}, {9}`) of the nine-piece example.
-/
def table4ActiveSet (i : Fin 9) : Finset (Fin 9) :=
  match i.1 with
  | 0 => {0}
  | 1 => {3}
  | 2 => {2}
  | 3 => {2, 4}
  | 4 => {4}
  | 5 => {3, 8}
  | 6 => {0, 1, 2}
  | 7 => {7}
  | _ => {8}

private noncomputable def table4MinAtPieceMin (ρ : ℝ) (i : Fin 9) : ℝ :=
  match i.1 with
  | 0 => 5 / 2
  | 1 => 61 / 20
  | 2 => 2
  | 3 => 8 / 3
  | 4 => 7 / 3
  | 5 => 9 / 2 - ρ / 3
  | 6 => 4
  | 7 => 5 / 2
  | _ => 4

private lemma minPiece_table4Repaired_single {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (i : Fin 9) :
    (table4RepairedProblem ρ).minPiece (EuclideanSpace.single i (1 : ℝ)) =
      table4MinAtPieceMin ρ i := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ ↦ ?_)
  · fin_cases i
    · exact (MSProblem.minPiece_le_piece _ 0 _).trans_eq (by simp [table4MinAtPieceMin]; rfl)
    · exact (MSProblem.minPiece_le_piece _ 3 _).trans_eq (by simp [table4MinAtPieceMin]; rfl)
    · exact (MSProblem.minPiece_le_piece _ 2 _).trans_eq (by simp [table4MinAtPieceMin]; rfl)
    · exact (MSProblem.minPiece_le_piece _ 2 _).trans_eq (by simp [table4MinAtPieceMin]; rfl)
    · exact (MSProblem.minPiece_le_piece _ 4 _).trans_eq (by simp [table4MinAtPieceMin]; rfl)
    · exact (MSProblem.minPiece_le_piece _ 8 _).trans_eq (by simp [table4MinAtPieceMin]; rfl)
    · exact (MSProblem.minPiece_le_piece _ 0 _).trans_eq (by simp [table4MinAtPieceMin]; rfl)
    · exact (MSProblem.minPiece_le_piece _ 7 _).trans_eq (by simp [table4MinAtPieceMin]; rfl)
    · exact (MSProblem.minPiece_le_piece _ 8 _).trans_eq (by simp [table4MinAtPieceMin]; rfl)
  · rw [piece_table4Repaired_single]
    fin_cases i <;> fin_cases j <;>
      simp [table4MinAtPieceMin, table4RepairedMatrix] <;> linarith

/-- For every $\rho \in [0, 1/10]$ and every $i \in \mathrm{Fin}\,9$, the $\rho$-active set at
`pieceMin i` equals `table4ActiveSet i`. -/
theorem activeSet_table4RepairedProblem {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 10) (i : Fin 9) :
    (table4RepairedProblem ρ).activeSet ρ ((table4RepairedOracle hρ₁).pieceMin i) =
      table4ActiveSet i := by
  ext j
  rw [pieceMin_table4RepairedOracle, MSProblem.mem_activeSet_iff,
    piece_table4Repaired_single, minPiece_table4Repaired_single hρ₀ i]
  fin_cases i <;> fin_cases j <;>
    simp [table4ActiveSet, table4RepairedMatrix, table4MinAtPieceMin] <;> linarith

/-- `IsStrictActiveImproving` holds for `table4RepairedOracle` for all $\rho \in [0, 1/10]$. -/
theorem isStrictActiveImproving_table4RepairedOracle {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 10) :
    IsStrictActiveImproving (table4RepairedOracle hρ₁) ρ := by
  intro i j hj hne
  rw [activeSet_table4RepairedProblem hρ₀ hρ₁ i] at hj
  rw [pieceOpt_table4RepairedOracle, pieceMin_table4RepairedOracle,
    minPiece_table4Repaired_single hρ₀ i]
  fin_cases i <;> fin_cases j <;>
    simp [table4ActiveSet] at hj hne <;>
    simp [table4PieceOptVec, table4MinAtPieceMin] <;> linarith

/-- Explicit 8-arc DAG of the nine-piece example (`0`-indexed arcs
`(6, 0), (6, 1), (6, 2), (1, 3), (3, 2), (3, 4), (5, 3), (5, 8)`). -/
def table4ExplicitArcs : Finset (Fin 9 × Fin 9) :=
  {(6, 0), (6, 1), (6, 2), (1, 3), (3, 2), (3, 4), (5, 3), (5, 8)}

/-- For all $\rho \in [0, 1/10]$, `(uloDigraph (table4RepairedOracle hρ₁) ρ).Adj u v` holds iff
`(u, v)` is one of the 8 directed arcs in `table4ExplicitArcs` (`7→1, 7→2, 7→3, 2→4, 4→3, 4→5,
6→4, 6→9` in `1`-indexed notation). -/
theorem uloDigraph_adj_table4Repaired_iff {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 10)
    (u v : Fin 9) :
    (uloDigraph (table4RepairedOracle hρ₁) ρ).Adj u v ↔ (u, v) ∈ table4ExplicitArcs := by
  rw [uloDigraph_adj, activeSet_table4RepairedProblem hρ₀ hρ₁ u]
  revert u v; decide

/-- No arc `(0, 7)` (`1 → 8` in `1`-indexed notation) is present in
`uloDigraph (table4RepairedOracle hρ₁) ρ` for any $\rho \in [0, 1/10]$. -/
theorem not_uloDigraph_adj_table4Repaired_zero_seven {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 10) :
    ¬ (uloDigraph (table4RepairedOracle hρ₁) ρ).Adj 0 7 := by
  rw [uloDigraph_adj_table4Repaired_iff hρ₀ hρ₁]; decide

/-- `uloDigraph (table4RepairedOracle hρ₁) ρ` has exactly `8` directed arcs for all
$\rho \in [0, 1/10]$. -/
theorem arcCount_uloDigraph_table4Repaired {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 10) :
    (uloDigraph (table4RepairedOracle hρ₁) ρ).arcCount = 8 := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  have heq : (Finset.univ.filter fun p : Fin 9 × Fin 9 ↦
      (uloDigraph (table4RepairedOracle hρ₁) ρ).Adj p.1 p.2) = table4ExplicitArcs := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact uloDigraph_adj_table4Repaired_iff hρ₀ hρ₁ u v
  rw [heq]; decide

/-- In the initial nine-piece DAG, the sinks are precisely `{0, 2, 4, 7, 8}` (`1`-indexed blue
nodes `{1, 3, 5, 8, 9}`). -/
theorem isSink_uloDigraph_table4Repaired_iff {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 10)
    (u : Fin 9) :
    (uloDigraph (table4RepairedOracle hρ₁) ρ).IsSink u ↔
      u ∈ ({0, 2, 4, 7, 8} : Finset (Fin 9)) := by
  simp only [Digraph.isSink_iff, uloDigraph_adj_table4Repaired_iff hρ₀ hρ₁]
  revert u; decide

/-- Visited vertex set `H = {3, 4, 8}` (`1`-indexed `{4, 5, 9}`) after two sink-terminating walks
`{4, 5}` and `{9}`. -/
def table4VisitedAfterTwoWalks : Finset (Fin 9) := {3, 4, 8}

/-- After removing `H = {3, 4, 8}`, the remaining vertex set `Finset.univ \ H` is
`{0, 1, 2, 5, 6, 7}` (`1`-indexed `{1, 2, 3, 6, 7, 8}`) and the induced subdigraph has exact arc
set `{(6, 0), (6, 1), (6, 2)}` (`7→1, 7→2, 7→3`). -/
theorem induce_uloDigraph_table4Repaired_adj_iff {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 10)
    (u v : ((Finset.univ \ table4VisitedAfterTwoWalks : Finset (Fin 9)) : Set (Fin 9))) :
    ((uloDigraph (table4RepairedOracle hρ₁) ρ).induce
      ((Finset.univ \ table4VisitedAfterTwoWalks : Finset (Fin 9)) : Set (Fin 9))).Adj u v ↔
      (u.1, v.1) ∈ ({(6, 0), (6, 1), (6, 2)} : Finset (Fin 9 × Fin 9)) := by
  rw [Digraph.induce_adj, uloDigraph_adj_table4Repaired_iff hρ₀ hρ₁]
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  change u ∈ Finset.univ \ table4VisitedAfterTwoWalks at hu
  change v ∈ Finset.univ \ table4VisitedAfterTwoWalks at hv
  revert u v hu hv; decide

/-- After removing `H = {3, 4, 8}`, the sinks of $G[[n] \setminus H]$ are precisely
`{0, 1, 2, 5, 7}` (`1`-indexed blue nodes `{1, 2, 3, 6, 8}`, where `2` and `6` become new sinks).
-/
theorem subOutdeg_table4Repaired_eq_zero_iff {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 10)
    {u : Fin 9} (hu : u ∈ Finset.univ \ table4VisitedAfterTwoWalks) :
    subOutdeg (table4RepairedOracle hρ₁) ρ (Finset.univ \ table4VisitedAfterTwoWalks) u = 0 ↔
      u ∈ ({0, 1, 2, 5, 7} : Finset (Fin 9)) := by
  rw [subOutdeg_eq_zero_iff_isSink_induce _ _ _ hu, Digraph.isSink_iff]
  simp only [Subtype.forall, Finset.mem_coe,
    induce_uloDigraph_table4Repaired_adj_iff hρ₀ hρ₁]
  revert u hu; decide

/-! ### 3. Oracle Time Complexity, Power-Law Costs, and Abstract Simulator LP -/

/-- Increasing black-box oracle cost hypothesis: each per-piece time function
$T^{(i)} : \mathbb{N} \to \mathbb{R}_+$ is nonnegative and strictly increasing in the number of
kept constraints $|S| \in \{0, \dots, m\}$. -/
def IsIncreasingOracleCost {n : ℕ} (m : ℕ) (T : Fin n → ℕ → ℝ) : Prop :=
  (∀ i : Fin n, ∀ s : ℕ, 0 ≤ T i s) ∧ ∀ i : Fin n, StrictMonoOn (T i) (Set.Icc 0 m)

/-- Definitional unfolding of `IsIncreasingOracleCost`. -/
theorem isIncreasingOracleCost_def {n : ℕ} (m : ℕ) (T : Fin n → ℕ → ℝ) :
    IsIncreasingOracleCost m T ↔
      (∀ i : Fin n, ∀ s : ℕ, 0 ≤ T i s) ∧ ∀ i : Fin n, StrictMonoOn (T i) (Set.Icc 0 m) := by
  rfl

/-- Logical characterization of `IsIncreasingOracleCost`. -/
@[simp, grind =]
theorem isIncreasingOracleCost_iff {n m : ℕ} {T : Fin n → ℕ → ℝ} :
    IsIncreasingOracleCost m T ↔
      (∀ i : Fin n, ∀ s : ℕ, 0 ≤ T i s) ∧ ∀ i : Fin n, StrictMonoOn (T i) (Set.Icc 0 m) := by
  rfl

/-- Under `IsIncreasingOracleCost m T`, solving for a proper constraint subset $S \subsetneq [m]$
takes strictly less time than solving for all $m$ constraints. -/
theorem oracleCost_card_lt_of_ssubset_univ {n m : ℕ} {T : Fin n → ℕ → ℝ}
    (hT : IsIncreasingOracleCost m T) (i : Fin n) {S : Finset (Fin m)}
    (hS : S ⊂ Finset.univ) :
    T i S.card < T i m := by
  have hlt : S.card < m := by simpa using Finset.card_lt_card hS
  exact hT.2 i ⟨Nat.zero_le _, hlt.le⟩ ⟨Nat.zero_le _, le_rfl⟩ hlt

/-- Baseline full-enumeration running time $\sum_{i \in [n]} T^{(i)}(m)$. -/
def enumRunTime (n m : ℕ) (T : Fin n → ℕ → ℝ) : ℝ :=
  ∑ i : Fin n, T i m

/-- Definitional unfolding of `enumRunTime`. -/
theorem enumRunTime_def (n m : ℕ) (T : Fin n → ℕ → ℝ) :
    enumRunTime n m T = ∑ i : Fin n, T i m := by rfl

/-- Total running time $\sum_{i \in H_K} T^{(i)}(m) + \sum_{k=1}^K \sum_{i \in [n] \setminus H_k}
T^{(i)}(|S_k|)$ of the upper-lower optimization procedure stopping after $K$ outer iterations. -/
def uloRunTime {n : ℕ} (K m : ℕ) (H : Fin (K + 1) → Finset (Fin n))
    (S : Fin K → Finset (Fin m)) (T : Fin n → ℕ → ℝ) : ℝ :=
  (∑ i ∈ H (Fin.last K), T i m) +
    ∑ k : Fin K, ∑ i ∈ Finset.univ \ H k.succ, T i (S k).card

/-- Definitional unfolding of `uloRunTime`. -/
theorem uloRunTime_def {n : ℕ} (K m : ℕ) (H : Fin (K + 1) → Finset (Fin n))
    (S : Fin K → Finset (Fin m)) (T : Fin n → ℕ → ℝ) :
    uloRunTime K m H S T =
      (∑ i ∈ H (Fin.last K), T i m) +
        ∑ k : Fin K, ∑ i ∈ Finset.univ \ H k.succ, T i (S k).card := by rfl

/-- When $H_0 = \emptyset$ and $H$ is monotone ($H_k \subseteq H_{k+1}$), the full-constraint cost
$\sum_{i \in H_K} T^{(i)}(m)$ telescopes into the sum over per-iteration increments
$\Delta H_{k+1} = H_{k+1} \setminus H_k$. -/
theorem sum_phaseA_eq_sum_sdiff {n : ℕ} (K m : ℕ) (H : Fin (K + 1) → Finset (Fin n))
    (hH₀ : H 0 = ∅) (hmono : Monotone H) (T : Fin n → ℕ → ℝ) :
    (∑ i ∈ H (Fin.last K), T i m) =
      ∑ k : Fin K, ∑ i ∈ H k.succ \ H k.castSucc, T i m := by
  induction K with
  | zero => simp [Fin.last, hH₀]
  | succ K ih =>
    let H' : Fin (K + 1) → Finset (Fin n) := fun k ↦ H k.castSucc
    have hH'₀ : H' 0 = ∅ := by simpa [H'] using hH₀
    have hmono' : Monotone H' := fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hsub : H (Fin.last K).castSucc ⊆ H (Fin.last (K + 1)) :=
      hmono (Fin.castSucc_le_succ (Fin.last K))
    have hunion : H (Fin.last K).castSucc ∪
        (H (Fin.last (K + 1)) \ H (Fin.last K).castSucc) = H (Fin.last (K + 1)) :=
      Finset.union_sdiff_of_subset hsub
    have hdisj : Disjoint (H (Fin.last K).castSucc)
        (H (Fin.last (K + 1)) \ H (Fin.last K).castSucc) := Finset.disjoint_sdiff
    rw [← hunion, Finset.sum_union hdisj, Fin.sum_univ_castSucc]
    have hprev := ih H' hH'₀ hmono'
    simpa [H', Fin.succ_last] using congrArg
      (· + ∑ i ∈ H (Fin.last (K + 1)) \ H (Fin.last K).castSucc, T i m) hprev

/-- **Constraint-set union recurrence**: if $S_0 = \emptyset$ and $S_{k+1} = S_k \cup C_k \cup
\{\bar{j}_k\}$ for every $k$, then $S_{k+1} = \bigcup_{t=0}^k (C_t \cup \{\bar{j}_t\})$. -/
theorem constraintSet_union_recurrence {m : ℕ} {S C : ℕ → Finset (Fin m)} {jBar : ℕ → Fin m}
    (hS₀ : S 0 = ∅) (hrec : ∀ k : ℕ, S (k + 1) = S k ∪ C k ∪ {jBar k}) (k : ℕ) :
    S (k + 1) = (Finset.range (k + 1)).biUnion (fun t ↦ C t ∪ {jBar t}) := by
  have hall : ∀ K : ℕ, S K = (Finset.range K).biUnion (fun t ↦ C t ∪ {jBar t}) := by
    intro K
    induction K with
    | zero => simpa using hS₀
    | succ t ih =>
      rw [hrec t, ih, Finset.range_add_one, Finset.biUnion_insert, Finset.union_assoc,
        Finset.union_comm (C t ∪ {jBar t})]
  exact hall (k + 1)

/-- Interior-point power-law oracle time cost $T(s) = C + s^r$. -/
noncomputable def powerLawCost (C r : ℝ) (s : ℕ) : ℝ :=
  C + (s : ℝ) ^ r

/-- Definitional unfolding of `powerLawCost`. -/
theorem powerLawCost_def (C r : ℝ) (s : ℕ) :
    powerLawCost C r s = C + (s : ℝ) ^ r := by rfl

/-- Positivity $0 < C + s^r$ for $C > 0$ and any $r \in \mathbb{R}$, $s \in \mathbb{N}$. -/
theorem powerLawCost_pos {C : ℝ} (hC : 0 < C) (r : ℝ) (s : ℕ) :
    0 < powerLawCost C r s :=
  add_pos_of_pos_of_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg s) r)

/-- Strict monotonicity of `powerLawCost C r` on $\mathbb{N}$ whenever $r > 0$. -/
theorem strictMono_powerLawCost (C : ℝ) {r : ℝ} (hr : 0 < r) :
    StrictMono (powerLawCost C r) := fun s₁ s₂ hs ↦ by
  dsimp [powerLawCost]
  linarith [Real.rpow_lt_rpow (Nat.cast_nonneg s₁) (Nat.cast_lt.mpr hs) hr]

/-- For $C > 0$ and $r > 0$, the uniform power-law model `fun _ ↦ powerLawCost C r` satisfies
`IsIncreasingOracleCost m`. -/
theorem isIncreasingOracleCost_powerLawCost {n : ℕ} (m : ℕ) {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    IsIncreasingOracleCost m (fun _ : Fin n ↦ powerLawCost C r) :=
  ⟨fun _ s ↦ (powerLawCost_pos hC r s).le, fun _ ↦ (strictMono_powerLawCost C hr).strictMonoOn _⟩

/-- Closed-form running time $\Gamma_{\mathrm{ES}}(k) = k \cdot (C + m^r)$ after $k$ enumeration
steps under the power-law cost model. -/
noncomputable def gammaES (C r : ℝ) (m k : ℕ) : ℝ :=
  (k : ℝ) * (C + (m : ℝ) ^ r)

/-- Definitional unfolding of `gammaES`. -/
theorem gammaES_def (C r : ℝ) (m k : ℕ) :
    gammaES C r m k = (k : ℝ) * (C + (m : ℝ) ^ r) := by rfl

/-- Closed-form running time $\Gamma_{\mathrm{ULO}}(K) = |H_K| \cdot (C + m^r) +
\sum_{k=1}^K (n - |H_k|) \cdot (C + |S_k|^r)$ under the power-law cost model. -/
noncomputable def gammaULO (C r : ℝ) (n m K : ℕ) (H : Fin (K + 1) → Finset (Fin n))
    (S : Fin K → Finset (Fin m)) : ℝ :=
  ((H (Fin.last K)).card : ℝ) * (C + (m : ℝ) ^ r) +
    ∑ k : Fin K, ((n - (H k.succ).card : ℕ) : ℝ) * (C + ((S k).card : ℝ) ^ r)

/-- Definitional unfolding of `gammaULO`. -/
theorem gammaULO_def (C r : ℝ) (n m K : ℕ) (H : Fin (K + 1) → Finset (Fin n))
    (S : Fin K → Finset (Fin m)) :
    gammaULO C r n m K H S =
      ((H (Fin.last K)).card : ℝ) * (C + (m : ℝ) ^ r) +
        ∑ k : Fin K, ((n - (H k.succ).card : ℕ) : ℝ) * (C + ((S k).card : ℝ) ^ r) := by rfl

/-- Exact specialization `enumRunTime n m (fun _ ↦ powerLawCost C r) = gammaES C r m n`. -/
@[simp]
theorem enumRunTime_powerLawCost (C r : ℝ) (n m : ℕ) :
    enumRunTime n m (fun _ ↦ powerLawCost C r) = gammaES C r m n := by
  simp [enumRunTime, powerLawCost, gammaES]; ring

/-- Exact specialization `uloRunTime K m H S (fun _ ↦ powerLawCost C r) = gammaULO C r n m K H S`.
-/
@[simp]
theorem uloRunTime_powerLawCost (C r : ℝ) (n m K : ℕ) (H : Fin (K + 1) → Finset (Fin n))
    (S : Fin K → Finset (Fin m)) :
    uloRunTime K m H S (fun _ ↦ powerLawCost C r) = gammaULO C r n m K H S := by
  simp only [uloRunTime, powerLawCost, gammaULO, Finset.sum_const, nsmul_eq_mul]
  congr 2; ext k
  have hcard : (Finset.univ \ H k.succ).card = n - (H k.succ).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-- Positivity $0 < \Gamma_{\mathrm{ES}}(n)$ whenever $n > 0$ and $C > 0$. -/
theorem gammaES_pos {C : ℝ} (r : ℝ) {n : ℕ} (m : ℕ) (hn : 0 < n) (hC : 0 < C) :
    0 < gammaES C r m n :=
  mul_pos (Nat.cast_pos.mpr hn) (powerLawCost_pos hC r m)

/-- Performance time ratio $\Upsilon = \Gamma_{\mathrm{ULO}}(K) / \Gamma_{\mathrm{ES}}(n)$. -/
noncomputable def perfRatio (C r : ℝ) (n m K : ℕ) (H : Fin (K + 1) → Finset (Fin n))
    (S : Fin K → Finset (Fin m)) : ℝ :=
  gammaULO C r n m K H S / gammaES C r m n

/-- Definitional unfolding of `perfRatio`. -/
theorem perfRatio_def (C r : ℝ) (n m K : ℕ) (H : Fin (K + 1) → Finset (Fin n))
    (S : Fin K → Finset (Fin m)) :
    perfRatio C r n m K H S = gammaULO C r n m K H S / gammaES C r m n := by rfl

/-- For $n > 0$ and $C > 0$, $\Upsilon < 1$ holds iff $\Gamma_{\mathrm{ULO}}(K) <
\Gamma_{\mathrm{ES}}(n)$. -/
theorem perfRatio_lt_one_iff {C : ℝ} (r : ℝ) {n : ℕ} (m K : ℕ) (hn : 0 < n) (hC : 0 < C)
    (H : Fin (K + 1) → Finset (Fin n)) (S : Fin K → Finset (Fin m)) :
    perfRatio C r n m K H S < 1 ↔ gammaULO C r n m K H S < gammaES C r m n :=
  div_lt_one (gammaES_pos r m hn hC)

/-- Normalized multi-start performance ratio
$(\Gamma_{\mathrm{ES}}(n))^{-1} \sum_{\hat{i} \in P} |P|^{-1} \Gamma_{\mathrm{ULO}}(K(\hat{i}))$
averaged over a subset $P \subseteq [n]$ of starting pieces. -/
noncomputable def normalizedPerfRatio (C r : ℝ) (n m : ℕ) (PSet : Finset (Fin n))
    (K : Fin n → ℕ) (H : ∀ i, Fin (K i + 1) → Finset (Fin n))
    (S : ∀ i, Fin (K i) → Finset (Fin m)) : ℝ :=
  (gammaES C r m n)⁻¹ *
    ∑ iHat ∈ PSet, ((PSet.card : ℝ)⁻¹ * gammaULO C r n m (K iHat) (H iHat) (S iHat))

/-- Definitional unfolding of `normalizedPerfRatio`. -/
theorem normalizedPerfRatio_def (C r : ℝ) (n m : ℕ) (PSet : Finset (Fin n))
    (K : Fin n → ℕ) (H : ∀ i, Fin (K i + 1) → Finset (Fin n))
    (S : ∀ i, Fin (K i) → Finset (Fin m)) :
    normalizedPerfRatio C r n m PSet K H S =
      (gammaES C r m n)⁻¹ *
        ∑ iHat ∈ PSet, ((PSet.card : ℝ)⁻¹ * gammaULO C r n m (K iHat) (H iHat) (S iHat)) := by
  rfl

/-- `normalizedPerfRatio` equals the sample mean $|P|^{-1} \sum_{\hat{i} \in P} \Upsilon(\hat{i})$
of individual performance ratios. -/
theorem normalizedPerfRatio_eq_mean_perfRatio (C r : ℝ) (n m : ℕ) (PSet : Finset (Fin n))
    (K : Fin n → ℕ) (H : ∀ i, Fin (K i + 1) → Finset (Fin n))
    (S : ∀ i, Fin (K i) → Finset (Fin m)) :
    normalizedPerfRatio C r n m PSet K H S =
      (PSet.card : ℝ)⁻¹ * ∑ iHat ∈ PSet, perfRatio C r n m (K iHat) (H iHat) (S iHat) := by
  simp only [normalizedPerfRatio, perfRatio, div_eq_mul_inv]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- For $n > 0$, $C > 0$, and nonempty $P$, `normalizedPerfRatio < 1` iff the total running time
across $\hat{i} \in P$ is strictly smaller than $|P| \cdot \Gamma_{\mathrm{ES}}(n)$. -/
theorem normalizedPerfRatio_lt_one_iff {C : ℝ} (r : ℝ) {n : ℕ} (m : ℕ) (hn : 0 < n) (hC : 0 < C)
    {PSet : Finset (Fin n)} (hP : PSet.Nonempty) (K : Fin n → ℕ)
    (H : ∀ i, Fin (K i + 1) → Finset (Fin n)) (S : ∀ i, Fin (K i) → Finset (Fin m)) :
    normalizedPerfRatio C r n m PSet K H S < 1 ↔
      ∑ iHat ∈ PSet, gammaULO C r n m (K iHat) (H iHat) (S iHat) <
        (PSet.card : ℝ) * gammaES C r m n := by
  have hES : 0 < gammaES C r m n := gammaES_pos r m hn hC
  have hcard : 0 < (PSet.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hrewrite : normalizedPerfRatio C r n m PSet K H S =
      ((∑ iHat ∈ PSet, gammaULO C r n m (K iHat) (H iHat) (S iHat)) / (PSet.card : ℝ)) /
        gammaES C r m n := by
    rw [normalizedPerfRatio, ← Finset.mul_sum, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hrewrite, div_lt_one hES, div_lt_iff₀ hcard, mul_comm]

/-- Parametrized simulator lower-bound gap
$\min\{1 - |\mathcal{C}(i) \cap S| / |\mathcal{C}(i)|, (1 - |S| / m)^{3/2}\} \cdot \bar{\theta}$.
-/
noncomputable def simLowerBoundGap {m : ℕ} (Ci S : Finset (Fin m)) (θBar : ℝ) : ℝ :=
  min (1 - ((Ci ∩ S).card : ℝ) / (Ci.card : ℝ))
    ((1 - (S.card : ℝ) / (m : ℝ)) ^ ((3 : ℝ) / 2)) * θBar

/-- Definitional unfolding of `simLowerBoundGap`. -/
theorem simLowerBoundGap_def {m : ℕ} (Ci S : Finset (Fin m)) (θBar : ℝ) :
    simLowerBoundGap Ci S θBar =
      min (1 - ((Ci ∩ S).card : ℝ) / (Ci.card : ℝ))
        ((1 - (S.card : ℝ) / (m : ℝ)) ^ ((3 : ℝ) / 2)) * θBar := by rfl

/-- When $\bar{\theta} \ge 0$, `simLowerBoundGap Ci S θBar` is nonnegative, and when $m > 0$,
$\mathcal{C}(i)$ is nonempty, and $\mathcal{C}(i) \subseteq S$, the lower-bound gap vanishes
($\nu(\{i\}, S) = \nu^{(i)}$). -/
theorem simLowerBoundGap_nonneg_and_eq_zero_of_subset {m : ℕ} (hm : 0 < m)
    {Ci S : Finset (Fin m)} (hCi : Ci.Nonempty) {θBar : ℝ} (hθ : 0 ≤ θBar) :
    0 ≤ simLowerBoundGap Ci S θBar ∧
      (Ci ⊆ S → simLowerBoundGap Ci S θBar = 0) := by
  have hCi_pos : 0 < (Ci.card : ℝ) := Nat.cast_pos.mpr hCi.card_pos
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hSm : (S.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
  have hrpow : 0 ≤ (1 - (S.card : ℝ) / (m : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one hm_pos).mpr hSm)) _
  have hfrac : 0 ≤ 1 - ((Ci ∩ S).card : ℝ) / (Ci.card : ℝ) := by
    have hle : ((Ci ∩ S).card : ℝ) ≤ (Ci.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    exact sub_nonneg.mpr ((div_le_one hCi_pos).mpr hle)
  refine ⟨mul_nonneg (le_min hfrac hrpow) hθ, fun hsub ↦ ?_⟩
  rw [simLowerBoundGap, Finset.inter_eq_left.mpr hsub, div_self hCi_pos.ne', sub_self,
    min_eq_left hrpow, zero_mul]

/-- Every acyclic digraph on `Fin n` has total outdegree $\sum_{i \in [n]} \mathrm{outdeg}(i) =
|E|$ satisfying $2 |E| \le n (n - 1)$. -/
theorem two_mul_arcCount_le_of_isAcyclic {n : ℕ} {G : Digraph (Fin n)} (hAcyc : G.IsAcyclic) :
    (∑ i : Fin n, G.outDegree i) = G.arcCount ∧ 2 * G.arcCount ≤ n * (n - 1) := by
  refine ⟨G.sum_outDegree_eq_arcCount, ?_⟩
  have hdisj : Disjoint G G.reverse :=
    disjoint_iff.mpr (Digraph.isOriented_iff_inf_reverse_eq_bot.mp hAcyc.isOriented)
  have hle : G ⊔ G.reverse ≤ (⊤ : Digraph (Fin n)).loopless := by
    intro u v huv
    rw [Digraph.loopless_adj]
    refine ⟨trivial, ?_⟩
    rcases huv with h | h
    · exact hAcyc.isLoopless.ne_of_adj h
    · exact (hAcyc.isLoopless.ne_of_adj h).symm
  have h2 : 2 * G.arcCount = (G ⊔ G.reverse).arcCount := by
    rw [Digraph.arcCount_sup_of_disjoint hdisj, G.arcCount_reverse, two_mul]
  have htop : (⊤ : Digraph (Fin n)).loopless.arcCount = n * (n - 1) := by
    have hpart : (⊤ : Digraph (Fin n)).loopless ⊔ Digraph.diagDigraph (Fin n) = ⊤ := by
      ext u v; by_cases h : u = v <;> simp [h]
    have hd : Disjoint (⊤ : Digraph (Fin n)).loopless (Digraph.diagDigraph (Fin n)) :=
      disjoint_sdiff_self_left
    have hdiag : (Digraph.diagDigraph (Fin n)).arcCount = n := by
      classical
      rw [Digraph.arcCount_eq_card_filter]
      refine (Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.diagDigraph_adj] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    have hsum := Digraph.arcCount_sup_of_disjoint hd
    rw [hpart, Digraph.arcCount_top, Fintype.card_fin, hdiag] at hsum
    rcases n with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  calc 2 * G.arcCount = (G ⊔ G.reverse).arcCount := h2
    _ ≤ (⊤ : Digraph (Fin n)).loopless.arcCount := Digraph.arcCount_mono hle
    _ = n * (n - 1) := htop

/-- Feasibility predicate for the abstract simulator value-assignment linear program on a digraph
`G : Digraph (Fin n)` with arc weights `θ`, strict-inequality margin `ξ`, and upper bound `Λ`. -/
def IsAbstractAssignFeasible {n : ℕ} (G : Digraph (Fin n)) (θ : Fin n → Fin n → ℝ)
    (ξ Λ : ℝ) (FVec νVec : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, FVec i ≤ νVec i ∧ νVec i ≤ Λ) ∧
    (∀ i iPlus : Fin n, G.Adj i iPlus →
      νVec iPlus ≤ νVec i - θ i iPlus ∧ νVec iPlus ≤ FVec i - ξ) ∧
    (∀ i : Fin n, G.outDegree i = 0 → νVec i = FVec i)

/-- Definitional unfolding of `IsAbstractAssignFeasible`. -/
theorem isAbstractAssignFeasible_def {n : ℕ} (G : Digraph (Fin n)) (θ : Fin n → Fin n → ℝ)
    (ξ Λ : ℝ) (FVec νVec : Fin n → ℝ) :
    IsAbstractAssignFeasible G θ ξ Λ FVec νVec ↔
      (∀ i : Fin n, FVec i ≤ νVec i ∧ νVec i ≤ Λ) ∧
        (∀ i iPlus : Fin n, G.Adj i iPlus →
          νVec iPlus ≤ νVec i - θ i iPlus ∧ νVec iPlus ≤ FVec i - ξ) ∧
        (∀ i : Fin n, G.outDegree i = 0 → νVec i = FVec i) := by rfl

/-- Logical characterization of `IsAbstractAssignFeasible`. -/
@[simp, grind =]
theorem isAbstractAssignFeasible_iff {n : ℕ} {G : Digraph (Fin n)} {θ : Fin n → Fin n → ℝ}
    {ξ Λ : ℝ} {FVec νVec : Fin n → ℝ} :
    IsAbstractAssignFeasible G θ ξ Λ FVec νVec ↔
      (∀ i : Fin n, FVec i ≤ νVec i ∧ νVec i ≤ Λ) ∧
        (∀ i iPlus : Fin n, G.Adj i iPlus →
          νVec iPlus ≤ νVec i - θ i iPlus ∧ νVec iPlus ≤ FVec i - ξ) ∧
        (∀ i : Fin n, G.outDegree i = 0 → νVec i = FVec i) := by rfl

/-- If `ξ > 0` and `(FVec, νVec)` is feasible for the value-assignment LP on `G`, then `G` must be
acyclic. -/
theorem isAcyclic_of_isAbstractAssignFeasible {n : ℕ} {G : Digraph (Fin n)}
    {θ : Fin n → Fin n → ℝ} {ξ Λ : ℝ} (hξ : 0 < ξ) {FVec νVec : Fin n → ℝ}
    (hfeas : IsAbstractAssignFeasible G θ ξ Λ FVec νVec) :
    G.IsAcyclic := by
  have hlt : ∀ {u v : Fin n}, TransGen G.Adj u v → νVec v < νVec u := by
    intro u v htr
    induction htr with
    | @single w hadj => linarith [(hfeas.2.1 u w hadj).2, (hfeas.1 u).1]
    | @tail w z _ hadj ih => linarith [(hfeas.2.1 w z hadj).2, (hfeas.1 w).1]
  exact fun _ hvv ↦ lt_irrefl _ (hlt hvv)

/-- **Universal feasibility and exact global maximum attainment for the simulator LP**: for every
acyclic digraph `G : Digraph (Fin n)`, arbitrary arc weights `θ`, margin `ξ > 0`, and upper bound
`Λ`, there exists a feasible pair `(FStar, νStar)` that simultaneously dominates every feasible
`νVec` componentwise, maximizes $\langle \mathbf{1}_n, \nu \rangle = \sum_{i \in [n]} \nu^{(i)}$
over all feasible pairs, and satisfies the strict transition inequality
$\nu^{*(i_+)} < F^{*(i)} \le \nu^{*(i)}$ on every arc $(i, i_+)$ of `G`. -/
theorem exists_optimal_abstractAssignLP {n : ℕ} {G : Digraph (Fin n)} (hAcyc : G.IsAcyclic)
    (θ : Fin n → Fin n → ℝ) {ξ : ℝ} (hξ : 0 < ξ) (Λ : ℝ) :
    ∃ FStar νStar : Fin n → ℝ,
      IsAbstractAssignFeasible G θ ξ Λ FStar νStar ∧
      (∀ FVec νVec : Fin n → ℝ, IsAbstractAssignFeasible G θ ξ Λ FVec νVec →
        (∀ i : Fin n, νVec i ≤ νStar i) ∧
        ⟪onesVec n, WithLp.toLp 2 νVec⟫_ℝ ≤ ⟪onesVec n, WithLp.toLp 2 νStar⟫_ℝ) ∧
      (∀ i iPlus : Fin n, G.Adj i iPlus → νStar iPlus < FStar i ∧ FStar i ≤ νStar i) := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hAcyc
  let rel : Fin n → Fin n → Prop := fun u v ↦ (σ u).1 < (σ v).1
  have hwf : WellFounded rel := InvImage.wf (fun v : Fin n ↦ (σ v).1) wellFounded_lt
  let step : (v : Fin n) → (∀ u : Fin n, rel u v → ℝ) → ℝ := fun v rec ↦
    (insert (0 : ℝ) ((Finset.univ.filter fun u : Fin n ↦ G.Adj u v).attach.image
      fun ⟨u, hu⟩ ↦ rec u (Fin.lt_def.mp (hσ (Finset.mem_filter.mp hu).2)) +
        max (θ u v) ξ)).max' (Finset.insert_nonempty 0 _)
  let inPenalty : Fin n → ℝ := hwf.fix step
  have hinPenalty_eq : ∀ v : Fin n, inPenalty v =
      (insert (0 : ℝ) ((Finset.univ.filter fun u : Fin n ↦ G.Adj u v).attach.image
        fun ⟨u, hu⟩ ↦ inPenalty u + max (θ u v) ξ)).max' (Finset.insert_nonempty 0 _) :=
    fun v ↦ hwf.fix_eq step v
  have hinPenalty_nonneg : ∀ v : Fin n, 0 ≤ inPenalty v := fun v ↦ by
    rw [hinPenalty_eq v]
    exact Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)
  have hinPenalty_step : ∀ {u v : Fin n}, G.Adj u v →
      inPenalty u + max (θ u v) ξ ≤ inPenalty v := fun {u v} huv ↦ by
    rw [hinPenalty_eq v]
    have hu_mem : u ∈ Finset.univ.filter (fun w : Fin n ↦ G.Adj w v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩
    refine Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨⟨u, hu_mem⟩, Finset.mem_attach _ _, rfl⟩
  let νStar : Fin n → ℝ := fun i ↦ Λ - inPenalty i
  have hfeasStar : IsAbstractAssignFeasible G θ ξ Λ νStar νStar := by
    refine ⟨fun i ↦ ⟨le_rfl, sub_le_self Λ (hinPenalty_nonneg i)⟩,
      fun u v huv ↦ ?_, fun _ _ ↦ rfl⟩
    have hst := hinPenalty_step huv
    exact ⟨by linarith [le_max_left (θ u v) ξ], by linarith [le_max_right (θ u v) ξ]⟩
  refine ⟨νStar, νStar, hfeasStar, ?_, fun u v huv ↦ ?_⟩
  · intro FVec νVec hfeas
    have hdom : ∀ v : Fin n, inPenalty v ≤ Λ - νVec v := fun v ↦ by
      induction v using hwf.induction with
      | h v ih =>
        rw [hinPenalty_eq v]
        refine Finset.max'_le _ _ _ fun y hy ↦ ?_
        rcases Finset.mem_insert.mp hy with rfl | hy_img
        · exact sub_nonneg.mpr (hfeas.1 v).2
        · obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hy_img
          have huv : G.Adj u v := (Finset.mem_filter.mp hu).2
          have hrel : rel u v := Fin.lt_def.mp (hσ huv)
          have ihu : inPenalty u ≤ Λ - νVec u := ih u hrel
          have h1 : νVec v ≤ νVec u - θ u v := (hfeas.2.1 u v huv).1
          have h2 : νVec v ≤ νVec u - ξ :=
            (hfeas.2.1 u v huv).2.trans (sub_le_sub_right (hfeas.1 u).1 ξ)
          have hmax : max (θ u v) ξ ≤ νVec u - νVec v :=
            max_le (by linarith) (by linarith)
          linarith
    have hpt : ∀ i : Fin n, νVec i ≤ νStar i := fun i ↦ by
      dsimp [νStar]; linarith [hdom i]
    refine ⟨hpt, ?_⟩
    rw [inner_onesVec_left, inner_onesVec_left]
    exact Finset.sum_le_sum fun i _ ↦ hpt i
  · exact ⟨by linarith [(hfeasStar.2.1 u v huv).2], le_rfl⟩

/-- For $\xi > 0$, the simulator value-assignment LP is feasible on `G : Digraph (Fin n)` if and
only if `G` is acyclic. -/
theorem nonempty_abstractAssignFeasible_iff_isAcyclic {n : ℕ} {G : Digraph (Fin n)}
    (θ : Fin n → Fin n → ℝ) {ξ : ℝ} (hξ : 0 < ξ) (Λ : ℝ) :
    (∃ FVec νVec : Fin n → ℝ, IsAbstractAssignFeasible G θ ξ Λ FVec νVec) ↔ G.IsAcyclic :=
  ⟨fun ⟨_, _, hfeas⟩ ↦ isAcyclic_of_isAbstractAssignFeasible hξ hfeas, fun hAcyc ↦
    let ⟨FStar, νStar, hfeas, _, _⟩ := exists_optimal_abstractAssignLP hAcyc θ hξ Λ
    ⟨FStar, νStar, hfeas⟩⟩

/-! ### 4. Simplex Biconvex Reformulation, Alternating Minimization, and Enumeration Traces -/

/-- Biconvex objective $\sum_{i \in [n]} q^{(i)} f^{(i)}(x)$ pairing a primal point $x \in
\mathbb{R}^d$ with a simplex weight vector $q \in \Delta^n$. -/
def simplexBiconvexObj {d n m : ℕ} (P : MSProblem d n m)
    (x : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, q i * P.piece i x

/-- Definitional unfolding of `simplexBiconvexObj`. -/
theorem simplexBiconvexObj_def {d n m : ℕ} (P : MSProblem d n m)
    (x : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin n)) :
    simplexBiconvexObj P x q = ∑ i : Fin n, q i * P.piece i x := by rfl

/-- Evaluating `simplexBiconvexObj` at `EuclideanSpace.single iPlus 1` selects `P.piece iPlus x`.
-/
@[simp]
theorem simplexBiconvexObj_single_one {d n m : ℕ} (P : MSProblem d n m)
    (x : EuclideanSpace ℝ (Fin d)) (iPlus : Fin n) :
    simplexBiconvexObj P x (EuclideanSpace.single iPlus (1 : ℝ)) = P.piece iPlus x := by
  let _ := P
  simp [simplexBiconvexObj]

/-- For every fixed $x$, `q ↦ simplexBiconvexObj P x q` is convex on `simplexSet n`. -/
theorem convexOn_simplexBiconvexObj_right {d n m : ℕ} (P : MSProblem d n m)
    (x : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ (simplexSet n) (simplexBiconvexObj P x) := by
  have hconv_simplex : Convex ℝ (simplexSet n) := by
    refine fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_
    rw [mem_simplexSet_iff, inner_onesVec_left] at hq₁ hq₂ ⊢
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hq₁.1, hq₂.1, mul_one, hab]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hq₁.2 i)) (mul_nonneg hb (hq₂.2 i))
  refine ⟨hconv_simplex, fun q₁ _ q₂ _ a b _ _ _ ↦ ?_⟩
  simp only [simplexBiconvexObj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_rfl

/-- Under `HasConvexContinuousPieces P` on a convex base set $\mathcal{X}$, fixing any
$q \in \Delta^n$ yields a convex function `x ↦ simplexBiconvexObj P x q` on $\mathcal{X}$. -/
theorem convexOn_simplexBiconvexObj_left {d n m : ℕ} {P : MSProblem d n m}
    (hP : HasConvexContinuousPieces P) (hX : Convex ℝ P.baseSet)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ simplexSet n) :
    ConvexOn ℝ P.baseSet (fun x ↦ simplexBiconvexObj P x q) := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [simplexBiconvexObj]
  calc ∑ i : Fin n, q i * P.piece i (a • x + b • y)
      ≤ ∑ i : Fin n, q i * (a * P.piece i x + b * P.piece i y) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((hP.convexOn_baseSet hX i).2 hx hy ha hb hab) (hq.2 i)
    _ = a * (∑ i : Fin n, q i * P.piece i x) + b * (∑ i : Fin n, q i * P.piece i y) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun i _ ↦ ?_; ring)

/-- For $n \ge 1$ and every $q \in \Delta^n$, `P.minPiece x ≤ simplexBiconvexObj P x q`. -/
theorem minPiece_le_simplexBiconvexObj {d n m : ℕ} [NeZero n] (P : MSProblem d n m)
    (x : EuclideanSpace ℝ (Fin d)) {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ simplexSet n) :
    P.minPiece x ≤ simplexBiconvexObj P x q := by
  obtain ⟨hsum, hnonneg⟩ := mem_simplexSet_iff.mp hq
  rw [inner_onesVec_left] at hsum
  calc P.minPiece x = ∑ i : Fin n, q i * P.minPiece x := by
        rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i : Fin n, q i * P.piece i x :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (P.minPiece_le_piece i x) (hnonneg i)

/-- At every point $x \in \mathbb{R}^d$ ($n \ge 1$), `P.minPiece x` is the least value of
`simplexBiconvexObj P x` over `simplexSet n`. -/
theorem isLeast_image_simplexSet_simplexBiconvexObj {d n m : ℕ} [NeZero n] (P : MSProblem d n m)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsLeast ((simplexBiconvexObj P x) '' simplexSet n) (P.minPiece x) := by
  obtain ⟨i₀, hi₀⟩ := P.exactActiveSet_nonempty x
  refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), single_one_mem_simplexSet i₀, ?_⟩, ?_⟩
  · rw [simplexBiconvexObj_single_one, P.mem_exactActiveSet_iff.mp hi₀]
  · rintro _ ⟨q, hq, rfl⟩
    exact minPiece_le_simplexBiconvexObj P x hq

/-- **Simplex biconvex reformulation of `(MS)`**: for $n \ge 1$,
$F^* = \inf_{x \in \mathcal{X} \cap \mathcal{D}^{([m])}} \inf_{q \in \Delta^n}
\sum_{i=1}^n q^{(i)} f^{(i)}(x)$. -/
theorem optVal_eq_iInf_simplexBiconvexObj {d n m : ℕ} [NeZero n] (P : MSProblem d n m) :
    P.optVal =
      ⨅ x ∈ P.fullFeasible, ⨅ q ∈ simplexSet n, (simplexBiconvexObj P x q : EReal) := by
  rw [P.optVal_eq_iInf_fullFeasible]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ le_antisymm ?_ ?_
  · exact le_iInf₂ fun q hq ↦ EReal.coe_le_coe_iff.mpr (minPiece_le_simplexBiconvexObj P x hq)
  · obtain ⟨i₀, hi₀⟩ := P.exactActiveSet_nonempty x
    refine (iInf₂_le (EuclideanSpace.single i₀ (1 : ℝ)) (single_one_mem_simplexSet i₀)).trans ?_
    rw [simplexBiconvexObj_single_one, P.mem_exactActiveSet_iff.mp hi₀]

/-- **Alternating minimization ($q$-step)**: if $i_+ \in \mathcal{A}(x)$, then
$q_+ = e_{i_+} \in \Delta^n$ minimizes `simplexBiconvexObj P x` over `simplexSet n`. -/
theorem isMinOn_simplexBiconvexObj_single_of_mem_exactActiveSet {d n m : ℕ} [NeZero n]
    (P : MSProblem d n m) {x : EuclideanSpace ℝ (Fin d)} {iPlus : Fin n}
    (hiPlus : iPlus ∈ P.exactActiveSet x) :
    EuclideanSpace.single iPlus (1 : ℝ) ∈ simplexSet n ∧
      IsMinOn (simplexBiconvexObj P x) (simplexSet n) (EuclideanSpace.single iPlus (1 : ℝ)) := by
  refine ⟨single_one_mem_simplexSet iPlus, fun q hq ↦ ?_⟩
  change simplexBiconvexObj P x (EuclideanSpace.single iPlus (1 : ℝ)) ≤ simplexBiconvexObj P x q
  rw [simplexBiconvexObj_single_one, P.mem_exactActiveSet_iff.mp hiPlus]
  exact minPiece_le_simplexBiconvexObj P x hq

/-- Characterization: $e_{i_+}$ minimizes `simplexBiconvexObj P x` over $\Delta^n$ iff
$i_+ \in \mathcal{A}(x)$. -/
theorem isMinOn_simplexBiconvexObj_single_iff_mem_exactActiveSet {d n m : ℕ} [NeZero n]
    (P : MSProblem d n m) (x : EuclideanSpace ℝ (Fin d)) (iPlus : Fin n) :
    IsMinOn (simplexBiconvexObj P x) (simplexSet n) (EuclideanSpace.single iPlus (1 : ℝ)) ↔
      iPlus ∈ P.exactActiveSet x := by
  refine ⟨fun hmin ↦ ?_, fun hi ↦
    (isMinOn_simplexBiconvexObj_single_of_mem_exactActiveSet P hi).2⟩
  obtain ⟨i₀, hi₀⟩ := P.exactActiveSet_nonempty x
  have hle : P.piece iPlus x ≤ P.minPiece x := by
    have h := hmin (single_one_mem_simplexSet i₀)
    simpa [simplexBiconvexObj_single_one, P.mem_exactActiveSet_iff.mp hi₀] using h
  exact P.mem_exactActiveSet_iff.mpr (le_antisymm hle (P.minPiece_le_piece iPlus x))

/-- **Alternating minimization ($x$-step)**: fixing $q_+ = e_{i_+}$, $x_{++} = x^*(i_+)$ minimizes
`x ↦ simplexBiconvexObj P x q_+` over $\mathcal{X} \cap \mathcal{D}^{([m])}$. -/
theorem isMinOn_simplexBiconvexObj_pieceMin {d n m : ℕ} {P : MSProblem d n m}
    (O : SubproblemOracle P) (iPlus : Fin n) :
    IsMinOn (fun x ↦ simplexBiconvexObj P x (EuclideanSpace.single iPlus (1 : ℝ)))
      P.fullFeasible (O.pieceMin iPlus) := by
  intro x hx
  change simplexBiconvexObj P (O.pieceMin iPlus) (EuclideanSpace.single iPlus (1 : ℝ)) ≤
    simplexBiconvexObj P x (EuclideanSpace.single iPlus (1 : ℝ))
  rw [simplexBiconvexObj_single_one, simplexBiconvexObj_single_one]
  exact O.pieceOpt_le iPlus hx

/-- Permutation-induced enumeration trace $(t_k, \hat{F}_k) =
(\sum_{k'=1}^k t^{(\varrho(k'))}, \min_{k'=1,\dots,k} \nu^{(\varrho(k'))})$ after $k \ge 1$
subproblem evaluations under permutation $\varrho \in \mathfrak{S}_n$. -/
noncomputable def enumPermTrace {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (t : Fin n → ℝ) (ϱ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 0 < k) :
    ℝ × ℝ :=
  let pref : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  have hpref : pref.Nonempty := ⟨⟨0, NeZero.pos n⟩, by simp [pref, hk]⟩
  (∑ j ∈ pref, t (ϱ j), pref.inf' hpref fun j ↦ O.pieceOpt (ϱ j))

/-- Definitional unfolding of `enumPermTrace`. -/
theorem enumPermTrace_def {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (t : Fin n → ℝ) (ϱ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 0 < k) :
    enumPermTrace O t ϱ k hk =
      ((Finset.univ.filter fun j : Fin n ↦ j.1 < k).sum (fun j ↦ t (ϱ j)),
        (Finset.univ.filter fun j : Fin n ↦ j.1 < k).inf'
          ⟨⟨0, NeZero.pos n⟩, by simp [hk]⟩ (fun j ↦ O.pieceOpt (ϱ j))) := by rfl

/-- Along any permutation $\varrho$, the primal upper bound of `enumPermTrace` is monotonically
nonincreasing in $k$ and bounded below by $F^* = \mathrm{optReal}$. -/
theorem enumPermTrace_snd_antitone_and_ge_optReal {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (t : Fin n → ℝ) (ϱ : Equiv.Perm (Fin n))
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hle : k₁ ≤ k₂) :
    O.optReal ≤ (enumPermTrace O t ϱ k₂ hk₂).2 ∧
      (enumPermTrace O t ϱ k₂ hk₂).2 ≤ (enumPermTrace O t ϱ k₁ hk₁).2 := by
  dsimp [enumPermTrace]
  refine ⟨Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le O.pieceOpt (Finset.mem_univ (ϱ j)),
    Finset.le_inf' _ _ fun j hj ↦ Finset.inf'_le _ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj hle

/-- **Full-sweep ($k = n$) enumeration evaluation**: at $k = n$, `enumPermTrace` achieves total
elapsed time $\sum_{i \in [n]} t^{(i)}$ and exact global optimal value $F^* = \mathrm{optReal}$,
independently of the permutation $\varrho$. -/
theorem enumPermTrace_full_sweep {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (t : Fin n → ℝ) (ϱ : Equiv.Perm (Fin n)) :
    enumPermTrace O t ϱ n (NeZero.pos n) = (∑ i : Fin n, t i, O.optReal) := by
  have hpref_eq : (Finset.univ.filter fun j : Fin n ↦ j.1 < n) = Finset.univ := by
    ext j; simp
  apply Prod.ext
  · dsimp [enumPermTrace]
    rw [hpref_eq]
    exact Equiv.sum_comp ϱ t
  · dsimp [enumPermTrace]
    rw [optReal_eq_inf'_pieceOpt]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hmem : ϱ.symm i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < n) := by simp
      exact (Finset.inf'_le (fun j ↦ O.pieceOpt (ϱ j)) hmem).trans_eq (by simp)
    · exact Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le O.pieceOpt (Finset.mem_univ (ϱ j))

/-- Permutation invariance of `enumPermTrace` at full sweep $k = n$. -/
theorem enumPermTrace_full_sweep_eq_of_perm {d n m : ℕ} [NeZero n] {P : MSProblem d n m}
    (O : SubproblemOracle P) (t : Fin n → ℝ) (ϱ₁ ϱ₂ : Equiv.Perm (Fin n)) :
    enumPermTrace O t ϱ₁ n (NeZero.pos n) = enumPermTrace O t ϱ₂ n (NeZero.pos n) := by
  rw [enumPermTrace_full_sweep O t ϱ₁, enumPermTrace_full_sweep O t ϱ₂]

end Papers.arxiv_2412_04625
