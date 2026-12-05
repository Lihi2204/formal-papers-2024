module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarel Cohen, Lior Kamma, Aikaterini
   Niklanovits, "A New Approach for Approximating Directed Rooted Networks", arXiv:2407.07543,
   https://arxiv.org/abs/2407.07543. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Algorithms.ShortestPaths.FloydWarshall
public import CslibFrontier.Algorithms.ShortestPaths.Power
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2407_07543.Defs
public import Papers.arxiv_2407_07543.TIntersecting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Metric-Completion Graph $G^F$, Core-Cover Reduction, and Discrepancy Analysis

This module formalizes the auxiliary graphs $G^0$, $G^1$, and $G^F$ from Section 3.1 and
Appendix C.3 of Cohen, Kamma, and Niklanovits, *"A New Approach for Approximating Directed Rooted
Networks"* (`arXiv:2407.07543`), together with:

* Algorithm `alg:GFConst` (`main.tex:711-727`) for constructing $E^0$ via polynomial-time minimum
  cuts (`edmondsKarpDense`) and $G^1$ via Floyd–Warshall (`Cslib.Algorithms.ShortestPaths.fwStep`);
* Lemma `l:reduce` (`main.tex:499-507`), mapping any core cover in $G^1$ back to $E \setminus
  E_\ell$ without increasing weight;
* Lemma `l:strictEnough` (`main.tex:523-540`), showing core covers and strict-core covers coincide;
* Case-1 analysis of Lemma `l:strictPossible` (`main.tex:511-521`) and Lemma `l:strictAlgorithm`
  (`main.tex:543-545`): the literal edge-deletion rule in `main.tex:493` reverses the implication
  used in the proof (`main.tex:517`), which can delete outgoing edges from Steiner vertices and
  force every core cover in the literal $G^F$ to exceed $\mathrm{opt}_{\mathrm{aug}}$ by an
  arbitrarily large factor even for $|S| = 1$. We prove compiling counterexamples to the literal
  definition (`lemma_strictPossible_literal_counterexample`,
  `lemma_strictAlgorithm_literal_counterexample`) and establish the sharp repair `auxGraphEdges`
  matching `main.tex:517, 539` (`exists_auxGraph_coreCover_le_optAug`).

## Main definitions

* `Papers.arxiv_2407_07543.zeroEdges` ($E^0$), `auxEdges0` ($E(G^0)$), `auxWeight0` ($w^0$).
* `Papers.arxiv_2407_07543.auxWeightMatrix`, `metricDist`, `metricEdges` ($E(G^1)$),
  `metricWeight` ($w^1$).
* `Papers.arxiv_2407_07543.auxGraphLiteralEdges` (literal $G^F$, `main.tex:493`) and
  `auxGraphEdges` (repaired $G^F$).
* `Papers.arxiv_2407_07543.sepZeroNetwork`, `decideZeroEdge`: polynomial-time Edmonds–Karp
  decision procedure for $E^0$ (Algorithm `alg:GFConst`, `main.tex:711-724`).

## Main results

* `Papers.arxiv_2407_07543.mem_zeroEdges_iff_forall_minCut_ge`, `decideZeroEdge_spec`:
  correctness and polynomial augmentation bound of Algorithm `alg:GFConst`.
* `Papers.arxiv_2407_07543.floydWarshall_eq_metricDist`: equivalence of `metricDist` with
  Floyd–Warshall (`fwStep`).
* `Papers.arxiv_2407_07543.reduce_coreCover`: Lemma `l:reduce` (`main.tex:499`).
* `Papers.arxiv_2407_07543.coversCores_iff_coversStrictCores`: Lemma `l:strictEnough`
  (`main.tex:523`).
* `Papers.arxiv_2407_07543.exists_auxGraph_coreCover_le_optAug`: repaired Lemma
  `l:strictPossible` (`main.tex:511`).
* `Papers.arxiv_2407_07543.lemma_strictPossible_literal_counterexample`,
  `lemma_strictAlgorithm_literal_counterexample`: Case-1 counterexamples to literal `main.tex:493`.
-/

public section

namespace Papers.arxiv_2407_07543

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.ShortestPaths

section AuxGraphDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The zero-weight shortcut edge set $E^0 = \{uv : \forall X \in \mathcal{F}^F,\ v \in X \implies
u \in X\}$ (`main.tex:489`). -/
def zeroEdges (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ) (F : Finset (V × V)) :
    Finset (V × V) :=
  Finset.univ.filter (fun e ↦ ∀ X ∈ residualTightFamily G E_l l F, e.2 ∈ X → e.1 ∈ X)

/-- Edge set $(E \setminus E_\ell) \cup E^0$ of the intermediate graph $G^0$ (`main.tex:489`). -/
def auxEdges0 (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ) (F : Finset (V × V)) :
    Finset (V × V) :=
  (G.edges \ E_l) ∪ zeroEdges G E_l l F

/-- Weight assignment $w^0$ on $G^0$: `0` on $F \cup E^0$, and `G.weight e` otherwise
(`main.tex:490`). -/
def auxWeight0 (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ) (F : Finset (V × V))
    (e : V × V) : ℝ :=
  if e ∈ F ∪ zeroEdges G E_l l F then 0 else G.weight e

/-- Tropical adjacency weight matrix of $G^0$ over `MinTropical (WithTop ℝ)`. Non-edges carry
tropical zero `0 = trop ⊤`. -/
def auxWeightMatrix (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ) (F : Finset (V × V)) :
    Matrix V V (MinTropical (WithTop ℝ)) :=
  fun u v ↦
    if (u, v) ∈ auxEdges0 G E_l l F then
      MinTropical.trop (auxWeight0 G E_l l F (u, v) : WithTop ℝ)
    else
      0

/-- Shortest-path distance matrix $D$ of $G^0$ computed via tropical matrix power
`(1 + W) ^ (|V| - 1)`, coinciding with Floyd–Warshall (`floydWarshall_eq_metricDist`). -/
noncomputable def metricDist (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ)
    (F : Finset (V × V)) : Matrix V V (MinTropical (WithTop ℝ)) :=
  (1 + auxWeightMatrix G E_l l F) ^ (Fintype.card V - 1)

/-- Reachable edge set $E(G^1) = \{(u, v) : w^1_{uv} < \infty\}$ of the metric completion $G^1$
(`main.tex:491`). -/
noncomputable def metricEdges (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ)
    (F : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e ↦ metricDist G E_l l F e.1 e.2 ≠ 0)

/-- Real-valued edge weight $w^1_{uv}$ on $G^1$ (the finite shortest-path distance in $G^0$, or
`0` for unreachable pairs outside `metricEdges`). -/
noncomputable def metricWeight (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ)
    (F : Finset (V × V)) (e : V × V) : ℝ :=
  match (metricDist G E_l l F e.1 e.2).untrop with
  | ⊤ => 0
  | (r : ℝ) => r

/-- The union of terminal sets of minimal elements $\bigcup_{C \in \mathcal{M}(\mathcal{F}^F)}
(C \cap T)$. -/
def minTerminals (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ) (F : Finset (V × V)) :
    Finset V :=
  (minimalElements (residualTightFamily G E_l l F)).biUnion (fun C ↦ C ∩ G.terminals)

/-- **Literal $G^F$ edge set from `main.tex:493`**: removes all edges outgoing from
$u \in V \setminus \bigcup_{C \in \mathcal{M}(\mathcal{F}^F)} (C \cap T)$ for which there exists
$s \in \bigcup_{C \in \mathcal{M}(\mathcal{F}^F)} (C \cap T)$ such that every $X \in \mathcal{F}^F$
containing $s$ also contains $u$. -/
noncomputable def auxGraphLiteralEdges (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ)
    (F : Finset (V × V)) : Finset (V × V) := by
  classical
  exact (metricEdges G E_l l F).filter (fun e ↦
    ¬ (e.1 ∉ minTerminals G E_l l F ∧
      ∃ s ∈ minTerminals G E_l l F, ∀ X ∈ residualTightFamily G E_l l F, s ∈ X → e.1 ∈ X))

/-- **Repaired $G^F$ edge set** (matching `main.tex:517, 539`): removes from $G^1$ all edges
outgoing from $u \in T \setminus \bigcup_{C \in \mathcal{M}(\mathcal{F}^F)} (C \cap T)$ for which
there exists $s \in \bigcup_{C \in \mathcal{M}(\mathcal{F}^F)} (C \cap T)$ such that every
$X \in \mathcal{F}^F$ containing $u$ also contains $s$. -/
noncomputable def auxGraphEdges (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ)
    (F : Finset (V × V)) : Finset (V × V) := by
  classical
  exact (metricEdges G E_l l F).filter (fun e ↦
    ¬ (e.1 ∈ G.terminals \ minTerminals G E_l l F ∧
      ∃ s ∈ minTerminals G E_l l F, ∀ X ∈ residualTightFamily G E_l l F, e.1 ∈ X → s ∈ X))

end AuxGraphDefs

section BasicAuxAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership characterization of `zeroEdges`. -/
theorem mem_zeroEdges {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ} {e : V × V} :
    e ∈ zeroEdges G E_l l F ↔ ∀ X ∈ residualTightFamily G E_l l F, e.2 ∈ X → e.1 ∈ X := by
  simp [zeroEdges]

/-- Membership characterization of `auxEdges0`. -/
theorem mem_auxEdges0 {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ} {e : V × V} :
    e ∈ auxEdges0 G E_l l F ↔ e ∈ G.edges \ E_l ∨ e ∈ zeroEdges G E_l l F := by
  simp [auxEdges0]

/-- Non-negativity of `auxWeight0` on `auxEdges0`. -/
theorem auxWeight0_nonneg {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ} {e : V × V}
    (he : e ∈ auxEdges0 G E_l l F) : 0 ≤ auxWeight0 G E_l l F e := by
  unfold auxWeight0
  split_ifs with h
  · exact le_rfl
  · rcases mem_auxEdges0.mp he with hE | h0
    · exact G.weight_nonneg e (Finset.mem_sdiff.mp hE).1
    · exact absurd (Finset.mem_union_right F h0) h

/-- `auxWeight0` is bounded above by `G.weight` on `G.edges`. -/
theorem auxWeight0_le_weight {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ} {e : V × V}
    (he : e ∈ G.edges) : auxWeight0 G E_l l F e ≤ G.weight e := by
  unfold auxWeight0
  split_ifs
  · exact G.weight_nonneg e he
  · exact le_rfl

/-- `auxWeight0` equals `G.weight` outside `F ∪ zeroEdges`. -/
theorem auxWeight0_eq_weight_of_not_mem {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ}
    {e : V × V} (he : e ∉ F ∪ zeroEdges G E_l l F) :
    auxWeight0 G E_l l F e = G.weight e := by
  simp [auxWeight0, he]

/-- `auxWeight0` vanishes on `F ∪ zeroEdges`. -/
theorem auxWeight0_eq_zero_of_mem {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ}
    {e : V × V} (he : e ∈ F ∪ zeroEdges G E_l l F) :
    auxWeight0 G E_l l F e = 0 := by
  simp [auxWeight0, he]

/-- Every entry of `auxWeightMatrix` is non-negative (`1 ≤ W u v` in `MinTropical (WithTop ℝ)`). -/
theorem one_le_auxWeightMatrix (G : KDSTInstance V) (E_l F : Finset (V × V)) (l : ℕ) (u v : V) :
    (1 : MinTropical (WithTop ℝ)) ≤ auxWeightMatrix G E_l l F u v := by
  unfold auxWeightMatrix
  split_ifs with h
  · rw [← MinTropical.untrop_le_iff]
    change (0 : WithTop ℝ) ≤ (auxWeight0 G E_l l F (u, v) : WithTop ℝ)
    exact WithTop.coe_le_coe.mpr (auxWeight0_nonneg h)
  · rw [← MinTropical.untrop_le_iff]
    exact le_top

/-- Every walk weight in `auxWeightMatrix` is at least tropical `1` (real `0`). -/
theorem one_le_walkWeight_auxWeightMatrix (G : KDSTInstance V) (E_l F : Finset (V × V)) (l : ℕ) :
    ∀ (u : V) (p : List V),
      (1 : MinTropical (WithTop ℝ)) ≤ walkWeight (auxWeightMatrix G E_l l F) u p := by
  intro u p
  induction p generalizing u with
  | nil => simp [walkWeight_nil]
  | cons v p ih =>
    rw [walkWeight_cons]
    have h1 := one_le_auxWeightMatrix G E_l F l u v
    have h2 := ih v
    simpa only [one_mul] using mul_le_mul' h1 h2

/-- `auxWeightMatrix` has no negative cycles. -/
theorem noNegCycle_auxWeightMatrix (G : KDSTInstance V) (E_l F : Finset (V × V)) (l : ℕ) :
    NoNegCycle (auxWeightMatrix G E_l l F) :=
  fun u p _ ↦ one_le_walkWeight_auxWeightMatrix G E_l F l u p

/-- `metricDist` is the exact shortest-distance matrix of $G^0$. -/
theorem isShortestDistances_metricDist (G : KDSTInstance V) (E_l F : Finset (V × V)) (l : ℕ) :
    IsShortestDistances (auxWeightMatrix G E_l l F) (metricDist G E_l l F) :=
  isShortestDistances_one_add_pow (noNegCycle_auxWeightMatrix G E_l F l) le_rfl

/-- **Floyd–Warshall computation of $G^1$** (`main.tex:725`): for any vertex list `ks` containing
every vertex, running `Cslib.Algorithms.ShortestPaths.fwStep` over `ks` produces `metricDist`. -/
theorem floydWarshall_eq_metricDist (G : KDSTInstance V) (E_l F : Finset (V × V)) (l : ℕ)
    {ks : List V} (hks : ∀ v : V, v ∈ ks) :
    ks.foldl fwStep (withOneDiag (auxWeightMatrix G E_l l F)) = metricDist G E_l l F :=
  (isShortestDistances_foldl_fwStep (noNegCycle_auxWeightMatrix G E_l F l) hks).unique
    (isShortestDistances_metricDist G E_l F l)

/-- Membership in `metricEdges` means finite shortest-path distance in $G^0$. -/
theorem mem_metricEdges {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ} {e : V × V} :
    e ∈ metricEdges G E_l l F ↔ metricDist G E_l l F e.1 e.2 ≠ 0 := by
  classical
  simp [metricEdges]

/-- Characterization of `metricDist u v` for reachable pairs via `metricWeight`. -/
theorem metricDist_eq_trop_metricWeight {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ}
    {e : V × V} (he : e ∈ metricEdges G E_l l F) :
    metricDist G E_l l F e.1 e.2 = MinTropical.trop (metricWeight G E_l l F e : WithTop ℝ) := by
  have hne : (metricDist G E_l l F e.1 e.2).untrop ≠ ⊤ := by
    intro htop
    apply (mem_metricEdges.mp he)
    exact MinTropical.untrop_injective htop
  unfold metricWeight
  cases h : (metricDist G E_l l F e.1 e.2).untrop with
  | top => exact absurd h hne
  | coe r =>
    simp only
    exact MinTropical.untrop_injective (by simp [h])

/-- Every `metricWeight` is non-negative. -/
theorem metricWeight_nonneg (G : KDSTInstance V) (E_l F : Finset (V × V)) (l : ℕ) (e : V × V) :
    0 ≤ metricWeight G E_l l F e := by
  by_cases he : e ∈ metricEdges G E_l l F
  · have hsound := exists_walk_of_one_add_pow (auxWeightMatrix G E_l l F)
      (Fintype.card V - 1) e.1 e.2
    rcases hsound with h0 | ⟨p, _, _, hwp⟩
    · exact absurd h0 (mem_metricEdges.mp he)
    · have h1 : (1 : MinTropical (WithTop ℝ)) ≤ metricDist G E_l l F e.1 e.2 := by
        change (1 : MinTropical (WithTop ℝ)) ≤
          ((1 + auxWeightMatrix G E_l l F) ^ (Fintype.card V - 1)) e.1 e.2
        rw [← hwp]
        exact one_le_walkWeight_auxWeightMatrix G E_l F l e.1 p
      rw [metricDist_eq_trop_metricWeight he, ← MinTropical.untrop_le_iff] at h1
      exact WithTop.coe_le_coe.mp h1
  · have h0 : metricDist G E_l l F e.1 e.2 = 0 := not_not.mp (mt mem_metricEdges.mpr he)
    have htop : (metricDist G E_l l F e.1 e.2).untrop = ⊤ := by simp [h0]
    simp [metricWeight, htop]

/-- Every edge of $G^0$ belongs to $E(G^1)$ with `metricWeight ≤ auxWeight0`. -/
theorem mem_metricEdges_of_mem_auxEdges0 {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ}
    {e : V × V} (he : e ∈ auxEdges0 G E_l l F) :
    e ∈ metricEdges G E_l l F ∧ metricWeight G E_l l F e ≤ auxWeight0 G E_l l F e := by
  have hle : metricDist G E_l l F e.1 e.2 ≤ auxWeightMatrix G E_l l F e.1 e.2 := by
    by_cases hcard : Fintype.card V ≤ 1
    · have heq : e.1 = e.2 := Fintype.card_le_one_iff.mp hcard e.1 e.2
      have h0 : Fintype.card V - 1 = 0 := by omega
      unfold metricDist
      rw [h0, pow_zero, heq, Matrix.one_apply_eq]
      exact one_le_auxWeightMatrix G E_l F l e.2 e.2
    · have hge1 : 1 ≤ Fintype.card V - 1 := by omega
      have h1 := one_add_pow_apply_le (auxWeightMatrix G E_l l F) (Fintype.card V - 1)
        e.1 [e.2] (by simpa using hge1)
      simpa [metricDist, walkWeight_cons, walkWeight_nil] using h1
  have hmat : auxWeightMatrix G E_l l F e.1 e.2 =
      MinTropical.trop (auxWeight0 G E_l l F e : WithTop ℝ) := by
    simp [auxWeightMatrix, he]
  rw [hmat] at hle
  have hmem : e ∈ metricEdges G E_l l F := by
    rw [mem_metricEdges]
    intro h0
    rw [h0, ← MinTropical.untrop_le_iff] at hle
    simp only [MinTropical.untrop_zero, MinTropical.untrop_trop] at hle
    exact WithTop.top_ne_coe (top_unique hle).symm
  refine ⟨hmem, ?_⟩
  rw [metricDist_eq_trop_metricWeight hmem, ← MinTropical.untrop_le_iff] at hle
  exact WithTop.coe_le_coe.mp hle

/-- Every edge of $E \setminus E_\ell$ belongs to $E(G^1)$ with $w^1_e \le w_e$. -/
theorem mem_metricEdges_of_mem_sdiff {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ}
    {e : V × V} (he : e ∈ G.edges \ E_l) :
    e ∈ metricEdges G E_l l F ∧ metricWeight G E_l l F e ≤ G.weight e := by
  obtain ⟨hmem, hle⟩ := mem_metricEdges_of_mem_auxEdges0 (G := G) (E_l := E_l) (l := l) (F := F)
    (mem_auxEdges0.mpr (Or.inl he))
  exact ⟨hmem, hle.trans (auxWeight0_le_weight (Finset.mem_sdiff.mp he).1)⟩

/-- Membership characterization of `auxGraphLiteralEdges`. -/
theorem mem_auxGraphLiteralEdges {G : KDSTInstance V} {E_l F : Finset (V × V)} {l : ℕ}
    {e : V × V} :
    e ∈ auxGraphLiteralEdges G E_l l F ↔
      e ∈ metricEdges G E_l l F ∧
        ¬ (e.1 ∉ minTerminals G E_l l F ∧
          ∃ s ∈ minTerminals G E_l l F,
            ∀ X ∈ residualTightFamily G E_l l F, s ∈ X → e.1 ∈ X) := by
  classical
  simp [auxGraphLiteralEdges]

/-- `auxGraphLiteralEdges` is a subset of `metricEdges`. -/
theorem auxGraphLiteralEdges_subset_metricEdges (G : KDSTInstance V) (E_l : Finset (V × V))
    (l : ℕ) (F : Finset (V × V)) :
    auxGraphLiteralEdges G E_l l F ⊆ metricEdges G E_l l F := by
  classical
  exact Finset.filter_subset _ _

/-- `auxGraphEdges` is a subset of `metricEdges`. -/
theorem auxGraphEdges_subset_metricEdges (G : KDSTInstance V) (E_l : Finset (V × V)) (l : ℕ)
    (F : Finset (V × V)) :
    auxGraphEdges G E_l l F ⊆ metricEdges G E_l l F := by
  classical
  exact Finset.filter_subset _ _

/-- Under `TerminalsZeroOutDeg`, every edge of $E \setminus E_\ell$ survives in the repaired
auxiliary graph `auxGraphEdges`. -/
theorem sdiff_subset_auxGraphEdges (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    (E_l F : Finset (V × V)) (l : ℕ) :
    G.edges \ E_l ⊆ auxGraphEdges G E_l l F := by
  classical
  intro e he
  unfold auxGraphEdges
  rw [Finset.mem_filter]
  refine ⟨(mem_metricEdges_of_mem_sdiff he).1, ?_⟩
  rintro ⟨heT, _⟩
  exact hT.not_mem (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp heT).1

end BasicAuxAPI

section AlgorithmGFConst

/-- **Correctness characterization of Algorithm `alg:GFConst` (`main.tex:711-724`)**: an ordered
pair $(u, v)$ belongs to $E^0$ if and only if for every $C \in \mathcal{M}(\mathcal{F}^F)$ and
every vertex cut $U$ separating $C \cup \{v\}$ from $\{r, u\}$, $|\varrho_{E_\ell \cup F}(U)| \ge
\ell + 1$. -/
theorem mem_zeroEdges_iff_forall_minCut_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : KDSTInstance V) {E_l F : Finset (V × V)} {l : ℕ}
    (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l) (u v : V) :
    (u, v) ∈ zeroEdges G E_l l F ↔
      ∀ C ∈ minimalElements (residualTightFamily G E_l l F),
        ∀ U : Finset V, C ⊆ U → v ∈ U → G.root ∉ U → u ∉ U →
          l + 1 ≤ (enteringEdges (E_l ∪ F) U).card := by
  have hdisj : Disjoint E_l F := by
    rw [Finset.disjoint_right]
    intro e heF
    exact (Finset.mem_sdiff.mp (hF heF)).2
  have hEl_cuts := ((isFeasibleKDST_iff_forall_cut G l E_l).mp
    (KDSTInstance.isOutconnected_iff.mp hEl)).2
  rw [mem_zeroEdges]
  constructor
  · intro h0 C hC U hCU hvU hrU huU
    have hCT : (C ∩ G.terminals).Nonempty :=
      (residualTightFamily_isTIntersecting G hEl F).nonempty_inter C (minimalElements_subset _ hC)
    have hUtarget : U ∈ targetFamily G := by
      obtain ⟨t, ht⟩ := hCT
      rw [Finset.mem_inter] at ht
      exact mem_targetFamily.mpr ⟨hrU, ⟨t, Finset.mem_inter.mpr ⟨hCU ht.1, ht.2⟩⟩⟩
    have hElU := hEl_cuts U hUtarget
    rw [card_enteringEdges_union_of_disjoint hdisj]
    by_contra hlt
    have hEl_eq : (enteringEdges E_l U).card = l := by omega
    have hF0 : (enteringEdges F U).card = 0 := by omega
    have hUmem : U ∈ residualTightFamily G E_l l F :=
      mem_residualTightFamily.mpr
        ⟨mem_tightFamily.mpr ⟨hUtarget, hEl_eq⟩, Finset.card_eq_zero.mp hF0⟩
    exact huU (h0 U hUmem hvU)
  · intro hmin X hX hvX
    by_contra huX
    obtain ⟨C, hCmin, hCX⟩ := exists_minimal_subset hX
    have hXmem := mem_residualTightFamily.mp hX
    have hXtight := mem_tightFamily.mp hXmem.1
    have hrX := (mem_targetFamily.mp hXtight.1).1
    have hge := hmin C hCmin X hCX hvX hrX huX
    rw [card_enteringEdges_union_of_disjoint hdisj, hXtight.2, hXmem.2, Finset.card_empty,
      Nat.add_zero] at hge
    omega

/-- Auxiliary reversed flow network on `Fin n` used in Algorithm `alg:GFConst` (`main.tex:711-724`)
to compute the minimum capacity cut separating `C ∪ {v}` from `{r, u}` in `(V, H)`. High-capacity
arcs `(v, c)` (`c ∈ C`) enforce `C ⊆ X`, and `(u, r)` enforces `u ∉ X`. -/
@[expose] def sepZeroNetwork {n : ℕ} (H : Finset (Fin n × Fin n)) (l : ℕ) (r u v : Fin n)
    (C : Finset (Fin n)) : Network (Fin n) where
  cap x y :=
    (if (y, x) ∈ H then 1 else 0) +
      (if x = v ∧ y ∈ C then l + 1 else 0) +
      (if x = u ∧ y = r then l + 1 else 0)
  s := v
  t := r

/-- Computable polynomial-time test (Algorithm `alg:GFConst`, `main.tex:711-724`) deciding whether
`(u, v) ∈ E^0` via `edmondsKarpDense` calls over `C ∈ ℳ`. -/
def decideZeroEdge {n : ℕ} (H : Finset (Fin n × Fin n)) (l : ℕ) (r u v : Fin n)
    (ℳ : Finset (Finset (Fin n))) : Bool :=
  if _hvr : v = r then true
  else
    decide (∀ C ∈ ℳ, l + 1 ≤ (edmondsKarpDense (sepZeroNetwork H l r u v C)).flow.value)

/-- Cut capacity identity for `sepZeroNetwork` when `C ⊆ X` and `u ∉ X`. -/
private theorem cutCapacity_sepZeroNetwork_eq {n : ℕ} (H : Finset (Fin n × Fin n)) (l : ℕ)
    (r u v : Fin n) (C X : Finset (Fin n)) (hCX : C ⊆ X) (huX : u ∉ X) :
    (sepZeroNetwork H l r u v C).cutCapacity X = (enteringEdges H X).card := by
  rw [← cutCapacity_revUnitNetwork H r v X]
  unfold Network.cutCapacity sepZeroNetwork
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
  rw [revUnitNetwork_cap]
  have hyX : y ∉ X := (Finset.mem_sdiff.mp hy).2
  have hyC : y ∉ C := fun h ↦ hyX (hCX h)
  have hxu : x ≠ u := fun h ↦ huX (h ▸ hx)
  simp [hyC, hxu]

/-- Any cut in `sepZeroNetwork` failing `C ⊆ X` or `u ∉ X` has capacity at least `l + 1`. -/
private theorem le_cutCapacity_sepZeroNetwork_of_violated {n : ℕ} (H : Finset (Fin n × Fin n))
    (l : ℕ) (r u v : Fin n) (C X : Finset (Fin n)) (hvX : v ∈ X) (hrX : r ∉ X)
    (hviol : ¬ (C ⊆ X ∧ u ∉ X)) :
    l + 1 ≤ (sepZeroNetwork H l r u v C).cutCapacity X := by
  unfold Network.cutCapacity sepZeroNetwork
  let g : Fin n → Fin n → ℕ := fun x y ↦
    (if (y, x) ∈ H then 1 else 0) +
      (if x = v ∧ y ∈ C then l + 1 else 0) +
      (if x = u ∧ y = r then l + 1 else 0)
  change l + 1 ≤ ∑ x ∈ X, ∑ y ∈ Finset.univ \ X, g x y
  by_cases hCX : C ⊆ X
  · have huX : u ∈ X := by
      by_contra h
      exact hviol ⟨hCX, h⟩
    have hrS : r ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrX⟩
    have h1 : g u r ≤ ∑ y ∈ Finset.univ \ X, g u y :=
      Finset.single_le_sum (f := g u) (fun _ _ ↦ Nat.zero_le _) hrS
    have h2 : ∑ y ∈ Finset.univ \ X, g u y ≤ ∑ x ∈ X, ∑ y ∈ Finset.univ \ X, g x y :=
      Finset.single_le_sum (f := fun x ↦ ∑ y ∈ Finset.univ \ X, g x y)
        (fun _ _ ↦ Nat.zero_le _) huX
    have h3 : l + 1 ≤ g u r := by simp [g]
    omega
  · rw [Finset.not_subset] at hCX
    obtain ⟨c, hcC, hcX⟩ := hCX
    have hcS : c ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcX⟩
    have h1 : g v c ≤ ∑ y ∈ Finset.univ \ X, g v y :=
      Finset.single_le_sum (f := g v) (fun _ _ ↦ Nat.zero_le _) hcS
    have h2 : ∑ y ∈ Finset.univ \ X, g v y ≤ ∑ x ∈ X, ∑ y ∈ Finset.univ \ X, g x y :=
      Finset.single_le_sum (f := fun x ↦ ∑ y ∈ Finset.univ \ X, g x y)
        (fun _ _ ↦ Nat.zero_le _) hvX
    have h3 : l + 1 ≤ g v c := by
      simp only [g, hcC, and_self, ↓reduceIte]
      omega
    omega

/-- **Correctness of `decideZeroEdge` (Algorithm `alg:GFConst`, `main.tex:711-724`)**:
`decideZeroEdge` returns `true` iff `(u, v) ∈ zeroEdges G E_l l F`, using at most
`|ℳ| ≤ |T|` calls to `edmondsKarpDense` (each performing at most `n^3` augmentations). -/
theorem decideZeroEdge_spec {n : ℕ} (G : KDSTInstance (Fin n))
    {E_l F : Finset (Fin n × Fin n)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hF : F ⊆ G.edges \ E_l) (u v : Fin n) :
    decideZeroEdge (E_l ∪ F) l G.root u v
        (minimalElements (residualTightFamily G E_l l F)) = true ↔
      (u, v) ∈ zeroEdges G E_l l F := by
  rw [mem_zeroEdges_iff_forall_minCut_ge G hEl hF u v]
  unfold decideZeroEdge
  by_cases hvr : v = G.root
  · simp only [hvr, ↓reduceDIte, true_iff]
    intro _ _ U _ hvU hrU _
    exact absurd hvU hrU
  · simp only [hvr, ↓reduceDIte, decide_eq_true_eq]
    constructor
    · intro hall C hC U hCU hvU hrU huU
      have hEK := edmondsKarpDense_correct
        (N := sepZeroNetwork (E_l ∪ F) l G.root u v C) hvr
      have hge := hall C hC
      have hmin := hEK.2.1.2 U ⟨hvU, hrU⟩
      rw [hEK.2.2.1] at hge
      rw [cutCapacity_sepZeroNetwork_eq (E_l ∪ F) l G.root u v C U hCU huU] at hmin
      omega
    · intro hcuts C hC
      have hEK := edmondsKarpDense_correct
        (N := sepZeroNetwork (E_l ∪ F) l G.root u v C) hvr
      set out := edmondsKarpDense (sepZeroNetwork (E_l ∪ F) l G.root u v C)
      rw [hEK.2.2.1]
      by_cases hvalid : C ⊆ out.cut ∧ u ∉ out.cut
      · rw [cutCapacity_sepZeroNetwork_eq (E_l ∪ F) l G.root u v C out.cut hvalid.1 hvalid.2]
        have hle := hcuts C hC out.cut hvalid.1 hEK.2.1.1.1 hEK.2.1.1.2 hvalid.2
        exact_mod_cast hle
      · have hle := le_cutCapacity_sepZeroNetwork_of_violated (E_l ∪ F) l G.root u v C out.cut
          hEK.2.1.1.1 hEK.2.1.1.2 hvalid
        exact_mod_cast hle

end AlgorithmGFConst

section WalkArcs

/-- Ordered arc list of a walk starting at `u` and visiting vertices `p`. -/
def walkArcList {V : Type*} : V → List V → List (V × V)
  | _, [] => []
  | u, v :: p => (u, v) :: walkArcList v p

/-- Every crossing walk from `u ∉ X` to `p.getLastD u ∈ X` contains an arc `(a, b)` with
`a ∉ X` and `b ∈ X`. -/
private theorem exists_crossing_arc_of_walk {V : Type*} {X : Finset V} :
    ∀ (u : V) (p : List V), u ∉ X → p.getLastD u ∈ X →
      ∃ e ∈ walkArcList u p, e.1 ∉ X ∧ e.2 ∈ X := by
  intro u p
  induction p generalizing u with
  | nil =>
    intro hu hlast
    exact absurd hlast hu
  | cons v p ih =>
    intro hu hlast
    by_cases hv : v ∈ X
    · exact ⟨(u, v), List.mem_cons_self, hu, hv⟩
    · have hlast' : p.getLastD v ∈ X := by
        cases p with
        | nil => simpa using hlast
        | cons w q =>
          have hcons : (v :: w :: q).getLastD u = (w :: q).getLastD v := by
            simp [List.getLastD]
          exact hcons ▸ hlast
      obtain ⟨e, he, he1, he2⟩ := ih v hv hlast'
      exact ⟨e, List.mem_cons_of_mem _ he, he1, he2⟩

end WalkArcs

section ReduceAndStrictEnough

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If a walk in `auxWeightMatrix` has finite weight (not tropical `0`), then every arc on the walk
belongs to `auxEdges0` and the sum of `auxWeight0` over its deduplicated arc finset is bounded by
the walk's real weight. -/
private theorem walkArcList_spec (G : KDSTInstance V) (E_l F : Finset (V × V)) (l : ℕ) :
    ∀ (u : V) (p : List V) (r : ℝ),
      walkWeight (auxWeightMatrix G E_l l F) u p = MinTropical.trop (r : WithTop ℝ) →
      (∀ e ∈ walkArcList u p, e ∈ auxEdges0 G E_l l F) ∧
        edgeWeight (auxWeight0 G E_l l F) (walkArcList u p).toFinset ≤ r := by
  intro u p
  induction p generalizing u with
  | nil =>
    intro r hr
    rw [walkWeight_nil] at hr
    have hr0 : (0 : WithTop ℝ) = (r : WithTop ℝ) := congrArg MinTropical.untrop hr
    have hr' : r = 0 := (WithTop.coe_inj.mp hr0).symm
    subst hr'
    simp [walkArcList, edgeWeight_empty]
  | cons v p ih =>
    intro r hr
    rw [walkWeight_cons] at hr
    have hmem : (u, v) ∈ auxEdges0 G E_l l F := by
      by_contra hnot
      have h0 : auxWeightMatrix G E_l l F u v = 0 := by simp [auxWeightMatrix, hnot]
      rw [h0, zero_mul] at hr
      exact WithTop.top_ne_coe (congrArg MinTropical.untrop hr)
    have htail_ne : walkWeight (auxWeightMatrix G E_l l F) v p ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact WithTop.top_ne_coe (congrArg MinTropical.untrop hr)
    have htail_top : (walkWeight (auxWeightMatrix G E_l l F) v p).untrop ≠ ⊤ := by
      intro htop
      exact htail_ne (MinTropical.untrop_injective htop)
    cases ht : (walkWeight (auxWeightMatrix G E_l l F) v p).untrop with
    | top => exact absurd ht htail_top
    | coe r' =>
      have hwt : walkWeight (auxWeightMatrix G E_l l F) v p =
          MinTropical.trop (r' : WithTop ℝ) := MinTropical.untrop_injective (by simp [ht])
      obtain ⟨hmem_tail, hle_tail⟩ := ih v r' hwt
      have hmat : auxWeightMatrix G E_l l F u v =
          MinTropical.trop (auxWeight0 G E_l l F (u, v) : WithTop ℝ) := by
        simp [auxWeightMatrix, hmem]
      rw [hmat, hwt] at hr
      have hr_eq : auxWeight0 G E_l l F (u, v) + r' = r := by
        have h := congrArg MinTropical.untrop hr
        simp only [MinTropical.untrop_mul, MinTropical.untrop_trop] at h
        exact WithTop.coe_inj.mp (by simpa [WithTop.coe_add] using h)
      refine ⟨fun e he ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp he with rfl | htail
        · exact hmem
        · exact hmem_tail e htail
      · simp only [walkArcList, List.toFinset_cons]
        have hnn : 0 ≤ auxWeight0 G E_l l F (u, v) := auxWeight0_nonneg hmem
        by_cases hin : (u, v) ∈ (walkArcList v p).toFinset
        · rw [Finset.insert_eq_of_mem hin]
          linarith
        · rw [edgeWeight_insert hin]
          linarith

/-- **Lemma `l:reduce` (`main.tex:499-507`)**: for any edge set $A \subseteq E(G^1)$ (in particular
for any $A \subseteq E(G^F)$) covering all $\mathcal{F}^F$-cores, there exists an edge set
$F' \subseteq E \setminus (E_\ell \cup F)$ (hence $F' \subseteq E \setminus E_\ell$) covering all
$\mathcal{F}^F$-cores with $w(F') \le w^1(A)$. -/
theorem reduce_coreCover (G : KDSTInstance V) (E_l F : Finset (V × V)) (l : ℕ)
    {A : Finset (V × V)} (hA : A ⊆ metricEdges G E_l l F)
    (hcov : CoversFamily A (coreFamily (residualTightFamily G E_l l F))) :
    ∃ F' : Finset (V × V),
      F' ⊆ G.edges \ (E_l ∪ F) ∧
        CoversFamily F' (coreFamily (residualTightFamily G E_l l F)) ∧
        edgeWeight G.weight F' ≤ edgeWeight (metricWeight G E_l l F) A := by
  have hwalk : ∀ e : V × V, e ∈ A →
      ∃ F_e : Finset (V × V),
        F_e ⊆ G.edges \ (E_l ∪ F) ∧
        (∀ X ∈ residualTightFamily G E_l l F, e.1 ∉ X → e.2 ∈ X → Covers F_e X) ∧
        edgeWeight G.weight F_e ≤ metricWeight G E_l l F e := by
    intro e heA
    have heM : e ∈ metricEdges G E_l l F := hA heA
    obtain h0 | ⟨p, _, hlast, hwp⟩ :=
      exists_walk_of_one_add_pow (auxWeightMatrix G E_l l F) (Fintype.card V - 1) e.1 e.2
    · exact absurd h0 (mem_metricEdges.mp heM)
    · rw [← metricDist, metricDist_eq_trop_metricWeight heM] at hwp
      obtain ⟨harcs, hle⟩ := walkArcList_spec G E_l F l e.1 p (metricWeight G E_l l F e) hwp
      let F_e := (walkArcList e.1 p).toFinset.filter (fun a ↦ a ∉ F ∪ zeroEdges G E_l l F)
      refine ⟨F_e, ?_, ?_, ?_⟩
      · intro a ha
        rw [Finset.mem_filter, List.mem_toFinset] at ha
        have ha0 := harcs a ha.1
        rcases mem_auxEdges0.mp ha0 with hE | h0
        · rw [Finset.mem_sdiff] at hE ⊢
          refine ⟨hE.1, fun hun ↦ ?_⟩
          rcases Finset.mem_union.mp hun with hEl_mem | hF_mem
          · exact hE.2 hEl_mem
          · exact ha.2 (Finset.mem_union_left _ hF_mem)
        · exact absurd (Finset.mem_union_right _ h0) ha.2
      · intro X hX he1 he2
        obtain ⟨a, ha_mem, ha1, ha2⟩ := exists_crossing_arc_of_walk e.1 p he1 (hlast.symm ▸ he2)
        have ha_not_F : a ∉ F := by
          intro hFmem
          have hmem_ent : a ∈ enteringEdges F X := mem_enteringEdges.mpr ⟨hFmem, ha1, ha2⟩
          rw [(mem_residualTightFamily.mp hX).2] at hmem_ent
          exact Finset.notMem_empty _ hmem_ent
        have ha_not_zero : a ∉ zeroEdges G E_l l F := by
          intro h0mem
          exact ha1 (mem_zeroEdges.mp h0mem X hX ha2)
        have ha_Fe : a ∈ F_e := Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr ha_mem, fun h ↦ by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact ha_not_F h1
            · exact ha_not_zero h2⟩
        exact covers_iff_exists.mpr ⟨a, ha_Fe, ha1, ha2⟩
      · have hEq : edgeWeight G.weight F_e = edgeWeight (auxWeight0 G E_l l F) F_e :=
          edgeWeight_congr fun a ha ↦
            (auxWeight0_eq_weight_of_not_mem (Finset.mem_filter.mp ha).2).symm
        rw [hEq]
        calc edgeWeight (auxWeight0 G E_l l F) F_e
            ≤ edgeWeight (auxWeight0 G E_l l F) (walkArcList e.1 p).toFinset :=
              edgeWeight_mono (Finset.filter_subset _ _)
                (fun a ha ↦ auxWeight0_nonneg (harcs a (List.mem_toFinset.mp ha)))
          _ ≤ metricWeight G E_l l F e := hle
  choose f hf_sub hf_cov hf_le using hwalk
  let F' : Finset (V × V) := A.attach.biUnion (fun e ↦ f e.1 e.2)
  refine ⟨F', ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨e, _, hae⟩
    exact hf_sub e.1 e.2 hae
  · rw [coversFamily_iff]
    intro X hX
    have hXmem : X ∈ residualTightFamily G E_l l F := (mem_coreFamily_iff.mp hX).mem
    obtain ⟨e, heA, he1, he2⟩ := covers_iff_exists.mp (hcov.covers hX)
    obtain ⟨a, hae, ha1, ha2⟩ := covers_iff_exists.mp (hf_cov e heA X hXmem he1 he2)
    refine covers_iff_exists.mpr ⟨a, ?_, ha1, ha2⟩
    exact Finset.mem_biUnion.mpr ⟨⟨e, heA⟩, Finset.mem_attach _ _, hae⟩
  · calc edgeWeight G.weight F'
        ≤ ∑ e ∈ A.attach, edgeWeight G.weight (f e.1 e.2) :=
          edgeWeight_biUnion_le fun e _ a ha ↦
            G.weight_nonneg a (Finset.mem_sdiff.mp (hf_sub e.1 e.2 ha)).1
      _ ≤ ∑ e ∈ A.attach, metricWeight G E_l l F e.1 :=
          Finset.sum_le_sum fun e _ ↦ hf_le e.1 e.2
      _ = edgeWeight (metricWeight G E_l l F) A := by
          rw [edgeWeight_eq_sum]
          exact Finset.sum_attach A (metricWeight G E_l l F)

/-- **Lemma `l:strictEnough` (`main.tex:523-540`)**: under zero out-degree on $T$, an edge set $A$
covers all $\mathcal{F}^F$-cores if and only if $A$ covers all strict $\mathcal{F}^F$-cores. -/
theorem coversCores_iff_coversStrictCores (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l) (hF : F ⊆ G.edges \ E_l)
    (A : Finset (V × V)) :
    CoversFamily A (coreFamily (residualTightFamily G E_l l F)) ↔
      CoversFamily A (strictCoreFamily G.terminals (residualTightFamily G E_l l F)) := by
  rw [coreFamily_eq_strictCoreFamily G hT hEl hF]

/-- **Repaired Lemma `l:strictPossible` (`main.tex:511-521`)**: on the repaired auxiliary graph
`auxGraphEdges`, whenever connectivity augmentation on $(G, E_\ell)$ is feasible and terminals
have out-degree $0$, there exists an edge set $A \subseteq E(G^F)$ covering all
$\mathcal{F}^F$-cores with $w^1(A) \le \mathrm{opt}_{\mathrm{aug}}(G, E_\ell)$. -/
theorem exists_auxGraph_coreCover_le_optAug (G : KDSTInstance V) (hT : G.TerminalsZeroOutDeg)
    {E_l F : Finset (V × V)} {l : ℕ} (hEl : G.IsOutconnected l E_l)
    (hfeas : ∃ F_star, G.IsFeasibleAug E_l l F_star) :
    ∃ A : Finset (V × V),
      A ⊆ auxGraphEdges G E_l l F ∧
        CoversFamily A (coreFamily (residualTightFamily G E_l l F)) ∧
        edgeWeight (metricWeight G E_l l F) A ≤ optAug G E_l l := by
  obtain ⟨F_star, hFstar, hopt⟩ := exists_optAug hfeas
  have hFstar_aug := (isFeasibleAug_iff_forall_tightCut G hEl F_star).mp hFstar
  refine ⟨F_star, hFstar_aug.1.trans (sdiff_subset_auxGraphEdges G hT E_l F l), ?_, ?_⟩
  · rw [coversFamily_iff]
    intro X hX
    have hXres := (mem_coreFamily_iff.mp hX).mem
    exact hFstar_aug.2.covers (residualTightFamily_subset_tightFamily G E_l l F hXres)
  · rw [← hopt]
    exact edgeWeight_le_of_pointwise fun e he ↦ (mem_metricEdges_of_mem_sdiff (hFstar_aug.1 he)).2

end ReduceAndStrictEnough

section LiteralCounterexamples

/-- Parameterized family of $k$-DST instances with $V = \mathrm{Fin}(m + 3)$, root `0`, single
Steiner vertex `1`, and $m + 1$ terminals `{2, ..., m + 2}` of out-degree `0`, with edges
`0 → 1` of weight `M` and `1 → t` of weight `1` for every terminal `t`. -/
def starCounterexampleInstance (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    KDSTInstance (Fin (m + 3)) where
  root := ⟨0, by omega⟩
  terminals := Finset.univ.filter (fun v : Fin (m + 3) ↦ 2 ≤ v.val)
  root_not_mem_terminals := by simp
  edges :=
    insert (⟨0, by omega⟩, ⟨1, by omega⟩)
      ((Finset.univ.filter (fun v : Fin (m + 3) ↦ 2 ≤ v.val)).image
        (fun t ↦ (⟨1, by omega⟩, t)))
  weight e := if e = (⟨0, by omega⟩, ⟨1, by omega⟩) then M else 1
  weight_nonneg e _ := by
    split_ifs
    · exact hM
    · linarith

/-- Every `starCounterexampleInstance` satisfies `TerminalsZeroOutDeg`. -/
theorem starCounterexample_zeroOutDeg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    (starCounterexampleInstance m M hM).TerminalsZeroOutDeg := by
  rw [KDSTInstance.terminalsZeroOutDeg_iff]
  intro e he ht
  simp only [starCounterexampleInstance, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at he ht
  rcases he with rfl | ⟨t, _, rfl⟩
  · simp at ht
  · simp at ht

/-- Every `starCounterexampleInstance` has exactly one Steiner vertex (`|S| = 1`). -/
theorem starCounterexample_card_steiner (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    (starCounterexampleInstance m M hM).steinerNodes.card = 1 := by
  have heq : (starCounterexampleInstance m M hM).steinerNodes = {⟨1, by omega⟩} := by
    ext v
    simp only [mem_steinerNodes, starCounterexampleInstance, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, ne_eq, Fin.ext_iff]
    omega
  rw [heq, Finset.card_singleton]

/-- Every `starCounterexampleInstance` has `E_0 = ∅` `0`-outconnected. -/
theorem starCounterexample_isOutconnected_zero (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    (starCounterexampleInstance m M hM).IsOutconnected 0 ∅ := by
  rw [KDSTInstance.isOutconnected_iff, isFeasibleKDST_iff_forall_cut]
  exact ⟨Finset.empty_subset _, fun _ _ ↦ Nat.zero_le _⟩

/-- Exact value of `optAug` for `starCounterexampleInstance` at `l = 0, E_0 = ∅`:
`G.edges` is the unique feasible augmentation, of total weight `M + (m + 1)`. -/
theorem starCounterexample_optAug (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    (∃ F_star, (starCounterexampleInstance m M hM).IsFeasibleAug ∅ 0 F_star) ∧
      optAug (starCounterexampleInstance m M hM) ∅ 0 = M + ((m + 1 : ℕ) : ℝ) := by
  set G := starCounterexampleInstance m M hM
  have hEl : G.IsOutconnected 0 ∅ := starCounterexample_isOutconnected_zero m M hM
  have hcardT : G.terminals.card = m + 1 := by
    symm
    rw [← Finset.card_fin (m + 1)]
    refine Finset.card_bij (fun i _ ↦ (⟨i.val + 2, by omega⟩ : Fin (m + 3))) ?_ ?_ ?_
    · intro i _
      simp only [G, starCounterexampleInstance, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro a _ b _ h
      have hv : a.val + 2 = b.val + 2 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro v hv
      simp only [G, starCounterexampleInstance, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
  have hGfeas : G.IsFeasibleAug ∅ 0 G.edges := by
    rw [isFeasibleAug_iff_forall_tightCut G hEl, coversFamily_iff]
    refine ⟨by simp, fun U hU ↦ ?_⟩
    have hUt := (mem_tightFamily.mp hU).1
    obtain ⟨hrU, t, ht⟩ := mem_targetFamily.mp hUt
    rw [Finset.mem_inter] at ht
    by_cases hs : (⟨1, by omega⟩ : Fin (m + 3)) ∈ U
    · refine covers_iff_exists.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, hrU, hs⟩
      simp [G, starCounterexampleInstance]
    · refine covers_iff_exists.mpr ⟨(⟨1, by omega⟩, t), ?_, hs, ht.1⟩
      simp only [G, starCounterexampleInstance, Finset.mem_insert, Finset.mem_image]
      exact Or.inr ⟨t, ht.2, rfl⟩
  have huniq : ∀ F_star, G.IsFeasibleAug ∅ 0 F_star → F_star = G.edges := by
    intro F_star hF
    rw [isFeasibleAug_iff_forall_tightCut G hEl] at hF
    refine Finset.Subset.antisymm (hF.1.trans Finset.sdiff_subset) fun e he ↦ ?_
    simp only [G, starCounterexampleInstance, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with rfl | ⟨t, ht, rfl⟩
    · let U : Finset (Fin (m + 3)) := {⟨1, by omega⟩, ⟨2, by omega⟩}
      have hUtight : U ∈ tightFamily G ∅ 0 := by
        refine mem_tightFamily.mpr ⟨mem_targetFamily.mpr ⟨?_, ⟨⟨2, by omega⟩, ?_⟩⟩, ?_⟩
        · simp [U, G, starCounterexampleInstance, Fin.ext_iff]
        · simp [U, G, starCounterexampleInstance]
        · rw [enteringEdges_empty, Finset.card_empty]
      obtain ⟨a, haF, ha1, ha2⟩ := covers_iff_exists.mp (hF.2.covers hUtight)
      have haG := (Finset.mem_sdiff.mp (hF.1 haF)).1
      simp only [G, starCounterexampleInstance, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at haG
      rcases haG with rfl | ⟨t', _, rfl⟩
      · exact haF
      · exact absurd (by simp [U] : (⟨1, by omega⟩ : Fin (m + 3)) ∈ U) ha1
    · let U : Finset (Fin (m + 3)) := {t}
      have hUtight : U ∈ tightFamily G ∅ 0 := by
        refine mem_tightFamily.mpr ⟨mem_targetFamily.mpr ⟨?_, ⟨t, ?_⟩⟩, ?_⟩
        · simp only [U, Finset.mem_singleton, G, starCounterexampleInstance, Fin.ext_iff]
          omega
        · simp [U, G, starCounterexampleInstance, ht]
        · rw [enteringEdges_empty, Finset.card_empty]
      obtain ⟨a, haF, ha1, ha2⟩ := covers_iff_exists.mp (hF.2.covers hUtight)
      have haG := (Finset.mem_sdiff.mp (hF.1 haF)).1
      simp only [G, starCounterexampleInstance, Finset.mem_insert, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at haG
      rcases haG with rfl | ⟨t', _, rfl⟩
      · simp only [U, Finset.mem_singleton, Fin.ext_iff] at ha2
        omega
      · simp only [U, Finset.mem_singleton] at ha2
        subst ha2
        exact haF
  have hwG : edgeWeight G.weight G.edges = M + ((m + 1 : ℕ) : ℝ) := by
    have hnot : ((⟨0, by omega⟩ : Fin (m + 3)), (⟨1, by omega⟩ : Fin (m + 3))) ∉
        G.terminals.image (fun t ↦ (⟨1, by omega⟩, t)) := by
      simp only [Finset.mem_image, Prod.mk.injEq, Fin.ext_iff]
      rintro ⟨_, _, h0, _⟩
      omega
    rw [edgeWeight_eq_sum]
    change ∑ e ∈ insert (⟨0, by omega⟩, ⟨1, by omega⟩)
        (G.terminals.image (fun t ↦ (⟨1, by omega⟩, t))), G.weight e = _
    rw [Finset.sum_insert hnot]
    have h1 : G.weight (⟨0, by omega⟩, ⟨1, by omega⟩) = M := by
      simp [G, starCounterexampleInstance]
    have h2 : ∑ e ∈ G.terminals.image (fun t ↦ (⟨1, by omega⟩, t)), G.weight e =
        ((m + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
      have hterm : ∀ t ∈ G.terminals, G.weight (⟨1, by omega⟩, t) = 1 := by
        intro t _
        simp [G, starCounterexampleInstance]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hcardT]
    rw [h1, h2]
  refine ⟨⟨G.edges, hGfeas⟩, ?_⟩
  obtain ⟨F_opt, hFopt, hopt_eq⟩ := exists_optAug ⟨G.edges, hGfeas⟩
  rw [← hopt_eq, huniq F_opt hFopt, hwG]

/-- Lower bound on any core cover in the literal auxiliary graph `auxGraphLiteralEdges`
(`main.tex:493`) of `starCounterexampleInstance m M` with `F = {(1, 2)}`: every core cover
$A \subseteq E(G^F_{\mathrm{lit}})$ has $w^1(A) \ge m \cdot (M + 1)$. -/
theorem starCounterexample_literal_coreCover_ge (m : ℕ) (M : ℝ) (hM : 0 ≤ M)
    {A : Finset (Fin (m + 3) × Fin (m + 3))}
    (hA : A ⊆ auxGraphLiteralEdges (starCounterexampleInstance m M hM) ∅ 0
      {(⟨1, by omega⟩, ⟨2, by omega⟩)})
    (hcov : CoversFamily A (coreFamily (residualTightFamily (starCounterexampleInstance m M hM)
      ∅ 0 {(⟨1, by omega⟩, ⟨2, by omega⟩)}))) :
    (m : ℝ) * (M + 1) ≤
      edgeWeight (metricWeight (starCounterexampleInstance m M hM) ∅ 0
        {(⟨1, by omega⟩, ⟨2, by omega⟩)}) A := by
  set G := starCounterexampleInstance m M hM
  set r : Fin (m + 3) := ⟨0, by omega⟩
  set s₁ : Fin (m + 3) := ⟨1, by omega⟩
  set t₁ : Fin (m + 3) := ⟨2, by omega⟩
  set F : Finset (Fin (m + 3) × Fin (m + 3)) := {(s₁, t₁)}
  set ℱ := residualTightFamily G ∅ 0 F
  have hmem_ℱ : ∀ X : Finset (Fin (m + 3)),
      X ∈ ℱ ↔ r ∉ X ∧ (X ∩ G.terminals).Nonempty ∧ (t₁ ∈ X → s₁ ∈ X) := by
    intro X
    simp only [ℱ, mem_residualTightFamily, mem_tightFamily, mem_targetFamily,
      enteringEdges_empty, Finset.card_empty, and_true, Finset.eq_empty_iff_forall_notMem,
      mem_enteringEdges, F, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hrX, hne⟩, hF0⟩
      refine ⟨hrX, hne, fun ht₁ ↦ ?_⟩
      by_contra hs₁
      exact hF0 (s₁, t₁) ⟨rfl, hs₁, ht₁⟩
    · rintro ⟨hrX, hne, himp⟩
      refine ⟨⟨hrX, hne⟩, ?_⟩
      rintro e ⟨rfl, he1, he2⟩
      exact he1 (himp he2)
  have hC1_min : ({s₁, t₁} : Finset (Fin (m + 3))) ∈ minimalElements ℱ := by
    rw [mem_minimalElements]
    refine ⟨(hmem_ℱ _).mpr ⟨by simp [r, s₁, t₁, Fin.ext_iff], ⟨t₁, by
        simp [G, starCounterexampleInstance, t₁]⟩, fun _ ↦ by simp⟩, fun D hD hDsub ↦ ?_⟩
    obtain ⟨_, ⟨t, ht⟩, himp⟩ := (hmem_ℱ D).mp hD
    rw [Finset.mem_inter] at ht
    have ht_mem : t ∈ ({s₁, t₁} : Finset (Fin (m + 3))) := hDsub ht.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
    have htt₁ : t = t₁ := by
      rcases ht_mem with rfl | rfl
      · simp [G, starCounterexampleInstance, s₁] at ht
      · rfl
    subst htt₁
    have hs₁D : s₁ ∈ D := himp ht.1
    refine Finset.Subset.antisymm hDsub fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hs₁D
    · exact ht.1
  have ht₁_minT : t₁ ∈ minTerminals G ∅ 0 F := by
    unfold minTerminals
    exact Finset.mem_biUnion.mpr ⟨{s₁, t₁}, hC1_min,
      Finset.mem_inter.mpr ⟨by simp, by simp [G, starCounterexampleInstance, t₁]⟩⟩
  have hs₁_not_minT : s₁ ∉ minTerminals G ∅ 0 F := by
    unfold minTerminals
    intro h
    rcases Finset.mem_biUnion.mp h with ⟨C, _, hsC⟩
    simp [G, starCounterexampleInstance, s₁] at hsC
  have hno_out_s₁ : ∀ e ∈ A, e.1 ≠ s₁ := by
    intro e heA hes₁
    have hlit := mem_auxGraphLiteralEdges.mp (hA heA)
    apply hlit.2
    refine ⟨hes₁ ▸ hs₁_not_minT, t₁, ht₁_minT, fun X hX htX ↦ ?_⟩
    rw [hes₁]
    exact ((hmem_ℱ X).mp hX).2.2 htX
  have hsing_core : ∀ t : Fin (m + 3), 3 ≤ t.val → ({t} : Finset (Fin (m + 3))) ∈ coreFamily ℱ := by
    intro t ht3
    have htT : t ∈ G.terminals := by
      simp only [G, starCounterexampleInstance, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have ht_mem : ({t} : Finset (Fin (m + 3))) ∈ ℱ := (hmem_ℱ _).mpr
      ⟨by simp [r, Fin.ext_iff]; omega, ⟨t, Finset.mem_inter.mpr ⟨by simp, htT⟩⟩,
        fun ht1 ↦ by simp only [Finset.mem_singleton, t₁, Fin.ext_iff] at ht1; omega⟩
    have ht_min : ({t} : Finset (Fin (m + 3))) ∈ minimalElements ℱ := by
      rw [mem_minimalElements]
      refine ⟨ht_mem, fun D hD hDsub ↦ ?_⟩
      obtain ⟨_, ⟨x, hx⟩, _⟩ := (hmem_ℱ D).mp hD
      have hxt : x = t := Finset.mem_singleton.mp (hDsub (Finset.mem_inter.mp hx).1)
      refine Finset.Subset.antisymm hDsub ?_
      simpa [← hxt] using (Finset.mem_inter.mp hx).1
    rw [mem_coreFamily_iff]
    refine ⟨ht_mem, {t}, ⟨ht_min, subset_rfl⟩, fun D ⟨hDmin, hDsub⟩ ↦ ?_⟩
    exact (mem_minimalElements.mp ht_min).2 D (minimalElements_subset ℱ hDmin) hDsub
  have hwt_ge : ∀ (x t : Fin (m + 3)), 3 ≤ t.val → x ≠ s₁ → x ≠ t →
      (x, t) ∈ metricEdges G ∅ 0 F → M + 1 ≤ metricWeight G ∅ 0 F (x, t) := by
    intro x t ht3 hxs₁ hxt hmem
    obtain h0 | ⟨p, _, hlast, hwp⟩ :=
      exists_walk_of_one_add_pow (auxWeightMatrix G ∅ 0 F) (Fintype.card (Fin (m + 3)) - 1) x t
    · exact absurd h0 (mem_metricEdges.mp hmem)
    · rw [← metricDist, metricDist_eq_trop_metricWeight hmem] at hwp
      obtain ⟨harcs, hle⟩ := walkArcList_spec G ∅ F 0 x p (metricWeight G ∅ 0 F (x, t)) hwp
      have ht_in_ℱ : ({t} : Finset (Fin (m + 3))) ∈ ℱ :=
        (mem_coreFamily_iff.mp (hsing_core t ht3)).mem
      have hst_in_ℱ : ({s₁, t} : Finset (Fin (m + 3))) ∈ ℱ := (hmem_ℱ _).mpr
        ⟨by simp [r, s₁, Fin.ext_iff]; omega,
          ⟨t, Finset.mem_inter.mpr ⟨by simp, by
            simp only [G, starCounterexampleInstance, Finset.mem_filter, Finset.mem_univ, true_and]
            omega⟩⟩,
          fun ht1 ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, s₁, t₁,
            Fin.ext_iff] at ht1; omega⟩
      have he1_mem : (s₁, t) ∈ (walkArcList x p).toFinset := by
        obtain ⟨a, ha_walk, ha1, ha2⟩ := exists_crossing_arc_of_walk (X := {t}) x p
          (by simp [hxt]) (by rw [hlast]; exact Finset.mem_singleton_self t)
        have ha0 := harcs a ha_walk
        have ha_not0 : a ∉ zeroEdges G ∅ 0 F := fun h0m ↦
          ha1 (mem_zeroEdges.mp h0m {t} ht_in_ℱ ha2)
        have haE : a ∈ G.edges := by
          rcases mem_auxEdges0.mp ha0 with hE | h0m
          · exact (Finset.mem_sdiff.mp hE).1
          · exact absurd h0m ha_not0
        simp only [G, starCounterexampleInstance, Finset.mem_insert, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and] at haE
        rcases haE with rfl | ⟨t', _, rfl⟩
        · simp only [Finset.mem_singleton, Fin.ext_iff] at ha2
          change (1 : ℕ) = t.val at ha2
          omega
        · simp only [Finset.mem_singleton] at ha2
          subst ha2
          exact List.mem_toFinset.mpr ha_walk
      have he0_mem : (r, s₁) ∈ (walkArcList x p).toFinset := by
        have hx_not : x ∉ ({s₁, t} : Finset (Fin (m + 3))) := by simp [hxs₁, hxt]
        obtain ⟨a, ha_walk, ha1, ha2⟩ := exists_crossing_arc_of_walk (X := {s₁, t}) x p hx_not
          (by rw [hlast]; simp)
        have ha0 := harcs a ha_walk
        have ha_not0 : a ∉ zeroEdges G ∅ 0 F := fun h0m ↦
          ha1 (mem_zeroEdges.mp h0m {s₁, t} hst_in_ℱ ha2)
        have haE : a ∈ G.edges := by
          rcases mem_auxEdges0.mp ha0 with hE | h0m
          · exact (Finset.mem_sdiff.mp hE).1
          · exact absurd h0m ha_not0
        simp only [G, starCounterexampleInstance, Finset.mem_insert, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and] at haE
        rcases haE with rfl | ⟨t', _, rfl⟩
        · exact List.mem_toFinset.mpr ha_walk
        · exact absurd (by simp : s₁ ∈ ({s₁, t} : Finset (Fin (m + 3)))) ha1
      have hne_pair : (r, s₁) ≠ (s₁, t) := by
        intro h
        have := (Prod.mk.inj h).1
        simp [r, s₁] at this
      have hsub2 : ({(r, s₁), (s₁, t)} : Finset (Fin (m + 3) × Fin (m + 3))) ⊆
          (walkArcList x p).toFinset := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact he0_mem
        · exact he1_mem
      have hw_rs : auxWeight0 G ∅ 0 F (r, s₁) = M := by
        have hnot : (r, s₁) ∉ F ∪ zeroEdges G ∅ 0 F := by
          intro h
          rcases Finset.mem_union.mp h with hF' | h0'
          · simp [F, r, s₁, Fin.ext_iff] at hF'
          · exact (by simp [r, s₁, Fin.ext_iff]; omega : r ∉ ({s₁, t} : Finset (Fin (m + 3))))
              (mem_zeroEdges.mp h0' {s₁, t} hst_in_ℱ (by simp))
        rw [auxWeight0_eq_weight_of_not_mem hnot]
        simp [G, starCounterexampleInstance, r, s₁]
      have hw_st : auxWeight0 G ∅ 0 F (s₁, t) = 1 := by
        have hnot : (s₁, t) ∉ F ∪ zeroEdges G ∅ 0 F := by
          intro h
          rcases Finset.mem_union.mp h with hF' | h0'
          · simp only [F, Finset.mem_singleton, Prod.mk.injEq, t₁, Fin.ext_iff] at hF'
            omega
          · exact (by simp [s₁, Fin.ext_iff]; omega : s₁ ∉ ({t} : Finset (Fin (m + 3))))
              (mem_zeroEdges.mp h0' {t} ht_in_ℱ (by simp))
        rw [auxWeight0_eq_weight_of_not_mem hnot]
        simp [G, starCounterexampleInstance, s₁]
      have hsum2 : M + 1 = edgeWeight (auxWeight0 G ∅ 0 F) {(r, s₁), (s₁, t)} := by
        rw [edgeWeight_pair hne_pair, hw_rs, hw_st]
      calc M + 1
          = edgeWeight (auxWeight0 G ∅ 0 F) {(r, s₁), (s₁, t)} := hsum2
        _ ≤ edgeWeight (auxWeight0 G ∅ 0 F) (walkArcList x p).toFinset :=
            edgeWeight_mono hsub2 (fun a ha ↦ auxWeight0_nonneg (harcs a (List.mem_toFinset.mp ha)))
        _ ≤ metricWeight G ∅ 0 F (x, t) := hle
  set T' : Finset (Fin (m + 3)) := Finset.univ.filter (fun v : Fin (m + 3) ↦ 3 ≤ v.val)
  have hcardT' : T'.card = m := by
    have hbij : (Finset.univ : Finset (Fin m)).card = T'.card := by
      refine Finset.card_bij (fun i _ ↦ (⟨i.val + 3, by omega⟩ : Fin (m + 3))) ?_ ?_ ?_
      · intro i _
        simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro a _ b _ h
        have hv : a.val + 3 = b.val + 3 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro v hv
        simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v.val - 3, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    rw [Finset.card_fin] at hbij
    exact hbij.symm
  have hpick : ∀ t ∈ T', ∃ e ∈ A, e.2 = t ∧ M + 1 ≤ metricWeight G ∅ 0 F e := by
    intro t ht'
    have ht3 : 3 ≤ t.val := (Finset.mem_filter.mp ht').2
    obtain ⟨e, heA, he1, he2⟩ := covers_iff_exists.mp (hcov.covers (hsing_core t ht3))
    have he2t : e.2 = t := Finset.mem_singleton.mp he2
    have he1t : e.1 ≠ t := by simpa using he1
    have he1s : e.1 ≠ s₁ := hno_out_s₁ e heA
    refine ⟨e, heA, he2t, ?_⟩
    have heM : (e.1, t) ∈ metricEdges G ∅ 0 F :=
      he2t ▸ (auxGraphLiteralEdges_subset_metricEdges G ∅ 0 F (hA heA))
    simpa [← he2t] using hwt_ge e.1 t ht3 he1s he1t heM
  choose f hfA hf2 hfw using hpick
  let g : Fin (m + 3) → Fin (m + 3) × Fin (m + 3) :=
    fun t ↦ if h : t ∈ T' then f t h else (r, s₁)
  have hinj : Set.InjOn g (T' : Set (Fin (m + 3))) := by
    intro a ha b hb hab
    have ha' : a ∈ T' := ha
    have hb' : b ∈ T' := hb
    simp only [g, ha', hb', ↓reduceDIte] at hab
    rw [← hf2 a ha', ← hf2 b hb', hab]
  have hsubA : T'.image g ⊆ A := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
    simp only [g, ht, ↓reduceDIte]
    exact hfA t ht
  calc (m : ℝ) * (M + 1)
      = ∑ _t ∈ T', (M + 1) := by rw [Finset.sum_const, nsmul_eq_mul, hcardT']
    _ ≤ ∑ t ∈ T', metricWeight G ∅ 0 F (g t) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        simp only [g, ht, ↓reduceDIte]
        exact hfw t ht
    _ = edgeWeight (metricWeight G ∅ 0 F) (T'.image g) := by
        rw [edgeWeight_eq_sum]
        exact (Finset.sum_image hinj).symm
    _ ≤ edgeWeight (metricWeight G ∅ 0 F) A :=
        edgeWeight_mono hsubA (fun e _ ↦ metricWeight_nonneg G ∅ F 0 e)

/-- **Case-1 counterexample to Lemma `l:strictPossible` under literal `main.tex:493`**: on the
5-vertex instance `starCounterexampleInstance 2 10` (root `0`, single Steiner node `1`, terminals
`{2, 3, 4}` of out-degree `0`, `E_0 = ∅`, `l = 0`, `F = {(1, 2)}`), all standing and local
hypotheses hold, `optAug = 13`, yet every core cover $A \subseteq E(G^F_{\mathrm{lit}})$ has
$w^1(A) \ge 22 > 13 = \mathrm{opt}_{\mathrm{aug}}(G, E_0)$. -/
theorem lemma_strictPossible_literal_counterexample :
    ∃ (G : KDSTInstance (Fin 5)) (F : Finset (Fin 5 × Fin 5)),
      G.TerminalsZeroOutDeg ∧
      G.IsOutconnected 0 ∅ ∧
      F ⊆ G.edges \ ∅ ∧
      (∃ F_star, G.IsFeasibleAug ∅ 0 F_star) ∧
      optAug G ∅ 0 = 13 ∧
      ∀ A ⊆ auxGraphLiteralEdges G ∅ 0 F,
        CoversFamily A (coreFamily (residualTightFamily G ∅ 0 F)) →
          optAug G ∅ 0 < edgeWeight (metricWeight G ∅ 0 F) A := by
  refine ⟨starCounterexampleInstance 2 10 (by norm_num), {(⟨1, by omega⟩, ⟨2, by omega⟩)},
    starCounterexample_zeroOutDeg 2 10 (by norm_num),
    starCounterexample_isOutconnected_zero 2 10 (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_singleton] at he
    subst he
    simp only [Finset.sdiff_empty, starCounterexampleInstance, Finset.mem_insert,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨⟨2, by omega⟩, by decide, rfl⟩
  · exact (starCounterexample_optAug 2 10 (by norm_num)).1
  · have h := (starCounterexample_optAug 2 10 (by norm_num)).2
    push_cast at h
    linarith
  · intro A hA hcov
    have hge := starCounterexample_literal_coreCover_ge 2 10 (by norm_num) hA hcov
    have hopt := (starCounterexample_optAug 2 10 (by norm_num)).2
    have hlt : optAug (starCounterexampleInstance 2 10 (by norm_num)) ∅ 0 <
        (2 : ℕ) * ((10 : ℝ) + 1) := by
      rw [hopt]
      norm_num
    exact lt_of_lt_of_le hlt hge

/-- **Case-1 counterexample to Lemma `l:strictAlgorithm` under literal `main.tex:493`**: for every
constant $C \in \mathbb{R}$, there exists a feasible zero-terminal-outdegree instance with
$|S| = 1$ in which every core cover $A \subseteq E(G^F_{\mathrm{lit}})$ exceeds
$C \cdot |S| \cdot \mathrm{opt}_{\mathrm{aug}}(G, E_0)$. -/
theorem lemma_strictAlgorithm_literal_counterexample (C : ℝ) :
    ∃ (m : ℕ) (G : KDSTInstance (Fin (m + 3))) (F : Finset (Fin (m + 3) × Fin (m + 3))),
      G.TerminalsZeroOutDeg ∧
      G.steinerNodes.card = 1 ∧
      G.IsOutconnected 0 ∅ ∧
      F ⊆ G.edges \ ∅ ∧
      (∃ F_star, G.IsFeasibleAug ∅ 0 F_star) ∧
      ∀ A ⊆ auxGraphLiteralEdges G ∅ 0 F,
        CoversFamily A (coreFamily (residualTightFamily G ∅ 0 F)) →
          C * (G.steinerNodes.card : ℝ) * optAug G ∅ 0 <
            edgeWeight (metricWeight G ∅ 0 F) A := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * C + 2) 1)
  have hm1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hmC : 2 * C + 2 < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hM : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨m, starCounterexampleInstance m m hM, {(⟨1, by omega⟩, ⟨2, by omega⟩)},
    starCounterexample_zeroOutDeg m m hM,
    starCounterexample_card_steiner m m hM,
    starCounterexample_isOutconnected_zero m m hM, ?_,
    (starCounterexample_optAug m m hM).1, ?_⟩
  · intro e he
    simp only [Finset.mem_singleton] at he
    subst he
    simp only [Finset.sdiff_empty, starCounterexampleInstance, Finset.mem_insert,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨⟨2, by omega⟩, le_rfl, rfl⟩
  · intro A hA hcov
    have hge := starCounterexample_literal_coreCover_ge m m hM hA hcov
    have hopt := (starCounterexample_optAug m m hM).2
    have hS := starCounterexample_card_steiner m m hM
    rw [hS, hopt]
    push_cast
    nlinarith

end LiteralCounterexamples

end Papers.arxiv_2407_07543
