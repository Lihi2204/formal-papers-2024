module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Richard Heusdens, Jun Pang,
   Qiongxiu Li, "Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss",
   arXiv:2409.10226 (v1), https://arxiv.org/abs/2409.10226. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Bounds.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, LP Formulation, Augmented Graph, and IEQ-PDMM Dynamics

This module defines the graph-theoretic network model, linear programming (LP) formulation of
maximum consensus, augmented network with dummy nodes, and the `1/2`-averaged inequality-constrained
primal-dual method of multipliers (IEQ-PDMM) updates from Yu, Heusdens, Pang, and Li,
*Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss* (`arXiv:2409.10226v1`).

## Main declarations

* `Papers.«arxiv-2409.10226».augmentedGraph`: the augmented simple graph $\mathcal{G}' =
  (\mathcal{V}', \mathcal{E}')$ on $\mathcal{V} \oplus \mathcal{V}$ obtained by attaching a
  degree-one dummy node $i'$ (`Sum.inr i`) to each regular node $i$ (`Sum.inl i`), with
  cardinalities and degree formulas (`card_augmented_vertices`, `augmentedGraph_degree_inl`,
  `augmentedGraph_degree_inr`).
* `Papers.«arxiv-2409.10226».edgeSign`: antisymmetric edge-incidence weights
  $A_{ij} \in \{-1, 0, 1\}$ with $A_{ij} = -A_{ji} = 1$ for $i < j$.
* `Papers.«arxiv-2409.10226».IsLPFeasible`, `Papers.«arxiv-2409.10226».maxSecret`,
  `Papers.«arxiv-2409.10226».eq_maxSecret_of_isLPFeasible_of_sum_eq`: LP formulation of maximum
  consensus and unique optimality of $x^*_i = s_{\max}$ on connected networks.
* `Papers.«arxiv-2409.10226».DualState`, `Papers.«arxiv-2409.10226».xNext`,
  `Papers.«arxiv-2409.10226».yRegDum`, `Papers.«arxiv-2409.10226».yDumReg`,
  `Papers.«arxiv-2409.10226».noExchangeCond`, `Papers.«arxiv-2409.10226».stepDual`,
  `Papers.«arxiv-2409.10226».dualIter`, `Papers.«arxiv-2409.10226».primalIter`: state and update
  equations of the IEQ-PDMM privacy-preserving maximum consensus algorithm.

## Source correspondence

* Section II.A (`\label{sec:pre}`, `\eqref{eq:lp}`): `IsLPFeasible`, `maxSecret`,
  `isLPFeasible_iff_isAugmentedFeasible`, `eq_maxSecret_of_isLPFeasible_of_sum_eq`.
* Section III (`\label{fig:topo}`): `augmentedGraph`, `card_augmented_vertices`,
  `augmentedGraph_degree_inl`, `augmentedGraph_degree_inr`, `edgeSign`.
* Section III (`\label{alg:pdmm}`, `\eqref{eq:x_up}`–`\eqref{eq:dummy_up2up}`, `\eqref{eq:cond}`):
  `DualState`, `xNext`, `yRegDum`, `yDumReg`, `noExchangeCond`, `stepDual`, `dualIter`,
  `primalIter`, `noExchangeCond_iff`, `stepDual_zRegDum_of_noExchange`,
  `stepDual_zDumReg_of_noExchange`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2409_10226

/-! ### Augmented Graph with Dummy Nodes -/

section AugmentedGraph

variable {V : Type*}

/-- The augmented network $\mathcal{G}' = (\mathcal{V}', \mathcal{E}')$ on `V ⊕ V` obtained from
$\mathcal{G} = (\mathcal{V}, \mathcal{E})$ by attaching a single dummy node `Sum.inr i` ($i'$) to
each regular node `Sum.inl i` ($i$). -/
def augmentedGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => G.Adj i j
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
    | .inr _, .inr _ => False
  symm := ⟨fun u v ↦ by
    cases u <;> cases v
    · exact fun h ↦ G.symm.symm _ _ h
    · exact Eq.symm
    · exact Eq.symm
    · exact False.elim⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp]
theorem augmentedGraph_adj_inl_inl (G : SimpleGraph V) (i j : V) :
    (augmentedGraph G).Adj (.inl i) (.inl j) ↔ G.Adj i j := by
  rfl

@[simp]
theorem augmentedGraph_adj_inl_inr (G : SimpleGraph V) (i j : V) :
    (augmentedGraph G).Adj (.inl i) (.inr j) ↔ i = j := by
  rfl

@[simp]
theorem augmentedGraph_adj_inr_inl (G : SimpleGraph V) (i j : V) :
    (augmentedGraph G).Adj (.inr i) (.inl j) ↔ i = j := by
  rfl

@[simp]
theorem augmentedGraph_adj_inr_inr (G : SimpleGraph V) (i j : V) :
    (augmentedGraph G).Adj (.inr i) (.inr j) ↔ False := by
  rfl

instance instDecidableRelAugmentedGraphAdj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] : DecidableRel (augmentedGraph G).Adj
  | .inl i, .inl j => decidable_of_iff (G.Adj i j) (augmentedGraph_adj_inl_inl G i j).symm
  | .inl i, .inr j => decidable_of_iff (i = j) (augmentedGraph_adj_inl_inr G i j).symm
  | .inr i, .inl j => decidable_of_iff (i = j) (augmentedGraph_adj_inr_inl G i j).symm
  | .inr i, .inr j => decidable_of_iff False (augmentedGraph_adj_inr_inr G i j).symm

/-- The augmented vertex set $\mathcal{V}' = \mathcal{V} \oplus \mathcal{V}$ has twice the
cardinality of $\mathcal{V}$: $|\mathcal{V}'| = 2 |\mathcal{V}|$. -/
theorem card_augmented_vertices [Fintype V] :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V := by
  simp [two_mul]

/-- The neighbor finset of a dummy node `Sum.inr i` in `augmentedGraph G` is the singleton
`{Sum.inl i}`. -/
theorem augmentedGraph_neighborFinset_inr (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : V) :
    (augmentedGraph G).neighborFinset (.inr i) = {.inl i} := by
  ext u
  cases u with
  | inl j => simp [mem_neighborFinset, eq_comm]
  | inr j => simp [mem_neighborFinset]

/-- Every dummy node `Sum.inr i` has degree `1` in `augmentedGraph G`. -/
@[simp]
theorem augmentedGraph_degree_inr (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : V) :
    (augmentedGraph G).degree (.inr i) = 1 := by
  rw [← card_neighborFinset_eq_degree, augmentedGraph_neighborFinset_inr, card_singleton]

/-- The neighbor finset of a regular node `Sum.inl i` in `augmentedGraph G` consists of the
images of `G.neighborFinset i` under `Sum.inl` together with `Sum.inr i`. -/
theorem augmentedGraph_neighborFinset_inl (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : V) :
    (augmentedGraph G).neighborFinset (.inl i) =
      insert (.inr i) ((G.neighborFinset i).map Function.Embedding.inl) := by
  ext u
  cases u with
  | inl j => simp [mem_neighborFinset]
  | inr j => simp [mem_neighborFinset, eq_comm]

/-- Every regular node `Sum.inl i` has degree `G.degree i + 1` in `augmentedGraph G`. -/
@[simp]
theorem augmentedGraph_degree_inl (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i : V) :
    (augmentedGraph G).degree (.inl i) = G.degree i + 1 := by
  rw [← card_neighborFinset_eq_degree, augmentedGraph_neighborFinset_inl,
    card_insert_of_notMem (by simp), card_map, card_neighborFinset_eq_degree]

end AugmentedGraph

/-! ### Edge Incidence Signs and LP Formulation -/

section LPFormulation

variable {V : Type*}

/-- Antisymmetric edge-incidence weights $A_{ij} \in \{-1, 0, 1\}$ with $A_{ij} = 1$ when $i < j$
and $A_{ij} = -1$ when $j < i$. -/
def edgeSign [LinearOrder V] (i j : V) : ℝ :=
  if i < j then 1 else if j < i then -1 else 0

theorem edgeSign_def [LinearOrder V] (i j : V) :
    edgeSign i j = if i < j then 1 else if j < i then -1 else 0 := by
  rfl

@[simp]
theorem edgeSign_self [LinearOrder V] (i : V) : edgeSign i i = 0 := by
  simp [edgeSign]

theorem edgeSign_of_lt [LinearOrder V] {i j : V} (hij : i < j) : edgeSign i j = 1 := by
  simp [edgeSign, hij]

theorem edgeSign_of_gt [LinearOrder V] {i j : V} (hji : j < i) :
    edgeSign i j = -1 := by
  have hij : ¬ i < j := not_lt.mpr hji.le
  simp [edgeSign, hij, hji]

/-- Antisymmetry $A_{ji} = -A_{ij}$ of edge incidence weights. -/
theorem edgeSign_skew [LinearOrder V] (i j : V) : edgeSign j i = -edgeSign i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [edgeSign_of_lt hij, edgeSign_of_gt hij]
  · simp
  · rw [edgeSign_of_gt hji, edgeSign_of_lt hji, neg_neg]

/-- On distinct vertices $i \neq j$, $A_{ij}^2 = 1$. -/
theorem edgeSign_sq_of_ne [LinearOrder V] {i j : V} (hij : i ≠ j) :
    edgeSign i j ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [edgeSign_of_lt hlt]; norm_num
  · rw [edgeSign_of_gt hgt]; norm_num

/-- On adjacent vertices of a simple graph, $A_{ij}^2 = 1$. -/
theorem edgeSign_sq_of_adj [LinearOrder V] {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) :
    edgeSign i j ^ 2 = 1 :=
  edgeSign_sq_of_ne hadj.ne

/-- Product identity $A_{ij} A_{ji} = -1$ for adjacent vertices. -/
theorem edgeSign_mul_symm_of_adj [LinearOrder V] {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) :
    edgeSign i j * edgeSign j i = -1 := by
  rw [edgeSign_skew i j, mul_neg, ← sq, edgeSign_sq_of_adj hadj]

/-- Feasibility predicate for the maximum-consensus linear program: $x_i - x_j = 0$ on every edge
$(i, j) \in \mathcal{E}$ and $x_i \ge s_i$ at every node $i \in \mathcal{V}$. -/
def IsLPFeasible (G : SimpleGraph V) (s x : V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → x i - x j = 0) ∧ (∀ i, s i ≤ x i)

theorem isLPFeasible_def (G : SimpleGraph V) (s x : V → ℝ) :
    IsLPFeasible G s x ↔ (∀ i j, G.Adj i j → x i - x j = 0) ∧ (∀ i, s i ≤ x i) := by
  rfl

/-- Augmented-graph linear constraint formulation using $A_{ij}$ on regular edges and
$A_{ii'} = -1, A_{i'i} = 0, b_{ii'} = -s_i$ on dummy edges. -/
def IsAugmentedFeasible [LinearOrder V] (G : SimpleGraph V) (s x : V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → edgeSign i j * x i + edgeSign j i * x j = 0) ∧
    (∀ i, (-1 : ℝ) * x i ≤ -s i)

/-- The augmented-graph linear constraint system is equivalent to `IsLPFeasible G s x`. -/
theorem isLPFeasible_iff_isAugmentedFeasible [LinearOrder V] (G : SimpleGraph V) (s x : V → ℝ) :
    IsLPFeasible G s x ↔ IsAugmentedFeasible G s x := by
  constructor
  · rintro ⟨heq, hlb⟩
    refine ⟨fun i j hadj ↦ ?_, fun i ↦ by linarith [hlb i]⟩
    have hxij : x i = x j := sub_eq_zero.mp (heq i j hadj)
    rw [hxij, edgeSign_skew]
    ring
  · rintro ⟨heq, hlb⟩
    refine ⟨fun i j hadj ↦ ?_, fun i ↦ by linarith [hlb i]⟩
    have h0 := heq i j hadj
    rw [edgeSign_skew i j] at h0
    have hmul : edgeSign i j * (x i - x j) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hA | hdiff
    · exfalso
      have hsq := edgeSign_sq_of_adj hadj
      rw [hA] at hsq
      norm_num at hsq
    · exact hdiff

/-- Network-wide maximum private value $s_{\max} = \max_{i \in \mathcal{V}} s_i$. -/
def maxSecret [Fintype V] [Nonempty V] (s : V → ℝ) : ℝ :=
  univ.sup' univ_nonempty s

theorem le_maxSecret [Fintype V] [Nonempty V] (s : V → ℝ) (i : V) :
    s i ≤ maxSecret s :=
  le_sup' s (mem_univ i)

theorem maxSecret_le_iff [Fintype V] [Nonempty V] (s : V → ℝ) (a : ℝ) :
    maxSecret s ≤ a ↔ ∀ i, s i ≤ a := by
  simp [maxSecret]

/-- On a connected graph, every LP-feasible vector `x` is constant across all nodes. -/
theorem eq_of_reachable_of_isLPFeasible {G : SimpleGraph V} {s x : V → ℝ}
    (hx : IsLPFeasible G s x) {i j : V} (hr : G.Reachable i j) :
    x i = x j := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons u v w hadj _ ih =>
    exact (sub_eq_zero.mp (hx.1 u v hadj)).trans ih

/-- On a connected nonempty graph, every coordinate of an LP-feasible vector `x` is bounded below
by `maxSecret s`. -/
theorem maxSecret_le_of_isLPFeasible [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) {s x : V → ℝ} (hx : IsLPFeasible G s x) (i : V) :
    maxSecret s ≤ x i := by
  rw [maxSecret_le_iff]
  intro j
  rw [eq_of_reachable_of_isLPFeasible hx (hconn.preconnected i j)]
  exact hx.2 j

/-- The constant vector $x^*_i = s_{\max}$ is LP-feasible. -/
theorem isLPFeasible_const_maxSecret [Fintype V] [Nonempty V] (G : SimpleGraph V) (s : V → ℝ) :
    IsLPFeasible G s (fun _ ↦ maxSecret s) :=
  ⟨fun _ _ _ ↦ sub_self _, fun i ↦ le_maxSecret s i⟩

/-- On a connected nonempty graph, the LP objective $\sum_{i \in \mathcal{V}} x_i$ is bounded below
by $|\mathcal{V}| \cdot s_{\max}$, and equality holds iff $x_i = s_{\max}$ for all $i$. -/
theorem card_mul_maxSecret_le_sum_of_isLPFeasible [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) {s x : V → ℝ} (hx : IsLPFeasible G s x) :
    (Fintype.card V : ℝ) * maxSecret s ≤ ∑ i : V, x i := by
  calc
    (Fintype.card V : ℝ) * maxSecret s = ∑ _i : V, maxSecret s := by
      simp [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i : V, x i := sum_le_sum fun i _ ↦ maxSecret_le_of_isLPFeasible hconn hx i

/-- Uniqueness of the LP optimal solution $x^* = (s_{\max}, \ldots, s_{\max})$ on a connected
nonempty graph. -/
theorem eq_maxSecret_of_isLPFeasible_of_sum_eq [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) {s x : V → ℝ} (hx : IsLPFeasible G s x)
    (hsum : ∑ i : V, x i = (Fintype.card V : ℝ) * maxSecret s) (i : V) :
    x i = maxSecret s := by
  have hle : ∀ j ∈ univ, maxSecret s ≤ x j := fun j _ ↦ maxSecret_le_of_isLPFeasible hconn hx j
  have hdiff : ∑ j ∈ univ, (x j - maxSecret s) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hsum, sub_self]
  have hzero := (sum_eq_zero_iff_of_nonneg fun j hj ↦ sub_nonneg.mpr (hle j hj)).mp hdiff i
    (mem_univ i)
  linarith

end LPFormulation

/-! ### IEQ-PDMM State and Update Equations (Algorithm 1) -/

section AlgorithmDynamics

variable {V : Type*}

/-- Dual auxiliary state at iteration $t$ of Algorithm 1:
* `zReg i j`: dual variable $z_{i|j}^{(t)}$ on regular edge $(i, j) \in \mathcal{E}$,
* `zRegDum i`: dual variable $z_{i|i'}^{(t)}$ held by regular node $i$ toward dummy node $i'$,
* `zDumReg i`: dual variable $z_{i'|i}^{(t)}$ held by dummy node $i'$ toward regular node $i$. -/
@[ext]
structure DualState (V : Type*) where
  /-- Regular-edge dual variable $z_{i|j}^{(t)}$. -/
  zReg : V → V → ℝ
  /-- Regular-to-dummy dual variable $z_{i|i'}^{(t)}$. -/
  zRegDum : V → ℝ
  /-- Dummy-to-regular dual variable $z_{i'|i}^{(t)}$. -/
  zDumReg : V → ℝ

/-- Primal update $x_i^{(t+1)}$ from dual state `st` (Eq. `(4)` / `\eqref{eq:x_up}`):
$$x_i^{(t+1)} = \frac{-1 - \sum_{j \in \mathcal{N}_i} A_{ij} z_{i|j}^{(t)} +
  (z_{i|i'}^{(t)} + \frac{1}{2} c s_i)}{c (d_i + 1)}.$$ -/
noncomputable def xNext [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) (i : V) : ℝ :=
  (-1 - ∑ j ∈ G.neighborFinset i, edgeSign i j * st.zReg i j +
    (st.zRegDum i + (1 / 2 : ℝ) * c * s i)) / (c * ((G.degree i : ℝ) + 1))

theorem xNext_def [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) (i : V) :
    xNext G c s st i =
      (-1 - ∑ j ∈ G.neighborFinset i, edgeSign i j * st.zReg i j +
        (st.zRegDum i + (1 / 2 : ℝ) * c * s i)) / (c * ((G.degree i : ℝ) + 1)) := by
  rfl

/-- Intermediate regular-to-dummy variable
$y_{i|i'}^{(t)} = z_{i|i'}^{(t)} - 2 c x_i^{(t+1)} + c s_i$. -/
noncomputable def yRegDum [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) (i : V) : ℝ :=
  st.zRegDum i - 2 * c * xNext G c s st i + c * s i

theorem yRegDum_def [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) (i : V) :
    yRegDum G c s st i = st.zRegDum i - 2 * c * xNext G c s st i + c * s i := by
  rfl

/-- Intermediate dummy-to-regular variable $y_{i'|i}^{(t)} = z_{i'|i}^{(t)} + c s_i$. -/
def yDumReg (c : ℝ) (s : V → ℝ) (st : DualState V) (i : V) : ℝ :=
  st.zDumReg i + c * s i

theorem yDumReg_def (c : ℝ) (s : V → ℝ) (st : DualState V) (i : V) :
    yDumReg c s st i = st.zDumReg i + c * s i := by
  rfl

/-- Privacy no-exchange condition (Eq. `(11)` / `\eqref{eq:cond}`):
$z_{i|i'}^{(t)} + z_{i'|i}^{(t)} - 2 c x_i^{(t+1)} + 2 c s_i \le 0$. -/
def noExchangeCond [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) (i : V) : Prop :=
  st.zRegDum i + st.zDumReg i - 2 * c * xNext G c s st i + 2 * c * s i ≤ 0

/-- Equivalence between Eq. `(11)` and $y_{i|i'}^{(t)} + y_{i'|i}^{(t)} \le 0$ (Remark 1). -/
@[simp]
theorem noExchangeCond_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) (i : V) :
    noExchangeCond G c s st i ↔ yRegDum G c s st i + yDumReg c s st i ≤ 0 := by
  unfold noExchangeCond yRegDum yDumReg
  constructor <;> intro h <;> linarith

/-- One iteration of the dual updates
(Eqs. `(5)`–`(9)` / `\eqref{eq:z_up}`–`\eqref{eq:dummy_up2up}`) of Algorithm 1. -/
noncomputable def stepDual [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) : DualState V where
  zReg j i :=
    (1 / 2 : ℝ) * st.zReg j i +
      (1 / 2 : ℝ) * (st.zReg i j + 2 * c * edgeSign i j * xNext G c s st i)
  zRegDum i :=
    if 0 < yRegDum G c s st i + yDumReg c s st i then
      (1 / 2 : ℝ) * st.zRegDum i + (1 / 2 : ℝ) * yDumReg c s st i
    else
      (1 / 2 : ℝ) * st.zRegDum i - (1 / 2 : ℝ) * yRegDum G c s st i
  zDumReg i :=
    if 0 < yRegDum G c s st i + yDumReg c s st i then
      (1 / 2 : ℝ) * st.zDumReg i + (1 / 2 : ℝ) * yRegDum G c s st i
    else
      (1 / 2 : ℝ) * st.zDumReg i - (1 / 2 : ℝ) * yDumReg c s st i

@[simp]
theorem stepDual_zReg [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) (j i : V) :
    (stepDual G c s st).zReg j i =
      (1 / 2 : ℝ) * st.zReg j i +
        (1 / 2 : ℝ) * (st.zReg i j + 2 * c * edgeSign i j * xNext G c s st i) := by
  rfl

/-- Under `noExchangeCond` (Eq. `(11)`), Eq. `(8)` simplifies to
$z_{i|i'}^{(t+1)} = c x_i^{(t+1)} - \frac{1}{2} c s_i$. -/
theorem stepDual_zRegDum_of_noExchange [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) {i : V}
    (h : noExchangeCond G c s st i) :
    (stepDual G c s st).zRegDum i = c * xNext G c s st i - (1 / 2 : ℝ) * c * s i := by
  have hle : ¬ 0 < yRegDum G c s st i + yDumReg c s st i :=
    not_lt.mpr ((noExchangeCond_iff G c s st i).mp h)
  simp only [stepDual, hle, ↓reduceIte]
  rw [yRegDum_def]
  ring

/-- Under `noExchangeCond` (Eq. `(11)`), Eq. `(9)` simplifies to
$z_{i'|i}^{(t+1)} = -\frac{1}{2} c s_i$. -/
theorem stepDual_zDumReg_of_noExchange [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) {i : V}
    (h : noExchangeCond G c s st i) :
    (stepDual G c s st).zDumReg i = -((1 / 2 : ℝ) * c * s i) := by
  have hle : ¬ 0 < yRegDum G c s st i + yDumReg c s st i :=
    not_lt.mpr ((noExchangeCond_iff G c s st i).mp h)
  simp only [stepDual, hle, ↓reduceIte]
  rw [yDumReg_def]
  ring

/-- When `noExchangeCond` fails, Eq. `(6)` takes the `if` branch:
$z_{i|i'}^{(t+1)} = \frac{1}{2} z_{i|i'}^{(t)} + \frac{1}{2} (z_{i'|i}^{(t)} + c s_i)$. -/
theorem stepDual_zRegDum_of_not_noExchange [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) {i : V}
    (h : ¬ noExchangeCond G c s st i) :
    (stepDual G c s st).zRegDum i =
      (1 / 2 : ℝ) * st.zRegDum i + (1 / 2 : ℝ) * (st.zDumReg i + c * s i) := by
  have hgt : 0 < yRegDum G c s st i + yDumReg c s st i :=
    not_le.mp (mt (noExchangeCond_iff G c s st i).mpr h)
  simp only [stepDual, hgt, ↓reduceIte]
  rw [yDumReg_def]

/-- When `noExchangeCond` fails, Eq. `(7)` takes the `if` branch:
$z_{i'|i}^{(t+1)} = \frac{1}{2} z_{i'|i}^{(t)} + \frac{1}{2} (z_{i|i'}^{(t)} - 2 c x_i^{(t+1)} +
c s_i)$. -/
theorem stepDual_zDumReg_of_not_noExchange [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st : DualState V) {i : V}
    (h : ¬ noExchangeCond G c s st i) :
    (stepDual G c s st).zDumReg i =
      (1 / 2 : ℝ) * st.zDumReg i +
        (1 / 2 : ℝ) * (st.zRegDum i - 2 * c * xNext G c s st i + c * s i) := by
  have hgt : 0 < yRegDum G c s st i + yDumReg c s st i :=
    not_le.mp (mt (noExchangeCond_iff G c s st i).mpr h)
  simp only [stepDual, hgt, ↓reduceIte]
  rw [yRegDum_def]

/-- Dual state at iteration $t \in \mathbb{N}$ starting from `st₀`. -/
noncomputable def dualIter [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st₀ : DualState V) (t : ℕ) : DualState V :=
  (stepDual G c s)^[t] st₀

@[simp]
theorem dualIter_zero [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st₀ : DualState V) :
    dualIter G c s st₀ 0 = st₀ := by
  rfl

@[simp]
theorem dualIter_succ [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st₀ : DualState V) (t : ℕ) :
    dualIter G c s st₀ (t + 1) = stepDual G c s (dualIter G c s st₀ t) :=
  Function.iterate_succ_apply' _ _ _

/-- Primal iterate $x^{(t+1)} = x_{\mathrm{next}}(z^{(t)})$ indexed by $t \in \mathbb{N}$. -/
noncomputable def primalIter [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st₀ : DualState V) (t : ℕ) : V → ℝ :=
  xNext G c s (dualIter G c s st₀ t)

theorem primalIter_def [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℝ) (s : V → ℝ) (st₀ : DualState V) (t : ℕ) :
    primalIter G c s st₀ t = xNext G c s (dualIter G c s st₀ t) := by
  rfl

end AlgorithmDynamics

end Papers.arxiv_2409_10226
