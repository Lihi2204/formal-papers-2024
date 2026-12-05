module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourens Touwen, Doina Bucur, Remco van der
   Hofstad, Alessandro Garavaglia, Nelly Litvak, "Learning the mechanisms of network growth",
   arXiv:2404.00793 (v1), https://arxiv.org/abs/2404.00793, DOI:
   https://doi.org/10.1038/s41598-024-61940-4 10.1038/s41598-024-61940-4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Data.Finset.Sort

/-!
# Dynamic Growing Directed Networks and Dynamic Feature Matrices

This module formalizes dynamic growing directed networks on a time horizon $[0, T]$, empirical
in-degree quantile vertex partitions, time-cohorts and size-cohorts, the Dynamic Feature Matrix
(DFM), and the inter-model relative difference matrix.

## Main declarations

- `Papers.«arxiv-2404.00793».DynamicNetwork`: dynamic growing directed network with vertex birth
  times in $[0, T]$ and directed edge arrival times in $(0, T]$ respecting endpoint birth times,
  together with active vertex/edge sets and time-indexed in-degree and out-degree counts.
- `Papers.«arxiv-2404.00793».DynamicNetwork.degreeCdf`,
  `Papers.«arxiv-2404.00793».DynamicNetwork.degreeQuantileGroup`: empirical cumulative distribution
  function of terminal in-degrees and its partition of the vertex set into $r$ quantile groups
  ordered from highest to lowest terminal in-degree.
- `Papers.«arxiv-2404.00793».CohortPartition`,
  `Papers.«arxiv-2404.00793».DynamicNetwork.timeCohortPartition`,
  `Papers.«arxiv-2404.00793».DynamicNetwork.sizeCohortPartition`,
  `Papers.«arxiv-2404.00793».DynamicNetwork.cohortVertices`: monotone partitions $0 = \tau_0 \le
  \tau_1 \le \dots \le \tau_s = T$ into $s$ cohorts by calendar time or vertex arrival counts.
- `Papers.«arxiv-2404.00793».DynamicNetwork.rawDegreeIncrement`,
  `Papers.«arxiv-2404.00793».DynamicNetwork.totalDegreeIncrement`,
  `Papers.«arxiv-2404.00793».DynamicNetwork.dynamicFeatureMatrix`: unnormalized and normalized
  Dynamic Feature Matrix $D = (D_{ij})$ tracking average in-degree increments across quantile
  groups and arrival cohorts, including unit-sum normalization and vanishing of the lowest-degree
  column when at least $1/r$ of vertices have terminal in-degree $0$.
- `Papers.«arxiv-2404.00793».meanDFM`, `Papers.«arxiv-2404.00793».relDiffDFM`: ensemble mean and
  relative difference matrix $\delta_{ij} = (D_{ij} - \bar{D}_{ij}) / \bar{D}_{ij}$ across models.

## Source correspondence

From `main.tex` (`arXiv:2404.00793v1`):

- Section 2.2 ("Dynamic features") & Section 4.2 ("Novel dynamic features", eqs. (3)–(4)):
  `DynamicNetwork`, `DynamicNetwork.degreeCdf`, `DynamicNetwork.degreeQuantileGroup`,
  `CohortPartition`, `DynamicNetwork.timeCohortPartition`, `DynamicNetwork.sizeCohortPartition`,
  `DynamicNetwork.cohortVertices`, `DynamicNetwork.rawDegreeIncrement`,
  `DynamicNetwork.totalDegreeIncrement`, `DynamicNetwork.dynamicFeatureMatrix`,
  `DynamicNetwork.sum_dynamicFeatureMatrix_eq_one`.
- Section 2.3 (eq. on line 248, line 255, and Figures 3–4):
  `DynamicNetwork.last_col_eq_zero_of_zero_inDegree_fraction`, `meanDFM`, `relDiffDFM`,
  `sum_relDiffDFM_eq_zero`, `neg_one_le_relDiffDFM`, `relDiffDFM_eq_neg_one_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_00793

/-! ### Dynamic Growing Directed Networks -/

/-- A dynamic growing directed network over vertex type `V` and edge type `E` on the time
horizon $[0, T]$ with $T > 0$, where vertices arrive in $[0, T]$ and directed edges arrive in
$(0, T]$ after both endpoints have arrived. -/
@[ext]
structure DynamicNetwork (V E : Type*) where
  /-- Terminal observation time $T > 0$. -/
  T : ℝ
  /-- Positivity of the terminal observation time. -/
  T_pos : 0 < T
  /-- Arrival (birth) time of each vertex in $[0, T]$. -/
  birthTime : V → ℝ
  /-- Nonnegativity of vertex arrival times. -/
  birthTime_nonneg : ∀ v, 0 ≤ birthTime v
  /-- Vertex arrival times do not exceed $T$. -/
  birthTime_le : ∀ v, birthTime v ≤ T
  /-- Source (tail) vertex of each directed edge. -/
  src : E → V
  /-- Target (head) vertex of each directed edge. -/
  dst : E → V
  /-- Arrival time of each directed edge in $(0, T]$. -/
  edgeTime : E → ℝ
  /-- Strict positivity of edge arrival times. -/
  edgeTime_pos : ∀ e, 0 < edgeTime e
  /-- Edge arrival times do not exceed $T$. -/
  edgeTime_le : ∀ e, edgeTime e ≤ T
  /-- Each edge arrives no earlier than its source vertex. -/
  birthTime_src_le : ∀ e, birthTime (src e) ≤ edgeTime e
  /-- Each edge arrives no earlier than its target vertex. -/
  birthTime_dst_le : ∀ e, birthTime (dst e) ≤ edgeTime e

namespace DynamicNetwork

section GraphEvolution

variable {V E : Type*}

/-- The finite set $V(t)$ of vertices present in the network `G` at time $t \in \mathbb{R}$. -/
def activeVertices [Fintype V] (G : DynamicNetwork V E) (t : ℝ) : Finset V :=
  Finset.univ.filter (fun v ↦ G.birthTime v ≤ t)

/-- Unfolding identity for `DynamicNetwork.activeVertices`. -/
lemma activeVertices_def [Fintype V] (G : DynamicNetwork V E) (t : ℝ) :
    G.activeVertices t = Finset.univ.filter (fun v ↦ G.birthTime v ≤ t) := rfl

/-- Membership characterization for `DynamicNetwork.activeVertices`. -/
@[simp, grind =]
lemma mem_activeVertices_iff [Fintype V] (G : DynamicNetwork V E) (t : ℝ) (v : V) :
    v ∈ G.activeVertices t ↔ G.birthTime v ≤ t := by simp [activeVertices_def]

/-- At the terminal time $T$, every vertex in `V` is active: $V(T) = V$. -/
@[simp, grind =]
theorem activeVertices_T_eq [Fintype V] (G : DynamicNetwork V E) :
    G.activeVertices G.T = Finset.univ := by ext v; simp [G.birthTime_le v]

/-- Active vertex sets are monotone nondecreasing in time $t$. -/
theorem monotone_activeVertices [Fintype V] (G : DynamicNetwork V E) :
    Monotone G.activeVertices := fun _ _ ht _ hv ↦ by
  rw [mem_activeVertices_iff] at hv ⊢; exact hv.trans ht

/-- The finite set $E(t)$ of directed edges present in the network `G` at time $t \in \mathbb{R}$.
-/
def activeEdges [Fintype E] (G : DynamicNetwork V E) (t : ℝ) : Finset E :=
  Finset.univ.filter (fun e ↦ G.edgeTime e ≤ t)

/-- Unfolding identity for `DynamicNetwork.activeEdges`. -/
lemma activeEdges_def [Fintype E] (G : DynamicNetwork V E) (t : ℝ) :
    G.activeEdges t = Finset.univ.filter (fun e ↦ G.edgeTime e ≤ t) := rfl

/-- Membership characterization for `DynamicNetwork.activeEdges`. -/
@[simp, grind =]
lemma mem_activeEdges_iff [Fintype E] (G : DynamicNetwork V E) (t : ℝ) (e : E) :
    e ∈ G.activeEdges t ↔ G.edgeTime e ≤ t := by simp [activeEdges_def]

/-- At the terminal time $T$, every edge in `E` is active: $E(T) = E$. -/
@[simp, grind =]
theorem activeEdges_T_eq [Fintype E] (G : DynamicNetwork V E) :
    G.activeEdges G.T = Finset.univ := by ext e; simp [G.edgeTime_le e]

/-- At any nonpositive time $t \le 0$, no edges are active. -/
@[simp, grind =]
theorem activeEdges_of_nonpos [Fintype E] (G : DynamicNetwork V E) {t : ℝ} (ht : t ≤ 0) :
    G.activeEdges t = ∅ := by
  ext e; simp only [mem_activeEdges_iff, Finset.notMem_empty, iff_false, not_le]
  exact lt_of_le_of_lt ht (G.edgeTime_pos e)

/-- Active edge sets are monotone nondecreasing in time $t$. -/
theorem monotone_activeEdges [Fintype E] (G : DynamicNetwork V E) :
    Monotone G.activeEdges := fun _ _ ht _ he ↦ by
  rw [mem_activeEdges_iff] at he ⊢; exact he.trans ht

/-- Every edge active at time $t$ has an active source vertex at time $t$. -/
theorem src_mem_activeVertices_of_mem_activeEdges [Fintype V] [Fintype E]
    (G : DynamicNetwork V E) {t : ℝ} {e : E} (he : e ∈ G.activeEdges t) :
    G.src e ∈ G.activeVertices t := by
  rw [mem_activeEdges_iff] at he; rw [mem_activeVertices_iff]
  exact (G.birthTime_src_le e).trans he

/-- Every edge active at time $t$ has an active target vertex at time $t$. -/
theorem dst_mem_activeVertices_of_mem_activeEdges [Fintype V] [Fintype E]
    (G : DynamicNetwork V E) {t : ℝ} {e : E} (he : e ∈ G.activeEdges t) :
    G.dst e ∈ G.activeVertices t := by
  rw [mem_activeEdges_iff] at he; rw [mem_activeVertices_iff]
  exact (G.birthTime_dst_le e).trans he

/-- The in-degree $\deg_v(t)$ of vertex `v` at time $t \in \mathbb{R}$, counting directed edges
arriving at or before $t$ with target `v`. -/
def inDegreeAt [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) (t : ℝ) (v : V) : ℕ :=
  (Finset.univ.filter (fun e ↦ G.dst e = v ∧ G.edgeTime e ≤ t)).card

/-- Unfolding identity for `DynamicNetwork.inDegreeAt`. -/
lemma inDegreeAt_def [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) (t : ℝ) (v : V) :
    G.inDegreeAt t v = (Finset.univ.filter (fun e ↦ G.dst e = v ∧ G.edgeTime e ≤ t)).card := rfl

/-- Expressing `G.inDegreeAt t v` as the cardinality of edges in `G.activeEdges t` targeting `v`.
-/
lemma inDegreeAt_eq_card_activeEdges_filter [Fintype E] [DecidableEq V]
    (G : DynamicNetwork V E) (t : ℝ) (v : V) :
    G.inDegreeAt t v = ((G.activeEdges t).filter (fun e ↦ G.dst e = v)).card := by
  rw [inDegreeAt_def, activeEdges_def, Finset.filter_filter]; congr 1; ext e; simp [and_comm]

/-- The in-degree function $t \mapsto \deg_v(t)$ of any vertex $v$ is monotone nondecreasing. -/
theorem monotone_inDegreeAt [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) (v : V) :
    Monotone (fun t ↦ G.inDegreeAt t v) := by
  intro t₁ t₂ ht; dsimp only; rw [inDegreeAt_def, inDegreeAt_def]
  exact Finset.card_le_card fun e he ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.1, he.2.trans ht⟩

/-- At any nonpositive time $t \le 0$, every vertex has in-degree $0$. -/
@[simp, grind =]
theorem inDegreeAt_of_nonpos [Fintype E] [DecidableEq V]
    (G : DynamicNetwork V E) {t : ℝ} (ht : t ≤ 0) (v : V) : G.inDegreeAt t v = 0 := by
  rw [inDegreeAt_eq_card_activeEdges_filter, activeEdges_of_nonpos G ht, Finset.filter_empty,
    Finset.card_empty]

/-- At the terminal time $T$, `G.inDegreeAt G.T v` equals the total number of edges targeting `v`.
-/
@[simp, grind =]
theorem inDegreeAt_T_eq [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) (v : V) :
    G.inDegreeAt G.T v = (Finset.univ.filter (fun e ↦ G.dst e = v)).card := by
  rw [inDegreeAt_eq_card_activeEdges_filter, activeEdges_T_eq]

/-- Handshaking identity at time $t$: the sum of vertex in-degrees equals $|E(t)|$. -/
theorem sum_inDegreeAt_eq_card_activeEdges [Fintype V] [DecidableEq V] [Fintype E]
    (G : DynamicNetwork V E) (t : ℝ) : ∑ v : V, G.inDegreeAt t v = (G.activeEdges t).card := by
  simp_rw [inDegreeAt_eq_card_activeEdges_filter]
  rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

/-- The out-degree of vertex `v` at time $t \in \mathbb{R}$, counting directed edges arriving at or
before $t$ with source `v`. -/
def outDegreeAt [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) (t : ℝ) (v : V) : ℕ :=
  (Finset.univ.filter (fun e ↦ G.src e = v ∧ G.edgeTime e ≤ t)).card

/-- Unfolding identity for `DynamicNetwork.outDegreeAt`. -/
lemma outDegreeAt_def [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) (t : ℝ) (v : V) :
    G.outDegreeAt t v = (Finset.univ.filter (fun e ↦ G.src e = v ∧ G.edgeTime e ≤ t)).card := rfl

/-- Expressing `G.outDegreeAt t v` as the cardinality of edges in `G.activeEdges t` sourced at `v`.
-/
lemma outDegreeAt_eq_card_activeEdges_filter [Fintype E] [DecidableEq V]
    (G : DynamicNetwork V E) (t : ℝ) (v : V) :
    G.outDegreeAt t v = ((G.activeEdges t).filter (fun e ↦ G.src e = v)).card := by
  rw [outDegreeAt_def, activeEdges_def, Finset.filter_filter]; congr 1; ext e; simp [and_comm]

/-- The out-degree function $t \mapsto \deg_v^{\mathrm{out}}(t)$ of any vertex $v$ is monotone
nondecreasing. -/
theorem monotone_outDegreeAt [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) (v : V) :
    Monotone (fun t ↦ G.outDegreeAt t v) := by
  intro t₁ t₂ ht; dsimp only; rw [outDegreeAt_def, outDegreeAt_def]
  exact Finset.card_le_card fun e he ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.1, he.2.trans ht⟩

/-- At any nonpositive time $t \le 0$, every vertex has out-degree $0$. -/
@[simp, grind =]
theorem outDegreeAt_of_nonpos [Fintype E] [DecidableEq V]
    (G : DynamicNetwork V E) {t : ℝ} (ht : t ≤ 0) (v : V) : G.outDegreeAt t v = 0 := by
  rw [outDegreeAt_eq_card_activeEdges_filter, activeEdges_of_nonpos G ht, Finset.filter_empty,
    Finset.card_empty]

/-- At the terminal time $T$, `G.outDegreeAt G.T v` equals the total number of edges sourced at `v`.
-/
@[simp, grind =]
theorem outDegreeAt_T_eq [Fintype E] [DecidableEq V] (G : DynamicNetwork V E) (v : V) :
    G.outDegreeAt G.T v = (Finset.univ.filter (fun e ↦ G.src e = v)).card := by
  rw [outDegreeAt_eq_card_activeEdges_filter, activeEdges_T_eq]

/-- Out-degree handshaking identity at time $t$: the sum of vertex out-degrees equals $|E(t)|$. -/
theorem sum_outDegreeAt_eq_card_activeEdges [Fintype V] [DecidableEq V] [Fintype E]
    (G : DynamicNetwork V E) (t : ℝ) : ∑ v : V, G.outDegreeAt t v = (G.activeEdges t).card := by
  simp_rw [outDegreeAt_eq_card_activeEdges_filter]
  rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

end GraphEvolution

/-! ### Empirical Terminal In-Degree Distribution and Quantile Groups -/

section DegreeQuantiles

variable {V E : Type*} [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]

/-- The empirical cumulative distribution function of terminal vertex in-degrees
$\hat{F}(x) = |V|^{-1} \sum_{w \in V} \mathbf{1}\{\deg_w(T) \le x\}$. -/
def degreeCdf (G : DynamicNetwork V E) : StieltjesFunction ℝ :=
  ProbabilityTheory.empiricalCdfOfFintype (fun w : V ↦ (G.inDegreeAt G.T w : ℝ))

/-- Unfolding identity for `DynamicNetwork.degreeCdf`. -/
lemma degreeCdf_def (G : DynamicNetwork V E) :
    G.degreeCdf = ProbabilityTheory.empiricalCdfOfFintype (fun w : V ↦ (G.inDegreeAt G.T w : ℝ)) :=
  rfl

/-- Pointwise evaluation of `G.degreeCdf x` as the fraction of vertices with terminal in-degree at
most $x$. -/
@[simp, grind =]
lemma degreeCdf_apply (G : DynamicNetwork V E) (x : ℝ) :
    G.degreeCdf x =
      ((Finset.univ.filter (fun w ↦ (G.inDegreeAt G.T w : ℝ) ≤ x)).card : ℝ) /
        (Fintype.card V : ℝ) := by
  rw [degreeCdf_def, ProbabilityTheory.empiricalCdfOfFintype_apply, inv_mul_eq_div]
  congr 1; rw [Finset.card_filter, Nat.cast_sum]
  simp_rw [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero]

/-- Every vertex contributes at least $|V|^{-1}$ to the empirical CDF evaluated at its own
terminal in-degree. -/
theorem inv_card_le_degreeCdf_self (G : DynamicNetwork V E) (v : V) :
    ((Fintype.card V : ℝ))⁻¹ ≤ G.degreeCdf (G.inDegreeAt G.T v : ℝ) := by
  rw [degreeCdf_apply, inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hv : v ∈ Finset.univ.filter (fun w ↦ (G.inDegreeAt G.T w : ℝ) ≤ (G.inDegreeAt G.T v : ℝ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, le_rfl⟩
  exact_mod_cast Finset.card_pos.mpr ⟨v, hv⟩

/-- The empirical CDF evaluated at any vertex's terminal in-degree is at most $1$. -/
theorem degreeCdf_self_le_one (G : DynamicNetwork V E) (v : V) :
    G.degreeCdf (G.inDegreeAt G.T v : ℝ) ≤ 1 := ProbabilityTheory.empiricalCdfOfFintype_le_one _ _

/-- The $j$-th degree quantile vertex group $V_j$ (for 0-indexed `j : Fin r`, representing the
$(j + 1)$-th highest degree quantile bin $((r - (j + 1))/r, (r - j)/r]$ of `G.degreeCdf`). -/
def degreeQuantileGroup (G : DynamicNetwork V E) {r : ℕ} (hr : 0 < r) (j : Fin r) : Finset V :=
  let _ := hr
  Finset.univ.filter (fun v ↦
    ((r - (j.1 + 1) : ℕ) : ℝ) / (r : ℝ) < G.degreeCdf (G.inDegreeAt G.T v : ℝ) ∧
    G.degreeCdf (G.inDegreeAt G.T v : ℝ) ≤ ((r - j.1 : ℕ) : ℝ) / (r : ℝ))

/-- Unfolding identity for `DynamicNetwork.degreeQuantileGroup`. -/
lemma degreeQuantileGroup_def (G : DynamicNetwork V E) {r : ℕ} (hr : 0 < r) (j : Fin r) :
    G.degreeQuantileGroup hr j = Finset.univ.filter (fun v ↦
      ((r - (j.1 + 1) : ℕ) : ℝ) / (r : ℝ) < G.degreeCdf (G.inDegreeAt G.T v : ℝ) ∧
      G.degreeCdf (G.inDegreeAt G.T v : ℝ) ≤ ((r - j.1 : ℕ) : ℝ) / (r : ℝ)) := rfl

/-- Membership characterization for `DynamicNetwork.degreeQuantileGroup`. -/
@[simp, grind =]
lemma mem_degreeQuantileGroup_iff (G : DynamicNetwork V E) {r : ℕ} (hr : 0 < r) (j : Fin r)
    (v : V) :
    v ∈ G.degreeQuantileGroup hr j ↔
      ((r - (j.1 + 1) : ℕ) : ℝ) / (r : ℝ) < G.degreeCdf (G.inDegreeAt G.T v : ℝ) ∧
      G.degreeCdf (G.inDegreeAt G.T v : ℝ) ≤ ((r - j.1 : ℕ) : ℝ) / (r : ℝ) := by
  simp [degreeQuantileGroup_def]

private lemma degreeQuantileGroup_disjoint_of_lt (G : DynamicNetwork V E) {r : ℕ} (hr : 0 < r)
    {j₁ j₂ : Fin r} (hj : j₁.1 < j₂.1) :
    Disjoint (G.degreeQuantileGroup hr j₁) (G.degreeQuantileGroup hr j₂) := by
  rw [Finset.disjoint_left]; intro v hv₁ hv₂; rw [mem_degreeQuantileGroup_iff] at hv₁ hv₂
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsub : ((r - j₂.1 : ℕ) : ℝ) / (r : ℝ) ≤ ((r - (j₁.1 + 1) : ℕ) : ℝ) / (r : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hr_pos.le
  linarith [hv₁.1, hv₂.2]

/-- The degree quantile groups `V_j` are pairwise disjoint across `j : Fin r`. -/
theorem pairwiseDisjoint_degreeQuantileGroup (G : DynamicNetwork V E) {r : ℕ} (hr : 0 < r) :
    Pairwise (fun j₁ j₂ : Fin r ↦
      Disjoint (G.degreeQuantileGroup hr j₁) (G.degreeQuantileGroup hr j₂)) := by
  intro j₁ j₂ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hj | hj
  · exact G.degreeQuantileGroup_disjoint_of_lt hr hj
  · exact (G.degreeQuantileGroup_disjoint_of_lt hr hj).symm

/-- The degree quantile groups `V_j` cover the entire vertex set `V`. -/
theorem biUnion_degreeQuantileGroup (G : DynamicNetwork V E) {r : ℕ} (hr : 0 < r) :
    (Finset.univ : Finset (Fin r)).biUnion (G.degreeQuantileGroup hr) = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_degreeQuantileGroup_iff]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  set y : ℝ := G.degreeCdf (G.inDegreeAt G.T v : ℝ)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hy_pos : 0 < y := lt_of_lt_of_le
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (G.inv_card_le_degreeCdf_self v)
  have hy_le : y ≤ 1 := G.degreeCdf_self_le_one v
  set k : ℕ := Nat.ceil (y * r)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (mul_pos hy_pos hr_pos)
  have hk_le : k ≤ r := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hy_le hr_pos.le)
  refine ⟨⟨r - k, by omega⟩, ?_, ?_⟩
  · have hsub : r - (r - k + 1) = k - 1 := by omega
    rw [hsub, div_lt_iff₀ hr_pos]; exact Nat.lt_ceil.mp (by omega : k - 1 < k)
  · have hsub : r - (r - k) = k := by omega
    rw [hsub, le_div_iff₀ hr_pos]; exact Nat.le_ceil (y * r)

/-- Vertices in higher-quantile groups (`j₁ < j₂`) have strictly larger terminal in-degrees than
vertices in lower-quantile groups. -/
theorem inDegreeAt_lt_of_mem_degreeQuantileGroup (G : DynamicNetwork V E) {r : ℕ} (hr : 0 < r)
    {j₁ j₂ : Fin r} (hj : j₁ < j₂) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ G.degreeQuantileGroup hr j₁) (hv₂ : v₂ ∈ G.degreeQuantileGroup hr j₂) :
    G.inDegreeAt G.T v₂ < G.inDegreeAt G.T v₁ := by
  rw [mem_degreeQuantileGroup_iff] at hv₁ hv₂
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsub : ((r - j₂.1 : ℕ) : ℝ) / (r : ℝ) ≤ ((r - (j₁.1 + 1) : ℕ) : ℝ) / (r : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hr_pos.le
  have hcdf_lt :
      G.degreeCdf (G.inDegreeAt G.T v₂ : ℝ) < G.degreeCdf (G.inDegreeAt G.T v₁ : ℝ) := by
    linarith [hv₁.1, hv₂.2]
  by_contra hle; push Not at hle
  exact not_lt_of_ge
    (ProbabilityTheory.monotone_empiricalCdfOfFintype _ (Nat.cast_le.mpr hle)) hcdf_lt

end DegreeQuantiles

end DynamicNetwork

/-! ### Time-Cohorts and Size-Cohorts -/

/-- A monotone partition $0 = \tau_0 \le \tau_1 \le \dots \le \tau_s = T$ of the time horizon
$[0, T]$ into $s$ cohort intervals $(\tau_{i}, \tau_{i+1}]$ (`i : Fin s`). -/
@[ext]
structure CohortPartition {V E : Type*} (G : DynamicNetwork V E) (s : ℕ) where
  /-- Boundary instants $\tau_i$ indexed by $i \in \mathbb{N}$. -/
  bounds : ℕ → ℝ
  /-- Initial boundary $\tau_0 = 0$. -/
  zero_eq : bounds 0 = 0
  /-- Terminal boundary $\tau_s = T$. -/
  end_eq : bounds s = G.T
  /-- Monotonicity of the boundary sequence $i \mapsto \tau_i$. -/
  mono : Monotone bounds

namespace CohortPartition

variable {V E : Type*} {G : DynamicNetwork V E} {s : ℕ}

/-- Simplification lemma for `P.bounds 0`. -/
@[simp, grind =]
theorem bounds_zero (P : CohortPartition G s) : P.bounds 0 = 0 := P.zero_eq

/-- Simplification lemma for `P.bounds s`. -/
@[simp, grind =]
theorem bounds_end (P : CohortPartition G s) : P.bounds s = G.T := P.end_eq

/-- Every cohort boundary `P.bounds i` is nonnegative. -/
theorem bounds_nonneg (P : CohortPartition G s) (i : ℕ) : 0 ≤ P.bounds i :=
  P.zero_eq ▸ P.mono (Nat.zero_le i)

/-- Every cohort boundary `P.bounds i` for `i ≤ s` is bounded above by `G.T`. -/
theorem bounds_le (P : CohortPartition G s) {i : ℕ} (hi : i ≤ s) : P.bounds i ≤ G.T :=
  P.end_eq ▸ P.mono hi

end CohortPartition

namespace DynamicNetwork

section Cohorts

variable {V E : Type*}

/-- Calendar-time cohort partition with equally spaced boundaries $\tau_i = T i / s$. -/
def timeCohortPartition (G : DynamicNetwork V E) {s : ℕ} (hs : 0 < s) : CohortPartition G s where
  bounds i := G.T * (i : ℝ) / (s : ℝ)
  zero_eq := by simp
  end_eq := by have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'; field_simp
  mono := by
    intro i j hij
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) G.T_pos.le) hs_pos.le

/-- Unfolding identity for `DynamicNetwork.timeCohortPartition`. -/
lemma timeCohortPartition_def (G : DynamicNetwork V E) {s : ℕ} (hs : 0 < s) :
    G.timeCohortPartition hs =
      { bounds := fun i ↦ G.T * (i : ℝ) / (s : ℝ)
        zero_eq := by simp
        end_eq := by have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'; field_simp
        mono := by
          intro i j hij
          have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) G.T_pos.le) hs_pos.le } := rfl

/-- Evaluation of the boundary instants of `DynamicNetwork.timeCohortPartition`. -/
@[simp, grind =]
lemma timeCohortPartition_bounds (G : DynamicNetwork V E) {s : ℕ} (hs : 0 < s) (i : ℕ) :
    (G.timeCohortPartition hs).bounds i = G.T * (i : ℝ) / (s : ℝ) := rfl

/-- Tie-breaking total preorder on `V` ordered primarily by vertex arrival time `G.birthTime` and
secondarily by `WellOrderingRel`. -/
def birthOrderRel (G : DynamicNetwork V E) (u v : V) : Prop :=
  G.birthTime u < G.birthTime v ∨
    (G.birthTime u = G.birthTime v ∧ (WellOrderingRel u v ∨ u = v))

lemma birthOrderRel_trans (G : DynamicNetwork V E) : IsTrans V (G.birthOrderRel) := by
  refine ⟨fun a b c hab hbc ↦ ?_⟩
  rcases hab with hab | ⟨hab_eq, hab_w⟩ <;> rcases hbc with hbc | ⟨hbc_eq, hbc_w⟩
  · exact Or.inl (hab.trans hbc)
  · exact Or.inl (hbc_eq ▸ hab)
  · exact Or.inl (hab_eq ▸ hbc)
  · refine Or.inr ⟨hab_eq.trans hbc_eq, ?_⟩
    rcases hab_w with hab_w | rfl <;> rcases hbc_w with hbc_w | rfl
    · exact Or.inl (Trans.trans hab_w hbc_w)
    · exact Or.inl hab_w
    · exact Or.inl hbc_w
    · exact Or.inr rfl

lemma birthOrderRel_antisymm (G : DynamicNetwork V E) : Std.Antisymm (G.birthOrderRel) := by
  refine ⟨fun a b hab hba ↦ ?_⟩
  have hle₁ : G.birthTime a ≤ G.birthTime b := by rcases hab with h | ⟨h, _⟩ <;> exact h.le
  have hle₂ : G.birthTime b ≤ G.birthTime a := by rcases hba with h | ⟨h, _⟩ <;> exact h.le
  have heq : G.birthTime a = G.birthTime b := le_antisymm hle₁ hle₂
  rcases hab with hab | ⟨_, hab_w⟩
  · exact absurd heq hab.ne
  · rcases hba with hba | ⟨_, hba_w⟩
    · exact absurd heq.symm hba.ne
    · rcases hab_w with hab_w | rfl
      · rcases hba_w with hba_w | rfl
        · exact absurd hba_w (asymm hab_w)
        · exact absurd hab_w (irrefl b)
      · rfl

lemma birthOrderRel_total (G : DynamicNetwork V E) : Std.Total (G.birthOrderRel) := ⟨fun a b ↦ by
  rcases lt_trichotomy (G.birthTime a) (G.birthTime b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases trichotomous (r := WellOrderingRel) a b with hw | rfl | hw
    · exact Or.inl (Or.inr ⟨heq, Or.inl hw⟩)
    · exact Or.inl (Or.inr ⟨rfl, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, Or.inl hw⟩)
  · exact Or.inr (Or.inl hgt)⟩

/-- Vertices of `G` sorted in nondecreasing order of arrival time via `Finset.sort`. -/
def sortedVertices [Fintype V] (G : DynamicNetwork V E) : List V :=
  @Finset.sort V Finset.univ G.birthOrderRel
    (fun u v ↦ Classical.propDecidable (G.birthOrderRel u v))
    G.birthOrderRel_trans G.birthOrderRel_antisymm G.birthOrderRel_total

/-- The list of vertex birth times of `G` sorted in nondecreasing order via `Finset.sort`. -/
def sortedBirthTimes [Fintype V] (G : DynamicNetwork V E) : List ℝ :=
  G.sortedVertices.map G.birthTime

/-- Unfolding identity for `DynamicNetwork.sortedBirthTimes`. -/
lemma sortedBirthTimes_def [Fintype V] (G : DynamicNetwork V E) :
    G.sortedBirthTimes = G.sortedVertices.map G.birthTime := rfl

/-- `G.sortedBirthTimes` has length equal to `Fintype.card V`. -/
@[simp, grind =]
theorem length_sortedBirthTimes [Fintype V] (G : DynamicNetwork V E) :
    G.sortedBirthTimes.length = Fintype.card V := by
  rw [sortedBirthTimes_def, List.length_map, sortedVertices, Finset.length_sort, Finset.card_univ]

/-- `G.sortedBirthTimes` is pairwise nondecreasing. -/
theorem pairwise_sortedBirthTimes [Fintype V] (G : DynamicNetwork V E) :
    G.sortedBirthTimes.Pairwise (· ≤ ·) := by
  rw [sortedBirthTimes_def, List.pairwise_map]
  refine (@Finset.pairwise_sort V Finset.univ G.birthOrderRel
    (fun u v ↦ Classical.propDecidable (G.birthOrderRel u v))
    G.birthOrderRel_trans G.birthOrderRel_antisymm G.birthOrderRel_total).imp ?_
  intro u v huv
  rcases huv with h | ⟨h, _⟩ <;> exact h.le

/-- Membership in `G.sortedBirthTimes` characterizes the vertex birth times of `G`. -/
@[simp, grind =]
theorem mem_sortedBirthTimes_iff [Fintype V] (G : DynamicNetwork V E) (t : ℝ) :
    t ∈ G.sortedBirthTimes ↔ ∃ v : V, G.birthTime v = t := by
  rw [sortedBirthTimes_def, List.mem_map, sortedVertices]
  simp_rw [@Finset.mem_sort V Finset.univ G.birthOrderRel
    (fun u v ↦ Classical.propDecidable (G.birthOrderRel u v))
    G.birthOrderRel_trans G.birthOrderRel_antisymm G.birthOrderRel_total]
  simp

lemma sizeCohortBound_lt_card [Fintype V] (G : DynamicNetwork V E)
    {s i : ℕ} (hi : i < s) (hk : Fintype.card V * i / s ≠ 0) :
    Fintype.card V * i / s - 1 < G.sortedBirthTimes.length := by
  have hcard : 0 < Fintype.card V := by by_contra h0; simp_all
  have hlt : Fintype.card V * i < s * Fintype.card V := by
    rw [Nat.mul_comm s (Fintype.card V)]; exact Nat.mul_lt_mul_of_pos_left hi hcard
  rw [G.length_sortedBirthTimes]
  exact Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos |>.trans (Nat.div_lt_of_lt_mul hlt)

/-- Auxiliary boundary sequence for `DynamicNetwork.sizeCohortPartition`. -/
def sizeCohortBounds [Fintype V] (G : DynamicNetwork V E) (s : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then 0
  else if hi : i < s then
    if hk : Fintype.card V * i / s = 0 then 0
    else G.sortedBirthTimes[Fintype.card V * i / s - 1]'(G.sizeCohortBound_lt_card hi hk)
  else G.T

lemma sizeCohortBounds_nonneg [Fintype V] (G : DynamicNetwork V E) (s i : ℕ) :
    0 ≤ G.sizeCohortBounds s i := by
  unfold sizeCohortBounds; split_ifs
  · exact le_rfl
  · exact le_rfl
  · obtain ⟨v, hv⟩ := (G.mem_sortedBirthTimes_iff _).mp (List.getElem_mem _)
    exact hv ▸ G.birthTime_nonneg v
  · exact G.T_pos.le

lemma sizeCohortBounds_le_T [Fintype V] (G : DynamicNetwork V E) (s i : ℕ) :
    G.sizeCohortBounds s i ≤ G.T := by
  unfold sizeCohortBounds; split_ifs
  · exact G.T_pos.le
  · exact G.T_pos.le
  · obtain ⟨v, hv⟩ := (G.mem_sortedBirthTimes_iff _).mp (List.getElem_mem _)
    exact hv ▸ G.birthTime_le v
  · exact le_rfl

lemma sizeCohortBounds_mono [Fintype V] (G : DynamicNetwork V E) (s : ℕ) :
    Monotone (G.sizeCohortBounds s) := by
  intro a b hab
  by_cases ha0 : a = 0
  · subst ha0; rw [sizeCohortBounds, ite_eq_left rfl]; exact G.sizeCohortBounds_nonneg s b
  · by_cases has : a < s
    · by_cases hbs : b < s
      · have hb0 : b ≠ 0 := by omega
        dsimp only [sizeCohortBounds]
        rw [ite_eq_right ha0, dite_eq_left has, ite_eq_right hb0, dite_eq_left hbs]
        by_cases hka : Fintype.card V * a / s = 0
        · rw [dite_eq_left hka]
          split_ifs
          · exact le_rfl
          · obtain ⟨v, hv⟩ := (G.mem_sortedBirthTimes_iff _).mp (List.getElem_mem _)
            exact hv ▸ G.birthTime_nonneg v
        · have hdiv : Fintype.card V * a / s ≤ Fintype.card V * b / s :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ hab)
          have hkb : Fintype.card V * b / s ≠ 0 :=
            Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hka) hdiv)
          rw [dite_eq_right hka, dite_eq_right hkb]
          exact G.pairwise_sortedBirthTimes.rel_get_of_le
            (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hdiv 1))
      · have hb0 : b ≠ 0 := by omega
        calc G.sizeCohortBounds s a ≤ G.T := G.sizeCohortBounds_le_T s a
          _ = G.sizeCohortBounds s b := by
            dsimp only [sizeCohortBounds]; rw [ite_eq_right hb0, dite_eq_right hbs]
    · have hbs : ¬ b < s := by omega
      have hb0 : b ≠ 0 := by omega
      dsimp only [sizeCohortBounds]
      rw [ite_eq_right ha0, dite_eq_right has, ite_eq_right hb0, dite_eq_right hbs]

/-- Size-cohort partition where $\tau_0 = 0$, $\tau_s = T$, and for $0 < i < s$, $\tau_i$ is the
arrival time of the $\lfloor |V| i / s \rfloor$-th vertex (or $0$ when $\lfloor |V| i / s \rfloor =
0$). -/
def sizeCohortPartition [Fintype V] (G : DynamicNetwork V E) {s : ℕ} (hs : 0 < s) :
    CohortPartition G s where
  bounds := G.sizeCohortBounds s
  zero_eq := by simp [sizeCohortBounds]
  end_eq := by simp [sizeCohortBounds, hs.ne']
  mono := G.sizeCohortBounds_mono s

/-- Unfolding identity for `DynamicNetwork.sizeCohortPartition`. -/
lemma sizeCohortPartition_def [Fintype V] (G : DynamicNetwork V E) {s : ℕ} (hs : 0 < s) :
    G.sizeCohortPartition hs =
      { bounds := G.sizeCohortBounds s
        zero_eq := by simp [sizeCohortBounds]
        end_eq := by simp [sizeCohortBounds, hs.ne']
        mono := G.sizeCohortBounds_mono s } := rfl

/-- Evaluation of the boundary instants of `DynamicNetwork.sizeCohortPartition`. -/
@[simp, grind =]
lemma sizeCohortPartition_bounds [Fintype V] (G : DynamicNetwork V E) {s : ℕ} (hs : 0 < s)
    (i : ℕ) : (G.sizeCohortPartition hs).bounds i = G.sizeCohortBounds s i := rfl

/-- The set of vertices arriving in cohort `i : Fin s` under cohort partition `P`, i.e., with
arrival time in $(\tau_i, \tau_{i+1}]$. -/
def cohortVertices [Fintype V] (G : DynamicNetwork V E) {s : ℕ}
    (P : CohortPartition G s) (i : Fin s) : Finset V :=
  Finset.univ.filter (fun v ↦ P.bounds i.1 < G.birthTime v ∧ G.birthTime v ≤ P.bounds (i.1 + 1))

/-- Unfolding identity for `DynamicNetwork.cohortVertices`. -/
lemma cohortVertices_def [Fintype V] (G : DynamicNetwork V E) {s : ℕ}
    (P : CohortPartition G s) (i : Fin s) :
    G.cohortVertices P i = Finset.univ.filter
      (fun v ↦ P.bounds i.1 < G.birthTime v ∧ G.birthTime v ≤ P.bounds (i.1 + 1)) := rfl

/-- Membership characterization for `DynamicNetwork.cohortVertices`. -/
@[simp, grind =]
lemma mem_cohortVertices_iff [Fintype V] (G : DynamicNetwork V E) {s : ℕ}
    (P : CohortPartition G s) (i : Fin s) (v : V) :
    v ∈ G.cohortVertices P i ↔
      P.bounds i.1 < G.birthTime v ∧ G.birthTime v ≤ P.bounds (i.1 + 1) := by
  simp [cohortVertices_def]

private lemma cohortVertices_disjoint_of_lt [Fintype V] (G : DynamicNetwork V E) {s : ℕ}
    (P : CohortPartition G s) {i₁ i₂ : Fin s} (hi : i₁.1 < i₂.1) :
    Disjoint (G.cohortVertices P i₁) (G.cohortVertices P i₂) := by
  rw [Finset.disjoint_left]; intro v hv₁ hv₂; rw [mem_cohortVertices_iff] at hv₁ hv₂
  linarith [hv₁.2, hv₂.1, P.mono hi]

/-- The cohort vertex sets `G.cohortVertices P i` are pairwise disjoint across `i : Fin s`. -/
theorem pairwiseDisjoint_cohortVertices [Fintype V] (G : DynamicNetwork V E) {s : ℕ}
    (P : CohortPartition G s) :
    Pairwise (fun i₁ i₂ : Fin s ↦ Disjoint (G.cohortVertices P i₁) (G.cohortVertices P i₂)) := by
  intro i₁ i₂ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hi | hi
  · exact G.cohortVertices_disjoint_of_lt P hi
  · exact (G.cohortVertices_disjoint_of_lt P hi).symm

/-- The union of `G.cohortVertices P i` over `i : Fin s` consists of all vertices with strictly
positive arrival time. -/
theorem biUnion_cohortVertices [Fintype V] [DecidableEq V] (G : DynamicNetwork V E) {s : ℕ}
    (P : CohortPartition G s) :
    (Finset.univ : Finset (Fin s)).biUnion (G.cohortVertices P) =
      Finset.univ.filter (fun v ↦ 0 < G.birthTime v) := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cohortVertices_iff,
    Finset.mem_filter]
  refine ⟨fun ⟨i, hi₁, _⟩ ↦ lt_of_le_of_lt (P.bounds_nonneg i.1) hi₁, fun hv_pos ↦ ?_⟩
  have hex : ∃ m : ℕ, G.birthTime v ≤ P.bounds m := ⟨s, P.end_eq ▸ G.birthTime_le v⟩
  set m : ℕ := Nat.find hex
  have hm_le : G.birthTime v ≤ P.bounds m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, P.zero_eq] at hm_le
    exact not_lt_of_ge hm_le hv_pos
  have hm_le_s : m ≤ s := Nat.find_min' hex (P.end_eq ▸ G.birthTime_le v)
  have hlt : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
  refine ⟨⟨m - 1, by omega⟩, lt_of_not_ge (Nat.find_min hex hlt), ?_⟩
  have hsucc : m - 1 + 1 = m := by omega
  rwa [hsucc]

/-- When every vertex arrives at a strictly positive time, the cohort vertex sets cover all of `V`.
-/
theorem biUnion_cohortVertices_eq_univ [Fintype V] [DecidableEq V] (G : DynamicNetwork V E)
    {s : ℕ} (P : CohortPartition G s) (hpos : ∀ v, 0 < G.birthTime v) :
    (Finset.univ : Finset (Fin s)).biUnion (G.cohortVertices P) = Finset.univ := by
  rw [G.biUnion_cohortVertices P, Finset.filter_true_of_mem fun v _ ↦ hpos v]

private lemma nodup_sortedVertices [Fintype V] (G : DynamicNetwork V E) :
    G.sortedVertices.Nodup :=
  @Finset.sort_nodup V Finset.univ G.birthOrderRel
    (fun u v ↦ Classical.propDecidable (G.birthOrderRel u v))
    G.birthOrderRel_trans G.birthOrderRel_antisymm G.birthOrderRel_total

private lemma pairwise_lt_sortedBirthTimes [Fintype V] (G : DynamicNetwork V E)
    (hinj : Function.Injective G.birthTime) :
    G.sortedBirthTimes.Pairwise (· < ·) := by
  have hnd : G.sortedBirthTimes.Nodup := G.nodup_sortedVertices.map hinj
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp G.pairwise_sortedBirthTimes i j hi hj hij)
      fun heq ↦ (Fin.ne_of_lt hij)
        ((List.nodup_iff_injective_get.mp hnd) (by simpa using heq :
          G.sortedBirthTimes.get ⟨i, hi⟩ = G.sortedBirthTimes.get ⟨j, hj⟩))

private lemma card_filter_birthTime_le_sortedBirthTimes [Fintype V]
    (G : DynamicNetwork V E) (hinj : Function.Injective G.birthTime)
    {k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ Fintype.card V) :
    (Finset.univ.filter (fun v ↦
      G.birthTime v ≤ G.sortedBirthTimes[k - 1]'(by
        rw [G.length_sortedBirthTimes]; omega))).card = k := by
  classical
  have hlenV : G.sortedVertices.length = Fintype.card V := by
    rw [sortedVertices, Finset.length_sort, Finset.card_univ]
  have hlt := G.pairwise_lt_sortedBirthTimes hinj
  have hbij : (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < k)).card =
      (Finset.univ.filter (fun v ↦
        G.birthTime v ≤ G.sortedBirthTimes[k - 1]'(by
          rw [G.length_sortedBirthTimes]; omega))).card := by
    refine Finset.card_bij
      (fun j _ ↦ G.sortedVertices[j.1]'(by rw [hlenV]; exact j.2))
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun v hv ↦ ?_)
    · rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmap : G.birthTime (G.sortedVertices[j.1]'(by rw [hlenV]; exact j.2)) =
          G.sortedBirthTimes[j.1]'(by rw [G.length_sortedBirthTimes]; exact j.2) := by
        simp [sortedBirthTimes_def]
      rw [hmap]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj.2) with hlt_idx | heq_idx
      · exact (List.pairwise_iff_getElem.mp hlt j.1 (k - 1) _ _ hlt_idx).le
      · simp [heq_idx]
    · have hget : G.sortedVertices.get ⟨j₁.1, by rw [hlenV]; exact j₁.2⟩ =
          G.sortedVertices.get ⟨j₂.1, by rw [hlenV]; exact j₂.2⟩ := h
      have hinj_idx := (List.nodup_iff_injective_get.mp G.nodup_sortedVertices) hget
      exact Fin.ext (Fin.mk.inj hinj_idx)
    · rw [Finset.mem_filter] at hv
      have hmem : v ∈ G.sortedVertices := by
        rw [sortedVertices]
        exact (@Finset.mem_sort V Finset.univ G.birthOrderRel
          (fun u w ↦ Classical.propDecidable (G.birthOrderRel u w))
          G.birthOrderRel_trans G.birthOrderRel_antisymm G.birthOrderRel_total).mpr
          (Finset.mem_univ v)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      refine ⟨⟨idx, by rw [← hlenV]; exact hidx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      by_contra hge
      dsimp only at hge
      have hgt : k - 1 < idx := by omega
      have hmap : G.birthTime (G.sortedVertices[idx]'hidx) =
          G.sortedBirthTimes[idx]'(by rw [G.length_sortedBirthTimes, ← hlenV]; exact hidx) := by
        simp [sortedBirthTimes_def]
      rw [hmap] at hv
      exact not_lt_of_ge hv.2 (List.pairwise_iff_getElem.mp hlt (k - 1) idx _ _ hgt)
  rw [← hbij]
  have hrange : (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.1 < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [hrange, Finset.card_range]

private lemma card_filter_birthTime_le_sizeCohortBounds [Fintype V]
    (G : DynamicNetwork V E) {s : ℕ} (hs : 0 < s) (hpos : ∀ v, 0 < G.birthTime v)
    (hinj : Function.Injective G.birthTime) {m : ℕ} (hm : m ≤ s) :
    (Finset.univ.filter (fun v ↦ G.birthTime v ≤ G.sizeCohortBounds s m)).card =
      Fintype.card V * m / s := by
  by_cases hm0 : m = 0
  · subst hm0
    have hb : G.sizeCohortBounds s 0 = 0 := by simp [sizeCohortBounds]
    simp_rw [hb]
    rw [Nat.mul_zero, Nat.zero_div, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v _ ↦ not_le_of_gt (hpos v)
  · rcases lt_or_eq_of_le hm with hms | rfl
    · by_cases hk0 : Fintype.card V * m / s = 0
      · have hb : G.sizeCohortBounds s m = 0 := by
          dsimp only [sizeCohortBounds]; rw [ite_eq_right hm0, dite_eq_left hms, dite_eq_left hk0]
        simp_rw [hb]
        rw [hk0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun v _ ↦ not_le_of_gt (hpos v)
      · have hb : G.sizeCohortBounds s m =
            G.sortedBirthTimes[Fintype.card V * m / s - 1]'(G.sizeCohortBound_lt_card hms hk0) := by
          dsimp only [sizeCohortBounds]; rw [ite_eq_right hm0, dite_eq_left hms, dite_eq_right hk0]
        simp_rw [hb]
        have hk_le : Fintype.card V * m / s ≤ Fintype.card V :=
          Nat.div_le_of_le_mul (by rw [Nat.mul_comm s]; exact Nat.mul_le_mul_left _ hms.le)
        exact G.card_filter_birthTime_le_sortedBirthTimes hinj (Nat.pos_of_ne_zero hk0) hk_le
    · have hb : G.sizeCohortBounds m m = G.T := by
        dsimp only [sizeCohortBounds]; rw [ite_eq_right hs.ne', dite_eq_right (lt_irrefl m)]
      simp_rw [hb]
      rw [Nat.mul_div_cancel _ hs, Finset.filter_true_of_mem fun v _ ↦ G.birthTime_le v,
        Finset.card_univ]

/-- When vertex arrival times are strictly positive and distinct, the `i`-th size cohort contains
exactly `⌊|V|(i + 1) / s⌋ - ⌊|V| i / s⌋` vertices. -/
theorem card_cohortVertices_sizeCohortPartition [Fintype V]
    (G : DynamicNetwork V E) {s : ℕ} (hs : 0 < s) (hpos : ∀ v, 0 < G.birthTime v)
    (hinj : Function.Injective G.birthTime) (i : Fin s) :
    (G.cohortVertices (G.sizeCohortPartition hs) i).card =
      Fintype.card V * (i.1 + 1) / s - Fintype.card V * i.1 / s := by
  classical
  set S₁ := Finset.univ.filter (fun v ↦ G.birthTime v ≤ G.sizeCohortBounds s i.1)
  set S₂ := Finset.univ.filter (fun v ↦ G.birthTime v ≤ G.sizeCohortBounds s (i.1 + 1))
  have hsub : S₁ ⊆ S₂ := fun v hv ↦ by
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.trans (G.sizeCohortBounds_mono s (Nat.le_succ i.1))⟩
  have hsdiff : G.cohortVertices (G.sizeCohortPartition hs) i = S₂ \ S₁ := by
    ext v; simp [S₁, S₂, not_le, and_comm]
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    G.card_filter_birthTime_le_sizeCohortBounds hs hpos hinj (Nat.succ_le_of_lt i.2),
    G.card_filter_birthTime_le_sizeCohortBounds hs hpos hinj i.2.le]

/-- When `s` divides `|V|` and vertex arrival times are strictly positive and distinct, every size
cohort has equal cardinality `|V| / s`. -/
theorem card_cohortVertices_sizeCohortPartition_of_dvd [Fintype V]
    (G : DynamicNetwork V E) {s : ℕ} (hs : 0 < s) (hpos : ∀ v, 0 < G.birthTime v)
    (hinj : Function.Injective G.birthTime) (hdvd : s ∣ Fintype.card V) (i : Fin s) :
    (G.cohortVertices (G.sizeCohortPartition hs) i).card = Fintype.card V / s := by
  rw [G.card_cohortVertices_sizeCohortPartition hs hpos hinj i]
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.mul_assoc s q (i.1 + 1), Nat.mul_div_right _ hs,
    Nat.mul_assoc s q i.1, Nat.mul_div_right _ hs, Nat.mul_div_right _ hs,
    Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]

end Cohorts

/-! ### Dynamic Feature Matrix (DFM) -/

section DynamicFeatureMatrix

variable {V E : Type*} [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]

/-- Unnormalized dynamic feature entry $\Delta_{ij}$: the average number of incoming edges received
by vertices in degree quantile group $V_j$ during cohort interval $(\tau_i, \tau_{i+1}]$. -/
def rawDegreeIncrement (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) (i : Fin s) (j : Fin r) : ℝ :=
  let _ := hr
  if (G.degreeQuantileGroup hr j).card = 0 then 0
  else ((G.degreeQuantileGroup hr j).card : ℝ)⁻¹ *
    ∑ v ∈ G.degreeQuantileGroup hr j,
      ((G.inDegreeAt (P.bounds (i.1 + 1)) v : ℝ) - (G.inDegreeAt (P.bounds i.1) v : ℝ))

/-- Unfolding identity for `DynamicNetwork.rawDegreeIncrement`. -/
lemma rawDegreeIncrement_def (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) (i : Fin s) (j : Fin r) :
    G.rawDegreeIncrement hr P i j =
      if (G.degreeQuantileGroup hr j).card = 0 then 0
      else ((G.degreeQuantileGroup hr j).card : ℝ)⁻¹ * ∑ v ∈ G.degreeQuantileGroup hr j,
        ((G.inDegreeAt (P.bounds (i.1 + 1)) v : ℝ) - (G.inDegreeAt (P.bounds i.1) v : ℝ)) := rfl

/-- Total unnormalized increment $\sum_{i, j} \Delta_{ij}$ across all cohorts and quantile groups.
-/
def totalDegreeIncrement (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) : ℝ := ∑ i : Fin s, ∑ j : Fin r, G.rawDegreeIncrement hr P i j

/-- Unfolding identity for `DynamicNetwork.totalDegreeIncrement`. -/
lemma totalDegreeIncrement_def (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) :
    G.totalDegreeIncrement hr P = ∑ i : Fin s, ∑ j : Fin r, G.rawDegreeIncrement hr P i j := rfl

/-- Normalized Dynamic Feature Matrix entry $D_{ij} = \Delta_{ij} / \sum_{i', j'} \Delta_{i' j'}$
(totalized to $0$ when the denominator vanishes). -/
def dynamicFeatureMatrix (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) (i : Fin s) (j : Fin r) : ℝ :=
  if G.totalDegreeIncrement hr P = 0 then 0
  else G.rawDegreeIncrement hr P i j / G.totalDegreeIncrement hr P

/-- Unfolding identity for `DynamicNetwork.dynamicFeatureMatrix`. -/
lemma dynamicFeatureMatrix_def (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) (i : Fin s) (j : Fin r) :
    G.dynamicFeatureMatrix hr P i j =
      if G.totalDegreeIncrement hr P = 0 then 0
      else G.rawDegreeIncrement hr P i j / G.totalDegreeIncrement hr P := rfl

/-- Every unnormalized degree increment $\Delta_{ij}$ is nonnegative. -/
theorem rawDegreeIncrement_nonneg (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) (i : Fin s) (j : Fin r) : 0 ≤ G.rawDegreeIncrement hr P i j := by
  rw [rawDegreeIncrement_def]
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun v _ ↦ ?_)
    have hmono : G.inDegreeAt (P.bounds i.1) v ≤ G.inDegreeAt (P.bounds (i.1 + 1)) v :=
      G.monotone_inDegreeAt v (P.mono (Nat.le_succ i.1))
    linarith [show (G.inDegreeAt (P.bounds i.1) v : ℝ) ≤ G.inDegreeAt (P.bounds (i.1 + 1)) v from
      Nat.cast_le.mpr hmono]

/-- The total unnormalized degree increment is nonnegative. -/
theorem totalDegreeIncrement_nonneg (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) : 0 ≤ G.totalDegreeIncrement hr P := by
  rw [totalDegreeIncrement_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ G.rawDegreeIncrement_nonneg hr P i j

/-- Every entry $D_{ij}$ of the Dynamic Feature Matrix is nonnegative. -/
theorem dynamicFeatureMatrix_nonneg (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) (i : Fin s) (j : Fin r) : 0 ≤ G.dynamicFeatureMatrix hr P i j := by
  rw [dynamicFeatureMatrix_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (G.rawDegreeIncrement_nonneg hr P i j) (G.totalDegreeIncrement_nonneg hr P)

/-- Summing $\Delta_{ij}$ over all cohorts $i$ yields the average terminal in-degree of vertices
in quantile group $V_j$ whenever $V_j$ is nonempty and $s > 0$. -/
theorem sum_rawDegreeIncrement_col (G : DynamicNetwork V E) {s r : ℕ} (hs : 0 < s) (hr : 0 < r)
    (P : CohortPartition G s) {j : Fin r} (hj : (G.degreeQuantileGroup hr j).Nonempty) :
    ∑ i : Fin s, G.rawDegreeIncrement hr P i j =
      ((G.degreeQuantileGroup hr j).card : ℝ)⁻¹ *
        ∑ v ∈ G.degreeQuantileGroup hr j, (G.inDegreeAt G.T v : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hcard_ne : (G.degreeQuantileGroup hr j).card ≠ 0 := Finset.card_ne_zero.mpr hj
  simp_rw [rawDegreeIncrement_def, ite_eq_right hcard_ne, ← Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (G.inDegreeAt (P.bounds (k + 1)) v : ℝ) - (G.inDegreeAt (P.bounds k) v : ℝ)) (m + 1),
    Finset.sum_range_sub (fun k ↦ (G.inDegreeAt (P.bounds k) v : ℝ)) (m + 1),
    P.end_eq, P.zero_eq, G.inDegreeAt_of_nonpos le_rfl v, Nat.cast_zero, sub_zero]

/-- Whenever the network contains at least one edge and $s > 0$, the total unnormalized degree
increment is strictly positive. -/
theorem totalDegreeIncrement_pos_of_nonempty_edge (G : DynamicNetwork V E) {s r : ℕ}
    (hs : 0 < s) (hr : 0 < r) (P : CohortPartition G s) [hE : Nonempty E] :
    0 < G.totalDegreeIncrement hr P := by
  obtain ⟨e⟩ := hE
  set v₀ : V := G.dst e
  have hv₀_mem : v₀ ∈ (Finset.univ : Finset (Fin r)).biUnion (G.degreeQuantileGroup hr) := by
    rw [G.biUnion_degreeQuantileGroup hr]; exact Finset.mem_univ v₀
  obtain ⟨j₀, _, hj₀_mem⟩ := Finset.mem_biUnion.mp hv₀_mem
  have hj₀_ne : (G.degreeQuantileGroup hr j₀).Nonempty := ⟨v₀, hj₀_mem⟩
  have hcol_pos : 0 < ∑ i : Fin s, G.rawDegreeIncrement hr P i j₀ := by
    rw [G.sum_rawDegreeIncrement_col hs hr P hj₀_ne]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hj₀_ne.card_pos)) ?_
    have hv₀_pos : (0 : ℝ) < G.inDegreeAt G.T v₀ := by
      rw [G.inDegreeAt_T_eq]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩)
    exact lt_of_lt_of_le hv₀_pos (Finset.single_le_sum (fun v _ ↦ Nat.cast_nonneg _) hj₀_mem)
  rw [totalDegreeIncrement_def, Finset.sum_comm]
  exact lt_of_lt_of_le hcol_pos (Finset.single_le_sum
    (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ G.rawDegreeIncrement_nonneg hr P i j)
    (Finset.mem_univ j₀))

/-- Unit-sum normalization of the Dynamic Feature Matrix: $\sum_{i, j} D_{ij} = 1$ whenever the
total degree increment is strictly positive. -/
theorem sum_dynamicFeatureMatrix_eq_one (G : DynamicNetwork V E) {s r : ℕ} (hr : 0 < r)
    (P : CohortPartition G s) (hpos : 0 < G.totalDegreeIncrement hr P) :
    ∑ i : Fin s, ∑ j : Fin r, G.dynamicFeatureMatrix hr P i j = 1 := by
  have hne : G.totalDegreeIncrement hr P ≠ 0 := ne_of_gt hpos
  simp_rw [dynamicFeatureMatrix_def, ite_eq_right hne, ← Finset.sum_div]
  rw [← totalDegreeIncrement_def, div_self hne]

/-- If at least a $1/r$ fraction of vertices have terminal in-degree $0$, then the lowest-degree
quantile column (index `r - 1`) vanishes identically in both $\Delta$ and $D$. -/
theorem last_col_eq_zero_of_zero_inDegree_fraction (G : DynamicNetwork V E) {s r : ℕ}
    (hr : 0 < r) (P : CohortPartition G s)
    (hfrac : (r : ℝ)⁻¹ ≤
      ((Finset.univ.filter (fun v ↦ G.inDegreeAt G.T v = 0)).card : ℝ) /
        (Fintype.card V : ℝ)) (i : Fin s) :
    G.rawDegreeIncrement hr P i ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 0 ∧
      G.dynamicFeatureMatrix hr P i ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 0 := by
  set jLast : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hzero : ∀ v ∈ G.degreeQuantileGroup hr jLast, G.inDegreeAt G.T v = 0 := by
    intro v hv; rw [mem_degreeQuantileGroup_iff] at hv
    have hsub : r - jLast.1 = 1 := by simp [jLast]; omega
    have hcdf_le : G.degreeCdf (G.inDegreeAt G.T v : ℝ) ≤ (r : ℝ)⁻¹ := by
      simpa [hsub, one_div] using hv.2
    by_contra hne
    set S₀ : Finset V := Finset.univ.filter (fun w ↦ G.inDegreeAt G.T w = 0)
    have hv_not_mem : v ∉ S₀ := by
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
    have hsub_set : insert v S₀ ⊆
        Finset.univ.filter (fun w ↦ (G.inDegreeAt G.T w : ℝ) ≤ (G.inDegreeAt G.T v : ℝ)) := by
      intro w hw; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ w, ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw₀
      · exact le_rfl
      · simp [(Finset.mem_filter.mp hw₀).2]
    have hcard_lt : (S₀.card : ℝ) < ((Finset.univ.filter
        (fun w ↦ (G.inDegreeAt G.T w : ℝ) ≤ (G.inDegreeAt G.T v : ℝ))).card : ℝ) :=
      Nat.cast_lt.mpr (lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_insert hv_not_mem))
        (Finset.card_le_card hsub_set))
    have hcdf_gt : (r : ℝ)⁻¹ < G.degreeCdf (G.inDegreeAt G.T v : ℝ) := by
      rw [degreeCdf_apply]
      exact lt_of_le_of_lt hfrac
        (div_lt_div_of_pos_right hcard_lt (Nat.cast_pos.mpr Fintype.card_pos))
    exact not_lt_of_ge hcdf_le hcdf_gt
  have hraw : G.rawDegreeIncrement hr P i jLast = 0 := by
    rw [rawDegreeIncrement_def]; split_ifs
    · rfl
    · suffices hsum : ∑ v ∈ G.degreeQuantileGroup hr jLast,
          ((G.inDegreeAt (P.bounds (i.1 + 1)) v : ℝ) - (G.inDegreeAt (P.bounds i.1) v : ℝ)) = 0 by
        rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv0 : G.inDegreeAt G.T v = 0 := hzero v hv
      have h1 : G.inDegreeAt (P.bounds i.1) v = 0 :=
        Nat.eq_zero_of_le_zero (hv0 ▸ G.monotone_inDegreeAt v (P.bounds_le (by omega)))
      have h2 : G.inDegreeAt (P.bounds (i.1 + 1)) v = 0 :=
        Nat.eq_zero_of_le_zero (hv0 ▸ G.monotone_inDegreeAt v (P.bounds_le (by omega)))
      simp [h1, h2]
  exact ⟨hraw, by simp [dynamicFeatureMatrix_def, hraw]⟩

end DynamicFeatureMatrix

end DynamicNetwork

/-! ### Ensemble Mean and Relative Difference Matrix -/

section RelativeDifference

/-- Ensemble mean $\bar{D}_{ij} = |M|^{-1} \sum_{m \in M} D_{ij}^{(m)}$ of a family of Dynamic
Feature Matrices indexed by `m : M`. -/
def meanDFM {M : Type*} [Fintype M] {s r : ℕ} (D : M → Fin s → Fin r → ℝ)
    (i : Fin s) (j : Fin r) : ℝ := ((Fintype.card M : ℝ))⁻¹ * ∑ m : M, D m i j

/-- Unfolding identity for `meanDFM`. -/
lemma meanDFM_def {M : Type*} [Fintype M] {s r : ℕ} (D : M → Fin s → Fin r → ℝ)
    (i : Fin s) (j : Fin r) :
    meanDFM D i j = ((Fintype.card M : ℝ))⁻¹ * ∑ m : M, D m i j := rfl

/-- Relative difference matrix entry $\delta_{ij}^{(m)} = (D_{ij}^{(m)} - \bar{D}_{ij}) /
\bar{D}_{ij}$ (totalized to $0$ when $\bar{D}_{ij} = 0$). -/
def relDiffDFM {M : Type*} [Fintype M] {s r : ℕ} (D : M → Fin s → Fin r → ℝ)
    (m : M) (i : Fin s) (j : Fin r) : ℝ :=
  if meanDFM D i j = 0 then 0 else (D m i j - meanDFM D i j) / meanDFM D i j

/-- Unfolding identity for `relDiffDFM`. -/
lemma relDiffDFM_def {M : Type*} [Fintype M] {s r : ℕ} (D : M → Fin s → Fin r → ℝ)
    (m : M) (i : Fin s) (j : Fin r) :
    relDiffDFM D m i j =
      if meanDFM D i j = 0 then 0 else (D m i j - meanDFM D i j) / meanDFM D i j := rfl

/-- For any fixed cell $(i, j)$ and nonempty ensemble $M$, the relative differences
$\delta_{ij}^{(m)}$ sum to $0$ across $m \in M$. -/
theorem sum_relDiffDFM_eq_zero {M : Type*} [Fintype M] [Nonempty M] {s r : ℕ}
    (D : M → Fin s → Fin r → ℝ) (i : Fin s) (j : Fin r) :
    ∑ m : M, relDiffDFM D m i j = 0 := by
  by_cases hmean : meanDFM D i j = 0
  · simp [relDiffDFM_def, hmean]
  · simp_rw [relDiffDFM_def, ite_eq_right hmean, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmul : (Fintype.card M : ℝ) * meanDFM D i j = ∑ m : M, D m i j := by
      rw [meanDFM_def, mul_inv_cancel_left₀ hcard_ne]
    rw [hmul, sub_self, zero_div]

/-- When all feature entries in cell $(i, j)$ are nonnegative, every relative difference satisfies
$\delta_{ij}^{(m)} \ge -1$. -/
theorem neg_one_le_relDiffDFM {M : Type*} [Fintype M] {s r : ℕ}
    (D : M → Fin s → Fin r → ℝ) {i : Fin s} {j : Fin r}
    (hnonneg : ∀ m', 0 ≤ D m' i j) (m : M) : -1 ≤ relDiffDFM D m i j := by
  rw [relDiffDFM_def]; split_ifs with hmean
  · norm_num
  · have hmean_nonneg : 0 ≤ meanDFM D i j :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun m' _ ↦ hnonneg m')
    have hmean_pos : 0 < meanDFM D i j := lt_of_le_of_ne hmean_nonneg (Ne.symm hmean)
    rw [le_div_iff₀ hmean_pos, neg_one_mul]; linarith [hnonneg m]

/-- When the ensemble mean $\bar{D}_{ij}$ is strictly positive, the relative difference attains
its minimum $-1$ if and only if $D_{ij}^{(m)} = 0$. -/
theorem relDiffDFM_eq_neg_one_iff {M : Type*} [Fintype M] {s r : ℕ}
    (D : M → Fin s → Fin r → ℝ) {m : M} {i : Fin s} {j : Fin r} (hmean : 0 < meanDFM D i j) :
    relDiffDFM D m i j = -1 ↔ D m i j = 0 := by
  have hmean_ne : meanDFM D i j ≠ 0 := ne_of_gt hmean
  rw [relDiffDFM_def, ite_eq_right hmean_ne, div_eq_iff hmean_ne, neg_one_mul]
  constructor <;> intro h <;> linarith

end RelativeDifference

end Papers.arxiv_2404_00793
