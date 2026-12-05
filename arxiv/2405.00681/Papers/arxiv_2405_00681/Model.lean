module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc N. M. Hoang, Vu Tuan Truong, Hung Duy
   Le, Long Bao Le, "Delay and Overhead Efficient Transmission Scheduling for Federated Learning
   in UAV Swarms", arXiv:2405.00681 (v1), https://arxiv.org/abs/2405.00681v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Federated Learning System Model, Root Selection, and Delay/Overhead Bounds

This module formalizes Section II and Sections III-A through III-B of Duc N. M. Hoang, Vu Tuan
Truong, Hung Duy Le, and Long Bao Le, *"Delay and Overhead Efficient Transmission Scheduling for
Federated Learning in UAV Swarms"* (`arXiv:2405.00681v1`):

1. **Federated Learning in UAV Swarms (Section II-A)**:
   - Local dataset weight coefficients $\lambda_v = |\mathcal{D}_v| / \sum_{u \in \mathcal{V}}
     |\mathcal{D}_u|$ (`weightCoeff`, `datasetWeightCoeff`) and their simplex properties
     ($\lambda_v \ge 0$ and $\sum_{v \in \mathcal{V}} \lambda_v = 1$).
   - The global federated objective function (`\label{eq:glob_obj_func}`, Eq. (1))
     $F(\mathbf{w}) = \sum_{v \in \mathcal{V}} \lambda_v F_v(\mathbf{w})$ (`globalObjective`)
     and convexity/minimization properties.
   - The global model parameter aggregation rule (`\label{eq:weight_update}`, Eq. (2))
     $\mathbf{w}^{(r)} = \sum_{v \in \mathcal{V}} \lambda_v \mathbf{w}^{(r)}_v$
     (`globalModelUpdate`).
2. **Root Node Selection and Associated Delay (Section III-A)**:
   - Node eccentricity $\epsilon(v) = \max_{u \in \mathcal{V}} d(v, u)$ (`nodeEccentricity`,
     backed directly by Mathlib's `SimpleGraph.eccent`) and minimum graph eccentricity
     $\epsilon(\mathcal{G}) = \min_{v \in \mathcal{V}} \epsilon(v)$ (`graphEccentricity`, backed
     directly by Mathlib's `SimpleGraph.radius`).
   - Optimal root selection $v_c \in \arg\min_{v \in \mathcal{V}} \epsilon(v)$, anchored to
     Mathlib's canonical graph center `v_c ∈ G.center` (`selectRootNode`,
     `selectRootNode_mem_center`), together with the transmission delay
     $T_{\mathsf{trans}}(u) = \epsilon(u)\Delta t$ (`transmissionTime`) and minimum delay
     $T^* = \epsilon(\mathcal{G})\Delta t$ (`minTransmissionTime`).
3. **Communication Overhead Analysis (Section II-D, Section III-B, and Section IV-C)**:
   - Minimum transmitted message count $N^* = |\mathcal{V}| - 1$ (`minTransmittedMessages`),
     tight lower bound $\sum_{v \in \mathcal{V}} c(v) \ge |\mathcal{V}| - 1$ when every non-root
     UAV transmits at least once, and comparison with independent shortest-path unicast
     (`spfTransmissions`, proving $N^* \le \sum_{v \in \mathcal{V}} d(v, v_c)$ with strict
     inequality whenever $\epsilon(v_c) \ge 2$).

## Main declarations

- `Papers.arxiv_2405_00681.weightCoeff`
- `Papers.arxiv_2405_00681.datasetWeightCoeff`
- `Papers.arxiv_2405_00681.sum_weightCoeff`
- `Papers.arxiv_2405_00681.globalObjective`
- `Papers.arxiv_2405_00681.globalModelUpdate`
- `Papers.arxiv_2405_00681.nodeEccentricity`
- `Papers.arxiv_2405_00681.graphEccentricity`
- `Papers.arxiv_2405_00681.selectRootNode`
- `Papers.arxiv_2405_00681.transmissionTime`
- `Papers.arxiv_2405_00681.minTransmissionTime`
- `Papers.arxiv_2405_00681.minTransmittedMessages`
- `Papers.arxiv_2405_00681.minTransmittedMessages_le_sum`
- `Papers.arxiv_2405_00681.sum_eq_minTransmittedMessages_iff`
- `Papers.arxiv_2405_00681.spfTransmissions`
- `Papers.arxiv_2405_00681.minTransmittedMessages_lt_spfTransmissions`

## Source correspondence

- Section II-A (`main.tex`, lines 211–221):
  - Weight coefficients $\lambda_v = |\mathcal{D}_v| / \sum_{u \in \mathcal{V}} |\mathcal{D}_u|$:
    `weightCoeff`, `datasetWeightCoeff`, `weightCoeff_nonneg`, `sum_weightCoeff`.
  - Equation (1) (`\label{eq:glob_obj_func}`, lines 213–216): `globalObjective`,
    `convexOn_globalObjective`, `isMinOn_globalObjective_of_forall`.
  - Equation (2) (`\label{eq:weight_update}`, lines 218–220): `globalModelUpdate`,
    `globalModelUpdate_const`, `globalModelUpdate_ones`.
- Section III-A (`main.tex`, lines 306–319):
  - Node eccentricity $\epsilon(v) \triangleq \max_{u \in \mathcal{V}} d(v, u)$ (line 308):
    `nodeEccentricity`, `nodeEccentricity_coe_eq_eccent`, `nodeEccentricity_eq_sup`.
  - Minimum graph eccentricity $\epsilon(\mathcal{G}) \triangleq \min_{v \in \mathcal{V}}
    \max_{u \in \mathcal{V}} d(u, v)$ (line 311): `graphEccentricity`,
    `graphEccentricity_coe_eq_radius`, `graphEccentricity_eq_inf'`.
  - Root selection $v_c \in \arg\min_{v \in \mathcal{V}} \epsilon(v)$ (`v_c ∈ G.center`) and
    delay $T^* = \epsilon(\mathcal{G})\Delta t = \epsilon(v_c)\Delta t$ (lines 309–318):
    `mem_center_iff_forall_eccent_le`, `selectRootNode`, `transmissionTime`,
    `minTransmissionTime`, `transmissionTime_eq_minTransmissionTime_of_mem_center`,
    `transmissionTime_eq_minTransmissionTime_iff_mem_center`.
- Section II-D, Section III-B, and Section IV-C (`main.tex`,
  lines 261–267, 321–331, 488):
  - Minimum number of transmitted messages $N^* = |\mathcal{V}| - 1$ (line 326):
    `minTransmittedMessages`, `minTransmittedMessages_le_sum`,
    `sum_eq_minTransmittedMessages_iff`.
  - Shortest Path First (SPF) unicast overhead comparison: `spfTransmissions`,
    `minTransmittedMessages_le_spfTransmissions`, `minTransmittedMessages_lt_spfTransmissions`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00681

open SimpleGraph
open scoped BigOperators

/-! ### Section II-A: Federated Learning in UAV Swarms -/

section FederatedLearning

variable {V : Type*} [Fintype V]

/-- The federated learning weight coefficient $\lambda_v = |\mathcal{D}_v| /
\sum_{u \in \mathcal{V}} |\mathcal{D}_u|$ associated with UAV $v \in \mathcal{V}$ given local
sample counts `numSamples : V → ℕ` (Section II-A, line 217). -/
noncomputable def weightCoeff (numSamples : V → ℕ) (v : V) : ℝ :=
  (numSamples v : ℝ) / ∑ u : V, (numSamples u : ℝ)

theorem weightCoeff_def (numSamples : V → ℕ) (v : V) :
    weightCoeff numSamples v = (numSamples v : ℝ) / ∑ u : V, (numSamples u : ℝ) := rfl

/-- The federated learning weight coefficient $\lambda_v = |\mathcal{D}_v| /
\sum_{u \in \mathcal{V}} |\mathcal{D}_u|$ defined directly from finite local datasets
$\mathcal{D}_v$ on each UAV $v \in \mathcal{V}$ (Section II-A, lines 212–217). -/
noncomputable def datasetWeightCoeff {α : Type*} (D : V → Finset α) (v : V) : ℝ :=
  weightCoeff (fun u ↦ (D u).card) v

theorem datasetWeightCoeff_def {α : Type*} (D : V → Finset α) (v : V) :
    datasetWeightCoeff D v = ((D v).card : ℝ) / ∑ u : V, ((D u).card : ℝ) := rfl

/-- Every UAV weight coefficient $\lambda_v$ is nonnegative. -/
theorem weightCoeff_nonneg (numSamples : V → ℕ) (v : V) : 0 ≤ weightCoeff numSamples v := by
  rw [weightCoeff_def]
  exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- When the total number of samples across the swarm is positive, the weight coefficients
$\lambda_v$ sum to $1$: $\sum_{v \in \mathcal{V}} \lambda_v = 1$ (Section II-A, line 217). -/
theorem sum_weightCoeff {numSamples : V → ℕ} (hpos : 0 < ∑ u : V, numSamples u) :
    ∑ v : V, weightCoeff numSamples v = 1 := by
  simp only [weightCoeff_def, ← Finset.sum_div]
  have hcast : (∑ u : V, (numSamples u : ℝ)) ≠ 0 := by
    rw [← Nat.cast_sum]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  exact div_self hcast

/-- Every UAV weight coefficient satisfies $\lambda_v \le 1$. -/
theorem weightCoeff_le_one (numSamples : V → ℕ) (v : V) : weightCoeff numSamples v ≤ 1 := by
  rw [weightCoeff_def]
  by_cases hsum : (∑ u : V, (numSamples u : ℝ)) = 0
  · simp [hsum]
  · have hpos : 0 < ∑ u : V, (numSamples u : ℝ) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Ne.symm hsum)
    rw [div_le_one hpos]
    exact Finset.single_le_sum (fun u _ ↦ Nat.cast_nonneg (numSamples u)) (Finset.mem_univ v)

/-- When all UAVs collect the same positive number of data samples $c > 0$, the weight coefficient
is uniform: $\lambda_v = 1 / |\mathcal{V}|$. -/
theorem weightCoeff_const {c : ℕ} (hc : 0 < c) (v : V) :
    weightCoeff (fun _ : V ↦ c) v = 1 / (Fintype.card V : ℝ) := by
  have hne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [weightCoeff_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    div_mul_eq_div_div, div_self hne]

/-- The global federated learning objective function
$F(\mathbf{w}) \triangleq \sum_{v \in \mathcal{V}} \lambda_v F_v(\mathbf{w})$
(Section II-A, Eq. (1)). -/
def globalObjective {W : Type*} (weights : V → ℝ) (F : V → W → ℝ) (w : W) : ℝ :=
  ∑ v : V, weights v * F v w

theorem globalObjective_def {W : Type*} (weights : V → ℝ) (F : V → W → ℝ) (w : W) :
    globalObjective weights F w = ∑ v : V, weights v * F v w := rfl

@[simp]
theorem globalObjective_zero {W : Type*} (weights : V → ℝ) (w : W) :
    globalObjective weights (fun _ _ ↦ 0) w = 0 := by
  simp [globalObjective_def]

/-- If every local objective $F_v$ is convex on a convex set $s$ and the weights $\lambda_v$ are
nonnegative, then the global objective $F(\mathbf{w}) = \sum_{v \in \mathcal{V}} \lambda_v
F_v(\mathbf{w})$ is convex on $s$. -/
theorem convexOn_globalObjective {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {weights : V → ℝ} (hw : ∀ v : V, 0 ≤ weights v) {s : Set W} (hs : Convex ℝ s)
    {F : V → W → ℝ} (hF : ∀ v : V, ConvexOn ℝ s (F v)) :
    ConvexOn ℝ s (globalObjective weights F) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [globalObjective_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hFv : F v (a • x + b • y) ≤ a * F v x + b * F v y := (hF v).2 hx hy ha hb hab
  calc
    weights v * F v (a • x + b • y)
      ≤ weights v * (a * F v x + b * F v y) := mul_le_mul_of_nonneg_left hFv (hw v)
    _ = a * (weights v * F v x) + b * (weights v * F v y) := by
      rw [mul_add, mul_left_comm (weights v) a, mul_left_comm (weights v) b]

/-- If $\mathbf{w}^*$ minimizes every local objective $F_v$ on a domain $s$ and $\lambda_v \ge 0$
for all $v \in \mathcal{V}$, then $\mathbf{w}^*$ minimizes the global objective $F$ on $s$
(Section II-A, Eq. (1)). -/
theorem isMinOn_globalObjective_of_forall {W : Type*} {weights : V → ℝ}
    (hw : ∀ v : V, 0 ≤ weights v) {F : V → W → ℝ} {s : Set W} {w₀ : W}
    (hmin : ∀ v : V, IsMinOn (F v) s w₀) :
    IsMinOn (globalObjective weights F) s w₀ := by
  intro w hws
  change globalObjective weights F w₀ ≤ globalObjective weights F w
  simp only [globalObjective_def]
  exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hmin v hws) (hw v)

/-- The global model update at round $r$:
$\mathbf{w}^{(r)} = \sum_{v \in \mathcal{V}} \lambda_v \mathbf{w}^{(r)}_v$
(Section II-A, Eq. (2)). -/
def globalModelUpdate {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (weights : V → ℝ) (localUpdate : V → W) : W :=
  ∑ v : V, weights v • localUpdate v

theorem globalModelUpdate_def {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (weights : V → ℝ) (localUpdate : V → W) :
    globalModelUpdate weights localUpdate = ∑ v : V, weights v • localUpdate v := rfl

@[simp]
theorem globalModelUpdate_zero {W : Type*} [AddCommMonoid W] [Module ℝ W] (weights : V → ℝ) :
    globalModelUpdate weights (fun _ : V ↦ (0 : W)) = 0 := by
  simp [globalModelUpdate_def]

/-- When all UAVs have identical local model parameters $\mathbf{w}_0$ and the weights sum to $1$,
the global model update equals $\mathbf{w}_0$. -/
theorem globalModelUpdate_const {W : Type*} [AddCommMonoid W] [Module ℝ W]
    {weights : V → ℝ} (hsum : ∑ v : V, weights v = 1) (w₀ : W) :
    globalModelUpdate weights (fun _ : V ↦ w₀) = w₀ := by
  rw [globalModelUpdate_def]
  have hsmul : ∀ t : Finset V, ∑ v ∈ t, weights v • w₀ = (∑ v ∈ t, weights v) • w₀ := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons v t hvt ih => rw [Finset.sum_cons, Finset.sum_cons, add_smul, ih]
  rw [hsmul Finset.univ, hsum, one_smul]

/-- Under unit weights $\lambda_v = 1$ (Section II-D, line 263), the global model update reduces
to the unweighted sum $\sum_{v \in \mathcal{V}} \mathbf{w}_v$. -/
@[simp]
theorem globalModelUpdate_ones {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (localUpdate : V → W) :
    globalModelUpdate (fun _ : V ↦ (1 : ℝ)) localUpdate = ∑ v : V, localUpdate v := by
  simp [globalModelUpdate_def]

/-- Linearity of `globalModelUpdate` in the local model updates. -/
theorem globalModelUpdate_add {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (weights : V → ℝ) (u₁ u₂ : V → W) :
    globalModelUpdate weights (fun v ↦ u₁ v + u₂ v) =
      globalModelUpdate weights u₁ + globalModelUpdate weights u₂ := by
  simp [globalModelUpdate_def, smul_add, Finset.sum_add_distrib]

end FederatedLearning

/-! ### Section III-A: Root Node Selection and Associated Delay -/

section RootSelectionAndDelay

variable {V : Type*}

/-- Natural-number node eccentricity
$\epsilon(v) = (\mathrm{eccent}_{\mathcal{G}}(v)).\mathrm{toNat}$, backed directly by Mathlib's
`SimpleGraph.eccent` (Section III-A, line 308). On a finite connected graph $\mathcal{G}$, this
coincides with $\max_{u \in \mathcal{V}} d(v, u)$ (`nodeEccentricity_eq_sup`) and coerces back to
`G.eccent v` (`nodeEccentricity_coe_eq_eccent`). -/
noncomputable def nodeEccentricity (G : SimpleGraph V) (v : V) : ℕ :=
  (G.eccent v).toNat

theorem nodeEccentricity_def (G : SimpleGraph V) (v : V) :
    nodeEccentricity G v = (G.eccent v).toNat := rfl

/-- Natural-number minimum graph eccentricity $\epsilon(\mathcal{G}) =
(\mathrm{radius}(\mathcal{G})).\mathrm{toNat}$ backed directly by Mathlib's `SimpleGraph.radius`
(Section III-A, line 311). On a finite connected graph $\mathcal{G}$, this coincides with
$\min_{v \in \mathcal{V}} \epsilon(v)$ (`graphEccentricity_eq_inf'`) and coerces back to
`G.radius` (`graphEccentricity_coe_eq_radius`). -/
noncomputable def graphEccentricity (G : SimpleGraph V) : ℕ :=
  G.radius.toNat

theorem graphEccentricity_def (G : SimpleGraph V) :
    graphEccentricity G = G.radius.toNat := rfl

/-- A node $v_c \in \mathcal{V}$ belongs to Mathlib's canonical graph center `G.center` if and
only if it minimizes extended eccentricity across all nodes:
$v_c \in \arg\min_{v \in \mathcal{V}} \epsilon(v)$ (Section III-A, lines 309–310). -/
theorem mem_center_iff_forall_eccent_le (G : SimpleGraph V) (v_c : V) :
    v_c ∈ G.center ↔ ∀ v : V, G.eccent v_c ≤ G.eccent v := by
  rw [mem_center_iff]
  constructor
  · intro h v
    rw [h]
    exact radius_le_eccent
  · intro h
    refine le_antisymm ?_ radius_le_eccent
    rw [radius_eq_iInf_iSup_edist]
    refine le_iInf fun v ↦ ?_
    simpa [eccent_def] using h v

/-- Canonical choice of an optimal root UAV $v_c \in \mathrm{center}(\mathcal{G}) =
\arg\min_{v \in \mathcal{V}} \epsilon(v)$ (Section III-A, line 309). -/
noncomputable def selectRootNode [Nonempty V] (G : SimpleGraph V) : V :=
  G.center_nonempty.choose

/-- The selected root node `selectRootNode G` lies in `G.center`. -/
theorem selectRootNode_mem_center [Nonempty V] (G : SimpleGraph V) :
    selectRootNode G ∈ G.center :=
  G.center_nonempty.choose_spec

/-- The extended eccentricity of `selectRootNode G` equals `G.radius`. -/
@[simp]
theorem eccent_selectRootNode [Nonempty V] (G : SimpleGraph V) :
    G.eccent (selectRootNode G) = G.radius :=
  (mem_center_iff _).mp (selectRootNode_mem_center G)

/-- The natural-number eccentricity of `selectRootNode G` equals $\epsilon(\mathcal{G})$. -/
@[simp]
theorem nodeEccentricity_selectRootNode [Nonempty V] (G : SimpleGraph V) :
    nodeEccentricity G (selectRootNode G) = graphEccentricity G := by
  rw [nodeEccentricity_def, graphEccentricity_def, eccent_selectRootNode]

/-- On a finite connected graph, every node has finite eccentricity (`G.eccent v ≠ ⊤`). -/
theorem eccent_ne_top [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    G.eccent v ≠ ⊤ := by
  have : Nonempty V := ⟨v⟩
  have hdiam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  exact ne_top_of_le_ne_top hdiam eccent_le_ediam

/-- On a finite connected graph, `G.radius ≠ ⊤`. -/
theorem radius_ne_top [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.radius ≠ ⊤ := by
  have : Nonempty V := hG.nonempty
  exact radius_ne_top_iff.mpr hG

/-- On a finite connected graph, the natural-number node eccentricity $\epsilon(v)$ coerces in
$\mathbb{N}_\infty$ back to Mathlib's `SimpleGraph.eccent G v`. -/
theorem nodeEccentricity_coe_eq_eccent [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    (nodeEccentricity G v : ℕ∞) = G.eccent v :=
  ENat.natCast_toNat (eccent_ne_top hG v)

/-- On a finite connected graph, the minimum graph eccentricity $\epsilon(\mathcal{G})$ coerces in
$\mathbb{N}_\infty$ back to Mathlib's `SimpleGraph.radius G`. -/
theorem graphEccentricity_coe_eq_radius [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    (graphEccentricity G : ℕ∞) = G.radius :=
  ENat.natCast_toNat (radius_ne_top hG)

/-- On a finite connected graph, the hop distance from $v$ to any node $u \in \mathcal{V}$ is at
most $\epsilon(v)$. -/
theorem dist_le_nodeEccentricity [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v u : V) :
    G.dist v u ≤ nodeEccentricity G v := by
  rw [← Nat.cast_le (α := ℕ∞), nodeEccentricity_coe_eq_eccent hG v, (hG v u).coe_dist_eq_edist]
  exact edist_le_eccent

/-- On a finite connected graph, symmetric distance bound $d(u, v) \le \epsilon(v)$. -/
theorem dist_le_nodeEccentricity_left [Finite V] {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    G.dist u v ≤ nodeEccentricity G v := by
  rw [dist_comm]
  exact dist_le_nodeEccentricity hG v u

/-- Upper-bound characterization of node eccentricity on a finite connected graph:
$\epsilon(v) \le k$ iff $d(v, u) \le k$ for all $u \in \mathcal{V}$. -/
theorem nodeEccentricity_le_iff [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) (k : ℕ) :
    nodeEccentricity G v ≤ k ↔ ∀ u : V, G.dist v u ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), nodeEccentricity_coe_eq_eccent hG v, eccent_le_iff]
  refine forall_congr' fun u ↦ ?_
  rw [← (hG v u).coe_dist_eq_edist, Nat.cast_le]

/-- For every node $v$ in a finite connected graph, there exists a furthest node $u \in \mathcal{V}$
attaining $d(v, u) = \epsilon(v)$. -/
theorem exists_dist_eq_nodeEccentricity [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    ∃ u : V, G.dist v u = nodeEccentricity G v := by
  obtain ⟨u, hu⟩ := G.exists_edist_eq_eccent_of_finite v
  refine ⟨u, ?_⟩
  rw [← Nat.cast_inj (R := ℕ∞), (hG v u).coe_dist_eq_edist, nodeEccentricity_coe_eq_eccent hG v]
  exact hu

/-- On a finite connected graph, `nodeEccentricity G v` equals the finite maximum
$\max_{u \in \mathcal{V}} d(v, u)$ (Section III-A, line 308). -/
theorem nodeEccentricity_eq_sup [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    nodeEccentricity G v = Finset.univ.sup (fun u ↦ G.dist v u) := by
  apply le_antisymm
  · obtain ⟨u, hu⟩ := exists_dist_eq_nodeEccentricity hG v
    rw [← hu]
    exact Finset.le_sup (f := fun w ↦ G.dist v w) (Finset.mem_univ u)
  · exact Finset.sup_le fun u _ ↦ dist_le_nodeEccentricity hG v u

/-- On a finite connected graph, $\epsilon(v) = 0$ if and only if $\mathcal{V}$ is a
subsingleton. -/
theorem nodeEccentricity_eq_zero_iff [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    nodeEccentricity G v = 0 ↔ Subsingleton V := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_zero, nodeEccentricity_coe_eq_eccent hG v,
    eccent_eq_zero_iff]

/-- On a finite connected graph, the minimum graph eccentricity $\epsilon(\mathcal{G})$ is at most
$\epsilon(v)$ for every node $v \in \mathcal{V}$. -/
theorem graphEccentricity_le_nodeEccentricity [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) :
    graphEccentricity G ≤ nodeEccentricity G v := by
  rw [← Nat.cast_le (α := ℕ∞), graphEccentricity_coe_eq_radius hG,
    nodeEccentricity_coe_eq_eccent hG v]
  exact radius_le_eccent

/-- Lower-bound characterization of minimum graph eccentricity on a finite connected graph:
$k \le \epsilon(\mathcal{G})$ iff $k \le \epsilon(v)$ for all $v \in \mathcal{V}$. -/
theorem le_graphEccentricity_iff [Finite V] {G : SimpleGraph V} (hG : G.Connected) (k : ℕ) :
    k ≤ graphEccentricity G ↔ ∀ v : V, k ≤ nodeEccentricity G v := by
  rw [← Nat.cast_le (α := ℕ∞), graphEccentricity_coe_eq_radius hG, radius_eq_iInf_iSup_edist,
    le_iInf_iff]
  refine forall_congr' fun v ↦ ?_
  change (k : ℕ∞) ≤ G.eccent v ↔ k ≤ nodeEccentricity G v
  rw [← nodeEccentricity_coe_eq_eccent hG v, Nat.cast_le]

/-- On a finite connected graph, `graphEccentricity G` equals the finite minimum
$\min_{v \in \mathcal{V}} \epsilon(v)$ (Section III-A, line 311). -/
theorem graphEccentricity_eq_inf' [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    have : Nonempty V := hG.nonempty
    graphEccentricity G = Finset.univ.inf' Finset.univ_nonempty (nodeEccentricity G) := by
  have : Nonempty V := hG.nonempty
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun v _ ↦ graphEccentricity_le_nodeEccentricity hG v
  · rw [← nodeEccentricity_selectRootNode G]
    exact Finset.inf'_le (nodeEccentricity G) (Finset.mem_univ (selectRootNode G))

/-- On a finite connected graph, $v_c \in \mathrm{center}(\mathcal{G})$ if and only if
$\epsilon(v_c) = \epsilon(\mathcal{G})$ (Section III-A, lines 309–317). -/
theorem mem_center_iff_nodeEccentricity_eq [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (v_c : V) :
    v_c ∈ G.center ↔ nodeEccentricity G v_c = graphEccentricity G := by
  rw [mem_center_iff, ← nodeEccentricity_coe_eq_eccent hG v_c,
    ← graphEccentricity_coe_eq_radius hG, Nat.cast_inj]

/-- On a finite connected graph, $v_c \in \mathrm{center}(\mathcal{G})$ if and only if
$\epsilon(v_c) \le \epsilon(v)$ for all $v \in \mathcal{V}$ (Section III-A, lines 309–310). -/
theorem mem_center_iff_forall_nodeEccentricity_le [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (v_c : V) :
    v_c ∈ G.center ↔ ∀ v : V, nodeEccentricity G v_c ≤ nodeEccentricity G v := by
  rw [mem_center_iff_nodeEccentricity_eq hG v_c]
  constructor
  · intro h v
    rw [h]
    exact graphEccentricity_le_nodeEccentricity hG v
  · intro h
    exact le_antisymm ((le_graphEccentricity_iff hG _).mpr h)
      (graphEccentricity_le_nodeEccentricity hG v_c)

/-- On a finite connected graph with optimal root $v_c \in \mathrm{center}(\mathcal{G})$, every
vertex $v \in \mathcal{V}$ has hop distance $d(v, v_c) \le \epsilon(\mathcal{G})$. -/
theorem dist_le_graphEccentricity_of_mem_center [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {v_c : V} (hv_c : v_c ∈ G.center) (v : V) :
    G.dist v v_c ≤ graphEccentricity G := by
  rw [← (mem_center_iff_nodeEccentricity_eq hG v_c).mp hv_c]
  exact dist_le_nodeEccentricity_left hG v v_c

/-- The transmission delay $T_{\mathsf{trans}}(u) = \max_{w \in \mathcal{V}} d(u, w)\Delta t =
\epsilon(u)\Delta t$ required for a candidate root node $u \in \mathcal{V}$ to receive local
updates from the furthest UAV in the swarm (Section III-A, line 315). -/
noncomputable def transmissionTime (G : SimpleGraph V) (u : V) (Δt : ℝ) : ℝ :=
  (nodeEccentricity G u : ℝ) * Δt

theorem transmissionTime_def (G : SimpleGraph V) (u : V) (Δt : ℝ) :
    transmissionTime G u Δt = (nodeEccentricity G u : ℝ) * Δt := rfl

/-- The minimum achievable transmission delay
$T^* \triangleq \epsilon(\mathcal{G})\Delta t$ across all root node choices in $\mathcal{G}$
(Section III-A, line 317). -/
noncomputable def minTransmissionTime (G : SimpleGraph V) (Δt : ℝ) : ℝ :=
  (graphEccentricity G : ℝ) * Δt

theorem minTransmissionTime_def (G : SimpleGraph V) (Δt : ℝ) :
    minTransmissionTime G Δt = (graphEccentricity G : ℝ) * Δt := rfl

/-- On a finite connected graph, for any root node $u \in \mathcal{V}$ and time-slot duration
$\Delta t \ge 0$, the transmission time $T_{\mathsf{trans}}(u)$ is at least
$T^* = \epsilon(\mathcal{G})\Delta t$ (Section III-A, lines 315–317). -/
theorem minTransmissionTime_le_transmissionTime [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (u : V) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    minTransmissionTime G Δt ≤ transmissionTime G u Δt :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (graphEccentricity_le_nodeEccentricity hG u)) hΔt

/-- An optimal root node $v_c \in \mathrm{center}(\mathcal{G})$ achieves the minimum transmission
delay: $T_{\mathsf{trans}}(v_c) = \epsilon(v_c)\Delta t = \epsilon(\mathcal{G})\Delta t = T^*$
(Section III-A, line 317). -/
theorem transmissionTime_eq_minTransmissionTime_of_mem_center {G : SimpleGraph V} {v_c : V}
    (hv_c : v_c ∈ G.center) (Δt : ℝ) :
    transmissionTime G v_c Δt = minTransmissionTime G Δt := by
  rw [transmissionTime_def, minTransmissionTime_def, nodeEccentricity_def, graphEccentricity_def,
    (mem_center_iff _).mp hv_c]

/-- On a finite connected graph with $\Delta t > 0$, a candidate root $v_c \in \mathcal{V}$ achieves
the minimum transmission time $T^*$ if and only if $v_c \in \mathrm{center}(\mathcal{G})$
(Section III-A, lines 316–318). -/
theorem transmissionTime_eq_minTransmissionTime_iff_mem_center [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (v_c : V) {Δt : ℝ} (hΔt : 0 < Δt) :
    transmissionTime G v_c Δt = minTransmissionTime G Δt ↔ v_c ∈ G.center := by
  rw [transmissionTime_def, minTransmissionTime_def, mul_eq_mul_right_iff,
    or_iff_left hΔt.ne', Nat.cast_inj, ← mem_center_iff_nodeEccentricity_eq hG v_c]

end RootSelectionAndDelay

/-! ### Section III-B: Communication Overhead Analysis -/

section CommunicationOverhead

/-- The minimum number of transmitted messages $N^* \triangleq |\mathcal{V}| - 1$ required for
all non-root UAVs to deliver their local updates to the root UAV $v_c$
(Section III-B, line 326). -/
def minTransmittedMessages (V : Type*) [Fintype V] : ℕ :=
  Fintype.card V - 1

theorem minTransmittedMessages_def (V : Type*) [Fintype V] :
    minTransmittedMessages V = Fintype.card V - 1 := rfl

variable {V : Type*} [Fintype V]

/-- If every non-root UAV $v \neq v_c$ transmits at least one message to a direct neighbor during
model aggregation, then the total number of transmitted messages is at least
$N^* = |\mathcal{V}| - 1$ (Section III-B, lines 324–326). -/
theorem minTransmittedMessages_le_sum (v_c : V) {txCount : V → ℕ}
    (htx : ∀ v : V, v ≠ v_c → 1 ≤ txCount v) :
    minTransmittedMessages V ≤ ∑ v : V, txCount v := by
  classical
  rw [minTransmittedMessages_def, ← Finset.card_univ,
    ← Finset.card_erase_of_mem (Finset.mem_univ v_c)]
  calc
    (Finset.univ.erase v_c).card = ∑ _v ∈ Finset.univ.erase v_c, 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ.erase v_c, txCount v :=
      Finset.sum_le_sum fun v hv ↦ htx v (Finset.ne_of_mem_erase hv)
    _ ≤ ∑ v : V, txCount v :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Under the condition that every non-root UAV $v \neq v_c$ transmits at least once, the total
number of transmitted messages achieves the minimum $N^* = |\mathcal{V}| - 1$ if and only if the
root UAV $v_c$ transmits zero messages and every non-root UAV $v \neq v_c$ transmits exactly once
(Section III-B, lines 325–326). -/
theorem sum_eq_minTransmittedMessages_iff (v_c : V) {txCount : V → ℕ}
    (htx : ∀ v : V, v ≠ v_c → 1 ≤ txCount v) :
    ∑ v : V, txCount v = minTransmittedMessages V ↔
      txCount v_c = 0 ∧ ∀ v : V, v ≠ v_c → txCount v = 1 := by
  classical
  have hsplit :
      ∑ v : V, txCount v = txCount v_c + ∑ v ∈ Finset.univ.erase v_c, txCount v := by
    rw [← Finset.add_sum_erase Finset.univ txCount (Finset.mem_univ v_c)]
  have hcard :
      minTransmittedMessages V = ∑ _v ∈ Finset.univ.erase v_c, 1 := by
    rw [minTransmittedMessages_def, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ v_c), Finset.card_univ]
  have hle :
      ∑ _v ∈ Finset.univ.erase v_c, 1 ≤ ∑ v ∈ Finset.univ.erase v_c, txCount v :=
    Finset.sum_le_sum fun v hv ↦ htx v (Finset.ne_of_mem_erase hv)
  constructor
  · intro heq
    rw [hsplit, hcard] at heq
    have hvc : txCount v_c = 0 := by omega
    have hsum_eq :
        ∑ v ∈ Finset.univ.erase v_c, txCount v = ∑ _v ∈ Finset.univ.erase v_c, 1 := by omega
    refine ⟨hvc, fun v hv ↦ ?_⟩
    have hmem : v ∈ Finset.univ.erase v_c := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
    exact ((Finset.sum_eq_sum_iff_of_le fun u hu ↦
      htx u (Finset.ne_of_mem_erase hu)).mp hsum_eq.symm v hmem).symm
  · rintro ⟨hvc, hones⟩
    rw [hsplit, hvc, zero_add, hcard]
    exact Finset.sum_congr rfl fun v hv ↦ hones v (Finset.ne_of_mem_erase hv)

/-- Total message count $\sum_{v \in \mathcal{V}} d(v, v_c)$ under independent Shortest Path First
(SPF) unicast delivery to the root UAV $v_c$ (Section II-D, lines 262–266, and Section IV-C,
line 488). -/
noncomputable def spfTransmissions (G : SimpleGraph V) (v_c : V) : ℕ :=
  ∑ v : V, G.dist v v_c

theorem spfTransmissions_def (G : SimpleGraph V) (v_c : V) :
    spfTransmissions G v_c = ∑ v : V, G.dist v v_c := rfl

/-- On any finite connected graph, the minimum transmission count $N^* = |\mathcal{V}| - 1$ is at
most the independent Shortest Path First (SPF) unicast count $\sum_{v \in \mathcal{V}} d(v, v_c)$
(Section II-D & Section III-B). -/
theorem minTransmittedMessages_le_spfTransmissions {G : SimpleGraph V} (hG : G.Connected)
    (v_c : V) :
    minTransmittedMessages V ≤ spfTransmissions G v_c :=
  minTransmittedMessages_le_sum v_c fun _ hv ↦ hG.pos_dist_of_ne hv

/-- Whenever the swarm is genuinely multi-hop from $v_c$ ($\epsilon(v_c) \ge 2$), $N^*$ is strictly
smaller than the SPF unicast transmission count $\sum_{v \in \mathcal{V}} d(v, v_c)$
(Section II-D, lines 264–267, and Section III-B, lines 328–330). -/
theorem minTransmittedMessages_lt_spfTransmissions {G : SimpleGraph V} (hG : G.Connected)
    {v_c : V} (h2 : 2 ≤ nodeEccentricity G v_c) :
    minTransmittedMessages V < spfTransmissions G v_c := by
  have hle := minTransmittedMessages_le_spfTransmissions hG v_c
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hall := (sum_eq_minTransmittedMessages_iff v_c
    (fun _ hv ↦ hG.pos_dist_of_ne hv)).mp heq.symm |>.2
  obtain ⟨u, hu⟩ := exists_dist_eq_nodeEccentricity hG v_c
  have hne : u ≠ v_c := by
    rintro rfl
    rw [dist_self] at hu
    omega
  have h1 := hall u hne
  rw [dist_comm] at hu
  omega

end CommunicationOverhead

end Papers.arxiv_2405_00681
