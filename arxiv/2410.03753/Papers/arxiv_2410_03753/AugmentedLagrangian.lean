module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jushan Chen, "A Brief Tutorial on Consensus
   ADMM for Distributed Optimization with Applications in Robotics", arXiv:2410.03753,
   https://arxiv.org/abs/2410.03753. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.PrimalDual.DualDecomposition.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Consensus Optimization Formulation, Augmented Lagrangian, and ADMM Operators

Formalization under standard Lean axioms of Sections II and III-A/III-B of Jushan Chen,
*A Brief Tutorial on Consensus ADMM for Distributed Optimization with Applications in Robotics*
(`arXiv:2410.03753v1`), covering:

1. **Distributed consensus optimization**: global separable objective `distributedObjective`,
   edge-wise `consensusFeasibleSet`, connected-graph equivalence with constant assignments, and
   exact reduction to minimizing `∑ i, g i w` over `Set.univ` (together with a disconnected
   two-vertex sharpness witness).
2. **Augmented Lagrangian and algebraic derivation**: global and local augmented Lagrangians
   `globalAugLagrangian` and `localAugLagrangian`, neighbor-only dependence, consensus reduction,
   linear-term expansion and rearrangement `localAugLagrangianReduced`, quadratic penalty expansion,
   corrected quadratic grouping `localAugLagrangianGroupedQuad`, first-order gradient operator
   `localAugLagrangianGrad`, and convex first-order optimality on `Set.univ`.
3. **Core Consensus ADMM operators**: neighbor midpoint `neighborMidpoint`, primal subproblem
   objective `consensusPrimalObj` and minimizer predicate `IsConsensusPrimalUpdate`, and dual
   ascent update `consensusDualUpdate`.

## Main declarations

- `Papers.arxiv_2410_03753.distributedObjective`,
  `Papers.arxiv_2410_03753.consensusFeasibleSet`,
  `Papers.arxiv_2410_03753.mem_consensusFeasibleSet_iff_adj`,
  `Papers.arxiv_2410_03753.mem_consensusFeasibleSet_iff_const_of_connected`,
  `Papers.arxiv_2410_03753.isMinOn_distributedObjective_consensusFeasibleSet_const_iff`,
  `Papers.arxiv_2410_03753.isMinOn_univ_sum_of_isMinOn_consensusFeasibleSet`,
  `Papers.arxiv_2410_03753.exists_consensusFeasible_not_const_fin2_bot`.
- `Papers.arxiv_2410_03753.localAugLagrangian`,
  `Papers.arxiv_2410_03753.localAugLagrangian_congr_neighbors`,
  `Papers.arxiv_2410_03753.globalAugLagrangian`,
  `Papers.arxiv_2410_03753.globalAugLagrangian_eq_sum_localAugLagrangian`,
  `Papers.arxiv_2410_03753.globalAugLagrangian_of_mem_consensusFeasibleSet`,
  `Papers.arxiv_2410_03753.localAugLagrangian_of_neighbor_eq`.
- `Papers.arxiv_2410_03753.localAugLagrangian_eq_expanded`,
  `Papers.arxiv_2410_03753.localAugLagrangian_eq_rearranged`,
  `Papers.arxiv_2410_03753.localAugLagrangianReduced`,
  `Papers.arxiv_2410_03753.isMinOn_localAugLagrangian_iff_reduced`,
  `Papers.arxiv_2410_03753.neighborPenaltySum_eq_expanded`,
  `Papers.arxiv_2410_03753.localAugLagrangianGroupedQuad`,
  `Papers.arxiv_2410_03753.localAugLagrangian_eq_groupedQuad_add_const`,
  `Papers.arxiv_2410_03753.isMinOn_localAugLagrangian_iff_groupedQuad`,
  `Papers.arxiv_2410_03753.paperEq7SimplifiedLagrangian`,
  `Papers.arxiv_2410_03753.pathGraph3`, `Papers.arxiv_2410_03753.pathGraph3_connected`,
  `Papers.arxiv_2410_03753.erratum_eq7_missing_degree_counterexample`.
- `Papers.arxiv_2410_03753.localAugLagrangianGrad`,
  `Papers.arxiv_2410_03753.hasGradientAt_localAugLagrangian`,
  `Papers.arxiv_2410_03753.isMinOn_univ_localAugLagrangian_iff_grad_eq_zero`.
- `Papers.arxiv_2410_03753.neighborMidpoint`,
  `Papers.arxiv_2410_03753.consensusPrimalObj`,
  `Papers.arxiv_2410_03753.IsConsensusPrimalUpdate`,
  `Papers.arxiv_2410_03753.consensusDualUpdate`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.03753v1`):

- Section II (Eq. (1)):
  `distributedObjective`, `consensusFeasibleSet`, and the connected-graph consensus equivalence.
- Section III-A (Eqs. (2)–(7) and the stationarity condition on line 98):
  - Eq. (2): `globalAugLagrangian`, `globalAugLagrangian_eq_sum_localAugLagrangian`.
  - Eq. (3): `localAugLagrangian`.
  - Eq. (4): `localAugLagrangian_eq_expanded`.
  - Eq. (5) and line 87 argmin invariance:
    `localAugLagrangian_eq_rearranged`, `localAugLagrangianReduced`,
    `isMinOn_localAugLagrangian_iff_reduced`.
  - Eq. (6): `neighborPenaltySum_eq_expanded`.
  - Eq. (7) (repaired quadratic grouping): `localAugLagrangianGroupedQuad`,
    `localAugLagrangian_eq_groupedQuad_add_const`, `isMinOn_localAugLagrangian_iff_groupedQuad`.
  - Line 98 stationarity: `localAugLagrangianGrad`, `hasGradientAt_localAugLagrangian`,
    `isMinOn_univ_localAugLagrangian_iff_grad_eq_zero`.
- Section III-B (Eqs. (9)–(10)):
  `neighborMidpoint`, `consensusPrimalObj`, `IsConsensusPrimalUpdate`, `consensusDualUpdate`.
-/

@[expose] public section

namespace Papers.arxiv_2410_03753

open scoped InnerProductSpace

/-! ### 1. Distributed Consensus Optimization -/

section DistributedConsensus

variable {ι H : Type*}

/-- Separable distributed objective `\sum_i g_i(\theta_i)` across all agents. -/
def distributedObjective [Fintype ι] (g : ι → H → ℝ) (θ : ι → H) : ℝ :=
  ∑ i, g i (θ i)

lemma distributedObjective_def [Fintype ι] (g : ι → H → ℝ) (θ : ι → H) :
    distributedObjective g θ = ∑ i, g i (θ i) := rfl

@[simp, grind =]
lemma distributedObjective_apply [Fintype ι] (g : ι → H → ℝ) (θ : ι → H) :
    distributedObjective g θ = ∑ i, g i (θ i) := rfl

/-- Consensus feasible set: assignments `\theta : \iota \to H` satisfying `\theta_i = \theta_j`
across every edge `j \in \mathcal{N}_i` of the communication graph `G`. -/
def consensusFeasibleSet (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] : Set (ι → H) :=
  {θ | ∀ i, ∀ j ∈ G.neighborFinset i, θ i = θ j}

lemma consensusFeasibleSet_def (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] :
    consensusFeasibleSet (H := H) G = {θ | ∀ i, ∀ j ∈ G.neighborFinset i, θ i = θ j} := rfl

@[simp, grind =]
lemma mem_consensusFeasibleSet_iff {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {θ : ι → H} :
    θ ∈ consensusFeasibleSet G ↔ ∀ i, ∀ j ∈ G.neighborFinset i, θ i = θ j := Iff.rfl

/-- Membership in `consensusFeasibleSet G` expressed directly via graph adjacency. -/
theorem mem_consensusFeasibleSet_iff_adj {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {θ : ι → H} :
    θ ∈ consensusFeasibleSet G ↔ ∀ i j, G.Adj i j → θ i = θ j := by
  simp only [mem_consensusFeasibleSet_iff, SimpleGraph.mem_neighborFinset]

/-- Every constant assignment `fun _ ↦ z` belongs to `consensusFeasibleSet G`. -/
theorem const_mem_consensusFeasibleSet (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (z : H) :
    (fun _ ↦ z) ∈ consensusFeasibleSet G :=
  mem_consensusFeasibleSet_iff.mpr fun _ _ _ ↦ rfl

/-- On a connected communication graph `G`, consensus feasibility is equivalent to being
globally constant across all agents. -/
theorem mem_consensusFeasibleSet_iff_const_of_connected [Fintype ι] {G : SimpleGraph ι}
    [DecidableRel G.Adj] (hG : G.Connected) {θ : ι → H} :
    θ ∈ consensusFeasibleSet G ↔ ∀ i j, θ i = θ j := by
  rw [mem_consensusFeasibleSet_iff_adj, PaperLib.Optimization.connected_consensus_iff_const hG]

/-- On a connected communication graph `G`, a constant assignment `fun _ ↦ z` minimizes
`distributedObjective g` over `consensusFeasibleSet G` if and only if `z` minimizes the aggregate
objective `w ↦ ∑ i, g i w` over `Set.univ`. -/
theorem isMinOn_distributedObjective_consensusFeasibleSet_const_iff [Fintype ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] (hG : G.Connected) (g : ι → H → ℝ) (z : H) :
    IsMinOn (distributedObjective g) (consensusFeasibleSet G) (fun _ ↦ z) ↔
      IsMinOn (fun w ↦ ∑ i, g i w) Set.univ z := by
  constructor
  · intro hmin w _
    have hle := hmin (const_mem_consensusFeasibleSet G w)
    simpa [distributedObjective_apply] using hle
  · intro hmin θ hθ
    have hconst : ∀ i j, θ i = θ j :=
      (mem_consensusFeasibleSet_iff_const_of_connected hG).mp hθ
    obtain ⟨i₀⟩ := hG.nonempty
    have hsum_eq : ∑ i, g i (θ i) = ∑ i, g i (θ i₀) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hconst i i₀]
    change distributedObjective g (fun _ ↦ z) ≤ distributedObjective g θ
    rw [distributedObjective_apply, distributedObjective_apply, hsum_eq]
    exact hmin (Set.mem_univ (θ i₀))

/-- On a connected communication graph `G`, any consensus-feasible minimizer `θ` of
`distributedObjective g` is globally constant and each agent state `θ i` minimizes `w ↦ ∑ j, g j w`
over `Set.univ`. -/
theorem isMinOn_univ_sum_of_isMinOn_consensusFeasibleSet [Fintype ι] {G : SimpleGraph ι}
    [DecidableRel G.Adj] (hG : G.Connected) {g : ι → H → ℝ} {θ : ι → H}
    (hfeas : θ ∈ consensusFeasibleSet G)
    (hmin : IsMinOn (distributedObjective g) (consensusFeasibleSet G) θ) :
    ∀ i, (∀ j, θ j = θ i) ∧ IsMinOn (fun w ↦ ∑ j, g j w) Set.univ (θ i) := by
  have hconst := (mem_consensusFeasibleSet_iff_const_of_connected hG).mp hfeas
  intro i
  have hθ_eq : θ = fun _ ↦ θ i := funext fun j ↦ hconst j i
  refine ⟨fun j ↦ hconst j i, ?_⟩
  rw [hθ_eq] at hmin
  exact (isMinOn_distributedObjective_consensusFeasibleSet_const_iff hG g (θ i)).mp hmin

/-- Sharpness of the connectedness hypothesis: on the edgeless two-agent graph `⊥`, a
non-constant assignment in `EuclideanSpace ℝ (Fin 1)` still satisfies all neighborhood consensus
constraints. -/
theorem exists_consensusFeasible_not_const_fin2_bot :
    ∃ θ : Fin 2 → EuclideanSpace ℝ (Fin 1),
      θ ∈ consensusFeasibleSet (⊥ : SimpleGraph (Fin 2)) ∧ θ 0 ≠ θ 1 := by
  refine ⟨fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 1, ?_, ?_⟩
  · rw [mem_consensusFeasibleSet_iff_adj]
    intro i j hij
    simp at hij
  · intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hEq
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, PiLp.zero_apply,
      PiLp.single_apply] at h0
    norm_num at h0

end DistributedConsensus

/-! ### 2. Augmented Lagrangian and Algebraic Derivation -/

section AugmentedLagrangian

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local augmented Lagrangian for agent `i`, combining the local objective `g i θ_i`, dual
pairing over neighbors `j ∈ G.neighborFinset i`, and the quadratic consensus penalty. -/
noncomputable def localAugLagrangian (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ_i : H) (θ : ι → H) (lam_i : ι → H) : ℝ :=
  g i θ_i + (∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ_i - θ j⟫_ℝ) +
    (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2

lemma localAugLagrangian_def (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ_i : H) (θ : ι → H) (lam_i : ι → H) :
    localAugLagrangian G g ρ i θ_i θ lam_i =
      g i θ_i + (∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ_i - θ j⟫_ℝ) +
        (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2 := rfl

@[simp, grind =]
lemma localAugLagrangian_apply (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ_i : H) (θ : ι → H) (lam_i : ι → H) :
    localAugLagrangian G g ρ i θ_i θ lam_i =
      g i θ_i + (∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ_i - θ j⟫_ℝ) +
        (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2 := rfl

/-- The local augmented Lagrangian of agent `i` depends on `θ` only through its values on
`G.neighborFinset i` (and in particular is independent of `θ i` by looplessness). -/
theorem localAugLagrangian_congr_neighbors {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) {i : ι} (θ_i : H) {θ₁ θ₂ : ι → H} (lam_i : ι → H)
    (h : ∀ j ∈ G.neighborFinset i, θ₁ j = θ₂ j) :
    localAugLagrangian G g ρ i θ_i θ₁ lam_i = localAugLagrangian G g ρ i θ_i θ₂ lam_i := by
  simp only [localAugLagrangian_apply]
  have h1 : ∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ_i - θ₁ j⟫_ℝ =
      ∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ_i - θ₂ j⟫_ℝ :=
    Finset.sum_congr rfl fun j hj ↦ by rw [h j hj]
  have h2 : ∑ j ∈ G.neighborFinset i, ‖θ_i - θ₁ j‖ ^ 2 =
      ∑ j ∈ G.neighborFinset i, ‖θ_i - θ₂ j‖ ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [h j hj]
  rw [h1, h2]

/-- Updating `θ` at agent `i` itself leaves `localAugLagrangian` at `i` unchanged because
`i ∉ G.neighborFinset i`. -/
theorem localAugLagrangian_update_self [DecidableEq ι] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ_i : H) (θ : ι → H)
    (lam_i : ι → H) (z : H) :
    localAugLagrangian G g ρ i θ_i (Function.update θ i z) lam_i =
      localAugLagrangian G g ρ i θ_i θ lam_i := by
  refine localAugLagrangian_congr_neighbors g ρ θ_i lam_i fun j hj ↦ ?_
  have hne : j ≠ i := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G i j).mp hj).symm
  exact Function.update_of_ne hne z θ

/-- Global augmented Lagrangian summed over all agents `i` and directed edges
`j ∈ G.neighborFinset i`. -/
noncomputable def globalAugLagrangian (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (θ : ι → H) (lam : ι → ι → H) : ℝ :=
  (∑ i, g i (θ i)) +
    ∑ i, ∑ j ∈ G.neighborFinset i, (⟪lam i j, θ i - θ j⟫_ℝ + (ρ / 2) * ‖θ i - θ j‖ ^ 2)

lemma globalAugLagrangian_def (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (θ : ι → H) (lam : ι → ι → H) :
    globalAugLagrangian G g ρ θ lam =
      (∑ i, g i (θ i)) +
        ∑ i, ∑ j ∈ G.neighborFinset i,
          (⟪lam i j, θ i - θ j⟫_ℝ + (ρ / 2) * ‖θ i - θ j‖ ^ 2) := rfl

@[simp, grind =]
lemma globalAugLagrangian_apply (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (θ : ι → H) (lam : ι → ι → H) :
    globalAugLagrangian G g ρ θ lam =
      (∑ i, g i (θ i)) +
        ∑ i, ∑ j ∈ G.neighborFinset i,
          (⟪lam i j, θ i - θ j⟫_ℝ + (ρ / 2) * ‖θ i - θ j‖ ^ 2) := rfl

/-- Decomposition of the global augmented Lagrangian as the sum of agent-wise local augmented
Lagrangians. -/
theorem globalAugLagrangian_eq_sum_localAugLagrangian (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) (θ : ι → H) (lam : ι → ι → H) :
    globalAugLagrangian G g ρ θ lam = ∑ i, localAugLagrangian G g ρ i (θ i) θ (lam i) := by
  simp only [globalAugLagrangian_apply, localAugLagrangian_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- When `θ_i` agrees with all neighbor states `θ j`, the local augmented Lagrangian reduces to
`g i θ_i`. -/
theorem localAugLagrangian_of_neighbor_eq {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) {i : ι} {θ_i : H} {θ : ι → H} (lam_i : ι → H)
    (h : ∀ j ∈ G.neighborFinset i, θ_i = θ j) :
    localAugLagrangian G g ρ i θ_i θ lam_i = g i θ_i := by
  simp only [localAugLagrangian_apply]
  have h1 : ∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ_i - θ j⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [h j hj, sub_self, inner_zero_right]
  have h2 : ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [h j hj, sub_self, norm_zero, sq, mul_zero]
  rw [h1, h2]
  ring

/-- On any consensus-feasible assignment `θ ∈ consensusFeasibleSet G`, the global augmented
Lagrangian equals `distributedObjective g θ`. -/
theorem globalAugLagrangian_of_mem_consensusFeasibleSet {G : SimpleGraph ι} [Fintype ι]
    [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) {θ : ι → H} (lam : ι → ι → H)
    (hθ : θ ∈ consensusFeasibleSet G) :
    globalAugLagrangian G g ρ θ lam = distributedObjective g θ := by
  rw [globalAugLagrangian_eq_sum_localAugLagrangian, distributedObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact localAugLagrangian_of_neighbor_eq g ρ (lam i) (mem_consensusFeasibleSet_iff.mp hθ i)

/-- Expansion of the dual pairing terms in `localAugLagrangian` separating `θ_i` and `θ j`. -/
theorem localAugLagrangian_eq_expanded (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ_i : H) (θ : ι → H) (lam_i : ι → H) :
    localAugLagrangian G g ρ i θ_i θ lam_i =
      g i θ_i + (∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ_i⟫_ℝ) -
        (∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ j⟫_ℝ) +
        (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2 := by
  simp only [localAugLagrangian_apply, inner_sub_right, Finset.sum_sub_distrib]
  ring

/-- Rearranged form of `localAugLagrangian` grouping all linear dual pairings with `θ_i` into a
single inner product `⟪∑ j ∈ G.neighborFinset i, lam_i j, θ_i⟫_ℝ`. -/
theorem localAugLagrangian_eq_rearranged (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ_i : H) (θ : ι → H) (lam_i : ι → H) :
    localAugLagrangian G g ρ i θ_i θ lam_i =
      g i θ_i + ⟪∑ j ∈ G.neighborFinset i, lam_i j, θ_i⟫_ℝ -
        (∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ j⟫_ℝ) +
        (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2 := by
  rw [localAugLagrangian_eq_expanded, sum_inner]

/-- Reduced local augmented Lagrangian obtained by dropping the `θ_i`-independent term
`- ∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ j⟫_ℝ`. -/
noncomputable def localAugLagrangianReduced (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (θ_i : H) : ℝ :=
  g i θ_i + ⟪∑ j ∈ G.neighborFinset i, lam_i j, θ_i⟫_ℝ +
    (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2

lemma localAugLagrangianReduced_def (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (θ_i : H) :
    localAugLagrangianReduced G g ρ i θ lam_i θ_i =
      g i θ_i + ⟪∑ j ∈ G.neighborFinset i, lam_i j, θ_i⟫_ℝ +
        (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2 := rfl

@[simp, grind =]
lemma localAugLagrangianReduced_apply (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (θ_i : H) :
    localAugLagrangianReduced G g ρ i θ lam_i θ_i =
      g i θ_i + ⟪∑ j ∈ G.neighborFinset i, lam_i j, θ_i⟫_ℝ +
        (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2 := rfl

/-- Minimizing `localAugLagrangian` over `S : Set H` is equivalent to minimizing
`localAugLagrangianReduced` over `S`. -/
theorem isMinOn_localAugLagrangian_iff_reduced (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H)
    (S : Set H) (θ_star : H) :
    IsMinOn (fun z ↦ localAugLagrangian G g ρ i z θ lam_i) S θ_star ↔
      IsMinOn (localAugLagrangianReduced G g ρ i θ lam_i) S θ_star := by
  have hshift : ∀ z : H,
      localAugLagrangian G g ρ i z θ lam_i =
        localAugLagrangianReduced G g ρ i θ lam_i z -
          ∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ j⟫_ℝ := fun z ↦ by
    rw [localAugLagrangian_eq_rearranged, localAugLagrangianReduced_apply]
    ring
  constructor <;> intro hmin z hz
  · have hle : localAugLagrangian G g ρ i θ_star θ lam_i ≤
        localAugLagrangian G g ρ i z θ lam_i := hmin hz
    rw [hshift θ_star, hshift z] at hle
    exact (sub_le_sub_iff_right _).mp hle
  · have hle : localAugLagrangianReduced G g ρ i θ lam_i θ_star ≤
        localAugLagrangianReduced G g ρ i θ lam_i z := hmin hz
    change localAugLagrangian G g ρ i θ_star θ lam_i ≤ localAugLagrangian G g ρ i z θ lam_i
    rw [hshift θ_star, hshift z]
    exact (sub_le_sub_iff_right _).mpr hle

/-- Quadratic expansion of the neighbor consensus penalty sum. -/
theorem neighborPenaltySum_eq_expanded (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (ρ : ℝ) (i : ι) (θ_i : H) (θ : ι → H) :
    (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ_i - θ j‖ ^ 2 =
      (ρ / 2) * ∑ j ∈ G.neighborFinset i, (‖θ_i‖ ^ 2 - 2 * ⟪θ_i, θ j⟫_ℝ + ‖θ j‖ ^ 2) := by
  simp_rw [norm_sub_sq_real]

/-- Corrected quadratic-grouped local augmented Lagrangian preserving the exact neighbor-degree
coefficient `(ρ * (G.neighborFinset i).card / 2)` on `‖θ_i‖ ^ 2`. -/
noncomputable def localAugLagrangianGroupedQuad (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H)
    (θ_i : H) : ℝ :=
  g i θ_i +
    ⟪(∑ j ∈ G.neighborFinset i, lam_i j) - ρ • ∑ j ∈ G.neighborFinset i, θ j, θ_i⟫_ℝ +
    (ρ * ((G.neighborFinset i).card : ℝ) / 2) * ‖θ_i‖ ^ 2

lemma localAugLagrangianGroupedQuad_def (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (θ_i : H) :
    localAugLagrangianGroupedQuad G g ρ i θ lam_i θ_i =
      g i θ_i +
        ⟪(∑ j ∈ G.neighborFinset i, lam_i j) - ρ • ∑ j ∈ G.neighborFinset i, θ j, θ_i⟫_ℝ +
        (ρ * ((G.neighborFinset i).card : ℝ) / 2) * ‖θ_i‖ ^ 2 := rfl

@[simp, grind =]
lemma localAugLagrangianGroupedQuad_apply (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (θ_i : H) :
    localAugLagrangianGroupedQuad G g ρ i θ lam_i θ_i =
      g i θ_i +
        ⟪(∑ j ∈ G.neighborFinset i, lam_i j) - ρ • ∑ j ∈ G.neighborFinset i, θ j, θ_i⟫_ℝ +
        (ρ * ((G.neighborFinset i).card : ℝ) / 2) * ‖θ_i‖ ^ 2 := rfl

/-- Exact algebraic relation between `localAugLagrangian` and `localAugLagrangianGroupedQuad`:
they differ only by a `θ_i`-independent neighbor constant. -/
theorem localAugLagrangian_eq_groupedQuad_add_const (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ_i : H) (θ : ι → H)
    (lam_i : ι → H) :
    localAugLagrangian G g ρ i θ_i θ lam_i =
      localAugLagrangianGroupedQuad G g ρ i θ lam_i θ_i +
        ∑ j ∈ G.neighborFinset i, ((ρ / 2) * ‖θ j‖ ^ 2 - ⟪lam_i j, θ j⟫_ℝ) := by
  rw [localAugLagrangian_eq_rearranged, neighborPenaltySum_eq_expanded,
    localAugLagrangianGroupedQuad_apply]
  have hsum_quad :
      ∑ j ∈ G.neighborFinset i, (‖θ_i‖ ^ 2 - 2 * ⟪θ_i, θ j⟫_ℝ + ‖θ j‖ ^ 2) =
        ((G.neighborFinset i).card : ℝ) * ‖θ_i‖ ^ 2 -
          2 * ∑ j ∈ G.neighborFinset i, ⟪θ_i, θ j⟫_ℝ +
          ∑ j ∈ G.neighborFinset i, ‖θ j‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hlin :
      ⟪(∑ j ∈ G.neighborFinset i, lam_i j) - ρ • ∑ j ∈ G.neighborFinset i, θ j, θ_i⟫_ℝ =
        ⟪∑ j ∈ G.neighborFinset i, lam_i j, θ_i⟫_ℝ -
          ρ * ∑ j ∈ G.neighborFinset i, ⟪θ_i, θ j⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
    congr 1
    rw [sum_inner]
    exact congrArg (ρ * ·) (Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _)
  have hconst :
      ∑ j ∈ G.neighborFinset i, ((ρ / 2) * ‖θ j‖ ^ 2 - ⟪lam_i j, θ j⟫_ℝ) =
        (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖θ j‖ ^ 2 -
          ∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ j⟫_ℝ := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum_quad, hlin, hconst]
  ring

/-- Minimizing `localAugLagrangian` over `S : Set H` is equivalent to minimizing
`localAugLagrangianGroupedQuad` over `S`. -/
theorem isMinOn_localAugLagrangian_iff_groupedQuad (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H)
    (S : Set H) (θ_star : H) :
    IsMinOn (fun z ↦ localAugLagrangian G g ρ i z θ lam_i) S θ_star ↔
      IsMinOn (localAugLagrangianGroupedQuad G g ρ i θ lam_i) S θ_star := by
  constructor <;> intro hmin z hz
  · have hle : localAugLagrangian G g ρ i θ_star θ lam_i ≤
        localAugLagrangian G g ρ i z θ lam_i := hmin hz
    rw [localAugLagrangian_eq_groupedQuad_add_const G g ρ i θ_star θ lam_i,
      localAugLagrangian_eq_groupedQuad_add_const G g ρ i z θ lam_i] at hle
    exact (add_le_add_iff_right _).mp hle
  · have hle : localAugLagrangianGroupedQuad G g ρ i θ lam_i θ_star ≤
        localAugLagrangianGroupedQuad G g ρ i θ lam_i z := hmin hz
    change localAugLagrangian G g ρ i θ_star θ lam_i ≤ localAugLagrangian G g ρ i z θ lam_i
    rw [localAugLagrangian_eq_groupedQuad_add_const G g ρ i θ_star θ lam_i,
      localAugLagrangian_eq_groupedQuad_add_const G g ρ i z θ lam_i]
    exact (add_le_add_iff_right _).mpr hle

/-- Simplified quadratic Lagrangian appearing in the paper without the neighbor-degree factor
`|(G.neighborFinset i)|` on `(ρ / 2) * ‖θ_i‖ ^ 2`. -/
noncomputable def paperEq7SimplifiedLagrangian (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (θ_i : H) : ℝ :=
  g i θ_i +
    ⟪(∑ j ∈ G.neighborFinset i, lam_i j) - ρ • ∑ j ∈ G.neighborFinset i, θ j, θ_i⟫_ℝ +
    (ρ / 2) * ‖θ_i‖ ^ 2

lemma paperEq7SimplifiedLagrangian_def (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (θ_i : H) :
    paperEq7SimplifiedLagrangian G g ρ i θ lam_i θ_i =
      g i θ_i +
        ⟪(∑ j ∈ G.neighborFinset i, lam_i j) - ρ • ∑ j ∈ G.neighborFinset i, θ j, θ_i⟫_ℝ +
        (ρ / 2) * ‖θ_i‖ ^ 2 := rfl

@[simp, grind =]
lemma paperEq7SimplifiedLagrangian_apply (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (θ_i : H) :
    paperEq7SimplifiedLagrangian G g ρ i θ lam_i θ_i =
      g i θ_i +
        ⟪(∑ j ∈ G.neighborFinset i, lam_i j) - ρ • ∑ j ∈ G.neighborFinset i, θ j, θ_i⟫_ℝ +
        (ρ / 2) * ‖θ_i‖ ^ 2 := rfl

end AugmentedLagrangian

/-! ### 3. Three-Agent Path Graph and Missing-Degree Counterexample -/

section PathGraph3Counterexample

/-- Three-agent undirected path graph `0 — 1 — 2` on `Fin 3`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency instance for `pathGraph3`. -/
instance instDecidableRelPathGraph3Adj : DecidableRel pathGraph3.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
    Iff.rfl

/-- The three-agent path graph `pathGraph3` is connected. -/
theorem pathGraph3_connected : pathGraph3.Connected where
  preconnected u v := by
    have h01 : pathGraph3.Adj 0 1 := by simp [pathGraph3]
    have h10 : pathGraph3.Adj 1 0 := by simp [pathGraph3]
    have h12 : pathGraph3.Adj 1 2 := by simp [pathGraph3]
    have h21 : pathGraph3.Adj 2 1 := by simp [pathGraph3]
    fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨.cons h01 .nil⟩
    · exact ⟨.cons h01 (.cons h12 .nil)⟩
    · exact ⟨.cons h10 .nil⟩
    · exact ⟨.nil⟩
    · exact ⟨.cons h12 .nil⟩
    · exact ⟨.cons h21 (.cons h10 .nil)⟩
    · exact ⟨.cons h21 .nil⟩
    · exact ⟨.nil⟩
  nonempty := ⟨0⟩

/-- The neighbor finset of the middle node `1` in `pathGraph3` is `{0, 2}`. -/
theorem pathGraph3_neighborFinset_one : pathGraph3.neighborFinset 1 = {0, 2} := by
  ext j
  simp only [Finset.mem_insert, Finset.mem_singleton, pathGraph3]
  fin_cases j <;> decide

/-- The middle node `1` of `pathGraph3` has neighbor degree `2`. -/
theorem pathGraph3_card_neighborFinset_one : (pathGraph3.neighborFinset 1).card = 2 := by
  rw [pathGraph3_neighborFinset_one]
  decide

/-- Counterexample showing that omitting the neighbor-degree factor `(G.neighborFinset i).card`
in `paperEq7SimplifiedLagrangian` alters both function values and the unique global minimizer on
connected graphs whenever a node has degree different from `1`. -/
theorem erratum_eq7_missing_degree_counterexample :
    let c : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i = 1 then EuclideanSpace.single 0 3 else 0
    let g : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i z ↦ (1 / 2) * ‖z - c i‖ ^ 2
    let z₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let z₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 2)
    localAugLagrangian pathGraph3 g 1 1 z₁ 0 0 ≠
        paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0 z₁ ∧
      (IsMinOn (fun z ↦ localAugLagrangian pathGraph3 g 1 1 z 0 0) Set.univ z₁ ∧
        ∀ w, IsMinOn (fun z ↦ localAugLagrangian pathGraph3 g 1 1 z 0 0) Set.univ w → w = z₁) ∧
      (IsMinOn (paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0) Set.univ z₂ ∧
        ∀ w, IsMinOn (paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0) Set.univ w → w = z₂) ∧
      z₁ ≠ z₂ := by
  intro c g z₁ z₂
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ ^ 2 = (w 0) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hc1_coord : (c 1) 0 = 3 := by
    simp [c]
  have hz1_coord : z₁ 0 = 1 := by
    simp [z₁]
  have hz2_coord : z₂ 0 = 3 / 2 := by
    simp [z₂]
  have hloc_eval : ∀ w : EuclideanSpace ℝ (Fin 1),
      localAugLagrangian pathGraph3 g 1 1 w 0 0 = (3 / 2) * (w 0 - 1) ^ 2 + 3 := fun w ↦ by
    simp only [localAugLagrangian_apply, g, Pi.zero_apply, sub_zero, inner_zero_left, add_zero,
      pathGraph3_neighborFinset_one, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    rw [hnorm_sq (w - c 1), hnorm_sq w]
    have hwc : (w - c 1) 0 = w 0 - 3 := by simp [hc1_coord]
    rw [hwc]
    ring
  have hpap_eval : ∀ w : EuclideanSpace ℝ (Fin 1),
      paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0 w = (w 0 - 3 / 2) ^ 2 + 9 / 4 := fun w ↦ by
    simp only [paperEq7SimplifiedLagrangian_apply, g, Pi.zero_apply, Finset.sum_const_zero,
      smul_zero, sub_zero, inner_zero_left, add_zero]
    rw [hnorm_sq (w - c 1), hnorm_sq w]
    have hwc : (w - c 1) 0 = w 0 - 3 := by simp [hc1_coord]
    rw [hwc]
    ring
  have hneq_val : localAugLagrangian pathGraph3 g 1 1 z₁ 0 0 ≠
      paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0 z₁ := by
    rw [hloc_eval z₁, hpap_eval z₁, hz1_coord]
    norm_num
  have hloc_min : IsMinOn (fun z ↦ localAugLagrangian pathGraph3 g 1 1 z 0 0) Set.univ z₁ := by
    intro w _
    change localAugLagrangian pathGraph3 g 1 1 z₁ 0 0 ≤ localAugLagrangian pathGraph3 g 1 1 w 0 0
    rw [hloc_eval z₁, hloc_eval w, hz1_coord]
    nlinarith [sq_nonneg (w 0 - 1)]
  have hloc_uniq :
      ∀ w, IsMinOn (fun z ↦ localAugLagrangian pathGraph3 g 1 1 z 0 0) Set.univ w → w = z₁ := by
    intro w hw
    have hle : localAugLagrangian pathGraph3 g 1 1 w 0 0 ≤
        localAugLagrangian pathGraph3 g 1 1 z₁ 0 0 := hw (Set.mem_univ z₁)
    rw [hloc_eval w, hloc_eval z₁, hz1_coord] at hle
    have hsq : (w 0 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (w 0 - 1)]
    have hw0 : w 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    ext i
    fin_cases i
    simp [hw0, hz1_coord]
  have hpap_min : IsMinOn (paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0) Set.univ z₂ := by
    intro w _
    change paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0 z₂ ≤
      paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0 w
    rw [hpap_eval z₂, hpap_eval w, hz2_coord]
    nlinarith [sq_nonneg (w 0 - 3 / 2)]
  have hpap_uniq :
      ∀ w, IsMinOn (paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0) Set.univ w → w = z₂ := by
    intro w hw
    have hle : paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0 w ≤
        paperEq7SimplifiedLagrangian pathGraph3 g 1 1 0 0 z₂ := hw (Set.mem_univ z₂)
    rw [hpap_eval w, hpap_eval z₂, hz2_coord] at hle
    have hsq : (w 0 - 3 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (w 0 - 3 / 2)]
    have hw0 : w 0 = 3 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    ext i
    fin_cases i
    simp [hw0, hz2_coord]
  have hne_min : z₁ ≠ z₂ := by
    intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hEq
    rw [hz1_coord, hz2_coord] at h0
    norm_num at h0
  exact ⟨hneq_val, ⟨hloc_min, hloc_uniq⟩, ⟨hpap_min, hpap_uniq⟩, hne_min⟩

end PathGraph3Counterexample

/-! ### 4. First-Order Gradient Stationarity of the Local Augmented Lagrangian -/

section GradientStationarity

open PaperLib.Optimization.FirstOrder

variable {ι H : Type*}

/-- Gradient expression for `localAugLagrangian` with respect to `θ_i` given a gradient `grad_gi`
of `g i` at `θ_i`. -/
def localAugLagrangianGrad [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (grad_gi : H)
    (θ_i : H) : H :=
  grad_gi + (∑ j ∈ G.neighborFinset i, lam_i j) +
    ρ • ∑ j ∈ G.neighborFinset i, (θ_i - θ j)

lemma localAugLagrangianGrad_def [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (grad_gi : H)
    (θ_i : H) :
    localAugLagrangianGrad G ρ i θ lam_i grad_gi θ_i =
      grad_gi + (∑ j ∈ G.neighborFinset i, lam_i j) +
        ρ • ∑ j ∈ G.neighborFinset i, (θ_i - θ j) := rfl

@[simp, grind =]
lemma localAugLagrangianGrad_apply [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (ρ : ℝ) (i : ι) (θ : ι → H) (lam_i : ι → H) (grad_gi : H)
    (θ_i : H) :
    localAugLagrangianGrad G ρ i θ lam_i grad_gi θ_i =
      grad_gi + (∑ j ∈ G.neighborFinset i, lam_i j) +
        ρ • ∑ j ∈ G.neighborFinset i, (θ_i - θ j) := rfl

private lemma convexOn_sum {E : Type*} [AddCommMonoid E] [Module ℝ E] {α : Type*}
    {s : Set E} (hs : Convex ℝ s) {t : Finset α} {f : α → E → ℝ}
    (hf : ∀ j ∈ t, ConvexOn ℝ s (f j)) :
    ConvexOn ℝ s (fun x ↦ ∑ j ∈ t, f j x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj ↦ (hf j hj).2 hx hy ha hb hab

private lemma convexOn_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (c : E) : ConvexOn ℝ s (fun z : E ↦ ‖z - c‖ ^ 2) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hvec : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc
      a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by simp only [add_smul, smul_sub]; abel
  have hid : ‖a • (x - c) + b • (y - c)‖ ^ 2 =
      a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right]
    have hxy : ‖x - y‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, y - c⟫_ℝ + ‖y - c‖ ^ 2 := by
      have hsub : x - y = (x - c) - (y - c) := by abel
      rw [hsub, norm_sub_sq_real]
    have h1 : a ^ 2 - a = -(a * b) := by nlinarith
    have h2 : b ^ 2 - b = -(a * b) := by nlinarith
    calc
      (a * ‖x - c‖) ^ 2 + 2 * (a * (b * ⟪x - c, y - c⟫_ℝ)) + (b * ‖y - c‖) ^ 2
          = a ^ 2 * ‖x - c‖ ^ 2 + 2 * a * b * ⟪x - c, y - c⟫_ℝ + b ^ 2 * ‖y - c‖ ^ 2 := by ring
      _ = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 +
            (a ^ 2 - a) * ‖x - c‖ ^ 2 + (b ^ 2 - b) * ‖y - c‖ ^ 2 +
            2 * a * b * ⟪x - c, y - c⟫_ℝ := by ring
      _ = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 -
            a * b * (‖x - c‖ ^ 2 - 2 * ⟪x - c, y - c⟫_ℝ + ‖y - c‖ ^ 2) := by
          rw [h1, h2]; ring
      _ = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by rw [← hxy]
  rw [hvec, hid]
  nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]

/-- Convexity of `z ↦ localAugLagrangian G g ρ i z θ lam_i` on `s` whenever `0 ≤ ρ` and `g i`
is convex on `s`. -/
theorem convexOn_localAugLagrangian [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] {g : ι → H → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {i : ι} (θ : ι → H) (lam_i : ι → H) {s : Set H} (hconv : ConvexOn ℝ s (g i)) :
    ConvexOn ℝ s (fun z ↦ localAugLagrangian G g ρ i z θ lam_i) := by
  have hfun : (fun z ↦ localAugLagrangian G g ρ i z θ lam_i) =
      fun z ↦ g i z + ⟪∑ j ∈ G.neighborFinset i, lam_i j, z⟫_ℝ +
        (-(∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ j⟫_ℝ)) +
        (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖z - θ j‖ ^ 2 := by
    ext z
    rw [localAugLagrangian_eq_rearranged]
    ring
  rw [hfun]
  have hlin : ConvexOn ℝ s (fun z ↦ ⟪∑ j ∈ G.neighborFinset i, lam_i j, z⟫_ℝ) := by
    refine ⟨hconv.1, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right, le_refl]
  have hquad : ConvexOn ℝ s (fun z ↦ (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖z - θ j‖ ^ 2) := by
    have hsum := convexOn_sum hconv.1 (t := G.neighborFinset i) fun j _ ↦
      convexOn_norm_sub_sq hconv.1 (θ j)
    simpa only [smul_eq_mul] using hsum.smul (by positivity : 0 ≤ ρ / 2)
  exact ((hconv.add hlin).add (convexOn_const _ hconv.1)).add hquad

/-- Gradient formula for `z ↦ localAugLagrangian G g ρ i z θ lam_i` at `θ_i` on a real Hilbert
space. -/
theorem hasGradientAt_localAugLagrangian [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] {g : ι → H → ℝ}
    (ρ : ℝ) {i : ι} (θ : ι → H) (lam_i : ι → H) {grad_gi θ_i : H}
    (hg : HasGradientAt (g i) grad_gi θ_i) :
    HasGradientAt (fun z ↦ localAugLagrangian G g ρ i z θ lam_i)
      (localAugLagrangianGrad G ρ i θ lam_i grad_gi θ_i) θ_i := by
  have hfun : (fun z ↦ localAugLagrangian G g ρ i z θ lam_i) =
      fun z ↦ g i z + ⟪∑ j ∈ G.neighborFinset i, lam_i j, z⟫_ℝ -
        (∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ j⟫_ℝ) +
        (ρ / 2) * ∑ j ∈ G.neighborFinset i, ‖z - θ j‖ ^ 2 := by
    ext z
    exact localAugLagrangian_eq_rearranged G g ρ i z θ lam_i
  rw [hfun, hasGradientAt_iff_hasFDerivAt_innerSL]
  have hg' : HasFDerivAt (g i) (innerSL ℝ grad_gi) θ_i :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  have hlin : HasFDerivAt (fun z ↦ ⟪∑ j ∈ G.neighborFinset i, lam_i j, z⟫_ℝ)
      (innerSL ℝ (∑ j ∈ G.neighborFinset i, lam_i j)) θ_i :=
    (innerSL ℝ (∑ j ∈ G.neighborFinset i, lam_i j)).hasFDerivAt
  have h12 := (hg'.fun_add hlin).sub_const (∑ j ∈ G.neighborFinset i, ⟪lam_i j, θ j⟫_ℝ)
  have hsum : HasFDerivAt (fun z ↦ ∑ j ∈ G.neighborFinset i, ‖z - θ j‖ ^ 2)
      (∑ j ∈ G.neighborFinset i, innerSL ℝ ((2 : ℝ) • (θ_i - θ j))) θ_i :=
    HasFDerivAt.fun_sum fun j _ ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (TauCeti.hasGradientAt_norm_sq_sub (θ j) θ_i)
  have hquad := hsum.const_smul (ρ / 2)
  refine (h12.fun_add hquad).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_smul_left, inner_add_left, sum_inner, localAugLagrangianGrad_apply]
  rw [← Finset.mul_sum]
  ring

/-- First-order gradient optimality characterization for minimizing `localAugLagrangian` over
`Set.univ` when `0 ≤ ρ` and `g i` is convex and differentiable. -/
theorem isMinOn_univ_localAugLagrangian_iff_grad_eq_zero [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] {g : ι → H → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {i : ι} (θ : ι → H)
    (lam_i : ι → H) {grad_g : H → H} (hconv : ConvexOn ℝ Set.univ (g i))
    (hgrad : ∀ z, HasGradientAt (g i) (grad_g z) z) (θ_star : H) :
    IsMinOn (fun z ↦ localAugLagrangian G g ρ i z θ lam_i) Set.univ θ_star ↔
      localAugLagrangianGrad G ρ i θ lam_i (grad_g θ_star) θ_star = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn (convexOn_localAugLagrangian G hρ θ lam_i hconv)
    (fun z ↦ hasGradientAt_localAugLagrangian G ρ θ lam_i (hgrad z)) θ_star

end GradientStationarity

/-! ### 5. Core Consensus ADMM Operators -/

section ConsensusADMMOperators

variable {ι : Type*}

/-- Midpoint `(θ i + θ j) / 2` between states of agents `i` and `j`. -/
noncomputable def neighborMidpoint {H : Type*} [AddCommGroup H] [Module ℝ H] (θ : ι → H)
    (i j : ι) : H :=
  (2 : ℝ)⁻¹ • (θ i + θ j)

lemma neighborMidpoint_def {H : Type*} [AddCommGroup H] [Module ℝ H] (θ : ι → H) (i j : ι) :
    neighborMidpoint θ i j = (2 : ℝ)⁻¹ • (θ i + θ j) := rfl

@[simp, grind =]
lemma neighborMidpoint_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (θ : ι → H) (i j : ι) :
    neighborMidpoint θ i j = (2 : ℝ)⁻¹ • (θ i + θ j) := rfl

/-- Symmetry of the neighbor midpoint in `i` and `j`. -/
theorem neighborMidpoint_comm {H : Type*} [AddCommGroup H] [Module ℝ H] (θ : ι → H)
    (i j : ι) :
    neighborMidpoint θ i j = neighborMidpoint θ j i := by
  simp only [neighborMidpoint_apply, add_comm]

/-- Self-midpoint simplification: `neighborMidpoint θ i i = θ i`. -/
@[grind =]
theorem neighborMidpoint_self {H : Type*} [AddCommGroup H] [Module ℝ H] (θ : ι → H) (i : ι) :
    neighborMidpoint θ i i = θ i := by
  simp only [neighborMidpoint_apply, ← two_smul ℝ (θ i), smul_smul]
  norm_num

/-- Consensus ADMM local primal subproblem objective at agent `i`. -/
noncomputable def consensusPrimalObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) (i : ι)
    (θ_cur : ι → H) (lam_i : H) (θ_i : H) : ℝ :=
  g i θ_i + ⟪lam_i, θ_i⟫_ℝ +
    ρ * ∑ j ∈ G.neighborFinset i, ‖θ_i - neighborMidpoint θ_cur i j‖ ^ 2

lemma consensusPrimalObj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) (i : ι)
    (θ_cur : ι → H) (lam_i : H) (θ_i : H) :
    consensusPrimalObj G g ρ i θ_cur lam_i θ_i =
      g i θ_i + ⟪lam_i, θ_i⟫_ℝ +
        ρ * ∑ j ∈ G.neighborFinset i, ‖θ_i - neighborMidpoint θ_cur i j‖ ^ 2 := rfl

@[simp, grind =]
lemma consensusPrimalObj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (g : ι → H → ℝ) (ρ : ℝ) (i : ι)
    (θ_cur : ι → H) (lam_i : H) (θ_i : H) :
    consensusPrimalObj G g ρ i θ_cur lam_i θ_i =
      g i θ_i + ⟪lam_i, θ_i⟫_ℝ +
        ρ * ∑ j ∈ G.neighborFinset i, ‖θ_i - neighborMidpoint θ_cur i j‖ ^ 2 := rfl

/-- Local primal update predicate for Consensus ADMM: `θ_next_i` lies in `S i` and minimizes
`consensusPrimalObj G g ρ i θ_cur lam_i` over `S i`. -/
def IsConsensusPrimalUpdate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (S : ι → Set H) (g : ι → H → ℝ)
    (ρ : ℝ) (i : ι) (θ_cur : ι → H) (lam_i : H) (θ_next_i : H) : Prop :=
  θ_next_i ∈ S i ∧ IsMinOn (consensusPrimalObj G g ρ i θ_cur lam_i) (S i) θ_next_i

lemma isConsensusPrimalUpdate_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (S : ι → Set H) (g : ι → H → ℝ)
    (ρ : ℝ) (i : ι) (θ_cur : ι → H) (lam_i : H) (θ_next_i : H) :
    IsConsensusPrimalUpdate G S g ρ i θ_cur lam_i θ_next_i =
      (θ_next_i ∈ S i ∧ IsMinOn (consensusPrimalObj G g ρ i θ_cur lam_i) (S i) θ_next_i) := rfl

@[simp, grind =]
lemma isConsensusPrimalUpdate_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] {S : ι → Set H} {g : ι → H → ℝ}
    {ρ : ℝ} {i : ι} {θ_cur : ι → H} {lam_i : H} {θ_next_i : H} :
    IsConsensusPrimalUpdate G S g ρ i θ_cur lam_i θ_next_i ↔
      θ_next_i ∈ S i ∧ IsMinOn (consensusPrimalObj G g ρ i θ_cur lam_i) (S i) θ_next_i := Iff.rfl

/-- Consensus ADMM local dual variable update at agent `i`. -/
def consensusDualUpdate {H : Type*} [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (ρ : ℝ) (θ_next : ι → H) (lam : ι → H) (i : ι) : H :=
  lam i + ρ • ∑ j ∈ G.neighborFinset i, (θ_next i - θ_next j)

lemma consensusDualUpdate_def {H : Type*} [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι)
    [Fintype ι] [DecidableRel G.Adj] (ρ : ℝ) (θ_next : ι → H) (lam : ι → H) (i : ι) :
    consensusDualUpdate G ρ θ_next lam i =
      lam i + ρ • ∑ j ∈ G.neighborFinset i, (θ_next i - θ_next j) := rfl

@[simp, grind =]
lemma consensusDualUpdate_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι)
    [Fintype ι] [DecidableRel G.Adj] (ρ : ℝ) (θ_next : ι → H) (lam : ι → H) (i : ι) :
    consensusDualUpdate G ρ θ_next lam i =
      lam i + ρ • ∑ j ∈ G.neighborFinset i, (θ_next i - θ_next j) := rfl

end ConsensusADMMOperators

end Papers.arxiv_2410_03753
