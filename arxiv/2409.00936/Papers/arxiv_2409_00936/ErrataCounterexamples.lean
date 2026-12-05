module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehui Lu, Shaoshuai Mou, "Distributed
   Optimization under Edge Agreement with Application in Battery Network Management",
   arXiv:2409.00936, https://arxiv.org/abs/2409.00936. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00936.EdgeAgreement
public import Papers.arxiv_2409_00936.BatteryMPC
public import PaperLib.Optimization.ADMM.Convergence

import all Papers.arxiv_2409_00936.Defs
import Mathlib.Analysis.PSeries

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2409.00936`

Compiling concrete counterexamples on genuine carriers documenting the mathematical
discrepancies recorded in `Papers/arxiv_2409_00936/README.md` (`## Formalization Notes`):

1. **Parallel Jacobi `x`-step vs. centralized `x`-minimization (`\label{eq:distributed_update_2}`
   vs. `\label{eq:admm_original}`) and failure of Theorem 1 for
   the distributed rule**: on a two-agent connected network (`m = 2`, `m̄ = 1`, `n = 1`) with
   `f₁ = f₂ = 0`, `𝒳₁ = 𝒳₂ = ℝ`, `A₀₁ = [1]`, `b₀₁ = 0`, and `ρ = 1`, starting from
   `x₀ = (1, -1)`, `z₀ = (1, -1)`, `λ₀ = 0`, `μ₀ = 0`, the parallel Jacobi update Eq. (13a)
   yields `(0, 0)`, whereas the centralized augmented
   Lagrangian minimization Eq. (15a) yields `(1/5, -1/5)`.
   Moreover, on strictly convex quadratic box-constrained problems satisfying every standing
   hypothesis, full trajectories of the distributed update rule Eq. (13) can remain stationary
   at a non-optimal point
   (`theorem1_fails_for_distributed_rule`, `x_k = z_k = (-1, -1)`, `μ_k = (2, 2)`, `ρ = 1`) or
   enter a non-convergent period-2 cycle from all-zero initialization
   (`theorem1_fails_for_distributed_rule_zero_init`, `(x₀, z₀, λ₀, μ₀) = (0, 0, 0, 0)`,
   `ρ = 1/4`).
2. **Lemma 5 at `k = 0` (`main_new.tex:560–565, 656`)**:
   starting from an initial iterate `(x₀, z₀, y₀) = (0, 0, (10, 0))` where `z₀ ∈ 𝒳` does not
   solve the `z`-subproblem, the strict Lyapunov descent
   `V₁ ≤ V₀ - ρ ‖r₁‖² - ρ ‖D(z₁ - z₀)‖²` fails at `k = 0` (`lemma5_fails_at_zero`, where
   `V₁ = 4 > -36`).
3. **Square-summability vs. absolute summability (`main_new.tex:664`)**: `∑_k a_k² < ∞` does not
   imply `∑_k a_k < ∞`, illustrated by `a_k = 1 / (k + 1)`.
4. **Assumption 3 (`IsWellConfigured`) on cyclic networks (`main_new.tex:247, 778, 1004, 1109`)**:
   Remark 3 (`\label{remark:equivalent_problem}`, line 1004) applies Theorem 1 to Problem (61),
   and cyclic networks sharing a nonzero edge-projection direction
   violate `ker H̄ᵀ ∩ image P̄ = {0}`, demonstrated on both the 4-node network
   (`not_isWellConfigured_simpleFourNodeGraph`) and the 6-node LiBESS network
   (`not_isWellConfigured_libessSixNodeGraph`).

## Main declarations

- `twoAgentGraph`, `twoAgentEdgeData`, `twoAgentProblem`, `twoAgentProblem_standing_hypotheses`,
  `jacobi_step_witness`, `centralized_step_witness`, `jacobi_ne_centralized`.
- `twoAgentQuadCounterProblem`, `twoAgentCounterState`, `twoAgentCounterMu`,
  `theorem1_fails_for_distributed_rule`.
- `twoAgentZeroInitProblem`, `twoAgentHalfAlt`, `twoAgentZeroInitX`, `twoAgentZeroInitMu`,
  `theorem1_fails_for_distributed_rule_zero_init`.
- `singleAgentGraph`, `emptyEdgeData`, `oneAgentIicProblem`, `lemma5_fails_at_zero`.
- `harmonic_sq_summable_not_summable`.
- `simpleFourEdgeData`, `not_isWellConfigured_simpleFourNodeGraph`,
  `not_isWellConfigured_libessSixNodeGraph`.

## Source correspondence

Anchored to `main_new.tex` (`arXiv:2409.00936`, lines 247,
339–370, 414–420, 503–516, 560–565, 656–679, 778–795, 1000–1005, and 1109–1128).

## Formalization notes

See `Papers/arxiv_2409_00936/README.md` (`## Formalization Notes`).
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_00936

/-! ### 1. Parallel Jacobi `x`-step vs. centralized `x`-minimization -/

section JacobiVsCentralized

/-- Two-agent complete undirected graph on `Fin 2` with one oriented edge `(0, 1)`. -/
def twoAgentGraph : OrientedGraph 2 1 where
  graph := ⊤
  src _ := 0
  dst _ := 1
  adj _ := by decide

/-- Identity edge-agreement data `1 · (x₀ - x₁) = 0` on `twoAgentGraph`. -/
noncomputable def twoAgentEdgeData : EdgeAgreementData 1 1 where
  dim _ := 1
  mat _ := 1
  rhs _ := 0
  gram_invertible _ := by
    simp

/-- Two-agent unconstrained zero-objective edge-agreement problem (`m = 2`, `m̄ = 1`, `n = 1`). -/
noncomputable def twoAgentProblem : EdgeAgreementProblem 2 1 1 where
  graph := twoAgentGraph
  edgeData := twoAgentEdgeData
  localObj _ _ := 0
  localSet _ := Set.univ

/-- Initial network state `x₀ = (1, -1)` for the two-agent counterexample. -/
noncomputable def twoAgentInitState : NetworkVec 2 1 :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 : ℝ) else -1)

/-- Parallel Jacobi next state `x_jac = (0, 0)` for the two-agent counterexample. -/
noncomputable def twoAgentJacobiNext : NetworkVec 2 1 :=
  WithLp.toLp 2 (fun _ : Fin 2 × Fin 1 ↦ (0 : ℝ))

/-- Centralized `x`-minimizer `x_cent = (1/5, -1/5)` for the two-agent counterexample. -/
noncomputable def twoAgentCentralizedNext : NetworkVec 2 1 :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 : ℝ) / 5 else -(1 : ℝ) / 5)

private lemma twoAgent_edgeProjCLM_eq_id (v : AgentVec 1) :
    twoAgentEdgeData.edgeProjCLM 0 v = v := by
  ext r
  fin_cases r
  simp [EdgeAgreementData.edgeProjCLM_apply, EdgeAgreementData.projMatrix_def,
    twoAgentEdgeData]

private lemma twoAgent_projOffset_eq_zero :
    twoAgentProblem.edgeData.projOffset 0 = 0 := by
  ext r
  fin_cases r
  simp [EdgeAgreementData.projOffset_def, twoAgentProblem, twoAgentEdgeData]

private lemma twoAgent_stackedOffset_eq_zero :
    twoAgentProblem.edgeData.stackedOffset = 0 := by
  ext ⟨e, k⟩
  fin_cases e; fin_cases k
  have hblk := congrArg (fun v ↦ v.ofLp 0)
    (twoAgentProblem.edgeData.edgeBlockCLM_stackedOffset 0)
  simp only [edgeBlockCLM_apply] at hblk
  change twoAgentProblem.edgeData.stackedOffset.ofLp (0, 0) = (0 : EdgeVec 1 1).ofLp (0, 0)
  rw [hblk, twoAgent_projOffset_eq_zero]
  rfl

private lemma twoAgent_jacobiNext_eq_zero : twoAgentJacobiNext = 0 := by
  ext ⟨i, r⟩
  rfl

private lemma twoAgentGraph_connected : twoAgentGraph.graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 from by decide)

private lemma twoAgentGraph_isEdgeBijection : twoAgentGraph.IsEdgeBijection := by
  intro u v huv
  fin_cases u <;> fin_cases v
  · exact absurd rfl (twoAgentGraph.graph.ne_of_adj huv)
  · exact ⟨0, Or.inl ⟨rfl, rfl⟩, fun e _ ↦ Subsingleton.elim e 0⟩
  · exact ⟨0, Or.inr ⟨rfl, rfl⟩, fun e _ ↦ Subsingleton.elim e 0⟩
  · exact absurd rfl (twoAgentGraph.graph.ne_of_adj huv)

private lemma twoAgent_isConsistent :
    IsConsistentEdgeAgreement twoAgentGraph twoAgentEdgeData := by
  intro e₁ e₂ hsrc _
  simp [twoAgentGraph] at hsrc

private lemma twoAgent_isWellConfigured :
    IsWellConfigured twoAgentGraph twoAgentEdgeData := by
  rw [IsWellConfigured_def, Submodule.eq_bot_iff]
  rintro w ⟨hw_ker, _⟩
  change (twoAgentGraph.liftedIncidenceCLM 1).adjoint w = 0 at hw_ker
  let u : NetworkVec 2 1 :=
    WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then w.ofLp (0, 0) else 0)
  have hlu : twoAgentGraph.liftedIncidenceCLM 1 u = w := by
    ext ⟨e, r⟩
    fin_cases e; fin_cases r
    change (edgeBlockCLM 1 1 0 (twoAgentGraph.liftedIncidenceCLM 1 u)).ofLp 0 = w.ofLp (0, 0)
    rw [OrientedGraph.edgeBlockCLM_liftedIncidenceCLM, PiLp.sub_apply,
      agentBlockCLM_apply, agentBlockCLM_apply]
    simp [twoAgentGraph, u]
  have hinner : ⟪w, w⟫_ℝ = 0 := by
    calc ⟪w, w⟫_ℝ = ⟪w, twoAgentGraph.liftedIncidenceCLM 1 u⟫_ℝ := by rw [hlu]
      _ = ⟪(twoAgentGraph.liftedIncidenceCLM 1).adjoint w, u⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ u w).symm
      _ = 0 := by rw [hw_ker, inner_zero_left]
  exact inner_self_eq_zero.mp hinner

/-- `twoAgentProblem` satisfies all standing hypotheses of the paper: `twoAgentGraph` is an edge
bijection, `twoAgentEdgeData` is consistent and well-configured, and `twoAgentProblem` admits both
an optimal solution and a saddle point `(x*, z*, y*) = (0, 0, 0)`. -/
theorem twoAgentProblem_standing_hypotheses :
    twoAgentGraph.IsEdgeBijection ∧
    IsConsistentEdgeAgreement twoAgentGraph twoAgentEdgeData ∧
    IsWellConfigured twoAgentGraph twoAgentEdgeData ∧
    twoAgentProblem.HasSolution ∧
    twoAgentProblem.HasSaddlePoint := by
  refine ⟨twoAgentGraph_isEdgeBijection, twoAgent_isConsistent, twoAgent_isWellConfigured, ?_, ?_⟩
  · refine ⟨0, ⟨fun _ ↦ Set.mem_univ _, fun e ↦ ?_⟩, fun x _ ↦ ?_⟩
    · fin_cases e
      simp [twoAgentProblem, twoAgentEdgeData]
    · simp [EdgeAgreementProblem.totalObj_def, twoAgentProblem]
  · have hobj : ∀ v : NetworkVec 2 1, twoAgentProblem.totalObj v = 0 := fun _ ↦ by
      simp [EdgeAgreementProblem.totalObj_def, twoAgentProblem]
    have hconv : ConvexOn ℝ Set.univ twoAgentProblem.totalObj := by
      have hfun : twoAgentProblem.totalObj = fun _ ↦ (0 : ℝ) := funext hobj
      rw [hfun]
      exact convexOn_const 0 convex_univ
    refine ⟨hconv, 0, 0, 0, ?_⟩
    rw [ADMM.isAdmmSaddlePoint_iff]
    have hind : ∀ w : NetworkVec 2 1, twoAgentProblem.indicatorSum w = 0 := fun w ↦ by
      rw [EdgeAgreementProblem.indicatorSum_eq_zero_iff]
      intro _
      exact Set.mem_univ _
    have hE0 : twoAgentProblem.compactE = 0 := by
      rw [EdgeAgreementProblem.compactE_def, twoAgent_stackedOffset_eq_zero, map_zero, map_zero]
      rfl
    have hfeas : twoAgentProblem.compactC 0 + compactD 2 1 0 - twoAgentProblem.compactE = 0 := by
      rw [map_zero, map_zero, hE0, add_zero, sub_self]
    refine ⟨fun y ↦ ?_, fun u w ↦ ?_⟩
    · simp only [ADMM.admmLagrangian_def, hfeas, hobj, hind, inner_zero_right, EReal.coe_zero,
        add_zero, le_rfl]
    · simp only [ADMM.admmLagrangian_def, hfeas, hobj, hind, inner_zero_left, inner_zero_right,
        EReal.coe_zero, add_zero, le_rfl]

private lemma twoAgent_edgeNeighborPenaltySqSum_eq (i : Fin 2)
    (xi : AgentVec 1) (xOther : NetworkVec 2 1) :
    twoAgentProblem.edgeNeighborPenaltySqSum i xi xOther =
      (∑ e : Fin 1 with twoAgentProblem.graph.src e = i,
        ‖twoAgentProblem.edgeData.edgeProjCLM e
          (xi - agentBlockCLM 2 1 (twoAgentProblem.graph.dst e) xOther -
            twoAgentProblem.edgeData.projOffset e)‖ ^ 2) +
      (∑ e : Fin 1 with twoAgentProblem.graph.dst e = i,
        ‖twoAgentProblem.edgeData.edgeProjCLM e
          (xi - agentBlockCLM 2 1 (twoAgentProblem.graph.src e) xOther +
            twoAgentProblem.edgeData.projOffset e)‖ ^ 2) :=
  rfl

private lemma twoAgent_edgeNeighborResidualSum_eq (i : Fin 2)
    (xi : AgentVec 1) (xOther : NetworkVec 2 1) :
    twoAgentProblem.edgeNeighborResidualSum i xi xOther =
      (∑ e : Fin 1 with twoAgentProblem.graph.src e = i,
        twoAgentProblem.edgeData.edgeProjCLM e
          (xi - agentBlockCLM 2 1 (twoAgentProblem.graph.dst e) xOther -
            twoAgentProblem.edgeData.projOffset e)) +
      (∑ e : Fin 1 with twoAgentProblem.graph.dst e = i,
        twoAgentProblem.edgeData.edgeProjCLM e
          (xi - agentBlockCLM 2 1 (twoAgentProblem.graph.src e) xOther +
            twoAgentProblem.edgeData.projOffset e)) :=
  rfl

/-- For `twoAgentProblem` with `ρ = 1` at `(x₀, z₀, λ₀, μ₀) = ((1, -1), (1, -1), 0, 0)`,
the parallel distributed ADMM update is satisfied by
`(x₁, z₁, λ₁, μ₁) = ((0, 0), (0, 0), 0, 0)`. -/
theorem jacobi_step_witness :
    twoAgentProblem.IsDistributedAdmmStep 1
      twoAgentInitState twoAgentInitState 0 0
      twoAgentJacobiNext twoAgentJacobiNext 0 0 := by
  have hnorm0 : ‖agentBlockCLM 2 1 0 twoAgentInitState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [twoAgentInitState]
  have hnorm1 : ‖agentBlockCLM 2 1 1 twoAgentInitState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [twoAgentInitState]
  have hxi0 : ∀ xi : AgentVec 1,
      ‖xi - agentBlockCLM 2 1 0 twoAgentInitState‖ ^ 2 = (xi.ofLp 0 - 1) ^ 2 := fun xi ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [twoAgentInitState]
  have hxi1 : ∀ xi : AgentVec 1,
      ‖xi - agentBlockCLM 2 1 1 twoAgentInitState‖ ^ 2 = (xi.ofLp 0 + 1) ^ 2 := fun xi ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [twoAgentInitState]
  have hproj0 : ∀ v : AgentVec 1, twoAgentProblem.edgeData.edgeProjCLM 0 v = v :=
    twoAgent_edgeProjCLM_eq_id
  have hsrc0 : (Finset.univ.filter (fun e : Fin 1 ↦ twoAgentProblem.graph.src e = 0)) = {0} := by
    decide
  have hsrc1 : (Finset.univ.filter (fun e : Fin 1 ↦ twoAgentProblem.graph.src e = 1)) = ∅ := by
    decide
  have hdst0 : (Finset.univ.filter (fun e : Fin 1 ↦ twoAgentProblem.graph.dst e = 0)) = ∅ := by
    decide
  have hdst1 : (Finset.univ.filter (fun e : Fin 1 ↦ twoAgentProblem.graph.dst e = 1)) = {0} := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i xi
    have hobj : ∀ v : AgentVec 1, twoAgentProblem.localObj i v = 0 := fun _ ↦ rfl
    simp only [hobj, map_zero, inner_zero_left, zero_add, twoAgent_jacobiNext_eq_zero,
      twoAgent_edgeNeighborPenaltySqSum_eq]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp only [hsrc0, hdst0, Finset.sum_singleton, Finset.sum_empty, add_zero,
        twoAgent_projOffset_eq_zero, sub_zero, zero_sub, norm_neg]
      have hdst : twoAgentProblem.graph.dst 0 = 1 := rfl
      rw [hdst, hproj0, hproj0, norm_neg, hnorm0, hnorm1, hxi0, hxi1]
      nlinarith [sq_nonneg (xi.ofLp 0)]
    · simp only [hsrc1, hdst1, Finset.sum_empty, Finset.sum_singleton, zero_add,
        twoAgent_projOffset_eq_zero, add_zero, zero_sub, norm_neg]
      have hsrc : twoAgentProblem.graph.src 0 = 0 := rfl
      rw [hsrc, hproj0, hproj0, norm_neg, hnorm0, hnorm1, hxi0, hxi1]
      nlinarith [sq_nonneg (xi.ofLp 0)]
  · intro i
    refine ⟨Set.mem_univ _, fun zi _ ↦ ?_⟩
    simp only [map_zero, smul_zero, add_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · simp
  · intro i
    simp only [map_zero, zero_add, twoAgent_jacobiNext_eq_zero,
      twoAgent_edgeNeighborResidualSum_eq]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp only [hsrc0, hdst0, Finset.sum_singleton, Finset.sum_empty, add_zero,
        twoAgent_projOffset_eq_zero, sub_self, map_zero]
    · simp only [hsrc1, hdst1, Finset.sum_empty, Finset.sum_singleton, zero_add,
        twoAgent_projOffset_eq_zero, add_zero, sub_self, map_zero]

private lemma twoAgent_residual_norm_sq (u : NetworkVec 2 1) :
    ‖twoAgentProblem.compactC u + compactD 2 1 twoAgentInitState - twoAgentProblem.compactE‖ ^ 2 =
      (u.ofLp (0, 0) - 1) ^ 2 + (u.ofLp (1, 0) + 1) ^ 2 +
        2 * (u.ofLp (0, 0) - u.ofLp (1, 0)) ^ 2 := by
  set r := twoAgentProblem.compactC u + compactD 2 1 twoAgentInitState - twoAgentProblem.compactE
  have hr_sq : ‖r‖ ^ 2 = ⟪r, r⟫_ℝ := (real_inner_self_eq_norm_sq r).symm
  rw [hr_sq, ← mkDualVec_dualFst_dualSnd r, mkDualVec_inner]
  have hadj : ∀ (w : EdgeVec 1 1) (j : Fin 2),
      ((twoAgentGraph.liftedIncidenceCLM 1).adjoint w).ofLp (j, 0) =
        if j = 0 then w.ofLp (0, 0) else -w.ofLp (0, 0) := by
    intro w j
    let ej : NetworkVec 2 1 :=
      WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = j then (1 : ℝ) else 0)
    have hinner :=
      ContinuousLinearMap.adjoint_inner_left (twoAgentGraph.liftedIncidenceCLM 1) ej w
    have hlhs : ⟪(twoAgentGraph.liftedIncidenceCLM 1).adjoint w, ej⟫_ℝ =
        ((twoAgentGraph.liftedIncidenceCLM 1).adjoint w).ofLp (j, 0) := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      fin_cases j <;> simp [ej]
    have hrhs : ⟪w, twoAgentGraph.liftedIncidenceCLM 1 ej⟫_ℝ =
        if j = 0 then w.ofLp (0, 0) else -w.ofLp (0, 0) := by
      have hH0 : ((twoAgentGraph.liftedIncidenceCLM 1 ej)).ofLp (0, 0) =
          (if (0 : Fin 2) = j then (1 : ℝ) else 0) - (if (1 : Fin 2) = j then 1 else 0) := by
        have hblk := congrArg (fun v ↦ v.ofLp 0)
          (twoAgentGraph.edgeBlockCLM_liftedIncidenceCLM 1 ej 0)
        simp only [edgeBlockCLM_apply, PiLp.sub_apply, agentBlockCLM_apply] at hblk
        change ((twoAgentGraph.liftedIncidenceCLM 1 ej)).ofLp (0, 0) =
          ej.ofLp (twoAgentGraph.src 0, 0) - ej.ofLp (twoAgentGraph.dst 0, 0)
        rw [hblk]
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hH0]
      fin_cases j <;> simp
    linarith
  have hoff : twoAgentProblem.edgeData.stackedOffset = 0 := by
    ext ⟨e, k⟩
    fin_cases e; fin_cases k
    have hblk := congrArg (fun v ↦ v.ofLp 0)
      (twoAgentProblem.edgeData.edgeBlockCLM_stackedOffset 0)
    simp only [edgeBlockCLM_apply] at hblk
    change twoAgentProblem.edgeData.stackedOffset.ofLp (0, 0) = (0 : EdgeVec 1 1).ofLp (0, 0)
    rw [hblk]
    simp [EdgeAgreementData.projOffset_def, twoAgentProblem, twoAgentEdgeData]
  have hproj : ∀ w : EdgeVec 1 1, twoAgentProblem.edgeData.blockProjCLM w = w := by
    intro w
    ext ⟨e, k⟩
    fin_cases e; fin_cases k
    have hblk := congrArg (fun v ↦ v.ofLp 0)
      (twoAgentProblem.edgeData.edgeBlockCLM_blockProjCLM w 0)
    simp only [edgeBlockCLM_apply] at hblk
    change (twoAgentProblem.edgeData.blockProjCLM w).ofLp (0, 0) = w.ofLp (0, 0)
    rw [hblk]
    have hE0 : twoAgentProblem.edgeData = twoAgentEdgeData := rfl
    rw [hE0]
    simpa using congrArg (fun v ↦ v.ofLp 0) (twoAgent_edgeProjCLM_eq_id (edgeBlockCLM 1 1 0 w))
  have hH_u : ((twoAgentGraph.liftedIncidenceCLM 1 u)).ofLp (0, 0) =
      u.ofLp (0, 0) - u.ofLp (1, 0) := by
    have hblk := congrArg (fun v ↦ v.ofLp 0)
      (twoAgentGraph.edgeBlockCLM_liftedIncidenceCLM 1 u 0)
    simp only [edgeBlockCLM_apply, PiLp.sub_apply, agentBlockCLM_apply] at hblk
    change ((twoAgentGraph.liftedIncidenceCLM 1 u)).ofLp (0, 0) =
      u.ofLp (twoAgentGraph.src 0, 0) - u.ofLp (twoAgentGraph.dst 0, 0)
    rw [hblk]
  have hr_fst : dualFstCLM 2 1 r = u - twoAgentInitState := by
    simp only [r, EdgeAgreementProblem.compactC_apply, compactD_apply,
      EdgeAgreementProblem.compactE_def, map_add, map_sub, dualFstCLM_mkDualVec]
    abel
  have hr_snd : dualSndCLM 2 1 r =
      (twoAgentGraph.liftedIncidenceCLM 1).adjoint (twoAgentGraph.liftedIncidenceCLM 1 u) := by
    have hP : twoAgentProblem.graph = twoAgentGraph := rfl
    simp only [r, EdgeAgreementProblem.compactC_apply, compactD_apply,
      EdgeAgreementProblem.compactE_def, map_add, map_sub, dualSndCLM_mkDualVec,
      add_zero, hproj, hP]
    have hE0 : twoAgentProblem.edgeData.stackedOffset = 0 := hoff
    rw [hE0, map_zero, sub_zero]
  have hr10 : (dualFstCLM 2 1 r).ofLp (0, 0) = u.ofLp (0, 0) - 1 := by
    rw [hr_fst]; simp [twoAgentInitState]
  have hr11 : (dualFstCLM 2 1 r).ofLp (1, 0) = u.ofLp (1, 0) + 1 := by
    rw [hr_fst]; simp [twoAgentInitState]
  have hr20 : (dualSndCLM 2 1 r).ofLp (0, 0) = u.ofLp (0, 0) - u.ofLp (1, 0) := by
    rw [hr_snd, hadj _ 0]; simp [hH_u]
  have hr21 : (dualSndCLM 2 1 r).ofLp (1, 0) = -(u.ofLp (0, 0) - u.ofLp (1, 0)) := by
    rw [hr_snd, hadj _ 1]; simp [hH_u]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
  rw [hr10, hr11, hr20, hr21]
  ring

/-- For `twoAgentProblem` with `ρ = 1` at `(z₀, y₀) = ((1, -1), (0, 0))`, the centralized
compact ADMM `x`-subproblem is uniquely minimized at
`twoAgentCentralizedNext = (1/5, -1/5)`. -/
theorem centralized_step_witness :
    ADMM.IsAdmmXMin twoAgentProblem.totalObj twoAgentProblem.compactC (compactD 2 1)
      twoAgentProblem.compactE 1 twoAgentInitState
      (mkDualVec 0 0) twoAgentCentralizedNext := by
  rw [ADMM.isAdmmXMin_iff]
  intro u
  have hobj : ∀ v : NetworkVec 2 1, twoAgentProblem.totalObj v = 0 := fun _ ↦ by
    simp [EdgeAgreementProblem.totalObj_def, twoAgentProblem]
  have hy0 : mkDualVec (0 : NetworkVec 2 1) (0 : NetworkVec 2 1) = 0 := by
    rw [← mkDualVec_dualFst_dualSnd (0 : DualVec 2 1), map_zero, map_zero]
  simp only [hobj, hy0, inner_zero_left, zero_add]
  rw [twoAgent_residual_norm_sq twoAgentCentralizedNext, twoAgent_residual_norm_sq u]
  have hc0 : twoAgentCentralizedNext.ofLp (0, 0) = (1 : ℝ) / 5 := by
    simp [twoAgentCentralizedNext]
  have hc1 : twoAgentCentralizedNext.ofLp (1, 0) = -(1 : ℝ) / 5 := by
    simp [twoAgentCentralizedNext]
  rw [hc0, hc1]
  set a : ℝ := u.ofLp (0, 0) - 1 / 5
  set b : ℝ := u.ofLp (1, 0) + 1 / 5
  have ha : u.ofLp (0, 0) = a + 1 / 5 := by ring
  have hb : u.ofLp (1, 0) = b - 1 / 5 := by ring
  rw [ha, hb]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]

/-- The parallel Jacobi `x`-update `(0, 0)` and the centralized ADMM `x`-minimizer `(1/5, -1/5)`
are distinct on `twoAgentProblem`. -/
theorem jacobi_ne_centralized : twoAgentJacobiNext ≠ twoAgentCentralizedNext := by
  intro h
  have h0 : twoAgentJacobiNext.ofLp (0, 0) = twoAgentCentralizedNext.ofLp (0, 0) :=
    congrArg (fun v ↦ v.ofLp (0, 0)) h
  simp [twoAgentJacobiNext, twoAgentCentralizedNext] at h0

private noncomputable def twoAgentBoxProblem (f : Fin 2 → AgentVec 1 → ℝ) :
    EdgeAgreementProblem 2 1 1 where
  graph := twoAgentGraph
  edgeData := twoAgentEdgeData
  localObj := f
  localSet _ := {v : AgentVec 1 | v.ofLp 0 ∈ Set.Icc (-10 : ℝ) 10}

private lemma splitObjReal_eq_totalObj {m mbar n : ℕ} (P : EdgeAgreementProblem m mbar n)
    {x z : NetworkVec m n} (hz : P.SatisfiesLocalSets z) :
    P.splitObjReal x z = P.totalObj x := by
  change P.totalObj x + (P.indicatorSum z).toReal = P.totalObj x
  rw [(P.indicatorSum_eq_zero_iff z).mpr hz, EReal.toReal_zero, add_zero]

private lemma twoAgentBox_neighbor_eq (f : Fin 2 → AgentVec 1 → ℝ)
    (xi : AgentVec 1) (xOther : NetworkVec 2 1) :
    ((twoAgentBoxProblem f).edgeNeighborResidualSum 0 xi xOther).ofLp 0 =
      xi.ofLp 0 - xOther.ofLp (1, 0) ∧
    ((twoAgentBoxProblem f).edgeNeighborResidualSum 1 xi xOther).ofLp 0 =
      xi.ofLp 0 - xOther.ofLp (0, 0) ∧
    (twoAgentBoxProblem f).edgeNeighborPenaltySqSum 0 xi xOther =
      (xi.ofLp 0 - xOther.ofLp (1, 0)) ^ 2 ∧
    (twoAgentBoxProblem f).edgeNeighborPenaltySqSum 1 xi xOther =
      (xi.ofLp 0 - xOther.ofLp (0, 0)) ^ 2 := by
  have hsrc0 : (Finset.univ.filter (fun e : Fin 1 ↦ twoAgentGraph.src e = 0)) = {0} := by decide
  have hsrc1 : (Finset.univ.filter (fun e : Fin 1 ↦ twoAgentGraph.src e = 1)) = ∅ := by decide
  have hdst0 : (Finset.univ.filter (fun e : Fin 1 ↦ twoAgentGraph.dst e = 0)) = ∅ := by decide
  have hdst1 : (Finset.univ.filter (fun e : Fin 1 ↦ twoAgentGraph.dst e = 1)) = {0} := by decide
  have hoff0 : twoAgentEdgeData.projOffset 0 = 0 := twoAgent_projOffset_eq_zero
  have hproj0 : ∀ v : AgentVec 1, twoAgentEdgeData.edgeProjCLM 0 v = v := twoAgent_edgeProjCLM_eq_id
  have hres_def : ∀ i : Fin 2, (twoAgentBoxProblem f).edgeNeighborResidualSum i xi xOther =
      (∑ e : Fin 1 with twoAgentGraph.src e = i,
        twoAgentEdgeData.edgeProjCLM e
          (xi - agentBlockCLM 2 1 (twoAgentGraph.dst e) xOther - twoAgentEdgeData.projOffset e)) +
      (∑ e : Fin 1 with twoAgentGraph.dst e = i,
        twoAgentEdgeData.edgeProjCLM e
          (xi - agentBlockCLM 2 1 (twoAgentGraph.src e) xOther +
            twoAgentEdgeData.projOffset e)) := fun _ ↦ rfl
  have hpen_def : ∀ i : Fin 2, (twoAgentBoxProblem f).edgeNeighborPenaltySqSum i xi xOther =
      (∑ e : Fin 1 with twoAgentGraph.src e = i,
        ‖twoAgentEdgeData.edgeProjCLM e
          (xi - agentBlockCLM 2 1 (twoAgentGraph.dst e) xOther -
            twoAgentEdgeData.projOffset e)‖ ^ 2) +
      (∑ e : Fin 1 with twoAgentGraph.dst e = i,
        ‖twoAgentEdgeData.edgeProjCLM e
          (xi - agentBlockCLM 2 1 (twoAgentGraph.src e) xOther +
            twoAgentEdgeData.projOffset e)‖ ^ 2) := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hres_def 0, hsrc0, hdst0]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero, hoff0, sub_zero, hproj0]; rfl
  · rw [hres_def 1, hsrc1, hdst1]
    simp only [Finset.sum_empty, Finset.sum_singleton, zero_add, hoff0, add_zero, hproj0]; rfl
  · rw [hpen_def 0, hsrc0, hdst0]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero, hoff0, sub_zero, hproj0,
      EuclideanSpace.norm_sq_eq]
    simp [twoAgentGraph, agentBlockCLM_apply]
  · rw [hpen_def 1, hsrc1, hdst1]
    simp only [Finset.sum_empty, Finset.sum_singleton, zero_add, hoff0, add_zero, hproj0,
      EuclideanSpace.norm_sq_eq]
    simp [twoAgentGraph, agentBlockCLM_apply]

private lemma twoAgentBox_isDistributedAdmmStep (f : Fin 2 → AgentVec 1 → ℝ)
    (ρ : ℝ) (xk muk xk1 muk1 : NetworkVec 2 1)
    (hx0 : ∀ xi : AgentVec 1,
      f 0 (agentBlockCLM 2 1 0 xk1) + (ρ / 2) * (xk1.ofLp (0, 0) - xk.ofLp (0, 0)) ^ 2 +
        muk.ofLp (0, 0) * (xk1.ofLp (0, 0) - xk.ofLp (1, 0)) +
        (ρ / 2) * (xk1.ofLp (0, 0) - xk.ofLp (1, 0)) ^ 2 ≤
      f 0 xi + (ρ / 2) * (xi.ofLp 0 - xk.ofLp (0, 0)) ^ 2 +
        muk.ofLp (0, 0) * (xi.ofLp 0 - xk.ofLp (1, 0)) +
        (ρ / 2) * (xi.ofLp 0 - xk.ofLp (1, 0)) ^ 2)
    (hx1 : ∀ xi : AgentVec 1,
      f 1 (agentBlockCLM 2 1 1 xk1) + (ρ / 2) * (xk1.ofLp (1, 0) - xk.ofLp (1, 0)) ^ 2 +
        muk.ofLp (1, 0) * (xk1.ofLp (1, 0) - xk.ofLp (0, 0)) +
        (ρ / 2) * (xk1.ofLp (1, 0) - xk.ofLp (0, 0)) ^ 2 ≤
      f 1 xi + (ρ / 2) * (xi.ofLp 0 - xk.ofLp (1, 0)) ^ 2 +
        muk.ofLp (1, 0) * (xi.ofLp 0 - xk.ofLp (0, 0)) +
        (ρ / 2) * (xi.ofLp 0 - xk.ofLp (0, 0)) ^ 2)
    (hz0 : xk1.ofLp (0, 0) ∈ Set.Icc (-10 : ℝ) 10)
    (hz1 : xk1.ofLp (1, 0) ∈ Set.Icc (-10 : ℝ) 10)
    (hmu0 : muk1.ofLp (0, 0) = muk.ofLp (0, 0) + (xk1.ofLp (0, 0) - xk1.ofLp (1, 0)))
    (hmu1 : muk1.ofLp (1, 0) = muk.ofLp (1, 0) + (xk1.ofLp (1, 0) - xk1.ofLp (0, 0))) :
    (twoAgentBoxProblem f).IsDistributedAdmmStep ρ xk xk 0 muk xk1 xk1 0 muk1 := by
  have hnorm_sub : ∀ (j : Fin 2) (xi : AgentVec 1),
      ‖xi - agentBlockCLM 2 1 j xk‖ ^ 2 = (xi.ofLp 0 - xk.ofLp (j, 0)) ^ 2 := fun j xi ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [agentBlockCLM_apply]
  have hinner_mu : ∀ (j : Fin 2) (xi : AgentVec 1),
      ⟪agentBlockCLM 2 1 j muk, (twoAgentBoxProblem f).edgeNeighborResidualSum j xi xk⟫_ℝ =
        muk.ofLp (j, 0) * ((twoAgentBoxProblem f).edgeNeighborResidualSum j xi xk).ofLp 0 := by
    intro j xi; rw [PiLp.inner_apply]; simp [agentBlockCLM_apply, mul_comm]
  refine ⟨?_, ?_, by simp, ?_⟩
  · intro i xi
    obtain ⟨hr0, hr1, hp0, hp1⟩ := twoAgentBox_neighbor_eq f xi xk
    obtain ⟨hr0', hr1', hp0', hp1'⟩ := twoAgentBox_neighbor_eq f (agentBlockCLM 2 1 i xk1) xk
    simp only [map_zero, inner_zero_left, add_zero]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [hinner_mu 0 _, hinner_mu 0 xi, hnorm_sub 0 _, hnorm_sub 0 xi, hr0', hr0, hp0', hp0]
      exact hx0 xi
    · rw [hinner_mu 1 _, hinner_mu 1 xi, hnorm_sub 1 _, hnorm_sub 1 xi, hr1', hr1, hp1', hp1]
      exact hx1 xi
  · intro i
    have hmem : agentBlockCLM 2 1 i xk1 ∈ (twoAgentBoxProblem f).localSet i := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa [twoAgentBoxProblem, agentBlockCLM_apply] using hz0
      · simpa [twoAgentBoxProblem, agentBlockCLM_apply] using hz1
    refine ⟨hmem, fun zi _ ↦ ?_⟩
    simp only [map_zero, smul_zero, add_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · intro i; ext r; fin_cases r
    obtain ⟨hr0, hr1, _, _⟩ := twoAgentBox_neighbor_eq f (agentBlockCLM 2 1 i xk1) xk1
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · change muk1.ofLp (0, 0) = muk.ofLp (0, 0) +
        ((twoAgentBoxProblem f).edgeNeighborResidualSum 0 (agentBlockCLM 2 1 0 xk1) xk1).ofLp 0
      rw [hr0, hmu0, agentBlockCLM_apply]
    · change muk1.ofLp (1, 0) = muk.ofLp (1, 0) +
        ((twoAgentBoxProblem f).edgeNeighborResidualSum 1 (agentBlockCLM 2 1 1 xk1) xk1).ofLp 0
      rw [hr1, hmu1, agentBlockCLM_apply]

private lemma twoAgentBox_quad_props (f : Fin 2 → AgentVec 1 → ℝ) (a b c : ℝ)
    (ha : 0 ≤ a) (hbc : b + c = 0)
    (hf0 : ∀ v, f 0 v = a * (v.ofLp 0) ^ 2 + b * v.ofLp 0)
    (hf1 : ∀ v, f 1 v = a * (v.ofLp 0) ^ 2 + c * v.ofLp 0) :
    let P := twoAgentBoxProblem f
    P.graph.graph.Connected ∧
    P.graph.IsEdgeBijection ∧
    IsConsistentEdgeAgreement P.graph P.edgeData ∧
    IsWellConfigured P.graph P.edgeData ∧
    (∀ i, IsClosed (P.localSet i)) ∧
    (∀ i, Convex ℝ (P.localSet i)) ∧
    (∀ i, (P.localSet i).Nonempty) ∧
    P.IsOptimal 0 ∧
    P.HasSaddlePoint ∧
    P.optimalObjValue = 0 := by
  intro P
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have htot_eq : ∀ u : NetworkVec 2 1, P.totalObj u =
      a * u.ofLp (0, 0) ^ 2 + b * u.ofLp (0, 0) +
      (a * u.ofLp (1, 0) ^ 2 + c * u.ofLp (1, 0)) := fun u ↦ by
    rw [EdgeAgreementProblem.totalObj_def, Fin.sum_univ_two]
    simp only [P, twoAgentBoxProblem]; rw [hf0, hf1]; rfl
  have hconv : ConvexOn ℝ Set.univ P.totalObj := by
    refine convexOn_iff_forall_pos.mpr ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
    rw [htot_eq, htot_eq, htot_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ht_eq : t = 1 - s := by linarith
    subst ht_eq
    have hst_nn : 0 ≤ a * s * (1 - s) := by positivity
    nlinarith [mul_nonneg hst_nn (sq_nonneg (u.ofLp (0, 0) - v.ofLp (0, 0))),
      mul_nonneg hst_nn (sq_nonneg (u.ofLp (1, 0) - v.ofLp (1, 0)))]
  have h0_sat : P.SatisfiesLocalSets 0 := fun i ↦ by
    change (0 : AgentVec 1).ofLp 0 ∈ Set.Icc (-10 : ℝ) 10; simp
  have h0_edge : P.SatisfiesEdgeAgreements 0 := fun e ↦ by
    fin_cases e; simp [P, twoAgentBoxProblem, twoAgentEdgeData]
  have h0_tot : P.totalObj 0 = 0 := by rw [htot_eq]; simp
  have h0_opt : P.IsOptimal 0 := by
    refine ⟨⟨h0_sat, h0_edge⟩, fun x ⟨_, hedge⟩ ↦ ?_⟩
    dsimp only [P, twoAgentBoxProblem, twoAgentEdgeData] at hedge
    have hed : x.ofLp (0, 0) = x.ofLp (1, 0) := by
      have h0 := congrArg (fun u : Fin 1 → ℝ ↦ u 0) (hedge 0)
      simp only [Matrix.one_mulVec, twoAgentGraph, PiLp.sub_apply, agentBlockCLM_apply,
        WithLp.ofLp_zero, Pi.zero_apply] at h0
      exact sub_eq_zero.mp h0
    rw [h0_tot, htot_eq, hed]
    have hsq : 0 ≤ a * x.ofLp (1, 0) ^ 2 + a * x.ofLp (1, 0) ^ 2 := by positivity
    have hbc' : b * x.ofLp (1, 0) + c * x.ofLp (1, 0) = 0 := by rw [← add_mul, hbc, zero_mul]
    linarith
  let muStar : NetworkVec 2 1 :=
    WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then -b else 0)
  have hsad : P.HasSaddlePoint := by
    refine ⟨hconv, 0, 0, mkDualVec 0 muStar, ?_⟩
    rw [ADMM.isAdmmSaddlePoint_iff]
    have hE0 : P.compactE = 0 := by
      rw [EdgeAgreementProblem.compactE_def]
      change mkDualVec 0 ((twoAgentGraph.liftedIncidenceCLM 1).adjoint
        (twoAgentEdgeData.blockProjCLM twoAgentProblem.edgeData.stackedOffset)) = 0
      rw [twoAgent_stackedOffset_eq_zero, map_zero, map_zero]; rfl
    have hfeas0 : P.compactC 0 + compactD 2 1 0 - P.compactE = 0 := by
      rw [map_zero, map_zero, hE0, add_zero, sub_self]
    have hind0 : P.indicatorSum 0 = 0 := (P.indicatorSum_eq_zero_iff 0).mpr h0_sat
    refine ⟨fun y ↦ ?_, fun u w ↦ ?_⟩
    · simp only [ADMM.admmLagrangian_def, hfeas0, hind0, h0_tot, inner_zero_right,
        EReal.coe_zero, add_zero, le_rfl]
    · have hind_nonneg : (0 : EReal) ≤ P.indicatorSum w := by
        rw [EdgeAgreementProblem.indicatorSum_def]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        by_cases hi : agentBlockCLM 2 1 i w ∈ P.localSet i
        · rw [VariationalAnalysis.charIndicator_of_mem hi]
        · rw [VariationalAnalysis.charIndicator_of_notMem hi]; exact le_top
      have hinner : ⟪mkDualVec 0 muStar, P.compactC u + compactD 2 1 w - P.compactE⟫_ℝ =
          -b * (u.ofLp (0, 0) - u.ofLp (1, 0)) := by
        rw [hE0, sub_zero, EdgeAgreementProblem.compactC_apply, compactD_apply]
        change ⟪mkDualVec 0 muStar, mkDualVec (u + -w)
          ((twoAgentGraph.liftedIncidenceCLM 1).adjoint
            (twoAgentEdgeData.blockProjCLM (twoAgentGraph.liftedIncidenceCLM 1 u)) + 0)⟫_ℝ = _
        rw [mkDualVec_inner, inner_zero_left, zero_add, add_zero,
          ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
        have hblk_proj := congrArg (fun v ↦ v.ofLp 0)
          (twoAgentEdgeData.edgeBlockCLM_blockProjCLM (twoAgentGraph.liftedIncidenceCLM 1 u) 0)
        have hblk_u := congrArg (fun v ↦ v.ofLp 0)
          (twoAgentGraph.edgeBlockCLM_liftedIncidenceCLM 1 u 0)
        have hblk_m := congrArg (fun v ↦ v.ofLp 0)
          (twoAgentGraph.edgeBlockCLM_liftedIncidenceCLM 1 muStar 0)
        simp only [edgeBlockCLM_apply, PiLp.sub_apply, agentBlockCLM_apply]
          at hblk_proj hblk_u hblk_m
        have hp : (twoAgentEdgeData.blockProjCLM
            (twoAgentGraph.liftedIncidenceCLM 1 u)).ofLp (0, 0) =
            u.ofLp (0, 0) - u.ofLp (1, 0) := by
          rw [hblk_proj, twoAgent_edgeProjCLM_eq_id]; exact hblk_u
        have hm : (twoAgentGraph.liftedIncidenceCLM 1 muStar).ofLp (0, 0) = -b := by
          rw [hblk_m]; simp [twoAgentGraph, muStar, h10]
        rw [hp, hm]; ring
      have hlow : 0 ≤ P.totalObj u + -b * (u.ofLp (0, 0) - u.ofLp (1, 0)) := by
        rw [htot_eq]
        have hsq : 0 ≤ a * u.ofLp (0, 0) ^ 2 + a * u.ofLp (1, 0) ^ 2 := by positivity
        have hbc' : b * u.ofLp (1, 0) + c * u.ofLp (1, 0) = 0 := by rw [← add_mul, hbc, zero_mul]
        linarith
      simp only [ADMM.admmLagrangian_def, hfeas0, hind0, h0_tot, inner_zero_right, EReal.coe_zero,
        add_zero, hinner]
      calc ((0 : ℝ) : EReal) = ((0 : ℝ) : EReal) + 0 := (add_zero _).symm
        _ ≤ ((P.totalObj u + -b * (u.ofLp (0, 0) - u.ofLp (1, 0)) : ℝ) : EReal) +
              P.indicatorSum w := add_le_add (EReal.coe_le_coe_iff.mpr hlow) hind_nonneg
        _ = (P.totalObj u : EReal) + P.indicatorSum w +
              ((-b * (u.ofLp (0, 0) - u.ofLp (1, 0)) : ℝ) : EReal) := by
            rw [EReal.coe_add, add_right_comm]
  have hopt_val : P.optimalObjValue = 0 := by
    have h0_mem : (0 : ℝ) ∈ { v : ℝ | ∃ x z : NetworkVec 2 1,
        P.SatisfiesLocalSets z ∧ x = z ∧ P.SatisfiesEdgeAgreements x ∧ v = P.splitObjReal x z } :=
      ⟨0, 0, h0_sat, rfl, h0_edge, by rw [splitObjReal_eq_totalObj P h0_sat, h0_tot]⟩
    have hlb : ∀ v ∈ { v : ℝ | ∃ x z : NetworkVec 2 1,
        P.SatisfiesLocalSets z ∧ x = z ∧ P.SatisfiesEdgeAgreements x ∧ v = P.splitObjReal x z },
        0 ≤ v := by
      rintro v ⟨x, z, hz_sat, hxz, hedge, rfl⟩
      rw [splitObjReal_eq_totalObj P hz_sat, ← h0_tot]
      exact h0_opt.2 x ⟨hxz ▸ hz_sat, hedge⟩
    exact le_antisymm (csInf_le ⟨0, hlb⟩ h0_mem) (le_csInf ⟨0, h0_mem⟩ hlb)
  let coord0 : AgentVec 1 →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨twoAgentGraph_connected, twoAgentGraph_isEdgeBijection, twoAgent_isConsistent,
    twoAgent_isWellConfigured,
    fun _ ↦ isClosed_Icc.preimage coord0.toContinuousLinearMap.continuous,
    fun _ ↦ (convex_Icc (-10 : ℝ) 10).linear_preimage coord0,
    fun i ↦ ⟨0, h0_sat i⟩, h0_opt, hsad, hopt_val⟩

/-- Two-agent strictly convex quadratic edge-agreement problem (`m = 2`, `m̄ = 1`, `n = 1`)
with `fᵢ(v) = v²`, box constraints `𝒳ᵢ = [-10, 10]`, `A₀₁ = [1]`, and `b₀₁ = 0`. -/
noncomputable def twoAgentQuadCounterProblem : EdgeAgreementProblem 2 1 1 where
  graph := twoAgentGraph
  edgeData := twoAgentEdgeData
  localObj _ v := (v.ofLp 0) ^ 2
  localSet _ := {v : AgentVec 1 | v.ofLp 0 ∈ Set.Icc (-10 : ℝ) 10}

/-- Stationary non-optimal primal state `x₀ = (-1, -1)` for `twoAgentQuadCounterProblem`. -/
noncomputable def twoAgentCounterState : NetworkVec 2 1 :=
  WithLp.toLp 2 (fun _ : Fin 2 × Fin 1 ↦ (-1 : ℝ))

/-- Stationary dual edge multiplier `μ₀ = (2, 2)` for `twoAgentQuadCounterProblem`. -/
noncomputable def twoAgentCounterMu : NetworkVec 2 1 :=
  WithLp.toLp 2 (fun _ : Fin 2 × Fin 1 ↦ (2 : ℝ))

/-- **Counterexample to Theorem 1 for the distributed rule**: on `twoAgentQuadCounterProblem`
(strictly convex smooth
quadratic objectives `fᵢ(v) = v²` and compact convex box constraints `[-10, 10]`), every standing
hypothesis of Theorem 1 holds with `ℓ* = 0`, yet the constant trajectory
`x_k = z_k = (-1, -1)`, `λ_k = 0`, `μ_k = (2, 2)` satisfies `IsDistributedAdmmStep` for all
`k` with `ρ = 1`, while `ℓ(x_k, z_k) = 2` does not converge to `ℓ* = 0` and `x_k` is not
optimal. -/
theorem theorem1_fails_for_distributed_rule :
    twoAgentQuadCounterProblem.graph.graph.Connected ∧
    twoAgentQuadCounterProblem.graph.IsEdgeBijection ∧
    IsConsistentEdgeAgreement twoAgentQuadCounterProblem.graph
      twoAgentQuadCounterProblem.edgeData ∧
    IsWellConfigured twoAgentQuadCounterProblem.graph twoAgentQuadCounterProblem.edgeData ∧
    (∀ i, IsClosed (twoAgentQuadCounterProblem.localSet i)) ∧
    (∀ i, Convex ℝ (twoAgentQuadCounterProblem.localSet i)) ∧
    (∀ i, (twoAgentQuadCounterProblem.localSet i).Nonempty) ∧
    twoAgentQuadCounterProblem.HasSolution ∧
    twoAgentQuadCounterProblem.HasSaddlePoint ∧
    twoAgentQuadCounterProblem.optimalObjValue = 0 ∧
    twoAgentQuadCounterProblem.SatisfiesLocalSets twoAgentCounterState ∧
    (∀ _ : ℕ, twoAgentQuadCounterProblem.IsDistributedAdmmStep 1
      twoAgentCounterState twoAgentCounterState 0 twoAgentCounterMu
      twoAgentCounterState twoAgentCounterState 0 twoAgentCounterMu) ∧
    ¬ Tendsto (fun _ : ℕ ↦
        twoAgentQuadCounterProblem.splitObjReal twoAgentCounterState twoAgentCounterState)
      atTop (𝓝 twoAgentQuadCounterProblem.optimalObjValue) ∧
    ¬ twoAgentQuadCounterProblem.IsOptimal twoAgentCounterState ∧
    ¬ ∃ xTil, Tendsto (fun _ : ℕ ↦ twoAgentCounterState) atTop (𝓝 xTil) ∧
      twoAgentQuadCounterProblem.IsOptimal xTil := by
  obtain ⟨hc, heb, hcon, hwc, hcl, hcv, hne, h0_opt, hsad, hopt⟩ :=
    twoAgentBox_quad_props twoAgentQuadCounterProblem.localObj 1 0 0 zero_le_one (by norm_num)
      (fun v ↦ by simp [twoAgentQuadCounterProblem]) (fun v ↦ by simp [twoAgentQuadCounterProblem])
  have hsat_x0 : twoAgentQuadCounterProblem.SatisfiesLocalSets twoAgentCounterState := fun i ↦ by
    change (agentBlockCLM 2 1 i twoAgentCounterState).ofLp 0 ∈ Set.Icc (-10 : ℝ) 10
    simp [twoAgentCounterState, agentBlockCLM_apply]; norm_num
  have hstep : twoAgentQuadCounterProblem.IsDistributedAdmmStep 1
      twoAgentCounterState twoAgentCounterState 0 twoAgentCounterMu
      twoAgentCounterState twoAgentCounterState 0 twoAgentCounterMu := by
    refine twoAgentBox_isDistributedAdmmStep twoAgentQuadCounterProblem.localObj 1
      twoAgentCounterState twoAgentCounterMu twoAgentCounterState twoAgentCounterMu
      (fun xi ↦ ?_) (fun xi ↦ ?_) (by simp [twoAgentCounterState]; norm_num)
      (by simp [twoAgentCounterState]; norm_num)
      (by simp [twoAgentCounterMu, twoAgentCounterState])
      (by simp [twoAgentCounterMu, twoAgentCounterState])
    · simp only [twoAgentQuadCounterProblem, twoAgentCounterState, twoAgentCounterMu,
        agentBlockCLM_apply, WithLp.ofLp_toLp]
      nlinarith [sq_nonneg (xi.ofLp 0 + 1)]
    · simp only [twoAgentQuadCounterProblem, twoAgentCounterState, twoAgentCounterMu,
        agentBlockCLM_apply, WithLp.ofLp_toLp]
      nlinarith [sq_nonneg (xi.ofLp 0 + 1)]
  have hsplit :
      twoAgentQuadCounterProblem.splitObjReal twoAgentCounterState twoAgentCounterState = 2 := by
    rw [splitObjReal_eq_totalObj _ hsat_x0, EdgeAgreementProblem.totalObj_def, Fin.sum_univ_two]
    simp [twoAgentQuadCounterProblem, twoAgentCounterState]; norm_num
  have hnot_tendsto : ¬ Tendsto (fun _ : ℕ ↦
      twoAgentQuadCounterProblem.splitObjReal twoAgentCounterState twoAgentCounterState)
      atTop (𝓝 twoAgentQuadCounterProblem.optimalObjValue) := by
    change ¬ Tendsto _ atTop
      (𝓝 (twoAgentBoxProblem twoAgentQuadCounterProblem.localObj).optimalObjValue)
    rw [hsplit, hopt, tendsto_const_nhds_iff]; norm_num
  have hnot_opt : ¬ twoAgentQuadCounterProblem.IsOptimal twoAgentCounterState := by
    intro hopt_x0
    have hle := hopt_x0.2 0 h0_opt.1
    rw [EdgeAgreementProblem.totalObj_def, EdgeAgreementProblem.totalObj_def,
      Fin.sum_univ_two, Fin.sum_univ_two] at hle
    simp [twoAgentQuadCounterProblem, twoAgentCounterState] at hle; norm_num at hle
  have hnot_lim_opt : ¬ ∃ xTil, Tendsto (fun _ : ℕ ↦ twoAgentCounterState) atTop (𝓝 xTil) ∧
      twoAgentQuadCounterProblem.IsOptimal xTil := by
    rintro ⟨xTil, hlim, hopt_til⟩
    exact hnot_opt ((tendsto_const_nhds_iff.mp hlim) ▸ hopt_til)
  exact ⟨hc, heb, hcon, hwc, hcl, hcv, hne, ⟨0, h0_opt⟩, hsad, hopt,
    hsat_x0, fun _ ↦ hstep, hnot_tendsto, hnot_opt, hnot_lim_opt⟩

/-- Two-agent strictly convex quadratic edge-agreement problem (`m = 2`, `m̄ = 1`, `n = 1`)
with `f₀(v) = (1/4) v² - (1/2) v`, `f₁(v) = (1/4) v² + (1/2) v`, `𝒳ᵢ = [-10, 10]`,
`A₀₁ = [1]`, and `b₀₁ = 0`. -/
noncomputable def twoAgentZeroInitProblem : EdgeAgreementProblem 2 1 1 where
  graph := twoAgentGraph
  edgeData := twoAgentEdgeData
  localObj i v :=
    if i = 0 then (1 / 4 : ℝ) * (v.ofLp 0) ^ 2 - (1 / 2 : ℝ) * v.ofLp 0
    else (1 / 4 : ℝ) * (v.ofLp 0) ^ 2 + (1 / 2 : ℝ) * v.ofLp 0
  localSet _ := {v : AgentVec 1 | v.ofLp 0 ∈ Set.Icc (-10 : ℝ) 10}

/-- Alternating consensus-violating primal state `(1/2, -1/2)` for `twoAgentZeroInitProblem`.
-/
noncomputable def twoAgentHalfAlt : NetworkVec 2 1 :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 / 2 : ℝ) else -(1 / 2))

/-- Primal trajectory `(x_k)` starting at `x₀ = (0, 0)` and oscillating between `(1/2, -1/2)`
and `(-1/2, 1/2)` under the distributed ADMM update with
`ρ = 1/4`. -/
noncomputable def twoAgentZeroInitX : ℕ → NetworkVec 2 1
  | 0 => 0
  | k + 1 => if Even k then twoAgentHalfAlt else -twoAgentHalfAlt

/-- Dual edge-multiplier trajectory `(μ_k)` starting at `μ₀ = (0, 0)` and oscillating
between `(1, -1)` and `(0, 0)` under the distributed ADMM update with `ρ = 1/4`. -/
noncomputable def twoAgentZeroInitMu : ℕ → NetworkVec 2 1
  | 0 => 0
  | k + 1 => if Even k then twoAgentInitState else 0

private lemma twoAgentZeroInit_step (x0In x1In mu0In mu1In x0Out x1Out mu0Out mu1Out : ℝ)
    (hx0_eq : x0Out = (2 + x0In + x1In - 4 * mu0In) / 4)
    (hx1_eq : x1Out = (-2 + x0In + x1In - 4 * mu1In) / 4)
    (hz0 : x0Out ∈ Set.Icc (-10 : ℝ) 10)
    (hz1 : x1Out ∈ Set.Icc (-10 : ℝ) 10)
    (hmu0 : mu0Out = mu0In + (x0Out - x1Out))
    (hmu1 : mu1Out = mu1In + (x1Out - x0Out)) :
    let vec2 : ℝ → ℝ → NetworkVec 2 1 := fun a b ↦
      WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then a else b)
    twoAgentZeroInitProblem.IsDistributedAdmmStep (1 / 4)
      (vec2 x0In x1In) (vec2 x0In x1In) 0 (vec2 mu0In mu1In)
      (vec2 x0Out x1Out) (vec2 x0Out x1Out) 0 (vec2 mu0Out mu1Out) := by
  intro vec2
  subst hx0_eq hx1_eq
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  refine twoAgentBox_isDistributedAdmmStep twoAgentZeroInitProblem.localObj (1 / 4)
    (vec2 x0In x1In) (vec2 mu0In mu1In) _ (vec2 mu0Out mu1Out)
    (fun xi ↦ ?_) (fun xi ↦ ?_) ?_ ?_ ?_ ?_
  · simp only [twoAgentZeroInitProblem, vec2, agentBlockCLM_apply, h10, ↓reduceIte]
    nlinarith [sq_nonneg (xi.ofLp 0 - (2 + x0In + x1In - 4 * mu0In) / 4)]
  · simp only [twoAgentZeroInitProblem, vec2, agentBlockCLM_apply, h10, ↓reduceIte]
    nlinarith [sq_nonneg (xi.ofLp 0 - (-2 + x0In + x1In - 4 * mu1In) / 4)]
  · simpa [vec2] using hz0
  · simpa [vec2] using hz1
  · simp [vec2, hmu0]
  · simp [vec2, hmu1]

private lemma eq_of_tendsto_odd_even {α : Type*} [TopologicalSpace α] [T2Space α]
    {u : ℕ → α} {a : α} (c₁ c₂ : α) (h : Tendsto u atTop (𝓝 a))
    (h1 : ∀ m : ℕ, u (2 * m + 1) = c₁) (h2 : ∀ m : ℕ, u (2 * m + 2) = c₂) :
    c₁ = c₂ := by
  have hmono1 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
  have hmono2 : Tendsto (fun m : ℕ ↦ 2 * m + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
  exact (tendsto_const_nhds_iff.mp ((h.comp hmono1).congr fun m ↦ h1 m)).trans
    (tendsto_const_nhds_iff.mp ((h.comp hmono2).congr fun m ↦ h2 m)).symm

/-- **All-zero initialization counterexample to Theorem 1 for the
distributed rule**: on `twoAgentZeroInitProblem` (smooth
strictly convex quadratics and compact convex box constraints `[-10, 10]`), every standing
hypothesis of Theorem 1 holds with `ℓ* = 0`, yet starting from `(x₀, z₀, λ₀, μ₀) = (0, 0, 0, 0)`
with `ρ = 1/4`, the distributed update trajectory oscillates between `(1/2, -1/2)` and
`(-1/2, 1/2)`, violating edge-residual convergence, objective convergence, and iterate
convergence. -/
theorem theorem1_fails_for_distributed_rule_zero_init :
    twoAgentZeroInitProblem.graph.graph.Connected ∧
    twoAgentZeroInitProblem.graph.IsEdgeBijection ∧
    IsConsistentEdgeAgreement twoAgentZeroInitProblem.graph twoAgentZeroInitProblem.edgeData ∧
    IsWellConfigured twoAgentZeroInitProblem.graph twoAgentZeroInitProblem.edgeData ∧
    (∀ i, IsClosed (twoAgentZeroInitProblem.localSet i)) ∧
    (∀ i, Convex ℝ (twoAgentZeroInitProblem.localSet i)) ∧
    (∀ i, (twoAgentZeroInitProblem.localSet i).Nonempty) ∧
    twoAgentZeroInitProblem.HasSolution ∧
    twoAgentZeroInitProblem.HasSaddlePoint ∧
    twoAgentZeroInitProblem.optimalObjValue = 0 ∧
    twoAgentZeroInitX 0 = 0 ∧
    twoAgentZeroInitMu 0 = 0 ∧
    (∀ k : ℕ, twoAgentZeroInitProblem.SatisfiesLocalSets (twoAgentZeroInitX k)) ∧
    (∀ k : ℕ, twoAgentZeroInitProblem.IsDistributedAdmmStep (1 / 4)
      (twoAgentZeroInitX k) (twoAgentZeroInitX k) 0 (twoAgentZeroInitMu k)
      (twoAgentZeroInitX (k + 1)) (twoAgentZeroInitX (k + 1)) 0 (twoAgentZeroInitMu (k + 1))) ∧
    ¬ Tendsto (fun k : ℕ ↦
        (twoAgentZeroInitProblem.edgeData.mat 0) *ᵥ
          (agentBlockCLM 2 1 (twoAgentZeroInitProblem.graph.src 0) (twoAgentZeroInitX k) -
            agentBlockCLM 2 1 (twoAgentZeroInitProblem.graph.dst 0) (twoAgentZeroInitX k)).ofLp -
          (twoAgentZeroInitProblem.edgeData.rhs 0).ofLp) atTop (𝓝 0) ∧
    ¬ Tendsto (fun k : ℕ ↦
        twoAgentZeroInitProblem.splitObjReal (twoAgentZeroInitX k) (twoAgentZeroInitX k))
      atTop (𝓝 twoAgentZeroInitProblem.optimalObjValue) ∧
    ¬ ∃ xTil, Tendsto twoAgentZeroInitX atTop (𝓝 xTil) := by
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  obtain ⟨hc, heb, hcon, hwc, hcl, hcv, hne, h0_opt, hsad, hopt⟩ :=
    twoAgentBox_quad_props twoAgentZeroInitProblem.localObj (1 / 4) (-(1 / 2)) (1 / 2)
      (by norm_num) (by norm_num)
      (fun v ↦ by simp only [twoAgentZeroInitProblem, ↓reduceIte]; ring)
      (fun v ↦ by simp [twoAgentZeroInitProblem, h10])
  have hsat : ∀ k : ℕ, twoAgentZeroInitProblem.SatisfiesLocalSets (twoAgentZeroInitX k) := by
    intro k i
    change (agentBlockCLM 2 1 i (twoAgentZeroInitX k)).ofLp 0 ∈ Set.Icc (-10 : ℝ) 10
    rw [agentBlockCLM_apply]
    rcases k with _ | k
    · simp [twoAgentZeroInitX]
    · by_cases hk : Even k
      · simp only [twoAgentZeroInitX, hk, ↓reduceIte, twoAgentHalfAlt, WithLp.ofLp_toLp,
          Set.mem_Icc]
        fin_cases i <;> norm_num
      · simp only [twoAgentZeroInitX, hk, ↓reduceIte, PiLp.neg_apply, twoAgentHalfAlt,
          Set.mem_Icc]
        fin_cases i <;> norm_num
  have hvec_zero : (0 : NetworkVec 2 1) =
      WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then 0 else 0) := by
    ext ⟨i, r⟩; fin_cases i <;> rfl
  have hvec_minus : (-twoAgentHalfAlt : NetworkVec 2 1) =
      WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then -(1 / 2) else 1 / 2) := by
    ext ⟨i, r⟩; fin_cases i <;> simp [twoAgentHalfAlt]
  have hstep : ∀ k : ℕ, twoAgentZeroInitProblem.IsDistributedAdmmStep (1 / 4)
      (twoAgentZeroInitX k) (twoAgentZeroInitX k) 0 (twoAgentZeroInitMu k)
      (twoAgentZeroInitX (k + 1)) (twoAgentZeroInitX (k + 1)) 0 (twoAgentZeroInitMu (k + 1)) := by
    intro k
    rcases k with _ | k
    · have h := twoAgentZeroInit_step 0 0 0 0 (1 / 2) (-(1 / 2)) 1 (-1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      dsimp only at h; rw [← hvec_zero] at h; exact h
    · by_cases hk : Even k
      · have hnot : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk.add_one
        have h := twoAgentZeroInit_step (1 / 2) (-(1 / 2)) 1 (-1) (-(1 / 2)) (1 / 2) 0 0
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simp only [twoAgentZeroInitX, twoAgentZeroInitMu, hk, hnot, ↓reduceIte]
        dsimp only at h; rw [← hvec_minus, ← hvec_zero] at h; exact h
      · have hev : Even (k + 1) := Nat.not_even_iff_odd.mp hk |>.add_one
        have h := twoAgentZeroInit_step (-(1 / 2)) (1 / 2) 0 0 (1 / 2) (-(1 / 2)) 1 (-1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simp only [twoAgentZeroInitX, twoAgentZeroInitMu, hk, hev, ↓reduceIte]
        dsimp only at h; rw [← hvec_minus, ← hvec_zero] at h; exact h
  have hx_odd : ∀ m : ℕ, twoAgentZeroInitX (2 * m + 1) = twoAgentHalfAlt := fun m ↦ by
    simp [twoAgentZeroInitX]
  have hx_even : ∀ m : ℕ, twoAgentZeroInitX (2 * m + 2) = -twoAgentHalfAlt := fun m ↦ by
    have hnot : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    simp [twoAgentZeroInitX, hnot]
  have hnot_res : ¬ Tendsto (fun k : ℕ ↦
      (twoAgentZeroInitProblem.edgeData.mat 0) *ᵥ
        (agentBlockCLM 2 1 (twoAgentZeroInitProblem.graph.src 0) (twoAgentZeroInitX k) -
          agentBlockCLM 2 1 (twoAgentZeroInitProblem.graph.dst 0) (twoAgentZeroInitX k)).ofLp -
        (twoAgentZeroInitProblem.edgeData.rhs 0).ofLp) atTop (𝓝 0) := by
    intro hlim
    have hres_eq : ∀ x : NetworkVec 2 1,
        (twoAgentZeroInitProblem.edgeData.mat 0) *ᵥ
          (agentBlockCLM 2 1 (twoAgentZeroInitProblem.graph.src 0) x -
            agentBlockCLM 2 1 (twoAgentZeroInitProblem.graph.dst 0) x).ofLp -
          (twoAgentZeroInitProblem.edgeData.rhs 0).ofLp =
        (fun _ : Fin 1 ↦ x.ofLp (0, 0) - x.ofLp (1, 0)) := fun x ↦ by
      dsimp only [twoAgentZeroInitProblem, twoAgentBoxProblem, twoAgentEdgeData, twoAgentGraph]
      rw [Matrix.one_mulVec]; ext i
      rcases (show i = 0 by omega) with rfl
      change (agentBlockCLM 2 1 0 x - agentBlockCLM 2 1 1 x).ofLp 0 - (0 : AgentVec 1).ofLp 0 = _
      rw [PiLp.sub_apply, agentBlockCLM_apply, agentBlockCLM_apply, PiLp.zero_apply, sub_zero]
    have hlim' := hlim.congr (fun k ↦ hres_eq (twoAgentZeroInitX k))
    let rPlus : Fin 1 → ℝ := fun _ ↦ 1
    let rMinus : Fin 1 → ℝ := fun _ ↦ -1
    have heq := eq_of_tendsto_odd_even rPlus rMinus hlim'
      (fun m ↦ by rw [hx_odd m]; ext i; simp [twoAgentHalfAlt, rPlus, h10]; norm_num)
      (fun m ↦ by rw [hx_even m]; ext i; simp [twoAgentHalfAlt, rMinus, h10]; norm_num)
    have h0 := congrArg (fun v ↦ v 0) heq; norm_num [rPlus, rMinus] at h0
  have hnot_obj : ¬ Tendsto (fun k : ℕ ↦
      twoAgentZeroInitProblem.splitObjReal (twoAgentZeroInitX k) (twoAgentZeroInitX k))
      atTop (𝓝 twoAgentZeroInitProblem.optimalObjValue) := by
    change ¬ Tendsto _ atTop
      (𝓝 (twoAgentBoxProblem twoAgentZeroInitProblem.localObj).optimalObjValue)
    rw [hopt]; intro hlim
    have heq := eq_of_tendsto_odd_even (-(3 / 8 : ℝ)) (5 / 8 : ℝ) hlim
      (fun m ↦ by
        rw [splitObjReal_eq_totalObj _ (hsat (2 * m + 1)), hx_odd m,
          EdgeAgreementProblem.totalObj_def, Fin.sum_univ_two]
        simp [twoAgentZeroInitProblem, agentBlockCLM_apply, twoAgentHalfAlt, h10]; norm_num)
      (fun m ↦ by
        rw [splitObjReal_eq_totalObj _ (hsat (2 * m + 2)), hx_even m,
          EdgeAgreementProblem.totalObj_def, Fin.sum_univ_two]
        simp [twoAgentZeroInitProblem, agentBlockCLM_apply, twoAgentHalfAlt, h10]; norm_num)
    norm_num at heq
  have hnot_x : ¬ ∃ xTil, Tendsto twoAgentZeroInitX atTop (𝓝 xTil) := by
    rintro ⟨xTil, hlim⟩
    have heq := eq_of_tendsto_odd_even twoAgentHalfAlt (-twoAgentHalfAlt) hlim hx_odd hx_even
    have h0 := congrArg (fun v : NetworkVec 2 1 ↦ v.ofLp (0, 0)) heq
    simp [twoAgentHalfAlt] at h0; norm_num at h0
  exact ⟨hc, heb, hcon, hwc, hcl, hcv, hne, ⟨0, h0_opt⟩, hsad, hopt,
    rfl, rfl, hsat, hstep, hnot_res, hnot_obj, hnot_x⟩

end JacobiVsCentralized

/-! ### 2. Lemma 5 failure at `k = 0` (`main_new.tex:560–565, 656`) -/

section Lemma5AtZero

/-- Single-agent edgeless graph (`m = 1`, `m̄ = 0`). -/
def singleAgentGraph : OrientedGraph 1 0 where
  graph := ⊥
  src e := Fin.elim0 e
  dst e := Fin.elim0 e
  adj e := Fin.elim0 e

/-- Empty edge-agreement data on `0` edges (`m̄ = 0`, `n = 1`). -/
noncomputable def emptyEdgeData : EdgeAgreementData 0 1 where
  dim e := Fin.elim0 e
  mat e := Fin.elim0 e
  rhs e := Fin.elim0 e
  gram_invertible e := Fin.elim0 e

/-- Single-agent problem with `f(x) = -2 x` and `𝒳 = (-∞, 2]`. -/
noncomputable def oneAgentIicProblem : EdgeAgreementProblem 1 0 1 where
  graph := singleAgentGraph
  edgeData := emptyEdgeData
  localObj _ v := -2 * v.ofLp 0
  localSet _ := {v : AgentVec 1 | v.ofLp 0 ≤ 2}

/-- Scalar network vector `(c) ∈ ℝ^(1 × 1)` for the `k = 0` Lemma 5 counterexample. -/
noncomputable def scalarNet1 (c : ℝ) : NetworkVec 1 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 × Fin 1 ↦ c)

/-- Scalar dual vector `((c), 0)` for the `k = 0` Lemma 5 counterexample. -/
noncomputable def scalarDual1 (c : ℝ) : DualVec 1 1 :=
  mkDualVec (scalarNet1 c) 0

private lemma oneAgent_totalObj (u : NetworkVec 1 1) :
    oneAgentIicProblem.totalObj u = -2 * u.ofLp (0, 0) := by
  simp [EdgeAgreementProblem.totalObj_def, oneAgentIicProblem]

private lemma oneAgent_compactC (u : NetworkVec 1 1) :
    oneAgentIicProblem.compactC u = mkDualVec u 0 := by
  rw [EdgeAgreementProblem.compactC_apply]
  have h0 : (oneAgentIicProblem.graph.liftedIncidenceCLM 1).adjoint
      (oneAgentIicProblem.edgeData.blockProjCLM
        (oneAgentIicProblem.graph.liftedIncidenceCLM 1 u)) = 0 := by
    ext ⟨i, r⟩
    have hzero : oneAgentIicProblem.edgeData.blockProjCLM
        (oneAgentIicProblem.graph.liftedIncidenceCLM 1 u) = 0 := by
      ext ⟨e, _⟩
      exact Fin.elim0 e
    rw [hzero, map_zero, PiLp.zero_apply]
  exact congrArg (mkDualVec u) h0

private lemma oneAgent_compactE : oneAgentIicProblem.compactE = mkDualVec 0 0 := by
  rw [EdgeAgreementProblem.compactE_def]
  have h0 : (oneAgentIicProblem.graph.liftedIncidenceCLM 1).adjoint
      (oneAgentIicProblem.edgeData.blockProjCLM oneAgentIicProblem.edgeData.stackedOffset) = 0 := by
    have hzero :
        oneAgentIicProblem.edgeData.blockProjCLM oneAgentIicProblem.edgeData.stackedOffset = 0 := by
      ext ⟨e, _⟩
      exact Fin.elim0 e
    rw [hzero, map_zero]
  exact congrArg (mkDualVec 0) h0

private lemma oneAgent_res_norm_sq (a b : ℝ) :
    ‖oneAgentIicProblem.compactC (scalarNet1 a) + compactD 1 1 (scalarNet1 b) -
      oneAgentIicProblem.compactE‖ ^ 2 = (a - b) ^ 2 := by
  set r := oneAgentIicProblem.compactC (scalarNet1 a) + compactD 1 1 (scalarNet1 b) -
    oneAgentIicProblem.compactE
  rw [← real_inner_self_eq_norm_sq, ← mkDualVec_dualFst_dualSnd r, mkDualVec_inner]
  have h1 : dualFstCLM 1 1 r = scalarNet1 a - scalarNet1 b := by
    simp only [r, oneAgent_compactC, compactD_apply, oneAgent_compactE,
      map_add, map_sub, dualFstCLM_mkDualVec]
    abel
  have h2 : dualSndCLM 1 1 r = 0 := by
    simp only [r, oneAgent_compactC, compactD_apply, oneAgent_compactE,
      map_add, map_sub, dualSndCLM_mkDualVec]
    abel
  rw [h1, h2, inner_zero_left, add_zero, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, scalarNet1]
  ring

private lemma oneAgent_inner_dual (c a b : ℝ) :
    ⟪scalarDual1 c, oneAgentIicProblem.compactC (scalarNet1 a) +
      compactD 1 1 (scalarNet1 b) - oneAgentIicProblem.compactE⟫_ℝ = c * (a - b) := by
  set r := oneAgentIicProblem.compactC (scalarNet1 a) + compactD 1 1 (scalarNet1 b) -
    oneAgentIicProblem.compactE
  rw [← mkDualVec_dualFst_dualSnd r, scalarDual1, mkDualVec_inner]
  have h1 : dualFstCLM 1 1 r = scalarNet1 a - scalarNet1 b := by
    simp only [r, oneAgent_compactC, compactD_apply, oneAgent_compactE,
      map_add, map_sub, dualFstCLM_mkDualVec]
    abel
  rw [h1, inner_zero_left, add_zero, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, scalarNet1]
  ring

private lemma oneAgent_indicatorSum_of_le (c : ℝ) (hc : c ≤ 2) :
    oneAgentIicProblem.indicatorSum (scalarNet1 c) = 0 := by
  rw [EdgeAgreementProblem.indicatorSum_eq_zero_iff]
  intro i
  fin_cases i
  simp [oneAgentIicProblem, scalarNet1, hc]

private lemma oneAgent_indicatorSum_of_gt (c : ℝ) (hc : ¬ c ≤ 2) :
    oneAgentIicProblem.indicatorSum (scalarNet1 c) = ⊤ := by
  by_contra hne
  have hmem := (oneAgentIicProblem.indicatorSum_ne_top_iff (scalarNet1 c)).mp hne 0
  simp [oneAgentIicProblem, scalarNet1, hc] at hmem

/-- Primal `x`-iterate trajectory `(0, -8, 4, 2, 2, …)` for the `k = 0` Lemma 5 counterexample. -/
noncomputable def lemma5X : ℕ → NetworkVec 1 1
  | 0 => scalarNet1 0
  | 1 => scalarNet1 (-8)
  | 2 => scalarNet1 4
  | _ + 3 => scalarNet1 2

/-- Primal `z`-iterate trajectory `(0, 2, 2, …)` for the `k = 0` Lemma 5 counterexample. -/
noncomputable def lemma5Z : ℕ → NetworkVec 1 1
  | 0 => scalarNet1 0
  | _ + 1 => scalarNet1 2

/-- Dual `y`-iterate trajectory `(10, 0, 2, 2, …)` for the `k = 0` Lemma 5 counterexample. -/
noncomputable def lemma5Y : ℕ → DualVec 1 1
  | 0 => scalarDual1 10
  | 1 => scalarDual1 0
  | _ + 2 => scalarDual1 2

private lemma oneAgent_xmin_of_eq (zVal lamVal xVal : ℝ) (hx : xVal = zVal + 2 - lamVal) :
    ADMM.IsAdmmXMin oneAgentIicProblem.totalObj oneAgentIicProblem.compactC (compactD 1 1)
      oneAgentIicProblem.compactE 1
      (scalarNet1 zVal) (scalarDual1 lamVal) (scalarNet1 xVal) := by
  rw [ADMM.isAdmmXMin_iff]
  intro u
  have hu : u = scalarNet1 (u.ofLp (0, 0)) := by
    ext ⟨i, r⟩; fin_cases i; fin_cases r; rfl
  have hinnerC : ∀ a : ℝ,
      ⟪scalarDual1 lamVal, oneAgentIicProblem.compactC (scalarNet1 a)⟫_ℝ = lamVal * a := by
    intro a
    rw [oneAgent_compactC, scalarDual1, mkDualVec_inner, inner_zero_left, add_zero,
      PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, scalarNet1]
    ring
  rw [hu, oneAgent_totalObj, oneAgent_totalObj, hinnerC, hinnerC,
    oneAgent_res_norm_sq, oneAgent_res_norm_sq]
  simp only [scalarNet1]
  subst hx
  nlinarith [sq_nonneg (u.ofLp (0, 0) - (zVal + 2 - lamVal))]

private lemma oneAgent_zmin_two (xVal lamVal : ℝ) (hge : 2 ≤ xVal + lamVal) :
    ADMM.IsAdmmZMin oneAgentIicProblem.indicatorSum oneAgentIicProblem.compactC (compactD 1 1)
      oneAgentIicProblem.compactE 1
      (scalarNet1 xVal) (scalarDual1 lamVal) (scalarNet1 2) := by
  rw [ADMM.isAdmmZMin_iff]
  intro w
  have hw : w = scalarNet1 (w.ofLp (0, 0)) := by
    ext ⟨i, r⟩; fin_cases i; fin_cases r; rfl
  rw [hw, oneAgent_indicatorSum_of_le 2 (by norm_num), zero_add]
  by_cases hwle : w.ofLp (0, 0) ≤ 2
  · rw [oneAgent_indicatorSum_of_le _ hwle, zero_add, EReal.coe_le_coe_iff]
    have hinner : ∀ b : ℝ,
        ⟪scalarDual1 lamVal, compactD 1 1 (scalarNet1 b)⟫_ℝ = -lamVal * b := by
      intro b
      rw [scalarDual1, compactD_apply, mkDualVec_inner, inner_zero_left, add_zero,
        PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, PiLp.neg_apply, scalarNet1]
      ring
    rw [hinner 2, hinner (w.ofLp (0, 0)), oneAgent_res_norm_sq, oneAgent_res_norm_sq]
    nlinarith [sq_nonneg (w.ofLp (0, 0) - 2)]
  · rw [oneAgent_indicatorSum_of_gt _ hwle, EReal.top_add_coe]
    exact le_top

private lemma oneAgent_dual_step (xVal zVal lamVal : ℝ) :
    scalarDual1 (lamVal + (xVal - zVal)) =
      ADMM.admmDualUpdate oneAgentIicProblem.compactC (compactD 1 1)
        oneAgentIicProblem.compactE 1
        (scalarNet1 xVal) (scalarNet1 zVal) (scalarDual1 lamVal) := by
  rw [ADMM.admmDualUpdate_def, one_smul]
  rw [← mkDualVec_dualFst_dualSnd (scalarDual1 (lamVal + (xVal - zVal))),
    ← mkDualVec_dualFst_dualSnd (scalarDual1 lamVal +
      (oneAgentIicProblem.compactC (scalarNet1 xVal) + compactD 1 1 (scalarNet1 zVal) -
        oneAgentIicProblem.compactE))]
  congr 1
  · ext ⟨i, r⟩; fin_cases i; fin_cases r
    simp [scalarDual1, compactD_apply, scalarNet1]
    ring
  · simp only [scalarDual1, oneAgent_compactC, compactD_apply, oneAgent_compactE,
      map_add, map_sub, dualSndCLM_mkDualVec]
    abel

/-- **Counterexample to Lemma 5 at `k = 0`**:
on `oneAgentIicProblem` (`m = 1, m̄ = 0, n = 1, ρ = 1`), `(x*, z*, y*) = (2, 2, (2, 0))` is a
saddle point and `(lemma5X, lemma5Z, lemma5Y)` is an exact compact ADMM trajectory starting at
`(x₀, z₀, y₀) = (0, 0, (10, 0))` with `z_k ∈ 𝒳` for all `k`, yet
`V₁ = 4 > -36 = V₀ - ‖r₁‖² - ‖D(z₁ - z₀)‖²`. -/
theorem lemma5_fails_at_zero :
    (∀ k, oneAgentIicProblem.SatisfiesLocalSets (lemma5Z k)) ∧
    ADMM.IsAdmmSaddlePoint (fun u ↦ (oneAgentIicProblem.totalObj u : EReal))
      oneAgentIicProblem.indicatorSum oneAgentIicProblem.compactC (compactD 1 1)
      oneAgentIicProblem.compactE (scalarNet1 2) (scalarNet1 2) (scalarDual1 2) ∧
    oneAgentIicProblem.IsCompactAdmmTraj 1 lemma5X lemma5Z lemma5Y ∧
    ¬ (ADMM.admmLyapunovEnergy (compactD 1 1) 1 (scalarNet1 2) (scalarDual1 2)
          (lemma5Z 1) (lemma5Y 1) ≤
        ADMM.admmLyapunovEnergy (compactD 1 1) 1 (scalarNet1 2) (scalarDual1 2)
          (lemma5Z 0) (lemma5Y 0) -
        1 * ‖oneAgentIicProblem.residual (lemma5X 1) (lemma5Z 1)‖ ^ 2 -
        1 * ‖compactD 1 1 (lemma5Z 1 - lemma5Z 0)‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i
    fin_cases i
    cases k with
    | zero =>
      change (agentBlockCLM 1 1 0 (scalarNet1 0)).ofLp 0 ≤ 2
      rw [agentBlockCLM_apply]
      simp [scalarNet1]
    | succ _ =>
      change (agentBlockCLM 1 1 0 (scalarNet1 2)).ofLp 0 ≤ 2
      rw [agentBlockCLM_apply]
      simp [scalarNet1]
  · rw [ADMM.isAdmmSaddlePoint_iff]
    have hfeas : oneAgentIicProblem.compactC (scalarNet1 2) + compactD 1 1 (scalarNet1 2) -
        oneAgentIicProblem.compactE = 0 := by
      rw [← mkDualVec_dualFst_dualSnd (oneAgentIicProblem.compactC (scalarNet1 2) +
        compactD 1 1 (scalarNet1 2) - oneAgentIicProblem.compactE),
        ← mkDualVec_dualFst_dualSnd (0 : DualVec 1 1)]
      congr 1
      · ext ⟨i, r⟩; fin_cases i; fin_cases r
        simp [compactD_apply, scalarNet1]
      · simp only [oneAgent_compactC, compactD_apply, oneAgent_compactE,
          map_add, map_sub, dualSndCLM_mkDualVec, map_zero]
        abel
    have hind2 : oneAgentIicProblem.indicatorSum (scalarNet1 2) = 0 :=
      oneAgent_indicatorSum_of_le 2 (by norm_num)
    refine ⟨fun y ↦ ?_, fun u w ↦ ?_⟩
    · simp only [ADMM.admmLagrangian_def, hfeas, hind2, inner_zero_right, EReal.coe_zero, add_zero,
        le_rfl]
    · have hu : u = scalarNet1 (u.ofLp (0, 0)) := by
        ext ⟨i, r⟩; fin_cases i; fin_cases r; rfl
      have hw : w = scalarNet1 (w.ofLp (0, 0)) := by
        ext ⟨i, r⟩; fin_cases i; fin_cases r; rfl
      rw [hu, hw]
      by_cases hwle : w.ofLp (0, 0) ≤ 2
      · simp only [ADMM.admmLagrangian_def, hfeas, hind2, oneAgent_indicatorSum_of_le _ hwle,
          inner_zero_right, EReal.coe_zero, add_zero, oneAgent_totalObj]
        rw [oneAgent_inner_dual, ← EReal.coe_add, EReal.coe_le_coe_iff]
        simp only [scalarNet1]
        linarith
      · simp only [ADMM.admmLagrangian_def, oneAgent_indicatorSum_of_gt _ hwle,
          EReal.coe_add_top, EReal.top_add_coe, le_top]
  · rw [EdgeAgreementProblem.IsCompactAdmmTraj_def]
    intro k
    rcases k with _ | _ | k
    · refine ⟨oneAgent_xmin_of_eq 0 10 (-8) (by norm_num),
        oneAgent_zmin_two (-8) 10 (by norm_num), ?_⟩
      simp only [lemma5X, lemma5Z, lemma5Y]
      convert oneAgent_dual_step (-8) 2 10 using 2
      norm_num
    · refine ⟨oneAgent_xmin_of_eq 2 0 4 (by norm_num),
        oneAgent_zmin_two 4 0 (by norm_num), ?_⟩
      simp only [lemma5X, lemma5Z, lemma5Y]
      convert oneAgent_dual_step 4 2 0 using 2
      norm_num
    · refine ⟨oneAgent_xmin_of_eq 2 2 2 (by norm_num),
        oneAgent_zmin_two 2 2 (by norm_num), ?_⟩
      simp only [lemma5X, lemma5Z, lemma5Y]
      convert oneAgent_dual_step 2 2 2 using 2
      norm_num
  · have hD_sq : ∀ a b : ℝ, ‖compactD 1 1 (scalarNet1 a - scalarNet1 b)‖ ^ 2 = (a - b) ^ 2 := by
      intro a b
      rw [← real_inner_self_eq_norm_sq, compactD_apply, mkDualVec_inner, inner_zero_left,
        add_zero, PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, PiLp.neg_apply,
        PiLp.sub_apply, scalarNet1]
      ring
    have hY_sq : ∀ c d : ℝ, ‖scalarDual1 c - scalarDual1 d‖ ^ 2 = (c - d) ^ 2 := by
      intro c d
      have hsub : scalarDual1 c - scalarDual1 d = mkDualVec (scalarNet1 (c - d)) 0 := by
        rw [← mkDualVec_dualFst_dualSnd (scalarDual1 c - scalarDual1 d)]
        congr 1
        ext ⟨i, r⟩; fin_cases i; fin_cases r; simp [scalarDual1]
      rw [← real_inner_self_eq_norm_sq, hsub, mkDualVec_inner, inner_zero_left, add_zero,
        PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, scalarNet1]
      ring
    simp only [ADMM.admmLyapunovEnergy_def, lemma5X, lemma5Z, lemma5Y,
      EdgeAgreementProblem.residual_def]
    rw [hD_sq 2 2, hD_sq 0 2, hD_sq 2 0, hY_sq 0 2, hY_sq 10 2, oneAgent_res_norm_sq (-8) 2]
    norm_num

end Lemma5AtZero

/-! ### 3. Square-summability vs. absolute summability (`main_new.tex:664`) -/

section SummabilityCounterexample

/-- Counterexample illustrating why square-summability `∑_k a_k² < ∞` does not imply summability
`∑_k a_k < ∞` (`main_new.tex:664`): `a_k = 1 / (k + 1)` has `∑_k a_k² < ∞` while `∑_k a_k = ∞`. -/
theorem harmonic_sq_summable_not_summable :
    Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  refine ⟨?_, ?_⟩
  · have h2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr h2
    refine hshift.congr fun k ↦ ?_
    have hk : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hk, Real.rpow_two, one_div, inv_pow]
  · have h1 : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) :=
      Real.not_summable_one_div_natCast
    have hshift : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      intro hs
      exact h1 ((summable_nat_add_iff 1).mp hs)
    intro hsum
    apply hshift
    refine hsum.congr fun k ↦ ?_
    push_cast
    ring

end SummabilityCounterexample

/-! ### 4. Failure of Assumption 3 (`IsWellConfigured`) on cyclic networks -/

section CyclicNetworksNotWellConfigured

/-- Identity edge-agreement data `A_{ij} = I₂` on the 4-node network `simpleFourNodeGraph`
(`main_new.tex:788`). -/
noncomputable def simpleFourEdgeData : EdgeAgreementData 4 2 where
  dim _ := 2
  mat _ := 1
  rhs _ := 0
  gram_invertible _ := by
    simp

/-- **Counterexample to Assumption 3 (`IsWellConfigured`) on `simpleFourNodeGraph`
(`fig:network_simple`)**: because edges `0 = (0, 1)`, `1 = (1, 2)`, and `2 = (0, 2)` form a
triangle, the cycle flow `w = (e₁, e₁, -e₁, 0)` lies in `ker H̄ᵀ ∩ image P̄` with `w ≠ 0`. -/
theorem not_isWellConfigured_simpleFourNodeGraph :
    ¬ IsWellConfigured simpleFourNodeGraph simpleFourEdgeData := by
  intro hwc
  rw [IsWellConfigured_def] at hwc
  let w : EdgeVec 4 2 := WithLp.toLp 2 fun p : Fin 4 × Fin 2 ↦
    if p.2 = 0 then
      match p.1 with
      | 0 => 1
      | 1 => 1
      | 2 => -1
      | 3 => 0
    else 0
  have hker : w ∈ LinearMap.ker (simpleFourNodeGraph.liftedIncidenceCLM 2).adjoint.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left]
    have hblk : ∀ (e : Fin 4) (r : Fin 2),
        ((simpleFourNodeGraph.liftedIncidenceCLM 2 x)).ofLp (e, r) =
          x.ofLp (simpleFourNodeGraph.src e, r) - x.ofLp (simpleFourNodeGraph.dst e, r) := by
      intro e r
      have h := congrArg (fun v ↦ v.ofLp r)
        (simpleFourNodeGraph.edgeBlockCLM_liftedIncidenceCLM 2 x e)
      simp only [edgeBlockCLM_apply, PiLp.sub_apply, agentBlockCLM_apply] at h
      exact h
    have hsum42 : ⟪w, simpleFourNodeGraph.liftedIncidenceCLM 2 x⟫_ℝ =
        ∑ e : Fin 4, ∑ r : Fin 2,
          (x.ofLp (simpleFourNodeGraph.src e, r) - x.ofLp (simpleFourNodeGraph.dst e, r)) *
            w.ofLp (e, r) := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, hblk e r]
    rw [hsum42]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two]
    rcases simpleFourNodeGraph_endpoints with
      ⟨⟨hsrc0, hdst0⟩, ⟨hsrc1, hdst1⟩, ⟨hsrc2, hdst2⟩, ⟨hsrc3, hdst3⟩⟩
    have hw00 : w.ofLp (0, 0) = 1 := by simp [w]
    have hw10 : w.ofLp (1, 0) = 1 := by simp [w]
    have hw20 : w.ofLp (2, 0) = -1 := by simp [w]
    have hw30 : w.ofLp (3, 0) = 0 := by simp [w]
    have hw01 : w.ofLp (0, 1) = 0 := by simp [w]
    have hw11 : w.ofLp (1, 1) = 0 := by simp [w]
    have hw21 : w.ofLp (2, 1) = 0 := by simp [w]
    have hw31 : w.ofLp (3, 1) = 0 := by simp [w]
    simp only [hsrc0, hdst0, hsrc1, hdst1, hsrc2, hdst2, hsrc3, hdst3,
      hw00, hw10, hw20, hw30, hw01, hw11, hw21, hw31]
    ring
  have hrng : w ∈ LinearMap.range simpleFourEdgeData.blockProjCLM.toLinearMap := by
    refine ⟨w, ?_⟩
    ext ⟨e, r⟩
    have h := congrArg (fun v ↦ v.ofLp r)
      (simpleFourEdgeData.edgeBlockCLM_blockProjCLM w e)
    simp only [edgeBlockCLM_apply] at h
    change (simpleFourEdgeData.blockProjCLM w).ofLp (e, r) = w.ofLp (e, r)
    rw [h]
    simp only [EdgeAgreementData.edgeProjCLM_apply, EdgeAgreementData.projMatrix_def,
      simpleFourEdgeData, Matrix.transpose_one, Matrix.mul_one, inv_one,
      Matrix.one_mulVec, edgeBlockCLM_apply]
  have hmem : w ∈ LinearMap.ker (simpleFourNodeGraph.liftedIncidenceCLM 2).adjoint.toLinearMap ⊓
      LinearMap.range simpleFourEdgeData.blockProjCLM.toLinearMap :=
    ⟨hker, hrng⟩
  rw [hwc, Submodule.mem_bot] at hmem
  have h00 := congrArg (fun v : EdgeVec 4 2 ↦ v.ofLp (0, 0)) hmem
  simp [w] at h00

/-- **Counterexample to Assumption 3 (`IsWellConfigured`) on `libessSixNodeGraph`
(`fig:graph_battery`, Remark 3)**: because edges `0..4` form the 5-cycle `0 → 1 → 2 → 3 → 4 → 0`
and `P_e` preserves all control-replica coordinates `≥ 20`, a uniform cycle flow in coordinate
`r₀` lies in `ker H̄ᵀ ∩ image P̄` and is nonzero. -/
theorem not_isWellConfigured_libessSixNodeGraph :
    ¬ IsWellConfigured libessSixNodeGraph (batteryEdgeAgreementData 6 9 20) := by
  intro hwc
  rw [IsWellConfigured_def] at hwc
  let D := batteryEdgeAgreementData 6 9 20
  let idx₀ : Fin (2 * 6 * 20) :=
    finProdFinEquiv (finProdFinEquiv ((0 : Fin 2), (0 : Fin 6)), (0 : Fin 20))
  let r₀ : Fin (batteryExtendedDim 6 20) := finSumFinEquiv (Sum.inr idx₀)
  let v : EdgeVec 9 (batteryExtendedDim 6 20) := WithLp.toLp 2 fun p ↦
    if p.1.val < 5 ∧ p.2 = r₀ then (1 : ℝ) else 0
  let w : EdgeVec 9 (batteryExtendedDim 6 20) := D.blockProjCLM v
  have hproj_eq : ∀ e : Fin 9, D.edgeProjCLM e = D.edgeProjCLM 0 :=
    fun e ↦ batteryEdgeAgreementData_edgeProjCLM_eq 6 9 20 e 0
  have hker : w ∈
      LinearMap.ker (libessSixNodeGraph.liftedIncidenceCLM
        (batteryExtendedDim 6 20)).adjoint.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left]
    dsimp only [w]
    rw [D.inner_blockProjCLM_left]
    let y : NetworkVec 6 (batteryExtendedDim 6 20) :=
      assembleNetworkVec 6 (batteryExtendedDim 6 20) fun i ↦
        D.edgeProjCLM 0 (agentBlockCLM 6 (batteryExtendedDim 6 20) i x)
    have hcomm :
        D.blockProjCLM (libessSixNodeGraph.liftedIncidenceCLM (batteryExtendedDim 6 20) x) =
          libessSixNodeGraph.liftedIncidenceCLM (batteryExtendedDim 6 20) y := by
      ext ⟨e, r⟩
      have h1 := congrArg (fun u ↦ u.ofLp r)
        (D.edgeBlockCLM_blockProjCLM
          (libessSixNodeGraph.liftedIncidenceCLM (batteryExtendedDim 6 20) x) e)
      have h2 := congrArg (fun u ↦ u.ofLp r)
        (libessSixNodeGraph.edgeBlockCLM_liftedIncidenceCLM (batteryExtendedDim 6 20) y e)
      simp only [edgeBlockCLM_apply] at h1 h2
      rw [h1, h2, hproj_eq e, libessSixNodeGraph.edgeBlockCLM_liftedIncidenceCLM, map_sub]
      simp only [y, PiLp.sub_apply, agentBlockCLM_apply, assembleNetworkVec_apply]
    rw [hcomm, PiLp.inner_apply, Fintype.sum_prod_type]
    have hblk : ∀ (e : Fin 9) (r : Fin (batteryExtendedDim 6 20)),
        ((libessSixNodeGraph.liftedIncidenceCLM (batteryExtendedDim 6 20) y)).ofLp (e, r) =
          y.ofLp (libessSixNodeGraph.src e, r) - y.ofLp (libessSixNodeGraph.dst e, r) := by
      intro e r
      have h := congrArg (fun u ↦ u.ofLp r)
        (libessSixNodeGraph.edgeBlockCLM_liftedIncidenceCLM (batteryExtendedDim 6 20) y e)
      simp only [edgeBlockCLM_apply, PiLp.sub_apply, agentBlockCLM_apply] at h
      exact h
    simp only [hblk, RCLike.inner_apply, conj_trivial]
    have hinner_r : ∀ r : Fin (batteryExtendedDim 6 20),
        (∑ e : Fin 9, (y.ofLp (libessSixNodeGraph.src e, r) -
          y.ofLp (libessSixNodeGraph.dst e, r)) * v.ofLp (e, r)) = 0 := by
      intro r
      by_cases hr : r = r₀
      · subst hr
        rcases libessSixNodeGraph_cycle_endpoints with
          ⟨⟨hsrc0, hdst0⟩, ⟨hsrc1, hdst1⟩, ⟨hsrc2, hdst2⟩, ⟨hsrc3, hdst3⟩, ⟨hsrc4, hdst4⟩⟩
        have hv0 : v.ofLp (0, r₀) = 1 := by simp [v]
        have hv1 : v.ofLp (1, r₀) = 1 := by simp [v]
        have hv2 : v.ofLp (2, r₀) = 1 := by simp [v]
        have hv3 : v.ofLp (3, r₀) = 1 := by simp [v]
        have hv4 : v.ofLp (4, r₀) = 1 := by simp [v]
        have hv5 : v.ofLp (5, r₀) = 0 := by simp [v]
        have hv6 : v.ofLp (6, r₀) = 0 := by simp [v]
        have hv7 : v.ofLp (7, r₀) = 0 := by simp [v]
        have hv8 : v.ofLp (8, r₀) = 0 := by simp [v]
        have hsum9 : ∀ f : Fin 9 → ℝ, (∑ e : Fin 9, f e) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
          intro f
          rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
          change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8
          ring
        rw [hsum9]
        simp only [hsrc0, hdst0, hsrc1, hdst1, hsrc2, hdst2, hsrc3, hdst3, hsrc4, hdst4,
          hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
        ring
      · have hv0 : ∀ e : Fin 9, v.ofLp (e, r) = 0 := fun e ↦ by simp [v, hr]
        simp_rw [hv0, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ hinner_r r
  have hrng : w ∈ LinearMap.range D.blockProjCLM.toLinearMap := ⟨v, rfl⟩
  have hmem : w ∈ LinearMap.ker (libessSixNodeGraph.liftedIncidenceCLM
        (batteryExtendedDim 6 20)).adjoint.toLinearMap ⊓
      LinearMap.range D.blockProjCLM.toLinearMap :=
    ⟨hker, hrng⟩
  rw [hwc, Submodule.mem_bot] at hmem
  have hedge0 : D.edgeProjCLM 0 (edgeBlockCLM 9 (batteryExtendedDim 6 20) 0 v) = 0 := by
    have h0 := congrArg (edgeBlockCLM 9 (batteryExtendedDim 6 20) 0) hmem
    simpa [w] using h0
  have hsub0 : edgeBlockCLM 9 (batteryExtendedDim 6 20) 0 v - D.projOffset 0 =
      edgeBlockCLM 9 (batteryExtendedDim 6 20) 0 v := by
    have hpo : D.projOffset 0 = 0 := by
      ext r
      simp [D, EdgeAgreementData.projOffset_def, batteryEdgeAgreementData_rhs]
    rw [hpo, sub_zero]
  have hmat0 : (D.mat 0) *ᵥ (edgeBlockCLM 9 (batteryExtendedDim 6 20) 0 v).ofLp =
      (D.rhs 0).ofLp := by
    rw [D.edge_eq_iff_proj 0, hsub0]
    exact hedge0
  have hrow := congrArg
    (fun u ↦ u (batteryEdgeAgreementData_dim 6 9 20 0 ▸ idx₀)) hmat0
  rw [batteryEdgeAgreementData_mat_mulVec_apply] at hrow
  have hrhs0 : (D.rhs 0).ofLp (batteryEdgeAgreementData_dim 6 9 20 0 ▸ idx₀) = 0 := by
    simp only [D, batteryEdgeAgreementData_rhs, PiLp.zero_apply]
  rw [hrhs0] at hrow
  change (edgeBlockCLM 9 (batteryExtendedDim 6 20) 0 v).ofLp r₀ = 0 at hrow
  rw [edgeBlockCLM_apply] at hrow
  have hv00 : v.ofLp (0, r₀) = 1 := by simp [v]
  rw [hv00] at hrow
  norm_num at hrow

end CyclicNetworksNotWellConfigured

end Papers.arxiv_2409_00936
