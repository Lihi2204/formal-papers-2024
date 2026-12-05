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

public import Papers.arxiv_2409_00936.Defs
public import PaperLib.Optimization.ADMM.Convergence

import all Papers.arxiv_2409_00936.Defs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Convergence Analysis of Distributed Edge-Agreement ADMM

Variational suboptimality bounds, quadratic Lyapunov energy monotonicity and descent, summable
squared primal residuals and consecutive dual-scaled `z`-increments, objective value convergence,
and full primal-dual iterate convergence for the compact ADMM reformulation of distributed
convex optimization under linear edge agreements.

## Main declarations

- `EdgeAgreementProblem.objective_suboptimality_lower_bound`: saddle-point Lagrangian lower bound
  on the objective suboptimality gap `ℓ(x*, z*) - ℓ(x', z') ≤ ⟪y*, r(x', z')⟫`.
- `EdgeAgreementProblem.objective_suboptimality_upper_bound`: one-step ADMM variational upper
  bound on `ℓ(x_{k+1}, z_{k+1}) - ℓ(x*, z*)`.
- `EdgeAgreementProblem.dual_diff_inner_D_z_diff_nonpos`: monotonicity inequality
  `⟪y_{k+2} - y_{k+1}, D(z_{k+2} - z_{k+1})⟫ ≤ 0` across consecutive `z`-updates.
- `EdgeAgreementProblem.lyapunov_step_nonincrease`, `EdgeAgreementProblem.lyapunov_descent`:
  nonincrease `V_{k+1} ≤ V_k` from the initial iterate and strict quadratic descent
  `V_{k+2} ≤ V_{k+1} - ρ ‖r_{k+2}‖² - ρ ‖D(z_{k+2} - z_{k+1})‖²`.
- `EdgeAgreementProblem.summable_residual_sq`, `EdgeAgreementProblem.summable_D_z_diff_sq`,
  `EdgeAgreementProblem.tendsto_residual_zero`, `EdgeAgreementProblem.tendsto_D_z_diff_zero`:
  square-summability and vanishing of primal residuals and consecutive `D(z_{k+1} - z_k)`.
- `EdgeAgreementProblem.tendsto_splitObj`: convergence of `ℓ(x_k, z_k)` to `ℓ(x*, z*)`.
- `EdgeAgreementProblem.exists_limit_saddlePoint`: convergence of the full iterate sequence
  `(x_k, z_k, y_k)` to a saddle point `(x̃, z̃, ỹ)` of the unaugmented Lagrangian.
- `EdgeAgreementProblem.main_convergence_theorem`: full convergence of consensus differences,
  edge-agreement residuals, split objective values to `ℓ*`, and primal-dual iterates to an
  optimal primal-dual solution pair.
- `main_convergence_theorem_nonvacuous`: unconditional non-degenerate joint-hypothesis witness
  inhabiting every hypothesis of `EdgeAgreementProblem.main_convergence_theorem` on a concrete
  connected 2-agent network.

## Source correspondence

Anchored to `main_new.tex` (`arXiv:2409.00936`):

- `\label{lemma:inequality_1}`, `\label{eq:lemma_inequality_1}`:
  `EdgeAgreementProblem.objective_suboptimality_lower_bound`.
- `\label{lemma:inequality_2}`, `\label{eq:lemma_inequality_2}`:
  `EdgeAgreementProblem.objective_suboptimality_upper_bound`.
- `\label{eq:KKT_z}`: `EdgeAgreementProblem.dual_diff_inner_D_z_diff_nonpos`.
- `\label{lemma:inequality_3}`, `\label{eq:lemma_inequality_3}`:
  `EdgeAgreementProblem.lyapunov_step_nonincrease`, `EdgeAgreementProblem.lyapunov_descent`.
- `\label{theorem:update_2}`: `EdgeAgreementProblem.summable_residual_sq`,
  `EdgeAgreementProblem.summable_D_z_diff_sq`, `EdgeAgreementProblem.tendsto_residual_zero`,
  `EdgeAgreementProblem.tendsto_D_z_diff_zero`, `EdgeAgreementProblem.tendsto_splitObj`,
  `EdgeAgreementProblem.exists_limit_saddlePoint`, `EdgeAgreementProblem.main_convergence_theorem`.

## Formalization notes

Lemma 5 holds for all steps `k ≥ 1`
(`EdgeAgreementProblem.lyapunov_descent` at indices `k + 1` and `k + 2`), whereas at `k = 0` an
arbitrary feasible initial iterate `z_0 ∈ 𝒳` need not satisfy the `z`-subproblem variational
inequality (`\label{eq:KKT_z}`, e.g., `z_0 = 0 ∈ (-∞, 2]` with `y_0 = (10, 0)` gives
`V_1 = 4 > -36 = V_0 - ‖r_1‖² - ‖D(z_1 - z_0)‖²` in `lemma5_fails_at_zero`); one-step nonincrease
`V_1 ≤ V_0` still holds at `k = 0` (`EdgeAgreementProblem.lyapunov_step_nonincrease`). See
`Papers/arxiv_2409_00936/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2409_00936/ErrataCounterexamples.lean`.
-/

public section

open scoped InnerProductSpace Matrix
open Filter Topology

namespace Papers.arxiv_2409_00936

/-! ### Indicator-sum properness, convexity, and trajectory helpers -/

section Helpers

private lemma indicatorSum_nonneg {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (z : NetworkVec m n) :
    (0 : EReal) ≤ P.indicatorSum z := by
  rw [EdgeAgreementProblem.indicatorSum_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : agentBlockCLM m n i z ∈ P.localSet i
  · rw [VariationalAnalysis.charIndicator_of_mem hi]
  · rw [VariationalAnalysis.charIndicator_of_notMem hi]
    exact le_top

private lemma indicatorSum_ne_bot {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (z : NetworkVec m n) :
    P.indicatorSum z ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (indicatorSum_nonneg P z))

private lemma indicatorSum_eq_zero_of_satisfies {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {z : NetworkVec m n} (hz : P.SatisfiesLocalSets z) :
    P.indicatorSum z = 0 := by
  rw [EdgeAgreementProblem.indicatorSum_def]
  exact Finset.sum_eq_zero fun i _ ↦ VariationalAnalysis.charIndicator_of_mem (hz i)

private lemma indicatorSum_ne_top_iff {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (z : NetworkVec m n) :
    P.indicatorSum z ≠ ⊤ ↔ P.SatisfiesLocalSets z := by
  constructor
  · intro htop i
    by_contra hi
    apply htop
    have hle : (⊤ : EReal) ≤ P.indicatorSum z := by
      rw [EdgeAgreementProblem.indicatorSum_def, ← VariationalAnalysis.charIndicator_of_notMem hi]
      refine Finset.single_le_sum
        (f := fun j : Fin m ↦
          VariationalAnalysis.charIndicator (P.localSet j) (agentBlockCLM m n j z))
        (fun j _ ↦ ?_) (Finset.mem_univ i)
      by_cases hj : agentBlockCLM m n j z ∈ P.localSet j
      · rw [VariationalAnalysis.charIndicator_of_mem hj]
      · rw [VariationalAnalysis.charIndicator_of_notMem hj]
        exact le_top
    exact (top_le_iff (a := P.indicatorSum z)).mp hle
  · intro hz
    rw [indicatorSum_eq_zero_of_satisfies P hz]
    exact EReal.zero_ne_top

private lemma indicatorSum_convex_epigraph {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (hset_conv : ∀ i, Convex ℝ (P.localSet i)) :
    Convex ℝ {p : NetworkVec m n × ℝ | P.indicatorSum p.1 ≤ (p.2 : EReal)} := by
  have hepi : {p : NetworkVec m n × ℝ | P.indicatorSum p.1 ≤ (p.2 : EReal)} =
      {z : NetworkVec m n | P.SatisfiesLocalSets z} ×ˢ Set.Ici (0 : ℝ) := by
    ext p
    rw [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Ici]
    by_cases hp : P.SatisfiesLocalSets p.1
    · rw [indicatorSum_eq_zero_of_satisfies P hp, EReal.coe_nonneg]
      exact ⟨fun h0 ↦ ⟨hp, h0⟩, fun h ↦ h.2⟩
    · have htop : P.indicatorSum p.1 = ⊤ :=
        not_ne_iff.mp fun hne ↦ hp ((indicatorSum_ne_top_iff P p.1).mp hne)
      rw [htop]
      exact ⟨fun h ↦ absurd (top_le_iff.mp h) (EReal.coe_ne_top _), fun h ↦ absurd h.1 hp⟩
  rw [hepi]
  have hset : {z : NetworkVec m n | P.SatisfiesLocalSets z} =
      ⋂ i : Fin m, (agentBlockCLM m n i) ⁻¹' (P.localSet i) := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [hset]
  refine (convex_iInter fun i ↦ ?_).prod (convex_Ici 0)
  exact (hset_conv i).linear_preimage (agentBlockCLM m n i).toLinearMap

private lemma exists_finite_domain {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (hset_ne : ∀ i, (P.localSet i).Nonempty) :
    ∃ x₀ z₀, ((P.totalObj x₀ : ℝ) : EReal) ≠ ⊤ ∧ P.indicatorSum z₀ ≠ ⊤ := by
  refine ⟨0, assembleNetworkVec m n (fun i ↦ (hset_ne i).some), EReal.coe_ne_top _, ?_⟩
  rw [indicatorSum_ne_top_iff]
  intro i
  rw [agentBlockCLM_assembleNetworkVec]
  exact (hset_ne i).some_mem

private lemma splitObjReal_of_satisfies {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x : NetworkVec m n) {z : NetworkVec m n}
    (hz : P.SatisfiesLocalSets z) :
    P.splitObjReal x z = P.totalObj x := by
  change P.totalObj x + (P.indicatorSum z).toReal = P.totalObj x
  rw [indicatorSum_eq_zero_of_satisfies P hz, EReal.toReal_zero, add_zero]

private lemma norm_mkDualVec_sq {m n : ℕ} (lam mu : NetworkVec m n) :
    ‖mkDualVec lam mu‖ ^ 2 = ‖lam‖ ^ 2 + ‖mu‖ ^ 2 := by
  change ‖WithLp.toLp 2 (lam, mu)‖ ^ 2 = ‖lam‖ ^ 2 + ‖mu‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma norm_compactD_eq {m n : ℕ} (z : NetworkVec m n) :
    ‖compactD m n z‖ = ‖z‖ := by
  have hsq : ‖compactD m n z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [compactD_apply, norm_mkDualVec_sq, norm_neg, norm_zero]
    ring
  nlinarith [norm_nonneg (compactD m n z), norm_nonneg z]

private lemma dualFstCLM_residual {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x z : NetworkVec m n) :
    dualFstCLM m n (P.residual x z) = x - z := by
  rw [EdgeAgreementProblem.residual_def, map_sub, map_add,
    EdgeAgreementProblem.compactC_apply, compactD_apply, EdgeAgreementProblem.compactE_def,
    dualFstCLM_mkDualVec, dualFstCLM_mkDualVec, dualFstCLM_mkDualVec]
  abel

private lemma dualSndCLM_residual {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x z : NetworkVec m n) :
    dualSndCLM m n (P.residual x z) =
      (P.graph.liftedIncidenceCLM n).adjoint
        (P.edgeData.blockProjCLM
          (P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset)) := by
  rw [EdgeAgreementProblem.residual_def, map_sub, map_add,
    EdgeAgreementProblem.compactC_apply, compactD_apply, EdgeAgreementProblem.compactE_def,
    dualSndCLM_mkDualVec, dualSndCLM_mkDualVec, dualSndCLM_mkDualVec, add_zero, map_sub, map_sub]

private lemma mat_mulVec_edgeProjCLM {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) (v : AgentVec n) :
    (D.mat e) *ᵥ (D.edgeProjCLM e v).ofLp = (D.mat e) *ᵥ v.ofLp := by
  rw [EdgeAgreementData.edgeProjCLM_apply, EdgeAgreementData.projMatrix_def,
    WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  have hmul : (D.mat e) * ((D.mat e)ᵀ * (D.mat e * (D.mat e)ᵀ)⁻¹ * D.mat e) = D.mat e := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (D.gram_invertible e), Matrix.one_mul]
  rw [hmul]

private lemma mat_mulVec_projOffset {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) :
    (D.mat e) *ᵥ (D.projOffset e).ofLp = (D.rhs e).ofLp := by
  rw [EdgeAgreementData.projOffset_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  have hmul : (D.mat e) * ((D.mat e)ᵀ * (D.mat e * (D.mat e)ᵀ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ (D.gram_invertible e)
  rw [hmul, Matrix.one_mulVec]

private lemma edge_residual_eq_mat_mulVec_blockProj {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x : NetworkVec m n) (e : Fin mbar) :
    (P.edgeData.mat e) *ᵥ
        (agentBlockCLM m n (P.graph.src e) x - agentBlockCLM m n (P.graph.dst e) x).ofLp -
      (P.edgeData.rhs e).ofLp =
      (P.edgeData.mat e) *ᵥ
        (edgeBlockCLM mbar n e
          (P.edgeData.blockProjCLM
            (P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset))).ofLp := by
  rw [EdgeAgreementData.edgeBlockCLM_blockProjCLM, map_sub,
    OrientedGraph.edgeBlockCLM_liftedIncidenceCLM, EdgeAgreementData.edgeBlockCLM_stackedOffset,
    mat_mulVec_edgeProjCLM]
  change (P.edgeData.mat e) *ᵥ
      (agentBlockCLM m n (P.graph.src e) x - agentBlockCLM m n (P.graph.dst e) x).ofLp -
    (P.edgeData.rhs e).ofLp =
    (P.edgeData.mat e) *ᵥ
      ((agentBlockCLM m n (P.graph.src e) x - agentBlockCLM m n (P.graph.dst e) x).ofLp -
        (P.edgeData.projOffset e).ofLp)
  rw [Matrix.mulVec_sub, mat_mulVec_projOffset]

private lemma residual_eq_zero_iff {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (hwc : IsWellConfigured P.graph P.edgeData)
    (x z : NetworkVec m n) :
    P.residual x z = 0 ↔ x = z ∧ P.SatisfiesEdgeAgreements x := by
  constructor
  · intro hres
    have hfst : x - z = 0 := by
      simpa [dualFstCLM_residual] using congrArg (dualFstCLM m n) hres
    have hsnd : (P.graph.liftedIncidenceCLM n).adjoint
        (P.edgeData.blockProjCLM
          (P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset)) = 0 := by
      simpa [dualSndCLM_residual] using congrArg (dualSndCLM m n) hres
    set w : EdgeVec mbar n :=
      P.edgeData.blockProjCLM (P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset)
    have hw_mem : w ∈ LinearMap.ker (P.graph.liftedIncidenceCLM n).adjoint.toLinearMap ⊓
        LinearMap.range P.edgeData.blockProjCLM.toLinearMap :=
      ⟨hsnd, ⟨P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset, rfl⟩⟩
    have hwc_eq : LinearMap.ker (P.graph.liftedIncidenceCLM n).adjoint.toLinearMap ⊓
        LinearMap.range P.edgeData.blockProjCLM.toLinearMap = ⊥ := hwc
    rw [hwc_eq, Submodule.mem_bot] at hw_mem
    refine ⟨sub_eq_zero.mp hfst, fun e ↦ ?_⟩
    have hedge := edge_residual_eq_mat_mulVec_blockProj P x e
    change (P.edgeData.mat e) *ᵥ
        (agentBlockCLM m n (P.graph.src e) x - agentBlockCLM m n (P.graph.dst e) x).ofLp -
      (P.edgeData.rhs e).ofLp = (P.edgeData.mat e) *ᵥ (edgeBlockCLM mbar n e w).ofLp at hedge
    rw [hw_mem, map_zero] at hedge
    change (P.edgeData.mat e) *ᵥ
        (agentBlockCLM m n (P.graph.src e) x - agentBlockCLM m n (P.graph.dst e) x).ofLp -
      (P.edgeData.rhs e).ofLp = (P.edgeData.mat e) *ᵥ 0 at hedge
    rw [Matrix.mulVec_zero] at hedge
    exact sub_eq_zero.mp hedge
  · rintro ⟨rfl, hedge⟩
    have hfst : dualFstCLM m n (P.residual x x) = 0 := by
      rw [dualFstCLM_residual, sub_self]
    have hsnd : dualSndCLM m n (P.residual x x) = 0 := by
      rw [dualSndCLM_residual]
      suffices hw : P.edgeData.blockProjCLM
          (P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset) = 0 by
        rw [hw, map_zero]
      ext ⟨e, r⟩
      have hblock : edgeBlockCLM mbar n e
          (P.edgeData.blockProjCLM
            (P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset)) = 0 := by
        ext r'
        rw [EdgeAgreementData.edgeBlockCLM_blockProjCLM, map_sub,
          OrientedGraph.edgeBlockCLM_liftedIncidenceCLM,
          EdgeAgreementData.edgeBlockCLM_stackedOffset, EdgeAgreementData.edgeProjCLM_apply,
          EdgeAgreementData.projMatrix_def, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec]
        have hinner_zero : (P.edgeData.mat e) *ᵥ
            (agentBlockCLM m n (P.graph.src e) x -
              agentBlockCLM m n (P.graph.dst e) x -
              P.edgeData.projOffset e).ofLp = 0 := by
          change (P.edgeData.mat e) *ᵥ
              ((agentBlockCLM m n (P.graph.src e) x -
                agentBlockCLM m n (P.graph.dst e) x).ofLp -
                (P.edgeData.projOffset e).ofLp) = 0
          rw [Matrix.mulVec_sub, mat_mulVec_projOffset, hedge e, sub_self]
        rw [hinner_zero, Matrix.mulVec_zero]
        rfl
      exact congrArg (fun u : AgentVec n ↦ u.ofLp r) hblock
    rw [← mkDualVec_dualFst_dualSnd (P.residual x x), hfst, hsnd]
    rfl

private lemma tendsto_inner_of_bdd_of_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℕ → E} {C : ℝ} (hu : ∀ k, ‖u k‖ ≤ C)
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun k ↦ ⟪u k, v k⟫_ℝ) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 0) := by
    simpa using hv.norm
  have hupper : Tendsto (fun k ↦ C * ‖v k‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hnorm
  have hlower : Tendsto (fun k ↦ -(C * ‖v k‖)) atTop (𝓝 0) := by
    simpa using hupper.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper (fun k ↦ ?_) (fun k ↦ ?_)
  · have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (u k) (v k))
    have hmul : ‖u k‖ * ‖v k‖ ≤ C * ‖v k‖ := mul_le_mul_of_nonneg_right (hu k) (norm_nonneg _)
    linarith
  · exact (real_inner_le_norm (u k) (v k)).trans
      (mul_le_mul_of_nonneg_right (hu k) (norm_nonneg _))

end Helpers

/-! ### Variational suboptimality bounds and quadratic Lyapunov descent -/

section LyapunovAnalysis

/-- **Saddle-point lower bound on objective suboptimality**: for any saddle point
`(xStar, zStar, yStar)` of the unaugmented Lagrangian and any `(x', z')` satisfying the local
convex set constraints, `ℓ(x*, z*) - ℓ(x', z') ≤ ⟪y*, r(x', z')⟫`. -/
theorem EdgeAgreementProblem.objective_suboptimality_lower_bound {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n)
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar)
    {x' z' : NetworkVec m n} (hz' : P.SatisfiesLocalSets z') :
    P.splitObjReal xStar zStar - P.splitObjReal x' z' ≤ ⟪yStar, P.residual x' z'⟫_ℝ := by
  have hdom := exists_finite_domain P hset_ne
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) (indicatorSum_ne_bot P) hdom
  have hzStar_sat : P.SatisfiesLocalSets zStar := (indicatorSum_ne_top_iff P zStar).mp hpf.2.2.2.1
  have hle := (ADMM.isAdmmSaddlePoint_iff.mp hsad).2 x' z'
  rw [ADMM.admmLagrangian_of_feasible _ _ hpf.2.2.2.2, ADMM.admmLagrangian_def,
    indicatorSum_eq_zero_of_satisfies P hzStar_sat, indicatorSum_eq_zero_of_satisfies P hz',
    add_zero, add_zero, ← EdgeAgreementProblem.residual_def, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  rw [splitObjReal_of_satisfies P xStar hzStar_sat, splitObjReal_of_satisfies P x' hz']
  linarith

/-- **One-step ADMM upper bound on objective suboptimality**: along any compact ADMM trajectory
with `0 < ρ`, convex `totalObj`, and nonempty convex local sets, at every step `k`
`ℓ(x_{k+1}, z_{k+1}) - ℓ(x*, z*) ≤`
`-⟪y_{k+1}, r_{k+1}⟫ - ρ ⟪D(z_{k+1} - z_k), -r_{k+1} + D(z_{k+1} - z*)⟫`. -/
theorem EdgeAgreementProblem.objective_suboptimality_upper_bound {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar)
    (k : ℕ) :
    P.splitObjReal (x (k + 1)) (z (k + 1)) - P.splitObjReal xStar zStar ≤
      -⟪y (k + 1), P.residual (x (k + 1)) (z (k + 1))⟫_ℝ -
        ρ * ⟪compactD m n (z (k + 1) - z k),
          -P.residual (x (k + 1)) (z (k + 1)) + compactD m n (z (k + 1) - zStar)⟫_ℝ := by
  have hdom := exists_finite_domain P hset_ne
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) (indicatorSum_ne_bot P) hdom
  have hzStar_sat : P.SatisfiesLocalSets zStar := (indicatorSum_ne_top_iff P zStar).mp hpf.2.2.2.1
  have hz_succ_sat : P.SatisfiesLocalSets (z (k + 1)) :=
    (indicatorSum_ne_top_iff P (z (k + 1))).mp
      ((htraj k).2.1.ne_top_of_ne_top hpf.2.2.2.1)
  have hx_sub := ADMM.subgrad_of_isAdmmXMin hρ hf_conv (htraj k).1 xStar
  have hz_sub := ADMM.subgrad_of_isAdmmZMin hρ (indicatorSum_convex_epigraph P hset_conv)
    (indicatorSum_ne_bot P) (htraj k).2.1 hpf.2.2.2.1
  have hy_eq : y (k + 1) = y k + ρ • P.residual (x (k + 1)) (z (k + 1)) := by
    rw [(htraj k).2.2, ADMM.admmDualUpdate_def, EdgeAgreementProblem.residual_def]
  have hy_shift : y k + ρ • (P.compactC (x (k + 1)) + compactD m n (z k) - P.compactE) =
      y (k + 1) - ρ • compactD m n (z (k + 1) - z k) := by
    rw [hy_eq, EdgeAgreementProblem.residual_def, map_sub, smul_sub]
    module
  have hCx : P.compactC (xStar - x (k + 1)) =
      -P.residual (x (k + 1)) (z (k + 1)) + compactD m n (z (k + 1) - zStar) := by
    rw [EdgeAgreementProblem.residual_def, map_sub, map_sub, ← hpf.2.2.2.2]
    abel
  have hDz : compactD m n (zStar - z (k + 1)) = -compactD m n (z (k + 1) - zStar) := by
    rw [map_sub, map_sub]
    abel
  rw [hy_shift, hCx, inner_sub_left, real_inner_smul_left] at hx_sub
  rw [← EdgeAgreementProblem.residual_def, ← hy_eq, hDz, inner_neg_right,
    indicatorSum_eq_zero_of_satisfies P hz_succ_sat,
    indicatorSum_eq_zero_of_satisfies P hzStar_sat, EReal.toReal_zero, sub_zero] at hz_sub
  rw [splitObjReal_of_satisfies P (x (k + 1)) hz_succ_sat,
    splitObjReal_of_satisfies P xStar hzStar_sat]
  set r1 := P.residual (x (k + 1)) (z (k + 1))
  set d1 := compactD m n (z (k + 1) - zStar)
  have hlin : ⟪y (k + 1), -r1 + d1⟫_ℝ = -⟪y (k + 1), r1⟫_ℝ + ⟪y (k + 1), d1⟫_ℝ := by
    rw [inner_add_right, inner_neg_right]
  linarith

/-- **Consecutive `z`-update monotonicity**: for every `k : ℕ`, the consecutive dual-scaled
`z`-updates satisfy `⟪y_{k+2} - y_{k+1}, D(z_{k+2} - z_{k+1})⟫ ≤ 0`. -/
theorem EdgeAgreementProblem.dual_diff_inner_D_z_diff_nonpos {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    (k : ℕ) :
    ⟪y (k + 2) - y (k + 1), compactD m n (z (k + 2) - z (k + 1))⟫_ℝ ≤ 0 := by
  have hz0_top : P.indicatorSum
      (assembleNetworkVec m n (fun i ↦ (hset_ne i).some)) ≠ ⊤ := by
    rw [indicatorSum_ne_top_iff]
    intro i
    rw [agentBlockCLM_assembleNetworkVec]
    exact (hset_ne i).some_mem
  have hz1_top : P.indicatorSum (z (k + 1)) ≠ ⊤ :=
    (htraj k).2.1.ne_top_of_ne_top hz0_top
  have hz2_top : P.indicatorSum (z (k + 2)) ≠ ⊤ :=
    (htraj (k + 1)).2.1.ne_top_of_ne_top hz0_top
  have hsub1 := ADMM.subgrad_of_isAdmmZMin hρ (indicatorSum_convex_epigraph P hset_conv)
    (indicatorSum_ne_bot P) (htraj k).2.1 hz2_top
  have hsub2 := ADMM.subgrad_of_isAdmmZMin hρ (indicatorSum_convex_epigraph P hset_conv)
    (indicatorSum_ne_bot P) (htraj (k + 1)).2.1 hz1_top
  have hy1 : y k + ρ • (P.compactC (x (k + 1)) + compactD m n (z (k + 1)) - P.compactE) =
      y (k + 1) := by
    rw [(htraj k).2.2, ADMM.admmDualUpdate_def]
  have hy2 : y (k + 1) + ρ • (P.compactC (x (k + 2)) + compactD m n (z (k + 2)) - P.compactE) =
      y (k + 2) := by
    rw [(htraj (k + 1)).2.2, ADMM.admmDualUpdate_def]
  rw [hy1] at hsub1
  rw [hy2, show z (k + 1) - z (k + 2) = -(z (k + 2) - z (k + 1)) by abel,
    map_neg, inner_neg_right] at hsub2
  have hdiff : ⟪y (k + 2) - y (k + 1), compactD m n (z (k + 2) - z (k + 1))⟫_ℝ =
      ⟪y (k + 2), compactD m n (z (k + 2) - z (k + 1))⟫_ℝ -
        ⟪y (k + 1), compactD m n (z (k + 2) - z (k + 1))⟫_ℝ :=
    inner_sub_left _ _ _
  linarith

/-- **One-step Lyapunov energy nonincrease**: for every `k : ℕ` (including `k = 0`), the
quadratic Lyapunov energy `V_k = (1/ρ) ‖y_k - y*‖² + ρ ‖D(z_k - z*)‖²` satisfies
`V_{k+1} ≤ V_k - ρ ‖r_{k+1} - D(z_{k+1} - z_k)‖²`. -/
theorem EdgeAgreementProblem.lyapunov_step_nonincrease {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar)
    (k : ℕ) :
    ADMM.admmLyapunovEnergy (compactD m n) ρ zStar yStar (z (k + 1)) (y (k + 1)) ≤
      ADMM.admmLyapunovEnergy (compactD m n) ρ zStar yStar (z k) (y k) -
        ρ * ‖P.residual (x (k + 1)) (z (k + 1)) - compactD m n (z (k + 1) - z k)‖ ^ 2 := by
  have hdom := exists_finite_domain P hset_ne
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) (indicatorSum_ne_bot P) hdom
  have hz_succ_sat : P.SatisfiesLocalSets (z (k + 1)) :=
    (indicatorSum_ne_top_iff P (z (k + 1))).mp
      ((htraj k).2.1.ne_top_of_ne_top hpf.2.2.2.1)
  have hlow := P.objective_suboptimality_lower_bound hset_ne hsad (x' := x (k + 1)) hz_succ_sat
  have hinexact : ADMM.IsInexactAdmmTraj P.totalObj P.indicatorSum
      P.compactC (compactD m n) P.compactE ρ x z z (fun _ ↦ 0) y := fun j ↦
    ⟨(htraj j).1, ADMM.isInexactZUpdate_zero_err.mpr ⟨(htraj j).2.1, rfl⟩, (htraj j).2.2⟩
  have hvar := ADMM.admm_step_variational_le hρ hf_conv (indicatorSum_convex_epigraph P hset_conv)
    (indicatorSum_ne_bot P) hinexact hpf.2.2.2.2 hpf.2.2.2.1 yStar k
  simp only [map_zero, inner_zero_right, add_zero] at hvar
  have hres_diff : P.compactC (x (k + 1)) + compactD m n (z k) - P.compactE =
      P.residual (x (k + 1)) (z (k + 1)) - compactD m n (z (k + 1) - z k) := by
    rw [EdgeAgreementProblem.residual_def, map_sub]
    abel
  rw [hres_diff, ← EdgeAgreementProblem.residual_def] at hvar
  have hobj_eq : P.totalObj (x (k + 1)) - P.totalObj xStar +
      (P.indicatorSum (z (k + 1))).toReal - (P.indicatorSum zStar).toReal =
      P.splitObjReal (x (k + 1)) (z (k + 1)) - P.splitObjReal xStar zStar := by
    change P.totalObj (x (k + 1)) - P.totalObj xStar +
        (P.indicatorSum (z (k + 1))).toReal - (P.indicatorSum zStar).toReal =
      (P.totalObj (x (k + 1)) + (P.indicatorSum (z (k + 1))).toReal) -
        (P.totalObj xStar + (P.indicatorSum zStar).toReal)
    ring
  rw [hobj_eq] at hvar
  have hcomb : 0 ≤ (1 / (2 * ρ)) * (‖y k - yStar‖ ^ 2 - ‖y (k + 1) - yStar‖ ^ 2) +
      (ρ / 2) * (‖compactD m n (z k - zStar)‖ ^ 2 - ‖compactD m n (z (k + 1) - zStar)‖ ^ 2) -
      (ρ / 2) * ‖P.residual (x (k + 1)) (z (k + 1)) - compactD m n (z (k + 1) - z k)‖ ^ 2 := by
    linarith
  rw [ADMM.admmLyapunovEnergy_def, ADMM.admmLyapunovEnergy_def]
  have h2 := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 2)
  have hring : 2 * ((1 / (2 * ρ)) * (‖y k - yStar‖ ^ 2 - ‖y (k + 1) - yStar‖ ^ 2) +
      (ρ / 2) * (‖compactD m n (z k - zStar)‖ ^ 2 - ‖compactD m n (z (k + 1) - zStar)‖ ^ 2) -
      (ρ / 2) * ‖P.residual (x (k + 1)) (z (k + 1)) - compactD m n (z (k + 1) - z k)‖ ^ 2) =
      ((1 / ρ) * ‖y k - yStar‖ ^ 2 + ρ * ‖compactD m n (z k - zStar)‖ ^ 2) -
      ((1 / ρ) * ‖y (k + 1) - yStar‖ ^ 2 + ρ * ‖compactD m n (z (k + 1) - zStar)‖ ^ 2) -
      ρ * ‖P.residual (x (k + 1)) (z (k + 1)) - compactD m n (z (k + 1) - z k)‖ ^ 2 := by
    ring
  linarith

/-- **Quadratic Lyapunov energy descent**: for every `k : ℕ`,
`V_{k+2} ≤ V_{k+1} - ρ ‖r_{k+2}‖² - ρ ‖D(z_{k+2} - z_{k+1})‖²`. -/
theorem EdgeAgreementProblem.lyapunov_descent {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar)
    (k : ℕ) :
    ADMM.admmLyapunovEnergy (compactD m n) ρ zStar yStar (z (k + 2)) (y (k + 2)) ≤
      ADMM.admmLyapunovEnergy (compactD m n) ρ zStar yStar (z (k + 1)) (y (k + 1)) -
        ρ * ‖P.residual (x (k + 2)) (z (k + 2))‖ ^ 2 -
        ρ * ‖compactD m n (z (k + 2) - z (k + 1))‖ ^ 2 := by
  have hnoninc := P.lyapunov_step_nonincrease hρ hf_conv hset_conv hset_ne htraj hsad (k + 1)
  have hmon := P.dual_diff_inner_D_z_diff_nonpos hρ hset_conv hset_ne htraj k
  have hy_eq : y (k + 2) - y (k + 1) = ρ • P.residual (x (k + 2)) (z (k + 2)) := by
    rw [(htraj (k + 1)).2.2, ADMM.admmDualUpdate_def, EdgeAgreementProblem.residual_def]
    abel
  rw [hy_eq, real_inner_smul_left] at hmon
  have hinner_nonpos :
      ⟪P.residual (x (k + 2)) (z (k + 2)), compactD m n (z (k + 2) - z (k + 1))⟫_ℝ ≤ 0 :=
    nonpos_of_mul_nonpos_right hmon hρ
  have hnorm_sq :
      ‖P.residual (x (k + 2)) (z (k + 2))‖ ^ 2 + ‖compactD m n (z (k + 2) - z (k + 1))‖ ^ 2 ≤
        ‖P.residual (x (k + 2)) (z (k + 2)) - compactD m n (z (k + 2) - z (k + 1))‖ ^ 2 := by
    rw [norm_sub_sq_real]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hnorm_sq hρ.le
  linarith

end LyapunovAnalysis

/-! ### Residual, objective, and primal-dual convergence -/

section Convergence

private lemma lyapunov_le_zero {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar)
    (k : ℕ) :
    ADMM.admmLyapunovEnergy (compactD m n) ρ zStar yStar (z k) (y k) ≤
      ADMM.admmLyapunovEnergy (compactD m n) ρ zStar yStar (z 0) (y 0) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      have hstep := P.lyapunov_step_nonincrease hρ hf_conv hset_conv hset_ne htraj hsad k
      have hdamp : 0 ≤
          ρ * ‖P.residual (x (k + 1)) (z (k + 1)) - compactD m n (z (k + 1) - z k)‖ ^ 2 := by
        positivity
      linarith

private lemma summable_residual_and_D_z_diff_sq {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar) :
    Summable (fun k ↦ ‖P.residual (x (k + 1)) (z (k + 1))‖ ^ 2) ∧
      Summable (fun k ↦ ‖compactD m n (z (k + 1) - z k)‖ ^ 2) := by
  set V : ℕ → ℝ := fun k ↦ ADMM.admmLyapunovEnergy (compactD m n) ρ zStar yStar (z k) (y k)
  set a : ℕ → ℝ := fun k ↦
    ρ * ‖P.residual (x (k + 2)) (z (k + 2))‖ ^ 2 + ρ * ‖compactD m n (z (k + 2) - z (k + 1))‖ ^ 2
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ by dsimp only [a]; positivity
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k ≤ V 0 := fun N ↦ by
    have hstep : ∀ k ∈ Finset.range N, a k ≤ V (k + 1) - V (k + 2) := fun k _ ↦ by
      have hdesc := P.lyapunov_descent hρ hf_conv hset_conv hset_ne htraj hsad k
      dsimp only [a, V]
      linarith
    have htele : ∑ k ∈ Finset.range N, (V (k + 1) - V (k + 2)) = V 1 - V (N + 1) := by
      simpa using Finset.sum_range_sub' (fun j ↦ V (j + 1)) N
    have hV1 : V 1 ≤ V 0 := lyapunov_le_zero P hρ hf_conv hset_conv hset_ne htraj hsad 1
    have hVN : 0 ≤ V (N + 1) := ADMM.admmLyapunovEnergy_nonneg hρ.le _ _ _ _ _
    linarith [Finset.sum_le_sum hstep]
  have hsum_a : Summable a := summable_of_sum_range_le ha_nonneg hsum_le
  have hsum_r2 : Summable (fun k ↦ ‖P.residual (x (k + 2)) (z (k + 2))‖ ^ 2) := by
    have h1 : Summable (fun k ↦ ρ * ‖P.residual (x (k + 2)) (z (k + 2))‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        have hnn : 0 ≤ ρ * ‖compactD m n (z (k + 2) - z (k + 1))‖ ^ 2 := by positivity
        dsimp only [a]; linarith) hsum_a
    simpa [inv_mul_cancel_left₀ hρ.ne'] using h1.mul_left ρ⁻¹
  have hsum_d2 : Summable (fun k ↦ ‖compactD m n (z (k + 2) - z (k + 1))‖ ^ 2) := by
    have h1 : Summable (fun k ↦ ρ * ‖compactD m n (z (k + 2) - z (k + 1))‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        have hnn : 0 ≤ ρ * ‖P.residual (x (k + 2)) (z (k + 2))‖ ^ 2 := by positivity
        dsimp only [a]; linarith) hsum_a
    simpa [inv_mul_cancel_left₀ hρ.ne'] using h1.mul_left ρ⁻¹
  exact ⟨(summable_nat_add_iff 1).mp hsum_r2, (summable_nat_add_iff 1).mp hsum_d2⟩

/-- **Square-summability of primal residuals**: `∑_{k=0}^∞ ‖r_{k+1}‖² < ∞`. -/
theorem EdgeAgreementProblem.summable_residual_sq {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar) :
    Summable (fun k ↦ ‖P.residual (x (k + 1)) (z (k + 1))‖ ^ 2) :=
  (summable_residual_and_D_z_diff_sq P hρ hf_conv hset_conv hset_ne htraj hsad).1

/-- **Square-summability of consecutive `D(z_{k+1} - z_k)` increments**:
`∑_{k=0}^∞ ‖D(z_{k+1} - z_k)‖² < ∞`. -/
theorem EdgeAgreementProblem.summable_D_z_diff_sq {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar) :
    Summable (fun k ↦ ‖compactD m n (z (k + 1) - z k)‖ ^ 2) :=
  (summable_residual_and_D_z_diff_sq P hρ hf_conv hset_conv hset_ne htraj hsad).2

private lemma tendsto_zero_of_summable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} (hsum : Summable (fun k ↦ ‖u k‖ ^ 2)) :
    Tendsto u atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hsqrt : Tendsto (fun k ↦ √(‖u k‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  have hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) :=
    hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (u k))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- **Primal residual convergence**: `r(x_k, z_k) → 0` as `k → ∞`. -/
theorem EdgeAgreementProblem.tendsto_residual_zero {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar) :
    Tendsto (fun k ↦ P.residual (x k) (z k)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_zero_of_summable_norm_sq
    (P.summable_residual_sq hρ hf_conv hset_conv hset_ne htraj hsad)

/-- **Vanishing of consecutive `D(z_{k+1} - z_k)` increments**: `D(z_{k+1} - z_k) → 0` as
`k → ∞`. -/
theorem EdgeAgreementProblem.tendsto_D_z_diff_zero {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar) :
    Tendsto (fun k ↦ compactD m n (z (k + 1) - z k)) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq
    (P.summable_D_z_diff_sq hρ hf_conv hset_conv hset_ne htraj hsad)

/-- **Split objective value convergence**: `ℓ(x_k, z_k) → ℓ(x*, z*)` as `k → ∞`. -/
theorem EdgeAgreementProblem.tendsto_splitObj {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar) :
    Tendsto (fun k ↦ P.splitObjReal (x k) (z k)) atTop (𝓝 (P.splitObjReal xStar zStar)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hdom := exists_finite_domain P hset_ne
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) (indicatorSum_ne_bot P) hdom
  set V0 : ℝ := ADMM.admmLyapunovEnergy (compactD m n) ρ zStar yStar (z 0) (y 0)
  have hV0_nonneg : 0 ≤ V0 := ADMM.admmLyapunovEnergy_nonneg hρ.le _ _ _ _ _
  have hy_bdd : ∀ k : ℕ, ‖y k‖ ≤ ‖yStar‖ + √(ρ * V0) := fun k ↦ by
    have hVk := lyapunov_le_zero P hρ hf_conv hset_conv hset_ne htraj hsad k
    rw [ADMM.admmLyapunovEnergy_def] at hVk
    have hterm : 0 ≤ ρ * ‖compactD m n (z k - zStar)‖ ^ 2 := by positivity
    have hsq : ‖y k - yStar‖ ^ 2 ≤ ρ * V0 := by
      have hmul :=
        mul_le_mul_of_nonneg_left (show (1 / ρ) * ‖y k - yStar‖ ^ 2 ≤ V0 by linarith) hρ.le
      have hcancel : ρ * ((1 / ρ) * ‖y k - yStar‖ ^ 2) = ‖y k - yStar‖ ^ 2 := by field_simp [hρ.ne']
      linarith
    have hdiff : ‖y k - yStar‖ ≤ √(ρ * V0) := by
      rw [← Real.sqrt_sq (norm_nonneg (y k - yStar))]
      exact Real.sqrt_le_sqrt hsq
    have htri : ‖y k‖ ≤ ‖y k - yStar‖ + ‖yStar‖ := by
      simpa using norm_add_le (y k - yStar) yStar
    linarith
  have hDz_bdd : ∀ k : ℕ, ‖compactD m n (z k - zStar)‖ ≤ √(V0 / ρ) := fun k ↦ by
    have hVk := lyapunov_le_zero P hρ hf_conv hset_conv hset_ne htraj hsad k
    rw [ADMM.admmLyapunovEnergy_def] at hVk
    have hterm : 0 ≤ (1 / ρ) * ‖y k - yStar‖ ^ 2 := by positivity
    have hsq : ‖compactD m n (z k - zStar)‖ ^ 2 ≤ V0 / ρ := by
      rw [le_div_iff₀ hρ, mul_comm]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (compactD m n (z k - zStar)))]
    exact Real.sqrt_le_sqrt hsq
  have hr_succ : Tendsto (fun k ↦ P.residual (x (k + 1)) (z (k + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (P.tendsto_residual_zero hρ hf_conv hset_conv hset_ne htraj hsad)
  have hd_succ : Tendsto (fun k ↦ compactD m n (z (k + 1) - z k)) atTop (𝓝 0) :=
    P.tendsto_D_z_diff_zero hρ hf_conv hset_conv hset_ne htraj hsad
  have ht1 : Tendsto (fun k ↦ -⟪yStar, P.residual (x (k + 1)) (z (k + 1))⟫_ℝ) atTop (𝓝 0) := by
    simpa using (tendsto_inner_of_bdd_of_tendsto_zero (fun _ ↦ le_rfl) hr_succ).neg
  have ht2 : Tendsto (fun k ↦ -⟪y (k + 1), P.residual (x (k + 1)) (z (k + 1))⟫_ℝ) atTop (𝓝 0) := by
    simpa using (tendsto_inner_of_bdd_of_tendsto_zero (fun k ↦ hy_bdd (k + 1)) hr_succ).neg
  have ht3 : Tendsto (fun k ↦
      -ρ * ⟪compactD m n (z (k + 1) - z k),
        -P.residual (x (k + 1)) (z (k + 1)) + compactD m n (z (k + 1) - zStar)⟫_ℝ)
      atTop (𝓝 0) := by
    have hvec_bdd : ∀ k : ℕ,
        ‖-P.residual (x (k + 1)) (z (k + 1)) + compactD m n (z (k + 1) - zStar)‖ ≤
          ‖P.residual (x (k + 1)) (z (k + 1))‖ + √(V0 / ρ) := fun k ↦ by
      calc ‖-P.residual (x (k + 1)) (z (k + 1)) + compactD m n (z (k + 1) - zStar)‖
          ≤ ‖-P.residual (x (k + 1)) (z (k + 1))‖ + ‖compactD m n (z (k + 1) - zStar)‖ :=
            norm_add_le _ _
        _ ≤ ‖P.residual (x (k + 1)) (z (k + 1))‖ + √(V0 / ρ) := by
            rw [norm_neg]
            linarith [hDz_bdd (k + 1)]
    have hnorm_lim : Tendsto (fun k ↦ ‖P.residual (x (k + 1)) (z (k + 1))‖) atTop (𝓝 0) := by
      simpa using hr_succ.norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) 1 zero_lt_one
    set B : ℝ := 1 + ∑ j ∈ Finset.range N, ‖P.residual (x (j + 1)) (z (j + 1))‖
    have hB : ∀ k : ℕ, ‖P.residual (x (k + 1)) (z (k + 1))‖ ≤ B := fun k ↦ by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖P.residual (x (j + 1)) (z (j + 1))‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      rcases le_or_gt N k with hk | hk
      · have h1 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
        dsimp only [B]; linarith
      · have h2 := Finset.single_le_sum (fun j _ ↦ norm_nonneg (P.residual (x (j + 1)) (z (j + 1))))
          (Finset.mem_range.mpr hk)
        dsimp only [B]; linarith
    have hvec_unif : ∀ k : ℕ,
        ‖-P.residual (x (k + 1)) (z (k + 1)) + compactD m n (z (k + 1) - zStar)‖ ≤
          B + √(V0 / ρ) := fun k ↦
      (hvec_bdd k).trans (by linarith [hB k])
    have hinner := (tendsto_inner_of_bdd_of_tendsto_zero hvec_unif hd_succ).congr
      fun k ↦ real_inner_comm _ _
    have hmul := (tendsto_const_nhds (x := -ρ)).mul hinner
    rw [mul_zero] at hmul
    exact hmul
  have hupper : Tendsto (fun k ↦
      -⟪y (k + 1), P.residual (x (k + 1)) (z (k + 1))⟫_ℝ -
        ρ * ⟪compactD m n (z (k + 1) - z k),
          -P.residual (x (k + 1)) (z (k + 1)) + compactD m n (z (k + 1) - zStar)⟫_ℝ)
      atTop (𝓝 0) := by
    have hsum := ht2.add ht3
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦ by ring
  have hgap : Tendsto (fun k ↦
      P.splitObjReal (x (k + 1)) (z (k + 1)) - P.splitObjReal xStar zStar) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht1 hupper (fun k ↦ ?_) (fun k ↦ ?_)
    · have hz_sat : P.SatisfiesLocalSets (z (k + 1)) :=
        (indicatorSum_ne_top_iff P (z (k + 1))).mp
          ((htraj k).2.1.ne_top_of_ne_top hpf.2.2.2.1)
      linarith [P.objective_suboptimality_lower_bound hset_ne hsad (x' := x (k + 1)) hz_sat]
    · exact P.objective_suboptimality_upper_bound hρ hf_conv hset_conv hset_ne htraj hsad k
  have hfinal := hgap.add (tendsto_const_nhds (x := P.splitObjReal xStar zStar))
  rw [zero_add] at hfinal
  exact hfinal.congr fun k ↦ sub_add_cancel _ _

/-- **Full primal-dual iterate convergence to a saddle point**: there exists a saddle point
`(x̃, z̃, ỹ)` of the unaugmented Lagrangian such that `x_k → x̃`, `z_k → z̃`, and `y_k → ỹ` as
`k → ∞`. -/
theorem EdgeAgreementProblem.exists_limit_saddlePoint {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj)
    (hset_closed : ∀ i, IsClosed (P.localSet i))
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y)
    {xStar zStar : NetworkVec m n} {yStar : DualVec m n}
    (hsad : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE xStar zStar yStar) :
    ∃ (xTil zTil : NetworkVec m n) (yTil : DualVec m n),
      Tendsto x atTop (𝓝 xTil) ∧
      Tendsto z atTop (𝓝 zTil) ∧
      Tendsto y atTop (𝓝 yTil) ∧
      ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
        P.compactC (compactD m n) P.compactE xTil zTil yTil := by
  have hdom := exists_finite_domain P hset_ne
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) (indicatorSum_ne_bot P) hdom
  set V0 : ℝ := ADMM.admmLyapunovEnergy (compactD m n) ρ zStar yStar (z 0) (y 0)
  have hV0_nonneg : 0 ≤ V0 := ADMM.admmLyapunovEnergy_nonneg hρ.le _ _ _ _ _
  have hy_bdd : ∀ k : ℕ, ‖y k‖ ≤ ‖yStar‖ + √(ρ * V0) := fun k ↦ by
    have hVk := lyapunov_le_zero P hρ hf_conv hset_conv hset_ne htraj hsad k
    rw [ADMM.admmLyapunovEnergy_def] at hVk
    have hterm : 0 ≤ ρ * ‖compactD m n (z k - zStar)‖ ^ 2 := by positivity
    have hsq : ‖y k - yStar‖ ^ 2 ≤ ρ * V0 := by
      have hmul :=
        mul_le_mul_of_nonneg_left (show (1 / ρ) * ‖y k - yStar‖ ^ 2 ≤ V0 by linarith) hρ.le
      have hcancel : ρ * ((1 / ρ) * ‖y k - yStar‖ ^ 2) = ‖y k - yStar‖ ^ 2 := by field_simp [hρ.ne']
      linarith
    have hdiff : ‖y k - yStar‖ ≤ √(ρ * V0) := by
      rw [← Real.sqrt_sq (norm_nonneg (y k - yStar))]
      exact Real.sqrt_le_sqrt hsq
    have htri : ‖y k‖ ≤ ‖y k - yStar‖ + ‖yStar‖ := by
      simpa using norm_add_le (y k - yStar) yStar
    linarith
  have hz_bdd : ∀ k : ℕ, ‖z k‖ ≤ ‖zStar‖ + √(V0 / ρ) := fun k ↦ by
    have hVk := lyapunov_le_zero P hρ hf_conv hset_conv hset_ne htraj hsad k
    rw [ADMM.admmLyapunovEnergy_def, norm_compactD_eq] at hVk
    have hterm : 0 ≤ (1 / ρ) * ‖y k - yStar‖ ^ 2 := by positivity
    have hsq : ‖z k - zStar‖ ^ 2 ≤ V0 / ρ := by
      rw [le_div_iff₀ hρ, mul_comm]
      linarith
    have hdiff : ‖z k - zStar‖ ≤ √(V0 / ρ) := by
      rw [← Real.sqrt_sq (norm_nonneg (z k - zStar))]
      exact Real.sqrt_le_sqrt hsq
    have htri : ‖z k‖ ≤ ‖z k - zStar‖ + ‖zStar‖ := by
      simpa using norm_add_le (z k - zStar) zStar
    linarith
  set R : ℝ := max (‖zStar‖ + √(V0 / ρ)) (‖yStar‖ + √(ρ * V0))
  have hpair_mem : ∀ k : ℕ, (z (k + 1), y (k + 1)) ∈
      Metric.closedBall (0 : NetworkVec m n × DualVec m n) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le ((hz_bdd (k + 1)).trans (le_max_left _ _))
      ((hy_bdd (k + 1)).trans (le_max_right _ _))
  obtain ⟨⟨zTil, yTil⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : NetworkVec m n × DualVec m n) R).tendsto_subseq hpair_mem
  have hz_sub : Tendsto (fun j ↦ z (φ j + 1)) atTop (𝓝 zTil) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hy_sub : Tendsto (fun j ↦ y (φ j + 1)) atTop (𝓝 yTil) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hr_lim : Tendsto (fun k ↦ P.residual (x k) (z k)) atTop (𝓝 0) :=
    P.tendsto_residual_zero hρ hf_conv hset_conv hset_ne htraj hsad
  have hd_lim : Tendsto (fun k ↦ compactD m n (z (k + 1) - z k)) atTop (𝓝 0) :=
    P.tendsto_D_z_diff_zero hρ hf_conv hset_conv hset_ne htraj hsad
  have hshift_mono : StrictMono (fun j ↦ φ j + 1) := fun a b hab ↦ Nat.succ_lt_succ (hφ_mono hab)
  have hr_sub : Tendsto (fun j ↦ P.residual (x (φ j + 1)) (z (φ j + 1))) atTop (𝓝 0) :=
    hr_lim.comp hshift_mono.tendsto_atTop
  have hd_sub : Tendsto (fun j ↦ compactD m n (z (φ j + 1) - z (φ j))) atTop (𝓝 0) :=
    hd_lim.comp hφ_mono.tendsto_atTop
  have hx_sub : Tendsto (fun j ↦ x (φ j + 1)) atTop (𝓝 zTil) := by
    have hfst_sub : Tendsto (fun j ↦ dualFstCLM m n (P.residual (x (φ j + 1)) (z (φ j + 1))))
        atTop (𝓝 0) := by
      have h := ((dualFstCLM m n).continuous.tendsto 0).comp hr_sub
      rw [map_zero] at h
      exact h
    have hsum := hz_sub.add hfst_sub
    rw [add_zero] at hsum
    refine hsum.congr fun j ↦ ?_
    rw [dualFstCLM_residual]
    abel
  have hfeas_til : P.compactC zTil + compactD m n zTil = P.compactE := by
    have hres_cont : Tendsto (fun j ↦ P.residual (x (φ j + 1)) (z (φ j + 1))) atTop
        (𝓝 (P.residual zTil zTil)) := by
      rw [EdgeAgreementProblem.residual_def]
      exact (((P.compactC.continuous.tendsto zTil).comp hx_sub).add
        (((compactD m n).continuous.tendsto zTil).comp hz_sub)).sub tendsto_const_nhds
    have hres0 : P.residual zTil zTil = 0 := tendsto_nhds_unique hres_cont hr_sub
    rw [EdgeAgreementProblem.residual_def, sub_eq_zero] at hres0
    exact hres0
  have hzTil_sat : P.SatisfiesLocalSets zTil := by
    intro i
    refine (hset_closed i).mem_of_tendsto
      (((agentBlockCLM m n i).continuous.tendsto zTil).comp hz_sub)
      (Eventually.of_forall fun j ↦ ?_)
    exact ((indicatorSum_ne_top_iff P (z (φ j + 1))).mp
      ((htraj (φ j)).2.1.ne_top_of_ne_top hpf.2.2.2.1)) i
  have hf_cont : Continuous P.totalObj := by
    rw [← continuousOn_univ, ← interior_univ]
    exact hf_conv.continuousOn_interior
  have hsad_til : ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
      P.compactC (compactD m n) P.compactE zTil zTil yTil := by
    refine ⟨fun lam ↦ ?_, fun u w ↦ ?_⟩
    · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas_til,
        ADMM.admmLagrangian_of_feasible _ _ hfeas_til]
    · by_cases hw : P.SatisfiesLocalSets w
      · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas_til, ADMM.admmLagrangian_def,
          indicatorSum_eq_zero_of_satisfies P hzTil_sat,
          indicatorSum_eq_zero_of_satisfies P hw, add_zero, add_zero, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        suffices hgap : P.totalObj zTil - P.totalObj u ≤
            ⟪yTil, P.compactC u + compactD m n w - P.compactE⟫_ℝ by linarith
        have hstep_le : ∀ j : ℕ, P.totalObj (x (φ j + 1)) - P.totalObj u ≤
            ⟪y (φ j + 1),
                P.compactC (u - x (φ j + 1)) + compactD m n (w - z (φ j + 1))⟫_ℝ -
              ρ * ⟪compactD m n (z (φ j + 1) - z (φ j)),
                P.compactC (u - x (φ j + 1))⟫_ℝ := fun j ↦ by
          have hx_sub_j := ADMM.subgrad_of_isAdmmXMin hρ hf_conv (htraj (φ j)).1 u
          have hw_top : P.indicatorSum w ≠ ⊤ := (indicatorSum_ne_top_iff P w).mpr hw
          have hz_sub_j := ADMM.subgrad_of_isAdmmZMin hρ (indicatorSum_convex_epigraph P hset_conv)
            (indicatorSum_ne_bot P) (htraj (φ j)).2.1 hw_top
          have hy_eq : y (φ j + 1) = y (φ j) + ρ • P.residual (x (φ j + 1)) (z (φ j + 1)) := by
            rw [(htraj (φ j)).2.2, ADMM.admmDualUpdate_def, EdgeAgreementProblem.residual_def]
          have hy_shift : y (φ j) + ρ •
              (P.compactC (x (φ j + 1)) + compactD m n (z (φ j)) - P.compactE) =
              y (φ j + 1) - ρ • compactD m n (z (φ j + 1) - z (φ j)) := by
            rw [hy_eq, EdgeAgreementProblem.residual_def, map_sub, smul_sub]
            module
          rw [hy_shift, inner_sub_left, real_inner_smul_left] at hx_sub_j
          rw [← EdgeAgreementProblem.residual_def, ← hy_eq,
            indicatorSum_eq_zero_of_satisfies P hw, EReal.toReal_zero, sub_zero] at hz_sub_j
          have hz_nonneg : 0 ≤ (P.indicatorSum (z (φ j + 1))).toReal := by
            have hz_j_sat : P.SatisfiesLocalSets (z (φ j + 1)) :=
              (indicatorSum_ne_top_iff P (z (φ j + 1))).mp
                ((htraj (φ j)).2.1.ne_top_of_ne_top hpf.2.2.2.1)
            rw [indicatorSum_eq_zero_of_satisfies P hz_j_sat, EReal.toReal_zero]
          rw [inner_add_right]
          linarith
        have hlhs : Tendsto (fun j ↦ P.totalObj (x (φ j + 1)) - P.totalObj u) atTop
            (𝓝 (P.totalObj zTil - P.totalObj u)) :=
          ((hf_cont.tendsto zTil).comp hx_sub).sub tendsto_const_nhds
        have hvec1 : Tendsto
            (fun j ↦ P.compactC (u - x (φ j + 1)) + compactD m n (w - z (φ j + 1)))
            atTop (𝓝 (P.compactC u + compactD m n w - P.compactE)) := by
          have hlim : Tendsto
              (fun j ↦ P.compactC (u - x (φ j + 1)) + compactD m n (w - z (φ j + 1)))
              atTop (𝓝 (P.compactC (u - zTil) + compactD m n (w - zTil))) :=
            ((P.compactC.continuous.tendsto _).comp (tendsto_const_nhds.sub hx_sub)).add
              (((compactD m n).continuous.tendsto _).comp (tendsto_const_nhds.sub hz_sub))
          have htarget : P.compactC (u - zTil) + compactD m n (w - zTil) =
              P.compactC u + compactD m n w - P.compactE := by
            rw [map_sub, map_sub, ← hfeas_til]
            abel
          rwa [htarget] at hlim
        have hvec2 : Tendsto (fun j ↦ P.compactC (u - x (φ j + 1))) atTop
            (𝓝 (P.compactC (u - zTil))) :=
          (P.compactC.continuous.tendsto _).comp (tendsto_const_nhds.sub hx_sub)
        have hrhs : Tendsto (fun j ↦
            ⟪y (φ j + 1),
                P.compactC (u - x (φ j + 1)) + compactD m n (w - z (φ j + 1))⟫_ℝ -
              ρ * ⟪compactD m n (z (φ j + 1) - z (φ j)),
                P.compactC (u - x (φ j + 1))⟫_ℝ)
            atTop (𝓝 ⟪yTil, P.compactC u + compactD m n w - P.compactE⟫_ℝ) := by
          have h1 := Filter.Tendsto.inner (𝕜 := ℝ) hy_sub hvec1
          have h2 : Tendsto (fun j ↦
              ρ * ⟪compactD m n (z (φ j + 1) - z (φ j)), P.compactC (u - x (φ j + 1))⟫_ℝ)
              atTop (𝓝 0) := by
            have h := (tendsto_const_nhds (x := ρ)).mul
              (Filter.Tendsto.inner (𝕜 := ℝ) hd_sub hvec2)
            rw [inner_zero_left (𝕜 := ℝ), mul_zero] at h
            exact h
          have hsub := h1.sub h2
          rw [sub_zero] at hsub
          exact hsub
        exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep_le)
      · have htop : P.indicatorSum w = ⊤ :=
          not_ne_iff.mp fun hne ↦ hw ((indicatorSum_ne_top_iff P w).mp hne)
        rw [ADMM.admmLagrangian_def _ P.indicatorSum P.compactC (compactD m n) P.compactE
            u w yTil, htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  set Vtil : ℕ → ℝ := fun k ↦ ADMM.admmLyapunovEnergy (compactD m n) ρ zTil yTil (z k) (y k)
  have hVtil_anti : Antitone Vtil := antitone_nat_of_succ_le fun k ↦ by
    have hstep := P.lyapunov_step_nonincrease hρ hf_conv hset_conv hset_ne htraj hsad_til k
    have hdamp : 0 ≤
        ρ * ‖P.residual (x (k + 1)) (z (k + 1)) - compactD m n (z (k + 1) - z k)‖ ^ 2 := by
      positivity
    dsimp only [Vtil]
    linarith
  have hVtil_sub : Tendsto (fun j ↦ Vtil (φ j + 1)) atTop (𝓝 0) := by
    have hy_norm : Tendsto (fun j ↦ ‖y (φ j + 1) - yTil‖ ^ 2) atTop (𝓝 0) := by
      have h := (hy_sub.sub (tendsto_const_nhds (x := yTil))).norm.pow 2
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h
      exact h
    have hz_norm : Tendsto (fun j ↦ ‖compactD m n (z (φ j + 1) - zTil)‖ ^ 2) atTop (𝓝 0) := by
      have hz0 : Tendsto (fun j ↦ z (φ j + 1) - zTil) atTop (𝓝 0) := by
        have h := hz_sub.sub (tendsto_const_nhds (x := zTil))
        rw [sub_self] at h
        exact h
      have h := (((compactD m n).continuous.tendsto 0).comp hz0).norm.pow 2
      simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h
      exact h
    have hcomb := ((tendsto_const_nhds (x := (1 / ρ))).mul hy_norm).add
      ((tendsto_const_nhds (x := ρ)).mul hz_norm)
    simp only [mul_zero, add_zero] at hcomb
    exact hcomb
  have hVtil_lim : Tendsto Vtil atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hVtil_sub) ε hε
    refine ⟨φ J + 1, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ADMM.admmLyapunovEnergy_nonneg hρ.le _ _ _ _ _)]
    have hJ0 := hJ J le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (ADMM.admmLyapunovEnergy_nonneg hρ.le _ _ _ _ _)] at hJ0
    exact (hVtil_anti hk).trans_lt hJ0
  have hy_lim : Tendsto y atTop (𝓝 yTil) := by
    have hmul : Tendsto (fun k ↦ ρ * Vtil k) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := ρ)).mul hVtil_lim
      rw [mul_zero] at h
      exact h
    have hsq : Tendsto (fun k ↦ ‖y k - yTil‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      have hnonneg : 0 ≤ ρ * ‖compactD m n (z k - zTil)‖ ^ 2 := by positivity
      have hle : (1 / ρ) * ‖y k - yTil‖ ^ 2 ≤ Vtil k := by
        dsimp only [Vtil]; rw [ADMM.admmLyapunovEnergy_def]; linarith
      have hmul2 := mul_le_mul_of_nonneg_left hle hρ.le
      have hcancel : ρ * ((1 / ρ) * ‖y k - yTil‖ ^ 2) = ‖y k - yTil‖ ^ 2 := by field_simp [hρ.ne']
      linarith
    have hsqrt : Tendsto (fun k ↦ √(‖y k - yTil‖ ^ 2)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at h
      exact h
    have hnorm : Tendsto (fun k ↦ ‖y k - yTil‖) atTop (𝓝 0) :=
      hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hz_lim : Tendsto z atTop (𝓝 zTil) := by
    have hmul : Tendsto (fun k ↦ ρ⁻¹ * Vtil k) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := ρ⁻¹)).mul hVtil_lim
      rw [mul_zero] at h
      exact h
    have hsq : Tendsto (fun k ↦ ‖z k - zTil‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      have hnonneg : 0 ≤ (1 / ρ) * ‖y k - yTil‖ ^ 2 := by positivity
      have hle : ρ * ‖z k - zTil‖ ^ 2 ≤ Vtil k := by
        dsimp only [Vtil]; rw [ADMM.admmLyapunovEnergy_def, norm_compactD_eq]; linarith
      have hmul2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hρ.le)
      have hcancel : ρ⁻¹ * (ρ * ‖z k - zTil‖ ^ 2) = ‖z k - zTil‖ ^ 2 := by field_simp [hρ.ne']
      linarith
    have hsqrt : Tendsto (fun k ↦ √(‖z k - zTil‖ ^ 2)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at h
      exact h
    have hnorm : Tendsto (fun k ↦ ‖z k - zTil‖) atTop (𝓝 0) :=
      hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hx_lim : Tendsto x atTop (𝓝 zTil) := by
    have hfst : Tendsto (fun k ↦ dualFstCLM m n (P.residual (x k) (z k))) atTop (𝓝 0) := by
      have h := ((dualFstCLM m n).continuous.tendsto 0).comp hr_lim
      rw [map_zero] at h
      exact h
    have hsum := hz_lim.add hfst
    rw [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    rw [dualFstCLM_residual]
    abel
  exact ⟨zTil, zTil, yTil, hx_lim, hz_lim, hy_lim, hsad_til⟩

/-- **Main convergence theorem for distributed edge-agreement ADMM**: under `0 < ρ`,
well-configured edge agreements (`ker H̄ᵀ ∩ image P̄ = {0}`), nonempty closed convex local
constraint sets, and existence of a saddle point `(x*, z*, y*)`, every compact ADMM trajectory
`(x_k, z_k, y_k)` satisfies:
1. agent-wise consensus residuals `x_{i,k} - z_{i,k} → 0` for all `i`;
2. edge-agreement residuals `A_e (x_{src e, k} - x_{dst e, k}) - b_e → 0` for all edges `e`;
3. split objective convergence `ℓ(x_k, z_k) → ℓ*`;
4. full primal-dual iterate convergence `(x_k, z_k, y_k) → (x̃, z̃, ỹ)` to a saddle point of `L₀`
   where `x̃` is an optimal solution of the original edge-agreement problem and `ỹ` maximizes the
   Lagrangian dual objective. -/
theorem EdgeAgreementProblem.main_convergence_theorem {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hwc : IsWellConfigured P.graph P.edgeData)
    (hset_closed : ∀ i, IsClosed (P.localSet i))
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    (hsad : P.HasSaddlePoint)
    {x z : ℕ → NetworkVec m n} {y : ℕ → DualVec m n}
    (htraj : P.IsCompactAdmmTraj ρ x z y) :
    (∀ i : Fin m, Tendsto (fun k ↦ agentBlockCLM m n i (x k) - agentBlockCLM m n i (z k))
      atTop (𝓝 0)) ∧
    (∀ e : Fin mbar, Tendsto (fun k ↦
      (P.edgeData.mat e) *ᵥ
        (agentBlockCLM m n (P.graph.src e) (x k) -
          agentBlockCLM m n (P.graph.dst e) (x k)).ofLp -
        (P.edgeData.rhs e).ofLp) atTop (𝓝 0)) ∧
    Tendsto (fun k ↦ P.splitObjReal (x k) (z k)) atTop (𝓝 P.optimalObjValue) ∧
    ∃ (xTil zTil : NetworkVec m n) (yTil : DualVec m n),
      Tendsto x atTop (𝓝 xTil) ∧
      Tendsto z atTop (𝓝 zTil) ∧
      Tendsto y atTop (𝓝 yTil) ∧
      ADMM.IsAdmmSaddlePoint (fun u ↦ (P.totalObj u : EReal)) P.indicatorSum
        P.compactC (compactD m n) P.compactE xTil zTil yTil ∧
      P.IsOptimal xTil ∧
      (∀ y' : DualVec m n, ∀ v : ℝ,
        (∀ u w, (v : EReal) ≤ P.unaugLagrangian u w y') →
        (v : EReal) ≤ P.unaugLagrangian xTil zTil yTil) := by
  obtain ⟨hf_conv, xStar, zStar, yStar, hsad_pt⟩ := hsad
  have hr_lim : Tendsto (fun k ↦ P.residual (x k) (z k)) atTop (𝓝 0) :=
    P.tendsto_residual_zero hρ hf_conv hset_conv hset_ne htraj hsad_pt
  have hpart1 : ∀ i : Fin m,
      Tendsto (fun k ↦ agentBlockCLM m n i (x k) - agentBlockCLM m n i (z k)) atTop (𝓝 0) := by
    intro i
    have hcomp : Tendsto
        (fun k ↦ agentBlockCLM m n i (dualFstCLM m n (P.residual (x k) (z k)))) atTop (𝓝 0) := by
      have h := (((agentBlockCLM m n i).comp (dualFstCLM m n)).continuous.tendsto 0).comp hr_lim
      rw [map_zero] at h
      exact h
    refine hcomp.congr fun k ↦ ?_
    rw [dualFstCLM_residual, map_sub]
  have hpart2 : ∀ e : Fin mbar, Tendsto (fun k ↦
      (P.edgeData.mat e) *ᵥ
        (agentBlockCLM m n (P.graph.src e) (x k) -
          agentBlockCLM m n (P.graph.dst e) (x k)).ofLp -
        (P.edgeData.rhs e).ofLp) atTop (𝓝 0) := by
    set L : EdgeVec mbar n →L[ℝ] NetworkVec m n := (P.graph.liftedIncidenceCLM n).adjoint
    set S : Submodule ℝ (EdgeVec mbar n) := LinearMap.range P.edgeData.blockProjCLM.toLinearMap
    have hker : LinearMap.ker (L.toLinearMap.domRestrict S) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨u, hu⟩ hmem
      have hu_mem : u ∈ LinearMap.ker L.toLinearMap ⊓ S := ⟨hmem, hu⟩
      have hwc_eq : LinearMap.ker (P.graph.liftedIncidenceCLM n).adjoint.toLinearMap ⊓
          LinearMap.range P.edgeData.blockProjCLM.toLinearMap = ⊥ := hwc
      rw [hwc_eq, Submodule.mem_bot] at hu_mem
      exact Subtype.ext hu_mem
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (L.toLinearMap.domRestrict S) hker
    let gCLM : NetworkVec m n →L[ℝ] S := g.toContinuousLinearMap
    have hw_lim : Tendsto (fun k ↦
        P.edgeData.blockProjCLM (P.graph.liftedIncidenceCLM n (x k) - P.edgeData.stackedOffset))
        atTop (𝓝 0) := by
      have hsnd_lim : Tendsto (fun k ↦
          L (P.edgeData.blockProjCLM
            (P.graph.liftedIncidenceCLM n (x k) - P.edgeData.stackedOffset)))
          atTop (𝓝 0) := by
        have h := ((dualSndCLM m n).continuous.tendsto 0).comp hr_lim
        rw [map_zero] at h
        exact h.congr fun k ↦ dualSndCLM_residual P (x k) (z k)
      have hsub_lim : Tendsto (fun k ↦
          gCLM (L (P.edgeData.blockProjCLM
            (P.graph.liftedIncidenceCLM n (x k) - P.edgeData.stackedOffset))))
          atTop (𝓝 0) := by
        have h := (gCLM.continuous.tendsto 0).comp hsnd_lim
        rw [map_zero] at h
        exact h
      have hval := continuous_subtype_val.continuousAt.tendsto.comp hsub_lim
      rw [ZeroMemClass.coe_zero] at hval
      refine hval.congr fun k ↦ ?_
      set u := P.edgeData.blockProjCLM
        (P.graph.liftedIncidenceCLM n (x k) - P.edgeData.stackedOffset)
      have huS : u ∈ S := ⟨P.graph.liftedIncidenceCLM n (x k) - P.edgeData.stackedOffset, rfl⟩
      exact congrArg Subtype.val (DFunLike.congr_fun hg ⟨u, huS⟩)
    intro e
    let matLM : AgentVec n →ₗ[ℝ] (Fin (P.edgeData.dim e) → ℝ) :=
      (Matrix.mulVecLin (P.edgeData.mat e)).comp
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    let matCLM : AgentVec n →L[ℝ] (Fin (P.edgeData.dim e) → ℝ) := matLM.toContinuousLinearMap
    have hedge_lim : Tendsto (fun k ↦
        matCLM (edgeBlockCLM mbar n e
          (P.edgeData.blockProjCLM
            (P.graph.liftedIncidenceCLM n (x k) - P.edgeData.stackedOffset))))
        atTop (𝓝 0) := by
      have h := ((matCLM.comp (edgeBlockCLM mbar n e)).continuous.tendsto 0).comp hw_lim
      rw [map_zero] at h
      exact h
    refine hedge_lim.congr fun k ↦ ?_
    exact (edge_residual_eq_mat_mulVec_blockProj P (x k) e).symm
  obtain ⟨xTil, zTil, yTil, hx_lim, hz_lim, hy_lim, hsad_til⟩ :=
    P.exists_limit_saddlePoint hρ hf_conv hset_closed hset_conv hset_ne htraj hsad_pt
  have hdom := exists_finite_domain P hset_ne
  have hpf_til := hsad_til.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) (indicatorSum_ne_bot P) hdom
  have hzTil_sat : P.SatisfiesLocalSets zTil := (indicatorSum_ne_top_iff P zTil).mp hpf_til.2.2.2.1
  have hres_til : P.residual xTil zTil = 0 := by
    rw [EdgeAgreementProblem.residual_def, sub_eq_zero]
    exact hpf_til.2.2.2.2
  obtain ⟨hxTil_eq, hxTil_edge⟩ := (residual_eq_zero_iff P hwc xTil zTil).mp hres_til
  have hxTil_sat : P.SatisfiesLocalSets xTil := hxTil_eq ▸ hzTil_sat
  have hopt_val : P.splitObjReal xTil zTil = P.optimalObjValue := by
    set S_opt : Set ℝ := { v : ℝ | ∃ u w : NetworkVec m n,
      P.SatisfiesLocalSets w ∧ u = w ∧ P.SatisfiesEdgeAgreements u ∧ v = P.splitObjReal u w }
    have hmem : P.splitObjReal xTil zTil ∈ S_opt :=
      ⟨xTil, zTil, hzTil_sat, hxTil_eq, hxTil_edge, rfl⟩
    have hbdd : BddBelow S_opt := by
      refine ⟨P.splitObjReal xTil zTil, ?_⟩
      rintro v ⟨u, w, hw_sat, huw, hedge_u, rfl⟩
      have hres_uw : P.compactC u + compactD m n w = P.compactE := by
        rw [← sub_eq_zero, ← EdgeAgreementProblem.residual_def]
        exact (residual_eq_zero_iff P hwc u w).mpr ⟨huw, hedge_u⟩
      have hopt := hsad_til.primal_optimal (fun _ ↦ EReal.coe_ne_bot _) (indicatorSum_ne_bot P)
        hdom hres_uw
      rw [indicatorSum_eq_zero_of_satisfies P hzTil_sat, indicatorSum_eq_zero_of_satisfies P hw_sat,
        add_zero, add_zero, EReal.coe_le_coe_iff] at hopt
      rw [splitObjReal_of_satisfies P xTil hzTil_sat, splitObjReal_of_satisfies P u hw_sat]
      exact hopt
    exact le_antisymm (le_csInf ⟨_, hmem⟩ fun v ⟨u, w, hw_sat, huw, hedge_u, hv⟩ ↦ by
      rw [hv]
      have hres_uw : P.compactC u + compactD m n w = P.compactE := by
        rw [← sub_eq_zero, ← EdgeAgreementProblem.residual_def]
        exact (residual_eq_zero_iff P hwc u w).mpr ⟨huw, hedge_u⟩
      have hopt := hsad_til.primal_optimal (fun _ ↦ EReal.coe_ne_bot _) (indicatorSum_ne_bot P)
        hdom hres_uw
      rw [indicatorSum_eq_zero_of_satisfies P hzTil_sat, indicatorSum_eq_zero_of_satisfies P hw_sat,
        add_zero, add_zero, EReal.coe_le_coe_iff] at hopt
      rw [splitObjReal_of_satisfies P xTil hzTil_sat, splitObjReal_of_satisfies P u hw_sat]
      exact hopt) (csInf_le hbdd hmem)
  have hpart3 : Tendsto (fun k ↦ P.splitObjReal (x k) (z k)) atTop (𝓝 P.optimalObjValue) := by
    rw [← hopt_val]
    exact P.tendsto_splitObj hρ hf_conv hset_conv hset_ne htraj hsad_til
  have hpart4_opt : P.IsOptimal xTil := by
    refine ⟨⟨hxTil_sat, hxTil_edge⟩, fun u ⟨hu_sat, hu_edge⟩ ↦ ?_⟩
    have hres_uu : P.compactC u + compactD m n u = P.compactE := by
      rw [← sub_eq_zero, ← EdgeAgreementProblem.residual_def]
      exact (residual_eq_zero_iff P hwc u u).mpr ⟨rfl, hu_edge⟩
    have hopt := hsad_til.primal_optimal (fun _ ↦ EReal.coe_ne_bot _) (indicatorSum_ne_bot P)
      hdom hres_uu
    rw [indicatorSum_eq_zero_of_satisfies P hzTil_sat, indicatorSum_eq_zero_of_satisfies P hu_sat,
      add_zero, add_zero, EReal.coe_le_coe_iff] at hopt
    exact hopt
  have hpart4_dual : ∀ y' : DualVec m n, ∀ v : ℝ,
      (∀ u w, (v : EReal) ≤ P.unaugLagrangian u w y') →
      (v : EReal) ≤ P.unaugLagrangian xTil zTil yTil := fun y' v hv ↦
    (hv xTil zTil).trans ((ADMM.isAdmmSaddlePoint_iff.mp hsad_til).1 y')
  exact ⟨hpart1, hpart2, hpart3,
    xTil, zTil, yTil, hx_lim, hz_lim, hy_lim, hsad_til, hpart4_opt, hpart4_dual⟩

private def twoNodePathGraph : OrientedGraph 2 1 where
  graph := ⊤
  src _ := 0
  dst _ := 1
  adj _ := by decide

private noncomputable def twoNodeIdEdgeData : EdgeAgreementData 1 1 where
  dim _ := 1
  mat _ := 1
  rhs _ := 0
  gram_invertible _ := by simp

private noncomputable def twoNodeQuadProblem : EdgeAgreementProblem 2 1 1 where
  graph := twoNodePathGraph
  edgeData := twoNodeIdEdgeData
  localObj i v := if i = 0 then (v.ofLp 0) ^ 2 else (v.ofLp 0 - 2) ^ 2
  localSet _ := {v : AgentVec 1 | v.ofLp 0 ∈ Set.Icc (-10 : ℝ) 10}

private noncomputable def twoNodeXOpt : NetworkVec 2 1 :=
  WithLp.toLp 2 (fun _ : Fin 2 × Fin 1 ↦ (1 : ℝ))

private noncomputable def twoNodeMuOpt : NetworkVec 2 1 :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (-2 : ℝ) else 0)

private noncomputable def twoNodeYOpt : DualVec 2 1 :=
  mkDualVec 0 twoNodeMuOpt

private lemma twoNodeIdEdgeData_blockProjCLM_eq (w : EdgeVec 1 1) :
    twoNodeIdEdgeData.blockProjCLM w = w := by
  have hinv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (mul_one _)
  ext ⟨e, r⟩
  fin_cases e; fin_cases r
  change (edgeBlockCLM 1 1 0 (twoNodeIdEdgeData.blockProjCLM w)).ofLp 0 = w.ofLp (0, 0)
  rw [EdgeAgreementData.edgeBlockCLM_blockProjCLM, EdgeAgreementData.edgeProjCLM_apply,
    EdgeAgreementData.projMatrix_def, WithLp.ofLp_toLp]
  change (((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ)⁻¹ *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (edgeBlockCLM 1 1 0 w).ofLp) 0 = w.ofLp (0, 0)
  rw [Matrix.transpose_one, mul_one, mul_one, hinv, mul_one, Matrix.one_mulVec]
  rfl

private lemma twoNodeQuadProblem_compactE_eq :
    twoNodeQuadProblem.compactE = 0 := by
  have hst : twoNodeIdEdgeData.stackedOffset = 0 := by
    ext ⟨e, r⟩
    fin_cases e; fin_cases r
    change (twoNodeIdEdgeData.projOffset 0).ofLp 0 = 0
    rw [EdgeAgreementData.projOffset_def, WithLp.ofLp_toLp]
    change (((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ)⁻¹) *ᵥ
        (0 : EuclideanSpace ℝ (Fin 1)).ofLp) 0 = 0
    rw [WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply]
  dsimp only [twoNodeQuadProblem]
  rw [EdgeAgreementProblem.compactE_def, hst, map_zero, map_zero]
  rfl

private lemma twoNode_wellConfigured :
    IsWellConfigured twoNodePathGraph twoNodeIdEdgeData := by
  rw [IsWellConfigured_def, Submodule.eq_bot_iff]
  rintro w ⟨hw_ker, _⟩
  change (twoNodePathGraph.liftedIncidenceCLM 1).adjoint w = 0 at hw_ker
  let u : NetworkVec 2 1 :=
    WithLp.toLp 2 (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then w.ofLp (0, 0) else 0)
  have hlu : twoNodePathGraph.liftedIncidenceCLM 1 u = w := by
    ext ⟨e, r⟩
    fin_cases e; fin_cases r
    change (edgeBlockCLM 1 1 0 (twoNodePathGraph.liftedIncidenceCLM 1 u)).ofLp 0 = w.ofLp (0, 0)
    rw [OrientedGraph.edgeBlockCLM_liftedIncidenceCLM, PiLp.sub_apply,
      agentBlockCLM_apply, agentBlockCLM_apply]
    simp [twoNodePathGraph, u]
  have hinner : ⟪w, w⟫_ℝ = 0 := by
    calc ⟪w, w⟫_ℝ = ⟪w, twoNodePathGraph.liftedIncidenceCLM 1 u⟫_ℝ := by rw [hlu]
      _ = ⟪(twoNodePathGraph.liftedIncidenceCLM 1).adjoint w, u⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ u w).symm
      _ = 0 := by rw [hw_ker, inner_zero_left]
  exact inner_self_eq_zero.mp hinner

private lemma twoNode_localSet_props :
    (∀ i, IsClosed (twoNodeQuadProblem.localSet i)) ∧
      (∀ i, Convex ℝ (twoNodeQuadProblem.localSet i)) ∧
      (∀ i, (twoNodeQuadProblem.localSet i).Nonempty) := by
  let coord0 : AgentVec 1 →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨fun _ ↦ isClosed_Icc.preimage coord0.continuous_of_finiteDimensional,
    fun _ ↦ (convex_Icc (-10 : ℝ) 10).linear_preimage coord0,
    fun _ ↦ ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), ?_⟩⟩
  change (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))).ofLp 0 ∈ Set.Icc (-10 : ℝ) 10
  rw [WithLp.ofLp_toLp]
  norm_num

private lemma twoNode_totalObj_eq (x : NetworkVec 2 1) :
    twoNodeQuadProblem.totalObj x = (x.ofLp (0, 0)) ^ 2 + (x.ofLp (1, 0) - 2) ^ 2 := by
  rw [EdgeAgreementProblem.totalObj_def, Fin.sum_univ_two]
  simp [twoNodeQuadProblem]

private lemma twoNode_totalObj_convex :
    ConvexOn ℝ Set.univ twoNodeQuadProblem.totalObj := by
  refine convexOn_iff_forall_pos.mpr ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [twoNode_totalObj_eq, twoNode_totalObj_eq, twoNode_totalObj_eq]
  simp only [smul_eq_mul]
  have h0 : (a • u + b • v).ofLp (0, 0) = a * u.ofLp (0, 0) + b * v.ofLp (0, 0) := rfl
  have h1 : (a • u + b • v).ofLp (1, 0) = a * u.ofLp (1, 0) + b * v.ofLp (1, 0) := rfl
  rw [h0, h1]
  have hsq : 0 ≤ a * b * ((u.ofLp (0, 0) - v.ofLp (0, 0)) ^ 2 +
      (u.ofLp (1, 0) - v.ofLp (1, 0)) ^ 2) := by positivity
  have hid :
      a * (u.ofLp (0, 0) ^ 2 + (u.ofLp (1, 0) - 2) ^ 2) +
        b * (v.ofLp (0, 0) ^ 2 + (v.ofLp (1, 0) - 2) ^ 2) -
      ((a * u.ofLp (0, 0) + b * v.ofLp (0, 0)) ^ 2 +
        (a * u.ofLp (1, 0) + b * v.ofLp (1, 0) - 2) ^ 2) =
      a * b * ((u.ofLp (0, 0) - v.ofLp (0, 0)) ^ 2 +
        (u.ofLp (1, 0) - v.ofLp (1, 0)) ^ 2) +
      (1 - a - b) *
        (a * u.ofLp (0, 0) ^ 2 + b * v.ofLp (0, 0) ^ 2 +
          a * u.ofLp (1, 0) ^ 2 + b * v.ofLp (1, 0) ^ 2 - 4) := by ring
  have hzero : 1 - a - b = 0 := by linarith
  rw [hzero, zero_mul, add_zero] at hid
  linarith

private lemma twoNode_primal_feasible :
    twoNodeQuadProblem.compactC twoNodeXOpt + compactD 2 1 twoNodeXOpt =
      twoNodeQuadProblem.compactE := by
  have hl : twoNodePathGraph.liftedIncidenceCLM 1 twoNodeXOpt = 0 := by
    ext ⟨e, r⟩
    fin_cases e; fin_cases r
    change (edgeBlockCLM 1 1 0 (twoNodePathGraph.liftedIncidenceCLM 1 twoNodeXOpt)).ofLp 0 = 0
    rw [OrientedGraph.edgeBlockCLM_liftedIncidenceCLM, PiLp.sub_apply,
      agentBlockCLM_apply, agentBlockCLM_apply]
    simp [twoNodePathGraph, twoNodeXOpt]
  have hc : twoNodeQuadProblem.compactC twoNodeXOpt = mkDualVec twoNodeXOpt 0 := by
    rw [EdgeAgreementProblem.compactC_apply]
    dsimp only [twoNodeQuadProblem]
    rw [hl, map_zero, map_zero]
  rw [hc, compactD_apply, twoNodeQuadProblem_compactE_eq,
    ← mkDualVec_dualFst_dualSnd (mkDualVec twoNodeXOpt 0 + mkDualVec (-twoNodeXOpt) 0),
    map_add, map_add, dualFstCLM_mkDualVec, dualFstCLM_mkDualVec,
    dualSndCLM_mkDualVec, dualSndCLM_mkDualVec, add_neg_cancel, add_zero]
  rfl

private lemma twoNode_xOpt_satisfiesLocalSets :
    twoNodeQuadProblem.SatisfiesLocalSets twoNodeXOpt := by
  intro i
  fin_cases i <;>
  · change (agentBlockCLM 2 1 _ twoNodeXOpt).ofLp 0 ∈ Set.Icc (-10 : ℝ) 10
    rw [agentBlockCLM_apply]
    simp only [twoNodeXOpt, WithLp.ofLp_toLp, Set.mem_Icc]
    norm_num

private lemma twoNode_yOpt_inner_compactC (u : NetworkVec 2 1) :
    ⟪twoNodeYOpt, twoNodeQuadProblem.compactC u⟫_ℝ =
      -2 * (u.ofLp (0, 0) - u.ofLp (1, 0)) := by
  rw [twoNodeYOpt, EdgeAgreementProblem.compactC_apply, mkDualVec_inner, inner_zero_left,
    zero_add]
  dsimp only [twoNodeQuadProblem]
  rw [twoNodeIdEdgeData_blockProjCLM_eq, ContinuousLinearMap.adjoint_inner_right,
    PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply,
    conj_trivial]
  have hmu : (twoNodePathGraph.liftedIncidenceCLM 1 twoNodeMuOpt).ofLp (0, 0) = -2 := by
    change (edgeBlockCLM 1 1 0
      (twoNodePathGraph.liftedIncidenceCLM 1 twoNodeMuOpt)).ofLp 0 = -2
    rw [OrientedGraph.edgeBlockCLM_liftedIncidenceCLM, PiLp.sub_apply,
      agentBlockCLM_apply, agentBlockCLM_apply]
    simp [twoNodePathGraph, twoNodeMuOpt]
  have hu : (twoNodePathGraph.liftedIncidenceCLM 1 u).ofLp (0, 0) =
      u.ofLp (0, 0) - u.ofLp (1, 0) := by
    change (edgeBlockCLM 1 1 0 (twoNodePathGraph.liftedIncidenceCLM 1 u)).ofLp 0 =
      u.ofLp (0, 0) - u.ofLp (1, 0)
    rw [OrientedGraph.edgeBlockCLM_liftedIncidenceCLM, PiLp.sub_apply,
      agentBlockCLM_apply, agentBlockCLM_apply]
    rfl
  rw [hmu, hu]; ring

private lemma twoNode_quad_lower (u : NetworkVec 2 1) :
    2 ≤ twoNodeQuadProblem.totalObj u + -2 * (u.ofLp (0, 0) - u.ofLp (1, 0)) := by
  rw [twoNode_totalObj_eq]
  nlinarith [sq_nonneg (u.ofLp (0, 0) - 1), sq_nonneg (u.ofLp (1, 0) - 1)]

private lemma twoNode_totalObj_xOpt : twoNodeQuadProblem.totalObj twoNodeXOpt = 2 := by
  rw [twoNode_totalObj_eq]; simp [twoNodeXOpt]; norm_num

private lemma twoNode_isAdmmSaddlePoint :
    ADMM.IsAdmmSaddlePoint (fun u ↦ (twoNodeQuadProblem.totalObj u : EReal))
      twoNodeQuadProblem.indicatorSum twoNodeQuadProblem.compactC (compactD 2 1)
      twoNodeQuadProblem.compactE twoNodeXOpt twoNodeXOpt twoNodeYOpt := by
  refine ⟨fun lam ↦ ?_, fun u w ↦ ?_⟩
  · rw [ADMM.admmLagrangian_of_feasible _ _ twoNode_primal_feasible,
      ADMM.admmLagrangian_of_feasible _ _ twoNode_primal_feasible]
  · have hyD : ⟪twoNodeYOpt, compactD 2 1 w⟫_ℝ = 0 := by
      rw [twoNodeYOpt, compactD_apply, mkDualVec_inner, inner_zero_left, inner_zero_right, add_zero]
    rw [ADMM.admmLagrangian_of_feasible _ _ twoNode_primal_feasible,
      indicatorSum_eq_zero_of_satisfies twoNodeQuadProblem twoNode_xOpt_satisfiesLocalSets,
      add_zero, ADMM.admmLagrangian_def, twoNodeQuadProblem_compactE_eq, sub_zero,
      inner_add_right, twoNode_yOpt_inner_compactC, hyD, add_zero, twoNode_totalObj_xOpt]
    calc ((2 : ℝ) : EReal) = ((2 : ℝ) : EReal) + 0 := (add_zero _).symm
      _ ≤ ((twoNodeQuadProblem.totalObj u +
            -2 * (u.ofLp (0, 0) - u.ofLp (1, 0)) : ℝ) : EReal) +
            twoNodeQuadProblem.indicatorSum w :=
          add_le_add (EReal.coe_le_coe_iff.mpr (twoNode_quad_lower u))
            (indicatorSum_nonneg twoNodeQuadProblem w)
      _ = (twoNodeQuadProblem.totalObj u : EReal) + twoNodeQuadProblem.indicatorSum w +
            ((-2 * (u.ofLp (0, 0) - u.ofLp (1, 0)) : ℝ) : EReal) := by
          rw [EReal.coe_add, add_right_comm]

private lemma twoNode_isCompactAdmmTraj :
    twoNodeQuadProblem.IsCompactAdmmTraj 1
      (fun _ ↦ twoNodeXOpt) (fun _ ↦ twoNodeXOpt) (fun _ ↦ twoNodeYOpt) := by
  intro _
  have hfeas0 : twoNodeQuadProblem.compactC twoNodeXOpt + compactD 2 1 twoNodeXOpt -
      twoNodeQuadProblem.compactE = 0 := sub_eq_zero.mpr twoNode_primal_feasible
  refine ⟨?_, ?_, ?_⟩
  · rw [ADMM.isAdmmXMin_iff]
    intro u
    rw [hfeas0, norm_zero, twoNode_yOpt_inner_compactC, twoNode_yOpt_inner_compactC,
      twoNode_totalObj_xOpt]
    have hx0 : twoNodeXOpt.ofLp (0, 0) - twoNodeXOpt.ofLp (1, 0) = 0 := sub_self 1
    have hpen : 0 ≤ (1 / 2 : ℝ) * ‖twoNodeQuadProblem.compactC u +
        compactD 2 1 twoNodeXOpt - twoNodeQuadProblem.compactE‖ ^ 2 := by positivity
    rw [hx0]
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    linarith [twoNode_quad_lower u]
  · rw [ADMM.isAdmmZMin_iff]
    intro w
    have hyDx : ⟪twoNodeYOpt, compactD 2 1 twoNodeXOpt⟫_ℝ = 0 := by
      rw [twoNodeYOpt, compactD_apply, mkDualVec_inner, inner_zero_left, inner_zero_right, add_zero]
    have hyDw : ⟪twoNodeYOpt, compactD 2 1 w⟫_ℝ = 0 := by
      rw [twoNodeYOpt, compactD_apply, mkDualVec_inner, inner_zero_left, inner_zero_right, add_zero]
    rw [hfeas0, norm_zero,
      indicatorSum_eq_zero_of_satisfies twoNodeQuadProblem twoNode_xOpt_satisfiesLocalSets,
      hyDx, hyDw]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      EReal.coe_zero, zero_add]
    exact add_nonneg (indicatorSum_nonneg twoNodeQuadProblem w)
      (EReal.coe_nonneg.mpr (by positivity))
  · rw [ADMM.admmDualUpdate_def, hfeas0, smul_zero, add_zero]

/-- **Unconditional non-degenerate joint-hypothesis witness**: a connected two-agent quadratic
edge-agreement problem with box constraints `[-10, 10]`, penalty `ρ = 1`, and a stationary
compact ADMM trajectory at the unique consensus optimum `(1, 1)` jointly satisfies every
hypothesis of `EdgeAgreementProblem.main_convergence_theorem`. -/
theorem main_convergence_theorem_nonvacuous :
    ∃ (P : EdgeAgreementProblem 2 1 1) (ρ : ℝ)
      (x z : ℕ → NetworkVec 2 1) (y : ℕ → DualVec 2 1),
      0 < ρ ∧
      IsWellConfigured P.graph P.edgeData ∧
      (∀ i, IsClosed (P.localSet i)) ∧
      (∀ i, Convex ℝ (P.localSet i)) ∧
      (∀ i, (P.localSet i).Nonempty) ∧
      P.HasSaddlePoint ∧
      P.IsCompactAdmmTraj ρ x z y :=
  ⟨twoNodeQuadProblem, 1, fun _ ↦ twoNodeXOpt, fun _ ↦ twoNodeXOpt, fun _ ↦ twoNodeYOpt,
    zero_lt_one, twoNode_wellConfigured, twoNode_localSet_props.1, twoNode_localSet_props.2.1,
    twoNode_localSet_props.2.2,
    ⟨twoNode_totalObj_convex, twoNodeXOpt, twoNodeXOpt, twoNodeYOpt, twoNode_isAdmmSaddlePoint⟩,
    twoNode_isCompactAdmmTraj⟩

end Convergence

end Papers.arxiv_2409_00936
