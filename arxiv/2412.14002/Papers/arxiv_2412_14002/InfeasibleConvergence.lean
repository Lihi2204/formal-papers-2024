module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis D. Grontas, Anastasios Tsiamis,
   John Lygeros, "Operator Splitting for Convex Constrained Markov Decision Processes",
   arXiv:2412.14002, https://arxiv.org/abs/2412.14002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14002.Algorithm
public import PaperLib.Optimization.MonotoneOperator.DouglasRachfordInfeasible

/-!
# Infeasible Convergence, Termination Criteria, and Grid World Instantiation

Formalization of Section IV.C (Proposition 3, Lemma 2, Proposition 4, and the sign repair of
Equation (16)), Section IV.D (Termination Criteria, Equations (18)–(19)), and Section VI.B (Grid
World CMDP instantiation) of Grontas, Tsiamis, and Lygeros, *Operator Splitting for Convex
Constrained Markov Decision Processes* (`arXiv:2412.14002`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Minimal displacement & Proposition 3 (`prop:infeasibility_governing_sequence`)**:
  `Papers.arxiv_2412_14002.minimalDisplacementVec`,
  `Papers.arxiv_2412_14002.minimalDisplacementVec_mem_sub`,
  `Papers.arxiv_2412_14002.minimalDisplacementVec_isMinOn`,
  `Papers.arxiv_2412_14002.minimalDisplacementVec_eq_zero_iff`,
  `Papers.arxiv_2412_14002.prop_infeasibility_governing_sequence`.
- **Strong hyperplane separation (`lemma:strongly_separating_hyperplane`)**:
  `Papers.arxiv_2412_14002.strongly_separating_hyperplane`.
- **Infeasible primal shadow asymptotics (`prop:primal_shadow_infeasibility_properties`)**:
  `Papers.arxiv_2412_14002.prop_primal_shadow_sub_succ_tendsto_zero`,
  `Papers.arxiv_2412_14002.exists_clusterPt_primal_proj_shadow`,
  `Papers.arxiv_2412_14002.prop_primal_shadow_clusterPt_argmin_dist`,
  `Papers.arxiv_2412_14002.prop_primal_shadow_polyhedral_best_approx`,
  `Papers.arxiv_2412_14002.infeasibleFinTwoCMDP`,
  `Papers.arxiv_2412_14002.literal_eq16_infeasibleFinTwoCMDP_inter_empty`.
- **Termination criteria (Equations (18)–(19))**:
  `Papers.arxiv_2412_14002.infNorm`,
  `Papers.arxiv_2412_14002.SatisfiesFeasibleTermination`,
  `Papers.arxiv_2412_14002.SatisfiesInfeasibleTermination`,
  `Papers.arxiv_2412_14002.SatisfiesLiteralInfeasibleTermination`,
  `Papers.arxiv_2412_14002.eventually_feasibleTermination_of_tendsto`,
  `Papers.arxiv_2412_14002.eventually_infeasibleTermination_of_disjoint`,
  `Papers.arxiv_2412_14002.not_eventually_literal_infeasibleTermination_witness`.
- **Grid World MDP and CMDP (Section VI.B)**:
  `Papers.arxiv_2412_14002.GridAction`,
  `Papers.arxiv_2412_14002.GridWorldSpec`,
  `Papers.arxiv_2412_14002.gridWorldMDP`,
  `Papers.arxiv_2412_14002.gridWorldCMDP`,
  `Papers.arxiv_2412_14002.gridWorldCMDP_isConvexPolyhedron`.
-/

public section

namespace Papers.arxiv_2412_14002

open scoped BigOperators ENNReal NNReal InnerProductSpace Pointwise Topology
open Filter Set

noncomputable section

/-! ### Private Bridge Lemmas for Composite Splitting Primitives -/

section Bridge

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

private lemma cmdpPrimalF_eq_linearAddIndicator (M : TabularMDP S A) :
    cmdpPrimalF M = fun d ↦
      ((⟪costVec M, d⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator (occupancySet M) d := by
  funext d
  by_cases hd : d ∈ occupancySet M
  · rw [cmdpPrimalF_of_mem M hd, TauCeti.erealIndicator_of_mem hd, add_zero]
  · rw [cmdpPrimalF_of_notMem M hd, TauCeti.erealIndicator_of_notMem hd,
      EReal.coe_add_top]

private lemma cmdpPrimalG_eq_indicator (M : ConstrainedMDP S A) :
    cmdpPrimalG M = TauCeti.erealIndicator M.C := by
  funext d
  by_cases hd : d ∈ M.C
  · rw [cmdpPrimalG_of_mem M hd, TauCeti.erealIndicator_of_mem hd]
  · rw [cmdpPrimalG_of_notMem M hd, TauCeti.erealIndicator_of_notMem hd]

private lemma exactOsCmdpStep_eq_proxDR (M : ConstrainedMDP S A) (σ : ℝ≥0) :
    exactOsCmdpStep M σ =
      MonotoneOperator.proxDouglasRachfordOp
        (fun d ↦ ((⟪costVec M.toTabularMDP, d⟫_ℝ : ℝ) : EReal) +
          TauCeti.erealIndicator (occupancySet M.toTabularMDP) d)
        (TauCeti.erealIndicator M.C) σ := by
  rw [← cmdpPrimalF_eq_linearAddIndicator, ← cmdpPrimalG_eq_indicator]
  rfl

private lemma exactOsCmdpIter_eq_proxDR (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (w₀ : StateActionSpace S A) (k : ℕ) :
    exactOsCmdpIter M σ w₀ k =
      (MonotoneOperator.proxDouglasRachfordOp
        (fun d ↦ ((⟪costVec M.toTabularMDP, d⟫_ℝ : ℝ) : EReal) +
          TauCeti.erealIndicator (occupancySet M.toTabularMDP) d)
        (TauCeti.erealIndicator M.C) σ)^[k] w₀ := by
  rw [← exactOsCmdpStep_eq_proxDR]
  rfl

private lemma exactPrimalShadow_eq_proxMap (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) :
    exactPrimalShadow M σ w =
      TauCeti.proximalMap
        (fun d ↦ ((⟪costVec M.toTabularMDP, d⟫_ℝ : ℝ) : EReal) +
          TauCeti.erealIndicator (occupancySet M.toTabularMDP) d) σ w := by
  rw [← cmdpPrimalF_eq_linearAddIndicator]
  rfl

private lemma exactProjShadow_eq_proxMap (M : ConstrainedMDP S A) {σ : ℝ≥0} (hσ : 0 < σ)
    (w : StateActionSpace S A) :
    exactProjShadow M σ w =
      TauCeti.proximalMap (TauCeti.erealIndicator M.C) σ
        ((2 : ℝ) • exactPrimalShadow M σ w - w) := by
  rw [← cmdpPrimalG_eq_indicator M, proximalMap_cmdpPrimalG_eq_constraintProj M hσ]
  rfl

/-- Every exact primal shadow iterate $d_k = \mathrm{prox}_{\sigma f}(w_k)$ belongs to the
occupancy measure polytope $\mathcal{D}$. -/
theorem exactPrimalShadow_mem_occupancySet (M : ConstrainedMDP S A) {σ : ℝ≥0} (hσ : 0 < σ)
    (w : StateActionSpace S A) :
    exactPrimalShadow M σ w ∈ occupancySet M.toTabularMDP := by
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent
    (isProper_cmdpPrimalF M.toTabularMDP) (convex_epigraph_cmdpPrimalF M.toTabularMDP)
    (lowerSemicontinuous_cmdpPrimalF M.toTabularMDP) hσ w
  rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
    (isProper_cmdpPrimalF M.toTabularMDP) (convex_epigraph_cmdpPrimalF M.toTabularMDP) hσ] at hmem
  have hne_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (StateActionSpace S A)) hmem
  by_contra hnot
  exact hne_top (cmdpPrimalF_of_notMem M.toTabularMDP hnot)

/-- Every exact projection shadow iterate $z_k = \mathbb{P}_{\mathcal{C}}(2 d_k - w_k)$ belongs
to $\mathcal{C}$. -/
theorem exactProjShadow_mem (M : ConstrainedMDP S A) (σ : ℝ≥0) (w : StateActionSpace S A) :
    exactProjShadow M σ w ∈ M.C :=
  constraintProj_mem M _

end Bridge

/-! ### Section IV.C: Infeasible Problem Instances -/

section InfeasibleAnalysis

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- The minimal displacement vector $v = \mathrm{proj}_{\mathcal{D} - \mathcal{C}}(0)$ of a
`ConstrainedMDP`, representing the minimum-norm translation of $\mathcal{C}$ needed to intersect
the occupancy polytope $\mathcal{D}$. -/
@[expose] def minimalDisplacementVec (M : ConstrainedMDP S A) : StateActionSpace S A :=
  MonotoneOperator.minimalDisplacementVec (occupancySet M.toTabularMDP) M.C
    (occupancySet_nonempty M.toTabularMDP) (occupancySet_isCompact M.toTabularMDP)
    (occupancySet_convex M.toTabularMDP) M.hC_nonempty M.hC_closed M.hC_convex

/-- Definitional unfolding of `minimalDisplacementVec`. -/
lemma minimalDisplacementVec_def (M : ConstrainedMDP S A) :
    minimalDisplacementVec M =
      MonotoneOperator.minimalDisplacementVec (occupancySet M.toTabularMDP) M.C
        (occupancySet_nonempty M.toTabularMDP) (occupancySet_isCompact M.toTabularMDP)
        (occupancySet_convex M.toTabularMDP) M.hC_nonempty M.hC_closed M.hC_convex :=
  rfl

/-- The minimal displacement vector lies in the Minkowski difference $\mathcal{D} - \mathcal{C}$. -/
theorem minimalDisplacementVec_mem_sub (M : ConstrainedMDP S A) :
    minimalDisplacementVec M ∈ occupancySet M.toTabularMDP - M.C :=
  MonotoneOperator.minimalDisplacementVec_mem_sub
    (occupancySet_nonempty M.toTabularMDP) (occupancySet_isCompact M.toTabularMDP)
    (occupancySet_convex M.toTabularMDP) M.hC_nonempty M.hC_closed M.hC_convex

/-- The minimal displacement vector minimizes $\|\beta\|$ over $\beta \in \mathcal{D} - \mathcal{C}$
(Equation in Proposition 3). -/
theorem minimalDisplacementVec_isMinOn (M : ConstrainedMDP S A) :
    IsMinOn (fun β : StateActionSpace S A ↦ ‖β‖)
      (occupancySet M.toTabularMDP - M.C) (minimalDisplacementVec M) := by
  refine isMinOn_iff.mpr fun β hβ ↦ ?_
  set v := minimalDisplacementVec M
  have hv_proj : v = GameTheory.hilbertProjection (occupancySet M.toTabularMDP - M.C)
      ((occupancySet_nonempty M.toTabularMDP).sub M.hC_nonempty)
      (MonotoneOperator.isClosed_sub_of_isCompact_isClosed
        (occupancySet_isCompact M.toTabularMDP) M.hC_closed).isComplete
      ((occupancySet_convex M.toTabularMDP).sub M.hC_convex) 0 := by
    dsimp only [v]
    rw [minimalDisplacementVec_def, MonotoneOperator.minimalDisplacementVec_def]
  have hle := GameTheory.inner_hilbertProjection_le_zero
    ((occupancySet_nonempty M.toTabularMDP).sub M.hC_nonempty)
    (MonotoneOperator.isClosed_sub_of_isCompact_isClosed
      (occupancySet_isCompact M.toTabularMDP) M.hC_closed).isComplete
    ((occupancySet_convex M.toTabularMDP).sub M.hC_convex) 0 hβ
  rw [← hv_proj, zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hle
  rcases eq_or_ne v 0 with hv0 | hv_ne
  · simp [hv0]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hcs : ⟪v, β⟫_ℝ ≤ ‖v‖ * ‖β‖ := real_inner_le_norm v β
    nlinarith

/-- Characterization of feasibility via the minimal displacement vector:
$v = 0 \iff \mathcal{D} \cap \mathcal{C} \neq \emptyset$. -/
theorem minimalDisplacementVec_eq_zero_iff (M : ConstrainedMDP S A) :
    minimalDisplacementVec M = 0 ↔ (occupancySet M.toTabularMDP ∩ M.C).Nonempty :=
  MonotoneOperator.minimalDisplacementVec_eq_zero_iff
    (occupancySet_nonempty M.toTabularMDP) (occupancySet_isCompact M.toTabularMDP)
    (occupancySet_convex M.toTabularMDP) M.hC_nonempty M.hC_closed M.hC_convex

/-- Characterization of infeasibility via the minimal displacement vector:
$v \neq 0 \iff \mathcal{D} \cap \mathcal{C} = \emptyset$. -/
theorem minimalDisplacementVec_ne_zero_iff (M : ConstrainedMDP S A) :
    minimalDisplacementVec M ≠ 0 ↔ Disjoint (occupancySet M.toTabularMDP) M.C := by
  rw [ne_eq, minimalDisplacementVec_eq_zero_iff, Set.not_nonempty_iff_eq_empty,
    Set.disjoint_iff_inter_eq_empty]

/-- **Proposition 3 (`prop:infeasibility_governing_sequence`)**: regardless of feasibility, for any
$\sigma > 0$ and initial $w_0 \in \mathbb{R}^{SA}$, the exact Douglas–Rachford governing step
differences $w_k - w_{k+1}$ converge to $v = \mathrm{argmin}_{\beta \in \mathcal{D} - \mathcal{C}}
\|\beta\|$. -/
theorem prop_infeasibility_governing_sequence (M : ConstrainedMDP S A) {σ : ℝ≥0} (hσ : 0 < σ)
    (w₀ : StateActionSpace S A) :
    Tendsto (fun k ↦ exactOsCmdpIter M σ w₀ k - exactOsCmdpIter M σ w₀ (k + 1)) atTop
      (𝓝 (minimalDisplacementVec M)) := by
  simp_rw [exactOsCmdpIter_eq_proxDR]
  exact MonotoneOperator.tendsto_sub_proxDouglasRachford_iterate_minimalDisplacementVec
    (occupancySet_nonempty M.toTabularMDP) (occupancySet_isCompact M.toTabularMDP)
    (occupancySet_convex M.toTabularMDP) M.hC_nonempty M.hC_closed M.hC_convex
    (costVec M.toTabularMDP) hσ w₀

/-- **Lemma 2 (`lemma:strongly_separating_hyperplane`)**: whenever $\mathcal{C} \cap \mathcal{D} =
\emptyset$, the minimal displacement vector $v$ is nonzero and defines a strongly separating
hyperplane: $\min_{d \in \mathcal{D}} \langle v, d \rangle > \sup_{z \in \mathcal{C}} \langle v,
z \rangle$, with explicit gap at least $\|v\|^2$. -/
theorem strongly_separating_hyperplane (M : ConstrainedMDP S A)
    (hdisj : Disjoint (occupancySet M.toTabularMDP) M.C) :
    let v := minimalDisplacementVec M
    v ≠ 0 ∧
      ∃ dBar ∈ occupancySet M.toTabularMDP,
        (∀ d ∈ occupancySet M.toTabularMDP, ⟪v, dBar⟫_ℝ ≤ ⟪v, d⟫_ℝ) ∧
        (∀ z ∈ M.C, ⟪v, z⟫_ℝ + ‖v‖ ^ 2 ≤ ⟪v, dBar⟫_ℝ) ∧
        sSup ((fun z ↦ ⟪v, z⟫_ℝ) '' M.C) < ⟪v, dBar⟫_ℝ := by
  intro v
  have hv_ne : v ≠ 0 := (minimalDisplacementVec_ne_zero_iff M).mpr hdisj
  have hcont : Continuous (fun d : StateActionSpace S A ↦ ⟪v, d⟫_ℝ) :=
    continuous_const.inner continuous_id
  obtain ⟨dBar, hdBar_mem, hdBar_min⟩ := (occupancySet_isCompact M.toTabularMDP).exists_isMinOn
    (occupancySet_nonempty M.toTabularMDP) hcont.continuousOn
  have hv_proj : v = GameTheory.hilbertProjection (occupancySet M.toTabularMDP - M.C)
      ((occupancySet_nonempty M.toTabularMDP).sub M.hC_nonempty)
      (MonotoneOperator.isClosed_sub_of_isCompact_isClosed
        (occupancySet_isCompact M.toTabularMDP) M.hC_closed).isComplete
      ((occupancySet_convex M.toTabularMDP).sub M.hC_convex) 0 := by
    dsimp only [v]
    rw [minimalDisplacementVec_def, MonotoneOperator.minimalDisplacementVec_def]
  have hsep_gap : ∀ z ∈ M.C, ⟪v, z⟫_ℝ + ‖v‖ ^ 2 ≤ ⟪v, dBar⟫_ℝ := by
    intro z hz
    have hle := GameTheory.inner_hilbertProjection_le_zero
      ((occupancySet_nonempty M.toTabularMDP).sub M.hC_nonempty)
      (MonotoneOperator.isClosed_sub_of_isCompact_isClosed
        (occupancySet_isCompact M.toTabularMDP) M.hC_closed).isComplete
      ((occupancySet_convex M.toTabularMDP).sub M.hC_convex) 0
      (Set.mem_sub.mpr ⟨dBar, hdBar_mem, z, hz, rfl⟩)
    rw [← hv_proj, zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      inner_sub_right] at hle
    linarith
  have hsup_lt : sSup ((fun z ↦ ⟪v, z⟫_ℝ) '' M.C) < ⟪v, dBar⟫_ℝ := by
    have hsup_le : sSup ((fun z ↦ ⟪v, z⟫_ℝ) '' M.C) ≤ ⟪v, dBar⟫_ℝ - ‖v‖ ^ 2 := by
      refine csSup_le (M.hC_nonempty.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      linarith [hsep_gap z hz]
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    linarith
  exact ⟨hv_ne, dBar, hdBar_mem, fun d hd ↦ isMinOn_iff.mp hdBar_min d hd, hsep_gap, hsup_lt⟩

/-- Existence of a strict separating threshold from
`MonotoneOperator.strongly_separating_hyperplane_of_disjoint` (Lemma 2 corollary). -/
theorem strongly_separating_hyperplane_exists_threshold (M : ConstrainedMDP S A)
    (hdisj : Disjoint (occupancySet M.toTabularMDP) M.C) :
    let v := minimalDisplacementVec M
    ∃ m : ℝ, (∀ d ∈ occupancySet M.toTabularMDP, m ≤ ⟪v, d⟫_ℝ) ∧
      ∀ z ∈ M.C, ⟪v, z⟫_ℝ < m :=
  MonotoneOperator.strongly_separating_hyperplane_of_disjoint
    (occupancySet_nonempty M.toTabularMDP) (occupancySet_isCompact M.toTabularMDP)
    (occupancySet_convex M.toTabularMDP) M.hC_nonempty M.hC_closed M.hC_convex hdisj

/-- **Proposition 4 (`prop:primal_shadow_infeasibility_properties`), Part 1**: the primal shadow
step differences $d_{k+1} - d_k$ converge to $0$ regardless of feasibility. -/
theorem prop_primal_shadow_sub_succ_tendsto_zero (M : ConstrainedMDP S A) {σ : ℝ≥0} (hσ : 0 < σ)
    (w₀ : StateActionSpace S A) :
    Tendsto (fun k ↦ exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ (k + 1)) -
      exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ k)) atTop (𝓝 0) := by
  simp_rw [exactOsCmdpIter_eq_proxDR, exactPrimalShadow_eq_proxMap]
  exact MonotoneOperator.tendsto_primalShadow_sub_succ_zero
    (occupancySet_nonempty M.toTabularMDP) (occupancySet_isCompact M.toTabularMDP)
    (occupancySet_convex M.toTabularMDP) M.hC_nonempty M.hC_closed M.hC_convex
    (costVec M.toTabularMDP) hσ w₀

/-- **Proposition 4 (`prop:primal_shadow_infeasibility_properties`), Part 2**: any cluster point
$(\overline{d}, \overline{z})$ of $(d_k, z_k)$ lies in $\mathcal{D} \times \mathcal{C}$,
satisfies $\overline{d} - \overline{z} = v$, and minimizes $\|d - z\|$ over
$\mathcal{D} \times \mathcal{C}$. -/
theorem prop_primal_shadow_clusterPt_argmin_dist (M : ConstrainedMDP S A) {σ : ℝ≥0} (hσ : 0 < σ)
    (w₀ : StateActionSpace S A) {dBar zBar : StateActionSpace S A}
    (hclust : MapClusterPt (dBar, zBar) atTop
      (fun k ↦ (exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ k),
        exactProjShadow M σ (exactOsCmdpIter M σ w₀ k)))) :
    dBar ∈ occupancySet M.toTabularMDP ∧ zBar ∈ M.C ∧
      dBar - zBar = minimalDisplacementVec M ∧
      ∀ d ∈ occupancySet M.toTabularMDP, ∀ z ∈ M.C, ‖dBar - zBar‖ ≤ ‖d - z‖ := by
  have hclust' : MapClusterPt (dBar, zBar) atTop
      (fun k ↦
        let f := fun d ↦ ((⟪costVec M.toTabularMDP, d⟫_ℝ : ℝ) : EReal) +
          TauCeti.erealIndicator (occupancySet M.toTabularMDP) d
        let g := TauCeti.erealIndicator M.C
        let w := fun m ↦ (MonotoneOperator.proxDouglasRachfordOp f g σ)^[m] w₀
        let d := TauCeti.proximalMap f σ (w k)
        (d, TauCeti.proximalMap g σ ((2 : ℝ) • d - w k))) :=
    (EventuallyEq.mapClusterPt_iff (Eventually.of_forall fun k ↦ by
      dsimp only
      rw [← exactOsCmdpIter_eq_proxDR, ← exactPrimalShadow_eq_proxMap,
        ← exactProjShadow_eq_proxMap M hσ])).mp hclust
  exact MonotoneOperator.clusterPt_primalShadow_mem_argmin_dist
    (occupancySet_nonempty M.toTabularMDP) (occupancySet_isCompact M.toTabularMDP)
    (occupancySet_convex M.toTabularMDP) M.hC_nonempty M.hC_closed M.hC_convex
    (costVec M.toTabularMDP) hσ w₀ hclust'

/-- Existence of a cluster point $(\overline{d}, \overline{z})$ of $(d_k, z_k)$ in Proposition 4
(arising from the compactness of $\mathcal{D}$ and $d_k - z_k = w_k - w_{k+1} \to v$). -/
theorem exists_clusterPt_primal_proj_shadow (M : ConstrainedMDP S A) {σ : ℝ≥0} (hσ : 0 < σ)
    (w₀ : StateActionSpace S A) :
    ∃ dBar zBar : StateActionSpace S A,
      MapClusterPt (dBar, zBar) atTop
        (fun k ↦ (exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ k),
          exactProjShadow M σ (exactOsCmdpIter M σ w₀ k))) := by
  let w : ℕ → StateActionSpace S A := exactOsCmdpIter M σ w₀
  let d : ℕ → StateActionSpace S A := fun k ↦ exactPrimalShadow M σ (w k)
  let z : ℕ → StateActionSpace S A := fun k ↦ exactProjShadow M σ (w k)
  have hd_mem : ∀ k, d k ∈ occupancySet M.toTabularMDP :=
    fun k ↦ exactPrimalShadow_mem_occupancySet M hσ (w k)
  obtain ⟨dBar, _, φ, hφ_mono, hφ_dlim⟩ :=
    (occupancySet_isCompact M.toTabularMDP).tendsto_subseq hd_mem
  have hw_lim := prop_infeasibility_governing_sequence M hσ w₀
  have hsub_eq : ∀ k, d k - z k = w k - w (k + 1) := by
    intro k
    have hk1 : w (k + 1) = exactOsCmdpStep M σ (w k) :=
      Function.iterate_succ_apply' (exactOsCmdpStep M σ) k w₀
    rw [hk1, exactOsCmdpStep_eq_update M hσ]
    dsimp only [d, z]
    abel
  have hz_eq : ∀ k, z k = d k - (w k - w (k + 1)) := fun k ↦ by
    rw [← hsub_eq k]; abel
  have hφ_zlim : Tendsto (fun j ↦ z (φ j)) atTop (𝓝 (dBar - minimalDisplacementVec M)) := by
    simp_rw [hz_eq]
    exact hφ_dlim.sub (hw_lim.comp hφ_mono.tendsto_atTop)
  have hpair_lim : Tendsto ((fun k ↦ (d k, z k)) ∘ φ) atTop
      (𝓝 (dBar, dBar - minimalDisplacementVec M)) :=
    hφ_dlim.prodMk_nhds hφ_zlim
  exact ⟨dBar, dBar - minimalDisplacementVec M,
    (mapClusterPt_comp.mp hpair_lim.mapClusterPt).mono hφ_mono.tendsto_atTop⟩

/-- **Proposition 4 (`prop:primal_shadow_infeasibility_properties`), Part 3 (repaired Eq. (16))**:
when $\mathcal{C}$ is a convex polyhedron, the primal shadow sequence $(d_k)$ converges to an
optimal occupancy $d^\star \in \mathcal{D} \cap (\mathcal{C} + v)$ minimizing $\langle c, d
\rangle$ over $\mathcal{D} \cap (\mathcal{C} + v)$. -/
theorem prop_primal_shadow_polyhedral_best_approx (M : ConstrainedMDP S A)
    (hC_poly : TauCeti.IsConvexPolyhedron M.C) {σ : ℝ≥0} (hσ : 0 < σ)
    (w₀ : StateActionSpace S A) :
    ∃ dStar ∈ occupancySet M.toTabularMDP ∩ ((fun z ↦ z + minimalDisplacementVec M) '' M.C),
      IsMinOn (fun d ↦ ⟪costVec M.toTabularMDP, d⟫_ℝ)
        (occupancySet M.toTabularMDP ∩ ((fun z ↦ z + minimalDisplacementVec M) '' M.C)) dStar ∧
      Tendsto (fun k ↦ exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ k)) atTop (𝓝 dStar) := by
  simp_rw [exactOsCmdpIter_eq_proxDR, exactPrimalShadow_eq_proxMap]
  exact MonotoneOperator.tendsto_primalShadow_polyhedral_best_approx
    (occupancySet_nonempty M.toTabularMDP) (occupancySet_isCompact M.toTabularMDP)
    (occupancySet_isConvexPolyhedron M.toTabularMDP) M.hC_nonempty hC_poly
    (costVec M.toTabularMDP) hσ w₀

/-! #### Case 1 Concrete Counterexample & Repair for Literal Eq. (16) (`𝒞 - v`) -/

/-- Minimal 2-state deterministic MDP whose unique occupancy measure is $(1, 0)$. -/
@[expose] def infeasibleFinTwoMDP : TabularMDP (Fin 2) Unit where
  P := fun _ _ ↦ PMF.pure (0 : Fin 2)
  c := fun s _ ↦ if s = 0 then 0 else 1
  γ := 1 / 2
  hγ_pos := by norm_num
  hγ_lt := by norm_num
  ρ := PMF.pure (0 : Fin 2)

/-- Target occupancy vector $(1, 0) \in \mathbb{R}^{\mathrm{Fin}\,2 \times \mathrm{Unit}}$. -/
@[expose] def infeasibleFinTwoD0 : StateActionSpace (Fin 2) Unit :=
  WithLp.toLp 2 (fun sa : Fin 2 × Unit ↦ if sa.1 = 0 then (1 : ℝ) else 0)

/-- Infeasible polyhedral constraint singleton $(0, 1) \in \mathbb{R}^{\mathrm{Fin}\,2 \times
\mathrm{Unit}}$. -/
@[expose] def infeasibleFinTwoD1 : StateActionSpace (Fin 2) Unit :=
  WithLp.toLp 2 (fun sa : Fin 2 × Unit ↦ if sa.1 = 1 then (1 : ℝ) else 0)

/-- Exact characterization of the occupancy polytope of `infeasibleFinTwoMDP`:
$\mathcal{D} = \{(1, 0)\}$. -/
theorem occupancySet_infeasibleFinTwoMDP :
    occupancySet infeasibleFinTwoMDP = {infeasibleFinTwoD0} := by
  ext d
  rw [mem_occupancySet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hbal⟩
    have h1 := hbal 1
    have h0 := hbal 0
    simp only [infeasibleFinTwoMDP, Finset.univ_unique, Fin.sum_univ_two, Finset.sum_singleton,
      PMF.pure_apply, Fin.isValue] at h1 h0
    norm_num at h1 h0
    ext sa
    rcases sa with ⟨s, a⟩
    fin_cases s
    · change d.ofLp (0, a) = 1
      cases a; linarith
    · change d.ofLp (1, a) = 0
      cases a; linarith
  · rintro rfl
    refine ⟨fun sa ↦ ?_, fun s' ↦ ?_⟩
    · dsimp only [infeasibleFinTwoD0]
      split_ifs <;> norm_num
    · fin_cases s' <;>
        simp [infeasibleFinTwoMDP, infeasibleFinTwoD0, Finset.univ_unique,
          Fin.sum_univ_two]

private lemma isConvexPolyhedron_singleton_finTwo
    (p : StateActionSpace (Fin 2) Unit) :
    TauCeti.IsConvexPolyhedron ({p} : Set (StateActionSpace (Fin 2) Unit)) := by
  let coord : Fin 2 × Unit → StateActionSpace (Fin 2) Unit →ᴬ[ℝ] ℝ := fun sa ↦
    (PiLp.proj 2 (fun _ : Fin 2 × Unit ↦ ℝ) sa).toContinuousLinearMap.toContinuousAffineMap
  let g : (Fin 2 × Unit) × Bool → StateActionSpace (Fin 2) Unit →ᴬ[ℝ] ℝ := fun ⟨sa, b⟩ ↦
    if b then coord sa - ContinuousAffineMap.const ℝ _ (p.ofLp sa)
    else ContinuousAffineMap.const ℝ _ (p.ofLp sa) - coord sa
  have heq : ({p} : Set (StateActionSpace (Fin 2) Unit)) = {x | ∀ i, g i x ≤ 0} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl ⟨sa, b⟩
      cases b <;> simp [g, coord]
    · intro h
      ext sa
      have h1 := h (sa, false)
      have h2 := h (sa, true)
      simp only [Bool.false_eq_true, ↓reduceIte, ContinuousAffineMap.coe_sub,
        ContinuousAffineMap.coe_const, ContinuousLinearMap.coe_toContinuousAffineMap,
        LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe,
        EuclideanSpace.coe_proj, Pi.sub_apply, Function.const_apply, tsub_le_iff_right, zero_add,
        g, coord] at h1 h2
      exact le_antisymm h2 h1
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Concrete infeasible polyhedral CMDP on `Fin 2 × Unit` with $\mathcal{D} = \{(1, 0)\}$ and
$\mathcal{C} = \{(0, 1)\}$. -/
@[expose] def infeasibleFinTwoCMDP : ConstrainedMDP (Fin 2) Unit where
  toTabularMDP := infeasibleFinTwoMDP
  C := {infeasibleFinTwoD1}
  hC_nonempty := ⟨infeasibleFinTwoD1, rfl⟩
  hC_closed := isClosed_singleton
  hC_convex := convex_singleton infeasibleFinTwoD1

/-- The constraint set of `infeasibleFinTwoCMDP` is a convex polyhedron. -/
theorem infeasibleFinTwoCMDP_isConvexPolyhedron :
    TauCeti.IsConvexPolyhedron infeasibleFinTwoCMDP.C :=
  isConvexPolyhedron_singleton_finTwo infeasibleFinTwoD1

/-- `infeasibleFinTwoCMDP` is infeasible: $\mathcal{D} \cap \mathcal{C} = \emptyset$. -/
theorem infeasibleFinTwoCMDP_disjoint :
    Disjoint (occupancySet infeasibleFinTwoCMDP.toTabularMDP) infeasibleFinTwoCMDP.C := by
  change Disjoint (occupancySet infeasibleFinTwoMDP) {infeasibleFinTwoD1}
  rw [occupancySet_infeasibleFinTwoMDP, Set.disjoint_singleton]
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) ((0 : Fin 2), ())
  simp [infeasibleFinTwoD0, infeasibleFinTwoD1] at h0

/-- Exact minimal displacement vector $v = (1, 0) - (0, 1) = (1, -1)$ for
`infeasibleFinTwoCMDP`. -/
theorem minimalDisplacementVec_infeasibleFinTwoCMDP :
    minimalDisplacementVec infeasibleFinTwoCMDP = infeasibleFinTwoD0 - infeasibleFinTwoD1 := by
  have hmem := minimalDisplacementVec_mem_sub infeasibleFinTwoCMDP
  change minimalDisplacementVec infeasibleFinTwoCMDP ∈
    occupancySet infeasibleFinTwoMDP - {infeasibleFinTwoD1} at hmem
  rw [occupancySet_infeasibleFinTwoMDP] at hmem
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp hmem
  rw [Set.mem_singleton_iff] at hx hy
  rw [← hxy, hx, hy]

/-- **Counterexample to literal Equation (16) (`oscmdp_arxiv.tex:679`)**: for
`infeasibleFinTwoCMDP`, the literal constraint set $\mathcal{D} \cap (\mathcal{C} - v)$ is empty,
so no limit can lie in $\mathcal{D} \cap (\mathcal{C} - v)$. -/
theorem literal_eq16_infeasibleFinTwoCMDP_inter_empty :
    occupancySet infeasibleFinTwoCMDP.toTabularMDP ∩
      ((fun z ↦ z - minimalDisplacementVec infeasibleFinTwoCMDP) '' infeasibleFinTwoCMDP.C) =
      ∅ := by
  change occupancySet infeasibleFinTwoMDP ∩
    ((fun z ↦ z - minimalDisplacementVec infeasibleFinTwoCMDP) '' {infeasibleFinTwoD1}) = ∅
  rw [occupancySet_infeasibleFinTwoMDP, minimalDisplacementVec_infeasibleFinTwoCMDP,
    Set.image_singleton, Set.inter_singleton_eq_empty, Set.mem_singleton_iff]
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) ((0 : Fin 2), ())
  simp [infeasibleFinTwoD0, infeasibleFinTwoD1] at h0
  norm_num at h0

/-- **Verified repair of Equation (16)**: for `infeasibleFinTwoCMDP`, the shifted intersection
$\mathcal{D} \cap (\mathcal{C} + v)$ is nonempty (equal to $\{(1, 0)\}$) and the primal shadow
sequence $d_k$ converges to $(1, 0) \in \mathcal{D} \cap (\mathcal{C} + v)$. -/
theorem repaired_eq16_infeasibleFinTwoCMDP_convergence {σ : ℝ≥0} (hσ : 0 < σ)
    (w₀ : StateActionSpace (Fin 2) Unit) :
    infeasibleFinTwoD0 ∈ occupancySet infeasibleFinTwoCMDP.toTabularMDP ∩
      ((fun z ↦ z + minimalDisplacementVec infeasibleFinTwoCMDP) '' infeasibleFinTwoCMDP.C) ∧
    Tendsto (fun k ↦ exactPrimalShadow infeasibleFinTwoCMDP σ
      (exactOsCmdpIter infeasibleFinTwoCMDP σ w₀ k)) atTop (𝓝 infeasibleFinTwoD0) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change infeasibleFinTwoD0 ∈ occupancySet infeasibleFinTwoMDP
    rw [occupancySet_infeasibleFinTwoMDP]; rfl
  · refine ⟨infeasibleFinTwoD1, rfl, ?_⟩
    rw [minimalDisplacementVec_infeasibleFinTwoCMDP]
    abel
  · have hd : ∀ k, exactPrimalShadow infeasibleFinTwoCMDP σ
        (exactOsCmdpIter infeasibleFinTwoCMDP σ w₀ k) = infeasibleFinTwoD0 := fun k ↦ by
      have hmem := exactPrimalShadow_mem_occupancySet infeasibleFinTwoCMDP hσ
        (exactOsCmdpIter infeasibleFinTwoCMDP σ w₀ k)
      change _ ∈ occupancySet infeasibleFinTwoMDP at hmem
      rwa [occupancySet_infeasibleFinTwoMDP, Set.mem_singleton_iff] at hmem
    simp_rw [hd]
    exact tendsto_const_nhds

end InfeasibleAnalysis

/-! ### Section IV.D: Termination Criteria -/

section TerminationCriteria

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- $\ell_\infty$-norm $\|x\|_\infty = \max_{(s, a) \in \mathcal{S} \times \mathcal{A}} |x(s, a)|$
on `StateActionSpace S A`. -/
@[expose] def infNorm (x : StateActionSpace S A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun sa : S × A ↦ |x.ofLp sa|)

/-- Definitional unfolding of `infNorm`. -/
lemma infNorm_def (x : StateActionSpace S A) :
    infNorm x = Finset.univ.sup' Finset.univ_nonempty (fun sa : S × A ↦ |x.ofLp sa|) := rfl

lemma infNorm_nonneg (x : StateActionSpace S A) : 0 ≤ infNorm x := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a⟩ := ‹Nonempty A›
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun p : S × A ↦ |x.ofLp p|) (Finset.mem_univ (s, a)))

lemma abs_ofLp_le_infNorm (x : StateActionSpace S A) (sa : S × A) :
    |x.ofLp sa| ≤ infNorm x :=
  Finset.le_sup' (fun p : S × A ↦ |x.ofLp p|) (Finset.mem_univ sa)

lemma infNorm_le_iff {x : StateActionSpace S A} {r : ℝ} :
    infNorm x ≤ r ↔ ∀ sa : S × A, |x.ofLp sa| ≤ r := by
  simp [infNorm_def, Finset.sup'_le_iff]

lemma infNorm_le_norm (x : StateActionSpace S A) : infNorm x ≤ ‖x‖ := by
  refine infNorm_le_iff.mpr fun sa ↦ ?_
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x sa

private lemma tendsto_infNorm_zero_of_tendsto_zero {f : ℕ → StateActionSpace S A}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k ↦ infNorm (f k)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun k ↦ ‖f k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
    (Eventually.of_forall fun k ↦ infNorm_nonneg (f k))
    (Eventually.of_forall fun k ↦ infNorm_le_norm (f k))

/-- Feasible termination criterion (Equation (18)):
$\|d_k - z_k\|_\infty \le \varepsilon_{\mathrm{opt}}$ and
$\max(C_i(d_k) - b_i, 0) \le \varepsilon_{\mathrm{con}}(1 + |b_i|)$ for all $i$. -/
@[expose] def SatisfiesFeasibleTermination {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ) (εOpt εCon : ℝ)
    (d z : StateActionSpace S A) : Prop :=
  infNorm (d - z) ≤ εOpt ∧ ∀ i : Fin nc, max (C i d - b i) 0 ≤ εCon * (1 + |b i|)

/-- Definitional unfolding of `SatisfiesFeasibleTermination`. -/
lemma satisfiesFeasibleTermination_def {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ) (εOpt εCon : ℝ)
    (d z : StateActionSpace S A) :
    SatisfiesFeasibleTermination C b εOpt εCon d z ↔
      infNorm (d - z) ≤ εOpt ∧ ∀ i : Fin nc, max (C i d - b i) 0 ≤ εCon * (1 + |b i|) :=
  Iff.rfl

/-- Simp characterization of `SatisfiesFeasibleTermination`. -/
@[simp, grind =]
lemma satisfiesFeasibleTermination_iff {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ) (εOpt εCon : ℝ)
    (d z : StateActionSpace S A) :
    SatisfiesFeasibleTermination C b εOpt εCon d z ↔
      infNorm (d - z) ≤ εOpt ∧ ∀ i : Fin nc, max (C i d - b i) 0 ≤ εCon * (1 + |b i|) :=
  Iff.rfl

/-- Repaired infeasible termination criterion (Equation (19), matching line 782):
$\|d_{k+1} - d_k\|_\infty \le \varepsilon_{\mathrm{inf}}$ and there exists $i$ with
$\max(C_i(d_k) - b_i, 0) > \varepsilon_{\mathrm{con}}(1 + |b_i|)$. -/
@[expose] def SatisfiesInfeasibleTermination {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ) (εInf εCon : ℝ)
    (d dNext : StateActionSpace S A) : Prop :=
  infNorm (dNext - d) ≤ εInf ∧ ∃ i : Fin nc, εCon * (1 + |b i|) < max (C i d - b i) 0

/-- Definitional unfolding of `SatisfiesInfeasibleTermination`. -/
lemma satisfiesInfeasibleTermination_def {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ) (εInf εCon : ℝ)
    (d dNext : StateActionSpace S A) :
    SatisfiesInfeasibleTermination C b εInf εCon d dNext ↔
      infNorm (dNext - d) ≤ εInf ∧ ∃ i : Fin nc, εCon * (1 + |b i|) < max (C i d - b i) 0 :=
  Iff.rfl

/-- Simp characterization of `SatisfiesInfeasibleTermination`. -/
@[simp, grind =]
lemma satisfiesInfeasibleTermination_iff {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ) (εInf εCon : ℝ)
    (d dNext : StateActionSpace S A) :
    SatisfiesInfeasibleTermination C b εInf εCon d dNext ↔
      infNorm (dNext - d) ≤ εInf ∧ ∃ i : Fin nc, εCon * (1 + |b i|) < max (C i d - b i) 0 :=
  Iff.rfl

/-- Literal source infeasible termination criterion in Equation (19) (`oscmdp_arxiv.tex:787`),
requiring $\max(C_i(d_k) - b_i, 0) > \varepsilon_{\mathrm{con}}(1 + |b_i|)$ for all $i$. -/
@[expose] def SatisfiesLiteralInfeasibleTermination {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ) (εInf εCon : ℝ)
    (d dNext : StateActionSpace S A) : Prop :=
  infNorm (dNext - d) ≤ εInf ∧ ∀ i : Fin nc, εCon * (1 + |b i|) < max (C i d - b i) 0

/-- Definitional unfolding of `SatisfiesLiteralInfeasibleTermination`. -/
lemma satisfiesLiteralInfeasibleTermination_def {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ) (εInf εCon : ℝ)
    (d dNext : StateActionSpace S A) :
    SatisfiesLiteralInfeasibleTermination C b εInf εCon d dNext ↔
      infNorm (dNext - d) ≤ εInf ∧ ∀ i : Fin nc, εCon * (1 + |b i|) < max (C i d - b i) 0 :=
  Iff.rfl

/-- Simp characterization of `SatisfiesLiteralInfeasibleTermination`. -/
@[simp, grind =]
lemma satisfiesLiteralInfeasibleTermination_iff {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ) (εInf εCon : ℝ)
    (d dNext : StateActionSpace S A) :
    SatisfiesLiteralInfeasibleTermination C b εInf εCon d dNext ↔
      infNorm (dNext - d) ≤ εInf ∧ ∀ i : Fin nc, εCon * (1 + |b i|) < max (C i d - b i) 0 :=
  Iff.rfl

/-- **Feasible termination guarantee (Equation (18))**: whenever $d_k \to d^\star$ and
$z_k \to d^\star$ with $C_i(d^\star) \le b_i$ for all $i$, continuous $C_i$, and positive
tolerances $\varepsilon_{\mathrm{opt}}, \varepsilon_{\mathrm{con}} > 0$, the feasible termination
criterion holds eventually. -/
theorem eventually_feasibleTermination_of_tendsto {nc : ℕ}
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ)
    (hC_cont : ∀ i, Continuous (C i))
    {d z : ℕ → StateActionSpace S A} {dStar : StateActionSpace S A}
    (hd : Tendsto d atTop (𝓝 dStar)) (hz : Tendsto z atTop (𝓝 dStar))
    (hdStar : dStar ∈ {x | ∀ i : Fin nc, C i x ≤ b i})
    {εOpt εCon : ℝ} (hεOpt : 0 < εOpt) (hεCon : 0 < εCon) :
    ∀ᶠ k in atTop, SatisfiesFeasibleTermination C b εOpt εCon (d k) (z k) := by
  have hdiff : Tendsto (fun k ↦ infNorm (d k - z k)) atTop (𝓝 0) :=
    tendsto_infNorm_zero_of_tendsto_zero (by simpa [sub_self] using hd.sub hz)
  have hopt : ∀ᶠ k in atTop, infNorm (d k - z k) ≤ εOpt :=
    (hdiff.eventually (eventually_le_nhds hεOpt))
  have hcon_i : ∀ i : Fin nc, ∀ᶠ k in atTop, max (C i (d k) - b i) 0 ≤ εCon * (1 + |b i|) := by
    intro i
    have hlim : Tendsto (fun k ↦ max (C i (d k) - b i) 0) atTop
        (𝓝 (max (C i dStar - b i) 0)) :=
      (((hC_cont i).continuousAt.tendsto.comp hd).sub_const (b i)).max tendsto_const_nhds
    have hlt : max (C i dStar - b i) 0 < εCon * (1 + |b i|) := by
      have hi : C i dStar - b i ≤ 0 := sub_nonpos.mpr (hdStar i)
      rw [max_eq_right hi]
      have hpos : 0 < 1 + |b i| := by positivity
      exact mul_pos hεCon hpos
    exact hlim.eventually (eventually_le_nhds hlt)
  exact hopt.and (eventually_all.mpr hcon_i)

/-- Uniform relative constraint-violation gap on the compact occupancy polytope $\mathcal{D}$ when
$\mathcal{D}$ is disjoint from $\{d \mid \forall i,\, C_i(d) \le b_i\}$. -/
theorem exists_rel_constraint_gap_of_disjoint (M : ConstrainedMDP S A) {nc : ℕ} (hnc : 0 < nc)
    (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ)
    (hC_eq : M.C = {d | ∀ i : Fin nc, C i d ≤ b i}) (hC_cont : ∀ i, Continuous (C i))
    (hdisj : Disjoint (occupancySet M.toTabularMDP) M.C) :
    ∃ δ > 0, ∀ d ∈ occupancySet M.toTabularMDP,
      ∃ i : Fin nc, δ * (1 + |b i|) ≤ max (C i d - b i) 0 := by
  let i₀ : Fin nc := ⟨0, hnc⟩
  let hne_fin : (Finset.univ : Finset (Fin nc)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let φ : StateActionSpace S A → ℝ := fun d ↦
    Finset.univ.sup' hne_fin (fun i ↦ max (C i d - b i) 0 / (1 + |b i|))
  have hφ_cont : Continuous φ := by
    refine Continuous.finset_sup'_apply hne_fin fun i _ ↦ ?_
    exact (((hC_cont i).sub continuous_const).max continuous_const).div_const _
  obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := (occupancySet_isCompact M.toTabularMDP).exists_isMinOn
    (occupancySet_nonempty M.toTabularMDP) hφ_cont.continuousOn
  have hφ_pos : 0 < φ d₀ := by
    by_contra! hle
    have hd₀_C : d₀ ∈ M.C := by
      rw [hC_eq]
      intro i
      have hi : max (C i d₀ - b i) 0 / (1 + |b i|) ≤ 0 :=
        (Finset.le_sup' (fun j ↦ max (C j d₀ - b j) 0 / (1 + |b j|))
          (Finset.mem_univ i)).trans hle
      have hden : 0 < 1 + |b i| := by positivity
      have hnum : max (C i d₀ - b i) 0 ≤ 0 := (div_nonpos_iff.mp hi).elim
        (fun ⟨_, h⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ h1)
      linarith [le_max_left (C i d₀ - b i) 0]
    exact Set.disjoint_left.mp hdisj hd₀_mem hd₀_C
  refine ⟨φ d₀, hφ_pos, fun d hd ↦ ?_⟩
  have hd_le : φ d₀ ≤ φ d := isMinOn_iff.mp hd₀_min d hd
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' hne_fin
    (fun j : Fin nc ↦ max (C j d - b j) 0 / (1 + |b j|))
  have hden : 0 < 1 + |b i| := by positivity
  refine ⟨i, ?_⟩
  exact (le_div_iff₀ hden).mp (hd_le.trans_eq hi_eq)

/-- **Infeasible termination guarantee (repaired Equation (19))**: when
$\mathcal{C} = \{d \mid \forall i < n_c,\, C_i(d) \le b_i\}$ ($n_c > 0$) with $C_i$ continuous is
disjoint from $\mathcal{D}$, for any $\sigma > 0$, $w_0$, and $\varepsilon_{\mathrm{inf}} > 0$,
there exists $\delta > 0$ such that for all $\varepsilon_{\mathrm{con}} \in (0, \delta)$ the
repaired infeasible termination condition holds eventually. -/
theorem eventually_infeasibleTermination_of_disjoint (M : ConstrainedMDP S A) {nc : ℕ}
    (hnc : 0 < nc) (C : Fin nc → StateActionSpace S A → ℝ) (b : Fin nc → ℝ)
    (hC_eq : M.C = {d | ∀ i : Fin nc, C i d ≤ b i}) (hC_cont : ∀ i, Continuous (C i))
    (hdisj : Disjoint (occupancySet M.toTabularMDP) M.C)
    {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : StateActionSpace S A)
    {εInf : ℝ} (hεInf : 0 < εInf) :
    ∃ δ > 0, ∀ εCon ∈ Set.Ioo 0 δ,
      ∀ᶠ k in atTop,
        SatisfiesInfeasibleTermination C b εInf εCon
          (exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ k))
          (exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ (k + 1))) := by
  obtain ⟨δ, hδ_pos, hgap⟩ :=
    exists_rel_constraint_gap_of_disjoint M hnc C b hC_eq hC_cont hdisj
  refine ⟨δ, hδ_pos, fun εCon hεCon ↦ ?_⟩
  have hdiff : Tendsto (fun k ↦
      infNorm (exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ (k + 1)) -
        exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ k))) atTop (𝓝 0) :=
    tendsto_infNorm_zero_of_tendsto_zero (prop_primal_shadow_sub_succ_tendsto_zero M hσ w₀)
  have hinf : ∀ᶠ k in atTop,
      infNorm (exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ (k + 1)) -
        exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ k)) ≤ εInf :=
    hdiff.eventually (eventually_le_nhds hεInf)
  have hviol : ∀ k : ℕ, ∃ i : Fin nc,
      εCon * (1 + |b i|) <
        max (C i (exactPrimalShadow M σ (exactOsCmdpIter M σ w₀ k)) - b i) 0 := by
    intro k
    obtain ⟨i, hi⟩ := hgap _ (exactPrimalShadow_mem_occupancySet M hσ _)
    have hden : 0 < 1 + |b i| := by positivity
    exact ⟨i, lt_of_lt_of_le (mul_lt_mul_of_pos_right hεCon.2 hden) hi⟩
  exact hinf.and (Eventually.of_forall hviol)

/-! #### Counterexample to Literal Eq. (19) (`∀ i`) -/

/-- Constraint matrix for the 2-constraint infeasible counterexample
`infeasibleTwoConstraintCMDP`. -/
@[expose] def twoConstraintMat : Fin 2 → Fin 2 × Unit → ℝ := fun i sa ↦
  if i = 0 then (if sa.1 = 0 then 1 else 0) else (if sa.1 = 1 then -1 else 0)

/-- Constraint bound vector for `infeasibleTwoConstraintCMDP`. -/
@[expose] def twoConstraintBound : Fin 2 → ℝ := fun i ↦
  if i = 0 then 1 else -1

/-- Concrete infeasible 2-constraint polytopic CMDP on `Fin 2 × Unit` whose first constraint
$d(0, ()) \le 1$ is satisfied by every $d \in \mathcal{D} = \{(1, 0)\}$ while its second
constraint $-d(1, ()) \le -1$ is infeasible. -/
@[expose] def infeasibleTwoConstraintCMDP : ConstrainedMDP (Fin 2) Unit where
  toTabularMDP := infeasibleFinTwoMDP
  C := polytopicConstraintSet twoConstraintMat twoConstraintBound
  hC_nonempty := ⟨infeasibleFinTwoD1, fun i ↦ by
    fin_cases i <;>
      simp [twoConstraintMat, twoConstraintBound, infeasibleFinTwoD1, Fintype.sum_prod_type]⟩
  hC_closed := polytopicConstraintSet_isClosed twoConstraintMat twoConstraintBound
  hC_convex := polytopicConstraintSet_convex twoConstraintMat twoConstraintBound

/-- **Counterexample to literal Equation (19) (`oscmdp_arxiv.tex:787`, `∀ i`)**: on the
infeasible 2-constraint CMDP `infeasibleTwoConstraintCMDP`, the literal `∀ i` infeasible termination
criterion never holds for any `εInf > 0`, `εCon > 0`, whereas the repaired `∃ i` criterion holds
eventually for all `0 < εCon < 1 / 2`. -/
theorem not_eventually_literal_infeasibleTermination_witness
    {σ : ℝ≥0} (hσ : 0 < σ) (w₀ : StateActionSpace (Fin 2) Unit)
    {εInf εCon : ℝ} (hεInf : 0 < εInf) (hεCon : 0 < εCon) :
    let C : Fin 2 → StateActionSpace (Fin 2) Unit → ℝ :=
      fun i d ↦ ∑ sa : Fin 2 × Unit, twoConstraintMat i sa * d.ofLp sa
    let d : ℕ → StateActionSpace (Fin 2) Unit :=
      fun k ↦ exactPrimalShadow infeasibleTwoConstraintCMDP σ
        (exactOsCmdpIter infeasibleTwoConstraintCMDP σ w₀ k)
    Disjoint (occupancySet infeasibleTwoConstraintCMDP.toTabularMDP)
        infeasibleTwoConstraintCMDP.C ∧
      (¬ ∃ᶠ k in atTop,
        SatisfiesLiteralInfeasibleTermination C twoConstraintBound εInf εCon (d k) (d (k + 1))) ∧
      (εCon < 1 / 2 →
        ∀ᶠ k in atTop,
          SatisfiesInfeasibleTermination C twoConstraintBound εInf εCon (d k) (d (k + 1))) := by
  intro C d
  have hdisj : Disjoint (occupancySet infeasibleTwoConstraintCMDP.toTabularMDP)
      infeasibleTwoConstraintCMDP.C := by
    change Disjoint (occupancySet infeasibleFinTwoMDP)
      (polytopicConstraintSet twoConstraintMat twoConstraintBound)
    rw [occupancySet_infeasibleFinTwoMDP, Set.disjoint_singleton_left,
      mem_polytopicConstraintSet_iff]
    intro h
    have h1 := h 1
    simp [twoConstraintMat, twoConstraintBound, infeasibleFinTwoD0, Fintype.sum_prod_type] at h1
    linarith
  have hd_eq : ∀ k, d k = infeasibleFinTwoD0 := fun k ↦ by
    have hmem := exactPrimalShadow_mem_occupancySet infeasibleTwoConstraintCMDP hσ
      (exactOsCmdpIter infeasibleTwoConstraintCMDP σ w₀ k)
    change _ ∈ occupancySet infeasibleFinTwoMDP at hmem
    rwa [occupancySet_infeasibleFinTwoMDP, Set.mem_singleton_iff] at hmem
  refine ⟨hdisj, ?_, fun hεCon_lt ↦ ?_⟩
  · intro hfreq
    obtain ⟨k, hk⟩ := hfreq.exists
    have h0 := (satisfiesLiteralInfeasibleTermination_iff _ _ _ _ _ _).mp hk |>.2 0
    have hC0 : C 0 (d k) = 1 := by
      rw [hd_eq k]
      simp [C, twoConstraintMat, infeasibleFinTwoD0, Fintype.sum_prod_type]
    have hb0 : twoConstraintBound 0 = 1 := rfl
    rw [hC0, hb0, sub_self, max_self] at h0
    have hpos : 0 < εCon * (1 + |(1 : ℝ)|) := by positivity
    linarith
  · refine Eventually.of_forall fun k ↦ ?_
    rw [satisfiesInfeasibleTermination_iff]
    refine ⟨?_, ⟨1, ?_⟩⟩
    · rw [hd_eq (k + 1), hd_eq k, sub_self]
      have hzero : infNorm (0 : StateActionSpace (Fin 2) Unit) = 0 := by
        refine le_antisymm ?_ (infNorm_nonneg 0)
        rw [infNorm_le_iff]
        intro sa; simp
      rw [hzero]
      exact hεInf.le
    · rw [hd_eq k]
      have hC1 : C 1 infeasibleFinTwoD0 = 0 := by
        simp [C, twoConstraintMat, infeasibleFinTwoD0, Fintype.sum_prod_type]
      have hb1 : twoConstraintBound 1 = -1 := rfl
      rw [hC1, hb1]
      norm_num
      linarith

end TerminationCriteria

/-! ### Section VI.B: Grid World MDP and CMDP -/

end

section GridWorld

/-- Four cardinal movement actions on the 2D grid (Section VI.B, line 976). -/
inductive GridAction : Type
  | up
  | down
  | left
  | right
  deriving DecidableEq

/-- `Fintype` instance for `GridAction`. -/
instance instFintypeGridAction : Fintype GridAction where
  elems := ⟨[GridAction.up, GridAction.down, GridAction.left, GridAction.right], by decide⟩
  complete a := by cases a <;> decide

/-- `GridAction` is nonempty (`GridAction.up`). -/
instance instNonemptyGridAction : Nonempty GridAction := ⟨GridAction.up⟩

/-- Specification of a 2D Grid World CMDP instance (Section VI.B, lines 970–996):
grid dimensions `height × width`, obstacle cells, `start` and `dest` cells, discount factor
$\gamma \in (0, 1)$, slip probability $\delta \in [0, 1)$, obstacle-collision threshold $b_o$, and
path-length threshold $b_p$. -/
structure GridWorldSpec where
  /-- Number of rows of the grid. -/
  height : ℕ
  /-- Number of columns of the grid. -/
  width : ℕ
  /-- Positivity of grid height. -/
  hh : 0 < height
  /-- Positivity of grid width. -/
  hw : 0 < width
  /-- Set of obstacle cell coordinates. -/
  obstacles : Finset (Fin height × Fin width)
  /-- Initial state cell (top-left `(0, 0)` in Section VI.B simulations). -/
  start : Fin height × Fin width
  /-- Destination cell (bottom-right in Section VI.B simulations). -/
  dest : Fin height × Fin width
  /-- Discount factor $\gamma \in (0, 1)$. -/
  γ : ℝ
  /-- Slip probability $\delta \in [0, 1)$. -/
  δ : ℝ
  /-- Obstacle-collision constraint threshold $b_o$. -/
  bo : ℝ
  /-- Path-length constraint threshold $b_p$. -/
  bp : ℝ
  /-- Strict positivity $0 < \gamma$. -/
  hγ_pos : 0 < γ
  /-- Strict upper bound $\gamma < 1$. -/
  hγ_lt : γ < 1
  /-- Nonnegativity $0 \le \delta$. -/
  hδ_nn : 0 ≤ δ
  /-- Strict upper bound $\delta < 1$. -/
  hδ_lt : δ < 1

noncomputable section

/-- Deterministic grid step function: moves to the neighboring cell in direction `a`, or remains
at `s` if moving outside the grid boundary (Section VI.B, footnote 1, lines 978–979). -/
@[expose] def gridStep (G : GridWorldSpec) (s : Fin G.height × Fin G.width) (a : GridAction) :
    Fin G.height × Fin G.width :=
  match a with
  | .up => if h : 0 < s.1.val then (⟨s.1.val - 1, by omega⟩, s.2) else s
  | .down => if h : s.1.val + 1 < G.height then (⟨s.1.val + 1, h⟩, s.2) else s
  | .left => if h : 0 < s.2.val then (s.1, ⟨s.2.val - 1, by omega⟩) else s
  | .right => if h : s.2.val + 1 < G.width then (s.1, ⟨s.2.val + 1, h⟩) else s

/-- Transition probability weight $P(s' \mid s, a) = (1 - \delta)\mathbf{1}_{s' = \mathrm{step}(s,
a)} + \frac{\delta}{4}\sum_{a' \in \mathcal{A}} \mathbf{1}_{s' = \mathrm{step}(s, a')}$ in
`ℝ≥0∞`. -/
@[expose] def gridTransitionWeight (G : GridWorldSpec) (s : Fin G.height × Fin G.width)
    (a : GridAction) (s' : Fin G.height × Fin G.width) : ℝ≥0∞ :=
  (if s' = gridStep G s a then ENNReal.ofReal (1 - G.δ) else 0) +
    ∑ a' : GridAction, if s' = gridStep G s a' then ENNReal.ofReal (G.δ / 4) else 0

/-- Total mass of `gridTransitionWeight` over all next cells equals $1$. -/
theorem gridTransitionWeight_sum_eq_one (G : GridWorldSpec) (s : Fin G.height × Fin G.width)
    (a : GridAction) :
    ∑ s' : Fin G.height × Fin G.width, gridTransitionWeight G s a s' = 1 := by
  simp only [gridTransitionWeight, Finset.sum_add_distrib]
  have h1 : (∑ s' : Fin G.height × Fin G.width,
      if s' = gridStep G s a then ENNReal.ofReal (1 - G.δ) else 0) = ENNReal.ofReal (1 - G.δ) := by
    simp
  have h2 : (∑ s' : Fin G.height × Fin G.width,
      ∑ a' : GridAction, if s' = gridStep G s a' then ENNReal.ofReal (G.δ / 4) else 0) =
      ENNReal.ofReal G.δ := by
    rw [Finset.sum_comm]
    have hinner : ∀ a' : GridAction,
        (∑ s' : Fin G.height × Fin G.width,
          if s' = gridStep G s a' then ENNReal.ofReal (G.δ / 4) else 0) =
        ENNReal.ofReal (G.δ / 4) := fun a' ↦ by simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card GridAction = 4 := by decide
    rw [hcard, nsmul_eq_mul, Nat.cast_ofNat, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [h1, h2, ← ENNReal.ofReal_add (sub_nonneg.mpr G.hδ_lt.le) G.hδ_nn, sub_add_cancel,
    ENNReal.ofReal_one]

/-- Infinite-horizon discounted Grid World MDP (Section VI.B, lines 974–989):
- transition kernel `P(s' | s, a)` puts weight `(1 - δ)` on `gridStep G s a` and `δ / 4`
  uniformly over the 4 cardinal actions;
- stage cost `c(s, a)` is `0` at `G.dest` and `1` everywhere else;
- initial state distribution is the point mass `PMF.pure G.start`. -/
@[expose] def gridWorldMDP (G : GridWorldSpec) :
    @TabularMDP (Fin G.height × Fin G.width) GridAction
      inferInstance inferInstance ⟨G.start⟩ inferInstance :=
  @TabularMDP.mk (Fin G.height × Fin G.width) GridAction
    inferInstance inferInstance ⟨G.start⟩ inferInstance
    (fun s a ↦ PMF.ofFinset (gridTransitionWeight G s a) Finset.univ
      (gridTransitionWeight_sum_eq_one G s a)
      (fun s' hs' ↦ False.elim (hs' (Finset.mem_univ s'))))
    (fun s _ ↦ if s = G.dest then 0 else 1)
    G.γ G.hγ_pos G.hγ_lt (PMF.pure G.start)

/-- Real-valued transition probability formula for `gridWorldMDP G`. -/
theorem gridWorldMDP_P_toReal (G : GridWorldSpec) (s : Fin G.height × Fin G.width)
    (a : GridAction) (s' : Fin G.height × Fin G.width) :
    (@TabularMDP.P (Fin G.height × Fin G.width) GridAction
      inferInstance inferInstance ⟨G.start⟩ inferInstance (gridWorldMDP G) s a s').toReal =
      (if s' = gridStep G s a then 1 - G.δ else 0) +
        (G.δ / 4) * (Finset.univ.filter (fun a' : GridAction ↦ s' = gridStep G s a')).card := by
  dsimp only [gridWorldMDP]
  rw [PMF.ofFinset_apply]
  dsimp only [gridTransitionWeight]
  have hne1 : (if s' = gridStep G s a then ENNReal.ofReal (1 - G.δ) else 0) ≠ ⊤ := by
    split_ifs <;> simp
  have hne2 : ∀ a' : GridAction,
      (if s' = gridStep G s a' then ENNReal.ofReal (G.δ / 4) else 0) ≠ ⊤ := fun a' ↦ by
    split_ifs <;> simp
  rw [ENNReal.toReal_add hne1 (ENNReal.sum_ne_top.mpr fun a' _ ↦ hne2 a'),
    ENNReal.toReal_sum (fun a' _ ↦ hne2 a')]
  congr 1
  · split_ifs
    · exact ENNReal.toReal_ofReal (sub_nonneg.mpr G.hδ_lt.le)
    · exact ENNReal.toReal_zero
  · have hterm : ∀ a' : GridAction,
        (if s' = gridStep G s a' then ENNReal.ofReal (G.δ / 4) else 0).toReal =
          (if s' = gridStep G s a' then (1 : ℝ) else 0) * (G.δ / 4) := fun a' ↦ by
      split_ifs
      · rw [ENNReal.toReal_ofReal (div_nonneg G.hδ_nn (by norm_num)), one_mul]
      · rw [ENNReal.toReal_zero, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_boole]
    ring

/-- Obstacle cost vector $c_o(s, a) = \mathbf{1}_{s \in \mathrm{obstacles}}$ (line 991). -/
@[expose] def gridWorldObstacleCost (G : GridWorldSpec) :
    (Fin G.height × Fin G.width) × GridAction → ℝ :=
  fun sa ↦ if sa.1 ∈ G.obstacles then 1 else 0

/-- Path-length cost vector $c(s, a) = \mathbf{1}_{s \neq \mathrm{dest}}$ (line 988–995). -/
@[expose] def gridWorldPathCost (G : GridWorldSpec) :
    (Fin G.height × Fin G.width) × GridAction → ℝ :=
  fun sa ↦ if sa.1 = G.dest then 0 else 1

/-- Constraint matrix `[c_o; c]` encoding the obstacle-collision and path-length constraints. -/
@[expose] def gridWorldConstraintMatrix (G : GridWorldSpec) :
    Fin 2 → (Fin G.height × Fin G.width) × GridAction → ℝ :=
  fun i sa ↦ if i = 0 then gridWorldObstacleCost G sa else gridWorldPathCost G sa

/-- Constraint right-hand side vector `[b_o, b_p]`. -/
@[expose] def gridWorldConstraintBound (G : GridWorldSpec) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then G.bo else G.bp

/-- Polytopic constraint set $\{d \mid c_o^\top d \le b_o \land c^\top d \le b_p\}$ for the Grid
World CMDP (Section VI.B, lines 990–996). -/
@[expose] def gridWorldConstraintSet (G : GridWorldSpec) :
    Set (StateActionSpace (Fin G.height × Fin G.width) GridAction) :=
  polytopicConstraintSet (gridWorldConstraintMatrix G) (gridWorldConstraintBound G)

/-- Definitional unfolding of `gridWorldConstraintSet`. -/
lemma gridWorldConstraintSet_def (G : GridWorldSpec) :
    gridWorldConstraintSet G =
      polytopicConstraintSet (gridWorldConstraintMatrix G) (gridWorldConstraintBound G) :=
  rfl

/-- Membership characterization of `gridWorldConstraintSet`. -/
@[simp, grind =]
theorem mem_gridWorldConstraintSet_iff (G : GridWorldSpec)
    (d : StateActionSpace (Fin G.height × Fin G.width) GridAction) :
    d ∈ gridWorldConstraintSet G ↔
      (∑ sa : (Fin G.height × Fin G.width) × GridAction,
          gridWorldObstacleCost G sa * d.ofLp sa) ≤ G.bo ∧
        (∑ sa : (Fin G.height × Fin G.width) × GridAction,
          gridWorldPathCost G sa * d.ofLp sa) ≤ G.bp := by
  rw [gridWorldConstraintSet_def, mem_polytopicConstraintSet_iff, Fin.forall_fin_two]
  simp [gridWorldConstraintMatrix, gridWorldConstraintBound]

/-- Whenever $b_o \ge 0$ and $b_p \ge 0$, `gridWorldConstraintSet G` is nonempty (containing
$0$). -/
theorem gridWorldConstraintSet_nonempty_of_nonneg (G : GridWorldSpec) (hbo : 0 ≤ G.bo)
    (hbp : 0 ≤ G.bp) :
    (gridWorldConstraintSet G).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_gridWorldConstraintSet_iff]
  simp [hbo, hbp]

/-- Grid World convex-constrained MDP (Section VI.B) satisfying Standing Assumption 1 whenever
`gridWorldConstraintSet G` is nonempty. -/
@[expose] def gridWorldCMDP (G : GridWorldSpec)
    (hfeas : (polytopicConstraintSet (gridWorldConstraintMatrix G)
      (gridWorldConstraintBound G)).Nonempty) :
    @ConstrainedMDP (Fin G.height × Fin G.width) GridAction
      inferInstance inferInstance ⟨G.start⟩ inferInstance :=
  @ConstrainedMDP.mk (Fin G.height × Fin G.width) GridAction
    inferInstance inferInstance ⟨G.start⟩ inferInstance
    (gridWorldMDP G)
    (polytopicConstraintSet (gridWorldConstraintMatrix G) (gridWorldConstraintBound G))
    hfeas
    (polytopicConstraintSet_isClosed _ _)
    (polytopicConstraintSet_convex _ _)

/-- The constraint set `(gridWorldCMDP G hfeas).C` is a convex polyhedron. -/
theorem gridWorldCMDP_isConvexPolyhedron (G : GridWorldSpec)
    (hfeas : (polytopicConstraintSet (gridWorldConstraintMatrix G)
      (gridWorldConstraintBound G)).Nonempty) :
    TauCeti.IsConvexPolyhedron
      (@ConstrainedMDP.C (Fin G.height × Fin G.width) GridAction
        inferInstance inferInstance ⟨G.start⟩ inferInstance (gridWorldCMDP G hfeas)) :=
  polytopicConstraintSet_isConvexPolyhedron _ _

/-- Concrete $2 \times 2$ Grid World specification parameterized by `(bo, bp)` for non-vacuity
witnesses in both the feasible and infeasible regimes. -/
@[expose] def gridWorldSampleSpec (bo bp : ℝ) : GridWorldSpec where
  height := 2
  width := 2
  hh := by norm_num
  hw := by norm_num
  obstacles := {((0 : Fin 2), (1 : Fin 2))}
  start := ((0 : Fin 2), (0 : Fin 2))
  dest := ((1 : Fin 2), (1 : Fin 2))
  γ := 1 / 2
  δ := 0
  bo := bo
  bp := bp
  hγ_pos := by norm_num
  hγ_lt := by norm_num
  hδ_nn := le_rfl
  hδ_lt := by norm_num

/-- Feasible $2 \times 2$ Grid World witness (`bo = 1`, `bp = 1`): the constraint set is nonempty,
polyhedral, and intersects `occupancySet` (every policy occupancy satisfies both constraints). -/
theorem gridWorldSample_feasible_witness :
    let G := gridWorldSampleSpec 1 1
    let _ : Nonempty (Fin G.height × Fin G.width) := ⟨G.start⟩
    have hfeas : (polytopicConstraintSet (gridWorldConstraintMatrix G)
        (gridWorldConstraintBound G)).Nonempty :=
      gridWorldConstraintSet_nonempty_of_nonneg G zero_le_one zero_le_one
    let M := gridWorldCMDP G hfeas
    TauCeti.IsConvexPolyhedron M.C ∧ (occupancySet M.toTabularMDP ∩ M.C).Nonempty := by
  intro G
  let _ : Nonempty (Fin G.height × Fin G.width) := ⟨G.start⟩
  have hfeas : (polytopicConstraintSet (gridWorldConstraintMatrix G)
      (gridWorldConstraintBound G)).Nonempty :=
    gridWorldConstraintSet_nonempty_of_nonneg G zero_le_one zero_le_one
  let M := gridWorldCMDP G hfeas
  refine ⟨gridWorldCMDP_isConvexPolyhedron G hfeas, ?_⟩
  obtain ⟨d, hd⟩ := occupancySet_nonempty M.toTabularMDP
  refine ⟨d, hd, ?_⟩
  change d ∈ gridWorldConstraintSet G
  rw [mem_gridWorldConstraintSet_iff]
  have hsum := occupancySet_sum_eq_one M.toTabularMDP hd
  have hnn := occupancySet_nonneg M.toTabularMDP hd
  have hle_sum : ∀ f : (Fin G.height × Fin G.width) × GridAction → ℝ,
      (∀ sa, f sa ≤ 1) → (∑ sa, f sa * d.ofLp sa) ≤ 1 := fun f hf ↦ by
    calc (∑ sa, f sa * d.ofLp sa)
        ≤ ∑ sa, 1 * d.ofLp sa :=
          Finset.sum_le_sum fun sa _ ↦ mul_le_mul_of_nonneg_right (hf sa) (hnn sa)
      _ = ∑ sa, d.ofLp sa := by simp
      _ = 1 := hsum
  refine ⟨hle_sum _ fun sa ↦ ?_, hle_sum _ fun sa ↦ ?_⟩
  · dsimp only [gridWorldObstacleCost]; split_ifs <;> norm_num
  · dsimp only [gridWorldPathCost]; split_ifs <;> norm_num

/-- Infeasible $2 \times 2$ Grid World witness (`bo = 0`, `bp = 0`): Standing Assumption 1 holds
($0 \in \mathcal{C}$), $\mathcal{C}$ is polyhedral, yet $\mathcal{D} \cap \mathcal{C} =
\emptyset$ because `start ≠ dest` forces positive initial-state occupancy $\ge 1 - \gamma = 1/2$. -/
theorem gridWorldSample_infeasible_witness :
    let G := gridWorldSampleSpec 0 0
    let _ : Nonempty (Fin G.height × Fin G.width) := ⟨G.start⟩
    have hfeas : (polytopicConstraintSet (gridWorldConstraintMatrix G)
        (gridWorldConstraintBound G)).Nonempty :=
      gridWorldConstraintSet_nonempty_of_nonneg G le_rfl le_rfl
    let M := gridWorldCMDP G hfeas
    TauCeti.IsConvexPolyhedron M.C ∧ Disjoint (occupancySet M.toTabularMDP) M.C := by
  intro G
  let _ : Nonempty (Fin G.height × Fin G.width) := ⟨G.start⟩
  have hfeas : (polytopicConstraintSet (gridWorldConstraintMatrix G)
      (gridWorldConstraintBound G)).Nonempty :=
    gridWorldConstraintSet_nonempty_of_nonneg G le_rfl le_rfl
  let M := gridWorldCMDP G hfeas
  refine ⟨gridWorldCMDP_isConvexPolyhedron G hfeas, ?_⟩
  refine Set.disjoint_left.mpr fun d hdD hdC ↦ ?_
  change d ∈ gridWorldConstraintSet G at hdC
  rw [mem_gridWorldConstraintSet_iff] at hdC
  have hflow := (mem_occupancySet_iff M.toTabularMDP d).mp hdD
  have hstart_ge : (1 / 2 : ℝ) ≤ ∑ a : GridAction, d.ofLp (G.start, a) := by
    have hbal := hflow.2 G.start
    have hP_nn : 0 ≤ G.γ * ∑ s : Fin G.height × Fin G.width, ∑ a : GridAction,
        d.ofLp (s, a) * ((gridWorldMDP G).P s a G.start).toReal :=
      mul_nonneg G.hγ_pos.le (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (hflow.1 (s, a)) ENNReal.toReal_nonneg)
    have hρ : (1 - G.γ) * ((gridWorldMDP G).ρ G.start).toReal = (1 / 2 : ℝ) := by
      change (1 - (1 / 2 : ℝ)) * (PMF.pure G.start G.start).toReal = 1 / 2
      rw [PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
      norm_num
    change ∑ a : GridAction, d.ofLp (G.start, a) - G.γ *
        ∑ s : Fin G.height × Fin G.width, ∑ a : GridAction,
          d.ofLp (s, a) * ((gridWorldMDP G).P s a G.start).toReal =
      (1 - G.γ) * ((gridWorldMDP G).ρ G.start).toReal at hbal
    linarith
  have hpath_ge : ∑ a : GridAction, d.ofLp (G.start, a) ≤
      ∑ sa : (Fin G.height × Fin G.width) × GridAction,
        gridWorldPathCost G sa * d.ofLp sa := by
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (by dsimp only [gridWorldPathCost]; split_ifs <;> norm_num)
        (hflow.1 (s, a))) (Finset.mem_univ G.start))
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hne : G.start ≠ G.dest := by
      change ((0 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (1 : Fin 2))
      decide
    simp only [gridWorldPathCost, hne, ↓reduceIte, one_mul, le_refl]
  have hbp : G.bp = 0 := rfl
  linarith [hdC.2]

end

end GridWorld

end Papers.arxiv_2412_14002

end
