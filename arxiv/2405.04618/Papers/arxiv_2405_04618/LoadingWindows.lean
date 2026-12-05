module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Powell, Ann Melissa Campbell, Mojtaba
   Hosseini, "Underground Freight Transportation for Package Delivery in Urban Environments",
   arXiv:2405.04618, https://arxiv.org/abs/2405.04618. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04618.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Headway Depot Loading Capacity and Multi-Window Equivalence (Proposition 2)

Formalizes the headway-based depot loading capacity formula $P_{\max} = T / \tau$ (Section 2,
`template.tex:150`, and Section 4.1.1, `template.tex:434`) and Proposition 2 (`\label{demand}`,
`template.tex:240--262`) of Sarah Powell, Ann Melissa Campbell, and Mojtaba Hosseini,
*Underground Freight Transportation for Package Delivery in Urban Environments*
(`arXiv:2405.04618`).

## Main declarations

- `Papers.arxiv_2405_04618.headwayCapacity`, `Papers.arxiv_2405_04618.headwayCapacity_def`:
  depot loading capacity $P_{\max} = T / \tau$ determined by loading time limit $T$ and carriage
  headway $\tau$.
- `Papers.arxiv_2405_04618.UFTInstance.withLoadingCapacity`: replaces the depot loading capacity
  `maxLoad` of an $n_d$-UFT instance while preserving all other network parameters.
- `Papers.arxiv_2405_04618.UFTInstance.windowScaled`: rescales an $n_d$-UFT instance across
  $w$ equal-length loading windows of duration $T / w$, setting microhub demands to $P_i / w$ and
  depot loading capacity to $(T / w) / \tau$.
- `Papers.arxiv_2405_04618.UFTInstance.windowScaled_depotLoadCapacity_iff`,
  `Papers.arxiv_2405_04618.UFTInstance.windowScaled_isFeasible_iff`: invariance of depot loading
  capacity and full MIP feasibility under equal-window scaling for $w \ge 1$.
- `Papers.arxiv_2405_04618.UFTInstance.windowScaled_total_objective`,
  `Papers.arxiv_2405_04618.UFTInstance.windowScaled_isOptimal_iff`,
  `Papers.arxiv_2405_04618.UFTInstance.proposition_two_loading_windows`: Proposition 2, showing
  that optimal networks and total daily demand served are invariant under partitioning the loading
  horizon $T$ into $w \ge 1$ equal-length windows with evenly split microhub demands.

## Source correspondence

- `template.tex` Section 2 (`template.tex:150`), Proposition 2
  (`\label{demand}`, `template.tex:240--262`), and Section 4.1.1 (`template.tex:434`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04618

open Finset

/-- Maximum package loading capacity $P_{\max} = T / \tau$ of a depot over a loading time window
of duration $T$ with carriage headway $\tau$ (`template.tex:150, 434`). -/
noncomputable def headwayCapacity (T τ : ℝ) : ℝ :=
  T / τ

/-- Definitional unfolding of `headwayCapacity`. -/
lemma headwayCapacity_def (T τ : ℝ) : headwayCapacity T τ = T / τ := by
  unfold headwayCapacity; rfl

/-- Partitioning a loading horizon $T$ into $w$ equal-length windows of duration $T / w$ yields
per-window depot loading capacity $(T / w) / \tau = T / (w \tau)$. -/
lemma headwayCapacity_window (T τ : ℝ) (w : ℕ) :
    headwayCapacity (T / (w : ℝ)) τ = T / ((w : ℝ) * τ) := by
  rw [headwayCapacity_def, div_div]

/-- Partitioning a loading horizon $T$ into $w$ equal-length windows divides the single-window
depot loading capacity $T / \tau$ by $w$. -/
lemma headwayCapacity_window_eq_div (T τ : ℝ) (w : ℕ) :
    headwayCapacity (T / (w : ℝ)) τ = headwayCapacity T τ / (w : ℝ) := by
  rw [headwayCapacity_def, headwayCapacity_def, div_right_comm]

/-- For a single loading window ($w = 1$), the window-scaled headway capacity equals $T / \tau$. -/
lemma headwayCapacity_one (T τ : ℝ) :
    headwayCapacity (T / (1 : ℕ)) τ = headwayCapacity T τ := by
  simp [headwayCapacity_def]

/-- Numerical headway capacity check from Section 4.1.1 (`template.tex:434`): with $T = 12$ hours
and carriage lead time $\tau = 0.05 / 3600$ hours, $P_{\max} = 864{,}000$ packages. -/
lemma headwayCapacity_benchmark : headwayCapacity 12 (0.05 / 3600) = 864000 := by
  norm_num [headwayCapacity_def]

namespace UFTInstance

/-- Replace the depot loading capacity `maxLoad` of an $n_d$-UFT instance `I` with `cap`, keeping
all network sets, demands, and distances unchanged. -/
def withLoadingCapacity {M H : Type*} (I : UFTInstance M H) (cap : ℝ) : UFTInstance M H where
  arcs := I.arcs
  arcs_valid := I.arcs_valid
  numDepots := I.numDepots
  demand := I.demand
  maxLoad := cap
  distBudget := I.distBudget
  dist := I.dist

/-- Candidate arcs of `I.withLoadingCapacity cap`. -/
@[simp]
lemma withLoadingCapacity_arcs {M H : Type*} (I : UFTInstance M H) (cap : ℝ) :
    (I.withLoadingCapacity cap).arcs = I.arcs := by
  unfold withLoadingCapacity; rfl

/-- Number of open depots of `I.withLoadingCapacity cap`. -/
@[simp]
lemma withLoadingCapacity_numDepots {M H : Type*} (I : UFTInstance M H) (cap : ℝ) :
    (I.withLoadingCapacity cap).numDepots = I.numDepots := by
  unfold withLoadingCapacity; rfl

/-- Microhub demand function of `I.withLoadingCapacity cap`. -/
@[simp]
lemma withLoadingCapacity_demand {M H : Type*} (I : UFTInstance M H) (cap : ℝ) :
    (I.withLoadingCapacity cap).demand = I.demand := by
  unfold withLoadingCapacity; rfl

/-- Depot loading capacity of `I.withLoadingCapacity cap`. -/
@[simp]
lemma withLoadingCapacity_maxLoad {M H : Type*} (I : UFTInstance M H) (cap : ℝ) :
    (I.withLoadingCapacity cap).maxLoad = cap := by
  unfold withLoadingCapacity; rfl

/-- Tunnel distance budget of `I.withLoadingCapacity cap`. -/
@[simp]
lemma withLoadingCapacity_distBudget {M H : Type*} (I : UFTInstance M H) (cap : ℝ) :
    (I.withLoadingCapacity cap).distBudget = I.distBudget := by
  unfold withLoadingCapacity; rfl

/-- Arc distance function of `I.withLoadingCapacity cap`. -/
@[simp]
lemma withLoadingCapacity_dist {M H : Type*} (I : UFTInstance M H) (cap : ℝ) :
    (I.withLoadingCapacity cap).dist = I.dist := by
  unfold withLoadingCapacity; rfl

/-- Replacing `maxLoad` with `I.maxLoad` leaves the instance unchanged. -/
lemma withLoadingCapacity_self {M H : Type*} (I : UFTInstance M H) :
    I.withLoadingCapacity I.maxLoad = I := by
  unfold withLoadingCapacity; rfl

/-- Objective value is unaffected by changing the depot loading capacity parameter. -/
lemma withLoadingCapacity_objective_eq {M H : Type*} [Fintype M]
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).objective s = I.objective s := by
  simp [objective_def]

/-- Target flow conservation \eqref{mcf4} is unaffected by changing `maxLoad`. -/
lemma withLoadingCapacity_flowConservationAtTarget_iff {M H : Type*}
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).FlowConservationAtTarget s ↔ I.FlowConservationAtTarget s := by
  rw [flowConservationAtTarget_def, flowConservationAtTarget_def]
  simp only [withLoadingCapacity_arcs]

/-- Intermediate flow conservation \eqref{mcf5} is unaffected by changing `maxLoad`. -/
lemma withLoadingCapacity_flowConservationAtOther_iff {M H : Type*}
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).FlowConservationAtOther s ↔ I.FlowConservationAtOther s := by
  rw [flowConservationAtOther_def, flowConservationAtOther_def]
  simp only [withLoadingCapacity_arcs]

/-- Distance budget constraint \eqref{c1} is unaffected by changing `maxLoad`. -/
lemma withLoadingCapacity_withinDistBudget_iff {M H : Type*}
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).WithinDistBudget s ↔ I.WithinDistBudget s := by
  rw [withinDistBudget_def, withinDistBudget_def]
  simp only [withLoadingCapacity_arcs, withLoadingCapacity_dist, withLoadingCapacity_distBudget]

/-- Depot out-degree constraint \eqref{c2} is unaffected by changing `maxLoad`. -/
lemma withLoadingCapacity_depotOutDegree_iff {M H : Type*}
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).DepotOutDegree s ↔ I.DepotOutDegree s := by
  rw [depotOutDegree_def, depotOutDegree_def]
  simp only [withLoadingCapacity_arcs]

/-- Exact depot count constraint \eqref{mcf10} is unaffected by changing `maxLoad`. -/
lemma withLoadingCapacity_exactDepotCount_iff {M H : Type*} [Fintype H]
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).ExactDepotCount s ↔ I.ExactDepotCount s := by
  rw [exactDepotCount_def, exactDepotCount_def]
  simp only [withLoadingCapacity_numDepots]

/-- Microhub in-degree constraint \eqref{c4} is unaffected by changing `maxLoad`. -/
lemma withLoadingCapacity_microhubInDegree_iff {M H : Type*}
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).MicrohubInDegree s ↔ I.MicrohubInDegree s := by
  rw [microhubInDegree_def, microhubInDegree_def]
  simp only [withLoadingCapacity_arcs]

/-- Flow bounds \eqref{mcf6} are unaffected by changing `maxLoad`. -/
lemma withLoadingCapacity_flowBounds_iff {M H : Type*}
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).FlowBounds s ↔ I.FlowBounds s := by
  rw [flowBounds_def, flowBounds_def]
  simp only [withLoadingCapacity_arcs]

/-- Binary arc integrality \eqref{mcf8} is unaffected by changing `maxLoad`. -/
lemma withLoadingCapacity_binaryArcVars_iff {M H : Type*}
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).BinaryArcVars s ↔ I.BinaryArcVars s := by
  rw [binaryArcVars_def, binaryArcVars_def]
  simp only [withLoadingCapacity_arcs]

/-- Characterization of `DepotLoadCapacity` for `I.withLoadingCapacity cap`. -/
lemma withLoadingCapacity_depotLoadCapacity_iff {M H : Type*} [Fintype M]
    (I : UFTInstance M H) (cap : ℝ) (s : UFTSolution M H) :
    (I.withLoadingCapacity cap).DepotLoadCapacity s ↔
      by classical exact
      ∀ h : H,
        (∑ v : M, ∑ e ∈ I.arcs with e.1 = Node.depot h, I.demand v * s.f v e) ≤ cap := by
  rw [depotLoadCapacity_def]
  simp only [withLoadingCapacity_arcs, withLoadingCapacity_demand, withLoadingCapacity_maxLoad]

/-- Rescale an $n_d$-UFT instance `I` for one of $w$ equal-length loading windows partitioning a
total loading horizon $T$ with carriage headway $\tau$: each microhub demand $P_i$ becomes
$P_i / w$ and the depot loading capacity becomes $(T / w) / \tau$. -/
noncomputable def windowScaled {M H : Type*} (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) :
    UFTInstance M H where
  arcs := I.arcs
  arcs_valid := I.arcs_valid
  numDepots := I.numDepots
  demand := fun i ↦ I.demand i / (w : ℝ)
  maxLoad := (T / (w : ℝ)) / τ
  distBudget := I.distBudget
  dist := I.dist

/-- Candidate arcs of `I.windowScaled T τ w`. -/
@[simp]
lemma windowScaled_arcs {M H : Type*} (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) :
    (I.windowScaled T τ w).arcs = I.arcs := by
  unfold windowScaled; rfl

/-- Number of open depots of `I.windowScaled T τ w`. -/
@[simp]
lemma windowScaled_numDepots {M H : Type*} (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) :
    (I.windowScaled T τ w).numDepots = I.numDepots := by
  unfold windowScaled; rfl

/-- Unapplied microhub demand function of `I.windowScaled T τ w`. -/
lemma windowScaled_demand {M H : Type*} (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) :
    (I.windowScaled T τ w).demand = fun i ↦ I.demand i / (w : ℝ) := by
  unfold windowScaled; rfl

/-- Microhub demand at `i : M` in `I.windowScaled T τ w`. -/
@[simp]
lemma windowScaled_demand_apply {M H : Type*} (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (i : M) :
    (I.windowScaled T τ w).demand i = I.demand i / (w : ℝ) := by
  unfold windowScaled; rfl

/-- Depot loading capacity `(T / w) / τ` of `I.windowScaled T τ w`. -/
@[simp]
lemma windowScaled_maxLoad {M H : Type*} (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) :
    (I.windowScaled T τ w).maxLoad = (T / (w : ℝ)) / τ := by
  unfold windowScaled; rfl

/-- Tunnel distance budget of `I.windowScaled T τ w`. -/
@[simp]
lemma windowScaled_distBudget {M H : Type*} (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) :
    (I.windowScaled T τ w).distBudget = I.distBudget := by
  unfold windowScaled; rfl

/-- Arc distance function of `I.windowScaled T τ w`. -/
@[simp]
lemma windowScaled_dist {M H : Type*} (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) :
    (I.windowScaled T τ w).dist = I.dist := by
  unfold windowScaled; rfl

/-- Target flow conservation \eqref{mcf4} is invariant under loading-window scaling. -/
lemma windowScaled_flowConservationAtTarget_iff {M H : Type*}
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) :
    (I.windowScaled T τ w).FlowConservationAtTarget s ↔ I.FlowConservationAtTarget s := by
  rw [flowConservationAtTarget_def, flowConservationAtTarget_def]
  simp only [windowScaled_arcs]

/-- Intermediate flow conservation \eqref{mcf5} is invariant under loading-window scaling. -/
lemma windowScaled_flowConservationAtOther_iff {M H : Type*}
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) :
    (I.windowScaled T τ w).FlowConservationAtOther s ↔ I.FlowConservationAtOther s := by
  rw [flowConservationAtOther_def, flowConservationAtOther_def]
  simp only [windowScaled_arcs]

/-- Tunnel distance budget constraint \eqref{c1} is invariant under loading-window scaling. -/
lemma windowScaled_withinDistBudget_iff {M H : Type*}
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) :
    (I.windowScaled T τ w).WithinDistBudget s ↔ I.WithinDistBudget s := by
  rw [withinDistBudget_def, withinDistBudget_def]
  simp only [windowScaled_arcs, windowScaled_dist, windowScaled_distBudget]

/-- Depot out-degree constraint \eqref{c2} is invariant under loading-window scaling. -/
lemma windowScaled_depotOutDegree_iff {M H : Type*}
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) :
    (I.windowScaled T τ w).DepotOutDegree s ↔ I.DepotOutDegree s := by
  rw [depotOutDegree_def, depotOutDegree_def]
  simp only [windowScaled_arcs]

/-- Exact depot count constraint \eqref{mcf10} is invariant under loading-window scaling. -/
lemma windowScaled_exactDepotCount_iff {M H : Type*} [Fintype H]
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) :
    (I.windowScaled T τ w).ExactDepotCount s ↔ I.ExactDepotCount s := by
  rw [exactDepotCount_def, exactDepotCount_def]
  simp only [windowScaled_numDepots]

/-- Microhub in-degree constraint \eqref{c4} is invariant under loading-window scaling. -/
lemma windowScaled_microhubInDegree_iff {M H : Type*}
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) :
    (I.windowScaled T τ w).MicrohubInDegree s ↔ I.MicrohubInDegree s := by
  rw [microhubInDegree_def, microhubInDegree_def]
  simp only [windowScaled_arcs]

/-- Flow bounds \eqref{mcf6} are invariant under loading-window scaling. -/
lemma windowScaled_flowBounds_iff {M H : Type*}
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) :
    (I.windowScaled T τ w).FlowBounds s ↔ I.FlowBounds s := by
  rw [flowBounds_def, flowBounds_def]
  simp only [windowScaled_arcs]

/-- Binary arc integrality \eqref{mcf8} is invariant under loading-window scaling. -/
lemma windowScaled_binaryArcVars_iff {M H : Type*}
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) :
    (I.windowScaled T τ w).BinaryArcVars s ↔ I.BinaryArcVars s := by
  rw [binaryArcVars_def, binaryArcVars_def]
  simp only [windowScaled_arcs]

/-- Per-window depot load departing `h : H` equals `(1 / w)` times the daily depot load. -/
private lemma windowScaled_depotLoad_eq {M H : Type*} [Fintype M]
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) (h : H) :
    (by classical exact
      ∑ v : M, ∑ e ∈ (I.windowScaled T τ w).arcs with e.1 = Node.depot h,
        (I.windowScaled T τ w).demand v * s.f v e) =
      (by classical exact
        ∑ v : M, ∑ e ∈ I.arcs with e.1 = Node.depot h, I.demand v * s.f v e) / (w : ℝ) := by
  classical
  simp only [windowScaled_arcs, windowScaled_demand_apply, div_eq_mul_inv]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Equivalence of the depot loading capacity constraint \eqref{c3} across $w$ equal-length
loading windows (`template.tex:251`):
$$\frac{1}{w}\sum_{v \in \mathcal{M}}\sum_{j:(h,j)\in\mathcal{A}'} P_v f^v_{hj} \le \frac{T}{w\tau}
\iff \sum_{v \in \mathcal{M}}\sum_{j:(h,j)\in\mathcal{A}'} P_v f^v_{hj} \le \frac{T}{\tau}.$$ -/
theorem windowScaled_depotLoadCapacity_iff {M H : Type*} [Fintype M]
    (I : UFTInstance M H) (T τ : ℝ) {w : ℕ} (hw : 0 < (w : ℝ)) (s : UFTSolution M H) :
    (I.windowScaled T τ w).DepotLoadCapacity s ↔
      (I.withLoadingCapacity (T / τ)).DepotLoadCapacity s := by
  rw [depotLoadCapacity_def, withLoadingCapacity_depotLoadCapacity_iff]
  classical
  refine forall_congr' fun h ↦ ?_
  rw [windowScaled_depotLoad_eq, windowScaled_maxLoad, div_right_comm]
  exact div_le_div_iff_of_pos_right hw

/-- Full MIP feasibility equivalence between a single loading window of duration $T$ and each of
$w$ equal-length loading windows of duration $T / w$ with evenly divided demands (`\label{demand}`,
`template.tex:249--253`). -/
theorem windowScaled_isFeasible_iff {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (T τ : ℝ) {w : ℕ} (hw : 0 < (w : ℝ)) (s : UFTSolution M H) :
    (I.windowScaled T τ w).IsFeasible s ↔ (I.withLoadingCapacity (T / τ)).IsFeasible s := by
  rw [isFeasible_def, isFeasible_def,
    windowScaled_flowConservationAtTarget_iff, withLoadingCapacity_flowConservationAtTarget_iff,
    windowScaled_flowConservationAtOther_iff, withLoadingCapacity_flowConservationAtOther_iff,
    windowScaled_withinDistBudget_iff, withLoadingCapacity_withinDistBudget_iff,
    windowScaled_depotOutDegree_iff, withLoadingCapacity_depotOutDegree_iff,
    windowScaled_exactDepotCount_iff, withLoadingCapacity_exactDepotCount_iff,
    windowScaled_microhubInDegree_iff, withLoadingCapacity_microhubInDegree_iff,
    windowScaled_depotLoadCapacity_iff I T τ hw,
    windowScaled_flowBounds_iff, withLoadingCapacity_flowBounds_iff,
    windowScaled_binaryArcVars_iff, withLoadingCapacity_binaryArcVars_iff]

/-- Per-window objective equals $1 / w$ of the daily objective (`template.tex:255`). -/
lemma windowScaled_objective_eq_div {M H : Type*} [Fintype M]
    (I : UFTInstance M H) (T τ : ℝ) (w : ℕ) (s : UFTSolution M H) :
    (I.windowScaled T τ w).objective s = I.objective s / (w : ℝ) := by
  rw [objective_def, objective_def]
  simp only [windowScaled_demand_apply, div_eq_mul_inv]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Multiplying the per-window objective $\sum_{i \in \mathcal{M}} (P_i / w) y_i$ by $w > 0$
recovers the total daily objective $\sum_{i \in \mathcal{M}} P_i y_i$ (`template.tex:259`). -/
theorem windowScaled_total_objective {M H : Type*} [Fintype M]
    (I : UFTInstance M H) (T τ : ℝ) {w : ℕ} (hw : 0 < (w : ℝ)) (s : UFTSolution M H) :
    (w : ℝ) * (I.windowScaled T τ w).objective s = I.objective s := by
  rw [windowScaled_objective_eq_div, mul_div_cancel₀ _ hw.ne']

/-- Objective comparison is preserved under equal-window scaling for $w > 0$. -/
lemma windowScaled_objective_le_iff {M H : Type*} [Fintype M]
    (I : UFTInstance M H) (T τ : ℝ) {w : ℕ} (hw : 0 < (w : ℝ)) (s' s : UFTSolution M H) :
    (I.windowScaled T τ w).objective s' ≤ (I.windowScaled T τ w).objective s ↔
      (I.withLoadingCapacity (T / τ)).objective s' ≤
        (I.withLoadingCapacity (T / τ)).objective s := by
  rw [withLoadingCapacity_objective_eq, withLoadingCapacity_objective_eq,
    windowScaled_objective_eq_div, windowScaled_objective_eq_div]
  exact div_le_div_iff_of_pos_right hw

/-- Optimality equivalence under loading-window partitioning (`\label{demand}`,
`template.tex:257--261`): for any $w \ge 1$ equal-length loading windows, a solution `s` is
optimal for `I.windowScaled T τ w` if and only if `s` is optimal for
`I.withLoadingCapacity (T / τ)`. -/
theorem windowScaled_isOptimal_iff {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (T τ : ℝ) {w : ℕ} (hw : 1 ≤ w) (s : UFTSolution M H) :
    (I.windowScaled T τ w).IsOptimal s ↔ (I.withLoadingCapacity (T / τ)).IsOptimal s := by
  have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [isOptimal_def, isOptimal_def, windowScaled_isFeasible_iff I T τ hw_pos]
  refine and_congr_right fun _ ↦ ?_
  refine forall_congr' fun s' ↦ ?_
  rw [windowScaled_isFeasible_iff I T τ hw_pos, windowScaled_objective_le_iff I T τ hw_pos]

/-- Proposition 2 (`\label{demand}`, `template.tex:240--262`): when a total loading time limit $T$
is partitioned into $w \ge 1$ equal-length loading windows of duration $T / w$ and microhub
demands are divided evenly across windows, any optimal solution `s` for a single loading window is
optimal for the full horizon `I.withLoadingCapacity (T / τ)`, and the total demand served across
all $w$ windows equals the optimal single-window total demand. -/
theorem proposition_two_loading_windows {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (T τ : ℝ) {w : ℕ} (hw : 1 ≤ w)
    {s s₀ : UFTSolution M H}
    (hs : (I.windowScaled T τ w).IsOptimal s)
    (hs₀ : (I.withLoadingCapacity (T / τ)).IsOptimal s₀) :
    (w : ℝ) * (I.windowScaled T τ w).objective s =
      (I.withLoadingCapacity (T / τ)).objective s₀ := by
  have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_full : (I.withLoadingCapacity (T / τ)).IsOptimal s :=
    (windowScaled_isOptimal_iff I T τ hw s).mp hs
  rw [isOptimal_def] at hs_full hs₀
  have h_eq : I.objective s = I.objective s₀ := by
    have h1 : I.objective s ≤ I.objective s₀ := by
      simpa [withLoadingCapacity_objective_eq] using hs₀.2 s hs_full.1
    have h2 : I.objective s₀ ≤ I.objective s := by
      simpa [withLoadingCapacity_objective_eq] using hs_full.2 s₀ hs₀.1
    linarith
  rw [windowScaled_total_objective I T τ hw_pos, withLoadingCapacity_objective_eq, h_eq]

/-- Existence corollary of Proposition 2: whenever the single-window problem with headway capacity
$T / \tau$ admits an optimal solution `s₀`, every $w$-window partition ($w \ge 1$) admits the same
optimal solution `s₀` with identical total daily demand served. -/
theorem proposition_two_exists_isOptimal {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (T τ : ℝ) {w : ℕ} (hw : 1 ≤ w)
    (h_opt : ∃ s₀ : UFTSolution M H, (I.withLoadingCapacity (T / τ)).IsOptimal s₀) :
    ∃ s : UFTSolution M H,
      (I.windowScaled T τ w).IsOptimal s ∧
        (w : ℝ) * (I.windowScaled T τ w).objective s =
          (I.withLoadingCapacity (T / τ)).objective s := by
  obtain ⟨s₀, hs₀⟩ := h_opt
  have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨s₀, (windowScaled_isOptimal_iff I T τ hw s₀).mpr hs₀, ?_⟩
  rw [windowScaled_total_objective I T τ hw_pos, withLoadingCapacity_objective_eq]

end UFTInstance

end Papers.arxiv_2405_04618
