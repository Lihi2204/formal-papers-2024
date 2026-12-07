module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdoulaye Ndiaye, "Parallel Execution Fee
   Mechanisms", arXiv:2410.09555 (v2), https://arxiv.org/abs/2410.09555. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Papers.arxiv_2410_09555.Model

/-!
# Revenue Maximization Excludes Lower-Value Queues at Low Capacity

Formalization of Section 4.1 (*Revenue Maximization*, Proposition 1) of Abdoulaye Ndiaye,
*Parallel Execution Fee Mechanisms* (`arXiv:2410.09555v2`), under standard Lean axioms.

When queue $1$ (`0 : Fin N`) has strictly higher immediate net value
$p_1(0) = V_1'(0)\overline{D}_1(0) - \overline{C}_1(0) > p_i(0) > 0$ than every other queue
$i \ne 1$, each inverse demand function $p_i(\lambda)$ is strictly decreasing on a neighborhood
$[0, \delta_0)$, and queue $1$'s net revenue $\lambda_1 p_1(\lambda_1)$ is strictly increasing
near $0$, there exists a threshold capacity $\underline{\kappa} > 0$ such that for every capacity
$\kappa \in (0, \underline{\kappa}]$:
1. Under uniform pricing ($p_1 = \dots = p_N = p$), setting $p^* = p_1(\kappa)$ allocates all
   capacity to queue $1$ ($\mathcal{S} = \{1\}$) and uniquely maximizes equilibrium revenue.
2. Under relative pricing $(p_1, \dots, p_N)$, whenever queue $1$'s marginal revenue dominates
   every other queue's revenue on $[0, \kappa]$ (which holds on a sufficiently small interval
   whenever $V_1', \overline{D}_1, \overline{C}_1$ have right-derivatives on $[0, \delta_0)$
   continuous from the right at $0$), allocating all capacity to queue $1$ ($\mathcal{S} = \{1\}$)
   likewise uniquely maximizes equilibrium revenue.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_09555

open scoped BigOperators

variable {N : ℕ}

/-- Allocation vector assigning total capacity $\kappa$ entirely to queue $1$ (`0 : Fin N`) and
$0$ to all remaining queues. -/
def singleQueueOneAlloc (N : ℕ) [NeZero N] (κ : ℝ) : Fin N → ℝ :=
  fun i ↦ if i = 0 then κ else 0

theorem singleQueueOneAlloc_def (N : ℕ) [NeZero N] (κ : ℝ) :
    singleQueueOneAlloc N κ = fun i ↦ if i = 0 then κ else 0 := by rfl

@[simp]
theorem singleQueueOneAlloc_zero (N : ℕ) [NeZero N] (κ : ℝ) :
    singleQueueOneAlloc N κ 0 = κ := by simp [singleQueueOneAlloc]

@[simp]
theorem singleQueueOneAlloc_of_ne_zero (N : ℕ) [NeZero N] (κ : ℝ) {i : Fin N} (hi : i ≠ 0) :
    singleQueueOneAlloc N κ i = 0 := by simp [singleQueueOneAlloc, hi]

theorem totalDemand_singleQueueOneAlloc (N : ℕ) [NeZero N] (κ : ℝ) :
    totalDemand (singleQueueOneAlloc N κ) = κ := by simp [totalDemand_apply, singleQueueOneAlloc]

theorem isCapacityFeasible_singleQueueOneAlloc [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ) :
    IsCapacityFeasible κ (singleQueueOneAlloc N κ) := by
  rw [isCapacityFeasible_iff]
  refine ⟨fun i ↦ ?_, by rw [totalDemand_singleQueueOneAlloc]⟩
  by_cases hi : i = 0
  · subst hi; simp [hκ]
  · simp [hi]

theorem servedQueues_singleQueueOneAlloc [NeZero N] {κ : ℝ} (hκ : 0 < κ) :
    servedQueues (singleQueueOneAlloc N κ) = {0} := by
  rw [servedQueues_eq_singleton_iff]
  · exact ⟨by simpa using hκ, fun i hi ↦ singleQueueOneAlloc_of_ne_zero N κ hi⟩
  · intro i
    by_cases hi : i = 0
    · subst hi; simp [hκ.le]
    · simp [hi]

@[simp]
theorem totalRevenue_singleQueueOneAlloc (M : ParallelQueueMarket N) [NeZero N] (κ : ℝ) :
    totalRevenue M (singleQueueOneAlloc N κ) = queueRevenue M 0 κ := by
  rw [totalRevenue_apply M, Fintype.sum_eq_single (0 : Fin N)]
  · simp
  · intro i hi; simp [hi]

private lemma equilibriumPrice_fn (M : ParallelQueueMarket N) (i : Fin N) :
    equilibriumPrice M i =
      fun y ↦ M.marginalValue i y * M.delayDiscount i y - M.delayCost i y := by
  ext y; exact equilibriumPrice_apply M i y

/-- Product-rule derivative of queue $i$'s net revenue $\lambda_i p_i(\lambda_i)$ in terms of
$V_i'$, $\overline{D}_i$, and $\overline{C}_i$ and their derivatives. -/
theorem hasDerivAt_queueRevenue (M : ParallelQueueMarket N) (i : Fin N) {x dV' dD dC : ℝ}
    (hV' : HasDerivAt (M.marginalValue i) dV' x)
    (hD : HasDerivAt (M.delayDiscount i) dD x)
    (hC : HasDerivAt (M.delayCost i) dC x) :
    HasDerivAt (queueRevenue M i)
      (equilibriumPrice M i x +
        x * (dV' * M.delayDiscount i x + M.marginalValue i x * dD - dC)) x := by
  have hp : HasDerivAt (equilibriumPrice M i)
      (dV' * M.delayDiscount i x + M.marginalValue i x * dD - dC) x := by
    rw [equilibriumPrice_fn]; exact (hV'.mul hD).sub hC
  have hr := (hasDerivAt_id x).mul hp
  have hq : queueRevenue M i = id * equilibriumPrice M i := by
    ext y; exact queueRevenue_apply M i y
  rw [hq]
  simpa only [one_mul, id_eq] using hr

private theorem hasDerivWithinAt_queueRevenue (M : ParallelQueueMarket N) (i : Fin N)
    {s : Set ℝ} {x dV' dD dC : ℝ}
    (hV' : HasDerivWithinAt (M.marginalValue i) dV' s x)
    (hD : HasDerivWithinAt (M.delayDiscount i) dD s x)
    (hC : HasDerivWithinAt (M.delayCost i) dC s x) :
    HasDerivWithinAt (queueRevenue M i)
      (equilibriumPrice M i x +
        x * (dV' * M.delayDiscount i x + M.marginalValue i x * dD - dC)) s x := by
  have hp : HasDerivWithinAt (equilibriumPrice M i)
      (dV' * M.delayDiscount i x + M.marginalValue i x * dD - dC) s x := by
    rw [equilibriumPrice_fn]; exact (hV'.mul hD).sub hC
  have hr := (hasDerivWithinAt_id x s).mul hp
  have hq : queueRevenue M i = id * equilibriumPrice M i := by
    ext y; exact queueRevenue_apply M i y
  rw [hq]
  simpa only [one_mul, id_eq] using hr

/-- If $V_1'$, $\overline{D}_1$, and $\overline{C}_1$ are differentiable within $[0, \delta_0)$
with derivatives continuous from the right at $0$ and
$p_1(0) = V_1'(0)\overline{D}_1(0) - \overline{C}_1(0) > 0$, then queue $1$'s marginal net
revenue equals $p_1(0) > 0$ at $0$ and queue $1$'s net revenue is strictly increasing on
$[0, \delta]$ for some $\delta > 0$. -/
theorem exists_strictMonoOn_queueRevenue_of_hasDerivAt (M : ParallelQueueMarket N) [NeZero N]
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {dV' dD dC : ℝ → ℝ}
    (hV' : ∀ x ∈ Set.Ico 0 δ₀, HasDerivWithinAt (M.marginalValue 0) (dV' x) (Set.Ico 0 δ₀) x)
    (hD : ∀ x ∈ Set.Ico 0 δ₀, HasDerivWithinAt (M.delayDiscount 0) (dD x) (Set.Ico 0 δ₀) x)
    (hC : ∀ x ∈ Set.Ico 0 δ₀, HasDerivWithinAt (M.delayCost 0) (dC x) (Set.Ico 0 δ₀) x)
    (hdV' : ContinuousWithinAt dV' (Set.Ico 0 δ₀) 0)
    (hdD : ContinuousWithinAt dD (Set.Ico 0 δ₀) 0)
    (hdC : ContinuousWithinAt dC (Set.Ico 0 δ₀) 0)
    (hpos₀ : 0 < equilibriumPrice M 0 0) :
    ∃ δ > 0, StrictMonoOn (queueRevenue M 0) (Set.Icc 0 δ) := by
  let dr : ℝ → ℝ := fun x ↦
    equilibriumPrice M 0 x +
      x * (dV' x * M.delayDiscount 0 x + M.marginalValue 0 x * dD x - dC x)
  have hdr_deriv :
      ∀ x ∈ Set.Ico 0 δ₀, HasDerivWithinAt (queueRevenue M 0) (dr x) (Set.Ico 0 δ₀) x :=
    fun x hx ↦ hasDerivWithinAt_queueRevenue M 0 (hV' x hx) (hD x hx) (hC x hx)
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 δ₀ := ⟨le_rfl, hδ₀⟩
  have hcp : ContinuousWithinAt (equilibriumPrice M 0) (Set.Ico 0 δ₀) 0 := by
    rw [equilibriumPrice_fn]
    exact ((hV' 0 h0_mem).continuousWithinAt.mul (hD 0 h0_mem).continuousWithinAt).sub
      (hC 0 h0_mem).continuousWithinAt
  have hcdr : ContinuousWithinAt dr (Set.Ico 0 δ₀) 0 :=
    hcp.add (continuousWithinAt_id.mul
      (((hdV'.mul (hD 0 h0_mem).continuousWithinAt).add
        ((hV' 0 h0_mem).continuousWithinAt.mul hdD)).sub hdC))
  have hdr0 : dr 0 = equilibriumPrice M 0 0 := by simp [dr]
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousWithinAt_iff.mp hcdr (dr 0 / 2) (by linarith)
  set δ := min (δ₀ / 2) (δ₁ / 2)
  have hsub : Set.Icc 0 δ ⊆ Set.Ico 0 δ₀ := fun x hx ↦
    ⟨hx.1, lt_of_le_of_lt hx.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))⟩
  have hpos_on : ∀ x ∈ Set.Icc 0 δ, 0 < dr x := by
    intro x hx
    have hclose := hball (hsub hx) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact lt_of_le_of_lt hx.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁)))
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  exact ⟨δ, lt_min (half_pos hδ₀) (half_pos hδ₁),
    strictMonoOn_of_hasDerivWithinAt_pos (f' := dr) (convex_Icc 0 δ)
      (fun x hx ↦ (hdr_deriv x (hsub hx)).continuousWithinAt.mono hsub)
      (fun x hx ↦ (hdr_deriv x (hsub (interior_subset hx))).mono
        (Set.Subset.trans interior_subset hsub))
      (fun x hx ↦ hpos_on x (interior_subset hx))⟩

/-- Construction of the threshold capacity $\underline{\kappa} > 0$ such that
$p_1(\underline{\kappa}) > p_i(0)$ for every $i \ne 1$, $p_1(\underline{\kappa}) > 0$, and queue
$1$'s net revenue $\lambda_1 p_1(\lambda_1)$ is strictly increasing on $[0, \underline{\kappa}]$. -/
theorem exists_threshold_capacity_for_queue_one (M : ParallelQueueMarket N) [NeZero N]
    (hpos₀ : 0 < equilibriumPrice M 0 0)
    (hord : ∀ i : Fin N, i ≠ 0 → equilibriumPrice M i 0 < equilibriumPrice M 0 0)
    (hcont₀ : ContinuousWithinAt (equilibriumPrice M 0) (Set.Ici 0) 0)
    (hrev_mono : ∃ δ > 0, StrictMonoOn (queueRevenue M 0) (Set.Icc 0 δ)) :
    ∃ κ_bar > 0,
      0 < equilibriumPrice M 0 κ_bar ∧
      (∀ i : Fin N, i ≠ 0 → equilibriumPrice M i 0 < equilibriumPrice M 0 κ_bar) ∧
      StrictMonoOn (queueRevenue M 0) (Set.Icc 0 κ_bar) := by
  let S : Finset (Fin N) := Finset.univ.erase 0
  let m : ℝ := if hS : S.Nonempty then S.sup' hS (fun i ↦ equilibriumPrice M i 0) else 0
  have hm_lt : m < equilibriumPrice M 0 0 := by
    dsimp [m]
    split_ifs with hS
    · rw [Finset.sup'_lt_iff]; exact fun i hi ↦ hord i (Finset.mem_erase.mp hi).1
    · exact hpos₀
  have hm_ge : ∀ i : Fin N, i ≠ 0 → equilibriumPrice M i 0 ≤ m := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hS : S.Nonempty := ⟨i, hiS⟩
    dsimp [m]; split_ifs; exact Finset.le_sup' (fun j ↦ equilibriumPrice M j 0) hiS
  let b : ℝ := max 0 m
  have hb_lt : b < equilibriumPrice M 0 0 := max_lt hpos₀ hm_lt
  obtain ⟨δ₁, hδ₁, hball⟩ :=
    Metric.continuousWithinAt_iff.mp hcont₀ ((equilibriumPrice M 0 0 - b) / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hmono₂⟩ := hrev_mono
  set κ_bar := min (δ₁ / 2) δ₂
  have hκ_pos : 0 < κ_bar := lt_min (half_pos hδ₁) hδ₂
  have hb_lt_bar : b < equilibriumPrice M 0 κ_bar := by
    have hclose := hball (x := κ_bar) (Set.mem_Ici.mpr hκ_pos.le) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hκ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  refine ⟨κ_bar, hκ_pos, lt_of_le_of_lt (le_max_left 0 m) hb_lt_bar, ?_,
    hmono₂.mono (Set.Icc_subset_Icc_right (min_le_right _ _))⟩
  exact fun i hi ↦ lt_of_le_of_lt (le_trans (hm_ge i hi) (le_max_right 0 m)) hb_lt_bar

private lemma equilibriumPrice_le_of_mem_Ioc {M : ParallelQueueMarket N} [NeZero N]
    {κ κ_bar : ℝ}
    (hanti : StrictAntiOn (equilibriumPrice M 0) (Set.Icc 0 κ_bar))
    (hκ : κ ∈ Set.Ioc 0 κ_bar) :
    equilibriumPrice M 0 κ_bar ≤ equilibriumPrice M 0 κ := by
  rcases eq_or_lt_of_le hκ.2 with rfl | hlt
  · exact le_rfl
  · exact (hanti ⟨hκ.1.le, hκ.2⟩ ⟨le_trans hκ.1.le hκ.2, le_rfl⟩ hlt).le

private lemma queueOne_revenue_max_of_inactive_rest (M : ParallelQueueMarket N) [NeZero N]
    {κ_bar κ : ℝ} (hmono_bar : StrictMonoOn (queueRevenue M 0) (Set.Icc 0 κ_bar))
    (hκ : κ ∈ Set.Ioc 0 κ_bar) {lam : Fin N → ℝ}
    (hlam_nonneg : ∀ i, 0 ≤ lam i) (hlam_sum : totalDemand lam ≤ κ)
    (hlam_rest : ∀ i : Fin N, i ≠ 0 → lam i = 0) :
    totalRevenue M lam ≤ totalRevenue M (singleQueueOneAlloc N κ) ∧
    (totalRevenue M lam = totalRevenue M (singleQueueOneAlloc N κ) ↔
      lam = singleQueueOneAlloc N κ) := by
  have hrev_eq : totalRevenue M lam = queueRevenue M 0 (lam 0) := by
    rw [totalRevenue_apply, Fintype.sum_eq_single (0 : Fin N)]
    intro i hi; simp [hlam_rest i hi]
  have hlam0_le_κ : lam 0 ≤ κ := by
    have hle : lam 0 ≤ totalDemand lam := by
      rw [totalDemand_apply]
      exact Finset.single_le_sum (fun i _ ↦ hlam_nonneg i) (Finset.mem_univ (0 : Fin N))
    exact le_trans hle hlam_sum
  have hlam0_mem : lam 0 ∈ Set.Icc 0 κ_bar := ⟨hlam_nonneg 0, le_trans hlam0_le_κ hκ.2⟩
  have hκ_mem : κ ∈ Set.Icc 0 κ_bar := ⟨hκ.1.le, hκ.2⟩
  refine ⟨?_, ⟨fun heq_rev ↦ ?_, fun h ↦ by rw [h]⟩⟩
  · rw [hrev_eq, totalRevenue_singleQueueOneAlloc]
    rcases eq_or_lt_of_le hlam0_le_κ with heq | hlt
    · rw [heq]
    · exact (hmono_bar hlam0_mem hκ_mem hlt).le
  · have hlam0_eq : lam 0 = κ := by
      by_contra hne
      rw [hrev_eq, totalRevenue_singleQueueOneAlloc] at heq_rev
      linarith [hmono_bar hlam0_mem hκ_mem (lt_of_le_of_ne hlam0_le_κ hne)]
    ext i
    by_cases hi : i = 0
    · subst hi; simp [hlam0_eq]
    · simp [hi, hlam_rest i hi]

/-- Under uniform pricing ($p_1 = \dots = p_N = p$), for every capacity $\kappa \in (0,
\underline{\kappa}]$, setting $p^* = p_1(\kappa)$ and $\boldsymbol{\lambda}^* = (\kappa, 0,
\dots, 0)$ yields a capacity-feasible uniform-price equilibrium with $\mathcal{S} = \{1\}$, and
uniquely maximizes total revenue among all capacity-feasible uniform-price equilibria. -/
theorem uniform_price_revenue_max_allocates_to_queue_one (M : ParallelQueueMarket N) [NeZero N]
    {κ_bar : ℝ}
    (hanti : ∀ i : Fin N, StrictAntiOn (equilibriumPrice M i) (Set.Icc 0 κ_bar))
    (hpos_bar : 0 < equilibriumPrice M 0 κ_bar)
    (hord_bar : ∀ i : Fin N, i ≠ 0 → equilibriumPrice M i 0 < equilibriumPrice M 0 κ_bar)
    (hmono_bar : StrictMonoOn (queueRevenue M 0) (Set.Icc 0 κ_bar))
    {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 κ_bar) :
    let p_star := equilibriumPrice M 0 κ
    let lam_star := singleQueueOneAlloc N κ
    IsUniformPriceEqm M p_star lam_star ∧
    IsCapacityFeasible κ lam_star ∧
    servedQueues lam_star = {0} ∧
    ∀ (p : ℝ) (lam : Fin N → ℝ),
      IsUniformPriceEqm M p lam → IsCapacityFeasible κ lam →
        totalRevenue M lam ≤ totalRevenue M lam_star ∧
        (totalRevenue M lam = totalRevenue M lam_star ↔ p = p_star ∧ lam = lam_star) := by
  intro p_star lam_star
  have hp_le := equilibriumPrice_le_of_mem_Ioc (hanti 0) hκ
  have hp_pos : 0 < p_star := lt_of_lt_of_le hpos_bar hp_le
  have hp_ord : ∀ i : Fin N, i ≠ 0 → equilibriumPrice M i 0 < p_star :=
    fun i hi ↦ lt_of_lt_of_le (hord_bar i hi) hp_le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 κ_bar := ⟨le_rfl, hκ.1.le.trans hκ.2⟩
  have hκ_mem : κ ∈ Set.Icc 0 κ_bar := ⟨hκ.1.le, hκ.2⟩
  rw [isUniformPriceEqm_iff]
  refine ⟨⟨hp_pos.le, fun i ↦ ?_⟩, isCapacityFeasible_singleQueueOneAlloc hκ.1.le,
    servedQueues_singleQueueOneAlloc hκ.1, ?_⟩
  · rw [isLocalEqmDemand_iff]
    by_cases hi : i = 0
    · subst hi; exact Or.inl ⟨hκ.1, by simp [lam_star, p_star]⟩
    · exact Or.inr ⟨singleQueueOneAlloc_of_ne_zero N κ hi, (hp_ord i hi).le⟩
  · intro p lam heqm hfeas
    obtain ⟨_, hloc⟩ := (isUniformPriceEqm_iff _ _ _).mp heqm
    obtain ⟨hlam_nonneg, hlam_sum⟩ := (isCapacityFeasible_iff _ _).mp hfeas
    have hloc0 := (isLocalEqmDemand_iff _ _ _ _).mp (hloc 0)
    have hlam_mem : ∀ i, lam i ∈ Set.Icc 0 κ_bar := fun i ↦
      ⟨hlam_nonneg i, le_trans (le_trans (Finset.single_le_sum (fun j _ ↦ hlam_nonneg j)
        (Finset.mem_univ i)) (totalDemand_apply lam ▸ hlam_sum)) hκ.2⟩
    have hp_ge : p_star ≤ p := by
      by_contra hlt
      push Not at hlt
      have hp0_lt : p < equilibriumPrice M 0 0 :=
        lt_trans hlt (hanti 0 h0_mem hκ_mem hκ.1)
      rcases hloc0 with ⟨_, hp_eq⟩ | ⟨_, hle⟩
      · have hκ_lt : κ < lam 0 := by
          by_contra hle_κ
          push Not at hle_κ
          rcases eq_or_lt_of_le hle_κ with heq | hlt'
          · linarith [show equilibriumPrice M 0 (lam 0) = p_star by simp [p_star, heq]]
          · linarith [hanti 0 (hlam_mem 0) hκ_mem hlt']
        have hlam0_le : lam 0 ≤ totalDemand lam := by
          rw [totalDemand_apply]
          exact Finset.single_le_sum (fun i _ ↦ hlam_nonneg i) (Finset.mem_univ (0 : Fin N))
        linarith
      · linarith
    have hlam_rest : ∀ i : Fin N, i ≠ 0 → lam i = 0 := by
      intro i hi
      rcases (isLocalEqmDemand_iff _ _ _ _).mp (hloc i) with ⟨hpos_i, _⟩ | ⟨hzero_i, _⟩
      · exfalso; linarith [(hanti i h0_mem (hlam_mem i) hpos_i).le, hp_ord i hi]
      · exact hzero_i
    obtain ⟨hrev_le, hrev_iff⟩ :=
      queueOne_revenue_max_of_inactive_rest M hmono_bar hκ hlam_nonneg hlam_sum hlam_rest
    refine ⟨hrev_le, ⟨fun heq_rev ↦ ?_, fun ⟨_, hlam_eq⟩ ↦ hrev_iff.mpr hlam_eq⟩⟩
    have hlam_eq : lam = lam_star := hrev_iff.mp heq_rev
    have hlam0_eq : lam 0 = κ := by simpa [lam_star] using congrFun hlam_eq 0
    refine ⟨?_, hlam_eq⟩
    rcases hloc0 with ⟨_, hp_eq⟩ | ⟨_, _⟩
    · simp [p_star, ← hp_eq, hlam0_eq]
    · linarith [hκ.1]

private lemma sum_queueRevenue_le_marginal_gain (M : ParallelQueueMarket N) [NeZero N]
    {κ : ℝ} (hmr : ∀ i : Fin N, i ≠ 0 → ∀ a ∈ Set.Icc 0 κ, ∀ x ∈ Set.Ioc 0 (κ - a),
      queueRevenue M i x < queueRevenue M 0 (a + x) - queueRevenue M 0 a)
    {lam : Fin N → ℝ} (hlam_nonneg : ∀ i, 0 ≤ lam i) (s : Finset (Fin N)) (h0s : (0 : Fin N) ∉ s)
    (hsum_le : lam 0 + ∑ i ∈ s, lam i ≤ κ) :
    ∑ i ∈ s, queueRevenue M i (lam i) ≤
      queueRevenue M 0 (lam 0 + ∑ i ∈ s, lam i) - queueRevenue M 0 (lam 0) ∧
    (∑ i ∈ s, queueRevenue M i (lam i) =
      queueRevenue M 0 (lam 0 + ∑ i ∈ s, lam i) - queueRevenue M 0 (lam 0) →
      ∀ i ∈ s, lam i = 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hj0 : j ≠ 0 := fun h ↦ h0s (h ▸ Finset.mem_insert_self j s)
    have h0s' : (0 : Fin N) ∉ s := fun h ↦ h0s (Finset.mem_insert_of_mem h)
    rw [Finset.sum_insert hj] at hsum_le
    have hsum_s : lam 0 + ∑ i ∈ s, lam i ≤ κ := by linarith [hlam_nonneg j]
    obtain ⟨ih_le, ih_eq⟩ := ih h0s' hsum_s
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    set a := lam 0 + ∑ i ∈ s, lam i
    have ha_nonneg : 0 ≤ a := add_nonneg (hlam_nonneg 0) (Finset.sum_nonneg fun i _ ↦ hlam_nonneg i)
    rcases eq_or_lt_of_le (hlam_nonneg j) with hj_zero | hj_pos
    · have hrev_j : queueRevenue M j (lam j) = 0 := by rw [← hj_zero]; simp
      have hadd_j : lam 0 + (lam j + ∑ i ∈ s, lam i) = a := by dsimp [a]; linarith [hj_zero]
      refine ⟨by rw [hrev_j, zero_add, hadd_j]; exact ih_le, fun heq i hi ↦ ?_⟩
      rw [hrev_j, zero_add, hadd_j] at heq
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hj_zero.symm
      · exact ih_eq heq i his
    · have hstrict : queueRevenue M j (lam j) < queueRevenue M 0 (a + lam j) - queueRevenue M 0 a :=
        hmr j hj0 a ⟨ha_nonneg, hsum_s⟩ (lam j) ⟨hj_pos, by dsimp [a]; linarith [hsum_le]⟩
      have hadd_j : lam 0 + (lam j + ∑ i ∈ s, lam i) = a + lam j := by dsimp [a]; ring
      exact ⟨by rw [hadd_j]; linarith, fun heq ↦ by rw [hadd_j] at heq; linarith⟩

/-- Under relative pricing $(p_1, \dots, p_N)$, for any $\kappa \in (0, \underline{\kappa}]$ on
which queue $1$'s marginal revenue dominates every other queue's revenue, allocating all capacity
to queue $1$ ($\boldsymbol{\lambda}^* = (\kappa, 0, \dots, 0)$, $\mathcal{S} = \{1\}$) yields a
capacity-feasible relative-price equilibrium and uniquely maximizes total revenue among all
capacity-feasible allocations. -/
theorem relative_price_revenue_max_allocates_to_queue_one (M : ParallelQueueMarket N) [NeZero N]
    (hpos : ∀ i : Fin N, 0 < equilibriumPrice M i 0)
    {κ_bar : ℝ}
    (hanti : ∀ i : Fin N, StrictAntiOn (equilibriumPrice M i) (Set.Icc 0 κ_bar))
    (hpos_bar : 0 < equilibriumPrice M 0 κ_bar)
    (hmono_bar : StrictMonoOn (queueRevenue M 0) (Set.Icc 0 κ_bar))
    {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 κ_bar)
    (hmr : ∀ i : Fin N, i ≠ 0 → ∀ a ∈ Set.Icc 0 κ, ∀ x ∈ Set.Ioc 0 (κ - a),
      queueRevenue M i x < queueRevenue M 0 (a + x) - queueRevenue M 0 a) :
    let p_rel : Fin N → ℝ :=
      fun i ↦ if i = 0 then equilibriumPrice M 0 κ else equilibriumPrice M i 0
    let lam_star := singleQueueOneAlloc N κ
    IsRelativePriceEqm M p_rel lam_star ∧
    IsCapacityFeasible κ lam_star ∧
    servedQueues lam_star = {0} ∧
    ∀ lam : Fin N → ℝ, IsCapacityFeasible κ lam →
      totalRevenue M lam ≤ totalRevenue M lam_star ∧
      (totalRevenue M lam = totalRevenue M lam_star ↔ lam = lam_star) := by
  intro p_rel lam_star
  have hp0_pos : 0 < equilibriumPrice M 0 κ :=
    lt_of_lt_of_le hpos_bar (equilibriumPrice_le_of_mem_Ioc (hanti 0) hκ)
  rw [isRelativePriceEqm_iff]
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, isCapacityFeasible_singleQueueOneAlloc hκ.1.le,
    servedQueues_singleQueueOneAlloc hκ.1, ?_⟩
  · dsimp [p_rel]; split_ifs with hi; exacts [hp0_pos.le, (hpos i).le]
  · rw [isLocalEqmDemand_iff]
    by_cases hi : i = 0
    · subst hi; exact Or.inl ⟨hκ.1, by simp [lam_star, p_rel]⟩
    · exact Or.inr ⟨singleQueueOneAlloc_of_ne_zero N κ hi, by simp [p_rel, hi]⟩
  · intro lam hfeas
    obtain ⟨hlam_nonneg, hlam_sum⟩ := (isCapacityFeasible_iff _ _).mp hfeas
    have hsplit : totalDemand lam = lam 0 + ∑ i ∈ Finset.univ.erase 0, lam i := by
      rw [totalDemand_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    have hq_split := congrArg (queueRevenue M 0) hsplit
    obtain ⟨hrest_le, hrest_eq⟩ := sum_queueRevenue_le_marginal_gain M hmr hlam_nonneg
      (Finset.univ.erase 0) (Finset.notMem_erase 0 Finset.univ) (hsplit ▸ hlam_sum)
    have hrev_split : totalRevenue M lam =
        queueRevenue M 0 (lam 0) + ∑ i ∈ Finset.univ.erase 0, queueRevenue M i (lam i) := by
      rw [totalRevenue_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    have hmono_le : queueRevenue M 0 (totalDemand lam) ≤ queueRevenue M 0 κ := by
      rcases eq_or_lt_of_le hlam_sum with heq | hlt
      · rw [heq]
      · exact (hmono_bar ⟨totalDemand_nonneg hlam_nonneg, le_trans hlam_sum hκ.2⟩
          ⟨hκ.1.le, hκ.2⟩ hlt).le
    have hrev_le : totalRevenue M lam ≤ totalRevenue M lam_star := by
      rw [totalRevenue_singleQueueOneAlloc]; linarith [hq_split]
    refine ⟨hrev_le, ⟨fun heq_rev ↦ ?_, fun h ↦ by rw [h]⟩⟩
    rw [totalRevenue_singleQueueOneAlloc] at heq_rev
    have hrest_zero := hrest_eq (by linarith [hq_split])
    exact (queueOne_revenue_max_of_inactive_rest M hmono_bar hκ hlam_nonneg hlam_sum
      (fun i hi ↦ hrest_zero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))).2.mp
      (heq_rev.trans (totalRevenue_singleQueueOneAlloc M κ).symm)

/-- Mean-value-theorem verification that if queue $1$'s net revenue has derivative `dr` within
$[0, \kappa]$ strictly above $p_i(0)$ and $p_i$ is strictly decreasing on $[0, \kappa]$, then
queue $1$'s marginal revenue dominates queue $i$'s revenue on $[0, \kappa]$. -/
theorem marginalRevenueDominance_of_hasDerivAt (M : ParallelQueueMarket N) [NeZero N]
    {κ : ℝ}
    (hanti : ∀ i : Fin N, StrictAntiOn (equilibriumPrice M i) (Set.Icc 0 κ))
    {dr : ℝ → ℝ}
    (hdr : ∀ x ∈ Set.Icc 0 κ, HasDerivWithinAt (queueRevenue M 0) (dr x) (Set.Icc 0 κ) x)
    (hdom : ∀ i : Fin N, i ≠ 0 → ∀ x ∈ Set.Icc 0 κ, equilibriumPrice M i 0 < dr x) :
    ∀ i : Fin N, i ≠ 0 → ∀ a ∈ Set.Icc 0 κ, ∀ x ∈ Set.Ioc 0 (κ - a),
      queueRevenue M i x < queueRevenue M 0 (a + x) - queueRevenue M 0 a := by
  intro i hi a ha x hx
  have hsub : Set.Icc a (a + x) ⊆ Set.Icc 0 κ :=
    fun y hy ↦ ⟨le_trans ha.1 hy.1, le_trans hy.2 (by linarith [hx.2])⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (queueRevenue M 0) dr (by linarith [hx.1])
    (fun y hy ↦ (hdr y (hsub hy)).continuousWithinAt.mono hsub)
    (fun y hy ↦ (hdr y (hsub (Set.Ioo_subset_Icc_self hy))).hasDerivAt
      (Icc_mem_nhds (by linarith [ha.1, hy.1]) (by linarith [hx.2, hy.2])))
  have hdiff : queueRevenue M 0 (a + x) - queueRevenue M 0 a = dr c * x := by
    rw [hslope, add_sub_cancel_left, div_mul_cancel₀ _ (ne_of_gt hx.1)]
  have hrev_i : queueRevenue M i x ≤ equilibriumPrice M i 0 * x := by
    rw [queueRevenue_apply, mul_comm]
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 κ := ⟨le_rfl, le_trans ha.1 ha.2⟩
    have hx_mem : x ∈ Set.Icc 0 κ := ⟨hx.1.le, by linarith [ha.1, hx.2]⟩
    exact mul_le_mul_of_nonneg_right (hanti i h0_mem hx_mem hx.1).le hx.1.le
  linarith [mul_lt_mul_of_pos_right (hdom i hi c (hsub (Set.Ioo_subset_Icc_self hc))) hx.1]

/-- Unified Proposition 1 (`FCW_25.tex`, Section 4.1): for every capacity $\kappa \in (0,
\underline{\kappa}]$, both the revenue-maximizing uniform price and (under marginal-revenue
dominance) the revenue-maximizing relative prices are capacity-feasible equilibria allocating
all capacity to queue $1$ ($\mathcal{S} = \{1\}$) and uniquely maximizing equilibrium revenue. -/
theorem proposition_one_revenue_max_exclusion (M : ParallelQueueMarket N) [NeZero N]
    (hpos : ∀ i : Fin N, 0 < equilibriumPrice M i 0)
    {κ_bar : ℝ}
    (hanti : ∀ i : Fin N, StrictAntiOn (equilibriumPrice M i) (Set.Icc 0 κ_bar))
    (hpos_bar : 0 < equilibriumPrice M 0 κ_bar)
    (hord_bar : ∀ i : Fin N, i ≠ 0 → equilibriumPrice M i 0 < equilibriumPrice M 0 κ_bar)
    (hmono_bar : StrictMonoOn (queueRevenue M 0) (Set.Icc 0 κ_bar))
    {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 κ_bar)
    (hmr : ∀ i : Fin N, i ≠ 0 → ∀ a ∈ Set.Icc 0 κ, ∀ x ∈ Set.Ioc 0 (κ - a),
      queueRevenue M i x < queueRevenue M 0 (a + x) - queueRevenue M 0 a) :
    let lam_star := singleQueueOneAlloc N κ
    let p_rel : Fin N → ℝ :=
      fun i ↦ if i = 0 then equilibriumPrice M 0 κ else equilibriumPrice M i 0
    IsUniformPriceEqm M (equilibriumPrice M 0 κ) lam_star ∧
    IsRelativePriceEqm M p_rel lam_star ∧
    IsCapacityFeasible κ lam_star ∧
    servedQueues lam_star = {0} ∧
    (∀ (p : ℝ) (lam : Fin N → ℝ),
      IsUniformPriceEqm M p lam → IsCapacityFeasible κ lam →
        totalRevenue M lam ≤ totalRevenue M lam_star ∧
        (totalRevenue M lam = totalRevenue M lam_star ↔
          p = equilibriumPrice M 0 κ ∧ lam = lam_star)) ∧
    (∀ (p lam : Fin N → ℝ),
      IsRelativePriceEqm M p lam → IsCapacityFeasible κ lam →
        totalRevenue M lam ≤ totalRevenue M lam_star ∧
        (totalRevenue M lam = totalRevenue M lam_star ↔ lam = lam_star)) := by
  intro lam_star p_rel
  obtain ⟨hunif_eqm, hfeas, hserv, hunif⟩ :=
    uniform_price_revenue_max_allocates_to_queue_one M hanti hpos_bar hord_bar hmono_bar hκ
  obtain ⟨hrel_eqm, _, _, hrel⟩ :=
    relative_price_revenue_max_allocates_to_queue_one M hpos hanti hpos_bar hmono_bar hκ hmr
  exact ⟨hunif_eqm, hrel_eqm, hfeas, hserv, hunif, fun p lam _ hfeas' ↦ hrel lam hfeas'⟩

/-- Unconditional existence form of Proposition 1 (`FCW_25.tex`, Section 4.1): when queue $1$'s
marginal value and delay functions have right-derivatives on $[0, \delta_0)$ continuous from the
right at $0$, each inverse demand function $p_i$ is strictly decreasing on $[0, \delta_0)$, and
$p_1(0) > p_i(0) > 0$ for all $i \ne 1$, there exists a threshold capacity $\underline{\kappa} > 0$
below which both uniform and relative revenue-maximizing pricing yield capacity-feasible equilibria
allocating all capacity to queue $1$ ($\mathcal{S} = \{1\}$). -/
theorem exists_proposition_one_threshold_of_hasDerivAt (M : ParallelQueueMarket N) [NeZero N]
    (hpos : ∀ i : Fin N, 0 < equilibriumPrice M i 0)
    (hord : ∀ i : Fin N, i ≠ 0 → equilibriumPrice M i 0 < equilibriumPrice M 0 0)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hanti : ∀ i : Fin N, StrictAntiOn (equilibriumPrice M i) (Set.Ico 0 δ₀))
    {dV' dD dC : ℝ → ℝ}
    (hV' : ∀ x ∈ Set.Ico 0 δ₀, HasDerivWithinAt (M.marginalValue 0) (dV' x) (Set.Ico 0 δ₀) x)
    (hD : ∀ x ∈ Set.Ico 0 δ₀, HasDerivWithinAt (M.delayDiscount 0) (dD x) (Set.Ico 0 δ₀) x)
    (hC : ∀ x ∈ Set.Ico 0 δ₀, HasDerivWithinAt (M.delayCost 0) (dC x) (Set.Ico 0 δ₀) x)
    (hdV' : ContinuousWithinAt dV' (Set.Ico 0 δ₀) 0)
    (hdD : ContinuousWithinAt dD (Set.Ico 0 δ₀) 0)
    (hdC : ContinuousWithinAt dC (Set.Ico 0 δ₀) 0) :
    ∃ κ_bar > 0, ∀ κ ∈ Set.Ioc 0 κ_bar,
      let lam_star := singleQueueOneAlloc N κ
      let p_rel : Fin N → ℝ :=
        fun i ↦ if i = 0 then equilibriumPrice M 0 κ else equilibriumPrice M i 0
      IsUniformPriceEqm M (equilibriumPrice M 0 κ) lam_star ∧
      IsRelativePriceEqm M p_rel lam_star ∧
      IsCapacityFeasible κ lam_star ∧
      servedQueues lam_star = {0} ∧
      (∀ (p : ℝ) (lam : Fin N → ℝ),
        IsUniformPriceEqm M p lam → IsCapacityFeasible κ lam →
          totalRevenue M lam ≤ totalRevenue M lam_star ∧
          (totalRevenue M lam = totalRevenue M lam_star ↔
            p = equilibriumPrice M 0 κ ∧ lam = lam_star)) ∧
      (∀ (p lam : Fin N → ℝ),
        IsRelativePriceEqm M p lam → IsCapacityFeasible κ lam →
          totalRevenue M lam ≤ totalRevenue M lam_star ∧
          (totalRevenue M lam = totalRevenue M lam_star ↔ lam = lam_star)) := by
  let S : Finset (Fin N) := Finset.univ.erase 0
  let m : ℝ := if hS : S.Nonempty then S.sup' hS (fun i ↦ equilibriumPrice M i 0) else 0
  have hm_lt : m < equilibriumPrice M 0 0 := by
    dsimp [m]
    split_ifs with hS
    · rw [Finset.sup'_lt_iff]; exact fun i hi ↦ hord i (Finset.mem_erase.mp hi).1
    · exact hpos 0
  have hm_ge : ∀ i : Fin N, i ≠ 0 → equilibriumPrice M i 0 ≤ m := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hS : S.Nonempty := ⟨i, hiS⟩
    dsimp [m]; split_ifs; exact Finset.le_sup' (fun j ↦ equilibriumPrice M j 0) hiS
  let b : ℝ := max 0 m
  have hb_lt : b < equilibriumPrice M 0 0 := max_lt (hpos 0) hm_lt
  let dr : ℝ → ℝ := fun x ↦
    equilibriumPrice M 0 x +
      x * (dV' x * M.delayDiscount 0 x + M.marginalValue 0 x * dD x - dC x)
  have hdr_deriv :
      ∀ x ∈ Set.Ico 0 δ₀, HasDerivWithinAt (queueRevenue M 0) (dr x) (Set.Ico 0 δ₀) x :=
    fun x hx ↦ hasDerivWithinAt_queueRevenue M 0 (hV' x hx) (hD x hx) (hC x hx)
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 δ₀ := ⟨le_rfl, hδ₀⟩
  have hcp : ContinuousWithinAt (equilibriumPrice M 0) (Set.Ico 0 δ₀) 0 := by
    rw [equilibriumPrice_fn]
    exact ((hV' 0 h0_mem).continuousWithinAt.mul (hD 0 h0_mem).continuousWithinAt).sub
      (hC 0 h0_mem).continuousWithinAt
  have hcdr : ContinuousWithinAt dr (Set.Ico 0 δ₀) 0 :=
    hcp.add (continuousWithinAt_id.mul
      (((hdV'.mul (hD 0 h0_mem).continuousWithinAt).add
        ((hV' 0 h0_mem).continuousWithinAt.mul hdD)).sub hdC))
  have hdr0 : dr 0 = equilibriumPrice M 0 0 := by simp [dr]
  obtain ⟨δ₁, hδ₁, hball_p⟩ :=
    Metric.continuousWithinAt_iff.mp hcp ((equilibriumPrice M 0 0 - b) / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hball_dr⟩ :=
    Metric.continuousWithinAt_iff.mp hcdr ((dr 0 - b) / 2) (by linarith)
  set κ_bar := min (δ₀ / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hκ_pos : 0 < κ_bar := lt_min (half_pos hδ₀) (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have hsub : Set.Icc 0 κ_bar ⊆ Set.Ico 0 δ₀ := fun x hx ↦
    ⟨hx.1, lt_of_le_of_lt hx.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))⟩
  have hb_lt_p : b < equilibriumPrice M 0 κ_bar := by
    have hclose := hball_p (hsub ⟨hκ_pos.le, le_rfl⟩) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hκ_pos]
      exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₁))
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hdr_gt_b : ∀ x ∈ Set.Icc 0 κ_bar, b < dr x := by
    intro x hx
    have hclose := hball_dr (hsub hx) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact lt_of_le_of_lt hx.2
        (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hδ₂)))
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hmono_bar : StrictMonoOn (queueRevenue M 0) (Set.Icc 0 κ_bar) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := dr) (convex_Icc 0 κ_bar)
      (fun x hx ↦ (hdr_deriv x (hsub hx)).continuousWithinAt.mono hsub)
      (fun x hx ↦ (hdr_deriv x (hsub (interior_subset hx))).mono
        (Set.Subset.trans interior_subset hsub))
      (fun x hx ↦ lt_of_le_of_lt (le_max_left 0 m) (hdr_gt_b x (interior_subset hx)))
  have hanti_bar : ∀ i : Fin N, StrictAntiOn (equilibriumPrice M i) (Set.Icc 0 κ_bar) :=
    fun i ↦ (hanti i).mono hsub
  refine ⟨κ_bar, hκ_pos, fun κ hκ ↦ ?_⟩
  have hsub_κ : Set.Icc 0 κ ⊆ Set.Icc 0 κ_bar := Set.Icc_subset_Icc_right hκ.2
  have hmr := marginalRevenueDominance_of_hasDerivAt M
    (fun i ↦ (hanti_bar i).mono hsub_κ)
    (fun x hx ↦ (hdr_deriv x (hsub (hsub_κ hx))).mono (Set.Subset.trans hsub_κ hsub))
    (fun i hi x hx ↦ lt_of_le_of_lt (le_trans (hm_ge i hi) (le_max_right 0 m))
      (hdr_gt_b x (hsub_κ hx)))
  exact proposition_one_revenue_max_exclusion M hpos hanti_bar
    (lt_of_le_of_lt (le_max_left 0 m) hb_lt_p)
    (fun i hi ↦ lt_of_le_of_lt (le_trans (hm_ge i hi) (le_max_right 0 m)) hb_lt_p)
    hmono_bar hκ hmr

end Papers.arxiv_2410_09555
