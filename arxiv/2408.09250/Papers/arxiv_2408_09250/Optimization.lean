module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Takumi Noro, and Koki Ho,
   "Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain",
   arXiv:2408.09250 (v1), https://arxiv.org/abs/2408.09250 (AAS 24-165, 2024).
   Original paper copyright (c) 2024 Seungyeop Han, Takumi Noro, and Koki Ho, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_09250.MarkovCore
import Papers.arxiv_2408_09250.Preliminaries
public import Papers.arxiv_2408_09250.DirectStationary

/-!
# Simple Optimization of Direct Resupply Strategy (`arxiv-2408.09250`)

This module formalizes Section 5.3 (*Simple Optimization of Direct Resupply Strategy*) of
Seungyeop Han, Takumi Noro, and Koki Ho, *Analysis and Design of Satellite Constellation Spare
Strategy Using Markov Chain* (`arXiv:2408.09250v1`,
`AAStemplatev2_0_6.tex`, lines 703–761) under standard Lean axioms:

1. **Cost modeling (Section 5.3.1, lines 705–724)**:
   * `directBuildCost`: average spare satellite manufacturing cost per unit time
     $c_{\mathrm{build}} = (1 / T_{\mathrm{cycle}}^{\mathrm{dr}}) N_{\mathrm{planes}}
     p_{\mathrm{build}} q$.
   * `directLaunchCost`: average launch cost per unit time $c_{\mathrm{launch}}$ with full-payload
     discount factor $1 - \gamma$ when $q = q_{\max}$, together with case lemmas
     `directLaunchCost_of_lt`, `directLaunchCost_of_eq`, and discount bound
     `directLaunchCost_full_le`.
   * `directHoldingCost`: average spare holding cost per unit time $c_{\mathrm{holding}}$ above the
     nominal constellation size $N_{\mathrm{sat}}$, equivalent to the indexed sum
     `directHoldingCost_eq_sum_Icc` over
     $k \in \{N_{\mathrm{sat}} + 1, \dots, \bar N_{\mathrm{sat}}\}$ and bounded above by
     $N_{\mathrm{planes}} p_{\mathrm{holding}} \bar N_{\mathrm{sat}}$ (`directHoldingCost_le`).
   * `directTotalCost`: total expected spare strategy cost per unit time
     $c_{\mathrm{total}} = c_{\mathrm{build}} + c_{\mathrm{launch}} + c_{\mathrm{holding}}$
     evaluated at `directCycleDuration` and `directPi`, together with nonnegativity
     (`directTotalCost_nonneg`).
2. **Constraint modeling and design optimization (Section 5.3.2, lines 726–761)**:
   * `IsDirectFeasible`: feasibility predicate encoding $P(X < N_{\mathrm{sat}}) \le \xi$,
     $1 \le q \le q_{\max}$, and $N_{\mathrm{sat}} \le r$.
   * `isDirectFeasible_of_one_le_xi` and `exists_isDirectFeasible_nondegenerate`: feasibility
     whenever $1 \le \xi$ and explicit non-degenerate witness on the Table 1 / Table 3 dimensions
     $N_{\mathrm{sat}} = 40$, $q = 4$, $r = 42$, $q_{\max} = 6$.
   * `directCycleSteps_lower_bound`, `directCycleDuration_lower_bound`, and
     `directHoldingCost_ge_of_drift`: exact stock-balance cycle lower bound
     $q \le N_{\mathrm{sat}} \lambda_{\mathrm{sat}} (T^{\mathrm{np}} + T^{\mathrm{wp}})$ and linear
     holding-cost coercivity in $r$ under the non-backlog drift condition
     $N_{\mathrm{sat}} \lambda_{\mathrm{sat}} T^{\mathrm{wp}} < q$.
   * `exists_direct_optimal_design_on_box`: existence of an optimal feasible direct-resupply design
     $(q^*, r^*)$ minimizing `directTotalCost` over any bounded feasible design box $r \le R_{\max}$
     (Section 5.3.3 search box).
   * `exists_direct_optimal_design`: global existence of an optimal feasible direct-resupply design
     $(q^*, r^*)$ over the unbounded Section 5.3.2 feasible set ($N_{\mathrm{sat}} \le r$) under
     positive constellation size and holding cost ($0 < N_{\mathrm{planes}}$,
     $0 < p_{\mathrm{holding}}$) and the non-backlog cycle-drift condition.

## Source correspondence

* `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`), Section 5.3
  (lines 703–761): cost modeling (`directBuildCost`, `directLaunchCost`, `directHoldingCost`,
  `directTotalCost`, lines 705–724), constraint modeling (`IsDirectFeasible`, lines 726–738),
  and constrained design optimization (`exists_isDirectFeasible_nondegenerate`,
  `exists_direct_optimal_design_on_box`, `exists_direct_optimal_design`, lines 740–761).

-/

public section

open Finset ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2408_09250

/-! ### 1. Cost Modeling (Section 5.3.1) -/

section CostModeling

/-- Average spare satellite manufacturing cost per unit time
$c_{\mathrm{build}} = \frac{1}{T_{\mathrm{cycle}}^{\mathrm{dr}}} N_{\mathrm{planes}}
p_{\mathrm{build}} q$. -/
noncomputable def directBuildCost (N_planes q : ℕ) (p_build T_cycle : ℝ) : ℝ :=
  (1 / T_cycle) * (N_planes : ℝ) * p_build * (q : ℝ)

/-- Definitional formula for `directBuildCost`. -/
theorem directBuildCost_def :
    directBuildCost = fun (N_planes q : ℕ) (p_build T_cycle : ℝ) ↦
      (1 / T_cycle) * (N_planes : ℝ) * p_build * (q : ℝ) := by
  ext N_planes q p_build T_cycle
  simp [directBuildCost]

/-- Evaluation formula for `directBuildCost`. -/
@[simp, grind =]
theorem directBuildCost_apply (N_planes q : ℕ) (p_build T_cycle : ℝ) :
    directBuildCost N_planes q p_build T_cycle =
      (1 / T_cycle) * (N_planes : ℝ) * p_build * (q : ℝ) := by
  simp [directBuildCost]

/-- Nonnegativity of `directBuildCost` when `0 ≤ p_build` and `0 ≤ T_cycle`. -/
theorem directBuildCost_nonneg (N_planes q : ℕ) {p_build T_cycle : ℝ}
    (hp : 0 ≤ p_build) (hT : 0 ≤ T_cycle) :
    0 ≤ directBuildCost N_planes q p_build T_cycle := by
  rw [directBuildCost_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hT) (Nat.cast_nonneg _)) hp)
    (Nat.cast_nonneg _)

/-- Average launch cost per unit time $c_{\mathrm{launch}}$, applying the full-payload discount
factor $1 - \gamma$ when $q = q_{\max}$. -/
noncomputable def directLaunchCost (N_planes q q_max : ℕ) (p_launch gamma T_cycle : ℝ) : ℝ :=
  if q = q_max then
    ((1 - gamma) / T_cycle) * (N_planes : ℝ) * p_launch * (q_max : ℝ)
  else
    (1 / T_cycle) * (N_planes : ℝ) * p_launch * (q : ℝ)

/-- Definitional formula for `directLaunchCost`. -/
theorem directLaunchCost_def :
    directLaunchCost = fun (N_planes q q_max : ℕ) (p_launch gamma T_cycle : ℝ) ↦
      if q = q_max then
        ((1 - gamma) / T_cycle) * (N_planes : ℝ) * p_launch * (q_max : ℝ)
      else
        (1 / T_cycle) * (N_planes : ℝ) * p_launch * (q : ℝ) := by
  ext N_planes q q_max p_launch gamma T_cycle
  simp [directLaunchCost]

/-- Evaluation formula for `directLaunchCost`. -/
@[simp, grind =]
theorem directLaunchCost_apply (N_planes q q_max : ℕ) (p_launch gamma T_cycle : ℝ) :
    directLaunchCost N_planes q q_max p_launch gamma T_cycle =
      if q = q_max then
        ((1 - gamma) / T_cycle) * (N_planes : ℝ) * p_launch * (q_max : ℝ)
      else
        (1 / T_cycle) * (N_planes : ℝ) * p_launch * (q : ℝ) := by
  simp [directLaunchCost]

/-- Launch cost formula in the partial-payload regime `q < q_max`. -/
theorem directLaunchCost_of_lt (N_planes : ℕ) {q q_max : ℕ} (hq : q < q_max)
    (p_launch gamma T_cycle : ℝ) :
    directLaunchCost N_planes q q_max p_launch gamma T_cycle =
      (1 / T_cycle) * (N_planes : ℝ) * p_launch * (q : ℝ) := by
  simp [directLaunchCost_apply, hq.ne]

/-- Launch cost formula in the full-payload regime `q = q_max`. -/
theorem directLaunchCost_of_eq (N_planes : ℕ) {q q_max : ℕ} (hq : q = q_max)
    (p_launch gamma T_cycle : ℝ) :
    directLaunchCost N_planes q q_max p_launch gamma T_cycle =
      ((1 - gamma) / T_cycle) * (N_planes : ℝ) * p_launch * (q_max : ℝ) := by
  simp [directLaunchCost_apply, hq]

/-- Nonnegativity of `directLaunchCost` when `0 ≤ p_launch`, `gamma ≤ 1`, and `0 ≤ T_cycle`. -/
theorem directLaunchCost_nonneg (N_planes q q_max : ℕ) {p_launch gamma T_cycle : ℝ}
    (hp : 0 ≤ p_launch) (hgamma : gamma ≤ 1) (hT : 0 ≤ T_cycle) :
    0 ≤ directLaunchCost N_planes q q_max p_launch gamma T_cycle := by
  rw [directLaunchCost_apply]
  split_ifs
  · exact mul_nonneg
      (mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hgamma) hT) (Nat.cast_nonneg _)) hp)
      (Nat.cast_nonneg _)
  · exact mul_nonneg
      (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hT) (Nat.cast_nonneg _)) hp)
      (Nat.cast_nonneg _)

/-- Full-capacity launch discount bound: when `0 ≤ gamma`, `0 ≤ p_launch`, and `0 ≤ T_cycle`, the
full-payload launch cost at `q = q_max` does not exceed the undiscounted launch cost. -/
theorem directLaunchCost_full_le (N_planes q_max : ℕ) {p_launch gamma T_cycle : ℝ}
    (hp : 0 ≤ p_launch) (hgamma : 0 ≤ gamma) (hT : 0 ≤ T_cycle) :
    directLaunchCost N_planes q_max q_max p_launch gamma T_cycle ≤
      (1 / T_cycle) * (N_planes : ℝ) * p_launch * (q_max : ℝ) := by
  rw [directLaunchCost_of_eq N_planes rfl]
  have hdiv : (1 - gamma) / T_cycle ≤ 1 / T_cycle :=
    div_le_div_of_nonneg_right (sub_le_self 1 hgamma) hT
  have hfac : 0 ≤ (N_planes : ℝ) * p_launch * (q_max : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) (Nat.cast_nonneg _)
  calc
    ((1 - gamma) / T_cycle) * (N_planes : ℝ) * p_launch * (q_max : ℝ)
        = ((1 - gamma) / T_cycle) * ((N_planes : ℝ) * p_launch * (q_max : ℝ)) := by ring
    _ ≤ (1 / T_cycle) * ((N_planes : ℝ) * p_launch * (q_max : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv hfac
    _ = (1 / T_cycle) * (N_planes : ℝ) * p_launch * (q_max : ℝ) := by ring

/-- Average spare holding cost per unit time
$c_{\mathrm{holding}} = N_{\mathrm{planes}} \sum_{k=N_{\mathrm{sat}}+1}^{\bar N_{\mathrm{sat}}}
p_{\mathrm{holding}} k \pi_k^{\mathrm{dr}}$, expressed over the descending stock-level index
`Fin (N_bar + 1)`. -/
def directHoldingCost (N_planes N_sat N_bar : ℕ) (p_holding : ℝ)
    (pi_dr : Fin (N_bar + 1) → ℝ) : ℝ :=
  (N_planes : ℝ) *
    ∑ i : Fin (N_bar + 1),
      if N_sat + 1 ≤ stockLevel N_bar i then
        p_holding * (stockLevel N_bar i : ℝ) * pi_dr i
      else 0

/-- Definitional formula for `directHoldingCost`. -/
theorem directHoldingCost_def :
    directHoldingCost = fun (N_planes N_sat N_bar : ℕ) (p_holding : ℝ)
        (pi_dr : Fin (N_bar + 1) → ℝ) ↦
      (N_planes : ℝ) *
        ∑ i : Fin (N_bar + 1),
          if N_sat + 1 ≤ stockLevel N_bar i then
            p_holding * (stockLevel N_bar i : ℝ) * pi_dr i
          else 0 := by
  ext N_planes N_sat N_bar p_holding pi_dr
  simp [directHoldingCost]

/-- Evaluation formula for `directHoldingCost`. -/
@[simp, grind =]
theorem directHoldingCost_apply (N_planes N_sat N_bar : ℕ) (p_holding : ℝ)
    (pi_dr : Fin (N_bar + 1) → ℝ) :
    directHoldingCost N_planes N_sat N_bar p_holding pi_dr =
      (N_planes : ℝ) *
        ∑ i : Fin (N_bar + 1),
          if N_sat + 1 ≤ stockLevel N_bar i then
            p_holding * (stockLevel N_bar i : ℝ) * pi_dr i
          else 0 := by
  simp [directHoldingCost]

/-- Reindexing `directHoldingCost` by ascending stock levels $k \in [N_{\mathrm{sat}} + 1, \bar N]$
via `stockIdx`. -/
theorem directHoldingCost_eq_sum_Icc (N_planes N_sat N_bar : ℕ) (p_holding : ℝ)
    (pi_dr : Fin (N_bar + 1) → ℝ) :
    directHoldingCost N_planes N_sat N_bar p_holding pi_dr =
      (N_planes : ℝ) *
        ∑ k ∈ (Finset.Icc (N_sat + 1) N_bar).attach,
          p_holding * (k.1 : ℝ) *
            pi_dr (stockIdx N_bar ⟨k.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp k.2).2⟩) := by
  rw [directHoldingCost_apply]
  congr 1
  have hbij :
      (∑ i : Fin (N_bar + 1),
          if N_sat + 1 ≤ stockLevel N_bar i then
            p_holding * (stockLevel N_bar i : ℝ) * pi_dr i
          else 0) =
        ∑ k : Fin (N_bar + 1),
          if N_sat + 1 ≤ (k : ℕ) then
            p_holding * ((k : ℕ) : ℝ) * pi_dr (stockIdx N_bar k)
          else 0 := by
    refine (Fintype.sum_bijective (stockIdx N_bar) (stockIdx N_bar).bijective _ _ fun k ↦ ?_).symm
    rw [stockLevel_stockIdx]
  rw [hbij, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun k (hk : k ∈ Finset.univ.filter fun k : Fin (N_bar + 1) ↦ N_sat + 1 ≤ (k : ℕ)) ↦
      (⟨(k : ℕ), Finset.mem_Icc.mpr
        ⟨(Finset.mem_filter.mp hk).2, Nat.lt_succ_iff.mp k.isLt⟩⟩ :
        {k // k ∈ Finset.Icc (N_sat + 1) N_bar}))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (congrArg Subtype.val h))
    (fun ⟨m, hm⟩ _ ↦ by
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
      refine ⟨⟨m, Nat.lt_succ_of_le hm₂⟩, ?_, Subtype.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₁⟩)
    (fun _ _ ↦ rfl)

/-- Nonnegativity of `directHoldingCost` when `0 ≤ p_holding` and `pi_dr` is entrywise
nonnegative. -/
theorem directHoldingCost_nonneg (N_planes N_sat N_bar : ℕ) {p_holding : ℝ}
    {pi_dr : Fin (N_bar + 1) → ℝ} (hp : 0 ≤ p_holding) (hpi : ∀ i, 0 ≤ pi_dr i) :
    0 ≤ directHoldingCost N_planes N_sat N_bar p_holding pi_dr := by
  rw [directHoldingCost_apply]
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · exact mul_nonneg (mul_nonneg hp (Nat.cast_nonneg _)) (hpi i)
  · exact le_rfl

/-- Upper bound `directHoldingCost ≤ N_planes * p_holding * N_bar` for any probability
distribution `pi_dr` when `0 ≤ p_holding`. -/
theorem directHoldingCost_le (N_planes N_sat N_bar : ℕ) {p_holding : ℝ}
    {pi_dr : Fin (N_bar + 1) → ℝ} (hp : 0 ≤ p_holding) (hpi : ProbabilityTheory.IsProbDist pi_dr) :
    directHoldingCost N_planes N_sat N_bar p_holding pi_dr ≤
      (N_planes : ℝ) * p_holding * (N_bar : ℝ) := by
  rw [directHoldingCost_apply]
  have hsum :
      (∑ i : Fin (N_bar + 1),
          if N_sat + 1 ≤ stockLevel N_bar i then
            p_holding * (stockLevel N_bar i : ℝ) * pi_dr i
          else 0) ≤
        p_holding * (N_bar : ℝ) := by
    calc
      (∑ i : Fin (N_bar + 1),
          if N_sat + 1 ≤ stockLevel N_bar i then
            p_holding * (stockLevel N_bar i : ℝ) * pi_dr i
          else 0)
          ≤ ∑ i : Fin (N_bar + 1), p_holding * (N_bar : ℝ) * pi_dr i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs
            · have hlev : (stockLevel N_bar i : ℝ) ≤ (N_bar : ℝ) :=
                Nat.cast_le.mpr (Nat.lt_succ_iff.mp (stockLevel_lt_succ N_bar i))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlev hp) (hpi.nonneg i)
            · exact mul_nonneg (mul_nonneg hp (Nat.cast_nonneg _)) (hpi.nonneg i)
      _ = p_holding * (N_bar : ℝ) * ∑ i : Fin (N_bar + 1), pi_dr i := by
            rw [← Finset.mul_sum]
      _ = p_holding * (N_bar : ℝ) := by
            rw [hpi.sum_eq_one, mul_one]
  calc
    (N_planes : ℝ) *
        (∑ i : Fin (N_bar + 1),
          if N_sat + 1 ≤ stockLevel N_bar i then
            p_holding * (stockLevel N_bar i : ℝ) * pi_dr i
          else 0)
        ≤ (N_planes : ℝ) * (p_holding * (N_bar : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = (N_planes : ℝ) * p_holding * (N_bar : ℝ) := by ring

/-- Total expected spare strategy cost per unit time
$c_{\mathrm{total}} = c_{\mathrm{build}} + c_{\mathrm{launch}} + c_{\mathrm{holding}}$
evaluated at the direct-resupply cycle period $T_{\mathrm{cycle}}^{\mathrm{dr}}$ and stationary
distribution $\pi^{\mathrm{dr}}$. -/
noncomputable def directTotalCost (N_planes N_sat q r q_max m : ℕ)
    (p_build p_launch p_holding gamma lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) : ℝ :=
  let T_cycle := directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let pi_dr := directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  directBuildCost N_planes q p_build T_cycle +
    directLaunchCost N_planes q q_max p_launch gamma T_cycle +
    directHoldingCost N_planes N_sat (q + r) p_holding pi_dr

/-- Definitional formula for `directTotalCost`. -/
theorem directTotalCost_def (N_planes N_sat q r q_max m : ℕ)
    (p_build p_launch p_holding gamma lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directTotalCost N_planes N_sat q r q_max m p_build p_launch p_holding gamma lam mu_LV T_mc
      hN hlam hmu hT =
      directBuildCost N_planes q p_build
          (directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
        directLaunchCost N_planes q q_max p_launch gamma
          (directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
        directHoldingCost N_planes N_sat (q + r) p_holding
          (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) := by
  simp [directTotalCost]

/-- Evaluation formula for `directTotalCost`. -/
@[simp, grind =]
theorem directTotalCost_apply (N_planes N_sat q r q_max m : ℕ)
    (p_build p_launch p_holding gamma lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    directTotalCost N_planes N_sat q r q_max m p_build p_launch p_holding gamma lam mu_LV T_mc
      hN hlam hmu hT =
      directBuildCost N_planes q p_build
          (directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
        directLaunchCost N_planes q q_max p_launch gamma
          (directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
        directHoldingCost N_planes N_sat (q + r) p_holding
          (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) := by
  simp [directTotalCost]

/-- Nonnegativity of `directTotalCost` under nonnegative unit prices and discount factor
`gamma ≤ 1`. -/
theorem directTotalCost_nonneg (N_planes N_sat q r q_max m : ℕ)
    {p_build p_launch p_holding gamma lam mu_LV T_mc : ℝ}
    (hp_build : 0 ≤ p_build) (hp_launch : 0 ≤ p_launch) (hp_holding : 0 ≤ p_holding)
    (hgamma : gamma ≤ 1)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    0 ≤ directTotalCost N_planes N_sat q r q_max m
      p_build p_launch p_holding gamma lam mu_LV T_mc hN hlam hmu hT := by
  have hTcyc : 0 ≤ directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT :=
    (directCycleDuration_pos q r N_sat m lam mu_LV T_mc hN hlam hmu hT).le
  have hpi : ProbabilityTheory.IsProbDist
      (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) :=
    isProbDist_directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  rw [directTotalCost_apply]
  exact add_nonneg
    (add_nonneg
      (directBuildCost_nonneg N_planes q hp_build hTcyc)
      (directLaunchCost_nonneg N_planes q q_max hp_launch hgamma hTcyc))
    (directHoldingCost_nonneg N_planes N_sat (q + r) hp_holding hpi.nonneg)

end CostModeling

/-! ### 2. Constraint Modeling and Constrained Design Optimization (Section 5.3.2) -/

section DesignOptimization

/-- Feasibility predicate for a direct resupply design `(q, r)` under reliability threshold `xi`,
launch capacity `q_max`, and minimum reorder threshold `N_sat ≤ r`. -/
def IsDirectFeasible (N_sat q r q_max m : ℕ) (xi lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) : Prop :=
  1 ≤ q ∧ q ≤ q_max ∧ N_sat ≤ r ∧
    stockBelowProb (q + r) (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) N_sat ≤ xi

/-- Definitional formula for `IsDirectFeasible`. -/
theorem isDirectFeasible_def (N_sat q r q_max m : ℕ) (xi lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    IsDirectFeasible N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT =
      (1 ≤ q ∧ q ≤ q_max ∧ N_sat ≤ r ∧
        stockBelowProb (q + r) (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) N_sat ≤
          xi) := by
  ext
  simp [IsDirectFeasible]

/-- Logical equivalence for `IsDirectFeasible`. -/
@[simp, grind =]
theorem isDirectFeasible_iff (N_sat q r q_max m : ℕ) (xi lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    IsDirectFeasible N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT ↔
      1 ≤ q ∧ q ≤ q_max ∧ N_sat ≤ r ∧
        stockBelowProb (q + r) (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) N_sat ≤ xi := by
  simp [IsDirectFeasible]

/-- Any design satisfying the integer box bounds `1 ≤ q ≤ q_max` and `N_sat ≤ r` is feasible
whenever `1 ≤ xi`, since `P(X < N_sat) ≤ 1`. -/
theorem isDirectFeasible_of_one_le_xi (N_sat q r q_max m : ℕ) {xi lam mu_LV T_mc : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ q_max) (hr : N_sat ≤ r) (hxi : 1 ≤ xi)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    IsDirectFeasible N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT := by
  rw [isDirectFeasible_iff]
  refine ⟨hq1, hq2, hr, ?_⟩
  exact (stockBelowProb_le_one (q + r)
    (isProbDist_directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) N_sat).trans hxi

/-- Relaxing the allowable under-nominal probability threshold `xi₁ ≤ xi₂` preserves
feasibility. -/
theorem isDirectFeasible_mono_xi (N_sat q r q_max m : ℕ) {xi₁ xi₂ lam mu_LV T_mc : ℝ}
    (hxi : xi₁ ≤ xi₂)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc)
    (hfeas : IsDirectFeasible N_sat q r q_max m xi₁ lam mu_LV T_mc hN hlam hmu hT) :
    IsDirectFeasible N_sat q r q_max m xi₂ lam mu_LV T_mc hN hlam hmu hT := by
  rw [isDirectFeasible_iff] at hfeas ⊢
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.trans hxi⟩

/-- Non-vacuity of `IsDirectFeasible` on the Table 1 / Table 3 constellation dimensions
(`N_sat = 40`, `q = 4`, `r = 42`, `q_max = 6`, `m = 30`, `T_mc = 1`, `mu_LV = 1 / 60`,
`lam = 1 / 3650`, `xi = 1`). -/
theorem exists_isDirectFeasible_nondegenerate :
    ∃ (q r m : ℕ) (xi lam mu_LV T_mc : ℝ)
      (hN : 1 ≤ (40 : ℕ)) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc),
      q = 4 ∧ r = 42 ∧
        IsDirectFeasible 40 q r 6 m xi lam mu_LV T_mc hN hlam hmu hT := by
  refine ⟨4, 42, 30, 1, 1 / 3650, 1 / 60, 1,
    by omega, by norm_num, by norm_num, by norm_num, rfl, rfl, ?_⟩
  exact isDirectFeasible_of_one_le_xi 40 4 42 6 30
    (by omega) (by omega) (by omega) le_rfl (by omega) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def stockMoment (N : ℕ) (v : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin (N + 1), (stockLevel N i : ℝ) * v i

private lemma stockMoment_add (N : ℕ) (u v : Fin (N + 1) → ℝ) :
    stockMoment N (u + v) = stockMoment N u + stockMoment N v := by
  simp only [stockMoment, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma hasSum_mul_failureProb (N_sat : ℕ) (lam : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * failureProb N_sat lam k n) (failureRate N_sat lam n) := by
  let μ := failureRate N_sat lam n
  have h1 := (hasSum_failureProb N_sat lam n).mul_left μ
  rw [mul_one] at h1
  have hshift :
      (fun k : ℕ ↦ μ * failureProb N_sat lam k n) =
        fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * failureProb N_sat lam (k + 1) n := by
    funext k
    simp only [failureProb_apply, μ]
    have hk_fac : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast [Nat.factorial_succ]
    field_simp [hk_fac, hk1]
    ring
  rw [hshift] at h1
  have h0 : (0 : ℝ) = ∑ k ∈ Finset.range 1, (k : ℝ) * failureProb N_sat lam k n := by simp
  have hsum : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * failureProb N_sat lam (k + 1) n)
      (μ - ∑ k ∈ Finset.range 1, (k : ℝ) * failureProb N_sat lam k n) := by
    rwa [← h0, sub_zero]
  exact (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ (k : ℝ) * failureProb N_sat lam k n)).mp hsum

private lemma expected_failure_step_le (N_sat : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    ((min n N_sat : ℕ) : ℝ) *
        (1 - ∑ k ∈ Finset.range (min n N_sat), failureProb N_sat lam k n) +
      ∑ k ∈ Finset.range (min n N_sat), (k : ℝ) * failureProb N_sat lam k n ≤
      (N_sat : ℝ) * lam := by
  let M : ℕ := min n N_sat
  have htail :
      HasSum (fun k : ℕ ↦ failureProb N_sat lam (k + M) n)
        (1 - ∑ k ∈ Finset.range M, failureProb N_sat lam k n) :=
    (hasSum_nat_add_iff' M).mpr (hasSum_failureProb N_sat lam n)
  have htail_mul :
      HasSum (fun k : ℕ ↦ (M : ℝ) * failureProb N_sat lam (k + M) n)
        ((M : ℝ) * (1 - ∑ k ∈ Finset.range M, failureProb N_sat lam k n)) :=
    htail.mul_left (M : ℝ)
  have hmean_tail :
      HasSum (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) * failureProb N_sat lam (k + M) n)
        (failureRate N_sat lam n -
          ∑ k ∈ Finset.range M, (k : ℝ) * failureProb N_sat lam k n) :=
    (hasSum_nat_add_iff' M).mpr (hasSum_mul_failureProb N_sat lam n)
  have hle_term :
      ∀ k : ℕ, (M : ℝ) * failureProb N_sat lam (k + M) n ≤
        ((k + M : ℕ) : ℝ) * failureProb N_sat lam (k + M) n := fun k ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left M k)
      (failureProb_nonneg hlam N_sat (k + M) n)
  have hle_sum :
      (M : ℝ) * (1 - ∑ k ∈ Finset.range M, failureProb N_sat lam k n) ≤
        failureRate N_sat lam n - ∑ k ∈ Finset.range M, (k : ℝ) * failureProb N_sat lam k n := by
    rw [← htail_mul.tsum_eq, ← hmean_tail.tsum_eq]
    exact htail_mul.summable.tsum_le_tsum hle_term hmean_tail.summable
  have hrate : failureRate N_sat lam n ≤ (N_sat : ℝ) * lam := by
    rw [failureRate_apply]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right n N_sat) hlam
  linarith

private lemma stockMoment_failureMatrix_col_ge (N_bar N_sat : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (j : Fin (N_bar + 1)) :
    (stockLevel N_bar j : ℝ) - (N_sat : ℝ) * lam ≤
      ∑ i : Fin (N_bar + 1),
        (stockLevel N_bar i : ℝ) * failureMatrix N_bar N_sat lam i j := by
  let n : ℕ := (Fin.rev j : ℕ)
  let M : ℕ := min n N_sat
  let b : ℕ := n - M
  have hn_le : n ≤ N_bar := Nat.le_of_lt_succ (Fin.isLt (Fin.rev j))
  let g1 : ℕ → ℝ := fun x ↦
    if x = b then (b : ℝ) * (1 - ∑ k ∈ Finset.range M, failureProb N_sat lam k n) else 0
  let g2 : ℕ → ℝ := fun x ↦
    if b < x ∧ x ≤ n then (x : ℝ) * failureProb N_sat lam (n - x) n else 0
  have hrev :
      ∑ i : Fin (N_bar + 1), (stockLevel N_bar i : ℝ) * failureMatrix N_bar N_sat lam i j =
        ∑ x : Fin (N_bar + 1), (g1 (x : ℕ) + g2 (x : ℕ)) := by
    refine Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ fun i ↦ ?_
    dsimp only [g1, g2, n, M, b]
    rw [stockLevel_def, failureMatrix_apply]
    by_cases h1 : (Fin.rev i : ℕ) = (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat
    · have h2 : ¬ ((Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) ∧
          (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)) := by omega
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero, h1]
    · by_cases h2 : (Fin.rev j : ℕ) - min (Fin.rev j : ℕ) N_sat < (Fin.rev i : ℕ) ∧
          (Fin.rev i : ℕ) ≤ (Fin.rev j : ℕ)
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, zero_add]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2,
          mul_zero, add_zero]
  rw [hrev, Fin.sum_univ_eq_sum_range (fun x ↦ g1 x + g2 x) (N_bar + 1), Finset.sum_add_distrib]
  have hsum1 : ∑ x ∈ Finset.range (N_bar + 1), g1 x =
      (b : ℝ) * (1 - ∑ k ∈ Finset.range M, failureProb N_sat lam k n) := by
    simp only [g1, Finset.sum_ite_eq', Finset.mem_range]
    exact ite_eq_left (by omega)
  have hsum2 : ∑ x ∈ Finset.range (N_bar + 1), g2 x =
      ∑ k ∈ Finset.range M, ((n - k : ℕ) : ℝ) * failureProb N_sat lam k n := by
    have hfilt : (Finset.range (N_bar + 1)).filter (fun x ↦ b < x ∧ x ≤ n) = Finset.Ioc b n := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
    rw [Finset.sum_congr rfl (fun x _ ↦ rfl), Finset.sum_ite, Finset.sum_const_zero, add_zero,
      hfilt]
    refine Finset.sum_bij (fun x _ ↦ n - x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_Ioc] at hx
      rw [Finset.mem_range]
      have hM_le : M ≤ n := min_le_left n N_sat
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_Ioc] at hx₁ hx₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      have hM_le : M ≤ n := min_le_left n N_sat
      exact ⟨n - k, Finset.mem_Ioc.mpr ⟨by omega, Nat.sub_le _ _⟩, by omega⟩
    · intro x hx
      rw [Finset.mem_Ioc] at hx
      rw [show n - (n - x) = x by omega]
  have hb_cast : (b : ℝ) = (n : ℝ) - (M : ℝ) := by
    have hM_le : M ≤ n := min_le_left n N_sat
    dsimp [b]
    rw [Nat.cast_sub hM_le]
  have hcast2 :
      ∑ k ∈ Finset.range M, ((n - k : ℕ) : ℝ) * failureProb N_sat lam k n =
        (n : ℝ) * ∑ k ∈ Finset.range M, failureProb N_sat lam k n -
          ∑ k ∈ Finset.range M, (k : ℝ) * failureProb N_sat lam k n := by
    have hterm : ∀ k ∈ Finset.range M,
        ((n - k : ℕ) : ℝ) * failureProb N_sat lam k n =
          (n : ℝ) * failureProb N_sat lam k n - (k : ℝ) * failureProb N_sat lam k n := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_le : k ≤ n := hk.le.trans (min_le_left n N_sat)
      rw [Nat.cast_sub hk_le, sub_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum1, hsum2, hb_cast, hcast2]
  have hexp := expected_failure_step_le N_sat hlam n
  have hn_eq : (stockLevel N_bar j : ℝ) = (n : ℝ) := by rw [stockLevel_def]
  linarith

private lemma stockMoment_failureMatrix_mulVec_ge (N_bar N_sat : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    {p : Fin (N_bar + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) :
    stockMoment N_bar p - (N_sat : ℝ) * lam * ∑ j : Fin (N_bar + 1), p j ≤
      stockMoment N_bar (failureMatrix N_bar N_sat lam *ᵥ p) := by
  have hswap :
      stockMoment N_bar (failureMatrix N_bar N_sat lam *ᵥ p) =
        ∑ j : Fin (N_bar + 1),
          (∑ i : Fin (N_bar + 1), (stockLevel N_bar i : ℝ) * failureMatrix N_bar N_sat lam i j) *
            p j := by
    simp only [stockMoment, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap]
  have hterm :
      ∀ j : Fin (N_bar + 1),
        ((stockLevel N_bar j : ℝ) - (N_sat : ℝ) * lam) * p j ≤
          (∑ i : Fin (N_bar + 1),
            (stockLevel N_bar i : ℝ) * failureMatrix N_bar N_sat lam i j) * p j := fun j ↦
    mul_le_mul_of_nonneg_right (stockMoment_failureMatrix_col_ge N_bar N_sat hlam j) (hp j)
  have hsum :
      ∑ j : Fin (N_bar + 1), ((stockLevel N_bar j : ℝ) - (N_sat : ℝ) * lam) * p j ≤
        ∑ j : Fin (N_bar + 1),
          (∑ i : Fin (N_bar + 1),
            (stockLevel N_bar i : ℝ) * failureMatrix N_bar N_sat lam i j) * p j :=
    Finset.sum_le_sum fun j _ ↦ hterm j
  have hlhs :
      ∑ j : Fin (N_bar + 1), ((stockLevel N_bar j : ℝ) - (N_sat : ℝ) * lam) * p j =
        stockMoment N_bar p - (N_sat : ℝ) * lam * ∑ j : Fin (N_bar + 1), p j := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, stockMoment]
  linarith

private lemma stockMoment_replenishMatrix_mulVec (q r : ℕ) {p : Fin (q + r + 1) → ℝ}
    (hp_supp : ∀ j : Fin (q + r + 1), r < stockLevel (q + r) j → p j = 0) :
    stockMoment (q + r) (replenishMatrix q r *ᵥ p) =
      stockMoment (q + r) p + (q : ℝ) * ∑ j : Fin (q + r + 1), p j := by
  have hswap :
      stockMoment (q + r) (replenishMatrix q r *ᵥ p) =
        ∑ j : Fin (q + r + 1),
          (∑ i : Fin (q + r + 1), (stockLevel (q + r) i : ℝ) * replenishMatrix q r i j) * p j := by
    simp only [stockMoment, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap]
  have hterm :
      ∀ j : Fin (q + r + 1),
        (∑ i : Fin (q + r + 1), (stockLevel (q + r) i : ℝ) * replenishMatrix q r i j) * p j =
          ((stockLevel (q + r) j : ℝ) + (q : ℝ)) * p j := by
    intro j
    by_cases hj : r < stockLevel (q + r) j
    · rw [hp_supp j hj, mul_zero, mul_zero]
    · have hj_le : stockLevel (q + r) j ≤ r := not_lt.mp hj
      have hj_ge : q ≤ (j : ℕ) := by
        have hsub := stockLevel_eq_sub (q + r) j
        omega
      let i₀ : Fin (q + r + 1) := ⟨(j : ℕ) - q, by omega⟩
      have hi₀_sum :
          ∑ i : Fin (q + r + 1), (stockLevel (q + r) i : ℝ) * replenishMatrix q r i j =
            (stockLevel (q + r) i₀ : ℝ) := by
        rw [Finset.sum_eq_single i₀]
        · have hPq : replenishMatrix q r i₀ j = 1 := by
            rw [replenishMatrix_apply]
            have hcond : q ≤ (j : ℕ) ∧ (i₀ : ℕ) + q = (j : ℕ) := ⟨hj_ge, by dsimp [i₀]; omega⟩
            exact ite_eq_left (Or.inr hcond)
          rw [hPq, mul_one]
        · intro i _ hi_ne
          have hPq : replenishMatrix q r i j = 0 := by
            rw [replenishMatrix_apply]
            refine ite_eq_right fun h ↦ ?_
            rcases h with ⟨hlt, _⟩ | ⟨_, heq⟩
            · omega
            · exact hi_ne (Fin.ext (by dsimp [i₀]; omega))
          rw [hPq, mul_zero]
        · intro hi₀_mem; exact (hi₀_mem (Finset.mem_univ i₀)).elim
      have hi₀_stock : (stockLevel (q + r) i₀ : ℝ) = (stockLevel (q + r) j : ℝ) + (q : ℝ) := by
        have h1 := stockLevel_eq_sub (q + r) i₀
        have h2 := stockLevel_eq_sub (q + r) j
        have hi₀_val : (i₀ : ℕ) = (j : ℕ) - q := rfl
        rw [h1, hi₀_val, h2]
        exact_mod_cast (by omega : q + r - ((j : ℕ) - q) = q + r - (j : ℕ) + q)
      rw [hi₀_sum, hi₀_stock]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, stockMoment]

private lemma failureMatrix_mulVec_supp (N_bar N_sat r : ℕ) (lam : ℝ)
    {v : Fin (N_bar + 1) → ℝ}
    (hv : ∀ j : Fin (N_bar + 1), r < stockLevel N_bar j → v j = 0) :
    ∀ i : Fin (N_bar + 1), r < stockLevel N_bar i →
      (failureMatrix N_bar N_sat lam *ᵥ v) i = 0 := by
  intro i hi
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : r < stockLevel N_bar j
  · rw [hv j hj, mul_zero]
  · have hj_lt : (Fin.rev j : ℕ) < (Fin.rev i : ℕ) := by
      rw [← stockLevel_def, ← stockLevel_def]
      omega
    rw [failureMatrix_apply_gt N_sat lam hj_lt, zero_mul]

private lemma failureMatrix_pow_mulVec_supp (N_bar N_sat r : ℕ) (lam : ℝ)
    {v : Fin (N_bar + 1) → ℝ}
    (hv : ∀ j : Fin (N_bar + 1), r < stockLevel N_bar j → v j = 0) :
    ∀ (k : ℕ) (i : Fin (N_bar + 1)), r < stockLevel N_bar i →
      (failureMatrix N_bar N_sat lam ^ k *ᵥ v) i = 0 := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [pow_zero, Matrix.one_mulVec]
    exact hv i hi
  | succ m ih =>
    intro i hi
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact failureMatrix_mulVec_supp N_bar N_sat r lam (ih) i hi

/-- Exact cycle stock-balance lower bound in Markov steps: across a stationary cycle of the
direct resupply `(r, q)` chain, the expected failure loss per cycle is at most `N_sat * lam *
(T_np + T_wp)`, yielding `q ≤ N_sat * lam * (T_np + T_wp)`. -/
theorem directCycleSteps_lower_bound (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    (q : ℝ) ≤
      (N_sat : ℝ) * lam *
        (directNonReorderDuration q r N_sat lam
            (directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT) +
          directWaitDuration q r N_sat m lam mu_LV T_mc
            (directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT)) := by
  let pi_q := directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let pi_r := directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let P_f := failureMatrix (q + r) N_sat lam
  let P_q := replenishMatrix q r
  let C_pos := stateDivPos (q + r) r
  let C_neg := stateDivNeg (q + r) r
  let u_np := directNonReorderUnnorm q r N_sat lam pi_q
  let u_wp := directWaitUnnorm q r N_sat m lam mu_LV T_mc pi_r
  let T_np := directNonReorderDuration q r N_sat lam pi_q
  let T_wp := directWaitDuration q r N_sat m lam mu_LV T_mc pi_r
  let c : ℝ := Real.exp (-(mu_LV * T_mc))
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hmu hT))
  have hpiq := isProbDist_directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hpir := isProbDist_directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hPf := failureMatrix_mem_colStochastic (q + r) N_sat hlam.le
  let w_np : Fin (q + r + 1) → ℝ := (1 - P_f * C_pos)⁻¹ *ᵥ pi_q
  have hu_np_def : u_np = C_pos *ᵥ w_np := directNonReorderUnnorm_def q r N_sat lam pi_q
  have hpir_eq_neg : pi_r = C_neg *ᵥ w_np := by
    dsimp only [pi_r]
    rw [← directQToR_mulVec_directPiQ q r N_sat m hN hlam hmu hT,
      directQToRTransition_def]
    rw [Matrix.mulVec_mulVec]
  have hsum_np : u_np + pi_r = w_np := by
    rw [hu_np_def, hpir_eq_neg, ← Matrix.add_mulVec,
      show C_pos + C_neg = (1 : Matrix (Fin (q + r + 1)) (Fin (q + r + 1)) ℝ) from
        stateDivPos_add_stateDivNeg (q + r) r,
      Matrix.one_mulVec]
  have hinv_np : (1 - P_f * C_pos) *ᵥ w_np = pi_q := by
    have hdet : IsUnit (1 - P_f * C_pos).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_one_sub_failure_mul_stateDivPos q r N_sat hlam hN)
    dsimp only [w_np]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hbal_np : u_np + pi_r = pi_q + P_f *ᵥ u_np := by
    have h1 : w_np - P_f *ᵥ u_np = pi_q := by
      rw [← hinv_np, Matrix.sub_mulVec, Matrix.one_mulVec, hu_np_def, Matrix.mulVec_mulVec]
    rw [hsum_np]
    exact eq_add_of_sub_eq h1
  have hu_np_nn : ∀ i, 0 ≤ u_np i :=
    directNonReorderUnnorm_nonneg q r N_sat hlam hN hpiq.nonneg
  have hnp_ineq :
      stockMoment (q + r) pi_q - stockMoment (q + r) pi_r ≤ (N_sat : ℝ) * lam * T_np := by
    have hm1 : stockMoment (q + r) (u_np + pi_r) = stockMoment (q + r) (pi_q + P_f *ᵥ u_np) :=
      congrArg (stockMoment (q + r)) hbal_np
    rw [stockMoment_add, stockMoment_add] at hm1
    have hfail := stockMoment_failureMatrix_mulVec_ge (q + r) N_sat hlam.le hu_np_nn
    have hTnp_def : T_np = ∑ i : Fin (q + r + 1), u_np i := by
      dsimp only [T_np, u_np]
      exact directNonReorderDuration_def q r N_sat lam pi_q
    rw [← hTnp_def] at hfail
    linarith
  let R : Matrix (Fin (q + r + 1)) (Fin (q + r + 1)) ℝ := (1 - c • P_f)⁻¹
  let z : Fin (q + r + 1) → ℝ := (1 - c) • ((P_f ^ (m + 1) * R) *ᵥ pi_r)
  have hpiq_eq_z : pi_q = P_q *ᵥ z := by
    dsimp only [pi_q, P_q]
    rw [← directRToQ_mulVec_directPiR q r N_sat m hN hlam hmu hT,
      directRToQTransition_def]
    dsimp only [z, c, P_f, R]
    rw [Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  have hdet_R : IsUnit (1 - c • P_f).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_colStochastic hPf hc0 hc1)
  have hR_mul : (1 - c • P_f) * R = 1 := Matrix.mul_nonsing_inv _ hdet_R
  have hMat_id :
      (1 - P_f) * (∑ k ∈ Finset.range (m + 1), P_f ^ k + c • (P_f ^ (m + 1) * R)) =
        1 - (1 - c) • (P_f ^ (m + 1) * R) := by
    have hgeom : (1 - P_f) * ∑ k ∈ Finset.range (m + 1), P_f ^ k = 1 - P_f ^ (m + 1) := by
      rw [Matrix.mul_sum]
      have hterm : ∀ k ∈ Finset.range (m + 1), (1 - P_f) * P_f ^ k = P_f ^ k - P_f ^ (k + 1) := by
        intro k _
        rw [sub_mul, one_mul, pow_succ']
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun k ↦ P_f ^ k) (m + 1), pow_zero]
    have hcomm : (1 - P_f) * P_f ^ (m + 1) = P_f ^ (m + 1) * (1 - P_f) := by
      have h1 : Commute P_f (P_f ^ (m + 1)) := Commute.pow_right rfl (m + 1)
      have h2 : Commute (1 - P_f) (P_f ^ (m + 1)) := (Commute.one_left _).sub_left h1
      exact h2.eq
    have hsmul_sub : c • (1 - P_f) = (1 - c • P_f) - (1 - c) • (1 : Matrix _ _ ℝ) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    calc (1 - P_f) * (∑ k ∈ Finset.range (m + 1), P_f ^ k + c • (P_f ^ (m + 1) * R))
        = (1 - P_f) * ∑ k ∈ Finset.range (m + 1), P_f ^ k +
            ((1 - P_f) * P_f ^ (m + 1)) * (c • R) := by
          rw [Matrix.mul_add, mul_smul_comm, ← Matrix.mul_assoc, ← mul_smul_comm]
      _ = (1 - P_f ^ (m + 1)) + P_f ^ (m + 1) * ((c • (1 - P_f)) * R) := by
          rw [hgeom, hcomm, Matrix.mul_assoc, mul_smul_comm, ← smul_mul_assoc]
      _ = (1 - P_f ^ (m + 1)) +
            P_f ^ (m + 1) * (((1 - c • P_f) - (1 - c) • (1 : Matrix _ _ ℝ)) * R) := by
          rw [hsmul_sub]
      _ = (1 - P_f ^ (m + 1)) + P_f ^ (m + 1) * (1 - (1 - c) • R) := by
          rw [sub_mul, hR_mul, smul_mul_assoc, one_mul]
      _ = 1 - (1 - c) • (P_f ^ (m + 1) * R) := by
          rw [Matrix.mul_sub, mul_one, mul_smul_comm]
          abel
  have hbal_wp : u_wp + z = pi_r + P_f *ᵥ u_wp := by
    have h1 : (1 - P_f) *ᵥ u_wp = (1 - (1 - c) • (P_f ^ (m + 1) * R)) *ᵥ pi_r := by
      have hu_wp_def :
          u_wp = (∑ k ∈ Finset.range (m + 1), P_f ^ k + c • (P_f ^ (m + 1) * R)) *ᵥ pi_r :=
        directWaitUnnorm_def q r N_sat m lam mu_LV T_mc pi_r
      rw [hu_wp_def, Matrix.mulVec_mulVec, hMat_id]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec] at h1
    funext i
    have h1i := congr_fun h1 i
    simp only [Pi.add_apply, Pi.sub_apply] at h1i ⊢
    dsimp only [z] at h1i ⊢
    linarith
  have hu_wp_nn : ∀ i, 0 ≤ u_wp i :=
    directWaitUnnorm_nonneg q r N_sat m hlam.le hmu hT hpir.nonneg
  have hwp_ineq :
      stockMoment (q + r) pi_r - stockMoment (q + r) z ≤ (N_sat : ℝ) * lam * T_wp := by
    have hm2 : stockMoment (q + r) (u_wp + z) = stockMoment (q + r) (pi_r + P_f *ᵥ u_wp) :=
      congrArg (stockMoment (q + r)) hbal_wp
    rw [stockMoment_add, stockMoment_add] at hm2
    have hfail := stockMoment_failureMatrix_mulVec_ge (q + r) N_sat hlam.le hu_wp_nn
    have hTwp_def : T_wp = ∑ i : Fin (q + r + 1), u_wp i := by
      dsimp only [T_wp, u_wp]
      exact directWaitDuration_def q r N_sat m lam mu_LV T_mc pi_r
    rw [← hTwp_def] at hfail
    linarith
  have hpir_supp : ∀ j : Fin (q + r + 1), r < stockLevel (q + r) j → pi_r j = 0 := by
    intro j hj
    rw [hpir_eq_neg, stateDivNeg_mulVec_apply, ite_eq_right (not_le.mpr hj)]
  have hR_supp : ∀ i : Fin (q + r + 1), r < stockLevel (q + r) i → (R *ᵥ pi_r) i = 0 := by
    intro i hi
    have hs : HasSum (fun k : ℕ ↦ ((c • P_f) ^ k *ᵥ pi_r) i) ((R *ᵥ pi_r) i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact hasSum_sum fun r₀ _ ↦
        (hasSum_smul_pow_inv_one_sub_of_colStochastic hPf hc0 hc1 i r₀).mul_right (pi_r r₀)
    have hzero : ∀ k : ℕ, ((c • P_f) ^ k *ᵥ pi_r) i = 0 := fun k ↦ by
      rw [smul_pow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        failureMatrix_pow_mulVec_supp (q + r) N_sat r lam hpir_supp k i hi, mul_zero]
    have hs0 : HasSum (fun k : ℕ ↦ ((c • P_f) ^ k *ᵥ pi_r) i) 0 := by
      simp_rw [hzero]
      exact hasSum_zero
    exact hs.unique hs0
  have hz_supp : ∀ j : Fin (q + r + 1), r < stockLevel (q + r) j → z j = 0 := by
    intro j hj
    dsimp only [z]
    rw [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
      failureMatrix_pow_mulVec_supp (q + r) N_sat r lam hR_supp (m + 1) j hj, mul_zero]
  have hz_sum : ∑ j : Fin (q + r + 1), z j = 1 := by
    have hPq_sum :=
      Matrix.sum_mulVec_of_mem_colStochastic (x := z) (replenishMatrix_mem_colStochastic q r)
    rw [← hpiq_eq_z] at hPq_sum
    exact hPq_sum.symm.trans hpiq.sum_eq_one
  have hPq_moment :
      stockMoment (q + r) pi_q = stockMoment (q + r) z + (q : ℝ) := by
    rw [hpiq_eq_z, stockMoment_replenishMatrix_mulVec q r hz_supp, hz_sum, mul_one]
  linarith

/-- Cycle duration lower bound `(q : ℝ) * T_mc ≤ N_sat * lam * T_cycle` in time units. -/
theorem directCycleDuration_lower_bound (q r N_sat m : ℕ) {lam mu_LV T_mc : ℝ}
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    (q : ℝ) * T_mc ≤
      (N_sat : ℝ) * lam * directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT := by
  rw [directCycleDuration_def]
  have hsteps := directCycleSteps_lower_bound q r N_sat m hN hlam hmu hT
  nlinarith

/-- Linear holding-cost lower bound in `r` under the non-backlog cycle-drift condition
`N_sat * lam * T_wp < q` and `N_sat ≤ r`. -/
theorem directHoldingCost_ge_of_drift (N_planes N_sat q r m : ℕ)
    {p_holding lam mu_LV T_mc : ℝ} (hp_holding : 0 ≤ p_holding)
    (hq : 1 ≤ q) (hr : N_sat ≤ r) (hN : 1 ≤ N_sat)
    (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc) :
    (N_planes : ℝ) * p_holding *
        (1 - (N_sat : ℝ) * lam *
          ((m : ℝ) + (1 - Real.exp (-(mu_LV * T_mc)))⁻¹) / (q : ℝ)) * ((r : ℝ) + 1) ≤
      directHoldingCost N_planes N_sat (q + r) p_holding
        (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) := by
  let pi_q := directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let pi_r := directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  let T_np := directNonReorderDuration q r N_sat lam pi_q
  let T_wp := directWaitDuration q r N_sat m lam mu_LV T_mc pi_r
  let pi_np := directPiNP q r N_sat lam pi_q
  let pi_wp := directPiWP q r N_sat m lam mu_LV T_mc pi_r
  have hpiq := isProbDist_directPiQ q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hpir := isProbDist_directPiR q r N_sat m lam mu_LV T_mc hN hlam hmu hT
  have hpinp := isProbDist_directPiNP hq r N_sat m hN hlam hmu hT
  have hpiwp := isProbDist_directPiWP q r N_sat m hlam.le hmu hT hpir
  have hTnp_pos : 0 < T_np := directNonReorderDuration_pos hq r N_sat m hN hlam hmu hT
  have hTwp_pos : 0 < T_wp := directWaitDuration_pos q r N_sat m hlam.le hmu hT hpir
  have htot_pos : 0 < T_np + T_wp := by linarith
  have hTwp_eq : T_wp = (m : ℝ) + (1 - Real.exp (-(mu_LV * T_mc)))⁻¹ :=
    directWaitDuration_eq q r N_sat m hlam.le hmu hT hpir
  have hsteps := directCycleSteps_lower_bound q r N_sat m hN hlam hmu hT
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hwp_ratio :
      T_wp / (T_np + T_wp) ≤ (N_sat : ℝ) * lam * T_wp / (q : ℝ) := by
    rw [div_le_div_iff₀ htot_pos hq_pos]
    have hmul : (q : ℝ) * T_wp ≤ ((N_sat : ℝ) * lam * (T_np + T_wp)) * T_wp :=
      mul_le_mul_of_nonneg_right hsteps hTwp_pos.le
    linarith
  have hnp_ratio :
      1 - (N_sat : ℝ) * lam * T_wp / (q : ℝ) ≤ T_np / (T_np + T_wp) := by
    have hsplit : T_np / (T_np + T_wp) = 1 - T_wp / (T_np + T_wp) := by
      field_simp [htot_pos.ne']
      ring
    linarith
  have hpi_np_supp : ∀ i : Fin (q + r + 1), stockLevel (q + r) i ≤ r → pi_np i = 0 := by
    intro i hi
    dsimp only [pi_np]
    rw [directPiNP_apply, directNonReorderUnnorm_apply, stateDivPos_mulVec_apply,
      ite_eq_right (not_lt.mpr hi), mul_zero]
  have hsum_ineq :
      p_holding * ((r : ℝ) + 1) * (T_np / (T_np + T_wp)) ≤
        ∑ i : Fin (q + r + 1),
          if N_sat + 1 ≤ stockLevel (q + r) i then
            p_holding * (stockLevel (q + r) i : ℝ) *
              directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT i
          else 0 := by
    have htot_eq :
        p_holding * ((r : ℝ) + 1) * (T_np / (T_np + T_wp)) =
          ∑ i : Fin (q + r + 1),
            p_holding * ((r : ℝ) + 1) * ((T_np / (T_np + T_wp)) * pi_np i) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hpinp.sum_eq_one, mul_one]
    rw [htot_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpi_dr_nn := (isProbDist_directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT).nonneg i
    have hwp_nn : 0 ≤ (T_wp / (T_np + T_wp)) * pi_wp i :=
      mul_nonneg (div_nonneg hTwp_pos.le htot_pos.le) (hpiwp.nonneg i)
    by_cases hgt : r < stockLevel (q + r) i
    · rw [directPi_apply]
      have hN1 : N_sat + 1 ≤ stockLevel (q + r) i := by omega
      rw [ite_eq_left hN1]
      have hcoef : p_holding * ((r : ℝ) + 1) ≤ p_holding * (stockLevel (q + r) i : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hgt) hp_holding
      have hnp_nn : 0 ≤ (T_np / (T_np + T_wp)) * pi_np i :=
        mul_nonneg (div_nonneg hTnp_pos.le htot_pos.le) (hpinp.nonneg i)
      have hpi_le : (T_np / (T_np + T_wp)) * pi_np i ≤
          (T_np / (T_np + T_wp)) * pi_np i + (T_wp / (T_np + T_wp)) * pi_wp i :=
        le_add_of_nonneg_right hwp_nn
      calc p_holding * ((r : ℝ) + 1) * ((T_np / (T_np + T_wp)) * pi_np i)
          ≤ p_holding * (stockLevel (q + r) i : ℝ) * ((T_np / (T_np + T_wp)) * pi_np i) :=
            mul_le_mul_of_nonneg_right hcoef hnp_nn
        _ ≤ p_holding * (stockLevel (q + r) i : ℝ) *
              ((T_np / (T_np + T_wp)) * pi_np i + (T_wp / (T_np + T_wp)) * pi_wp i) :=
            mul_le_mul_of_nonneg_left hpi_le (mul_nonneg hp_holding (Nat.cast_nonneg _))
    · have hle : stockLevel (q + r) i ≤ r := not_lt.mp hgt
      rw [hpi_np_supp i hle, mul_zero, mul_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg hp_holding (Nat.cast_nonneg _)) hpi_dr_nn
      · exact le_rfl
  rw [directHoldingCost_apply, ← hTwp_eq]
  have houter := mul_le_mul_of_nonneg_left hsum_ineq (Nat.cast_nonneg N_planes)
  have hratio_prod :
      (N_planes : ℝ) * (p_holding * ((r : ℝ) + 1) * (1 - (N_sat : ℝ) * lam * T_wp / (q : ℝ))) ≤
        (N_planes : ℝ) * (p_holding * ((r : ℝ) + 1) * (T_np / (T_np + T_wp))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hnp_ratio (mul_nonneg hp_holding (by positivity)))
      (Nat.cast_nonneg N_planes)
  linarith

/-- Existence of a constrained optimal direct-resupply design `(q_opt, r_opt)` minimizing
`directTotalCost` over any bounded feasible design box `r ≤ R_max`, whenever at least one
feasible design with `r ≤ R_max` exists (Section 5.3.3 bounded search box). -/
theorem exists_direct_optimal_design_on_box (N_planes N_sat q_max R_max m : ℕ)
    (p_build p_launch p_holding gamma xi lam mu_LV T_mc : ℝ)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc)
    (hfeas : ∃ q r : ℕ, r ≤ R_max ∧
      IsDirectFeasible N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT) :
    ∃ q_opt r_opt : ℕ,
      r_opt ≤ R_max ∧
      IsDirectFeasible N_sat q_opt r_opt q_max m xi lam mu_LV T_mc hN hlam hmu hT ∧
      ∀ q r : ℕ, r ≤ R_max →
        IsDirectFeasible N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT →
        directTotalCost N_planes N_sat q_opt r_opt q_max m
            p_build p_launch p_holding gamma lam mu_LV T_mc hN hlam hmu hT ≤
          directTotalCost N_planes N_sat q r q_max m
            p_build p_launch p_holding gamma lam mu_LV T_mc hN hlam hmu hT := by
  classical
  let box : Finset (ℕ × ℕ) := Finset.Icc 1 q_max ×ˢ Finset.Icc N_sat R_max
  let feasSet : Finset (ℕ × ℕ) :=
    box.filter fun p ↦ IsDirectFeasible N_sat p.1 p.2 q_max m xi lam mu_LV T_mc hN hlam hmu hT
  have hmem_of : ∀ {q r : ℕ}, r ≤ R_max →
      IsDirectFeasible N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT →
      (q, r) ∈ feasSet := by
    intro q r hr_max hqr
    rw [isDirectFeasible_iff] at hqr
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hqr.1, hqr.2.1⟩
    · exact Finset.mem_Icc.mpr ⟨hqr.2.2.1, hr_max⟩
    · exact (isDirectFeasible_iff N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT).mpr hqr
  obtain ⟨q₀, r₀, hr₀_max, hfeas₀⟩ := hfeas
  have hne : feasSet.Nonempty := ⟨(q₀, r₀), hmem_of hr₀_max hfeas₀⟩
  obtain ⟨⟨q_opt, r_opt⟩, hopt_mem, hmin⟩ :=
    Finset.exists_min_image feasSet
      (fun p ↦ directTotalCost N_planes N_sat p.1 p.2 q_max m
        p_build p_launch p_holding gamma lam mu_LV T_mc hN hlam hmu hT)
      hne
  obtain ⟨hopt_box, hopt_feas⟩ := Finset.mem_filter.mp hopt_mem
  have hr_opt_max : r_opt ≤ R_max :=
    (Finset.mem_Icc.mp (Finset.mem_product.mp hopt_box).2).2
  exact ⟨q_opt, r_opt, hr_opt_max, hopt_feas, fun q r hr_max hqr ↦ hmin (q, r) (hmem_of hr_max hqr)⟩

/-- Global existence of a constrained optimal direct-resupply design `(q_opt, r_opt)` minimizing
`directTotalCost` over the full unbounded Section 5.3.2 feasible set (`1 ≤ q ≤ q_max`,
`N_sat ≤ r`, `P(X < N_sat) ≤ xi`), whenever `0 < N_planes`, `0 < p_holding`, `0 ≤ p_build`,
`0 ≤ p_launch`, `gamma ≤ 1`, every feasible design satisfies the non-backlog cycle-drift
condition `N_sat * lam * T_wp < q`, and at least one feasible design exists. -/
theorem exists_direct_optimal_design (N_planes N_sat q_max m : ℕ)
    (p_build p_launch p_holding gamma xi lam mu_LV T_mc : ℝ)
    (hplanes : 0 < N_planes) (hp_build : 0 ≤ p_build) (hp_launch : 0 ≤ p_launch)
    (hp_holding : 0 < p_holding) (hgamma : gamma ≤ 1)
    (hN : 1 ≤ N_sat) (hlam : 0 < lam) (hmu : 0 < mu_LV) (hT : 0 < T_mc)
    (hdrift : ∀ q r : ℕ,
      IsDirectFeasible N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT →
      (N_sat : ℝ) * lam * ((m : ℝ) + (1 - Real.exp (-(mu_LV * T_mc)))⁻¹) < (q : ℝ))
    (hfeas : ∃ q r : ℕ,
      IsDirectFeasible N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT) :
    ∃ q_opt r_opt : ℕ,
      IsDirectFeasible N_sat q_opt r_opt q_max m xi lam mu_LV T_mc hN hlam hmu hT ∧
      ∀ q r : ℕ,
        IsDirectFeasible N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT →
        directTotalCost N_planes N_sat q_opt r_opt q_max m
            p_build p_launch p_holding gamma lam mu_LV T_mc hN hlam hmu hT ≤
          directTotalCost N_planes N_sat q r q_max m
            p_build p_launch p_holding gamma lam mu_LV T_mc hN hlam hmu hT := by
  obtain ⟨q₀, r₀, hfeas₀⟩ := hfeas
  let T_wp0 : ℝ := (m : ℝ) + (1 - Real.exp (-(mu_LV * T_mc)))⁻¹
  let C₀ : ℝ := directTotalCost N_planes N_sat q₀ r₀ q_max m
    p_build p_launch p_holding gamma lam mu_LV T_mc hN hlam hmu hT
  let rate : ℕ → ℝ := fun q ↦
    (N_planes : ℝ) * p_holding * (1 - (N_sat : ℝ) * lam * T_wp0 / (q : ℝ))
  let bound : ℕ → ℕ := fun q ↦
    if 0 < rate q then Nat.ceil (C₀ / rate q) + 1 else 0
  let R_max : ℕ := max r₀ ((Finset.Icc 1 q_max).sup bound)
  obtain ⟨q_opt, r_opt, _, hopt_feas, hbox_min⟩ :=
    exists_direct_optimal_design_on_box N_planes N_sat q_max R_max m
      p_build p_launch p_holding gamma xi lam mu_LV T_mc hN hlam hmu hT
      ⟨q₀, r₀, le_max_left _ _, hfeas₀⟩
  have hopt_le_C₀ :
      directTotalCost N_planes N_sat q_opt r_opt q_max m
          p_build p_launch p_holding gamma lam mu_LV T_mc hN hlam hmu hT ≤ C₀ :=
    hbox_min q₀ r₀ (le_max_left _ _) hfeas₀
  refine ⟨q_opt, r_opt, hopt_feas, fun q r hqr ↦ ?_⟩
  by_cases hr_box : r ≤ R_max
  · exact hbox_min q r hr_box hqr
  · have hq_feas := (isDirectFeasible_iff N_sat q r q_max m xi lam mu_LV T_mc hN hlam hmu hT).mp hqr
    have hdrift_qr : (N_sat : ℝ) * lam * T_wp0 < (q : ℝ) := hdrift q r hqr
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_feas.1
    have hfrac_lt : (N_sat : ℝ) * lam * T_wp0 / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr hdrift_qr
    have hrate_pos : 0 < rate q :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hplanes) hp_holding) (sub_pos.mpr hfrac_lt)
    have hq_mem : q ∈ Finset.Icc 1 q_max := Finset.mem_Icc.mpr ⟨hq_feas.1, hq_feas.2.1⟩
    have hbound_le : bound q ≤ R_max :=
      (Finset.le_sup hq_mem).trans (le_max_right _ _)
    have hr_gt_bound : bound q < r := hbound_le.trans_lt (not_le.mp hr_box)
    have hr_gt_ceil : (Nat.ceil (C₀ / rate q) : ℝ) + 1 < (r : ℝ) + 1 := by
      have hb : bound q = Nat.ceil (C₀ / rate q) + 1 := by simp [bound, hrate_pos]
      rw [hb] at hr_gt_bound
      exact_mod_cast hr_gt_bound.trans (Nat.lt_succ_self r)
    have hC₀_lt : C₀ < rate q * ((r : ℝ) + 1) := by
      have hceil := Nat.le_ceil (C₀ / rate q)
      have hdiv : C₀ / rate q < (r : ℝ) + 1 := lt_of_le_of_lt (by linarith) hr_gt_ceil
      exact (div_lt_iff₀' hrate_pos).mp hdiv
    have hhold_ge :
        rate q * ((r : ℝ) + 1) ≤
          directHoldingCost N_planes N_sat (q + r) p_holding
            (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) :=
      directHoldingCost_ge_of_drift N_planes N_sat q r m hp_holding.le
        hq_feas.1 hq_feas.2.2.1 hN hlam hmu hT
    have hTcyc_nn :
        0 ≤ directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT :=
      (directCycleDuration_pos q r N_sat m lam mu_LV T_mc hN hlam hmu hT).le
    have hbuild_nn :
        0 ≤ directBuildCost N_planes q p_build
          (directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT) :=
      directBuildCost_nonneg N_planes q hp_build hTcyc_nn
    have hlaunch_nn :
        0 ≤ directLaunchCost N_planes q q_max p_launch gamma
          (directCycleDuration q r N_sat m lam mu_LV T_mc hN hlam hmu hT) :=
      directLaunchCost_nonneg N_planes q q_max hp_launch hgamma hTcyc_nn
    have htot_ge :
        directHoldingCost N_planes N_sat (q + r) p_holding
            (directPi q r N_sat m lam mu_LV T_mc hN hlam hmu hT) ≤
          directTotalCost N_planes N_sat q r q_max m
            p_build p_launch p_holding gamma lam mu_LV T_mc hN hlam hmu hT := by
      rw [directTotalCost_apply]
      linarith
    linarith

end DesignOptimization

end Papers.arxiv_2408_09250
