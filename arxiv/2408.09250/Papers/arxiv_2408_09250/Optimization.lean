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
public import Papers.arxiv_2408_09250.Preliminaries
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
   * `exists_direct_optimal_design`: existence of an optimal feasible direct-resupply design
     $(q^*, r^*)$ minimizing `directTotalCost` over any bounded feasible design box
     $r \le R_{\max}$.

## Source correspondence

* `AAStemplatev2_0_6.tex` (`arXiv:2408.09250v1`), Section 5.3
  (lines 703–761): cost modeling (`directBuildCost`, `directLaunchCost`, `directHoldingCost`,
  `directTotalCost`, lines 705–724), constraint modeling (`IsDirectFeasible`, lines 726–738),
  and constrained design optimization (`exists_isDirectFeasible_nondegenerate`,
  `exists_direct_optimal_design`, lines 740–761).

-/

public section

open Finset ProbabilityTheory
open scoped BigOperators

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

/-- Existence of a constrained optimal direct-resupply design `(q_opt, r_opt)` minimizing
`directTotalCost` over any bounded feasible design box `r ≤ R_max`, whenever at least one
feasible design with `r ≤ R_max` exists. -/
theorem exists_direct_optimal_design (N_planes N_sat q_max R_max m : ℕ)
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

end DesignOptimization

end Papers.arxiv_2408_09250
