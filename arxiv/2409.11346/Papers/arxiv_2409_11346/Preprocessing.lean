module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Brandstetter, Markus Sinnl,
   "Mixed-integer linear programming approaches for nested $p$-center problems with absolute and
   relative regret objectives", arXiv:2409.11346 (v1), https://arxiv.org/abs/2409.11346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.DiscreteCenter.CriticalSeparation
public import Papers.arxiv_2409_11346.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preprocessing Bounds, Starting Heuristics, and Branch-and-Cut Separation

Sections 3 and 4 algorithmic theory and comparison metrics of `arXiv:2409.11346v1`
(*Mixed-integer linear programming approaches for nested $p$-center problems with absolute and
relative regret objectives* by Christof Brandstetter and Markus Sinnl), formalized on canonical
`Optimization.DiscreteCenter` carriers under standard Lean axioms:

- **Single-period $p$-center lower bounds and sequential budget antitonicity**: Proposition 10
  (`periodPCenterOpt_le_serviceRadius_of_nested`, lifted valid cuts across all three single-period
  formulations, and `periodPCenterOpt_antitone`).
- **Preprocessing upper bounds**: residual-sum bound `ub1Bound` (Proposition 11), prefix-averaging
  bound `ub2Bound` (Proposition 12), naive incumbent-bound cut-off witness on `obs13Dist`
  (Observation 13, `obs13_naive_period_bound_cuts_off_all_optimal`), bidirectional strict
  incomparability (Proposition 14, `ub2Bound_lt_ub1Bound_of_zero_lb`,
  `ub1Bound_lt_ub2Bound_of_strict_drop`, `obs13_ub1Bound_ub2Bound_incomparable`), and horizon
  multiple bound (Proposition 15, `npCPAOptDistSum_le_horizon_mul_first`).
- **Starting heuristics with lexicographic bottleneck tie-breaking and primal heuristic**:
  `bottleneckCustomerCount`, backward greedy closing (`exists_backward_closing_greedy`), open-count
  pool greedy opening (`exists_top_count_initial_set`, `exists_pool_single_step_greedy`), forward
  greedy opening (`exists_forward_opening_greedy`), and cumulative LP-score primal heuristic
  (`exists_cumulLPScore_primal_heuristic`).
- **Branch-and-cut separation and `fixedCustomer` initialization**: `inducedCustomerDist`, greedy
  farthest-first customer subset initialization (`exists_farthest_first_customer_subset`), lazy
  integer cut exactness (`npca2_lazy_lifted_cut_iff`), and lifted critical-facility separation
  (`npca2_lifted_critical_separation`, `npca2_exists_lifted_critical_facility`).
- **Managerial comparison metrics**: `optimalityGap`, `relativeCostOfNesting`,
  `relativeFacilityIncrease`, nonnegativity, and vanishing facility increase on nested families.
-/

public section

namespace Papers.arxiv_2409_11346

open Optimization Optimization.DiscreteCenter

/-! ### Single-period $p$-center lower bounds and sequential budget antitonicity -/

/-- Every optimal n-$p$CPA solution is nested feasible. -/
theorem IsNPCPAOptimal.feasible {ι κ : Type*} {d : ι → κ → ℝ} {I : Finset ι} {hI : I.Nonempty}
    {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} {hp : ∀ h, 0 < p h} {hpJ : ∀ h, p h ≤ J.card}
    {S : Fin H → Finset κ} (hOpt : IsNPCPAOptimal d I hI J p hp hpJ S) :
    IsNestedPCenterFeasible J p S := by
  rw [isNPCPAOptimal_def] at hOpt
  exact hOpt.1

/-- For every nested feasible `S`, `periodPCenterOpt` lower-bounds `serviceRadius` at each `h`. -/
theorem periodPCenterOpt_le_serviceRadius_of_nested {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible J p S)
    (h : Fin H) : periodPCenterOpt d I hI J p hp hpJ h ≤
      serviceRadius d I hI (S h) ((hS.periodFeasible h).nonempty (hp h)) := by
  rw [periodPCenterOpt_def]
  exact pCenterOptVal_le_serviceRadius d hI (hp h) (hpJ h) (hS.periodFeasible h)

/-- Every periodwise feasible `(x, y, z)` classical solution has `periodPCenterOpt ≤ z`. -/
theorem periodPCenterOpt_le_of_classicPCenterFeasible {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (h : Fin H) {xh : ι → κ → ℝ} {yh : κ → ℝ}
    {zh : ℝ} (hFeas : IsClassicPCenterFeasible d (p h) xh yh zh) :
    periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h ≤ zh := by
  obtain ⟨hS, hRad⟩ := hFeas.serviceRadius_le (hp h)
  rw [periodPCenterOpt_def]
  rw [maxServiceRadius_def] at hRad
  exact le_trans (pCenterOptVal_le_serviceRadius d Finset.univ_nonempty (hp h) (hpJ h) hS) hRad

/-- Unconditional validity of the lifted classical cut at `lb = periodPCenterOpt`. -/
theorem classicPCenter_lifted_valid_periodPCenterOpt {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (h : Fin H) {xh : ι → κ → ℝ} {yh : κ → ℝ}
    {zh : ℝ} (hFeas : IsClassicPCenterFeasible d (p h) xh yh zh) (i : ι) :
    ∑ j : κ, max (periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h)
        (d i j) * xh i j ≤ zh := by
  rcases (isClassicPCenterFeasible_iff d (p h) xh yh zh).mp hFeas with ⟨_, hA, _, hP, hxB, _, _⟩
  exact classicPCenter_lift_of_le (hxB i) (hA i) (hP i)
    (periodPCenterOpt_le_of_classicPCenterFeasible hp hpJ h hFeas)

/-- Every periodwise feasible `(y, z)` projected solution has `periodPCenterOpt ≤ z`. -/
theorem periodPCenterOpt_le_of_projPCenterFeasible {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (h : Fin H) {yh : κ → ℝ} {zh : ℝ}
    (hFeas : IsProjPCenterFeasible d (p h) yh zh) :
    periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h ≤ zh := by
  obtain ⟨hS, hRad⟩ := hFeas.serviceRadius_le (hp h)
  rw [periodPCenterOpt_def]
  rw [maxServiceRadius_def] at hRad
  exact le_trans (pCenterOptVal_le_serviceRadius d Finset.univ_nonempty (hp h) (hpJ h) hS) hRad

/-- Unconditional validity of the lifted projected cut at `lb = periodPCenterOpt`. -/
theorem projPCenter_lifted_valid_periodPCenterOpt {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (h : Fin H) {yh : κ → ℝ} {zh : ℝ}
    (hFeas : IsProjPCenterFeasible d (p h) yh zh) (i : ι) (j : κ) :
    cutRhs (fun j' ↦ max
      (periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) (d i j'))
      yh j ≤ zh := by
  obtain ⟨hS, hRad⟩ := hFeas.serviceRadius_le (hp h)
  rcases (isProjPCenterFeasible_iff d (p h) yh zh).mp hFeas with ⟨_, _, hyBin, _⟩
  exact (forall_lifted_cutRhs_le_iff hyBin (hS.nonempty (hp h))).mpr
    ⟨periodPCenterOpt_le_of_projPCenterFeasible hp hpJ h hFeas, hRad⟩ i j

/-- Every periodwise feasible `(y, u, z)` Elloumi–Labbé–Pochet solution under `d ≥ 0` satisfies
`periodPCenterOpt ≤ z`. -/
theorem periodPCenterOpt_le_of_elloumiPCenterFeasible {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {d : ι → κ → ℝ} (hd : ∀ i j, 0 ≤ d i j) {H : ℕ} {p : Fin H → ℕ}
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (h : Fin H)
    {yh : κ → ℝ} {uh : Fin (distFinset d Finset.univ Finset.univ).card → ℝ} {zh : ℝ}
    (hFeas : IsElloumiPCenterFeasible d (p h) yh uh zh) :
    periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h ≤ zh := by
  obtain ⟨hS, hRad⟩ := hFeas.serviceRadius_le hd (hp h)
  rw [periodPCenterOpt_def]
  rw [maxServiceRadius_def] at hRad
  exact le_trans (pCenterOptVal_le_serviceRadius d Finset.univ_nonempty (hp h) (hpJ h) hS) hRad

/-- Every distance level `D_k ≤ periodPCenterOpt` has `uh k = 1` in any feasible periodwise
Elloumi–Labbé–Pochet solution `(yh, uh, zh)`. -/
theorem elloumiPCenter_u_eq_one_of_le_periodPCenterOpt {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ (Finset.univ : Finset κ).card) (h : Fin H) {yh : κ → ℝ}
    {uh : Fin (distFinset d Finset.univ Finset.univ).card → ℝ} {zh : ℝ}
    (hFeas : IsElloumiPCenterFeasible d (p h) yh uh zh)
    {k : Fin (distFinset d Finset.univ Finset.univ).card}
    (hk : distOrderEmb d Finset.univ Finset.univ k ≤
      periodPCenterOpt d Finset.univ Finset.univ_nonempty Finset.univ p hp hpJ h) : uh k = 1 := by
  rcases (isElloumiPCenterFeasible_iff d (p h) yh uh zh).mp hFeas with ⟨hCardY, _, _, _, hyBin, _⟩
  have hS : IsPCenterFeasible Finset.univ (p h) (Finset.univ.filter (fun j ↦ yh j = 1)) :=
    (isPCenterFeasible_iff _ _ _).mpr
      ⟨Finset.subset_univ _, card_filter_eq_of_binary_sum_eq hyBin hCardY⟩
  refine hFeas.u_eq_one_of_le_serviceRadius (hp h) hS (hk.trans ?_)
  rw [periodPCenterOpt_def, maxServiceRadius_def]
  exact pCenterOptVal_le_serviceRadius d Finset.univ_nonempty (hp h) (hpJ h) hS

/-- Decreasing-budget preprocessing: when `Monotone p`, `periodPCenterOpt` is antitone. -/
theorem periodPCenterOpt_antitone {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) : Antitone (periodPCenterOpt d I hI J p hp hpJ) := fun _ _ h₁₂ ↦ by
  rw [periodPCenterOpt_def, periodPCenterOpt_def]
  exact pCenterOptVal_anti_p d hI (hp _) (hMono h₁₂) (hpJ _)

/-! ### Residual-sum and prefix-averaging preprocessing upper bounds -/

/-- Residual-sum preprocessing upper bound `UB - ∑_{h' ≠ h} LB(h')` for period `h`. -/
def ub1Bound {H : ℕ} (UB : ℝ) (LB : Fin H → ℝ) (h : Fin H) : ℝ :=
  UB - ∑ h' ∈ Finset.univ.erase h, LB h'

theorem ub1Bound_def {H : ℕ} (UB : ℝ) (LB : Fin H → ℝ) (h : Fin H) :
    ub1Bound UB LB h = UB - ∑ h' ∈ Finset.univ.erase h, LB h' := by rfl

/-- If `∑ h', z h' ≤ UB` and `∀ h', LB h' ≤ z h'`, then `z h ≤ ub1Bound UB LB h` for all `h`. -/
theorem period_le_ub1Bound {H : ℕ} {UB : ℝ} {LB z : Fin H → ℝ}
    (hUB : ∑ h' : Fin H, z h' ≤ UB) (hLB : ∀ h' : Fin H, LB h' ≤ z h') (h : Fin H) :
    z h ≤ ub1Bound UB LB h := by
  rw [ub1Bound_def]
  linarith [Finset.sum_le_sum (s := Finset.univ.erase h) (fun h' _ ↦ hLB h'),
    Finset.add_sum_erase Finset.univ z (Finset.mem_univ h)]

/-- Specialization of `ub1Bound` to any optimal n-$p$CPA solution `S` under valid bounds. -/
theorem serviceRadius_le_ub1Bound_of_isNPCPAOptimal {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) {UB : ℝ}
    (hUB : npCPAOptDistSum d I hI J p hMono hp hpJ ≤ UB) {LB : Fin H → ℝ} {S : Fin H → Finset κ}
    (hOpt : IsNPCPAOptimal d I hI J p hp hpJ S)
    (hLB : ∀ h', LB h' ≤
      serviceRadius d I hI (S h') ((hOpt.feasible.periodFeasible h').nonempty (hp h')))
    (h : Fin H) :
    serviceRadius d I hI (S h) ((hOpt.feasible.periodFeasible h).nonempty (hp h)) ≤
      ub1Bound UB LB h := by
  obtain ⟨_, hEq⟩ := (isNPCPAOptimal_iff_eq_npCPAOptDistSum d hI hMono hp hpJ S).mp hOpt
  rw [sumServiceRadius_def] at hEq
  exact period_le_ub1Bound (hEq.trans_le hUB) hLB h

/-- Specialization of `ub1Bound` with single-period $p$-center lower bounds `periodPCenterOpt`. -/
theorem serviceRadius_le_ub1Bound_periodPCenterOpt {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) {UB : ℝ}
    (hUB : npCPAOptDistSum d I hI J p hMono hp hpJ ≤ UB) {S : Fin H → Finset κ}
    (hOpt : IsNPCPAOptimal d I hI J p hp hpJ S) (h : Fin H) :
    serviceRadius d I hI (S h) ((hOpt.feasible.periodFeasible h).nonempty (hp h)) ≤
      ub1Bound UB (periodPCenterOpt d I hI J p hp hpJ) h :=
  serviceRadius_le_ub1Bound_of_isNPCPAOptimal d hI hMono hp hpJ hUB hOpt
    (periodPCenterOpt_le_serviceRadius_of_nested d hI hp hpJ hOpt.feasible) h

/-- Prefix-averaging upper bound `(UB - ∑_{h' > h} LB(h')) / (h + 1)` for period `h`. -/
noncomputable def ub2Bound {H : ℕ} (UB : ℝ) (LB : Fin H → ℝ) (h : Fin H) : ℝ :=
  (UB - ∑ h' ∈ Finset.univ.filter (h < ·), LB h') / ((h.1 + 1 : ℕ) : ℝ)

theorem ub2Bound_def {H : ℕ} (UB : ℝ) (LB : Fin H → ℝ) (h : Fin H) :
    ub2Bound UB LB h =
      (UB - ∑ h' ∈ Finset.univ.filter (h < ·), LB h') / ((h.1 + 1 : ℕ) : ℝ) := by rfl

private theorem card_filter_le_fin {H : ℕ} (h : Fin H) :
    (Finset.univ.filter (· ≤ h)).card = h.1 + 1 := by
  have hFilt : Finset.univ.filter (· ≤ h) = Finset.Iic h := by
    ext x
    simp
  rw [hFilt, Fin.card_Iic]

private theorem sum_le_add_sum_gt_fin {H : ℕ} (f : Fin H → ℝ) (h : Fin H) :
    ∑ h' ∈ Finset.univ.filter (· ≤ h), f h' + ∑ h' ∈ Finset.univ.filter (h < ·), f h' =
      ∑ h' : Fin H, f h' := by
  have hFilt : Finset.univ.filter (fun h' : Fin H ↦ ¬ h' ≤ h) = Finset.univ.filter (h < ·) := by
    ext h'
    simp [not_le]
  rw [← hFilt]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ h) f

/-- For antitone `z` with `∑ h', z h' ≤ UB` and `∀ h', LB h' ≤ z h'`, `z h ≤ ub2Bound UB LB h`. -/
theorem period_le_ub2Bound {H : ℕ} {UB : ℝ} {LB z : Fin H → ℝ} (hAnti : Antitone z)
    (hUB : ∑ h' : Fin H, z h' ≤ UB) (hLB : ∀ h' : Fin H, LB h' ≤ z h') (h : Fin H) :
    z h ≤ ub2Bound UB LB h := by
  rw [ub2Bound_def, le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos h.1))]
  have hConstSum : ∑ _h' ∈ Finset.univ.filter (· ≤ h), z h = z h * ((h.1 + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_const, card_filter_le_fin, nsmul_eq_mul, mul_comm]
  have hPref : z h * ((h.1 + 1 : ℕ) : ℝ) ≤ ∑ h' ∈ Finset.univ.filter (· ≤ h), z h' := by
    rw [← hConstSum]
    exact Finset.sum_le_sum fun h' hh' ↦ hAnti (Finset.mem_filter.mp hh').2
  linarith [Finset.sum_le_sum (s := Finset.univ.filter (h < ·)) (fun h' _ ↦ hLB h'),
    sum_le_add_sum_gt_fin z h]

/-- Specialization of `ub2Bound` to any nested feasible `S` with `sumServiceRadius ≤ UB`. -/
theorem serviceRadius_le_ub2Bound_of_nested {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) {UB : ℝ}
    {LB : Fin H → ℝ} {S : Fin H → Finset κ} (hS : IsNestedPCenterFeasible J p S)
    (hUB : sumServiceRadius d I hI S (fun h' ↦ (hS.periodFeasible h').nonempty (hp h')) ≤ UB)
    (hLB : ∀ h', LB h' ≤ serviceRadius d I hI (S h') ((hS.periodFeasible h').nonempty (hp h')))
    (h : Fin H) :
    serviceRadius d I hI (S h) ((hS.periodFeasible h).nonempty (hp h)) ≤ ub2Bound UB LB h := by
  rw [sumServiceRadius_def] at hUB
  exact period_le_ub2Bound (hS.serviceRadius_antitone d hI hp) hUB hLB h

/-- Specialization of `ub2Bound` to any optimal n-$p$CPA solution `S` under valid bounds. -/
theorem serviceRadius_le_ub2Bound_of_isNPCPAOptimal {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) {UB : ℝ}
    (hUB : npCPAOptDistSum d I hI J p hMono hp hpJ ≤ UB) {LB : Fin H → ℝ} {S : Fin H → Finset κ}
    (hOpt : IsNPCPAOptimal d I hI J p hp hpJ S)
    (hLB : ∀ h', LB h' ≤
      serviceRadius d I hI (S h') ((hOpt.feasible.periodFeasible h').nonempty (hp h')))
    (h : Fin H) :
    serviceRadius d I hI (S h) ((hOpt.feasible.periodFeasible h).nonempty (hp h)) ≤
      ub2Bound UB LB h := by
  obtain ⟨hS, hEq⟩ := (isNPCPAOptimal_iff_eq_npCPAOptDistSum d hI hMono hp hpJ S).mp hOpt
  exact serviceRadius_le_ub2Bound_of_nested d hI hp hS (hEq.trans_le hUB) hLB h

/-- Specialization of `ub2Bound` with single-period $p$-center lower bounds `periodPCenterOpt`. -/
theorem serviceRadius_le_ub2Bound_periodPCenterOpt {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) {UB : ℝ}
    (hUB : npCPAOptDistSum d I hI J p hMono hp hpJ ≤ UB) {S : Fin H → Finset κ}
    (hOpt : IsNPCPAOptimal d I hI J p hp hpJ S) (h : Fin H) :
    serviceRadius d I hI (S h) ((hOpt.feasible.periodFeasible h).nonempty (hp h)) ≤
      ub2Bound UB (periodPCenterOpt d I hI J p hp hpJ) h :=
  serviceRadius_le_ub2Bound_of_isNPCPAOptimal d hI hMono hp hpJ hUB hOpt
    (periodPCenterOpt_le_serviceRadius_of_nested d hI hp hpJ hOpt.feasible) h

/-! ### Invalidity of naive incumbent period bounds on `obs13Dist` -/

/-- Naively setting the period-`0` upper bound to `d(obs13Incumbent 0) = 15` cuts off every
optimal solution of `obs13Dist` (each having `d(S 0) = 20` and `d(S 1) = 0`), whereas `![20, 10]`
sums to `30` and validly upper-bounds every optimal solution in every period. -/
theorem obs13_naive_period_bound_cuts_off_all_optimal :
    (∀ S : Fin 2 → Finset (Fin 3),
      ∀ hOpt : IsNPCPAOptimal obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
        obs13Budgets_pos obs13Budgets_le_card S,
      serviceRadius obs13Dist Finset.univ Finset.univ_nonempty (obs13Incumbent 0)
          ((obs13Incumbent_feasible.periodFeasible 0).nonempty (obs13Budgets_pos 0)) <
        serviceRadius obs13Dist Finset.univ Finset.univ_nonempty (S 0)
          ((hOpt.feasible.periodFeasible 0).nonempty (obs13Budgets_pos 0))) ∧
      ((∑ h : Fin 2, (![20, 10] : Fin 2 → ℝ) h) =
        sumServiceRadius obs13Dist Finset.univ Finset.univ_nonempty obs13Incumbent
          (fun h ↦ (obs13Incumbent_feasible.periodFeasible h).nonempty (obs13Budgets_pos h)) ∧
        ∀ S : Fin 2 → Finset (Fin 3),
          ∀ hOpt : IsNPCPAOptimal obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
            obs13Budgets_pos obs13Budgets_le_card S,
          ∀ h : Fin 2,
            serviceRadius obs13Dist Finset.univ Finset.univ_nonempty (S h)
              ((hOpt.feasible.periodFeasible h).nonempty (obs13Budgets_pos h)) ≤
              (![20, 10] : Fin 2 → ℝ) h) := by
  have hInc := obs13Incumbent_sumServiceRadius
  have hPairRad (j : Fin 3) (hj : j = 0 ∨ j = 1) (h : Fin 2)
      (hNe : (![({j} : Finset (Fin 3)), {0, 1}] h).Nonempty) :
      serviceRadius obs13Dist Finset.univ Finset.univ_nonempty
        (![({j} : Finset (Fin 3)), {0, 1}] h) hNe = (![20, 0] : Fin 2 → ℝ) h := by
    fin_cases h
    · rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty hNe
        (Finset.singleton_nonempty j) rfl, obs13_singleton_serviceRadius]
      rcases hj with rfl | rfl
      · rfl
      · rfl
    · rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty hNe
        (Finset.insert_nonempty 0 {1}) rfl]
      apply le_antisymm
      · rw [serviceRadius_le_iff]
        intro i _
        fin_cases i
        · exact ⟨0, by simp, by simp⟩
        · exact ⟨1, by simp, by simp⟩
      · exact serviceRadius_nonneg Finset.univ_nonempty _ fun i _ j' _ ↦ obs13Dist_nonneg i j'
  refine ⟨fun S hOpt ↦ ?_, ?_, fun S hOpt h ↦ ?_⟩
  · rcases (obs13_isNPCPAOptimal_iff S).mp hOpt with rfl | rfl
    · rw [hInc.1, hPairRad 0 (Or.inl rfl) 0 _]
      norm_num
    · rw [hInc.1, hPairRad 1 (Or.inr rfl) 0 _]
      norm_num
  · rw [hInc.2.2, Fin.sum_univ_two]
    norm_num
  · rcases (obs13_isNPCPAOptimal_iff S).mp hOpt with rfl | rfl
    · rw [hPairRad 0 (Or.inl rfl) h _]
      fin_cases h
      · norm_num
      · norm_num
    · rw [hPairRad 1 (Or.inr rfl) h _]
      fin_cases h
      · norm_num
      · norm_num

/-! ### Bidirectional strict incomparability of `ub1Bound` and `ub2Bound` -/

@[simp]
theorem ub1Bound_zero_lb {H : ℕ} (UB : ℝ) (h : Fin H) :
    ub1Bound UB (fun _ ↦ 0) h = UB := by
  simp [ub1Bound_def]

@[simp]
theorem ub2Bound_zero_lb {H : ℕ} (UB : ℝ) (h : Fin H) :
    ub2Bound UB (fun _ ↦ 0) h = UB / ((h.1 + 1 : ℕ) : ℝ) := by
  simp [ub2Bound_def]

/-- With `LB = 0` and `0 < UB`, `ub2Bound` is strictly tighter than `ub1Bound` for `1 ≤ h.1`. -/
theorem ub2Bound_lt_ub1Bound_of_zero_lb {H : ℕ} {UB : ℝ} (hUB : 0 < UB) {h : Fin H}
    (hh : 1 ≤ h.1) : ub2Bound UB (fun _ ↦ 0) h < ub1Bound UB (fun _ ↦ 0) h := by
  rw [ub1Bound_zero_lb, ub2Bound_zero_lb]
  exact div_lt_self hUB (by exact_mod_cast Nat.succ_lt_succ hh)

/-- At `UB = ∑ h', zStar h'` and `LB = zStar`, `ub1Bound` recovers `zStar h` identically. -/
theorem ub1Bound_sum_self {H : ℕ} (zStar : Fin H → ℝ) (h : Fin H) :
    ub1Bound (∑ h' : Fin H, zStar h') zStar h = zStar h := by
  rw [ub1Bound_def]
  linarith [Finset.add_sum_erase Finset.univ zStar (Finset.mem_univ h)]

/-- At `UB = ∑ h', zStar h'` and `LB = zStar`, `ub2Bound` is the prefix average over `h' ≤ h`. -/
theorem ub2Bound_sum_self {H : ℕ} (zStar : Fin H → ℝ) (h : Fin H) :
    ub2Bound (∑ h' : Fin H, zStar h') zStar h =
      (∑ h' ∈ Finset.univ.filter (· ≤ h), zStar h') / ((h.1 + 1 : ℕ) : ℝ) := by
  rw [ub2Bound_def]
  congr 1
  linarith [sum_le_add_sum_gt_fin zStar h]

/-- For antitone `zStar` with `zStar h₁ < zStar h₀` (`h₀ < h₁`), `UB = ∑ zStar` and `LB = zStar`
make `ub1Bound` strictly tighter than `ub2Bound` at period `h₁`. -/
theorem ub1Bound_lt_ub2Bound_of_strict_drop {H : ℕ} {zStar : Fin H → ℝ} (hAnti : Antitone zStar)
    {h₀ h₁ : Fin H} (hLt : h₀ < h₁) (hDrop : zStar h₁ < zStar h₀) :
    ub1Bound (∑ h' : Fin H, zStar h') zStar h₁ < ub2Bound (∑ h' : Fin H, zStar h') zStar h₁ := by
  have hConst : zStar h₁ * ((h₁.1 + 1 : ℕ) : ℝ) =
      ∑ _h' ∈ Finset.univ.filter (· ≤ h₁), zStar h₁ := by
    rw [Finset.sum_const, card_filter_le_fin, nsmul_eq_mul, mul_comm]
  rw [ub1Bound_sum_self, ub2Bound_sum_self, lt_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos h₁.1)),
    hConst]
  exact Finset.sum_lt_sum (fun h' hh' ↦ hAnti (Finset.mem_filter.mp hh').2)
    ⟨h₀, Finset.mem_filter.mpr ⟨Finset.mem_univ h₀, hLt.le⟩, hDrop⟩

/-- Concrete genuine-instance incomparability on `obs13Dist` (`H = 2`, `p = ![1, 2]`):
`ub2Bound 30 0 1 < ub1Bound 30 0 1`, `ub1Bound 20 ![20, 0] 1 < ub2Bound 20 ![20, 0] 1`, and with
`LB = periodPCenterOpt = ![15, 0]`, `ub1Bound 20 LB 1 < ub2Bound 20 LB 1` while
`ub2Bound 40 LB 1 < ub1Bound 40 LB 1`. -/
theorem obs13_ub1Bound_ub2Bound_incomparable :
    let LBp := periodPCenterOpt obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
      obs13Budgets_pos obs13Budgets_le_card
    ub2Bound 30 (fun _ : Fin 2 ↦ 0) 1 < ub1Bound 30 (fun _ : Fin 2 ↦ 0) 1 ∧
      ub1Bound 20 (![20, 0] : Fin 2 → ℝ) 1 < ub2Bound 20 (![20, 0] : Fin 2 → ℝ) 1 ∧
      ub1Bound 20 LBp 1 < ub2Bound 20 LBp 1 ∧ ub2Bound 40 LBp 1 < ub1Bound 40 LBp 1 := by
  intro LBp
  have hLB0 : LBp 0 = 15 := obs13_periodPCenterOpt 0
  have hErase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hFilt : (Finset.univ.filter (fun h' : Fin 2 ↦ (1 : Fin 2) < h')) = ∅ := by decide
  refine ⟨ub2Bound_lt_ub1Bound_of_zero_lb (by norm_num) (by decide), ?_, ?_, ?_⟩
  · rw [ub1Bound_def, ub2Bound_def, hErase, hFilt]
    norm_num
  · rw [ub1Bound_def, ub2Bound_def, hErase, hFilt, Finset.sum_singleton, hLB0]
    norm_num
  · rw [ub1Bound_def, ub2Bound_def, hErase, hFilt, Finset.sum_singleton, hLB0]
    norm_num

/-! ### Horizon-multiple upper bound from an initial-period $p^1$-center set -/

/-- Extending any `p 0`-feasible facility set `S₀ ⊆ J` across `Fin H` shows that `H * d(S₀)` is a
valid upper bound on `npCPAOptDistSum`. -/
theorem npCPAOptDistSum_le_horizon_mul_first {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) {S₀ : Finset κ}
    (hS₀ : IsPCenterFeasible J (p ⟨0, hH⟩) S₀) :
    npCPAOptDistSum d I hI J p hMono hp hpJ ≤
      (H : ℝ) * serviceRadius d I hI S₀ (hS₀.nonempty (hp ⟨0, hH⟩)) := by
  obtain ⟨S, hS, hZero⟩ := exists_isNestedPCenterFeasible_extending_first hH hMono hpJ hS₀
  refine le_trans (npCPAOptDistSum_le d hI hMono hp hpJ hS) ?_
  rw [sumServiceRadius_def]
  refine le_trans (Finset.sum_le_sum fun h _ ↦ serviceRadius_anti_subset d hI
    (hS₀.nonempty (hp ⟨0, hH⟩)) ((hS.periodFeasible h).nonempty (hp h))
    (hZero ▸ hS.monotone (Fin.mk_le_mk.mpr (Nat.zero_le h.1)))) ?_
  simp [nsmul_eq_mul]

/-- Choosing `S₀` as an optimal single-period `p 0`-center solution yields the preprocessing
upper bound `npCPAOptDistSum ≤ H * d^{0*}`. -/
theorem npCPAOptDistSum_le_horizon_mul_first_opt {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p)
    (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) :
    npCPAOptDistSum d I hI J p hMono hp hpJ ≤
      (H : ℝ) * periodPCenterOpt d I hI J p hp hpJ ⟨0, hH⟩ := by
  obtain ⟨S₀, hS₀, hEq⟩ := exists_isPCenterFeasible_serviceRadius_eq d hI (hp ⟨0, hH⟩)
    (hpJ ⟨0, hH⟩)
  rw [periodPCenterOpt_def, ← hEq]
  exact npCPAOptDistSum_le_horizon_mul_first d hI hH hMono hp hpJ hS₀

/-- Under nonnegative distances on `I × J`, `H * d(S₀)` also upper-bounds `npCPAOptRegret`. -/
theorem npCPAOptRegret_le_horizon_mul_first {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} (hd : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ d i j) {H : ℕ} (hH : 0 < H)
    {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card)
    {S₀ : Finset κ} (hS₀ : IsPCenterFeasible J (p ⟨0, hH⟩) S₀) :
    npCPAOptRegret d I hI J p hMono hp hpJ ≤
      (H : ℝ) * serviceRadius d I hI S₀ (hS₀.nonempty (hp ⟨0, hH⟩)) := by
  rw [npCPAOptRegret_eq_npCPAOptDistSum_sub]
  have hBenchNonneg : 0 ≤ ∑ h : Fin H, periodPCenterOpt d I hI J p hp hpJ h :=
    Finset.sum_nonneg fun h _ ↦ by
      rw [periodPCenterOpt_def]
      exact pCenterOptVal_nonneg hI (hp h) (hpJ h) hd
  linarith [npCPAOptDistSum_le_horizon_mul_first d hI hH hMono hp hpJ hS₀]

/-! ### Starting heuristics with bottleneck tie-breaking and primal heuristic -/

/-- Number of demand points `i ∈ I` at distance equal to `serviceRadius d I hI S hS`, used as the
secondary tie-breaking criterion in the backward-closing and forward-opening heuristics. -/
noncomputable def bottleneckCustomerCount {ι κ : Type*} (d : ι → κ → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (S : Finset κ) (hS : S.Nonempty) : ℕ := by
  classical
  exact (I.filter (fun i ↦ assignedDist d S hS i = serviceRadius d I hI S hS)).card

theorem bottleneckCustomerCount_def {ι κ : Type*} (d : ι → κ → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (S : Finset κ) (hS : S.Nonempty) :
    bottleneckCustomerCount d I hI S hS =
      by
        classical
        exact (I.filter (fun i ↦ assignedDist d S hS i = serviceRadius d I hI S hS)).card := by
  rfl

theorem bottleneckCustomerCount_congr_set {ι κ : Type*} {d : ι → κ → ℝ} {I : Finset ι}
    (hI₁ hI₂ : I.Nonempty) {S₁ S₂ : Finset κ} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hEq : S₁ = S₂) :
    bottleneckCustomerCount d I hI₁ S₁ hS₁ = bottleneckCustomerCount d I hI₂ S₂ hS₂ := by
  subst hEq
  rfl

/-- At least one customer in `I` attains `serviceRadius`, so `0 < bottleneckCustomerCount`. -/
theorem bottleneckCustomerCount_pos {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {S : Finset κ} (hS : S.Nonempty) :
    0 < bottleneckCustomerCount d I hI S hS := by
  classical
  rw [bottleneckCustomerCount_def, Finset.card_pos]
  obtain ⟨i, hi, hEq⟩ := exists_mem_serviceRadius_eq_assignedDist d hI hS
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, hEq.symm⟩⟩

/-- `bottleneckCustomerCount` never exceeds `I.card`. -/
theorem bottleneckCustomerCount_le_card {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {S : Finset κ} (hS : S.Nonempty) :
    bottleneckCustomerCount d I hI S hS ≤ I.card := by
  classical
  rw [bottleneckCustomerCount_def]
  exact Finset.card_filter_le I _

/-- Lexicographic minimization over any nonempty finite family `cand` of `q`-feasible subsets:
minimizes `serviceRadius` first and breaks ties by smallest `bottleneckCustomerCount`. -/
private theorem exists_lex_min_on_feasible_filter {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {q : ℕ} (hq : 0 < q) (P : Finset κ → Prop)
    [DecidablePred P] (hNe : ((pCenterFeasibleSets J q).filter P).Nonempty) :
    ∃ S : Finset κ, ∃ hS : IsPCenterFeasible J q S, P S ∧
      ∀ S' : Finset κ, P S' → ∀ hS' : IsPCenterFeasible J q S',
        serviceRadius d I hI S (hS.nonempty hq) ≤ serviceRadius d I hI S' (hS'.nonempty hq) ∧
          (serviceRadius d I hI S' (hS'.nonempty hq) ≤ serviceRadius d I hI S (hS.nonempty hq) →
            bottleneckCustomerCount d I hI S (hS.nonempty hq) ≤
              bottleneckCustomerCount d I hI S' (hS'.nonempty hq)) := by
  classical
  let cand := (pCenterFeasibleSets J q).filter P
  have hAttNe : cand.attach.Nonempty := Finset.attach_nonempty_iff.mpr hNe
  let radFn : {T // T ∈ cand} → ℝ := fun T ↦
    serviceRadius d I hI T.1
      ((mem_pCenterFeasibleSets_iff.mp (Finset.mem_filter.mp T.2).1).nonempty hq)
  let rMin := cand.attach.inf' hAttNe radFn
  obtain ⟨T₀, hT₀Mem, hT₀Eq⟩ := Finset.exists_mem_eq_inf' hAttNe radFn
  let optCand := cand.attach.filter (fun T ↦ radFn T = rMin)
  have hOptNe : optCand.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨hT₀Mem, hT₀Eq.symm⟩⟩
  let cntFn : {T // T ∈ cand} → ℕ := fun T ↦
    bottleneckCustomerCount d I hI T.1
      ((mem_pCenterFeasibleSets_iff.mp (Finset.mem_filter.mp T.2).1).nonempty hq)
  obtain ⟨TStar, hTStarOpt, hCntEq⟩ := Finset.exists_mem_eq_inf' hOptNe cntFn
  have hStarRad : radFn TStar = rMin := (Finset.mem_filter.mp hTStarOpt).2
  obtain ⟨hStarFeasMem, hStarP⟩ := Finset.mem_filter.mp TStar.2
  have hS : IsPCenterFeasible J q TStar.1 := mem_pCenterFeasibleSets_iff.mp hStarFeasMem
  refine ⟨TStar.1, hS, hStarP, fun S' hPS' hS' ↦ ?_⟩
  let T' : {T // T ∈ cand} :=
    ⟨S', Finset.mem_filter.mpr ⟨mem_pCenterFeasibleSets_iff.mpr hS', hPS'⟩⟩
  have hMinLe : rMin ≤ radFn T' := Finset.inf'_le radFn (Finset.mem_attach cand T')
  have hRadLe : serviceRadius d I hI TStar.1 (hS.nonempty hq) ≤
      serviceRadius d I hI S' (hS'.nonempty hq) := by
    change radFn TStar ≤ radFn T'
    exact hStarRad.trans_le hMinLe
  refine ⟨hRadLe, fun hTie ↦ ?_⟩
  have hT'Opt : T' ∈ optCand :=
    Finset.mem_filter.mpr ⟨Finset.mem_attach cand T', le_antisymm (hTie.trans_eq hStarRad) hMinLe⟩
  change cntFn TStar ≤ cntFn T'
  exact hCntEq.symm.trans_le (Finset.inf'_le cntFn hT'Opt)

/-- Backward-closing feasibility: removing `p (h + 1) - p h` facilities per step gives nesting. -/
theorem isNestedPCenterFeasible_of_backward_closing {κ : Type*} [DecidableEq κ] {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p) {S : Fin H → Finset κ}
    (hLast : IsPCenterFeasible J (p ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩)
      (S ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩))
    (hStep : ∀ (h : Fin H) (hNext : h.1 + 1 < H), ∃ R ⊆ S ⟨h.1 + 1, hNext⟩,
      R.card = p ⟨h.1 + 1, hNext⟩ - p h ∧ S h = S ⟨h.1 + 1, hNext⟩ \ R) :
    IsNestedPCenterFeasible J p S := by
  rw [isNestedPCenterFeasible_iff]
  refine ⟨fun h ↦ ?_, fun h hNext ↦ ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, h.1 + m = H - 1 := ⟨H - 1 - h.1, by omega⟩
    induction m generalizing h with
    | zero =>
      have hEq : h = ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := Fin.ext (by omega)
      exact hEq ▸ hLast
    | succ m ih =>
      have hNext : h.1 + 1 < H := by omega
      have hSucc := ih (h := ⟨h.1 + 1, hNext⟩) (by
        dsimp
        omega)
      obtain ⟨R, hRSub, hRCard, hSEq⟩ := hStep h hNext
      have hLe : p h ≤ p ⟨h.1 + 1, hNext⟩ := hMono (Fin.le_def.mpr (Nat.le_succ h.1))
      rw [isPCenterFeasible_iff, hSEq, Finset.card_sdiff_of_subset hRSub, hSucc.card_eq, hRCard]
      exact ⟨Finset.sdiff_subset.trans hSucc.subset, by omega⟩
  · obtain ⟨_, _, _, hEq⟩ := hStep h hNext
    exact hEq ▸ Finset.sdiff_subset

private theorem exists_backward_lex_sub {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {T : Finset κ} {q : ℕ} (hq : 0 < q) (hCard : q ≤ T.card) :
    ∃ S : Finset κ, ∃ hS : IsPCenterFeasible T q S,
      ∀ S' : Finset κ, ∀ hS' : IsPCenterFeasible T q S',
        serviceRadius d I hI S (hS.nonempty hq) ≤ serviceRadius d I hI S' (hS'.nonempty hq) ∧
          (serviceRadius d I hI S' (hS'.nonempty hq) ≤ serviceRadius d I hI S (hS.nonempty hq) →
            bottleneckCustomerCount d I hI S (hS.nonempty hq) ≤
              bottleneckCustomerCount d I hI S' (hS'.nonempty hq)) := by
  have hFiltNe : ((pCenterFeasibleSets T q).filter (fun _ ↦ True)).Nonempty := by
    obtain ⟨S₀, hS₀⟩ := pCenterFeasibleSets_nonempty hCard
    exact ⟨S₀, Finset.mem_filter.mpr ⟨hS₀, trivial⟩⟩
  obtain ⟨S, hS, _, hLex⟩ :=
    exists_lex_min_on_feasible_filter d hI hq (J := T) (fun _ ↦ True) hFiltNe
  exact ⟨S, hS, fun S' hS' ↦ hLex S' trivial hS'⟩

private noncomputable def backwardStep {ι κ : Type*} (d : ι → κ → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (q : ℕ) (hq : 0 < q) (T : Finset κ) : Finset κ :=
  if hCard : q ≤ T.card then (exists_backward_lex_sub d hI hq hCard).choose else T

private theorem backwardStep_spec {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {T : Finset κ} {q : ℕ} (hq : 0 < q) (hCard : q ≤ T.card) :
    ∃ hS : IsPCenterFeasible T q (backwardStep d I hI q hq T),
      ∀ S' : Finset κ, ∀ hS' : IsPCenterFeasible T q S',
        serviceRadius d I hI (backwardStep d I hI q hq T) (hS.nonempty hq) ≤
          serviceRadius d I hI S' (hS'.nonempty hq) ∧
          (serviceRadius d I hI S' (hS'.nonempty hq) ≤
              serviceRadius d I hI (backwardStep d I hI q hq T) (hS.nonempty hq) →
            bottleneckCustomerCount d I hI (backwardStep d I hI q hq T) (hS.nonempty hq) ≤
              bottleneckCustomerCount d I hI S' (hS'.nonempty hq)) := by
  dsimp only [backwardStep]
  split_ifs
  exact (exists_backward_lex_sub d hI hq hCard).choose_spec

private noncomputable def backwardSeq {ι κ : Type*} (d : ι → κ → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (q : ℕ → ℕ) (hq : ∀ m, 0 < q m) (SH : Finset κ) : ℕ → Finset κ
  | 0 => SH
  | m + 1 => backwardStep d I hI (q (m + 1)) (hq (m + 1)) (backwardSeq d I hI q hq SH m)

private theorem backwardSeq_spec {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J SH : Finset κ} {q : ℕ → ℕ} (hAnti : Antitone q) (hq : ∀ m, 0 < q m)
    (hSH : IsPCenterFeasible J (q 0) SH) (m : ℕ) :
    IsPCenterFeasible J (q m) (backwardSeq d I hI q hq SH m) ∧
      ∃ hSub : IsPCenterFeasible (backwardSeq d I hI q hq SH m) (q (m + 1))
          (backwardSeq d I hI q hq SH (m + 1)),
        ∀ S' : Finset κ, ∀ hS' : IsPCenterFeasible (backwardSeq d I hI q hq SH m) (q (m + 1)) S',
          serviceRadius d I hI (backwardSeq d I hI q hq SH (m + 1))
              (hSub.nonempty (hq (m + 1))) ≤
            serviceRadius d I hI S' (hS'.nonempty (hq (m + 1))) ∧
            (serviceRadius d I hI S' (hS'.nonempty (hq (m + 1))) ≤
                serviceRadius d I hI (backwardSeq d I hI q hq SH (m + 1))
                  (hSub.nonempty (hq (m + 1))) →
              bottleneckCustomerCount d I hI (backwardSeq d I hI q hq SH (m + 1))
                  (hSub.nonempty (hq (m + 1))) ≤
                bottleneckCustomerCount d I hI S' (hS'.nonempty (hq (m + 1)))) := by
  induction m with
  | zero =>
    exact ⟨hSH, backwardStep_spec d hI (hq 1) (hSH.card_eq ▸ hAnti (Nat.zero_le 1))⟩
  | succ m ih =>
    obtain ⟨hFeasM, hSubFeas, _⟩ := ih
    have hFeasSucc : IsPCenterFeasible J (q (m + 1)) (backwardSeq d I hI q hq SH (m + 1)) :=
      (isPCenterFeasible_iff _ _ _).mpr ⟨hSubFeas.subset.trans hFeasM.subset, hSubFeas.card_eq⟩
    exact ⟨hFeasSucc, backwardStep_spec d hI (hq (m + 2))
      (hFeasSucc.card_eq ▸ hAnti (Nat.le_succ (m + 1)))⟩

/-- First starting heuristic (backward greedy closing with bottleneck tie-breaking): any
`p (H - 1)`-feasible `SH` extends backward to nested `S` removing `p (h + 1) - p h` facilities per
step so as to minimize `absRegret` and break ties by minimizing `bottleneckCustomerCount`. -/
theorem exists_backward_closing_greedy {ι κ : Type*} [DecidableEq κ] (d : ι → κ → ℝ)
    {I : Finset ι} (hI : I.Nonempty) {J : Finset κ} {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ}
    (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) {SH : Finset κ}
    (hSH : IsPCenterFeasible J (p ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩) SH) :
    ∃ S : Fin H → Finset κ, ∃ hS : IsNestedPCenterFeasible J p S,
      S ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ = SH ∧
      ∀ (h : Fin H) (hNext : h.1 + 1 < H),
        ∃ R ⊆ S ⟨h.1 + 1, hNext⟩, R.card = p ⟨h.1 + 1, hNext⟩ - p h ∧
          S h = S ⟨h.1 + 1, hNext⟩ \ R ∧
          ∀ (R' : Finset κ) (hR'Sub : R' ⊆ S ⟨h.1 + 1, hNext⟩)
            (hR' : R'.card = p ⟨h.1 + 1, hNext⟩ - p h),
            let hCandNe : (S ⟨h.1 + 1, hNext⟩ \ R').Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_sdiff_of_subset hR'Sub,
                (hS.periodFeasible ⟨h.1 + 1, hNext⟩).card_eq, hR']
              have := hMono (Fin.le_def.mpr (Nat.le_succ h.1) : h ≤ ⟨h.1 + 1, hNext⟩)
              have := hp h
              omega)
            absRegret d I hI J p hp hpJ h (S h) ((hS.periodFeasible h).nonempty (hp h)) ≤
              absRegret d I hI J p hp hpJ h (S ⟨h.1 + 1, hNext⟩ \ R') hCandNe ∧
              (absRegret d I hI J p hp hpJ h (S ⟨h.1 + 1, hNext⟩ \ R') hCandNe ≤
                  absRegret d I hI J p hp hpJ h (S h) ((hS.periodFeasible h).nonempty (hp h)) →
                bottleneckCustomerCount d I hI (S h) ((hS.periodFeasible h).nonempty (hp h)) ≤
                  bottleneckCustomerCount d I hI (S ⟨h.1 + 1, hNext⟩ \ R') hCandNe) := by
  let q : ℕ → ℕ := fun m ↦ p ⟨H - 1 - min m (H - 1), by omega⟩
  have hAnti : Antitone q := fun a b hab ↦ hMono (Fin.le_def.mpr (by
    dsimp
    omega))
  have hq : ∀ m, 0 < q m := fun _ ↦ hp _
  have hSHq : IsPCenterFeasible J (q 0) SH := by simpa [q] using hSH
  let S : Fin H → Finset κ := fun h ↦ backwardSeq d I hI q hq SH (H - 1 - h.1)
  have hqIdx (h : Fin H) : q (H - 1 - h.1) = p h := congrArg p (Fin.ext (by
    dsimp
    omega))
  have hStepLex (h : Fin H) (hNext : h.1 + 1 < H) :
      ∃ hSub : IsPCenterFeasible (S ⟨h.1 + 1, hNext⟩) (p h) (S h),
        ∀ S' : Finset κ, ∀ hS' : IsPCenterFeasible (S ⟨h.1 + 1, hNext⟩) (p h) S',
          serviceRadius d I hI (S h) (hSub.nonempty (hp h)) ≤
            serviceRadius d I hI S' (hS'.nonempty (hp h)) ∧
            (serviceRadius d I hI S' (hS'.nonempty (hp h)) ≤
                serviceRadius d I hI (S h) (hSub.nonempty (hp h)) →
              bottleneckCustomerCount d I hI (S h) (hSub.nonempty (hp h)) ≤
                bottleneckCustomerCount d I hI S' (hS'.nonempty (hp h))) := by
    have hStepEq : H - 1 - h.1 = (H - 1 - (h.1 + 1)) + 1 := by omega
    simpa only [S, ← hStepEq, hqIdx h] using
      (backwardSeq_spec d hI hAnti hq hSHq (H - 1 - (h.1 + 1))).2
  have hFeas (h : Fin H) : IsPCenterFeasible J (p h) (S h) :=
    hqIdx h ▸ (backwardSeq_spec d hI hAnti hq hSHq (H - 1 - h.1)).1
  have hS : IsNestedPCenterFeasible J p S :=
    (isNestedPCenterFeasible_iff J p S).mpr
      ⟨hFeas, fun h hNext ↦ (hStepLex h hNext).choose.subset⟩
  refine ⟨S, hS, by simp [S, backwardSeq], fun h hNext ↦ ?_⟩
  obtain ⟨hSubFeas, hLex⟩ := hStepLex h hNext
  refine ⟨S ⟨h.1 + 1, hNext⟩ \ S h, Finset.sdiff_subset, ?_,
    (Finset.sdiff_sdiff_eq_self hSubFeas.subset).symm, fun R' hR'Sub hR'Card ↦ ?_⟩
  · rw [Finset.card_sdiff_of_subset hSubFeas.subset, (hFeas ⟨h.1 + 1, hNext⟩).card_eq,
      (hFeas h).card_eq]
  · intro hCandNe
    have hLe : p h ≤ p ⟨h.1 + 1, hNext⟩ := hMono (Fin.le_def.mpr (Nat.le_succ h.1))
    have hCandFeas : IsPCenterFeasible (S ⟨h.1 + 1, hNext⟩) (p h) (S ⟨h.1 + 1, hNext⟩ \ R') :=
      (isPCenterFeasible_iff _ _ _).mpr ⟨Finset.sdiff_subset, by
        rw [Finset.card_sdiff_of_subset hR'Sub, (hFeas ⟨h.1 + 1, hNext⟩).card_eq, hR'Card]
        omega⟩
    obtain ⟨hRadLe, hCntLe⟩ := hLex (S ⟨h.1 + 1, hNext⟩ \ R') hCandFeas
    refine ⟨?_, fun hTie ↦ ?_⟩
    · rw [absRegret_def, absRegret_def, sub_le_sub_iff_right]
      exact hRadLe
    · rw [absRegret_def, absRegret_def, sub_le_sub_iff_right] at hTie
      exact hCntLe hTie

/-- Union `⋃_{h} SOpt h` of open facilities across a family of single-period solutions. -/
def optFacilityUnion {κ : Type*} [DecidableEq κ] {H : ℕ} (SOpt : Fin H → Finset κ) : Finset κ :=
  Finset.univ.biUnion SOpt

theorem optFacilityUnion_def {κ : Type*} [DecidableEq κ] {H : ℕ} (SOpt : Fin H → Finset κ) :
    optFacilityUnion SOpt = Finset.univ.biUnion SOpt := by rfl

@[simp, grind =]
theorem mem_optFacilityUnion_iff {κ : Type*} [DecidableEq κ] {H : ℕ}
    {SOpt : Fin H → Finset κ} {j : κ} :
    j ∈ optFacilityUnion SOpt ↔ ∃ h : Fin H, j ∈ SOpt h := by
  simp [optFacilityUnion_def]

/-- For a nested feasible family `S` over `0 < H`, `optFacilityUnion S` equals `S (H - 1)`. -/
theorem optFacilityUnion_eq_last_of_nested {κ : Type*} [DecidableEq κ] {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} {S : Fin H → Finset κ}
    (hS : IsNestedPCenterFeasible J p S) :
    optFacilityUnion S = S ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ :=
  hS.biUnion_eq_last hH

/-- For a nested feasible family `S` over `0 < H`, `(optFacilityUnion S).card = p (H - 1)`. -/
theorem card_optFacilityUnion_of_nested {κ : Type*} [DecidableEq κ] {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} {S : Fin H → Finset κ}
    (hS : IsNestedPCenterFeasible J p S) :
    (optFacilityUnion S).card = p ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ :=
  hS.card_biUnion_eq_last hH

/-- Number of periods `h` in which facility `j` is open across single-period solutions `SOpt`. -/
def optFacilityCount {κ : Type*} [DecidableEq κ] {H : ℕ} (SOpt : Fin H → Finset κ) (j : κ) : ℕ :=
  (Finset.univ.filter (j ∈ SOpt ·)).card

theorem optFacilityCount_def {κ : Type*} [DecidableEq κ] {H : ℕ}
    (SOpt : Fin H → Finset κ) (j : κ) :
    optFacilityCount SOpt j = (Finset.univ.filter (j ∈ SOpt ·)).card := by rfl

@[simp, grind =]
theorem optFacilityCount_pos_iff {κ : Type*} [DecidableEq κ] {H : ℕ}
    {SOpt : Fin H → Finset κ} {j : κ} :
    0 < optFacilityCount SOpt j ↔ j ∈ optFacilityUnion SOpt := by
  simp [optFacilityCount_def, Finset.card_pos, Finset.Nonempty]

/-- If every `SOpt h` is `p h`-feasible in `J`, `optFacilityUnion SOpt` lies in `J`. -/
theorem optFacilityUnion_subset {κ : Type*} [DecidableEq κ] {J : Finset κ} {H : ℕ}
    {p : Fin H → ℕ} {SOpt : Fin H → Finset κ} (hFeas : ∀ h, IsPCenterFeasible J (p h) (SOpt h)) :
    optFacilityUnion SOpt ⊆ J := fun _ hj ↦
  let ⟨h, hjh⟩ := mem_optFacilityUnion_iff.mp hj
  (hFeas h).subset hjh

/-- Every period budget `p h` is at most `(optFacilityUnion SOpt).card`. -/
theorem budget_le_card_optFacilityUnion {κ : Type*} [DecidableEq κ] {J : Finset κ} {H : ℕ}
    {p : Fin H → ℕ} {SOpt : Fin H → Finset κ}
    (hFeas : ∀ h, IsPCenterFeasible J (p h) (SOpt h)) (h : Fin H) :
    p h ≤ (optFacilityUnion SOpt).card := by
  rw [← (hFeas h).card_eq]
  exact Finset.card_le_card fun _ hj ↦ mem_optFacilityUnion_iff.mpr ⟨h, hj⟩

/-- Prefix facility subset `{π t | t < k}` selecting the first `k` facilities under `π`. -/
def prefixFacilitySet {κ : Type*} {m : ℕ} (π : Fin m ≃ κ) (k : ℕ) : Finset κ :=
  (Finset.univ.filter (fun t : Fin m ↦ t.1 < k)).map π.toEmbedding

theorem prefixFacilitySet_def {κ : Type*} {m : ℕ} (π : Fin m ≃ κ) (k : ℕ) :
    prefixFacilitySet π k =
      (Finset.univ.filter (fun t : Fin m ↦ t.1 < k)).map π.toEmbedding := by rfl

private theorem card_prefixFacilitySet {κ : Type*} {m k : ℕ} (π : Fin m ≃ κ) (hkm : k ≤ m) :
    (prefixFacilitySet π k).card = k := by
  rw [prefixFacilitySet_def, Finset.card_map]
  let emb : Fin k ↪ Fin m := ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hkm⟩, fun _ _ h ↦
    Fin.ext (Fin.mk.injEq _ _ _ _ ▸ h)⟩
  have hMapEq : Finset.univ.map emb = Finset.univ.filter (fun t : Fin m ↦ t.1 < k) := by
    ext t
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun ht ↦ ⟨⟨t.1, ht⟩, Fin.ext rfl⟩⟩
  rw [← hMapEq, Finset.card_map, Finset.card_fin]

/-- Selecting the `p 0` facilities of highest `optFacilityCount SOpt` gives a `p 0`-feasible set
inside `optFacilityUnion SOpt` (and `J`) dominating all `j' ∈ J \ S₀` in count. -/
theorem exists_top_count_initial_set {κ : Type*} [DecidableEq κ] {J : Finset κ} {H : ℕ}
    (hH : 0 < H) {p : Fin H → ℕ} {SOpt : Fin H → Finset κ}
    (hFeas : ∀ h, IsPCenterFeasible J (p h) (SOpt h)) :
    ∃ S₀ : Finset κ, IsPCenterFeasible (optFacilityUnion SOpt) (p ⟨0, hH⟩) S₀ ∧
      IsPCenterFeasible J (p ⟨0, hH⟩) S₀ ∧
      ∀ j ∈ S₀, ∀ j' ∈ J \ S₀, optFacilityCount SOpt j' ≤ optFacilityCount SOpt j := by
  let U := optFacilityUnion SOpt
  let eU : Fin U.card ≃ U := U.equivFin.symm
  let negCnt : Fin U.card → ℤ := fun t ↦ -(optFacilityCount SOpt (eU t).1 : ℤ)
  let πU : Fin U.card ≃ U := (Tuple.sort negCnt).trans eU
  have hAnti : Antitone (fun t ↦ optFacilityCount SOpt (πU t).1) := fun _ _ ht ↦ by
    have hLe := Tuple.monotone_sort negCnt ht
    dsimp only [negCnt, πU, Equiv.trans_apply, Function.comp_apply] at hLe ⊢
    omega
  let S₀ : Finset κ := (prefixFacilitySet πU (p ⟨0, hH⟩)).map (Function.Embedding.subtype _)
  have hCard : S₀.card = p ⟨0, hH⟩ := (Finset.card_map _).trans
    (card_prefixFacilitySet πU (budget_le_card_optFacilityUnion hFeas ⟨0, hH⟩))
  have hSubU : S₀ ⊆ U := fun _ hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
    exact u.2
  refine ⟨S₀, (isPCenterFeasible_iff _ _ _).mpr ⟨hSubU, hCard⟩,
    (isPCenterFeasible_iff _ _ _).mpr ⟨hSubU.trans (optFacilityUnion_subset hFeas), hCard⟩,
    fun j hj j' hj' ↦ ?_⟩
  by_cases hj'U : j' ∈ U
  · rcases Finset.mem_map.mp hj with ⟨u, hu, rfl⟩
    simp only [prefixFacilitySet_def, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_filter] at hu
    obtain ⟨t, ht, hπt⟩ := hu
    have hNotLt : ¬ (πU.symm ⟨j', hj'U⟩).1 < p ⟨0, hH⟩ := fun hLt ↦
      (Finset.mem_sdiff.mp hj').2 (Finset.mem_map.mpr ⟨⟨j', hj'U⟩, by
        simp only [prefixFacilitySet_def, Finset.mem_map, Finset.mem_univ, true_and,
          Finset.mem_filter]
        exact ⟨πU.symm ⟨j', hj'U⟩, hLt, πU.apply_symm_apply _⟩, rfl⟩)
    simpa [← hπt] using hAnti (Fin.le_def.mpr (by omega) : t ≤ πU.symm ⟨j', hj'U⟩)
  · have hZero := Nat.eq_zero_of_not_pos (mt optFacilityCount_pos_iff.mp hj'U)
    omega

/-- Forward-opening feasibility: adding `p (h + 1) - p h` facilities per step yields nesting. -/
theorem isNestedPCenterFeasible_of_forward_opening {κ : Type*} [DecidableEq κ] {J : Finset κ}
    {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p) {S : Fin H → Finset κ}
    (hFirst : IsPCenterFeasible J (p ⟨0, hH⟩) (S ⟨0, hH⟩))
    (hStep : ∀ (h : Fin H) (hNext : h.1 + 1 < H),
      ∃ A ⊆ J \ S h, A.card = p ⟨h.1 + 1, hNext⟩ - p h ∧ S ⟨h.1 + 1, hNext⟩ = S h ∪ A) :
    IsNestedPCenterFeasible J p S := by
  rw [isNestedPCenterFeasible_iff]
  refine ⟨fun h ↦ ?_, fun h hNext ↦ ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, h.1 = m := ⟨h.1, rfl⟩
    induction m generalizing h with
    | zero =>
      have hEq : h = ⟨0, hH⟩ := Fin.ext hm
      exact hEq ▸ hFirst
    | succ m ih =>
      let prev : Fin H := ⟨m, by omega⟩
      have hPrev := ih (h := prev) rfl
      have hPrevLt : prev.1 + 1 < H := by
        dsimp [prev]
        omega
      obtain ⟨A, hASub, hACard, hSEq⟩ := hStep prev hPrevLt
      have hIdx : (⟨prev.1 + 1, hPrevLt⟩ : Fin H) = h := Fin.ext hm.symm
      rw [hIdx] at hACard hSEq
      have hDisj : Disjoint (S prev) A :=
        Finset.disjoint_left.mpr fun _ hxS hxA ↦ (Finset.mem_sdiff.mp (hASub hxA)).2 hxS
      have hLe : p prev ≤ p h := hMono (Fin.le_def.mpr (by
        dsimp [prev]
        omega))
      rw [isPCenterFeasible_iff, hSEq, Finset.card_union_of_disjoint hDisj, hPrev.card_eq, hACard]
      exact ⟨Finset.union_subset hPrev.subset (hASub.trans Finset.sdiff_subset), by omega⟩
  · obtain ⟨_, _, _, hEq⟩ := hStep h hNext
    exact hEq ▸ Finset.subset_union_left

private theorem exists_best_superset_extension {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J S₀ : Finset κ} {q₀ q₁ : ℕ} (hq₀ : 0 < q₀) (hLe : q₀ ≤ q₁)
    (hq₁J : q₁ ≤ J.card) (hS₀ : IsPCenterFeasible J q₀ S₀) :
    ∃ S₁ : Finset κ, ∃ hS₁ : IsPCenterFeasible J q₁ S₁, S₀ ⊆ S₁ ∧
      ∀ S₁' : Finset κ, S₀ ⊆ S₁' → ∀ hS₁' : IsPCenterFeasible J q₁ S₁',
        serviceRadius d I hI S₁ (hS₁.nonempty (lt_of_lt_of_le hq₀ hLe)) ≤
          serviceRadius d I hI S₁' (hS₁'.nonempty (lt_of_lt_of_le hq₀ hLe)) ∧
          (serviceRadius d I hI S₁' (hS₁'.nonempty (lt_of_lt_of_le hq₀ hLe)) ≤
              serviceRadius d I hI S₁ (hS₁.nonempty (lt_of_lt_of_le hq₀ hLe)) →
            bottleneckCustomerCount d I hI S₁ (hS₁.nonempty (lt_of_lt_of_le hq₀ hLe)) ≤
              bottleneckCustomerCount d I hI S₁' (hS₁'.nonempty (lt_of_lt_of_le hq₀ hLe))) := by
  classical
  have hq₁Pos : 0 < q₁ := lt_of_lt_of_le hq₀ hLe
  have hCandNe : ((pCenterFeasibleSets J q₁).filter (S₀ ⊆ ·)).Nonempty := by
    obtain ⟨A, hASub, hACard⟩ := Finset.exists_subset_card_eq (s := J \ S₀) (n := q₁ - q₀)
      (by
        rw [Finset.card_sdiff_of_subset hS₀.subset, hS₀.card_eq]
        omega)
    have hDisj : Disjoint S₀ A :=
      Finset.disjoint_left.mpr fun _ hxS hxA ↦ (Finset.mem_sdiff.mp (hASub hxA)).2 hxS
    refine ⟨S₀ ∪ A, Finset.mem_filter.mpr ⟨mem_pCenterFeasibleSets_iff.mpr
      ((isPCenterFeasible_iff _ _ _).mpr ⟨Finset.union_subset hS₀.subset
        (hASub.trans Finset.sdiff_subset), ?_⟩), Finset.subset_union_left⟩⟩
    rw [Finset.card_union_of_disjoint hDisj, hS₀.card_eq, hACard]
    omega
  exact exists_lex_min_on_feasible_filter d hI hq₁Pos (S₀ ⊆ ·) hCandNe

private noncomputable def forwardStep {ι κ : Type*} (d : ι → κ → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (J : Finset κ) (q₀ q₁ : ℕ) (hq₀ : 0 < q₀) (S : Finset κ) : Finset κ := by
  classical
  exact if h : q₀ ≤ q₁ ∧ q₁ ≤ J.card ∧ IsPCenterFeasible J q₀ S then
    (exists_best_superset_extension d hI hq₀ h.1 h.2.1 h.2.2).choose else S

private theorem forwardStep_spec {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J S : Finset κ} {q₀ q₁ : ℕ} (hq₀ : 0 < q₀) (hLe : q₀ ≤ q₁) (hq₁J : q₁ ≤ J.card)
    (hS : IsPCenterFeasible J q₀ S) :
    ∃ hFSucc : IsPCenterFeasible J q₁ (forwardStep d I hI J q₀ q₁ hq₀ S),
      S ⊆ forwardStep d I hI J q₀ q₁ hq₀ S ∧
      ∀ T : Finset κ, S ⊆ T → ∀ hT : IsPCenterFeasible J q₁ T,
        serviceRadius d I hI (forwardStep d I hI J q₀ q₁ hq₀ S)
            (hFSucc.nonempty (lt_of_lt_of_le hq₀ hLe)) ≤
          serviceRadius d I hI T (hT.nonempty (lt_of_lt_of_le hq₀ hLe)) ∧
          (serviceRadius d I hI T (hT.nonempty (lt_of_lt_of_le hq₀ hLe)) ≤
              serviceRadius d I hI (forwardStep d I hI J q₀ q₁ hq₀ S)
                (hFSucc.nonempty (lt_of_lt_of_le hq₀ hLe)) →
            bottleneckCustomerCount d I hI (forwardStep d I hI J q₀ q₁ hq₀ S)
                (hFSucc.nonempty (lt_of_lt_of_le hq₀ hLe)) ≤
              bottleneckCustomerCount d I hI T (hT.nonempty (lt_of_lt_of_le hq₀ hLe))) := by
  dsimp only [forwardStep]
  split_ifs with h
  · exact (exists_best_superset_extension d hI hq₀ h.1 h.2.1 h.2.2).choose_spec
  · exact absurd ⟨hLe, hq₁J, hS⟩ h

private noncomputable def forwardSeq {ι κ : Type*} (d : ι → κ → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (J : Finset κ) (q : ℕ → ℕ) (hq : ∀ t, 0 < q t) (S₀ : Finset κ) :
    ℕ → Finset κ
  | 0 => S₀
  | t + 1 => forwardStep d I hI J (q t) (q (t + 1)) (hq t) (forwardSeq d I hI J q hq S₀ t)

private theorem forwardSeq_spec {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι} (hI : I.Nonempty)
    {J S₀ : Finset κ} {q : ℕ → ℕ} (hMono : Monotone q) (hq : ∀ t, 0 < q t)
    (hqJ : ∀ t, q t ≤ J.card) (hS₀ : IsPCenterFeasible J (q 0) S₀) :
    ∀ t : ℕ, IsPCenterFeasible J (q t) (forwardSeq d I hI J q hq S₀ t) ∧
      ∃ hFSucc : IsPCenterFeasible J (q (t + 1)) (forwardSeq d I hI J q hq S₀ (t + 1)),
        forwardSeq d I hI J q hq S₀ t ⊆ forwardSeq d I hI J q hq S₀ (t + 1) ∧
        ∀ T : Finset κ, forwardSeq d I hI J q hq S₀ t ⊆ T →
          ∀ hT : IsPCenterFeasible J (q (t + 1)) T,
            serviceRadius d I hI (forwardSeq d I hI J q hq S₀ (t + 1))
                (hFSucc.nonempty (hq (t + 1))) ≤
              serviceRadius d I hI T (hT.nonempty (hq (t + 1))) ∧
              (serviceRadius d I hI T (hT.nonempty (hq (t + 1))) ≤
                  serviceRadius d I hI (forwardSeq d I hI J q hq S₀ (t + 1))
                    (hFSucc.nonempty (hq (t + 1))) →
                bottleneckCustomerCount d I hI (forwardSeq d I hI J q hq S₀ (t + 1))
                    (hFSucc.nonempty (hq (t + 1))) ≤
                  bottleneckCustomerCount d I hI T (hT.nonempty (hq (t + 1)))) := by
  have hFeas (n : ℕ) : IsPCenterFeasible J (q n) (forwardSeq d I hI J q hq S₀ n) := by
    induction n with
    | zero => exact hS₀
    | succ n ih => exact (forwardStep_spec d hI (hq n) (hMono (Nat.le_succ n)) (hqJ (n + 1)) ih).1
  exact fun t ↦ ⟨hFeas t,
    forwardStep_spec d hI (hq t) (hMono (Nat.le_succ t)) (hqJ (t + 1)) (hFeas t)⟩

/-- Second starting heuristic (greedy single-facility additions within `JBar ⊆ J`): starting from
`S₀ ⊆ JBar` of size `p 0` and greedily inserting `j* ∈ JBar \ J'` minimizing `serviceRadius`,
recording `S h` whenever `|J'| = p h`, yields a nested feasible family supported in `JBar`. -/
theorem exists_pool_single_step_greedy {ι κ : Type*} [DecidableEq κ] (d : ι → κ → ℝ)
    {I : Finset ι} (hI : I.Nonempty) {J JBar : Finset κ} (hBarSub : JBar ⊆ J) {H : ℕ}
    (hH : 0 < H) {p : Fin H → ℕ} (hMono : Monotone p) (hp : ∀ h, 0 < p h)
    (hpBar : ∀ h, p h ≤ JBar.card) {S₀ : Finset κ} (hS₀ : IsPCenterFeasible JBar (p ⟨0, hH⟩) S₀) :
    ∃ (C : Fin (p ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ - p ⟨0, hH⟩ + 1) → Finset κ)
        (S : Fin H → Finset κ), C 0 = S₀ ∧
      (∀ (t : Fin (p ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ - p ⟨0, hH⟩ + 1))
          (hNext : t.1 + 1 < p ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ - p ⟨0, hH⟩ + 1),
        ∃ jStar ∈ JBar \ C t, C ⟨t.1 + 1, hNext⟩ = insert jStar (C t) ∧
          ∀ j' ∈ JBar \ C t,
            serviceRadius d I hI (insert jStar (C t)) (Finset.insert_nonempty jStar (C t)) ≤
              serviceRadius d I hI (insert j' (C t)) (Finset.insert_nonempty j' (C t))) ∧
      S ⟨0, hH⟩ = S₀ ∧ IsNestedPCenterFeasible J p S ∧
      (∀ h : Fin H, S h ⊆ JBar ∧ ∃ t, S h = C t ∧ (C t).card = p h) := by
  let p₀ := p ⟨0, hH⟩
  let k := p ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ - p₀
  let q : ℕ → ℕ := fun t ↦ p₀ + min t k
  have hMonoQ : Monotone q := fun a b hab ↦ by
    dsimp [q]
    omega
  have hpQ : ∀ t, 0 < q t := fun _ ↦ Nat.add_pos_left (hp ⟨0, hH⟩) _
  have hpQJ : ∀ t, q t ≤ JBar.card := fun _ ↦ by
    have := hMono (Fin.le_def.mpr (Nat.zero_le _) : ⟨0, hH⟩ ≤ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩)
    have := hpBar ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
    dsimp [q, k, p₀]
    omega
  let C : Fin (k + 1) → Finset κ := fun t ↦ forwardSeq d I hI JBar q hpQ S₀ t.1
  have hC : IsNestedPCenterFeasible JBar (fun t : Fin (k + 1) ↦ p₀ + t.1) C :=
    (isNestedPCenterFeasible_iff _ _ _).mpr
      ⟨fun t ↦ (show q t.1 = p₀ + t.1 by
        dsimp [q]
        omega) ▸ (forwardSeq_spec d hI hMonoQ hpQ hpQJ hS₀ t.1).1,
      fun t _ ↦ (forwardSeq_spec d hI hMonoQ hpQ hpQJ hS₀ t.1).2.choose_spec.1⟩
  have hIdxLt (h : Fin H) : p h - p₀ < k + 1 := by
    have := hMono (Fin.le_def.mpr (Nat.zero_le h.1) : ⟨0, hH⟩ ≤ h)
    have := hMono (Fin.le_def.mpr (Nat.le_sub_one_of_lt h.2) :
      h ≤ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩)
    dsimp [k, p₀]
    omega
  let S : Fin H → Finset κ := fun h ↦ C ⟨p h - p₀, hIdxLt h⟩
  have hCardS (h : Fin H) : (S h).card = p h := by
    have := hMono (Fin.le_def.mpr (Nat.zero_le h.1) : ⟨0, hH⟩ ≤ h)
    rw [(hC.periodFeasible ⟨p h - p₀, hIdxLt h⟩).card_eq]
    dsimp [p₀]
    omega
  refine ⟨C, S, rfl, fun t hNext ↦ ?_, by simp [S, C, p₀, forwardSeq], ?_, fun h ↦
    ⟨(hC.periodFeasible _).subset, ⟨p h - p₀, hIdxLt h⟩, rfl, hCardS h⟩⟩
  · obtain ⟨_, hFSucc, hSub, hMin⟩ := forwardSeq_spec d hI hMonoQ hpQ hpQJ hS₀ t.1
    have hEqSucc : q (t.1 + 1) = p₀ + (t.1 + 1) := by
      dsimp [q]
      omega
    obtain ⟨jStar, hjStarEq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset hSub, hFSucc.card_eq, (hC.periodFeasible t).card_eq,
        hEqSucc]
      omega)
    have hInsEq : C ⟨t.1 + 1, hNext⟩ = insert jStar (C t) := by
      have hU := Finset.union_sdiff_of_subset hSub
      rw [hjStarEq, Finset.union_comm, Finset.singleton_union] at hU
      exact hU.symm
    refine ⟨jStar, Finset.sdiff_subset_sdiff hFSucc.subset (Finset.Subset.refl _)
      (hjStarEq ▸ Finset.mem_singleton_self jStar), hInsEq, fun j' hj' ↦ ?_⟩
    obtain ⟨hj'Bar, hj'Not⟩ := Finset.mem_sdiff.mp hj'
    rw [← serviceRadius_congr_set hI hI _ _ hInsEq]
    exact (hMin (insert j' (C t)) (Finset.subset_insert j' (C t))
      ((isPCenterFeasible_iff _ _ _).mpr ⟨Finset.insert_subset hj'Bar
        (hC.periodFeasible t).subset, by
        rw [Finset.card_insert_of_notMem hj'Not, (hC.periodFeasible t).card_eq, hEqSucc]
        omega⟩)).1
  · exact (isNestedPCenterFeasible_iff_monotone _ _ _).mpr
      ⟨fun h ↦ (isPCenterFeasible_iff _ _ _).mpr
        ⟨(hC.periodFeasible _).subset.trans hBarSub, hCardS h⟩,
      fun _ _ h₁₂ ↦ hC.monotone (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (hMono h₁₂) p₀))⟩

/-- Third starting heuristic (forward greedy opening with bottleneck tie-breaking): any
`p 0`-feasible `S₀` extends forward to nested `S` adding `p (h + 1) - p h` facilities per step so
as to minimize `absRegret` and break ties by minimizing `bottleneckCustomerCount`. -/
theorem exists_forward_opening_greedy {ι κ : Type*} [DecidableEq κ] (d : ι → κ → ℝ)
    {I : Finset ι} (hI : I.Nonempty) {J : Finset κ} {H : ℕ} (hH : 0 < H) {p : Fin H → ℕ}
    (hMono : Monotone p) (hp : ∀ h, 0 < p h) (hpJ : ∀ h, p h ≤ J.card) {S₀ : Finset κ}
    (hS₀ : IsPCenterFeasible J (p ⟨0, hH⟩) S₀) :
    ∃ S : Fin H → Finset κ, ∃ hS : IsNestedPCenterFeasible J p S, S ⟨0, hH⟩ = S₀ ∧
      ∀ (h : Fin H) (hNext : h.1 + 1 < H),
        ∃ A ⊆ J \ S h, A.card = p ⟨h.1 + 1, hNext⟩ - p h ∧ S ⟨h.1 + 1, hNext⟩ = S h ∪ A ∧
          ∀ A' ⊆ J \ S h, A'.card = p ⟨h.1 + 1, hNext⟩ - p h →
            let hCandNe : (S h ∪ A').Nonempty :=
              ((hS.periodFeasible h).nonempty (hp h)).mono Finset.subset_union_left
            absRegret d I hI J p hp hpJ ⟨h.1 + 1, hNext⟩ (S ⟨h.1 + 1, hNext⟩)
                ((hS.periodFeasible ⟨h.1 + 1, hNext⟩).nonempty (hp ⟨h.1 + 1, hNext⟩)) ≤
              absRegret d I hI J p hp hpJ ⟨h.1 + 1, hNext⟩ (S h ∪ A') hCandNe ∧
              (absRegret d I hI J p hp hpJ ⟨h.1 + 1, hNext⟩ (S h ∪ A') hCandNe ≤
                  absRegret d I hI J p hp hpJ ⟨h.1 + 1, hNext⟩ (S ⟨h.1 + 1, hNext⟩)
                    ((hS.periodFeasible ⟨h.1 + 1, hNext⟩).nonempty (hp ⟨h.1 + 1, hNext⟩)) →
                bottleneckCustomerCount d I hI (S ⟨h.1 + 1, hNext⟩)
                    ((hS.periodFeasible ⟨h.1 + 1, hNext⟩).nonempty (hp ⟨h.1 + 1, hNext⟩)) ≤
                  bottleneckCustomerCount d I hI (S h ∪ A') hCandNe) := by
  let q : ℕ → ℕ := fun t ↦ p ⟨min t (H - 1), by omega⟩
  have hMonoQ : Monotone q := fun a b hab ↦ hMono (Fin.le_def.mpr (by
    dsimp
    omega))
  have hpQ : ∀ t, 0 < q t := fun _ ↦ hp _
  have hpQJ : ∀ t, q t ≤ J.card := fun _ ↦ hpJ _
  have hS₀Q : IsPCenterFeasible J (q 0) S₀ := by simpa [q] using hS₀
  let S : Fin H → Finset κ := fun h ↦ forwardSeq d I hI J q hpQ S₀ h.1
  have hqIdx (h : Fin H) : q h.1 = p h := congrArg p (Fin.ext (by
    dsimp
    omega))
  have hS : IsNestedPCenterFeasible J p S := (isNestedPCenterFeasible_iff J p S).mpr
    ⟨fun h ↦ hqIdx h ▸ (forwardSeq_spec d hI hMonoQ hpQ hpQJ hS₀Q h.1).1,
      fun h _ ↦ (forwardSeq_spec d hI hMonoQ hpQ hpQJ hS₀Q h.1).2.choose_spec.1⟩
  refine ⟨S, hS, rfl, fun h hNext ↦ ?_⟩
  obtain ⟨_, hFSucc, hSubNext, hLex⟩ := forwardSeq_spec d hI hMonoQ hpQ hpQJ hS₀Q h.1
  refine ⟨S ⟨h.1 + 1, hNext⟩ \ S h,
    Finset.sdiff_subset_sdiff (hS.periodFeasible ⟨h.1 + 1, hNext⟩).subset (Finset.Subset.refl _),
    ?_, (Finset.union_sdiff_of_subset hSubNext).symm, fun A' hA'Sub hA'Card ↦ ?_⟩
  · rw [Finset.card_sdiff_of_subset hSubNext, (hS.periodFeasible ⟨h.1 + 1, hNext⟩).card_eq,
      (hS.periodFeasible h).card_eq]
  · intro hCandNe
    have hDisj : Disjoint (S h) A' :=
      Finset.disjoint_left.mpr fun _ hxS hxA ↦ (Finset.mem_sdiff.mp (hA'Sub hxA)).2 hxS
    have hLe : p h ≤ p ⟨h.1 + 1, hNext⟩ := hMono (Fin.le_def.mpr (Nat.le_succ h.1))
    have hCandFeas : IsPCenterFeasible J (q (h.1 + 1)) (S h ∪ A') :=
      hqIdx ⟨h.1 + 1, hNext⟩ ▸ (isPCenterFeasible_iff _ _ _).mpr
        ⟨Finset.union_subset (hS.periodFeasible h).subset (hA'Sub.trans Finset.sdiff_subset), by
          rw [Finset.card_union_of_disjoint hDisj, (hS.periodFeasible h).card_eq, hA'Card]
          omega⟩
    obtain ⟨hRadLe, hCntLe⟩ := hLex (S h ∪ A') Finset.subset_union_left hCandFeas
    refine ⟨?_, fun hTie ↦ ?_⟩
    · rw [absRegret_def, absRegret_def, sub_le_sub_iff_right]
      exact hRadLe
    · rw [absRegret_def, absRegret_def, sub_le_sub_iff_right] at hTie
      exact hCntLe hTie

/-- Opening the first `p h` facilities under `π : Fin m ≃ κ` yields a nested feasible solution. -/
theorem isNestedPCenterFeasible_prefixFacilitySet {κ : Type*} [Fintype κ] {m : ℕ}
    (π : Fin m ≃ κ) {H : ℕ} {p : Fin H → ℕ} (hMono : Monotone p) (hpm : ∀ h, p h ≤ m) :
    IsNestedPCenterFeasible Finset.univ p (fun h ↦ prefixFacilitySet π (p h)) := by
  rw [isNestedPCenterFeasible_iff_monotone]
  refine ⟨fun h ↦ (isPCenterFeasible_iff _ _ _).mpr
    ⟨Finset.subset_univ _, card_prefixFacilitySet π (hpm h)⟩, fun _ _ h₁₂ x hx ↦ ?_⟩
  simp only [prefixFacilitySet_def, Finset.mem_map, Finset.mem_univ, true_and,
    Finset.mem_filter] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, lt_of_lt_of_le ht (hMono h₁₂), rfl⟩

/-- Cumulative LP-relaxation opening score `∑_{h ∈ H} y_j^h` for facility `j` over all periods. -/
def cumulLPScore {H : ℕ} {κ : Type*} (y : Fin H → κ → ℝ) (j : κ) : ℝ := ∑ h : Fin H, y h j

theorem cumulLPScore_def {H : ℕ} {κ : Type*} (y : Fin H → κ → ℝ) (j : κ) :
    cumulLPScore y j = ∑ h : Fin H, y h j := by rfl

/-- Primal heuristic for `(nPCA2)`: sorting facilities in descending order of `cumulLPScore y` and
taking the first `p h` facilities in each period `h` yields a nested feasible solution. -/
theorem exists_cumulLPScore_primal_heuristic {κ : Type*} [Fintype κ] {H : ℕ}
    (y : Fin H → κ → ℝ) {p : Fin H → ℕ} (hMono : Monotone p)
    (hpCard : ∀ h, p h ≤ Fintype.card κ) :
    ∃ π : Fin (Fintype.card κ) ≃ κ, Antitone (cumulLPScore y ∘ π) ∧
      IsNestedPCenterFeasible Finset.univ p (fun h ↦ prefixFacilitySet π (p h)) := by
  classical
  let eFin := Fintype.equivFin κ
  let negScore : Fin (Fintype.card κ) → ℝ := fun t ↦ -cumulLPScore y (eFin.symm t)
  let π : Fin (Fintype.card κ) ≃ κ := (Tuple.sort negScore).trans eFin.symm
  refine ⟨π, fun _ _ ht₁₂ ↦ ?_, isNestedPCenterFeasible_prefixFacilitySet π hMono hpCard⟩
  have hLe := Tuple.monotone_sort negScore ht₁₂
  dsimp only [negScore, π, Equiv.trans_apply, Function.comp_apply] at hLe ⊢
  linarith

/-! ### `fixedCustomer` inter-customer distance and branch-and-cut separation -/

/-- Induced inter-customer distance `min_{j ∈ J} (d i j + d i' j)` used in `fixedCustomer`
initialization when demand points `I` and facility candidates `J` do not coincide. -/
def inducedCustomerDist {ι κ : Type*} (d : ι → κ → ℝ) (J : Finset κ) (hJ : J.Nonempty)
    (i i' : ι) : ℝ :=
  J.inf' hJ (fun j ↦ d i j + d i' j)

theorem inducedCustomerDist_def {ι κ : Type*} (d : ι → κ → ℝ) (J : Finset κ) (hJ : J.Nonempty)
    (i i' : ι) :
    inducedCustomerDist d J hJ i i' = J.inf' hJ (fun j ↦ d i j + d i' j) := by rfl

/-- Symmetry of `inducedCustomerDist`. -/
theorem inducedCustomerDist_symm {ι κ : Type*} (d : ι → κ → ℝ) (J : Finset κ) (hJ : J.Nonempty)
    (i i' : ι) :
    inducedCustomerDist d J hJ i i' = inducedCustomerDist d J hJ i' i := by
  rw [inducedCustomerDist_def, inducedCustomerDist_def]
  exact Finset.inf'_congr hJ rfl fun j _ ↦ add_comm (d i j) (d i' j)

/-- Nonnegativity of `inducedCustomerDist` under nonnegative customer-facility distances. -/
theorem inducedCustomerDist_nonneg {ι κ : Type*} {d : ι → κ → ℝ} {J : Finset κ} (hJ : J.Nonempty)
    {i i' : ι} (hd : ∀ j ∈ J, 0 ≤ d i j ∧ 0 ≤ d i' j) :
    0 ≤ inducedCustomerDist d J hJ i i' := by
  rw [inducedCustomerDist_def, Finset.le_inf'_iff]
  exact fun j hj ↦ add_nonneg (hd j hj).1 (hd j hj).2

private noncomputable def farthestFirstState {ι : Type*} [DecidableEq ι] (δ : ι → ι → ℝ)
    {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I) : ℕ → { S : Finset ι // i₀ ∈ S ∧ S ⊆ I }
  | 0 => ⟨{i₀}, Finset.mem_singleton_self i₀, Finset.singleton_subset_iff.mpr hi₀⟩
  | t + 1 =>
    let cur := farthestFirstState δ hi₀ t
    if hRem : (I \ cur.1).Nonempty then
      let ex := Finset.exists_mem_eq_sup' hRem (fun i ↦ assignedDist δ cur.1 ⟨i₀, cur.2.1⟩ i)
      ⟨insert ex.choose cur.1,
        Finset.mem_insert_of_mem cur.2.1,
        Finset.insert_subset (Finset.mem_sdiff.mp ex.choose_spec.1).1 cur.2.2⟩
    else cur

private theorem farthestFirstState_zero {ι : Type*} [DecidableEq ι] (δ : ι → ι → ℝ)
    {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I) :
    (farthestFirstState δ hi₀ 0).1 = {i₀} := rfl

private theorem farthestFirstState_succ_of_nonempty {ι : Type*} [DecidableEq ι] (δ : ι → ι → ℝ)
    {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I) (t : ℕ)
    (hRem : (I \ (farthestFirstState δ hi₀ t).1).Nonempty) :
    (farthestFirstState δ hi₀ (t + 1)).1 =
      insert ((Finset.exists_mem_eq_sup' hRem
        (fun i ↦ assignedDist δ (farthestFirstState δ hi₀ t).1
          ⟨i₀, (farthestFirstState δ hi₀ t).2.1⟩ i)).choose)
        (farthestFirstState δ hi₀ t).1 := by
  simp only [farthestFirstState, hRem, ↓reduceDIte]

/-- Greedy farthest-first `fixedCustomer` subset initialization: starting from any `i₀ ∈ I` and
iteratively inserting `i* ∈ I \ Ihat` maximizing `min_{i' ∈ Ihat} δ(i, i')` (`assignedDist δ`)
for `m` steps (`m + 1 ≤ I.card`, e.g. `m = p^H` for target size `p^H + 1`) yields a chain of
customer subsets ending in a subset of `I` of exact cardinality `m + 1`. -/
theorem exists_farthest_first_customer_subset {ι : Type*} [DecidableEq ι] (δ : ι → ι → ℝ)
    {I : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ I) {m : ℕ} (hm : m + 1 ≤ I.card) :
    ∃ (Ihat : Fin (m + 1) → Finset ι) (hNe : ∀ t, (Ihat t).Nonempty),
      Ihat 0 = {i₀} ∧
      (∀ (t : Fin (m + 1)) (hNext : t.1 + 1 < m + 1),
        ∃ iStar ∈ I \ Ihat t, Ihat ⟨t.1 + 1, hNext⟩ = insert iStar (Ihat t) ∧
          ∀ i ∈ I \ Ihat t,
            assignedDist δ (Ihat t) (hNe t) i ≤ assignedDist δ (Ihat t) (hNe t) iStar) ∧
      Ihat (Fin.last m) ⊆ I ∧ (Ihat (Fin.last m)).card = m + 1 := by
  have hCard : ∀ t : ℕ, t ≤ m → (farthestFirstState δ hi₀ t).1.card = t + 1 := by
    intro t ht
    induction t with
    | zero =>
      rw [farthestFirstState_zero]
      exact Finset.card_singleton i₀
    | succ t ih =>
      have hCardT := ih (Nat.le_of_succ_le ht)
      have hSubT := (farthestFirstState δ hi₀ t).2.2
      have hRemNe : (I \ (farthestFirstState δ hi₀ t).1).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hSubT, hCardT]
        omega)
      let ex := Finset.exists_mem_eq_sup' hRemNe
        (fun i ↦ assignedDist δ (farthestFirstState δ hi₀ t).1
          ⟨i₀, (farthestFirstState δ hi₀ t).2.1⟩ i)
      rw [farthestFirstState_succ_of_nonempty δ hi₀ t hRemNe,
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ex.choose_spec.1).2, hCardT]
  let Ihat : Fin (m + 1) → Finset ι := fun t ↦ (farthestFirstState δ hi₀ t.1).1
  let hNe : ∀ t, (Ihat t).Nonempty := fun t ↦ ⟨i₀, (farthestFirstState δ hi₀ t.1).2.1⟩
  refine ⟨Ihat, hNe, farthestFirstState_zero δ hi₀, fun t hNext ↦ ?_,
    (farthestFirstState δ hi₀ m).2.2, hCard m le_rfl⟩
  have hCardT := hCard t.1 (by omega)
  have hSubT := (farthestFirstState δ hi₀ t.1).2.2
  have hRemNe : (I \ Ihat t).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hSubT, hCardT]
    omega)
  let ex := Finset.exists_mem_eq_sup' hRemNe (fun i ↦ assignedDist δ (Ihat t) (hNe t) i)
  obtain ⟨hiStarRem, hiStarEq⟩ := ex.choose_spec
  refine ⟨ex.choose, hiStarRem, farthestFirstState_succ_of_nonempty δ hi₀ t.1 hRemNe,
    fun i hi ↦ ?_⟩
  rw [← hiStarEq]
  exact Finset.le_sup' (fun i' ↦ assignedDist δ (Ihat t) (hNe t) i') hi

/-- Integer lazy-constraint separation equivalence for `(nPCA2)` on binary `yh` of sum `p h`. -/
theorem npca2_lazy_lifted_cut_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {d : ι → κ → ℝ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) (LB : Fin H → ℝ) (h : Fin H)
    {yh : κ → ℝ} (hyBin : ∀ j, IsBinary (yh j)) (hSum : ∑ j : κ, yh j = (p h : ℝ)) {zh : ℝ} :
    ∃ hS : IsPCenterFeasible Finset.univ (p h) (Finset.univ.filter (fun j ↦ yh j = 1)),
      ((∀ i : ι, ∀ j : κ, cutRhs (fun j' ↦ max (LB h) (d i j')) yh j ≤ zh) ↔
        LB h ≤ zh ∧ maxServiceRadius d (Finset.univ.filter (fun j ↦ yh j = 1))
          (hS.nonempty (hp h)) ≤ zh) :=
  let hS : IsPCenterFeasible Finset.univ (p h) (Finset.univ.filter (fun j ↦ yh j = 1)) :=
    (isPCenterFeasible_iff _ _ _).mpr
      ⟨Finset.subset_univ _, card_filter_eq_of_binary_sum_eq hyBin hSum⟩
  ⟨hS, forall_lifted_cutRhs_le_iff hyBin (hS.nonempty (hp h))⟩

/-- Lifted critical-facility separation for `(nPCA2)`: under `Monotone ((max (LB h) (d i ·)) ∘ π)`
and `yh ≥ 0`, critical index `tStar` satisfies `0 < yh (π tStar)`, maximizes lifted `cutRhs`, and
characterizes cut violation at `(h, i)`. -/
theorem npca2_lifted_critical_separation {ι κ : Type*} [Fintype κ] {m : ℕ} (π : Fin m ≃ κ)
    (d : ι → κ → ℝ) {H : ℕ} (LB : Fin H → ℝ) (h : Fin H) (i : ι)
    (hSort : Monotone ((fun j ↦ max (LB h) (d i j)) ∘ π)) (yh : κ → ℝ) (hy : ∀ j, 0 ≤ yh j)
    (tStar : Fin m) (hLt : ∑ t ∈ Finset.univ.filter (· < tStar), yh (π t) < 1)
    (hLe : 1 ≤ ∑ t ∈ Finset.univ.filter (· ≤ tStar), yh (π t)) (zh : ℝ) :
    0 < yh (π tStar) ∧
      (∀ j : κ, cutRhs (fun j' ↦ max (LB h) (d i j')) yh j ≤
        cutRhs (fun j' ↦ max (LB h) (d i j')) yh (π tStar)) ∧
      ((∃ j : κ, zh < cutRhs (fun j' ↦ max (LB h) (d i j')) yh j) ↔
        zh < cutRhs (fun j' ↦ max (LB h) (d i j')) yh (π tStar)) := by
  obtain ⟨hPos, hMax⟩ :=
    critical_facility_maximizes π (fun j ↦ max (LB h) (d i j)) hSort yh hy tStar hLt hLe
  exact ⟨hPos, hMax, ⟨fun ⟨j, hj⟩ ↦ lt_of_lt_of_le hj (hMax j), fun hViol ↦ ⟨π tStar, hViol⟩⟩⟩

/-- Existence of a separating critical facility `jStar` with `0 < yh jStar` for lifted `(nPCA2)`
cuts at `(h, i)` whenever `yh ≥ 0` and `∑ j, yh j = p h` (`0 < p h`). -/
theorem npca2_exists_lifted_critical_facility {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (d : ι → κ → ℝ) {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h) (LB : Fin H → ℝ) (h : Fin H)
    (i : ι) (yh : κ → ℝ) (hy : ∀ j, 0 ≤ yh j) (hSum : ∑ j : κ, yh j = (p h : ℝ)) (zh : ℝ) :
    ∃ jStar : κ, 0 < yh jStar ∧
      (∀ j : κ, cutRhs (fun j' ↦ max (LB h) (d i j')) yh j ≤
        cutRhs (fun j' ↦ max (LB h) (d i j')) yh jStar) ∧
      ((∃ j : κ, zh < cutRhs (fun j' ↦ max (LB h) (d i j')) yh j) ↔
        zh < cutRhs (fun j' ↦ max (LB h) (d i j')) yh jStar) := by
  have hOneLe : (1 : ℝ) ≤ ∑ j : κ, yh j := by
    rw [hSum]
    exact_mod_cast Nat.succ_le_of_lt (hp h)
  obtain ⟨jStar, hPos, hMax⟩ := exists_critical_facility (fun j ↦ max (LB h) (d i j)) yh hy hOneLe
  exact ⟨jStar, hPos, hMax,
    ⟨fun ⟨j, hj⟩ ↦ lt_of_lt_of_le hj (hMax j), fun hViol ↦ ⟨jStar, hViol⟩⟩⟩

/-! ### Managerial comparison metrics for nested vs. single-period solutions -/

/-- Percentage optimality gap `100 * (zBest - zLb) / zBest` between primal value `zBest` and lower
bound `zLb`. -/
noncomputable def optimalityGap (zBest zLb : ℝ) : ℝ :=
  100 * (zBest - zLb) / zBest

theorem optimalityGap_def (zBest zLb : ℝ) :
    optimalityGap zBest zLb = 100 * (zBest - zLb) / zBest := by rfl

/-- Relative cost of nesting `(∑_h R_A(h, S^h)) / (∑_h d^{h*})` comparing cumulative absolute
regret to the sum of single-period optimal $p$-center radii. -/
noncomputable def relativeCostOfNesting {ι κ : Type*} (d : ι → κ → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (J : Finset κ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty) : ℝ :=
  sumAbsRegret d I hI J p hp hpJ S hS / ∑ h : Fin H, periodPCenterOpt d I hI J p hp hpJ h

theorem relativeCostOfNesting_def {ι κ : Type*} (d : ι → κ → ℝ) (I : Finset ι)
    (hI : I.Nonempty) (J : Finset κ) {H : ℕ} (p : Fin H → ℕ) (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) (S : Fin H → Finset κ) (hS : ∀ h, (S h).Nonempty) :
    relativeCostOfNesting d I hI J p hp hpJ S hS =
      sumAbsRegret d I hI J p hp hpJ S hS /
        ∑ h : Fin H, periodPCenterOpt d I hI J p hp hpJ h := by rfl

/-- When the sum of single-period optimal radii is positive, every nested feasible solution has
nonnegative `relativeCostOfNesting`. -/
theorem relativeCostOfNesting_nonneg {ι κ : Type*} (d : ι → κ → ℝ) {I : Finset ι}
    (hI : I.Nonempty) {J : Finset κ} {H : ℕ} {p : Fin H → ℕ} (hp : ∀ h, 0 < p h)
    (hpJ : ∀ h, p h ≤ J.card) {S : Fin H → Finset κ} (hFeas : IsNestedPCenterFeasible J p S)
    (hSumPos : 0 < ∑ h : Fin H, periodPCenterOpt d I hI J p hp hpJ h) :
    0 ≤ relativeCostOfNesting d I hI J p hp hpJ S
      (fun h ↦ (hFeas.periodFeasible h).nonempty (hp h)) := by
  rw [relativeCostOfNesting_def, sumAbsRegret_def]
  exact div_nonneg
    (Finset.sum_nonneg fun h _ ↦ absRegret_nonneg d hI hp hpJ h (hFeas.periodFeasible h))
    hSumPos.le

/-- Relative increase in distinct open facilities `(|⋃_h SOpt h| - p^H) / p^H` of single-period
solutions `SOpt` compared to the final nested budget `p (Fin.last m)`. -/
noncomputable def relativeFacilityIncrease {κ : Type*} {m : ℕ} (p : Fin (m + 1) → ℕ)
    (SOpt : Fin (m + 1) → Finset κ) : ℝ :=
  by
    classical
    exact (((optFacilityUnion SOpt).card : ℝ) - (p (Fin.last m) : ℝ)) / (p (Fin.last m) : ℝ)

theorem relativeFacilityIncrease_def {κ : Type*} {m : ℕ} (p : Fin (m + 1) → ℕ)
    (SOpt : Fin (m + 1) → Finset κ) :
    relativeFacilityIncrease p SOpt =
      by
        classical
        exact (((optFacilityUnion SOpt).card : ℝ) - (p (Fin.last m) : ℝ)) /
          (p (Fin.last m) : ℝ) := by rfl

/-- Every family of periodwise feasible solutions `SOpt` with `0 < p (Fin.last m)` satisfies
`0 ≤ relativeFacilityIncrease p SOpt`. -/
theorem relativeFacilityIncrease_nonneg {κ : Type*} {J : Finset κ} {m : ℕ}
    {p : Fin (m + 1) → ℕ} (hpLast : 0 < p (Fin.last m)) {SOpt : Fin (m + 1) → Finset κ}
    (hFeas : ∀ h, IsPCenterFeasible J (p h) (SOpt h)) :
    0 ≤ relativeFacilityIncrease p SOpt := by
  classical
  rw [relativeFacilityIncrease_def]
  have hCardLe : (p (Fin.last m) : ℝ) ≤ ((optFacilityUnion SOpt).card : ℝ) := by
    exact_mod_cast budget_le_card_optFacilityUnion hFeas (Fin.last m)
  have hPos : (0 : ℝ) < (p (Fin.last m) : ℝ) := by exact_mod_cast hpLast
  exact div_nonneg (sub_nonneg.mpr hCardLe) hPos.le

/-- Any nested feasible family `S` has zero `relativeFacilityIncrease` (`|⋃_h S h| = p^H`). -/
theorem relativeFacilityIncrease_of_nested_eq_zero {κ : Type*} {J : Finset κ} {m : ℕ}
    {p : Fin (m + 1) → ℕ} {S : Fin (m + 1) → Finset κ}
    (hS : IsNestedPCenterFeasible J p S) :
    relativeFacilityIncrease p S = 0 := by
  classical
  rw [relativeFacilityIncrease_def, card_optFacilityUnion_of_nested (Nat.succ_pos m) hS]
  have hLastEq : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
      Fin.last m := Fin.ext rfl
  rw [hLastEq, sub_self, zero_div]

end Papers.arxiv_2409_11346
