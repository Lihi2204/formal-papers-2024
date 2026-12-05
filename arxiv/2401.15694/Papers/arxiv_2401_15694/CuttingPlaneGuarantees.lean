module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stef Baas, Aleida Braaksma, Richard J.
   Boucherie, "Constrained Markov decision processes for response-adaptive procedures in
   clinical trials with binary outcomes", arXiv:2401.15694 (v1),
   https://arxiv.org/abs/2401.15694. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15694.CuttingPlane
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Optimality Certificates and Infeasibility Detection

This module completes the formalization of Section 3.3 and Algorithm 1
of `arXiv:2401.15694v1`: master-LP lower bounds, $\varepsilon_{\mathrm{tol}}$-optimality and
exact dual-minimizer certificates upon finite termination, positivity of $L(\boldsymbol{\lambda})$
when $V > 0$, dual unboundedness of $L$ on infeasible CMDPs (via LP strong duality on a
minimum-violation auxiliary program), and finite-step detection of infeasibility via
$L(\boldsymbol{\lambda}^*) \le 0$ in at most $3^{|\mathcal{X}|}$ iterations. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15694.cmdpLagrangian_pos_of_optimalValue_pos`: Positivity of
  $L(\boldsymbol{\lambda})$ on $\mathbb{R}_+^{\mathcal{C}}$ whenever the CMDP is feasible with
  $V > 0$, certifying that Algorithm 1's $L(\boldsymbol{\lambda}^*) \le 0$ branch does not fire.
* `Papers.arxiv_2401_15694.kelleyMaster_lower_bound`,
  `Papers.arxiv_2401_15694.kelleyMaster_lower_bound_of_nonneg`,
  `Papers.arxiv_2401_15694.cuttingPlane_eps_optimal_of_gap`,
  `Papers.arxiv_2401_15694.cuttingPlane_exact_min_of_zero_gap`,
  `Papers.arxiv_2401_15694.cuttingPlane_cmdp_kelley_termination_and_optimality`:
  Master-LP lower bounds and combined finite termination + $\varepsilon_{\mathrm{tol}}$-optimality
  (and exact dual minimization for $\varepsilon_{\mathrm{tol}} = 0$) for Algorithm 1.
* `Papers.arxiv_2401_15694.exists_dual_ray_of_infeasible`,
  `Papers.arxiv_2401_15694.cmdpLagrangian_unboundedBelow_of_infeasible`,
  `Papers.arxiv_2401_15694.exists_cmdpLagrangian_nonpos_of_infeasible`,
  `Papers.arxiv_2401_15694.cuttingPlane_infeasible_terminates_nonpos`:
  Dual ray certificate, unboundedness below of $L(\boldsymbol{\lambda})$ on infeasible CMDPs,
  and finite-step infeasibility detection ($L(\boldsymbol{\lambda}^*) \le 0$ within
  $3^{|\mathcal{X}|}$ steps) in Algorithm 1.

## Source correspondence

* Section 3.3 (`CMDP_for_RA_binary_arxiv.tex`, lines 608, 613–635):
  all declarations in this module.
-/

public section

namespace Papers.arxiv_2401_15694

open scoped Matrix

/-! ### 1. Master-LP Lower Bounds and Algorithm 1 Optimality Certificates -/

/-- Whenever a CMDP is feasible with strictly positive optimal value $V > 0$, the Lagrangian dual
$L(\boldsymbol{\lambda})$ is strictly positive for every $\boldsymbol{\lambda} \ge \boldsymbol{0}$,
so Algorithm 1's infeasibility check $L(\boldsymbol{\lambda}^*) \le 0$ never triggers. -/
theorem cmdpLagrangian_pos_of_optimalValue_pos {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc lam : C → ℝ}
    (hlam : ∀ c ∈ Cset, 0 ≤ lam c)
    (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π)
    (hVpos : 0 < cmdpOptimalValue Cset n p q r qc rc Vc) :
    0 < cmdpLagrangian Cset n p q r qc rc Vc lam :=
  hVpos.trans_le (cmdpOptimalValue_le_cmdpLagrangian Cset n hp1 hq hr habs hrc Vc hlam hfeas)

/-- Master-LP lower bound (unconstrained $x_1 \in \mathbb{R}$): if $x_1$ is no larger than any
value $y \in \mathbb{R}$ paired with a nonnegative multiplier vector satisfying all prior Kelley
cuts, then $x_1 \le V$. -/
theorem kelleyMaster_lower_bound {C ι : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π)
    (cuts : Finset ι) (lamHist : ι → C → ℝ) {x₁ : ℝ}
    (hmin : ∀ (y : ℝ) (l : C → ℝ), (∀ c ∈ Cset, 0 ≤ l c) →
      (∀ s ∈ cuts, cmdpLagrangian Cset n p q r qc rc Vc (lamHist s) +
        dotProductBilinear Cset (l - lamHist s)
          (bellmanSubgradient Cset n p q r qc rc Vc (lamHist s)) ≤ y) →
      x₁ ≤ y) :
    x₁ ≤ cmdpOptimalValue Cset n p q r qc rc Vc := by
  obtain ⟨lamStar, hnn, _, hEq⟩ :=
    cmdpDualMin_eq_cmdpOptimalValue Cset n hp12 hp1 hq hr habs hrc hfeas
  refine hmin (cmdpOptimalValue Cset n p q r qc rc Vc) lamStar (fun c _ ↦ hnn c) fun s _ ↦ ?_
  rw [← hEq]
  exact bellmanSubgradient_ineq Cset n hp12 hp1 hq hr qc hrc Vc (lamHist s) lamStar

/-- Master-LP lower bound with Algorithm 1's $x_1 \ge 0$ constraint when $V \ge 0$: if $x_1$
minimizes $y \ge 0$ over nonnegative multipliers satisfying all prior Kelley cuts, then
$x_1 \le V$. -/
theorem kelleyMaster_lower_bound_of_nonneg {C ι : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π)
    (hVnn : 0 ≤ cmdpOptimalValue Cset n p q r qc rc Vc)
    (cuts : Finset ι) (lamHist : ι → C → ℝ) {x₁ : ℝ}
    (hmin : ∀ (y : ℝ) (l : C → ℝ), 0 ≤ y → (∀ c ∈ Cset, 0 ≤ l c) →
      (∀ s ∈ cuts, cmdpLagrangian Cset n p q r qc rc Vc (lamHist s) +
        dotProductBilinear Cset (l - lamHist s)
          (bellmanSubgradient Cset n p q r qc rc Vc (lamHist s)) ≤ y) →
      x₁ ≤ y) :
    x₁ ≤ cmdpOptimalValue Cset n p q r qc rc Vc := by
  obtain ⟨lamStar, hnn, _, hEq⟩ :=
    cmdpDualMin_eq_cmdpOptimalValue Cset n hp12 hp1 hq hr habs hrc hfeas
  refine hmin (cmdpOptimalValue Cset n p q r qc rc Vc) lamStar hVnn (fun c _ ↦ hnn c) fun s _ ↦ ?_
  rw [← hEq]
  exact bellmanSubgradient_ineq Cset n hp12 hp1 hq hr qc hrc Vc (lamHist s) lamStar

/-- $\varepsilon_{\mathrm{tol}}$-optimality certificate for Algorithm 1: given a master-LP lower
bound $x_1 \le V$ and an incumbent dual vector $\boldsymbol{\lambda}_{\mathrm{best}} \ge
\boldsymbol{0}$ satisfying $L(\boldsymbol{\lambda}_{\mathrm{best}}) - x_1 \le
\varepsilon_{\mathrm{tol}}$, the incumbent dual value sandwiches $V$ within
$\varepsilon_{\mathrm{tol}}$. -/
theorem cuttingPlane_eps_optimal_of_gap {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π)
    {x₁ ε_tol : ℝ} {lamBest : C → ℝ} (hlamBest : ∀ c ∈ Cset, 0 ≤ lamBest c)
    (hx₁ : x₁ ≤ cmdpOptimalValue Cset n p q r qc rc Vc)
    (hgap : cmdpLagrangian Cset n p q r qc rc Vc lamBest - x₁ ≤ ε_tol) :
    cmdpOptimalValue Cset n p q r qc rc Vc ≤ cmdpLagrangian Cset n p q r qc rc Vc lamBest ∧
      0 ≤ cmdpLagrangian Cset n p q r qc rc Vc lamBest -
        cmdpOptimalValue Cset n p q r qc rc Vc ∧
      cmdpLagrangian Cset n p q r qc rc Vc lamBest -
        cmdpOptimalValue Cset n p q r qc rc Vc ≤ ε_tol := by
  have hweak := cmdpOptimalValue_le_cmdpLagrangian Cset n hp1 hq hr habs hrc Vc hlamBest hfeas
  exact ⟨hweak, by linarith, by linarith⟩

/-- Exact dual minimization certificate when $\varepsilon_{\mathrm{tol}} = 0$: if $x_1 \le V$ and
$L(\boldsymbol{\lambda}_{\mathrm{best}}) - x_1 \le 0$ for $\boldsymbol{\lambda}_{\mathrm{best}}
\ge \boldsymbol{0}$, then $\boldsymbol{\lambda}_{\mathrm{best}}$ minimizes $L$ over
$\mathbb{R}_+^{\mathcal{C}}$ with $L(\boldsymbol{\lambda}_{\mathrm{best}}) = V$. -/
theorem cuttingPlane_exact_min_of_zero_gap {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π)
    {x₁ : ℝ} {lamBest : C → ℝ} (hlamBest : ∀ c ∈ Cset, 0 ≤ lamBest c)
    (hx₁ : x₁ ≤ cmdpOptimalValue Cset n p q r qc rc Vc)
    (hgap : cmdpLagrangian Cset n p q r qc rc Vc lamBest - x₁ ≤ 0) :
    cmdpLagrangian Cset n p q r qc rc Vc lamBest = cmdpOptimalValue Cset n p q r qc rc Vc ∧
      IsMinOn (cmdpLagrangian Cset n p q r qc rc Vc) {l | ∀ c ∈ Cset, 0 ≤ l c} lamBest := by
  have ⟨hweak, _, hle0⟩ :=
    cuttingPlane_eps_optimal_of_gap Cset n hp1 hq hr habs hrc hfeas hlamBest hx₁ hgap
  have hEq : cmdpLagrangian Cset n p q r qc rc Vc lamBest =
      cmdpOptimalValue Cset n p q r qc rc Vc := by linarith
  refine ⟨hEq, fun l hl ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hl
  rw [hEq]
  exact cmdpOptimalValue_le_cmdpLagrangian Cset n hp1 hq hr habs hrc Vc hl hfeas

/-- Combined Algorithm 1 finite termination and $\varepsilon_{\mathrm{tol}}$-optimality: for a
feasible CMDP and tolerance $\varepsilon_{\mathrm{tol}} \ge 0$, any Kelley cutting-plane run
solving the master LP terminates in at most $3^{|\mathcal{X}|}$ iterations with an incumbent
multiplier $\boldsymbol{\lambda}_{\mathrm{best}} \ge \boldsymbol{0}$ satisfying
$0 \le L(\boldsymbol{\lambda}_{\mathrm{best}}) - V \le \varepsilon_{\mathrm{tol}}$ (and exact
minimality when $\varepsilon_{\mathrm{tol}} = 0$). -/
theorem cuttingPlane_cmdp_kelley_termination_and_optimality {C : Type*} (Cset : Finset C) (n : ℕ)
    {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hfeas : ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π)
    {ε_tol : ℝ} (hε : 0 ≤ ε_tol) (x₁ fStar : ℕ → ℝ) (lam : ℕ → C → ℝ)
    (hlam_nn : ∀ t, ∀ c ∈ Cset, 0 ≤ lam t c)
    (hfStar_le : ∀ t, fStar t ≤ cmdpLagrangian Cset n p q r qc rc Vc (lam t))
    (hfStar_att : ∀ t, ∃ s ≤ t, fStar t = cmdpLagrangian Cset n p q r qc rc Vc (lam s))
    (hx₁_lb : ∀ t, x₁ t ≤ cmdpOptimalValue Cset n p q r qc rc Vc)
    (hCut : ∀ s t, s < t → ε_tol < fStar s - x₁ s →
      cmdpLagrangian Cset n p q r qc rc Vc (lam s) +
        dotProductBilinear Cset (lam t - lam s)
          (bellmanSubgradient Cset n p q r qc rc Vc (lam s)) ≤ x₁ t) :
    ∃ T ≤ 3 ^ numStates n,
      fStar T - x₁ T ≤ ε_tol ∧
      ∃ s ≤ T,
        cmdpLagrangian Cset n p q r qc rc Vc (lam s) = fStar T ∧
        cmdpOptimalValue Cset n p q r qc rc Vc ≤ fStar T ∧
        fStar T - cmdpOptimalValue Cset n p q r qc rc Vc ≤ ε_tol := by
  let done : ℕ → Prop := fun t ↦ fStar t - x₁ t ≤ ε_tol
  have hterm := cuttingPlane_cmdp_kelley_termination Cset n hp12 hp1 hq hr qc hrc Vc hε x₁ fStar
    lam done (fun t _ ↦ hfStar_le t) (fun s t hst hs ↦ hCut s t hst (lt_of_not_ge hs))
    (fun t ht ↦ lt_of_not_ge ht)
  obtain ⟨T, hTle, hTdone⟩ := hterm.2.2.2
  change fStar T - x₁ T ≤ ε_tol at hTdone
  obtain ⟨s, hsT, hfs⟩ := hfStar_att T
  have ⟨hweak, _, hdiff⟩ := cuttingPlane_eps_optimal_of_gap Cset n hp1 hq hr habs hrc hfeas
    (hlam_nn s) (hx₁_lb T) (hfs ▸ hTdone)
  exact ⟨T, hTle, hTdone, s, hsT, hfs.symm, hfs ▸ hweak, hfs ▸ hdiff⟩

/-! ### 2. Infeasibility Dual Unboundedness and Algorithm 1 Infeasibility Detection -/

private abbrev ViolCol (C : Type*) (Cset : Finset C) (n : ℕ) :=
  (Fin (numLPCols n) ⊕ {c // c ∈ Cset}) ⊕ Unit

private noncomputable def cmdpViolMatrix {C : Type*} (Cset : Finset C) (n : ℕ) (idx : StorageMap n)
    (q : ArmCounts → ℝ) (p : ℝ) (r_tilde : C → ArmCounts → ℝ → ℝ) :
    Matrix (Fin (numStates n) ⊕ {c // c ∈ Cset}) (ViolCol C Cset n) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl r, .inl (.inl j) => lpConservationMatrix n idx q p r j
    | .inl _, .inl (.inr _) => 0
    | .inl _, .inr _ => 0
    | .inr c, .inl (.inl j) => lpRewardVec n idx p (r_tilde c.1) j
    | .inr c, .inl (.inr c') => @ite ℝ (c = c') (Classical.propDecidable _) 1 0
    | .inr _, .inr _ => -1

private def cmdpViolCost {C : Type*} (Cset : Finset C) (n : ℕ) : ViolCol C Cset n → ℝ :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private lemma cmdpViolCost_dotProduct {C : Type*} (Cset : Finset C) (n : ℕ)
    (x : ViolCol C Cset n → ℝ) :
    cmdpViolCost Cset n ⬝ᵥ x = x (.inr ()) := by
  classical
  simp [cmdpViolCost, dotProduct, Fintype.sum_sum_type]

/-- Farkas dual ray certificate for an infeasible CMDP: if no $p$-admissible Markov policy
satisfies all constraints, then there exist nonnegative multipliers $\boldsymbol{d} \ge
\boldsymbol{0}$ and $\delta > 0$ such that every $p$-admissible policy incurs weighted constraint
violation at least $\delta$. -/
theorem exists_dual_ray_of_infeasible {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {qc : C → ArmCounts → ℝ} (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hinfeas : ¬ ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    ∃ (d : C → ℝ) (δ : ℝ),
      (∀ c : C, 0 ≤ d c) ∧
      0 < δ ∧
      ∀ π : MarkovPolicy, IsAdmissiblePolicy p π →
        ∑ c ∈ Cset,
          d c * (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) ≤ -δ := by
  classical
  let idx := canonicalStorageMap n
  let r_tilde : C → ArmCounts → ℝ → ℝ := fun c ↦ transformedReward q (qc c) (rc c)
  let A := cmdpViolMatrix Cset n idx q p r_tilde
  let b := cmdpStdRHS Cset n idx Vc
  let cost := cmdpViolCost Cset n
  let π₀ : MarkovPolicy := fun _ ↦ 1 / 2
  let μ₀ := policyOccupancy n idx q p π₀
  have hER : IsAdmissiblePolicy p π₀ := by
    rw [isAdmissiblePolicy_iff]; intro _; dsimp only [π₀]; constructor <;> linarith
  have hμ₀_cons := lpConservationMatrix_mulVec_policyOccupancy n idx hq hER
  have hμ₀_nn := policyOccupancy_nonneg n idx hp1 hq hER
  let t₀ : ℝ := ∑ c : {c // c ∈ Cset}, max 0 (μ₀ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1) - Vc c.1)
  have ht₀_nn : 0 ≤ t₀ := Finset.sum_nonneg fun c _ ↦ le_max_left 0 _
  have ht₀_ge : ∀ c : {c // c ∈ Cset}, μ₀ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1) - Vc c.1 ≤ t₀ :=
    fun c ↦ (le_max_right (0 : ℝ) _).trans
      (Finset.single_le_sum
        (f := fun c' : {c // c ∈ Cset} ↦
          max (0 : ℝ) (μ₀ ⬝ᵥ lpRewardVec n idx p (r_tilde c'.1) - Vc c'.1))
        (fun c' _ ↦ le_max_left (0 : ℝ) _) (Finset.mem_univ c))
  let x₀ : ViolCol C Cset n → ℝ :=
    Sum.elim (Sum.elim μ₀ fun c ↦ t₀ + Vc c.1 - μ₀ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1))
      (fun _ ↦ t₀)
  have hx₀ : LinearProgramming.IsPrimalFeasible A b x₀ := by
    rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨?_, ?_⟩
    · ext (r | c)
      · simpa [A, b, cmdpViolMatrix, cmdpStdRHS_def, x₀, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type] using congrFun hμ₀_cons r
      · simp only [A, b, cmdpViolMatrix, cmdpStdRHS_def, x₀, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply,
          Fintype.sum_unique, neg_mul, one_mul]
        rw [Fintype.sum_eq_single c (fun c' hc' ↦ by simp [hc'.symm])]
        simp only [↓reduceIte, one_mul]
        have hcomm : ∑ j : Fin (numLPCols n), lpRewardVec n idx p (r_tilde c.1) j * μ₀ j =
            ∑ j : Fin (numLPCols n), μ₀ j * lpRewardVec n idx p (r_tilde c.1) j :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        linarith
    · rintro ((j | c) | u)
      · exact hμ₀_nn j
      · simp only [x₀, Sum.elim_inl, Sum.elim_inr]; linarith [ht₀_ge c]
      · exact ht₀_nn
  have hbdd : BddBelow ((cost ⬝ᵥ ·) '' {x | LinearProgramming.IsPrimalFeasible A b x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, LinearProgramming.isPrimalFeasible_iff] at hx
    dsimp only [cost]
    rw [cmdpViolCost_dotProduct]
    exact hx.2 (.inr ())
  obtain ⟨xStar, yStar, hxOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow ⟨x₀, hx₀⟩ hbdd
  have hxFeas := LinearProgramming.isPrimalFeasible_iff.mp hxOpt.isPrimalFeasible
  have htStar_nn : 0 ≤ xStar (.inr ()) := hxFeas.2 (.inr ())
  have htStar_pos : 0 < xStar (.inr ()) := by
    rcases eq_or_lt_of_le htStar_nn with h0 | hpos
    · exfalso
      let μStar : Fin (numLPCols n) → ℝ := fun j ↦ xStar (.inl (.inl j))
      have hLP : IsFeasibleCMDP_LP Cset n idx q p r_tilde Vc μStar := by
        rw [isFeasibleCMDP_LP_def]
        refine ⟨?_, fun c hc ↦ ?_, fun j ↦ hxFeas.2 (.inl (.inl j))⟩
        · ext r
          simpa [A, b, cmdpViolMatrix, cmdpStdRHS_def, μStar, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type] using congrFun hxFeas.1 (.inl r)
        · have hrow := congrFun hxFeas.1 (.inr ⟨c, hc⟩)
          simp only [A, b, cmdpViolMatrix, cmdpStdRHS_def, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, Sum.elim_inr, Matrix.of_apply, Fintype.sum_unique,
            neg_mul, one_mul] at hrow
          rw [Fintype.sum_eq_single (⟨c, hc⟩ : {c // c ∈ Cset}) (fun c' hc' ↦ by simp [hc'.symm])]
            at hrow
          simp only [↓reduceIte, one_mul] at hrow
          have hcomm : ∑ j : Fin (numLPCols n),
              lpRewardVec n idx p (r_tilde c) j * xStar (.inl (.inl j)) =
              μStar ⬝ᵥ lpRewardVec n idx p (r_tilde c) :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          have hs_nn : 0 ≤ xStar (.inl (.inr ⟨c, hc⟩)) := hxFeas.2 (.inl (.inr ⟨c, hc⟩))
          linarith [h0]
      exact hinfeas ⟨occupancyToPolicy n idx p μStar,
        isFeasibleCMDP_occupancyToPolicy Cset n idx hp12 hq habs hrc hLP⟩
    · exact hpos
  let d : C → ℝ := fun c ↦ if hc : c ∈ Cset then -yStar (.inr ⟨c, hc⟩) else 0
  have hDual := hyOpt.isDualFeasible
  have hd_nn : ∀ c : C, 0 ≤ d c := fun c ↦ by
    dsimp only [d]; split_ifs with hc
    · have h := hDual.le (.inl (.inr ⟨c, hc⟩))
      simp only [A, cost, cmdpViolMatrix, cmdpViolCost, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.transpose_apply, Matrix.of_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Sum.elim_inl] at h
      rw [Fintype.sum_eq_single ⟨c, hc⟩ (fun c' hc' ↦ by simp [hc'])] at h
      simp only [↓reduceIte, one_mul] at h
      linarith
    · exact le_rfl
  refine ⟨d, xStar (.inr ()), hd_nn, htStar_pos, fun π hπ ↦ ?_⟩
  let μ := policyOccupancy n idx q p π
  have hμ_nn := policyOccupancy_nonneg n idx hp1 hq hπ
  have hμ_cons := lpConservationMatrix_mulVec_policyOccupancy n idx hq hπ
  have hcol : ∀ j : Fin (numLPCols n),
      ((lpConservationMatrix n idx q p)ᵀ *ᵥ (yStar ∘ Sum.inl)) j ≤
        ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * lpRewardVec n idx p (r_tilde c.1) j := by
    intro j
    have hj := hDual.le (.inl (.inl j))
    simp only [A, cost, cmdpViolMatrix, cmdpViolCost, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl] at hj
    have hneg : ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * lpRewardVec n idx p (r_tilde c.1) j =
        -(∑ c : {c // c ∈ Cset}, lpRewardVec n idx p (r_tilde c.1) j * yStar (.inr c)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change ∑ r : Fin (numStates n), lpConservationMatrix n idx q p r j * yStar (.inl r) ≤ _
    linarith [hneg]
  have hmul : (lpInitialVec n idx) ⬝ᵥ (yStar ∘ Sum.inl) ≤
      ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * (μ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1)) := by
    have h1 : (lpInitialVec n idx) ⬝ᵥ (yStar ∘ Sum.inl) =
        μ ⬝ᵥ ((lpConservationMatrix n idx q p)ᵀ *ᵥ (yStar ∘ Sum.inl)) := by
      rw [← hμ_cons, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1, dotProduct]
    calc ∑ j : Fin (numLPCols n), μ j * ((lpConservationMatrix n idx q p)ᵀ *ᵥ (yStar ∘ Sum.inl)) j
        ≤ ∑ j : Fin (numLPCols n),
            μ j * (∑ c : {c // c ∈ Cset},
              (-yStar (.inr c)) * lpRewardVec n idx p (r_tilde c.1) j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcol j) (hμ_nn j)
      _ = ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * (μ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRHS : b ⬝ᵥ yStar =
      (lpInitialVec n idx) ⬝ᵥ (yStar ∘ Sum.inl) +
        ∑ c : {c // c ∈ Cset}, Vc c.1 * yStar (.inr c) := by
    simp [b, cmdpStdRHS_def, dotProduct, Fintype.sum_sum_type]
  have hDualVal : (lpInitialVec n idx) ⬝ᵥ (yStar ∘ Sum.inl) +
      ∑ c : {c // c ∈ Cset}, Vc c.1 * yStar (.inr c) = xStar (.inr ()) := by
    rw [← hRHS, ← hEq, cmdpViolCost_dotProduct]
  have hsum_eq : ∑ c ∈ Cset, d c * (Vc c - expectedTotalReward n q (r_tilde c) π) =
      ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) *
        (Vc c.1 - μ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1)) := by
    rw [← Finset.sum_coe_sort Cset]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hrew := policyOccupancy_dotProduct_lpRewardVec n idx q p
      ((hrc c.1 c.2).transformedReward q (qc c.1)) hπ
    dsimp only [d, μ, r_tilde]
    rw [dite_eq_left c.2, hrew]
  rw [hsum_eq]
  have halg : ∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) *
        (Vc c.1 - μ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1)) =
      -(∑ c : {c // c ∈ Cset}, Vc c.1 * yStar (.inr c)) -
        (∑ c : {c // c ∈ Cset}, (-yStar (.inr c)) * (μ ⬝ᵥ lpRewardVec n idx p (r_tilde c.1))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- On any infeasible CMDP, the Lagrangian dual function $L(\boldsymbol{\lambda})$ is unbounded
below on the nonnegative orthant $\mathbb{R}_+^{\mathcal{C}}$. -/
theorem cmdpLagrangian_unboundedBelow_of_infeasible {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hinfeas : ¬ ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) (M : ℝ) :
    ∃ lam : C → ℝ, (∀ c : C, 0 ≤ lam c) ∧
      cmdpLagrangian Cset n p q r qc rc Vc lam < M := by
  obtain ⟨d, δ, hd_nn, hδ, hray⟩ :=
    exists_dual_ray_of_infeasible Cset n hp12 hp1 hq habs hrc hinfeas
  obtain ⟨B, hB⟩ := expectedTotalReward_bddAbove_of_isActionAffine n hp1 hq hr
  let s : ℝ := max 0 ((B - M + 1) / δ)
  have hs_nn : 0 ≤ s := le_max_left 0 _
  have hs_ge : (B - M + 1) / δ ≤ s := le_max_right 0 _
  have hsδ : B - M + 1 ≤ s * δ := (div_le_iff₀ hδ).mp hs_ge
  let lam : C → ℝ := fun c ↦ s * d c
  refine ⟨lam, fun c ↦ mul_nonneg hs_nn (hd_nn c), ?_⟩
  let π₀ : MarkovPolicy := fun _ ↦ 1 / 2
  have hER : IsAdmissiblePolicy p π₀ := by
    rw [isAdmissiblePolicy_iff]; intro _; dsimp only [π₀]; constructor <;> linarith
  have hle : cmdpLagrangian Cset n p q r qc rc Vc lam ≤ M - 1 := by
    rw [cmdpLagrangian_def]
    refine csSup_le ⟨_, ⟨π₀, hER, rfl⟩⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    rw [Set.mem_ofPred_eq] at hπ
    rw [expectedTotalReward_lagrangianStepReward Cset n hq]
    have hπB : expectedTotalReward n q r π ≤ B := hB ⟨π, hπ, rfl⟩
    have hsum : ∑ c ∈ Cset, lam c *
        (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) =
        s * ∑ c ∈ Cset, d c *
          (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by dsimp only [lam]; ring
    have hpen : s * ∑ c ∈ Cset, d c *
        (Vc c - expectedTotalReward n q (transformedReward q (qc c) (rc c)) π) ≤ -(s * δ) := by
      have := mul_le_mul_of_nonneg_left (hray π hπ) hs_nn
      linarith
    linarith
  linarith

/-- On any infeasible CMDP, there exists $\boldsymbol{\lambda} \ge \boldsymbol{0}$ with
$L(\boldsymbol{\lambda}) \le 0$. -/
theorem exists_cmdpLagrangian_nonpos_of_infeasible {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hinfeas : ¬ ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π) :
    ∃ lam : C → ℝ, (∀ c : C, 0 ≤ lam c) ∧
      cmdpLagrangian Cset n p q r qc rc Vc lam ≤ 0 := by
  obtain ⟨lam, hnn, hlt⟩ :=
    cmdpLagrangian_unboundedBelow_of_infeasible Cset n hp12 hp1 hq hr habs hrc hinfeas 0
  exact ⟨lam, hnn, hlt.le⟩

/-- Algorithm 1 finite-step infeasibility detection (Section 3.3, line 608 & Algorithm 1 lines
623, 627–631): on an infeasible CMDP, if each non-terminated master-LP iterate $(x_{1,t},
\boldsymbol{\lambda}_t)$ minimizes $x_1 \ge 0$ subject to $\boldsymbol{\lambda} \ge \boldsymbol{0}$
and all prior Kelley cuts, then $x_{1,t} = 0$ on every non-terminated iteration and the algorithm
reaches $L(\boldsymbol{\lambda}_T) \le 0$ (returning $f^* = -\infty$) within at most
$3^{|\mathcal{X}|}$ iterations. -/
theorem cuttingPlane_infeasible_terminates_nonpos {C : Type*} (Cset : Finset C) (n : ℕ) {p : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p ≤ 1) {q : ArmCounts → ℝ} (hq : IsMarginalLikelihood n q)
    {r : ArmCounts → ℝ → ℝ} (hr : IsActionAffine n r) {qc : C → ArmCounts → ℝ}
    (habs : ∀ c ∈ Cset, ∀ x ∈ stateSpace n, q x = 0 → qc c x = 0)
    {rc : C → ArmCounts → ℝ → ℝ} (hrc : ∀ c ∈ Cset, IsActionAffine n (rc c)) {Vc : C → ℝ}
    (hinfeas : ¬ ∃ π : MarkovPolicy, IsFeasibleCMDP Cset n p qc rc Vc π)
    (x₁ : ℕ → ℝ) (lam : ℕ → C → ℝ)
    (hx₁_nn : ∀ t, 0 ≤ x₁ t)
    (hCut : ∀ s t, s < t → 0 < cmdpLagrangian Cset n p q r qc rc Vc (lam s) →
      cmdpLagrangian Cset n p q r qc rc Vc (lam s) +
        dotProductBilinear Cset (lam t - lam s)
          (bellmanSubgradient Cset n p q r qc rc Vc (lam s)) ≤ x₁ t)
    (hMasterMin : ∀ t (y : ℝ) (l : C → ℝ), 0 ≤ y → (∀ c ∈ Cset, 0 ≤ l c) →
      (∀ s < t, 0 < cmdpLagrangian Cset n p q r qc rc Vc (lam s) →
        cmdpLagrangian Cset n p q r qc rc Vc (lam s) +
          dotProductBilinear Cset (l - lam s)
            (bellmanSubgradient Cset n p q r qc rc Vc (lam s)) ≤ y) →
      x₁ t ≤ y) :
    (∀ t, x₁ t = 0) ∧
      ∃ T ≤ 3 ^ numStates n, cmdpLagrangian Cset n p q r qc rc Vc (lam T) ≤ 0 := by
  obtain ⟨lam₀, hlam₀_nn, hL₀⟩ :=
    exists_cmdpLagrangian_nonpos_of_infeasible Cset n hp12 hp1 hq hr habs hrc hinfeas
  have hx₁_zero : ∀ t, x₁ t = 0 := fun t ↦ by
    have hle0 : x₁ t ≤ 0 :=
      hMasterMin t 0 lam₀ le_rfl (fun c _ ↦ hlam₀_nn c) fun s _ _ ↦
        (bellmanSubgradient_ineq Cset n hp12 hp1 hq hr qc hrc Vc (lam s) lam₀).trans hL₀
    exact le_antisymm hle0 (hx₁_nn t)
  let done : ℕ → Prop := fun t ↦ cmdpLagrangian Cset n p q r qc rc Vc (lam t) ≤ 0
  have hterm := cuttingPlane_cmdp_kelley_termination Cset n hp12 hp1 hq hr qc hrc Vc le_rfl
    x₁ (fun t ↦ cmdpLagrangian Cset n p q r qc rc Vc (lam t)) lam done
    (fun _ _ ↦ le_rfl)
    (fun s t hst hs ↦ hCut s t hst (lt_of_not_ge hs))
    (fun t ht ↦ by rw [hx₁_zero t, sub_zero]; exact lt_of_not_ge ht)
  exact ⟨hx₁_zero, hterm.2.2.2⟩

end Papers.arxiv_2401_15694
