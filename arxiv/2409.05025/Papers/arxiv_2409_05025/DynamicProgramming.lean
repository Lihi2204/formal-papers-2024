module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai Doan, Marios Avgeris, Aris Leivadeas,
   Ioannis Lambadaris, Wonjae Shin, "Cooperative Learning-Based Framework for VNF Caching and
   Placement Optimization over Low Earth Orbit Satellite Networks", arXiv:2409.05025 (v1),
   https://arxiv.org/abs/2409.05025v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.BellmanDuality
public import Papers.arxiv_2409_05025.PlacementModel

/-!
# Section IV-A (Part 2): Stochastic DP Bellman Equations, Optimality, and Examples

This module formalizes the stochastic MDP transition kernel, stage cost, Bellman contraction,
value-iteration convergence, $Q^*$–$V^*$ duality, greedy policy optimality, Markov-strategy
optimality, worked Examples 1 and 2, and Section IV-A errata counterexamples of Khai Doan,
Marios Avgeris, Aris Leivadeas, Ioannis Lambadaris, and Wonjae Shin, *Cooperative Learning-Based
Framework for VNF Caching and Placement Optimization over Low Earth Orbit Satellite Networks*
(`arXiv:2409.05025v1`), under standard Lean axioms.

## Main declarations

- `dpArrivalProb`, `dpTransProb`, `dpStageCost`, `dpBellmanOp`, `dpOptimalValue`,
  `dpBellmanQOp`, `dpOptimalQValue`, `dpPolicyValue`, `dpStrategyValue`, `dpGreedyRule`:
  stochastic MDP transition kernel, stage cost, Bellman contraction, fixed-point uniqueness,
  value-iteration convergence, $Q^*$–$V^*$ duality, greedy policy optimality, and Markov-strategy
  optimality via `PaperLib.Probability.Control.BellmanDuality`.
- `ex1InitState`, `ex1Placement`, `ex1BoundedPlacement`, `ex1Placement_feasible`,
  `dpStageCost_ex1Placement`: worked Example 1 placement and feasibility verification.
- `ex2InitState`, `ex2Placement`, `ex2BoundedPlacement`, `ex2Placement_feasible`,
  `dpStageCost_ex2Placement`, `ex2_shiftedComp_values`, `ex2_shiftedStor_values`: worked Example 2
  placement, feasibility, and exact transitioned resource profiles.
- `exists_feasible_not_literalConstraint9`, `zeroStorage_selfChain_feasible`,
  `ex2_literalTransition_inconsistent`, `ex2_line476_arith_discrepancy`,
  `literalSingleBranchBellmanValue`, `literalSingleBranch_lt_bellmanQ_ex1`,
  `literalSingleBranch_lt_bellmanQ_ex2`, `not_summable_mdpStrategyValue_ex1_at_one`:
  counterexamples establishing the Section IV-A statement and example discrepancies.

## Source correspondence

- Section IV-A, Eqs. (4)–(6): `dpArrivalProb`, `dpTransProb`, `dpStageCost`, `dpBellmanOp`,
  `dpOptimalValue`, `dpBellmanQOp`, `dpOptimalQValue`, `dpGreedyRule`,
  `literalSingleBranchBellmanValue`.
- Section IV-A, Example 1 and Constraint (9): `ex1Placement`, `ex1Placement_feasible`,
  `exists_feasible_not_literalConstraint9`, `zeroStorage_selfChain_feasible`.
- Section IV-A, Example 2 and resource transition (i)–(iii): `ex2Placement`,
  `ex2Placement_feasible`, `ex2_shiftedComp_values`, `ex2_shiftedStor_values`,
  `ex2_literalTransition_inconsistent`, `ex2_line476_arith_discrepancy`.

## Formalization Notes

- Section IV-A (`arXiv:2409.05025v1`, clauses (i)–(ii) of the state transition and Example 2,
  lines 440–442 and 476): clause (i) assigns $\tilde{r}_{v,k}, \tilde{z}_{v,k}$ at unshifted slot
  index $k \in [m_f, m_f + d^h_{f,v} - 1]$ whereas clause (ii) shifts by $-1$ to $m - 1$,
  yielding contradictory values at $(v=2, k=1)$ and $(v=1, k=3)$ on Example 2
  (`ex2_literalTransition_inconsistent`); line 476 also misprints $r_{1,3} - 1 = 2 - 1 = 2$
  (`ex2_line476_arith_discrepancy`).
- Section IV-A (`arXiv:2409.05025v1`, Eq. (6) and Eq. (5) at $\gamma = 1$, lines 496–502):
  Eq. (6) omits the summation over
  next states $\tilde{\mathbf{x}}$ (`literalSingleBranchBellmanValue`), strictly underestimating
  the expected Bellman continuation value (`literalSingleBranch_lt_bellmanQ_ex1`,
  `literalSingleBranch_lt_bellmanQ_ex2`); Eq. (5) permits $\gamma = 1$, where positive stage
  costs render the infinite sum non-summable (`not_summable_mdpStrategyValue_ex1_at_one`),
  and indexes the discounted sum from $t = 1$ ($\sum_{t=1}^\infty \gamma^t \mathbb{E}[\cdot]$)
  rather than the $t = 0$ convention $\sum_{t=0}^\infty \gamma^t \mathbb{E}[\cdot]$ used by
  Eq. (6) and `dpPolicyValue`/`dpStrategyValue` (which differ by a factor of $\gamma$ and at
  $\gamma = 0$).
- Section IV-A (`arXiv:2409.05025v1`, Eq. (9), lines 510 and 514):
  even with the line-514 exemption $k \notin [1, \max(1, m_1 - 1)]$, requiring
  $g^h_f \le z_{\phi_k, k}$ for all $k \notin [m_f, m_f + d^h_{f,\phi_k} - 1]$ demands output
  storage of VNF $f$ at slots outside its holding window, rejecting feasible placements at
  $k = 3 \notin \{1\}$ when $z_{\phi_3, 3} = 0 < g^1_1 = 1$
  (`exists_feasible_not_literalConstraint9`) and rejecting zero-storage back-to-back
  same-satellite chaining at $k = 2 \notin \{1\}$ (`zeroStorage_selfChain_feasible`).
-/

public section

namespace Papers.arxiv_2409_05025

open scoped BigOperators
open Filter Matrix Topology

section StochasticMDPAndBellman

/-- One-step stochastic request arrival probability distribution on
`Option (Fin spec.sfcCount × Fin spec.satCount)`. -/
def dpArrivalProb (spec : LSNSpec)
    (req : Option (Fin spec.sfcCount × Fin spec.satCount)) : ℝ :=
  match req with
  | none => 1 - spec.reqProb
  | some (h, n) => spec.reqProb * spec.requesterProb n * spec.sfcProb h

/-- Unfolding formula for `dpArrivalProb`. -/
lemma dpArrivalProb_def (spec : LSNSpec)
    (req : Option (Fin spec.sfcCount × Fin spec.satCount)) :
    dpArrivalProb spec req =
      match req with
      | none => 1 - spec.reqProb
      | some (h, n) => spec.reqProb * spec.requesterProb n * spec.sfcProb h := by rfl

/-- Evaluation of `dpArrivalProb` on the idle outcome `none`. -/
@[simp, grind =]
lemma dpArrivalProb_none (spec : LSNSpec) : dpArrivalProb spec none = 1 - spec.reqProb := by rfl

/-- Evaluation of `dpArrivalProb` on an arriving request `some (h, n)`. -/
@[simp, grind =]
lemma dpArrivalProb_some (spec : LSNSpec) (h : Fin spec.sfcCount) (n : Fin spec.satCount) :
    dpArrivalProb spec (some (h, n)) =
      spec.reqProb * spec.requesterProb n * spec.sfcProb h := by rfl

/-- Under `IsArrivalDist spec`, `dpArrivalProb spec` is a finite probability distribution. -/
theorem isProbDist_dpArrivalProb {spec : LSNSpec} (hdist : IsArrivalDist spec) :
    ProbabilityTheory.IsProbDist (dpArrivalProb spec) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun req ↦ ?_, ?_⟩
  · cases req with
    | none => simp [hdist.reqProb_le_one]
    | some hn =>
      exact mul_nonneg (mul_nonneg hdist.reqProb_nonneg (hdist.requesterProb_dist.nonneg hn.2))
        (hdist.sfcProb_dist.nonneg hn.1)
  · rw [Fintype.sum_option, dpArrivalProb_none, Fintype.sum_prod_type]
    have hsum : (∑ h : Fin spec.sfcCount, ∑ n : Fin spec.satCount,
        dpArrivalProb spec (some (h, n))) = spec.reqProb := by
      calc
        ∑ h, ∑ n, spec.reqProb * spec.requesterProb n * spec.sfcProb h
            = ∑ h, (spec.reqProb * ∑ n, spec.requesterProb n) * spec.sfcProb h := by
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = ∑ h, spec.reqProb * spec.sfcProb h := by simp [hdist.requesterProb_dist.sum_eq_one]
        _ = spec.reqProb * ∑ h, spec.sfcProb h := (Finset.mul_sum _ _ _).symm
        _ = spec.reqProb := by simp [hdist.sfcProb_dist.sum_eq_one]
    rw [hsum]; ring

/-- One-step MDP transition probability $\mathcal{P}\{\mathbf{x} \to_a \tilde{\mathbf{x}}\}$
from state `x` under bounded action `a` to state `x'`. -/
noncomputable def dpTransProb (spec : LSNSpec) (x : DPState spec)
    (a : BoundedPlacement spec) (x' : DPState spec) : ℝ := by
  classical
  exact if x'.compAvail = (dpNextResources spec x a).1 ∧
      x'.storAvail = (dpNextResources spec x a).2 then
    dpArrivalProb spec x'.request
  else 0

/-- Unfolding formula for `dpTransProb`. -/
lemma dpTransProb_def (spec : LSNSpec) (x : DPState spec) (a : BoundedPlacement spec)
    (x' : DPState spec) :
    dpTransProb spec x a x' =
      (by classical exact
        if x'.compAvail = (dpNextResources spec x a).1 ∧
            x'.storAvail = (dpNextResources spec x a).2 then
          dpArrivalProb spec x'.request
        else 0) := by rfl

/-- Evaluation of `dpTransProb` at the canonical next state `dpNextState spec x a req`. -/
@[simp, grind =]
lemma dpTransProb_dpNextState (spec : LSNSpec) (x : DPState spec) (a : BoundedPlacement spec)
    (req : Option (Fin spec.sfcCount × Fin spec.satCount)) :
    dpTransProb spec x a (dpNextState spec x a req) = dpArrivalProb spec req := by
  classical
  simp [dpTransProb_def spec x a]

/-- `dpTransProb` vanishes whenever `x'` disagrees with `dpNextResources spec x a`. -/
lemma dpTransProb_of_ne (spec : LSNSpec) (x : DPState spec) (a : BoundedPlacement spec)
    {x' : DPState spec}
    (hne : x'.compAvail ≠ (dpNextResources spec x a).1 ∨
      x'.storAvail ≠ (dpNextResources spec x a).2) :
    dpTransProb spec x a x' = 0 := by
  classical
  have hnot : ¬ (x'.compAvail = (dpNextResources spec x a).1 ∧
      x'.storAvail = (dpNextResources spec x a).2) := by tauto
  simp [dpTransProb, hnot]

/-- Infeasible active placements induce the exact same transition kernel row as `none`. -/
lemma dpTransProb_some_of_not_feasible (spec : LSNSpec) (x : DPState spec)
    (b : BoundedActivePlacement spec) (hnot : ¬ PlacementFeasible spec x b.toActivePlacement)
    (x' : DPState spec) :
    dpTransProb spec x (some b) x' = dpTransProb spec x none x' := by
  classical
  rcases x' with ⟨c', s', r'⟩
  simp [dpTransProb_def, dpNextResources_some_of_not_feasible spec x b hnot]

/-- Under `IsArrivalDist spec`, `dpTransProb spec` is a finite-state MDP transition kernel. -/
theorem isMDPTransitionKernel_dpTransProb {spec : LSNSpec} (hdist : IsArrivalDist spec) :
    ProbabilityTheory.IsMDPTransitionKernel (dpTransProb spec) := by
  classical
  rw [ProbabilityTheory.isMDPTransitionKernel_iff]
  have hp := isProbDist_dpArrivalProb hdist
  intro a
  refine ⟨fun x x' ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [dpTransProb]
    split_ifs
    · exact hp.nonneg x'.request
    · exact le_rfl
  · have hsplit :
        ∀ (c : (v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.compCap v + 1))
          (z : (v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.storCap v + 1)),
          (if c = (dpNextResources spec x a).1 ∧ z = (dpNextResources spec x a).2 then
              (1 : ℝ) else 0) =
            if c = (dpNextResources spec x a).1 then
              (if z = (dpNextResources spec x a).2 then 1 else 0) else 0 := fun c z ↦ by
        by_cases hc : c = (dpNextResources spec x a).1 <;>
          by_cases hz : z = (dpNextResources spec x a).2 <;> simp [hc, hz]
    calc
      ∑ x' : DPState spec, dpTransProb spec x a x'
          = ∑ t : ((v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.compCap v + 1)) ×
              ((v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.storCap v + 1)) ×
              Option (Fin spec.sfcCount × Fin spec.satCount),
              dpTransProb spec x a ((dpStateEquiv spec).symm t) :=
            (Equiv.sum_comp (dpStateEquiv spec).symm _).symm
      _ = ∑ c, ∑ z, ∑ req,
            if c = (dpNextResources spec x a).1 ∧ z = (dpNextResources spec x a).2 then
              dpArrivalProb spec req else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun req _ ↦ rfl
      _ = ∑ c, ∑ z,
            if c = (dpNextResources spec x a).1 ∧ z = (dpNextResources spec x a).2 then
              ∑ req, dpArrivalProb spec req else 0 := by
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ c, ∑ z,
            if c = (dpNextResources spec x a).1 then
              (if z = (dpNextResources spec x a).2 then (1 : ℝ) else 0) else 0 := by
            simp only [hp.sum_eq_one]
            exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun z _ ↦ hsplit c z
      _ = 1 := by simp [Finset.sum_ite_eq']

/-- Stage cost $\mathcal{C}(\mathbf{x}, a)$: `0` when idle, $C_p$ on rejection,
$|\boldsymbol{\phi}|$ on feasible service, and $\max(C_p, K) + 1$ on infeasible service. -/
noncomputable def dpStageCost (spec : LSNSpec) (x : DPState spec)
    (a : BoundedPlacement spec) : ℝ := by
  classical
  exact match a with
  | none => if x.request.isNone then 0 else spec.penaltyCost
  | some b =>
    if PlacementFeasible spec x b.toActivePlacement then (b.delaySub.val + 1 : ℝ)
    else max spec.penaltyCost (spec.maxDelayTol : ℝ) + 1

/-- Unfolding formula for `dpStageCost` on `none`. -/
@[simp, grind =]
lemma dpStageCost_none (spec : LSNSpec) (x : DPState spec) :
    dpStageCost spec x none = if x.request.isNone then 0 else spec.penaltyCost := by rfl

/-- Evaluation of `dpStageCost` on `none` when no request is present. -/
lemma dpStageCost_none_of_none (spec : LSNSpec) {x : DPState spec} (hx : x.request = none) :
    dpStageCost spec x none = 0 := by simp [dpStageCost_none spec, hx]

/-- Evaluation of `dpStageCost` on `none` when a request is present. -/
lemma dpStageCost_none_of_some (spec : LSNSpec) {x : DPState spec}
    {req : Fin spec.sfcCount × Fin spec.satCount} (hx : x.request = some req) :
    dpStageCost spec x none = spec.penaltyCost := by simp [dpStageCost_none spec, hx]

/-- Evaluation of `dpStageCost` on a feasible active placement `some b`. -/
@[grind =]
lemma dpStageCost_some_of_feasible (spec : LSNSpec) {x : DPState spec}
    {b : BoundedActivePlacement spec} (hfeas : PlacementFeasible spec x b.toActivePlacement) :
    dpStageCost spec x (some b) = (b.delaySub.val + 1 : ℝ) := by
  dsimp only [dpStageCost]
  have _ := spec.penaltyCost
  exact ite_eq_left hfeas

/-- Evaluation of `dpStageCost` on an infeasible active placement `some b`. -/
@[grind =]
lemma dpStageCost_some_of_not_feasible (spec : LSNSpec) {x : DPState spec}
    {b : BoundedActivePlacement spec} (hnot : ¬ PlacementFeasible spec x b.toActivePlacement) :
    dpStageCost spec x (some b) = max spec.penaltyCost (spec.maxDelayTol : ℝ) + 1 := by
  dsimp only [dpStageCost]
  have _ := spec.penaltyCost
  exact ite_eq_right hnot

/-- Whenever `0 ≤ spec.penaltyCost`, every stage cost is nonnegative. -/
lemma dpStageCost_nonneg {spec : LSNSpec} (hpen : 0 ≤ spec.penaltyCost)
    (x : DPState spec) (a : BoundedPlacement spec) : 0 ≤ dpStageCost spec x a := by
  cases a with
  | none => cases hreq : x.request <;> simp [hreq, hpen]
  | some b =>
    by_cases hfeas : PlacementFeasible spec x b.toActivePlacement
    · rw [dpStageCost_some_of_feasible spec hfeas]; positivity
    · rw [dpStageCost_some_of_not_feasible spec hfeas]
      have : (0 : ℝ) ≤ max spec.penaltyCost (spec.maxDelayTol : ℝ) := le_max_of_le_left hpen
      linarith

/-- Whenever `1 ≤ spec.penaltyCost` and `x.request = some req`, every stage cost is $\ge 1$. -/
lemma dpStageCost_ge_one_of_request_some {spec : LSNSpec} (hpen : 1 ≤ spec.penaltyCost)
    {x : DPState spec} {req : Fin spec.sfcCount × Fin spec.satCount} (hx : x.request = some req)
    (a : BoundedPlacement spec) : 1 ≤ dpStageCost spec x a := by
  cases a with
  | none => rw [dpStageCost_none_of_some spec hx]; exact hpen
  | some b =>
    by_cases hfeas : PlacementFeasible spec x b.toActivePlacement
    · rw [dpStageCost_some_of_feasible spec hfeas]
      have : (0 : ℝ) ≤ b.delaySub.val := Nat.cast_nonneg _; linarith
    · rw [dpStageCost_some_of_not_feasible spec hfeas]
      have : 1 ≤ max spec.penaltyCost (spec.maxDelayTol : ℝ) := le_max_of_le_left hpen; linarith

/-- Infeasible active placements strictly exceed `none` in cost when `0 ≤ spec.penaltyCost`. -/
lemma dpStageCost_none_lt_some_of_not_feasible {spec : LSNSpec} (hpen : 0 ≤ spec.penaltyCost)
    {x : DPState spec} {b : BoundedActivePlacement spec}
    (hnot : ¬ PlacementFeasible spec x b.toActivePlacement) :
    dpStageCost spec x none < dpStageCost spec x (some b) := by
  rw [dpStageCost_some_of_not_feasible spec hnot]
  cases hreq : x.request with
  | none =>
    rw [dpStageCost_none_of_none spec hreq]
    have : 0 ≤ max spec.penaltyCost (spec.maxDelayTol : ℝ) := le_max_of_le_left hpen; linarith
  | some req =>
    rw [dpStageCost_none_of_some spec hreq]
    have : spec.penaltyCost ≤ max spec.penaltyCost (spec.maxDelayTol : ℝ) := le_max_left _ _
    linarith

/-- Bellman state-value operator for the LSN VNF placement MDP. -/
noncomputable def dpBellmanOp (spec : LSNSpec) (γ : ℝ) : (DPState spec → ℝ) → (DPState spec → ℝ) :=
  ProbabilityTheory.mdpBellmanValueOp (dpTransProb spec) (dpStageCost spec) γ

/-- Optimal discounted DP value function $J^*(\mathbf{x})$. -/
noncomputable def dpOptimalValue (spec : LSNSpec) (γ : ℝ) : DPState spec → ℝ :=
  ProbabilityTheory.mdpOptimalValue (dpTransProb spec) (dpStageCost spec) γ

/-- Bellman state-action $Q$-operator for the LSN VNF placement MDP. -/
noncomputable def dpBellmanQOp (spec : LSNSpec) (γ : ℝ) :
    (DPState spec × BoundedPlacement spec → ℝ) → (DPState spec × BoundedPlacement spec → ℝ) :=
  ProbabilityTheory.mdpBellmanQOp (dpTransProb spec) (dpStageCost spec) γ

/-- Optimal discounted state-action $Q$-value function. -/
noncomputable def dpOptimalQValue (spec : LSNSpec) (γ : ℝ) :
    DPState spec × BoundedPlacement spec → ℝ :=
  ProbabilityTheory.mdpOptimalQValue (dpTransProb spec) (dpStageCost spec) γ

/-- Infinite-horizon discounted policy value $V^\pi$. -/
noncomputable def dpPolicyValue (spec : LSNSpec) (γ : ℝ)
    (π : Matrix (DPState spec) (BoundedPlacement spec) ℝ) : DPState spec → ℝ :=
  ProbabilityTheory.mdpPolicyValue (dpTransProb spec) (dpStageCost spec) γ π

/-- Infinite-horizon discounted strategy value $V^\sigma$. -/
noncomputable def dpStrategyValue (spec : LSNSpec) (γ : ℝ)
    (σ : ℕ → Matrix (DPState spec) (BoundedPlacement spec) ℝ) : DPState spec → ℝ :=
  ProbabilityTheory.mdpStrategyValue (dpTransProb spec) (dpStageCost spec) γ σ

/-- Greedy deterministic placement rule $d^*$ attaining $\min_a Q^*(x, a)$. -/
noncomputable def dpGreedyRule (spec : LSNSpec) (γ : ℝ) : DPState spec → BoundedPlacement spec :=
  ProbabilityTheory.mdpGreedyRule (dpTransProb spec) (dpStageCost spec) γ

/-- Unfolding formula for `dpBellmanOp`. -/
lemma dpBellmanOp_def (spec : LSNSpec) (γ : ℝ) (V : DPState spec → ℝ) (x : DPState spec) :
    dpBellmanOp spec γ V x = Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ dpStageCost spec x a + γ * ∑ x', dpTransProb spec x a x' * V x') := by rfl

/-- Contraction property of `dpBellmanOp spec γ` for $0 \le \gamma < 1$ under `IsArrivalDist`. -/
theorem contractingWith_dpBellmanOp {spec : LSNSpec} (hdist : IsArrivalDist spec)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : ContractingWith ⟨γ, hγ₀⟩ (dpBellmanOp spec γ) :=
  ProbabilityTheory.contractingWith_mdpBellmanValueOp
    (isMDPTransitionKernel_dpTransProb hdist) (dpStageCost spec) hγ₀ hγ₁

/-- Bellman optimality fixed-point equation $B J^* = J^*$ with full next-state expectation. -/
theorem dpBellmanOp_dpOptimalValue {spec : LSNSpec} (hdist : IsArrivalDist spec)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    dpBellmanOp spec γ (dpOptimalValue spec γ) = dpOptimalValue spec γ :=
  ProbabilityTheory.mdpBellmanValueOp_mdpOptimalValue
    (isMDPTransitionKernel_dpTransProb hdist) (dpStageCost spec) hγ₀ hγ₁

/-- Uniqueness of the Bellman fixed point for `dpBellmanOp spec γ`. -/
theorem eq_dpOptimalValue_of_fixedPt {spec : LSNSpec} (hdist : IsArrivalDist spec)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {V : DPState spec → ℝ}
    (hV : dpBellmanOp spec γ V = V) : V = dpOptimalValue spec γ :=
  ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt
    (isMDPTransitionKernel_dpTransProb hdist) (dpStageCost spec) hγ₀ hγ₁ hV

/-- Value-iteration convergence `(dpBellmanOp spec γ)^[n] V₀ → dpOptimalValue spec γ`. -/
theorem tendsto_iterate_dpBellmanOp {spec : LSNSpec} (hdist : IsArrivalDist spec)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (V₀ : DPState spec → ℝ) :
    Tendsto (fun n : ℕ ↦ (dpBellmanOp spec γ)^[n] V₀) atTop (𝓝 (dpOptimalValue spec γ)) :=
  ProbabilityTheory.tendsto_iterate_mdpBellmanValueOp
    (isMDPTransitionKernel_dpTransProb hdist) (dpStageCost spec) hγ₀ hγ₁ V₀

/-- Exact $V^*$–$Q^*$ duality: $J^*(x) = \min_{a} Q^*(x, a)$. -/
theorem dpOptimalValue_eq_inf_dpOptimalQValue {spec : LSNSpec} (hdist : IsArrivalDist spec)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : DPState spec) :
    dpOptimalValue spec γ x =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ dpOptimalQValue spec γ (x, a)) :=
  ProbabilityTheory.mdpOptimalValue_eq_inf_mdpOptimalQValue
    (isMDPTransitionKernel_dpTransProb hdist) (dpStageCost spec) hγ₀ hγ₁ x

/-- Exact $Q^*$–$V^*$ duality. -/
theorem dpOptimalQValue_eq_cost_add_mul_sum_dpOptimalValue {spec : LSNSpec}
    (hdist : IsArrivalDist spec) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (x : DPState spec) (a : BoundedPlacement spec) :
    dpOptimalQValue spec γ (x, a) =
      dpStageCost spec x a + γ * ∑ x', dpTransProb spec x a x' * dpOptimalValue spec γ x' :=
  ProbabilityTheory.mdpOptimalQValue_eq_cost_add_mul_sum_mdpOptimalValue
    (isMDPTransitionKernel_dpTransProb hdist) (dpStageCost spec) hγ₀ hγ₁ x a

/-- Stationary greedy policy optimality: `dpGreedyRule spec γ` achieves `dpOptimalValue spec γ`. -/
theorem dpPolicyValue_dpGreedyRule {spec : LSNSpec} (hdist : IsArrivalDist spec)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    dpPolicyValue spec γ (ProbabilityTheory.deterministicPolicyMatrix (dpGreedyRule spec γ)) =
      dpOptimalValue spec γ :=
  ProbabilityTheory.mdpPolicyValue_mdpGreedyRule
    (isMDPTransitionKernel_dpTransProb hdist) (dpStageCost spec) hγ₀ hγ₁

/-- Exact infimum optimality over all randomized stationary policies. -/
theorem dpOptimalValue_eq_sInf_dpPolicyValue {spec : LSNSpec} (hdist : IsArrivalDist spec)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : DPState spec) :
    dpOptimalValue spec γ x = sInf ((fun π ↦ dpPolicyValue spec γ π x) ''
      {π : Matrix (DPState spec) (BoundedPlacement spec) ℝ |
        ProbabilityTheory.IsStochasticMatrix π}) :=
  ProbabilityTheory.mdpOptimalValue_eq_sInf_mdpPolicyValue
    (isMDPTransitionKernel_dpTransProb hdist) (dpStageCost spec) hγ₀ hγ₁ x

/-- Exact infimum optimality over all nonstationary Markov strategies. -/
theorem dpOptimalValue_eq_sInf_dpStrategyValue {spec : LSNSpec} (hdist : IsArrivalDist spec)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : DPState spec) :
    dpOptimalValue spec γ x = sInf ((fun σ ↦ dpStrategyValue spec γ σ x) ''
      {σ : ℕ → Matrix (DPState spec) (BoundedPlacement spec) ℝ |
        ProbabilityTheory.IsMarkovStrategy σ}) :=
  ProbabilityTheory.mdpOptimalValue_eq_sInf_mdpStrategyValue
    (isMDPTransitionKernel_dpTransProb hdist) (dpStageCost spec) hγ₀ hγ₁ x

/-- Whenever `0 ≤ spec.penaltyCost`, every greedy action selected by `dpGreedyRule spec γ` is
either `none` or a feasible active placement. -/
theorem dpGreedyRule_feasible_or_none {spec : LSNSpec} (hdist : IsArrivalDist spec)
    (hpen : 0 ≤ spec.penaltyCost) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (x : DPState spec) :
    dpGreedyRule spec γ x = none ∨
      ∃ b : BoundedActivePlacement spec,
        dpGreedyRule spec γ x = some b ∧ PlacementFeasible spec x b.toActivePlacement := by
  cases hact : dpGreedyRule spec γ x with
  | none => exact Or.inl rfl
  | some b =>
    refine Or.inr ⟨b, rfl, ?_⟩
    by_contra hnot
    have hq_min : dpOptimalQValue spec γ (x, dpGreedyRule spec γ x) =
        Finset.univ.inf' Finset.univ_nonempty (fun a ↦ dpOptimalQValue spec γ (x, a)) :=
      ProbabilityTheory.mdpOptimalQValue_mdpGreedyRule (dpTransProb spec) (dpStageCost spec) γ x
    have hq_le : dpOptimalQValue spec γ (x, some b) ≤ dpOptimalQValue spec γ (x, none) := by
      rw [← hact, hq_min]; exact Finset.inf'_le _ (Finset.mem_univ none)
    have hnone_lt : dpOptimalQValue spec γ (x, none) < dpOptimalQValue spec γ (x, some b) := by
      rw [dpOptimalQValue_eq_cost_add_mul_sum_dpOptimalValue hdist hγ₀ hγ₁ x none,
        dpOptimalQValue_eq_cost_add_mul_sum_dpOptimalValue hdist hγ₀ hγ₁ x (some b)]
      have hsum : (∑ x', dpTransProb spec x none x' * dpOptimalValue spec γ x') =
          ∑ x', dpTransProb spec x (some b) x' * dpOptimalValue spec γ x' :=
        Finset.sum_congr rfl fun x' _ ↦ by
          rw [dpTransProb_some_of_not_feasible spec x b hnot x']
      rw [hsum]; linarith [dpStageCost_none_lt_some_of_not_feasible hpen hnot]
    linarith

end StochasticMDPAndBellman

section WorkedExamplesAndErrata

private lemma getElem_val_eq_of_map_val_eq_two {n : ℕ} {l : List (Fin n)}
    (h : l.map Fin.val = [0, 1]) {i : ℕ} (hi : i < l.length) :
    l[i].val = if i = 0 then 0 else 1 := by
  have hlen : l.length = 2 := by simpa using congr_arg List.length h
  have hget : (l.map Fin.val)[i]'(by simpa using hi) =
      ([0, 1] : List ℕ)[i]'(by simp; omega) := by
    simp [h]
  rw [List.getElem_map] at hget
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simpa using hget

private lemma fin_val_one_of_one_lt {N : ℕ} [NeZero N] (h : 1 < N) :
    ((1 : Fin N) : ℕ) = 1 := by
  simp [Nat.mod_eq_of_lt h]

/-- Maximum delay tolerance $K = 4$ for `ex1LSNSpec`. -/
lemma maxDelayTol_ex1LSNSpec : ex1LSNSpec.maxDelayTol = 4 := by
  apply le_antisymm
  · rw [LSNSpec.maxDelayTol_def]
    exact Finset.sup'_le _ _ fun h _ ↦ by rw [ex1LSNSpec_chains_delayTol h]
  · simpa [ex1LSNSpec_chains_delayTol] using ex1LSNSpec.delayTol_le_maxDelayTol 0

/-- Initial DP state on `ex1LSNSpec` with full capacities and requester `0` requesting SFC `0`. -/
@[expose] noncomputable def ex1InitState : DPState ex1LSNSpec :=
  fullCapacityState ex1LSNSpec (some (0, 0))

/-- Unfolding formula for `ex1InitState`. -/
lemma ex1InitState_def : ex1InitState = fullCapacityState ex1LSNSpec (some (0, 0)) := rfl

/-- Two-satellite worked placement $\mathbf{p} = (\{0, 0, 1, 1\}, \{1, 3\})$ on `ex1LSNSpec`. -/
noncomputable def ex1Placement : ActivePlacement ex1LSNSpec 0 where
  path := [0, 0, 1, 1]
  path_nonempty := by decide
  execSlots f := if f.val = 0 then 1 else 3

/-- Bounded DP action wrapper for `ex1Placement`. -/
@[expose] noncomputable def ex1BoundedPlacement : BoundedActivePlacement ex1LSNSpec where
  sfc := 0
  delaySub := ⟨3, by have := maxDelayTol_ex1LSNSpec; omega⟩
  path i := if i.val < 2 then 0 else 1
  execSlot f := ⟨if f.val = 0 then 1 else 3, by have := maxDelayTol_ex1LSNSpec; split_ifs <;> omega⟩

/-- `ex1BoundedPlacement.toActivePlacement` coincides with `ex1Placement`. -/
lemma ex1BoundedPlacement_toActivePlacement :
    ex1BoundedPlacement.toActivePlacement = ex1Placement := by
  ext1
  · refine List.ext_getElem (by simp [ex1Placement, ex1BoundedPlacement]) fun i hi1 hi2 ↦ ?_
    simp only [BoundedActivePlacement.toActivePlacement_path, ex1Placement, ex1BoundedPlacement,
      List.getElem_ofFn]
    have h4 : i < 4 := by simpa [ex1Placement] using hi2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  · funext f; rfl

/-- Length of `ex1Placement` is $4$. -/
lemma ex1Placement_length : ex1Placement.path.length = 4 := by rfl

private lemma ex1Placement_execSlots_zero (f : Fin (ex1LSNSpec.chains 0).vnfs.length)
    (hf : f.val = 0) : ex1Placement.execSlots f = 1 := by simp [ex1Placement, hf]

private lemma ex1Placement_execSlots_one (f : Fin (ex1LSNSpec.chains 0).vnfs.length)
    (hf : f.val = 1) : ex1Placement.execSlots f = 3 := by simp [ex1Placement, hf]

private lemma ex1Placement_feasible_of (x : DPState ex1LSNSpec) (hx : x.request = some (0, 0))
    (hr1 : 1 ≤ x.comp 0 ⟨0, by have := maxDelayTol_ex1LSNSpec; omega⟩)
    (hr3 : 1 ≤ x.comp 1 ⟨2, by have := maxDelayTol_ex1LSNSpec; omega⟩)
    (hz2 : 1 ≤ x.stor 0 ⟨1, by have := maxDelayTol_ex1LSNSpec; omega⟩)
    (hz4 : 1 ≤ x.stor 1 ⟨3, by have := maxDelayTol_ex1LSNSpec; omega⟩) :
    PlacementFeasible ex1LSNSpec x ex1Placement := by
  have hlen : (ex1LSNSpec.chains 0).vnfs.length = 2 := ex1LSNSpec_chains_length 0
  refine ⟨0, hx, rfl, by rw [ex1LSNSpec_chains_delayTol]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro f; rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf <;>
      simp [outputStorageStart_def, ex1Placement, ex1LSNSpec_chains_execTime, hf]
  · intro f hf
    have h0 : f.val = 0 := by omega
    have h1 : (⟨f.val + 1, hf⟩ : Fin (ex1LSNSpec.chains 0).vnfs.length).val = 1 := by simp [h0]
    rw [outputStorageStart_def, ex1Placement_execSlots_zero f h0, ex1LSNSpec_chains_execTime,
      ex1Placement_execSlots_one _ h1]
    omega
  · intro _; simp [outputStorageStart_def, ex1Placement, hlen, ex1LSNSpec_chains_execTime]
  · intro f k hk1 hk2
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf
    · rw [outputStorageStart_def, ex1Placement_execSlots_zero f hf,
        ex1LSNSpec_chains_execTime] at hk2
      rw [ex1Placement_execSlots_zero f hf] at hk1 ⊢
      obtain rfl : k = 1 := by omega
      rfl
    · rw [outputStorageStart_def, ex1Placement_execSlots_one f hf,
        ex1LSNSpec_chains_execTime] at hk2
      rw [ex1Placement_execSlots_one f hf] at hk1 ⊢
      obtain rfl : k = 3 := by omega
      rfl
  · intro f k hk1 hk2 hlt
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf
    · rw [outputStorageStart_def, ex1Placement_execSlots_zero f hf,
        ex1LSNSpec_chains_execTime] at hk2
      rw [ex1Placement_execSlots_zero f hf] at hk1
      obtain rfl : k = 1 := by omega
      rfl
    · rw [outputStorageStart_def, ex1Placement_execSlots_one f hf,
        ex1LSNSpec_chains_execTime] at hk2
      rw [ex1Placement_execSlots_one f hf] at hk1
      obtain rfl : k = 3 := by omega
      rfl
  · intro f k hk1 hk2 hkK hlo hhi
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf
    · rw [outputStorageStart_def, ex1Placement_execSlots_zero f hf,
        ex1LSNSpec_chains_execTime] at hhi
      rw [ex1Placement_execSlots_zero f hf] at hlo
      obtain rfl : k = 1 := by omega
      simpa [ex1LSNSpec_chains_compReq, ex1Placement] using hr1
    · rw [outputStorageStart_def, ex1Placement_execSlots_one f hf,
        ex1LSNSpec_chains_execTime] at hhi
      rw [ex1Placement_execSlots_one f hf] at hlo
      obtain rfl : k = 3 := by omega
      simpa [ex1LSNSpec_chains_compReq, ex1Placement] using hr3
  · intro f k hk1 hk2 hkK hlo hhi
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf
    · have hf' : f.val + 1 < (ex1LSNSpec.chains 0).vnfs.length := by omega
      have hnext : nextReleaseSlot ex1LSNSpec ex1Placement f = 3 := by
        rw [nextReleaseSlot_of_lt ex1LSNSpec ex1Placement hf']
        exact ex1Placement_execSlots_one _ (by simp [hf])
      rw [outputStorageStart_def, ex1Placement_execSlots_zero f hf,
        ex1LSNSpec_chains_execTime] at hlo
      rw [hnext] at hhi; obtain rfl : k = 2 := by omega
      simpa [ex1LSNSpec_chains_storReq, ex1Placement] using hz2
    · have hf' : ¬ f.val + 1 < (ex1LSNSpec.chains 0).vnfs.length := by omega
      have hnext : nextReleaseSlot ex1LSNSpec ex1Placement f = 5 := by
        rw [nextReleaseSlot_of_not_lt ex1LSNSpec ex1Placement hf', ex1Placement_length]
      rw [outputStorageStart_def, ex1Placement_execSlots_one f hf,
        ex1LSNSpec_chains_execTime] at hlo
      rw [hnext] at hhi; obtain rfl : k = 4 := by omega
      simpa [ex1LSNSpec_chains_storReq, ex1Placement] using hz4
  · intro f
    have hval := getElem_val_eq_of_map_val_eq_two (ex1LSNSpec_chains_vnfs_val 0) f.isLt
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf
    · have h0 : (ex1LSNSpec.chains 0).vnfs[f] = 0 := Fin.ext (by
        change (ex1LSNSpec.chains 0).vnfs[f.val].val = 0; rw [hval]; simp [hf])
      have hsat : ex1Placement.satAt (ex1Placement.execSlots f) = 0 := by
        rw [ex1Placement_execSlots_zero f hf]; rfl
      rw [h0, hsat, ex1LSNSpec_cached_zero]; simp
    · have hlt : 1 < ex1LSNSpec.vnfCount := by rw [ex1LSNSpec_vnfCount]; omega
      have h1 : (ex1LSNSpec.chains 0).vnfs[f] = 1 := Fin.ext (by
        change (ex1LSNSpec.chains 0).vnfs[f.val].val = ((1 : Fin ex1LSNSpec.vnfCount) : ℕ)
        rw [hval, fin_val_one_of_one_lt hlt]; simp [hf])
      have hsat : ex1Placement.satAt (ex1Placement.execSlots f) = 1 := by
        rw [ex1Placement_execSlots_one f hf]; rfl
      rw [h1, hsat, ex1LSNSpec_cached_one]; simp
  · intro _ _ _ _; rw [ex1LSNSpec_graph_links]; exact selfLink_active _
  · intro _; rw [ex1LSNSpec_graph_links]; exact selfLink_active _

/-- `ex1Placement` is feasible from `ex1InitState`. -/
theorem ex1Placement_feasible : PlacementFeasible ex1LSNSpec ex1InitState ex1Placement :=
  ex1Placement_feasible_of ex1InitState rfl
    (by simp [ex1InitState, ex1LSNSpec_compCap]) (by simp [ex1InitState, ex1LSNSpec_compCap])
    (by simp [ex1InitState, ex1LSNSpec_storCap]) (by simp [ex1InitState, ex1LSNSpec_storCap])

/-- The DP stage cost of `ex1BoundedPlacement` on `ex1InitState` is `4`. -/
theorem dpStageCost_ex1Placement :
    dpStageCost ex1LSNSpec ex1InitState (some ex1BoundedPlacement) = 4 := by
  have hfeas : PlacementFeasible ex1LSNSpec ex1InitState
      ex1BoundedPlacement.toActivePlacement := by
    rw [ex1BoundedPlacement_toActivePlacement]; exact ex1Placement_feasible
  rw [dpStageCost_some_of_feasible ex1LSNSpec hfeas]
  norm_num [ex1BoundedPlacement]

/-- Simultaneous execute-and-forward shortcut `path = [0, 1, 1]`, `execSlots = ![1, 2]` on
`ex1LSNSpec` is infeasible because VNF `0` cannot both execute on satellite `0` and forward to
satellite `1` in slot `1`. -/
theorem ex1_simultaneous_exec_fwd_not_feasible (x : DPState ex1LSNSpec) :
    ¬ PlacementFeasible ex1LSNSpec x
      ({ path := [0, 1, 1]
         path_nonempty := by decide
         execSlots := fun f ↦ if f.val = 0 then 1 else 2 } : ActivePlacement ex1LSNSpec 0) := by
  intro hfeas
  rcases hfeas with ⟨_, _, _, _, _, _, _, _, hnoov, _, _, _, _, _⟩
  let p : ActivePlacement ex1LSNSpec 0 :=
    { path := [0, 1, 1]
      path_nonempty := by decide
      execSlots := fun f ↦ if f.val = 0 then 1 else 2 }
  let f0 : Fin (ex1LSNSpec.chains 0).vnfs.length := ⟨0, (ex1LSNSpec.chains 0).length_pos⟩
  have hst : outputStorageStart ex1LSNSpec p f0 = 2 := by
    simp [outputStorageStart_def, p, f0, ex1LSNSpec_chains_execTime]
  have heq : p.satAt 1 = p.satAt 2 :=
    hnoov f0 1 (by simp [f0]) (by rw [hst]; decide) (by decide)
  have h01 : (0 : Fin ex1LSNSpec.satCount) = 1 := by simpa [p] using heq
  have hval := congr_arg Fin.val h01
  have hlt : 1 < ex1LSNSpec.satCount := by rw [ex1LSNSpec_satCount]; omega
  rw [Fin.val_zero, fin_val_one_of_one_lt hlt] at hval
  omega

/-- Counterexample showing `LiteralConstraint9` (even with the pre-execution exemption
$k \notin [1, \max(1, m_1 - 1)]$) rejects a feasible placement on a $2$-satellite LSN
(`ex1LSNSpec`) at slot $k = 3 \notin \{1\}$ when $z_{\phi_3, 3} = 0 < g_1 = 1$. -/
theorem exists_feasible_not_literalConstraint9 :
    ∃ (spec : LSNSpec) (h : Fin spec.sfcCount) (x : DPState spec) (p : ActivePlacement spec h)
      (hkK : 2 < spec.maxDelayTol),
      spec.satCount = 2 ∧ PlacementFeasible spec x p ∧ ¬ LiteralConstraint9 spec x p ∧
      x.stor (p.satAt 3) ⟨2, hkK⟩ < (spec.chains h).storReq ⟨0, (spec.chains h).length_pos⟩ := by
  let x : DPState ex1LSNSpec :=
    { compAvail := fun v _ ↦ Fin.last (ex1LSNSpec.compCap v)
      storAvail := fun v k ↦
        if v = 1 ∧ k.val = 2 then ⟨0, Nat.zero_lt_succ _⟩ else Fin.last (ex1LSNSpec.storCap v)
      request := some (0, 0) }
  have hx_feas : PlacementFeasible ex1LSNSpec x ex1Placement := by
    refine ex1Placement_feasible_of x rfl ?_ ?_ ?_ ?_ <;>
      simp [x, DPState.comp_def, DPState.stor_def, ex1LSNSpec_compCap, ex1LSNSpec_storCap]
  have hK := maxDelayTol_ex1LSNSpec
  have hkK : 2 < ex1LSNSpec.maxDelayTol := by omega
  have hkK3 : 3 - 1 < ex1LSNSpec.maxDelayTol := hkK
  have hx_not_lit : ¬ LiteralConstraint9 ex1LSNSpec x ex1Placement := by
    intro hlit
    have hreq := hlit ⟨0, (ex1LSNSpec.chains 0).length_pos⟩ 3 (by decide)
      (by rw [ex1Placement_length]; decide) hkK3
      (by simp [ex1Placement]) (by simp [ex1Placement, ex1LSNSpec_chains_execTime])
    have hstor0 : x.stor (ex1Placement.satAt 3) ⟨3 - 1, hkK3⟩ = 0 := by
      simp [x, DPState.stor_def, ex1Placement]
    have hg0 : (ex1LSNSpec.chains 0).storReq ⟨0, (ex1LSNSpec.chains 0).length_pos⟩ = 1 :=
      ex1LSNSpec_chains_storReq 0 ⟨0, (ex1LSNSpec.chains 0).length_pos⟩
    omega
  refine ⟨ex1LSNSpec, 0, x, ex1Placement, hkK, ex1LSNSpec_satCount, hx_feas, hx_not_lit, ?_⟩
  have hstor0 : x.stor (ex1Placement.satAt 3) ⟨2, hkK⟩ = 0 := by
    simp [x, DPState.stor_def, ex1Placement]
  rw [hstor0, ex1LSNSpec_chains_storReq]; exact Nat.zero_lt_one

/-- Zero-storage self-chain feasibility: a 2-VNF SFC executed back-to-back on the requester with
$Z_0 = 0$ is feasible under $[m_f + d_{f,v}, \mathrm{nextReleaseSlot})$ while failing
`LiteralConstraint9` at slot $k = 2 \notin \{1\}$. -/
theorem zeroStorage_selfChain_feasible :
    ∃ (spec : LSNSpec) (h : Fin spec.sfcCount) (x : DPState spec) (p : ActivePlacement spec h),
      (∀ v, spec.storCap v = 0) ∧ PlacementFeasible spec x p ∧ ¬ LiteralConstraint9 spec x p := by
  let spec : LSNSpec :=
    { satCount := 1, satCount_pos := Nat.zero_lt_one
      vnfCount := 2, vnfCount_pos := by decide
      sfcCount := 1, sfcCount_pos := Nat.zero_lt_one
      compCap := fun _ ↦ 1, storCap := fun _ ↦ 0
      graph := { links := fun _ _ ↦ selfLink, diag_active := fun _ _ ↦ rfl
                 symm_active := fun _ _ _ ↦ rfl }
      chains := fun _ ↦
        { vnfs := [0, 1], vnfs_nonempty := by decide, delayTol := 2, delayTol_pos := by decide
          compReq := fun _ ↦ 1, storReq := fun _ ↦ 1
          execTime := fun _ _ ↦ 1, execTime_pos := fun _ _ ↦ by decide }
      cached := fun _ ↦ {0, 1}, reqProb := 1 / 2, requesterProb := fun _ ↦ 1
      sfcProb := fun _ ↦ 1, penaltyCost := 10 }
  let x : DPState spec := fullCapacityState spec (some (0, 0))
  let p : ActivePlacement spec 0 :=
    { path := [0, 0], path_nonempty := by decide, execSlots f := f.val + 1 }
  refine ⟨spec, 0, x, p, fun _ ↦ rfl,
    ⟨0, rfl, rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f; have hf : f.val < 2 := f.isLt
    rcases (by omega : f.val = 0 ∨ f.val = 1) with h0 | h1
    · simp [outputStorageStart_def, p, spec, h0]
    · simp [outputStorageStart_def, p, spec, h1]
  · intro f hf; have hf' : f.val + 1 < 2 := hf
    have h0 : f.val = 0 := by omega
    simp [outputStorageStart_def, p, spec, h0]
  · intro hne; exact absurd rfl hne
  · intro f k hk1 hk2
    have hp : p.execSlots f = f.val + 1 := rfl
    have he : (spec.chains 0).execTime f (p.satAt (f.val + 1)) = 1 := rfl
    rw [outputStorageStart_def, hp, he] at hk2
    rw [hp] at hk1 ⊢
    obtain rfl : k = f.val + 1 := by omega
    rfl
  · intro _ _ _ _ _; exact Subsingleton.elim _ _
  · intro _ _ _ _ _ _ _; simp [spec, x]
  · intro f k _ _ _ hlo hhi
    have hf : f.val < 2 := f.isLt
    rw [outputStorageStart_def] at hlo
    dsimp only [p, spec] at hlo
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf0 | hf1
    · have hf' : f.val + 1 < (spec.chains 0).vnfs.length := by change f.val + 1 < 2; omega
      rw [nextReleaseSlot_of_lt spec p hf'] at hhi
      dsimp only [p] at hhi
      omega
    · have hf' : ¬ f.val + 1 < (spec.chains 0).vnfs.length := by change ¬ f.val + 1 < 2; omega
      rw [nextReleaseSlot_of_not_lt spec p hf'] at hhi
      change k < 2 + 1 at hhi
      omega
  · intro f; fin_cases f <;> simp [spec]
  · intro _ _ _ _; rfl
  · intro hne; exact absurd rfl hne
  · intro hlit
    have hkK : 2 - 1 < spec.maxDelayTol := by
      have hle := spec.delayTol_le_maxDelayTol 0
      change 2 ≤ spec.maxDelayTol at hle; omega
    have hreq := hlit ⟨0, by decide⟩ 2 (by decide) (by decide) hkK
      (by simp [p]) (by simp [p, spec])
    have hstor0 : x.stor (p.satAt 2) ⟨2 - 1, hkK⟩ = 0 := by simp [x, spec]
    have hg0 : (spec.chains 0).storReq ⟨0, by decide⟩ = 1 := rfl
    omega

/-- Initial DP state on `ex2LSNSpec` with full capacities and requester `1` requesting SFC `0`. -/
@[expose] noncomputable def ex2InitState : DPState ex2LSNSpec :=
  fullCapacityState ex2LSNSpec (some (0, 1))

/-- Unfolding formula for `ex2InitState`. -/
lemma ex2InitState_def : ex2InitState = fullCapacityState ex2LSNSpec (some (0, 1)) := rfl

/-- Two-satellite worked placement $\mathbf{p} = (\{2, 2, 1, 1\}, \{1, 3\})$ (`[1, 1, 0, 0]`) on
`ex2LSNSpec`. -/
noncomputable def ex2Placement : ActivePlacement ex2LSNSpec 0 where
  path := [1, 1, 0, 0]
  path_nonempty := by decide
  execSlots f := if f.val = 0 then 1 else 3

/-- Bounded DP action wrapper for `ex2Placement`. -/
@[expose] noncomputable def ex2BoundedPlacement : BoundedActivePlacement ex2LSNSpec where
  sfc := 0
  delaySub := ⟨3, by have := maxDelayTol_ex2LSNSpec; omega⟩
  path i := if i.val < 2 then 1 else 0
  execSlot f := ⟨if f.val = 0 then 1 else 3, by have := maxDelayTol_ex2LSNSpec; split_ifs <;> omega⟩

/-- `ex2BoundedPlacement.toActivePlacement` coincides with `ex2Placement`. -/
lemma ex2BoundedPlacement_toActivePlacement :
    ex2BoundedPlacement.toActivePlacement = ex2Placement := by
  ext1
  · refine List.ext_getElem (by simp [ex2Placement, ex2BoundedPlacement]) fun i hi1 hi2 ↦ ?_
    simp only [BoundedActivePlacement.toActivePlacement_path, ex2Placement, ex2BoundedPlacement,
      List.getElem_ofFn]
    have h4 : i < 4 := by simpa [ex2Placement] using hi2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  · funext f; rfl

/-- Length of `ex2Placement` is $4$. -/
lemma ex2Placement_length : ex2Placement.path.length = 4 := by rfl

private lemma ex2Placement_satAt_one : ex2Placement.satAt 1 = 1 := by rfl
private lemma ex2Placement_satAt_two : ex2Placement.satAt 2 = 1 := by rfl
private lemma ex2Placement_satAt_three : ex2Placement.satAt 3 = 0 := by rfl
private lemma ex2Placement_satAt_four : ex2Placement.satAt 4 = 0 := by rfl

private lemma ex2Placement_execSlots_zero (f : Fin (ex2LSNSpec.chains 0).vnfs.length)
    (hf : f.val = 0) : ex2Placement.execSlots f = 1 := by simp [ex2Placement, hf]

private lemma ex2Placement_execSlots_one (f : Fin (ex2LSNSpec.chains 0).vnfs.length)
    (hf : f.val = 1) : ex2Placement.execSlots f = 3 := by simp [ex2Placement, hf]

private lemma ex2_satCount_ne_one : ex2LSNSpec.satCount ≠ 1 := by
  rw [ex2LSNSpec_satCount]; omega

private lemma ex2_zero_ne_one : (0 : Fin ex2LSNSpec.satCount) ≠ 1 := by
  have hlt : 1 < ex2LSNSpec.satCount := by rw [ex2LSNSpec_satCount]; omega
  intro h; have hv := congr_arg Fin.val h
  rw [Fin.val_zero, fin_val_one_of_one_lt hlt] at hv; omega

private lemma ex2_sat_cases (v : Fin ex2LSNSpec.satCount) : v = 0 ∨ v = 1 := by
  have hlt1 : 1 < ex2LSNSpec.satCount := by rw [ex2LSNSpec_satCount]; omega
  have hv : v.val < 2 := ex2LSNSpec_satCount ▸ v.isLt
  rcases (by omega : v.val = 0 ∨ v.val = 1) with h0 | h1
  · exact Or.inl (Fin.ext (by simp [h0]))
  · exact Or.inr (Fin.ext (by rw [h1, fin_val_one_of_one_lt hlt1]))

/-- `ex2Placement` is feasible from `ex2InitState` (under `ex2Link`, active at slots $2, 4$). -/
theorem ex2Placement_feasible : PlacementFeasible ex2LSNSpec ex2InitState ex2Placement := by
  have hlen : (ex2LSNSpec.chains 0).vnfs.length = 2 := ex2LSNSpec_chains_zero_length
  refine ⟨1, rfl, rfl, by rw [ex2LSNSpec_chains_zero_delayTol]; decide, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro f; rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf <;>
      simp [outputStorageStart_def, ex2Placement, ex2LSNSpec_chains_zero_execTime, hf]
  · intro f hf
    have h0 : f.val = 0 := by omega
    have h1 : (⟨f.val + 1, hf⟩ : Fin (ex2LSNSpec.chains 0).vnfs.length).val = 1 := by simp [h0]
    rw [outputStorageStart_def, ex2Placement_execSlots_zero f h0, ex2LSNSpec_chains_zero_execTime,
      ex2Placement_execSlots_one _ h1]
    omega
  · intro _; simp [outputStorageStart_def, ex2Placement, hlen, ex2LSNSpec_chains_zero_execTime]
  · intro f k hk1 hk2
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf
    · rw [outputStorageStart_def, ex2Placement_execSlots_zero f hf,
        ex2LSNSpec_chains_zero_execTime] at hk2
      rw [ex2Placement_execSlots_zero f hf] at hk1 ⊢
      obtain rfl : k = 1 := by omega
      rfl
    · rw [outputStorageStart_def, ex2Placement_execSlots_one f hf,
        ex2LSNSpec_chains_zero_execTime] at hk2
      rw [ex2Placement_execSlots_one f hf] at hk1 ⊢
      obtain rfl : k = 3 := by omega
      rfl
  · intro f k hk1 hk2 hlt
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf
    · rw [outputStorageStart_def, ex2Placement_execSlots_zero f hf,
        ex2LSNSpec_chains_zero_execTime] at hk2
      rw [ex2Placement_execSlots_zero f hf] at hk1
      obtain rfl : k = 1 := by omega
      rfl
    · rw [outputStorageStart_def, ex2Placement_execSlots_one f hf,
        ex2LSNSpec_chains_zero_execTime] at hk2
      rw [ex2Placement_execSlots_one f hf] at hk1
      obtain rfl : k = 3 := by omega
      rfl
  · intro f k _ _ _ _ _; simp [ex2LSNSpec_chains_zero_compReq, ex2InitState, ex2LSNSpec_compCap]
  · intro f k _ _ _ _ _; simp [ex2LSNSpec_chains_zero_storReq, ex2InitState, ex2LSNSpec_storCap]
  · intro f
    have hval := getElem_val_eq_of_map_val_eq_two ex2LSNSpec_chains_zero_vnfs_val f.isLt
    rcases (by omega : f.val = 0 ∨ f.val = 1) with hf | hf
    · have h0 : (ex2LSNSpec.chains 0).vnfs[f] = 0 := Fin.ext (by
        change (ex2LSNSpec.chains 0).vnfs[f.val].val = 0; rw [hval]; simp [hf])
      have hsat : ex2Placement.satAt (ex2Placement.execSlots f) = 1 := by
        rw [ex2Placement_execSlots_zero f hf]; rfl
      rw [h0, hsat, ex2LSNSpec_cached_one]; simp
    · have hlt_v : 1 < ex2LSNSpec.vnfCount := by rw [ex2LSNSpec_vnfCount]; omega
      have h1 : (ex2LSNSpec.chains 0).vnfs[f] = 1 := Fin.ext (by
        change (ex2LSNSpec.chains 0).vnfs[f.val].val = ((1 : Fin ex2LSNSpec.vnfCount) : ℕ)
        rw [hval, fin_val_one_of_one_lt hlt_v]; simp [hf])
      have hsat : ex2Placement.satAt (ex2Placement.execSlots f) = 0 := by
        rw [ex2Placement_execSlots_one f hf]; rfl
      rw [h1, hsat, ex2LSNSpec_cached_zero]; simp
  · intro k hk1 hk2 hne
    have hlen4 : ex2Placement.path.length = 4 := rfl; rw [hlen4] at hk2
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · simp [ex2Placement] at hne
    · rw [ex2LSNSpec_graph_links_ne _ _ (by simpa [ex2Placement] using ex2_zero_ne_one.symm)]
      exact ex2Link_active_two
    · simp [ex2Placement] at hne
  · intro _
    rw [ex2Placement_length, ex2Placement_satAt_four, ex2LSNSpec_graph_links_ne _ _ ex2_zero_ne_one]
    exact ex2Link_active_four

/-- The DP stage cost of `ex2BoundedPlacement` on `ex2InitState` is `4`. -/
theorem dpStageCost_ex2Placement :
    dpStageCost ex2LSNSpec ex2InitState (some ex2BoundedPlacement) = 4 := by
  have hfeas : PlacementFeasible ex2LSNSpec ex2InitState
      ex2BoundedPlacement.toActivePlacement := by
    rw [ex2BoundedPlacement_toActivePlacement]; exact ex2Placement_feasible
  rw [dpStageCost_some_of_feasible ex2LSNSpec hfeas]
  norm_num [ex2BoundedPlacement]

private lemma ex2_sum_fin2 (g : Fin (ex2LSNSpec.chains 0).vnfs.length → ℕ) :
    ∑ f : Fin (ex2LSNSpec.chains 0).vnfs.length, g f =
      g ⟨0, by rw [ex2LSNSpec_chains_zero_length]; omega⟩ +
        g ⟨1, by rw [ex2LSNSpec_chains_zero_length]; omega⟩ := by
  let e : Fin 2 ≃ Fin (ex2LSNSpec.chains 0).vnfs.length :=
    finCongr ex2LSNSpec_chains_zero_length.symm
  rw [← Equiv.sum_comp e g, Fin.sum_univ_two]; rfl

private lemma ex2_execCompUsed_eq (v' : Fin ex2LSNSpec.satCount) (slot1 : ℕ) :
    execCompUsed ex2LSNSpec ex2Placement v' slot1 =
      if v' = 0 ∧ slot1 = 3 then 1 else if v' = 1 ∧ slot1 = 1 then 1 else 0 := by
  rw [execCompUsed_def, ex2_sum_fin2]
  have hlen : (ex2LSNSpec.chains 0).vnfs.length = 2 := ex2LSNSpec_chains_zero_length
  let f0 : Fin (ex2LSNSpec.chains 0).vnfs.length := ⟨0, by omega⟩
  let f1 : Fin (ex2LSNSpec.chains 0).vnfs.length := ⟨1, by omega⟩
  have hex0 : ex2Placement.execSlots f0 = 1 := rfl
  have hex1 : ex2Placement.execSlots f1 = 3 := rfl
  have hst0 : outputStorageStart ex2LSNSpec ex2Placement f0 = 2 := by
    simp [outputStorageStart_def, hex0, ex2LSNSpec_chains_zero_execTime]
  have hst1 : outputStorageStart ex2LSNSpec ex2Placement f1 = 4 := by
    simp [outputStorageStart_def, hex1, ex2LSNSpec_chains_zero_execTime]
  change (if ex2Placement.satAt slot1 = v' ∧ ex2Placement.execSlots f0 ≤ slot1 ∧
      slot1 < outputStorageStart ex2LSNSpec ex2Placement f0 then
    (ex2LSNSpec.chains 0).compReq f0 else 0) +
    (if ex2Placement.satAt slot1 = v' ∧ ex2Placement.execSlots f1 ≤ slot1 ∧
        slot1 < outputStorageStart ex2LSNSpec ex2Placement f1 then
      (ex2LSNSpec.chains 0).compReq f1 else 0) = _
  rw [hex0, hex1, hst0, hst1, ex2LSNSpec_chains_zero_compReq, ex2LSNSpec_chains_zero_compReq]
  rcases (by omega : slot1 = 1 ∨ slot1 = 3 ∨ (slot1 ≠ 1 ∧ slot1 ≠ 3))
    with rfl | rfl | ⟨hs1, hs3⟩
  · rw [ex2Placement_satAt_one]
    rcases ex2_sat_cases v' with rfl | rfl <;> simp [ex2_satCount_ne_one]
  · rw [ex2Placement_satAt_three]
    rcases ex2_sat_cases v' with rfl | rfl <;> simp [ex2_satCount_ne_one]
  · have h1 : ¬ (ex2Placement.satAt slot1 = v' ∧ 1 ≤ slot1 ∧ slot1 < 2) := by omega
    have h3 : ¬ (ex2Placement.satAt slot1 = v' ∧ 3 ≤ slot1 ∧ slot1 < 4) := by omega
    have hr1 : ¬ (v' = 0 ∧ slot1 = 3) := by omega
    have hr2 : ¬ (v' = 1 ∧ slot1 = 1) := by omega
    rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right hr1, ite_eq_right hr2]

private lemma ex2_outputStorUsed_eq (v' : Fin ex2LSNSpec.satCount) (slot1 : ℕ) :
    outputStorUsed ex2LSNSpec ex2Placement v' slot1 =
      if v' = 1 ∧ slot1 = 2 then 1 else if v' = 0 ∧ slot1 = 4 then 1 else 0 := by
  rw [outputStorUsed_def, ex2_sum_fin2]
  have hlen : (ex2LSNSpec.chains 0).vnfs.length = 2 := ex2LSNSpec_chains_zero_length
  let f0 : Fin (ex2LSNSpec.chains 0).vnfs.length := ⟨0, by omega⟩
  let f1 : Fin (ex2LSNSpec.chains 0).vnfs.length := ⟨1, by omega⟩
  have hst0 : outputStorageStart ex2LSNSpec ex2Placement f0 = 2 := by
    simp [outputStorageStart_def, ex2Placement, f0, ex2LSNSpec_chains_zero_execTime]
  have hst1 : outputStorageStart ex2LSNSpec ex2Placement f1 = 4 := by
    simp [outputStorageStart_def, ex2Placement, f1, ex2LSNSpec_chains_zero_execTime]
  have hnx0 : nextReleaseSlot ex2LSNSpec ex2Placement f0 = 3 := by
    rw [nextReleaseSlot_of_lt ex2LSNSpec ex2Placement (by simp [f0, hlen])]
    exact ex2Placement_execSlots_one _ (by simp [f0])
  have hnx1 : nextReleaseSlot ex2LSNSpec ex2Placement f1 = 5 := by
    rw [nextReleaseSlot_of_not_lt ex2LSNSpec ex2Placement (by simp [f1, hlen]),
      ex2Placement_length]
  change (if ex2Placement.satAt slot1 = v' ∧ outputStorageStart ex2LSNSpec ex2Placement f0 ≤ slot1 ∧
      slot1 < nextReleaseSlot ex2LSNSpec ex2Placement f0 then
    (ex2LSNSpec.chains 0).storReq f0 else 0) +
    (if ex2Placement.satAt slot1 = v' ∧ outputStorageStart ex2LSNSpec ex2Placement f1 ≤ slot1 ∧
        slot1 < nextReleaseSlot ex2LSNSpec ex2Placement f1 then
      (ex2LSNSpec.chains 0).storReq f1 else 0) = _
  rw [hst0, hst1, hnx0, hnx1, ex2LSNSpec_chains_zero_storReq, ex2LSNSpec_chains_zero_storReq]
  rcases (by omega : slot1 = 2 ∨ slot1 = 4 ∨ (slot1 ≠ 2 ∧ slot1 ≠ 4))
    with rfl | rfl | ⟨hs2, hs4⟩
  · rw [ex2Placement_satAt_two]
    rcases ex2_sat_cases v' with rfl | rfl <;> simp [ex2_satCount_ne_one]
  · rw [ex2Placement_satAt_four]
    rcases ex2_sat_cases v' with rfl | rfl <;> simp [ex2_satCount_ne_one]
  · have h2 : ¬ (ex2Placement.satAt slot1 = v' ∧ 2 ≤ slot1 ∧ slot1 < 3) := by omega
    have h4 : ¬ (ex2Placement.satAt slot1 = v' ∧ 4 ≤ slot1 ∧ slot1 < 5) := by omega
    have hr1 : ¬ (v' = 1 ∧ slot1 = 2) := by omega
    have hr2 : ¬ (v' = 0 ∧ slot1 = 4) := by omega
    rw [ite_eq_right h2, ite_eq_right h4, ite_eq_right hr1, ite_eq_right hr2]

/-- Exact transitioned computational resources for `ex2Placement` on `ex2InitState`: satellite `0`
has $\tilde{r}_{0, 2} = 1$ at `k = 1` and `2` elsewhere, while satellite `1` has `2` everywhere. -/
theorem ex2_shiftedComp_values (v : Fin ex2LSNSpec.satCount) (k : Fin ex2LSNSpec.maxDelayTol) :
    shiftedComp ex2LSNSpec ex2InitState (some ex2Placement) v k =
      if v = 0 ∧ k.val = 1 then 1 else 2 := by
  have hK := maxDelayTol_ex2LSNSpec
  have hk_lt : k.val < 7 := by have := k.isLt; omega
  rw [shiftedComp_some]
  by_cases hk : k.val + 1 < ex2LSNSpec.maxDelayTol
  · rw [dite_eq_left hk]
    by_cases hlen : k.val + 2 ≤ ex2Placement.path.length
    · rw [ite_eq_left hlen]
      simp only [ex2InitState, fullCapacityState_comp, ex2LSNSpec_compCap, ex2_execCompUsed_eq]
      have hne1 : k.val + 2 ≠ 1 := by omega
      rcases ex2_sat_cases v with rfl | rfl <;> by_cases hk1 : k.val = 1 <;>
        simp [hk1, hne1, ex2_satCount_ne_one]
    · rw [ite_eq_right hlen]
      have hne1 : ¬ (v = 0 ∧ k.val = 1) := by rw [ex2Placement_length] at hlen; omega
      simp [ex2InitState, ex2LSNSpec_compCap, ite_eq_right hne1]
  · rw [dite_eq_right hk, ex2LSNSpec_compCap, ite_eq_right (by omega : ¬ (v = 0 ∧ k.val = 1))]

/-- Exact transitioned storage resources for `ex2Placement` on `ex2InitState`: satellite `1` has
$\tilde{z}_{1, 1} = 2$ at `k = 0`, satellite `0` has $\tilde{z}_{0, 3} = 2$ at `k = 2`, and all
other entries equal `3`. -/
theorem ex2_shiftedStor_values (v : Fin ex2LSNSpec.satCount) (k : Fin ex2LSNSpec.maxDelayTol) :
    shiftedStor ex2LSNSpec ex2InitState (some ex2Placement) v k =
      if (v = 1 ∧ k.val = 0) ∨ (v = 0 ∧ k.val = 2) then 2 else 3 := by
  have hK := maxDelayTol_ex2LSNSpec
  have hk_lt : k.val < 7 := by have := k.isLt; omega
  rw [shiftedStor_some]
  by_cases hk : k.val + 1 < ex2LSNSpec.maxDelayTol
  · rw [dite_eq_left hk]
    by_cases hlen : k.val + 2 ≤ ex2Placement.path.length
    · rw [ite_eq_left hlen]
      simp only [ex2InitState, fullCapacityState_stor, ex2LSNSpec_storCap, ex2_outputStorUsed_eq]
      rcases ex2_sat_cases v with rfl | rfl <;> by_cases hk0 : k.val = 0 <;>
        by_cases hk2 : k.val = 2 <;> simp [hk0, hk2, ex2_satCount_ne_one]
    · rw [ite_eq_right hlen]
      have hne : ¬ ((v = 1 ∧ k.val = 0) ∨ (v = 0 ∧ k.val = 2)) := by
        rw [ex2Placement_length] at hlen; omega
      simp [ex2InitState, ex2LSNSpec_storCap, ite_eq_right hne]
  · rw [dite_eq_right hk, ex2LSNSpec_storCap,
      ite_eq_right (by omega : ¬ ((v = 1 ∧ k.val = 0) ∨ (v = 0 ∧ k.val = 2)))]

/-- `LiteralTransitionClauseI` and `LiteralTransitionClauseII` are mutually contradictory on
`ex2Placement` at `(1, 0)` and `(0, 2)` in $0$-based indexing. -/
theorem ex2_literalTransition_inconsistent (nextX : DPState ex2LSNSpec)
    (h1 : LiteralTransitionClauseI ex2LSNSpec ex2InitState nextX ex2Placement)
    (h2 : LiteralTransitionClauseII ex2LSNSpec ex2InitState nextX ex2Placement) : False := by
  have hK := maxDelayTol_ex2LSNSpec
  have hlen : (ex2LSNSpec.chains 0).vnfs.length = 2 := ex2LSNSpec_chains_zero_length
  let f0 : Fin (ex2LSNSpec.chains 0).vnfs.length := ⟨0, by omega⟩
  let f1 : Fin (ex2LSNSpec.chains 0).vnfs.length := ⟨1, by omega⟩
  let k0 : Fin ex2LSNSpec.maxDelayTol := ⟨0, by omega⟩
  let k1 : Fin ex2LSNSpec.maxDelayTol := ⟨1, by omega⟩
  let k2 : Fin ex2LSNSpec.maxDelayTol := ⟨2, by omega⟩
  let k3 : Fin ex2LSNSpec.maxDelayTol := ⟨3, by omega⟩
  have hI_2_1 := h1 f0 k0 (by dsimp only [k0]; omega)
    (by rw [ex2Placement_execSlots_zero f0 rfl])
    (by rw [ex2Placement_execSlots_zero f0 rfl, ex2LSNSpec_chains_zero_execTime])
  have hII_2_1 := h2 k1 (by dsimp only [k1]; omega)
    (by dsimp only [k1]; rw [ex2Placement_length]; omega) f0
    (fun f' ↦ by
      dsimp only [k1, ex2Placement]
      rcases (by omega : f'.val = 0 ∨ f'.val = 1) with h | h <;> simp [h])
    (Or.inl ⟨by dsimp only [f0]; rw [hlen]; omega, by
      rw [ex2Placement_execSlots_zero f0 rfl,
        ex2Placement_execSlots_one _ (by dsimp only [f0])]
      dsimp only [k1]; omega⟩)
  have hc_2_1_I : nextX.comp 1 k0 = 1 := by
    have hcomp := hI_2_1.1
    rw [ex2Placement_execSlots_zero f0 rfl, ex2Placement_satAt_one, ex2InitState,
      fullCapacityState_comp, ex2LSNSpec_compCap, ex2LSNSpec_chains_zero_compReq] at hcomp
    exact hcomp
  have hc_2_1_II : nextX.comp 1 k0 = 2 := by
    have hcomp := hII_2_1.1
    have hsat : ex2Placement.satAt (k1.val + 1) = 1 := ex2Placement_satAt_two
    have hk_eq : (⟨k1.val - 1, by dsimp only [k1]; omega⟩ : Fin ex2LSNSpec.maxDelayTol) = k0 :=
      Fin.ext rfl
    rw [hsat, hk_eq, ex2InitState, fullCapacityState_comp, ex2LSNSpec_compCap] at hcomp
    exact hcomp
  have hI_1_3 := h1 f1 k2 (by dsimp only [k2]; omega)
    (by rw [ex2Placement_execSlots_one f1 rfl])
    (by rw [ex2Placement_execSlots_one f1 rfl, ex2LSNSpec_chains_zero_execTime])
  have hII_1_3 := h2 k3 (by dsimp only [k3]; omega)
    (by dsimp only [k3]; rw [ex2Placement_length]) f1
    (fun f' ↦ by
      dsimp only [k3, ex2Placement]
      rcases (by omega : f'.val = 0 ∨ f'.val = 1) with h | h <;> simp [h])
    (Or.inr ⟨by dsimp only [f1]; rw [hlen],
      by rw [ex2Placement_execSlots_one f1 rfl]; dsimp only [k3]; omega⟩)
  have hc_1_3_I : nextX.comp 0 k2 = 1 := by
    have hcomp := hI_1_3.1
    rw [ex2Placement_execSlots_one f1 rfl, ex2Placement_satAt_three, ex2InitState,
      fullCapacityState_comp, ex2LSNSpec_compCap, ex2LSNSpec_chains_zero_compReq] at hcomp
    exact hcomp
  have hc_1_3_II : nextX.comp 0 k2 = 2 := by
    have hcomp := hII_1_3.1
    have hsat : ex2Placement.satAt (k3.val + 1) = 0 := ex2Placement_satAt_four
    have hk_eq : (⟨k3.val - 1, by dsimp only [k3]; omega⟩ : Fin ex2LSNSpec.maxDelayTol) = k2 :=
      Fin.ext rfl
    rw [hsat, hk_eq, ex2InitState, fullCapacityState_comp, ex2LSNSpec_compCap] at hcomp
    exact hcomp
  omega

/-- Natural-number subtraction inequality $2 - 1 \ne 2$. -/
theorem ex2_line476_arith_discrepancy : (2 : ℕ) - 1 ≠ 2 := by decide

/-- Single-branch Bellman expression
$\mathcal{C}(\mathbf{x}, a) + \gamma P(\mathbf{x}' \mid \mathbf{x}, a) V(\mathbf{x}')$
evaluated on a single next state `x'` without summing over all next states. -/
noncomputable def literalSingleBranchBellmanValue (spec : LSNSpec) (γ : ℝ)
    (V : DPState spec → ℝ) (x : DPState spec) (a : BoundedPlacement spec)
    (x' : DPState spec) : ℝ :=
  dpStageCost spec x a + γ * dpTransProb spec x a x' * V x'

/-- Unfolding formula for `literalSingleBranchBellmanValue`. -/
lemma literalSingleBranchBellmanValue_def (spec : LSNSpec) (γ : ℝ) (V : DPState spec → ℝ)
    (x : DPState spec) (a : BoundedPlacement spec) (x' : DPState spec) :
    literalSingleBranchBellmanValue spec γ V x a x' =
      dpStageCost spec x a + γ * dpTransProb spec x a x' * V x' := by rfl

private lemma dpOptimalValue_nonneg {spec : LSNSpec} (hdist : IsArrivalDist spec)
    (hpen : 0 ≤ spec.penaltyCost) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (y : DPState spec) : 0 ≤ dpOptimalValue spec γ y := by
  have hiter : ∀ n : ℕ, ∀ s : DPState spec, 0 ≤ (dpBellmanOp spec γ)^[n] 0 s := by
    intro n; induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s; rw [Function.iterate_succ_apply', dpBellmanOp_def]
      refine Finset.le_inf' _ _ fun a _ ↦ ?_
      have hc := dpStageCost_nonneg hpen s a
      have hs : 0 ≤ ∑ s', dpTransProb spec s a s' * (dpBellmanOp spec γ)^[n] 0 s' :=
        Finset.sum_nonneg fun s' _ ↦
          mul_nonneg ((isMDPTransitionKernel_dpTransProb hdist).nonneg s a s') (ih s')
      nlinarith
  exact ge_of_tendsto ((tendsto_pi_nhds.mp (tendsto_iterate_dpBellmanOp hdist hγ₀ hγ₁ 0)) y)
    (Eventually.of_forall fun n ↦ hiter n y)

private lemma one_le_dpOptimalValue_of_request_some {spec : LSNSpec} (hdist : IsArrivalDist spec)
    (hpen : 1 ≤ spec.penaltyCost) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {y : DPState spec} {req : Fin spec.sfcCount × Fin spec.satCount}
    (hy : y.request = some req) : 1 ≤ dpOptimalValue spec γ y := by
  rw [← congr_fun (dpBellmanOp_dpOptimalValue hdist hγ₀ hγ₁) y, dpBellmanOp_def]
  refine Finset.le_inf' _ _ fun a _ ↦ ?_
  have hc := dpStageCost_ge_one_of_request_some hpen hy a
  have hs : 0 ≤ ∑ y', dpTransProb spec y a y' * dpOptimalValue spec γ y' :=
    Finset.sum_nonneg fun y' _ ↦
      mul_nonneg ((isMDPTransitionKernel_dpTransProb hdist).nonneg y a y')
        (dpOptimalValue_nonneg hdist (by linarith) hγ₀ hγ₁ y')
  nlinarith

private lemma dpOptimalValue_pos_of_arrival {spec : LSNSpec} (hdist : IsArrivalDist spec)
    (hpen : 1 ≤ spec.penaltyCost) (hpos_req : 0 < spec.reqProb)
    (hpos_rs : 0 < spec.requesterProb 0 * spec.sfcProb 0)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (y : DPState spec) : 0 < dpOptimalValue spec γ y := by
  rw [← congr_fun (dpBellmanOp_dpOptimalValue hdist hγ₀.le hγ₁) y, dpBellmanOp_def,
    Finset.lt_inf'_iff]
  intro a _
  let y1 : DPState spec := dpNextState spec y a (some (0, 0))
  have hy1_ge := one_le_dpOptimalValue_of_request_some hdist hpen hγ₀.le hγ₁ (y := y1) rfl
  have hp1_pos : 0 < dpTransProb spec y a y1 := by
    rw [dpTransProb_dpNextState, dpArrivalProb_some]
    simpa [mul_assoc] using mul_pos hpos_req hpos_rs
  have hsingle := Finset.single_le_sum (fun y' _ ↦ mul_nonneg
    ((isMDPTransitionKernel_dpTransProb hdist).nonneg y a y')
    (dpOptimalValue_nonneg hdist (by linarith) hγ₀.le hγ₁ y')) (Finset.mem_univ y1)
  have hsum_pos : 0 < ∑ y', dpTransProb spec y a y' * dpOptimalValue spec γ y' :=
    lt_of_lt_of_le (mul_pos hp1_pos (by linarith)) hsingle
  have hc := dpStageCost_nonneg (by linarith) y a
  nlinarith

private lemma literalSingleBranch_lt_dpOptimalQValue_of {spec : LSNSpec}
    (hdist : IsArrivalDist spec) (hpen : 1 ≤ spec.penaltyCost)
    (hpos_req : 0 < spec.reqProb) (hlt_req : spec.reqProb < 1)
    (hpos_rs : 0 < spec.requesterProb 0 * spec.sfcProb 0)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x : DPState spec) (a : BoundedPlacement spec) (x' : DPState spec) :
    literalSingleBranchBellmanValue spec γ (dpOptimalValue spec γ) x a x' <
      dpOptimalQValue spec γ (x, a) := by
  rw [literalSingleBranchBellmanValue_def,
    dpOptimalQValue_eq_cost_add_mul_sum_dpOptimalValue hdist hγ₀.le hγ₁ x a]
  have hsum_lt : dpTransProb spec x a x' * dpOptimalValue spec γ x' <
      ∑ y', dpTransProb spec x a y' * dpOptimalValue spec γ y' := by
    let y0 : DPState spec := dpNextState spec x a none
    let y1 : DPState spec := dpNextState spec x a (some (0, 0))
    have hy01 : y0 ≠ y1 := fun h ↦ by
      have hreq := congr_arg DPState.request h; simp [y0, y1] at hreq
    have hterm_nonneg : ∀ y', 0 ≤ dpTransProb spec x a y' * dpOptimalValue spec γ y' := fun y' ↦
      mul_nonneg ((isMDPTransitionKernel_dpTransProb hdist).nonneg x a y')
        (dpOptimalValue_nonneg hdist (by linarith) hγ₀.le hγ₁ y')
    have hpick : ∃ z : DPState spec, z ≠ x' ∧
        0 < dpTransProb spec x a z * dpOptimalValue spec γ z := by
      by_cases hx' : x' = y0
      · refine ⟨y1, by rw [hx']; exact hy01.symm, mul_pos ?_
          (dpOptimalValue_pos_of_arrival hdist hpen hpos_req hpos_rs hγ₀ hγ₁ y1)⟩
        rw [dpTransProb_dpNextState, dpArrivalProb_some]
        simpa [mul_assoc] using mul_pos hpos_req hpos_rs
      · refine ⟨y0, fun h ↦ hx' h.symm, mul_pos ?_
          (dpOptimalValue_pos_of_arrival hdist hpen hpos_req hpos_rs hγ₀ hγ₁ y0)⟩
        rw [dpTransProb_dpNextState, dpArrivalProb_none]; linarith
    rcases hpick with ⟨z, hzx', hzpos⟩
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({x', z} : Finset (DPState spec))) fun y' _ _ ↦ hterm_nonneg y'
    rw [Finset.sum_pair hzx'.symm] at hpair; linarith
  linarith [mul_lt_mul_of_pos_left hsum_lt hγ₀]

private lemma literalSingleBranch_inf_lt_dpOptimalValue_of {spec : LSNSpec}
    (hdist : IsArrivalDist spec) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hlt : ∀ (x : DPState spec) (a : BoundedPlacement spec) (x' : DPState spec),
      literalSingleBranchBellmanValue spec γ (dpOptimalValue spec γ) x a x' <
        dpOptimalQValue spec γ (x, a))
    (x : DPState spec) (nextChoice : BoundedPlacement spec → DPState spec) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ literalSingleBranchBellmanValue spec γ
        (dpOptimalValue spec γ) x a (nextChoice a)) < dpOptimalValue spec γ x := by
  let astar := dpGreedyRule spec γ x
  have hmin : dpOptimalQValue spec γ (x, astar) = dpOptimalValue spec γ x := by
    rw [dpOptimalValue_eq_inf_dpOptimalQValue hdist hγ₀.le hγ₁ x]
    exact ProbabilityTheory.mdpOptimalQValue_mdpGreedyRule (dpTransProb spec) (dpStageCost spec) γ x
  have hle := Finset.inf'_le (fun a ↦ literalSingleBranchBellmanValue spec γ
    (dpOptimalValue spec γ) x a (nextChoice a)) (Finset.mem_univ astar)
  linarith [hlt x astar (nextChoice astar)]

/-- On `ex1LSNSpec`, `literalSingleBranchBellmanValue` strictly underestimates `dpOptimalQValue`
for every state, action, and single next state `x'`. -/
theorem literalSingleBranch_lt_bellmanQ_ex1 {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x : DPState ex1LSNSpec) (a : BoundedPlacement ex1LSNSpec) (x' : DPState ex1LSNSpec) :
    literalSingleBranchBellmanValue ex1LSNSpec γ (dpOptimalValue ex1LSNSpec γ) x a x' <
      dpOptimalQValue ex1LSNSpec γ (x, a) :=
  literalSingleBranch_lt_dpOptimalQValue_of isArrivalDist_ex1LSNSpec
    (by rw [ex1LSNSpec_penaltyCost]; norm_num) (by rw [ex1LSNSpec_reqProb]; norm_num)
    (by rw [ex1LSNSpec_reqProb]; norm_num)
    (by rw [ex1LSNSpec_requesterProb, ex1LSNSpec_sfcProb]; norm_num) hγ₀ hγ₁ x a x'

/-- On `ex2LSNSpec`, `literalSingleBranchBellmanValue` strictly underestimates `dpOptimalQValue`
for every state, action, and single next state `x'`. -/
theorem literalSingleBranch_lt_bellmanQ_ex2 {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x : DPState ex2LSNSpec) (a : BoundedPlacement ex2LSNSpec) (x' : DPState ex2LSNSpec) :
    literalSingleBranchBellmanValue ex2LSNSpec γ (dpOptimalValue ex2LSNSpec γ) x a x' <
      dpOptimalQValue ex2LSNSpec γ (x, a) :=
  literalSingleBranch_lt_dpOptimalQValue_of isArrivalDist_ex2LSNSpec
    (by rw [ex2LSNSpec_penaltyCost]; norm_num) (by rw [ex2LSNSpec_reqProb]; norm_num)
    (by rw [ex2LSNSpec_reqProb]; norm_num)
    (by rw [ex2LSNSpec_requesterProb, ex2LSNSpec_sfcProb]; norm_num) hγ₀ hγ₁ x a x'

/-- Minimizing `literalSingleBranchBellmanValue` over actions on `ex1LSNSpec` is strictly less
than `dpOptimalValue ex1LSNSpec γ x`. -/
theorem literalSingleBranch_inf_lt_dpOptimalValue_ex1 {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x : DPState ex1LSNSpec) (nextChoice : BoundedPlacement ex1LSNSpec → DPState ex1LSNSpec) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ literalSingleBranchBellmanValue ex1LSNSpec γ
        (dpOptimalValue ex1LSNSpec γ) x a (nextChoice a)) < dpOptimalValue ex1LSNSpec γ x :=
  literalSingleBranch_inf_lt_dpOptimalValue_of isArrivalDist_ex1LSNSpec hγ₀ hγ₁
    (literalSingleBranch_lt_bellmanQ_ex1 hγ₀ hγ₁) x nextChoice

/-- Minimizing `literalSingleBranchBellmanValue` over actions on `ex2LSNSpec` is strictly less
than `dpOptimalValue ex2LSNSpec γ x`. -/
theorem literalSingleBranch_inf_lt_dpOptimalValue_ex2 {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x : DPState ex2LSNSpec) (nextChoice : BoundedPlacement ex2LSNSpec → DPState ex2LSNSpec) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ literalSingleBranchBellmanValue ex2LSNSpec γ
        (dpOptimalValue ex2LSNSpec γ) x a (nextChoice a)) < dpOptimalValue ex2LSNSpec γ x :=
  literalSingleBranch_inf_lt_dpOptimalValue_of isArrivalDist_ex2LSNSpec hγ₀ hγ₁
    (literalSingleBranch_lt_bellmanQ_ex2 hγ₀ hγ₁) x nextChoice

private lemma lower_bound_mdpStrategyTransitionOp {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : ProbabilityTheory.IsMDPTransitionKernel P)
    {σ : ℕ → Matrix S A ℝ} (hσ : ProbabilityTheory.IsMarkovStrategy σ)
    {v : S → ℝ} {c : ℝ} (hv : ∀ s, c ≤ v s) (t : ℕ) (s : S) :
    c ≤ ProbabilityTheory.mdpStrategyTransitionOp P σ t v s := by
  induction t generalizing v with
  | zero => rw [ProbabilityTheory.mdpStrategyTransitionOp_zero]; exact hv s
  | succ t ih =>
    rw [ProbabilityTheory.mdpStrategyTransitionOp_succ]; refine ih (fun u ↦ ?_)
    have hM := ProbabilityTheory.isStochasticMatrix_mdpPolicyTransitionMatrix hP (hσ t)
    calc
      c = c * ∑ u', ProbabilityTheory.mdpPolicyTransitionMatrix P (σ t) u u' := by
            rw [hM.row_sum u, mul_one]
      _ = ∑ u', ProbabilityTheory.mdpPolicyTransitionMatrix P (σ t) u u' * c := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u' _ ↦ mul_comm _ _
      _ ≤ ∑ u', ProbabilityTheory.mdpPolicyTransitionMatrix P (σ t) u u' * v u' :=
            Finset.sum_le_sum fun u' _ ↦ mul_le_mul_of_nonneg_left (hv u') (hM.nonneg u u')
      _ = (ProbabilityTheory.mdpPolicyTransitionMatrix P (σ t) *ᵥ v) u := rfl

/-- At undiscounted factor $\gamma = 1$, the infinite-horizon strategy cost series on
`ex1LSNSpec` fails to be summable for every Markov strategy $\sigma$ and initial state $x$. -/
theorem not_summable_mdpStrategyValue_ex1_at_one
    {σ : ℕ → Matrix (DPState ex1LSNSpec) (BoundedPlacement ex1LSNSpec) ℝ}
    (hσ : ProbabilityTheory.IsMarkovStrategy σ) (x : DPState ex1LSNSpec) :
    ¬ Summable (fun t : ℕ ↦
      (1 : ℝ) ^ t * ProbabilityTheory.mdpStrategyTransitionOp (dpTransProb ex1LSNSpec) σ t
        (ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ t)) x) := by
  have hP := isMDPTransitionKernel_dpTransProb isArrivalDist_ex1LSNSpec
  have hcost_ge : ∀ k : ℕ, ∀ s' : DPState ex1LSNSpec, s'.request ≠ none →
      1 ≤ ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ k) s' := by
    intro k s' hs'
    obtain ⟨req, hreq⟩ := Option.ne_none_iff_exists'.mp hs'
    rw [ProbabilityTheory.mdpPolicyCost_apply]
    have hrowsum : (∑ a : BoundedPlacement ex1LSNSpec, σ k s' a) = 1 := (hσ k).row_sum s'
    calc
      (1 : ℝ) = 1 * ∑ a : BoundedPlacement ex1LSNSpec, σ k s' a := by rw [hrowsum, mul_one]
      _ = ∑ a, 1 * σ k s' a := Finset.mul_sum _ _ _
      _ ≤ ∑ a, dpStageCost ex1LSNSpec s' a * σ k s' a :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
              (dpStageCost_ge_one_of_request_some (by rw [ex1LSNSpec_penaltyCost]; norm_num) hreq a)
              ((hσ k).nonneg s' a)
  have hcost_nonneg : ∀ k : ℕ, ∀ s' : DPState ex1LSNSpec,
      0 ≤ ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ k) s' := fun k s' ↦ by
    rw [ProbabilityTheory.mdpPolicyCost_apply]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg
      (dpStageCost_nonneg (by rw [ex1LSNSpec_penaltyCost]; norm_num) s' a) ((hσ k).nonneg s' a)
  have hstep_ge : ∀ t : ℕ, ∀ u : DPState ex1LSNSpec,
      (9 / 10 : ℝ) ≤
        (ProbabilityTheory.mdpPolicyTransitionMatrix (dpTransProb ex1LSNSpec) (σ t) *ᵥ
          ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ (t + 1))) u := by
    intro t u
    simp only [Matrix.mulVec, dotProduct, ProbabilityTheory.mdpPolicyTransitionMatrix_apply]
    have hrow : ∀ a : BoundedPlacement ex1LSNSpec, (9 / 10 : ℝ) ≤ ∑ s',
        dpTransProb ex1LSNSpec u a s' *
          ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ (t + 1)) s' := by
      intro a
      let s0 := dpNextState ex1LSNSpec u a (some (0, 0))
      let s1 := dpNextState ex1LSNSpec u a (some (0, 1))
      have hs01 : s0 ≠ s1 := fun h ↦ by
        have hreq := congr_arg DPState.request h
        simp only [s0, s1, dpNextState_request, Option.some.injEq, Prod.mk.injEq] at hreq
        have hlt : 1 < ex1LSNSpec.satCount := by rw [ex1LSNSpec_satCount]; omega
        have hv := congr_arg Fin.val hreq.2
        rw [Fin.val_zero, fin_val_one_of_one_lt hlt] at hv; omega
      have hterm0 : (9 / 20 : ℝ) ≤ dpTransProb ex1LSNSpec u a s0 *
          ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ (t + 1)) s0 := by
        have hp : dpTransProb ex1LSNSpec u a s0 = 9 / 20 := by
          rw [dpTransProb_dpNextState, dpArrivalProb_some, ex1LSNSpec_reqProb,
            ex1LSNSpec_requesterProb, ex1LSNSpec_sfcProb]; norm_num
        rw [hp]; nlinarith [hcost_ge (t + 1) s0 (by simp [s0])]
      have hterm1 : (9 / 20 : ℝ) ≤ dpTransProb ex1LSNSpec u a s1 *
          ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ (t + 1)) s1 := by
        have hp : dpTransProb ex1LSNSpec u a s1 = 9 / 20 := by
          rw [dpTransProb_dpNextState, dpArrivalProb_some, ex1LSNSpec_reqProb,
            ex1LSNSpec_requesterProb, ex1LSNSpec_sfcProb]; norm_num
        rw [hp]; nlinarith [hcost_ge (t + 1) s1 (by simp [s1])]
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({s0, s1} : Finset (DPState ex1LSNSpec)))
        fun s' _ _ ↦ mul_nonneg (hP.nonneg u a s') (hcost_nonneg (t + 1) s')
      rw [Finset.sum_pair hs01] at hpair; linarith
    have hrowsum : (∑ a : BoundedPlacement ex1LSNSpec, σ t u a) = 1 := (hσ t).row_sum u
    calc
      (9 / 10 : ℝ) = (9 / 10 : ℝ) * ∑ a, σ t u a := by rw [hrowsum, mul_one]
      _ = ∑ a, (9 / 10 : ℝ) * σ t u a := Finset.mul_sum _ _ _
      _ ≤ ∑ a, (∑ s', dpTransProb ex1LSNSpec u a s' *
              ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ (t + 1)) s') * σ t u a :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hrow a) ((hσ t).nonneg u a)
      _ = ∑ s', (∑ a, dpTransProb ex1LSNSpec u a s' * σ t u a) *
            ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ (t + 1)) s' := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  intro hsum
  have htend := hsum.tendsto_atTop_zero; rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  have hge : (9 / 10 : ℝ) ≤ (1 : ℝ) ^ (N + 1) *
      ProbabilityTheory.mdpStrategyTransitionOp (dpTransProb ex1LSNSpec) σ (N + 1)
        (ProbabilityTheory.mdpPolicyCost (dpStageCost ex1LSNSpec) (σ (N + 1))) x := by
    rw [one_pow, one_mul, ProbabilityTheory.mdpStrategyTransitionOp_succ]
    exact lower_bound_mdpStrategyTransitionOp hP hσ (hstep_ge N) N x
  have hlt := hN (N + 1) (Nat.le_succ N); rw [Real.dist_eq, sub_zero] at hlt
  linarith [le_trans hge (le_abs_self _)]

end WorkedExamplesAndErrata

end Papers.arxiv_2409_05025
