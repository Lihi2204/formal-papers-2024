module

/- Source paper attribution (adapted work):
   Title: GO Competition Challenge 3: Problem, Solvers, and Solution Analysis
   Authors: Jesse T. Holzer, Stephen Elbert, Hans Mittelmann, Richard O'Neill, HyungSeon Oh
   Source: https://arxiv.org/abs/2411.12033 (arXiv:2411.12033, 2024-11-18)
   Copyright (c) 2024 the authors, retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Distributed without warranties (CC BY 4.0 Section 5).
   This Lean 4 module is an AI-generated adapted formalization derived from the source paper.
   No endorsement by the original authors or licensors is implied. -/

public import Papers.arxiv_2411_12033.ObjectiveAndFeasibility

/-!
# Market Clearing Equilibrium Relaxation and Counterexamples

Formalization of the per-period system-wide real-power Market Clearing Equilibrium (MCE) problem,
offer-price monotonicity and penalty-dominance conditions, the Section 8.3 MCE relaxation
theorems for physically feasible and evaluation-feasible decisions, a concrete positive relaxation
witness, and concrete counterexamples for negative producer offer prices, small real-power
imbalance penalties, and negative shunt step lower bounds in `arXiv:2411.12033`.

## Main declarations

- **MCE feasibility and surplus**: `Papers.arxiv_2411_12033.IsMCEFeasible`,
  `Papers.arxiv_2411_12033.isMCEFeasible_def`, `Papers.arxiv_2411_12033.isMCEFeasible_iff`,
  `Papers.arxiv_2411_12033.mcePeriodSurplus`, `Papers.arxiv_2411_12033.mcePeriodSurplus_def`,
  `Papers.arxiv_2411_12033.mceTotalSurplus`, `Papers.arxiv_2411_12033.mceTotalSurplus_def`.
- **Offer-price monotonicity and dominance**: `Papers.arxiv_2411_12033.IsNoNegProducerOffer`,
  `Papers.arxiv_2411_12033.isNoNegProducerOffer_def`,
  `Papers.arxiv_2411_12033.isNoNegProducerOffer_iff`,
  `Papers.arxiv_2411_12033.IsDominatedConsumerOffer`,
  `Papers.arxiv_2411_12033.isDominatedConsumerOffer_def`,
  `Papers.arxiv_2411_12033.isDominatedConsumerOffer_iff`.
- **MCE relaxation theorems**:
  `Papers.arxiv_2411_12033.exists_mce_ge_marketSurplus_of_physicallyFeasible`,
  `Papers.arxiv_2411_12033.exists_mce_ge_marketSurplus_of_evaluationFeasible`.
- **Witness and counterexamples**:
  `Papers.arxiv_2411_12033.exists_mce_relaxation_positive_witness`,
  `Papers.arxiv_2411_12033.exists_negOffer_physicallyFeasible_gt_all_mce`,
  `Papers.arxiv_2411_12033.exists_smallPenalty_evaluationFeasible_gt_all_mce`,
  `Papers.arxiv_2411_12033.exists_negShuntMin_physicallyFeasible_gt_all_mce`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12033`), Section 8.3
"Competition Results Over All Solvers" (`\label{sec:general_results}`, lines 1020–1028),
formalizing the single system-wide real-power Market Clearing Equilibrium (MCE) reference value
and the conditions under which MCE behaves as a relaxation of the full problem.
The relaxation theorems explicitly include the nonnegative shunt-step lower bound
`∀ j ∈ G.shDevs, 0 ≤ G.shuntMin j`, corresponding to the prose in Section "Device settings and
feasible regions" (line 439) interpreting shunt variables $u_{jt}$ as nonnegative counts of
activated steps; `exists_negShuntMin_physicallyFeasible_gt_all_mce` shows this condition is
necessary.
-/

@[expose] public section

namespace Papers.arxiv_2411_12033

/-! ### Market Clearing Equilibrium (MCE) Problem -/

section MCEProblem

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device]

section FeasiblePred
variable [DecidableEq Device]

/-- Feasibility of a real-power dispatch `p` for the system-wide Market Clearing Equilibrium
(MCE) relaxation: nonnegative bounded output/consumption in `[0, G.pMax j t]` and per-period
aggregate producer-consumer balance. -/
def IsMCEFeasible (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (p : Device → Fin nTime → ℝ) : Prop :=
  (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime, 0 ≤ p j t ∧ p j t ≤ G.pMax j t) ∧
    ∀ t : Fin nTime, ∑ j ∈ G.prDevs, p j t = ∑ j ∈ G.csDevs, p j t

/-- Definitional unfolding of `IsMCEFeasible`. -/
lemma isMCEFeasible_def (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (p : Device → Fin nTime → ℝ) : IsMCEFeasible G p =
      ((∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime, 0 ≤ p j t ∧ p j t ≤ G.pMax j t) ∧
        ∀ t : Fin nTime, ∑ j ∈ G.prDevs, p j t = ∑ j ∈ G.csDevs, p j t) := rfl

/-- Characterization of `IsMCEFeasible`. -/
@[simp, grind =]
theorem isMCEFeasible_iff (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (p : Device → Fin nTime → ℝ) : IsMCEFeasible G p ↔
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime, 0 ≤ p j t ∧ p j t ≤ G.pMax j t) ∧
        ∀ t : Fin nTime, ∑ j ∈ G.prDevs, p j t = ∑ j ∈ G.csDevs, p j t := Iff.rfl

end FeasiblePred

/-- Per-period MCE market surplus `(∑ cs, D_t * C^{en}_{jt}(p_{jt})) - ∑ pr, D_t *
C^{en}_{jt}(p_{jt})` in time interval `t`. -/
def mcePeriodSurplus (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (p : Device → Fin nTime → ℝ) (t : Fin nTime) : ℝ :=
  (∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (p j t)) -
    ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (p j t)

/-- Definitional unfolding of `mcePeriodSurplus`. -/
lemma mcePeriodSurplus_def (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (p : Device → Fin nTime → ℝ) (t : Fin nTime) : mcePeriodSurplus G p t =
      (∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (p j t)) -
        ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (p j t) := rfl

/-- Total MCE market surplus summed across all time intervals `t : Fin nTime`. -/
def mceTotalSurplus (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (p : Device → Fin nTime → ℝ) : ℝ := ∑ t : Fin nTime, mcePeriodSurplus G p t

/-- Definitional unfolding of `mceTotalSurplus`. -/
lemma mceTotalSurplus_def (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (p : Device → Fin nTime → ℝ) :
    mceTotalSurplus G p = ∑ t : Fin nTime, mcePeriodSurplus G p t := rfl

end MCEProblem

/-! ### Offer-Price Monotonicity and Penalty-Dominance Predicates -/

section OfferPredicates

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device]

/-- Nonnegative marginal offer prices for producers: `G.energyFn j t` is nondecreasing on
`[0, G.pMax j t]` for every producer `j ∈ G.prDevs` and time interval `t`. -/
def IsNoNegProducerOffer (G : GridNetwork Bus Device Contingency Zone Constraint nTime) : Prop :=
  ∀ j ∈ G.prDevs, ∀ t : Fin nTime, MonotoneOn (G.energyFn j t) (Set.Icc 0 (G.pMax j t))

/-- Definitional unfolding of `IsNoNegProducerOffer`. -/
lemma isNoNegProducerOffer_def (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsNoNegProducerOffer G = (∀ j ∈ G.prDevs, ∀ t : Fin nTime,
      MonotoneOn (G.energyFn j t) (Set.Icc 0 (G.pMax j t))) := rfl

/-- Characterization of `IsNoNegProducerOffer`. -/
@[simp, grind =]
theorem isNoNegProducerOffer_iff (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsNoNegProducerOffer G ↔ ∀ j ∈ G.prDevs, ∀ t : Fin nTime,
      MonotoneOn (G.energyFn j t) (Set.Icc 0 (G.pMax j t)) := Iff.rfl

/-- Consumer marginal bid values dominated by the real-power imbalance penalty coefficient
`G.pPenalty` on `[0, G.pMax j t]` for every consumer `j ∈ G.csDevs` and time interval `t`. -/
def IsDominatedConsumerOffer
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) : Prop :=
  ∀ j ∈ G.csDevs, ∀ t : Fin nTime, ∀ x y : ℝ,
    0 ≤ x → x ≤ y → y ≤ G.pMax j t → G.energyFn j t y - G.energyFn j t x ≤ G.pPenalty * (y - x)

/-- Definitional unfolding of `IsDominatedConsumerOffer`. -/
lemma isDominatedConsumerOffer_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsDominatedConsumerOffer G = (∀ j ∈ G.csDevs, ∀ t : Fin nTime, ∀ x y : ℝ,
      0 ≤ x → x ≤ y → y ≤ G.pMax j t →
      G.energyFn j t y - G.energyFn j t x ≤ G.pPenalty * (y - x)) := rfl

/-- Characterization of `IsDominatedConsumerOffer`. -/
@[simp, grind =]
theorem isDominatedConsumerOffer_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsDominatedConsumerOffer G ↔ ∀ j ∈ G.csDevs, ∀ t : Fin nTime, ∀ x y : ℝ,
      0 ≤ x → x ≤ y → y ≤ G.pMax j t →
      G.energyFn j t y - G.energyFn j t x ≤ G.pPenalty * (y - x) := Iff.rfl

end OfferPredicates

/-! ### Section 8.3 MCE Relaxation Theorems -/

section RelaxationTheorems

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}

private lemma marketSurplusObj_le_sum_energy_sub_pImbalance
    [Fintype Bus] [DecidableEq Bus] [Fintype Device] [DecidableEq Device]
    [Fintype Contingency] [Fintype Zone]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hdur : IsPositiveDurations G) (hcost : IsNonnegCostParams G)
    (heval : IsEvaluationFeasible G d) :
    marketSurplusObj G d ≤
      ∑ t : Fin nTime,
        ((∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          (∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          ∑ i : Bus, pImbalancePenalty G d i t) := by
  rw [isEvaluationFeasible_iff] at heval
  rcases heval with ⟨-, -, hdisc, -, -, -, hrsv, -, -, hzrc, -⟩
  have hworst : 0 ≤ totalWorstCtgPenalty G d := totalWorstCtgPenalty_nonneg hcost hdur
  have havg : 0 ≤ totalAvgCtgPenalty G d := totalAvgCtgPenalty_nonneg hcost hdur
  have hen : 0 ≤ ∑ j ∈ G.prDevs ∪ G.csDevs,
      ∑ e ∈ G.enConstraints j, multiEnergyPenalty G d j e :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun e _ ↦ multiEnergyPenalty_nonneg hcost j e
  have htime : ∀ t : Fin nTime, timeBaseObj G d t ≤
      (∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
        (∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
        ∑ i : Bus, pImbalancePenalty G d i t := by
    intro t
    have hdev : 0 ≤ ∑ j ∈ G.prDevs ∪ G.csDevs, (reserveTerm G d j t + startupCostTerm G d j t +
        shutdownCostTerm G d j t + noLoadCostTerm G d j t) := Finset.sum_nonneg fun j hj ↦
      add_nonneg (add_nonneg (add_nonneg (reserveTerm_nonneg hcost hdur hrsv hj t)
        (startupCostTerm_nonneg hcost j t)) (shutdownCostTerm_nonneg hcost j t))
        (noLoadCostTerm_nonneg hcost hdur hdisc hj t)
    have hac : 0 ≤ ∑ j ∈ G.acDevs, (switchingCost G d j t + branchOverloadPenalty G d j t) :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg
        (switchingCost_nonneg hcost hdur j t) (branchOverloadPenalty_nonneg hcost hdur j t)
    have hzone : 0 ≤ ∑ n : Zone, zonalReservePenalty G d n t := Finset.sum_nonneg fun n _ ↦ by
      have hshort : 0 ≤ d.pRsvShort n t := by
        rw [((isZonalReserveConsistent_iff G d).mp hzrc n t).2]
        exact computedRsvShort_nonneg G d n t
      exact zonalReservePenalty_nonneg hcost hdur hshort
    have hqimb : 0 ≤ ∑ i : Bus, qImbalancePenalty G d i t :=
      Finset.sum_nonneg fun i _ ↦ qImbalancePenalty_nonneg hcost hdur i t
    have hpsplit : ∑ i : Bus, (pImbalancePenalty G d i t + qImbalancePenalty G d i t) =
        (∑ i : Bus, pImbalancePenalty G d i t) + ∑ i : Bus, qImbalancePenalty G d i t :=
      Finset.sum_add_distrib
    have hcs_en : ∑ j ∈ G.csDevs, energyTerm G d j t =
        ∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t) :=
      Finset.sum_congr rfl fun j _ ↦ energyTerm_def G d j t
    have hpr_en : ∑ j ∈ G.prDevs, energyTerm G d j t =
        ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t) :=
      Finset.sum_congr rfl fun j _ ↦ energyTerm_def G d j t
    rw [timeBaseObj_def, hcs_en, hpr_en, hpsplit]; linarith
  rw [marketSurplusObj_def, baseCaseObj_def]
  have hsum : ∑ t : Fin nTime, timeBaseObj G d t ≤
      ∑ t : Fin nTime, ((∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
        (∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
        ∑ i : Bus, pImbalancePenalty G d i t) := Finset.sum_le_sum fun t _ ↦ htime t
  linarith

private lemma pDev_bounds_of_isEvaluationFeasible
    [DecidableEq Bus] [Fintype Device] [DecidableEq Device]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hpbounds : ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      0 ≤ G.pMin j t ∧ G.pMin j t ≤ G.pMax j t)
    (heval : IsEvaluationFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs) (t : Fin nTime) :
    d.pDev j t ∈ Set.Icc 0 (G.pMax j t) := by
  rw [isEvaluationFeasible_iff] at heval
  rcases heval with ⟨-, -, hdisc, -, hbnd, -, -, -, -, -, -⟩
  have hu := ((isDiscreteFeasible_iff G d).mp hdisc).1 j (Finset.mem_union_left G.acDevs hj) t
  exact pDev_mem_Icc_of_nonneg_bounds hbnd hj (hpbounds j hj t).1 (hpbounds j hj t).2 hu.1 hu.2

private lemma scaleProducers_period_step
    [Fintype Device] [DecidableEq Device]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hdur : IsPositiveDurations G)
    (hpbounds : ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      0 ≤ G.pMin j t ∧ G.pMin j t ≤ G.pMax j t)
    (hoffer : IsNoNegProducerOffer G)
    (hmem : ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime, d.pDev j t ∈ Set.Icc 0 (G.pMax j t))
    (t : Fin nTime)
    (hcp : ∑ j ∈ G.csDevs, d.pDev j t ≤ ∑ j ∈ G.prDevs, d.pDev j t) :
    let P := ∑ j ∈ G.prDevs, d.pDev j t
    let C := ∑ j ∈ G.csDevs, d.pDev j t
    let pt : Device → ℝ := fun j ↦
      if j ∈ G.prDevs then (if 0 < P then (C / P) * d.pDev j t else 0) else d.pDev j t
    (∀ j ∈ G.prDevs ∪ G.csDevs, 0 ≤ pt j ∧ pt j ≤ G.pMax j t) ∧
    (∑ j ∈ G.prDevs, pt j = ∑ j ∈ G.csDevs, pt j) ∧
    ((∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
        ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t) ≤
      (∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (pt j)) -
        ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (pt j)) := by
  intro P C pt
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun j hj ↦
    (hmem j (Finset.mem_union_left G.csDevs hj) t).1
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j hj ↦
    (hmem j (Finset.mem_union_right G.prDevs hj) t).1
  have hdur_pos : 0 < G.duration t := (isPositiveDurations_iff G).mp hdur t
  have hpr_mem : ∀ j ∈ G.prDevs, pt j ∈ Set.Icc 0 (G.pMax j t) := by
    intro j hj; have hjU : j ∈ G.prDevs ∪ G.csDevs := Finset.mem_union_left G.csDevs hj
    have hdj := hmem j hjU t
    have hpmax : 0 ≤ G.pMax j t := (hpbounds j hjU t).1.trans (hpbounds j hjU t).2
    dsimp only [pt]; simp only [hj, ↓reduceIte]; split_ifs with hP_pos
    · exact ⟨mul_nonneg (div_nonneg hC_nonneg hP_pos.le) hdj.1,
        (mul_le_of_le_one_left hdj.1 ((div_le_one hP_pos).mpr hcp)).trans hdj.2⟩
    · exact ⟨le_rfl, hpmax⟩
  have hpr_le : ∀ j ∈ G.prDevs, pt j ≤ d.pDev j t := by
    intro j hj; have hdj := hmem j (Finset.mem_union_left G.csDevs hj) t
    dsimp only [pt]; simp only [hj, ↓reduceIte]; split_ifs with hP_pos
    · exact mul_le_of_le_one_left hdj.1 ((div_le_one hP_pos).mpr hcp)
    · exact hdj.1
  have hcs_eq : ∀ j ∈ G.csDevs, pt j = d.pDev j t := fun j hj ↦ by
    have hnot : j ∉ G.prDevs := Finset.disjoint_right.mp (disjoint_prDevs_csDevs G) hj
    dsimp only [pt]; simp only [hnot, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro j hjU; rcases Finset.mem_union.mp hjU with hj | hj
    · exact hpr_mem j hj
    · rw [hcs_eq j hj]; exact hmem j hjU t
  · have hsum_cs : ∑ j ∈ G.csDevs, pt j = C := Finset.sum_congr rfl fun j hj ↦ hcs_eq j hj
    rw [hsum_cs]; by_cases hP_pos : 0 < P
    · have hsum_pr : ∑ j ∈ G.prDevs, pt j = ∑ j ∈ G.prDevs, (C / P) * d.pDev j t :=
        Finset.sum_congr rfl fun j hj ↦ by simp only [pt, hj, hP_pos, ↓reduceIte]
      rw [hsum_pr, ← Finset.mul_sum]; change (C / P) * P = C; rw [div_mul_cancel₀ _ hP_pos.ne']
    · have hP_zero : P = 0 := le_antisymm (not_lt.mp hP_pos) hP_nonneg
      have hC_zero : C = 0 := le_antisymm (hcp.trans hP_zero.le) hC_nonneg
      have hsum_pr : ∑ j ∈ G.prDevs, pt j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp only [pt, hj, hP_pos, ↓reduceIte]
      rw [hsum_pr, hC_zero]
  · have hcs_sum_eq : ∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (pt j) =
        ∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hcs_eq j hj]
    have hpr_sum_le : ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (pt j) ≤
        ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t) :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
        (((isNoNegProducerOffer_iff G).mp hoffer j hj t)
          (hpr_mem j hj) (hmem j (Finset.mem_union_left G.csDevs hj) t) (hpr_le j hj))
        hdur_pos.le
    linarith

private lemma scaleConsumers_period_step
    [Fintype Bus] [Fintype Device] [DecidableEq Device]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hdur : IsPositiveDurations G) (hcost : IsNonnegCostParams G)
    (hdom : IsDominatedConsumerOffer G)
    (hmem : ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime, d.pDev j t ∈ Set.Icc 0 (G.pMax j t))
    (t : Fin nTime)
    (hloss : -∑ i : Bus, d.pBus i t ≤
      (∑ j ∈ G.prDevs, d.pDev j t) - (∑ j ∈ G.csDevs, d.pDev j t))
    (hpc : ∑ j ∈ G.prDevs, d.pDev j t < ∑ j ∈ G.csDevs, d.pDev j t) :
    let P := ∑ j ∈ G.prDevs, d.pDev j t
    let C := ∑ j ∈ G.csDevs, d.pDev j t
    let pt : Device → ℝ := fun j ↦
      if j ∈ G.csDevs then (P / C) * d.pDev j t else d.pDev j t
    (∀ j ∈ G.prDevs ∪ G.csDevs, 0 ≤ pt j ∧ pt j ≤ G.pMax j t) ∧
    (∑ j ∈ G.prDevs, pt j = ∑ j ∈ G.csDevs, pt j) ∧
    ((∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
        (∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
        ∑ i : Bus, pImbalancePenalty G d i t ≤
      (∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (pt j)) -
        ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (pt j)) := by
  intro P C pt
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun j hj ↦
    (hmem j (Finset.mem_union_left G.csDevs hj) t).1
  have hC_pos : 0 < C := lt_of_le_of_lt hP_nonneg hpc
  have hratio0 : 0 ≤ P / C := div_nonneg hP_nonneg hC_pos.le
  have hratio1 : P / C ≤ 1 := (div_le_one hC_pos).mpr hpc.le
  have hdur_pos : 0 < G.duration t := (isPositiveDurations_iff G).mp hdur t
  have hpPen_nonneg : 0 ≤ G.pPenalty := ((isNonnegCostParams_iff G).mp hcost).2.2.2.2.1
  have hcs_mem : ∀ j ∈ G.csDevs, pt j ∈ Set.Icc 0 (G.pMax j t) := fun j hj ↦ by
    have hdj := hmem j (Finset.mem_union_right G.prDevs hj) t
    dsimp only [pt]; simp only [hj, ↓reduceIte]
    exact ⟨mul_nonneg hratio0 hdj.1, (mul_le_of_le_one_left hdj.1 hratio1).trans hdj.2⟩
  have hcs_le : ∀ j ∈ G.csDevs, pt j ≤ d.pDev j t := fun j hj ↦ by
    have hdj := hmem j (Finset.mem_union_right G.prDevs hj) t
    dsimp only [pt]; simp only [hj, ↓reduceIte]; exact mul_le_of_le_one_left hdj.1 hratio1
  have hpr_eq : ∀ j ∈ G.prDevs, pt j = d.pDev j t := fun j hj ↦ by
    have hnot : j ∉ G.csDevs := Finset.disjoint_left.mp (disjoint_prDevs_csDevs G) hj
    dsimp only [pt]; simp only [hnot, ↓reduceIte]
  have hsum_cs : ∑ j ∈ G.csDevs, pt j = P := by
    have hsum : ∑ j ∈ G.csDevs, pt j = ∑ j ∈ G.csDevs, (P / C) * d.pDev j t :=
      Finset.sum_congr rfl fun j hj ↦ by simp only [pt, hj, ↓reduceIte]
    rw [hsum, ← Finset.mul_sum]; change (P / C) * C = P; exact div_mul_cancel₀ _ hC_pos.ne'
  have hsum_pr : ∑ j ∈ G.prDevs, pt j = P := Finset.sum_congr rfl fun j hj ↦ hpr_eq j hj
  refine ⟨?_, ?_, ?_⟩
  · intro j hjU; rcases Finset.mem_union.mp hjU with hj | hj
    · rw [hpr_eq j hj]; exact hmem j hjU t
    · exact hcs_mem j hj
  · rw [hsum_pr, hsum_cs]
  · have hpr_en : ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (pt j) =
        ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hpr_eq j hj]
    have hdiff_cs :
        (∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          (∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (pt j)) ≤
          ∑ i : Bus, pImbalancePenalty G d i t := by
      have hdom_sum : ∑ j ∈ G.csDevs, (G.energyFn j t (d.pDev j t) - G.energyFn j t (pt j)) ≤
          G.pPenalty * (C - P) := by
        calc
          ∑ j ∈ G.csDevs, (G.energyFn j t (d.pDev j t) - G.energyFn j t (pt j))
            ≤ ∑ j ∈ G.csDevs, G.pPenalty * (d.pDev j t - pt j) :=
              Finset.sum_le_sum fun j hj ↦ (isDominatedConsumerOffer_iff G).mp hdom j hj t
                (pt j) (d.pDev j t) (hcs_mem j hj).1 (hcs_le j hj)
                (hmem j (Finset.mem_union_right G.prDevs hj) t).2
          _ = G.pPenalty * ∑ j ∈ G.csDevs, (d.pDev j t - pt j) := by rw [← Finset.mul_sum]
          _ = G.pPenalty * (C - P) := by rw [Finset.sum_sub_distrib, hsum_cs]
      have himb_bound : C - P ≤ ∑ i : Bus, |d.pBus i t| := by
        have hsum_le_abs : ∑ i : Bus, d.pBus i t ≤ ∑ i : Bus, |d.pBus i t| :=
          Finset.sum_le_sum fun i _ ↦ le_abs_self (d.pBus i t)
        linarith
      calc
        (∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
            (∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (pt j))
          = G.duration t * ∑ j ∈ G.csDevs, (G.energyFn j t (d.pDev j t) - G.energyFn j t (pt j)) :=
            by rw [← Finset.sum_sub_distrib, Finset.mul_sum]
               exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ G.duration t * (G.pPenalty * (C - P)) :=
            mul_le_mul_of_nonneg_left hdom_sum hdur_pos.le
        _ = (G.duration t * G.pPenalty) * (C - P) := by ring
        _ ≤ (G.duration t * G.pPenalty) * ∑ i : Bus, |d.pBus i t| :=
            mul_le_mul_of_nonneg_left himb_bound (mul_nonneg hdur_pos.le hpPen_nonneg)
        _ = ∑ i : Bus, pImbalancePenalty G d i t := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (pImbalancePenalty_def G d i t).symm
    linarith

/-- MCE relaxation theorem for physically feasible decisions: on a passive network with
positive durations, nonnegative cost parameters, nonnegative device limits `0 ≤ pMin ≤ pMax`,
nonnegative shunt step lower bounds `0 ≤ shuntMin`, and nondecreasing producer energy offers,
every physically feasible decision is dominated in market surplus by a feasible MCE dispatch. -/
theorem exists_mce_ge_marketSurplus_of_physicallyFeasible
    [Fintype Bus] [DecidableEq Bus] [Fintype Device] [DecidableEq Device]
    [Fintype Contingency] [Fintype Zone]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hpass : IsPassiveNetwork G) (hdur : IsPositiveDurations G)
    (hcost : IsNonnegCostParams G)
    (hpbounds : ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      0 ≤ G.pMin j t ∧ G.pMin j t ≤ G.pMax j t)
    (hshunt : ∀ j ∈ G.shDevs, 0 ≤ G.shuntMin j)
    (hoffer : IsNoNegProducerOffer G) (hphys : IsPhysicallyFeasible G d) :
    ∃ p' : Device → Fin nTime → ℝ,
      IsMCEFeasible G p' ∧ marketSurplusObj G d ≤ mceTotalSurplus G p' := by
  obtain ⟨heval, himb⟩ := (isPhysicallyFeasible_iff G d).mp hphys
  have hmem : ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      d.pDev j t ∈ Set.Icc 0 (G.pMax j t) :=
    fun j hj t ↦ pDev_bounds_of_isEvaluationFeasible hpbounds heval hj t
  obtain ⟨hcoord, hpf, hdisc, -⟩ := (isEvaluationFeasible_iff G d).mp heval
  have hcp : ∀ t : Fin nTime, ∑ j ∈ G.csDevs, d.pDev j t ≤ ∑ j ∈ G.prDevs, d.pDev j t := fun t ↦
    sum_consumer_le_sum_producer_of_zero_imbalance hcoord hpf hpass t
      (fun i ↦ (himb i t).1)
      (fun j hj ↦ dc_zero_loss_of_isDiscreteFeasible hdisc hj t)
      (fun j hj ↦ u_nonneg_of_isDiscreteFeasible hdisc (Finset.mem_union_right _ hj) t)
      (fun j hj ↦ shunt_u_nonneg_of_isDiscreteFeasible hdisc hj (hshunt j hj) t)
  let p' : Device → Fin nTime → ℝ := fun j t ↦
    let P := ∑ k ∈ G.prDevs, d.pDev k t
    let C := ∑ k ∈ G.csDevs, d.pDev k t
    if j ∈ G.prDevs then (if 0 < P then (C / P) * d.pDev j t else 0) else d.pDev j t
  have hstep : ∀ t : Fin nTime,
      (∀ j ∈ G.prDevs ∪ G.csDevs, 0 ≤ p' j t ∧ p' j t ≤ G.pMax j t) ∧
      (∑ j ∈ G.prDevs, p' j t = ∑ j ∈ G.csDevs, p' j t) ∧
      ((∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t) ≤
        mcePeriodSurplus G p' t) := fun t ↦ by
    rw [mcePeriodSurplus_def]
    exact scaleProducers_period_step hdur hpbounds hoffer hmem t (hcp t)
  have himb0 : ∀ t : Fin nTime, ∑ i : Bus, pImbalancePenalty G d i t = 0 := fun t ↦
    Finset.sum_eq_zero fun i _ ↦ (hphys.imbalance_penalties_zero i t).1
  refine ⟨p', (isMCEFeasible_iff G p').mpr ⟨fun j hj t ↦ (hstep t).1 j hj, fun t ↦ (hstep t).2.1⟩,
    ?_⟩
  calc marketSurplusObj G d
    _ ≤ ∑ t : Fin nTime, ((∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          (∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          ∑ i : Bus, pImbalancePenalty G d i t) :=
        marketSurplusObj_le_sum_energy_sub_pImbalance hdur hcost heval
    _ = ∑ t : Fin nTime, ((∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          ∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [himb0 t, sub_zero]
    _ ≤ ∑ t : Fin nTime, mcePeriodSurplus G p' t := Finset.sum_le_sum fun t _ ↦ (hstep t).2.2
    _ = mceTotalSurplus G p' := (mceTotalSurplus_def G p').symm

/-- MCE relaxation theorem for arbitrary evaluation-feasible decisions: adding consumer
offer dominance `IsDominatedConsumerOffer G` (marginal load value at most `G.pPenalty`) ensures
every evaluation-feasible decision is dominated in market surplus by a feasible MCE dispatch. -/
theorem exists_mce_ge_marketSurplus_of_evaluationFeasible
    [Fintype Bus] [DecidableEq Bus] [Fintype Device] [DecidableEq Device]
    [Fintype Contingency] [Fintype Zone]
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hpass : IsPassiveNetwork G) (hdur : IsPositiveDurations G) (hcost : IsNonnegCostParams G)
    (hpbounds : ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      0 ≤ G.pMin j t ∧ G.pMin j t ≤ G.pMax j t)
    (hshunt : ∀ j ∈ G.shDevs, 0 ≤ G.shuntMin j)
    (hoffer : IsNoNegProducerOffer G) (hdom : IsDominatedConsumerOffer G)
    (heval : IsEvaluationFeasible G d) :
    ∃ p' : Device → Fin nTime → ℝ,
      IsMCEFeasible G p' ∧ marketSurplusObj G d ≤ mceTotalSurplus G p' := by
  have hmem : ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      d.pDev j t ∈ Set.Icc 0 (G.pMax j t) :=
    fun j hj t ↦ pDev_bounds_of_isEvaluationFeasible hpbounds heval hj t
  obtain ⟨hcoord, hpf, hdisc, -⟩ := (isEvaluationFeasible_iff G d).mp heval
  have hloss : ∀ t : Fin nTime, -∑ i : Bus, d.pBus i t ≤
      (∑ j ∈ G.prDevs, d.pDev j t) - (∑ j ∈ G.csDevs, d.pDev j t) := fun t ↦
    sum_producer_sub_consumer_ge_of_passive hcoord hpf hpass t
      (fun j hj ↦ dc_zero_loss_of_isDiscreteFeasible hdisc hj t)
      (fun j hj ↦ u_nonneg_of_isDiscreteFeasible hdisc (Finset.mem_union_right _ hj) t)
      (fun j hj ↦ shunt_u_nonneg_of_isDiscreteFeasible hdisc hj (hshunt j hj) t)
  classical
  let p' : Device → Fin nTime → ℝ := fun j t ↦
    let P := ∑ k ∈ G.prDevs, d.pDev k t
    let C := ∑ k ∈ G.csDevs, d.pDev k t
    if C ≤ P then
      if j ∈ G.prDevs then (if 0 < P then (C / P) * d.pDev j t else 0) else d.pDev j t
    else if j ∈ G.csDevs then (P / C) * d.pDev j t else d.pDev j t
  have hstep : ∀ t : Fin nTime,
      (∀ j ∈ G.prDevs ∪ G.csDevs, 0 ≤ p' j t ∧ p' j t ≤ G.pMax j t) ∧
      (∑ j ∈ G.prDevs, p' j t = ∑ j ∈ G.csDevs, p' j t) ∧
      ((∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          (∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          ∑ i : Bus, pImbalancePenalty G d i t ≤ mcePeriodSurplus G p' t) := by
    intro t; rw [mcePeriodSurplus_def]
    by_cases hcp : ∑ k ∈ G.csDevs, d.pDev k t ≤ ∑ k ∈ G.prDevs, d.pDev k t
    · have hp'_eq : ∀ j : Device, p' j t = if j ∈ G.prDevs then
          (if 0 < ∑ k ∈ G.prDevs, d.pDev k t then
            ((∑ k ∈ G.csDevs, d.pDev k t) / ∑ k ∈ G.prDevs, d.pDev k t) * d.pDev j t else 0)
          else d.pDev j t := fun j ↦ by simp only [p', hcp, ↓reduceIte]
      simp_rw [hp'_eq]
      obtain ⟨hb, heq, hsur⟩ := scaleProducers_period_step hdur hpbounds hoffer hmem t hcp
      have himb_nonneg : 0 ≤ ∑ i : Bus, pImbalancePenalty G d i t :=
        Finset.sum_nonneg fun i _ ↦ pImbalancePenalty_nonneg hcost hdur i t
      exact ⟨hb, heq, by linarith⟩
    · have hpc : ∑ k ∈ G.prDevs, d.pDev k t < ∑ k ∈ G.csDevs, d.pDev k t := lt_of_not_ge hcp
      have hp'_eq : ∀ j : Device, p' j t = if j ∈ G.csDevs then
          ((∑ k ∈ G.prDevs, d.pDev k t) / ∑ k ∈ G.csDevs, d.pDev k t) * d.pDev j t
          else d.pDev j t := fun j ↦ by simp only [p', hcp, ↓reduceIte]
      simp_rw [hp'_eq]
      exact scaleConsumers_period_step hdur hcost hdom hmem t (hloss t) hpc
  refine ⟨p', (isMCEFeasible_iff G p').mpr ⟨fun j hj t ↦ (hstep t).1 j hj, fun t ↦ (hstep t).2.1⟩,
    ?_⟩
  calc marketSurplusObj G d
    _ ≤ ∑ t : Fin nTime, ((∑ j ∈ G.csDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          (∑ j ∈ G.prDevs, G.duration t * G.energyFn j t (d.pDev j t)) -
          ∑ i : Bus, pImbalancePenalty G d i t) :=
        marketSurplusObj_le_sum_energy_sub_pImbalance hdur hcost heval
    _ ≤ ∑ t : Fin nTime, mcePeriodSurplus G p' t := Finset.sum_le_sum fun t _ ↦ (hstep t).2.2
    _ = mceTotalSurplus G p' := (mceTotalSurplus_def G p').symm

end RelaxationTheorems

/-! ### Positive MCE Relaxation Witness and Section 8.3 Counterexamples -/

section WitnessesAndCounterexamples

private lemma fin2_connected_01 (G : SimpleGraph (Fin 2)) (h01 : G.Adj 0 1) : G.Connected := by
  refine ⟨fun a b ↦ ?_⟩; fin_cases a <;> fin_cases b
  exacts [.refl _, h01.reachable, h01.symm.reachable, .refl _]

private def twoBusKind : Fin 5 → DeviceKind
  | 0 => .producer | 1 => .consumer | 4 => .shunt | _ => .acBranch

private def twoBusBusOf : Fin 5 → Fin 2
  | 0 => 0 | _ => 1

private noncomputable def twoBusGrid (f0 f1 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ)
    (shMin : ℤ) (ySh : ℂ) :
    GridNetwork (Fin 2) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 1 :=
  { deviceKind := twoBusKind, busOf := twoBusBusOf, fromBus := fun _ ↦ 0, toBus := fun _ ↦ 1,
    outagedBranch := fun _ ↦ 3, inZoneDevs := fun _ ↦ Finset.univ, mustRun := fun _ ↦ ∅,
    forcedOutage := fun _ ↦ ∅, downtimeWindow := fun _ _ ↦ ∅, uptimeWindow := fun _ _ ↦ ∅,
    suConstraints := fun _ ↦ ∅, sdConstraints := fun _ ↦ ∅, enConstraints := fun _ ↦ ∅,
    suWindow := fun _ ↦ ∅, sdWindow := fun _ ↦ ∅, initStatus := fun j ↦ if j = 3 then 0 else 1,
    shuntMin := fun _ ↦ shMin, shuntMax := fun _ ↦ 1, tauMin := fun _ ↦ 1, tauMax := fun _ ↦ 1,
    phiMin := fun _ ↦ 0, phiMax := fun _ ↦ 0, dcPMax := fun _ ↦ 0, dcQMinFr := fun _ ↦ 0,
    dcQMaxFr := fun _ ↦ 0, dcQMinTo := fun _ ↦ 0, dcQMaxTo := fun _ ↦ 0,
    vMin := fun _ ↦ 0.9, vMax := fun _ ↦ 1.1, suMax := fun _ _ ↦ 1, sdMax := fun _ _ ↦ 1,
    pMin := fun _ _ ↦ 0, pMax := fun j _ ↦ if j = 0 then pMax0 else pMax1,
    qMin := fun _ _ ↦ -10, qMax := fun _ _ ↦ 10, rsvMax := fun _ _ ↦ 10,
    initPower := fun _ ↦ 0, rampUp := fun _ ↦ 10, rampDown := fun _ ↦ 10,
    rampSu := fun _ ↦ 10, rampSd := fun _ ↦ 10, yShunt := fun _ ↦ ySh,
    ySeries := fun _ ↦ (1 : ℂ) - (2 : ℂ) * Complex.I, yFrom := fun _ ↦ 0, yTo := fun _ ↦ 0,
    bSeries := fun _ ↦ -2, slackFactor := uniformSlackFactor (Fin 2), duration := fun _ ↦ 1,
    rsvCost := fun _ ↦ 0, suCost := fun _ ↦ 0, sdCost := fun _ ↦ 0, onCost := fun _ ↦ 0,
    pPenalty := pPen, qPenalty := 100, sPenalty := 100, swCost := 0, enPenalty := 100,
    zoneRsvPenalty := fun _ ↦ 100, reserveFactor := fun _ ↦ 0, sMax := fun _ ↦ 10,
    sMaxCtg := fun _ ↦ 10, enConst := fun _ _ ↦ 0, enCoeff := fun _ _ _ ↦ 0,
    energyFn := fun j _ p ↦ if j = 0 then f0 p else f1 p,
    energyDomMin := fun _ _ ↦ 0, energyDomMax := fun _ _ ↦ 10 }

private noncomputable def twoBusDecision (θ1 : ℝ) (w1 : ℂ) (p0 q0 p1 q1 pSh : ℝ) (uSh : ℤ)
    (pFr2 qFr2 pTo2 qTo2 pBus0 pBus1 thetaCtg0 pCtg2 pSlack0 : ℝ) :
    GridDecision (Fin 2) (Fin 5) (Fin 1) (Fin 1) 1 :=
  { v := fun _ _ ↦ 1, θ := fun i _ ↦ if i = 0 then 0 else θ1,
    w := fun i _ ↦ if i = 0 then 1 else w1,
    pBus := fun i _ ↦ if i = 0 then pBus0 else pBus1, qBus := fun _ _ ↦ 0,
    sBus := fun i _ ↦ if i = 0 then (pBus0 : ℂ) else (pBus1 : ℂ),
    pDev := fun j _ ↦ if j = 0 then p0 else if j = 1 then p1 else if j = 4 then pSh else 0,
    qDev := fun j _ ↦ if j = 0 then q0 else if j = 1 then q1 else 0,
    sDev := fun j _ ↦ if j = 0 then (p0 : ℂ) + Complex.I * (q0 : ℂ)
      else if j = 1 then (p1 : ℂ) + Complex.I * (q1 : ℂ) else if j = 4 then (pSh : ℂ) else 0,
    pFr := fun j _ ↦ if j = 2 then pFr2 else 0, qFr := fun j _ ↦ if j = 2 then qFr2 else 0,
    pTo := fun j _ ↦ if j = 2 then pTo2 else 0, qTo := fun j _ ↦ if j = 2 then qTo2 else 0,
    sFr := fun j _ ↦ if j = 2 then (pFr2 : ℂ) + Complex.I * (qFr2 : ℂ) else 0,
    sTo := fun j _ ↦ if j = 2 then (pTo2 : ℂ) + Complex.I * (qTo2 : ℂ) else 0,
    tau := fun _ _ ↦ 1, phi := fun _ _ ↦ 0, nu := fun _ _ ↦ 1,
    u := fun j _ ↦ if j = 3 then 0 else if j = 4 then uSh else 1,
    uSu := fun _ _ ↦ 0, uSd := fun _ _ ↦ 0, pRsv := fun _ _ ↦ 0, pRsvReq := fun _ _ ↦ 0,
    pRsvShort := fun _ _ ↦ 0, thetaCtg := fun i _ _ ↦ if i = 0 then thetaCtg0 else 0,
    pCtg := fun j _ _ ↦ if j = 2 then pCtg2 else 0, pSlack := fun _ ↦ pSlack0 }

private lemma twoBusGrid_sets (f0 f1 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ) (shMin : ℤ) (ySh : ℂ) :
    (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).prDevs = {0} ∧
    (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).csDevs = {1} ∧
    (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).shDevs = {4} ∧
    (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).acDevs = {2, 3} ∧
    (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).dcDevs = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext j; simp only [mem_prDevs, mem_csDevs, mem_shDevs, mem_acDevs, mem_dcDevs]
      fin_cases j <;> simp [twoBusGrid, twoBusKind]

private lemma twoBusGrid_incidences (f0 f1 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ)
    (shMin : ℤ) (ySh : ℂ) (i : Fin 2) :
    ((twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).busDevs i =
      match i with | 0 => {0} | 1 => {1, 4}) ∧
    ((twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).fromBranches i =
      match i with | 0 => {2, 3} | 1 => ∅) ∧
    ((twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).toBranches i =
      match i with | 0 => ∅ | 1 => {2, 3}) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> simp only [mem_busDevs, mem_fromBranches, mem_toBranches] <;>
    fin_cases i <;> fin_cases j <;> simp [twoBusGrid, twoBusKind, twoBusBusOf]

private lemma twoBusGrid_standing (f0 f1 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ)
    (shMin : ℤ) (ySh : ℂ) (hy : 0 ≤ ySh.re) (hp : 0 < pPen) (hp0 : 0 ≤ pMax0) (hp1 : 0 ≤ pMax1) :
    IsUniformSlack (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh) ∧
    IsConsistentSusceptance (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh) ∧
    IsBranchOutage (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh) ∧
    IsPositiveDurations (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh) ∧
    IsPassiveNetwork (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh) ∧
    IsNonnegCostParams (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh) ∧
    IsPosPenaltyParams (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh) ∧
    (∀ j ∈ (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).prDevs ∪
      (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).csDevs, ∀ t : Fin 1,
      0 ≤ (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).pMin j t ∧
      (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).pMin j t ≤
        (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh).pMax j t) := by
  obtain ⟨hpr, hcs, -, -, -⟩ := twoBusGrid_sets f0 f1 pMax0 pMax1 pPen shMin ySh
  refine ⟨fun _ ↦ rfl, ?_, ?_, fun _ ↦ by dsimp [twoBusGrid]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isConsistentSusceptance_iff]; intro j _; dsimp [twoBusGrid]; simp
  · rw [isBranchOutage_iff]; intro _; left; rfl
  · rw [isPassiveNetwork_iff]
    exact ⟨fun _ _ ↦ hy, fun _ _ ↦ ⟨by dsimp [twoBusGrid]; norm_num,
      by dsimp [twoBusGrid]; norm_num, by dsimp [twoBusGrid]; norm_num⟩⟩
  · rw [isNonnegCostParams_iff]; dsimp [twoBusGrid]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      hp.le, by norm_num, by norm_num, le_rfl, by norm_num, fun _ ↦ by norm_num⟩
  · rw [isPosPenaltyParams_iff]; dsimp [twoBusGrid]
    exact ⟨hp, by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num⟩
  · intro j hj _; rw [hpr, hcs] at hj; simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> · dsimp [twoBusGrid]; simp [hp0, hp1]

private lemma twoBus_isNoNegProducerOffer (f1 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ)
    (shMin : ℤ) (ySh : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    IsNoNegProducerOffer (twoBusGrid (fun p ↦ c * p) f1 pMax0 pMax1 pPen shMin ySh) := by
  obtain ⟨hpr, -, -, -, -⟩ := twoBusGrid_sets (fun p ↦ c * p) f1 pMax0 pMax1 pPen shMin ySh
  rw [isNoNegProducerOffer_iff]; intro j hj _ x _ y _ hxy
  rw [hpr, Finset.mem_singleton] at hj; subst hj; dsimp [twoBusGrid]
  exact mul_le_mul_of_nonneg_left hxy hc

private lemma twoBus_isDominatedConsumerOffer (f0 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ)
    (shMin : ℤ) (ySh : ℂ) {c : ℝ} (hc : c ≤ pPen) :
    IsDominatedConsumerOffer (twoBusGrid f0 (fun p ↦ c * p) pMax0 pMax1 pPen shMin ySh) := by
  obtain ⟨-, hcs, -, -, -⟩ := twoBusGrid_sets f0 (fun p ↦ c * p) pMax0 pMax1 pPen shMin ySh
  rw [isDominatedConsumerOffer_iff]; intro j hj _ x y _ hxy _
  rw [hcs, Finset.mem_singleton] at hj; subst hj; dsimp [twoBusGrid]
  have hsub : c * y - c * x = c * (y - x) := by ring
  rw [hsub]
  exact mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy)

private lemma twoBus_mceTotalSurplus_linear (a b pMax0 pMax1 pPen : ℝ) (shMin : ℤ) (ySh : ℂ)
    {p' : Fin 5 → Fin 1 → ℝ}
    (hmce : IsMCEFeasible (twoBusGrid (fun p ↦ a * p) (fun p ↦ b * p) pMax0 pMax1 pPen shMin ySh)
      p') :
    mceTotalSurplus (twoBusGrid (fun p ↦ a * p) (fun p ↦ b * p) pMax0 pMax1 pPen shMin ySh) p' =
      (b - a) * p' 0 0 ∧ p' 0 0 = p' 1 0 ∧ 0 ≤ p' 0 0 ∧ p' 0 0 ≤ pMax0 ∧ p' 1 0 ≤ pMax1 := by
  let G := twoBusGrid (fun p ↦ a * p) (fun p ↦ b * p) pMax0 pMax1 pPen shMin ySh
  obtain ⟨hpr, hcs, -, -, -⟩ := twoBusGrid_sets (fun p ↦ a * p) (fun p ↦ b * p)
    pMax0 pMax1 pPen shMin ySh
  rw [isMCEFeasible_iff] at hmce
  have hbal := hmce.2 0
  rw [hpr, hcs, Finset.sum_singleton, Finset.sum_singleton] at hbal
  have hp0 := hmce.1 0 (by rw [hpr, hcs]; simp) 0
  have hp1 := hmce.1 1 (by rw [hpr, hcs]; simp) 0
  dsimp [G, twoBusGrid] at hp0 hp1
  have hsur : mceTotalSurplus G p' = (b - a) * p' 0 0 := by
    rw [mceTotalSurplus_def, Fin.sum_univ_one, mcePeriodSurplus_def, hcs, hpr,
      Finset.sum_singleton, Finset.sum_singleton, ← hbal]
    dsimp [G, twoBusGrid]; ring
  exact ⟨hsur, hbal, hp0.1, hp0.2, by simpa using hp1.2⟩

private lemma twoBus_isEvaluationFeasible (f0 f1 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ)
    (shMin : ℤ) (ySh : ℂ) {θ1 : ℝ} {w1 : ℂ} {p0 q0 p1 q1 pSh : ℝ} {uSh : ℤ}
    {pFr2 qFr2 pTo2 qTo2 pBus0 pBus1 thetaCtg0 pCtg2 pSlack0 : ℝ}
    (hw1 : w1 = polarComplex 1 θ1) (hsh_bnd : shMin ≤ uSh ∧ uSh ≤ 1)
    (hsh_pw : (pSh : ℂ) = shuntPower ySh uSh 1)
    (hsfr : (pFr2 : ℂ) + Complex.I * (qFr2 : ℂ) =
      acBranchFlow 1 w1 ((1 : ℂ) - (2 : ℂ) * Complex.I) 0)
    (hsto : (pTo2 : ℂ) + Complex.I * (qTo2 : ℂ) =
      acBranchFlow w1 1 ((1 : ℂ) - (2 : ℂ) * Complex.I) 0)
    (hbal0 : -((p0 : ℂ) + Complex.I * (q0 : ℂ)) + ((pFr2 : ℂ) + Complex.I * (qFr2 : ℂ)) =
      (pBus0 : ℂ))
    (hbal1 : ((p1 : ℂ) + Complex.I * (q1 : ℂ)) + (pSh : ℂ) +
      ((pTo2 : ℂ) + Complex.I * (qTo2 : ℂ)) = (pBus1 : ℂ))
    (hp0 : 0 ≤ p0 ∧ p0 ≤ pMax0 ∧ p0 ≤ 10) (hp1 : 0 ≤ p1 ∧ p1 ≤ pMax1 ∧ p1 ≤ 10)
    (hq0 : -10 ≤ q0 ∧ q0 ≤ 10) (hq1 : -10 ≤ q1 ∧ q1 ≤ 10)
    (hctg_flow : pCtg2 = 2 * thetaCtg0) (hslack_eq : pSlack0 = p0 - p1 - pSh)
    (hctg0 : pCtg2 + pSlack0 / 2 = p0) :
    IsEvaluationFeasible (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh)
      (twoBusDecision θ1 w1 p0 q0 p1 q1 pSh uSh pFr2 qFr2 pTo2 qTo2 pBus0 pBus1
        thetaCtg0 pCtg2 pSlack0) := by
  let G := twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh
  let d := twoBusDecision θ1 w1 p0 q0 p1 q1 pSh uSh pFr2 qFr2 pTo2 qTo2 pBus0 pBus1
    thetaCtg0 pCtg2 pSlack0
  obtain ⟨hpr, hcs, hsh, hac, hdc⟩ := twoBusGrid_sets f0 f1 pMax0 pMax1 pPen shMin ySh
  rcases hp0 with ⟨hp0_lo, hp0_max, hp0_10⟩; rcases hp1 with ⟨hp1_lo, hp1_max, hp1_10⟩
  rcases hq0 with ⟨hq0_lo, hq0_hi⟩; rcases hq1 with ⟨hq1_lo, hq1_hi⟩
  have hcoord : IsCoordinateFeasible G d := by
    rw [isCoordinateFeasible_iff]
    refine ⟨fun i _ ↦ ?_, fun i _ ↦ by fin_cases i <;> simp [d, twoBusDecision],
      fun j hj _ ↦ ?_, fun j hj _ ↦ ?_, fun _ _ ↦ by simp [d, twoBusDecision]⟩
    · fin_cases i <;> [simp [d, twoBusDecision]; simpa [d, twoBusDecision] using hw1]
    · rw [mem_nonBranchDevs] at hj; fin_cases j <;> simp [G, twoBusGrid, twoBusKind] at hj
      all_goals simp [d, twoBusDecision]
    · rw [mem_branchDevs] at hj; fin_cases j <;> simp [G, twoBusGrid, twoBusKind] at hj
      all_goals constructor <;> simp [d, twoBusDecision]
  have hpf : IsPowerFlowFeasible G d := by
    rw [isPowerFlowFeasible_iff]
    refine ⟨fun j hj _ ↦ ?_, fun j hj _ ↦ ?_, fun i _ ↦ ?_⟩
    · rw [hsh, Finset.mem_singleton] at hj; subst hj
      simpa [G, twoBusGrid, d, twoBusDecision] using hsh_pw
    · rw [hac] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨by norm_num [d, twoBusDecision],
          by simpa [G, twoBusGrid, d, twoBusDecision] using hsfr,
          by simpa [G, twoBusGrid, d, twoBusDecision] using hsto⟩
      · refine ⟨by norm_num [d, twoBusDecision], ?_, ?_⟩ <;>
          · rw [acBranchFlow_def]; simp [G, twoBusGrid, d, twoBusDecision]
    · rw [hcs, hsh, hpr, (twoBusGrid_incidences f0 f1 pMax0 pMax1 pPen shMin ySh i).1,
        (twoBusGrid_incidences f0 f1 pMax0 pMax1 pPen shMin ySh i).2.1,
        (twoBusGrid_incidences f0 f1 pMax0 pMax1 pPen shMin ySh i).2.2]
      fin_cases i <;> [simpa [d, twoBusDecision] using hbal0; simpa [d, twoBusDecision] using hbal1]
  have hdisc : IsDiscreteFeasible G d := by
    rw [isDiscreteFeasible_iff]
    refine ⟨fun j hj _ ↦ ?_, fun _ _ _ ht ↦ by simp [G, twoBusGrid] at ht,
      fun _ _ _ ht ↦ by simp [G, twoBusGrid] at ht, fun _ _ _ ↦ by simp [d, twoBusDecision],
      fun j hj t ↦ ?_, fun j hj _ ↦ ?_,
      fun _ _ _ ↦ by dsimp [G, twoBusGrid, d, twoBusDecision]; norm_num,
      fun j hj _ ↦ by rw [hdc] at hj; simp at hj,
      fun _ _ ↦ by dsimp [G, twoBusGrid, d, twoBusDecision]; norm_num⟩
    · rw [hpr, hcs, hac] at hj; simp only [Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hj
      rcases hj with (rfl | rfl) | (rfl | rfl) <;> simp [d, twoBusDecision]
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      have h0 : (0 : Fin 1) = ⟨0, by decide⟩ := rfl
      rw [h0, prevOrInit_zero]; rw [hpr, hcs, hac] at hj
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with (rfl | rfl) | (rfl | rfl) <;> simp [G, twoBusGrid, d, twoBusDecision]
    · rw [hsh, Finset.mem_singleton] at hj; subst hj
      simpa [G, twoBusGrid, d, twoBusDecision] using hsh_bnd
  have hsched : IsScheduleFeasible G d := by
    rw [isScheduleFeasible_iff]
    refine ⟨fun _ _ _ he ↦ by simp [G, twoBusGrid] at he,
      fun _ _ _ he ↦ by simp [G, twoBusGrid] at he,
      fun _ _ _ ↦ by simp [G, twoBusGrid, d, twoBusDecision],
      fun _ _ _ ↦ by simp [G, twoBusGrid, d, twoBusDecision]⟩
  have hbnd : IsDeviceBoundFeasible G d := by
    rw [isDeviceBoundFeasible_iff]; intro j hj _; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> · simp [G, twoBusGrid, d, twoBusDecision]; linarith
  have hramp : IsRampFeasible G d := by
    rw [isRampFeasible_iff]; intro j hj t
    obtain rfl : t = 0 := Subsingleton.elim t 0
    have h0 : (0 : Fin 1) = ⟨0, by decide⟩ := rfl
    rw [h0, prevOrInit_zero]; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      · constructor <;> · simp [G, twoBusGrid, d, twoBusDecision]; linarith
  have hrsv : IsReserveFeasible G d := by
    rw [isReserveFeasible_iff]; refine ⟨fun j hj _ ↦ ?_, fun j hj _ ↦ ?_, fun j hj _ ↦ ?_⟩
    · rw [hpr, hcs] at hj; simp only [Finset.mem_union, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> · dsimp [G, twoBusGrid, d, twoBusDecision]; norm_num
    · rw [hpr, Finset.mem_singleton] at hj; subst hj; simp [G, twoBusGrid, d, twoBusDecision]
      linarith
    · rw [hcs, Finset.mem_singleton] at hj; subst hj; simp [G, twoBusGrid, d, twoBusDecision]
      linarith
  have hctg : IsPostContingencyFeasible G d := by
    rw [isPostContingencyFeasible_iff]
    refine ⟨fun t k j hj ↦ ?_,
      fun _ ↦ by rw [hpr, hcs, hsh]; simpa [d, twoBusDecision] using hslack_eq, fun i t k ↦ ?_⟩
    · obtain rfl : t = 0 := Subsingleton.elim t 0; obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [Finset.mem_inter, hac, mem_inServiceDevs] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj.1 with rfl | rfl
      · simp [G, twoBusGrid, d, twoBusDecision]; linarith
      · exact (hj.2 rfl).elim
    · obtain rfl : t = 0 := Subsingleton.elim t 0; obtain rfl : k = 0 := Subsingleton.elim k 0
      have hserv : G.inServiceDevs 0 = {0, 1, 2, 4} := by
        ext j; rw [mem_inServiceDevs]; dsimp [G, twoBusGrid]; fin_cases j <;> decide
      rw [hac, hdc, hpr, hcs, hsh, (twoBusGrid_incidences f0 f1 pMax0 pMax1 pPen shMin ySh i).1,
        (twoBusGrid_incidences f0 f1 pMax0 pMax1 pPen shMin ySh i).2.1,
        (twoBusGrid_incidences f0 f1 pMax0 pMax1 pPen shMin ySh i).2.2, hserv]
      fin_cases i <;>
        · dsimp [G, twoBusGrid, d, twoBusDecision]; rw [uniformSlackFactor_def]; simp; linarith
  have hconn : IsConnectedFeasible G d := by
    rw [isConnectedFeasible_iff]; refine ⟨fun t ↦ ?_, fun t k ↦ ?_⟩
    · obtain rfl : t = 0 := Subsingleton.elim t 0
      exact fin2_connected_01 _ ((baseActiveGraph_adj _ _ _ _ _).mpr
        ⟨by decide, 2, Or.inr ⟨rfl, rfl⟩, rfl⟩)
    · obtain rfl : t = 0 := Subsingleton.elim t 0; obtain rfl : k = 0 := Subsingleton.elim k 0
      exact fin2_connected_01 _ ((ctgActiveGraph_adj _ _ _ _ _ _).mpr
        ⟨by decide, 2, Or.inr ⟨rfl, rfl⟩, by dsimp [G, twoBusGrid]; decide, rfl⟩)
  have hzrc : IsZonalReserveConsistent G d := by
    rw [isZonalReserveConsistent_iff]; intro n t
    obtain rfl : n = 0 := Subsingleton.elim n 0; obtain rfl : t = 0 := Subsingleton.elim t 0
    have hprZ : G.prInZone 0 = {0} := by
      ext j; rw [mem_prInZone]; fin_cases j <;> simp [G, twoBusGrid, twoBusKind]
    have hprCsZ : G.prCsInZone 0 = {0, 1} := by
      ext j; rw [mem_prCsInZone]; fin_cases j <;> simp [G, twoBusGrid, twoBusKind]
    rw [computedRsvShort_def, computedRsvReq_def, hprZ, hprCsZ]
    simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.sup'_singleton]
    dsimp [G, twoBusGrid, d, twoBusDecision]; norm_num
  have hedom : IsEnergyDomainFeasible G d := by
    rw [isEnergyDomainFeasible_iff]; intro j hj _; rw [hpr, hcs] at hj
    simp only [Finset.mem_union, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      · constructor <;> · simp [G, twoBusGrid, d, twoBusDecision]; linarith
  rw [isEvaluationFeasible_iff]
  exact ⟨hcoord, hpf, hdisc, hsched, hbnd, hramp, hrsv, hctg, hconn, hzrc, hedom⟩

private lemma twoBus_isEngineeringFeasible (f0 f1 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ)
    (shMin : ℤ) (ySh : ℂ) {θ1 : ℝ} {w1 : ℂ} {p0 q0 p1 q1 pSh : ℝ} {uSh : ℤ}
    {pFr2 qFr2 pTo2 qTo2 thetaCtg0 pCtg2 pSlack0 : ℝ}
    (heval : IsEvaluationFeasible (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh)
      (twoBusDecision θ1 w1 p0 q0 p1 q1 pSh uSh pFr2 qFr2 pTo2 qTo2
        0 0 thetaCtg0 pCtg2 pSlack0))
    (hfr_lim : pFr2 ^ 2 + qFr2 ^ 2 ≤ 100) (hto_lim : pTo2 ^ 2 + qTo2 ^ 2 ≤ 100)
    (hctg_lim : pCtg2 ^ 2 + (max |qFr2| |qTo2|) ^ 2 ≤ 100) :
    IsEngineeringFeasible (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh)
      (twoBusDecision θ1 w1 p0 q0 p1 q1 pSh uSh pFr2 qFr2 pTo2 qTo2
        0 0 thetaCtg0 pCtg2 pSlack0) := by
  let G := twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh
  let d := twoBusDecision θ1 w1 p0 q0 p1 q1 pSh uSh pFr2 qFr2 pTo2 qTo2
    0 0 thetaCtg0 pCtg2 pSlack0
  obtain ⟨_, _, _, hac, _⟩ := twoBusGrid_sets f0 f1 pMax0 pMax1 pPen shMin ySh
  have hphys : IsPhysicallyFeasible G d :=
    ⟨heval, fun i _ ↦ by fin_cases i <;> simp [d, twoBusDecision]⟩
  refine ⟨hphys, fun j hj _ ↦ ?_, fun j hj _ _ _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ _ he ↦ ?_⟩
  · rw [hac] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · constructor <;> · rw [Complex.norm_def, Real.sqrt_le_iff]
                        dsimp [G, twoBusGrid, d, twoBusDecision]; simp [Complex.normSq_apply]
                        linarith
    · dsimp [G, twoBusGrid, d, twoBusDecision]; norm_num
  · rw [hac] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [Real.sqrt_le_iff]; dsimp [G, twoBusGrid, d, twoBusDecision]; simp; linarith
    · rw [Real.sqrt_le_iff]; dsimp [G, twoBusGrid, d, twoBusDecision]; norm_num
  · simp [twoBusGrid] at he

private lemma twoBus_marketSurplus (f0 f1 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ)
    (shMin : ℤ) (ySh : ℂ) {θ1 : ℝ} {w1 : ℂ} {p0 q0 p1 q1 pSh : ℝ} {uSh : ℤ}
    {pFr2 qFr2 pTo2 qTo2 pBus0 pBus1 thetaCtg0 pCtg2 pSlack0 : ℝ}
    (hfr_lim : pFr2 ^ 2 + qFr2 ^ 2 ≤ 100) (hto_lim : pTo2 ^ 2 + qTo2 ^ 2 ≤ 100)
    (hctg_lim : pCtg2 ^ 2 + (max |qFr2| |qTo2|) ^ 2 ≤ 100) :
    marketSurplusObj (twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh)
      (twoBusDecision θ1 w1 p0 q0 p1 q1 pSh uSh pFr2 qFr2 pTo2 qTo2 pBus0 pBus1
        thetaCtg0 pCtg2 pSlack0) = f1 p1 - f0 p0 - (pPen * |pBus0| + pPen * |pBus1|) := by
  let G := twoBusGrid f0 f1 pMax0 pMax1 pPen shMin ySh
  let d := twoBusDecision θ1 w1 p0 q0 p1 q1 pSh uSh pFr2 qFr2 pTo2 qTo2 pBus0 pBus1
    thetaCtg0 pCtg2 pSlack0
  obtain ⟨hpr, hcs, _, hac, _⟩ := twoBusGrid_sets f0 f1 pMax0 pMax1 pPen shMin ySh
  have hctg0 : ctgPeriodPenalty G d 0 0 = 0 := by
    rw [ctgPeriodPenalty_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_inter, hac, mem_inServiceDevs] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj.1 with rfl | rfl
    · rw [ctgOverloadPenalty_def]
      have hle : Real.sqrt (d.pCtg 2 0 0 ^ 2 +
          (max |d.qFr 2 0| |d.qTo 2 0|) ^ 2) ≤ G.sMaxCtg 2 := by
        rw [Real.sqrt_le_iff]; dsimp [G, twoBusGrid, d, twoBusDecision]; simp; linarith
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    · exact (hj.2 rfl).elim
  have hworst0 : ctgWorstPenalty G d 0 = 0 := by
    rw [ctgWorstPenalty_def]; simp only [Finset.univ_nonempty, ↓reduceDIte]
    exact le_antisymm
      (Finset.sup'_le _ _ fun k _ ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; exact hctg0.le)
      (hctg0.symm.le.trans (Finset.le_sup' (fun k ↦ ctgPeriodPenalty G d 0 k) (Finset.mem_univ 0)))
  have havg0 : ctgAvgPenalty G d 0 = 0 := by rw [ctgAvgPenalty_def]; simp [hctg0]
  have hbr0 : ∀ j ∈ G.acDevs, branchOverloadPenalty G d j 0 = 0 := by
    intro j hj; rw [branchOverloadPenalty_def]
    rw [hac] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · have hle : max ‖d.sFr 2 0‖ ‖d.sTo 2 0‖ ≤ G.sMax 2 := max_le
        (by rw [Complex.norm_def, Real.sqrt_le_iff]; dsimp [G, twoBusGrid, d, twoBusDecision]
            simp [Complex.normSq_apply]; linarith)
        (by rw [Complex.norm_def, Real.sqrt_le_iff]; dsimp [G, twoBusGrid, d, twoBusDecision]
            simp [Complex.normSq_apply]; linarith)
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    · dsimp [G, twoBusGrid, d, twoBusDecision]; simp
  rw [marketSurplusObj_def, baseCaseObj_def, totalWorstCtgPenalty_def, totalAvgCtgPenalty_def]
  have hmen : ∑ j ∈ G.prDevs ∪ G.csDevs,
      ∑ e ∈ G.enConstraints j, multiEnergyPenalty G d j e = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [G, twoBusGrid]
  rw [hmen, sub_zero, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
    hworst0, havg0, sub_zero, sub_zero, timeBaseObj_def, hcs, hpr, Finset.sum_singleton,
    Finset.sum_singleton, energyTerm_def, energyTerm_def]
  have hzero_dev : ∑ j ∈ ({0} ∪ {1} : Finset (Fin 5)), (reserveTerm G d j 0 +
      startupCostTerm G d j 0 + shutdownCostTerm G d j 0 + noLoadCostTerm G d j 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [G, twoBusGrid, d, twoBusDecision, reserveTerm_def,
      startupCostTerm_def, shutdownCostTerm_def, noLoadCostTerm_def]
  have hzero_ac : ∑ j ∈ G.acDevs, (switchingCost G d j 0 + branchOverloadPenalty G d j 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hbr0 j hj, add_zero, switchingCost_def]; simp [G, twoBusGrid]
  have hzero_zone : ∑ n : Fin 1, zonalReservePenalty G d n 0 = 0 := by
    simp [G, twoBusGrid, d, twoBusDecision, zonalReservePenalty_def]
  have hbus : ∑ i : Fin 2, (pImbalancePenalty G d i 0 + qImbalancePenalty G d i 0) =
      pPen * |pBus0| + pPen * |pBus1| := by
    rw [Fin.sum_univ_two]
    simp [pImbalancePenalty_def, qImbalancePenalty_def, G, twoBusGrid, d, twoBusDecision]
  rw [hzero_dev, hzero_ac, hzero_zone, hbus]; dsimp [G, twoBusGrid, d, twoBusDecision]; norm_num

private lemma twoBusLossy_isEngineeringFeasible (f0 f1 : ℝ → ℝ) (pMax0 pMax1 pPen : ℝ)
    (hp0 : 3 ≤ pMax0) (hp1 : 1 ≤ pMax1) :
    IsEngineeringFeasible (twoBusGrid f0 f1 pMax0 pMax1 pPen 0 0)
      (twoBusDecision (-(Real.pi / 2)) (-Complex.I) 3 1 1 (-3) 0 0 3 1 (-1) 3 0 0 1 2 2) := by
  refine twoBus_isEngineeringFeasible f0 f1 pMax0 pMax1 pPen 0 0 ?_
    (by norm_num) (by norm_num) (by norm_num)
  refine twoBus_isEvaluationFeasible f0 f1 pMax0 pMax1 pPen 0 0 ?_ ⟨le_rfl, by norm_num⟩
    (by simp [shuntPower_def]) ?_ ?_ ?_ ?_
    ⟨by norm_num, hp0, by norm_num⟩ ⟨by norm_num, hp1, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
  · apply Complex.ext <;> simp
  · rw [acBranchFlow_def]; apply Complex.ext <;> (simp; norm_num)
  · rw [acBranchFlow_def]; apply Complex.ext <;> (simp; norm_num)
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

/-- Positive MCE relaxation witness: concrete 2-bus, 1-period passive resistive AC grid
satisfying every standing, offer-monotonicity, and penalty-dominance assumption along with
`IsEngineeringFeasible G d`, where resistive transmission losses (`2` MW) cause
`marketSurplusObj G d = 5 < 15 = mceTotalSurplus G p'`. -/
theorem exists_mce_relaxation_positive_witness :
    ∃ (G : GridNetwork (Fin 2) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 1)
      (d : GridDecision (Fin 2) (Fin 5) (Fin 1) (Fin 1) 1),
      IsUniformSlack G ∧ IsConsistentSusceptance G ∧ IsBranchOutage G ∧
      IsPositiveDurations G ∧ IsPassiveNetwork G ∧
      IsNonnegCostParams G ∧ IsPosPenaltyParams G ∧
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin 1, 0 ≤ G.pMin j t ∧ G.pMin j t ≤ G.pMax j t) ∧
      (∀ j ∈ G.shDevs, 0 ≤ G.shuntMin j) ∧
      IsNoNegProducerOffer G ∧ IsDominatedConsumerOffer G ∧
      IsEngineeringFeasible G d ∧
      ∃ p' : Fin 5 → Fin 1 → ℝ,
        IsMCEFeasible G p' ∧ marketSurplusObj G d < mceTotalSurplus G p' := by
  let f0 : ℝ → ℝ := fun p ↦ 5 * p
  let f1 : ℝ → ℝ := fun p ↦ 20 * p
  let G := twoBusGrid f0 f1 10 1 100 0 0
  let d := twoBusDecision (-(Real.pi / 2)) (-Complex.I) 3 1 1 (-3) 0 0 3 1 (-1) 3 0 0 1 2 2
  obtain ⟨hslack, hsusc, hout, hdur, hpass, hcost, hpos, hpb⟩ :=
    twoBusGrid_standing f0 f1 10 1 100 0 0 (by simp) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hpr, hcs, _, _, _⟩ := twoBusGrid_sets f0 f1 10 1 100 0 0
  have heng := twoBusLossy_isEngineeringFeasible f0 f1 10 1 100 (by norm_num) (by norm_num)
  have hms : marketSurplusObj G d = 5 := by
    rw [twoBus_marketSurplus f0 f1 10 1 100 0 0 (by norm_num) (by norm_num) (by norm_num)]
    dsimp [f0, f1]; norm_num
  let p' : Fin 5 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hmce : IsMCEFeasible G p' := by
    rw [isMCEFeasible_iff]; refine ⟨fun j hj _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [hpr, hcs] at hj; simp only [Finset.mem_union, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> · dsimp [G, twoBusGrid, p']; norm_num
    · rw [hpr, hcs, Finset.sum_singleton, Finset.sum_singleton]
  have hmce_val : mceTotalSurplus G p' = 15 := by
    rw [mceTotalSurplus_def, Fin.sum_univ_one, mcePeriodSurplus_def, hcs, hpr,
      Finset.sum_singleton, Finset.sum_singleton]
    dsimp [G, twoBusGrid, f0, f1, p']; norm_num
  exact ⟨G, d, hslack, hsusc, hout, hdur, hpass, hcost, hpos, hpb,
    fun _ _ ↦ by dsimp [G, twoBusGrid]; exact le_rfl,
    twoBus_isNoNegProducerOffer f1 10 1 100 0 0 (by norm_num),
    twoBus_isDominatedConsumerOffer f0 10 1 100 0 0 (by norm_num),
    heng, p', hmce, by rw [hms, hmce_val]; norm_num⟩

/-- Negative producer offer-price counterexample: on a 2-bus, 1-period passive
resistive AC grid satisfying `IsEngineeringFeasible G d` (hence `IsPhysicallyFeasible G d`),
producer `0` has negative offer price (`energyFn 0 0 p = -10 * p`, `pMax = 10`) and generates `3`
MW while consumer `1` (`energyFn 1 0 p = 5 * p`, `pMax = 1`) withdraws `1` MW and the resistive AC
branch (`ySeries = 1 - 2 * Complex.I`, `w_0 = 1`, `w_1 = -Complex.I`) dissipates `2` MW, giving
`marketSurplusObj G d = 35 > 15 ≥ mceTotalSurplus G p'` for all MCE-feasible `p'`. -/
theorem exists_negOffer_physicallyFeasible_gt_all_mce :
    ∃ (G : GridNetwork (Fin 2) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 1)
      (d : GridDecision (Fin 2) (Fin 5) (Fin 1) (Fin 1) 1),
      IsUniformSlack G ∧ IsConsistentSusceptance G ∧ IsBranchOutage G ∧
      IsPositiveDurations G ∧ IsPassiveNetwork G ∧
      IsNonnegCostParams G ∧ IsPosPenaltyParams G ∧
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin 1, 0 ≤ G.pMin j t ∧ G.pMin j t ≤ G.pMax j t) ∧
      (∀ j ∈ G.shDevs, 0 ≤ G.shuntMin j) ∧
      IsDominatedConsumerOffer G ∧
      IsEngineeringFeasible G d ∧ IsPhysicallyFeasible G d ∧
      G.ySeries 2 = (1 : ℂ) - (2 : ℂ) * Complex.I ∧
      G.energyFn 0 0 = (fun p ↦ -10 * p) ∧ G.energyFn 1 0 = (fun p ↦ 5 * p) ∧
      G.pMax 0 0 = 10 ∧ G.pMax 1 0 = 1 ∧
      d.w 0 0 = 1 ∧ d.w 1 0 = -Complex.I ∧
      d.sFr 2 0 = (3 : ℂ) + Complex.I ∧ d.sTo 2 0 = -(1 : ℂ) + (3 : ℂ) * Complex.I ∧
      d.pDev 0 0 = 3 ∧ d.pDev 1 0 = 1 ∧
      marketSurplusObj G d = 35 ∧
      ∀ p' : Fin 5 → Fin 1 → ℝ, IsMCEFeasible G p' →
        mceTotalSurplus G p' ≤ 15 ∧ mceTotalSurplus G p' < marketSurplusObj G d := by
  let f0 : ℝ → ℝ := fun p ↦ -10 * p
  let f1 : ℝ → ℝ := fun p ↦ 5 * p
  let G := twoBusGrid f0 f1 10 1 100 0 0
  let d := twoBusDecision (-(Real.pi / 2)) (-Complex.I) 3 1 1 (-3) 0 0 3 1 (-1) 3 0 0 1 2 2
  obtain ⟨hslack, hsusc, hout, hdur, hpass, hcost, hpos, hpb⟩ :=
    twoBusGrid_standing f0 f1 10 1 100 0 0 (by simp) (by norm_num) (by norm_num) (by norm_num)
  have heng := twoBusLossy_isEngineeringFeasible f0 f1 10 1 100 (by norm_num) (by norm_num)
  have hms : marketSurplusObj G d = 35 := by
    rw [twoBus_marketSurplus f0 f1 10 1 100 0 0 (by norm_num) (by norm_num) (by norm_num)]
    dsimp [f0, f1]; norm_num
  refine ⟨G, d, hslack, hsusc, hout, hdur, hpass, hcost, hpos, hpb,
    fun _ _ ↦ by dsimp [G, twoBusGrid]; exact le_rfl,
    twoBus_isDominatedConsumerOffer f0 10 1 100 0 0 (by norm_num),
    heng, heng.to_isPhysicallyFeasible, rfl, rfl, by funext p; simp [G, twoBusGrid, f1],
    rfl, by simp [G, twoBusGrid], by simp [d, twoBusDecision], by simp [d, twoBusDecision],
    by simp [d, twoBusDecision], by simp [d, twoBusDecision, mul_comm],
    by simp [d, twoBusDecision], by simp [d, twoBusDecision], hms, fun p' hmce ↦ ?_⟩
  obtain ⟨hsur, hbal, _, _, hp1_le⟩ := twoBus_mceTotalSurplus_linear (-10) 5 10 1 100 0 0 hmce
  have hle15 : mceTotalSurplus G p' ≤ 15 := by rw [hsur, hbal]; linarith
  exact ⟨hle15, by linarith⟩

/-- Small imbalance-penalty counterexample: on a 2-bus, 1-period grid with
nonnegative offer prices (`energyFn 0 0 p = 5 * p`, `pMax 0 0 = 1 / 2`,
`energyFn 1 0 p = 10 * p`, `pMax 1 0 = 2`) and small real-power imbalance penalty `pPenalty = 1`,
an evaluation-feasible decision withdrawing `2` MW at bus `1` against `1 / 2` MW generation at
bus `0` achieves `marketSurplusObj G d = 15 > 5 / 2 ≥ mceTotalSurplus G p'` for all MCE-feasible
`p'`. -/
theorem exists_smallPenalty_evaluationFeasible_gt_all_mce :
    ∃ (G : GridNetwork (Fin 2) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 1)
      (d : GridDecision (Fin 2) (Fin 5) (Fin 1) (Fin 1) 1),
      IsUniformSlack G ∧ IsConsistentSusceptance G ∧ IsBranchOutage G ∧
      IsPositiveDurations G ∧ IsPassiveNetwork G ∧
      IsNonnegCostParams G ∧ IsPosPenaltyParams G ∧
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin 1, 0 ≤ G.pMin j t ∧ G.pMin j t ≤ G.pMax j t) ∧
      (∀ j ∈ G.shDevs, 0 ≤ G.shuntMin j) ∧
      IsNoNegProducerOffer G ∧
      IsEvaluationFeasible G d ∧
      G.energyFn 0 0 = (fun p ↦ 5 * p) ∧ G.energyFn 1 0 = (fun p ↦ 10 * p) ∧
      G.pMax 0 0 = 1 / 2 ∧ G.pMax 1 0 = 2 ∧ G.pPenalty = 1 ∧
      marketSurplusObj G d = 15 ∧
      ∀ p' : Fin 5 → Fin 1 → ℝ, IsMCEFeasible G p' →
        mceTotalSurplus G p' ≤ 5 / 2 ∧ mceTotalSurplus G p' < marketSurplusObj G d := by
  let f0 : ℝ → ℝ := fun p ↦ 5 * p
  let f1 : ℝ → ℝ := fun p ↦ 10 * p
  let G := twoBusGrid f0 f1 (1 / 2) 2 1 0 0
  let d := twoBusDecision 0 1 (1 / 2) 0 2 0 0 0 0 0 0 0 (-(1 / 2)) 2 (5 / 8) (5 / 4) (-(3 / 2))
  obtain ⟨hslack, hsusc, hout, hdur, hpass, hcost, hpos, hpb⟩ :=
    twoBusGrid_standing f0 f1 (1 / 2) 2 1 0 0 (by simp) (by norm_num) (by norm_num) (by norm_num)
  have heval : IsEvaluationFeasible G d := by
    refine twoBus_isEvaluationFeasible f0 f1 (1 / 2) 2 1 0 0 (by simp) ⟨le_rfl, by norm_num⟩
      (by simp [shuntPower_def]) (by rw [acBranchFlow_def]; simp) (by rw [acBranchFlow_def]; simp)
      (by apply Complex.ext <;> simp) (by apply Complex.ext <;> simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hms : marketSurplusObj G d = 15 := by
    rw [twoBus_marketSurplus f0 f1 (1 / 2) 2 1 0 0 (by norm_num) (by norm_num) (by norm_num)]
    dsimp [f0, f1]; norm_num
  refine ⟨G, d, hslack, hsusc, hout, hdur, hpass, hcost, hpos, hpb,
    fun _ _ ↦ by dsimp [G, twoBusGrid]; exact le_rfl,
    twoBus_isNoNegProducerOffer f1 (1 / 2) 2 1 0 0 (by norm_num), heval, rfl,
    by funext p; simp [G, twoBusGrid, f1], rfl, by simp [G, twoBusGrid], rfl, hms, fun p' hmce ↦ ?_⟩
  obtain ⟨hsur, -, _, hp0_le, _⟩ := twoBus_mceTotalSurplus_linear 5 10 (1 / 2) 2 1 0 0 hmce
  have hle : mceTotalSurplus G p' ≤ 5 / 2 := by rw [hsur]; linarith
  exact ⟨hle, by linarith⟩

/-- Sharpness witness for `0 ≤ G.shuntMin j`: on a 2-bus, 1-period passive grid satisfying every
standing, offer-monotonicity, and penalty-dominance assumption except `0 ≤ G.shuntMin 4`
(`G.shuntMin 4 = -1`, `d.u 4 0 = -1`, `G.yShunt 4 = 1`), an engineering-feasible decision lets the
negative-step shunt inject `1` MW at bus `1` to serve `1` MW of load with zero producer output,
giving `marketSurplusObj G d = 10 > 0 = mceTotalSurplus G p'` for all MCE-feasible `p'`. -/
theorem exists_negShuntMin_physicallyFeasible_gt_all_mce :
    ∃ (G : GridNetwork (Fin 2) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 1)
      (d : GridDecision (Fin 2) (Fin 5) (Fin 1) (Fin 1) 1),
      IsUniformSlack G ∧ IsConsistentSusceptance G ∧ IsBranchOutage G ∧
      IsPositiveDurations G ∧ IsPassiveNetwork G ∧
      IsNonnegCostParams G ∧ IsPosPenaltyParams G ∧
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin 1, 0 ≤ G.pMin j t ∧ G.pMin j t ≤ G.pMax j t) ∧
      IsNoNegProducerOffer G ∧ IsDominatedConsumerOffer G ∧
      IsEngineeringFeasible G d ∧ IsPhysicallyFeasible G d ∧
      marketSurplusObj G d = 10 ∧
      ∀ p' : Fin 5 → Fin 1 → ℝ, IsMCEFeasible G p' →
        mceTotalSurplus G p' = 0 ∧ mceTotalSurplus G p' < marketSurplusObj G d := by
  let f : ℝ → ℝ := fun p ↦ 10 * p
  let G := twoBusGrid f f 1 1 100 (-1) 1
  let d := twoBusDecision 0 1 0 0 1 0 (-1) (-1) 0 0 0 0 0 0 0 0 0
  obtain ⟨hslack, hsusc, hout, hdur, hpass, hcost, hpos, hpb⟩ :=
    twoBusGrid_standing f f 1 1 100 (-1) 1 (by simp) (by norm_num) (by norm_num) (by norm_num)
  have heval : IsEvaluationFeasible G d := by
    refine twoBus_isEvaluationFeasible f f 1 1 100 (-1) 1 (by simp) ⟨le_rfl, by norm_num⟩
      (by simp [shuntPower_def]) (by rw [acBranchFlow_def]; simp) (by rw [acBranchFlow_def]; simp)
      (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have heng : IsEngineeringFeasible G d :=
    twoBus_isEngineeringFeasible f f 1 1 100 (-1) 1 heval (by norm_num) (by norm_num) (by norm_num)
  have hms : marketSurplusObj G d = 10 := by
    rw [twoBus_marketSurplus f f 1 1 100 (-1) 1 (by norm_num) (by norm_num) (by norm_num)]
    dsimp [f]; norm_num
  refine ⟨G, d, hslack, hsusc, hout, hdur, hpass, hcost, hpos, hpb,
    twoBus_isNoNegProducerOffer f 1 1 100 (-1) 1 (by norm_num),
    twoBus_isDominatedConsumerOffer f 1 1 100 (-1) 1 (by norm_num),
    heng, heng.to_isPhysicallyFeasible, hms, fun p' hmce ↦ ?_⟩
  obtain ⟨hsur, -⟩ := twoBus_mceTotalSurplus_linear 10 10 1 1 100 (-1) 1 hmce
  have hmce0 : mceTotalSurplus G p' = 0 := by rw [hsur]; ring
  exact ⟨hmce0, by rw [hmce0, hms]; norm_num⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2411_12033
