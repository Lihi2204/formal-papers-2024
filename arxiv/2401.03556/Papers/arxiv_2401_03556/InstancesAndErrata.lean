module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Xia, Iacopo Savelli, and Thomas Morstyn, "An Incentive Regulation Approach for Balancing
Stakeholder Interests in Transmission Investment", arXiv:2401.03556 (submitted 2024-01-07),
https://arxiv.org/abs/2401.03556. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2401_03556.MILPReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Two-Node Network Instances and Compiled Source Discrepancy Counterexamples

Concrete instantiations of the bilevel, single-level, and MILP models on a two-node transmission
expansion network (illustrating the stakeholder trade-off across `\kappa = 0`, `\kappa = 3/4`, and
`\kappa = 1`), together with compiling counterexamples on genuine carriers for the source
statement discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- **Two-node network instantiation and stakeholder trade-off**:
  `Papers.arxiv_2401_03556.twoNodeNet`, `Papers.arxiv_2401_03556.twoNodeSpec`,
  `Papers.arxiv_2401_03556.twoNodeMarket`,
  `Papers.arxiv_2401_03556.twoNode_noInvest_isBilevelOptimal_kappa_zero`,
  `Papers.arxiv_2401_03556.twoNode_invest_isBilevelOptimal_of_ge`,
  `Papers.arxiv_2401_03556.twoNode_invest_isMILPOptimal_of_ge`,
  `Papers.arxiv_2401_03556.exists_joint_bilevel_singleLevel_milp_optimal_twoNode`,
  `Papers.arxiv_2401_03556.twoNode_stakeholder_tradeoff_threeQuarters_vs_one`.
- **Compiling errata counterexamples**:
  `Papers.arxiv_2401_03556.erratum_heterogeneous_susceptance_counterexample`,
  `Papers.arxiv_2401_03556.erratum_refBus_angle_multiplier_counterexample`,
  `Papers.arxiv_2401_03556.erratum_heterogeneous_maxAngle_strongDuality_counterexample`,
  `Papers.arxiv_2401_03556.erratum_unscaled_incentive_summary_counterexample`.

## Source correspondence

- `pscc2024_template_clean.tex`:
  - Section 2.1 (`\label{section2a}`, Eq. `\eqref{eq:1}`): stakeholder allocation trade-off for
    `\kappa \in [0, 1]` and unscaled summary formula discrepancy.
  - Section 4.1 (`\label{section4}`, Fig. `\ref{fig:2nodediagram}`): two-node radial expansion
    corridor with candidate line capacity expansion from zero existing capacity.
  - Appendices A--B (`\label{section3a}`, Eqs. `\eqref{eq:WSMduald}`--
    `\eqref{eq:WSMduale}`) and Section 3.2 (`\label{section3d}`, Eq. `\eqref{eq:finalf}`):
    repaired vs. literal dual stationarity and bus-indexed phase-angle limits.

## Formalization Notes

Provides machine-checked counterexamples for items 1--3 in `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2401_03556

/-! ### 1. Two-node transmission expansion instance and stakeholder trade-off -/

section TwoNodeInstance

/-- Two-bus, one-line DC-OPF transmission network (`B = Fin 2`, `L = Fin 1`) modeled on the
two-node corridor of Section 4.1, with slack bus `0`, susceptance `5`, zero initial capacity, and
phase angle limit `100`. -/
def twoNodeNet : TransmissionNetwork (Fin 2) (Fin 1) :=
  TransmissionNetwork.ofDirected (0 : Fin 2) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ 5) (fun _ ↦ 0) (fun _ ↦ 100)

/-- Expansion specification for `twoNodeNet` with single lumpy option `\overline{F}_{0,0} = 100`,
fixed cost `100`, variable cost `2`, `\Psi = ψ` (default `1`), `r = 0`, and regulatory
parameter `\kappa`. -/
def twoNodeSpec (κ : ℝ) (ψ : ℝ := 1) : ExpansionSpec (Fin 1) (Fin 1) where
  lumpyCap _ _ := 100
  fixedCost _ := 100
  varCost _ := 2
  scaleFactor := ψ
  discountRate := 0
  kappa := κ

/-- Two-period (`Fin 2`), single-slot (`Unit`) wholesale market on `twoNodeNet`: bus `0` hosts an
inframarginal generator (`c^g = 30`, cap `50`) and a marginal generator (`c^g = 40`, cap `100`),
while bus `1` hosts an elastic consumer (`c^d = 40`, cap `200`). -/
def twoNodeMarket :
    WholesaleMarket (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
      (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit) where
  genCost _ _ b k := if b = 0 then (if k = 0 then 30 else 40) else 0
  genMin _ _ _ _ := 0
  genMax _ _ b k := if b = 0 then (if k = 0 then 50 else 100) else 0
  demBid _ _ b _ := if b = 1 then 40 else 0
  demMin _ _ _ _ := 0
  demMax _ _ b _ := if b = 1 then 200 else 0

/-- Upper-level no-expansion decision (`u = 0`, `bF = 0`, `\Phi = 0`, `S^L = S^G = 0`). -/
def twoNodeNoInvUpper : UpperDecision (Fin 2) (Fin 1) (Fin 1) where
  u _ _ := 0
  bF _ _ _ := 0
  phi _ := 0
  surplusL _ := 0
  surplusG _ := 0

/-- Upper-level expansion decision building `\overline{F}_{0,0} = 100` in period `1` with
inframarginal generator surplus `S_1^G = 500` and incentive fee `\Phi_1 = 500 \kappa ψ`. -/
def twoNodeInvUpper (κ : ℝ) (ψ : ℝ := 1) : UpperDecision (Fin 2) (Fin 1) (Fin 1) where
  u t _ := if t = 1 then 1 else 0
  bF t _ _ := if t = 1 then 1 else 0
  phi t := if t = 1 then 500 * κ * ψ else 0
  surplusL _ := 0
  surplusG t := if t = 1 then 500 else 0

/-- Lower-level zero-dispatch primal schedule when no line expansion is built. -/
def twoNodeNoInvPrimal :
    LowerPrimal (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
      (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit) where
  gen _ _ _ _ := 0
  dem _ _ _ _ := 0
  flow _ _ _ := 0
  angle _ _ _ := 0

/-- Lower-level optimal dispatch when line `0` is expanded to `100` in period `1`: `50 + 50 = 100`
supplied at bus `0`, `100` consumed at bus `1`, flow `100`, angles `\theta_0 = 0`,
`\theta_1 = -20`. -/
def twoNodeInvPrimal :
    LowerPrimal (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
      (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit) where
  gen t _ b k := if t = 1 ∧ b = 0 then (if k = 0 then 50 else 50) else 0
  dem t _ b _ := if t = 1 ∧ b = 1 then 100 else 0
  flow t _ _ := if t = 1 then 100 else 0
  angle t _ b := if t = 1 ∧ b = 1 then -20 else 0

/-- Lower-level dual multipliers under zero line capacity: `\pi_0 = 30`, `\pi_1 = 40`,
`\mu^{\max}_0 = 10`, giving dual objective `0`. -/
def twoNodeNoInvDual :
    LowerDual (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
      (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit) where
  pi _ _ b := if b = 0 then 30 else 40
  phiGMin _ _ b k := if b = 0 then (if k = 0 then 0 else 10) else 0
  phiGMax _ _ b _ := if b = 0 then 0 else 40
  phiDMin _ _ b _ := if b = 0 then 30 else 0
  phiDMax _ _ _ _ := 0
  gamma _ _ _ := 0
  muMin _ _ _ := 0
  muMax _ _ _ := 10
  xiMin _ _ _ := 0
  xiMax _ _ _ := 0
  chi _ _ := 0

/-- Lower-level dual multipliers when line `0` is expanded in period `1`: in period `0`, prices are
`\pi_0 = 30`, `\pi_1 = 40` with `\mu^{\max} = 10`; in period `1`, prices are `\pi_0 = 40`,
`\pi_1 = 40` with `\varphi^{G,\max}_{1,(),0,0} = 10` and `\mu^{\max}_{1,(),0} = 0`. -/
def twoNodeInvDual :
    LowerDual (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
      (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit) where
  pi t _ b := if t = 1 then 40 else (if b = 0 then 30 else 40)
  phiGMin t _ b k :=
    if t = 1 then 0 else (if b = 0 then (if k = 0 then 0 else 10) else 0)
  phiGMax t _ b k :=
    if t = 1 then (if b = 0 then (if k = 0 then 10 else 0) else 40) else (if b = 0 then 0 else 40)
  phiDMin t _ b _ := if t = 1 then (if b = 0 then 40 else 0) else (if b = 0 then 30 else 0)
  phiDMax _ _ _ _ := 0
  gamma _ _ _ := 0
  muMin _ _ _ := 0
  muMax t _ _ := if t = 1 then 0 else 10
  xiMin _ _ _ := 0
  xiMax _ _ _ := 0
  chi _ _ := 0

private lemma twoNodeNoInv_bilevelFeasible (κ : ℝ) :
    IsBilevelFeasible twoNodeNet (twoNodeSpec κ) twoNodeMarket
      twoNodeNoInvUpper twoNodeNoInvPrimal twoNodeNoInvDual := by
  have hU : IsUpperStructuralFeasible twoNodeNoInvUpper := by
    rw [isUpperStructuralFeasible_iff]
    refine ⟨fun l ↦ ?_, fun t l ↦ ?_, fun _ _ ↦ Optimization.isBinary_zero,
      fun _ _ _ ↦ Optimization.isBinary_zero, rfl, fun _ ↦ rfl⟩
    · fin_cases l; simp [twoNodeNoInvUpper]
    · fin_cases t <;> fin_cases l <;> simp [twoNodeNoInvUpper]
  have hI : IsIncentiveFeasible (twoNodeSpec κ) twoNodeMarket
      twoNodeNoInvUpper twoNodeNoInvPrimal twoNodeNoInvDual := by
    rw [isIncentiveFeasible_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · fin_cases t <;> simp [twoNodeNoInvUpper, loadSurplusFormula_def, twoNodeNoInvPrimal]
    · fin_cases t <;> simp [twoNodeNoInvUpper, genSurplusFormula_def, twoNodeNoInvPrimal]
    · fin_cases t
      · simp at ht
      · simp [twoNodeNoInvUpper]
  have hP : IsLowerPrimalFeasible twoNodeNet (twoNodeSpec κ) twoNodeMarket twoNodeNoInvUpper
      twoNodeNoInvPrimal := by
    intro t
    rw [isPeriodLowerPrimalFeasible_iff]
    refine ⟨fun s b ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s l ↦ ?_,
      fun s l ↦ ?_, fun s b ↦ ?_, fun _ ↦ rfl⟩
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> simp [twoNodeNoInvPrimal]
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> fin_cases k <;>
        simp [twoNodeMarket, twoNodeNoInvPrimal]
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> simp [twoNodeMarket, twoNodeNoInvPrimal]
    · fin_cases t <;> fin_cases s <;> fin_cases l <;> simp [twoNodeNet, twoNodeNoInvPrimal]
    · fin_cases t <;> fin_cases s <;> fin_cases l <;>
        simp [twoNodeNoInvPrimal, lineCap_def, cumExpansion_def, twoNodeNet, twoNodeNoInvUpper]
    · fin_cases t <;> fin_cases s <;> fin_cases l <;>
        simp [twoNodeNoInvPrimal, lineCap_def, cumExpansion_def, twoNodeNet, twoNodeNoInvUpper]
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> norm_num [twoNodeNet, twoNodeNoInvPrimal]
  have hD : IsLowerDualFeasible twoNodeNet twoNodeMarket twoNodeNoInvDual := by
    intro t
    rw [isPeriodLowerDualFeasible_iff]
    refine ⟨fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b hb ↦ ?_, fun s ↦ ?_,
      fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b ↦ ?_⟩
    · fin_cases s; fin_cases b <;> fin_cases k <;> simp [twoNodeNoInvDual, twoNodeMarket]; norm_num
    · fin_cases s; fin_cases b <;> simp [twoNodeNoInvDual, twoNodeMarket]
    · fin_cases s; fin_cases l
      simp [twoNodeNet, twoNodeNoInvDual, Fin.sum_univ_two]
      norm_num
    · fin_cases s; fin_cases b
      · exact absurd rfl hb
      · simp [twoNodeNet, twoNodeNoInvDual]
    · fin_cases s; simp [twoNodeNet, twoNodeNoInvDual]
    · fin_cases s; fin_cases b <;> fin_cases k <;> norm_num [twoNodeNoInvDual]
    · fin_cases s; fin_cases b <;> norm_num [twoNodeNoInvDual]
    · fin_cases s; fin_cases l; norm_num [twoNodeNoInvDual]
    · fin_cases s; fin_cases b <;> norm_num [twoNodeNoInvDual]
  have hSD : IsLowerStrongDuality twoNodeNet (twoNodeSpec κ) twoNodeMarket
      twoNodeNoInvUpper twoNodeNoInvPrimal twoNodeNoInvDual := by
    rw [isLowerStrongDuality_iff, lowerPrimalObj_def, lowerDualObj_def]
    simp [periodLowerPrimalObj_def, periodLowerDualObj_def,
      twoNodeNoInvPrimal, twoNodeNoInvDual, lineCap_def, cumExpansion_def, twoNodeNet,
      twoNodeNoInvUpper, twoNodeMarket]
  exact isBilevelFeasible_iff_isSingleLevelFeasible.mpr ⟨hU, hI, hP, hD, hSD⟩

private lemma twoNodeInv_bilevelFeasible (κ : ℝ) :
    IsBilevelFeasible twoNodeNet (twoNodeSpec κ) twoNodeMarket
      (twoNodeInvUpper κ) twoNodeInvPrimal twoNodeInvDual := by
  have hU : IsUpperStructuralFeasible (twoNodeInvUpper κ) := by
    rw [isUpperStructuralFeasible_iff]
    refine ⟨fun l ↦ ?_, fun t l ↦ ?_, fun t l ↦ ?_, fun t l j ↦ ?_, by simp [twoNodeInvUpper],
      fun l ↦ by simp [twoNodeInvUpper]⟩
    · fin_cases l; simp [twoNodeInvUpper]
    · fin_cases t <;> fin_cases l <;> simp [twoNodeInvUpper]
    · fin_cases t <;> fin_cases l <;> dsimp [twoNodeInvUpper] <;>
        first | exact Optimization.isBinary_zero | exact Optimization.isBinary_one
    · fin_cases t <;> fin_cases l <;> fin_cases j <;> dsimp [twoNodeInvUpper] <;>
        first | exact Optimization.isBinary_zero | exact Optimization.isBinary_one
  have hI : IsIncentiveFeasible (twoNodeSpec κ) twoNodeMarket
      (twoNodeInvUpper κ) twoNodeInvPrimal twoNodeInvDual := by
    rw [isIncentiveFeasible_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · fin_cases t <;> simp [twoNodeInvUpper, loadSurplusFormula_def, twoNodeInvPrimal,
        twoNodeInvDual, twoNodeMarket]
    · fin_cases t
      · simp [twoNodeInvUpper, genSurplusFormula_def, twoNodeInvPrimal]
      · simp [twoNodeInvUpper, genSurplusFormula_def, twoNodeInvPrimal, twoNodeInvDual,
          twoNodeMarket, Fin.sum_univ_two]
        norm_num
    · fin_cases t
      · simp at ht
      · simp [twoNodeInvUpper, twoNodeSpec]
        ring
  have hP : IsLowerPrimalFeasible twoNodeNet (twoNodeSpec κ) twoNodeMarket (twoNodeInvUpper κ)
      twoNodeInvPrimal := by
    intro t
    rw [isPeriodLowerPrimalFeasible_iff]
    refine ⟨fun s b ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s l ↦ ?_,
      fun s l ↦ ?_, fun s b ↦ ?_, fun s ↦ ?_⟩
    · fin_cases t <;> fin_cases s <;> fin_cases b <;>
        simp [twoNodeInvPrimal, twoNodeNet]; norm_num
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> fin_cases k <;>
        norm_num [twoNodeMarket, twoNodeInvPrimal]
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> norm_num [twoNodeMarket, twoNodeInvPrimal]
    · fin_cases t <;> fin_cases s <;> fin_cases l <;>
        simp [twoNodeNet, twoNodeInvPrimal]; norm_num
    · fin_cases t <;> fin_cases s <;> fin_cases l <;>
        simp [twoNodeInvPrimal, lineCap_def, cumExpansion_def, twoNodeNet, twoNodeInvUpper,
          twoNodeSpec]
    · fin_cases t <;> fin_cases s <;> fin_cases l <;>
        norm_num [twoNodeInvPrimal, lineCap_def, cumExpansion_def, twoNodeNet, twoNodeInvUpper,
          twoNodeSpec, Fin.sum_univ_two]
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> norm_num [twoNodeNet, twoNodeInvPrimal]
    · fin_cases t <;> fin_cases s <;> simp [twoNodeNet, twoNodeInvPrimal]
  have hD : IsLowerDualFeasible twoNodeNet twoNodeMarket twoNodeInvDual := by
    intro t
    rw [isPeriodLowerDualFeasible_iff]
    refine ⟨fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b hb ↦ ?_, fun s ↦ ?_,
      fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b ↦ ?_⟩
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> fin_cases k <;>
        simp [twoNodeInvDual, twoNodeMarket] <;> norm_num
    · fin_cases t <;> fin_cases s <;> fin_cases b <;>
        simp [twoNodeInvDual, twoNodeMarket]
    · fin_cases t <;> fin_cases s <;> fin_cases l <;>
        simp [twoNodeNet, twoNodeInvDual, Fin.sum_univ_two]; norm_num
    · fin_cases t <;> fin_cases s <;> fin_cases b
      · exact absurd rfl hb
      · simp [twoNodeNet, twoNodeInvDual]
      · exact absurd rfl hb
      · simp [twoNodeNet, twoNodeInvDual]
    · fin_cases t <;> fin_cases s <;> simp [twoNodeNet, twoNodeInvDual]
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> fin_cases k <;> norm_num [twoNodeInvDual]
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> norm_num [twoNodeInvDual]
    · fin_cases t <;> fin_cases s <;> fin_cases l <;> norm_num [twoNodeInvDual]
    · fin_cases t <;> fin_cases s <;> fin_cases b <;> norm_num [twoNodeInvDual]
  have hSD : IsLowerStrongDuality twoNodeNet (twoNodeSpec κ) twoNodeMarket
      (twoNodeInvUpper κ) twoNodeInvPrimal twoNodeInvDual := by
    rw [isLowerStrongDuality_iff, lowerPrimalObj_def, lowerDualObj_def]
    simp [Fin.sum_univ_two, periodLowerPrimalObj_def, periodLowerDualObj_def,
      twoNodeInvPrimal, twoNodeInvDual, lineCap_def, cumExpansion_def, twoNodeNet,
      twoNodeInvUpper, twoNodeSpec, twoNodeMarket]
    norm_num
  exact isBilevelFeasible_iff_isSingleLevelFeasible.mpr ⟨hU, hI, hP, hD, hSD⟩

/-- Evaluation of `transcoProfit`, `socialWelfare`, and `participantBenefit` on the no-expansion
solution of `twoNodeNet`. -/
theorem twoNode_noInvest_metrics (κ : ℝ) :
    transcoProfit (twoNodeSpec κ) twoNodeNoInvUpper twoNodeNoInvPrimal twoNodeNoInvDual = 0 ∧
    socialWelfare (twoNodeSpec κ) twoNodeNoInvUpper twoNodeNoInvPrimal twoNodeNoInvDual = 0 ∧
    participantBenefit (twoNodeSpec κ) twoNodeNoInvUpper = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [transcoProfit_def, periodMerchSurplus_def, expansionCost_def,
      twoNodeNoInvUpper, twoNodeNoInvPrimal, twoNodeSpec]
  · simp [socialWelfare_def, periodMerchSurplus_def, expansionCost_def,
      twoNodeNoInvUpper, twoNodeNoInvPrimal, twoNodeSpec]
  · simp [participantBenefit_def, twoNodeNoInvUpper]

/-- Evaluation of `transcoProfit`, `socialWelfare`, and `participantBenefit` on the expansion
solution of `twoNodeNet` as explicit affine functions of `\kappa`. -/
theorem twoNode_invest_metrics (κ : ℝ) :
    transcoProfit (twoNodeSpec κ) (twoNodeInvUpper κ) twoNodeInvPrimal twoNodeInvDual =
      500 * κ - 300 ∧
    socialWelfare (twoNodeSpec κ) (twoNodeInvUpper κ) twoNodeInvPrimal twoNodeInvDual = 200 ∧
    participantBenefit (twoNodeSpec κ) (twoNodeInvUpper κ) = 500 * (1 - κ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [transcoProfit_def, Fin.sum_univ_two, periodMerchSurplus_def, expansionCost_def,
      twoNodeInvUpper, twoNodeInvPrimal, twoNodeInvDual, twoNodeSpec]
    norm_num
  · simp [socialWelfare_def, Fin.sum_univ_two, periodMerchSurplus_def, expansionCost_def,
      twoNodeInvUpper, twoNodeInvPrimal, twoNodeInvDual, twoNodeSpec]
    norm_num
  · simp [participantBenefit_def, twoNodeInvUpper, twoNodeSpec]
    ring

private lemma twoNode_bilevel_profit_bound {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {upper : UpperDecision (Fin 2) (Fin 1) (Fin 1)}
    {prim : LowerPrimal (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
      (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit)}
    {dual : LowerDual (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
      (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit)}
    (hfeas : IsBilevelFeasible twoNodeNet (twoNodeSpec κ) twoNodeMarket upper prim dual) :
    transcoProfit (twoNodeSpec κ) upper prim dual ≤ max 0 (500 * κ - 300) := by
  have hSL := isBilevelFeasible_iff_isSingleLevelFeasible.mp hfeas
  have hU := hSL.upperStructural
  have hI := hSL.incentive
  have hP := hSL.lowerPrimalFeasible
  have hD := hSL.lowerDualFeasible
  have hb0 : upper.bF 0 0 0 = 0 := hU.bF_zero 0 0
  have hu0 : upper.u 0 0 = 0 := hU.u_zero 0
  have hu1 : upper.u 1 0 = upper.bF 1 0 0 := by
    simpa using hU.u_eq_sum_bF 1 0
  have h0_zero : ∀ s : Unit,
      prim.flow 0 s 0 = 0 ∧ (∀ b k, prim.gen 0 s b k = 0) ∧ (∀ b k, prim.dem 0 s b k = 0) := by
    intro s
    have hf1 := (hP.period 0).flow_le s 0
    have hf2 := (hP.period 0).neg_flow_le s 0
    simp only [lineCap_zero, twoNodeNet, TransmissionNetwork.ofDirected_baseCap] at hf1 hf2
    have hflow : prim.flow 0 s 0 = 0 := by linarith
    have hdem0 : prim.dem 0 s 0 () = 0 := by
      have hb : (0 : ℝ) ≤ prim.dem 0 s 0 () ∧ prim.dem 0 s 0 () ≤ 0 := by
        simpa [twoNodeMarket] using (hP.period 0).dem_bounds s 0 ()
      linarith
    have hgen1 : ∀ k, prim.gen 0 s 1 k = 0 := fun k ↦ by
      have hb : (0 : ℝ) ≤ prim.gen 0 s 1 k ∧ prim.gen 0 s 1 k ≤ 0 := by
        simpa [twoNodeMarket] using (hP.period 0).gen_bounds s 1 k
      linarith
    have hbal0 : -(prim.gen 0 s 0 0 + prim.gen 0 s 0 1) = 0 := by
      simpa [twoNodeNet, Fin.sum_univ_two, hflow, hdem0, hgen1] using
        (hP.period 0).powerBalance s 0
    have hbal1 : prim.dem 0 s 1 () = 0 := by
      simpa [twoNodeNet, Fin.sum_univ_two, hflow, hdem0, hgen1] using
        (hP.period 0).powerBalance s 1
    have hg00 : (0 : ℝ) ≤ prim.gen 0 s 0 0 ∧ prim.gen 0 s 0 0 ≤ 50 := by
      simpa [twoNodeMarket] using (hP.period 0).gen_bounds s 0 0
    have hg01 : (0 : ℝ) ≤ prim.gen 0 s 0 1 ∧ prim.gen 0 s 0 1 ≤ 100 := by
      simpa [twoNodeMarket] using (hP.period 0).gen_bounds s 0 1
    refine ⟨hflow, fun b k ↦ ?_, fun b k ↦ ?_⟩
    · fin_cases b <;> fin_cases k <;> simp [hgen1] <;> linarith
    · fin_cases b <;> simp [hdem0, hbal1]
  have hMS0 : periodMerchSurplus (twoNodeSpec κ) prim dual 0 = 0 := by
    simp [periodMerchSurplus_def, (h0_zero ()).2.1, (h0_zero ()).2.2]
  have hSL0 : upper.surplusL 0 = 0 := by
    rw [hI.surplusL_eq 0]; simp [loadSurplusFormula_def, (h0_zero ()).2.2]
  have hSG0 : upper.surplusG 0 = 0 := by
    rw [hI.surplusG_eq 0]; simp [genSurplusFormula_def, (h0_zero ()).2.1]
  have hphi0 : upper.phi 0 = 0 := hU.phi_zero
  have hphi1 : upper.phi 1 = κ * (upper.surplusL 1 + upper.surplusG 1) := by
    simpa [twoNodeSpec, hSL0, hSG0] using hI.phi_eq hphi0 1
  rcases hU.isBinary_bF 1 0 0 with hb1 | hb1
  · have h1_zero : ∀ s : Unit,
        prim.flow 1 s 0 = 0 ∧ (∀ b k, prim.gen 1 s b k = 0) ∧ (∀ b k, prim.dem 1 s b k = 0) := by
      intro s
      have hf1 := (hP.period 1).flow_le s 0
      have hf2 := (hP.period 1).neg_flow_le s 0
      simp only [lineCap_def, cumExpansion_def, twoNodeNet, twoNodeSpec,
        TransmissionNetwork.ofDirected_baseCap] at hf1 hf2
      have hsum0 : (∑ tHat : Fin 2 with 0 < tHat.val ∧ tHat ≤ 1,
          ∑ j : Fin 1, upper.bF tHat 0 j * 100) = 0 := by
        simp [Finset.sum_filter, Fin.sum_univ_two, hb1]
      rw [hsum0] at hf1 hf2
      norm_num at hf1 hf2
      have hflow : prim.flow 1 s 0 = 0 := by linarith
      have hdem0 : prim.dem 1 s 0 () = 0 := by
        have hb : (0 : ℝ) ≤ prim.dem 1 s 0 () ∧ prim.dem 1 s 0 () ≤ 0 := by
          simpa [twoNodeMarket] using (hP.period 1).dem_bounds s 0 ()
        linarith
      have hgen1 : ∀ k, prim.gen 1 s 1 k = 0 := fun k ↦ by
        have hb : (0 : ℝ) ≤ prim.gen 1 s 1 k ∧ prim.gen 1 s 1 k ≤ 0 := by
          simpa [twoNodeMarket] using (hP.period 1).gen_bounds s 1 k
        linarith
      have hbal0 : -(prim.gen 1 s 0 0 + prim.gen 1 s 0 1) = 0 := by
        simpa [twoNodeNet, Fin.sum_univ_two, hflow, hdem0, hgen1] using
          (hP.period 1).powerBalance s 0
      have hbal1 : prim.dem 1 s 1 () = 0 := by
        simpa [twoNodeNet, Fin.sum_univ_two, hflow, hdem0, hgen1] using
          (hP.period 1).powerBalance s 1
      have hg00 : (0 : ℝ) ≤ prim.gen 1 s 0 0 ∧ prim.gen 1 s 0 0 ≤ 50 := by
        simpa [twoNodeMarket] using (hP.period 1).gen_bounds s 0 0
      have hg01 : (0 : ℝ) ≤ prim.gen 1 s 0 1 ∧ prim.gen 1 s 0 1 ≤ 100 := by
        simpa [twoNodeMarket] using (hP.period 1).gen_bounds s 0 1
      refine ⟨hflow, fun b k ↦ ?_, fun b k ↦ ?_⟩
      · fin_cases b <;> fin_cases k <;> simp [hgen1] <;> linarith
      · fin_cases b <;> simp [hdem0, hbal1]
    have hMS1 : periodMerchSurplus (twoNodeSpec κ) prim dual 1 = 0 := by
      simp [periodMerchSurplus_def, (h1_zero ()).2.1, (h1_zero ()).2.2]
    have hSL1 : upper.surplusL 1 = 0 := by
      rw [hI.surplusL_eq 1]; simp [loadSurplusFormula_def, (h1_zero ()).2.2]
    have hSG1 : upper.surplusG 1 = 0 := by
      rw [hI.surplusG_eq 1]; simp [genSurplusFormula_def, (h1_zero ()).2.1]
    have htp : transcoProfit (twoNodeSpec κ) upper prim dual = 0 := by
      simp [transcoProfit_def, Fin.sum_univ_two, hMS0, hMS1, hphi0, hphi1, hSL1, hSG1,
        expansionCost_def, hu0, hu1, hb0, hb1]
    rw [htp]
    exact le_max_left 0 _
  · have hsum_eq := periodMerchSurplus_add_surpluses_eq (twoNodeSpec κ) twoNodeMarket prim dual 1
    rw [← hI.surplusL_eq 1, ← hI.surplusG_eq 1] at hsum_eq
    have hsf1 : (twoNodeSpec κ).scaleFactor = 1 := rfl
    rw [hsf1, one_mul, one_mul] at hsum_eq
    have hdem0 : prim.dem 1 () 0 () = 0 := by
      have hb : (0 : ℝ) ≤ prim.dem 1 () 0 () ∧ prim.dem 1 () 0 () ≤ 0 := by
        simpa [twoNodeMarket] using (hP.period 1).dem_bounds () 0 ()
      linarith
    have hgen1 : ∀ k, prim.gen 1 () 1 k = 0 := fun k ↦ by
      have hb : (0 : ℝ) ≤ prim.gen 1 () 1 k ∧ prim.gen 1 () 1 k ≤ 0 := by
        simpa [twoNodeMarket] using (hP.period 1).gen_bounds () 1 k
      linarith
    have hbal0 : -(prim.gen 1 () 0 0 + prim.gen 1 () 0 1) + prim.flow 1 () 0 = 0 := by
      simpa [twoNodeNet, Fin.sum_univ_two, hdem0, hgen1] using
        (hP.period 1).powerBalance () 0
    have hbal1 : prim.dem 1 () 1 () - prim.flow 1 () 0 = 0 := by
      simpa [twoNodeNet, Fin.sum_univ_two, hdem0, hgen1] using
        (hP.period 1).powerBalance () 1
    have hg00 : (0 : ℝ) ≤ prim.gen 1 () 0 0 ∧ prim.gen 1 () 0 0 ≤ 50 := by
      simpa [twoNodeMarket] using (hP.period 1).gen_bounds () 0 0
    have hg01 : (0 : ℝ) ≤ prim.gen 1 () 0 1 ∧ prim.gen 1 () 0 1 ≤ 100 := by
      simpa [twoNodeMarket] using (hP.period 1).gen_bounds () 0 1
    have hprim_le : periodLowerPrimalObj twoNodeMarket prim 1 ≤ 500 := by
      simp only [periodLowerPrimalObj_def, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, Fin.sum_univ_two, hdem0, hgen1, twoNodeMarket]
      norm_num
      linarith
    have hcs := complementary_slackness_mul_eq_of_isLowerStrongDuality hP hD hSL.strongDuality
    have hCS := (complementary_slackness_iff_isLowerStrongDuality hP hD).mp hSL.strongDuality
    have hMS1_eq : periodMerchSurplus (twoNodeSpec κ) prim dual 1 =
        (dual.pi 1 () 1 - dual.pi 1 () 0) * prim.flow 1 () 0 := by
      simp only [periodMerchSurplus_def, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, Fin.sum_univ_two, hdem0, hgen1, twoNodeSpec]
      linear_combination (dual.pi 1 () 1) * hbal1 + (dual.pi 1 () 0) * hbal0
    have hMS1_nonpos : periodMerchSurplus (twoNodeSpec κ) prim dual 1 ≤ 0 := by
      rw [hMS1_eq]
      have hdm : (0 : ℝ) ≤ prim.dem 1 () 1 () ∧ prim.dem 1 () 1 () ≤ 200 := by
        simpa [twoNodeMarket] using (hP.period 1).dem_bounds () 1 ()
      have hflow_nonneg : 0 ≤ prim.flow 1 () 0 := by linarith
      rcases eq_or_lt_of_le hflow_nonneg with hfl0 | hfl_pos
      · simp [← hfl0]
      · have hpi1 : dual.pi 1 () 1 ≤ 40 := by
          have hst : dual.pi 1 () 1 + dual.phiDMax 1 () 1 () - dual.phiDMin 1 () 1 () = 40 := by
            simpa [twoNodeMarket] using (hD.period 1).stat_dem () 1 ()
          have hcs_dmin : dual.phiDMin 1 () 1 () = 0 ∨ prim.dem 1 () 1 () = 0 := by
            simpa [twoNodeMarket] using hcs.2.2.2 1 () 1 ()
          rcases hcs_dmin with h | h
          · linarith [(hD.period 1).phiDMax_nonneg () 1 ()]
          · linarith
        rcases eq_or_lt_of_le hg01.1 with hg1_zero | hg1_pos
        · have hflow_le50 : prim.flow 1 () 0 ≤ 50 := by linarith
          have hmu_max : dual.muMax 1 () 0 = 0 := by
            have hcs_mmax : dual.muMax 1 () 0 = 0 ∨ 100 - prim.flow 1 () 0 = 0 := by
              simpa [lineCap_def, cumExpansion_def, twoNodeNet, twoNodeSpec,
                TransmissionNetwork.ofDirected_baseCap, Finset.sum_filter, Fin.sum_univ_two,
                hb1, mul_eq_zero] using hCS.2.2.2.2.1 1 () 0
            rcases hcs_mmax with h | h
            · exact h
            · linarith
          have hang0 : prim.angle 1 () 0 = 0 := (hP.period 1).angle_refBus ()
          have hfl_dc : prim.flow 1 () 0 = -(5 * prim.angle 1 () 1) := by
            simpa [twoNodeNet, hang0] using (hP.period 1).flow_eq () 0
          have hxi_min : dual.xiMin 1 () 1 = 0 := by
            have hcs_xmin : dual.xiMin 1 () 1 = 0 ∨ prim.angle 1 () 1 + 100 = 0 := by
              simpa [twoNodeNet, mul_eq_zero] using hCS.2.2.2.2.2.2.2 1 () 1
            rcases hcs_xmin with h | h
            · exact h
            · linarith
          have hxi_max : dual.xiMax 1 () 1 = 0 := by
            have hcs_xmax : dual.xiMax 1 () 1 = 0 ∨ 100 - prim.angle 1 () 1 = 0 := by
              simpa [twoNodeNet, mul_eq_zero] using hCS.2.2.2.2.2.2.1 1 () 1
            rcases hcs_xmax with h | h
            · exact h
            · linarith
          have hgam : dual.gamma 1 () 0 = 0 := by
            simpa [twoNodeNet, hxi_min, hxi_max] using
              (hD.period 1).stat_angle_ne () (b := 1) (by decide)
          have hst_f : dual.pi 1 () 0 - dual.pi 1 () 1 - dual.muMin 1 () 0 = 0 := by
            simpa [twoNodeNet, hgam, hmu_max] using (hD.period 1).stat_flow () 0
          have hpi_diff : dual.pi 1 () 1 ≤ dual.pi 1 () 0 := by
            linarith [(hD.period 1).muMin_nonneg () 0]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpi_diff) hflow_nonneg
        · have hpi0 : 40 ≤ dual.pi 1 () 0 := by
            have hst1 : -dual.pi 1 () 0 + dual.phiGMax 1 () 0 1 - dual.phiGMin 1 () 0 1 =
                -40 := by
              simpa [twoNodeMarket] using (hD.period 1).stat_gen () 0 1
            have hcs1 : dual.phiGMin 1 () 0 1 = 0 ∨ prim.gen 1 () 0 1 = 0 := by
              simpa [twoNodeMarket] using hcs.2.1 1 () 0 1
            rcases hcs1 with h | h
            · linarith [(hD.period 1).phiGMax_nonneg () 0 1]
            · linarith
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hpi1.trans hpi0)) hflow_nonneg
    have htp : transcoProfit (twoNodeSpec κ) upper prim dual =
        periodMerchSurplus (twoNodeSpec κ) prim dual 1 +
          κ * (upper.surplusL 1 + upper.surplusG 1) - 300 := by
      simp [transcoProfit_def, Fin.sum_univ_two, hMS0, hphi0, hphi1, expansionCost_def,
        hu0, hu1, hb0, hb1]
      simp [twoNodeSpec]
      ring
    have hdecomp : periodMerchSurplus (twoNodeSpec κ) prim dual 1 +
        κ * (upper.surplusL 1 + upper.surplusG 1) =
        (1 - κ) * periodMerchSurplus (twoNodeSpec κ) prim dual 1 +
        κ * (periodMerchSurplus (twoNodeSpec κ) prim dual 1 +
          (upper.surplusL 1 + upper.surplusG 1)) := by ring
    have hterm1 : (1 - κ) * periodMerchSurplus (twoNodeSpec κ) prim dual 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hκ1) hMS1_nonpos
    have hterm2 : κ * (periodMerchSurplus (twoNodeSpec κ) prim dual 1 +
        (upper.surplusL 1 + upper.surplusG 1)) ≤ 500 * κ := by
      nlinarith
    have htp_le : transcoProfit (twoNodeSpec κ) upper prim dual ≤ 500 * κ - 300 := by
      linarith
    exact htp_le.trans (le_max_right 0 _)

/-- At `\kappa = 0`, the no-expansion solution `(twoNodeNoInvUpper, twoNodeNoInvPrimal,
twoNodeNoInvDual)` is bilevel optimal on `twoNodeNet` (with `transcoProfit = 0` and
`socialWelfare = 0`, strictly below the socially optimal welfare `200`). -/
theorem twoNode_noInvest_isBilevelOptimal_kappa_zero :
    IsBilevelOptimal twoNodeNet (twoNodeSpec 0) twoNodeMarket
      twoNodeNoInvUpper twoNodeNoInvPrimal twoNodeNoInvDual := by
  refine isBilevelOptimal_iff.mpr ⟨twoNodeNoInv_bilevelFeasible 0, fun u' p' d' h' ↦ ?_⟩
  have hb := twoNode_bilevel_profit_bound le_rfl zero_le_one h'
  rw [(twoNode_noInvest_metrics 0).1]
  norm_num at hb
  exact hb

/-- Whenever `3 / 5 ≤ κ` and `κ ≤ 1`, the line-expansion solution `(twoNodeInvUpper κ,
twoNodeInvPrimal, twoNodeInvDual)` is bilevel optimal on `twoNodeNet`, achieving the maximal
social welfare `200`. -/
theorem twoNode_invest_isBilevelOptimal_of_ge {κ : ℝ} (hlo : 3 / 5 ≤ κ) (hhi : κ ≤ 1) :
    IsBilevelOptimal twoNodeNet (twoNodeSpec κ) twoNodeMarket
      (twoNodeInvUpper κ) twoNodeInvPrimal twoNodeInvDual := by
  refine isBilevelOptimal_iff.mpr ⟨twoNodeInv_bilevelFeasible κ, fun u' p' d' h' ↦ ?_⟩
  have hb := twoNode_bilevel_profit_bound (by linarith) hhi h'
  rw [(twoNode_invest_metrics κ).1]
  have hmax : max (0 : ℝ) (500 * κ - 300) = 500 * κ - 300 := max_eq_right (by linarith)
  rwa [hmax] at hb

/-- Whenever `3 / 5 ≤ κ` and `κ ≤ 1`, `(twoNodeInvUpper κ, twoNodeInvPrimal, twoNodeInvDual,
bigMAuxOf (twoNodeInvUpper κ) twoNodeInvDual)` is MILP optimal on `twoNodeNet` for `M = 3000`
(the European WSM maximum bid cap in Section 3.1). -/
theorem twoNode_invest_isMILPOptimal_of_ge {κ : ℝ} (hlo : 3 / 5 ≤ κ) (hhi : κ ≤ 1) :
    IsMILPOptimal twoNodeNet (twoNodeSpec κ) twoNodeMarket 3000
      (twoNodeInvUpper κ) twoNodeInvPrimal twoNodeInvDual
      (bigMAuxOf (twoNodeInvUpper κ) twoNodeInvDual) := by
  refine isMILPOptimal_bigMAuxOf_of_isBilevelOptimal
    (twoNode_invest_isBilevelOptimal_of_ge hlo hhi) fun t s l ↦ ?_
  fin_cases t <;> fin_cases s <;> fin_cases l <;> norm_num [twoNodeInvDual]

/-- Joint non-vacuity witness on `twoNodeNet`: at `\kappa = 3/4`, the bilevel, single-level, and
MILP optimality predicates (`IsBilevelOptimal`, `IsSingleLevelOptimal`, `IsMILPOptimal`) are
jointly inhabited on a non-degenerate two-node expansion network. -/
theorem exists_joint_bilevel_singleLevel_milp_optimal_twoNode :
    ∃ (net : TransmissionNetwork (Fin 2) (Fin 1))
      (spec : ExpansionSpec (Fin 1) (Fin 1))
      (market : WholesaleMarket (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
        (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit))
      (M : ℝ) (upper : UpperDecision (Fin 2) (Fin 1) (Fin 1))
      (prim : LowerPrimal (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
        (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit))
      (dual : LowerDual (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
        (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit))
      (aux : BigMAux (Fin 2) Unit (Fin 1) (Fin 1)),
      IsBilevelOptimal net spec market upper prim dual ∧
      IsSingleLevelOptimal net spec market upper prim dual ∧
      IsMILPOptimal net spec market M upper prim dual aux := by
  have hBL := twoNode_invest_isBilevelOptimal_of_ge (κ := 3 / 4) (by norm_num) (by norm_num)
  exact ⟨twoNodeNet, twoNodeSpec (3 / 4), twoNodeMarket, 3000,
    twoNodeInvUpper (3 / 4), twoNodeInvPrimal, twoNodeInvDual,
    bigMAuxOf (twoNodeInvUpper (3 / 4)) twoNodeInvDual,
    hBL, isBilevelOptimal_iff_isSingleLevelOptimal.mp hBL,
    twoNode_invest_isMILPOptimal_of_ge (κ := 3 / 4) (by norm_num) (by norm_num)⟩

/-- Stakeholder balancing comparison on `twoNodeNet` (Sections 2.1 & 4.1): `\kappa = 1` achieves the
maximal social welfare `200` while giving market participants `0` benefit, whereas `\kappa = 3/4`
preserves the same optimal social welfare `200` while delivering `125 > 0` participant benefit. -/
theorem twoNode_stakeholder_tradeoff_threeQuarters_vs_one :
    socialWelfare (twoNodeSpec (3 / 4)) (twoNodeInvUpper (3 / 4)) twoNodeInvPrimal twoNodeInvDual =
      socialWelfare (twoNodeSpec 1) (twoNodeInvUpper 1) twoNodeInvPrimal twoNodeInvDual ∧
    0 < participantBenefit (twoNodeSpec (3 / 4)) (twoNodeInvUpper (3 / 4)) ∧
    participantBenefit (twoNodeSpec 1) (twoNodeInvUpper 1) = 0 := by
  obtain ⟨_, hsw1, hpb1⟩ := twoNode_invest_metrics (3 / 4)
  obtain ⟨_, hsw2, hpb2⟩ := twoNode_invest_metrics 1
  rw [hsw1, hsw2, hpb1, hpb2]
  norm_num

end TwoNodeInstance

/-! ### 2. Compiling counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

private def zeroUpper1 {L J : Type*} : UpperDecision (Fin 1) L J where
  u _ _ := 0
  bF _ _ _ := 0
  phi _ := 0
  surplusL _ := 0
  surplusG _ := 0

private def zeroSpec1 {L J : Type*} : ExpansionSpec L J where
  lumpyCap _ _ := 0
  fixedCost _ := 0
  varCost _ := 0
  scaleFactor := 1
  discountRate := 0
  kappa := 1

private def erratum1aNet : TransmissionNetwork (Fin 3) (Fin 2) :=
  TransmissionNetwork.ofDirected (0 : Fin 3) (fun _ ↦ 0) (fun l ↦ if l = 0 then 1 else 2)
    (fun l ↦ if l = 0 then 1 else 2) (fun _ ↦ 10) (fun b ↦ if b = 0 then 0 else 1)

private def erratum1aMarket :
    WholesaleMarket (fun (_ : Fin 1) (_ : Unit) (_ : Fin 3) ↦ Unit)
      (fun (_ : Fin 1) (_ : Unit) (_ : Fin 3) ↦ Unit) where
  genCost _ _ _ _ := 0
  genMin _ _ _ _ := 0
  genMax _ _ b _ := if b = 0 then 10 else 0
  demBid _ _ b _ := if b = 0 then 0 else 10
  demMin _ _ _ _ := 0
  demMax _ _ b _ := if b = 0 then 0 else 10

private def erratum1aPrimal :
    LowerPrimal (Fin 2) (fun (_ : Fin 1) (_ : Unit) (_ : Fin 3) ↦ Unit)
      (fun (_ : Fin 1) (_ : Unit) (_ : Fin 3) ↦ Unit) where
  gen _ _ b _ := if b = 0 then 3 else 0
  dem _ _ b _ := if b = 0 then 0 else (if b = 1 then 1 else 2)
  flow _ _ l := if l = 0 then 1 else 2
  angle _ _ b := if b = 0 then 0 else -1

private def erratum1aDual :
    LowerDual (Fin 2) (fun (_ : Fin 1) (_ : Unit) (_ : Fin 3) ↦ Unit)
      (fun (_ : Fin 1) (_ : Unit) (_ : Fin 3) ↦ Unit) where
  pi _ _ b := if b = 0 then 0 else 10
  phiGMin _ _ _ _ := 0
  phiGMax _ _ b _ := if b = 0 then 0 else 10
  phiDMin _ _ _ _ := 0
  phiDMax _ _ _ _ := 0
  gamma _ _ _ := 10
  muMin _ _ _ := 0
  muMax _ _ _ := 0
  xiMin _ _ b := if b = 0 then 0 else (if b = 1 then 10 else 20)
  xiMax _ _ b := if b = 0 then 30 else 0
  chi _ _ := 0

private lemma erratum1a_primal_feasible :
    IsPeriodLowerPrimalFeasible erratum1aNet
      (zeroSpec1 : ExpansionSpec (Fin 2) (Fin 1))
      erratum1aMarket (zeroUpper1 : UpperDecision (Fin 1) (Fin 2) (Fin 1))
      erratum1aPrimal 0 := by
  refine ⟨fun s b ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s l ↦ ?_,
    fun s l ↦ ?_, fun s b ↦ ?_, fun s ↦ rfl⟩
  · fin_cases s; fin_cases b <;>
      norm_num [erratum1aNet, erratum1aPrimal, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
  · fin_cases s; fin_cases b <;> fin_cases k <;>
      norm_num [erratum1aMarket, erratum1aPrimal, Fin.isValue]
  · fin_cases s; fin_cases b <;> fin_cases k <;>
      norm_num [erratum1aMarket, erratum1aPrimal, Fin.isValue]
  · fin_cases s; fin_cases l <;>
      norm_num [erratum1aNet, erratum1aPrimal, Fin.sum_univ_three, Fin.isValue]
  · fin_cases s; fin_cases l <;>
      norm_num [lineCap_def, cumExpansion_def, erratum1aNet, erratum1aPrimal, Fin.isValue]
  · fin_cases s; fin_cases l <;>
      norm_num [lineCap_def, cumExpansion_def, erratum1aNet, erratum1aPrimal, Fin.isValue]
  · fin_cases s; fin_cases b <;> norm_num [erratum1aNet, erratum1aPrimal, Fin.isValue]

private lemma erratum1a_dual_feasible :
    IsPeriodLowerDualFeasible erratum1aNet erratum1aMarket erratum1aDual 0 := by
  refine ⟨fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b hb ↦ ?_, fun s ↦ ?_,
    fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b ↦ ?_⟩
  · fin_cases s; fin_cases b <;> fin_cases k <;>
      simp [erratum1aDual, erratum1aMarket]
  · fin_cases s; fin_cases b <;> fin_cases k <;>
      simp [erratum1aDual, erratum1aMarket]
  · fin_cases s; fin_cases l <;>
      norm_num [erratum1aNet, erratum1aDual, Fin.sum_univ_three, Fin.isValue]
  · fin_cases s; fin_cases b
    · exact absurd rfl hb
    · norm_num [erratum1aNet, erratum1aDual, Fin.sum_univ_two, Fin.isValue]
    · norm_num [erratum1aNet, erratum1aDual, Fin.sum_univ_two, Fin.isValue]
  · fin_cases s; simp [erratum1aNet, erratum1aDual, Fin.sum_univ_two]; norm_num
  · fin_cases s; fin_cases b <;> fin_cases k <;> norm_num [erratum1aDual, Fin.isValue]
  · fin_cases s; fin_cases b <;> fin_cases k <;> norm_num [erratum1aDual, Fin.isValue]
  · fin_cases s; fin_cases l <;> norm_num [erratum1aDual, Fin.isValue]
  · fin_cases s; fin_cases b <;> norm_num [erratum1aDual, Fin.isValue]

/-- **Erratum 1a counterexample (`\eqref{eq:WSMduald}`)**: on a 3-bus (`Fin 3`), 2-line (`Fin 2`)
DC-OPF network with distinct susceptances `B_0 = 1` and `B_1 = 2`, active generation at bus `0`,
and elastic loads at buses `1, 2`, there exists a primal-dual optimal pair satisfying
`IsPeriodLowerPrimalFeasible`, `IsPeriodLowerDualFeasible`, and `IsLowerStrongDuality` (with
optimal objective `30`), and for **every** `(prim, dual)` satisfying primal feasibility, dual
feasibility, and strong duality, `IsPaperLiteralDualStationarity net B0 dual` fails for every scalar
`B0 : ℝ`. -/
theorem erratum_heterogeneous_susceptance_counterexample :
    ∃ (net : TransmissionNetwork (Fin 3) (Fin 2))
      (spec : ExpansionSpec (Fin 2) (Fin 1))
      (market : WholesaleMarket (fun (_ : Fin 1) (_ : Unit) (_ : Fin 3) ↦ Unit)
        (fun (_ : Fin 1) (_ : Unit) (_ : Fin 3) ↦ Unit))
      (upper : UpperDecision (Fin 1) (Fin 2) (Fin 1)),
      (∃ prim dual,
        IsPeriodLowerPrimalFeasible net spec market upper prim 0 ∧
        IsPeriodLowerDualFeasible net market dual 0 ∧
        IsLowerStrongDuality net spec market upper prim dual) ∧
      (∀ prim dual,
        IsPeriodLowerPrimalFeasible net spec market upper prim 0 →
        IsPeriodLowerDualFeasible net market dual 0 →
        IsLowerStrongDuality net spec market upper prim dual →
        ∀ B0 : ℝ, ¬ IsPaperLiteralDualStationarity net B0 dual) := by
  refine ⟨erratum1aNet, zeroSpec1, erratum1aMarket, zeroUpper1,
    ⟨erratum1aPrimal, erratum1aDual, erratum1a_primal_feasible, erratum1a_dual_feasible, ?_⟩,
    fun prim dual hP hD hSD B0 hlit ↦ ?_⟩
  · rw [isLowerStrongDuality_iff]
    simp [lowerPrimalObj_def, periodLowerPrimalObj_def, lowerDualObj_def, periodLowerDualObj_def,
      Fin.sum_univ_three, erratum1aNet, erratum1aMarket, erratum1aPrimal,
      erratum1aDual, lineCap_def, cumExpansion_def]
    norm_num
  · have hP_all : IsLowerPrimalFeasible erratum1aNet zeroSpec1 erratum1aMarket zeroUpper1 prim :=
      fun t ↦ by fin_cases t; exact hP
    have hD_all : IsLowerDualFeasible erratum1aNet erratum1aMarket dual :=
      fun t ↦ by fin_cases t; exact hD
    have hCS := (complementary_slackness_iff_isLowerStrongDuality hP_all hD_all).mp hSD
    have hang0 : prim.angle 0 () 0 = 0 := hP.angle_refBus ()
    have hfl0 : prim.flow 0 () 0 = -prim.angle 0 () 1 := by
      simpa [erratum1aNet, Fin.sum_univ_three, hang0] using hP.flow_eq () 0
    have hfl1 : prim.flow 0 () 1 = -(2 * prim.angle 0 () 2) := by
      simpa [erratum1aNet, Fin.sum_univ_three, hang0] using hP.flow_eq () 1
    have hg1_eq : prim.gen 0 () 1 () = 0 := by
      have hb := hP.2.1 () 1 ()
      norm_num [erratum1aMarket, Fin.isValue] at hb
      linarith
    have hg2_eq : prim.gen 0 () 2 () = 0 := by
      have hb := hP.2.1 () 2 ()
      norm_num [erratum1aMarket, Fin.isValue] at hb
      linarith
    have hd0_eq : prim.dem 0 () 0 () = 0 := by
      have hb := hP.2.2.1 () 0 ()
      norm_num [erratum1aMarket, Fin.isValue] at hb
      linarith
    have hbal1 : prim.dem 0 () 1 () - prim.flow 0 () 0 = 0 := by
      have hb1 := hP.powerBalance () 1
      norm_num [erratum1aNet, Fin.sum_univ_two, Fin.isValue, hg1_eq] at hb1
      linarith
    have hbal2 : prim.dem 0 () 2 () - prim.flow 0 () 1 = 0 := by
      have hb2 := hP.powerBalance () 2
      norm_num [erratum1aNet, Fin.sum_univ_two, Fin.isValue, hg2_eq] at hb2
      linarith
    have ha1 : -1 ≤ prim.angle 0 () 1 ∧ prim.angle 0 () 1 ≤ 1 := by
      simpa [erratum1aNet] using hP.angle_bounds () 1
    have ha2 : -1 ≤ prim.angle 0 () 2 ∧ prim.angle 0 () 2 ≤ 1 := by
      simpa [erratum1aNet] using hP.angle_bounds () 2
    have hobj_ge : (30 : ℝ) ≤ lowerPrimalObj erratum1aMarket prim := by
      rw [hSD]
      have hw := lower_weak_duality (fun t ↦ by fin_cases t; exact erratum1a_primal_feasible) hD_all
      calc (30 : ℝ) = lowerPrimalObj erratum1aMarket erratum1aPrimal := by
            simp [lowerPrimalObj_def, periodLowerPrimalObj_def, Fin.sum_univ_three,
              erratum1aMarket, erratum1aPrimal]
            norm_num
        _ ≤ lowerDualObj erratum1aNet zeroSpec1 erratum1aMarket zeroUpper1 dual := hw
    have hobj_eq : lowerPrimalObj erratum1aMarket prim =
        10 * prim.dem 0 () 1 () + 10 * prim.dem 0 () 2 () := by
      simp [lowerPrimalObj_def, periodLowerPrimalObj_def, Fin.sum_univ_three, erratum1aMarket]
    have ha1_eq : prim.angle 0 () 1 = -1 := by linarith
    have ha2_eq : prim.angle 0 () 2 = -1 := by linarith
    have hd1_eq : prim.dem 0 () 1 () = 1 := by linarith
    have hd2_eq : prim.dem 0 () 2 () = 2 := by linarith
    have hf0_eq : prim.flow 0 () 0 = 1 := by linarith
    have hf1_eq : prim.flow 0 () 1 = 2 := by linarith
    have hpi1 : dual.pi 0 () 1 = 10 := by
      have hst : dual.pi 0 () 1 + dual.phiDMax 0 () 1 () - dual.phiDMin 0 () 1 () = 10 := by
        simpa [erratum1aMarket] using hD.stat_dem () 1 ()
      have cmax : dual.phiDMax 0 () 1 () = 0 := by
        rcases mul_eq_zero.mp (hCS.2.2.1 0 () 1 ()) with h | h
        · exact h
        · simp only [erratum1aMarket, Fin.isValue, hd1_eq] at h; norm_num at h
      have cmin : dual.phiDMin 0 () 1 () = 0 := by
        rcases mul_eq_zero.mp (hCS.2.2.2.1 0 () 1 ()) with h | h
        · exact h
        · simp only [erratum1aMarket, Fin.isValue, hd1_eq] at h; norm_num at h
      linarith
    have hpi2 : dual.pi 0 () 2 = 10 := by
      have hst : dual.pi 0 () 2 + dual.phiDMax 0 () 2 () - dual.phiDMin 0 () 2 () = 10 := by
        simpa [erratum1aMarket] using hD.stat_dem () 2 ()
      have cmax : dual.phiDMax 0 () 2 () = 0 := by
        rcases mul_eq_zero.mp (hCS.2.2.1 0 () 2 ()) with h | h
        · exact h
        · simp only [erratum1aMarket, Fin.isValue, hd2_eq] at h; norm_num at h
      have cmin : dual.phiDMin 0 () 2 () = 0 := by
        rcases mul_eq_zero.mp (hCS.2.2.2.1 0 () 2 ()) with h | h
        · exact h
        · simp only [erratum1aMarket, Fin.isValue, hd2_eq] at h; norm_num at h
      linarith
    have hbal0 : -prim.gen 0 () 0 () + prim.flow 0 () 0 + prim.flow 0 () 1 = 0 := by
      have hb0 := hP.powerBalance () 0
      norm_num [erratum1aNet, Fin.sum_univ_two, Fin.isValue, hd0_eq] at hb0
      linarith
    have hg0_eq : prim.gen 0 () 0 () = 3 := by linarith
    have hpi0 : dual.pi 0 () 0 = 0 := by
      have hst : -dual.pi 0 () 0 + dual.phiGMax 0 () 0 () - dual.phiGMin 0 () 0 () = 0 := by
        simpa [erratum1aMarket] using hD.stat_gen () 0 ()
      have cmax : dual.phiGMax 0 () 0 () = 0 := by
        rcases mul_eq_zero.mp (hCS.1 0 () 0 ()) with h | h
        · exact h
        · simp only [erratum1aMarket, Fin.isValue, hg0_eq] at h; norm_num at h
      have cmin : dual.phiGMin 0 () 0 () = 0 := by
        rcases mul_eq_zero.mp (hCS.2.1 0 () 0 ()) with h | h
        · exact h
        · simp only [erratum1aMarket, Fin.isValue, hg0_eq] at h; norm_num at h
      linarith
    have hmu0 : dual.muMax 0 () 0 = 0 ∧ dual.muMin 0 () 0 = 0 := by
      refine ⟨?_, ?_⟩
      · rcases mul_eq_zero.mp (hCS.2.2.2.2.1 0 () 0) with h | h
        · exact h
        · simp only [lineCap_def, cumExpansion_def, erratum1aNet,
            TransmissionNetwork.ofDirected_baseCap, hf0_eq] at h
          norm_num at h
      · rcases mul_eq_zero.mp (hCS.2.2.2.2.2.1 0 () 0) with h | h
        · exact h
        · simp only [lineCap_def, cumExpansion_def, erratum1aNet,
            TransmissionNetwork.ofDirected_baseCap, hf0_eq] at h
          norm_num at h
    have hmu1 : dual.muMax 0 () 1 = 0 ∧ dual.muMin 0 () 1 = 0 := by
      refine ⟨?_, ?_⟩
      · rcases mul_eq_zero.mp (hCS.2.2.2.2.1 0 () 1) with h | h
        · exact h
        · simp only [lineCap_def, cumExpansion_def, erratum1aNet,
            TransmissionNetwork.ofDirected_baseCap, hf1_eq] at h
          norm_num at h
      · rcases mul_eq_zero.mp (hCS.2.2.2.2.2.1 0 () 1) with h | h
        · exact h
        · simp only [lineCap_def, cumExpansion_def, erratum1aNet,
            TransmissionNetwork.ofDirected_baseCap, hf1_eq] at h
          norm_num at h
    have hgam0 : dual.gamma 0 () 0 = 10 := by
      have hst : dual.pi 0 () 0 - dual.pi 0 () 1 + dual.gamma 0 () 0 +
          dual.muMax 0 () 0 - dual.muMin 0 () 0 = 0 := by
        simpa [erratum1aNet, Fin.sum_univ_three] using hD.stat_flow () 0
      linarith [hmu0.1, hmu0.2]
    have hgam1 : dual.gamma 0 () 1 = 10 := by
      have hst : dual.pi 0 () 0 - dual.pi 0 () 2 + dual.gamma 0 () 1 +
          dual.muMax 0 () 1 - dual.muMin 0 () 1 = 0 := by
        simpa [erratum1aNet, Fin.sum_univ_three] using hD.stat_flow () 1
      linarith [hmu1.1, hmu1.2]
    have hxi1 : dual.xiMax 0 () 1 - dual.xiMin 0 () 1 = -10 := by
      have hst : dual.gamma 0 () 0 + dual.xiMax 0 () 1 - dual.xiMin 0 () 1 = 0 := by
        simpa [erratum1aNet, Fin.sum_univ_two] using hD.stat_angle_ne () (b := 1) (by decide)
      linarith
    have hxi2 : dual.xiMax 0 () 2 - dual.xiMin 0 () 2 = -20 := by
      have hst : 2 * dual.gamma 0 () 1 + dual.xiMax 0 () 2 - dual.xiMin 0 () 2 = 0 := by
        simpa [erratum1aNet, Fin.sum_univ_two] using hD.stat_angle_ne () (b := 2) (by decide)
      linarith
    have hlit1 := hlit.stat_ne 0 () (b := 1) (by decide)
    norm_num [erratum1aNet, Fin.sum_univ_two, Fin.isValue, hgam0] at hlit1
    have hlit2 := hlit.stat_ne 0 () (b := 2) (by decide)
    norm_num [erratum1aNet, Fin.sum_univ_two, Fin.isValue, hgam1] at hlit2
    linarith

private def erratum2BusNet (maxAngle0 : ℝ) : TransmissionNetwork (Fin 2) (Fin 1) :=
  TransmissionNetwork.ofDirected (0 : Fin 2) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ 1) (fun _ ↦ 10) (fun b ↦ if b = 0 then maxAngle0 else 1)

private def erratum2BusMarket :
    WholesaleMarket (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit)
      (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit) where
  genCost _ _ _ _ := 0
  genMin _ _ _ _ := 0
  genMax _ _ b _ := if b = 0 then 10 else 0
  demBid _ _ b _ := if b = 1 then 10 else 0
  demMin _ _ _ _ := 0
  demMax _ _ b _ := if b = 1 then 10 else 0

private def erratum2BusPrimal :
    LowerPrimal (Fin 1) (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit)
      (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit) where
  gen _ _ b _ := if b = 0 then 1 else 0
  dem _ _ b _ := if b = 1 then 1 else 0
  flow _ _ _ := 1
  angle _ _ b := if b = 1 then -1 else 0

private def erratum2BusDual (xiMax0 : ℝ) :
    LowerDual (Fin 1) (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit)
      (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit) where
  pi _ _ b := if b = 0 then 0 else 10
  phiGMin _ _ _ _ := 0
  phiGMax _ _ b _ := if b = 0 then 0 else 10
  phiDMin _ _ _ _ := 0
  phiDMax _ _ _ _ := 0
  gamma _ _ _ := 10
  muMin _ _ _ := 0
  muMax _ _ _ := 0
  xiMin _ _ b := if b = 1 then 10 else 0
  xiMax _ _ b := if b = 0 then xiMax0 else 0
  chi _ _ := 10 - xiMax0

private lemma erratum2Bus_primal_feasible (maxAngle0 : ℝ) (h0 : 0 ≤ maxAngle0) :
    IsPeriodLowerPrimalFeasible (erratum2BusNet maxAngle0)
      (zeroSpec1 : ExpansionSpec (Fin 1) (Fin 1))
      erratum2BusMarket (zeroUpper1 : UpperDecision (Fin 1) (Fin 1) (Fin 1))
      erratum2BusPrimal 0 := by
  refine ⟨fun s b ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s l ↦ ?_,
    fun s l ↦ ?_, fun s b ↦ ?_, fun s ↦ rfl⟩
  · fin_cases s; fin_cases b <;> norm_num [erratum2BusNet, erratum2BusPrimal, Fin.isValue]
  · fin_cases s; fin_cases b <;> fin_cases k <;>
      norm_num [erratum2BusMarket, erratum2BusPrimal, Fin.isValue]
  · fin_cases s; fin_cases b <;> fin_cases k <;>
      norm_num [erratum2BusMarket, erratum2BusPrimal, Fin.isValue]
  · fin_cases s; fin_cases l
    norm_num [erratum2BusNet, erratum2BusPrimal, Fin.sum_univ_two, Fin.isValue]
  · fin_cases s; fin_cases l
    norm_num [lineCap_def, cumExpansion_def, erratum2BusNet, erratum2BusPrimal, Fin.isValue]
  · fin_cases s; fin_cases l
    norm_num [lineCap_def, cumExpansion_def, erratum2BusNet, erratum2BusPrimal, Fin.isValue]
  · fin_cases s; fin_cases b
    · simpa [erratum2BusNet, erratum2BusPrimal] using h0
    · norm_num [erratum2BusNet, erratum2BusPrimal, Fin.isValue]

private lemma erratum2Bus_dual_feasible (maxAngle0 xiMax0 : ℝ) (hxi : 0 ≤ xiMax0) :
    IsPeriodLowerDualFeasible (erratum2BusNet maxAngle0)
      erratum2BusMarket (erratum2BusDual xiMax0) 0 := by
  refine ⟨fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b hb ↦ ?_, fun s ↦ ?_,
    fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b ↦ ?_⟩
  · fin_cases s; fin_cases b <;> fin_cases k <;>
      simp [erratum2BusDual, erratum2BusMarket]
  · fin_cases s; fin_cases b <;> fin_cases k <;>
      simp [erratum2BusDual, erratum2BusMarket]
  · fin_cases s; fin_cases l
    norm_num [erratum2BusNet, erratum2BusDual, Fin.sum_univ_two, Fin.isValue]
  · fin_cases s; fin_cases b
    · exact absurd rfl hb
    · norm_num [erratum2BusNet, erratum2BusDual, Fin.isValue]
  · fin_cases s; simp [erratum2BusNet, erratum2BusDual]
  · fin_cases s; fin_cases b <;> fin_cases k <;> norm_num [erratum2BusDual, Fin.isValue]
  · fin_cases s; fin_cases b <;> fin_cases k <;> norm_num [erratum2BusDual, Fin.isValue]
  · fin_cases s; fin_cases l; norm_num [erratum2BusDual, Fin.isValue]
  · fin_cases s; fin_cases b
    · exact ⟨le_rfl, hxi⟩
    · norm_num [erratum2BusDual, Fin.isValue]

/-- **Erratum 1b counterexample (`\eqref{eq:WSMduale}`)**: on a 2-bus (`Fin 2`), 1-line (`Fin 1`)
DC-OPF network with `\theta^{\max}_0 = 0`, active generation at bus `0`, and elastic load at bus
`1`, there exists a primal-dual optimal pair satisfying `IsPeriodLowerPrimalFeasible`,
`IsPeriodLowerDualFeasible`, and `IsLowerStrongDuality` (with optimal objective `10`), for which
`IsPaperLiteralDualStationarity net B0 dual` fails for every `B0 : ℝ` because `\xi^{\max} -
\xi^{\min}` is omitted at the reference bus `b = 0`. -/
theorem erratum_refBus_angle_multiplier_counterexample :
    ∃ (net : TransmissionNetwork (Fin 2) (Fin 1))
      (spec : ExpansionSpec (Fin 1) (Fin 1))
      (market : WholesaleMarket (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit)
        (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit))
      (upper : UpperDecision (Fin 1) (Fin 1) (Fin 1))
      (prim : LowerPrimal (Fin 1) (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit)
        (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit))
      (dual : LowerDual (Fin 1) (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit)
        (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit)),
      IsPeriodLowerPrimalFeasible net spec market upper prim 0 ∧
      IsPeriodLowerDualFeasible net market dual 0 ∧
      IsLowerStrongDuality net spec market upper prim dual ∧
      ∀ B0 : ℝ, ¬ IsPaperLiteralDualStationarity net B0 dual := by
  refine ⟨erratum2BusNet 0, zeroSpec1, erratum2BusMarket, zeroUpper1,
    erratum2BusPrimal, erratum2BusDual 1,
    erratum2Bus_primal_feasible 0 le_rfl, erratum2Bus_dual_feasible 0 1 zero_le_one, ?_,
    fun B0 hlit ↦ ?_⟩
  · rw [isLowerStrongDuality_iff]
    simp [lowerPrimalObj_def, periodLowerPrimalObj_def, lowerDualObj_def, periodLowerDualObj_def,
      erratum2BusNet, erratum2BusMarket, erratum2BusPrimal, erratum2BusDual,
      lineCap_def, cumExpansion_def]
  · have href := hlit.stat_refBus 0 ()
    norm_num [erratum2BusNet, erratum2BusDual, Fin.isValue] at href
    have hne := hlit.stat_ne 0 () (b := 1) (by decide)
    norm_num [erratum2BusNet, erratum2BusDual, Fin.isValue] at hne
    linarith

/-- **Erratum 2 counterexample (`\eqref{eq:finalf}`)**: on a 2-bus (`Fin 2`), 1-line (`Fin 1`)
DC-OPF network with heterogeneous bus angle limits `\theta^{\max}_0 = 2` and `\theta^{\max}_1 = 1`,
active generation at bus `0`, and elastic load at bus `1`, there exists a primal-dual optimal pair
attaining strong duality (objective `10`), and for **every** `(prim, dual)` satisfying
`IsPeriodLowerPrimalFeasible`, `IsPeriodLowerDualFeasible`, and `IsLowerStrongDuality`, replacing
`net.maxAngle b` with the bus-independent constant `net.maxAngle 0 = 2` violates the strong-duality
identity (`lowerPrimalObj < ∑ net.maxAngle 0 * (xiMax + xiMin)`). -/
theorem erratum_heterogeneous_maxAngle_strongDuality_counterexample :
    ∃ (net : TransmissionNetwork (Fin 2) (Fin 1))
      (spec : ExpansionSpec (Fin 1) (Fin 1))
      (market : WholesaleMarket (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit)
        (fun (_ : Fin 1) (_ : Unit) (_ : Fin 2) ↦ Unit))
      (upper : UpperDecision (Fin 1) (Fin 1) (Fin 1)),
      (∃ prim dual,
        IsPeriodLowerPrimalFeasible net spec market upper prim 0 ∧
        IsPeriodLowerDualFeasible net market dual 0 ∧
        IsLowerStrongDuality net spec market upper prim dual) ∧
      (∀ prim dual,
        IsPeriodLowerPrimalFeasible net spec market upper prim 0 →
        IsPeriodLowerDualFeasible net market dual 0 →
        IsLowerStrongDuality net spec market upper prim dual →
        lowerPrimalObj market prim ≠
          ∑ t : Fin 1, ∑ s : Unit, ∑ b : Fin 2,
            net.maxAngle 0 * (dual.xiMax t s b + dual.xiMin t s b)) := by
  refine ⟨erratum2BusNet 2, zeroSpec1, erratum2BusMarket, zeroUpper1,
    ⟨erratum2BusPrimal, erratum2BusDual 0, erratum2Bus_primal_feasible 2 (by norm_num),
      erratum2Bus_dual_feasible 2 0 le_rfl, ?_⟩, fun prim dual hP hD hSD hEq ↦ ?_⟩
  · rw [isLowerStrongDuality_iff]
    simp [lowerPrimalObj_def, periodLowerPrimalObj_def, lowerDualObj_def, periodLowerDualObj_def,
      erratum2BusNet, erratum2BusMarket, erratum2BusPrimal, erratum2BusDual,
      lineCap_def, cumExpansion_def]
  · have hP_all : IsLowerPrimalFeasible (erratum2BusNet 2) zeroSpec1 erratum2BusMarket zeroUpper1
        prim := fun t ↦ by fin_cases t; exact hP
    have hD_all : IsLowerDualFeasible (erratum2BusNet 2) erratum2BusMarket dual :=
      fun t ↦ by fin_cases t; exact hD
    have hCS := (complementary_slackness_iff_isLowerStrongDuality hP_all hD_all).mp hSD
    have hobj_ge : (10 : ℝ) ≤ lowerPrimalObj erratum2BusMarket prim := by
      rw [hSD]
      have hw := lower_weak_duality
        (fun t ↦ by fin_cases t; exact erratum2Bus_primal_feasible 2 (by norm_num)) hD_all
      calc (10 : ℝ) = lowerPrimalObj erratum2BusMarket erratum2BusPrimal := by
            simp [lowerPrimalObj_def, periodLowerPrimalObj_def,
              erratum2BusMarket, erratum2BusPrimal]
        _ ≤ lowerDualObj (erratum2BusNet 2) zeroSpec1 erratum2BusMarket zeroUpper1 dual := hw
    have hang0 : prim.angle 0 () 0 = 0 := hP.angle_refBus ()
    have hfl : prim.flow 0 () 0 = -prim.angle 0 () 1 := by
      simpa [erratum2BusNet, Fin.sum_univ_two, hang0] using hP.flow_eq () 0
    have hg1_eq : prim.gen 0 () 1 () = 0 := by
      have hb := hP.2.1 () 1 ()
      norm_num [erratum2BusMarket, Fin.isValue] at hb
      linarith
    have hbal1 : prim.dem 0 () 1 () - prim.flow 0 () 0 = 0 := by
      have hb1 := hP.powerBalance () 1
      norm_num [erratum2BusNet, Fin.isValue, hg1_eq] at hb1
      linarith
    have ha1 : -1 ≤ prim.angle 0 () 1 ∧ prim.angle 0 () 1 ≤ 1 := by
      simpa [erratum2BusNet] using hP.angle_bounds () 1
    have hobj_eq : lowerPrimalObj erratum2BusMarket prim = 10 * prim.dem 0 () 1 () := by
      simp [lowerPrimalObj_def, periodLowerPrimalObj_def, erratum2BusMarket]
    have ha1_eq : prim.angle 0 () 1 = -1 := by linarith
    have hd1_eq : prim.dem 0 () 1 () = 1 := by linarith
    have hf_eq : prim.flow 0 () 0 = 1 := by linarith
    have hpi1 : dual.pi 0 () 1 = 10 := by
      have hst : dual.pi 0 () 1 + dual.phiDMax 0 () 1 () - dual.phiDMin 0 () 1 () = 10 := by
        simpa [erratum2BusMarket] using hD.stat_dem () 1 ()
      have cmax : dual.phiDMax 0 () 1 () = 0 := by
        rcases mul_eq_zero.mp (hCS.2.2.1 0 () 1 ()) with h | h
        · exact h
        · simp only [erratum2BusMarket, Fin.isValue, hd1_eq] at h; norm_num at h
      have cmin : dual.phiDMin 0 () 1 () = 0 := by
        rcases mul_eq_zero.mp (hCS.2.2.2.1 0 () 1 ()) with h | h
        · exact h
        · simp only [erratum2BusMarket, Fin.isValue, hd1_eq] at h; norm_num at h
      linarith
    have hd0_eq : prim.dem 0 () 0 () = 0 := by
      have hb := hP.2.2.1 () 0 ()
      norm_num [erratum2BusMarket, Fin.isValue] at hb
      linarith
    have hbal0 : -prim.gen 0 () 0 () + prim.flow 0 () 0 = 0 := by
      have hb0 := hP.powerBalance () 0
      norm_num [erratum2BusNet, Fin.isValue, hd0_eq] at hb0
      linarith
    have hg0_eq : prim.gen 0 () 0 () = 1 := by linarith
    have hpi0 : dual.pi 0 () 0 = 0 := by
      have hst : -dual.pi 0 () 0 + dual.phiGMax 0 () 0 () - dual.phiGMin 0 () 0 () = 0 := by
        simpa [erratum2BusMarket] using hD.stat_gen () 0 ()
      have cmax : dual.phiGMax 0 () 0 () = 0 := by
        rcases mul_eq_zero.mp (hCS.1 0 () 0 ()) with h | h
        · exact h
        · simp only [erratum2BusMarket, Fin.isValue, hg0_eq] at h; norm_num at h
      have cmin : dual.phiGMin 0 () 0 () = 0 := by
        rcases mul_eq_zero.mp (hCS.2.1 0 () 0 ()) with h | h
        · exact h
        · simp only [erratum2BusMarket, Fin.isValue, hg0_eq] at h; norm_num at h
      linarith
    have hmu : dual.muMax 0 () 0 = 0 ∧ dual.muMin 0 () 0 = 0 := by
      refine ⟨?_, ?_⟩
      · rcases mul_eq_zero.mp (hCS.2.2.2.2.1 0 () 0) with h | h
        · exact h
        · simp only [lineCap_def, cumExpansion_def, erratum2BusNet,
            TransmissionNetwork.ofDirected_baseCap, hf_eq] at h
          norm_num at h
      · rcases mul_eq_zero.mp (hCS.2.2.2.2.2.1 0 () 0) with h | h
        · exact h
        · simp only [lineCap_def, cumExpansion_def, erratum2BusNet,
            TransmissionNetwork.ofDirected_baseCap, hf_eq] at h
          norm_num at h
    have hgam : dual.gamma 0 () 0 = 10 := by
      have hst : dual.pi 0 () 0 - dual.pi 0 () 1 + dual.gamma 0 () 0 +
          dual.muMax 0 () 0 - dual.muMin 0 () 0 = 0 := by
        simpa [erratum2BusNet, Fin.sum_univ_two] using hD.stat_flow () 0
      linarith [hmu.1, hmu.2]
    have hxi1 : dual.xiMax 0 () 1 - dual.xiMin 0 () 1 = -10 := by
      have hst : dual.gamma 0 () 0 + dual.xiMax 0 () 1 - dual.xiMin 0 () 1 = 0 := by
        simpa [erratum2BusNet] using hD.stat_angle_ne () (b := 1) (by decide)
      linarith
    have hxi0_nn : 0 ≤ dual.xiMax 0 () 0 + dual.xiMin 0 () 0 :=
      add_nonneg (hD.xiMax_nonneg () 0) (hD.xiMin_nonneg () 0)
    have hxi1_nn : 0 ≤ dual.xiMax 0 () 1 := hD.xiMax_nonneg () 1
    simp only [Fin.default_eq_zero, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, Fin.sum_univ_two, erratum2BusNet,
      TransmissionNetwork.ofDirected_maxAngle, ↓reduceIte] at hEq
    linarith

/-- **Erratum 3 counterexample (Section 2.1, Eq. `\eqref{eq:1}`)**: on the bilevel-feasible two-node
expansion model `twoNodeNet` / `twoNodeMarket` with `\Psi = 8760` (Section 4) and `\kappa = 1/2`,
the formal recurrence `\eqref{eq:upperd}` yields `\Phi_1 = 2190000`, whereas omitting `\Psi` (as
in the informal prose summary `\eqref{eq:1}`) yields `250 ≠ 2190000`. -/
theorem erratum_unscaled_incentive_summary_counterexample :
    ∃ (net : TransmissionNetwork (Fin 2) (Fin 1))
      (spec : ExpansionSpec (Fin 1) (Fin 1))
      (market : WholesaleMarket (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
        (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit))
      (upper : UpperDecision (Fin 2) (Fin 1) (Fin 1))
      (prim : LowerPrimal (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
        (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit))
      (dual : LowerDual (Fin 1) (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Fin 2)
        (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2) ↦ Unit)),
      spec.scaleFactor = 8760 ∧ upper.phi 0 = 0 ∧
      IsBilevelFeasible net spec market upper prim dual ∧
      upper.phi 1 ≠ spec.kappa *
        ((upper.surplusL 1 + upper.surplusG 1) - (upper.surplusL 0 + upper.surplusG 0)) := by
  let spec := twoNodeSpec (1 / 2) 8760
  let upper := twoNodeInvUpper (1 / 2) 8760
  refine ⟨twoNodeNet, spec, twoNodeMarket, upper, twoNodeInvPrimal, twoNodeInvDual,
    rfl, rfl, isBilevelFeasible_iff_isSingleLevelFeasible.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hU := (isBilevelFeasible_iff_isSingleLevelFeasible.mp
      (twoNodeInv_bilevelFeasible (1 / 2))).upperStructural
    rw [isUpperStructuralFeasible_iff] at hU ⊢
    rcases hU with ⟨h1, h2, h3, h4, _, h6⟩
    exact ⟨h1, h2, h3, h4, rfl, h6⟩
  · rw [isIncentiveFeasible_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · fin_cases t <;> simp [upper, twoNodeInvUpper, loadSurplusFormula_def, twoNodeInvPrimal,
        twoNodeInvDual, twoNodeMarket]
    · fin_cases t
      · simp [upper, twoNodeInvUpper, genSurplusFormula_def, twoNodeInvPrimal]
      · simp [upper, twoNodeInvUpper, genSurplusFormula_def, twoNodeInvPrimal, twoNodeInvDual,
          twoNodeMarket, Fin.sum_univ_two]
        norm_num
    · fin_cases t
      · simp at ht
      · simp [upper, twoNodeInvUpper, spec, twoNodeSpec]
        ring
  · have hP := (isBilevelFeasible_iff_isSingleLevelFeasible.mp
      (twoNodeInv_bilevelFeasible (1 / 2))).lowerPrimalFeasible
    intro t
    simpa [isPeriodLowerPrimalFeasible_iff, lineCap_def, cumExpansion_def, spec, twoNodeSpec,
      upper, twoNodeInvUpper] using hP.period t
  · exact (isBilevelFeasible_iff_isSingleLevelFeasible.mp
      (twoNodeInv_bilevelFeasible (1 / 2))).lowerDualFeasible
  · have hSD := (isBilevelFeasible_iff_isSingleLevelFeasible.mp
      (twoNodeInv_bilevelFeasible (1 / 2))).strongDuality
    simpa [isLowerStrongDuality_iff, lowerDualObj_def, periodLowerDualObj_def,
      lineCap_def, cumExpansion_def, spec, twoNodeSpec, upper, twoNodeInvUpper] using hSD
  · norm_num [upper, twoNodeInvUpper, spec, twoNodeSpec]

end ErrataCounterexamples

end Papers.arxiv_2401_03556
