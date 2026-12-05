module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Xia, Iacopo Savelli, and Thomas Morstyn, "An Incentive Regulation Approach for Balancing
Stakeholder Interests in Transmission Investment", arXiv:2401.03556 (submitted 2024-01-07),
https://arxiv.org/abs/2401.03556. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2401_03556.IncentiveMechanism
public import Papers.arxiv_2401_03556.LowerLevelDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilevel-to-MILP Reduction and Equivalence for Incentive Transmission Regulation

Exact equivalence between the bilevel incentive-regulated transmission expansion model, the
single-level KKT/strong-duality reformulation, and the final mixed-integer linear program (MILP) in
Section 3 and Sections 3.1--3.2 of
Yuxin Xia, Iacopo Savelli, and Thomas Morstyn, *"An Incentive Regulation Approach for Balancing
Stakeholder Interests in Transmission Merchant Investment"*
(`pscc2024_template_clean.tex`, arXiv:2401.03556).

## Main declarations

- **Bilevel and single-level equivalence (`\eqref{eq:4}`)**:
  `Papers.arxiv_2401_03556.isBilevelFeasible_iff_isSingleLevelFeasible`,
  `Papers.arxiv_2401_03556.isBilevelOptimal_iff_isSingleLevelOptimal`.
- **Bilinear price-quantity linearization (`\eqref{eq:linearise1a}`--`\eqref{eq:linearise1e}`,
  `\eqref{eq:finala}`, `\eqref{eq:finalb}`)**:
  `Papers.arxiv_2401_03556.pi_mul_gen_eq_of_isPeriodLowerDualFeasible`,
  `Papers.arxiv_2401_03556.pi_mul_dem_eq_of_isPeriodLowerDualFeasible`,
  `Papers.arxiv_2401_03556.pi_mul_gen_eq_linear_of_isLowerStrongDuality`,
  `Papers.arxiv_2401_03556.pi_mul_dem_eq_linear_of_isLowerStrongDuality`,
  `Papers.arxiv_2401_03556.periodMerchSurplus_eq_linear_of_isLowerStrongDuality`,
  `Papers.arxiv_2401_03556.transcoProfit_eq_milpObj_of_isLowerStrongDuality`,
  `Papers.arxiv_2401_03556.loadSurplusFormula_eq_dual_of_isLowerStrongDuality`,
  `Papers.arxiv_2401_03556.genSurplusFormula_eq_dual_of_isLowerStrongDuality`,
  `Papers.arxiv_2401_03556.loadSurplusFormula_add_genSurplusFormula_eq_milpSurplusSumRHS`.
- **Big-$M$ linearization (`\eqref{eq:linearise3a}`--`\eqref{eq:linearise3b}`,
  `\eqref{eq:finalf}`)**:
  `Papers.arxiv_2401_03556.bigMAuxOf`, `Papers.arxiv_2401_03556.bigMAuxOf_def`,
  `Papers.arxiv_2401_03556.bigMAuxOf_yMax`, `Papers.arxiv_2401_03556.bigMAuxOf_yMin`,
  `Papers.arxiv_2401_03556.IsBigMFeasible.yMax_eq_mul`,
  `Papers.arxiv_2401_03556.IsBigMFeasible.yMin_eq_mul`,
  `Papers.arxiv_2401_03556.IsBigMFeasible.muMax_le`,
  `Papers.arxiv_2401_03556.IsBigMFeasible.muMin_le`,
  `Papers.arxiv_2401_03556.isBigMFeasible_bigMAuxOf`,
  `Papers.arxiv_2401_03556.milpStrongDualityRHS_eq_lowerDualObj`.
- **MILP equivalence and H-R-G-V alignment (`\eqref{eq:finalsocp}`)**:
  `Papers.arxiv_2401_03556.surplusResetUpper`, `Papers.arxiv_2401_03556.surplusResetUpper_def`,
  `Papers.arxiv_2401_03556.surplusResetUpper_u`, `Papers.arxiv_2401_03556.surplusResetUpper_bF`,
  `Papers.arxiv_2401_03556.surplusResetUpper_phi`,
  `Papers.arxiv_2401_03556.surplusResetUpper_surplusL`,
  `Papers.arxiv_2401_03556.surplusResetUpper_surplusG`,
  `Papers.arxiv_2401_03556.cumExpansion_surplusResetUpper`,
  `Papers.arxiv_2401_03556.lineCap_surplusResetUpper`,
  `Papers.arxiv_2401_03556.expansionCost_surplusResetUpper`,
  `Papers.arxiv_2401_03556.transcoProfit_surplusResetUpper`,
  `Papers.arxiv_2401_03556.isSingleLevelFeasible_surplusResetUpper_of_isMILPFeasible`,
  `Papers.arxiv_2401_03556.isBilevelFeasible_surplusResetUpper_of_isMILPFeasible`,
  `Papers.arxiv_2401_03556.isMILPFeasible_bigMAuxOf_of_isSingleLevelFeasible`,
  `Papers.arxiv_2401_03556.isMILPFeasible_bigMAuxOf_of_isBilevelFeasible`,
  `Papers.arxiv_2401_03556.isMILPOptimal_bigMAuxOf_of_isSingleLevelOptimal`,
  `Papers.arxiv_2401_03556.isMILPOptimal_bigMAuxOf_of_isBilevelOptimal`,
  `Papers.arxiv_2401_03556.isSingleLevelOptimal_surplusResetUpper_of_isMILPOptimal`,
  `Papers.arxiv_2401_03556.isBilevelOptimal_surplusResetUpper_of_isMILPOptimal`,
  `Papers.arxiv_2401_03556.isBilevelOptimal_surplusResetUpper_of_isMILPOptimal_of_forall_bound`,
  `Papers.arxiv_2401_03556.exists_isMILPOptimal_iff_exists_isBilevelOptimal_of_forall_bound`,
  `Papers.arxiv_2401_03556.hrgv_kappa_one_milpOptimal_implies_socialWelfareOptimal`.

## Source correspondence

- `pscc2024_template_clean.tex`:
  - Section 3 (`\label{section3}`, `\eqref{eq:4}` / `\eqref{eq:4a}`--`\eqref{eq:4d}`): single-level
    reformulation and unconditional equivalence with the bilevel problem.
  - Section 3.1 (`\label{section3c}`, `\eqref{eq:linearise1a}`--`\eqref{eq:linearise1e}`,
    `\eqref{eq:linearise3a}`--`\eqref{eq:linearise3b}`): KKT/complementarity elimination of
    price-quantity products and Big-$M$ linearization of binary-dual products.
  - Section 3.2 (`\label{section3d}`, `\eqref{eq:finalsocp}` / `\eqref{eq:finala}`--
    `\eqref{finalsocph}`): final MILP objective, aggregated surplus equation, strong duality
    identity, equivalence with single-level and bilevel problems, and H-R-G-V alignment at
    `\kappa = 1`.

## Formalization Notes

See `Papers/arxiv_2401_03556/Defs.lean` (`Source discrepancies` items 1--2) for the repaired
lower-level
dual stationarity equations and the restored indices in `\eqref{eq:finalb}` and `\eqref{eq:finalf}`.
Note also two formalization subtleties in Section 3.2:
1. Equation `\eqref{eq:finalb}` constrains only the sum `S_t^L + S_t^G` rather than `S_t^L` and
   `S_t^G` separately, so recovering an `IsIncentiveFeasible` upper decision from an MILP solution
   uses `surplusResetUpper` (resetting `surplusL` and `surplusG` to `loadSurplusFormula` and
   `genSurplusFormula` while preserving their sum, `transcoProfit`, and `socialWelfare`).
2. Equivalence of optimal MILP and bilevel solutions holds provided `M` dominates the dual
   line-capacity multipliers `muMax, muMin` of an optimal (or dominating) feasible solution, whereas
   H-R-G-V social-welfare alignment of any MILP-optimal solution at `\kappa = 1` holds
   unconditionally for every `M : ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03556

/-! ### 1. Bilevel to single-level equivalence -/

section BilevelSingleLevel
variable {T : ℕ} [NeZero T] {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

/-- Unconditional equivalence between bilevel feasibility and single-level KKT/strong-duality
feasibility. -/
theorem isBilevelFeasible_iff_isSingleLevelFeasible
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
    {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD} :
    IsBilevelFeasible net spec market upper prim dual ↔
      IsSingleLevelFeasible net spec market upper prim dual := by
  rw [isBilevelFeasible_iff, isSingleLevelFeasible_iff]
  constructor
  · rintro ⟨hU, hI, hPopt, hDopt⟩
    refine ⟨hU, hI, hPopt.feasible, hDopt.feasible, ?_⟩
    obtain ⟨dual', hDopt', hSD'⟩ := exists_isLowerDualOptimal_of_isLowerPrimalOptimal hPopt
    rw [isLowerStrongDuality_iff] at hSD' ⊢
    have hEq : lowerDualObj net spec market upper dual' =
        lowerDualObj net spec market upper dual :=
      le_antisymm (hDopt'.le hDopt.feasible) (hDopt.le hDopt'.feasible)
    exact hSD'.trans hEq
  · rintro ⟨hU, hI, hP, hD, hSD⟩
    exact ⟨hU, hI, isLowerPrimalOptimal_of_isLowerStrongDuality hP hD hSD,
      isLowerDualOptimal_of_isLowerStrongDuality hP hD hSD⟩

/-- Unconditional equivalence between optimistic bilevel optimality and single-level
KKT/strong-duality optimality. -/
theorem isBilevelOptimal_iff_isSingleLevelOptimal
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
    {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD} :
    IsBilevelOptimal net spec market upper prim dual ↔
      IsSingleLevelOptimal net spec market upper prim dual := by
  rw [isBilevelOptimal_iff, isSingleLevelOptimal_iff]
  simp only [isBilevelFeasible_iff_isSingleLevelFeasible]

end BilevelSingleLevel

/-! ### 2. Bilinear price-quantity linearization -/

section BilinearLinearization

section DualStationarityLinearization
variable {T : ℕ} {S B L : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype B] [Fintype L]
  {net : TransmissionNetwork B L} {market : WholesaleMarket ΩG ΩD}
  {dual : LowerDual L ΩG ΩD} {t : Fin T}

/-- Elimination of `dual.pi t s b` in `dual.pi * prim.gen` via generator dual stationarity under
periodwise lower-level dual feasibility. -/
theorem pi_mul_gen_eq_of_isPeriodLowerDualFeasible
    (hD : IsPeriodLowerDualFeasible net market dual t)
    (prim : LowerPrimal L ΩG ΩD) (s : S) (b : B) (k : ΩG t s b) :
    dual.pi t s b * prim.gen t s b k =
      (market.genCost t s b k + dual.phiGMax t s b k - dual.phiGMin t s b k) *
        prim.gen t s b k := by
  rw [show dual.pi t s b = market.genCost t s b k + dual.phiGMax t s b k -
    dual.phiGMin t s b k by linarith [hD.stat_gen s b k]]

/-- Elimination of `dual.pi t s b` in `dual.pi * prim.dem` via demand dual stationarity under
periodwise lower-level dual feasibility. -/
theorem pi_mul_dem_eq_of_isPeriodLowerDualFeasible
    (hD : IsPeriodLowerDualFeasible net market dual t)
    (prim : LowerPrimal L ΩG ΩD) (s : S) (b : B) (k : ΩD t s b) :
    dual.pi t s b * prim.dem t s b k =
      (market.demBid t s b k - dual.phiDMax t s b k + dual.phiDMin t s b k) *
        prim.dem t s b k := by
  rw [show dual.pi t s b = market.demBid t s b k - dual.phiDMax t s b k +
    dual.phiDMin t s b k by linarith [hD.stat_dem s b k]]

end DualStationarityLinearization

section StrongDualityLinearization
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
  {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
  {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
  {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}

/-- Exact linearization of `dual.pi t s b * prim.gen t s b k` under lower-level primal feasibility,
dual feasibility, and strong duality. -/
theorem pi_mul_gen_eq_linear_of_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual)
    (t : Fin T) (s : S) (b : B) (k : ΩG t s b) :
    dual.pi t s b * prim.gen t s b k =
      market.genCost t s b k * prim.gen t s b k +
        dual.phiGMax t s b k * market.genMax t s b k -
        dual.phiGMin t s b k * market.genMin t s b k := by
  have hstat := pi_mul_gen_eq_of_isPeriodLowerDualFeasible (hD.period t) prim s b k
  obtain ⟨hGMax, hGMin, _⟩ := complementary_slackness_mul_eq_of_isLowerStrongDuality hP hD hSD
  linarith [hstat, hGMax t s b k, hGMin t s b k]

/-- Exact linearization of `dual.pi t s b * prim.dem t s b k` under lower-level primal feasibility,
dual feasibility, and strong duality. -/
theorem pi_mul_dem_eq_linear_of_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual)
    (t : Fin T) (s : S) (b : B) (k : ΩD t s b) :
    dual.pi t s b * prim.dem t s b k =
      market.demBid t s b k * prim.dem t s b k -
        dual.phiDMax t s b k * market.demMax t s b k +
        dual.phiDMin t s b k * market.demMin t s b k := by
  have hstat := pi_mul_dem_eq_of_isPeriodLowerDualFeasible (hD.period t) prim s b k
  obtain ⟨_, _, hDMax, hDMin⟩ := complementary_slackness_mul_eq_of_isLowerStrongDuality hP hD hSD
  linarith [hstat, hDMax t s b k, hDMin t s b k]

/-- Linearized expression for single-period merchandising surplus `periodMerchSurplus` under
lower-level primal feasibility, dual feasibility, and strong duality. -/
theorem periodMerchSurplus_eq_linear_of_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual)
    (t : Fin T) :
    periodMerchSurplus spec prim dual t =
      spec.scaleFactor *
        ((∑ s : S, ∑ b : B, ∑ k : ΩD t s b,
            (market.demBid t s b k * prim.dem t s b k -
              dual.phiDMax t s b k * market.demMax t s b k +
              dual.phiDMin t s b k * market.demMin t s b k)) -
          (∑ s : S, ∑ b : B, ∑ k : ΩG t s b,
            (market.genCost t s b k * prim.gen t s b k +
              dual.phiGMax t s b k * market.genMax t s b k -
              dual.phiGMin t s b k * market.genMin t s b k))) := by
  rw [periodMerchSurplus_def]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun k _ ↦ pi_mul_dem_eq_linear_of_isLowerStrongDuality hP hD hSD t s b k
  · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun k _ ↦ pi_mul_gen_eq_linear_of_isLowerStrongDuality hP hD hSD t s b k

/-- Under lower-level primal feasibility, dual feasibility, and strong duality, `transcoProfit`
coincides with the linearized MILP objective `milpObj`. -/
theorem transcoProfit_eq_milpObj_of_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual) :
    transcoProfit spec upper prim dual = milpObj spec market upper prim dual := by
  rw [transcoProfit_def, milpObj_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [periodMerchSurplus_eq_linear_of_isLowerStrongDuality hP hD hSD t]
  ring

/-- Dual expression for period-`t` load surplus `loadSurplusFormula` under lower-level primal
feasibility, dual feasibility, and strong duality. -/
theorem loadSurplusFormula_eq_dual_of_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual)
    (t : Fin T) :
    loadSurplusFormula market prim dual t =
      ∑ s : S, ∑ b : B, ∑ k : ΩD t s b,
        (dual.phiDMax t s b k * market.demMax t s b k -
          dual.phiDMin t s b k * market.demMin t s b k) := by
  rw [loadSurplusFormula_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have hdem := pi_mul_dem_eq_linear_of_isLowerStrongDuality hP hD hSD t s b k
  linarith

/-- Dual expression for period-`t` generator surplus `genSurplusFormula` under lower-level primal
feasibility, dual feasibility, and strong duality. -/
theorem genSurplusFormula_eq_dual_of_isLowerStrongDuality
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual)
    (t : Fin T) :
    genSurplusFormula market prim dual t =
      ∑ s : S, ∑ b : B, ∑ k : ΩG t s b,
        (dual.phiGMax t s b k * market.genMax t s b k -
          dual.phiGMin t s b k * market.genMin t s b k) := by
  rw [genSurplusFormula_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have hgen := pi_mul_gen_eq_linear_of_isLowerStrongDuality hP hD hSD t s b k
  linarith

/-- Under lower-level primal feasibility, dual feasibility, and strong duality, the sum of load and
generator surpluses in period `t` equals `milpSurplusSumRHS market dual t`. -/
theorem loadSurplusFormula_add_genSurplusFormula_eq_milpSurplusSumRHS
    (hP : IsLowerPrimalFeasible net spec market upper prim)
    (hD : IsLowerDualFeasible net market dual)
    (hSD : IsLowerStrongDuality net spec market upper prim dual)
    (t : Fin T) :
    loadSurplusFormula market prim dual t + genSurplusFormula market prim dual t =
      milpSurplusSumRHS market dual t := by
  rw [loadSurplusFormula_eq_dual_of_isLowerStrongDuality hP hD hSD t,
    genSurplusFormula_eq_dual_of_isLowerStrongDuality hP hD hSD t, milpSurplusSumRHS_def]
  simp only [← Finset.sum_add_distrib]

end StrongDualityLinearization

end BilinearLinearization

/-! ### 3. Big-$M$ linearization -/

section BigMLinearization

section BigMAuxDef
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}

/-- Canonical Big-$M$ auxiliary variables constructed from `upper.bF` and `dual.muMax`,
`dual.muMin`: `yMax tHat t s l j := upper.bF tHat l j * dual.muMax t s l` and
`yMin tHat t s l j := upper.bF tHat l j * dual.muMin t s l`. -/
def bigMAuxOf (upper : UpperDecision (Fin T) L J) (dual : LowerDual L ΩG ΩD) :
    BigMAux (Fin T) S L J where
  yMax tHat t s l j := upper.bF tHat l j * dual.muMax t s l
  yMin tHat t s l j := upper.bF tHat l j * dual.muMin t s l

section BigMAuxLemmas
variable (upper : UpperDecision (Fin T) L J) (dual : LowerDual L ΩG ΩD)
lemma bigMAuxOf_def :
    bigMAuxOf upper dual =
      ⟨fun tHat t s l j ↦ upper.bF tHat l j * dual.muMax t s l,
       fun tHat t s l j ↦ upper.bF tHat l j * dual.muMin t s l⟩ := rfl
@[simp, grind =] lemma bigMAuxOf_yMax (tHat t : Fin T) (s : S) (l : L) (j : J) :
    (bigMAuxOf upper dual).yMax tHat t s l j = upper.bF tHat l j * dual.muMax t s l := rfl
@[simp, grind =] lemma bigMAuxOf_yMin (tHat t : Fin T) (s : S) (l : L) (j : J) :
    (bigMAuxOf upper dual).yMin tHat t s l j = upper.bF tHat l j * dual.muMin t s l := rfl
end BigMAuxLemmas

/-- Under `[Nonempty J]`, any `IsBigMFeasible M` solution forces `dual.muMax t s l ≤ M`. -/
theorem IsBigMFeasible.muMax_le [Nonempty J]
    {M : ℝ} {upper : UpperDecision (Fin T) L J}
    {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}
    (hBM : IsBigMFeasible M upper dual aux) (t : Fin T) (s : S) (l : L) :
    dual.muMax t s l ≤ M := by
  obtain ⟨j⟩ := ‹Nonempty J›
  linarith [hBM.yMax_le (tHat := t) (t := t) le_rfl s l j,
    hBM.muMax_sub_yMax_le (tHat := t) (t := t) le_rfl s l j]

/-- Under `[Nonempty J]`, any `IsBigMFeasible M` solution forces `dual.muMin t s l ≤ M`. -/
theorem IsBigMFeasible.muMin_le [Nonempty J]
    {M : ℝ} {upper : UpperDecision (Fin T) L J}
    {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}
    (hBM : IsBigMFeasible M upper dual aux) (t : Fin T) (s : S) (l : L) :
    dual.muMin t s l ≤ M := by
  obtain ⟨j⟩ := ‹Nonempty J›
  linarith [hBM.yMin_le (tHat := t) (t := t) le_rfl s l j,
    hBM.muMin_sub_yMin_le (tHat := t) (t := t) le_rfl s l j]

end BigMAuxDef

section BigMExactness
variable {T : ℕ} [NeZero T] {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  {M : ℝ} {upper : UpperDecision (Fin T) L J}
  {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}

/-- Unconditional Big-$M$ exactness for `yMax`: under `IsUpperStructuralFeasible upper` and
`IsBigMFeasible M upper dual aux`, `aux.yMax tHat t s l j = upper.bF tHat l j * dual.muMax t s l`
for all `tHat ≤ t`, with no hypothesis on `M`. -/
theorem IsBigMFeasible.yMax_eq_mul [Fintype J]
    (hBM : IsBigMFeasible M upper dual aux) (hU : IsUpperStructuralFeasible upper)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    aux.yMax tHat t s l j = upper.bF tHat l j * dual.muMax t s l := by
  rcases hU.isBinary_bF tHat l j with hb | hb
  · have h0 := hBM.yMax_nonneg ht s l j; have h1 := hBM.yMax_le ht s l j
    rw [hb] at h1 ⊢; linarith
  · have h0 := hBM.muMax_sub_yMax_nonneg ht s l j; have h1 := hBM.muMax_sub_yMax_le ht s l j
    rw [hb] at h1 ⊢; linarith

/-- Unconditional Big-$M$ exactness for `yMin`: under `IsUpperStructuralFeasible upper` and
`IsBigMFeasible M upper dual aux`, `aux.yMin tHat t s l j = upper.bF tHat l j * dual.muMin t s l`
for all `tHat ≤ t`, with no hypothesis on `M`. -/
theorem IsBigMFeasible.yMin_eq_mul [Fintype J]
    (hBM : IsBigMFeasible M upper dual aux) (hU : IsUpperStructuralFeasible upper)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    aux.yMin tHat t s l j = upper.bF tHat l j * dual.muMin t s l := by
  rcases hU.isBinary_bF tHat l j with hb | hb
  · have h0 := hBM.yMin_nonneg ht s l j; have h1 := hBM.yMin_le ht s l j
    rw [hb] at h1 ⊢; linarith
  · have h0 := hBM.muMin_sub_yMin_nonneg ht s l j; have h1 := hBM.muMin_sub_yMin_le ht s l j
    rw [hb] at h1 ⊢; linarith

/-- Whenever `upper` is structurally feasible, `dual` is lower dual feasible, and `M` bounds
`dual.muMax` and `dual.muMin` pointwise, `bigMAuxOf upper dual` satisfies `IsBigMFeasible`. -/
theorem isBigMFeasible_bigMAuxOf [Fintype B] [Fintype L] [Fintype J]
    {net : TransmissionNetwork B L} {market : WholesaleMarket ΩG ΩD}
    (hU : IsUpperStructuralFeasible upper) (hD : IsLowerDualFeasible net market dual)
    (hM : ∀ t : Fin T, ∀ s : S, ∀ l : L, dual.muMax t s l ≤ M ∧ dual.muMin t s l ≤ M) :
    IsBigMFeasible M upper dual (bigMAuxOf upper dual) := by
  rw [isBigMFeasible_iff]
  intro tHat t _ s l j
  simp only [bigMAuxOf_yMax, bigMAuxOf_yMin]
  have hmax_nn := (hD.period t).muMax_nonneg s l
  have hmin_nn := (hD.period t).muMin_nonneg s l
  obtain ⟨hmax_le, hmin_le⟩ := hM t s l
  rcases hU.isBinary_bF tHat l j with hb | hb <;> rw [hb] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Under `IsUpperStructuralFeasible upper` and `IsBigMFeasible M upper dual aux`, the linearized
MILP dual right-hand side `milpStrongDualityRHS` equals `lowerDualObj`. -/
theorem milpStrongDualityRHS_eq_lowerDualObj
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD}
    (hU : IsUpperStructuralFeasible upper) (hBM : IsBigMFeasible M upper dual aux) :
    milpStrongDualityRHS net spec market dual aux =
      lowerDualObj net spec market upper dual := by
  classical
  rw [milpStrongDualityRHS_def, lowerDualObj_def]
  have hsplit : ∀ t : Fin T,
      periodLowerDualObj net spec market upper dual t =
        (∑ s : S,
          ((∑ b : B, ∑ k : ΩG t s b,
              (dual.phiGMax t s b k * market.genMax t s b k -
                dual.phiGMin t s b k * market.genMin t s b k)) +
            (∑ b : B, ∑ k : ΩD t s b,
              (dual.phiDMax t s b k * market.demMax t s b k -
                dual.phiDMin t s b k * market.demMin t s b k)) +
            (∑ l : L, net.baseCap l * (dual.muMax t s l + dual.muMin t s l)) +
            (∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b)))) +
          ∑ s : S, ∑ l : L,
            cumExpansion spec upper t l * (dual.muMax t s l + dual.muMin t s l) := by
    intro t
    rw [periodLowerDualObj_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hline : ∑ l : L, lineCap net spec upper t l * (dual.muMax t s l + dual.muMin t s l) =
        (∑ l : L, net.baseCap l * (dual.muMax t s l + dual.muMin t s l)) +
          ∑ l : L, cumExpansion spec upper t l * (dual.muMax t s l + dual.muMin t s l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [lineCap_def, add_mul]
    rw [hline]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : 0 < t.val
  · simp only [ht, ↓reduceIte]
    have hterm : ∀ s : S, ∀ l : L,
        cumExpansion spec upper t l * (dual.muMax t s l + dual.muMin t s l) =
          ∑ tHat : Fin T with tHat ≤ t, ∑ j : J,
            spec.lumpyCap l j * (aux.yMax tHat t s l j + aux.yMin tHat t s l j) := by
      intro s l
      rw [hU.cumExpansion_eq_sum_le spec t l, Finset.sum_mul]
      refine Finset.sum_congr rfl fun tHat htHat ↦ ?_
      have hle : tHat ≤ t := (Finset.mem_filter.mp htHat).2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hBM.yMax_eq_mul hU hle s l j, hBM.yMin_eq_mul hU hle s l j]
      ring
    symm
    simp_rw [hterm]
    calc ∑ s : S, ∑ l : L, ∑ tHat : Fin T with tHat ≤ t, ∑ j : J,
          spec.lumpyCap l j * (aux.yMax tHat t s l j + aux.yMin tHat t s l j)
        = ∑ s : S, ∑ tHat : Fin T with tHat ≤ t, ∑ l : L, ∑ j : J,
            spec.lumpyCap l j * (aux.yMax tHat t s l j + aux.yMin tHat t s l j) :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = ∑ tHat : Fin T with tHat ≤ t, ∑ s : S, ∑ l : L, ∑ j : J,
            spec.lumpyCap l j * (aux.yMax tHat t s l j + aux.yMin tHat t s l j) :=
          Finset.sum_comm
  · have ht0 : t = 0 := Fin.ext (Nat.eq_zero_of_not_pos ht)
    simp only [ht, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [ht0, cumExpansion_zero, zero_mul]

end BigMExactness

end BigMLinearization

/-! ### 4. MILP equivalence and H-R-G-V alignment at `\kappa = 1` -/

section MILPEquivalence

section SurplusResetUpper
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

/-- Reset an upper-level decision's surplus fields `surplusL` and `surplusG` to the exact load and
generator surplus formulas `loadSurplusFormula` and `genSurplusFormula`, leaving `u`, `bF`, and
`phi` unchanged. -/
def surplusResetUpper (market : WholesaleMarket ΩG ΩD)
    (upper : UpperDecision (Fin T) L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) : UpperDecision (Fin T) L J where
  u := upper.u
  bF := upper.bF
  phi := upper.phi
  surplusL := loadSurplusFormula market prim dual
  surplusG := genSurplusFormula market prim dual

section SurplusResetUpperAPI
variable (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
  (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD)
lemma surplusResetUpper_def :
    surplusResetUpper market upper prim dual =
      ⟨upper.u, upper.bF, upper.phi,
        loadSurplusFormula market prim dual, genSurplusFormula market prim dual⟩ := rfl
@[simp, grind =] lemma surplusResetUpper_u :
    (surplusResetUpper market upper prim dual).u = upper.u := rfl
@[simp, grind =] lemma surplusResetUpper_bF :
    (surplusResetUpper market upper prim dual).bF = upper.bF := rfl
@[simp, grind =] lemma surplusResetUpper_phi :
    (surplusResetUpper market upper prim dual).phi = upper.phi := rfl
@[simp, grind =] lemma surplusResetUpper_surplusL :
    (surplusResetUpper market upper prim dual).surplusL =
      loadSurplusFormula market prim dual := rfl
@[simp, grind =] lemma surplusResetUpper_surplusG :
    (surplusResetUpper market upper prim dual).surplusG =
      genSurplusFormula market prim dual := rfl
end SurplusResetUpperAPI

@[simp, grind =] lemma cumExpansion_surplusResetUpper [Fintype J]
    (spec : ExpansionSpec L J) (market : WholesaleMarket ΩG ΩD)
    (upper : UpperDecision (Fin T) L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) (l : L) :
    cumExpansion spec (surplusResetUpper market upper prim dual) t l =
      cumExpansion spec upper t l := by simp [cumExpansion_def]
@[simp, grind =] lemma lineCap_surplusResetUpper [Fintype J]
    (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) (t : Fin T) (l : L) :
    lineCap net spec (surplusResetUpper market upper prim dual) t l =
      lineCap net spec upper t l := by simp [lineCap_def]
@[simp, grind =] lemma expansionCost_surplusResetUpper [Fintype L] [Fintype J]
    (spec : ExpansionSpec L J) (market : WholesaleMarket ΩG ΩD)
    (upper : UpperDecision (Fin T) L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    expansionCost spec (surplusResetUpper market upper prim dual) t =
      expansionCost spec upper t := by simp [expansionCost_def]
@[simp, grind =] lemma transcoProfit_surplusResetUpper [Fintype L] [Fintype J]
    (spec : ExpansionSpec L J) (market : WholesaleMarket ΩG ΩD)
    (upper : UpperDecision (Fin T) L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) :
    transcoProfit spec (surplusResetUpper market upper prim dual) prim dual =
      transcoProfit spec upper prim dual := by simp [transcoProfit_def]

end SurplusResetUpper

section Equivalence
variable {T : ℕ} [NeZero T] {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

private lemma isMILPFeasible_of_isSingleLevelFeasible_of_isBigMFeasible
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}
    (hSL : IsSingleLevelFeasible net spec market upper prim dual)
    (hBM : IsBigMFeasible M upper dual aux) :
    IsMILPFeasible net spec market M upper prim dual aux := by
  rw [isMILPFeasible_iff]
  refine ⟨hSL.upperStructural, fun t ↦ ?_, fun t ht ↦ hSL.incentive.phi_step ht,
    hSL.lowerPrimalFeasible, hSL.lowerDualFeasible, ?_, hBM⟩
  · rw [hSL.incentive.surplusL_eq t, hSL.incentive.surplusG_eq t]
    exact loadSurplusFormula_add_genSurplusFormula_eq_milpSurplusSumRHS
      hSL.lowerPrimalFeasible hSL.lowerDualFeasible hSL.strongDuality t
  · have hSD := hSL.strongDuality
    rw [isLowerStrongDuality_iff] at hSD
    rw [hSD, milpStrongDualityRHS_eq_lowerDualObj hSL.upperStructural hBM]

/-- Every MILP-feasible quadruple `(upper, prim, dual, aux)` maps via `surplusResetUpper` to a
single-level feasible solution attaining equal objective `transcoProfit = milpObj`. -/
theorem isSingleLevelFeasible_surplusResetUpper_of_isMILPFeasible
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}
    (hM : IsMILPFeasible net spec market M upper prim dual aux) :
    IsSingleLevelFeasible net spec market
        (surplusResetUpper market upper prim dual) prim dual ∧
      transcoProfit spec (surplusResetUpper market upper prim dual) prim dual =
        milpObj spec market upper prim dual := by
  let u' := surplusResetUpper market upper prim dual
  have hU' : IsUpperStructuralFeasible u' := by
    rw [isUpperStructuralFeasible_iff]; simpa [u'] using hM.upperStructural
  have hP' : IsLowerPrimalFeasible net spec market u' prim := fun t ↦ by
    simpa [isPeriodLowerPrimalFeasible_iff, u'] using hM.lowerPrimalFeasible.period t
  have hD : IsLowerDualFeasible net market dual := hM.lowerDualFeasible
  have hSD : IsLowerStrongDuality net spec market upper prim dual := by
    rw [isLowerStrongDuality_iff, hM.strongDuality,
      milpStrongDualityRHS_eq_lowerDualObj hM.upperStructural hM.bigM]
  have hSD' : IsLowerStrongDuality net spec market u' prim dual := by
    rw [isLowerStrongDuality_iff,
      show lowerDualObj net spec market u' dual = lowerDualObj net spec market upper dual by
        simp [u', lowerDualObj_def, periodLowerDualObj_def]]
    exact hSD
  have hI' : IsIncentiveFeasible spec market u' prim dual := by
    rw [isIncentiveFeasible_iff]
    refine ⟨fun t ↦ rfl, fun t ↦ rfl, fun t ht ↦ ?_⟩
    have hsum : ∀ s : Fin T,
        u'.surplusL s + u'.surplusG s = upper.surplusL s + upper.surplusG s := fun s ↦ by
      simp only [u', surplusResetUpper_surplusL, surplusResetUpper_surplusG]
      rw [loadSurplusFormula_add_genSurplusFormula_eq_milpSurplusSumRHS
        hM.lowerPrimalFeasible hD hSD s, hM.surplusSum s]
    let tPrev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩
    have hstep := hM.phi_step ht
    have ht_sum := hsum t
    have hp_sum := hsum tPrev
    have hrhs : upper.surplusL t - upper.surplusL tPrev +
        upper.surplusG t - upper.surplusG tPrev =
        u'.surplusL t - u'.surplusL tPrev + u'.surplusG t - u'.surplusG tPrev := by
      linarith
    simp only [u', surplusResetUpper_phi, surplusResetUpper_surplusL,
      surplusResetUpper_surplusG] at hstep hrhs ⊢
    rw [hstep, hrhs]
  have hSL : IsSingleLevelFeasible net spec market u' prim dual :=
    isSingleLevelFeasible_iff.mpr ⟨hU', hI', hP', hD, hSD'⟩
  have hobj : transcoProfit spec u' prim dual = milpObj spec market upper prim dual := by
    rw [transcoProfit_surplusResetUpper]
    exact transcoProfit_eq_milpObj_of_isLowerStrongDuality hM.lowerPrimalFeasible hD hSD
  exact ⟨hSL, hobj⟩

/-- Every MILP-feasible quadruple `(upper, prim, dual, aux)` maps via `surplusResetUpper` to a
bilevel-feasible triple attaining equal objective `transcoProfit = milpObj`. -/
theorem isBilevelFeasible_surplusResetUpper_of_isMILPFeasible
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}
    (hM : IsMILPFeasible net spec market M upper prim dual aux) :
    IsBilevelFeasible net spec market
        (surplusResetUpper market upper prim dual) prim dual ∧
      transcoProfit spec (surplusResetUpper market upper prim dual) prim dual =
        milpObj spec market upper prim dual := by
  obtain ⟨hSL, hobj⟩ := isSingleLevelFeasible_surplusResetUpper_of_isMILPFeasible hM
  exact ⟨isBilevelFeasible_iff_isSingleLevelFeasible.mpr hSL, hobj⟩

/-- Under a pointwise Big-$M$ bound on `dual.muMax` and `dual.muMin`, every single-level feasible
triple lifts via `bigMAuxOf` to an MILP-feasible quadruple with `milpObj = transcoProfit`. -/
theorem isMILPFeasible_bigMAuxOf_of_isSingleLevelFeasible
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD}
    (hSL : IsSingleLevelFeasible net spec market upper prim dual)
    (hM : ∀ t : Fin T, ∀ s : S, ∀ l : L, dual.muMax t s l ≤ M ∧ dual.muMin t s l ≤ M) :
    IsMILPFeasible net spec market M upper prim dual (bigMAuxOf upper dual) ∧
      milpObj spec market upper prim dual = transcoProfit spec upper prim dual :=
  ⟨isMILPFeasible_of_isSingleLevelFeasible_of_isBigMFeasible hSL
      (isBigMFeasible_bigMAuxOf hSL.upperStructural hSL.lowerDualFeasible hM),
    (transcoProfit_eq_milpObj_of_isLowerStrongDuality
      hSL.lowerPrimalFeasible hSL.lowerDualFeasible hSL.strongDuality).symm⟩

/-- Under a pointwise Big-$M$ bound on `dual.muMax` and `dual.muMin`, every bilevel-feasible
triple lifts via `bigMAuxOf` to an MILP-feasible quadruple with `milpObj = transcoProfit`. -/
theorem isMILPFeasible_bigMAuxOf_of_isBilevelFeasible
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD}
    (hBL : IsBilevelFeasible net spec market upper prim dual)
    (hM : ∀ t : Fin T, ∀ s : S, ∀ l : L, dual.muMax t s l ≤ M ∧ dual.muMin t s l ≤ M) :
    IsMILPFeasible net spec market M upper prim dual (bigMAuxOf upper dual) ∧
      milpObj spec market upper prim dual = transcoProfit spec upper prim dual :=
  isMILPFeasible_bigMAuxOf_of_isSingleLevelFeasible
    (isBilevelFeasible_iff_isSingleLevelFeasible.mp hBL) hM

/-- Under a pointwise Big-$M$ bound on `dual.muMax` and `dual.muMin`, every single-level optimal
solution yields an MILP-optimal solution via `bigMAuxOf`. -/
theorem isMILPOptimal_bigMAuxOf_of_isSingleLevelOptimal
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD}
    (hopt : IsSingleLevelOptimal net spec market upper prim dual)
    (hM : ∀ t : Fin T, ∀ s : S, ∀ l : L, dual.muMax t s l ≤ M ∧ dual.muMin t s l ≤ M) :
    IsMILPOptimal net spec market M upper prim dual (bigMAuxOf upper dual) := by
  obtain ⟨hfeasM, heq⟩ := isMILPFeasible_bigMAuxOf_of_isSingleLevelFeasible hopt.feasible hM
  refine isMILPOptimal_iff.mpr ⟨hfeasM, fun upper' prim' dual' aux' hM' ↦ ?_⟩
  obtain ⟨hSL', heq'⟩ := isSingleLevelFeasible_surplusResetUpper_of_isMILPFeasible hM'
  have hle := hopt.le hSL'
  linarith

/-- Under a pointwise Big-$M$ bound on `dual.muMax` and `dual.muMin`, every bilevel-optimal
solution yields an MILP-optimal solution via `bigMAuxOf`. -/
theorem isMILPOptimal_bigMAuxOf_of_isBilevelOptimal
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD}
    (hopt : IsBilevelOptimal net spec market upper prim dual)
    (hM : ∀ t : Fin T, ∀ s : S, ∀ l : L, dual.muMax t s l ≤ M ∧ dual.muMin t s l ≤ M) :
    IsMILPOptimal net spec market M upper prim dual (bigMAuxOf upper dual) :=
  isMILPOptimal_bigMAuxOf_of_isSingleLevelOptimal
    (isBilevelOptimal_iff_isSingleLevelOptimal.mp hopt) hM

/-- If every bilevel-feasible triple is dominated in `transcoProfit` by a bilevel-feasible triple
whose dual multipliers `muMax, muMin` are bounded above by `M`, then every MILP-optimal quadruple
projects via `surplusResetUpper` to a single-level optimal solution. -/
theorem isSingleLevelOptimal_surplusResetUpper_of_isMILPOptimal
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}
    (hopt : IsMILPOptimal net spec market M upper prim dual aux)
    (hbound : ∀ u' p' d', IsBilevelFeasible net spec market u' p' d' →
      ∃ u'' p'' d'', IsBilevelFeasible net spec market u'' p'' d'' ∧
        (∀ t : Fin T, ∀ s : S, ∀ l : L, d''.muMax t s l ≤ M ∧ d''.muMin t s l ≤ M) ∧
        transcoProfit spec u' p' d' ≤ transcoProfit spec u'' p'' d'') :
    IsSingleLevelOptimal net spec market
      (surplusResetUpper market upper prim dual) prim dual := by
  obtain ⟨hSL, heq⟩ := isSingleLevelFeasible_surplusResetUpper_of_isMILPFeasible hopt.feasible
  refine isSingleLevelOptimal_iff.mpr ⟨hSL, fun u' p' d' hSL' ↦ ?_⟩
  obtain ⟨u'', p'', d'', hBL'', hM'', htp⟩ :=
    hbound u' p' d' (isBilevelFeasible_iff_isSingleLevelFeasible.mpr hSL')
  obtain ⟨hMILP'', heq''⟩ := isMILPFeasible_bigMAuxOf_of_isBilevelFeasible hBL'' hM''
  have hle := hopt.le hMILP''
  linarith

/-- If every bilevel-feasible triple is dominated in `transcoProfit` by a bilevel-feasible triple
whose dual multipliers `muMax, muMin` are bounded above by `M`, then every MILP-optimal quadruple
projects via `surplusResetUpper` to a bilevel-optimal solution. -/
theorem isBilevelOptimal_surplusResetUpper_of_isMILPOptimal
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}
    (hopt : IsMILPOptimal net spec market M upper prim dual aux)
    (hbound : ∀ u' p' d', IsBilevelFeasible net spec market u' p' d' →
      ∃ u'' p'' d'', IsBilevelFeasible net spec market u'' p'' d'' ∧
        (∀ t : Fin T, ∀ s : S, ∀ l : L, d''.muMax t s l ≤ M ∧ d''.muMin t s l ≤ M) ∧
        transcoProfit spec u' p' d' ≤ transcoProfit spec u'' p'' d'') :
    IsBilevelOptimal net spec market
      (surplusResetUpper market upper prim dual) prim dual :=
  isBilevelOptimal_iff_isSingleLevelOptimal.mpr
    (isSingleLevelOptimal_surplusResetUpper_of_isMILPOptimal hopt hbound)

/-- Specialization of `isBilevelOptimal_surplusResetUpper_of_isMILPOptimal` when `M` bounds
`muMax` and `muMin` across all bilevel-feasible triples. -/
theorem isBilevelOptimal_surplusResetUpper_of_isMILPOptimal_of_forall_bound
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}
    (hopt : IsMILPOptimal net spec market M upper prim dual aux)
    (hbound : ∀ u' p' d', IsBilevelFeasible net spec market u' p' d' →
      ∀ t : Fin T, ∀ s : S, ∀ l : L, d'.muMax t s l ≤ M ∧ d'.muMin t s l ≤ M) :
    IsBilevelOptimal net spec market
      (surplusResetUpper market upper prim dual) prim dual :=
  isBilevelOptimal_surplusResetUpper_of_isMILPOptimal hopt
    (fun u' p' d' h' ↦ ⟨u', p', d', h', hbound u' p' d' h', le_rfl⟩)

/-- Existence of an MILP-optimal solution is equivalent to existence of a bilevel-optimal solution
whenever `M` bounds `muMax` and `muMin` for all bilevel-feasible triples. -/
theorem exists_isMILPOptimal_iff_exists_isBilevelOptimal_of_forall_bound
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {M : ℝ}
    (hbound : ∀ u' p' d', IsBilevelFeasible net spec market u' p' d' →
      ∀ t : Fin T, ∀ s : S, ∀ l : L, d'.muMax t s l ≤ M ∧ d'.muMin t s l ≤ M) :
    (∃ upper prim dual aux, IsMILPOptimal net spec market M upper prim dual aux) ↔
      (∃ upper prim dual, IsBilevelOptimal net spec market upper prim dual) := by
  constructor
  · rintro ⟨upper, prim, dual, aux, hopt⟩
    exact ⟨surplusResetUpper market upper prim dual, prim, dual,
      isBilevelOptimal_surplusResetUpper_of_isMILPOptimal_of_forall_bound hopt hbound⟩
  · rintro ⟨upper, prim, dual, hopt⟩
    exact ⟨upper, prim, dual, bigMAuxOf upper dual,
      isMILPOptimal_bigMAuxOf_of_isBilevelOptimal hopt (hbound upper prim dual hopt.feasible)⟩

end Equivalence

section MILPSplicingAndHRGV

section SpliceDefs
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}

private def spliceUpper [NeZero T] (spec : ExpansionSpec L J)
    (upper upper' : UpperDecision (Fin T) L J) : UpperDecision (Fin T) L J where
  u := upper'.u
  bF := upper'.bF
  phi t := spec.kappa * spec.scaleFactor *
    (((if t = 0 then upper.surplusL 0 else upper'.surplusL t) +
      (if t = 0 then upper.surplusG 0 else upper'.surplusG t)) -
      (upper.surplusL 0 + upper.surplusG 0))
  surplusL t := if t = 0 then upper.surplusL 0 else upper'.surplusL t
  surplusG t := if t = 0 then upper.surplusG 0 else upper'.surplusG t

private def splicePrimalAt (t₀ : Fin T) (p₀ pRest : LowerPrimal L ΩG ΩD) :
    LowerPrimal L ΩG ΩD where
  gen t s b k := if ht : t = t₀ then p₀.gen t₀ s b (ht ▸ k) else pRest.gen t s b k
  dem t s b k := if ht : t = t₀ then p₀.dem t₀ s b (ht ▸ k) else pRest.dem t s b k
  flow t := if t = t₀ then p₀.flow t₀ else pRest.flow t
  angle t := if t = t₀ then p₀.angle t₀ else pRest.angle t

private def spliceDualAt (t₀ : Fin T) (d₀ dRest : LowerDual L ΩG ΩD) :
    LowerDual L ΩG ΩD where
  pi t := if t = t₀ then d₀.pi t₀ else dRest.pi t
  phiGMin t s b k := if ht : t = t₀ then d₀.phiGMin t₀ s b (ht ▸ k) else dRest.phiGMin t s b k
  phiGMax t s b k := if ht : t = t₀ then d₀.phiGMax t₀ s b (ht ▸ k) else dRest.phiGMax t s b k
  phiDMin t s b k := if ht : t = t₀ then d₀.phiDMin t₀ s b (ht ▸ k) else dRest.phiDMin t s b k
  phiDMax t s b k := if ht : t = t₀ then d₀.phiDMax t₀ s b (ht ▸ k) else dRest.phiDMax t s b k
  gamma t := if t = t₀ then d₀.gamma t₀ else dRest.gamma t
  muMin t := if t = t₀ then d₀.muMin t₀ else dRest.muMin t
  muMax t := if t = t₀ then d₀.muMax t₀ else dRest.muMax t
  xiMin t := if t = t₀ then d₀.xiMin t₀ else dRest.xiMin t
  xiMax t := if t = t₀ then d₀.xiMax t₀ else dRest.xiMax t
  chi t := if t = t₀ then d₀.chi t₀ else dRest.chi t

private def spliceBigMAux [NeZero T] (aux aux' : BigMAux (Fin T) S L J) :
    BigMAux (Fin T) S L J where
  yMax tHat t s l j := if t = 0 then aux.yMax tHat 0 s l j else aux'.yMax tHat t s l j
  yMin tHat t s l j := if t = 0 then aux.yMin tHat 0 s l j else aux'.yMin tHat t s l j

private lemma spliceUpper_structural [NeZero T] [Fintype J] {spec : ExpansionSpec L J}
    {upper upper' : UpperDecision (Fin T) L J}
    (h' : IsUpperStructuralFeasible upper') :
    IsUpperStructuralFeasible (spliceUpper spec upper upper') := by
  rw [isUpperStructuralFeasible_iff]
  refine ⟨h'.sum_bF_le_one, h'.u_eq_sum_bF, h'.isBinary_u, h'.isBinary_bF, ?_, h'.u_zero⟩
  simp [spliceUpper]

private lemma spliceUpper_incentive [NeZero T] [Fintype S] [Fintype B]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper upper' : UpperDecision (Fin T) L J} {prim prim' : LowerPrimal L ΩG ΩD}
    {dual dual' : LowerDual L ΩG ΩD}
    (h : IsIncentiveFeasible spec market upper prim dual)
    (h' : IsIncentiveFeasible spec market upper' prim' dual') :
    IsIncentiveFeasible spec market (spliceUpper spec upper upper')
      (splicePrimalAt 0 prim prim') (spliceDualAt 0 dual dual') := by
  rw [isIncentiveFeasible_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t _ ↦ ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0
      simpa [spliceUpper, splicePrimalAt, spliceDualAt, loadSurplusFormula_def] using
        h.surplusL_eq 0
    · simpa [spliceUpper, splicePrimalAt, spliceDualAt, ht0, loadSurplusFormula_def] using
        h'.surplusL_eq t
  · by_cases ht0 : t = 0
    · subst ht0
      simpa [spliceUpper, splicePrimalAt, spliceDualAt, genSurplusFormula_def] using
        h.surplusG_eq 0
    · simpa [spliceUpper, splicePrimalAt, spliceDualAt, ht0, genSurplusFormula_def] using
        h'.surplusG_eq t
  · simp only [spliceUpper]
    ring

private lemma spliceBigMAux_feasible [NeZero T] [Fintype J]
    {spec : ExpansionSpec L J} {M : ℝ}
    {upper upper' : UpperDecision (Fin T) L J}
    {dual dual' : LowerDual L ΩG ΩD} {aux aux' : BigMAux (Fin T) S L J}
    (hU : IsUpperStructuralFeasible upper) (hU' : IsUpperStructuralFeasible upper')
    (hBM : IsBigMFeasible M upper dual aux) (hBM' : IsBigMFeasible M upper' dual' aux') :
    IsBigMFeasible M (spliceUpper spec upper upper') (spliceDualAt 0 dual dual')
      (spliceBigMAux aux aux') := by
  rw [isBigMFeasible_iff]
  intro tHat t ht s l j
  by_cases ht0 : t = 0
  · subst ht0
    have htHat0 : tHat = 0 := Fin.ext (Nat.eq_zero_of_le_zero ht)
    subst htHat0
    have h0 := hBM 0 0 le_rfl s l j
    simpa [spliceUpper, spliceDualAt, spliceBigMAux, hU'.bF_zero l j, hU.bF_zero l j] using h0
  · have ht' := hBM' tHat t ht s l j
    simpa [spliceUpper, spliceDualAt, spliceBigMAux, ht0] using ht'

end SpliceDefs

section HRGV
variable {T : ℕ} [NeZero T] {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

private lemma isSingleLevelFeasible_splice {net : TransmissionNetwork B L}
    {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper upper' : UpperDecision (Fin T) L J}
    {prim prim' : LowerPrimal L ΩG ΩD} {dual dual' : LowerDual L ΩG ΩD}
    (h : IsSingleLevelFeasible net spec market upper prim dual)
    (h' : IsSingleLevelFeasible net spec market upper' prim' dual') :
    IsSingleLevelFeasible net spec market (spliceUpper spec upper upper')
      (splicePrimalAt 0 prim prim') (spliceDualAt 0 dual dual') := by
  rw [isSingleLevelFeasible_iff]
  have hcap : ∀ t l, lineCap net spec (spliceUpper spec upper upper') t l =
      lineCap net spec upper' t l := fun t l ↦ by
    simp [lineCap_def, cumExpansion_def, spliceUpper]
  refine ⟨spliceUpper_structural h'.upperStructural,
    spliceUpper_incentive h.incentive h'.incentive, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · by_cases ht : t = 0
    · subst ht
      simpa [isPeriodLowerPrimalFeasible_iff, splicePrimalAt, hcap, lineCap_zero] using
        h.lowerPrimalFeasible.period 0
    · simpa [isPeriodLowerPrimalFeasible_iff, splicePrimalAt, ht, hcap] using
        h'.lowerPrimalFeasible.period t
  · by_cases ht : t = 0
    · subst ht
      simpa [isPeriodLowerDualFeasible_iff, spliceDualAt] using h.lowerDualFeasible.period 0
    · simpa [isPeriodLowerDualFeasible_iff, spliceDualAt, ht] using
        h'.lowerDualFeasible.period t
  · rw [isLowerStrongDuality_iff, lowerPrimalObj_def, lowerDualObj_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t = 0
    · subst ht
      have hsd0 := h.period_strongDuality 0
      simp only [periodLowerPrimalObj_def, periodLowerDualObj_def, splicePrimalAt, spliceDualAt,
        ↓reduceDIte, ↓reduceIte, hcap, lineCap_zero] at hsd0 ⊢
      exact hsd0
    · have hsdt := h'.period_strongDuality t
      simp only [periodLowerPrimalObj_def, periodLowerDualObj_def, splicePrimalAt, spliceDualAt,
        ht, ↓reduceDIte, ↓reduceIte, hcap] at hsdt ⊢
      exact hsdt

private lemma socialWelfare_splice_eq {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper upper' : UpperDecision (Fin T) L J}
    {prim prim' : LowerPrimal L ΩG ΩD} {dual dual' : LowerDual L ΩG ΩD}
    (hinc : IsIncentiveFeasible spec market (spliceUpper spec upper upper')
      (splicePrimalAt 0 prim prim') (spliceDualAt 0 dual dual'))
    (hinc' : IsIncentiveFeasible spec market upper' prim' dual')
    (hp0 : periodLowerPrimalObj market prim 0 = periodLowerPrimalObj market prim' 0) :
    socialWelfare spec (spliceUpper spec upper upper')
      (splicePrimalAt 0 prim prim') (spliceDualAt 0 dual dual') =
      socialWelfare spec upper' prim' dual' := by
  rw [socialWelfare_eq_discounted_gross_sub_cost hinc,
    socialWelfare_eq_discounted_gross_sub_cost hinc']
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcost : expansionCost spec (spliceUpper spec upper upper') t =
      expansionCost spec upper' t := by
    simp only [expansionCost_def, spliceUpper]
  have hp_eq : periodLowerPrimalObj market (splicePrimalAt 0 prim prim') t =
      periodLowerPrimalObj market prim' t := by
    by_cases ht : t = 0
    · subst ht
      simpa [periodLowerPrimalObj_def, splicePrimalAt] using hp0
    · simp [periodLowerPrimalObj_def, splicePrimalAt, ht]
  rw [hcost, hp_eq]

/-- **H-R-G-V alignment theorem (MILP form)**: at `spec.kappa = 1`, any MILP-optimal quadruple
`(upper, prim, dual, aux)` maximizes `socialWelfare` (after resetting `surplusL` and `surplusG`
via `surplusResetUpper`) over all MILP-feasible quadruples `(upper', prim', dual', aux')`,
unconditionally in `M` and without sign hypotheses on `discountRate` or `scaleFactor`. -/
theorem hrgv_kappa_one_milpOptimal_implies_socialWelfareOptimal
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {M : ℝ} {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD}
    {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}
    (hk : spec.kappa = 1)
    (hopt : IsMILPOptimal net spec market M upper prim dual aux)
    {upper' : UpperDecision (Fin T) L J} {prim' : LowerPrimal L ΩG ΩD}
    {dual' : LowerDual L ΩG ΩD} {aux' : BigMAux (Fin T) S L J}
    (hfeas' : IsMILPFeasible net spec market M upper' prim' dual' aux') :
    socialWelfare spec (surplusResetUpper market upper' prim' dual') prim' dual' ≤
      socialWelfare spec (surplusResetUpper market upper prim dual) prim dual := by
  let u0 := surplusResetUpper market upper prim dual
  let u' := surplusResetUpper market upper' prim' dual'
  obtain ⟨hs0, htp0_eq⟩ := isSingleLevelFeasible_surplusResetUpper_of_isMILPFeasible hopt.feasible
  obtain ⟨hs', _⟩ := isSingleLevelFeasible_surplusResetUpper_of_isMILPFeasible hfeas'
  let uSp := spliceUpper spec u0 u'
  let pSp := splicePrimalAt 0 prim prim'
  let dSp := spliceDualAt 0 dual dual'
  let aSp := spliceBigMAux aux aux'
  have hsSp : IsSingleLevelFeasible net spec market uSp pSp dSp :=
    isSingleLevelFeasible_splice hs0 hs'
  have hBM0 : IsBigMFeasible M u0 dual aux := by
    simpa [isBigMFeasible_iff, u0] using hopt.feasible.bigM
  have hBM' : IsBigMFeasible M u' dual' aux' := by
    simpa [isBigMFeasible_iff, u'] using hfeas'.bigM
  have hMILPSp : IsMILPFeasible net spec market M uSp pSp dSp aSp :=
    isMILPFeasible_of_isSingleLevelFeasible_of_isBigMFeasible hsSp
      (spliceBigMAux_feasible hs0.upperStructural hs'.upperStructural hBM0 hBM')
  have hprofit : transcoProfit spec uSp pSp dSp ≤ transcoProfit spec u0 prim dual := by
    have hobj_le := hopt.le hMILPSp
    have htpSp_eq := transcoProfit_eq_milpObj_of_isLowerStrongDuality
      hsSp.lowerPrimalFeasible hsSp.lowerDualFeasible hsSp.strongDuality
    linarith
  have htp := transcoProfit_kappa_one_eq_socialWelfare_sub_baseline
    hs0.incentive hs0.upperStructural.phi_zero hk
  have htp_sp := transcoProfit_kappa_one_eq_socialWelfare_sub_baseline
    hsSp.incentive hsSp.upperStructural.phi_zero hk
  have hbase : baselineSurplus spec uSp = baselineSurplus spec u0 := by
    simp only [baselineSurplus_def, uSp, spliceUpper, ↓reduceIte]
  have hP0_to_u' : IsPeriodLowerPrimalFeasible net spec market u' prim 0 := by
    simpa [isPeriodLowerPrimalFeasible_iff, lineCap_zero] using hs0.lowerPrimalFeasible.period 0
  have hP0'_to_u0 : IsPeriodLowerPrimalFeasible net spec market u0 prim' 0 := by
    simpa [isPeriodLowerPrimalFeasible_iff, lineCap_zero] using hs'.lowerPrimalFeasible.period 0
  have hp0_le : periodLowerPrimalObj market prim 0 ≤ periodLowerPrimalObj market prim' 0 := by
    have hw := period_lower_weak_duality hP0_to_u' (hs'.lowerDualFeasible.period 0)
    linarith [hs'.period_strongDuality 0]
  have hp0'_le : periodLowerPrimalObj market prim' 0 ≤ periodLowerPrimalObj market prim 0 := by
    have hw := period_lower_weak_duality hP0'_to_u0 (hs0.lowerDualFeasible.period 0)
    linarith [hs0.period_strongDuality 0]
  have hsw_sp := socialWelfare_splice_eq hsSp.incentive hs'.incentive (le_antisymm hp0_le hp0'_le)
  linarith

end HRGV

end MILPSplicingAndHRGV

end MILPEquivalence

end Papers.arxiv_2401_03556
