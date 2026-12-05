module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Xia, Iacopo Savelli, and Thomas Morstyn, "An Incentive Regulation Approach for Balancing
Stakeholder Interests in Transmission Investment", arXiv:2401.03556 (submitted 2024-01-07),
https://arxiv.org/abs/2401.03556. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2401_03556.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incentive Mechanism, Surplus Conservation, H-R-G-V Alignment, and Lumpy Expansion

Mathematical analysis of the merchant-regulatory transmission investment model in Sections 2.1--2.3
of Yuxin Xia, Iacopo Savelli, and Thomas Morstyn, *"An Incentive Regulation Approach for Balancing
Stakeholder Interests in Transmission Merchant Investment"*
(`pscc2024_template_clean.tex`, arXiv:2401.03556).

## Main declarations

- **Telescoping and closed-form incentive fee**:
  `Papers.arxiv_2401_03556.seq_telescoping_of_step`,
  `Papers.arxiv_2401_03556.sum_seq_telescoping_of_step`,
  `Papers.arxiv_2401_03556.IsIncentiveFeasible.phi_eq`,
  `Papers.arxiv_2401_03556.IsIncentiveFeasible.sum_phi_eq`,
  `Papers.arxiv_2401_03556.IsIncentiveFeasible.phi_eq_zero_of_kappa_zero`,
  `Papers.arxiv_2401_03556.participantBenefit_eq_zero_of_kappa_one`.
- **Surplus conservation and stakeholder allocation decomposition**:
  `Papers.arxiv_2401_03556.periodMerchSurplus_add_surpluses_eq`,
  `Papers.arxiv_2401_03556.socialWelfare_eq_discounted_gross_sub_cost`,
  `Papers.arxiv_2401_03556.socialWelfare_eq_transcoProfit_add_baseline_add_participantBenefit`,
  `Papers.arxiv_2401_03556.baselineSurplus_eq_zero_of_baseZero`,
  `Papers.arxiv_2401_03556.socialWelfare_eq_transcoProfit_add_participantBenefit_of_baseZero`,
  `Papers.arxiv_2401_03556.transcoProfit_kappa_one_eq_socialWelfare_of_baseZero`.
- **H-R-G-V alignment at `\kappa = 1`**:
  `Papers.arxiv_2401_03556.transcoProfit_kappa_one_eq_socialWelfare_sub_baseline`,
  `Papers.arxiv_2401_03556.IsSingleLevelFeasible.period_strongDuality`,
  `Papers.arxiv_2401_03556.hrgv_kappa_one_bilevelOptimal_implies_socialWelfareOptimal`,
  `Papers.arxiv_2401_03556.hrgv_kappa_one_singleLevelOptimal_implies_socialWelfareOptimal`.
- **Structural irreversibility and lumpy expansion evaluation**:
  `Papers.arxiv_2401_03556.IsUpperStructuralFeasible.sum_u_le_one`,
  `Papers.arxiv_2401_03556.IsUpperStructuralFeasible.bF_eq_zero_of_ne`,
  `Papers.arxiv_2401_03556.IsUpperStructuralFeasible.cumExpansion_mono`,
  `Papers.arxiv_2401_03556.IsUpperStructuralFeasible.lineCap_mono`,
  `Papers.arxiv_2401_03556.IsUpperStructuralFeasible.cumExpansion_eq_lumpyCap_of_one`,
  `Papers.arxiv_2401_03556.IsUpperStructuralFeasible.cumExpansion_eq_zero_of_lt`,
  `Papers.arxiv_2401_03556.IsUpperStructuralFeasible.lineCap_eq_add_lumpyCap_of_one`,
  `Papers.arxiv_2401_03556.IsUpperStructuralFeasible.lineCap_eq_baseCap_of_lt`.

## Source correspondence

- `pscc2024_template_clean.tex`:
  - Section 2.1 (`\label{section2a}`, Eq. `\eqref{eq:1}`): telescoping recurrence for `\Phi_t`,
    cumulative incentive fee sum, stakeholder welfare decomposition (Fig. `\ref{fig:regulation}`),
    and H-R-G-V alignment at `\kappa = 1`.
  - Section 2.3 (`\label{section2c}`, Eqs. `\eqref{eq:upper_obj}`, `\eqref{eq:upperd}`--
    `\eqref{eq:upperg}`): surplus-conservation identity, zero initial investment, single
    irreversible lumpy expansion per line, and monotone line capacity.
  - Section 2.4 (`\label{section2d}`, Eqs. `\eqref{eq:lower_obj}`--`\eqref{eq:loweri}`) and
    Appendix A (`\label{section3a}`, Eq. `\eqref{eq:WSMdual}`): period-wise separability and
    weak duality of the wholesale market clearing LP used in the unconditional H-R-G-V proof.

## Formalization Notes

See `Papers/arxiv_2401_03556/Defs.lean` (`Source discrepancies` item 3) regarding the omitted `\Psi`
factor in the informal Section 2.1 summary formulas. Note also that the H-R-G-V alignment at
`\kappa = 1` holds unconditionally up to the period-`0` baseline surplus via splicing period `0`
of an optimal solution with periods `0 < t` of any competing feasible solution, without requiring
sign assumptions on `discountRate` or `scaleFactor`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03556

/-! ### 1. Telescoping and closed-form incentive fee -/

section Telescoping

private lemma seq_telescoping_nat {T : ℕ} [NeZero T] {Φ S : Fin T → ℝ} {c : ℝ}
    (h0 : Φ 0 = 0)
    (hstep : ∀ t : Fin T, 0 < t.val →
      Φ t - Φ ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
        c * (S t - S ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩)) :
    ∀ n : ℕ, ∀ hn : n < T, Φ ⟨n, hn⟩ = c * (S ⟨n, hn⟩ - S 0)
  | 0, hn => by
    have hz : (⟨0, hn⟩ : Fin T) = 0 := Fin.ext rfl
    rw [hz, h0, sub_self, mul_zero]
  | n + 1, hn => by
    have hn' : n < T := Nat.lt_of_succ_lt hn
    let t : Fin T := ⟨n + 1, hn⟩
    let tPrev : Fin T := ⟨n, hn'⟩
    have hstep_n := hstep t (Nat.succ_pos n)
    have hprev_eq :
        (⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ : Fin T) = tPrev :=
      Fin.ext (Nat.succ_sub_one n)
    rw [hprev_eq] at hstep_n
    have ih := seq_telescoping_nat h0 hstep n hn'
    change Φ tPrev = c * (S tPrev - S 0) at ih
    change Φ t = c * (S t - S 0)
    linarith [hstep_n, ih]

/-- Any real sequence `Φ : Fin T → ℝ` with `Φ 0 = 0` whose step differences satisfy
`Φ t - Φ (t - 1) = c * (S t - S (t - 1))` for `0 < t.val` equals `c * (S t - S 0)` everywhere. -/
theorem seq_telescoping_of_step {T : ℕ} [NeZero T] {Φ S : Fin T → ℝ} {c : ℝ}
    (h0 : Φ 0 = 0)
    (hstep : ∀ t : Fin T, 0 < t.val →
      Φ t - Φ ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
        c * (S t - S ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩))
    (t : Fin T) :
    Φ t = c * (S t - S 0) :=
  seq_telescoping_nat h0 hstep t.val t.isLt

/-- Under the telescoping step hypothesis with `Φ 0 = 0`, the horizon sum `∑ t, Φ t` equals the
sum over `0 < t.val` of `c * (S t - S 0)`. -/
theorem sum_seq_telescoping_of_step {T : ℕ} [NeZero T] {Φ S : Fin T → ℝ} {c : ℝ}
    (h0 : Φ 0 = 0)
    (hstep : ∀ t : Fin T, 0 < t.val →
      Φ t - Φ ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
        c * (S t - S ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩)) :
    ∑ t : Fin T, Φ t = ∑ t : Fin T with 0 < t.val, c * (S t - S 0) := by
  have hsplit : ∑ t : Fin T, Φ t = Φ 0 + ∑ t ∈ Finset.univ.erase (0 : Fin T), Φ t :=
    (Finset.add_sum_erase Finset.univ Φ (Finset.mem_univ (0 : Fin T))).symm
  have herase : Finset.univ.erase (0 : Fin T) = Finset.univ.filter (fun t : Fin T ↦ 0 < t.val) := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    rw [Fin.ne_iff_vne, Fin.val_zero]
    exact Nat.pos_iff_ne_zero.symm
  rw [hsplit, h0, zero_add, herase]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact seq_telescoping_of_step h0 hstep t

section IncentiveClosedForm
variable {T : ℕ} [NeZero T] {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
  {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
  {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}

/-- Closed-form expression for the regulatory incentive fee `upper.phi t` under `upper.phi 0 = 0`
and `IsIncentiveFeasible`: `upper.phi t` equals `κ * Ψ` times the total participant surplus change
from period `0` to period `t`. -/
theorem IsIncentiveFeasible.phi_eq (h : IsIncentiveFeasible spec market upper prim dual)
    (h0 : upper.phi 0 = 0) (t : Fin T) :
    upper.phi t = spec.kappa * spec.scaleFactor *
      ((upper.surplusL t + upper.surplusG t) - (upper.surplusL 0 + upper.surplusG 0)) := by
  refine seq_telescoping_of_step
    (S := fun s ↦ upper.surplusL s + upper.surplusG s) h0 (fun s hs ↦ ?_) t
  have hs' := h.phi_step hs
  linarith [hs']

/-- Horizon sum of the regulatory incentive fees under `upper.phi 0 = 0` and
`IsIncentiveFeasible`. -/
theorem IsIncentiveFeasible.sum_phi_eq (h : IsIncentiveFeasible spec market upper prim dual)
    (h0 : upper.phi 0 = 0) :
    ∑ t : Fin T, upper.phi t = ∑ t : Fin T with 0 < t.val,
      spec.kappa * spec.scaleFactor *
        ((upper.surplusL t + upper.surplusG t) - (upper.surplusL 0 + upper.surplusG 0)) := by
  refine sum_seq_telescoping_of_step
    (S := fun s ↦ upper.surplusL s + upper.surplusG s) h0 (fun s hs ↦ ?_)
  have hs' := h.phi_step hs
  linarith [hs']

/-- When `spec.kappa = 0` and `upper.phi 0 = 0`, the incentive fee `upper.phi t` vanishes in every
planning period `t`. -/
theorem IsIncentiveFeasible.phi_eq_zero_of_kappa_zero
    (h : IsIncentiveFeasible spec market upper prim dual)
    (h0 : upper.phi 0 = 0) (hk : spec.kappa = 0) (t : Fin T) :
    upper.phi t = 0 := by
  rw [h.phi_eq h0 t, hk, zero_mul, zero_mul]

end IncentiveClosedForm

/-- When `spec.kappa = 1`, market participants retain zero economic benefit beyond period `0`. -/
theorem participantBenefit_eq_zero_of_kappa_one {T : ℕ} [NeZero T] {L J : Type*}
    {spec : ExpansionSpec L J} {upper : UpperDecision (Fin T) L J}
    (hk : spec.kappa = 1) :
    participantBenefit spec upper = 0 := by
  rw [participantBenefit_def, hk]
  simp

end Telescoping

/-! ### 2. Surplus conservation and stakeholder allocation decomposition -/

section SurplusConservation
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

/-- Period-wise surplus conservation: merchandising surplus plus `Ψ`-scaled consumer and generator
surplus equals `Ψ` times the wholesale market clearing primal objective. -/
theorem periodMerchSurplus_add_surpluses_eq (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    periodMerchSurplus spec prim dual t +
      spec.scaleFactor *
        (loadSurplusFormula market prim dual t + genSurplusFormula market prim dual t) =
      spec.scaleFactor * periodLowerPrimalObj market prim t := by
  rw [periodMerchSurplus_def, loadSurplusFormula_def, genSurplusFormula_def,
    periodLowerPrimalObj_def]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- Under `IsIncentiveFeasible`, total discounted social welfare equals the discounted sum of
`Ψ * periodLowerPrimalObj market prim t - expansionCost spec upper t`, independent of the dual
prices `dual.pi`. -/
theorem socialWelfare_eq_discounted_gross_sub_cost [Fintype L] [Fintype J]
    {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}
    (h : IsIncentiveFeasible spec market upper prim dual) :
    socialWelfare spec upper prim dual =
      ∑ t : Fin T, discountFactor spec.discountRate t *
        (spec.scaleFactor * periodLowerPrimalObj market prim t - expansionCost spec upper t) := by
  rw [socialWelfare_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [h.surplusL_eq t, h.surplusG_eq t, periodMerchSurplus_add_surpluses_eq spec market prim dual t]

end SurplusConservation

section AllocationDecomposition

private lemma participantBenefit_eq_sum_univ {T : ℕ} [NeZero T] {L J : Type*}
    (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J) :
    participantBenefit spec upper = ∑ t : Fin T,
      discountFactor spec.discountRate t * (1 - spec.kappa) * spec.scaleFactor *
        ((upper.surplusL t + upper.surplusG t) - (upper.surplusL 0 + upper.surplusG 0)) := by
  rw [participantBenefit_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : 0 < t.val
  · simp [ht]
  · have ht0 : t = 0 := Fin.ext (Nat.eq_zero_of_not_pos ht)
    simp [ht0]

/-- When period-`0` participant surplus vanishes (`upper.surplusL 0 + upper.surplusG 0 = 0`),
the discounted baseline surplus equals `0`. -/
theorem baselineSurplus_eq_zero_of_baseZero {T : ℕ} [NeZero T] {L J : Type*}
    {spec : ExpansionSpec L J} {upper : UpperDecision (Fin T) L J}
    (hbase : upper.surplusL 0 + upper.surplusG 0 = 0) :
    baselineSurplus spec upper = 0 := by
  rw [baselineSurplus_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [hbase, mul_zero]

section
variable {T : ℕ} [NeZero T] {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
  {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
  {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}

/-- Stakeholder allocation decomposition: under `IsIncentiveFeasible` and `upper.phi 0 = 0`,
social welfare equals Transco profit plus baseline initial-period participant surplus plus
retained market participant benefit. -/
theorem socialWelfare_eq_transcoProfit_add_baseline_add_participantBenefit
    (h : IsIncentiveFeasible spec market upper prim dual) (h0 : upper.phi 0 = 0) :
    socialWelfare spec upper prim dual =
      transcoProfit spec upper prim dual + baselineSurplus spec upper +
        participantBenefit spec upper := by
  rw [socialWelfare_def, transcoProfit_def, baselineSurplus_def, participantBenefit_eq_sum_univ]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [h.phi_eq h0 t]
  ring

/-- When `upper.surplusL 0 + upper.surplusG 0 = 0` (together with `upper.phi 0 = 0` and
`IsIncentiveFeasible`), social welfare equals the sum of Transco profit and market participant
benefit. -/
theorem socialWelfare_eq_transcoProfit_add_participantBenefit_of_baseZero
    (h : IsIncentiveFeasible spec market upper prim dual) (h0 : upper.phi 0 = 0)
    (hbase : upper.surplusL 0 + upper.surplusG 0 = 0) :
    socialWelfare spec upper prim dual =
      transcoProfit spec upper prim dual + participantBenefit spec upper := by
  rw [socialWelfare_eq_transcoProfit_add_baseline_add_participantBenefit h h0,
    baselineSurplus_eq_zero_of_baseZero hbase, add_zero]

/-- When `upper.surplusL 0 + upper.surplusG 0 = 0` and `spec.kappa = 1` (with `upper.phi 0 = 0`
and `IsIncentiveFeasible`), Transco profit equals social welfare. -/
theorem transcoProfit_kappa_one_eq_socialWelfare_of_baseZero
    (h : IsIncentiveFeasible spec market upper prim dual) (h0 : upper.phi 0 = 0)
    (hbase : upper.surplusL 0 + upper.surplusG 0 = 0) (hk : spec.kappa = 1) :
    transcoProfit spec upper prim dual = socialWelfare spec upper prim dual := by
  have hsw := socialWelfare_eq_transcoProfit_add_participantBenefit_of_baseZero h h0 hbase
  rw [participantBenefit_eq_zero_of_kappa_one hk, add_zero] at hsw
  exact hsw.symm

end
end AllocationDecomposition

/-! ### 3. Lower-level separability, weak duality, and H-R-G-V alignment at `\kappa = 1` -/

section HRGVAlignment

/-- At `spec.kappa = 1`, under `IsIncentiveFeasible` and `upper.phi 0 = 0`, Transco profit equals
social welfare minus the period-`0` baseline surplus. -/
theorem transcoProfit_kappa_one_eq_socialWelfare_sub_baseline {T : ℕ} [NeZero T] {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}
    (h : IsIncentiveFeasible spec market upper prim dual) (h0 : upper.phi 0 = 0)
    (hk : spec.kappa = 1) :
    transcoProfit spec upper prim dual =
      socialWelfare spec upper prim dual - baselineSurplus spec upper := by
  have hsw := socialWelfare_eq_transcoProfit_add_baseline_add_participantBenefit h h0
  rw [participantBenefit_eq_zero_of_kappa_one hk, add_zero] at hsw
  linarith

section LowerSeparabilityAndDuality

private lemma sum_dem_bound {T : ℕ} {S B L : Type*} {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype B] [∀ t s b, Fintype (ΩD t s b)] {t : Fin T} {market : WholesaleMarket ΩG ΩD}
    {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}
    (hd : ∀ s b (k : ΩD t s b),
      dual.pi t s b + dual.phiDMax t s b k - dual.phiDMin t s b k = market.demBid t s b k)
    (hp_dem : ∀ s b (k : ΩD t s b),
      market.demMin t s b k ≤ prim.dem t s b k ∧ prim.dem t s b k ≤ market.demMax t s b k)
    (hd_min : ∀ s b (k : ΩD t s b), 0 ≤ dual.phiDMin t s b k)
    (hd_max : ∀ s b (k : ΩD t s b), 0 ≤ dual.phiDMax t s b k)
    (s : S) :
    ∑ b : B, ∑ k : ΩD t s b, market.demBid t s b k * prim.dem t s b k ≤
      (∑ b : B, dual.pi t s b * ∑ k : ΩD t s b, prim.dem t s b k) +
        ∑ b : B, ∑ k : ΩD t s b,
          (dual.phiDMax t s b k * market.demMax t s b k -
            dual.phiDMin t s b k * market.demMin t s b k) := by
  have h1 : ∀ b : B, ∀ k : ΩD t s b,
      market.demBid t s b k * prim.dem t s b k ≤
        dual.pi t s b * prim.dem t s b k +
          (dual.phiDMax t s b k * market.demMax t s b k -
            dual.phiDMin t s b k * market.demMin t s b k) := by
    intro b k
    have hstat : market.demBid t s b k * prim.dem t s b k =
        dual.pi t s b * prim.dem t s b k + dual.phiDMax t s b k * prim.dem t s b k -
          dual.phiDMin t s b k * prim.dem t s b k := by
      rw [← hd s b k]; ring
    have hmax := mul_le_mul_of_nonneg_left (hp_dem s b k).2 (hd_max s b k)
    have hmin := mul_le_mul_of_nonneg_left (hp_dem s b k).1 (hd_min s b k)
    linarith
  calc ∑ b : B, ∑ k : ΩD t s b, market.demBid t s b k * prim.dem t s b k
      ≤ ∑ b : B, ∑ k : ΩD t s b,
          (dual.pi t s b * prim.dem t s b k +
            (dual.phiDMax t s b k * market.demMax t s b k -
              dual.phiDMin t s b k * market.demMin t s b k)) :=
        Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun k _ ↦ h1 b k
    _ = (∑ b : B, dual.pi t s b * ∑ k : ΩD t s b, prim.dem t s b k) +
          ∑ b : B, ∑ k : ΩD t s b,
            (dual.phiDMax t s b k * market.demMax t s b k -
              dual.phiDMin t s b k * market.demMin t s b k) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]

private lemma sum_gen_bound {T : ℕ} {S B L : Type*} {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype B] [∀ t s b, Fintype (ΩG t s b)] {t : Fin T} {market : WholesaleMarket ΩG ΩD}
    {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}
    (hd : ∀ s b (k : ΩG t s b),
      -dual.pi t s b + dual.phiGMax t s b k - dual.phiGMin t s b k = -market.genCost t s b k)
    (hp_gen : ∀ s b (k : ΩG t s b),
      market.genMin t s b k ≤ prim.gen t s b k ∧ prim.gen t s b k ≤ market.genMax t s b k)
    (hd_min : ∀ s b (k : ΩG t s b), 0 ≤ dual.phiGMin t s b k)
    (hd_max : ∀ s b (k : ΩG t s b), 0 ≤ dual.phiGMax t s b k)
    (s : S) :
    -(∑ b : B, ∑ k : ΩG t s b, market.genCost t s b k * prim.gen t s b k) ≤
      -(∑ b : B, dual.pi t s b * ∑ k : ΩG t s b, prim.gen t s b k) +
        ∑ b : B, ∑ k : ΩG t s b,
          (dual.phiGMax t s b k * market.genMax t s b k -
            dual.phiGMin t s b k * market.genMin t s b k) := by
  have h1 : ∀ b : B, ∀ k : ΩG t s b,
      -(market.genCost t s b k * prim.gen t s b k) ≤
        -(dual.pi t s b * prim.gen t s b k) +
          (dual.phiGMax t s b k * market.genMax t s b k -
            dual.phiGMin t s b k * market.genMin t s b k) := by
    intro b k
    have hstat : -(market.genCost t s b k * prim.gen t s b k) =
        -(dual.pi t s b * prim.gen t s b k) + dual.phiGMax t s b k * prim.gen t s b k -
          dual.phiGMin t s b k * prim.gen t s b k := by
      calc -(market.genCost t s b k * prim.gen t s b k)
          = (-market.genCost t s b k) * prim.gen t s b k := by ring
        _ = (-dual.pi t s b + dual.phiGMax t s b k - dual.phiGMin t s b k) *
              prim.gen t s b k := by rw [← hd s b k]
        _ = -(dual.pi t s b * prim.gen t s b k) + dual.phiGMax t s b k * prim.gen t s b k -
              dual.phiGMin t s b k * prim.gen t s b k := by ring
    have hmax := mul_le_mul_of_nonneg_left (hp_gen s b k).2 (hd_max s b k)
    have hmin := mul_le_mul_of_nonneg_left (hp_gen s b k).1 (hd_min s b k)
    linarith
  calc -(∑ b : B, ∑ k : ΩG t s b, market.genCost t s b k * prim.gen t s b k)
      = ∑ b : B, ∑ k : ΩG t s b, -(market.genCost t s b k * prim.gen t s b k) := by
        simp only [← Finset.sum_neg_distrib]
    _ ≤ ∑ b : B, ∑ k : ΩG t s b,
          (-(dual.pi t s b * prim.gen t s b k) +
            (dual.phiGMax t s b k * market.genMax t s b k -
              dual.phiGMin t s b k * market.genMin t s b k)) :=
        Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun k _ ↦ h1 b k
    _ = -(∑ b : B, dual.pi t s b * ∑ k : ΩG t s b, prim.gen t s b k) +
          ∑ b : B, ∑ k : ΩG t s b,
            (dual.phiGMax t s b k * market.genMax t s b k -
              dual.phiGMin t s b k * market.genMin t s b k) := by
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]

private lemma flow_angle_bound {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
    {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD} {t : Fin T}
    (hp : IsPeriodLowerPrimalFeasible net spec market upper prim t)
    (hd : IsPeriodLowerDualFeasible net market dual t) (s : S) :
    (∑ b : B, dual.pi t s b * ∑ k : ΩD t s b, prim.dem t s b k) -
        (∑ b : B, dual.pi t s b * ∑ k : ΩG t s b, prim.gen t s b k) ≤
      (∑ l : L, lineCap net spec upper t l * (dual.muMax t s l + dual.muMin t s l)) +
        (∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b)) := by
  classical
  have hbal : (∑ b : B, dual.pi t s b * ∑ k : ΩD t s b, prim.dem t s b k) -
      (∑ b : B, dual.pi t s b * ∑ k : ΩG t s b, prim.gen t s b k) =
      ∑ l : L, prim.flow t s l *
        ((∑ b : B, net.recvMat l b * dual.pi t s b) -
          (∑ b : B, net.sendMat l b * dual.pi t s b)) := by
    have hnodal : ∀ b : B,
        dual.pi t s b * (∑ k : ΩD t s b, prim.dem t s b k) -
          dual.pi t s b * (∑ k : ΩG t s b, prim.gen t s b k) =
        ∑ l : L, prim.flow t s l *
          (net.recvMat l b * dual.pi t s b - net.sendMat l b * dual.pi t s b) := by
      intro b
      have hb := hp.powerBalance s b
      have hdiff : (∑ k : ΩD t s b, prim.dem t s b k) - (∑ k : ΩG t s b, prim.gen t s b k) =
          (∑ l : L, net.recvMat l b * prim.flow t s l) -
            (∑ l : L, net.sendMat l b * prim.flow t s l) := by linarith
      calc dual.pi t s b * (∑ k : ΩD t s b, prim.dem t s b k) -
            dual.pi t s b * (∑ k : ΩG t s b, prim.gen t s b k)
          = dual.pi t s b *
              ((∑ k : ΩD t s b, prim.dem t s b k) - (∑ k : ΩG t s b, prim.gen t s b k)) := by
            ring
        _ = dual.pi t s b *
              ((∑ l : L, net.recvMat l b * prim.flow t s l) -
                (∑ l : L, net.sendMat l b * prim.flow t s l)) := by rw [hdiff]
        _ = ∑ l : L, prim.flow t s l *
              (net.recvMat l b * dual.pi t s b - net.sendMat l b * dual.pi t s b) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hnodal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hflow_stat : ∑ l : L, prim.flow t s l *
      ((∑ b : B, net.recvMat l b * dual.pi t s b) -
        (∑ b : B, net.sendMat l b * dual.pi t s b)) =
      (∑ l : L, dual.gamma t s l * prim.flow t s l) +
        ∑ l : L, (dual.muMax t s l * prim.flow t s l + dual.muMin t s l * (-prim.flow t s l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hs := hd.stat_flow s l
    have hdiff : (∑ b : B, net.recvMat l b * dual.pi t s b) -
        (∑ b : B, net.sendMat l b * dual.pi t s b) =
        dual.gamma t s l + dual.muMax t s l - dual.muMin t s l := by linarith
    rw [hdiff]
    ring
  have hmu : ∑ l : L, (dual.muMax t s l * prim.flow t s l +
        dual.muMin t s l * (-prim.flow t s l)) ≤
      ∑ l : L, lineCap net spec upper t l * (dual.muMax t s l + dual.muMin t s l) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hp.flow_le s l) (hd.muMax_nonneg s l)
    have h2 := mul_le_mul_of_nonneg_left (hp.neg_flow_le s l) (hd.muMin_nonneg s l)
    linarith
  have hgamma : ∑ l : L, dual.gamma t s l * prim.flow t s l =
      ∑ b : B, prim.angle t s b *
        ((∑ l : L, net.susceptance l * net.sendMat l b * dual.gamma t s l) -
          (∑ l : L, net.susceptance l * net.recvMat l b * dual.gamma t s l)) := by
    have hterm : ∀ l : L, dual.gamma t s l * prim.flow t s l =
        ∑ b : B, prim.angle t s b *
          (net.susceptance l * net.sendMat l b * dual.gamma t s l -
            net.susceptance l * net.recvMat l b * dual.gamma t s l) := by
      intro l
      rw [hp.flow_eq s l]
      simp only [mul_sub, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hxi : ∑ b : B, prim.angle t s b *
        ((∑ l : L, net.susceptance l * net.sendMat l b * dual.gamma t s l) -
          (∑ l : L, net.susceptance l * net.recvMat l b * dual.gamma t s l)) ≤
      ∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b) := by
    refine Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hb : b = net.refBus
    · rw [hb, hp.angle_refBus s, zero_mul]
      have hmax_nonneg : 0 ≤ net.maxAngle net.refBus := by
        have hrb := hp.angle_bounds s net.refBus
        rw [hp.angle_refBus s] at hrb
        linarith
      exact mul_nonneg hmax_nonneg (add_nonneg (hd.xiMax_nonneg s net.refBus)
        (hd.xiMin_nonneg s net.refBus))
    · have hs := hd.stat_angle_ne s hb
      have hdiff : (∑ l : L, net.susceptance l * net.sendMat l b * dual.gamma t s l) -
          (∑ l : L, net.susceptance l * net.recvMat l b * dual.gamma t s l) =
          dual.xiMax t s b - dual.xiMin t s b := by linarith
      rw [hdiff]
      have h1 := mul_le_mul_of_nonneg_left (hp.angle_bounds s b).2 (hd.xiMax_nonneg s b)
      have h2 := mul_le_mul_of_nonneg_left
        (neg_le.mp (hp.angle_bounds s b).1) (hd.xiMin_nonneg s b)
      linarith
  linarith [hbal, hflow_stat, hmu, hgamma, hxi]

private lemma periodLower_weak_duality_aux {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
    {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD} {t : Fin T}
    (hp : IsPeriodLowerPrimalFeasible net spec market upper prim t)
    (hd : IsPeriodLowerDualFeasible net market dual t) :
    periodLowerPrimalObj market prim t ≤ periodLowerDualObj net spec market upper dual t := by
  rw [periodLowerPrimalObj_def, periodLowerDualObj_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hdem := sum_dem_bound hd.stat_dem hp.dem_bounds hd.phiDMin_nonneg hd.phiDMax_nonneg s
  have hgen := sum_gen_bound hd.stat_gen hp.gen_bounds hd.phiGMin_nonneg hd.phiGMax_nonneg s
  have hfa := flow_angle_bound hp hd s
  rw [Finset.sum_sub_distrib]
  linarith

private def splicePrimalAt {T : ℕ} {S B L : Type*} {ΩG ΩD : Fin T → S → B → Type*}
    (t₀ : Fin T) (p₀ pRest : LowerPrimal L ΩG ΩD) :
    LowerPrimal L ΩG ΩD where
  gen t s b k := if ht : t = t₀ then p₀.gen t₀ s b (ht ▸ k) else pRest.gen t s b k
  dem t s b k := if ht : t = t₀ then p₀.dem t₀ s b (ht ▸ k) else pRest.dem t s b k
  flow t := if t = t₀ then p₀.flow t₀ else pRest.flow t
  angle t := if t = t₀ then p₀.angle t₀ else pRest.angle t

private lemma splicePrimalAt_feasible {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
    {t₀ : Fin T} {p₀ pRest : LowerPrimal L ΩG ΩD}
    (hp₀ : IsPeriodLowerPrimalFeasible net spec market upper p₀ t₀)
    (hpRest : IsLowerPrimalFeasible net spec market upper pRest) :
    IsLowerPrimalFeasible net spec market upper (splicePrimalAt t₀ p₀ pRest) := by
  rw [isLowerPrimalFeasible_iff]
  intro t
  by_cases ht : t = t₀
  · subst ht
    rw [isPeriodLowerPrimalFeasible_iff]
    refine ⟨fun s b ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s l ↦ ?_,
      fun s l ↦ ?_, fun s b ↦ ?_, fun s ↦ ?_⟩
    · simpa [splicePrimalAt] using hp₀.powerBalance s b
    · simpa [splicePrimalAt] using hp₀.gen_bounds s b k
    · simpa [splicePrimalAt] using hp₀.dem_bounds s b k
    · simpa [splicePrimalAt] using hp₀.flow_eq s l
    · simpa [splicePrimalAt] using hp₀.flow_le s l
    · simpa [splicePrimalAt] using hp₀.neg_flow_le s l
    · simpa [splicePrimalAt] using hp₀.angle_bounds s b
    · simpa [splicePrimalAt] using hp₀.angle_refBus s
  · rw [isPeriodLowerPrimalFeasible_iff]
    have hpt := hpRest.period t
    refine ⟨fun s b ↦ ?_, fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s l ↦ ?_,
      fun s l ↦ ?_, fun s b ↦ ?_, fun s ↦ ?_⟩
    · simpa [splicePrimalAt, ht] using hpt.powerBalance s b
    · simpa [splicePrimalAt, ht] using hpt.gen_bounds s b k
    · simpa [splicePrimalAt, ht] using hpt.dem_bounds s b k
    · simpa [splicePrimalAt, ht] using hpt.flow_eq s l
    · simpa [splicePrimalAt, ht] using hpt.flow_le s l
    · simpa [splicePrimalAt, ht] using hpt.neg_flow_le s l
    · simpa [splicePrimalAt, ht] using hpt.angle_bounds s b
    · simpa [splicePrimalAt, ht] using hpt.angle_refBus s

private lemma periodLowerPrimalObj_splicePrimalAt_eq {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {market : WholesaleMarket ΩG ΩD} {t₀ : Fin T} {p₀ pRest : LowerPrimal L ΩG ΩD} :
    periodLowerPrimalObj market (splicePrimalAt t₀ p₀ pRest) t₀ =
      periodLowerPrimalObj market p₀ t₀ := by
  rw [periodLowerPrimalObj_def, periodLowerPrimalObj_def]
  simp [splicePrimalAt]

private lemma periodLowerPrimalObj_splicePrimalAt_ne {T : ℕ} {S B L : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {market : WholesaleMarket ΩG ΩD} {t₀ t : Fin T} (ht : t ≠ t₀)
    {p₀ pRest : LowerPrimal L ΩG ΩD} :
    periodLowerPrimalObj market (splicePrimalAt t₀ p₀ pRest) t =
      periodLowerPrimalObj market pRest t := by
  rw [periodLowerPrimalObj_def, periodLowerPrimalObj_def]
  simp [splicePrimalAt, ht]

private lemma isLowerPrimalOptimal_iff_forall_period_aux {T : ℕ} {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} :
    IsLowerPrimalOptimal net spec market upper prim ↔
      ∀ t : Fin T, IsPeriodLowerPrimalOptimal net spec market upper prim t := by
  constructor
  · intro h t
    rw [isPeriodLowerPrimalOptimal_iff]
    refine ⟨h.feasible.period t, fun p' hp' ↦ ?_⟩
    have hsp := h.le (splicePrimalAt_feasible hp' h.feasible)
    rw [lowerPrimalObj_def, lowerPrimalObj_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)] at hsp
    have hrest : ∑ s ∈ Finset.univ.erase t,
        periodLowerPrimalObj market (splicePrimalAt t p' prim) s =
        ∑ s ∈ Finset.univ.erase t, periodLowerPrimalObj market prim s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      exact periodLowerPrimalObj_splicePrimalAt_ne (Finset.mem_erase.mp hs).1
    rw [periodLowerPrimalObj_splicePrimalAt_eq, hrest] at hsp
    linarith
  · intro h
    rw [isLowerPrimalOptimal_iff]
    refine ⟨isLowerPrimalFeasible_iff.mpr fun t ↦ (h t).feasible, fun p' hp' ↦ ?_⟩
    rw [lowerPrimalObj_def, lowerPrimalObj_def]
    exact Finset.sum_le_sum fun t _ ↦ (h t).le (hp'.period t)

private def spliceDualAt {T : ℕ} {S B L : Type*} {ΩG ΩD : Fin T → S → B → Type*}
    (t₀ : Fin T) (d₀ dRest : LowerDual L ΩG ΩD) :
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

private lemma spliceDualAt_feasible {T : ℕ} {S B L : Type*} {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype B] [Fintype L]
    {net : TransmissionNetwork B L} {market : WholesaleMarket ΩG ΩD}
    {t₀ : Fin T} {d₀ dRest : LowerDual L ΩG ΩD}
    (hd₀ : IsPeriodLowerDualFeasible net market d₀ t₀)
    (hdRest : IsLowerDualFeasible net market dRest) :
    IsLowerDualFeasible net market (spliceDualAt t₀ d₀ dRest) := by
  rw [isLowerDualFeasible_iff]
  intro t
  by_cases ht : t = t₀
  · subst ht
    rw [isPeriodLowerDualFeasible_iff]
    refine ⟨fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b hb ↦ ?_, fun s ↦ ?_,
      fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b ↦ ?_⟩
    · simpa [spliceDualAt] using hd₀.stat_gen s b k
    · simpa [spliceDualAt] using hd₀.stat_dem s b k
    · simpa [spliceDualAt] using hd₀.stat_flow s l
    · simpa [spliceDualAt] using hd₀.stat_angle_ne s hb
    · simpa [spliceDualAt] using hd₀.stat_angle_refBus s
    · exact ⟨by simpa [spliceDualAt] using hd₀.phiGMin_nonneg s b k,
        by simpa [spliceDualAt] using hd₀.phiGMax_nonneg s b k⟩
    · exact ⟨by simpa [spliceDualAt] using hd₀.phiDMin_nonneg s b k,
        by simpa [spliceDualAt] using hd₀.phiDMax_nonneg s b k⟩
    · exact ⟨by simpa [spliceDualAt] using hd₀.muMin_nonneg s l,
        by simpa [spliceDualAt] using hd₀.muMax_nonneg s l⟩
    · exact ⟨by simpa [spliceDualAt] using hd₀.xiMin_nonneg s b,
        by simpa [spliceDualAt] using hd₀.xiMax_nonneg s b⟩
  · rw [isPeriodLowerDualFeasible_iff]
    have hdt := hdRest.period t
    refine ⟨fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b hb ↦ ?_, fun s ↦ ?_,
      fun s b k ↦ ?_, fun s b k ↦ ?_, fun s l ↦ ?_, fun s b ↦ ?_⟩
    · simpa [spliceDualAt, ht] using hdt.stat_gen s b k
    · simpa [spliceDualAt, ht] using hdt.stat_dem s b k
    · simpa [spliceDualAt, ht] using hdt.stat_flow s l
    · simpa [spliceDualAt, ht] using hdt.stat_angle_ne s hb
    · simpa [spliceDualAt, ht] using hdt.stat_angle_refBus s
    · exact ⟨by simpa [spliceDualAt, ht] using hdt.phiGMin_nonneg s b k,
        by simpa [spliceDualAt, ht] using hdt.phiGMax_nonneg s b k⟩
    · exact ⟨by simpa [spliceDualAt, ht] using hdt.phiDMin_nonneg s b k,
        by simpa [spliceDualAt, ht] using hdt.phiDMax_nonneg s b k⟩
    · exact ⟨by simpa [spliceDualAt, ht] using hdt.muMin_nonneg s l,
        by simpa [spliceDualAt, ht] using hdt.muMax_nonneg s l⟩
    · exact ⟨by simpa [spliceDualAt, ht] using hdt.xiMin_nonneg s b,
        by simpa [spliceDualAt, ht] using hdt.xiMax_nonneg s b⟩

private lemma periodLowerDualObj_spliceDualAt_eq {T : ℕ} {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
    {t₀ : Fin T} {d₀ dRest : LowerDual L ΩG ΩD} :
    periodLowerDualObj net spec market upper (spliceDualAt t₀ d₀ dRest) t₀ =
      periodLowerDualObj net spec market upper d₀ t₀ := by
  rw [periodLowerDualObj_def, periodLowerDualObj_def]
  simp [spliceDualAt]

private lemma periodLowerDualObj_spliceDualAt_ne {T : ℕ} {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
    {t₀ t : Fin T} (ht : t ≠ t₀) {d₀ dRest : LowerDual L ΩG ΩD} :
    periodLowerDualObj net spec market upper (spliceDualAt t₀ d₀ dRest) t =
      periodLowerDualObj net spec market upper dRest t := by
  rw [periodLowerDualObj_def, periodLowerDualObj_def]
  simp [spliceDualAt, ht]

private lemma isLowerDualOptimal_iff_forall_period_aux {T : ℕ} {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper : UpperDecision (Fin T) L J} {dual : LowerDual L ΩG ΩD} :
    IsLowerDualOptimal net spec market upper dual ↔
      ∀ t : Fin T, IsPeriodLowerDualOptimal net spec market upper dual t := by
  constructor
  · intro h t
    rw [isPeriodLowerDualOptimal_iff]
    refine ⟨h.feasible.period t, fun d' hd' ↦ ?_⟩
    have hsd := h.le (spliceDualAt_feasible hd' h.feasible)
    rw [lowerDualObj_def, lowerDualObj_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)] at hsd
    have hrest : ∑ s ∈ Finset.univ.erase t,
        periodLowerDualObj net spec market upper (spliceDualAt t d' dual) s =
        ∑ s ∈ Finset.univ.erase t, periodLowerDualObj net spec market upper dual s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      exact periodLowerDualObj_spliceDualAt_ne (Finset.mem_erase.mp hs).1
    rw [periodLowerDualObj_spliceDualAt_eq, hrest] at hsd
    linarith
  · intro h
    rw [isLowerDualOptimal_iff]
    refine ⟨isLowerDualFeasible_iff.mpr fun t ↦ (h t).feasible, fun d' hd' ↦ ?_⟩
    rw [lowerDualObj_def, lowerDualObj_def]
    exact Finset.sum_le_sum fun t _ ↦ (h t).le (hd'.period t)

/-- Under `IsSingleLevelFeasible`, global lower-level strong duality decomposes into strong duality
at every individual planning period `t : Fin T`. -/
theorem IsSingleLevelFeasible.period_strongDuality {T : ℕ} [NeZero T] {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}
    (h : IsSingleLevelFeasible net spec market upper prim dual) (t : Fin T) :
    periodLowerPrimalObj market prim t = periodLowerDualObj net spec market upper dual t := by
  have hle : ∀ s ∈ (Finset.univ : Finset (Fin T)),
      periodLowerPrimalObj market prim s ≤ periodLowerDualObj net spec market upper dual s :=
    fun s _ ↦ periodLower_weak_duality_aux
      (h.lowerPrimalFeasible.period s) (h.lowerDualFeasible.period s)
  have hsum : ∑ s ∈ (Finset.univ : Finset (Fin T)), periodLowerPrimalObj market prim s =
      ∑ s ∈ (Finset.univ : Finset (Fin T)), periodLowerDualObj net spec market upper dual s := by
    have hsd := h.strongDuality
    rw [isLowerStrongDuality_iff, lowerPrimalObj_def, lowerDualObj_def] at hsd
    exact hsd
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum t (Finset.mem_univ t)

end LowerSeparabilityAndDuality

section SplicingAndHRGV

private def spliceUpper {T : ℕ} [NeZero T] {L J : Type*} (spec : ExpansionSpec L J)
    (upper upper' : UpperDecision (Fin T) L J) : UpperDecision (Fin T) L J where
  u := upper'.u
  bF := upper'.bF
  phi t := spec.kappa * spec.scaleFactor *
    (((if t = 0 then upper.surplusL 0 else upper'.surplusL t) +
      (if t = 0 then upper.surplusG 0 else upper'.surplusG t)) -
      (upper.surplusL 0 + upper.surplusG 0))
  surplusL t := if t = 0 then upper.surplusL 0 else upper'.surplusL t
  surplusG t := if t = 0 then upper.surplusG 0 else upper'.surplusG t

private lemma lineCap_spliceUpper {T : ℕ} [NeZero T] {B L J : Type*} [Fintype J]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {upper upper' : UpperDecision (Fin T) L J} {t : Fin T} {l : L} :
    lineCap net spec (spliceUpper spec upper upper') t l = lineCap net spec upper' t l := by
  simp only [lineCap_def, cumExpansion_def, spliceUpper]

private lemma spliceUpper_structural {T : ℕ} [NeZero T] {L J : Type*} [Fintype J]
    {spec : ExpansionSpec L J} {upper upper' : UpperDecision (Fin T) L J}
    (h' : IsUpperStructuralFeasible upper') :
    IsUpperStructuralFeasible (spliceUpper spec upper upper') := by
  rw [isUpperStructuralFeasible_iff]
  refine ⟨h'.sum_bF_le_one, h'.u_eq_sum_bF, h'.isBinary_u, h'.isBinary_bF, ?_, h'.u_zero⟩
  simp [spliceUpper]

private lemma spliceUpper_incentive {T : ℕ} [NeZero T] {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper upper' : UpperDecision (Fin T) L J} {prim prim' : LowerPrimal L ΩG ΩD}
    {dual dual' : LowerDual L ΩG ΩD}
    (h : IsIncentiveFeasible spec market upper prim dual)
    (h' : IsIncentiveFeasible spec market upper' prim' dual') :
    IsIncentiveFeasible spec market (spliceUpper spec upper upper')
      (splicePrimalAt 0 prim prim') (spliceDualAt 0 dual dual') := by
  rw [isIncentiveFeasible_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0
      rw [loadSurplusFormula_def]
      simpa [spliceUpper, splicePrimalAt, spliceDualAt, loadSurplusFormula_def] using
        h.surplusL_eq 0
    · rw [loadSurplusFormula_def]
      simpa [spliceUpper, splicePrimalAt, spliceDualAt, ht0, loadSurplusFormula_def] using
        h'.surplusL_eq t
  · by_cases ht0 : t = 0
    · subst ht0
      rw [genSurplusFormula_def]
      simpa [spliceUpper, splicePrimalAt, spliceDualAt, genSurplusFormula_def] using
        h.surplusG_eq 0
    · rw [genSurplusFormula_def]
      simpa [spliceUpper, splicePrimalAt, spliceDualAt, ht0, genSurplusFormula_def] using
        h'.surplusG_eq t
  · simp only [spliceUpper]
    ring

private lemma isPeriodLowerPrimalFeasible_zero_congr {T : ℕ} [NeZero T] {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*} [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper₁ upper₂ : UpperDecision (Fin T) L J} {prim₀ : LowerPrimal L ΩG ΩD} :
    IsPeriodLowerPrimalFeasible net spec market upper₁ prim₀ 0 ↔
      IsPeriodLowerPrimalFeasible net spec market upper₂ prim₀ 0 := by
  simp only [isPeriodLowerPrimalFeasible_iff, lineCap_zero]

private lemma isPeriodLowerPrimalFeasible_spliceUpper_iff {T : ℕ} [NeZero T] {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*} [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper upper' : UpperDecision (Fin T) L J} {prim₀ : LowerPrimal L ΩG ΩD} {t : Fin T} :
    IsPeriodLowerPrimalFeasible net spec market (spliceUpper spec upper upper') prim₀ t ↔
      IsPeriodLowerPrimalFeasible net spec market upper' prim₀ t := by
  simp only [isPeriodLowerPrimalFeasible_iff, lineCap_spliceUpper]

private lemma periodLowerDualObj_zero_congr {T : ℕ} [NeZero T] {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper₁ upper₂ : UpperDecision (Fin T) L J} {dual₀ : LowerDual L ΩG ΩD} :
    periodLowerDualObj net spec market upper₁ dual₀ 0 =
      periodLowerDualObj net spec market upper₂ dual₀ 0 := by
  simp only [periodLowerDualObj_def, lineCap_zero]

private lemma periodLowerDualObj_spliceUpper {T : ℕ} [NeZero T] {S B L J : Type*}
    {ΩG ΩD : Fin T → S → B → Type*}
    [Fintype S] [Fintype B] [Fintype L] [Fintype J]
    [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper upper' : UpperDecision (Fin T) L J} {dual₀ : LowerDual L ΩG ΩD} {t : Fin T} :
    periodLowerDualObj net spec market (spliceUpper spec upper upper') dual₀ t =
      periodLowerDualObj net spec market upper' dual₀ t := by
  simp only [periodLowerDualObj_def, lineCap_spliceUpper]

section
variable {T : ℕ} [NeZero T] {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

private lemma isBilevelFeasible_splice {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper upper' : UpperDecision (Fin T) L J}
    {prim prim' : LowerPrimal L ΩG ΩD} {dual dual' : LowerDual L ΩG ΩD}
    (h : IsBilevelFeasible net spec market upper prim dual)
    (h' : IsBilevelFeasible net spec market upper' prim' dual') :
    IsBilevelFeasible net spec market (spliceUpper spec upper upper')
      (splicePrimalAt 0 prim prim') (spliceDualAt 0 dual dual') := by
  rw [isBilevelFeasible_iff]
  refine ⟨spliceUpper_structural h'.upperStructural,
    spliceUpper_incentive h.incentive h'.incentive, ?_, ?_⟩
  · have hsp_feas : IsLowerPrimalFeasible net spec market (spliceUpper spec upper upper')
        (splicePrimalAt 0 prim prim') :=
      isLowerPrimalFeasible_iff.mpr fun t ↦ isPeriodLowerPrimalFeasible_spliceUpper_iff.mpr
        ((splicePrimalAt_feasible
          (isPeriodLowerPrimalFeasible_zero_congr.mp (h.lowerPrimalOptimal.feasible.period 0))
          h'.lowerPrimalOptimal.feasible).period t)
    rw [isLowerPrimalOptimal_iff_forall_period_aux]
    intro t
    by_cases ht : t = 0
    · subst ht
      have h0 := isLowerPrimalOptimal_iff_forall_period_aux.mp h.lowerPrimalOptimal 0
      rw [isPeriodLowerPrimalOptimal_iff]
      refine ⟨hsp_feas.period 0, fun p'' hp'' ↦ ?_⟩
      rw [periodLowerPrimalObj_splicePrimalAt_eq]
      exact h0.le (isPeriodLowerPrimalFeasible_zero_congr.mp hp'')
    · have ht' := isLowerPrimalOptimal_iff_forall_period_aux.mp h'.lowerPrimalOptimal t
      rw [isPeriodLowerPrimalOptimal_iff]
      refine ⟨hsp_feas.period t, fun p'' hp'' ↦ ?_⟩
      rw [periodLowerPrimalObj_splicePrimalAt_ne ht]
      exact ht'.le (isPeriodLowerPrimalFeasible_spliceUpper_iff.mp hp'')
  · have hsd_feas : IsLowerDualFeasible net market (spliceDualAt 0 dual dual') :=
      spliceDualAt_feasible (h.lowerDualOptimal.feasible.period 0) h'.lowerDualOptimal.feasible
    rw [isLowerDualOptimal_iff_forall_period_aux]
    intro t
    by_cases ht : t = 0
    · subst ht
      have h0 := isLowerDualOptimal_iff_forall_period_aux.mp h.lowerDualOptimal 0
      rw [isPeriodLowerDualOptimal_iff]
      refine ⟨hsd_feas.period 0, fun d'' hd'' ↦ ?_⟩
      rw [periodLowerDualObj_spliceDualAt_eq]
      calc periodLowerDualObj net spec market (spliceUpper spec upper upper') dual 0
          = periodLowerDualObj net spec market upper dual 0 := periodLowerDualObj_zero_congr
        _ ≤ periodLowerDualObj net spec market upper d'' 0 := h0.le hd''
        _ = periodLowerDualObj net spec market (spliceUpper spec upper upper') d'' 0 :=
            periodLowerDualObj_zero_congr
    · have ht' := isLowerDualOptimal_iff_forall_period_aux.mp h'.lowerDualOptimal t
      rw [isPeriodLowerDualOptimal_iff]
      refine ⟨hsd_feas.period t, fun d'' hd'' ↦ ?_⟩
      rw [periodLowerDualObj_spliceDualAt_ne ht, periodLowerDualObj_spliceUpper,
        periodLowerDualObj_spliceUpper]
      exact ht'.le hd''

private lemma isSingleLevelFeasible_splice {net : TransmissionNetwork B L}
    {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper upper' : UpperDecision (Fin T) L J}
    {prim prim' : LowerPrimal L ΩG ΩD} {dual dual' : LowerDual L ΩG ΩD}
    (h : IsSingleLevelFeasible net spec market upper prim dual)
    (h' : IsSingleLevelFeasible net spec market upper' prim' dual') :
    IsSingleLevelFeasible net spec market (spliceUpper spec upper upper')
      (splicePrimalAt 0 prim prim') (spliceDualAt 0 dual dual') := by
  rw [isSingleLevelFeasible_iff]
  refine ⟨spliceUpper_structural h'.upperStructural,
    spliceUpper_incentive h.incentive h'.incentive, ?_, ?_, ?_⟩
  · exact isLowerPrimalFeasible_iff.mpr fun t ↦ isPeriodLowerPrimalFeasible_spliceUpper_iff.mpr
      ((splicePrimalAt_feasible
        (isPeriodLowerPrimalFeasible_zero_congr.mp (h.lowerPrimalFeasible.period 0))
        h'.lowerPrimalFeasible).period t)
  · exact spliceDualAt_feasible (h.lowerDualFeasible.period 0) h'.lowerDualFeasible
  · rw [isLowerStrongDuality_iff, lowerPrimalObj_def, lowerDualObj_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t = 0
    · subst ht
      rw [periodLowerPrimalObj_splicePrimalAt_eq, periodLowerDualObj_spliceDualAt_eq,
        periodLowerDualObj_zero_congr (upper₂ := upper)]
      exact h.period_strongDuality 0
    · rw [periodLowerPrimalObj_splicePrimalAt_ne ht, periodLowerDualObj_spliceDualAt_ne ht,
        periodLowerDualObj_spliceUpper]
      exact h'.period_strongDuality t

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
  rw [hcost]
  by_cases ht : t = 0
  · subst ht
    rw [periodLowerPrimalObj_splicePrimalAt_eq, hp0]
  · rw [periodLowerPrimalObj_splicePrimalAt_ne ht]

/-- **H-R-G-V alignment theorem (bilevel form)**: at `\kappa = 1`, any bilevel-optimal solution
`(upper, prim, dual)` maximizes `socialWelfare` over all bilevel-feasible triples
`(upper', prim', dual')`, unconditionally without sign hypotheses on `discountRate` or
`scaleFactor`. -/
theorem hrgv_kappa_one_bilevelOptimal_implies_socialWelfareOptimal
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}
    (hk : spec.kappa = 1)
    (hopt : IsBilevelOptimal net spec market upper prim dual)
    {upper' : UpperDecision (Fin T) L J} {prim' : LowerPrimal L ΩG ΩD}
    {dual' : LowerDual L ΩG ΩD}
    (hfeas' : IsBilevelFeasible net spec market upper' prim' dual') :
    socialWelfare spec upper' prim' dual' ≤ socialWelfare spec upper prim dual := by
  have hsplice := isBilevelFeasible_splice hopt.feasible hfeas'
  have hprofit := hopt.le hsplice
  have htp := transcoProfit_kappa_one_eq_socialWelfare_sub_baseline
    hopt.feasible.incentive hopt.feasible.upperStructural.phi_zero hk
  have htp_sp := transcoProfit_kappa_one_eq_socialWelfare_sub_baseline
    hsplice.incentive hsplice.upperStructural.phi_zero hk
  have hbase : baselineSurplus spec (spliceUpper spec upper upper') =
      baselineSurplus spec upper := by
    simp only [baselineSurplus_def, spliceUpper, ↓reduceIte]
  have hp0_opt := isLowerPrimalOptimal_iff_forall_period_aux.mp hopt.feasible.lowerPrimalOptimal 0
  have hp0'_opt := isLowerPrimalOptimal_iff_forall_period_aux.mp hfeas'.lowerPrimalOptimal 0
  have hp0 : periodLowerPrimalObj market prim 0 = periodLowerPrimalObj market prim' 0 :=
    le_antisymm
      (hp0'_opt.le (isPeriodLowerPrimalFeasible_zero_congr.mp hp0_opt.feasible))
      (hp0_opt.le (isPeriodLowerPrimalFeasible_zero_congr.mp hp0'_opt.feasible))
  have hsw_sp := socialWelfare_splice_eq hsplice.incentive hfeas'.incentive hp0
  linarith

/-- **H-R-G-V alignment theorem (single-level KKT/strong-duality form)**: at `\kappa = 1`, any
single-level optimal solution `(upper, prim, dual)` maximizes `socialWelfare` over all
single-level feasible triples `(upper', prim', dual')`, unconditionally without sign hypotheses on
`discountRate` or `scaleFactor`. -/
theorem hrgv_kappa_one_singleLevelOptimal_implies_socialWelfareOptimal
    {net : TransmissionNetwork B L} {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}
    (hk : spec.kappa = 1)
    (hopt : IsSingleLevelOptimal net spec market upper prim dual)
    {upper' : UpperDecision (Fin T) L J} {prim' : LowerPrimal L ΩG ΩD}
    {dual' : LowerDual L ΩG ΩD}
    (hfeas' : IsSingleLevelFeasible net spec market upper' prim' dual') :
    socialWelfare spec upper' prim' dual' ≤ socialWelfare spec upper prim dual := by
  have hsplice := isSingleLevelFeasible_splice hopt.feasible hfeas'
  have hprofit := hopt.le hsplice
  have htp := transcoProfit_kappa_one_eq_socialWelfare_sub_baseline
    hopt.feasible.incentive hopt.feasible.upperStructural.phi_zero hk
  have htp_sp := transcoProfit_kappa_one_eq_socialWelfare_sub_baseline
    hsplice.incentive hsplice.upperStructural.phi_zero hk
  have hbase : baselineSurplus spec (spliceUpper spec upper upper') =
      baselineSurplus spec upper := by
    simp only [baselineSurplus_def, spliceUpper, ↓reduceIte]
  have hp0_le : periodLowerPrimalObj market prim 0 ≤ periodLowerPrimalObj market prim' 0 := by
    have hw := periodLower_weak_duality_aux
      ((isPeriodLowerPrimalFeasible_zero_congr (upper₂ := upper')).mp
        (hopt.feasible.lowerPrimalFeasible.period 0))
      (hfeas'.lowerDualFeasible.period 0)
    linarith [hfeas'.period_strongDuality 0]
  have hp0'_le : periodLowerPrimalObj market prim' 0 ≤ periodLowerPrimalObj market prim 0 := by
    have hw := periodLower_weak_duality_aux
      ((isPeriodLowerPrimalFeasible_zero_congr (upper₂ := upper)).mp
        (hfeas'.lowerPrimalFeasible.period 0))
      (hopt.feasible.lowerDualFeasible.period 0)
    linarith [hopt.feasible.period_strongDuality 0]
  have hp0 : periodLowerPrimalObj market prim 0 = periodLowerPrimalObj market prim' 0 :=
    le_antisymm hp0_le hp0'_le
  have hsw_sp := socialWelfare_splice_eq hsplice.incentive hfeas'.incentive hp0
  linarith

end
end SplicingAndHRGV
end HRGVAlignment

/-! ### 4. Structural irreversibility and lumpy expansion properties -/

section StructuralProperties
variable {T : ℕ} [NeZero T] {B L J : Type*} [Fintype J]
  {upper : UpperDecision (Fin T) L J}

/-- Under `IsUpperStructuralFeasible`, line `l` is expanded at most once across the planning
horizon: `∑ t, upper.u t l ≤ 1`. -/
theorem IsUpperStructuralFeasible.sum_u_le_one (h : IsUpperStructuralFeasible upper) (l : L) :
    ∑ t : Fin T, upper.u t l ≤ 1 := by
  simp_rw [h.u_eq_sum_bF]
  exact h.sum_bF_le_one l

/-- Under `IsUpperStructuralFeasible`, if lumpy option `(t₀, j₀)` is selected on line `l`
(`upper.bF t₀ l j₀ = 1`), then every other option `(t, j) ≠ (t₀, j₀)` on line `l` has
`upper.bF t l j = 0`. -/
theorem IsUpperStructuralFeasible.bF_eq_zero_of_ne (h : IsUpperStructuralFeasible upper)
    {t₀ t : Fin T} {l : L} {j₀ j : J}
    (hb : upper.bF t₀ l j₀ = 1) (hne : (t, j) ≠ (t₀, j₀)) :
    upper.bF t l j = 0 := by
  classical
  let s : Finset (Fin T × J) := {(t₀, j₀), (t, j)}
  have hs_le : ∑ p ∈ s, upper.bF p.1 l p.2 ≤ ∑ p : Fin T × J, upper.bF p.1 l p.2 :=
    Finset.sum_le_univ_sum_of_nonneg fun p ↦ (h.isBinary_bF p.1 l p.2).nonneg
  have huniv : ∑ p : Fin T × J, upper.bF p.1 l p.2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact h.sum_bF_le_one l
  have hs_eq : ∑ p ∈ s, upper.bF p.1 l p.2 = upper.bF t₀ l j₀ + upper.bF t l j :=
    Finset.sum_pair hne.symm
  have hnonneg : 0 ≤ upper.bF t l j := (h.isBinary_bF t l j).nonneg
  linarith

/-- Under `IsUpperStructuralFeasible` and nonnegative lumpy capacity increments
`0 ≤ spec.lumpyCap l j`, cumulative expansion `cumExpansion spec upper · l` is monotone
nondecreasing in planning period `t`. -/
theorem IsUpperStructuralFeasible.cumExpansion_mono (h : IsUpperStructuralFeasible upper)
    (spec : ExpansionSpec L J) (l : L) (hcap : ∀ j : J, 0 ≤ spec.lumpyCap l j)
    {t₁ t₂ : Fin T} (ht : t₁ ≤ t₂) :
    cumExpansion spec upper t₁ l ≤ cumExpansion spec upper t₂ l := by
  rw [cumExpansion_def, cumExpansion_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro tHat htHat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htHat ⊢
    exact ⟨htHat.1, le_trans htHat.2 ht⟩
  · intro tHat _ _
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (h.isBinary_bF tHat l j).nonneg (hcap j)

/-- Under `IsUpperStructuralFeasible` and nonnegative lumpy capacity increments
`0 ≤ spec.lumpyCap l j`, available line capacity `lineCap net spec upper · l` is monotone
nondecreasing in planning period `t`. -/
theorem IsUpperStructuralFeasible.lineCap_mono (h : IsUpperStructuralFeasible upper)
    (net : TransmissionNetwork B L) (spec : ExpansionSpec L J) (l : L)
    (hcap : ∀ j : J, 0 ≤ spec.lumpyCap l j) {t₁ t₂ : Fin T} (ht : t₁ ≤ t₂) :
    lineCap net spec upper t₁ l ≤ lineCap net spec upper t₂ l := by
  rw [lineCap_def, lineCap_def]
  exact add_le_add_right (h.cumExpansion_mono spec l hcap ht) (net.baseCap l)

/-- Under `IsUpperStructuralFeasible`, if `upper.bF t₀ l j₀ = 1`, then for every period `t ≥ t₀`
the cumulative capacity expansion on line `l` equals `spec.lumpyCap l j₀`. -/
theorem IsUpperStructuralFeasible.cumExpansion_eq_lumpyCap_of_one
    (h : IsUpperStructuralFeasible upper) (spec : ExpansionSpec L J)
    {t₀ t : Fin T} {l : L} {j₀ : J} (hb : upper.bF t₀ l j₀ = 1) (ht : t₀ ≤ t) :
    cumExpansion spec upper t l = spec.lumpyCap l j₀ := by
  classical
  have ht0_pos : 0 < t₀.val := by
    refine Nat.pos_of_ne_zero fun hz ↦ ?_
    have h0 : t₀ = 0 := Fin.ext hz
    rw [h0, h.bF_zero l j₀] at hb
    norm_num at hb
  rw [cumExpansion_def]
  have hmem : t₀ ∈ Finset.univ.filter (fun tHat : Fin T ↦ 0 < tHat.val ∧ tHat ≤ t) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ht0_pos, ht⟩
  rw [Finset.sum_eq_single t₀ ?_ (fun hnot ↦ absurd hmem hnot)]
  · rw [Finset.sum_eq_single j₀ ?_ (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot)]
    · rw [hb, one_mul]
    · intro j _ hj
      rw [h.bF_eq_zero_of_ne hb (by simp [hj]), zero_mul]
  · intro tHat _ hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [h.bF_eq_zero_of_ne hb (by simp [hne]), zero_mul]

/-- Under `IsUpperStructuralFeasible`, if `upper.bF t₀ l j₀ = 1`, then for every period `t < t₀`
the cumulative capacity expansion on line `l` is `0`. -/
theorem IsUpperStructuralFeasible.cumExpansion_eq_zero_of_lt
    (h : IsUpperStructuralFeasible upper) (spec : ExpansionSpec L J)
    {t₀ t : Fin T} {l : L} {j₀ : J} (hb : upper.bF t₀ l j₀ = 1) (ht : t < t₀) :
    cumExpansion spec upper t l = 0 := by
  rw [cumExpansion_def]
  refine Finset.sum_eq_zero fun tHat htHat ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htHat
  have hne : tHat ≠ t₀ := ne_of_lt (lt_of_le_of_lt htHat.2 ht)
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [h.bF_eq_zero_of_ne hb (by simp [hne]), zero_mul]

/-- Under `IsUpperStructuralFeasible`, if `upper.bF t₀ l j₀ = 1`, then for every period `t ≥ t₀`
the available capacity on line `l` equals `net.baseCap l + spec.lumpyCap l j₀`. -/
theorem IsUpperStructuralFeasible.lineCap_eq_add_lumpyCap_of_one
    (h : IsUpperStructuralFeasible upper) (net : TransmissionNetwork B L)
    (spec : ExpansionSpec L J) {t₀ t : Fin T} {l : L} {j₀ : J}
    (hb : upper.bF t₀ l j₀ = 1) (ht : t₀ ≤ t) :
    lineCap net spec upper t l = net.baseCap l + spec.lumpyCap l j₀ := by
  rw [lineCap_def, h.cumExpansion_eq_lumpyCap_of_one spec hb ht]

/-- Under `IsUpperStructuralFeasible`, if `upper.bF t₀ l j₀ = 1`, then for every period `t < t₀`
the available capacity on line `l` equals the existing capacity `net.baseCap l`. -/
theorem IsUpperStructuralFeasible.lineCap_eq_baseCap_of_lt
    (h : IsUpperStructuralFeasible upper) (net : TransmissionNetwork B L)
    (spec : ExpansionSpec L J) {t₀ t : Fin T} {l : L} {j₀ : J}
    (hb : upper.bF t₀ l j₀ = 1) (ht : t < t₀) :
    lineCap net spec upper t l = net.baseCap l := by
  rw [lineCap_def, h.cumExpansion_eq_zero_of_lt spec hb ht, add_zero]

end StructuralProperties

end Papers.arxiv_2401_03556
