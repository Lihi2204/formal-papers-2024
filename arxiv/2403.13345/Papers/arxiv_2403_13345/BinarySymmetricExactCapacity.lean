module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Approximation of Secrecy Capacity",
   arXiv:2403.13345 (v1), https://arxiv.org/abs/2403.13345v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13345.BinarySymmetricWiretap
public import Papers.arxiv_2403_13345.ProblemFormulation
public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Symmetric Wiretap Duality, Rate-Active Gap, and Exact Secrecy Capacity

Duality characterization, Figure 2 rate-active strict-duality-gap analysis, physical degradation,
and exact Csiszár–Körner secrecy capacity for the Binary Symmetric Wiretap Channel (BSWC) in
Section IV.A and Figure 2 of `arXiv:2403.13345v1` (*Local Approximation of Secrecy Capacity*):

- Leakage-active strong duality and KKT optimality when `0 < Θ / R ≤ λ_Λ ≤ λ_V`, together with
  a strictly positive physically degraded BSWC witness (`p = 1/8, q = 1/4, R = 1, Θ = 1/8, ε = 1`).
- Constructive refutation of Section IV.A line 727's rate-active KKT claim (`λ_V < 1` so `(0, λ_V)`
  is never dual feasible, and strict duality gap whenever `λ_Λ < Θ / R < 1`, including Figure 2's
  `q = 0.45, δ = 0.085, ε = 10⁻³`).
- Physical degradation `IsPhysicallyDegraded (BSC p) (BSC q)` for `0 ≤ p ≤ q ≤ 1 / 2` and exact
  one-shot secrecy capacity `H_b(q) - H_b(p)` (in nats and bits).

## Source correspondence

In `manath_LIC.tex` (`arXiv:2403.13345v1`, Section IV.A):
- Line 723, : `bsc_leakageActive_strong_duality`,
  `exists_bsc_leakageActive_strong_duality_witness`.
- Line 727, ,  (Fig. 2):
  `not_isDualDomain_bsc_rateMultiplier`, `bsc_rateActive_strict_duality_gap`,
  `fig2_bsc_rateActive_strict_duality_gap`.
- Lines 519–521, 741–753 (Fig. 2, Csiszár–Körner): `channelMutualInfoNat_bsc_eq`,
  `isPhysicallyDegraded_bsc_of_le`, `oneShotSecrecyCapacity_bsc`,
  `oneShotSecrecyCapacity_bsc_bits`.

## Formalization Notes

In `arXiv:2403.13345v1` (Section IV.A, line 727), the rate-active KKT claim that `(ν, ρ) = (0, λ_V)`
with `λ_V ≥ 1` and `R ≥ Θ / λ_Λ ⇒ λ_Λ ≤ Θ / R` has three errors: (1) `R ≥ Θ / λ_Λ` gives
`Θ / R ≤ λ_Λ`, reversing `λ_Λ ≤ Θ / R`; (2) `λ_V = (1 - 2p)^2 < 1` for every `p ∈ (0, 1)`, so
`(0, λ_V)` never yields `K ⪰ 0`; (3) whenever `λ_Λ < Θ / R < 1` and `p ∈ (0, 1)`, unconstrained
Lagrangian strong duality fails strictly (`bsc_rateActive_strict_duality_gap`), even though Eq. (26)
holds as the exact primal optimum (`bsc_linearized_primal_optimal`). See
`README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory

namespace Papers.arxiv_2403_13345

/-! ### Leakage-active strong duality and joint non-vacuity witness -/
section BSCDuality

/-- **Leakage-active strong duality and KKT optimality** (line 723): when `0 < Θ / R ≤ λ_Λ ≤ λ_V`,
`νStar = λ_V / λ_Λ`, `ρStar = 0`, `ξStar = 0`, `μStar = 0` is dual optimal with zero duality gap,
KKT stationarity, and `K L* = 0`. -/
theorem bsc_leakageActive_strong_duality (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {R Θ ε : ℝ} (hR : 0 < R) (hΘ : 0 < Θ) (hε : ε ≠ 0)
    (hReg : Θ / R ≤ bscGramEigenval q) (hOrd : bscGramEigenval q ≤ bscGramEigenval p) :
    let V := dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1)
    let Λ := dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)
    let pU := PMF.uniformFintype Bool
    let c := 2 * Θ / ε ^ 2 / bscGramEigenval q
    let LStar := bscCollinearPerturbation pU true false c
    let νStar := bscGramEigenval p / bscGramEigenval q
    IsPrimalOptimal V Λ (PMF.uniformFintype Bool) (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) pU LStar ∧
      IsDualOptimal V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
        νStar 0 0 0 ∧
      qcqpDualFunction V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
        νStar 0 0 0 = qcqpCost V pU LStar ∧
      qcqpCost V pU LStar = -bscApproxSecrecyCap p q R Θ ε ∧
      IsKKTStationary V Λ (PMF.uniformFintype Bool) pU LStar νStar 0 0 0 ∧
      (∀ u : Bool, kMatrix V Λ νStar 0 *ᵥ (LStar u).ofLp = 0) := by
  intro V Λ pU c LStar νStar
  have hε2 : 0 < ε ^ 2 := sq_pos_iff.mpr hε
  have hr : 0 ≤ 2 * R / ε ^ 2 := by positivity
  have hθ : 0 ≤ 2 * Θ / ε ^ 2 := by positivity
  have hq_pos : 0 < bscGramEigenval q := lt_of_lt_of_le (div_pos hΘ hR) hReg
  have heq_of : bscGramEigenval q * (2 * R / ε ^ 2) ≤ 2 * Θ / ε ^ 2 →
      bscGramEigenval q * (2 * R / ε ^ 2) = 2 * Θ / ε ^ 2 := fun hcond ↦ by
    have h1 : 2 * Θ / ε ^ 2 ≤ bscGramEigenval q * (2 * R / ε ^ 2) := by
      have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hR).mp hReg) (div_pos two_pos hε2).le
      linarith [show Θ * (2 / ε ^ 2) = 2 * Θ / ε ^ 2 by ring,
        show bscGramEigenval q * R * (2 / ε ^ 2) = bscGramEigenval q * (2 * R / ε ^ 2) by ring]
    linarith
  have hc_eq : (if bscGramEigenval q * (2 * R / ε ^ 2) ≤ 2 * Θ / ε ^ 2 then 2 * R / ε ^ 2
      else (2 * Θ / ε ^ 2) / bscGramEigenval q) = c := by
    split_ifs with hcond
    · dsimp [c]; rw [← heq_of hcond, mul_div_cancel_left₀ _ hq_pos.ne']
    · rfl
  obtain ⟨hPrimal, hVal⟩ := bsc_qcqp_primal_optimal p q hp0 hp1 hq0 hq1 hr hθ
    (by decide : true ≠ false) (isStrictlyPositivePMF_iff.mp isStrictlyPositivePMF_uniformFintype
      true) (isStrictlyPositivePMF_iff.mp isStrictlyPositivePMF_uniformFintype false)
  rw [hc_eq] at hPrimal hVal
  have hCostEq : qcqpCost V pU LStar = -bscApproxSecrecyCap p q R Θ ε := by
    rw [← neg_neg (qcqpCost V pU LStar), hVal, bscApproxSecrecyCap_eq_bscQCQPCap p q hR Θ hε]
  have hKpsd : (kMatrix V Λ νStar 0).PosSemidef := by
    rw [posSemidef_kMatrix_bsc_iff]
    refine ⟨?_, ?_⟩
    · dsimp [νStar]; rw [add_zero, le_div_iff₀ hq_pos, one_mul]; exact hOrd
    · dsimp [νStar]; rw [div_mul_cancel₀ _ hq_pos.ne', add_zero]
  have hDom := isDualDomain_zero_of_posSemidef V Λ (PMF.uniformFintype Bool) pU
    (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) (div_nonneg (bscGramEigenval_nonneg p) hq_pos.le) le_rfl hKpsd
  have hDualVal : qcqpDualFunction V Λ (PMF.uniformFintype Bool) pU
      (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) νStar 0 0 0 = qcqpCost V pU LStar := by
    rw [hDom.2, neg_eq_iff_eq_neg.mp hVal, bscQCQPCap_def]
    split_ifs with hcond
    · rw [← heq_of hcond]
      calc _ = -((bscGramEigenval p / bscGramEigenval q) * bscGramEigenval q) *
                (2 * R / ε ^ 2) := by ring
        _ = -(2 * R / ε ^ 2 * bscGramEigenval p) := by
            rw [div_mul_cancel₀ _ hq_pos.ne']; ring
    · ring
  have hDual : IsDualOptimal V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
      νStar 0 0 0 :=
    (isDualOptimal_def _ _ _ _ _ _ _ _ _ _).mpr ⟨hDom.1, fun ν ρ ξ μ hD ↦
      hDualVal ▸ qcqpWeakDuality V Λ isStrictlyPositivePMF_uniformFintype pU
        ((isPrimalOptimal_def _ _ _ _ _ _ _).mp hPrimal).1 hD⟩
  have hKKT := isKKTStationary_of_zero_duality_gap (isSymm_dtmGramMatrix _ _)
    (isSymm_dtmGramMatrix _ _) isStrictlyPositivePMF_uniformFintype pU
    ((isPrimalOptimal_def _ _ _ _ _ _ _).mp hPrimal).1 hDom.1 hDualVal
  have hKmul := (primal_dual_zero_gap_optimality_dtm isStrictlyPositivePMF_uniformFintype
    isStrictlyPositivePMF_uniformFintype (binarySymmetricChannel p hp0 hp1)
    (binarySymmetricChannel q hq0 hq1) hPrimal hDual hDualVal).2.2
  exact ⟨hPrimal, hDual, hDualVal, hCostEq, hKKT, hKmul⟩

/-- Joint non-vacuity witness on a strictly positive physically degraded BSWC (`p = 1/8`,
`q = 1/4`, `R = 1`, `Θ = 1/8`, `ε = 1`) where `0 < Θ / R ≤ λ_Λ ≤ λ_V` and all primal, dual,
zero-gap, KKT, and positive secrecy-capacity conditions hold jointly. -/
theorem exists_bsc_leakageActive_strong_duality_witness :
    ∃ (p q R Θ ε νStar : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
      (LStar : Bool → EuclideanSpace ℝ Bool),
      0 < p ∧ p < q ∧ q < 1 / 2 ∧ 0 < Θ ∧ Θ < R ∧ ε ≠ 0 ∧
        IsPhysicallyDegraded (binarySymmetricChannel p hp0 hp1)
          (binarySymmetricChannel q hq0 hq1) ∧
        IsPrimalOptimal (dtmGramMatrix (PMF.uniformFintype Bool)
            (binarySymmetricChannel p hp0 hp1))
          (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1))
          (PMF.uniformFintype Bool) (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
          (PMF.uniformFintype Bool) LStar ∧
        IsDualOptimal (dtmGramMatrix (PMF.uniformFintype Bool)
            (binarySymmetricChannel p hp0 hp1))
          (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1))
          (PMF.uniformFintype Bool) (PMF.uniformFintype Bool) (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
          νStar 0 0 0 ∧
        IsKKTStationary (dtmGramMatrix (PMF.uniformFintype Bool)
            (binarySymmetricChannel p hp0 hp1))
          (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1))
          (PMF.uniformFintype Bool) (PMF.uniformFintype Bool) LStar νStar 0 0 0 ∧
        0 < bscApproxSecrecyCap p q R Θ ε := by
  have hp0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have hp1 : (1 / 8 : ℝ) ≤ 1 := by norm_num
  have hq0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hst := bsc_leakageActive_strong_duality (1 / 8) (1 / 4) hp0 hp1 hq0 hq1
    (R := 1) (Θ := 1 / 8) (ε := 1) one_pos (by norm_num) one_ne_zero
    (by simp [bscGramEigenval_def]; norm_num) (by simp [bscGramEigenval_def]; norm_num)
  let Wzy := binarySymmetricChannel (1 / 6) (by norm_num) (by norm_num)
  have hdeg : IsPhysicallyDegraded (binarySymmetricChannel (1 / 8) hp0 hp1)
      (binarySymmetricChannel (1 / 4) hq0 hq1) := by
    rw [isPhysicallyDegraded_iff]; refine ⟨Wzy, ?_⟩; ext x z
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z)).mp ?_
    rw [toReal_channelComp_apply, Fintype.sum_bool]
    simp only [toReal_binarySymmetricChannel_apply, Wzy]
    cases x <;> cases z <;> simp <;> norm_num
  refine ⟨1 / 8, 1 / 4, 1, 1 / 8, 1, bscGramEigenval (1 / 8) / bscGramEigenval (1 / 4),
    hp0, hp1, hq0, hq1, _, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_ne_zero, hdeg, hst.1, hst.2.1, hst.2.2.2.2.1,
    (by simp [bscApproxSecrecyCap_def, bscGramEigenval_def]; norm_num)⟩

end BSCDuality

/-! ### Rate-active duality-gap refutation of Section IV.A line 727 & Figure 2 -/
section RateActiveErratum

/-- Refutation of Section IV.A line 727 (`\nu = 0, \rho = \lambda_V` with `\lambda_V \ge 1`):
for every `p ∈ (0, 1)`, `λ_V < 1` so `kMatrix V Λ 0 λ_V` is never PSD and `(0, λ_V, ξ, μ)`
never belongs to `IsDualDomain`. -/
theorem not_isDualDomain_bsc_rateMultiplier {U : Type*} [Fintype U] {p q : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (rBound θBound : ℝ) (ξ : U → ℝ)
    (μ : EuclideanSpace ℝ Bool) :
    ¬IsDualDomain (dtmGramMatrix (PMF.uniformFintype Bool)
        (binarySymmetricChannel p hp0.le hp1.le))
      (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1))
      (PMF.uniformFintype Bool) pU rBound θBound 0 (bscGramEigenval p) ξ μ := by
  intro hD
  have hbdd := ((isDualDomain_def _ _ _ _ _ _ _ _ _ _).mp hD).2.2
  have hpsd := posSemidef_kMatrix_of_bddBelow (isSymm_dtmGramMatrix _ _) (isSymm_dtmGramMatrix _ _)
    (PMF.uniformFintype Bool) pU rBound θBound 0 (bscGramEigenval p) ξ μ hbdd
  have h1 := ((posSemidef_kMatrix_bsc_iff p q hp0.le hp1.le hq0 hq1 0 (bscGramEigenval p)).mp
    hpsd).1
  linarith [bscGramEigenval_lt_one hp0 hp1]

/-- **Strict duality gap in the rate-active BSWC regime**: whenever `p ∈ (0, 1)` and
`λ_Λ < Θ / R < 1`, every dual-domain multiplier gives a strictly smaller dual value than the
primal optimum `-bscApproxSecrecyCap p q R Θ ε`. -/
theorem bsc_rateActive_strict_duality_gap {U : Type*} [Fintype U] [DecidableEq U] {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {R Θ ε : ℝ} (hR : 0 < R)
    (hΘ : 0 ≤ Θ) (hε : ε ≠ 0) (hReg : bscGramEigenval q < Θ / R) (hδ1 : Θ / R < 1)
    (pU : PMF U) {u₀ u₁ : U} (hu : u₀ ≠ u₁) (hp₀ : pU u₀ ≠ 0) (hp₁ : pU u₁ ≠ 0) :
    let V := dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0.le hp1.le)
    let Λ := dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)
    let LStar := bscCollinearPerturbation pU u₀ u₁ (2 * R / ε ^ 2)
    IsPrimalOptimal V Λ (PMF.uniformFintype Bool) (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) pU LStar ∧
      qcqpCost V pU LStar = -bscApproxSecrecyCap p q R Θ ε ∧
      ∀ ν ρ ξ μ, IsDualDomain V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
        ν ρ ξ μ →
        qcqpDualFunction V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
          ν ρ ξ μ ≤ -(2 * R / ε ^ 2) * (bscGramEigenval p +
            (Θ / R - bscGramEigenval q) * (1 - bscGramEigenval p) / (1 - bscGramEigenval q)) ∧
        qcqpDualFunction V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
          ν ρ ξ μ < qcqpCost V pU LStar := by
  intro V Λ LStar
  have hε2 : 0 < ε ^ 2 := sq_pos_iff.mpr hε
  have h2R : 0 < 2 * R / ε ^ 2 := by positivity
  have h2Θ : 0 ≤ 2 * Θ / ε ^ 2 := by positivity
  have hcond : bscGramEigenval q * (2 * R / ε ^ 2) ≤ 2 * Θ / ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ hR).mp hReg.le) (div_pos two_pos hε2).le
    linarith [show Θ * (2 / ε ^ 2) = 2 * Θ / ε ^ 2 by ring,
      show bscGramEigenval q * R * (2 / ε ^ 2) = bscGramEigenval q * (2 * R / ε ^ 2) by ring]
  obtain ⟨hOpt, hVal⟩ := bsc_qcqp_primal_optimal p q hp0.le hp1.le hq0 hq1 h2R.le h2Θ hu hp₀ hp₁
  have hc_ite : (if bscGramEigenval q * (2 * R / ε ^ 2) ≤ 2 * Θ / ε ^ 2 then 2 * R / ε ^ 2
      else (2 * Θ / ε ^ 2) / bscGramEigenval q) = 2 * R / ε ^ 2 := by
    simp only [hcond, ↓reduceIte]
  rw [hc_ite] at hOpt hVal
  have hCost : qcqpCost V pU LStar = -bscApproxSecrecyCap p q R Θ ε := by
    rw [← neg_neg (qcqpCost V pU LStar), hVal, bscApproxSecrecyCap_eq_bscQCQPCap p q hR Θ hε]
  refine ⟨hOpt, hCost, fun ν ρ ξ μ hD ↦ ?_⟩
  have hD' := (isDualDomain_def V Λ (PMF.uniformFintype Bool) pU
    (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) ν ρ ξ μ).mp hD
  have hpsd := ((posSemidef_kMatrix_bsc_iff p q hp0.le hp1.le hq0 hq1 ν ρ).mp
    (posSemidef_kMatrix_of_bddBelow (isSymm_dtmGramMatrix _ _) (isSymm_dtmGramMatrix _ _)
      (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) ν ρ ξ μ hD'.2.2)).1
  have hpsd2 := ((posSemidef_kMatrix_bsc_iff p q hp0.le hp1.le hq0 hq1 ν ρ).mp
    (posSemidef_kMatrix_of_bddBelow (isSymm_dtmGramMatrix _ _) (isSymm_dtmGramMatrix _ _)
      (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) ν ρ ξ μ hD'.2.2)).2
  have hle0 : qcqpDualFunction V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
      ν ρ ξ μ ≤ -ν * (2 * Θ / ε ^ 2) - ρ * (2 * R / ε ^ 2) := by
    rw [qcqpDualFunction_def]
    exact (csInf_le hD'.2.2 ⟨0, rfl⟩).trans (by dsimp only; rw [qcqpLagrangian_zero])
  have hq_lt1 : bscGramEigenval q < 1 := hReg.trans hδ1
  have h1q : 0 < 1 - bscGramEigenval q := sub_pos.mpr hq_lt1
  have hid : (1 - bscGramEigenval q) * (ν * (Θ / R) + ρ) =
      (Θ / R - bscGramEigenval q) * (ν + ρ) +
        (1 - Θ / R) * (ν * bscGramEigenval q + ρ) := by ring
  have hcomb : (1 - bscGramEigenval q) * (bscGramEigenval p) +
      (Θ / R - bscGramEigenval q) * (1 - bscGramEigenval p) ≤
      (1 - bscGramEigenval q) * (ν * (Θ / R) + ρ) := by
    nlinarith [show (Θ / R - bscGramEigenval q) * 1 + (1 - Θ / R) * bscGramEigenval p =
      (1 - bscGramEigenval q) * bscGramEigenval p +
        (Θ / R - bscGramEigenval q) * (1 - bscGramEigenval p) by ring]
  have hdiv : bscGramEigenval p +
      (Θ / R - bscGramEigenval q) * (1 - bscGramEigenval p) / (1 - bscGramEigenval q) ≤
      ν * (Θ / R) + ρ := by
    rw [add_div_eq_mul_add_div _ _ h1q.ne', div_le_iff₀ h1q]; linarith
  have hgap_pos : 0 < (Θ / R - bscGramEigenval q) * (1 - bscGramEigenval p) /
      (1 - bscGramEigenval q) :=
    div_pos (mul_pos (sub_pos.mpr hReg) (sub_pos.mpr (bscGramEigenval_lt_one hp0 hp1))) h1q
  have hmul : -(2 * R / ε ^ 2) * (ν * (Θ / R) + ρ) =
      -ν * (2 * Θ / ε ^ 2) - ρ * (2 * R / ε ^ 2) := by
    field_simp [hR.ne', hε2.ne']; ring
  have hbd : qcqpDualFunction V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
      ν ρ ξ μ ≤ -(2 * R / ε ^ 2) * (bscGramEigenval p +
        (Θ / R - bscGramEigenval q) * (1 - bscGramEigenval p) / (1 - bscGramEigenval q)) := by
    calc qcqpDualFunction V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
          ν ρ ξ μ ≤ -ν * (2 * Θ / ε ^ 2) - ρ * (2 * R / ε ^ 2) := hle0
      _ = -(2 * R / ε ^ 2) * (ν * (Θ / R) + ρ) := hmul.symm
      _ ≤ _ := by nlinarith
  refine ⟨hbd, hbd.trans_lt ?_⟩
  rw [hCost, bscApproxSecrecyCap_def]; split_ifs with h'; swap; · exact absurd hReg.le h'
  have hRε : (2 / ε ^ 2) * R * bscGramEigenval p = (2 * R / ε ^ 2) * bscGramEigenval p := by ring
  rw [hRε]; nlinarith

/-- Figure 2 parameter instantiation (`q = 0.45`, `δ = 0.085`, `ε = 10⁻³`, `R = 1`): for every
`p ∈ (0, 1)`, `λ_Λ = 0.01 < δ = 0.085 < 1`, so Eq. (26) is the exact primal maximum while
unconstrained Lagrangian strong duality strictly fails. -/
theorem fig2_bsc_rateActive_strict_duality_gap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let q : ℝ := 9 / 20; let R : ℝ := 1; let Θ : ℝ := 17 / 200; let ε : ℝ := 1 / 1000
    let V := dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0.le hp1.le)
    let Λ := dtmGramMatrix (PMF.uniformFintype Bool)
      (binarySymmetricChannel q (by norm_num) (by norm_num))
    let pU := PMF.uniformFintype Bool
    let LStar := bscCollinearPerturbation pU true false (2 * R / ε ^ 2)
    IsPrimalOptimal V Λ (PMF.uniformFintype Bool) (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) pU LStar ∧
      qcqpCost V pU LStar = -bscApproxSecrecyCap p q R Θ ε ∧
      ∀ ν ρ ξ μ, IsDualDomain V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
        ν ρ ξ μ →
        qcqpDualFunction V Λ (PMF.uniformFintype Bool) pU (2 * R / ε ^ 2) (2 * Θ / ε ^ 2)
          ν ρ ξ μ < qcqpCost V pU LStar := by
  have h := bsc_rateActive_strict_duality_gap hp0 hp1 (q := 9 / 20) (by norm_num) (by norm_num)
    (R := 1) (Θ := 17 / 200) (ε := 1 / 1000) one_pos (by norm_num) (by norm_num)
    (by simp [bscGramEigenval_def]; norm_num) (by norm_num) (PMF.uniformFintype Bool)
    (by decide : true ≠ false)
    (isStrictlyPositivePMF_iff.mp isStrictlyPositivePMF_uniformFintype true)
    (isStrictlyPositivePMF_iff.mp isStrictlyPositivePMF_uniformFintype false)
  exact ⟨h.1, h.2.1, fun ν ρ ξ μ hD ↦ (h.2.2 ν ρ ξ μ hD).2⟩

end RateActiveErratum

/-! ### Physical degradation and exact BSWC secrecy capacity `H_b(q) - H_b(p)` -/
section ExactBSWCCapacity

private lemma mul_qaryEntropyBase_two (x : ℝ) :
    Real.log 2 * Real.qaryEntropyBase 2 x = Real.binEntropy x := by
  rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']

/-- Natural-logarithm mutual information of `BSC(α)` in terms of `Real.binEntropy`. -/
theorem channelMutualInfoNat_bsc_eq (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (p : PMF Bool) :
    channelMutualInfoNat p (binarySymmetricChannel α hα0 hα1) =
      Real.binEntropy (bitXorProb (p true).toReal α) - Real.binEntropy α := by
  rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
    channelMutualInfo_binarySymmetricChannel, mul_sub, mul_qaryEntropyBase_two,
    mul_qaryEntropyBase_two]

/-- Physical degradation of `BSC(q)` with respect to `BSC(p)` for `0 ≤ p ≤ q ≤ 1 / 2`. -/
theorem isPhysicallyDegraded_bsc_of_le {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    IsPhysicallyDegraded (binarySymmetricChannel p hp0 (hpq.trans (hq.trans (by norm_num))))
      (binarySymmetricChannel q (hp0.trans hpq) (hq.trans (by norm_num))) := by
  let r : ℝ := if p = 1 / 2 then 0 else (q - p) / (1 - 2 * p)
  have hr0 : 0 ≤ r := by
    dsimp [r]; split_ifs with h
    · exact le_rfl
    · have hp_lt : p < 1 / 2 := lt_of_le_of_ne (hpq.trans hq) h
      exact div_nonneg (sub_nonneg.mpr hpq) (by linarith)
  have hr1 : r ≤ 1 := by
    dsimp [r]; split_ifs with h
    · exact zero_le_one
    · have hp_lt : p < 1 / 2 := lt_of_le_of_ne (hpq.trans hq) h
      rw [div_le_one (by linarith)]; linarith
  rw [isPhysicallyDegraded_iff]; refine ⟨binarySymmetricChannel r hr0 hr1, ?_⟩
  ext x z
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z)).mp ?_
  rw [toReal_channelComp_apply, Fintype.sum_bool]
  simp only [toReal_binarySymmetricChannel_apply]
  have hcomp : p * (1 - r) + (1 - p) * r = q := by
    dsimp [r]; split_ifs with h
    · linarith
    · have hne : 1 - 2 * p ≠ 0 := by intro heq; apply h; linarith
      calc p * (1 - (q - p) / (1 - 2 * p)) + (1 - p) * ((q - p) / (1 - 2 * p))
          = p + (1 - 2 * p) * ((q - p) / (1 - 2 * p)) := by ring
        _ = p + (q - p) := by rw [mul_div_cancel₀ _ hne]
        _ = q := by ring
  cases x <;> cases z <;> simp <;> linarith

private lemma binEntropy_bitXorProb_le {p₁ p q : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    Real.binEntropy (bitXorProb p₁ p) ≤ Real.binEntropy (bitXorProb p₁ q) := by
  have hp1 : p ≤ 1 := hpq.trans (hq.trans (by norm_num))
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hq1 : q ≤ 1 := hq.trans (by norm_num)
  let tp := bitXorProb p₁ p; let tq := bitXorProb p₁ q
  have htp0 : 0 ≤ tp := bitXorProb_nonneg hp₁0 hp₁1 hp0 hp1
  have htp1 : tp ≤ 1 := bitXorProb_le_one hp₁0 hp₁1 hp0 hp1
  have htq0 : 0 ≤ tq := bitXorProb_nonneg hp₁0 hp₁1 hq0 hq1
  have htq1 : tq ≤ 1 := bitXorProb_le_one hp₁0 hp₁1 hq0 hq1
  have h_min : ∀ t : ℝ, Real.binEntropy t = Real.binEntropy ((1 - |1 - 2 * t|) / 2) := fun t ↦ by
    rcases le_total (1 - 2 * t) 0 with h | h
    · rw [abs_of_nonpos h, show (1 - -(1 - 2 * t)) / 2 = 1 - t by ring, Real.binEntropy_one_sub]
    · rw [abs_of_nonneg h, show (1 - (1 - 2 * t)) / 2 = t by ring]
  have h_id : ∀ x : ℝ, 1 - 2 * bitXorProb p₁ x = (1 - 2 * p₁) * (1 - 2 * x) := fun x ↦ by
    rw [bitXorProb_def]; ring
  have habs_le : |1 - 2 * tq| ≤ |1 - 2 * tp| := by
    dsimp [tp, tq]; rw [h_id, h_id, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * q),
      abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * p)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hp_mem : (1 - |1 - 2 * tp|) / 2 ∈ Set.Icc (0 : ℝ) 2⁻¹ :=
    ⟨by rw [div_nonneg_iff]; left; refine ⟨sub_nonneg.mpr ?_, by norm_num⟩
        rw [abs_le]; constructor <;> linarith,
      by rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; linarith [abs_nonneg (1 - 2 * tp)]⟩
  have hq_mem : (1 - |1 - 2 * tq|) / 2 ∈ Set.Icc (0 : ℝ) 2⁻¹ :=
    ⟨by rw [div_nonneg_iff]; left; refine ⟨sub_nonneg.mpr ?_, by norm_num⟩
        rw [abs_le]; constructor <;> linarith,
      by rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; linarith [abs_nonneg (1 - 2 * tq)]⟩
  rw [h_min tp, h_min tq]
  exact Real.binEntropy_strictMonoOn.monotoneOn hp_mem hq_mem (by linarith)

/-- **Exact BSWC one-shot secrecy capacity** (Fig. 2, Csiszár–Körner): for `0 ≤ p ≤ q ≤ 1 / 2`,
`oneShotSecrecyCapacity (BSC p) (BSC q) = Real.binEntropy q - Real.binEntropy p` (in nats), achieved
by `PMF.uniformFintype Bool`. -/
theorem oneShotSecrecyCapacity_bsc {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    oneShotSecrecyCapacity (binarySymmetricChannel p hp0 (hpq.trans (hq.trans (by norm_num))))
      (binarySymmetricChannel q (hp0.trans hpq) (hq.trans (by norm_num))) =
      Real.binEntropy q - Real.binEntropy p := by
  have hp1 : p ≤ 1 := hpq.trans (hq.trans (by norm_num))
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hq1 : q ≤ 1 := hq.trans (by norm_num)
  let Wm := binarySymmetricChannel p hp0 hp1
  let We := binarySymmetricChannel q hq0 hq1
  rw [oneShotSecrecyCapacity_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨PMF.uniformFintype Bool, rfl⟩⟩ ?_
    rintro _ ⟨pX, rfl⟩; dsimp only
    rw [channelMutualInfoNat_bsc_eq p hp0 hp1 pX, channelMutualInfoNat_bsc_eq q hq0 hq1 pX]
    have hp₁1 : (pX true).toReal ≤ 1 := by
      simpa [Fintype.sum_bool] using
        (Finset.single_le_sum (fun b _ ↦ ENNReal.toReal_nonneg (a := pX b))
          (Finset.mem_univ true)).trans_eq pX.sum_toReal_eq_one
    linarith [binEntropy_bitXorProb_le (ENNReal.toReal_nonneg (a := pX true)) hp₁1 hp0 hpq hq]
  · refine le_csSup (bddAbove_range_oneShotSecrecyRate Wm We) ⟨PMF.uniformFintype Bool, ?_⟩
    dsimp only
    rw [channelMutualInfoNat_bsc_eq p hp0 hp1, channelMutualInfoNat_bsc_eq q hq0 hq1]
    have hx : ∀ t : ℝ, bitXorProb (PMF.uniformFintype Bool true).toReal t = 1 / 2 := fun t ↦ by
      rw [bitXorProb_def]; simp [PMF.uniformFintype_apply]; ring
    rw [hx p, hx q]; ring

/-- Base-2 (bits) version of `oneShotSecrecyCapacity_bsc`: `H_2(q) - H_2(p)`. -/
theorem oneShotSecrecyCapacity_bsc_bits {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    oneShotSecrecyCapacity (binarySymmetricChannel p hp0 (hpq.trans (hq.trans (by norm_num))))
      (binarySymmetricChannel q (hp0.trans hpq) (hq.trans (by norm_num))) / Real.log 2 =
      Real.qaryEntropyBase 2 q - Real.qaryEntropyBase 2 p := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [oneShotSecrecyCapacity_bsc hp0 hpq hq, ← mul_qaryEntropyBase_two q,
    ← mul_qaryEntropyBase_two p, ← mul_sub, mul_div_cancel_left₀ _ hlog2]

end ExactBSWCCapacity
end Papers.arxiv_2403_13345
end
