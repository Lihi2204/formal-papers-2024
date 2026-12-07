module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flora C. Shi, Stephen Bates, Martin J.
   Wainwright, "Sharp Results for Hypothesis Testing with Risk-Sensitive Agents",
   arXiv:2412.16452 (v1), https://arxiv.org/abs/2412.16452. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_16452.PriorElicitationAndFDR

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Tactic.FieldSimp
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Conservative Bayes FDR Bounds, Risk-Neutral Specialization, and Gaussian Mean Testing

This module formalizes Corollary 2 and
Section 3.1 of Shi, Bates, and Wainwright
(`arXiv:2412.16452v1`):

1. Certainty-equivalent / Jensen utility bound (`jensenRewardUpperBound`)
   using `ConcaveOn.le_map_integral_real` from `PaperLib.Analysis.IntervalJensen.Basic`, and
   Corollary 2 (`corPosNull`, `corPosNull_sSup`).
2. Corollary 1 (`corLinearBound_partOne`, `corLinearBound`, Equations
   `(8)` `(I)` and `(II)`), the refinement chain over `τ R / C` (`linearBound_chain`), and
   linear prior elicitation (`linearPriorElicitation`).
3. Gaussian mean testing: exact null uniformity and alternative power
   formula `1 - Φ(Φ⁻¹(1 - τ) - θ₁)` via `PaperLib.Probability.Cdf.QuantileConvergence` and
   `TauCeti.Probability.Distributions.Gaussian.Cdf`.

## Main declarations

* `Papers.arxiv_2412_16452.jensenRewardUpperBound`: certainty-equivalent upper bound
  `Δ_j ≤ U(W₀ + Rbar - C) - U(W₀ - C)`.
* `Papers.arxiv_2412_16452.corPosNull`, `Papers.arxiv_2412_16452.corPosNull_sSup`:
  Corollary 2.
* `Papers.arxiv_2412_16452.corLinearBound_partOne`, `Papers.arxiv_2412_16452.corLinearBound`:
  Corollary 1.
* `Papers.arxiv_2412_16452.linearBound_chain`,
  `Papers.arxiv_2412_16452.linearPriorElicitation`: Equation `(9)` and
  Equation `(10)`.
* `Papers.arxiv_2412_16452.gaussianMeanPValue`,
  `Papers.arxiv_2412_16452.gaussianMean_nullApprovalProb_eq`,
  `Papers.arxiv_2412_16452.gaussianMean_isSuperUniformNull`,
  `Papers.arxiv_2412_16452.gaussianMeanTestPower_eq`: Gaussian mean testing power formula.

## Source correspondence

* `main.tex:580-639`:
  `corLinearBound_partOne`, `corLinearBound`, `linearBound_chain`.
* `main.tex:666-671`: `linearPriorElicitation`.
* `main.tex:705-718`: `gaussianMeanPValue`,
  `gaussianMean_nullApprovalProb_eq`, `gaussianMean_isSuperUniformNull`,
  `gaussianMeanTestPower_eq`.
* `main.tex:1008-1079`: `jensenRewardUpperBound`, `corPosNull`, `corPosNull_sSup`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2412_16452

universe u v

/-! ### Corollary 2: Conservative Upper Bounds -/

private lemma pointwiseUtilityGain_le_of_jensen {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {P : Kernel Θ Ω} [IsMarkovKernel P] {U : ℝ → ℝ} {W₀ C Rbar : ℝ}
    (hU_conc : ConcaveOn ℝ (Ici (W₀ - C)) U) (hU_mono : MonotoneOn U (Ici (W₀ - C)))
    {R : Ω → ℝ} (θ : Θ) (hR_nn : ∀ᵐ ω ∂(P θ), 0 ≤ R ω) (hR_int : Integrable R (P θ))
    (hR_bound : (∫ ω, R ω ∂(P θ)) ≤ Rbar)
    (hUR_int : Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ)) :
    pointwiseUtilityGain P U W₀ C R θ ≤ U (W₀ + Rbar - C) - U (W₀ - C) := by
  rw [pointwiseUtilityGain_def]
  refine sub_le_sub_right ?_ _
  have hmem : ∀ᵐ ω ∂(P θ), W₀ + R ω - C ∈ Ici (W₀ - C) := by
    filter_upwards [hR_nn] with ω hω
    simp only [mem_Ici]
    linarith
  have hint_w : Integrable (fun ω ↦ W₀ + R ω - C) (P θ) :=
    ((integrable_const W₀).add hR_int).sub (integrable_const C)
  have hjensen := PaperLib.ConcaveOn.le_map_integral_real hU_conc hmem hint_w hUR_int
  have hmean_eq : (∫ ω, (W₀ + R ω - C) ∂(P θ)) = W₀ + (∫ ω, R ω ∂(P θ)) - C := by
    have hadd : Integrable (fun ω ↦ W₀ + R ω) (P θ) := (integrable_const W₀).add hR_int
    rw [integral_sub hadd (integrable_const C), integral_add (integrable_const W₀) hR_int]
    simp [probReal_univ]
  rw [hmean_eq] at hjensen
  have hI_nn : 0 ≤ ∫ ω, R ω ∂(P θ) := integral_nonneg_of_ae hR_nn
  exact le_trans hjensen
    (hU_mono (by simp; linarith) (by simp; linarith) (by linarith))

/-- Certainty-equivalent utility bound: given a Markov kernel `P`, probability measure `Q_j`
with `Q_j S = 1` on measurable `S`, concave non-decreasing utility `U` on `[W₀ - C, ∞)`,
`0 ≤ R` a.e. under each `P θ`, integrability of `R` and `U (W₀ + R - C)` under each `P θ`,
integrability of `pointwiseUtilityGain` under `Q_j`, and `(∫ ω, R ω ∂(P θ)) ≤ Rbar` for all
`θ ∈ S`, proves `compositeUtilityGain P Q_j U W₀ C R ≤ U (W₀ + Rbar - C) - U (W₀ - C)`. -/
theorem jensenRewardUpperBound {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {P : Kernel Θ Ω} [IsMarkovKernel P] {S : Set Θ} (Q_j : Measure Θ) [IsProbabilityMeasure Q_j]
    (hQ_j : Q_j S = 1) (hmS : MeasurableSet S)
    {U : ℝ → ℝ} {W₀ C Rbar : ℝ}
    (hU_conc : ConcaveOn ℝ (Ici (W₀ - C)) U) (hU_mono : MonotoneOn U (Ici (W₀ - C)))
    {R : Ω → ℝ} (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω) (hR_int : ∀ θ, Integrable R (P θ))
    (hR_bound : ∀ θ ∈ S, (∫ ω, R ω ∂(P θ)) ≤ Rbar)
    (hUR_int : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hUR_int_Q : Integrable (fun θ ↦ pointwiseUtilityGain P U W₀ C R θ) Q_j) :
    compositeUtilityGain P Q_j U W₀ C R ≤ U (W₀ + Rbar - C) - U (W₀ - C) := by
  have hae : ∀ᵐ θ ∂Q_j, θ ∈ S := by
    rw [ae_iff]
    change Q_j Sᶜ = 0
    exact (prob_compl_eq_zero_iff hmS).mpr hQ_j
  rw [compositeUtilityGain_def]
  calc
    (∫ θ, pointwiseUtilityGain P U W₀ C R θ ∂Q_j) ≤
        ∫ _, (U (W₀ + Rbar - C) - U (W₀ - C)) ∂Q_j := by
      refine integral_mono_ae hUR_int_Q (integrable_const _) ?_
      filter_upwards [hae] with θ hθ
      exact pointwiseUtilityGain_le_of_jensen hU_conc hU_mono θ (hR_nn θ) (hR_int θ)
        (hR_bound θ hθ) (hUR_int θ)
    _ = U (W₀ + Rbar - C) - U (W₀ - C) := by simp [probReal_univ]

/-- Conservative Bayes FDR upper bound using regime reward-expectation bounds `Rbar₀ ≤ Rbar₁` and
envelopes `τ < κ`: given `Q₀(Θ₀) = 1`, `Q₁(Θ₁) = 1`, measurable `X` and `R`,
`IsSuperUniformNull H P X`, `HasCondIndepEvidenceReward P X R`, concave non-decreasing `U` on
`[W₀ - C, ∞)`, `0 < denyUtilityLoss U W₀ C`, `τ ∈ [0, 1]`, `τ < κ`, `β̄₁(τ) ≤ κ`, `0 ≤ R` a.e.,
integrability of `R` and `U (W₀ + R - C)`, `(∫ ω, R ω ∂(P θ)) ≤ Rbar_j` on `Θ_j`, and
`q₀ ∈ [0, 1]` satisfying `OptsIn`, proves
`bayesFDR ≤ knownBetaBound τ κ (U (W₀ + Rbar₀ - C) - U (W₀ - C))`
`(U (W₀ + Rbar₁ - C) - U (W₀ - C)) (denyUtilityLoss U W₀ C)`. -/
theorem corPosNull {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hSU : IsSuperUniformNull H P X) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C Rbar₀ Rbar₁ : ℝ}
    (hU_conc : ConcaveOn ℝ (Ici (W₀ - C)) U) (hU_mono : MonotoneOn U (Ici (W₀ - C)))
    (hΔdeny_pos : 0 < denyUtilityLoss U W₀ C)
    (hRbar_le : Rbar₀ ≤ Rbar₁)
    {τ κ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ_lt_κ : τ < κ)
    (hκ : compositeApprovalProb P Q₁ X τ ≤ κ)
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hR_int : ∀ θ, Integrable R (P θ))
    (hR_bound₀ : ∀ θ ∈ H.nullSet, (∫ ω, R ω ∂(P θ)) ≤ Rbar₀)
    (hR_bound₁ : ∀ θ ∈ H.altSet, (∫ ω, R ω ∂(P θ)) ≤ Rbar₁)
    (hUR_int : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (hopt : OptsIn P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ) :
    bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X τ ≤
      knownBetaBound τ κ (U (W₀ + Rbar₀ - C) - U (W₀ - C)) (U (W₀ + Rbar₁ - C) - U (W₀ - C))
        (denyUtilityLoss U W₀ C) := by
  set Δbar₀ : ℝ := U (W₀ + Rbar₀ - C) - U (W₀ - C)
  set Δbar₁ : ℝ := U (W₀ + Rbar₁ - C) - U (W₀ - C)
  set Δdeny : ℝ := denyUtilityLoss U W₀ C
  have hRbar₀_nn : 0 ≤ Rbar₀ := by
    have hae₀ : ∀ᵐ θ ∂Q₀, θ ∈ H.nullSet := by
      rw [ae_iff]
      change Q₀ H.nullSetᶜ = 0
      exact (prob_compl_eq_zero_iff H.measurableSet_nullSet).mpr hQ₀
    obtain ⟨θ₀, hθ₀⟩ := hae₀.exists
    exact le_trans (integral_nonneg_of_ae (hR_nn θ₀)) (hR_bound₀ θ₀ hθ₀)
  have hΔbar₀_nn : 0 ≤ Δbar₀ := by
    refine sub_nonneg.mpr (hU_mono (by simp) (by simp; linarith) (by linarith))
  have hΔbar_le : Δbar₀ ≤ Δbar₁ :=
    sub_le_sub_right (hU_mono (by simp; linarith) (by simp; linarith) (by linarith)) _
  by_cases hnondeg : τ * Δbar₀ ≤ Δdeny
  · rcases eq_or_lt_of_le hnondeg with hEq_nondeg | hlt_nondeg
    · have hτ_pos : 0 < τ := by
        rcases eq_or_lt_of_le hτ.1 with rfl | hpos
        · linarith
        · exact hpos
      have hnum_pos : 0 < τ * (κ * Δbar₁ - Δdeny) := by
        have h1 : τ * Δbar₀ < κ * Δbar₁ := by
          have hlt1 : τ * Δbar₀ ≤ τ * Δbar₁ := mul_le_mul_of_nonneg_left hΔbar_le hτ.1
          have hΔbar₁_pos : 0 < Δbar₁ := by
            have : 0 < τ * Δbar₀ := hEq_nondeg.symm ▸ hΔdeny_pos
            exact lt_of_lt_of_le (pos_of_mul_pos_right this hτ.1) hΔbar_le
          have hlt2 : τ * Δbar₁ < κ * Δbar₁ := mul_lt_mul_of_pos_right hτ_lt_κ hΔbar₁_pos
          linarith
        exact mul_pos hτ_pos (by linarith)
      have hden_eq : (κ - τ) * Δdeny + τ * κ * (Δbar₁ - Δbar₀) = τ * (κ * Δbar₁ - Δdeny) := by
        calc
          (κ - τ) * Δdeny + τ * κ * (Δbar₁ - Δbar₀)
              = (κ - τ) * (τ * Δbar₀) + τ * κ * (Δbar₁ - Δbar₀) := by rw [hEq_nondeg]
          _ = τ * (κ * Δbar₁ - τ * Δbar₀) := by ring
          _ = τ * (κ * Δbar₁ - Δdeny) := by rw [hEq_nondeg]
      have hkb_one : knownBetaBound τ κ Δbar₀ Δbar₁ Δdeny = 1 := by
        rw [knownBetaBound_def, hden_eq, ← mul_div_assoc, div_self (ne_of_gt hnum_pos)]
      exact (bayesFDR_le_one H P (mixturePrior q₀ Q₀ Q₁) X τ).trans_eq hkb_one.symm
    · set β₀ : ℝ := compositeApprovalProb P Q₀ X τ
      set β₁ : ℝ := compositeApprovalProb P Q₁ X τ
      have hβ₀_nn : 0 ≤ β₀ := compositeApprovalProb_nonneg P Q₀ X τ
      have hβ₁_nn : 0 ≤ β₁ := compositeApprovalProb_nonneg P Q₁ X τ
      have hβ₀_le_τ : β₀ ≤ τ := hSU.compositeApprovalProb_le hX Q₀ hQ₀ hτ
      obtain ⟨_, _, hint_prod₀, _⟩ :=
        expectedOptInUtility_cond Q₀ hX hR hIndep hU_mono τ hR_nn hint₀
      obtain ⟨_, _, hint_prod₁, _⟩ :=
        expectedOptInUtility_cond Q₁ hX hR hIndep hU_mono τ hR_nn hint₁
      have hγ₀_le : compositeApprovalUtilityGain P Q₀ U W₀ C X R τ ≤ β₀ * Δbar₀ := by
        have hae₀ : ∀ᵐ θ ∂Q₀, θ ∈ H.nullSet := by
          rw [ae_iff]
          change Q₀ H.nullSetᶜ = 0
          exact (prob_compl_eq_zero_iff H.measurableSet_nullSet).mpr hQ₀
        rw [compositeApprovalUtilityGain_def]
        dsimp [β₀]
        rw [compositeApprovalProb_def, ← integral_mul_const]
        refine integral_mono_ae hint_prod₀ ((integrable_approvalProb P Q₀ hX τ).mul_const _) ?_
        filter_upwards [hae₀] with θ hθ
        exact mul_le_mul_of_nonneg_left
          (pointwiseUtilityGain_le_of_jensen hU_conc hU_mono θ (hR_nn θ) (hR_int θ)
            (hR_bound₀ θ hθ) (hUR_int θ))
          (approvalProb_nonneg P X θ τ)
      have hγ₁_le : compositeApprovalUtilityGain P Q₁ U W₀ C X R τ ≤ β₁ * Δbar₁ := by
        have hae₁ : ∀ᵐ θ ∂Q₁, θ ∈ H.altSet := by
          rw [ae_iff]
          change Q₁ H.altSetᶜ = 0
          exact (prob_compl_eq_zero_iff H.measurableSet_altSet).mpr hQ₁
        rw [compositeApprovalUtilityGain_def]
        dsimp [β₁]
        rw [compositeApprovalProb_def, ← integral_mul_const]
        refine integral_mono_ae hint_prod₁ ((integrable_approvalProb P Q₁ hX τ).mul_const _) ?_
        filter_upwards [hae₁] with θ hθ
        exact mul_le_mul_of_nonneg_left
          (pointwiseUtilityGain_le_of_jensen hU_conc hU_mono θ (hR_nn θ) (hR_int θ)
            (hR_bound₁ θ hθ) (hUR_int θ))
          (approvalProb_nonneg P X θ τ)
      have hpart := optsIn_iff.mp hopt
      rw [expectedOptInUtility_mixturePrior hq₀ Q₀ Q₁ hX hR hIndep hU_mono τ hR_nn hint₀ hint₁,
        optInLinearFun_def] at hpart
      have hopt_ineq : Δdeny ≤ q₀ * (β₀ * Δbar₀) + (1 - q₀) * (β₁ * Δbar₁) := by
        have h1 : q₀ * compositeApprovalUtilityGain P Q₀ U W₀ C X R τ ≤ q₀ * (β₀ * Δbar₀) :=
          mul_le_mul_of_nonneg_left hγ₀_le hq₀.1
        have h2 : (1 - q₀) * compositeApprovalUtilityGain P Q₁ U W₀ C X R τ ≤
            (1 - q₀) * (β₁ * Δbar₁) :=
          mul_le_mul_of_nonneg_left hγ₁_le (sub_nonneg.mpr hq₀.2)
        dsimp [Δdeny]
        rw [denyUtilityLoss_def]
        linarith
      have hnondeg_beta : β₀ * Δbar₀ < Δdeny :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hβ₀_le_τ hΔbar₀_nn) hlt_nondeg
      have hq₀_lt_one : q₀ < 1 := by
        by_contra hge
        have hq1 : q₀ = 1 := le_antisymm hq₀.2 (not_lt.mp hge)
        rw [hq1] at hopt_ineq
        linarith
      have hideal : Δdeny ≤ β₁ * Δbar₁ := by
        have h1mq : 0 < 1 - q₀ := sub_pos.mpr hq₀_lt_one
        have hprod : 0 ≤ q₀ * (Δdeny - β₀ * Δbar₀) := mul_nonneg hq₀.1 (by linarith)
        exact (mul_le_mul_iff_of_pos_left h1mq).mp (by linarith)
      have hΔbar₁_nn : 0 ≤ Δbar₁ := le_trans hΔbar₀_nn hΔbar_le
      have hβ₁_pos : 0 < β₁ := pos_of_mul_pos_left (lt_of_lt_of_le hΔdeny_pos hideal) hΔbar₁_nn
      have hΔbar₁_pos : 0 < Δbar₁ := pos_of_mul_pos_right (lt_of_lt_of_le hΔdeny_pos hideal) hβ₁_nn
      have hsub_pos : 0 < β₁ * Δbar₁ - β₀ * Δbar₀ := by linarith
      have hq_le : q₀ ≤ priorNullBound β₀ β₁ Δbar₀ Δbar₁ Δdeny := by
        rw [priorNullBound_def, le_div_iff₀ hsub_pos]
        linarith
      have hq_star_mem : priorNullBound β₀ β₁ Δbar₀ Δbar₁ Δdeny ∈ Icc 0 1 :=
        priorNullBound_mem_Icc hsub_pos hideal hnondeg_beta.le
      have hfdr_le : bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X τ ≤
          knownBetaBound β₀ β₁ Δbar₀ Δbar₁ Δdeny := by
        rw [bayesFDR_mixturePrior_eq_fdrCurve H P hq₀ Q₀ Q₁ hQ₀ hQ₁ hX τ,
          ← fdrCurve_priorNullBound (ne_of_gt hsub_pos)]
        exact monotoneOn_fdrCurve hβ₀_nn hβ₁_pos hq₀ hq_star_mem hq_le
      have hideal_κ : Δdeny ≤ κ * Δbar₁ :=
        le_trans hideal (mul_le_mul_of_nonneg_right hκ hΔbar₁_nn)
      have hden_01 := knownBetaBound_denom_pos_of_nondeg hβ₀_nn hβ₁_pos hnondeg_beta hideal
      have hden_mid := knownBetaBound_denom_pos_of_nondeg hβ₀_nn (lt_of_le_of_lt hτ.1 hτ_lt_κ)
        hnondeg_beta hideal_κ
      have hden_τκ := knownBetaBound_denom_pos_of_nondeg hτ.1 (lt_of_le_of_lt hτ.1 hτ_lt_κ)
        hlt_nondeg hideal_κ
      exact le_trans hfdr_le
        (knownBetaBound_mono_beta_of_den hβ₀_nn hβ₀_le_τ hβ₁_pos hκ hΔdeny_pos hideal
          hnondeg_beta.le hden_01 hden_mid hden_τκ)
  · have hτ_gt : Δdeny < τ * Δbar₀ := not_le.mp hnondeg
    have hτ_pos : 0 < τ := by
      rcases eq_or_lt_of_le hτ.1 with rfl | hpos
      · linarith
      · exact hpos
    have hκ_pos : 0 < κ := lt_trans hτ_pos hτ_lt_κ
    have hden_pos : 0 < (κ - τ) * Δdeny + τ * κ * (Δbar₁ - Δbar₀) :=
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hτ_lt_κ) hΔdeny_pos)
        (mul_nonneg (mul_nonneg hτ.1 (le_of_lt hκ_pos)) (sub_nonneg.mpr hΔbar_le))
    have hkb_ge_one : 1 ≤ knownBetaBound τ κ Δbar₀ Δbar₁ Δdeny := by
      rw [knownBetaBound_def, ← mul_div_assoc, one_le_div hden_pos]
      have hdiff_pos : 0 < κ * (τ * Δbar₀ - Δdeny) := mul_pos hκ_pos (sub_pos.mpr hτ_gt)
      linarith
    exact (bayesFDR_le_one H P (mixturePrior q₀ Q₀ Q₁) X τ).trans hkb_ge_one

/-- Conservative Bayes FDR upper bound using regime expected-reward suprema: given `Q₀(Θ₀) = 1`,
`Q₁(Θ₁) = 1`, measurable `X` and `R`, `IsSuperUniformNull H P X`,
`IsStochasticallyMonotoneReward H P R`, `HasCondIndepEvidenceReward P X R`, concave non-decreasing
`U` on `[W₀ - C, ∞)`, `0 < denyUtilityLoss U W₀ C`, `τ ∈ [0, 1]`, `τ < κ`, `β̄₁(τ) ≤ κ`, `0 ≤ R`
a.e., integrability of `R` and `U (W₀ + R - C)`, `BddAbove` for `(fun θ ↦ ∫ ω, R ω ∂(P θ))` on
`H.nullSet` and `H.altSet`, and `q₀ ∈ [0, 1]` satisfying `OptsIn`, proves `bayesFDR` is at most
`knownBetaBound τ κ` evaluated at those supremum utility gains and `denyUtilityLoss U W₀ C`. -/
theorem corPosNull_sSup {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hSU : IsSuperUniformNull H P X)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ}
    (hU_conc : ConcaveOn ℝ (Ici (W₀ - C)) U) (hU_mono : MonotoneOn U (Ici (W₀ - C)))
    (hΔdeny_pos : 0 < denyUtilityLoss U W₀ C)
    {τ κ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ_lt_κ : τ < κ)
    (hκ : compositeApprovalProb P Q₁ X τ ≤ κ)
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hR_int : ∀ θ, Integrable R (P θ))
    (hbdd₀ : BddAbove ((fun θ ↦ ∫ ω, R ω ∂(P θ)) '' H.nullSet))
    (hbdd₁ : BddAbove ((fun θ ↦ ∫ ω, R ω ∂(P θ)) '' H.altSet))
    (hUR_int : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (hopt : OptsIn P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ) :
    bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X τ ≤
      knownBetaBound τ κ
        (U (W₀ + sSup ((fun θ ↦ ∫ ω, R ω ∂(P θ)) '' H.nullSet) - C) - U (W₀ - C))
        (U (W₀ + sSup ((fun θ ↦ ∫ ω, R ω ∂(P θ)) '' H.altSet) - C) - U (W₀ - C))
        (denyUtilityLoss U W₀ C) := by
  have hne₀ : H.nullSet.Nonempty := by
    by_contra hempty
    have h0 : H.nullSet = ∅ := not_nonempty_iff_eq_empty.mp hempty
    rw [h0, measure_empty] at hQ₀
    exact zero_ne_one hQ₀
  have hne₁ : H.altSet.Nonempty := by
    by_contra hempty
    have h0 : H.altSet = ∅ := not_nonempty_iff_eq_empty.mp hempty
    rw [h0, measure_empty] at hQ₁
    exact zero_ne_one hQ₁
  have hRbar_le :
      sSup ((fun θ ↦ ∫ ω, R ω ∂(P θ)) '' H.nullSet) ≤
        sSup ((fun θ ↦ ∫ ω, R ω ∂(P θ)) '' H.altSet) := by
    refine csSup_le (hne₀.image _) ?_
    rintro _ ⟨θ₀, hθ₀, rfl⟩
    · obtain ⟨θ₁, hθ₁⟩ := hne₁
      have hle_exp : (∫ ω, R ω ∂(P θ₀)) ≤ ∫ ω, R ω ∂(P θ₁) :=
        integral_mono_of_tail_le hR (hR_nn θ₀) (hR_nn θ₁)
          ((isStochasticallyMonotoneReward_iff.mp hStoch) θ₀ hθ₀ θ₁ hθ₁)
          (monotoneOn_id) (hR_int θ₀) (hR_int θ₁)
      exact le_trans hle_exp (le_csSup hbdd₁ ⟨θ₁, hθ₁, rfl⟩)
  exact corPosNull hQ₀ hQ₁ hX hR hSU hIndep hU_conc hU_mono hΔdeny_pos hRbar_le
    hτ hτ_lt_κ hκ hR_nn hR_int (fun θ hθ ↦ le_csSup hbdd₀ ⟨θ, hθ, rfl⟩)
    (fun θ hθ ↦ le_csSup hbdd₁ ⟨θ, hθ, rfl⟩) hUR_int hint₀ hint₁ hq₀ hopt

/-! ### Corollary 1: Risk-Neutral Agents, Refinement Chain, and Gaussian Mean Testing -/

/-- Helper specializing integrability and utility gains for linear utility `U = id` and a.s.
constant reward `R = Rconst`. -/
private lemma linear_constReward_gains {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] (Q : Measure Θ)
    [IsProbabilityMeasure Q] {W₀ C Rconst : ℝ} {R : Ω → ℝ} (hR : Measurable R)
    (hR_const : ∀ θ, R =ᵐ[P θ] fun _ ↦ Rconst) :
    (∀ θ, Integrable (fun ω ↦ id (W₀ + R ω - C)) (P θ)) ∧
      Integrable (fun z : Θ × Ω ↦ id (W₀ + R z.2 - C)) (Q ⊗ₘ P) ∧
      (∀ θ, pointwiseUtilityGain P id W₀ C R θ = Rconst) ∧
      compositeUtilityGain P Q id W₀ C R = Rconst := by
  have hpoint_int : ∀ θ, Integrable (fun ω ↦ id (W₀ + R ω - C)) (P θ) := fun θ ↦ by
    refine (integrable_const (W₀ + Rconst - C)).congr ?_
    filter_upwards [hR_const θ] with ω hω
    simp [id, hω]
  have hm : MeasurableSet {z : Θ × Ω | id (W₀ + R z.2 - C) = W₀ + Rconst - C} :=
    measurableSet_eq_fun ((measurable_const.add (hR.comp measurable_snd)).sub measurable_const)
      measurable_const
  have hae_prod : (fun z : Θ × Ω ↦ id (W₀ + R z.2 - C)) =ᵐ[Q ⊗ₘ P]
      fun _ ↦ W₀ + Rconst - C := by
    refine Measure.ae_compProd_of_ae_ae hm (Filter.Eventually.of_forall fun θ ↦ ?_)
    filter_upwards [hR_const θ] with ω hω
    simp [id, hω]
  have hprod_int : Integrable (fun z : Θ × Ω ↦ id (W₀ + R z.2 - C)) (Q ⊗ₘ P) :=
    (integrable_const (W₀ + Rconst - C)).congr hae_prod.symm
  have hpoint_gain : ∀ θ, pointwiseUtilityGain P id W₀ C R θ = Rconst := fun θ ↦ by
    rw [pointwiseUtilityGain_def]
    have hae : (fun ω ↦ id (W₀ + R ω - C)) =ᵐ[P θ] fun _ ↦ W₀ + Rconst - C := by
      filter_upwards [hR_const θ] with ω hω
      simp [id, hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    dsimp [id]
    ring
  have hcomp_gain : compositeUtilityGain P Q id W₀ C R = Rconst := by
    rw [compositeUtilityGain_def]
    simp_rw [hpoint_gain]
    simp [probReal_univ]
  exact ⟨hpoint_int, hprod_int, hpoint_gain, hcomp_gain⟩

private lemma isStochasticallyMonotoneReward_const {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) [IsMarkovKernel P]
    {R : Ω → ℝ} {Rconst : ℝ} (hR_const : ∀ θ, R =ᵐ[P θ] fun _ ↦ Rconst) :
    IsStochasticallyMonotoneReward H P R := by
  rw [isStochasticallyMonotoneReward_iff]
  intro a _ b _ r
  have hma : (P a) {ω | r ≤ R ω} = if r ≤ Rconst then 1 else 0 := by
    have hae : {ω | r ≤ R ω} =ᵐ[P a] (if r ≤ Rconst then (univ : Set Ω) else ∅) := by
      filter_upwards [hR_const a] with ω hω
      by_cases hr : r ≤ Rconst <;> simp [hω, hr]
    rw [measure_congr hae]
    split_ifs <;> simp
  have hmb : (P b) {ω | r ≤ R ω} = if r ≤ Rconst then 1 else 0 := by
    have hae : {ω | r ≤ R ω} =ᵐ[P b] (if r ≤ Rconst then (univ : Set Ω) else ∅) := by
      filter_upwards [hR_const b] with ω hω
      by_cases hr : r ≤ Rconst <;> simp [hω, hr]
    rw [measure_congr hae]
    split_ifs <;> simp
  rw [hma, hmb]

/-- Unconditional Bayes FDR upper bound for a simple-versus-simple hypothesis test
(`H.nullSet = {θ₀}`, `H.altSet = {θ₁}`), linear utility `id`, and a.s. constant reward `R = Rconst`:
given measurable `X` and `R`, `HasCondIndepEvidenceReward P X R`, `0 < C < Rconst`,
`∀ θ, R =ᵐ[P θ] fun _ ↦ Rconst`, `approvalProb P X θ₀ τ < approvalProb P X θ₁ τ`, and an opt-in
probability measure `Q`, proves
`bayesFDR H P Q X τ ≤ (β₀ * Rconst / C) * ((β₁ * Rconst - C) / ((β₁ - β₀) * Rconst))`
for arbitrary `τ : ℝ`. -/
theorem corLinearBound_partOne {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω}
    [IsMarkovKernel P] {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁})
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hIndep : HasCondIndepEvidenceReward P X R)
    {W₀ C Rconst : ℝ} (hC : 0 < C) (hCR : C < Rconst)
    (hR_const : ∀ θ, R =ᵐ[P θ] fun _ ↦ Rconst)
    {τ : ℝ} (hpow : approvalProb P X θ₀ τ < approvalProb P X θ₁ τ)
    (Q : Measure Θ) [IsProbabilityMeasure Q] (hopt : OptsIn P Q id W₀ C X R τ) :
    bayesFDR H P Q X τ ≤
      (approvalProb P X θ₀ τ * Rconst / C) *
        ((approvalProb P X θ₁ τ * Rconst - C) /
          ((approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * Rconst)) := by
  let instSing : MeasurableSingletonClass Θ := H.measurableSingletonClass_of_singletons h₀ h₁
  have hR_pos : 0 < Rconst := lt_trans hC hCR
  have hboundI_eq :
      knownBetaBound (approvalProb P X θ₀ τ) (approvalProb P X θ₁ τ) Rconst Rconst C =
        (approvalProb P X θ₀ τ * Rconst / C) *
          ((approvalProb P X θ₁ τ * Rconst - C) /
            ((approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * Rconst)) := by
    rw [knownBetaBound_def]
    have hCne : C ≠ 0 := ne_of_gt hC
    have hRne : Rconst ≠ 0 := ne_of_gt hR_pos
    have hβdiff : approvalProb P X θ₁ τ - approvalProb P X θ₀ τ ≠ 0 := ne_of_gt (sub_pos.mpr hpow)
    field_simp [hCne, hRne, hβdiff]
    ring
  rw [← hboundI_eq]
  by_cases hnondeg : approvalProb P X θ₀ τ * Rconst ≤ C
  · have hQ_eq := eq_mixturePrior_dirac_of_singletons H h₀ h₁ Q
    set q₀ : ℝ := H.priorNullProb Q
    have hq₀ : q₀ ∈ Icc 0 1 := H.priorNullProb_mem_Icc Q
    have hQ₀ : (Measure.dirac θ₀) H.nullSet = 1 := by simp [h₀]
    have hQ₁ : (Measure.dirac θ₁) H.altSet = 1 := by simp [h₁]
    have hStoch := isStochasticallyMonotoneReward_const H P hR_const
    have hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω := fun θ ↦ by
      filter_upwards [hR_const θ] with ω hω
      linarith
    obtain ⟨hint, hint₀, _, hΔ₀⟩ := linear_constReward_gains P (Measure.dirac θ₀) hR hR_const
    obtain ⟨_, hint₁, _, hΔ₁⟩ := linear_constReward_gains P (Measure.dirac θ₁) hR hR_const
    have hΔdeny_eq : denyUtilityLoss id W₀ C = C := by
      rw [denyUtilityLoss_def]; dsimp [id]; ring
    have hcov₀ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P id W₀ C X R θ₀ τ
    have hcov₁ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P id W₀ C X R θ₁ τ
    have hβ₀_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₀ τ
    have hβ₁_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₁ τ
    have hopt_mix : OptsIn P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁))
        id W₀ C X R τ := by rwa [← hQ_eq]
    have hthm := thmBound_upper hQ₀ hQ₁ hX hR hStoch hIndep monotoneOn_id τ hR_nn hint hint₀
      hint₁ hcov₀ hcov₁ (by simpa [hβ₀_eq, hβ₁_eq] using hpow) (by simpa [hΔ₁] using hR_pos)
      (by simpa [hβ₀_eq, hΔ₀, hΔdeny_eq] using hnondeg) hq₀ hopt_mix
    simpa [← hQ_eq, hβ₀_eq, hβ₁_eq, hΔ₀, hΔ₁, hΔdeny_eq] using hthm
  · have hlt : C < approvalProb P X θ₀ τ * Rconst := not_le.mp hnondeg
    have hge1 : 1 ≤ knownBetaBound (approvalProb P X θ₀ τ) (approvalProb P X θ₁ τ)
        Rconst Rconst C := by
      rw [hboundI_eq]
      have hden_pos : 0 < (approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * C :=
        mul_pos (sub_pos.mpr hpow) hC
      have heq : (approvalProb P X θ₀ τ * Rconst / C) *
          ((approvalProb P X θ₁ τ * Rconst - C) /
            ((approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * Rconst)) =
          (approvalProb P X θ₀ τ * (approvalProb P X θ₁ τ * Rconst - C)) /
            ((approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * C) := by
        have hCne : C ≠ 0 := ne_of_gt hC
        have hRne : Rconst ≠ 0 := ne_of_gt hR_pos
        have hβdiff : approvalProb P X θ₁ τ - approvalProb P X θ₀ τ ≠ 0 :=
          ne_of_gt (sub_pos.mpr hpow)
        field_simp [hCne, hRne, hβdiff]
      rw [heq, one_le_div hden_pos]
      have hdiff : approvalProb P X θ₀ τ * (approvalProb P X θ₁ τ * Rconst - C) -
          (approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * C =
          approvalProb P X θ₁ τ * (approvalProb P X θ₀ τ * Rconst - C) := by ring
      have hβ₀_nn : 0 ≤ approvalProb P X θ₀ τ := approvalProb_nonneg P X θ₀ τ
      have hβ₁_pos : 0 ≤ approvalProb P X θ₁ τ := le_of_lt (lt_of_le_of_lt hβ₀_nn hpow)
      have hnn : 0 ≤ approvalProb P X θ₁ τ * (approvalProb P X θ₀ τ * Rconst - C) :=
        mul_nonneg hβ₁_pos (sub_nonneg.mpr (le_of_lt hlt))
      linarith
    exact le_trans (bayesFDR_le_one H P Q X τ) hge1

/-- Bayes FDR upper bounds for a simple-versus-simple hypothesis test (`H.nullSet = {θ₀}`,
`H.altSet = {θ₁}`), linear utility `id`, and a.s. constant reward `R = Rconst`: given
measurable `X` and `R`, `IsSuperUniformNull H P X`, `HasCondIndepEvidenceReward P X R`,
`0 < C < Rconst`, `∀ θ, R =ᵐ[P θ] fun _ ↦ Rconst`, `τ ∈ [0, 1]`, `τ < 1`,
`approvalProb P X θ₀ τ < approvalProb P X θ₁ τ`, `τ * Rconst ≤ C`, and an opt-in probability
measure `Q`, proves `bayesFDR H P Q X τ` is at most the `β`-based rational bound and that bound is
at most `(τ * Rconst / C) * ((Rconst - C) / ((1 - τ) * Rconst))`. -/
theorem corLinearBound {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω}
    [IsMarkovKernel P] {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁})
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hSU : IsSuperUniformNull H P X) (hIndep : HasCondIndepEvidenceReward P X R)
    {W₀ C Rconst : ℝ} (hC : 0 < C) (hCR : C < Rconst)
    (hR_const : ∀ θ, R =ᵐ[P θ] fun _ ↦ Rconst)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ_lt_one : τ < 1)
    (hpow : approvalProb P X θ₀ τ < approvalProb P X θ₁ τ)
    (hnondeg : τ * Rconst ≤ C)
    (Q : Measure Θ) [IsProbabilityMeasure Q] (hopt : OptsIn P Q id W₀ C X R τ) :
    bayesFDR H P Q X τ ≤
      (approvalProb P X θ₀ τ * Rconst / C) *
        ((approvalProb P X θ₁ τ * Rconst - C) /
          ((approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * Rconst)) ∧
      (approvalProb P X θ₀ τ * Rconst / C) *
        ((approvalProb P X θ₁ τ * Rconst - C) /
          ((approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * Rconst)) ≤
      (τ * Rconst / C) * ((Rconst - C) / ((1 - τ) * Rconst)) := by
  let instSing : MeasurableSingletonClass Θ := H.measurableSingletonClass_of_singletons h₀ h₁
  have hpart1 := corLinearBound_partOne h₀ h₁ hX hR hIndep hC hCR hR_const hpow Q hopt
  have hQ_eq := eq_mixturePrior_dirac_of_singletons H h₀ h₁ Q
  set q₀ : ℝ := H.priorNullProb Q
  have hq₀ : q₀ ∈ Icc 0 1 := H.priorNullProb_mem_Icc Q
  have hθ₀_mem : θ₀ ∈ H.nullSet := by simp [h₀]
  have hR_pos : 0 < Rconst := lt_trans hC hCR
  have hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω := fun θ ↦ by
    filter_upwards [hR_const θ] with ω hω
    linarith
  obtain ⟨_, hint₀, _, hΔ₀⟩ := linear_constReward_gains P (Measure.dirac θ₀) hR hR_const
  obtain ⟨_, hint₁, _, hΔ₁⟩ := linear_constReward_gains P (Measure.dirac θ₁) hR hR_const
  have hcov₀ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P id W₀ C X R θ₀ τ
  have hcov₁ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P id W₀ C X R θ₁ τ
  have hβ₀_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₀ τ
  have hβ₁_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₁ τ
  have hβ₀_le_τ : approvalProb P X θ₀ τ ≤ τ := (isSuperUniformNull_iff.mp hSU) θ₀ hθ₀_mem τ hτ
  have hβ₁_le_one : approvalProb P X θ₁ τ ≤ 1 := approvalProb_le_one P X θ₁ τ
  have hβ₀_nn : 0 ≤ approvalProb P X θ₀ τ := approvalProb_nonneg P X θ₀ τ
  have hopt_mix : OptsIn P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁))
      id W₀ C X R τ := by rwa [← hQ_eq]
  have hΔdeny_eq : denyUtilityLoss id W₀ C = C := by
    rw [denyUtilityLoss_def]; dsimp [id]; ring
  have hslope :
      compositeApprovalProb P (Measure.dirac θ₀) X τ *
          compositeUtilityGain P (Measure.dirac θ₀) id W₀ C R ≤
        compositeApprovalProb P (Measure.dirac θ₁) X τ *
          compositeUtilityGain P (Measure.dirac θ₁) id W₀ C R := by
    rw [hβ₀_eq, hβ₁_eq, hΔ₀, hΔ₁]
    exact mul_le_mul_of_nonneg_right (le_of_lt hpow) (le_of_lt hR_pos)
  have hideal : C ≤ approvalProb P X θ₁ τ * Rconst := by
    have hi := idealOptIn_of_optsIn (Measure.dirac θ₀) (Measure.dirac θ₁) hX hR hIndep
      monotoneOn_id τ hR_nn hint₀ hint₁ hcov₀ hcov₁ hq₀ hopt_mix hslope
    simpa [hβ₁_eq, hΔ₁, hΔdeny_eq] using hi
  have hmono := knownBetaBound_mono hβ₀_nn hβ₀_le_τ hβ₁_le_one hpow hτ_lt_one (le_of_lt hR_pos)
    le_rfl le_rfl le_rfl le_rfl hC hideal hnondeg
  have hCne : C ≠ 0 := ne_of_gt hC
  have hRne : Rconst ≠ 0 := ne_of_gt hR_pos
  have hβdiff : approvalProb P X θ₁ τ - approvalProb P X θ₀ τ ≠ 0 := ne_of_gt (sub_pos.mpr hpow)
  have hτne : 1 - τ ≠ 0 := ne_of_gt (sub_pos.mpr hτ_lt_one)
  have hI_simp :
      knownBetaBound (approvalProb P X θ₀ τ) (approvalProb P X θ₁ τ) Rconst Rconst C =
        (approvalProb P X θ₀ τ * Rconst / C) *
          ((approvalProb P X θ₁ τ * Rconst - C) /
            ((approvalProb P X θ₁ τ - approvalProb P X θ₀ τ) * Rconst)) := by
    rw [knownBetaBound_def]; field_simp [hCne, hRne, hβdiff]; ring
  have hII_simp :
      knownBetaBound τ 1 Rconst Rconst C =
        (τ * Rconst / C) * ((Rconst - C) / ((1 - τ) * Rconst)) := by
    rw [knownBetaBound_def]; field_simp [hCne, hRne, hτne]; ring
  rw [hI_simp, hII_simp] at hmono
  exact ⟨hpart1, hmono⟩

/-- Whenever `0 < C < Rconst` and `0 ≤ τ ≤ C / Rconst`,
`(τ * Rconst / C) * ((Rconst - C) / (Rconst - τ * Rconst)) ≤ τ * (Rconst / C)`. -/
theorem linearBound_chain {τ C Rconst : ℝ} (hC : 0 < C) (hCR : C < Rconst)
    (hτ₀ : 0 ≤ τ) (hτ_ub : τ ≤ C / Rconst) :
    (τ * Rconst / C) * ((Rconst - C) / (Rconst - τ * Rconst)) ≤ τ * (Rconst / C) := by
  have hR_pos : 0 < Rconst := lt_trans hC hCR
  have hτ_lt_one : τ < 1 := lt_of_le_of_lt hτ_ub ((div_lt_one hR_pos).mpr hCR)
  have hden_pos : 0 < Rconst - τ * Rconst := by
    have : τ * Rconst < Rconst := (mul_lt_iff_lt_one_left hR_pos).mpr hτ_lt_one
    linarith
  have hfrac_le : (Rconst - C) / (Rconst - τ * Rconst) ≤ 1 := by
    rw [div_le_one hden_pos]
    have hτR : τ * Rconst ≤ C := (le_div_iff₀ hR_pos).mp hτ_ub
    linarith
  have hleft_nn : 0 ≤ τ * Rconst / C := by positivity
  calc
    (τ * Rconst / C) * ((Rconst - C) / (Rconst - τ * Rconst)) ≤ (τ * Rconst / C) * 1 :=
      mul_le_mul_of_nonneg_left hfrac_le hleft_nn
    _ = τ * (Rconst / C) := by ring

/-- Prior-null elicitation bounds for a simple-versus-simple hypothesis test (`H.nullSet = {θ₀}`,
`H.altSet = {θ₁}`), linear utility `id`, and a.s. constant reward `R = Rconst`: given
measurable `X` and `R`, `IsSuperUniformNull H P X`, `HasCondIndepEvidenceReward P X R`,
`0 < C < Rconst`, `∀ θ, R =ᵐ[P θ] fun _ ↦ Rconst`, `τ ∈ [0, 1]`, `τ < 1`,
`approvalProb P X θ₀ τ < approvalProb P X θ₁ τ`, `τ * Rconst ≤ C`, and an opt-in probability
measure `Q`, proves
`H.priorNullProb Q ≤ (β₁ * Rconst - C) / (β₁ * Rconst - β₀ * Rconst) ≤`
`(Rconst - C) / (Rconst - τ * Rconst)`. -/
theorem linearPriorElicitation {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω}
    [IsMarkovKernel P] {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁})
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hSU : IsSuperUniformNull H P X) (hIndep : HasCondIndepEvidenceReward P X R)
    {W₀ C Rconst : ℝ} (hC : 0 < C) (hCR : C < Rconst)
    (hR_const : ∀ θ, R =ᵐ[P θ] fun _ ↦ Rconst)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ_lt_one : τ < 1)
    (hpow : approvalProb P X θ₀ τ < approvalProb P X θ₁ τ)
    (hnondeg : τ * Rconst ≤ C)
    (Q : Measure Θ) [IsProbabilityMeasure Q] (hopt : OptsIn P Q id W₀ C X R τ) :
    H.priorNullProb Q ≤
      (approvalProb P X θ₁ τ * Rconst - C) /
        (approvalProb P X θ₁ τ * Rconst - approvalProb P X θ₀ τ * Rconst) ∧
      (approvalProb P X θ₁ τ * Rconst - C) /
        (approvalProb P X θ₁ τ * Rconst - approvalProb P X θ₀ τ * Rconst) ≤
      (Rconst - C) / (Rconst - τ * Rconst) := by
  let instSing : MeasurableSingletonClass Θ := H.measurableSingletonClass_of_singletons h₀ h₁
  have hQ_eq := eq_mixturePrior_dirac_of_singletons H h₀ h₁ Q
  set q₀ : ℝ := H.priorNullProb Q
  have hq₀ : q₀ ∈ Icc 0 1 := H.priorNullProb_mem_Icc Q
  have hQ₀ : (Measure.dirac θ₀) H.nullSet = 1 := by simp [h₀]
  have hQ₁ : (Measure.dirac θ₁) H.altSet = 1 := by simp [h₁]
  have hθ₀_mem : θ₀ ∈ H.nullSet := by simp [h₀]
  have hStoch := isStochasticallyMonotoneReward_const H P hR_const
  have hR_pos : 0 < Rconst := lt_trans hC hCR
  have hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω := fun θ ↦ by
    filter_upwards [hR_const θ] with ω hω
    linarith
  obtain ⟨hint, hint₀, _, hΔ₀⟩ := linear_constReward_gains P (Measure.dirac θ₀) hR hR_const
  obtain ⟨_, hint₁, _, hΔ₁⟩ := linear_constReward_gains P (Measure.dirac θ₁) hR hR_const
  have hΔdeny_eq : denyUtilityLoss id W₀ C = C := by
    rw [denyUtilityLoss_def]; dsimp [id]; ring
  have hcov₀ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P id W₀ C X R θ₀ τ
  have hcov₁ := @hasUncorrelatedRegimeGain_dirac Θ _ instSing _ _ P id W₀ C X R θ₁ τ
  have hβ₀_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₀ τ
  have hβ₁_eq := @compositeApprovalProb_dirac Θ _ instSing _ _ P X θ₁ τ
  have hopt_mix : OptsIn P (mixturePrior q₀ (Measure.dirac θ₀) (Measure.dirac θ₁))
      id W₀ C X R τ := by rwa [← hQ_eq]
  have h1 := propPriorElicit_partOne hQ₀ hQ₁ hX hR hStoch hIndep monotoneOn_id τ hR_nn hint
    hint₀ hint₁ hcov₀ hcov₁ (by simpa [hβ₀_eq, hβ₁_eq] using hpow) (by simpa [hΔ₁] using hR_pos)
    hq₀ hopt_mix
  rw [hβ₀_eq, hβ₁_eq, hΔ₀, hΔ₁, hΔdeny_eq, priorNullBound_def] at h1
  have hβ₀_nn : 0 ≤ approvalProb P X θ₀ τ := approvalProb_nonneg P X θ₀ τ
  have hβ₀_le_τ : approvalProb P X θ₀ τ ≤ τ := (isSuperUniformNull_iff.mp hSU) θ₀ hθ₀_mem τ hτ
  have hβ₁_le_one : approvalProb P X θ₁ τ ≤ 1 := approvalProb_le_one P X θ₁ τ
  have hsub_pos : 0 < approvalProb P X θ₁ τ * Rconst - approvalProb P X θ₀ τ * Rconst := by
    nlinarith
  have hsub_pos' : 0 < 1 * Rconst - τ * Rconst := by
    have : τ * Rconst < Rconst := (mul_lt_iff_lt_one_left hR_pos).mpr hτ_lt_one
    linarith
  have hslope :
      compositeApprovalProb P (Measure.dirac θ₀) X τ *
          compositeUtilityGain P (Measure.dirac θ₀) id W₀ C R ≤
        compositeApprovalProb P (Measure.dirac θ₁) X τ *
          compositeUtilityGain P (Measure.dirac θ₁) id W₀ C R := by
    rw [hβ₀_eq, hβ₁_eq, hΔ₀, hΔ₁]
    exact mul_le_mul_of_nonneg_right (le_of_lt hpow) (le_of_lt hR_pos)
  have hideal : C ≤ approvalProb P X θ₁ τ * Rconst := by
    have hi := idealOptIn_of_optsIn (Measure.dirac θ₀) (Measure.dirac θ₁) hX hR hIndep
      monotoneOn_id τ hR_nn hint₀ hint₁ hcov₀ hcov₁ hq₀ hopt_mix hslope
    simpa [hβ₁_eq, hΔ₁, hΔdeny_eq] using hi
  have h2 := priorNullBound_mono hβ₀_nn hβ₀_le_τ hβ₁_le_one (le_of_lt hR_pos) le_rfl
    (le_of_lt hR_pos) le_rfl hsub_pos hsub_pos' hideal hnondeg
  rw [priorNullBound_def, priorNullBound_def, one_mul] at h2
  exact ⟨h1, h2⟩

/-! ### Gaussian mean testing example (Section 3.1.3, `main.tex:705-718`) -/

/-- Standard-normal upper-tail `p`-value `X(z) = 1 - cdf (gaussianReal 0 1) z`. -/
def gaussianMeanPValue (z : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) z

theorem gaussianMeanPValue_def (z : ℝ) :
    gaussianMeanPValue z = 1 - cdf (gaussianReal 0 1) z := by rfl

private lemma gaussianReal_one_real_Ici_eq_Ioi (m x : ℝ) :
    (gaussianReal m 1).real (Ici x) = (gaussianReal m 1).real (Ioi x) := by
  have hnull : NullSingletonClass (gaussianReal m 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hsing : (gaussianReal m 1) {x} = 0 := measure_singleton x
  have hdisj : Disjoint (Ioi x) {x} := disjoint_singleton_right.mpr (by simp)
  have hunion : Ioi x ∪ {x} = Ici x := by
    ext y; simp [le_iff_lt_or_eq]
  rw [← hunion, measureReal_union hdisj (MeasurableSet.singleton x)]
  simp [Measure.real, hsing]

private lemma approvalSet_gaussianMeanPValue_eq {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    approvalSet gaussianMeanPValue τ = Ici (stdNormalUpperQuantile τ) := by
  ext z
  simp only [mem_approvalSet_iff, gaussianMeanPValue_def, mem_Ici]
  have hstrict := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hcdf := cdf_gaussianReal_stdNormalUpperQuantile hτ₀ hτ₁
  constructor
  · intro hz
    have hge : 1 - τ ≤ cdf (gaussianReal 0 1) z := by linarith
    rw [← hcdf] at hge
    exact hstrict.le_iff_le.mp hge
  · intro hz
    have hge : cdf (gaussianReal 0 1) (stdNormalUpperQuantile τ) ≤ cdf (gaussianReal 0 1) z :=
      hstrict.monotone hz
    rw [hcdf] at hge
    linarith

/-- Under the null `θ = 0`, the Gaussian mean `p`-value `X(Z) = 1 - Φ(Z)` satisfies
`P_{N(0, 1)}(X ≤ τ) = τ` for all `τ ∈ (0, 1)`. -/
theorem gaussianMean_nullApprovalProb_eq {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    (gaussianReal 0 1).real (approvalSet gaussianMeanPValue τ) = τ := by
  rw [approvalSet_gaussianMeanPValue_eq hτ₀ hτ₁, gaussianReal_one_real_Ici_eq_Ioi,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero, NNReal.coe_one,
    Real.sqrt_one, div_one, zero_sub, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    cdf_gaussianReal_stdNormalUpperQuantile hτ₀ hτ₁]
  ring

/-- The Gaussian mean `p`-value `X(z) = 1 - Φ(z)` is super-uniform under `N(0, 1)` on all of
`[0, 1]` (exact on `(0, 1)`, zero at `τ = 0`, at most `1` at `τ = 1`). -/
theorem gaussianMean_isSuperUniformNull {θ₁ : ℝ} :
    IsSuperUniformNull (HypothesisPartition.twoPoint)
      (Kernel.ofFunOfCountable fun b ↦ gaussianReal (if b then θ₁ else 0) 1)
      gaussianMeanPValue := by
  rw [isSuperUniformNull_iff]
  intro b hb τ hτ
  have hb' : b = false := by simpa using hb
  subst hb'
  rw [approvalProb_def]
  change (gaussianReal 0 1).real (approvalSet gaussianMeanPValue τ) ≤ τ
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ₀
  · have hempty : approvalSet gaussianMeanPValue 0 = ∅ := by
      ext z
      simp only [mem_approvalSet_iff, gaussianMeanPValue_def, mem_empty_iff_false, iff_false]
      linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z]
    simp [hempty]
  · rcases eq_or_lt_of_le hτ.2 with rfl | hτ₁
    · exact measureReal_le_one
    · rw [gaussianMean_nullApprovalProb_eq hτ₀ hτ₁]

/-- Exact power of the Gaussian mean test for any real shift `θ₁ : ℝ` and level `τ ∈ (0, 1)`:
`(gaussianReal θ₁ 1).real (approvalSet gaussianMeanPValue τ) =`
`1 - cdf (gaussianReal 0 1) (stdNormalUpperQuantile τ - θ₁)`. -/
theorem gaussianMeanTestPower_eq (θ₁ : ℝ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    (gaussianReal θ₁ 1).real (approvalSet gaussianMeanPValue τ) =
      1 - cdf (gaussianReal 0 1) (stdNormalUpperQuantile τ - θ₁) := by
  rw [approvalSet_gaussianMeanPValue_eq hτ₀ hτ₁, gaussianReal_one_real_Ici_eq_Ioi,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf θ₁ one_ne_zero, NNReal.coe_one,
    Real.sqrt_one, div_one, ← neg_sub (stdNormalUpperQuantile τ) θ₁,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

end Papers.arxiv_2412_16452
