module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v2), https://arxiv.org/abs/2402.00501v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00501.EntropyDivergences
public import Papers.arxiv_2402_00501.NormalizationFunction

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Properties of the Normalization Function, KL Closed Form, and Eq. (22)

This module formalizes Section IV-B and IV-C of `arXiv:2402.00501v2` (Lemma 2, the KL
normalization function, Eq. (22), and their repaired statements and counterexamples), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2402_00501.strictMonoOn_normalizationFun_of_pos`,
  `Papers.arxiv_2402_00501.strictMonoOn_aeNormalizationFun_of_pos_ae`,
  `Papers.arxiv_2402_00501.abs_aeNormalizationFun_div_sub_le_ae`,
  `Papers.arxiv_2402_00501.continuousOn_normalizationFun_of_lowerBdd`,
  `Papers.arxiv_2402_00501.continuousOn_aeNormalizationFun_of_lowerBdd_ae`,
  `Papers.arxiv_2402_00501.continuousOn_normalizationFun_of_Iio_of_pos_ae`,
  `Papers.arxiv_2402_00501.continuousOn_aeNormalizationFun_of_Iio_of_pos_ae`,
  `Papers.arxiv_2402_00501.revKL_normalizationFun_strictMonoOn`,
  `Papers.arxiv_2402_00501.revKL_aeNormalizationFun_strictMonoOn`,
  `Papers.arxiv_2402_00501.revKL_normalizationFun_continuousOn`,
  `Papers.arxiv_2402_00501.revKL_aeNormalizationFun_continuousOn`,
  `Papers.arxiv_2402_00501.revKLLambdaOfT_strictMonoOn_ae`:
  repaired monotonicity and continuity of $N_{Q, \boldsymbol{z}}$ (Lemma 2).
- `Papers.arxiv_2402_00501.kl_isNormalizingBeta`,
  `Papers.arxiv_2402_00501.kl_permissibleLambdaSet_eq_Ioi`,
  `Papers.arxiv_2402_00501.kl_normalizationFun_eq`,
  `Papers.arxiv_2402_00501.kl_normalizationFun_strictAntiOn`,
  `Papers.arxiv_2402_00501.lemm_InfDevKfDR_counterexample_kl`:
  closed-form KL normalization function, strict antitonicity on $(0, \infty)$, and counterexample
  to Lemma 2.
- `Papers.arxiv_2402_00501.shiftedRevKlGen`,
  `Papers.arxiv_2402_00501.eq22_normalizationFun_tStar_counterexample`,
  `Papers.arxiv_2402_00501.eq22_repaired_least_eq_inf`:
  counterexample to printed Eq. (22) and repaired inverse identity $N(\lambda^\star) = t^\star$.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section IV
(`\label{sec:analysisRegFact}`, Eq. (22), Lemma 2 `\label{lemm_InfDevKfDR}`).

## Formalization Notes

See `Papers/arxiv_2402_00501/README.md` for Sections 2 and 3 documenting the Lemma 2 monotonicity
direction and printed Eq. (22) discrepancies.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

variable {M : Type*} [MeasurableSpace M]

private lemma integral_pos_of_ae_pos' {Q : Measure M} [IsProbabilityMeasure Q]
    {g : M → ℝ} (hg_int : Integrable g Q) (hg_pos : ∀ᵐ θ ∂Q, 0 < g θ) :
    0 < ∫ θ, g θ ∂Q := by
  by_contra hnot_pos
  push Not at hnot_pos
  have hzero : ∫ θ, g θ ∂Q = 0 :=
    le_antisymm hnot_pos (integral_nonneg_of_ae (hg_pos.mono fun _ h ↦ h.le))
  have hae_zero : g =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hg_pos.mono fun _ h ↦ h.le) hg_int).mp hzero
  have hfalse : ∀ᵐ θ ∂Q, False := by
    filter_upwards [hae_zero, hg_pos] with θ h0 hp
    exact hp.ne' h0
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  exact IsProbabilityMeasure.ne_zero Q hfalse

/-! ### Section IV-B: Repaired Monotonicity and Continuity of $N_{Q, \boldsymbol{z}}$ (Lemma 2) -/

private lemma strictMonoOn_of_isNormalizingBetaAE {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {N : ℝ → ℝ}
    {gam₁ gam₂ : ℝ} (hmono : StrictMonoOn fDerivInv S)
    (hgam₁ : 0 < gam₁) (hgam₂ : 0 < gam₂)
    (hN₁ : IsNormalizingBetaAE Q L fDerivInv gam₁ (N gam₁))
    (hN₂ : IsNormalizingBetaAE Q L fDerivInv gam₂ (N gam₂))
    (hpos : ∀ᵐ θ ∂Q, 0 < N gam₁ + L θ)
    (hS₁ : ∀ᵐ θ ∂Q, -(N gam₁ + L θ) / gam₁ ∈ S)
    (hS₂ : ∀ᵐ θ ∂Q, -(N gam₂ + L θ) / gam₂ ∈ S)
    (hlt : gam₁ < gam₂) :
    N gam₁ < N gam₂ := by
  by_contra hnot_lt
  push Not at hnot_lt
  refine not_ae_arg_lt_of_isNormalizingBetaAE hmono hN₁ hN₂ hS₁ hS₂ ?_
  filter_upwards [hpos] with θ hθ
  have h1 : (N gam₁ + L θ) / gam₂ < (N gam₁ + L θ) / gam₁ :=
    div_lt_div_of_pos_left hθ hgam₁ hlt
  have h2 : (N gam₂ + L θ) / gam₂ ≤ (N gam₁ + L θ) / gam₂ :=
    div_le_div_of_nonneg_right (by linarith) hgam₂.le
  rw [neg_div, neg_div]
  linarith

/-- **Repaired strict monotonicity of $N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}$ in the $Q$-a.e.
positive-shifted regime (`StrictMonoOn` form)**. -/
theorem strictMonoOn_aeNormalizationFun_of_pos_ae {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {gam₁ gam₂ : ℝ}
    (hmono : StrictMonoOn fDerivInv S)
    (hgam₁ : gam₁ ∈ aePermissibleLambdaSet Q L fDerivInv)
    (hgam₂ : gam₂ ∈ aePermissibleLambdaSet Q L fDerivInv)
    (hpos : ∀ᵐ θ ∂Q, 0 < aeNormalizationFun Q L fDerivInv gam₁ + L θ)
    (hS₁ : ∀ᵐ θ ∂Q, -(aeNormalizationFun Q L fDerivInv gam₁ + L θ) / gam₁ ∈ S)
    (hS₂ : ∀ᵐ θ ∂Q, -(aeNormalizationFun Q L fDerivInv gam₂ + L θ) / gam₂ ∈ S)
    (hlt : gam₁ < gam₂) :
    aeNormalizationFun Q L fDerivInv gam₁ < aeNormalizationFun Q L fDerivInv gam₂ :=
  strictMonoOn_of_isNormalizingBetaAE hmono (mem_aePermissibleLambdaSet_iff.mp hgam₁).1
    (mem_aePermissibleLambdaSet_iff.mp hgam₂).1
    (aeNormalizationFun_spec hgam₁) (aeNormalizationFun_spec hgam₂) hpos hS₁ hS₂ hlt

/-- **Repaired strict monotonicity of $N_{Q, \boldsymbol{z}}$ in the $Q$-a.e. positive-shifted
regime (`StrictMonoOn` form)**. -/
theorem strictMonoOn_normalizationFun_of_pos_ae [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {gam₁ gam₂ : ℝ}
    (hmono : StrictMonoOn fDerivInv S)
    (hgam₁ : gam₁ ∈ permissibleLambdaSet Q L fDerivInv)
    (hgam₂ : gam₂ ∈ permissibleLambdaSet Q L fDerivInv)
    (hpos : ∀ᵐ θ ∂Q, 0 < normalizationFun Q L fDerivInv gam₁ + L θ)
    (hS₁ : ∀ᵐ θ ∂Q, -(normalizationFun Q L fDerivInv gam₁ + L θ) / gam₁ ∈ S)
    (hS₂ : ∀ᵐ θ ∂Q, -(normalizationFun Q L fDerivInv gam₂ + L θ) / gam₂ ∈ S)
    (hlt : gam₁ < gam₂) :
    normalizationFun Q L fDerivInv gam₁ < normalizationFun Q L fDerivInv gam₂ :=
  strictMonoOn_of_isNormalizingBetaAE hmono (mem_permissibleLambdaSet_iff.mp hgam₁).1
    (mem_permissibleLambdaSet_iff.mp hgam₂).1
    (normalizationFun_spec hgam₁).toAE (normalizationFun_spec hgam₂).toAE hpos hS₁ hS₂ hlt

/-- **Repaired strict monotonicity of $N_{Q, \boldsymbol{z}}$ (`StrictMonoOn` pointwise form)**. -/
theorem strictMonoOn_normalizationFun_of_pos [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {gam₁ gam₂ : ℝ}
    (hmono : StrictMonoOn fDerivInv S)
    (hgam₁ : gam₁ ∈ permissibleLambdaSet Q L fDerivInv)
    (hgam₂ : gam₂ ∈ permissibleLambdaSet Q L fDerivInv)
    (hpos : ∀ θ, 0 < normalizationFun Q L fDerivInv gam₁ + L θ)
    (hS₁ : ∀ θ, -(normalizationFun Q L fDerivInv gam₁ + L θ) / gam₁ ∈ S)
    (hS₂ : ∀ θ, -(normalizationFun Q L fDerivInv gam₂ + L θ) / gam₂ ∈ S)
    (hlt : gam₁ < gam₂) :
    normalizationFun Q L fDerivInv gam₁ < normalizationFun Q L fDerivInv gam₂ :=
  strictMonoOn_normalizationFun_of_pos_ae hmono hgam₁ hgam₂
    (Filter.Eventually.of_forall hpos) (Filter.Eventually.of_forall hS₁)
    (Filter.Eventually.of_forall hS₂) hlt

/-- **Repaired strict monotonicity of $N_{Q, \boldsymbol{z}}$ (`StrictMono` form)**. -/
theorem strictMono_normalizationFun_of_pos [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {gam₁ gam₂ : ℝ} (hmono : StrictMono fDerivInv)
    (hgam₁ : gam₁ ∈ permissibleLambdaSet Q L fDerivInv)
    (hgam₂ : gam₂ ∈ permissibleLambdaSet Q L fDerivInv)
    (hpos : ∀ᵐ θ ∂Q, 0 < normalizationFun Q L fDerivInv gam₁ + L θ)
    (hlt : gam₁ < gam₂) :
    normalizationFun Q L fDerivInv gam₁ < normalizationFun Q L fDerivInv gam₂ :=
  strictMonoOn_normalizationFun_of_pos_ae (S := Set.univ) (fun _ _ _ _ h ↦ hmono h)
    hgam₁ hgam₂ hpos (Filter.Eventually.of_forall fun _ ↦ trivial)
    (Filter.Eventually.of_forall fun _ ↦ trivial) hlt

private lemma abs_div_sub_le_of_isNormalizingBetaAE {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {N : ℝ → ℝ}
    {m M_ub gam₁ gam₂ : ℝ} (hmono : StrictMonoOn fDerivInv S)
    (hL : ∀ᵐ θ ∂Q, m ≤ L θ ∧ L θ ≤ M_ub)
    (hN₁ : IsNormalizingBetaAE Q L fDerivInv gam₁ (N gam₁))
    (hN₂ : IsNormalizingBetaAE Q L fDerivInv gam₂ (N gam₂))
    (hS₁ : ∀ᵐ θ ∂Q, -(N gam₁ + L θ) / gam₁ ∈ S)
    (hS₂ : ∀ᵐ θ ∂Q, -(N gam₂ + L θ) / gam₂ ∈ S) :
    |N gam₁ / gam₁ - N gam₂ / gam₂| ≤ max |m| |M_ub| * |1 / gam₁ - 1 / gam₂| := by
  set t₁ := N gam₁
  set t₂ := N gam₂
  have hnot_all_lt := not_ae_arg_lt_of_isNormalizingBetaAE hmono hN₁ hN₂ hS₁ hS₂
  have hnot_all_gt := not_ae_arg_lt_of_isNormalizingBetaAE hmono hN₂ hN₁ hS₂ hS₁
  have hex₁ : ∃ θ, (m ≤ L θ ∧ L θ ≤ M_ub) ∧ ¬ (-(t₁ + L θ) / gam₁ < -(t₂ + L θ) / gam₂) := by
    by_contra hno
    push Not at hno
    exact hnot_all_lt (hL.mono fun θ hθ ↦ hno θ hθ)
  have hex₂ : ∃ θ, (m ≤ L θ ∧ L θ ≤ M_ub) ∧ ¬ (-(t₂ + L θ) / gam₂ < -(t₁ + L θ) / gam₁) := by
    by_contra hno
    push Not at hno
    exact hnot_all_gt (hL.mono fun θ hθ ↦ hno θ hθ)
  rcases hex₁ with ⟨θ₁, hL₁, hθ₁⟩
  rcases hex₂ with ⟨θ₂, hL₂, hθ₂⟩
  push Not at hθ₁ hθ₂
  have hL_abs : ∀ {x : ℝ}, m ≤ x ∧ x ≤ M_ub → |x| ≤ max |m| |M_ub| := fun {x} hx ↦ abs_le.mpr
    ⟨le_trans (neg_le_neg (le_max_left |m| |M_ub|)) (le_trans (neg_abs_le m) hx.1),
      le_trans hx.2 (le_trans (le_abs_self M_ub) (le_max_right |m| |M_ub|))⟩
  have hrel₁ : t₁ / gam₁ - t₂ / gam₂ ≤ L θ₁ * (1 / gam₂ - 1 / gam₁) := by
    have hdiv₁ : -(t₁ + L θ₁) / gam₁ = -(t₁ / gam₁) - L θ₁ * (1 / gam₁) := by ring
    have hdiv₂ : -(t₂ + L θ₁) / gam₂ = -(t₂ / gam₂) - L θ₁ * (1 / gam₂) := by ring
    linarith
  have hrel₂ : L θ₂ * (1 / gam₂ - 1 / gam₁) ≤ t₁ / gam₁ - t₂ / gam₂ := by
    have hdiv₁ : -(t₁ + L θ₂) / gam₁ = -(t₁ / gam₁) - L θ₂ * (1 / gam₁) := by ring
    have hdiv₂ : -(t₂ + L θ₂) / gam₂ = -(t₂ / gam₂) - L θ₂ * (1 / gam₂) := by ring
    linarith
  have hub₁ : L θ₁ * (1 / gam₂ - 1 / gam₁) ≤ max |m| |M_ub| * |1 / gam₁ - 1 / gam₂| :=
    calc L θ₁ * (1 / gam₂ - 1 / gam₁)
        ≤ |L θ₁ * (1 / gam₂ - 1 / gam₁)| := le_abs_self _
      _ = |L θ₁| * |1 / gam₁ - 1 / gam₂| := by rw [abs_mul, abs_sub_comm]
      _ ≤ max |m| |M_ub| * |1 / gam₁ - 1 / gam₂| :=
        mul_le_mul_of_nonneg_right (hL_abs hL₁) (abs_nonneg _)
  have hlb₂ : -(max |m| |M_ub| * |1 / gam₁ - 1 / gam₂|) ≤ L θ₂ * (1 / gam₂ - 1 / gam₁) := by
    have h : -(L θ₂ * (1 / gam₂ - 1 / gam₁)) ≤ max |m| |M_ub| * |1 / gam₁ - 1 / gam₂| :=
      calc -(L θ₂ * (1 / gam₂ - 1 / gam₁))
          ≤ |L θ₂ * (1 / gam₂ - 1 / gam₁)| := neg_le_abs _
        _ = |L θ₂| * |1 / gam₁ - 1 / gam₂| := by rw [abs_mul, abs_sub_comm]
        _ ≤ max |m| |M_ub| * |1 / gam₁ - 1 / gam₂| :=
          mul_le_mul_of_nonneg_right (hL_abs hL₂) (abs_nonneg _)
    linarith
  exact abs_le.mpr ⟨le_trans hlb₂ hrel₂, le_trans hrel₁ hub₁⟩

private lemma continuousAt_integral_fDerivInv_univ {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {m t gam₀ : ℝ}
    (hmono : StrictMono fDerivInv) (hcont : Continuous fDerivInv)
    (hpos_f : ∀ u, 0 < fDerivInv u) (hL_meas : AEStronglyMeasurable L Q)
    (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ) (hgam₀ : 0 < gam₀) :
    ContinuousAt (fun gam ↦ ∫ θ, fDerivInv (-(t + L θ) / gam) ∂Q) gam₀ := by
  set M_arg : ℝ := max (-(t + m) / (gam₀ / 2)) (-(t + m) / (2 * gam₀))
  have hIoo : Set.Ioo (gam₀ / 2) (2 * gam₀) ∈ 𝓝 gam₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hsum_meas : AEStronglyMeasurable (fun θ ↦ t + L θ) Q :=
    aestronglyMeasurable_const.add hL_meas
  refine continuousAt_of_dominated (bound := fun _ ↦ fDerivInv M_arg) ?_ ?_
    (integrable_const _) ?_
  · refine Filter.Eventually.mono hIoo fun gam _ ↦ ?_
    exact hcont.comp_aestronglyMeasurable
      ((hsum_meas.aemeasurable.neg.div_const gam).aestronglyMeasurable)
  · refine Filter.Eventually.mono hIoo fun gam hgam ↦ ?_
    filter_upwards [hL_lb] with θ hm
    have hgam_pos : 0 < gam := by linarith [hgam.1]
    have hneg_le : -(t + L θ) ≤ -(t + m) := by linarith
    have harg_le : -(t + L θ) / gam ≤ M_arg := by
      have h1 : -(t + L θ) / gam ≤ -(t + m) / gam := div_le_div_of_nonneg_right hneg_le hgam_pos.le
      rcases le_total 0 (-(t + m)) with hnn | hnp
      · have h2 : -(t + m) / gam ≤ -(t + m) / (gam₀ / 2) :=
          div_le_div_of_nonneg_left hnn (by positivity) hgam.1.le
        exact h1.trans (h2.trans (le_max_left _ _))
      · have h2 : -(t + m) / gam ≤ -(t + m) / (2 * gam₀) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hinv : (2 * gam₀)⁻¹ ≤ gam⁻¹ := inv_anti₀ hgam_pos hgam.2.le
          have hneg : 0 ≤ -(-(t + m)) := by linarith
          nlinarith
        exact h1.trans (h2.trans (le_max_right _ _))
    rw [Real.norm_eq_abs, abs_of_pos (hpos_f _)]
    exact hmono.monotone harg_le
  · refine Filter.Eventually.of_forall fun θ ↦ ?_
    exact hcont.continuousAt.comp
      ((continuousAt_const.div continuousAt_id hgam₀.ne').congr
        (Filter.Eventually.of_forall fun _ ↦ rfl))

private lemma integrable_fDerivInv_univ_of_lowerBdd {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {m t gam : ℝ}
    (hmono : StrictMono fDerivInv) (hcont : Continuous fDerivInv)
    (hpos_f : ∀ u, 0 < fDerivInv u) (hL_meas : AEStronglyMeasurable L Q)
    (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ) (hgam : 0 < gam) :
    Integrable (fun θ ↦ fDerivInv (-(t + L θ) / gam)) Q := by
  have hsum_meas : AEStronglyMeasurable (fun θ ↦ t + L θ) Q :=
    aestronglyMeasurable_const.add hL_meas
  have hmeas : AEStronglyMeasurable (fun θ ↦ fDerivInv (-(t + L θ) / gam)) Q :=
    hcont.comp_aestronglyMeasurable
      ((hsum_meas.aemeasurable.neg.div_const gam).aestronglyMeasurable)
  refine (integrable_const (fDerivInv (-(t + m) / gam))).mono' hmeas ?_
  filter_upwards [hL_lb] with θ hm
  rw [Real.norm_eq_abs, abs_of_pos (hpos_f _)]
  exact hmono.monotone (div_le_div_of_nonneg_right (by linarith) hgam.le)

private lemma continuousOn_univ_of_isNormalizingBetaAE {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {N : ℝ → ℝ} {A : Set ℝ} {m : ℝ}
    (hmono : StrictMono fDerivInv) (hcont : Continuous fDerivInv)
    (hpos_f : ∀ u, 0 < fDerivInv u) (hL_meas : AEStronglyMeasurable L Q)
    (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ) (hA_pos : ∀ gam ∈ A, 0 < gam)
    (hN : ∀ gam ∈ A, IsNormalizingBetaAE Q L fDerivInv gam (N gam)) :
    ContinuousOn N A := by
  have h_dens_eq : ∀ g b, (fun θ ↦ fDerivInv (-(b + L θ) / g)) =
      ermFDROptimalDensity L fDerivInv g b :=
    fun g b ↦ funext fun θ ↦ (ermFDROptimalDensity_apply L fDerivInv g b θ).symm
  rw [Metric.continuousOn_iff]
  intro gam₀ hgam₀ ε hε
  set t₀ := N gam₀
  set t_plus := t₀ + ε
  set t_minus := t₀ - ε
  have hgam₀_pos : 0 < gam₀ := hA_pos gam₀ hgam₀
  have hN₀ := hN gam₀ hgam₀
  have hint_eq₀ : ∫ θ, fDerivInv (-(t₀ + L θ) / gam₀) ∂Q = 1 := by
    rw [h_dens_eq]; exact hN₀.integral_eq_one
  have hint₀ : Integrable (fun θ ↦ fDerivInv (-(t₀ + L θ) / gam₀)) Q := by
    rw [h_dens_eq]; exact hN₀.integrable
  have hint_plus0 : Integrable (fun θ ↦ fDerivInv (-(t_plus + L θ) / gam₀)) Q :=
    integrable_fDerivInv_univ_of_lowerBdd hmono hcont hpos_f hL_meas hL_lb hgam₀_pos
  have hint_minus0 : Integrable (fun θ ↦ fDerivInv (-(t_minus + L θ) / gam₀)) Q :=
    integrable_fDerivInv_univ_of_lowerBdd hmono hcont hpos_f hL_meas hL_lb hgam₀_pos
  have hlt_plus : ∫ θ, fDerivInv (-(t_plus + L θ) / gam₀) ∂Q < 1 := by
    rw [← hint_eq₀, ← sub_pos, ← integral_sub hint₀ hint_plus0]
    refine integral_pos_of_ae_pos' (hint₀.sub hint_plus0) (Filter.Eventually.of_forall fun θ ↦ ?_)
    exact sub_pos.mpr (hmono (div_lt_div_of_pos_right (by linarith [hε]) hgam₀_pos))
  have hgt_minus : 1 < ∫ θ, fDerivInv (-(t_minus + L θ) / gam₀) ∂Q := by
    rw [← hint_eq₀, ← sub_pos, ← integral_sub hint_minus0 hint₀]
    refine integral_pos_of_ae_pos' (hint_minus0.sub hint₀) (Filter.Eventually.of_forall fun θ ↦ ?_)
    exact sub_pos.mpr (hmono (div_lt_div_of_pos_right (by linarith [hε]) hgam₀_pos))
  have hcont_plus : ContinuousAt (fun gam ↦ ∫ θ, fDerivInv (-(t_plus + L θ) / gam) ∂Q) gam₀ :=
    continuousAt_integral_fDerivInv_univ hmono hcont hpos_f hL_meas hL_lb hgam₀_pos
  have hcont_minus : ContinuousAt (fun gam ↦ ∫ θ, fDerivInv (-(t_minus + L θ) / gam) ∂Q) gam₀ :=
    continuousAt_integral_fDerivInv_univ hmono hcont hpos_f hL_meas hL_lb hgam₀_pos
  have hnhds_plus : ∀ᶠ gam in 𝓝 gam₀, ∫ θ, fDerivInv (-(t_plus + L θ) / gam) ∂Q < 1 :=
    hcont_plus.eventually (Iio_mem_nhds hlt_plus)
  have hnhds_minus : ∀ᶠ gam in 𝓝 gam₀, 1 < ∫ θ, fDerivInv (-(t_minus + L θ) / gam) ∂Q :=
    hcont_minus.eventually (Ioi_mem_nhds hgt_minus)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hnhds_plus.and hnhds_minus)
  refine ⟨δ, hδ_pos, fun gam hgam hdist ↦ ?_⟩
  have hgam_pos : 0 < gam := hA_pos gam hgam
  have ⟨hlt_gam, hgt_gam⟩ := hδ hdist
  have hN_gam := hN gam hgam
  have hint_gam : Integrable (fun θ ↦ fDerivInv (-(N gam + L θ) / gam)) Q := by
    rw [h_dens_eq]; exact hN_gam.integrable
  have hint_eq_gam : ∫ θ, fDerivInv (-(N gam + L θ) / gam) ∂Q = 1 := by
    rw [h_dens_eq]; exact hN_gam.integral_eq_one
  have hint_plus_gam : Integrable (fun θ ↦ fDerivInv (-(t_plus + L θ) / gam)) Q :=
    integrable_fDerivInv_univ_of_lowerBdd hmono hcont hpos_f hL_meas hL_lb hgam_pos
  have hint_minus_gam : Integrable (fun θ ↦ fDerivInv (-(t_minus + L θ) / gam)) Q :=
    integrable_fDerivInv_univ_of_lowerBdd hmono hcont hpos_f hL_meas hL_lb hgam_pos
  have hN_lt : N gam < t_plus := by
    by_contra hnot
    push Not at hnot
    have hmono_int : 1 ≤ ∫ θ, fDerivInv (-(t_plus + L θ) / gam) ∂Q := by
      rw [← hint_eq_gam]
      exact integral_mono hint_gam hint_plus_gam fun θ ↦
        hmono.monotone (div_le_div_of_nonneg_right (by linarith) hgam_pos.le)
    linarith
  have hN_gt : t_minus < N gam := by
    by_contra hnot
    push Not at hnot
    have hmono_int : ∫ θ, fDerivInv (-(t_minus + L θ) / gam) ∂Q ≤ 1 := by
      rw [← hint_eq_gam]
      exact integral_mono hint_minus_gam hint_gam fun θ ↦
        hmono.monotone (div_le_div_of_nonneg_right (by linarith) hgam_pos.le)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [t_minus] at hN_gt; linarith, by dsimp [t_plus] at hN_lt; linarith⟩

private lemma continuousOn_Iio_of_isNormalizingBetaAE {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {N : ℝ → ℝ} {A : Set ℝ} {u_max : ℝ}
    (hmono : StrictMonoOn fDerivInv (Set.Iio u_max))
    (hcont : ContinuousOn fDerivInv (Set.Iio u_max))
    (hpos_f : ∀ u ∈ Set.Iio u_max, 0 < fDerivInv u)
    (htop : Tendsto fDerivInv (𝓝[<] u_max) atTop)
    (hL_meas : AEStronglyMeasurable L Q)
    (hA_pos : ∀ gam ∈ A, 0 < gam)
    (hN : ∀ gam ∈ A, IsNormalizingBetaAE Q L fDerivInv gam (N gam))
    (hpos : ∀ gam ∈ A, ∀ᵐ θ ∂Q, 0 < N gam + L θ)
    (hS : ∀ gam ∈ A, ∀ᵐ θ ∂Q, -(N gam + L θ) / gam < u_max) :
    ContinuousOn N A := by
  have h_dens_eq : ∀ g b, (fun θ ↦ fDerivInv (-(b + L θ) / g)) =
      ermFDROptimalDensity L fDerivInv g b :=
    fun g b ↦ funext fun θ ↦ (ermFDROptimalDensity_apply L fDerivInv g b θ).symm
  have hf'_meas : Measurable ((Set.Iio u_max).piecewise fDerivInv (fun _ ↦ 0)) :=
    hcont.measurable_piecewise continuousOn_const measurableSet_Iio
  have hmeas_of_lt : ∀ {gam t : ℝ}, (∀ᵐ θ ∂Q, -(t + L θ) / gam < u_max) →
      AEStronglyMeasurable (fun θ ↦ fDerivInv (-(t + L θ) / gam)) Q := by
    intro gam t hlt
    have hsum_meas : AEStronglyMeasurable (fun θ ↦ t + L θ) Q :=
      aestronglyMeasurable_const.add hL_meas
    refine ((hf'_meas.comp_aemeasurable
      (hsum_meas.aemeasurable.neg.div_const gam)).aestronglyMeasurable).congr ?_
    filter_upwards [hlt] with θ hθ
    exact Set.piecewise_eq_of_mem (Set.Iio u_max) fDerivInv (fun _ ↦ 0) (Set.mem_Iio.mpr hθ)
  have hN_mono : StrictMonoOn N A := fun _ h₁ _ h₂ hlt ↦
    strictMonoOn_of_isNormalizingBetaAE hmono (hA_pos _ h₁) (hA_pos _ h₂) (hN _ h₁) (hN _ h₂)
      (hpos _ h₁) (hS _ h₁) (hS _ h₂) hlt
  rw [Metric.continuousOn_iff]
  intro gam₀ hgam₀ ε hε
  set t₀ := N gam₀
  have hgam₀_pos : 0 < gam₀ := hA_pos gam₀ hgam₀
  have hN₀ := hN gam₀ hgam₀
  have hS₀ : ∀ᵐ θ ∂Q, -(t₀ + L θ) / gam₀ < u_max := hS gam₀ hgam₀
  have hint_eq₀ : ∫ θ, fDerivInv (-(t₀ + L θ) / gam₀) ∂Q = 1 := by
    rw [h_dens_eq]; exact hN₀.integral_eq_one
  have hint₀ : Integrable (fun θ ↦ fDerivInv (-(t₀ + L θ) / gam₀)) Q := by
    rw [h_dens_eq]; exact hN₀.integrable
  -- Right continuity: bound `N gam < t₀ + ε` near `gam₀`
  set t_plus := t₀ + ε
  set M₀ : ℝ := u_max - ε / (4 * gam₀)
  have hM₀_lt : M₀ < u_max := by dsimp [M₀]; linarith [div_pos hε (by linarith : 0 < 4 * gam₀)]
  set η_R : ℝ := min (gam₀ / 2) (ε / (2 * (|u_max| + 1)))
  have hη_R_pos : 0 < η_R := lt_min (by linarith) (div_pos hε (by positivity))
  have harg_plus_bound : ∀ {gam : ℝ}, |gam - gam₀| < η_R →
      ∀ᵐ θ ∂Q, -(t_plus + L θ) / gam < M₀ := by
    intro gam hdist
    have hgam_gt : gam₀ / 2 < gam := by
      linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1]
    have hgam_lt : gam < 2 * gam₀ := by
      linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).2]
    have hgam_pos : 0 < gam := by linarith
    have hu_diff : |u_max| * |gam - gam₀| ≤ ε / 2 := by
      have h1 : |gam - gam₀| ≤ ε / (2 * (|u_max| + 1)) :=
        (lt_of_lt_of_le hdist (min_le_right _ _)).le
      have hpos_den : 0 < |u_max| + 1 := by positivity
      calc |u_max| * |gam - gam₀|
          ≤ |u_max| * (ε / (2 * (|u_max| + 1))) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (|u_max| / (|u_max| + 1)) * (ε / 2) := by field_simp
        _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (div_le_one hpos_den).mpr (by linarith)
        _ = ε / 2 := one_mul _
    filter_upwards [hS₀] with θ hθ
    have h1 : -(t₀ + L θ) < u_max * gam₀ := (div_lt_iff₀ hgam₀_pos).mp hθ
    have h2 : u_max * (gam₀ - gam) ≤ |u_max| * |gam - gam₀| := by
      calc u_max * (gam₀ - gam)
          ≤ |u_max * (gam₀ - gam)| := le_abs_self _
        _ = |u_max| * |gam - gam₀| := by rw [abs_mul, abs_sub_comm]
    have h3 : (ε / (4 * gam₀)) * gam < ε / 2 := by
      calc (ε / (4 * gam₀)) * gam
          < (ε / (4 * gam₀)) * (2 * gam₀) :=
            mul_lt_mul_of_pos_left hgam_lt (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp [hgam₀_pos.ne']; norm_num
    have h4 : -(t_plus + L θ) < M₀ * gam := by
      dsimp [t_plus, M₀]
      nlinarith
    exact (div_lt_iff₀ hgam_pos).mpr h4
  have hint_plus0 : Integrable (fun θ ↦ fDerivInv (-(t_plus + L θ) / gam₀)) Q := by
    have hlt₀ : ∀ᵐ θ ∂Q, -(t_plus + L θ) / gam₀ < M₀ :=
      harg_plus_bound (by simpa [sub_self, abs_zero] using hη_R_pos)
    refine (integrable_const (fDerivInv M₀)).mono'
      (hmeas_of_lt (hlt₀.mono fun _ h ↦ h.trans hM₀_lt)) ?_
    filter_upwards [hlt₀] with θ hθ
    have hmem : -(t_plus + L θ) / gam₀ ∈ Set.Iio u_max := hθ.trans hM₀_lt
    rw [Real.norm_eq_abs, abs_of_pos (hpos_f _ hmem)]
    exact hmono.monotoneOn hmem hM₀_lt hθ.le
  have hlt_plus : ∫ θ, fDerivInv (-(t_plus + L θ) / gam₀) ∂Q < 1 := by
    rw [← hint_eq₀, ← sub_pos, ← integral_sub hint₀ hint_plus0]
    refine integral_pos_of_ae_pos' (hint₀.sub hint_plus0) ?_
    filter_upwards [hS₀] with θ hθ
    have hlt_arg : -(t_plus + L θ) / gam₀ < -(t₀ + L θ) / gam₀ :=
      div_lt_div_of_pos_right (by dsimp [t_plus]; linarith) hgam₀_pos
    exact sub_pos.mpr (hmono (hlt_arg.trans hθ) hθ hlt_arg)
  have hcont_plus : ContinuousAt (fun gam ↦ ∫ θ, fDerivInv (-(t_plus + L θ) / gam) ∂Q) gam₀ := by
    have hball : ∀ᶠ gam in 𝓝 gam₀, |gam - gam₀| < η_R :=
      Metric.eventually_nhds_iff.mpr ⟨η_R, hη_R_pos, fun {y} hy ↦ by
        rw [Real.dist_eq] at hy; exact hy⟩
    refine continuousAt_of_dominated (bound := fun _ ↦ fDerivInv M₀) ?_ ?_
      (integrable_const _) ?_
    · refine hball.mono fun gam hdist ↦ ?_
      exact hmeas_of_lt ((harg_plus_bound hdist).mono fun _ h ↦ h.trans hM₀_lt)
    · refine hball.mono fun gam hdist ↦ ?_
      filter_upwards [harg_plus_bound hdist] with θ hθ
      have hmem : -(t_plus + L θ) / gam ∈ Set.Iio u_max := hθ.trans hM₀_lt
      rw [Real.norm_eq_abs, abs_of_pos (hpos_f _ hmem)]
      exact hmono.monotoneOn hmem hM₀_lt hθ.le
    · filter_upwards [harg_plus_bound (gam := gam₀)
        (by rw [sub_self, abs_zero]; exact hη_R_pos)] with θ hθ
      have hmem : -(t_plus + L θ) / gam₀ ∈ Set.Iio u_max := hθ.trans hM₀_lt
      exact (hcont.continuousAt (isOpen_Iio.mem_nhds hmem)).comp
        ((continuousAt_const.div continuousAt_id hgam₀_pos.ne').congr
          (Filter.Eventually.of_forall fun _ ↦ rfl))
  obtain ⟨δ_R, hδ_R_pos, hδ_R⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_plus.eventually (Iio_mem_nhds hlt_plus)).and
      (Metric.eventually_nhds_iff.mpr ⟨η_R, hη_R_pos, fun {y} hy ↦ by
        rw [Real.dist_eq] at hy; exact hy⟩))
  -- Left continuity: bound `t₀ - ε < N gam` near `gam₀`
  have hleft_ex : ∃ δ_L > 0, ∀ gam ∈ A, |gam - gam₀| < δ_L → t₀ - ε < N gam := by
    let A_lt : Set ℝ := {gam ∈ A | gam < gam₀}
    by_cases hacc : ∀ η > 0, ∃ gam ∈ A_lt, gam₀ - η < gam
    · have hne_lt : (N '' A_lt).Nonempty := by
        obtain ⟨g0, hg0, _⟩ := hacc 1 zero_lt_one
        exact ⟨N g0, g0, hg0, rfl⟩
      have hbdd_lt : BddAbove (N '' A_lt) := ⟨t₀, by
        rintro _ ⟨g, ⟨hgA, hglt⟩, rfl⟩
        exact (hN_mono hgA hgam₀ hglt).le⟩
      set t_star : ℝ := sSup (N '' A_lt)
      have ht_star_le : t_star ≤ t₀ :=
        csSup_le hne_lt fun _ ⟨g, ⟨hgA, hglt⟩, hgb⟩ ↦ hgb ▸ (hN_mono hgA hgam₀ hglt).le
      by_cases hgap : t₀ - ε < t_star
      · obtain ⟨t₁, ⟨gam₁, ⟨hgam₁A, hgam₁_lt⟩, rfl⟩, ht₁_gt⟩ :=
          (lt_csSup_iff hbdd_lt hne_lt).mp hgap
        refine ⟨gam₀ - gam₁, by linarith, fun gam hgam hdist ↦ ?_⟩
        have hgam_gt : gam₁ < gam := by linarith [(abs_lt.mp hdist).1]
        exact ht₁_gt.trans (hN_mono hgam₁A hgam hgam_gt)
      · push Not at hgap
        have ht_star_lt : t_star < t₀ := by linarith
        exfalso
        choose gam_seq hgam_seq_mem hgam_seq_gt using fun n : ℕ ↦
          hacc (1 / ((n : ℝ) + 1)) (by positivity)
        have hgam_seq_A : ∀ n, gam_seq n ∈ A := fun n ↦ (hgam_seq_mem n).1
        have hgam_seq_lt : ∀ n, gam_seq n < gam₀ := fun n ↦ (hgam_seq_mem n).2
        have hgam_tendsto : Tendsto gam_seq atTop (𝓝 gam₀) := by
          rw [Metric.tendsto_atTop]
          intro r hr
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt hr
          refine ⟨K, fun n hn ↦ ?_⟩
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hgam_seq_lt n))]
          linarith [hgam_seq_gt n]
        have hN_tendsto : Tendsto (fun n ↦ N (gam_seq n)) atTop (𝓝 t_star) := by
          rw [Metric.tendsto_atTop]
          intro r hr
          obtain ⟨_, ⟨g', ⟨hg'A, hg'lt⟩, rfl⟩, hg'_gt⟩ :=
            (lt_csSup_iff hbdd_lt hne_lt).mp (by linarith : t_star - r < t_star)
          rw [Metric.tendsto_atTop] at hgam_tendsto
          obtain ⟨K, hK⟩ := hgam_tendsto (gam₀ - g') (by linarith)
          refine ⟨K, fun n hn ↦ ?_⟩
          have hdist_n := hK n hn
          rw [Real.dist_eq, abs_lt] at hdist_n
          have hgam_gt' : g' < gam_seq n := by linarith
          have hN_gt' : N g' < N (gam_seq n) := hN_mono hg'A (hgam_seq_A n) hgam_gt'
          have hN_le' : N (gam_seq n) ≤ t_star :=
            le_csSup hbdd_lt ⟨gam_seq n, hgam_seq_mem n, rfl⟩
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        set u_seq : ℕ → M → ℝ := fun n θ ↦ -(N (gam_seq n) + L θ) / gam_seq n
        set u_star : M → ℝ := fun θ ↦ -(t_star + L θ) / gam₀
        set u₀ : M → ℝ := fun θ ↦ -(t₀ + L θ) / gam₀
        have hu_seq_lt : ∀ᵐ θ ∂Q, ∀ n, u_seq n θ < u_max :=
          ae_all_iff.mpr fun n ↦ hS (gam_seq n) (hgam_seq_A n)
        have hu_tendsto : ∀ θ, Tendsto (fun n ↦ u_seq n θ) atTop (𝓝 (u_star θ)) := by
          intro θ
          have hnum : Tendsto (fun n ↦ -(N (gam_seq n) + L θ)) atTop (𝓝 (-(t_star + L θ))) :=
            (hN_tendsto.add tendsto_const_nhds).neg
          exact hnum.div hgam_tendsto hgam₀_pos.ne'
        set g_seq : ℕ → M → ℝ≥0∞ := fun n θ ↦ ENNReal.ofReal (fDerivInv (u_seq n θ))
        have hg_meas : ∀ n, AEMeasurable (g_seq n) Q := fun n ↦ by
          have hint_n := (hN (gam_seq n) (hgam_seq_A n)).integrable
          have hae_n : AEStronglyMeasurable (fun θ ↦ fDerivInv (u_seq n θ)) Q := by
            rw [h_dens_eq]; exact hint_n.aestronglyMeasurable
          exact hae_n.aemeasurable.ennreal_ofReal
        have hg_lint : ∀ n, ∫⁻ θ, g_seq n θ ∂Q = 1 := fun n ↦ by
          have hNn := hN (gam_seq n) (hgam_seq_A n)
          have hint_n : Integrable (fun θ ↦ fDerivInv (u_seq n θ)) Q := by
            rw [h_dens_eq]; exact hNn.integrable
          have hnn_n : ∀ᵐ θ ∂Q, 0 ≤ fDerivInv (u_seq n θ) :=
            (hS (gam_seq n) (hgam_seq_A n)).mono fun _ h ↦ (hpos_f _ h).le
          have heq_n : ∫ θ, fDerivInv (u_seq n θ) ∂Q = 1 := by
            rw [h_dens_eq]; exact hNn.integral_eq_one
          rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n, heq_n, ENNReal.ofReal_one]
        set L' := hL_meas.mk L
        have hL'_eq : L =ᵐ[Q] L' := hL_meas.ae_eq_mk
        have hL'_meas : Measurable L' := hL_meas.measurable_mk
        set E : Set M := {θ | u_max ≤ -(t_star + L' θ) / gam₀}
        have hE_meas : MeasurableSet E :=
          measurableSet_le measurable_const
            ((measurable_const.add hL'_meas).neg.div_const gam₀)
        have hu_star_lt : ∀ᵐ θ ∂Q, u_star θ < u_max := by
          by_contra hnot_ae
          have hQE_ne : Q E ≠ 0 := by
            intro hQE0
            apply hnot_ae
            have hE_null : ∀ᵐ θ ∂Q, θ ∉ E := ae_iff.mpr (by simpa [E] using hQE0)
            filter_upwards [hE_null, hL'_eq] with θ hnotE hLeq
            dsimp [E] at hnotE
            push Not at hnotE
            simpa [u_star, hLeq] using hnotE
          have hlim_top : ∀ᵐ θ ∂(Q.restrict E),
              liminf (fun n ↦ g_seq n θ) atTop = ⊤ := by
            filter_upwards [ae_restrict_of_ae (hu_seq_lt.and hL'_eq),
              ae_restrict_mem hE_meas] with θ ⟨hseq, hLeq⟩ hθE
            have hge : u_max ≤ u_star θ := by simpa [E, u_star, hLeq] using hθE
            have hle : u_star θ ≤ u_max :=
              le_of_tendsto (hu_tendsto θ) (Filter.Eventually.of_forall fun n ↦ (hseq n).le)
            have heq : u_star θ = u_max := le_antisymm hle hge
            have htend_within : Tendsto (fun n ↦ u_seq n θ) atTop (𝓝[<] u_max) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (heq ▸ hu_tendsto θ) (Filter.Eventually.of_forall hseq)
            have htend_inf : Tendsto (fun n ↦ fDerivInv (u_seq n θ)) atTop atTop :=
              htop.comp htend_within
            have htend_enn : Tendsto (fun n ↦ g_seq n θ) atTop (𝓝 ⊤) :=
              ENNReal.tendsto_ofReal_atTop.comp htend_inf
            exact htend_enn.liminf_eq
          have hfatou_E : ∫⁻ θ in E, ⊤ ∂Q ≤
              liminf (fun n ↦ ∫⁻ θ in E, g_seq n θ ∂Q) atTop := by
            calc ∫⁻ θ in E, ⊤ ∂Q
                = ∫⁻ θ in E, liminf (fun n ↦ g_seq n θ) atTop ∂Q :=
                  lintegral_congr_ae (hlim_top.mono fun _ h ↦ h.symm)
              _ ≤ liminf (fun n ↦ ∫⁻ θ in E, g_seq n θ ∂Q) atTop :=
                  lintegral_liminf_le' fun n ↦ (hg_meas n).restrict
          have hE_top : ∫⁻ _ in E, (⊤ : ℝ≥0∞) ∂Q = ⊤ := by
            rw [setLIntegral_const, ENNReal.top_mul hQE_ne]
          have hlim_le : liminf (fun n ↦ ∫⁻ θ in E, g_seq n θ ∂Q) atTop ≤ 1 := by
            refine liminf_le_of_frequently_le' (Filter.Eventually.of_forall fun n ↦ ?_).frequently
            calc ∫⁻ θ in E, g_seq n θ ∂Q
                ≤ ∫⁻ θ, g_seq n θ ∂Q := setLIntegral_le_lintegral E _
              _ = 1 := hg_lint n
          have : (⊤ : ℝ≥0∞) ≤ 1 := hE_top ▸ hfatou_E.trans hlim_le
          exact absurd this (by norm_num)
        have hfatou : ∫⁻ θ, ENNReal.ofReal (fDerivInv (u_star θ)) ∂Q ≤ 1 := by
          have hae_lim : ∀ᵐ θ ∂Q,
              ENNReal.ofReal (fDerivInv (u_star θ)) = liminf (fun n ↦ g_seq n θ) atTop := by
            filter_upwards [hu_star_lt] with θ hlt
            have hcont_at : ContinuousAt fDerivInv (u_star θ) :=
              hcont.continuousAt (isOpen_Iio.mem_nhds hlt)
            have htend : Tendsto (fun n ↦ g_seq n θ) atTop
                (𝓝 (ENNReal.ofReal (fDerivInv (u_star θ)))) :=
              (ENNReal.continuous_ofReal.tendsto _).comp
                ((hcont_at.tendsto).comp (hu_tendsto θ))
            exact htend.liminf_eq.symm
          calc ∫⁻ θ, ENNReal.ofReal (fDerivInv (u_star θ)) ∂Q
              = ∫⁻ θ, liminf (fun n ↦ g_seq n θ) atTop ∂Q := lintegral_congr_ae hae_lim
            _ ≤ liminf (fun n ↦ ∫⁻ θ, g_seq n θ ∂Q) atTop := lintegral_liminf_le' hg_meas
            _ = 1 := by simp_rw [hg_lint]; exact Filter.liminf_const 1
        have hg0_lint : ∫⁻ θ, ENNReal.ofReal (fDerivInv (u₀ θ)) ∂Q = 1 := by
          have hnn₀ : ∀ᵐ θ ∂Q, 0 ≤ fDerivInv (u₀ θ) := hS₀.mono fun _ h ↦ (hpos_f _ h).le
          rw [← ofReal_integral_eq_lintegral_ofReal hint₀ hnn₀, hint_eq₀, ENNReal.ofReal_one]
        have hf_star_meas : AEMeasurable (fun θ ↦ fDerivInv (u_star θ)) Q := by
          have hlim_real : ∀ᵐ θ ∂Q,
              Tendsto (fun n ↦ fDerivInv (u_seq n θ)) atTop (𝓝 (fDerivInv (u_star θ))) := by
            filter_upwards [hu_star_lt] with θ hlt
            exact (hcont.continuousAt (isOpen_Iio.mem_nhds hlt)).tendsto.comp (hu_tendsto θ)
          have hmeas_seq : ∀ n, AEMeasurable (fun θ ↦ fDerivInv (u_seq n θ)) Q := fun n ↦ by
            rw [h_dens_eq]
            exact (hN (gam_seq n) (hgam_seq_A n)).integrable.aestronglyMeasurable.aemeasurable
          exact aemeasurable_of_tendsto_metrizable_ae _ hmeas_seq hlim_real
        set h_diff : M → ℝ≥0∞ :=
          fun θ ↦ ENNReal.ofReal (fDerivInv (u_star θ) - fDerivInv (u₀ θ))
        have h_diff_meas : AEMeasurable h_diff Q :=
          (hf_star_meas.sub hint₀.aestronglyMeasurable.aemeasurable).ennreal_ofReal
        have h_diff_pos_ae : ∀ᵐ θ ∂Q, 0 < h_diff θ := by
          filter_upwards [hS₀, hu_star_lt] with θ h0 hstar
          have hlt_u : u₀ θ < u_star θ := by
            dsimp [u₀, u_star]
            exact div_lt_div_of_pos_right (by linarith) hgam₀_pos
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hmono h0 hstar hlt_u))
        have h_add_ae : (fun θ ↦ ENNReal.ofReal (fDerivInv (u_star θ))) =ᵐ[Q]
            fun θ ↦ ENNReal.ofReal (fDerivInv (u₀ θ)) + h_diff θ := by
          filter_upwards [hS₀, hu_star_lt] with θ h0 hstar
          have hlt_u : u₀ θ < u_star θ := by
            dsimp [u₀, u_star]
            exact div_lt_div_of_pos_right (by linarith) hgam₀_pos
          have hlt_f : fDerivInv (u₀ θ) < fDerivInv (u_star θ) := hmono h0 hstar hlt_u
          rw [← ENNReal.ofReal_add (hpos_f _ h0).le (sub_nonneg.mpr hlt_f.le), add_sub_cancel]
        have h_diff_lint_pos : 0 < ∫⁻ θ, h_diff θ ∂Q := by
          by_contra hnot_pos
          have h0 : ∫⁻ θ, h_diff θ ∂Q = 0 :=
            le_antisymm (not_lt.mp hnot_pos) bot_le
          have hae0 : h_diff =ᵐ[Q] 0 := (lintegral_eq_zero_iff' h_diff_meas).mp h0
          have hbot : ∀ᵐ θ ∂Q, False := by
            filter_upwards [hae0, h_diff_pos_ae] with θ hzero hpos'
            exact hpos'.ne' hzero
          rw [eventually_false_iff_eq_bot, ae_eq_bot] at hbot
          exact IsProbabilityMeasure.ne_zero Q hbot
        have hg0_meas : AEMeasurable (fun θ ↦ ENNReal.ofReal (fDerivInv (u₀ θ))) Q :=
          hint₀.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        have hsum_lint : ∫⁻ θ, ENNReal.ofReal (fDerivInv (u_star θ)) ∂Q =
            1 + ∫⁻ θ, h_diff θ ∂Q := by
          rw [lintegral_congr_ae h_add_ae, lintegral_add_left' hg0_meas, hg0_lint]
        have h1_lt : (1 : ℝ≥0∞) < ∫⁻ θ, ENNReal.ofReal (fDerivInv (u_star θ)) ∂Q := by
          rw [hsum_lint]
          exact ENNReal.lt_add_right (by norm_num) h_diff_lint_pos.ne'
        exact absurd (h1_lt.trans_le hfatou) (lt_irrefl 1)
    · push Not at hacc
      obtain ⟨η, hη_pos, hη⟩ := hacc
      refine ⟨η, hη_pos, fun gam hgam hdist ↦ ?_⟩
      have hge : gam₀ ≤ gam := by
        by_contra hlt
        push Not at hlt
        have hle := hη gam ⟨hgam, hlt⟩
        linarith [(abs_lt.mp hdist).1]
      rcases eq_or_lt_of_le hge with rfl | hlt
      · dsimp [t₀]; linarith
      · exact lt_trans (by dsimp [t₀]; linarith) (hN_mono hgam₀ hgam hlt)
  obtain ⟨δ_L, hδ_L_pos, hδ_L⟩ := hleft_ex
  refine ⟨min δ_R δ_L, lt_min hδ_R_pos hδ_L_pos, fun gam hgam hdist ↦ ?_⟩
  have hdist_R : |gam - gam₀| < δ_R := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_L : |gam - gam₀| < δ_L := lt_of_lt_of_le hdist (min_le_right _ _)
  have ⟨hlt_gam, hdist_η⟩ := hδ_R hdist_R
  have hgam_pos : 0 < gam := hA_pos gam hgam
  have hN_gam := hN gam hgam
  have hint_gam : Integrable (fun θ ↦ fDerivInv (-(N gam + L θ) / gam)) Q := by
    rw [h_dens_eq]; exact hN_gam.integrable
  have hint_eq_gam : ∫ θ, fDerivInv (-(N gam + L θ) / gam) ∂Q = 1 := by
    rw [h_dens_eq]; exact hN_gam.integral_eq_one
  have hint_plus_gam : Integrable (fun θ ↦ fDerivInv (-(t_plus + L θ) / gam)) Q := by
    have hlt := harg_plus_bound hdist_η
    refine (integrable_const (fDerivInv M₀)).mono'
      (hmeas_of_lt (hlt.mono fun _ h ↦ h.trans hM₀_lt)) ?_
    filter_upwards [hlt] with θ hθ
    have hmem : -(t_plus + L θ) / gam ∈ Set.Iio u_max := hθ.trans hM₀_lt
    rw [Real.norm_eq_abs, abs_of_pos (hpos_f _ hmem)]
    exact hmono.monotoneOn hmem hM₀_lt hθ.le
  have hN_lt : N gam < t_plus := by
    by_contra hnot
    push Not at hnot
    have hmono_int : 1 ≤ ∫ θ, fDerivInv (-(t_plus + L θ) / gam) ∂Q := by
      rw [← hint_eq_gam]
      refine integral_mono_ae hint_gam hint_plus_gam ?_
      filter_upwards [hS gam hgam, harg_plus_bound hdist_η] with θ hθ_gam hθ_plus
      exact hmono.monotoneOn hθ_gam (hθ_plus.trans hM₀_lt)
        (div_le_div_of_nonneg_right (by linarith) hgam_pos.le)
    linarith
  have hN_gt : t₀ - ε < N gam := hδ_L gam hgam hdist_L
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [t₀] at hN_gt ⊢; linarith, by dsimp [t_plus, t₀] at hN_lt ⊢; linarith⟩

omit [MeasurableSpace M] in
private lemma ermFDROptimalDensity_revKl_eq (L : M → ℝ) (gam t : ℝ) (θ : M) :
    ermFDROptimalDensity L revKlGenDerivInv gam t θ = gam / (t + L θ) := by
  rw [ermFDROptimalDensity_apply, revKlGenDerivInv_apply]
  by_cases h0 : t + L θ = 0
  · simp [h0]
  · by_cases hg : gam = 0
    · simp [hg]
    · field_simp [h0, hg]

private lemma revKL_continuousOn_of_isNormalizingBetaAE {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {N : ℝ → ℝ} {A : Set ℝ}
    (hA_pos : ∀ gam ∈ A, 0 < gam)
    (hN : ∀ gam ∈ A, IsNormalizingBetaAE Q L revKlGenDerivInv gam (N gam))
    (hmono : StrictMonoOn N A)
    (hpos : ∀ gam ∈ A, ∀ᵐ θ ∂Q, 0 < N gam + L θ) :
    ContinuousOn N A := by
  have hinv_of_norm : ∀ {g b : ℝ}, 0 < g → IsNormalizingBetaAE Q L revKlGenDerivInv g b →
      Integrable (fun θ ↦ (b + L θ)⁻¹) Q ∧ ∫ θ, (b + L θ)⁻¹ ∂Q = g⁻¹ := by
    intro g b hg hNb
    have heq : (fun θ ↦ (b + L θ)⁻¹) =
        fun θ ↦ g⁻¹ * ermFDROptimalDensity L revKlGenDerivInv g b θ := by
      ext θ
      rw [ermFDROptimalDensity_revKl_eq]
      field_simp [hg.ne']
    refine ⟨heq ▸ hNb.integrable.const_mul g⁻¹, ?_⟩
    rw [heq, integral_const_mul, hNb.integral_eq_one, mul_one]
  rw [Metric.continuousOn_iff]
  intro gam₀ hgam₀ ε hε
  set t₀ := N gam₀
  have hgam₀_pos : 0 < gam₀ := hA_pos gam₀ hgam₀
  have hN₀ := hN gam₀ hgam₀
  have hpos₀ := hpos gam₀ hgam₀
  obtain ⟨hinv₀_int, hinv₀_eq⟩ := hinv_of_norm hgam₀_pos hN₀
  have hL_meas : AEStronglyMeasurable L Q := by
    have hae : AEMeasurable (fun θ ↦ ((t₀ + L θ)⁻¹)⁻¹ - t₀) Q :=
      hinv₀_int.aestronglyMeasurable.aemeasurable.inv.sub aemeasurable_const
    refine hae.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [inv_inv, add_sub_cancel_left]
  -- Right bound: `N gam < t₀ + ε`
  set t_plus := t₀ + ε
  have hinv_plus_int : Integrable (fun θ ↦ (t_plus + L θ)⁻¹) Q := by
    have hmeas : AEStronglyMeasurable (fun θ ↦ (t_plus + L θ)⁻¹) Q :=
      ((aemeasurable_const.add hL_meas.aemeasurable).inv).aestronglyMeasurable
    refine hinv₀_int.mono' hmeas ?_
    filter_upwards [hpos₀] with θ hθ
    have hθ_plus : 0 < t_plus + L θ := by dsimp [t_plus]; linarith
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ_plus)]
    exact inv_anti₀ hθ (by dsimp [t_plus]; linarith)
  set I_plus := ∫ θ, (t_plus + L θ)⁻¹ ∂Q
  have hI_plus_pos : 0 < I_plus :=
    integral_pos_of_ae_pos' hinv_plus_int
      (hpos₀.mono fun _ h ↦ inv_pos.mpr (by dsimp [t_plus]; linarith))
  have hI_plus_lt : I_plus < gam₀⁻¹ := by
    rw [← hinv₀_eq, ← sub_pos, ← integral_sub hinv₀_int hinv_plus_int]
    refine integral_pos_of_ae_pos' (hinv₀_int.sub hinv_plus_int) ?_
    filter_upwards [hpos₀] with θ hθ
    exact sub_pos.mpr (inv_strictAnti₀ hθ (by dsimp [t_plus]; linarith))
  have hI_plus_inv_gt : gam₀ < I_plus⁻¹ :=
    (inv_inv gam₀) ▸ inv_strictAnti₀ hI_plus_pos hI_plus_lt
  set δ_R : ℝ := I_plus⁻¹ - gam₀
  have hδ_R_pos : 0 < δ_R := sub_pos.mpr hI_plus_inv_gt
  -- Left bound: `t₀ - ε < N gam`
  have hleft_ex : ∃ δ_L > 0, ∀ gam ∈ A, |gam - gam₀| < δ_L → t₀ - ε < N gam := by
    by_cases hex : ∃ gam₁ ∈ A, gam₁ < gam₀
    · obtain ⟨gam₁, hgam₁, hlt₁⟩ := hex
      set t₁ := N gam₁
      set t_minus := max t₁ (t₀ - ε)
      have ht₁_lt : t₁ < t₀ := hmono hgam₁ hgam₀ hlt₁
      have ht_minus_lt : t_minus < t₀ := max_lt ht₁_lt (by linarith)
      have ht₁_le : t₁ ≤ t_minus := le_max_left _ _
      have hgam₁_pos : 0 < gam₁ := hA_pos gam₁ hgam₁
      have hN₁ := hN gam₁ hgam₁
      have hpos₁ := hpos gam₁ hgam₁
      obtain ⟨hinv₁_int, _⟩ := hinv_of_norm hgam₁_pos hN₁
      have hinv_minus_int : Integrable (fun θ ↦ (t_minus + L θ)⁻¹) Q := by
        have hmeas : AEStronglyMeasurable (fun θ ↦ (t_minus + L θ)⁻¹) Q :=
          ((aemeasurable_const.add hL_meas.aemeasurable).inv).aestronglyMeasurable
        refine hinv₁_int.mono' hmeas ?_
        filter_upwards [hpos₁] with θ hθ
        have hθ_minus : 0 < t_minus + L θ := by linarith
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ_minus)]
        exact inv_anti₀ hθ (by linarith)
      set I_minus := ∫ θ, (t_minus + L θ)⁻¹ ∂Q
      have hI_minus_gt : gam₀⁻¹ < I_minus := by
        rw [← hinv₀_eq, ← sub_pos, ← integral_sub hinv_minus_int hinv₀_int]
        refine integral_pos_of_ae_pos' (hinv_minus_int.sub hinv₀_int) ?_
        filter_upwards [hpos₁] with θ hθ
        have hθ_minus : 0 < t_minus + L θ := by linarith
        exact sub_pos.mpr (inv_strictAnti₀ hθ_minus (by linarith))
      have hI_minus_pos : 0 < I_minus := lt_trans (inv_pos.mpr hgam₀_pos) hI_minus_gt
      have hI_minus_inv_lt : I_minus⁻¹ < gam₀ :=
        (inv_inv gam₀) ▸ inv_strictAnti₀ (inv_pos.mpr hgam₀_pos) hI_minus_gt
      refine ⟨gam₀ - I_minus⁻¹, sub_pos.mpr hI_minus_inv_lt, fun gam hgam hdist ↦ ?_⟩
      have hgam_gt : I_minus⁻¹ < gam := by linarith [(abs_lt.mp hdist).1]
      have hgam_pos : 0 < gam := hA_pos gam hgam
      have hN_gam := hN gam hgam
      have hpos_gam := hpos gam hgam
      obtain ⟨hinv_gam_int, hinv_gam_eq⟩ := hinv_of_norm hgam_pos hN_gam
      have ht_minus_lt_N : t_minus < N gam := by
        by_contra hnot
        push Not at hnot
        have hle : I_minus ≤ gam⁻¹ := by
          rw [← hinv_gam_eq]
          refine integral_mono_ae hinv_minus_int hinv_gam_int ?_
          filter_upwards [hpos_gam] with θ hθ
          exact inv_anti₀ hθ (by linarith)
        have hgam_le : gam ≤ I_minus⁻¹ :=
          (inv_inv gam) ▸ inv_anti₀ hI_minus_pos hle
        linarith
      exact lt_of_le_of_lt (le_max_right _ _) ht_minus_lt_N
    · push Not at hex
      refine ⟨1, zero_lt_one, fun gam hgam _ ↦ ?_⟩
      have hge : gam₀ ≤ gam := hex gam hgam
      rcases eq_or_lt_of_le hge with rfl | hlt
      · dsimp [t₀]; linarith
      · exact lt_trans (by dsimp [t₀]; linarith) (hmono hgam₀ hgam hlt)
  obtain ⟨δ_L, hδ_L_pos, hδ_L⟩ := hleft_ex
  refine ⟨min δ_R δ_L, lt_min hδ_R_pos hδ_L_pos, fun gam hgam hdist ↦ ?_⟩
  have hgam_lt : gam < I_plus⁻¹ := by
    have h1 := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).2
    dsimp [δ_R] at h1; linarith
  have hgam_pos : 0 < gam := hA_pos gam hgam
  have hN_gam := hN gam hgam
  obtain ⟨hinv_gam_int, hinv_gam_eq⟩ := hinv_of_norm hgam_pos hN_gam
  have hN_lt : N gam < t_plus := by
    by_contra hnot
    push Not at hnot
    have hle : gam⁻¹ ≤ I_plus := by
      rw [← hinv_gam_eq]
      refine integral_mono_ae hinv_gam_int hinv_plus_int ?_
      filter_upwards [hpos₀] with θ hθ
      exact inv_anti₀ (by dsimp [t_plus]; linarith) (by linarith)
    have hI_plus_inv_le : I_plus⁻¹ ≤ gam :=
      (inv_inv gam) ▸ inv_anti₀ (inv_pos.mpr hgam_pos) hle
    linarith
  have hN_gt : t₀ - ε < N gam := hδ_L gam hgam (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [t₀] at hN_gt ⊢; linarith, by dsimp [t_plus, t₀] at hN_lt ⊢; linarith⟩

/-- **Lipschitz-ratio bound for $N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}(\gamma)/\gamma$** under
$Q$-a.e. bounded empirical risk. -/
theorem abs_aeNormalizationFun_div_sub_le_ae {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ} {m M_ub gam₁ gam₂ : ℝ}
    (hmono : StrictMonoOn fDerivInv S)
    (hL : ∀ᵐ θ ∂Q, m ≤ L θ ∧ L θ ≤ M_ub)
    (hgam₁ : gam₁ ∈ aePermissibleLambdaSet Q L fDerivInv)
    (hgam₂ : gam₂ ∈ aePermissibleLambdaSet Q L fDerivInv)
    (hS₁ : ∀ᵐ θ ∂Q, -(aeNormalizationFun Q L fDerivInv gam₁ + L θ) / gam₁ ∈ S)
    (hS₂ : ∀ᵐ θ ∂Q, -(aeNormalizationFun Q L fDerivInv gam₂ + L θ) / gam₂ ∈ S) :
    |aeNormalizationFun Q L fDerivInv gam₁ / gam₁ -
        aeNormalizationFun Q L fDerivInv gam₂ / gam₂| ≤
      max |m| |M_ub| * |1 / gam₁ - 1 / gam₂| :=
  abs_div_sub_le_of_isNormalizingBetaAE hmono hL (aeNormalizationFun_spec hgam₁)
    (aeNormalizationFun_spec hgam₂) hS₁ hS₂

/-- **Lipschitz-ratio bound for $N_{Q, \boldsymbol{z}}(\gamma)/\gamma$**. -/
theorem abs_normalizationFun_div_sub_le [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} {fDerivInv : ℝ → ℝ} {S : Set ℝ}
    {m M_ub gam₁ gam₂ : ℝ} (hmono : StrictMonoOn fDerivInv S)
    (hL : ∀ᵐ θ ∂Q, m ≤ L θ ∧ L θ ≤ M_ub)
    (hgam₁ : gam₁ ∈ permissibleLambdaSet Q L fDerivInv)
    (hgam₂ : gam₂ ∈ permissibleLambdaSet Q L fDerivInv)
    (hS₁ : ∀ θ, -(normalizationFun Q L fDerivInv gam₁ + L θ) / gam₁ ∈ S)
    (hS₂ : ∀ θ, -(normalizationFun Q L fDerivInv gam₂ + L θ) / gam₂ ∈ S) :
    |normalizationFun Q L fDerivInv gam₁ / gam₁ -
        normalizationFun Q L fDerivInv gam₂ / gam₂| ≤
      max |m| |M_ub| * |1 / gam₁ - 1 / gam₂| :=
  abs_div_sub_le_of_isNormalizingBetaAE hmono hL (normalizationFun_spec hgam₁).toAE
    (normalizationFun_spec hgam₂).toAE (Filter.Eventually.of_forall hS₁)
    (Filter.Eventually.of_forall hS₂)

/-- **Continuity of $N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}$ on $\mathcal{A}_{\mathrm{a.e.}}$**
for globally strictly increasing positive $\dot{f}^{-1}$ and $Q$-a.e. lower-bounded measurable
empirical risk (requiring no upper bound on $L$). -/
theorem continuousOn_aeNormalizationFun_of_lowerBdd_ae {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {m : ℝ} (hmono : StrictMono fDerivInv)
    (hcont : Continuous fDerivInv) (hpos_f : ∀ u, 0 < fDerivInv u)
    (hL_meas : AEStronglyMeasurable L Q) (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ) :
    ContinuousOn (aeNormalizationFun Q L fDerivInv) (aePermissibleLambdaSet Q L fDerivInv) :=
  continuousOn_univ_of_isNormalizingBetaAE hmono hcont hpos_f hL_meas hL_lb
    (fun _ h ↦ (mem_aePermissibleLambdaSet_iff.mp h).1) (fun _ h ↦ aeNormalizationFun_spec h)

/-- **Continuity of $N_{Q, \boldsymbol{z}}$ on $\mathcal{A}$** for globally strictly
increasing positive $\dot{f}^{-1}$ and $Q$-a.e. lower-bounded measurable empirical risk (requiring
no upper bound on $L$). -/
theorem continuousOn_normalizationFun_of_lowerBdd [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {m : ℝ} (hmono : StrictMono fDerivInv)
    (hcont : Continuous fDerivInv) (hpos_f : ∀ u, 0 < fDerivInv u)
    (hL_meas : AEStronglyMeasurable L Q) (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ) :
    ContinuousOn (normalizationFun Q L fDerivInv) (permissibleLambdaSet Q L fDerivInv) :=
  continuousOn_univ_of_isNormalizingBetaAE hmono hcont hpos_f hL_meas hL_lb
    (fun _ h ↦ (mem_permissibleLambdaSet_iff.mp h).1)
    (fun _ h ↦ (normalizationFun_spec h).toAE)

/-- **Continuity of $N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}$ on $\mathcal{A}_{\mathrm{a.e.}}$**
for $\dot{f}^{-1}$ strictly increasing and continuous on $(-\infty, u_{\max})$ in the
positive-shifted regime (covering unbounded $L$ and divergences such as Hellinger and
Jensen–Shannon). -/
theorem continuousOn_aeNormalizationFun_of_Iio_of_pos_ae {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {u_max : ℝ}
    (hmono : StrictMonoOn fDerivInv (Set.Iio u_max))
    (hcont : ContinuousOn fDerivInv (Set.Iio u_max))
    (hpos_f : ∀ u ∈ Set.Iio u_max, 0 < fDerivInv u)
    (htop : Tendsto fDerivInv (𝓝[<] u_max) atTop)
    (hL_meas : AEStronglyMeasurable L Q)
    (hpos : ∀ gam ∈ aePermissibleLambdaSet Q L fDerivInv,
      ∀ᵐ θ ∂Q, 0 < aeNormalizationFun Q L fDerivInv gam + L θ)
    (hS : ∀ gam ∈ aePermissibleLambdaSet Q L fDerivInv,
      ∀ᵐ θ ∂Q, -(aeNormalizationFun Q L fDerivInv gam + L θ) / gam < u_max) :
    ContinuousOn (aeNormalizationFun Q L fDerivInv) (aePermissibleLambdaSet Q L fDerivInv) :=
  continuousOn_Iio_of_isNormalizingBetaAE hmono hcont hpos_f htop hL_meas
    (fun _ h ↦ (mem_aePermissibleLambdaSet_iff.mp h).1) (fun _ h ↦ aeNormalizationFun_spec h)
    hpos hS

/-- **Continuity of $N_{Q, \boldsymbol{z}}$ on $\mathcal{A}$** for $\dot{f}^{-1}$ strictly
increasing and continuous on $(-\infty, u_{\max})$ in the positive-shifted regime (covering
unbounded $L$ and divergences such as Hellinger and Jensen–Shannon). -/
theorem continuousOn_normalizationFun_of_Iio_of_pos_ae [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {fDerivInv : ℝ → ℝ} {u_max : ℝ}
    (hmono : StrictMonoOn fDerivInv (Set.Iio u_max))
    (hcont : ContinuousOn fDerivInv (Set.Iio u_max))
    (hpos_f : ∀ u ∈ Set.Iio u_max, 0 < fDerivInv u)
    (htop : Tendsto fDerivInv (𝓝[<] u_max) atTop)
    (hL_meas : AEStronglyMeasurable L Q)
    (hpos : ∀ gam ∈ permissibleLambdaSet Q L fDerivInv,
      ∀ᵐ θ ∂Q, 0 < normalizationFun Q L fDerivInv gam + L θ)
    (hS : ∀ gam ∈ permissibleLambdaSet Q L fDerivInv,
      ∀ᵐ θ ∂Q, -(normalizationFun Q L fDerivInv gam + L θ) / gam < u_max) :
    ContinuousOn (normalizationFun Q L fDerivInv) (permissibleLambdaSet Q L fDerivInv) :=
  continuousOn_Iio_of_isNormalizingBetaAE hmono hcont hpos_f htop hL_meas
    (fun _ h ↦ (mem_permissibleLambdaSet_iff.mp h).1)
    (fun _ h ↦ (normalizationFun_spec h).toAE) hpos hS

private lemma revKL_aeNormalizationFun_arg_neg_ae {Q : Measure M} {L : M → ℝ} {gam : ℝ}
    (hgam : gam ∈ aePermissibleLambdaSet Q L revKlGenDerivInv) :
    ∀ᵐ θ ∂Q, -(aeNormalizationFun Q L revKlGenDerivInv gam + L θ) / gam ∈ Set.Iio (0 : ℝ) :=
  (mem_aeValidBetaSet_iff.mp (aeNormalizationFun_spec hgam).mem_aeValidBetaSet).mono
    fun _ h ↦ Set.mem_Iio.mpr (revKlGenDerivInv_pos_iff.mp h)

private lemma revKL_aeNormalizationFun_pos_ae {Q : Measure M} {L : M → ℝ} {gam : ℝ}
    (hgam : gam ∈ aePermissibleLambdaSet Q L revKlGenDerivInv) :
    ∀ᵐ θ ∂Q, 0 < aeNormalizationFun Q L revKlGenDerivInv gam + L θ := by
  have hgam_pos : 0 < gam := (mem_aePermissibleLambdaSet_iff.mp hgam).1
  filter_upwards [revKL_aeNormalizationFun_arg_neg_ae hgam] with θ hlt
  rw [Set.mem_Iio] at hlt
  have hmul := mul_neg_of_neg_of_pos hlt hgam_pos
  rw [div_mul_cancel₀ _ hgam_pos.ne'] at hmul
  linarith

private lemma revKL_normalizationFun_arg_neg_ae [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} {L : M → ℝ} {gam : ℝ}
    (hgam : gam ∈ permissibleLambdaSet Q L revKlGenDerivInv) :
    ∀ᵐ θ ∂Q, -(normalizationFun Q L revKlGenDerivInv gam + L θ) / gam ∈ Set.Iio (0 : ℝ) :=
  (mem_aeValidBetaSet_iff.mp (normalizationFun_spec hgam).toAE.mem_aeValidBetaSet).mono
    fun _ h ↦ Set.mem_Iio.mpr (revKlGenDerivInv_pos_iff.mp h)

private lemma revKL_normalizationFun_pos_ae [TopologicalSpace M]
    [HereditarilyLindelofSpace M] {Q : Measure M} {L : M → ℝ} {gam : ℝ}
    (hgam : gam ∈ permissibleLambdaSet Q L revKlGenDerivInv) :
    ∀ᵐ θ ∂Q, 0 < normalizationFun Q L revKlGenDerivInv gam + L θ := by
  have hgam_pos : 0 < gam := (mem_permissibleLambdaSet_iff.mp hgam).1
  filter_upwards [revKL_normalizationFun_arg_neg_ae hgam] with θ hlt
  rw [Set.mem_Iio] at hlt
  have hmul := mul_neg_of_neg_of_pos hlt hgam_pos
  rw [div_mul_cancel₀ _ hgam_pos.ne'] at hmul
  linarith

/-- For Reverse Relative Entropy ($\dot{f}^{-1}(u) = -1/u$),
$N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}$ is strictly increasing on
$\mathcal{A}_{\mathrm{a.e.}}$. -/
theorem revKL_aeNormalizationFun_strictMonoOn {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} :
    StrictMonoOn (aeNormalizationFun Q L revKlGenDerivInv)
      (aePermissibleLambdaSet Q L revKlGenDerivInv) :=
  fun _ hgam₁ _ hgam₂ hlt ↦
    strictMonoOn_aeNormalizationFun_of_pos_ae strictMonoOn_revKlGenDerivInv hgam₁ hgam₂
      (revKL_aeNormalizationFun_pos_ae hgam₁)
      (revKL_aeNormalizationFun_arg_neg_ae hgam₁)
      (revKL_aeNormalizationFun_arg_neg_ae hgam₂) hlt

/-- For Reverse Relative Entropy ($\dot{f}^{-1}(u) = -1/u$), $N_{Q, \boldsymbol{z}}$ is
strictly increasing on $\mathcal{A}$. -/
theorem revKL_normalizationFun_strictMonoOn [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} :
    StrictMonoOn (normalizationFun Q L revKlGenDerivInv)
      (permissibleLambdaSet Q L revKlGenDerivInv) :=
  fun _ hgam₁ _ hgam₂ hlt ↦
    strictMonoOn_normalizationFun_of_pos_ae strictMonoOn_revKlGenDerivInv hgam₁ hgam₂
      (revKL_normalizationFun_pos_ae hgam₁)
      (revKL_normalizationFun_arg_neg_ae hgam₁)
      (revKL_normalizationFun_arg_neg_ae hgam₂) hlt

/-- For Reverse Relative Entropy ($\dot{f}^{-1}(u) = -1/u$),
$N_{Q, \boldsymbol{z}}^{\mathrm{a.e.}}$ is unconditionally continuous on
$\mathcal{A}_{\mathrm{a.e.}}$ (with no boundedness hypotheses on $L$). -/
theorem revKL_aeNormalizationFun_continuousOn {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} :
    ContinuousOn (aeNormalizationFun Q L revKlGenDerivInv)
      (aePermissibleLambdaSet Q L revKlGenDerivInv) :=
  revKL_continuousOn_of_isNormalizingBetaAE
    (fun _ h ↦ (mem_aePermissibleLambdaSet_iff.mp h).1)
    (fun _ h ↦ aeNormalizationFun_spec h)
    revKL_aeNormalizationFun_strictMonoOn
    fun _ h ↦ revKL_aeNormalizationFun_pos_ae h

/-- For Reverse Relative Entropy ($\dot{f}^{-1}(u) = -1/u$), $N_{Q, \boldsymbol{z}}$ is
unconditionally continuous on $\mathcal{A}$ (with no boundedness hypotheses on $L$). -/
theorem revKL_normalizationFun_continuousOn [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} :
    ContinuousOn (normalizationFun Q L revKlGenDerivInv)
      (permissibleLambdaSet Q L revKlGenDerivInv) :=
  revKL_continuousOn_of_isNormalizingBetaAE
    (fun _ h ↦ (mem_permissibleLambdaSet_iff.mp h).1)
    (fun _ h ↦ (normalizationFun_spec h).toAE)
    revKL_normalizationFun_strictMonoOn
    fun _ h ↦ revKL_normalizationFun_pos_ae h

/-- **Inverse regularizer map for Reverse Relative Entropy ($Q$-a.e. form)**: on the set of
multipliers $t$ where $t + L(\theta) > 0$ $Q$-a.e. and $\theta \mapsto 1/(t + L(\theta))$ is
$Q$-integrable, the map $t \mapsto \left(\int \frac{1}{t + L(\theta)}\,\mathrm{d}Q(\theta)
\right)^{-1}$ is strictly increasing. -/
theorem revKLLambdaOfT_strictMonoOn_ae {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} :
    StrictMonoOn (fun t : ℝ ↦ (∫ θ, (1 / (t + L θ)) ∂Q)⁻¹)
      {t : ℝ | (∀ᵐ θ ∂Q, 0 < t + L θ) ∧ Integrable (fun θ ↦ 1 / (t + L θ)) Q} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hint₂_pos : 0 < ∫ θ, (1 / (t₂ + L θ)) ∂Q :=
    integral_pos_of_ae_pos' ht₂.2 (ht₂.1.mono fun _ h ↦ one_div_pos.mpr h)
  have hint_lt : ∫ θ, (1 / (t₂ + L θ)) ∂Q < ∫ θ, (1 / (t₁ + L θ)) ∂Q := by
    rw [← sub_pos, ← integral_sub ht₁.2 ht₂.2]
    refine integral_pos_of_ae_pos' (ht₁.2.sub ht₂.2) ?_
    filter_upwards [ht₁.1] with θ h1
    exact sub_pos.mpr (one_div_lt_one_div_of_lt h1 (by linarith))
  exact inv_strictAnti₀ hint₂_pos hint_lt

/-- Pointwise inverse regularizer map monotonicity for Reverse Relative Entropy. -/
theorem revKLLambdaOfT_strictMonoOn {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} :
    StrictMonoOn (fun t : ℝ ↦ (∫ θ, (1 / (t + L θ)) ∂Q)⁻¹)
      {t : ℝ | (∀ θ, 0 < t + L θ) ∧ Integrable (fun θ ↦ 1 / (t + L θ)) Q} :=
  fun _ ht₁ _ ht₂ hlt ↦ revKLLambdaOfT_strictMonoOn_ae
    ⟨Filter.Eventually.of_forall ht₁.1, ht₁.2⟩
    ⟨Filter.Eventually.of_forall ht₂.1, ht₂.2⟩ hlt

/-! ### Section IV-C: KL Normalization Function, Lemma 2 Counterexample, and Eq. (22) -/

private lemma kl_integrable_exp_neg_div {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hL_meas : AEStronglyMeasurable L Q) {m : ℝ} (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ)
    {gam : ℝ} (hgam : 0 < gam) :
    Integrable (fun θ ↦ Real.exp (-L θ / gam)) Q := by
  have hmeas : AEStronglyMeasurable (fun θ ↦ Real.exp (-L θ / gam)) Q := by
    have harg : (fun θ ↦ -L θ / gam) = fun θ ↦ (-L θ) * gam⁻¹ :=
      funext fun _ ↦ div_eq_mul_inv _ _
    exact Real.continuous_exp.comp_aestronglyMeasurable
      (harg ▸ hL_meas.neg.mul_const gam⁻¹)
  refine Integrable.of_bound hmeas (Real.exp (-m / gam)) ?_
  filter_upwards [hL_lb] with θ hm
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg hm) hgam.le

private lemma kl_integral_exp_neg_div_pos {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hL_meas : AEStronglyMeasurable L Q) {m : ℝ} (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ)
    {gam : ℝ} (hgam : 0 < gam) :
    0 < ∫ θ, Real.exp (-L θ / gam) ∂Q :=
  integral_pos_of_ae_pos' (kl_integrable_exp_neg_div hL_meas hL_lb hgam)
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)

/-- Closed-form KL normalizing multiplier `klOptimalBeta` satisfies `IsNormalizingBeta` for every
$\gamma > 0$ whenever $L$ is $Q$-a.e. measurable and bounded below. -/
theorem kl_isNormalizingBeta [TopologicalSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hL_meas : AEStronglyMeasurable L Q) {m : ℝ} (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ)
    {gam : ℝ} (hgam : 0 < gam) :
    IsNormalizingBeta Q L klGenDerivInv gam (klOptimalBeta Q L gam) := by
  set Z := ∫ θ, Real.exp (-L θ / gam) ∂Q
  have hZ_pos : 0 < Z := kl_integral_exp_neg_div_pos (Q := Q) hL_meas hL_lb hgam
  have hZ_int : Integrable (fun θ ↦ Real.exp (-L θ / gam)) Q :=
    kl_integrable_exp_neg_div hL_meas hL_lb hgam
  have hZ_int' : Integrable (fun ν ↦ Real.exp (-(1 / gam) * L ν)) Q := by
    convert hZ_int using 1; ext ν; congr 1; ring
  have hdens_eq : ermFDROptimalDensity L klGenDerivInv gam (klOptimalBeta Q L gam) =
      fun θ ↦ Z⁻¹ * Real.exp (-L θ / gam) := by
    ext θ
    rw [ermFDROptimalDensity_klOptimalBeta hgam hZ_int' θ, div_eq_inv_mul]
    have harg : ∀ ν, -(1 / gam) * L ν = -L ν / gam := fun ν ↦ by ring
    simp only [harg, Z]
  refine isNormalizingBeta_iff.mpr
    ⟨mem_validBetaSet_iff.mpr fun _ _ ↦ by rw [klGenDerivInv_apply]; exact Real.exp_pos _, ?_, ?_⟩
  · rw [hdens_eq]; exact hZ_int.const_mul Z⁻¹
  · rw [hdens_eq, integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']

/-- For KL divergence and $Q$-a.e. measurable lower-bounded $L$,
$\mathcal{A} = (0, \infty)$. -/
theorem kl_permissibleLambdaSet_eq_Ioi [TopologicalSpace M] {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hL_meas : AEStronglyMeasurable L Q)
    {m : ℝ} (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ) :
    permissibleLambdaSet Q L klGenDerivInv = Set.Ioi 0 :=
  Set.Subset.antisymm (permissibleLambdaSet_subset_Ioi Q L _)
    fun _ hgam ↦ mem_permissibleLambdaSet_iff.mpr
      ⟨hgam, _, kl_isNormalizingBeta (Q := Q) hL_meas hL_lb hgam⟩

/-- For KL divergence and $Q$-a.e. measurable lower-bounded $L$,
$\mathcal{A}_{\mathrm{a.e.}} = (0, \infty)$. -/
theorem kl_aePermissibleLambdaSet_eq_Ioi {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hL_meas : AEStronglyMeasurable L Q) {m : ℝ} (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ) :
    aePermissibleLambdaSet Q L klGenDerivInv = Set.Ioi 0 := by
  refine Set.Subset.antisymm (aePermissibleLambdaSet_subset_Ioi Q L _) fun gam hgam ↦ ?_
  set Z := ∫ θ, Real.exp (-L θ / gam) ∂Q
  have hZ_pos : 0 < Z := kl_integral_exp_neg_div_pos (Q := Q) hL_meas hL_lb hgam
  have hZ_int : Integrable (fun θ ↦ Real.exp (-L θ / gam)) Q :=
    kl_integrable_exp_neg_div hL_meas hL_lb hgam
  have hZ_int' : Integrable (fun ν ↦ Real.exp (-(1 / gam) * L ν)) Q := by
    convert hZ_int using 1; ext ν; congr 1; ring
  have hdens_eq : ermFDROptimalDensity L klGenDerivInv gam (klOptimalBeta Q L gam) =
      fun θ ↦ Z⁻¹ * Real.exp (-L θ / gam) := by
    ext θ
    rw [ermFDROptimalDensity_klOptimalBeta hgam hZ_int' θ, div_eq_inv_mul]
    have harg : ∀ ν, -(1 / gam) * L ν = -L ν / gam := fun ν ↦ by ring
    simp only [harg, Z]
  refine mem_aePermissibleLambdaSet_iff.mpr
    ⟨hgam, klOptimalBeta Q L gam, isNormalizingBetaAE_iff.mpr ⟨mem_aeValidBetaSet_iff.mpr
      (Filter.Eventually.of_forall fun _ ↦ by rw [klGenDerivInv_apply]; exact Real.exp_pos _),
      ?_, ?_⟩⟩
  · rw [hdens_eq]; exact hZ_int.const_mul Z⁻¹
  · rw [hdens_eq, integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']

/-- **Closed-form KL normalization function**: for every $\gamma > 0$,
$N_{Q, \boldsymbol{z}}(\gamma) =
-\gamma + \gamma \log \int \exp(-L(\theta)/\gamma)\,\mathrm{d}Q(\theta)$. -/
theorem kl_normalizationFun_eq [TopologicalSpace M] {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hL_meas : AEStronglyMeasurable L Q)
    {m : ℝ} (hL_lb : ∀ᵐ θ ∂Q, m ≤ L θ) {gam : ℝ} (hgam : 0 < gam) :
    normalizationFun Q L klGenDerivInv gam =
      -gam + gam * Real.log (∫ θ, Real.exp (-L θ / gam) ∂Q) := by
  have hmono : StrictMono klGenDerivInv := fun _ _ h ↦ by
    rw [klGenDerivInv_apply, klGenDerivInv_apply]; exact Real.exp_lt_exp.mpr (by linarith)
  have hnorm := kl_isNormalizingBeta (Q := Q) hL_meas hL_lb hgam
  have heq := (normalizationFun_eq_iff hmono (mem_permissibleLambdaSet_iff.mpr
    ⟨hgam, _, hnorm⟩)).mpr hnorm
  rw [heq, klOptimalBeta_apply, klPartitionFun_apply]
  congr 3
  apply integral_congr_ae
  filter_upwards with θ
  congr 1
  ring

/-- **Strict antitonicity of the KL normalization function**: for Kullback–Leibler divergence,
$N_{Q, \boldsymbol{z}}$ is strictly decreasing (`StrictAntiOn`) on $\mathcal{A}$. -/
theorem kl_normalizationFun_strictAntiOn [TopologicalSpace M] {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} :
    StrictAntiOn (normalizationFun Q L klGenDerivInv) (permissibleLambdaSet Q L klGenDerivInv) := by
  intro gam₁ hgam₁ gam₂ hgam₂ hlt
  set t₁ := normalizationFun Q L klGenDerivInv gam₁
  set t₂ := normalizationFun Q L klGenDerivInv gam₂
  have hspec₁ := normalizationFun_spec hgam₁
  have hspec₂ := normalizationFun_spec hgam₂
  set r₁ := ermFDROptimalDensity L klGenDerivInv gam₁ t₁
  set r₂ := ermFDROptimalDensity L klGenDerivInv gam₂ t₂
  set u₁ := fun θ ↦ -(t₁ + L θ) / gam₁ - 1
  set u₂ := fun θ ↦ -(t₂ + L θ) / gam₂ - 1
  have hr₁_eq : ∀ θ, r₁ θ = Real.exp (u₁ θ) := fun θ ↦ by
    dsimp [r₁, u₁]; rw [ermFDROptimalDensity_apply, klGenDerivInv_apply]
  have hr₂_eq : ∀ θ, r₂ θ = Real.exp (u₂ θ) := fun θ ↦ by
    dsimp [r₂, u₂]; rw [ermFDROptimalDensity_apply, klGenDerivInv_apply]
  have hgam₁_pos : 0 < gam₁ := (mem_permissibleLambdaSet_iff.mp hgam₁).1
  have hgam₂_pos : 0 < gam₂ := (mem_permissibleLambdaSet_iff.mp hgam₂).1
  have hpt : ∀ θ, (gam₂ - gam₁) * (2 * r₂ θ - 1) + gam₁ * (r₂ θ - r₁ θ) ≤ (t₁ - t₂) * r₂ θ := by
    intro θ
    have hid : t₁ - t₂ = (gam₂ - gam₁) + (gam₂ - gam₁) * u₂ θ + gam₁ * (u₂ θ - u₁ θ) := by
      dsimp [u₁, u₂]
      have h1 : gam₁ ≠ 0 := hgam₁_pos.ne'
      have h2 : gam₂ ≠ 0 := hgam₂_pos.ne'
      field_simp [h1, h2]
      ring
    have hu₂_bound : r₂ θ - 1 ≤ u₂ θ * r₂ θ := by
      have h := Real.add_one_le_exp (-u₂ θ)
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (u₂ θ)).le
      have hexp0 : Real.exp (-u₂ θ) * Real.exp (u₂ θ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [hr₂_eq θ]; linarith
    have hu₂₁_bound : r₂ θ - r₁ θ ≤ (u₂ θ - u₁ θ) * r₂ θ := by
      have h := Real.add_one_le_exp (u₁ θ - u₂ θ)
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (u₂ θ)).le
      have hexp1 : Real.exp (u₁ θ - u₂ θ) * Real.exp (u₂ θ) = r₁ θ := by
        rw [← Real.exp_add, sub_add_cancel, ← hr₁_eq θ]
      rw [hr₂_eq θ]; linarith
    have hgam_diff : 0 < gam₂ - gam₁ := sub_pos.mpr hlt
    calc (gam₂ - gam₁) * (2 * r₂ θ - 1) + gam₁ * (r₂ θ - r₁ θ)
        = (gam₂ - gam₁) * r₂ θ + (gam₂ - gam₁) * (r₂ θ - 1) + gam₁ * (r₂ θ - r₁ θ) := by ring
      _ ≤ (gam₂ - gam₁) * r₂ θ + (gam₂ - gam₁) * (u₂ θ * r₂ θ) +
            gam₁ * ((u₂ θ - u₁ θ) * r₂ θ) := by nlinarith
      _ = ((gam₂ - gam₁) + (gam₂ - gam₁) * u₂ θ + gam₁ * (u₂ θ - u₁ θ)) * r₂ θ := by ring
      _ = (t₁ - t₂) * r₂ θ := by rw [← hid]
  have hr₁_int : Integrable r₁ Q := hspec₁.integrable
  have hr₂_int : Integrable r₂ Q := hspec₂.integrable
  have h1 : Integrable (fun θ ↦ (gam₂ - gam₁) * (2 * r₂ θ - 1)) Q :=
    ((hr₂_int.const_mul 2).sub (integrable_const 1)).const_mul (gam₂ - gam₁)
  have h2 : Integrable (fun θ ↦ gam₁ * (r₂ θ - r₁ θ)) Q :=
    (hr₂_int.sub hr₁_int).const_mul gam₁
  have h3 : Integrable (fun θ ↦ 2 * r₂ θ) Q := hr₂_int.const_mul 2
  have hint_le : ∫ θ, ((gam₂ - gam₁) * (2 * r₂ θ - 1) + gam₁ * (r₂ θ - r₁ θ)) ∂Q ≤
      ∫ θ, (t₁ - t₂) * r₂ θ ∂Q :=
    integral_mono (h1.add h2) (hr₂_int.const_mul (t₁ - t₂)) hpt
  have hlhs_val : ∫ θ, ((gam₂ - gam₁) * (2 * r₂ θ - 1) + gam₁ * (r₂ θ - r₁ θ)) ∂Q =
      gam₂ - gam₁ := by
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_sub h3 (integrable_const 1), integral_const_mul, integral_sub hr₂_int hr₁_int,
      hspec₂.integral_eq_one, hspec₁.integral_eq_one, integral_const]
    simp [Measure.real]
    ring
  have hrhs_val : ∫ θ, (t₁ - t₂) * r₂ θ ∂Q = t₁ - t₂ := by
    rw [integral_const_mul, hspec₂.integral_eq_one, mul_one]
  rw [hlhs_val, hrhs_val] at hint_le
  linarith

/-- **Concrete counterexample to unqualified strict increasingness of $N_{Q, \boldsymbol{z}}$
(Lemma 2)**: for KL divergence on $\mathcal{M} = \mathbb{R}$ with $Q = \delta_0$ and
$L = 0$, $N_{Q, \boldsymbol{z}}(2) = -2 < -1 = N_{Q, \boldsymbol{z}}(1)$ for $1 < 2$. -/
theorem lemm_InfDevKfDR_counterexample_kl :
    let Q : Measure ℝ := Measure.dirac (0 : ℝ)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (0, 0))
    IsProbabilityMeasure Q ∧
      (1 : ℝ) ∈ permissibleLambdaSet Q L klGenDerivInv ∧
      (2 : ℝ) ∈ permissibleLambdaSet Q L klGenDerivInv ∧
      (1 : ℝ) < 2 ∧
      normalizationFun Q L klGenDerivInv 1 = -1 ∧
      normalizationFun Q L klGenDerivInv 2 = -2 ∧
      normalizationFun Q L klGenDerivInv 2 < normalizationFun Q L klGenDerivInv 1 ∧
      ¬ StrictMonoOn (normalizationFun Q L klGenDerivInv)
          (permissibleLambdaSet Q L klGenDerivInv) := by
  intro Q L
  have hL_zero : ∀ θ : ℝ, L θ = 0 := fun θ ↦ by simp [L, empiricalRisk_apply]
  have hL_meas : AEStronglyMeasurable L Q := by
    rw [show L = fun _ : ℝ ↦ (0 : ℝ) from funext hL_zero]
    exact aestronglyMeasurable_const
  have hL_lb : ∀ᵐ θ ∂Q, (0 : ℝ) ≤ L θ := Filter.Eventually.of_forall fun θ ↦ by rw [hL_zero θ]
  have hA : permissibleLambdaSet Q L klGenDerivInv = Set.Ioi 0 :=
    kl_permissibleLambdaSet_eq_Ioi hL_meas hL_lb
  have h1_mem : (1 : ℝ) ∈ permissibleLambdaSet Q L klGenDerivInv := by rw [hA]; exact zero_lt_one
  have h2_mem : (2 : ℝ) ∈ permissibleLambdaSet Q L klGenDerivInv := by rw [hA]; norm_num
  have hN1 : normalizationFun Q L klGenDerivInv 1 = -1 := by
    rw [kl_normalizationFun_eq hL_meas hL_lb zero_lt_one]
    simp [hL_zero, Measure.real]
  have hN2 : normalizationFun Q L klGenDerivInv 2 = -2 := by
    rw [kl_normalizationFun_eq hL_meas hL_lb (by norm_num : (0 : ℝ) < 2)]
    simp [hL_zero, Measure.real]
  refine ⟨inferInstance, h1_mem, h2_mem, by norm_num, hN1, hN2, by linarith, fun hmono ↦ ?_⟩
  linarith [hmono h1_mem h2_mem (by norm_num : (1 : ℝ) < 2)]

/-- Linearly shifted reverse relative entropy generator $f(x) = -\log x - x + 1$, inducing the
same $f$-divergence as $x \mapsto -\log x$ while shifting $\dot{f}(x) = -1/x - 1$. -/
noncomputable def shiftedRevKlGen (x : ℝ) : ℝ :=
  -Real.log x - x + 1

/-- Definitional formula for `shiftedRevKlGen`. -/
theorem shiftedRevKlGen_def : shiftedRevKlGen = fun x : ℝ ↦ -Real.log x - x + 1 := by rfl

/-- Evaluation of `shiftedRevKlGen` at $x$. -/
@[simp, grind =]
theorem shiftedRevKlGen_apply (x : ℝ) : shiftedRevKlGen x = -Real.log x - x + 1 := by rfl

/-- Normalization at $x = 1$: `shiftedRevKlGen 1 = 0`. -/
theorem shiftedRevKlGen_one : shiftedRevKlGen 1 = 0 := by simp [shiftedRevKlGen]

/-- First derivative $\dot{f}(x) = -1/x - 1$ of `shiftedRevKlGen` on $(0, \infty)$. -/
noncomputable def shiftedRevKlGenDeriv (x : ℝ) : ℝ :=
  -(1 / x) - 1

/-- Definitional formula for `shiftedRevKlGenDeriv`. -/
theorem shiftedRevKlGenDeriv_def : shiftedRevKlGenDeriv = fun x : ℝ ↦ -(1 / x) - 1 := by rfl

/-- Evaluation of `shiftedRevKlGenDeriv` at $x$. -/
@[simp, grind =]
theorem shiftedRevKlGenDeriv_apply (x : ℝ) : shiftedRevKlGenDeriv x = -(1 / x) - 1 := by rfl

/-- Inverse derivative $\dot{f}^{-1}(u) = -\frac{1}{u + 1}$ of `shiftedRevKlGen` on
$(-\infty, -1)$. -/
noncomputable def shiftedRevKlGenDerivInv (u : ℝ) : ℝ :=
  -(1 / (u + 1))

/-- Definitional formula for `shiftedRevKlGenDerivInv`. -/
theorem shiftedRevKlGenDerivInv_def :
    shiftedRevKlGenDerivInv = fun u : ℝ ↦ -(1 / (u + 1)) := by rfl

/-- Evaluation of `shiftedRevKlGenDerivInv` at $u$. -/
@[simp, grind =]
theorem shiftedRevKlGenDerivInv_apply (u : ℝ) :
    shiftedRevKlGenDerivInv u = -(1 / (u + 1)) := by rfl

/-- `shiftedRevKlGen` is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_shiftedRevKlGen_Ioi : StrictConvexOn ℝ (Set.Ioi 0) shiftedRevKlGen := by
  have hlog := strictConvexOn_revKlGen_Ioi
  refine ⟨convex_Ioi 0, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have hlt := hlog.2 hx hy hne ha hb hab
  simp only [smul_eq_mul, revKlGen_apply, shiftedRevKlGen_apply] at hlt ⊢
  nlinarith

/-- Derivative formula `HasDerivAt shiftedRevKlGen (shiftedRevKlGenDeriv x) x` for $x > 0$. -/
theorem hasDerivAt_shiftedRevKlGen {x : ℝ} (hx : 0 < x) :
    HasDerivAt shiftedRevKlGen (shiftedRevKlGenDeriv x) x := by
  have h1 : HasDerivAt shiftedRevKlGen (-(x⁻¹) - 1 + 0) x :=
    (((Real.hasDerivAt_log hx.ne').neg).sub (hasDerivAt_id x)).add (hasDerivAt_const x 1)
  convert h1 using 1
  rw [shiftedRevKlGenDeriv_apply, one_div]
  ring

/-- Positivity domain characterization: `0 < shiftedRevKlGenDerivInv u ↔ u < -1`. -/
theorem shiftedRevKlGenDerivInv_pos_iff {u : ℝ} :
    0 < shiftedRevKlGenDerivInv u ↔ u < -1 := by
  rw [shiftedRevKlGenDerivInv_apply, neg_pos, one_div_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Right-inverse identity $\dot{f}(\dot{f}^{-1}(u)) = u$ for $u < -1$. -/
theorem shiftedRevKlGenDeriv_shiftedRevKlGenDerivInv {u : ℝ} (hu : u < -1) :
    shiftedRevKlGenDeriv (shiftedRevKlGenDerivInv u) = u := by
  rw [shiftedRevKlGenDeriv_apply, shiftedRevKlGenDerivInv_apply]
  have hne : u + 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Left-inverse identity $\dot{f}^{-1}(\dot{f}(x)) = x$ for $x > 0$. -/
theorem shiftedRevKlGenDerivInv_shiftedRevKlGenDeriv {x : ℝ} (hx : 0 < x) :
    shiftedRevKlGenDerivInv (shiftedRevKlGenDeriv x) = x := by
  rw [shiftedRevKlGenDerivInv_apply, shiftedRevKlGenDeriv_apply]
  field_simp [hx.ne']
  ring

private lemma sInf_Ioi_eq (a : ℝ) : sInf (Set.Ioi a) = a :=
  le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦
      csInf_le ⟨a, fun _ h ↦ h.le⟩ (Set.mem_Ioi.mpr (by linarith)))
    (le_csInf ⟨a + 1, by simp⟩ fun _ h ↦ h.le)

/-- **Counterexample to printed Eq. (22) ($\lambda^\star = N_{Q, \boldsymbol{z}}(t^\star)$)**:
for $f(x) = -\log x - x + 1$, $Q = \mathrm{vol}|_{[0,1]}$, and $L \equiv 0$, we have
$\mathcal{A} = (0, \infty)$ (`lambdaStar = 0`), while for $\lambda = 1$,
$\mathcal{B}(1) = (1, \infty)$ (`tStar = 1 ∈ A`) and
$N_{Q, \boldsymbol{z}}(t^\star) = N_{Q, \boldsymbol{z}}(1) = 2 \neq 0 = \lambda^\star$. -/
theorem eq22_normalizationFun_tStar_counterexample :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (0, 0))
    IsProbabilityMeasure Q ∧
      permissibleLambdaSet Q L shiftedRevKlGenDerivInv = Set.Ioi 0 ∧
      lambdaStar Q L shiftedRevKlGenDerivInv = 0 ∧
      validBetaSet Q L shiftedRevKlGenDerivInv 1 = Set.Ioi 1 ∧
      tStar Q L shiftedRevKlGenDerivInv 1 = 1 ∧
      tStar Q L shiftedRevKlGenDerivInv 1 ∈ permissibleLambdaSet Q L shiftedRevKlGenDerivInv ∧
      normalizationFun Q L shiftedRevKlGenDerivInv (tStar Q L shiftedRevKlGenDerivInv 1) = 2 ∧
      normalizationFun Q L shiftedRevKlGenDerivInv (tStar Q L shiftedRevKlGenDerivInv 1) ≠
        lambdaStar Q L shiftedRevKlGenDerivInv := by
  intro Q L
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Icc]⟩
  have hL_zero : ∀ θ : ℝ, L θ = 0 := fun θ ↦ by simp [L, empiricalRisk_apply]
  have hsupp_ne : Q.support.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : Q Set.univ = 0 :=
      Measure.measure_univ_eq_zero.mpr (Measure.support_eq_empty_iff.mp hemp)
    have h1 : Q Set.univ = 1 := measure_univ
    rw [h0] at h1
    exact zero_ne_one h1
  have hB_eq : ∀ {gam : ℝ}, 0 < gam →
      validBetaSet Q L shiftedRevKlGenDerivInv gam = Set.Ioi gam := by
    intro gam hgam
    ext t
    rw [mem_validBetaSet_iff, Set.mem_Ioi]
    constructor
    · intro ht
      obtain ⟨θ, hθ⟩ := hsupp_ne
      have hpos := shiftedRevKlGenDerivInv_pos_iff.mp (ht θ hθ)
      rw [hL_zero θ, add_zero, div_lt_iff₀ hgam] at hpos
      linarith
    · intro ht θ _
      rw [shiftedRevKlGenDerivInv_pos_iff, hL_zero θ, add_zero, div_lt_iff₀ hgam]
      linarith
  have hnorm_iff : ∀ {gam t : ℝ}, 0 < gam →
      (IsNormalizingBeta Q L shiftedRevKlGenDerivInv gam t ↔ t = 2 * gam) := by
    intro gam t hgam
    rw [isNormalizingBeta_iff, hB_eq hgam, Set.mem_Ioi]
    have hconst : ermFDROptimalDensity L shiftedRevKlGenDerivInv gam t =
        fun _ ↦ -(1 / (-t / gam + 1)) := by
      ext θ; simp [ermFDROptimalDensity_apply, shiftedRevKlGenDerivInv_apply, hL_zero θ]
    rw [hconst, integral_const, Measure.real, measure_univ]
    simp only [ENNReal.toReal_one, one_smul]
    constructor
    · rintro ⟨ht_gt, _, hint⟩
      have hne1 : t - gam ≠ 0 := by linarith
      have hden : -t / gam + 1 = -(t - gam) / gam := by field_simp [hgam.ne']; ring
      have hsimp : -(1 / (-t / gam + 1)) = gam / (t - gam) := by
        rw [hden]; field_simp [hgam.ne', hne1]
      rw [hsimp, div_eq_one_iff_eq hne1] at hint
      linarith
    · rintro rfl
      refine ⟨by linarith, integrable_const _, ?_⟩
      have hne : -(2 * gam) / gam + 1 ≠ 0 := by
        rw [show -(2 * gam) / gam + 1 = -1 by field_simp [hgam.ne']; ring]
        norm_num
      field_simp [hgam.ne', hne]
      ring
  have hA : permissibleLambdaSet Q L shiftedRevKlGenDerivInv = Set.Ioi 0 := by
    ext gam
    rw [mem_permissibleLambdaSet_iff, Set.mem_Ioi]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, 2 * gam, (hnorm_iff h).mpr rfl⟩⟩
  have hlam_star : lambdaStar Q L shiftedRevKlGenDerivInv = 0 := by
    rw [lambdaStar_def, hA, sInf_Ioi_eq]
  have hB1 : validBetaSet Q L shiftedRevKlGenDerivInv 1 = Set.Ioi 1 := hB_eq zero_lt_one
  have ht_star : tStar Q L shiftedRevKlGenDerivInv 1 = 1 := by
    rw [tStar_def, hB1, sInf_Ioi_eq]
  have ht_mem : tStar Q L shiftedRevKlGenDerivInv 1 ∈
      permissibleLambdaSet Q L shiftedRevKlGenDerivInv := by
    rw [ht_star, hA]; exact zero_lt_one
  have hN1 : normalizationFun Q L shiftedRevKlGenDerivInv 1 = 2 := by
    have hnorm := (hnorm_iff zero_lt_one).mpr (by ring : (2 : ℝ) = 2 * 1)
    have hmono : StrictMonoOn shiftedRevKlGenDerivInv (Set.Iio (-1)) :=
      fun u₁ hu₁ u₂ hu₂ hlt ↦ by
        rw [shiftedRevKlGenDerivInv_apply, shiftedRevKlGenDerivInv_apply]
        rw [Set.mem_Iio] at hu₁ hu₂
        exact neg_lt_neg_iff.mpr ((one_div_lt_one_div_of_neg (by linarith) (by linarith)).mpr
          (by linarith))
    have hN := normalizationFun_spec (Q := Q) (L := L) (fDerivInv := shiftedRevKlGenDerivInv)
      (gam := 1) (by rw [hA]; exact zero_lt_one)
    have hN_gt : 1 < normalizationFun Q L shiftedRevKlGenDerivInv 1 := by
      have := hN.mem_validBetaSet; rwa [hB1, Set.mem_Ioi] at this
    exact normalizationFun_eq_of_isNormalizingBeta_on zero_lt_one hmono hnorm
      (fun θ ↦ by rw [Set.mem_Iio, hL_zero θ, add_zero, div_one]; linarith)
      (fun θ ↦ by rw [Set.mem_Iio, hL_zero θ, add_zero, div_one]; norm_num)
  refine ⟨hQ_prob, hA, hlam_star, hB1, ht_star, ht_mem, ?_, ?_⟩
  · rw [ht_star]; exact hN1
  · rw [ht_star, hN1, hlam_star]; norm_num

/-- **Repaired inverse Eq. (22) relation**: when a strictly increasing normalization function $N$
maps $\mathcal{A}$ onto a set $\mathcal{B}_{\mathrm{int}}$ having a least element
$t^\star = N(\gamma_0)$ with $\gamma_0 \in \mathcal{A}$, then $\gamma_0$ is the least element of
$\mathcal{A}$ ($\lambda^\star = \inf \mathcal{A} = \gamma_0$) and therefore
$N(\lambda^\star) = t^\star$. -/
theorem eq22_repaired_least_eq_inf {A B_int : Set ℝ} {N : ℝ → ℝ} {gam₀ t_min : ℝ}
    (hmono : StrictMonoOn N A) (hgam₀ : gam₀ ∈ A) (hN_eq : N gam₀ = t_min)
    (hsurj : ∀ gam ∈ A, N gam ∈ B_int) (hleast : IsLeast B_int t_min) :
    IsLeast A gam₀ ∧ sInf A = gam₀ ∧ N (sInf A) = t_min := by
  have hleast_A : IsLeast A gam₀ := by
    refine ⟨hgam₀, fun gam hgam ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hN_lt : N gam < N gam₀ := hmono hgam hgam₀ hlt
    have hmin := hleast.2 (hsurj gam hgam)
    linarith
  have hsInf : sInf A = gam₀ := hleast_A.csInf_eq
  exact ⟨hleast_A, hsInf, hsInf.symm ▸ hN_eq⟩

end Papers.arxiv_2402_00501
