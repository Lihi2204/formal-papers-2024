module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Zhong, Per Johansson, Junni L. Zhang,
   "A Two-stage Inference Procedure for Sample Local Average Treatment Effects in Randomized
   Experiments", arXiv:2409.13300 (v1), https://arxiv.org/abs/2409.13300. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13300.Defs
public import Papers.arxiv_2409_13300.RemInference
public import PaperLib.Probability.Distributions.TruncatedGaussianMixture

import Papers.arxiv_2409_13300.CreInference
import Papers.arxiv_2409_13300.FiellerEfficiency
import Papers.arxiv_2409_13300.Lemmas
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# ReM Limiting Parameters, Theorem 4, and Sample Moment Consistency (Section 5)

Formalizes Theorem 4 and sample moment consistency for ReM variance,
projection-variance, and `R²` estimators of Zhong, Johansson, and Zhang (`arXiv:2409.13300v1`)
under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Limiting Parameters from `Condition3` and Theorem 4 -/

section Condition3LimitsAndThm4

/-- Limiting scaled Neyman variance extracted from `Condition3`. -/
def cond3LimPopVarA {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) : ℝ :=
  limPopVarA hc3.prop_limit.choose hc3.var_A₁_limit.choose hc3.var_A₀_limit.choose
    hc3.var_Adiff_limit.choose

/-- Limiting scaled covariate-explained variance extracted from `Condition3`. -/
def cond3LimPopVarAx {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) : ℝ :=
  limPopVarAx hc3.prop_limit.choose hc3.cov_X_limit.choose hc3.cov_A₁X_limit.choose
    hc3.cov_A₀X_limit.choose

/-- Limiting squared multiple correlation `ℝ_A^2` extracted from `Condition3`. -/
def cond3LimPopR2A {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) : ℝ :=
  limPopR2A hc3.prop_limit.choose hc3.var_A₁_limit.choose hc3.var_A₀_limit.choose
    hc3.var_Adiff_limit.choose hc3.cov_X_limit.choose hc3.cov_A₁X_limit.choose
    hc3.cov_A₀X_limit.choose

/-- Limiting scaled upper-bound ReM variance `𝕍_A^{+,ReM}` extracted from `Condition3`. -/
def cond3LimPopVarAReMPlus {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) : ℝ :=
  limPopVarAReMPlus hc3.prop_limit.choose hc3.var_A₁_limit.choose hc3.var_A₀_limit.choose
    hc3.cov_X_limit.choose hc3.cov_A₁X_limit.choose hc3.cov_A₀X_limit.choose

/-- Limiting lower-bound squared correlation `ℝ_A^{2-}` extracted from `Condition3`. -/
def cond3LimPopR2AMinus {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) : ℝ :=
  limPopR2AMinus hc3.prop_limit.choose hc3.var_A₁_limit.choose hc3.var_A₀_limit.choose
    hc3.cov_X_limit.choose hc3.cov_A₁X_limit.choose hc3.cov_A₀X_limit.choose

/-- Convergence of `popR2A` to `cond3LimPopR2A hc3` and `[0, 1]` membership. -/
theorem tendsto_popR2A_of_cond3 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ popR2A (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        atTop (𝓝 (cond3LimPopR2A hc3)) ∧
      cond3LimPopR2A hc3 ∈ Icc (0 : ℝ) 1 :=
  tendsto_popR2A n₁ x Y₁ Y₀ W₁ W₀ hc3.prop_limit.choose_spec.1 hc3.prop_limit.choose_spec.2
    hc3.var_A₁_limit.choose_spec hc3.var_A₀_limit.choose_spec hc3.var_Adiff_limit.choose_spec
    hc3.cov_X_limit.choose_spec.1 hc3.cov_X_limit.choose_spec.2 hc3.cov_A₁X_limit.choose_spec
    hc3.cov_A₀X_limit.choose_spec hnd hnN hle

/-- Convergence of `popR2AMinus` to `cond3LimPopR2AMinus hc3`, `[0, 1]` membership, and
`cond3LimPopR2AMinus hc3 ≤ cond3LimPopR2A hc3`. -/
theorem tendsto_popR2AMinus_of_cond3 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ popR2AMinus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        atTop (𝓝 (cond3LimPopR2AMinus hc3)) ∧
      cond3LimPopR2AMinus hc3 ∈ Icc (0 : ℝ) 1 ∧
      cond3LimPopR2AMinus hc3 ≤ cond3LimPopR2A hc3 :=
  tendsto_popR2AMinus n₁ x Y₁ Y₀ W₁ W₀ hc3.prop_limit.choose_spec.1 hc3.prop_limit.choose_spec.2
    hc3.var_A₁_limit.choose_spec hc3.var_A₀_limit.choose_spec hc3.var_Adiff_limit.choose_spec
    hc3.cov_X_limit.choose_spec.1 hc3.cov_X_limit.choose_spec.2 hc3.cov_A₁X_limit.choose_spec
    hc3.cov_A₀X_limit.choose_spec hnd hnN hle

/-- Uniqueness of `cond3LimPopR2A hc3` for any sequence limit of `popR2A`. -/
theorem cond3LimPopR2A_eq_of_tendsto {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {R2 : ℝ}
    (hR2 : Tendsto (fun n ↦ popR2A (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) atTop (𝓝 R2)) :
    R2 = cond3LimPopR2A hc3 :=
  tendsto_nhds_unique hR2 (tendsto_popR2A_of_cond3 hc3 hnd hnN hle).1

/-- Convergence of the ReM acceptance event probability under `Condition3`. -/
theorem tendsto_remEvent_of_cond3 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hK : 0 < K) {a : ℝ}
    (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
        atTop (𝓝 (cdf (chiSquaredMeasure K) a)) ∧
      0 < cdf (chiSquaredMeasure K) a :=
  tendsto_creSubsetMeasure_remEvent n₁ x hK ha hc3.prop_limit.choose_spec.1
    hc3.prop_limit.choose_spec.2 hc3.cov_X_limit.choose_spec.1 hc3.cov_X_limit.choose_spec.2
    hc3.max_X_decay hnN hle

/-- Asymptotic truncated-Gaussian-mixture distribution of `τ̂_A / √𝕍_A` under ReM packaged with
`Condition3` and `NonDegenerateVarA`. -/
theorem tendstoInDistribution_remMeasure_tauHatA_of_cond3 {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = remMeasure (n₁ n) (x n) a) :
    have : IsProbabilityMeasure (truncGaussianMixLaw K a (cond3LimPopR2A hc3)) :=
      isProbabilityMeasure_truncGaussianMixLaw hK ha _
    TendstoInDistribution (fun n Z ↦
        let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        fpDiffInMeans Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ) /
          √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (truncGaussianMixLaw K a (cond3LimPopR2A hc3)) :=
  tendstoInDistribution_remMeasure_tauHatA n₁ x Y₁ Y₀ W₁ W₀ hA hK ha
    hc3.prop_limit.choose_spec.1 hc3.prop_limit.choose_spec.2 hc3.var_A₁_limit.choose_spec
    hc3.var_A₀_limit.choose_spec hc3.var_Adiff_limit.choose_spec hc3.cov_X_limit.choose_spec.1
    hc3.cov_X_limit.choose_spec.2 hc3.cov_A₁X_limit.choose_spec hc3.cov_A₀X_limit.choose_spec
    hc3.max_A₁_decay hc3.max_A₀_decay hc3.max_X_decay hnd hnN hle μ hμ

/-- Consistency of `tauHatWald` for `complierLATE` under ReM (`\label{Wald_ReM}`, part 1). -/
theorem tendsto_remMeasure_tauHatWald_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)|}) atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  exact tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_tauHatWald_sub hA hc1 (hc3.toCondition2 hnd hnN hle) hnN hle hε)

/-- Truncated-Gaussian-mixture asymptotic distribution of `(τ̂_Wald - τ) / (√𝕍_A / τ_W)` under
ReM (`\label{Wald_ReM}`, part 2). -/
theorem tendstoInDistribution_remMeasure_tauHatWald {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = remMeasure (n₁ n) (x n) a) :
    have : IsProbabilityMeasure (truncGaussianMixLaw K a (cond3LimPopR2A hc3)) :=
      isProbabilityMeasure_truncGaussianMixLaw hK ha _
    TendstoInDistribution (fun n Z ↦
        (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
          (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (truncGaussianMixLaw K a (cond3LimPopR2A hc3)) := by
  have : IsProbabilityMeasure (truncGaussianMixLaw K a (cond3LimPopR2A hc3)) :=
    isProbabilityMeasure_truncGaussianMixLaw hK ha _
  obtain ⟨δ, hδ, hc1_ev⟩ := (Condition1_def W₁ W₀).mp hc1
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  let X : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
    fpDiffInMeans Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ) /
      √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  let s : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) / tauW (W₁ n) (W₀ n)
  have hX := tendstoInDistribution_remMeasure_tauHatA_of_cond3 hA hc3 hnd hK ha hnN hle μ hμ
  have hW_rem : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) - tauW (W₁ n) (W₀ n)|})
      atTop (𝓝 0) := fun _ hε ↦
    tendsto_remMeasure_tauHatW_sub n₁ x a hpa_pos hpa W₁ W₀ hnN hle hc3.prop_limit hε
  have hs : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real {Z | ε ≤ |s n Z - 1|}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hW_rem (ε * δ) (by positivity))
    filter_upwards [hμ, hc1_ev] with n hμn hδn
    have : IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := by rw [remMeasure_def]; infer_instance
    rw [hμn]
    refine measureReal_mono fun Z hZ ↦ ?_
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    have hτW_pos : 0 < tauW (W₁ n) (W₀ n) := hδ.trans_le hδn
    have hs_eq : |s n Z - 1| =
        |fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) - tauW (W₁ n) (W₀ n)| /
          tauW (W₁ n) (W₀ n) := by
      dsimp only [s]; rw [div_sub_one hτW_pos.ne', abs_div, abs_of_pos hτW_pos]
    rw [hs_eq, le_div_iff₀ hτW_pos] at hZ
    exact (mul_le_mul_of_nonneg_left hδn hε.le).trans hZ
  have hdiv : TendstoInDistribution (fun n Z ↦ X n Z / s n Z) atTop (id : ℝ → ℝ)
      μ (truncGaussianMixLaw K a (cond3LimPopR2A hc3)) := by
    simpa only [div_one] using
      hX.div_of_tendsto_measure_abs_sub_ge (c := 1) one_ne_zero
        (fun _ ↦ (measurable_of_countable _).aemeasurable) hs
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hW_rem (δ / 2) (by positivity))
  filter_upwards [hμ, hc1_ev] with n hμn hδn
  have : IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := by rw [remMeasure_def]; infer_instance
  rw [hμn]
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  by_contra hlt; rw [not_le] at hlt
  have hW_ne : fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) ≠ 0 := by
    intro h0; rw [h0, zero_sub, abs_neg, abs_of_pos (hδ.trans_le hδn)] at hlt; linarith
  have heq : (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
      (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)) =
      X n Z / s n Z := by
    dsimp only [X, s]
    rw [tauHatWald_def, diffInMeans_adjPot_eq]
    have hnum : fpDiffInMeans Z (Y₁ n) (Y₀ n) / fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) =
        (fpDiffInMeans Z (Y₁ n) (Y₀ n) - complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) *
          fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n))) /
          fpDiffInMeans Z (wReal (W₁ n)) (wReal (W₀ n)) := by
      field_simp [hW_ne]
    have hdiv_eq (u r w t : ℝ) : (u / w) / (r / t) = (u / r) / (w / t) := by
      simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    rw [hnum, hdiv_eq]
  rw [heq, dist_self] at hZ; exact hε.not_ge hZ

/-- Joint Theorem 4: consistency and truncated-Gaussian-mixture asymptotic
distribution of `tauHatWald` under Mahalanobis rerandomization. -/
theorem rem_wald_consistent_and_asymptotic_normal {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = remMeasure (n₁ n) (x n) a) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)|}) atTop (𝓝 0)) ∧
    (have : IsProbabilityMeasure (truncGaussianMixLaw K a (cond3LimPopR2A hc3)) :=
      isProbabilityMeasure_truncGaussianMixLaw hK ha _
    TendstoInDistribution (fun n Z ↦
        (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
          (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (truncGaussianMixLaw K a (cond3LimPopR2A hc3))) :=
  ⟨fun _ hε ↦ tendsto_remMeasure_tauHatWald_sub hA hc1 hc3 hnd hK ha hnN hle hε,
    tendstoInDistribution_remMeasure_tauHatWald hA hc1 hc3 hnd hK ha hnN hle μ hμ⟩

end Condition3LimitsAndThm4

/-! ### 2. Sample Moment, ReM Variance, and `R²` Consistency under CRE/ReM -/

section RemMomentConsistency

private lemma tendsto_prop_compl_rem {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ}
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (1 - p₁)) := by
  refine (tendsto_const_nhds.sub hprop).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Nat.cast_sub (hle n), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCard_atTop_rem {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (m : ℕ → ℕ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) {p : ℝ} (hp : 0 < p)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p)) :
    Tendsto m atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp ((hm.pos_mul_atTop hp
    (tendsto_natCast_atTop_atTop.comp hnN)).congr' ?_)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armSize_atTop_rem {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (z : Bool) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ if z then n₁ n else Fintype.card (ι n) - n₁ n) atTop atTop := by
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact tendsto_armCard_atTop_rem _ hnN (sub_pos.mpr hp₁.2)
      (tendsto_prop_compl_rem hnN hle hprop)
  · exact tendsto_armCard_atTop_rem n₁ hnN hp₁.1 hprop

private lemma tendsto_card_div_arm_rem {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (z : Bool) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) /
      ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop
      (𝓝 (if z then p₁⁻¹ else (1 - p₁)⁻¹)) := by
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ((tendsto_prop_compl_rem hnN hle hprop).inv₀
      (sub_pos.mpr hp₁.2).ne').congr fun _ ↦ inv_div _ _
  · exact (hprop.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _

private lemma tendsto_max_div_arm_of_decay {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (q : ∀ n, ι n → ℝ) (z : Bool) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hmax : Tendsto (fun n ↦ fpMaxSq (fun i ↦ q n i - fpMean (q n)) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ fpMaxSq (fun i ↦ q n i - fpMean (q n)) /
      ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hrat := tendsto_card_div_arm_rem z hnN hle hp₁ hprop
  have hprod : Tendsto (fun n ↦ (fpMaxSq (fun i ↦ q n i - fpMean (q n)) /
      (Fintype.card (ι n) : ℝ)) * ((Fintype.card (ι n) : ℝ) /
        ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [zero_mul] using hmax.mul hrat
  refine hprod.congr' ((hnN.eventually (eventually_ge_atTop 1)).mono fun n _ ↦ ?_)
  dsimp only
  rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Consistency of `armVar Z (A_z n) z` for `fpVar (A_z n)` under `creSubsetMeasure`. -/
theorem tendsto_creSubsetMeasure_armVar_adjPot_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armVar Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) z -
          fpVar (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))|}) atTop (𝓝 0) := by
  obtain ⟨p₁, hp₁, hprop⟩ := hc3.prop_limit
  have hn_z := tendsto_armSize_atTop_rem z hnN hle hp₁ hprop
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨s₀, hs₀⟩ := hc3.var_A₀_limit
    exact tendsto_creSubsetMeasure_armVar_sub_ge n₁
      (fun n ↦ adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) false hn_z
      (.of_forall hle) (tendsto_max_div_arm_of_decay _ false hnN hle hp₁ hprop hc3.max_A₀_decay)
      (((tendsto_order.1 hs₀).2 (s₀ + 1) (by linarith)).mono fun _ h ↦ h.le) hε
  · obtain ⟨s₁, hs₁⟩ := hc3.var_A₁_limit
    exact tendsto_creSubsetMeasure_armVar_sub_ge n₁
      (fun n ↦ adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) true hn_z
      (.of_forall hle) (tendsto_max_div_arm_of_decay _ true hnN hle hp₁ hprop hc3.max_A₁_decay)
      (((tendsto_order.1 hs₁).2 (s₁ + 1) (by linarith)).mono fun _ h ↦ h.le) hε

/-- Consistency of `armCovQX Z (A_z n) (x n) z` for `fpCovQX (A_z n) (x n)` under
`creSubsetMeasure`. -/
theorem tendsto_creSubsetMeasure_armCovQX_adjPot_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ ‖armCovQX Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) z -
          fpCovQX (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)‖}) atTop (𝓝 0) := by
  obtain ⟨p₁, hp₁, hprop⟩ := hc3.prop_limit
  obtain ⟨Sxx, _, hSxx_lim⟩ := hc3.cov_X_limit
  have hn_z := tendsto_armSize_atTop_rem z hnN hle hp₁ hprop
  let A_z : ∀ n, ι n → ℝ := fun n ↦
    adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  have hmax_A : Tendsto (fun n ↦ fpMaxSq (fun i ↦ A_z n i - fpMean (A_z n)) /
      ((if z then n₁ n else Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 0) := by
    cases z
    · exact tendsto_max_div_arm_of_decay _ false hnN hle hp₁ hprop hc3.max_A₀_decay
    · exact tendsto_max_div_arm_of_decay _ true hnN hle hp₁ hprop hc3.max_A₁_decay
  have hk : ∀ k : Fin K, Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armCovQX Z (A_z n) (x n) z k - fpCovQX (A_z n) (x n) k|}) atTop (𝓝 0) := by
    intro k
    have hkk : Tendsto (fun n ↦ covMatrixX (x n) k k) atTop (𝓝 (Sxx k k)) :=
      ((continuous_apply k).comp (continuous_apply k) :
        Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ M k k).continuousAt.tendsto.comp hSxx_lim
    have hvar_k : ∀ᶠ n in atTop, fpVar (fun i ↦ x n i k) ≤ Sxx k k + 1 :=
      ((tendsto_order.1 hkk).2 (Sxx k k + 1) (by linarith)).mono fun n hn ↦ by
        simpa only [covMatrixX_apply, fpVar_def] using hn.le
    simp_rw [armCovQX_apply, fpCovQX_apply]
    exact tendsto_creSubsetMeasure_armCov_sub_ge n₁ A_z (fun n i ↦ x n i k) z hn_z
      (.of_forall hle) hmax_A hvar_k hε
  have hsum : Tendsto (fun n ↦ ∑ k : Fin K, (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armCovQX Z (A_z n) (x n) z k - fpCovQX (A_z n) (x n) k|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using tendsto_finsetSum univ fun k _ ↦ hk k
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) hsum
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le _)
  intro Z hZ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hZ ⊢; by_contra! hlt
  exact ((pi_norm_lt_iff hε).mpr hlt).not_ge hZ

/-- Sample variance of a binary indicator `wReal W` on any arm is at most `2`. -/
lemma armVar_wReal_le_two_rem {ι : Type*} [Fintype ι] (Z : ι → Bool) (W : ι → Bool)
    (z : Bool) : armVar Z (wReal W) z ≤ 2 := by
  rw [armVar_eq_sum_sq, armMean_def]
  set s := armSet Z z
  rcases lt_or_ge s.card 2 with hlt | hge
  · interval_cases hc : s.card; · rw [Finset.card_eq_zero.mp hc]; norm_num
    · norm_num
  · have hm1 : (0 : ℝ) < (s.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hge)
    have hcard : (0 : ℝ) < (s.card : ℝ) := by linarith
    have hy : ∀ i ∈ s, 0 ≤ wReal W i ∧ wReal W i ≤ 1 := fun i _ ↦ by
      rw [wReal_apply]; split_ifs <;> norm_num
    have hm0 : 0 ≤ (∑ j ∈ s, wReal W j) / (s.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i hi ↦ (hy i hi).1) hcard.le
    have hm1_le : (∑ j ∈ s, wReal W j) / (s.card : ℝ) ≤ 1 :=
      (div_le_one hcard).mpr ((Finset.sum_le_sum fun i hi ↦ (hy i hi).2).trans_eq (by simp))
    have hterm : ∀ i ∈ s, (wReal W i - (∑ j ∈ s, wReal W j) / (s.card : ℝ)) ^ 2 ≤ 1 :=
      fun i hi ↦ by
        rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith [(hy i hi).1, (hy i hi).2]
    rw [div_le_iff₀ hm1]
    have hsum := (Finset.sum_le_sum hterm).trans_eq (by simp : (∑ _ ∈ s, (1 : ℝ)) = s.card)
    nlinarith [show (2 : ℝ) ≤ s.card by exact_mod_cast hge]

private lemma tendsto_remMeasure_armVar_sub_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |armVar Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) z -
          (if z then hc3.var_A₁_limit.choose else hc3.var_A₀_limit.choose)|})
      atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  have hrem := tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_armVar_adjPot_sub z hc3 hnN hle (half_pos hε))
  have hdet : ∀ᶠ n in atTop,
      |fpVar (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) -
        (if z then hc3.var_A₁_limit.choose else hc3.var_A₀_limit.choose)| < ε / 2 := by
    cases z
    · exact Metric.tendsto_nhds.mp hc3.var_A₀_limit.choose_spec (ε / 2) (half_pos hε)
    · exact Metric.tendsto_nhds.mp hc3.var_A₁_limit.choose_spec (ε / 2) (half_pos hε)
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hrem
  filter_upwards [hdet] with n hn; refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  have htri := abs_sub_le (armVar Z (adjPot (if z then Y₁ n else Y₀ n)
    (if z then W₁ n else W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) z)
    (fpVar (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))
    (if z then hc3.var_A₁_limit.choose else hc3.var_A₀_limit.choose)
  linarith [htri, abs_lt.mp hn]

private lemma tendsto_remMeasure_armCovQX_sub_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ ‖armCovQX Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) z -
          (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)‖})
      atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  have hrem := tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_armCovQX_adjPot_sub z hc3 hnN hle (half_pos hε))
  have hdet : ∀ᶠ n in atTop,
      ‖fpCovQX (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) -
        (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)‖ < ε / 2 := by
    cases z
    · simpa only [dist_eq_norm, Bool.false_eq_true, ↓reduceIte] using
        Metric.tendsto_nhds.mp hc3.cov_A₀X_limit.choose_spec (ε / 2) (half_pos hε)
    · simpa only [dist_eq_norm, ↓reduceIte] using
        Metric.tendsto_nhds.mp hc3.cov_A₁X_limit.choose_spec (ε / 2) (half_pos hε)
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hrem
  filter_upwards [hdet] with n hn; refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (armCovQX Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) z)
    (fpCovQX (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
    (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)]

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_remMeasure_armCovX_inv_sub_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ ‖(armCovX Z (x n) z)⁻¹ - hc3.cov_X_limit.choose⁻¹‖}) atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  exact tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_armCovX_inv_sub n₁ x z hnN hle hc3.prop_limit
      hc3.cov_X_limit.choose_spec.1 hc3.cov_X_limit.choose_spec.2 hcent hc3.max_X_decay hε)

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_remMeasure_armCovX_sub_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ ‖armCovX Z (x n) z - hc3.cov_X_limit.choose‖}) atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  exact tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_armCovX_sub_limit n₁ x z hnN hle hc3.prop_limit
      hc3.cov_X_limit.choose_spec.1 hc3.cov_X_limit.choose_spec.2 hcent hc3.max_X_decay hε)

private lemma armVar_adjPot_hat_sub_le {ι : Type*} [Fintype ι] (Z : ι → Bool)
    (Y : ι → ℝ) (W : ι → Bool) (τ τHat : ℝ) (z : Bool) :
    |armVar Z (adjPot Y W τHat) z - armVar Z (adjPot Y W τ) z| ≤
      2 * |τHat - τ| * √(armVar Z (adjPot Y W τ) z * 2) + (τHat - τ) ^ 2 * 2 := by
  have heq : adjPot Y W τHat = adjPot Y W τ - (τHat - τ) • wReal W := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, adjPot_apply]; ring
  rw [heq, armVar_sub_smul]
  have hcs := armCov_abs_le_sqrt_mul_sqrt Z (adjPot Y W τ) (wReal W) z
  have hw2 := armVar_wReal_le_two_rem Z W z
  have hsqrt : √(armVar Z (adjPot Y W τ) z) * √(armVar Z (wReal W) z) ≤
      √(armVar Z (adjPot Y W τ) z * 2) := by
    rw [← Real.sqrt_mul (armVar_nonneg Z _ z)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw2 (armVar_nonneg Z _ z))
  rw [show armVar Z (adjPot Y W τ) z - 2 * (τHat - τ) * armCov Z (adjPot Y W τ) (wReal W) z +
      (τHat - τ) ^ 2 * armVar Z (wReal W) z - armVar Z (adjPot Y W τ) z =
      -2 * (τHat - τ) * armCov Z (adjPot Y W τ) (wReal W) z +
      (τHat - τ) ^ 2 * armVar Z (wReal W) z by ring]
  calc |-2 * (τHat - τ) * armCov Z (adjPot Y W τ) (wReal W) z +
        (τHat - τ) ^ 2 * armVar Z (wReal W) z|
      ≤ |-(2 * (τHat - τ) * armCov Z (adjPot Y W τ) (wReal W) z)| +
          |(τHat - τ) ^ 2 * armVar Z (wReal W) z| := by
        simpa only [neg_mul] using abs_add_le _ _
    _ = 2 * |τHat - τ| * |armCov Z (adjPot Y W τ) (wReal W) z| +
          (τHat - τ) ^ 2 * armVar Z (wReal W) z := by
        rw [abs_neg, abs_mul, abs_mul, abs_two, abs_mul, abs_sq,
          abs_of_nonneg (armVar_nonneg Z _ z)]
    _ ≤ 2 * |τHat - τ| * √(armVar Z (adjPot Y W τ) z * 2) + (τHat - τ) ^ 2 * 2 := by
        gcongr; exact hcs.trans hsqrt

private lemma norm_armCovQX_adjPot_hat_sub_le {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y : ι → ℝ) (W : ι → Bool) (τ τHat : ℝ) (z : Bool)
    {M : ℝ} (hX : ∀ k : Fin K, armCovX Z x z k k ≤ M) :
    ‖armCovQX Z (adjPot Y W τHat) x z - armCovQX Z (adjPot Y W τ) x z‖ ≤
      |τHat - τ| * √(2 * M) := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mpr fun k ↦ ?_
  have hdiff : armCovQX Z (adjPot Y W τHat) x z k - armCovQX Z (adjPot Y W τ) x z k =
      -(τHat - τ) * armCov Z (wReal W) (fun i ↦ x i k) z := by
    have hsub : adjPot Y W τHat = adjPot Y W τ - (τHat - τ) • wReal W := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, adjPot_apply]; ring
    rw [armCovQX_apply, armCovQX_apply, hsub, armCov_sub_left, armCov_smul_left]; ring
  have hcs := armCov_abs_le_sqrt_mul_sqrt Z (wReal W) (fun i ↦ x i k) z
  have hw2 : armVar Z (wReal W) z ≤ 2 := armVar_wReal_le_two_rem Z W z
  have hx_le : armVar Z (fun i ↦ x i k) z ≤ M := by
    simpa only [armCovX_apply, armVar_def] using hX k
  have hprod : √(armVar Z (wReal W) z) * √(armVar Z (fun i ↦ x i k) z) ≤ √(2 * M) := by
    rw [← Real.sqrt_mul (armVar_nonneg Z _ z)]
    exact Real.sqrt_le_sqrt (mul_le_mul hw2 hx_le (armVar_nonneg Z _ z) zero_le_two)
  rw [Pi.sub_apply, Real.norm_eq_abs, hdiff, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (hcs.trans hprod) (abs_nonneg _)

private lemma tendsto_remMeasure_armVar_adjPotHat_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc1 : Condition1 W₁ W₀) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |armVar Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) z -
          (if z then hc3.var_A₁_limit.choose else hc3.var_A₀_limit.choose)|})
      atTop (𝓝 0) := by
  let s_z := if z then hc3.var_A₁_limit.choose else hc3.var_A₀_limit.choose
  have hs_nn : 0 ≤ s_z := by
    cases z <;> simp only [s_z, Bool.false_eq_true, ↓reduceIte]
    · exact ge_of_tendsto hc3.var_A₀_limit.choose_spec (.of_forall fun _ ↦ fpVar_nonneg _)
    · exact ge_of_tendsto hc3.var_A₁_limit.choose_spec (.of_forall fun _ ↦ fpVar_nonneg _)
  let η : ℝ := min (ε / 2) 1
  have hη : 0 < η := lt_min (half_pos hε) one_pos
  let B : ℝ := √((s_z + 1) * 2)
  let δ : ℝ := min 1 ((ε / 2) / (2 * B + 2 + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos (half_pos hε) (by positivity))
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  have h1 := tendsto_remMeasure_armVar_sub_limit z hc3 hK ha hnN hle hη
  have h2 := tendsto_remMeasure_tauHatWald_sub hA hc1 hc3 hnd hK ha hnN hle hδ
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using h1.add h2)
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
  rcases hnot with ⟨hvar_lt, hτ_lt⟩
  set τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  set τHat := tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  set Yz := if z then Y₁ n else Y₀ n
  set Wz := if z then W₁ n else W₀ n
  have hvar_bd : armVar Z (adjPot Yz Wz τ) z < s_z + 1 := by
    linarith [(abs_lt.mp hvar_lt).2, min_le_right (ε / 2) 1]
  have hB_le : √(armVar Z (adjPot Yz Wz τ) z * 2) ≤ B :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvar_bd.le zero_le_two)
  have hδ1 : |τHat - τ| ≤ 1 := hτ_lt.le.trans (min_le_left _ _)
  have hδ2 : |τHat - τ| < (ε / 2) / (2 * B + 2 + 1) := hτ_lt.trans_le (min_le_right _ _)
  have hdiff : |armVar Z (adjPot Yz Wz τHat) z - armVar Z (adjPot Yz Wz τ) z| < ε / 2 := by
    refine (armVar_adjPot_hat_sub_le Z Yz Wz τ τHat z).trans_lt ?_
    have hsq : (τHat - τ) ^ 2 ≤ |τHat - τ| := by
      rw [← sq_abs, sq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ1 (abs_nonneg (τHat - τ))
    have hbd1 : 2 * |τHat - τ| * √(armVar Z (adjPot Yz Wz τ) z * 2) + (τHat - τ) ^ 2 * 2 ≤
        |τHat - τ| * (2 * B + 2 + 1) := by
      have h1' : 2 * |τHat - τ| * √(armVar Z (adjPot Yz Wz τ) z * 2) ≤ 2 * |τHat - τ| * B :=
        mul_le_mul_of_nonneg_left hB_le (by positivity)
      linarith [abs_nonneg (τHat - τ)]
    exact hbd1.trans_lt ((lt_div_iff₀ (by positivity)).mp hδ2)
  rw [Set.mem_ofPred_eq] at hZ
  have htri := abs_sub_le (armVar Z (adjPot Yz Wz τHat) z) (armVar Z (adjPot Yz Wz τ) z) s_z
  have hvar_lt2 : |armVar Z (adjPot Yz Wz τ) z - s_z| < ε / 2 :=
    hvar_lt.trans_le (min_le_left _ _)
  linarith

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_remMeasure_armCovQX_adjPotHat_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc1 : Condition1 W₁ W₀) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ ‖armCovQX Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) z -
          (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)‖})
      atTop (𝓝 0) := by
  let Sxx := hc3.cov_X_limit.choose
  let sx_z := if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose
  let M : ℝ := (∑ k : Fin K, Sxx k k) + 1
  have hSxx_nn : ∀ k : Fin K, 0 ≤ Sxx k k := fun k ↦ by
    have hlim : Tendsto (fun n ↦ covMatrixX (x n) k k) atTop (𝓝 (Sxx k k)) :=
      ((continuous_apply k).comp (continuous_apply k) :
        Continuous fun A : Matrix (Fin K) (Fin K) ℝ ↦ A k k).continuousAt.tendsto.comp
        hc3.cov_X_limit.choose_spec.2
    exact ge_of_tendsto hlim
      (.of_forall fun n ↦ by rw [covMatrixX_apply, ← fpVar_def]; exact fpVar_nonneg _)
  let δ : ℝ := (ε / 2) / (√(2 * M) + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  have h1 := tendsto_remMeasure_armCovQX_sub_limit z hc3 hK ha hnN hle (half_pos hε)
  have h2 := tendsto_remMeasure_armCovX_sub_limit z hc3 hcent hK ha hnN hle one_pos
  have h3 := tendsto_remMeasure_tauHatWald_sub hA hc1 hc3 hnd hK ha hnN hle hδ
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using (h1.add h2).add h3)
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
  rcases hnot with ⟨⟨hcov_lt, hX_lt⟩, hτ_lt⟩
  have hX_bd : ∀ k : Fin K, armCovX Z (x n) z k k ≤ M := fun k ↦ by
    have hentry := (Matrix.norm_lt_iff one_pos).mp hX_lt k k
    rw [Matrix.sub_apply, Real.norm_eq_abs] at hentry
    have hk_le : Sxx k k ≤ ∑ j : Fin K, Sxx j j :=
      Finset.single_le_sum (fun j _ ↦ hSxx_nn j) (Finset.mem_univ k)
    dsimp only [M]
    linarith [(abs_lt.mp hentry).2]
  set τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  set τHat := tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  set Yz := if z then Y₁ n else Y₀ n
  set Wz := if z then W₁ n else W₀ n
  have hdiff : ‖armCovQX Z (adjPot Yz Wz τHat) (x n) z - armCovQX Z (adjPot Yz Wz τ) (x n) z‖ <
      ε / 2 := by
    refine (norm_armCovQX_adjPot_hat_sub_le Z (x n) Yz Wz τ τHat z hX_bd).trans_lt ?_
    have hlt1 : |τHat - τ| * (√(2 * M) + 1) < ε / 2 := (lt_div_iff₀ (by positivity)).mp hτ_lt
    nlinarith [abs_nonneg (τHat - τ)]
  rw [Set.mem_ofPred_eq] at hZ
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (armCovQX Z (adjPot Yz Wz τHat) (x n) z) (armCovQX Z (adjPot Yz Wz τ) (x n) z) sx_z
  linarith

section ScalarAndQuadOp

private lemma tendsto_op_add_real {ι : ℕ → Type*} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, (ι n → Bool) → ℝ} {x₀ y₀ : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |X n Z - x₀|}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |Y n Z - y₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |(X n Z + Y n Z) - (x₀ + y₀)|}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hZ
  have heq : X n Z + Y n Z - (x₀ + y₀) = (X n Z - x₀) + (Y n Z - y₀) := by ring
  rw [heq] at hZ
  linarith [abs_add_le (X n Z - x₀) (Y n Z - y₀)]

private lemma tendsto_op_sub_real {ι : ℕ → Type*} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, (ι n → Bool) → ℝ} {x₀ y₀ : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |X n Z - x₀|}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |Y n Z - y₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |(X n Z - Y n Z) - (x₀ - y₀)|}) atTop (𝓝 0) := by
  refine tendsto_op_add_real hX (fun _ hδ ↦ ?_) hε
  refine (hY _ hδ).congr fun n ↦ congrArg ((P n).real ·) ?_
  ext Z; simp only [Set.mem_ofPred_eq]
  rw [show -Y n Z - -y₀ = -(Y n Z - y₀) by ring, abs_neg]

private lemma tendsto_op_det_mul {ι : ℕ → Type*} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {X : ∀ n, (ι n → Bool) → ℝ} {x₀ : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |X n Z - x₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |a n * X n Z - a₀ * x₀|}) atTop (𝓝 0) := by
  let B : ℝ := |a₀| + 1
  let δ : ℝ := (ε / 2) / B
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  let η : ℝ := (ε / 2) / (|x₀| + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  have ha_ev := (Metric.tendsto_nhds.mp ha (min 1 η) (lt_min one_pos hη)).mono fun n hn ↦ by
    rwa [Real.dist_eq] at hn
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hX δ hδ)
  filter_upwards [ha_ev] with n hna
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  by_contra! hlt
  have ha1 : |a n| ≤ B := by
    have hsub := (abs_sub_abs_le_abs_sub (a n) a₀).trans_lt (hna.trans_le (min_le_left _ _))
    dsimp only [B]; linarith
  have ha2 : |a n - a₀| < η := hna.trans_le (min_le_right _ _)
  have hterm1 : |a n * (X n Z - x₀)| < ε / 2 := by
    rw [abs_mul]
    calc |a n| * |X n Z - x₀| ≤ B * |X n Z - x₀| :=
          mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ < B * δ := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  have hterm2 : |(a n - a₀) * x₀| < ε / 2 := by
    rw [abs_mul]
    calc |a n - a₀| * |x₀| ≤ |a n - a₀| * (|x₀| + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < η * (|x₀| + 1) := mul_lt_mul_of_pos_right ha2 (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  have htri := abs_add_le (a n * (X n Z - x₀)) ((a n - a₀) * x₀)
  rw [show a n * (X n Z - x₀) + (a n - a₀) * x₀ = a n * X n Z - a₀ * x₀ by ring] at htri
  linarith

private lemma tendsto_op_div_real {ι : ℕ → Type*} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, (ι n → Bool) → ℝ} {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0)
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |X n Z - x₀|}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |Y n Z - y₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |X n Z / Y n Z - x₀ / y₀|}) atTop (𝓝 0) := by
  let c : ℝ := |y₀| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hy₀)
  let δX : ℝ := (ε / 2) * c
  let δY : ℝ := min c ((ε / 2) * c * |y₀| / (|x₀| + 1))
  have hδX : 0 < δX := by positivity
  have hδY : 0 < δY := lt_min hc (by positivity)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using (hX δX hδX).add (hY δY hδY))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hZ
  rcases hnot with ⟨hXlt, hYlt⟩
  have hc_lt : c < |Y n Z| := by
    have hsub := abs_sub_abs_le_abs_sub y₀ (Y n Z)
    rw [abs_sub_comm] at hsub
    have hlt1 : |Y n Z - y₀| < |y₀| / 2 := hYlt.trans_le (min_le_left _ _)
    dsimp only [c]; linarith
  have hYne : Y n Z ≠ 0 := abs_pos.mp (hc.trans hc_lt)
  have heq : X n Z / Y n Z - x₀ / y₀ =
      (X n Z - x₀) / Y n Z + x₀ * (y₀ - Y n Z) / (Y n Z * y₀) := by
    field_simp; ring
  have h1 : |(X n Z - x₀) / Y n Z| < ε / 2 := by
    rw [abs_div, div_lt_iff₀ (hc.trans hc_lt)]
    exact hXlt.trans_le (mul_le_mul_of_nonneg_left hc_lt.le (half_pos hε).le)
  have h2 : |x₀ * (y₀ - Y n Z) / (Y n Z * y₀)| < ε / 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_sub_comm y₀]
    have hden : c * |y₀| ≤ |Y n Z| * |y₀| :=
      mul_le_mul_of_nonneg_right hc_lt.le (abs_nonneg _)
    have hnum : |x₀| * |Y n Z - y₀| ≤ (|x₀| + 1) * |Y n Z - y₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hlt2 : (|x₀| + 1) * |Y n Z - y₀| < (ε / 2) * (c * |y₀|) := by
      have hY2 : |Y n Z - y₀| < (ε / 2) * c * |y₀| / (|x₀| + 1) :=
        hYlt.trans_le (min_le_right _ _)
      calc (|x₀| + 1) * |Y n Z - y₀|
          < (|x₀| + 1) * ((ε / 2) * c * |y₀| / (|x₀| + 1)) :=
            mul_lt_mul_of_pos_left hY2 (by positivity)
        _ = (ε / 2) * (c * |y₀|) := by
            rw [mul_div_cancel₀ _ (by positivity), mul_assoc]
    rw [div_lt_iff₀ (mul_pos (hc.trans hc_lt) (abs_pos.mpr hy₀))]
    exact (hnum.trans_lt hlt2).trans_le (mul_le_mul_of_nonneg_left hden (half_pos hε).le)
  rw [heq] at hZ
  linarith [abs_add_le ((X n Z - x₀) / Y n Z) (x₀ * (y₀ - Y n Z) / (Y n Z * y₀))]

open scoped Matrix.Norms.Elementwise in
private lemma abs_dotProduct_mulVec_le {K : ℕ} (u : Fin K → ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (v : Fin K → ℝ) : |u ⬝ᵥ (A *ᵥ v)| ≤ (K : ℝ) ^ 2 * ‖u‖ * ‖A‖ * ‖v‖ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc |∑ i : Fin K, ∑ j : Fin K, u i * (A i j * v j)|
      ≤ ∑ i : Fin K, |∑ j : Fin K, u i * (A i j * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin K, ∑ j : Fin K, |u i * (A i j * v j)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin K, ∑ _ : Fin K, ‖u‖ * ‖A‖ * ‖v‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul, ← mul_assoc]
          exact mul_le_mul (mul_le_mul (norm_le_pi_norm u i)
            ((Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i j)
            (abs_nonneg _) (norm_nonneg _)) (norm_le_pi_norm v j) (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (K : ℝ) ^ 2 * ‖u‖ * ‖A‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_op_quadForm_det {ι : ℕ → Type*} {K : ℕ} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] (v : ∀ n, (ι n → Bool) → Fin K → ℝ) (v₀ : Fin K → ℝ)
    (M : ℕ → Matrix (Fin K) (Fin K) ℝ) (M₀ : Matrix (Fin K) (Fin K) ℝ)
    (hv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ ‖v n Z - v₀‖}) atTop (𝓝 0))
    (hM : Tendsto M atTop (𝓝 M₀)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |v n Z ⬝ᵥ (M n *ᵥ v n Z) - v₀ ⬝ᵥ (M₀ *ᵥ v₀)|})
      atTop (𝓝 0) := by
  let C : ℝ := (K : ℝ) ^ 2 + 1
  let Bv : ℝ := ‖v₀‖ + 1
  let Bm : ℝ := ‖M₀‖ + 1
  let δ : ℝ := min 1 ((ε / 3) / (C * Bm * Bv + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos (by positivity) (by positivity))
  let η : ℝ := min 1 ((ε / 3) / (C * Bv ^ 2 + 1))
  have hη : 0 < η := lt_min one_pos (div_pos (by positivity) (by positivity))
  have hM_ev : ∀ᶠ n in atTop, ‖M n - M₀‖ < η :=
    (Metric.tendsto_nhds.mp hM η hη).mono fun n hn ↦ by simpa only [dist_eq_norm] using hn
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hv δ hδ)
  filter_upwards [hM_ev] with n hMn
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  by_contra! hv_lt
  have hv_le : ‖v n Z‖ ≤ Bv := by
    have h1 := norm_sub_norm_le (v n Z) v₀
    have h2 : ‖v n Z - v₀‖ < 1 := hv_lt.trans_le (min_le_left _ _)
    linarith
  have hM_le : ‖M n‖ ≤ Bm := by
    have h1 := norm_sub_norm_le (M n) M₀
    have h2 : ‖M n - M₀‖ < 1 := hMn.trans_le (min_le_left _ _)
    linarith
  have hdecomp : v n Z ⬝ᵥ (M n *ᵥ v n Z) - v₀ ⬝ᵥ (M₀ *ᵥ v₀) =
      (v n Z - v₀) ⬝ᵥ (M n *ᵥ v n Z) + v₀ ⬝ᵥ ((M n - M₀) *ᵥ v n Z) +
        v₀ ⬝ᵥ (M₀ *ᵥ (v n Z - v₀)) := by
    simp only [sub_dotProduct, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_sub]; ring
  have h1 : |(v n Z - v₀) ⬝ᵥ (M n *ᵥ v n Z)| < ε / 3 := by
    refine (abs_dotProduct_mulVec_le _ _ _).trans_lt ?_
    have hlt1 : ‖v n Z - v₀‖ < (ε / 3) / (C * Bm * Bv + 1) := hv_lt.trans_le (min_le_right _ _)
    calc (K : ℝ) ^ 2 * ‖v n Z - v₀‖ * ‖M n‖ * ‖v n Z‖
        ≤ C * ‖v n Z - v₀‖ * Bm * Bv := by gcongr; linarith
      _ = ‖v n Z - v₀‖ * (C * Bm * Bv) := by ring
      _ ≤ ‖v n Z - v₀‖ * (C * Bm * Bv + 1) := by gcongr; linarith
      _ < ε / 3 := (lt_div_iff₀ (by positivity)).mp hlt1
  have h2 : |v₀ ⬝ᵥ ((M n - M₀) *ᵥ v n Z)| < ε / 3 := by
    refine (abs_dotProduct_mulVec_le _ _ _).trans_lt ?_
    have hlt2 : ‖M n - M₀‖ < (ε / 3) / (C * Bv ^ 2 + 1) := hMn.trans_le (min_le_right _ _)
    calc (K : ℝ) ^ 2 * ‖v₀‖ * ‖M n - M₀‖ * ‖v n Z‖
        ≤ C * Bv * ‖M n - M₀‖ * Bv := by gcongr <;> linarith
      _ = ‖M n - M₀‖ * (C * Bv ^ 2) := by ring
      _ ≤ ‖M n - M₀‖ * (C * Bv ^ 2 + 1) := by gcongr; linarith
      _ < ε / 3 := (lt_div_iff₀ (by positivity)).mp hlt2
  have h3 : |v₀ ⬝ᵥ (M₀ *ᵥ (v n Z - v₀))| < ε / 3 := by
    refine (abs_dotProduct_mulVec_le _ _ _).trans_lt ?_
    have hlt3 : ‖v n Z - v₀‖ < (ε / 3) / (C * Bm * Bv + 1) := hv_lt.trans_le (min_le_right _ _)
    calc (K : ℝ) ^ 2 * ‖v₀‖ * ‖M₀‖ * ‖v n Z - v₀‖
        ≤ C * Bv * Bm * ‖v n Z - v₀‖ := by gcongr <;> linarith
      _ = ‖v n Z - v₀‖ * (C * Bm * Bv) := by ring
      _ ≤ ‖v n Z - v₀‖ * (C * Bm * Bv + 1) := by gcongr; linarith
      _ < ε / 3 := (lt_div_iff₀ (by positivity)).mp hlt3
  rw [hdecomp] at hZ
  have htri1 := abs_add_le ((v n Z - v₀) ⬝ᵥ (M n *ᵥ v n Z) + v₀ ⬝ᵥ ((M n - M₀) *ᵥ v n Z))
    (v₀ ⬝ᵥ (M₀ *ᵥ (v n Z - v₀)))
  have htri2 := abs_add_le ((v n Z - v₀) ⬝ᵥ (M n *ᵥ v n Z)) (v₀ ⬝ᵥ ((M n - M₀) *ᵥ v n Z))
  linarith

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_op_quadForm_rand {ι : ℕ → Type*} {K : ℕ} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] (v : ∀ n, (ι n → Bool) → Fin K → ℝ) (v₀ : Fin K → ℝ)
    (M : ∀ n, (ι n → Bool) → Matrix (Fin K) (Fin K) ℝ) (M₀ : Matrix (Fin K) (Fin K) ℝ)
    (hv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ ‖v n Z - v₀‖}) atTop (𝓝 0))
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ ‖M n Z - M₀‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |v n Z ⬝ᵥ (M n Z *ᵥ v n Z) - v₀ ⬝ᵥ (M₀ *ᵥ v₀)|})
      atTop (𝓝 0) := by
  let C : ℝ := (K : ℝ) ^ 2 + 1
  let Bv : ℝ := ‖v₀‖ + 1
  let Bm : ℝ := ‖M₀‖ + 1
  let δ : ℝ := min 1 ((ε / 3) / (C * Bm * Bv + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos (by positivity) (by positivity))
  let η : ℝ := min 1 ((ε / 3) / (C * Bv ^ 2 + 1))
  have hη : 0 < η := lt_min one_pos (div_pos (by positivity) (by positivity))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using (hv δ hδ).add (hM η hη))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hZ
  rcases hnot with ⟨hv_lt, hM_lt⟩
  have hv_le : ‖v n Z‖ ≤ Bv := by
    have := norm_sub_norm_le (v n Z) v₀
    have : ‖v n Z - v₀‖ < 1 := hv_lt.trans_le (min_le_left _ _)
    linarith
  have hM_le : ‖M n Z‖ ≤ Bm := by
    have := norm_sub_norm_le (M n Z) M₀
    have : ‖M n Z - M₀‖ < 1 := hM_lt.trans_le (min_le_left _ _)
    linarith
  have hdecomp : v n Z ⬝ᵥ (M n Z *ᵥ v n Z) - v₀ ⬝ᵥ (M₀ *ᵥ v₀) =
      (v n Z - v₀) ⬝ᵥ (M n Z *ᵥ v n Z) + v₀ ⬝ᵥ ((M n Z - M₀) *ᵥ v n Z) +
        v₀ ⬝ᵥ (M₀ *ᵥ (v n Z - v₀)) := by
    simp only [sub_dotProduct, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_sub]; ring
  have h1 : |(v n Z - v₀) ⬝ᵥ (M n Z *ᵥ v n Z)| < ε / 3 := by
    refine (abs_dotProduct_mulVec_le _ _ _).trans_lt ?_
    have hlt1 : ‖v n Z - v₀‖ < (ε / 3) / (C * Bm * Bv + 1) := hv_lt.trans_le (min_le_right _ _)
    calc (K : ℝ) ^ 2 * ‖v n Z - v₀‖ * ‖M n Z‖ * ‖v n Z‖
        ≤ C * ‖v n Z - v₀‖ * Bm * Bv := by gcongr; linarith
      _ = ‖v n Z - v₀‖ * (C * Bm * Bv) := by ring
      _ ≤ ‖v n Z - v₀‖ * (C * Bm * Bv + 1) := by gcongr; linarith
      _ < ε / 3 := (lt_div_iff₀ (by positivity)).mp hlt1
  have h2 : |v₀ ⬝ᵥ ((M n Z - M₀) *ᵥ v n Z)| < ε / 3 := by
    refine (abs_dotProduct_mulVec_le _ _ _).trans_lt ?_
    have hlt2 : ‖M n Z - M₀‖ < (ε / 3) / (C * Bv ^ 2 + 1) := hM_lt.trans_le (min_le_right _ _)
    calc (K : ℝ) ^ 2 * ‖v₀‖ * ‖M n Z - M₀‖ * ‖v n Z‖
        ≤ C * Bv * ‖M n Z - M₀‖ * Bv := by gcongr <;> linarith
      _ = ‖M n Z - M₀‖ * (C * Bv ^ 2) := by ring
      _ ≤ ‖M n Z - M₀‖ * (C * Bv ^ 2 + 1) := by gcongr; linarith
      _ < ε / 3 := (lt_div_iff₀ (by positivity)).mp hlt2
  have h3 : |v₀ ⬝ᵥ (M₀ *ᵥ (v n Z - v₀))| < ε / 3 := by
    refine (abs_dotProduct_mulVec_le _ _ _).trans_lt ?_
    have hlt3 : ‖v n Z - v₀‖ < (ε / 3) / (C * Bm * Bv + 1) := hv_lt.trans_le (min_le_right _ _)
    calc (K : ℝ) ^ 2 * ‖v₀‖ * ‖M₀‖ * ‖v n Z - v₀‖
        ≤ C * Bv * Bm * ‖v n Z - v₀‖ := by gcongr <;> linarith
      _ = ‖v n Z - v₀‖ * (C * Bm * Bv) := by ring
      _ ≤ ‖v n Z - v₀‖ * (C * Bm * Bv + 1) := by gcongr; linarith
      _ < ε / 3 := (lt_div_iff₀ (by positivity)).mp hlt3
  rw [hdecomp] at hZ
  have htri1 := abs_add_le ((v n Z - v₀) ⬝ᵥ (M n Z *ᵥ v n Z) + v₀ ⬝ᵥ ((M n Z - M₀) *ᵥ v n Z))
    (v₀ ⬝ᵥ (M₀ *ᵥ (v n Z - v₀)))
  have htri2 := abs_add_le ((v n Z - v₀) ⬝ᵥ (M n Z *ᵥ v n Z)) (v₀ ⬝ᵥ ((M n Z - M₀) *ᵥ v n Z))
  linarith

end ScalarAndQuadOp

private lemma tendsto_op_pi_sub {ι : ℕ → Type*} {K : ℕ} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, (ι n → Bool) → Fin K → ℝ} {x₀ y₀ : Fin K → ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ ‖X n Z - x₀‖}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ ‖Y n Z - y₀‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ ‖(X n Z - Y n Z) - (x₀ - y₀)‖}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hZ
  have htri := norm_add_le (X n Z - x₀) (-(Y n Z - y₀))
  rw [norm_neg, show (X n Z - x₀) + -(Y n Z - y₀) = (X n Z - Y n Z) - (x₀ - y₀) by ext; simp; ring]
    at htri
  linarith

open scoped Matrix.Norms.Elementwise in
private lemma cond3_remVarEst_limit_common {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    {a : ℝ} (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (q₁ q₀ : ∀ n, (ι n → Bool) → ι n → ℝ)
    (hq₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |armVar Z (q₁ n Z) true - hc3.var_A₁_limit.choose|}) atTop (𝓝 0))
    (hq₀ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |armVar Z (q₀ n Z) false - hc3.var_A₀_limit.choose|}) atTop (𝓝 0))
    (hc₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ ‖armCovQX Z (q₁ n Z) (x n) true - hc3.cov_A₁X_limit.choose‖}) atTop (𝓝 0))
    (hc₀ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ ‖armCovQX Z (q₀ n Z) (x n) false - hc3.cov_A₀X_limit.choose‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) * remVarEst (n₁ n) Z (x n) (q₁ n Z) (q₀ n Z) -
        cond3LimPopVarAReMPlus hc3|}) atTop (𝓝 0) := by
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  let p₁ := hc3.prop_limit.choose
  have hp₁ := hc3.prop_limit.choose_spec.1
  have hprop := hc3.prop_limit.choose_spec.2
  let Sxx := hc3.cov_X_limit.choose
  have hSxx_pd := hc3.cov_X_limit.choose_spec.1
  have hSxx_lim := hc3.cov_X_limit.choose_spec.2
  have hn₁_pos : ∀ᶠ n in atTop, 1 ≤ n₁ n := by
    simpa only [↓reduceIte] using
      (tendsto_armSize_atTop_rem true hnN hle hp₁ hprop).eventually (eventually_ge_atTop 1)
  have hn₀_pos : ∀ᶠ n in atTop, 1 ≤ Fintype.card (ι n) - n₁ n := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      (tendsto_armSize_atTop_rem false hnN hle hp₁ hprop).eventually (eventually_ge_atTop 1)
  let r₁ : ℕ → ℝ := fun n ↦ (Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)
  let r₀ : ℕ → ℝ := fun n ↦ (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)
  have hr₁ : Tendsto r₁ atTop (𝓝 p₁⁻¹) := (hprop.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _
  have hr₀ : Tendsto r₀ atTop (𝓝 (1 - p₁)⁻¹) :=
    ((tendsto_prop_compl_rem hnN hle hprop).inv₀ (sub_pos.mpr hp₁.2).ne').congr fun _ ↦
      inv_div _ _
  have hSxx_inv : Tendsto (fun n ↦ (covMatrixX (x n))⁻¹) atTop (𝓝 Sxx⁻¹) :=
    (continuousAt_matrix_inv Sxx (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSxx_pd.det_pos.ne')).tendsto.comp
      hSxx_lim
  have ht₁ := fun δ hδ ↦ tendsto_op_det_mul hr₁ hq₁ (ε := δ) hδ
  have ht₀ := fun δ hδ ↦ tendsto_op_det_mul hr₀ hq₀ (ε := δ) hδ
  have hsum := fun δ hδ ↦ tendsto_op_add_real ht₁ ht₀ (ε := δ) hδ
  have hdq := fun δ hδ ↦ tendsto_op_pi_sub hc₁ hc₀ (ε := δ) hδ
  have hquad := fun δ hδ ↦ tendsto_op_quadForm_det
    (fun n Z ↦ armCovQX Z (q₁ n Z) (x n) true - armCovQX Z (q₀ n Z) (x n) false)
    (hc3.cov_A₁X_limit.choose - hc3.cov_A₀X_limit.choose)
    (fun n ↦ (covMatrixX (x n))⁻¹) Sxx⁻¹ hdq hSxx_inv (ε := δ) hδ
  have hlim := tendsto_op_sub_real hsum hquad hε
  refine hlim.congr'
    (((hnN.eventually (eventually_ge_atTop 1)).and (hn₁_pos.and hn₀_pos)).mono
      fun n ⟨hNn, h1n, h0n⟩ ↦ ?_)
  have h1_ne : (n₁ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0_ne : ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Fintype.card (ι n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1; ext Z; simp only [Set.mem_ofPred_eq]
  have heq : r₁ n * armVar Z (q₁ n Z) true + r₀ n * armVar Z (q₀ n Z) false -
      (armCovQX Z (q₁ n Z) (x n) true - armCovQX Z (q₀ n Z) (x n) false) ⬝ᵥ
        ((covMatrixX (x n))⁻¹ *ᵥ
          (armCovQX Z (q₁ n Z) (x n) true - armCovQX Z (q₀ n Z) (x n) false)) =
      (Fintype.card (ι n) : ℝ) * remVarEst (n₁ n) Z (x n) (q₁ n Z) (q₀ n Z) := by
    dsimp only [r₁, r₀]
    rw [remVarEst_def, remCovEst_def, creCovEst_def, ← armVar_def, ← armVar_def]
    have hdq_eq : (fun k ↦ armCovQX Z (q₁ n Z) (x n) true k -
        armCovQX Z (q₀ n Z) (x n) false k) =
        armCovQX Z (q₁ n Z) (x n) true - armCovQX Z (q₀ n Z) (x n) false := rfl
    rw [hdq_eq]
    field_simp [h1_ne, h0_ne, hN_ne]
  have heq0 : p₁⁻¹ * hc3.var_A₁_limit.choose + (1 - p₁)⁻¹ * hc3.var_A₀_limit.choose -
      (hc3.cov_A₁X_limit.choose - hc3.cov_A₀X_limit.choose) ⬝ᵥ
        (Sxx⁻¹ *ᵥ (hc3.cov_A₁X_limit.choose - hc3.cov_A₀X_limit.choose)) =
      cond3LimPopVarAReMPlus hc3 := by
    rw [cond3LimPopVarAReMPlus, limPopVarAReMPlus_def]
  rw [heq, heq0]

open scoped Matrix.Norms.Elementwise in
private lemma cond3_remProjVarEst_limit_common {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (q₁ q₀ : ∀ n, (ι n → Bool) → ι n → ℝ)
    (hc₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ ‖armCovQX Z (q₁ n Z) (x n) true - hc3.cov_A₁X_limit.choose‖}) atTop (𝓝 0))
    (hc₀ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ ‖armCovQX Z (q₀ n Z) (x n) false - hc3.cov_A₀X_limit.choose‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) * remProjVarEst (n₁ n) Z (x n) (q₁ n Z) (q₀ n Z) -
        cond3LimPopVarAx hc3|}) atTop (𝓝 0) := by
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  let p₁ := hc3.prop_limit.choose
  have hp₁ := hc3.prop_limit.choose_spec.1
  have hprop := hc3.prop_limit.choose_spec.2
  let Sxx := hc3.cov_X_limit.choose
  have hSxx_pd := hc3.cov_X_limit.choose_spec.1
  have hSxx_lim := hc3.cov_X_limit.choose_spec.2
  have hn₁_pos : ∀ᶠ n in atTop, 1 ≤ n₁ n := by
    simpa only [↓reduceIte] using
      (tendsto_armSize_atTop_rem true hnN hle hp₁ hprop).eventually (eventually_ge_atTop 1)
  have hn₀_pos : ∀ᶠ n in atTop, 1 ≤ Fintype.card (ι n) - n₁ n := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      (tendsto_armSize_atTop_rem false hnN hle hp₁ hprop).eventually (eventually_ge_atTop 1)
  let r₁ : ℕ → ℝ := fun n ↦ (Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)
  let r₀ : ℕ → ℝ := fun n ↦ (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)
  have hr₁ : Tendsto r₁ atTop (𝓝 p₁⁻¹) := (hprop.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _
  have hr₀ : Tendsto r₀ atTop (𝓝 (1 - p₁)⁻¹) :=
    ((tendsto_prop_compl_rem hnN hle hprop).inv₀ (sub_pos.mpr hp₁.2).ne').congr fun _ ↦
      inv_div _ _
  have hSxx_inv : Tendsto (fun n ↦ (covMatrixX (x n))⁻¹) atTop (𝓝 Sxx⁻¹) :=
    (continuousAt_matrix_inv Sxx (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSxx_pd.det_pos.ne')).tendsto.comp
      hSxx_lim
  have hq₁ := fun δ hδ ↦ tendsto_op_quadForm_rand (fun n Z ↦ armCovQX Z (q₁ n Z) (x n) true)
    hc3.cov_A₁X_limit.choose (fun n Z ↦ (armCovX Z (x n) true)⁻¹) Sxx⁻¹ hc₁
    (fun _ h ↦ tendsto_remMeasure_armCovX_inv_sub_limit true hc3 hcent hK ha hnN hle h)
    (ε := δ) hδ
  have hq₀ := fun δ hδ ↦ tendsto_op_quadForm_rand (fun n Z ↦ armCovQX Z (q₀ n Z) (x n) false)
    hc3.cov_A₀X_limit.choose (fun n Z ↦ (armCovX Z (x n) false)⁻¹) Sxx⁻¹ hc₀
    (fun _ h ↦ tendsto_remMeasure_armCovX_inv_sub_limit false hc3 hcent hK ha hnN hle h)
    (ε := δ) hδ
  have ht₁ := fun δ hδ ↦ tendsto_op_det_mul hr₁ hq₁ (ε := δ) hδ
  have ht₀ := fun δ hδ ↦ tendsto_op_det_mul hr₀ hq₀ (ε := δ) hδ
  have hsum := fun δ hδ ↦ tendsto_op_add_real ht₁ ht₀ (ε := δ) hδ
  have hdq := fun δ hδ ↦ tendsto_op_pi_sub hc₁ hc₀ (ε := δ) hδ
  have hqd := fun δ hδ ↦ tendsto_op_quadForm_det
    (fun n Z ↦ armCovQX Z (q₁ n Z) (x n) true - armCovQX Z (q₀ n Z) (x n) false)
    (hc3.cov_A₁X_limit.choose - hc3.cov_A₀X_limit.choose)
    (fun n ↦ (covMatrixX (x n))⁻¹) Sxx⁻¹ hdq hSxx_inv (ε := δ) hδ
  have hlim := tendsto_op_sub_real hsum hqd hε
  have heq0 : p₁⁻¹ * (hc3.cov_A₁X_limit.choose ⬝ᵥ (Sxx⁻¹ *ᵥ hc3.cov_A₁X_limit.choose)) +
      (1 - p₁)⁻¹ * (hc3.cov_A₀X_limit.choose ⬝ᵥ (Sxx⁻¹ *ᵥ hc3.cov_A₀X_limit.choose)) -
      (hc3.cov_A₁X_limit.choose - hc3.cov_A₀X_limit.choose) ⬝ᵥ
        (Sxx⁻¹ *ᵥ (hc3.cov_A₁X_limit.choose - hc3.cov_A₀X_limit.choose)) =
      cond3LimPopVarAx hc3 :=
    (limPopVarAx_eq_alt hp₁ hSxx_pd _ _).symm
  refine hlim.congr'
    (((hnN.eventually (eventually_ge_atTop 1)).and (hn₁_pos.and hn₀_pos)).mono
      fun n ⟨hNn, h1n, h0n⟩ ↦ ?_)
  have h1_ne : (n₁ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0_ne : ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Fintype.card (ι n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1; ext Z; simp only [Set.mem_ofPred_eq]
  have heq : r₁ n * (armCovQX Z (q₁ n Z) (x n) true ⬝ᵥ
        ((armCovX Z (x n) true)⁻¹ *ᵥ armCovQX Z (q₁ n Z) (x n) true)) +
      r₀ n * (armCovQX Z (q₀ n Z) (x n) false ⬝ᵥ
        ((armCovX Z (x n) false)⁻¹ *ᵥ armCovQX Z (q₀ n Z) (x n) false)) -
      (armCovQX Z (q₁ n Z) (x n) true - armCovQX Z (q₀ n Z) (x n) false) ⬝ᵥ
        ((covMatrixX (x n))⁻¹ *ᵥ
          (armCovQX Z (q₁ n Z) (x n) true - armCovQX Z (q₀ n Z) (x n) false)) =
      (Fintype.card (ι n) : ℝ) * remProjVarEst (n₁ n) Z (x n) (q₁ n Z) (q₀ n Z) := by
    dsimp only [r₁, r₀]
    rw [remProjVarEst_def, remProjCovEst_def]
    have hdq_eq : (fun k ↦ armCovQX Z (q₁ n Z) (x n) true k -
        armCovQX Z (q₀ n Z) (x n) false k) =
        armCovQX Z (q₁ n Z) (x n) true - armCovQX Z (q₀ n Z) (x n) false := rfl
    rw [hdq_eq]
    field_simp [h1_ne, h0_ne, hN_ne]
  rw [heq, heq0]

/-- Convergence `(Fintype.card (ι n) : ℝ) * remVarEst (adjPot τ) →_p cond3LimPopVarAReMPlus hc3`
under `remMeasure`. -/
theorem tendsto_remMeasure_card_mul_remVarEst_adjPot {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hK : 0 < K) {a : ℝ}
    (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) *
        remVarEst (n₁ n) Z (x n)
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) -
        cond3LimPopVarAReMPlus hc3|}) atTop (𝓝 0) :=
  cond3_remVarEst_limit_common hc3 hnN hle
    (fun n _ ↦ adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (fun n _ ↦ adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (fun _ hδ ↦ by simpa only [↓reduceIte] using
      tendsto_remMeasure_armVar_sub_limit true hc3 hK ha hnN hle hδ)
    (fun _ hδ ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using
      tendsto_remMeasure_armVar_sub_limit false hc3 hK ha hnN hle hδ)
    (fun _ hδ ↦ by simpa only [↓reduceIte] using
      tendsto_remMeasure_armCovQX_sub_limit true hc3 hK ha hnN hle hδ)
    (fun _ hδ ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using
      tendsto_remMeasure_armCovQX_sub_limit false hc3 hK ha hnN hle hδ) hε

/-- Convergence `(Fintype.card (ι n) : ℝ) * remVarEst (adjPot τHat) →_p cond3LimPopVarAReMPlus hc3`
under `remMeasure`. -/
theorem tendsto_remMeasure_card_mul_remVarEst_hat {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) *
        remVarEst (n₁ n) Z (x n)
          (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) -
        cond3LimPopVarAReMPlus hc3|}) atTop (𝓝 0) :=
  cond3_remVarEst_limit_common hc3 hnN hle
    (fun n Z ↦ adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (fun n Z ↦ adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (fun _ hδ ↦ by simpa only [↓reduceIte] using
      tendsto_remMeasure_armVar_adjPotHat_sub true hA hc1 hc3 hnd hK ha hnN hle hδ)
    (fun _ hδ ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using
      tendsto_remMeasure_armVar_adjPotHat_sub false hA hc1 hc3 hnd hK ha hnN hle hδ)
    (fun _ hδ ↦ by simpa only [↓reduceIte] using
      tendsto_remMeasure_armCovQX_adjPotHat_sub true hA hc1 hc3 hnd hcent hK ha hnN hle hδ)
    (fun _ hδ ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using
      tendsto_remMeasure_armCovQX_adjPotHat_sub false hA hc1 hc3 hnd hcent hK ha hnN hle hδ) hε

/-- Convergence of `(Fintype.card (ι n) : ℝ) * popVarAReMPlus` and positivity of
`cond3LimPopVarAReMPlus hc3`. -/
theorem cond3LimPopVarAReMPlus_pos_of_cond3 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
        popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        atTop (𝓝 (cond3LimPopVarAReMPlus hc3)) ∧
      cond3LimPopVarA hc3 ≤ cond3LimPopVarAReMPlus hc3 ∧
      0 < cond3LimPopVarAReMPlus hc3 :=
  tendsto_card_mul_popVarAReMPlus n₁ x Y₁ Y₀ W₁ W₀ hc3.prop_limit.choose_spec.1
    hc3.prop_limit.choose_spec.2 hc3.var_A₁_limit.choose_spec hc3.var_A₀_limit.choose_spec
    hc3.var_Adiff_limit.choose_spec hc3.cov_X_limit.choose_spec.1 hc3.cov_X_limit.choose_spec.2
    hc3.cov_A₁X_limit.choose_spec hc3.cov_A₀X_limit.choose_spec hnd hnN hle

private lemma tendsto_remMeasure_div_popVarAReMPlus_of_card_mul {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀) {a : ℝ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (V : ∀ n, (ι n → Bool) → ℝ)
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) * V n Z - cond3LimPopVarAReMPlus hc3|})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |V n Z / popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|})
      atTop (𝓝 0) := by
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  obtain ⟨hR_lim, _, hR_pos⟩ := cond3LimPopVarAReMPlus_pos_of_cond3 hc3 hnd hnN hle
  have hconst : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z : ι n → Bool | δ ≤ |(Fintype.card (ι n) : ℝ) *
        popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        cond3LimPopVarAReMPlus hc3|}) atTop (𝓝 0) := fun δ hδ ↦
    tendsto_const_nhds.congr' ((Metric.tendsto_nhds.mp hR_lim δ hδ).mono fun n hn ↦ by
      dsimp only
      have hempty : {Z : ι n → Bool | δ ≤ |(Fintype.card (ι n) : ℝ) *
          popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          cond3LimPopVarAReMPlus hc3|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt_of_ge h (by rwa [Real.dist_eq] at hn)
      rw [hempty, measureReal_empty])
  have hdiv := tendsto_op_div_real hR_pos.ne' hV hconst hε
  refine hdiv.congr' ((hnN.eventually (eventually_ge_atTop 1)).mono fun n hNn ↦ ?_)
  have hN_ne : (Fintype.card (ι n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1; ext Z; simp only [Set.mem_ofPred_eq]
  rw [mul_div_mul_left _ _ hN_ne, div_self hR_pos.ne']

/-- Ratio consistency `remVarEst (adjPot τ) / popVarAReMPlus →_p 1` under `remMeasure`. -/
theorem tendsto_remMeasure_remVarEst_adjPot_div_popVarAReMPlus {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |remVarEst (n₁ n) Z (x n)
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) /
          popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|}) atTop (𝓝 0) :=
  tendsto_remMeasure_div_popVarAReMPlus_of_card_mul hc3 hnd hnN hle _
    (fun _ hδ ↦ tendsto_remMeasure_card_mul_remVarEst_adjPot hc3 hK ha hnN hle hδ) hε

/-- Ratio consistency `max 0 (remVarEst (adjPot τHat)) / popVarAReMPlus →_p 1` under
`remMeasure`. -/
theorem tendsto_remMeasure_remVarEst_hat_div_popVarAReMPlus {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |max 0 (remVarEst (n₁ n) Z (x n)
            (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) /
          popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - 1|}) atTop (𝓝 0) := by
  have hraw := tendsto_remMeasure_div_popVarAReMPlus_of_card_mul hc3 hnd hnN hle
    (fun n Z ↦ remVarEst (n₁ n) Z (x n)
      (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))
    (fun _ hδ ↦ tendsto_remMeasure_card_mul_remVarEst_hat hA hc1 hc3 hnd hcent hK ha hnN hle hδ)
    (lt_min hε one_pos)
  obtain ⟨hR_lim, _, hR_pos⟩ := cond3LimPopVarAReMPlus_pos_of_cond3 hc3 hnd hnN hle
  have hR_ev := ((tendsto_order.1 hR_lim).1 0 hR_pos).and (hnN.eventually (eventually_ge_atTop 1))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hraw
  filter_upwards [hR_ev] with n ⟨hRn, _⟩
  have hVp_pos : 0 < popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) :=
    pos_of_mul_pos_right hRn (Nat.cast_nonneg _)
  have : IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := by rw [remMeasure_def]; infer_instance
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢; by_contra! hlt
  have hnonneg : 0 ≤ remVarEst (n₁ n) Z (x n)
      (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) := by
    have h1 : 0 ≤ remVarEst (n₁ n) Z (x n)
          (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) /
        popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := by
      linarith [(abs_lt.mp hlt).1, min_le_right ε 1]
    exact (div_nonneg_iff.mp h1).elim And.left fun h ↦ absurd hVp_pos h.2.not_gt
  rw [max_eq_right hnonneg] at hZ
  exact hZ.not_gt (hlt.trans_le (min_le_left _ _))

private lemma abs_clamp_sub_clamp_le (x y : ℝ) :
    |min 1 (max 0 x) - min 1 (max 0 y)| ≤ |x - y| := by
  have h1 : |max 0 x - max 0 y| ≤ |x - y| := by
    rcases le_max_iff.mp (le_rfl : max 0 x ≤ max 0 x) <;>
    rcases le_max_iff.mp (le_rfl : max 0 y ≤ max 0 y) <;>
    rw [abs_le] at * <;> constructor <;>
      linarith [le_max_left (0 : ℝ) x, le_max_right (0 : ℝ) x,
        le_max_left (0 : ℝ) y, le_max_right (0 : ℝ) y,
        neg_abs_le (x - y), le_abs_self (x - y)]
  have h2 : |min 1 (max 0 x) - min 1 (max 0 y)| ≤ |max 0 x - max 0 y| := by
    rcases min_le_iff.mp (le_rfl : min 1 (max 0 x) ≤ min 1 (max 0 x)) <;>
    rcases min_le_iff.mp (le_rfl : min 1 (max 0 y) ≤ min 1 (max 0 y)) <;>
    rw [abs_le] <;> constructor <;>
      linarith [min_le_left (1 : ℝ) (max 0 x), min_le_right (1 : ℝ) (max 0 x),
        min_le_left (1 : ℝ) (max 0 y), min_le_right (1 : ℝ) (max 0 y),
        neg_abs_le (max 0 x - max 0 y), le_abs_self (max 0 x - max 0 y)]
  exact h2.trans h1

private lemma cond3LimPopR2AMinus_eq {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) :
    cond3LimPopR2AMinus hc3 = cond3LimPopVarAx hc3 / cond3LimPopVarAReMPlus hc3 := by
  rw [cond3LimPopR2AMinus, limPopR2AMinus_def]; rfl

/-- Consistency of `min 1 (max 0 (remR2Ratio ... τ)) →_p cond3LimPopR2AMinus hc3` under
`remMeasure`. -/
theorem tendsto_remMeasure_remR2Ratio_adjPot_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |min 1 (max 0 (remR2Ratio (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
          cond3LimPopR2AMinus hc3|}) atTop (𝓝 0) := by
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  obtain ⟨_, _, hR_pos⟩ := cond3LimPopVarAReMPlus_pos_of_cond3 hc3 hnd hnN hle
  obtain ⟨_, hmem, _⟩ := tendsto_popR2AMinus_of_cond3 hc3 hnd hnN hle
  have hP := fun δ hδ ↦ cond3_remProjVarEst_limit_common hc3 hcent hK ha hnN hle
    (fun n _ ↦ adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (fun n _ ↦ adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (fun _ hδ' ↦ by simpa only [↓reduceIte] using
      tendsto_remMeasure_armCovQX_sub_limit true hc3 hK ha hnN hle hδ')
    (fun _ hδ' ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using
      tendsto_remMeasure_armCovQX_sub_limit false hc3 hK ha hnN hle hδ') (ε := δ) hδ
  have hV := fun δ hδ ↦ tendsto_remMeasure_card_mul_remVarEst_adjPot hc3 hK ha hnN hle (ε := δ) hδ
  have hdiv := tendsto_op_div_real hR_pos.ne' hP hV hε
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hdiv
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n hNn
  have hN_ne : (Fintype.card (ι n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  have heq : min 1 (max 0 (cond3LimPopVarAx hc3 / cond3LimPopVarAReMPlus hc3)) =
      cond3LimPopR2AMinus hc3 := by
    rw [← cond3LimPopR2AMinus_eq hc3, max_eq_right hmem.1, min_eq_right hmem.2]
  have hrat : (Fintype.card (ι n) : ℝ) * remProjVarEst (n₁ n) Z (x n)
        (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) /
      ((Fintype.card (ι n) : ℝ) * remVarEst (n₁ n) Z (x n)
        (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) =
      remR2Ratio (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) := by
    rw [mul_div_mul_left _ _ hN_ne, ← remR2Ratio_eq_div]
  rw [hrat]; rw [← heq] at hZ
  exact hZ.trans (abs_clamp_sub_clamp_le _ _)

/-- Plug-in consistency `remR2Hat →_p cond3LimPopR2AMinus hc3` under `remMeasure`. -/
theorem tendsto_remMeasure_remR2Hat_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |remR2Hat (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          cond3LimPopR2AMinus hc3|}) atTop (𝓝 0) := by
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  obtain ⟨_, _, hR_pos⟩ := cond3LimPopVarAReMPlus_pos_of_cond3 hc3 hnd hnN hle
  obtain ⟨_, hmem, _⟩ := tendsto_popR2AMinus_of_cond3 hc3 hnd hnN hle
  have hP := fun δ hδ ↦ cond3_remProjVarEst_limit_common hc3 hcent hK ha hnN hle
    (fun n Z ↦ adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (fun n Z ↦ adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
    (fun _ hδ' ↦ by simpa only [↓reduceIte] using
      tendsto_remMeasure_armCovQX_adjPotHat_sub true hA hc1 hc3 hnd hcent hK ha hnN hle hδ')
    (fun _ hδ' ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using
      tendsto_remMeasure_armCovQX_adjPotHat_sub false hA hc1 hc3 hnd hcent hK ha hnN hle hδ')
    (ε := δ) hδ
  have hV := fun δ hδ ↦
    tendsto_remMeasure_card_mul_remVarEst_hat hA hc1 hc3 hnd hcent hK ha hnN hle (ε := δ) hδ
  have hdiv := tendsto_op_div_real hR_pos.ne' hP hV hε
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hdiv
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n hNn
  have hN_ne : (Fintype.card (ι n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  have heq : min 1 (max 0 (cond3LimPopVarAx hc3 / cond3LimPopVarAReMPlus hc3)) =
      cond3LimPopR2AMinus hc3 := by
    rw [← cond3LimPopR2AMinus_eq hc3, max_eq_right hmem.1, min_eq_right hmem.2]
  have hrat : (Fintype.card (ι n) : ℝ) * remProjVarEst (n₁ n) Z (x n)
        (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) /
      ((Fintype.card (ι n) : ℝ) * remVarEst (n₁ n) Z (x n)
        (adjPot (Y₁ n) (W₁ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) =
      remR2Ratio (n₁ n) Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        (tauHatWald Z (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) := by
    rw [mul_div_mul_left _ _ hN_ne, ← remR2Ratio_eq_div]
  rw [hrat]; rw [remR2Hat_def] at hZ; rw [← heq] at hZ
  exact hZ.trans (abs_clamp_sub_clamp_le _ _)

end RemMomentConsistency

end Papers.arxiv_2409_13300

end

end
