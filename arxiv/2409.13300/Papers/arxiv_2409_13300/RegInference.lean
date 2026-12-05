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
public import Papers.arxiv_2409_13300.RegAsymptotics
public import Papers.arxiv_2409_13300.RemInference

import Papers.arxiv_2409_13300.FiellerEfficiency
import Papers.arxiv_2409_13300.Lemmas
import Papers.arxiv_2409_13300.RemMoments
import PaperLib.Probability.CentralLimitTheorem.FinitePopulationCLT
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.TruncatedGaussianMixture
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Regression-Adjusted Asymptotic Normality and Theorem 7 (Section 6.1)

Formalizes `\eqref{adist_lin}` and Theorem 7 from Section 6.1 of Zhong,
Johansson, and Zhang (`arXiv:2409.13300v1`) under standard Lean axioms:
* Limiting scaled residual variance `cond3LimPopResVarA` and positivity under
  `NonDegenerateResidualVarA`.
* Orthogonality `fpCovQX (regProjRes q x) x = 0` and max-square Lindeberg decay for `regProjRes`.
* Asymptotic standard normality `\eqref{adist_lin}` of `regEst / √(popVarA - popVarAx)` under both
  CRE (`creSubsetMeasure`, arbitrary `K : ℕ`) and Mahalanobis rerandomization (`remMeasure`,
  `0 < K` and `0 < a`).
* Theorem 7: consistency and asymptotic standard normality of
  `tauHatWaldReg` under both CRE and ReM.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Limiting Residual Variance, Orthogonality, and Projection-Residual Decay -/

section ResidualVarianceAndDecay

/-- Limiting scaled regression-adjusted residual variance `lim_{n → ∞} n 𝕍_A (1 - ℝ_A^2)`
extracted from `Condition3`. -/
def cond3LimPopResVarA {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) : ℝ :=
  limPopVarA hc3.prop_limit.choose hc3.var_A₁_limit.choose hc3.var_A₀_limit.choose
      hc3.var_Adiff_limit.choose -
    limPopVarAx hc3.prop_limit.choose hc3.cov_X_limit.choose hc3.cov_A₁X_limit.choose
      hc3.cov_A₀X_limit.choose

lemma cond3LimPopResVarA_def {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) :
    cond3LimPopResVarA hc3 =
      limPopVarA hc3.prop_limit.choose hc3.var_A₁_limit.choose hc3.var_A₀_limit.choose
          hc3.var_Adiff_limit.choose -
        limPopVarAx hc3.prop_limit.choose hc3.cov_X_limit.choose hc3.cov_A₁X_limit.choose
          hc3.cov_A₀X_limit.choose := by rfl

private lemma tendsto_prop_compl_regi {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ}
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (1 - p₁)) := by
  refine (tendsto_const_nhds.sub hprop).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Nat.cast_sub (hle n), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCard_atTop_regi {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (m : ℕ → ℕ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) {p : ℝ} (hp : 0 < p)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p)) :
    Tendsto m atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp ((hm.pos_mul_atTop hp
    (tendsto_natCast_atTop_atTop.comp hnN)).congr' ?_)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCards_eventually_regi {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto n₁ atTop atTop ∧ Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop :=
  ⟨tendsto_armCard_atTop_regi n₁ hnN hp₁.1 hprop,
    tendsto_armCard_atTop_regi _ hnN (sub_pos.mpr hp₁.2)
      (tendsto_prop_compl_regi hnN hle hprop)⟩

private lemma tendsto_card_mul_popVarA_raw {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      atTop (𝓝 (limPopVarA hc3.prop_limit.choose hc3.var_A₁_limit.choose
        hc3.var_A₀_limit.choose hc3.var_Adiff_limit.choose)) := by
  let p₁ := hc3.prop_limit.choose
  have hp₁ := hc3.prop_limit.choose_spec.1
  have hprop := hc3.prop_limit.choose_spec.2
  have hs₁ := hc3.var_A₁_limit.choose_spec
  have hs₀ := hc3.var_A₀_limit.choose_spec
  have hsd := hc3.var_Adiff_limit.choose_spec
  have h1 := ((hprop.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _).mul hs₁
  have h0 := (((tendsto_prop_compl_regi hnN hle hprop).inv₀
    (sub_pos.mpr hp₁.2).ne').congr fun _ ↦ inv_div _ _).mul hs₀
  rw [limPopVarA_def]
  refine ((h1.add h0).sub hsd).congr' ((hnN.eventually (eventually_ge_atTop 1)).mono fun n hNn ↦ ?_)
  dsimp only; rw [popVarA_def, neymanVar_def]; field_simp [(Nat.cast_pos.mpr hNn).ne']

/-- Convergence of `(card ι) * (popVarA - popVarAx)` to `cond3LimPopResVarA hc3` and positivity
under `NonDegenerateResidualVarA`. -/
theorem tendsto_card_mul_popResVarA_of_cond3 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
        (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        atTop (𝓝 (cond3LimPopResVarA hc3)) ∧
      0 < cond3LimPopResVarA hc3 := by
  have hA := tendsto_card_mul_popVarA_raw hc3 hnN hle
  have hAx := (tendsto_card_mul_popVarAx n₁ x Y₁ Y₀ W₁ W₀ hc3.prop_limit.choose_spec.1
    hc3.prop_limit.choose_spec.2 hc3.cov_X_limit.choose_spec.1 hc3.cov_X_limit.choose_spec.2
    hc3.cov_A₁X_limit.choose_spec hc3.cov_A₀X_limit.choose_spec hnN hle).1
  have hlim : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (𝓝 (cond3LimPopResVarA hc3)) := by
    rw [cond3LimPopResVarA_def]
    simpa only [mul_sub] using hA.sub hAx
  obtain ⟨δ, hδ, hev⟩ := (NonDegenerateResidualVarA_def n₁ x Y₁ Y₀ W₁ W₀).mp hres
  exact ⟨hlim, hδ.trans_le (ge_of_tendsto hlim hev)⟩

private lemma fpCov_sub_left_regi {ι : Type*} [Fintype ι] (q₁ q₂ r : ι → ℝ) :
    fpCov (fun i ↦ q₁ i - q₂ i) r = fpCov q₁ r - fpCov q₂ r := by
  rw [fpCov_def, fpCov_def, fpCov_def, ← sub_div]; congr 1; rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [fpMean_sub]; ring

private lemma fpCov_sum_left_regi {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : κ → ℝ) (q : κ → ι → ℝ) (r : ι → ℝ) :
    fpCov (fun i ↦ ∑ k : κ, u k * q k i) r = ∑ k : κ, u k * fpCov (q k) r := by
  have hm : fpMean (fun i ↦ ∑ k : κ, u k * q k i) = ∑ k : κ, u k * fpMean (q k) := by
    simp only [fpMean_def, sum_div, mul_sum, mul_div_assoc]; exact sum_comm
  simp only [fpCov_def, hm, ← sum_sub_distrib, sum_mul, sum_div, mul_sum, ← mul_div_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma fpCov_sum_right_regi {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (v : κ → ℝ) (r : κ → ι → ℝ) :
    fpCov q (fun i ↦ ∑ k : κ, v k * r k i) = ∑ k : κ, v k * fpCov q (r k) := by
  rw [fpCov_comm, fpCov_sum_left_regi]; exact sum_congr rfl fun k _ ↦ by rw [fpCov_comm]

private lemma covMatrixX_isSymm_regi {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) : (covMatrixX x).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, covMatrixX_apply, fpCov_comm]

/-- Population OLS projection residuals are uncorrelated with covariates:
`fpCovQX (regProjRes q x) x = 0` whenever `IsUnit (covMatrixX x).det`. -/
theorem fpCovQX_regProjRes_eq_zero {ι : Type*} [Fintype ι] {K : ℕ}
    {x : ι → EuclideanSpace ℝ (Fin K)} (hdet : IsUnit (covMatrixX x).det) (q : ι → ℝ) :
    fpCovQX (regProjRes q x) x = 0 := by
  ext b
  rw [fpCovQX_apply, Pi.zero_apply]
  have hp_cov : fpCov (fun i ↦ ∑ k : Fin K, regProjBeta q x k * x i k) (fun i ↦ x i b) =
      fpCovQX q x b := by
    rw [fpCov_sum_left_regi]
    have hmul : (∑ k : Fin K, regProjBeta q x k * fpCov (fun i ↦ x i k) (fun i ↦ x i b)) =
        ((covMatrixX x) *ᵥ regProjBeta q x) b := by
      simp only [Matrix.mulVec, dotProduct]; refine sum_congr rfl fun k _ ↦ ?_
      rw [← covMatrixX_apply x k b,
        show covMatrixX x k b = covMatrixX x b k from
          congrFun (congrFun (covMatrixX_isSymm_regi x) b) k, mul_comm]
    rw [hmul, regProjBeta_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hr : regProjRes q x = fun i ↦ q i - ∑ k : Fin K, regProjBeta q x k * x i k :=
    regProjRes_def q x
  rw [hr, fpCov_sub_left_regi, ← fpCovQX_apply q x b, hp_cov, sub_self]

private lemma tendsto_isUnit_det_covMatrixX_ev {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Sxx : Matrix (Fin K) (Fin K) ℝ}
    (hSxx_pd : Sxx.PosDef) (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx)) :
    ∀ᶠ n in atTop, IsUnit (covMatrixX (x n)).det := by
  have hdet : Tendsto (fun n ↦ (covMatrixX (x n)).det) atTop (𝓝 Sxx.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hSxx_lim
  exact ((tendsto_order.1 hdet).1 0 hSxx_pd.det_pos).mono fun _ hn ↦ isUnit_iff_ne_zero.mpr hn.ne'

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_matrix_inv_of_posDef_regi {K : ℕ} {Sxx : Matrix (Fin K) (Fin K) ℝ}
    (hSxx : Sxx.PosDef) {A : ℕ → Matrix (Fin K) (Fin K) ℝ} (hA : Tendsto A atTop (𝓝 Sxx)) :
    Tendsto (fun n ↦ (A n)⁻¹) atTop (𝓝 Sxx⁻¹) :=
  (continuousAt_matrix_inv Sxx (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSxx.det_pos.ne')).tendsto.comp hA

private lemma tendsto_fpMaxSq_regProjRes_div_card {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) :
    let A_z : ∀ n, ι n → ℝ := fun n ↦
      adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
        (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
    Tendsto (fun n ↦ fpMaxSq (fun i ↦ regProjRes (A_z n) (x n) i -
        fpMean (regProjRes (A_z n) (x n))) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0) := by
  intro A_z
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hc3.cov_X_limit
  let sx_z : Fin K → ℝ := if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose
  have hsx_lim : Tendsto (fun n ↦ fpCovQX (A_z n) (x n)) atTop (𝓝 sx_z) := by
    cases z
    · exact hc3.cov_A₀X_limit.choose_spec
    · exact hc3.cov_A₁X_limit.choose_spec
  have hmaxA : Tendsto (fun n ↦ fpMaxSq (fun i ↦ A_z n i - fpMean (A_z n)) /
      (Fintype.card (ι n) : ℝ)) atTop (𝓝 0) := by
    cases z
    · exact hc3.max_A₀_decay
    · exact hc3.max_A₁_decay
  have hSxx_inv := tendsto_matrix_inv_of_posDef_regi hSxx_pd hSxx_lim
  have hbeta_lim : Tendsto (fun n ↦ regProjBeta (A_z n) (x n)) atTop (𝓝 (Sxx⁻¹ *ᵥ sx_z)) := by
    refine tendsto_pi_nhds.mpr fun k ↦ ?_
    simp only [regProjBeta_def, Matrix.mulVec, dotProduct]
    refine tendsto_finsetSum _ fun j _ ↦ Tendsto.mul ?_ ?_
    · exact ((continuous_apply j).comp (continuous_apply k) :
        Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ M k j).continuousAt.tendsto.comp hSxx_inv
    · exact (continuous_apply j).continuousAt.tendsto.comp hsx_lim
  let B : ℝ := ‖Sxx⁻¹ *ᵥ sx_z‖ + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hbeta_ev : ∀ᶠ n in atTop, ‖regProjBeta (A_z n) (x n)‖ ≤ B :=
    (Metric.tendsto_nhds.mp hbeta_lim 1 one_pos).mono fun n hn ↦ by
      have h1 := norm_sub_norm_le (regProjBeta (A_z n) (x n)) (Sxx⁻¹ *ᵥ sx_z)
      rw [dist_eq_norm] at hn; dsimp only [B]; linarith
  let C : ℝ := 2 * (K : ℝ) ^ 2 * B ^ 2
  have hsum_lim : Tendsto (fun n ↦ 2 * (fpMaxSq (fun i ↦ A_z n i - fpMean (A_z n)) /
      (Fintype.card (ι n) : ℝ)) + C * (fpMaxSq (fun i ↦ ‖x n i‖) /
      (Fintype.card (ι n) : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hmaxA.const_mul 2).add (hc3.max_X_decay.const_mul C)
  refine squeeze_zero' (.of_forall fun _ ↦ div_nonneg (fpMaxSq_nonneg _) (Nat.cast_nonneg _))
    ?_ hsum_lim
  filter_upwards [hnN.eventually (eventually_ge_atTop 1), hbeta_ev] with n hNn hbn
  have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
  have hfp_le : fpMaxSq (fun i ↦ regProjRes (A_z n) (x n) i -
      fpMean (regProjRes (A_z n) (x n))) ≤
      2 * fpMaxSq (fun i ↦ A_z n i - fpMean (A_z n)) + C * fpMaxSq (fun i ↦ ‖x n i‖) := by
    refine (fpMaxSq_le_iff (add_nonneg (mul_nonneg zero_le_two (fpMaxSq_nonneg _))
      (mul_nonneg (by positivity) (fpMaxSq_nonneg _)))).mpr fun i ↦ ?_
    rw [fpMean_regProjRes (hcent n), regProjRes_apply]
    set p : ℝ := ∑ k : Fin K, regProjBeta (A_z n) (x n) k * x n i k
    have hsub : A_z n i - p - fpMean (A_z n) = (A_z n i - fpMean (A_z n)) - p := by ring
    have h2 : ((A_z n i - fpMean (A_z n)) - p) ^ 2 ≤
        2 * (A_z n i - fpMean (A_z n)) ^ 2 + 2 * p ^ 2 := by
      nlinarith [sq_nonneg ((A_z n i - fpMean (A_z n)) + p)]
    have hp_abs : |p| ≤ (K : ℝ) * B * ‖x n i‖ := by
      dsimp only [p]
      calc |∑ k : Fin K, regProjBeta (A_z n) (x n) k * x n i k|
          ≤ ∑ k : Fin K, |regProjBeta (A_z n) (x n) k * x n i k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin K, B * ‖x n i‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul ((norm_le_pi_norm _ k).trans hbn)
              (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x n i) k)
              (abs_nonneg _) hB.le
        _ = (K : ℝ) * B * ‖x n i‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hp2 : p ^ 2 ≤ ((K : ℝ) * B) ^ 2 * fpMaxSq (fun j ↦ ‖x n j‖) := by
      calc p ^ 2 = |p| ^ 2 := (sq_abs p).symm
        _ ≤ ((K : ℝ) * B * ‖x n i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp_abs 2
        _ = ((K : ℝ) * B) ^ 2 * ‖x n i‖ ^ 2 := by ring
        _ ≤ ((K : ℝ) * B) ^ 2 * fpMaxSq (fun j ↦ ‖x n j‖) :=
            mul_le_mul_of_nonneg_left (sq_le_fpMaxSq (fun j ↦ ‖x n j‖) i) (sq_nonneg _)
    have hp_sq : 2 * p ^ 2 ≤ C * fpMaxSq (fun j ↦ ‖x n j‖) := by
      rw [show C = 2 * ((K : ℝ) * B) ^ 2 by dsimp only [C]; ring]
      exact (mul_le_mul_of_nonneg_left hp2 zero_le_two).trans_eq (by ring)
    have hd_sq : 2 * (A_z n i - fpMean (A_z n)) ^ 2 ≤
        2 * fpMaxSq (fun j ↦ A_z n j - fpMean (A_z n)) :=
      mul_le_mul_of_nonneg_left (sq_le_fpMaxSq (fun j ↦ A_z n j - fpMean (A_z n)) i) zero_le_two
    rw [hsub]; exact h2.trans (add_le_add hd_sq hp_sq)
  calc _ ≤ (2 * fpMaxSq (fun i ↦ A_z n i - fpMean (A_z n)) +
          C * fpMaxSq (fun i ↦ ‖x n i‖)) / (Fintype.card (ι n) : ℝ) :=
        div_le_div_of_nonneg_right hfp_le hNr.le
    _ = _ := by ring

end ResidualVarianceAndDecay

/-! ### 2. Asymptotic Standard Normality `\eqref{adist_lin}` under CRE and ReM -/

section RegEstAsymptoticNormality

private lemma tendsto_card_div_min_regi {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ)
    {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ)) atTop (𝓝 (min p₁ (1 - p₁))⁻¹) := by
  have hmin : Tendsto (fun n ↦ ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) /
      (Fintype.card (ι n) : ℝ)) atTop (𝓝 (min p₁ (1 - p₁))) :=
    (hprop.min (tendsto_prop_compl_regi hnN hle hprop)).congr'
      ((hnN.eventually (eventually_ge_atTop 1)).mono fun n _ ↦ by
        dsimp only; rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)])
  exact (hmin.inv₀ (lt_min hp₁.1 (sub_pos.mpr hp₁.2)).ne').congr fun _ ↦ inv_div _ _

private lemma tendstoInDistribution_regEstA_of_projRes {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hproj : TendstoInDistribution (fun n Z ↦
        let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        fpDiffInMeans Z (regProjRes (adjPot (Y₁ n) (W₁ n) τ) (x n))
            (regProjRes (adjPot (Y₀ n) (W₀ n) τ) (x n)) /
          √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1))
    (herr : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real
      {Z | ε ≤ √(Fintype.card (ι n) : ℝ) *
        |regEst Z (x n) (obsValue Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
          fpDiffInMeans Z
            (regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
            (regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
              (x n))|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n Z ↦
        let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        regEst Z (x n) (obsValue Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ)) /
          √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) := by
  obtain ⟨δ, hδ, hres_ev⟩ := (NonDegenerateResidualVarA_def n₁ x Y₁ Y₀ W₁ W₀).mp hres
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hproj
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (herr (ε * √δ) (by positivity))
  filter_upwards [hnN.eventually (eventually_ge_atTop 1), hres_ev] with n hNn hδn
  have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
  have hres_pos : 0 < popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
      popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) :=
    pos_of_mul_pos_right (hδ.trans_le hδn) hNr.le
  have hden_ge : √δ ≤ √((Fintype.card (ι n) : ℝ) *
      (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) :=
    Real.sqrt_le_sqrt hδn
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hZ ⊢
  rw [← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr hres_pos)] at hZ
  have hdiv_eq : √(Fintype.card (ι n) : ℝ) *
      |regEst Z (x n) (obsValue Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
        fpDiffInMeans Z
          (regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
          (regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))| /
      √((Fintype.card (ι n) : ℝ) *
        (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) =
      |regEst Z (x n) (obsValue Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
        fpDiffInMeans Z
          (regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
          (regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))| /
      √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) := by
    rw [Real.sqrt_mul hNr.le]
    field_simp [(Real.sqrt_pos.mpr hNr).ne', (Real.sqrt_pos.mpr hres_pos).ne']
  rw [← hdiv_eq, le_div_iff₀ (Real.sqrt_pos.mpr (hδ.trans_le hδn))] at hZ
  exact (mul_le_mul_of_nonneg_left hden_ge hε.le).trans hZ

/-- Asymptotic standard normality of `regEst / √(popVarA - popVarAx)` (`\eqref{adist_lin}`)
under complete randomization `creSubsetMeasure` for any `K : ℕ`. -/
theorem tendstoInDistribution_creSubsetMeasure_regEstA {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = creSubsetMeasure (ι n) (n₁ n)) :
    TendstoInDistribution (fun n Z ↦
        let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        regEst Z (x n) (obsValue Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ)) /
          √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  obtain ⟨p₁, hp₁, hprop⟩ := hc3.prop_limit
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hc3.cov_X_limit
  obtain ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regi hnN hle hp₁ hprop
  obtain ⟨δ, hδ, hres_ev⟩ := (NonDegenerateResidualVarA_def n₁ x Y₁ Y₀ W₁ W₀).mp hres
  have hdet_ev := tendsto_isUnit_det_covMatrixX_ev hSxx_pd hSxx_lim
  have hN_pos := hnN.eventually (eventually_ge_atTop 1)
  have h1_pos := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos := hn₀.eventually (eventually_ge_atTop 1)
  let R₁ : ∀ n, ι n → ℝ := fun n ↦
    regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)
  let R₀ : ∀ n, ι n → ℝ := fun n ↦
    regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)
  have hV_pos : ∀ᶠ n in atTop, 0 < neymanVar (n₁ n) (R₁ n) (R₀ n) := by
    filter_upwards [hdet_ev, hres_ev, hN_pos] with n hdn hδn _
    rw [neymanVar_regProjRes_adjPot hdn]
    exact pos_of_mul_pos_right (hδ.trans_le hδn) (Nat.cast_nonneg _)
  have hlind : ∀ z : Bool, Tendsto (fun n ↦ fpMaxSq (fun i ↦ (if z then R₁ n else R₀ n) i -
        fpMean (if z then R₁ n else R₀ n)) /
      (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
        neymanVar (n₁ n) (R₁ n) (R₀ n))) atTop (𝓝 0) := fun z ↦ by
    have hmax := tendsto_fpMaxSq_regProjRes_div_card z hc3 hcent hnN
    have hratm := tendsto_card_div_min_regi n₁ hp₁ hprop hnN hle
    refine squeeze_zero'
      (hV_pos.mono fun _ hvp ↦ div_nonneg (fpMaxSq_nonneg _) (mul_nonneg (sq_nonneg _) hvp.le))
      ?_ (by simpa only [mul_zero, zero_div] using ((hratm.pow 2).mul hmax).div_const δ)
    filter_upwards [h1_pos, h0_pos, hN_pos, hres_ev, hdet_ev] with n h1n h0n hNn hδn hdn
    have hm_pos : (0 : ℝ) < ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_min h1n h0n)
    have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
    have hmax_eq : (if z then R₁ n else R₀ n) =
        regProjRes (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) := by cases z <;> rfl
    rw [hmax_eq]
    rw [show ((Fintype.card (ι n) : ℝ) / ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ)) ^ 2
        * (fpMaxSq (fun i ↦ regProjRes (adjPot (if z then Y₁ n else Y₀ n)
            (if z then W₁ n else W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) i -
          fpMean (regProjRes (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))) /
          (Fintype.card (ι n) : ℝ)) / δ =
        fpMaxSq (fun i ↦ regProjRes (adjPot (if z then Y₁ n else Y₀ n)
            (if z then W₁ n else W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) i -
          fpMean (regProjRes (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))) /
          (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
            (δ / (Fintype.card (ι n) : ℝ))) by
      field_simp [hm_pos.ne', hNr.ne', hδ.ne']]
    refine div_le_div_of_nonneg_left (fpMaxSq_nonneg _)
      (mul_pos (sq_pos_of_pos hm_pos) (div_pos hδ hNr)) ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [neymanVar_regProjRes_adjPot hdn, div_le_iff₀ hNr]; linarith
  have hclt := tendstoInDistribution_diffInMeans_div_sqrt_creSubsetMeasure n₁ R₁ R₀ hn₁ hn₀ hle
    hV_pos (by simpa only [↓reduceIte] using hlind true)
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hlind false)
  have hproj : TendstoInDistribution (fun n Z ↦
      let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      fpDiffInMeans Z (regProjRes (adjPot (Y₁ n) (W₁ n) τ) (x n))
          (regProjRes (adjPot (Y₀ n) (W₀ n) τ) (x n)) /
        √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) := by
    refine ⟨fun _ ↦ (measurable_of_countable _).aemeasurable, hclt.aemeasurable_limit,
      hclt.tendsto.congr' ?_⟩
    filter_upwards [hμ, hdet_ev] with n hμn hdn
    have hmean0 := fpMean_regProjRes_adjPot_sub (Y₁ := Y₁ n) (Y₀ := Y₀ n) (hcent n)
      (tauW_pos_of_assumption1 (hA n)).ne'
    refine Subtype.ext (congrArg₂ Measure.map ?_ hμn.symm)
    ext Z; dsimp only [R₁, R₀]; rw [hmean0, sub_zero, neymanVar_regProjRes_adjPot hdn]
  refine tendstoInDistribution_regEstA_of_projRes hres hnN μ hproj fun ε hε ↦ ?_
  refine (tendsto_creSubsetMeasure_sqrt_card_mul_regEst_adjPot_sub_projRes hc3 hcent hnN hle
    hε).congr' (hμ.mono fun n hμn ↦ by dsimp only; rw [hμn])

private lemma tendsto_measureReal_dist_const_eq_zero_regj {E : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [PseudoMetricSpace E] {P : ∀ n, Measure (Ω n)}
    {f : ℕ → E} {c : E} (hf : Tendsto f atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {_ω : Ω n | ε ≤ dist (f n) c}) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' ((Metric.tendsto_nhds.mp hf ε hε).mono fun n hn ↦ by
    dsimp only; rw [Set.eq_empty_of_forall_notMem (s := {_ω : Ω n | ε ≤ dist (f n) c})
      fun _ h ↦ not_lt_of_ge h hn, measureReal_empty])

private lemma fpCov_mul_left_right_regj {ι : Type*} [Fintype ι] (a b : ℝ) (q r : ι → ℝ) :
    fpCov (fun i ↦ a * q i) (fun i ↦ b * r i) = a * b * fpCov q r := by
  change fpCov (a • q) (b • r) = _; rw [fpCov_smul_left, fpCov_smul_right]; ring

private lemma diffInMeans_M_x_regj {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool) (c : ℝ)
    (M : Matrix (Fin K) (Fin K) ℝ) (x : ι → EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    fpDiffInMeans Z (fun i ↦ c * (M *ᵥ (x i).ofLp) j) (fun i ↦ c * (M *ᵥ (x i).ofLp) j) =
      c * (M *ᵥ diffInMeansX Z x) j := by
  change fpDiffInMeans Z (c • fun i ↦ (M *ᵥ (x i).ofLp) j) (c • fun i ↦ (M *ᵥ (x i).ofLp) j) = _
  rw [fpDiffInMeans_def, armMean_smul, armMean_smul]
  have hsm : (c * armMean Z (fun i ↦ (M *ᵥ (x i).ofLp) j) true -
      c * armMean Z (fun i ↦ (M *ᵥ (x i).ofLp) j) false) =
      c * (armMean Z (fun i ↦ (M *ᵥ (x i).ofLp) j) true -
        armMean Z (fun i ↦ (M *ᵥ (x i).ofLp) j) false) := by ring
  rw [hsm]; congr 1
  simp only [Matrix.mulVec, dotProduct, diffInMeansX_apply, fpDiffInMeans_def]
  have harm (z : Bool) : armMean Z (fun i ↦ ∑ k : Fin K, M j k * x i k) z =
      ∑ k : Fin K, M j k * armMean Z (fun i ↦ x i k) z := by
    simp only [armMean_def, Finset.sum_div, Finset.mul_sum, mul_div_assoc]; exact Finset.sum_comm
  rw [harm true, harm false, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tendsto_neymanCov_M_x_regj {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ)
    {p₁ : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (j l : Fin K) :
    let cX : ℕ → ℝ := fun n ↦ √(((n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) *
      (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)))
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      neymanCov (n₁ n) (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) j)
        (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) j) (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) l)
        (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) l)) atTop (𝓝 ((M * Sxx * Mᵀ) j l)) := by
  intro cX; have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regi hnN hle hp₁ hprop
  have hcont : Continuous fun S : Matrix (Fin K) (Fin K) ℝ ↦ (M * S * Mᵀ) j l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  refine (hcont.continuousAt.tendsto.comp hSxx_lim).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1), hn₁.eventually (eventually_ge_atTop 1),
    hn₀.eventually (eventually_ge_atTop 1)] with n hNn h1n h0n
  have hadd : (n₁ n : ℝ) + ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) = Fintype.card (ι n) := by
    exact_mod_cast Nat.add_sub_of_le (hle n)
  have hcov_M : fpCov (fun i ↦ (M *ᵥ (x n i).ofLp) j) (fun i ↦ (M *ᵥ (x n i).ofLp) l) =
      (M * covMatrixX (x n) * Mᵀ) j l := by
    simp only [Matrix.mulVec, dotProduct]; rw [fpCov_sum_left_regi (M j) (fun a i ↦ x n i a)]
    simp_rw [fpCov_sum_right_regi _ (M l) (fun b i ↦ x n i b), Matrix.mul_apply,
      Matrix.transpose_apply, covMatrixX_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [Function.comp_apply]; rw [neymanCov_def]; simp_rw [sub_self]
  rw [show fpCov (fun _ ↦ (0 : ℝ)) _ = 0 by simp [fpCov_def, fpMean_def], zero_div, sub_zero,
    fpCov_mul_left_right_regj, hcov_M]; dsimp only [cX]; rw [Real.mul_self_sqrt (by positivity)]
  field_simp [(Nat.cast_pos.mpr hNn).ne', (Nat.cast_pos.mpr h1n).ne', (Nat.cast_pos.mpr h0n).ne']
  rw [← hadd]; ring

private lemma tendsto_maxSq_M_x_regj {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ)
    {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (j : Fin K) :
    let cX : ℕ → ℝ := fun n ↦ √(((n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) *
      (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)))
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      fpMaxSq (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) j -
        fpMean (fun l ↦ cX n * (M *ᵥ (x n l).ofLp) j)) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  intro cX; have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regi hnN hle hp₁ hprop
  let C : ℝ := 4 * (K : ℝ) * (∑ l : Fin K, (M j l) ^ 2)
  refine squeeze_zero' (.of_forall fun _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (fpMaxSq_nonneg _)) (sq_nonneg _)) ?_ (by simpa [mul_zero] using
      (((tendsto_card_div_min_regi n₁ hp₁ hprop hnN hle).pow 2).const_mul C).mul hmaxX)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1), hn₁.eventually (eventually_ge_atTop 1),
    hn₀.eventually (eventually_ge_atTop 1)] with n hNn h1n h0n
  have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
  have hm_pos : (0 : ℝ) < ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min h1n h0n)
  have hcX_sq : (cX n) ^ 2 ≤ 1 := by
    dsimp only [cX]; rw [Real.sq_sqrt (by positivity)]
    exact (mul_le_of_le_one_left (by positivity)
      ((div_le_one hNr).mpr (by exact_mod_cast hle n))).trans
      ((div_le_one hNr).mpr (by exact_mod_cast Nat.sub_le _ _))
  have hfp_norm (a : Fin K) :
      fpMaxSq (fun i ↦ x n i a - fpMean (fun m ↦ x n m a)) ≤ 4 * fpMaxSq (fun i ↦ ‖x n i‖) := by
    set Mm := fpMaxSq (fun i ↦ ‖x n i‖)
    have hx_sq (i : ι n) : (x n i a) ^ 2 ≤ Mm := by
      have h1 := PiLp.norm_apply_le (x n i) a; rw [Real.norm_eq_abs] at h1
      exact (sq_abs (x n i a) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2).trans
        (sq_le_fpMaxSq (fun m ↦ ‖x n m‖) i)
    have hmean_sq : (fpMean (fun m ↦ x n m a)) ^ 2 ≤ Mm := by
      have hma : |fpMean (fun m ↦ x n m a)| ≤ √Mm := by
        rw [fpMean_def, abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          Real.abs_le_sqrt (hx_sq i)).trans_eq (by simp [nsmul_eq_mul, mul_comm]))
      calc (fpMean (fun m ↦ x n m a)) ^ 2 = |fpMean (fun m ↦ x n m a)| ^ 2 := (sq_abs _).symm
        _ ≤ (√Mm) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hma 2
        _ = Mm := Real.sq_sqrt (fpMaxSq_nonneg _)
    exact (fpMaxSq_le_iff (mul_nonneg (by norm_num) (fpMaxSq_nonneg _))).mpr fun i ↦ by
      nlinarith [sq_nonneg (x n i a + fpMean (fun m ↦ x n m a)), hx_sq i, hmean_sq]
  have hfp_le : fpMaxSq (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) j -
      fpMean (fun l ↦ cX n * (M *ᵥ (x n l).ofLp) j)) ≤ C * fpMaxSq (fun i ↦ ‖x n i‖) := by
    refine (fpMaxSq_le_iff (mul_nonneg (by positivity) (fpMaxSq_nonneg _))).mpr fun i ↦ ?_
    have hm : fpMean (fun m ↦ cX n * (M *ᵥ (x n m).ofLp) j) =
        cX n * ∑ l : Fin K, M j l * fpMean (fun m ↦ x n m l) := by
      change fpMean (cX n • fun m ↦ ∑ l : Fin K, M j l * x n m l) = _
      rw [fpMean_smul]; congr 1
      simp only [fpMean_def, Finset.sum_div, Finset.mul_sum, mul_div_assoc]; exact Finset.sum_comm
    have hdiff : cX n * (M *ᵥ (x n i).ofLp) j - fpMean (fun m ↦ cX n * (M *ᵥ (x n m).ofLp) j) =
        cX n * ∑ l : Fin K, M j l * (x n i l - fpMean (fun m ↦ x n m l)) := by
      rw [hm]; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_bd : ∑ l : Fin K, (x n i l - fpMean (fun m ↦ x n m l)) ^ 2 ≤
        4 * (K : ℝ) * fpMaxSq (fun m ↦ ‖x n m‖) :=
      (Finset.sum_le_sum fun l _ ↦
        (sq_le_fpMaxSq (fun i' ↦ x n i' l - fpMean (fun m ↦ x n m l)) i).trans
          (hfp_norm l)).trans_eq (by simp; ring)
    rw [hdiff, mul_pow]
    exact (mul_le_mul hcX_sq (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M j) _) (sq_nonneg _)
      zero_le_one).trans (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left hsum_bd
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by dsimp only [C]; ring))
  calc _ ≤ (Fintype.card (ι n) : ℝ) * (C * fpMaxSq (fun i ↦ ‖x n i‖)) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfp_le (Nat.cast_nonneg _))
          (sq_nonneg _)
    _ = _ := by rw [Nat.cast_min]; field_simp [hNr.ne', hm_pos.ne']

private lemma tendsto_whitened_inv_regj {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) {Sxx : Matrix (Fin K) (Fin K) ℝ}
    (M : Matrix (Fin K) (Fin K) ℝ) (hSxx_pd : Sxx.PosDef)
    (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hM_det : IsUnit M.det) (hM_inv : Mᵀ * M = Sxx⁻¹) :
    Tendsto (fun n (p : Fin K × Fin K) ↦ ((M⁻¹)ᵀ * (covMatrixX (x n))⁻¹ * M⁻¹) p.1 p.2)
      atTop (𝓝 (fun p : Fin K × Fin K ↦ (1 : Matrix (Fin K) (Fin K) ℝ) p.1 p.2)) := by
  refine tendsto_pi_nhds.mpr fun p ↦ ?_
  have hconj : (M⁻¹)ᵀ * Sxx⁻¹ * M⁻¹ = 1 := by
    have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det
    have hMT : (M⁻¹)ᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
    calc (M⁻¹)ᵀ * Sxx⁻¹ * M⁻¹ = (M⁻¹)ᵀ * (Mᵀ * (M * M⁻¹)) := by
          rw [← hM_inv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMM, Matrix.mul_one, hMT]
  have hcont : Continuous fun S : Matrix (Fin K) (Fin K) ℝ ↦ ((M⁻¹)ᵀ * S * M⁻¹) p.1 p.2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  have hlim := hcont.continuousAt.tendsto.comp (tendsto_matrix_inv_of_posDef_regi hSxx_pd hSxx_lim)
  rwa [Function.comp_def, hconj] at hlim

private lemma mahaDist_eq_whitened_regj {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ) (hM_det : IsUnit M.det)
    (Z : ι → Bool) :
    let v := (√((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ))) •
      diffInMeansX Z x
    (M *ᵥ v) ⬝ᵥ (((M⁻¹)ᵀ * (covMatrixX x)⁻¹ * M⁻¹) *ᵥ (M *ᵥ v)) = mahaDist n₁ x Z := by
  intro v
  calc (M *ᵥ v) ⬝ᵥ (((M⁻¹)ᵀ * (covMatrixX x)⁻¹ * M⁻¹) *ᵥ (M *ᵥ v))
      = (M *ᵥ v) ⬝ᵥ ((M⁻¹)ᵀ *ᵥ ((covMatrixX x)⁻¹ *ᵥ (M⁻¹ *ᵥ (M *ᵥ v)))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (M⁻¹ *ᵥ (M *ᵥ v)) ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ (M⁻¹ *ᵥ (M *ᵥ v))) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = mahaDist n₁ x Z := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec, mahaDist_def]
        dsimp only [v]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

private lemma map_some_truncBlock_zero {K : ℕ} :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin K)))
        (truncBlockCovMatrix (0 : EuclideanSpace ℝ (Fin K)))).map
        (fun w ↦ WithLp.toLp 2 (fun j : Fin K ↦ w (some j))) =
      stdGaussian (EuclideanSpace ℝ (Fin K)) := by
  have hpsd : (truncBlockCovMatrix (0 : EuclideanSpace ℝ (Fin K))).PosSemidef :=
    (posSemidef_truncBlockCovMatrix_iff _).mpr (by simp)
  have hm := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Option (Fin K))) hpsd (some : Fin K → Option (Fin K))
  have hsub : (truncBlockCovMatrix (0 : EuclideanSpace ℝ (Fin K))).submatrix some some = 1 := by
    ext i j; simp [truncBlockCovMatrix_some_some, Matrix.one_apply]
  rw [hm, show (WithLp.toLp 2 fun k : Fin K ↦
    (0 : EuclideanSpace ℝ (Option (Fin K))) (some k)) = 0 from rfl, hsub,
    multivariateGaussian_zero_one]

/-- Asymptotic standard normality of `regEst / √(popVarA - popVarAx)` (`\eqref{adist_lin}`)
under Mahalanobis rerandomization `remMeasure` for `0 < K` and `0 < a`. -/
theorem tendstoInDistribution_remMeasure_regEstA {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = remMeasure (n₁ n) (x n) a) :
    TendstoInDistribution (fun n Z ↦
        let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        regEst Z (x n) (obsValue Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ)) /
          √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  obtain ⟨p₁, hp₁, hprop⟩ := hc3.prop_limit
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hc3.cov_X_limit
  obtain ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regi hnN hle hp₁ hprop
  obtain ⟨δ, hδ, hres_ev⟩ := (NonDegenerateResidualVarA_def n₁ x Y₁ Y₀ W₁ W₀).mp hres
  have hdet_ev := tendsto_isUnit_det_covMatrixX_ev hSxx_pd hSxx_lim
  have hN_pos := hnN.eventually (eventually_ge_atTop 1)
  have h1_pos := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos := hn₀.eventually (eventually_ge_atTop 1)
  let M : Matrix (Fin K) (Fin K) ℝ := invSqrtMatrix hSxx_pd
  let r0 : EuclideanSpace ℝ (Fin K) := 0
  have : IsProbabilityMeasure ((multivariateGaussian 0 (truncBlockCovMatrix r0))[|
      {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]) :=
    isProbabilityMeasure_cond_truncBlockCovMatrix hK ha
  let R₁ : ∀ n, ι n → ℝ := fun n ↦
    regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)
  let R₀ : ∀ n, ι n → ℝ := fun n ↦
    regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)
  let sR : ℕ → ℝ := fun n ↦ (√((Fintype.card (ι n) : ℝ) * (popVarA (n₁ n) (Y₁ n) (Y₀ n)
    (W₁ n) (W₀ n) - popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))⁻¹
  let cX : ℕ → ℝ := fun n ↦ √(((n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) *
    (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)))
  let q₁ : ∀ n, Option (Fin K) → ι n → ℝ := fun n k i ↦ match k with
    | none => sR n * R₁ n i | some j => cX n * (M *ᵥ (x n i).ofLp) j
  let q₀ : ∀ n, Option (Fin K) → ι n → ℝ := fun n k i ↦ match k with
    | none => sR n * R₀ n i | some j => cX n * (M *ᵥ (x n i).ofLp) j
  let r : ℕ → ℝ := fun n ↦ √(Fintype.card (ι n) : ℝ)
  have hnone_some (j : Fin K) :
      Tendsto (fun n ↦ ((r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)) none (some j))
        atTop (𝓝 (truncBlockCovMatrix r0 none (some j))) := by
    rw [truncBlockCovMatrix_none_some]; change Tendsto _ atTop (𝓝 (0 : ℝ))
    refine tendsto_const_nhds.congr' (by
      filter_upwards [hN_pos, h1_pos, h0_pos, hdet_ev] with n hNn _ _ hdn
      have hz1 : ∀ l : Fin K, fpCov (R₁ n) (fun i ↦ x n i l) = 0 := fun l ↦ by
        rw [← fpCovQX_apply, fpCovQX_regProjRes_eq_zero hdn]; rfl
      have hz0 : ∀ l : Fin K, fpCov (R₀ n) (fun i ↦ x n i l) = 0 := fun l ↦ by
        rw [← fpCovQX_apply, fpCovQX_regProjRes_eq_zero hdn]; rfl
      have hMA (q : ι n → ℝ) : fpCov q (fun i ↦ (M *ᵥ (x n i).ofLp) j) =
          ∑ l : Fin K, M j l * fpCov q (fun i ↦ x n i l) := by
        simp only [Matrix.mulVec, dotProduct]
        exact fpCov_sum_right_regi q (M j) (fun l i ↦ x n i l)
      dsimp only [Function.comp_apply, q₁, q₀, r]
      rw [Matrix.smul_apply, smul_eq_mul, neymanCovMatrix_apply, neymanCov_def]; simp_rw [sub_self]
      rw [show fpCov _ (fun _ ↦ (0 : ℝ)) = 0 by simp [fpCov_def, fpMean_def],
        zero_div, sub_zero, fpCov_mul_left_right_regj, fpCov_mul_left_right_regj,
        hMA (R₁ n), hMA (R₀ n)]
      simp [hz1, hz0])
  have hcov_entry : ∀ a b : Option (Fin K),
      Tendsto (fun n ↦ ((r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)) a b)
        atTop (𝓝 (truncBlockCovMatrix r0 a b)) := by
    rintro (_ | j) (_ | l)
    · rw [truncBlockCovMatrix_none_none]; refine tendsto_const_nhds.congr'
        ((hN_pos.and (hres_ev.and hdet_ev)).mono fun n ⟨hNn, hδn, hdn⟩ ↦ ?_)
      have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
      have hVn : 0 < (Fintype.card (ι n) : ℝ) * (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) := hδ.trans_le hδn
      have hVres := pos_of_mul_pos_right hVn hNr.le
      dsimp only [r, q₁, q₀]; rw [Matrix.smul_apply, smul_eq_mul, neymanCovMatrix_apply,
        neymanCov_def]; simp_rw [← mul_sub, fpCov_mul_left_right_regj, ← fpVar_def]
      rw [Real.sq_sqrt hNr.le, show sR n * sR n * fpVar (R₁ n) / (n₁ n : ℝ) +
          sR n * sR n * fpVar (R₀ n) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) -
          sR n * sR n * fpVar (fun i ↦ R₁ n i - R₀ n i) / (Fintype.card (ι n) : ℝ) =
          (sR n) ^ 2 * neymanVar (n₁ n) (R₁ n) (R₀ n) by rw [neymanVar_def]; ring,
        neymanVar_regProjRes_adjPot hdn]
      dsimp only [sR]; rw [inv_pow, Real.sq_sqrt hVn.le]
      field_simp [hNr.ne', hVn.ne', hVres.ne']
    · exact hnone_some l
    · rw [truncBlockCovMatrix_some_none, ← truncBlockCovMatrix_none_some r0 j]
      exact (hnone_some j).congr fun n ↦ congrArg ((r n) ^ 2 * ·)
        (congrFun (congrFun (neymanCovMatrix_isSymm (n₁ n) (q₁ n) (q₀ n)) (some j)) none)
    · rw [truncBlockCovMatrix_some_some]
      have hsub := tendsto_neymanCov_M_x_regj n₁ x M hp₁ hprop hSxx_lim hnN hle j l
      rw [invSqrtMatrix_mul_self hSxx_pd, Matrix.one_apply] at hsub
      refine hsub.congr' (hN_pos.mono fun n _ ↦ ?_)
      dsimp only [r, q₁, q₀, cX]
      rw [Matrix.smul_apply, smul_eq_mul, neymanCovMatrix_apply, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hratm := tendsto_card_div_min_regi n₁ hp₁ hprop hnN hle
  have hmax_none (z : Bool) :
      Tendsto (fun n ↦ (r n) ^ 2 * fpMaxSq (fun i ↦ sR n * (if z then R₁ n else R₀ n) i -
          fpMean (fun l ↦ sR n * (if z then R₁ n else R₀ n) l)) /
        ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    have hmax := tendsto_fpMaxSq_regProjRes_div_card z hc3 hcent hnN
    refine squeeze_zero' (.of_forall fun _ ↦ div_nonneg (mul_nonneg (sq_nonneg _)
      (fpMaxSq_nonneg _)) (sq_nonneg _)) ?_
      (by simpa only [mul_zero, zero_div] using ((hratm.pow 2).mul hmax).div_const δ)
    filter_upwards [hN_pos, h1_pos, h0_pos, hres_ev] with n hNn h1n h0n hδn
    have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
    have hm_pos : (0 : ℝ) < ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_min h1n h0n)
    have hVn : 0 < (Fintype.card (ι n) : ℝ) * (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) := hδ.trans_le hδn
    have hmax_eq : (if z then R₁ n else R₀ n) =
        regProjRes (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) := by cases z <;> rfl
    have hsm : (fun i ↦ sR n * (if z then R₁ n else R₀ n) i -
        fpMean (fun l ↦ sR n * (if z then R₁ n else R₀ n) l)) =
        fun i ↦ sR n * ((if z then R₁ n else R₀ n) i -
          fpMean (if z then R₁ n else R₀ n)) := funext fun i ↦ by
      change sR n * _ - fpMean (sR n • _) = _; rw [fpMean_smul]; ring
    have hfp_mul : fpMaxSq (fun i ↦ sR n * ((if z then R₁ n else R₀ n) i -
        fpMean (if z then R₁ n else R₀ n))) =
        (sR n) ^ 2 * fpMaxSq (fun i ↦ (if z then R₁ n else R₀ n) i -
          fpMean (if z then R₁ n else R₀ n)) := by
      refine le_antisymm ((fpMaxSq_le_iff (mul_nonneg (sq_nonneg _)
        (fpMaxSq_nonneg _))).mpr fun i ↦ by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left
            (sq_le_fpMaxSq (fun j ↦ (if z then R₁ n else R₀ n) j -
              fpMean (if z then R₁ n else R₀ n)) i) (sq_nonneg _)) ?_
      have hs_ne : sR n ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hVn).ne'
      refine (le_div_iff₀' (sq_pos_iff.mpr hs_ne)).mp ((fpMaxSq_le_iff
        (div_nonneg (fpMaxSq_nonneg _) (sq_pos_iff.mpr hs_ne).le)).mpr fun i ↦ ?_)
      rw [le_div_iff₀ (sq_pos_iff.mpr hs_ne), mul_comm, ← mul_pow]
      exact sq_le_fpMaxSq (fun j ↦ sR n * ((if z then R₁ n else R₀ n) j -
        fpMean (if z then R₁ n else R₀ n))) i
    rw [hsm, hfp_mul, hmax_eq]
    dsimp only [r, sR]; rw [Real.sq_sqrt hNr.le, inv_pow, Real.sq_sqrt hVn.le, Nat.cast_min]
    rw [show (Fintype.card (ι n) : ℝ) *
          (((Fintype.card (ι n) : ℝ) *
            (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
              popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))⁻¹ *
            fpMaxSq (fun i ↦ regProjRes (adjPot (if z then Y₁ n else Y₀ n)
                (if z then W₁ n else W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) i -
              fpMean (regProjRes (adjPot (if z then Y₁ n else Y₀ n)
                (if z then W₁ n else W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)))) /
          (min (n₁ n : ℝ) ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) ^ 2 =
        ((Fintype.card (ι n) : ℝ) /
            min (n₁ n : ℝ) ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) ^ 2 *
          (fpMaxSq (fun i ↦ regProjRes (adjPot (if z then Y₁ n else Y₀ n)
              (if z then W₁ n else W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) i -
            fpMean (regProjRes (adjPot (if z then Y₁ n else Y₀ n)
              (if z then W₁ n else W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))) /
            (Fintype.card (ι n) : ℝ)) /
          ((Fintype.card (ι n) : ℝ) *
            (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
              popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) by
      rw [← Nat.cast_min]; field_simp [hNr.ne', hm_pos.ne', hVn.ne']]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (sq_nonneg _) (div_nonneg (fpMaxSq_nonneg _) hNr.le)) hδ hδn
  have hmax_k : ∀ q, (q = q₁ ∨ q = q₀) → ∀ k, Tendsto (fun n ↦ (r n) ^ 2 *
      fpMaxSq (fun i ↦ q n k i - fpMean (q n k)) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    rintro q (rfl | rfl) (_ | j)
    · simpa only [↓reduceIte] using hmax_none true
    · simpa only [r, Real.sq_sqrt (Nat.cast_nonneg _)] using
        tendsto_maxSq_M_x_regj n₁ x M hp₁ hprop hc3.max_X_decay hnN hle j
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hmax_none false
    · simpa only [r, Real.sq_sqrt (Nat.cast_nonneg _)] using
        tendsto_maxSq_M_x_regj n₁ x M hp₁ hprop hc3.max_X_decay hnN hle j
  have hclt := tendstoInDistribution_multivariate_diffInMeans_creSubsetMeasure n₁ q₁ q₀ r
    (truncBlockCovMatrix r0) hn₁ hn₀ hle (hN_pos.mono fun _ _ ↦ Real.sqrt_pos.mpr (by positivity))
    (tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ hcov_entry a b)
    (hmax_k q₁ (Or.inl rfl)) (hmax_k q₀ (Or.inr rfl))
  let jointVec : ∀ n, (ι n → Bool) → EuclideanSpace ℝ (Option (Fin K)) := fun n Z ↦
    WithLp.toLp 2 (fun k : Option (Fin K) ↦ match k with
      | none =>
        let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        fpDiffInMeans Z (regProjRes (adjPot (Y₁ n) (W₁ n) τ) (x n))
            (regProjRes (adjPot (Y₀ n) (W₀ n) τ) (x n)) /
          √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      | some j =>
        (M *ᵥ (√((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
          (Fintype.card (ι n) : ℝ)) • diffInMeansX Z (x n))) j)
  have hcre_joint : TendstoInDistribution jointVec atTop
      (id : EuclideanSpace ℝ (Option (Fin K)) → EuclideanSpace ℝ (Option (Fin K)))
      (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
      (multivariateGaussian 0 (truncBlockCovMatrix r0)) := by
    refine ⟨fun _ ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id,
      hclt.tendsto.congr' (hN_pos.mono fun n hNn ↦ Subtype.ext ?_)⟩
    have hm0 := fpMean_regProjRes_adjPot_sub (Y₁ := Y₁ n) (Y₀ := Y₀ n) (hcent n)
      (tauW_pos_of_assumption1 (hA n)).ne'
    refine congrArg ((creSubsetMeasure (ι n) (n₁ n)).map ·) ?_
    ext Z (_ | j)
    · dsimp only [Function.comp_apply, q₁, q₀, jointVec]
      change r n * (fpDiffInMeans Z (sR n • R₁ n) (sR n • R₀ n) -
          (fpMean (sR n • R₁ n) - fpMean (sR n • R₀ n))) = _
      rw [fpMean_smul, fpMean_smul, fpDiffInMeans_def, armMean_smul, armMean_smul,
        show sR n * armMean Z (R₁ n) true - sR n * armMean Z (R₀ n) false =
          sR n * fpDiffInMeans Z (R₁ n) (R₀ n) by rw [fpDiffInMeans_def]; ring,
        ← mul_sub, ← mul_sub]
      dsimp only [R₁, R₀]; rw [hm0, sub_zero]; dsimp only [r, sR]
      rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, div_eq_mul_inv]
      field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNn)).ne']
    · dsimp only [Function.comp_apply, q₁, q₀, jointVec]
      rw [sub_self, sub_zero, diffInMeans_M_x_regj, ← mul_assoc, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      congr 2; field_simp [(Nat.cast_pos.mpr hNn).ne']
  let A_fn : ℕ → (Fin K × Fin K → ℝ) := fun n p ↦ ((M⁻¹)ᵀ * (covMatrixX (x n))⁻¹ * M⁻¹) p.1 p.2
  let one_fn : Fin K × Fin K → ℝ := fun p ↦ (1 : Matrix (Fin K) (Fin K) ℝ) p.1 p.2
  let Φ : EuclideanSpace ℝ (Option (Fin K)) × (Fin K × Fin K → ℝ) →
      EuclideanSpace ℝ (Option (Fin K)) × ℝ := fun p ↦
    (p.1, (fun j ↦ p.1 (some j)) ⬝ᵥ (Matrix.of (Function.curry p.2) *ᵥ fun j ↦ p.1 (some j)))
  have hΦ_cont : Continuous Φ := by
    simp only [Φ, dotProduct, Matrix.mulVec, Matrix.of_apply, Function.curry_apply]; fun_prop
  have hprod_clt := hcre_joint.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n _ ↦ A_fn n) (c := one_fn) hΦ_cont
    (fun _ ↦ aemeasurable_const) fun _ hε ↦ tendsto_measureReal_dist_const_eq_zero_regj
      (tendsto_whitened_inv_regj x M hSxx_pd hSxx_lim (isUnit_det_invSqrtMatrix hSxx_pd)
        (invSqrtMatrix_transpose_mul hSxx_pd)) hε
  rw [show (fun n Z ↦ Φ (jointVec n Z, A_fn n)) =
        fun n Z ↦ (jointVec n Z, mahaDist (n₁ n) (x n) Z) from funext fun n ↦ funext fun Z ↦
        Prod.ext rfl (mahaDist_eq_whitened_regj (n₁ n) (x n) M
          (isUnit_det_invSqrtMatrix hSxx_pd) Z),
      show (fun ω' : EuclideanSpace ℝ (Option (Fin K)) ↦ Φ (id ω', one_fn)) =
        fun w ↦ (w, ∑ j : Fin K, (w (some j)) ^ 2) from funext fun w ↦ Prod.ext rfl
          (by simp [Φ, one_fn, dotProduct, Matrix.mulVec, Matrix.one_apply, sq])] at hprod_clt
  let π_some : EuclideanSpace ℝ (Option (Fin K)) → EuclideanSpace ℝ (Fin K) :=
    fun w ↦ WithLp.toLp 2 (fun j ↦ w (some j))
  have hA_pos : 0 < (multivariateGaussian 0 (truncBlockCovMatrix r0)).real
      ((fun w ↦ ∑ j : Fin K, (w (some j)) ^ 2) ⁻¹' Iic a) := by
    have hpre : (fun w : EuclideanSpace ℝ (Option (Fin K)) ↦ ∑ j : Fin K, (w (some j)) ^ 2) ⁻¹'
        Iic a = π_some ⁻¹' truncNormBall K a := by
      ext w; simp [π_some, mem_truncNormBall, EuclideanSpace.real_norm_sq_eq]
    rw [hpre, Measure.real_def, ← Measure.map_apply (by fun_prop) (measurableSet_truncNormBall K a),
      map_some_truncBlock_zero, ← Measure.real_def, stdGaussian_real_truncNormBall]
    have he := stdGaussian_truncNormBall_pos hK ha
    rwa [stdGaussian_truncNormBall, ENNReal.ofReal_pos] at he
  have hA_front : (multivariateGaussian 0 (truncBlockCovMatrix r0))
      ((fun w ↦ ∑ j : Fin K, (w (some j)) ^ 2) ⁻¹' frontier (Iic a)) = 0 := by
    have hpre : (fun w : EuclideanSpace ℝ (Option (Fin K)) ↦ ∑ j : Fin K, (w (some j)) ^ 2) ⁻¹'
        frontier (Iic a) = π_some ⁻¹' ((fun z : EuclideanSpace ℝ (Fin K) ↦ ‖z‖ ^ 2) ⁻¹' {a}) := by
      ext w; simp [π_some, EuclideanSpace.real_norm_sq_eq]
    have hchi := TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin K))
    rw [finrank_euclideanSpace_fin] at hchi
    rw [hpre,
      ← Measure.map_apply (by fun_prop) ((measurableSet_singleton a).preimage (by fun_prop)),
      map_some_truncBlock_zero, ← Measure.map_apply (by fun_prop) (measurableSet_singleton a), hchi]
    exact chiSquaredMeasure_singleton (Nat.cast_pos.mpr hK) a
  have hrem_joint : TendstoInDistribution jointVec atTop
      (id : EuclideanSpace ℝ (Option (Fin K)) → EuclideanSpace ℝ (Option (Fin K)))
      μ ((multivariateGaussian 0 (truncBlockCovMatrix r0))[|
        {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]) :=
    tendstoInDistribution_cond_of_tendstoInDistribution_prod_eventually hprod_clt
      measurableSet_Iic hA_pos hA_front (fun _ ↦ (measurable_of_countable _).aemeasurable)
      (hμ.mono fun n hn ↦ by rw [hn, remMeasure_def, remEvent_def]; rfl)
  have hproj := hrem_joint.continuous_comp (g := fun w : EuclideanSpace ℝ (Option (Fin K)) ↦ w none)
    (by fun_prop)
  have hlaw : ((multivariateGaussian 0 (truncBlockCovMatrix r0))[|
      {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]).map
      (fun w : EuclideanSpace ℝ (Option (Fin K)) ↦ w none) = gaussianReal 0 1 := by
    have h1 := map_eval_none_cond_multivariateGaussian_eq_truncGaussianMixLaw hK ha
      (by simp [r0] : ‖r0‖ ^ 2 ≤ 1)
    have hnorm : ‖r0‖ ^ 2 = (0 : ℝ) := by simp [r0]
    rwa [hnorm, truncGaussianMixLaw_zero] at h1
  have hproj_norm : TendstoInDistribution (fun n Z ↦
      let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      fpDiffInMeans Z (regProjRes (adjPot (Y₁ n) (W₁ n) τ) (x n))
          (regProjRes (adjPot (Y₀ n) (W₀ n) τ) (x n)) /
        √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) := by
    refine ⟨hproj.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hprob_eq : (⟨_, (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable_limit).mpr
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 1).map id,
          (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ :=
      Subtype.ext (hlaw.trans Measure.map_id.symm)
    exact hprob_eq ▸ hproj.tendsto
  refine tendstoInDistribution_regEstA_of_projRes hres hnN μ hproj_norm fun ε hε ↦ ?_
  refine (tendsto_remMeasure_sqrt_card_mul_regEst_adjPot_sub_projRes hc3 hcent hK ha hnN hle
    hε).congr' (hμ.mono fun n hμn ↦ by dsimp only; rw [hμn])

end RegEstAsymptoticNormality

/-! ### 3. Theorem 7: Consistency and Asymptotic Normality -/

section Theorem7WaldReg

private lemma tauHatWaldReg_sub_eq {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (hW : regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) ≠ 0) :
    let τ := complierLATE Y₁ Y₀ W₁ W₀
    tauHatWaldReg Z x Y₁ Y₀ W₁ W₀ - τ =
      regEst Z x (obsValue Z (adjPot Y₁ W₁ τ) (adjPot Y₀ W₀ τ)) /
        regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) := by
  intro τ; rw [tauHatWaldReg_def, regEst_adjPot_eq]; field_simp [hW]

private lemma tendsto_creSubsetMeasure_regEstA_zero {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |regEst Z (x n) (obsValue Z
        (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))|}) atTop (𝓝 0) := by
  obtain ⟨p₁, hp₁, hprop⟩ := hc3.prop_limit
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hc3.cov_X_limit
  obtain ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regi hnN hle hp₁ hprop
  have hdet_ev := tendsto_isUnit_det_covMatrixX_ev hSxx_pd hSxx_lim
  have hVA_zero : Tendsto (fun n ↦ popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ ((Fintype.card (ι n) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp hnN
    simpa only [zero_mul] using (hinv.mul (tendsto_card_mul_popVarA_raw hc3 hnN hle)).congr'
      ((hnN.eventually (eventually_ge_atTop 1)).mono fun n hNn ↦
        inv_mul_cancel_left₀ (Nat.cast_pos.mpr hNn).ne' _)
  have hcheb : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε / 2 ≤ |fpDiffInMeans Z
        (regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
        (regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))|})
      atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [zero_div] using hVA_zero.div_const ((ε / 2) ^ 2))
    filter_upwards [hn₁.eventually (eventually_ge_atTop 1),
      hn₀.eventually (eventually_ge_atTop 1), hnN.eventually (eventually_ge_atTop 1),
      hdet_ev] with n h1n h0n hNn hdn
    set R₁ := regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)
    set R₀ := regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)
    have h0n' : n₁ n < Fintype.card (ι n) := by omega
    have hmean0 := fpMean_regProjRes_adjPot_sub (Y₁ := Y₁ n) (Y₀ := Y₀ n) (hcent n)
      (tauW_pos_of_assumption1 (hA n)).ne'
    have hm := creSubsetMeasure_real_abs_ge_le (n₁ n) (fun Z ↦ fpDiffInMeans Z R₁ R₀) (half_pos hε)
    have hint := integral_sq_sub_diffInMeans_creSubsetMeasure h1n h0n' R₁ R₀
    rw [hmean0] at hint
    simp only [sub_zero] at hint
    rw [hint, neymanVar_regProjRes_adjPot hdn] at hm
    exact hm.trans (div_le_div_of_nonneg_right
      (sub_le_self _ (popVarAx_nonneg h1n h0n' _ _ _ _ _)) (sq_nonneg _))
  have herr := tendsto_creSubsetMeasure_sqrt_card_mul_regEst_adjPot_sub_projRes hc3 hcent hnN hle
    (half_pos hε)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hcheb.add herr)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n hNn
  have hsqrt_ge : 1 ≤ √(Fintype.card (ι n) : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hNn)
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hZ
  have h1 : |regEst Z (x n) (obsValue Z
        (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
      fpDiffInMeans Z
        (regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
        (regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))| <
      ε / 2 := (le_mul_of_one_le_left (abs_nonneg _) hsqrt_ge).trans_lt hnot.2
  have htri := abs_add_le
    (fpDiffInMeans Z
      (regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
      (regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)))
    (regEst Z (x n) (obsValue Z
        (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
      fpDiffInMeans Z
        (regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
        (regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)))
  rw [add_sub_cancel] at htri; linarith [hnot.1]

private lemma tendstoInDistribution_tauHatWaldReg_of_regEstA {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc1 : Condition1 W₁ W₀)
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hX : TendstoInDistribution (fun n Z ↦
        let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        regEst Z (x n) (obsValue Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ)) /
          √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1))
    (hW : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real
      {Z | ε ≤ |regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) -
        tauW (W₁ n) (W₀ n)|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n Z ↦
        (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
          (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) := by
  obtain ⟨δ, hδ, hc1_ev⟩ := (Condition1_def W₁ W₀).mp hc1
  let X : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
    regEst Z (x n) (obsValue Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ)) /
      √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  let s : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) / tauW (W₁ n) (W₀ n)
  have hs : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real {Z | ε ≤ |s n Z - 1|}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hW (ε * δ) (by positivity))
    filter_upwards [hc1_ev] with n hδn
    refine measureReal_mono fun Z hZ ↦ ?_
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    have hτW_pos : 0 < tauW (W₁ n) (W₀ n) := hδ.trans_le hδn
    have hs_eq : |s n Z - 1| =
        |regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) - tauW (W₁ n) (W₀ n)| /
          tauW (W₁ n) (W₀ n) := by
      dsimp only [s]; rw [div_sub_one hτW_pos.ne', abs_div, abs_of_pos hτW_pos]
    rw [hs_eq, le_div_iff₀ hτW_pos] at hZ
    exact (mul_le_mul_of_nonneg_left hδn hε.le).trans hZ
  have hdiv : TendstoInDistribution (fun n Z ↦ X n Z / s n Z) atTop (id : ℝ → ℝ) μ
      (gaussianReal 0 1) := by
    simpa only [div_one] using
      hX.div_of_tendsto_measure_abs_sub_ge (c := 1) one_ne_zero
        (fun _ ↦ (measurable_of_countable _).aemeasurable) hs
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hW (δ / 2) (by positivity))
  filter_upwards [hc1_ev] with n hδn
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  by_contra hlt; rw [not_le] at hlt
  have hW_ne : regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) ≠ 0 := by
    intro h0; rw [h0, zero_sub, abs_neg, abs_of_pos (hδ.trans_le hδn)] at hlt; linarith
  have heq : (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
      (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)) =
      X n Z / s n Z := by
    dsimp only [X, s]; rw [tauHatWaldReg_sub_eq _ _ _ _ _ _ hW_ne]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  rw [heq, dist_self] at hZ; exact hε.not_ge hZ

/-- Consistency of `tauHatWaldReg` for `complierLATE` under CRE. -/
theorem tendsto_creSubsetMeasure_tauHatWaldReg_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)|}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hc1_ev⟩ := (Condition1_def W₁ W₀).mp hc1
  have hA_zero := tendsto_creSubsetMeasure_regEstA_zero hA hc3 hcent hnN hle (ε := ε * (δ / 2))
    (by positivity)
  have hW_sub := tendsto_creSubsetMeasure_regEstW_sub n₁ x W₁ W₀ hnN hle hc3.prop_limit
    hc3.cov_X_limit hcent hc3.max_X_decay (half_pos hδ)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hA_zero.add hW_sub)
  filter_upwards [hc1_ev] with n hδn
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hZ
  have hW_gt : δ / 2 < |regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n)))| := by
    have htri := abs_sub_abs_le_abs_sub (tauW (W₁ n) (W₀ n))
      (regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))))
    rw [abs_of_pos (hδ.trans_le hδn), abs_sub_comm] at htri; linarith [hnot.2]
  have hW_ne : regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) ≠ 0 :=
    abs_pos.mp ((half_pos hδ).trans hW_gt)
  rw [tauHatWaldReg_sub_eq _ _ _ _ _ _ hW_ne, abs_div] at hZ
  have hnum := (le_div_iff₀ (abs_pos.mpr hW_ne)).mp hZ
  have h1 : ε * (δ / 2) ≤ ε * |regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n)))| :=
    mul_le_mul_of_nonneg_left hW_gt.le hε.le
  linarith [hnot.1]

/-- Asymptotic standard normality of
`(tauHatWaldReg - τ) / (√(popVarA - popVarAx) / τ_W)` under CRE. -/
theorem tendstoInDistribution_creSubsetMeasure_tauHatWaldReg {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = creSubsetMeasure (ι n) (n₁ n)) :
    TendstoInDistribution (fun n Z ↦
        (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
          (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) :=
  tendstoInDistribution_tauHatWaldReg_of_regEstA hc1 μ
    (tendstoInDistribution_creSubsetMeasure_regEstA hA hc3 hres hcent hnN hle μ hμ)
    fun _ hε ↦ (tendsto_creSubsetMeasure_regEstW_sub n₁ x W₁ W₀ hnN hle hc3.prop_limit
      hc3.cov_X_limit hcent hc3.max_X_decay hε).congr' (hμ.mono fun n hn ↦ by dsimp only; rw [hn])

/-- Joint Theorem 7 under CRE: consistency and asymptotic standard normality of
`tauHatWaldReg`. -/
theorem cre_wald_reg_consistent_and_asymptotic_normal {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = creSubsetMeasure (ι n) (n₁ n)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)|}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n Z ↦
        (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
          (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) :=
  ⟨fun _ hε ↦ tendsto_creSubsetMeasure_tauHatWaldReg_sub hA hc1 hc3 hcent hnN hle hε,
    tendstoInDistribution_creSubsetMeasure_tauHatWaldReg hA hc1 hc3 hres hcent hnN hle μ hμ⟩

/-- Consistency of `tauHatWaldReg` for `complierLATE` under ReM. -/
theorem tendsto_remMeasure_tauHatWaldReg_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)|}) atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  exact tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_tauHatWaldReg_sub hA hc1 hc3 hcent hnN hle hε)

/-- Asymptotic standard normality of
`(tauHatWaldReg - τ) / (√(popVarA - popVarAx) / τ_W)` under ReM. -/
theorem tendstoInDistribution_remMeasure_tauHatWaldReg {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = remMeasure (n₁ n) (x n) a) :
    TendstoInDistribution (fun n Z ↦
        (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
          (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  exact tendstoInDistribution_tauHatWaldReg_of_regEstA hc1 μ
    (tendstoInDistribution_remMeasure_regEstA hA hc3 hres hcent hK ha hnN hle μ hμ)
    fun _ hε ↦ (tendsto_remMeasure_regEstW_sub n₁ x a hpa_pos hpa W₁ W₀ hnN hle hc3.prop_limit
      hc3.cov_X_limit hcent hc3.max_X_decay hε).congr'
      (hμ.mono fun n hn ↦ by dsimp only; rw [hn])

/-- Joint Theorem 7 under ReM: consistency and asymptotic standard normality
of `tauHatWaldReg`. -/
theorem rem_wald_reg_consistent_and_asymptotic_normal {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = remMeasure (n₁ n) (x n) a) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)|}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n Z ↦
        (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) /
          (√(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) / tauW (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 1) :=
  ⟨fun _ hε ↦ tendsto_remMeasure_tauHatWaldReg_sub hA hc1 hc3 hcent hK ha hnN hle hε,
    tendstoInDistribution_remMeasure_tauHatWaldReg hA hc1 hc3 hres hcent hK ha hnN hle μ hμ⟩

end Theorem7WaldReg

end Papers.arxiv_2409_13300

end

end
