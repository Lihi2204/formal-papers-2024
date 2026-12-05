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

import Papers.arxiv_2409_13300.FiellerEfficiency
import Papers.arxiv_2409_13300.Lemmas
import Papers.arxiv_2409_13300.RemInference
import Papers.arxiv_2409_13300.RemMoments
import PaperLib.Probability.CentralLimitTheorem.FinitePopulationCLT
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.TruncatedGaussianMixture
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Regression-Adjusted Linearization and Within-Arm Slope Consistency (Section 6.1)

Formalizes the finite-population projection and Lin (2013) linearization infrastructure for
Section 6.1 of Zhong, Johansson, and Zhang (`arXiv:2409.13300v1`) under standard Lean axioms:
* Population OLS projection residuals `regProjBeta` and `regProjRes`, finite-population variance
  decomposition, and exact Lin (2013) linearization identities under centered covariates.
* Within-arm OLS slope consistency `armOlsSlope →_p Sxx⁻¹ *ᵥ sx_z` and `o_p(n⁻¹/²)` Lin
  linearization equivalence under both CRE and ReM.

Asymptotic standard normality (`\eqref{adist_lin}`) and Theorem 7 continue in
`Papers.arxiv_2409_13300.RegInference`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Population OLS Projection Residuals and Lin (2013) Linearization Algebra -/

section ProjectionAndLinearization

/-- Full-population OLS projection slope `β_{q|x} = 𝕊_{xx}⁻¹ 𝕊_{q,x}` of `q` on `x`. -/
def regProjBeta {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) : Fin K → ℝ :=
  (covMatrixX x)⁻¹ *ᵥ fpCovQX q x

lemma regProjBeta_def {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) :
    regProjBeta q x = (covMatrixX x)⁻¹ *ᵥ fpCovQX q x := by rfl

/-- Full-population linear-projection residual `q_i - β_{q|x}ᵀ x_i`. -/
def regProjRes {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (i : ι) : ℝ :=
  q i - ∑ k : Fin K, regProjBeta q x k * x i k

lemma regProjRes_def {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) :
    regProjRes q x = fun i ↦ q i - ∑ k : Fin K, regProjBeta q x k * x i k := by rfl

@[simp] theorem regProjRes_apply {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (i : ι) :
    regProjRes q x i = q i - ∑ k : Fin K, regProjBeta q x k * x i k := by rfl

private lemma fpCov_sub_left_reg {ι : Type*} [Fintype ι] (q₁ q₂ r : ι → ℝ) :
    fpCov (fun i ↦ q₁ i - q₂ i) r = fpCov q₁ r - fpCov q₂ r := by
  rw [fpCov_def, fpCov_def, fpCov_def, ← sub_div]; congr 1; rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [fpMean_sub]; ring

private lemma fpCov_sum_left_reg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : κ → ℝ) (q : κ → ι → ℝ) (r : ι → ℝ) :
    fpCov (fun i ↦ ∑ k : κ, u k * q k i) r = ∑ k : κ, u k * fpCov (q k) r := by
  have hm : fpMean (fun i ↦ ∑ k : κ, u k * q k i) = ∑ k : κ, u k * fpMean (q k) := by
    simp only [fpMean_def, sum_div, mul_sum, mul_div_assoc]; exact sum_comm
  simp only [fpCov_def, hm, ← sum_sub_distrib, sum_mul, sum_div, mul_sum, ← mul_div_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma fpCov_sum_right_reg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (v : κ → ℝ) (r : κ → ι → ℝ) :
    fpCov q (fun i ↦ ∑ k : κ, v k * r k i) = ∑ k : κ, v k * fpCov q (r k) := by
  rw [fpCov_comm, fpCov_sum_left_reg]; exact sum_congr rfl fun k _ ↦ by rw [fpCov_comm]

private lemma covMatrixX_isSymm_reg {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) : (covMatrixX x).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, covMatrixX_apply, fpCov_comm]

/-- Finite-population variance decomposition `fpVar (regProjRes q x) = fpVar q - fpVarProj q x`
whenever `covMatrixX x` has unit determinant. -/
theorem fpVar_regProjRes {ι : Type*} [Fintype ι] {K : ℕ} {x : ι → EuclideanSpace ℝ (Fin K)}
    (hdet : IsUnit (covMatrixX x).det) (q : ι → ℝ) :
    fpVar (regProjRes q x) = fpVar q - fpVarProj q x := by
  let β : Fin K → ℝ := regProjBeta q x
  let p : ι → ℝ := fun i ↦ ∑ k : Fin K, β k * x i k
  have hp_cov : ∀ b : Fin K, fpCov p (fun i ↦ x i b) = fpCovQX q x b := fun b ↦ by
    dsimp only [p]; rw [fpCov_sum_left_reg]
    have hmul : (∑ k : Fin K, β k * fpCov (fun i ↦ x i k) (fun i ↦ x i b)) =
        ((covMatrixX x) *ᵥ β) b := by
      simp only [Matrix.mulVec, dotProduct]; refine sum_congr rfl fun k _ ↦ ?_
      rw [← covMatrixX_apply x k b,
        show covMatrixX x k b = covMatrixX x b k from
          congrFun (congrFun (covMatrixX_isSymm_reg x) b) k, mul_comm]
    rw [hmul]; dsimp only [β]; rw [regProjBeta_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hp_var : fpVar p = fpVarProj q x := by
    rw [fpVar_def]; dsimp only [p]; rw [fpCov_sum_right_reg]
    rw [sum_congr rfl fun k _ ↦ by rw [hp_cov k], fpVarProj_def]
    simp only [dotProduct]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrp : fpCov (regProjRes q x) p = 0 := by
    dsimp only [p]; rw [fpCov_sum_right_reg]
    exact sum_eq_zero fun b _ ↦ by
      have hr : (regProjRes q x) = fun i ↦ q i - p i := rfl
      rw [hr, fpCov_sub_left_reg, ← fpCovQX_apply q x b, hp_cov b, sub_self, mul_zero]
  have hq : q = fun i ↦ p i + regProjRes q x i := funext fun i ↦ by
    simp only [regProjRes_apply, p]; ring
  have hadd : ∀ u v w : ι → ℝ, fpCov (fun i ↦ u i + v i) w = fpCov u w + fpCov v w := by
    intro u v w; rw [fpCov_def, fpCov_def, fpCov_def, ← add_div]; congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by
      have hm : fpMean (fun j ↦ u j + v j) = fpMean u + fpMean v := by
        simp only [fpMean_def, sum_add_distrib, add_div]
      rw [hm]; ring
  have hadd_r : ∀ u v w : ι → ℝ, fpCov u (fun i ↦ v i + w i) = fpCov u v + fpCov u w :=
    fun u v w ↦ by rw [fpCov_comm, hadd, fpCov_comm v u, fpCov_comm w u]
  rw [fpVar_def]
  have hvar : fpVar q =
      fpCov (fun i ↦ p i + regProjRes q x i) (fun i ↦ p i + regProjRes q x i) := by
    rw [← hq, fpVar_def]
  rw [hvar, hadd, hadd_r, hadd_r, fpCov_comm p (regProjRes q x), hrp, ← fpVar_def, ← fpVar_def,
    hp_var]
  ring

/-- Linearity of `regProjBeta` under subtraction `q₁ - q₀`. -/
theorem regProjBeta_sub {ι : Type*} [Fintype ι] {K : ℕ} (q₁ q₀ : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) :
    regProjBeta (fun i ↦ q₁ i - q₀ i) x = regProjBeta q₁ x - regProjBeta q₀ x := by
  rw [regProjBeta_def, regProjBeta_def, regProjBeta_def,
    show fpCovQX (fun i ↦ q₁ i - q₀ i) x = fpCovQX q₁ x - fpCovQX q₀ x from
      funext fun k ↦ by simp only [fpCovQX_apply, Pi.sub_apply, fpCov_sub_left_reg],
    Matrix.mulVec_sub]

/-- Linearity of `regProjRes` under subtraction `q₁ - q₀`. -/
theorem regProjRes_sub {ι : Type*} [Fintype ι] {K : ℕ} (q₁ q₀ : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) :
    regProjRes (fun i ↦ q₁ i - q₀ i) x = fun i ↦ regProjRes q₁ x i - regProjRes q₀ x i := by
  ext i; simp only [regProjRes_apply, regProjBeta_sub, Pi.sub_apply, sub_mul, sum_sub_distrib]
  ring

/-- Exact Neyman variance of the population projection residuals:
`neymanVar n₁ (regProjRes A₁ x) (regProjRes A₀ x) = popVarA - popVarAx`. -/
theorem neymanVar_regProjRes_adjPot {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ}
    {x : ι → EuclideanSpace ℝ (Fin K)} (hdet : IsUnit (covMatrixX x).det)
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    let τ := complierLATE Y₁ Y₀ W₁ W₀
    neymanVar n₁ (regProjRes (adjPot Y₁ W₁ τ) x) (regProjRes (adjPot Y₀ W₀ τ) x) =
      popVarA n₁ Y₁ Y₀ W₁ W₀ - popVarAx n₁ x Y₁ Y₀ W₁ W₀ := by
  intro τ
  set A₁ := adjPot Y₁ W₁ τ; set A₀ := adjPot Y₀ W₀ τ
  rw [neymanVar_def, ← regProjRes_sub, fpVar_regProjRes hdet A₁, fpVar_regProjRes hdet A₀,
    fpVar_regProjRes hdet (fun i ↦ A₁ i - A₀ i), popVarA_def, neymanVar_def, popVarAx_def]
  ring

/-- Under centered covariates `IsCenteredCovariates x`, `fpMean (regProjRes q x) = fpMean q`. -/
theorem fpMean_regProjRes {ι : Type*} [Fintype ι] {K : ℕ} {x : ι → EuclideanSpace ℝ (Fin K)}
    (hcent : IsCenteredCovariates x) (q : ι → ℝ) : fpMean (regProjRes q x) = fpMean q := by
  have hm : fpMean (fun i ↦ ∑ k : Fin K, regProjBeta q x k * x i k) = 0 := by
    simp only [fpMean_def]; rw [sum_comm, sum_div]
    exact sum_eq_zero fun k _ ↦ by
      rw [← mul_sum, mul_div_assoc, ← fpMean_def, (IsCenteredCovariates_def x).mp hcent k,
        mul_zero]
  change fpMean (fun i ↦ q i - ∑ k : Fin K, regProjBeta q x k * x i k) = fpMean q
  rw [fpMean_sub, hm, sub_zero]

/-- Under centered covariates and `tauW ≠ 0`, `regProjRes` adjusted outcomes have zero mean
difference. -/
theorem fpMean_regProjRes_adjPot_sub {ι : Type*} [Fintype ι] {K : ℕ}
    {x : ι → EuclideanSpace ℝ (Fin K)} (hcent : IsCenteredCovariates x)
    {Y₁ Y₀ : ι → ℝ} {W₁ W₀ : ι → Bool} (hW : tauW W₁ W₀ ≠ 0) :
    let τ := complierLATE Y₁ Y₀ W₁ W₀
    fpMean (regProjRes (adjPot Y₁ W₁ τ) x) - fpMean (regProjRes (adjPot Y₀ W₀ τ) x) = 0 := by
  intro τ
  rw [fpMean_regProjRes hcent, fpMean_regProjRes hcent]
  exact fpMean_adjPot_sub_eq_zero hW

/-- Under centered covariates `x̄ = 0` and balanced assignment `Z ∈ creAssignmentSet ι n₁`,
`armMeanX Z x true = (n₀ / n) • diffInMeansX Z x`. -/
theorem armMeanX_true_eq_diffInMeansX {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ}
    {x : ι → EuclideanSpace ℝ (Fin K)} {Z : ι → Bool} (hZ : Z ∈ creAssignmentSet ι n₁)
    (hN : 0 < Fintype.card ι) (hcent : IsCenteredCovariates x) :
    armMeanX Z x true =
      (((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ)) • diffInMeansX Z x := by
  have hc1 : (armSet Z true).card = n₁ := mem_creAssignmentSet.mp hZ
  have hc0 : (armSet Z false).card = Fintype.card ι - n₁ :=
    card_armSet_false_of_mem_creAssignmentSet hZ
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hle : n₁ ≤ Fintype.card ι := by rw [← hc1]; exact card_le_univ _
  have hadd : (n₁ : ℝ) + ((Fintype.card ι - n₁ : ℕ) : ℝ) = Fintype.card ι := by
    exact_mod_cast Nat.add_sub_of_le hle
  ext k
  have hsum0 : (∑ i ∈ armSet Z true, x i k) + ∑ i ∈ armSet Z false, x i k = 0 := by
    have hpart := sum_filter_add_sum_filter_not (s := univ) (p := fun i : ι ↦ Z i = true)
      (fun i ↦ x i k)
    have hs : (∑ i : ι, x i k) = 0 := by
      have hm := (IsCenteredCovariates_def x).mp hcent k
      rw [fpMean_def, div_eq_zero_iff] at hm; exact hm.resolve_right hN_ne
    calc (∑ i ∈ armSet Z true, x i k) + ∑ i ∈ armSet Z false, x i k
        = ∑ i : ι, x i k := by simpa only [armSet_def, Bool.not_eq_true] using hpart
      _ = 0 := hs
  have hs1 : (∑ i ∈ armSet Z true, x i k) = (n₁ : ℝ) * armMeanX Z x true k := by
    rcases eq_or_ne n₁ 0 with rfl | hn1
    · have hemp : armSet Z true = ∅ := card_eq_zero.mp hc1
      simp [hemp]
    · have h1ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn1
      rw [armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def, hc1,
        mul_div_cancel₀ _ h1ne]
  have hs0 : (∑ i ∈ armSet Z false, x i k) =
      ((Fintype.card ι - n₁ : ℕ) : ℝ) * armMeanX Z x false k := by
    rcases eq_or_ne (Fintype.card ι - n₁) 0 with h0 | hn0
    · have hemp : armSet Z false = ∅ := card_eq_zero.mp (hc0.trans h0)
      simp [hemp, h0]
    · have h0ne : ((Fintype.card ι - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def, hc0,
        mul_div_cancel₀ _ h0ne]
  rw [Pi.smul_apply, smul_eq_mul, diffInMeansX_apply, fpDiffInMeans_def]
  simp only [armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def, ← armMean_def]
    at hs1 hs0 ⊢
  rw [hs1, hs0] at hsum0
  have hmul : (Fintype.card ι : ℝ) * armMean Z (fun i ↦ x i k) true =
      ((Fintype.card ι - n₁ : ℕ) : ℝ) *
        (armMean Z (fun i ↦ x i k) true - armMean Z (fun i ↦ x i k) false) := by
    linear_combination (1 : ℝ) * hsum0 - armMean Z (fun i ↦ x i k) true * hadd
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hN_ne).mpr (by rw [mul_comm, hmul, mul_comm])

/-- Under centered covariates `x̄ = 0` and balanced assignment `Z ∈ creAssignmentSet ι n₁`,
`armMeanX Z x false = -(n₁ / n) • diffInMeansX Z x`. -/
theorem armMeanX_false_eq_diffInMeansX {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ}
    {x : ι → EuclideanSpace ℝ (Fin K)} {Z : ι → Bool} (hZ : Z ∈ creAssignmentSet ι n₁)
    (hN : 0 < Fintype.card ι) (hcent : IsCenteredCovariates x) :
    armMeanX Z x false = -((n₁ : ℝ) / (Fintype.card ι : ℝ)) • diffInMeansX Z x := by
  have hc1 : (armSet Z true).card = n₁ := mem_creAssignmentSet.mp hZ
  have hle : n₁ ≤ Fintype.card ι := by rw [← hc1]; exact card_le_univ _
  have hadd : (n₁ : ℝ) + ((Fintype.card ι - n₁ : ℕ) : ℝ) = Fintype.card ι := by
    exact_mod_cast Nat.add_sub_of_le hle
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have htrue := congrFun (armMeanX_true_eq_diffInMeansX hZ hN hcent)
  ext k
  have hk := htrue k
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul] at hk ⊢
  have hdiff : diffInMeansX Z x k = armMeanX Z x true k - armMeanX Z x false k := by
    simp only [diffInMeansX_apply, fpDiffInMeans_def, armMeanX_apply, olsArmMean_apply,
      olsArmSet_def, ← armSet_def, ← armMean_def]
  have hfrac : (((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ)) +
      (n₁ : ℝ) / (Fintype.card ι : ℝ) = 1 := by
    rw [← add_div, add_comm, hadd, div_self hN_ne]
  have hfalse : armMeanX Z x false k = armMeanX Z x true k - diffInMeansX Z x k := by linarith
  change armMeanX Z x false k = -(n₁ / (Fintype.card ι : ℝ) * diffInMeansX Z x k)
  rw [hfalse, hk]
  have hsub : (((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ)) - 1 =
      -((n₁ : ℝ) / (Fintype.card ι : ℝ)) := by linarith
  calc (((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ)) * diffInMeansX Z x k -
          diffInMeansX Z x k
      = ((((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ)) - 1) * diffInMeansX Z x k := by
          ring
    _ = -((n₁ : ℝ) / (Fintype.card ι : ℝ) * diffInMeansX Z x k) := by rw [hsub]; ring

/-- Exact Lin (2013) error formula:
`regEst Z x (obsValue Z q₁ q₀) - fpDiffInMeans Z (regProjRes q₁ x) (regProjRes q₀ x)` equals
`-(β̂₁ - β₁)ᵀ x̄₁ + (β̂₀ - β₀)ᵀ x̄₀` whenever `interactionDesign Z x` has invertible Gram matrix. -/
theorem regEst_sub_diffInMeans_regProjRes {ι : Type*} [Fintype ι] {K : ℕ} {Z : ι → Bool}
    {x : ι → EuclideanSpace ℝ (Fin K)} (hX : IsUnit (gramMatrix (interactionDesign Z x)).det)
    (q₁ q₀ : ι → ℝ) :
    regEst Z x (obsValue Z q₁ q₀) - fpDiffInMeans Z (regProjRes q₁ x) (regProjRes q₀ x) =
      -(∑ k : Fin K,
        (armOlsSlope Z x (obsValue Z q₁ q₀) true k - regProjBeta q₁ x k) * armMeanX Z x true k) +
      (∑ k : Fin K,
        (armOlsSlope Z x (obsValue Z q₁ q₀) false k - regProjBeta q₀ x k) *
          armMeanX Z x false k) := by
  have hm_obs : ∀ z : Bool, olsArmMean Z (obsValue Z q₁ q₀) z =
      armMean Z (if z then q₁ else q₀) z := fun z ↦ by
    rw [olsArmMean_apply, armMean_def, olsArmSet_def, ← armSet_def]; congr 1
    exact sum_congr rfl fun i hi ↦ by cases z <;> simp [obsValue_apply, mem_armSet.mp hi]
  have hm_res : ∀ (q : ι → ℝ) (z : Bool), armMean Z (regProjRes q x) z =
      armMean Z q z - ∑ k : Fin K, regProjBeta q x k * armMeanX Z x z k := fun q z ↦ by
    simp only [armMean_def, regProjRes_apply, sum_sub_distrib, sub_div]; congr 1
    rw [sum_comm, sum_div]
    exact sum_congr rfl fun k _ ↦ by
      rw [← mul_sum, mul_div_assoc, armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def]
  rw [regEst_def, multipleOlsEstimate_interactionDesign_treatment hX, hm_obs true, hm_obs false,
    fpDiffInMeans_def, hm_res q₁ true, hm_res q₀ false]
  simp only [↓reduceIte, Bool.false_eq_true, sub_mul, sum_sub_distrib]
  ring

/-- Exact identity relating `fpDiffInMeans Z (regProjRes A₁ x) (regProjRes A₀ x)` to
`fpDiffInMeans Z A₁ A₀` and `diffInMeansX Z x` under centered covariates. -/
theorem diffInMeans_regProjRes_eq {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ} {Z : ι → Bool}
    (hZ : Z ∈ creAssignmentSet ι n₁) (hN : 0 < Fintype.card ι)
    {x : ι → EuclideanSpace ℝ (Fin K)} (hcent : IsCenteredCovariates x) (q₁ q₀ : ι → ℝ) :
    let n : ℝ := (Fintype.card ι : ℝ)
    let n₀ : ℝ := ((Fintype.card ι - n₁ : ℕ) : ℝ)
    let b : Fin K → ℝ := (n₀ / n) • fpCovQX q₁ x + (n₁ / n) • fpCovQX q₀ x
    fpDiffInMeans Z (regProjRes q₁ x) (regProjRes q₀ x) =
      fpDiffInMeans Z q₁ q₀ - b ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ diffInMeansX Z x) := by
  intro n n₀ b
  have hm_res : ∀ (q : ι → ℝ) (z : Bool), armMean Z (regProjRes q x) z =
      armMean Z q z - regProjBeta q x ⬝ᵥ armMeanX Z x z := fun q z ↦ by
    simp only [armMean_def, regProjRes_apply, sum_sub_distrib, sub_div, dotProduct]; congr 1
    rw [sum_comm, sum_div]
    exact sum_congr rfl fun k _ ↦ by
      rw [← mul_sum, mul_div_assoc, armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def]
  have hQ : ((covMatrixX x)⁻¹)ᵀ = (covMatrixX x)⁻¹ :=
    (covMatrixX_isSymm_reg x).inv
  have hsym : ∀ u v : Fin K → ℝ, ((covMatrixX x)⁻¹ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ v) :=
    fun u v ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ, dotProduct_comm]
  rw [fpDiffInMeans_def, hm_res q₁ true, hm_res q₀ false, fpDiffInMeans_def,
    armMeanX_true_eq_diffInMeansX hZ hN hcent, armMeanX_false_eq_diffInMeansX hZ hN hcent,
    dotProduct_smul, dotProduct_smul,
    regProjBeta_def, regProjBeta_def, hsym (fpCovQX q₁ x), hsym (fpCovQX q₀ x)]
  dsimp only [b, n₀, n]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

end ProjectionAndLinearization

/-! ### 2. Within-Arm OLS Slope Consistency and Lin Linearization Error -/

section SlopeAndLinearizationConvergence

private lemma tendsto_prop_compl_reg {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ}
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (1 - p₁)) := by
  refine (tendsto_const_nhds.sub hprop).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Nat.cast_sub (hle n), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCard_atTop_reg {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (m : ℕ → ℕ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) {p : ℝ} (hp : 0 < p)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p)) :
    Tendsto m atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp ((hm.pos_mul_atTop hp
    (tendsto_natCast_atTop_atTop.comp hnN)).congr' ?_)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCards_eventually_reg {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto n₁ atTop atTop ∧ Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop :=
  ⟨tendsto_armCard_atTop_reg n₁ hnN hp₁.1 hprop,
    tendsto_armCard_atTop_reg _ hnN (sub_pos.mpr hp₁.2) (tendsto_prop_compl_reg hnN hle hprop)⟩

private lemma armCovariateCov_eq_armCovX_reg {ι : Type*} [Fintype ι] {K : ℕ}
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) :
    armCovariateCov Z x z = armCovX Z x z := by
  ext a b; rw [armCovariateCov_apply, armCovX_apply, armCov_def, olsArmSet_def, ← armSet_def]
  simp_rw [armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def, ← armMean_def]

private lemma armCrossCov_obsValue_eq {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ : ι → ℝ) (z : Bool) :
    armCrossCov Z x (obsValue Z q₁ q₀) z = armCovQX Z (if z then q₁ else q₀) x z := by
  ext k
  rw [armCrossCov_apply, armCovQX_apply, armCov_def, armMeanX_apply]
  have hmean : olsArmMean Z (obsValue Z q₁ q₀) z = armMean Z (if z then q₁ else q₀) z := by
    rw [olsArmMean_apply, olsArmSet_def, ← armSet_def, armMean_def]; congr 1
    exact sum_congr rfl fun i hi ↦ by cases z <;> simp [obsValue_apply, mem_armSet.mp hi]
  rw [hmean, olsArmMean_apply, olsArmSet_def, ← armSet_def, ← armMean_def]; congr 1
  exact sum_congr rfl fun i hi ↦ by cases z <;> simp [obsValue_apply, mem_armSet.mp hi]

open scoped Matrix.Norms.Elementwise in
private lemma norm_mulVec_le_reg {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    ‖A *ᵥ v‖ ≤ (K : ℝ) * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin K, A i j * v j|
      ≤ ∑ j : Fin K, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin K, ‖A‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i j)
          (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg _)
    _ = (K : ℝ) * ‖A‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_creSubsetMeasure_armCovQX_adjPot_limit {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ ‖armCovQX Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) z -
          (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)‖})
      atTop (𝓝 0) := by
  have h1 := tendsto_creSubsetMeasure_armCovQX_adjPot_sub z hc3 hnN hle (half_pos hε)
  have hdet : ∀ᶠ n in atTop,
      ‖fpCovQX (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) -
        (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)‖ < ε / 2 := by
    cases z
    · simpa only [dist_eq_norm, Bool.false_eq_true, ↓reduceIte] using
        Metric.tendsto_nhds.mp hc3.cov_A₀X_limit.choose_spec (ε / 2) (half_pos hε)
    · simpa only [dist_eq_norm, ↓reduceIte] using
        Metric.tendsto_nhds.mp hc3.cov_A₁X_limit.choose_spec (ε / 2) (half_pos hε)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h1
  filter_upwards [hdet] with n hn
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (armCovQX Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) z)
    (fpCovQX (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
    (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)]

/-- Within-arm OLS slope `armOlsSlope` for `adjPot` converges in probability to `regProjBeta`
under CRE (and hence under ReM). -/
theorem tendsto_creSubsetMeasure_armOlsSlope_adjPot_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ ‖armOlsSlope Z (x n) (obsValue Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) z -
          regProjBeta (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)‖}) atTop (𝓝 0) := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨p₁, hp₁, hprop⟩ := hc3.prop_limit
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hc3.cov_X_limit
  let sx_z := if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_reg hnN hle hp₁ hprop
  have hsx_lim : Tendsto (fun n ↦ fpCovQX (adjPot (if z then Y₁ n else Y₀ n)
      (if z then W₁ n else W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
      atTop (𝓝 sx_z) := by
    cases z
    · exact hc3.cov_A₀X_limit.choose_spec
    · exact hc3.cov_A₁X_limit.choose_spec
  have hSxx_inv : Tendsto (fun n ↦ (covMatrixX (x n))⁻¹) atTop (𝓝 Sxx⁻¹) :=
    (continuousAt_matrix_inv Sxx (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSxx_pd.det_pos.ne')).tendsto.comp
      hSxx_lim
  have hbeta_lim : Tendsto (fun n ↦ regProjBeta (adjPot (if z then Y₁ n else Y₀ n)
      (if z then W₁ n else W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
      atTop (𝓝 (Sxx⁻¹ *ᵥ sx_z)) := by
    refine tendsto_pi_nhds.mpr fun k ↦ ?_
    simp only [regProjBeta_def, Matrix.mulVec, dotProduct]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_apply j).comp (continuous_apply k) |>.continuousAt.tendsto.comp
      hSxx_inv).mul ((continuous_apply j).continuousAt.tendsto.comp hsx_lim)
  let C : ℝ := (K : ℝ) + 1
  let Bv : ℝ := ‖sx_z‖ + 1
  let Bm : ℝ := ‖Sxx⁻¹‖ + 1
  let δm : ℝ := min 1 ((ε / 4) / (C * Bv + 1))
  let δv : ℝ := min 1 ((ε / 4) / (C * Bm + 1))
  have hδm : 0 < δm := lt_min one_pos (div_pos (by positivity) (by positivity))
  have hδv : 0 < δv := lt_min one_pos (div_pos (by positivity) (by positivity))
  have hdet := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x z hnN hle ⟨p₁, hp₁, hprop⟩
    ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hc3.max_X_decay
  have hinv := tendsto_creSubsetMeasure_armCovX_inv_sub n₁ x z hnN hle ⟨p₁, hp₁, hprop⟩
    hSxx_pd hSxx_lim hcent hc3.max_X_decay hδm
  have hcov := tendsto_creSubsetMeasure_armCovQX_adjPot_limit z hc3 hnN hle hδv
  have hbeta_ev : ∀ᶠ n in atTop,
      ‖regProjBeta (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) - Sxx⁻¹ *ᵥ sx_z‖ < ε / 2 :=
    (Metric.tendsto_nhds.mp hbeta_lim (ε / 2) (half_pos hε)).mono fun _ hn ↦ by
      simpa only [dist_eq_norm] using hn
  have hcard_ev : ∀ᶠ n in atTop, 2 ≤ if z then n₁ n else Fintype.card (ι n) - n₁ n := by
    cases z
    · exact hn₀.eventually (eventually_ge_atTop 2)
    · exact hn₁.eventually (eventually_ge_atTop 2)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (hdet.add hinv).add hcov)
  filter_upwards [hcard_ev, hbeta_ev] with n hcn hbn
  set P := creSubsetMeasure (ι n) (n₁ n)
  rw [show P.real {Z | ε ≤ ‖armOlsSlope Z (x n) (obsValue Z
        (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) z -
        regProjBeta (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)‖} =
      P.real ({Z | ε ≤ ‖armOlsSlope Z (x n) (obsValue Z
        (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) z -
        regProjBeta (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)‖} ∩
          creAssignmentSet (ι n) (n₁ n)) by
    dsimp only [P]
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rintro Z ⟨hZ, hZcre⟩; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_le] at hnot
  rcases hnot with ⟨⟨hd_u, hi_lt⟩, hc_lt⟩
  have hcard2 : 2 ≤ (olsArmSet Z z).card := by
    rw [olsArmSet_def, ← armSet_def]
    cases z
    · exact (card_armSet_false_of_mem_creAssignmentSet hZcre).symm ▸ hcn
    · exact (mem_creAssignmentSet.mp hZcre).symm ▸ hcn
  have hcov_u : IsUnit (armCovariateCov Z (x n) z).det := by
    rwa [armCovariateCov_eq_armCovX_reg]
  set A₁ := adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  set A₀ := adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  set A_z := adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
    (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  have hc_lt' : ‖armCovQX Z A_z (x n) z - sx_z‖ < δv := hc_lt
  have hobs_eq : (if z then A₁ else A₀) = A_z := by cases z <;> rfl
  have hslope_eq : armOlsSlope Z (x n) (obsValue Z A₁ A₀) z =
      (armCovX Z (x n) z)⁻¹ *ᵥ armCovQX Z A_z (x n) z := by
    rw [armOlsSlope_eq_cov_inv_mulVec hcard2 hcov_u, armCovariateCov_eq_armCovX_reg,
      armCrossCov_obsValue_eq, hobs_eq]
  have hv_le : ‖armCovQX Z A_z (x n) z‖ ≤ Bv := by
    have h1 := norm_sub_norm_le (armCovQX Z A_z (x n) z) sx_z
    have h2 : ‖armCovQX Z A_z (x n) z - sx_z‖ < 1 := hc_lt'.trans_le (min_le_left _ _)
    dsimp only [Bv]; linarith
  have hdiff_eq : (armCovX Z (x n) z)⁻¹ *ᵥ armCovQX Z A_z (x n) z - Sxx⁻¹ *ᵥ sx_z =
      ((armCovX Z (x n) z)⁻¹ - Sxx⁻¹) *ᵥ armCovQX Z A_z (x n) z +
        Sxx⁻¹ *ᵥ (armCovQX Z A_z (x n) z - sx_z) := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
  have h1 : ‖((armCovX Z (x n) z)⁻¹ - Sxx⁻¹) *ᵥ armCovQX Z A_z (x n) z‖ < ε / 4 := by
    refine (norm_mulVec_le_reg _ _).trans_lt ?_
    have hlt := hi_lt.trans_le (min_le_right _ _)
    calc (K : ℝ) * ‖(armCovX Z (x n) z)⁻¹ - Sxx⁻¹‖ * ‖armCovQX Z A_z (x n) z‖
        ≤ C * ‖(armCovX Z (x n) z)⁻¹ - Sxx⁻¹‖ * Bv := by gcongr; linarith
      _ = ‖(armCovX Z (x n) z)⁻¹ - Sxx⁻¹‖ * (C * Bv) := by ring
      _ ≤ ‖(armCovX Z (x n) z)⁻¹ - Sxx⁻¹‖ * (C * Bv + 1) := by
          gcongr; nlinarith [show (0 : ℝ) ≤ C * Bv by positivity]
      _ < ε / 4 := (lt_div_iff₀ (by positivity)).mp hlt
  have h2 : ‖Sxx⁻¹ *ᵥ (armCovQX Z A_z (x n) z - sx_z)‖ < ε / 4 := by
    refine (norm_mulVec_le_reg _ _).trans_lt ?_
    have hlt := hc_lt'.trans_le (min_le_right _ _)
    calc (K : ℝ) * ‖Sxx⁻¹‖ * ‖armCovQX Z A_z (x n) z - sx_z‖
        ≤ C * Bm * ‖armCovQX Z A_z (x n) z - sx_z‖ := by
          gcongr
          · dsimp only [C]; linarith
          · dsimp only [Bm]; linarith
      _ = ‖armCovQX Z A_z (x n) z - sx_z‖ * (C * Bm) := by ring
      _ ≤ ‖armCovQX Z A_z (x n) z - sx_z‖ * (C * Bm + 1) := by gcongr; linarith
      _ < ε / 4 := (lt_div_iff₀ (by positivity)).mp hlt
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    ((armCovX Z (x n) z)⁻¹ *ᵥ armCovQX Z A_z (x n) z) (Sxx⁻¹ *ᵥ sx_z) (regProjBeta A_z (x n))
  have htri2 := (norm_add_le _ _).trans_lt (add_lt_add h1 h2)
  rw [← hdiff_eq] at htri2
  rw [norm_sub_rev (Sxx⁻¹ *ᵥ sx_z)] at htri1
  rw [Set.mem_ofPred_eq] at hZ
  change ε ≤ ‖armOlsSlope Z (x n) (obsValue Z A₁ A₀) z - regProjBeta A_z (x n)‖ at hZ
  rw [hslope_eq] at hZ
  linarith

/-- Within-arm OLS slope `armOlsSlope` for `adjPot` converges in probability to `regProjBeta`
under Mahalanobis rerandomization `remMeasure`. -/
theorem tendsto_remMeasure_armOlsSlope_adjPot_sub {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ ‖armOlsSlope Z (x n) (obsValue Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) z -
          regProjBeta (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)‖}) atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  exact tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_armOlsSlope_adjPot_sub z hc3 hcent hnN hle hε)

/-- Stochastic boundedness `√n * ‖diffInMeansX Z (x n)‖ = O_p(1)` under `creSubsetMeasure`. -/
theorem tendsto_creSubsetMeasure_sqrt_card_mul_diffInMeansX_bound {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ} (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K))
    (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ᶠ n in atTop,
      (creSubsetMeasure (ι n) (n₁ n)).real
        {Z | M ≤ √(Fintype.card (ι n) : ℝ) * ‖diffInMeansX Z (x n)‖} < δ := by
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop
  obtain ⟨Sxx, _, hSxx_lim⟩ := hSxx
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_reg hnN hle hp₁ hprop_lim
  have h1_pos := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos := hn₀.eventually (eventually_ge_atTop 1)
  have hN_pos := hnN.eventually (eventually_ge_atTop 1)
  have hp0_lim := tendsto_prop_compl_reg hnN hle hprop_lim
  have hrat : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) / (n₁ n : ℝ) +
      (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))
      atTop (𝓝 (p₁⁻¹ + (1 - p₁)⁻¹)) :=
    ((hprop_lim.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _).add
      ((hp0_lim.inv₀ (sub_pos.mpr hp₁.2).ne').congr fun _ ↦ inv_div _ _)
  let L : ℝ := ∑ k : Fin K, ((p₁⁻¹ + (1 - p₁)⁻¹) * Sxx k k + 1)
  have hL : ∀ k : Fin K, 0 ≤ Sxx k k := fun k ↦ by
    have hkk : Tendsto (fun n ↦ covMatrixX (x n) k k) atTop (𝓝 (Sxx k k)) :=
      ((continuous_apply k).comp (continuous_apply k) :
        Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ M k k).continuousAt.tendsto.comp hSxx_lim
    exact ge_of_tendsto hkk
      (.of_forall fun n ↦ by rw [covMatrixX_apply, ← fpVar_def]; exact fpVar_nonneg _)
  have hL_nn : 0 ≤ L := sum_nonneg fun k _ ↦ by
    have hp1 : 0 < p₁⁻¹ + (1 - p₁)⁻¹ :=
      add_pos (inv_pos.mpr hp₁.1) (inv_pos.mpr (sub_pos.mpr hp₁.2))
    nlinarith [hL k]
  let B : ℝ := L + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  let M : ℝ := √(B / (δ / 2)) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  have hBM : B / M ^ 2 < δ := by
    have hlt : B / (δ / 2) < M ^ 2 := by
      have hrt_nn : 0 ≤ √(B / (δ / 2)) := Real.sqrt_nonneg _
      have hsq : √(B / (δ / 2)) ^ 2 = B / (δ / 2) :=
        Real.sq_sqrt (div_nonneg hB_pos.le (by positivity))
      dsimp only [M]; nlinarith
    rw [div_lt_iff₀ (sq_pos_of_pos hM_pos)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp hlt
    nlinarith [sq_pos_of_pos hM_pos]
  have hsum_lim : Tendsto (fun n ↦ ∑ k : Fin K,
      ((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ) +
        (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) *
        covMatrixX (x n) k k) atTop (𝓝 (∑ k : Fin K, (p₁⁻¹ + (1 - p₁)⁻¹) * Sxx k k)) := by
    refine tendsto_finsetSum _ fun k _ ↦ hrat.mul ?_
    exact ((continuous_apply k).comp (continuous_apply k) :
      Continuous fun A : Matrix (Fin K) (Fin K) ℝ ↦ A k k).continuousAt.tendsto.comp hSxx_lim
  have hsum_ev : ∀ᶠ n in atTop,
      ∑ k : Fin K, ((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ) +
        (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) *
        covMatrixX (x n) k k ≤ B := by
    have hbound : ∑ k : Fin K, (p₁⁻¹ + (1 - p₁)⁻¹) * Sxx k k < B := by
      dsimp only [B, L]
      have hle_sum : ∑ k : Fin K, (p₁⁻¹ + (1 - p₁)⁻¹) * Sxx k k ≤
          ∑ k : Fin K, ((p₁⁻¹ + (1 - p₁)⁻¹) * Sxx k k + 1) :=
        sum_le_sum fun _ _ ↦ by linarith
      linarith
    exact ((tendsto_order.1 hsum_lim).2 B hbound).mono fun _ h ↦ h.le
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [hN_pos, h1_pos, h0_pos, hsum_ev] with n hNn h1n h0n hsum_n
  have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
  have h_le : (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | M ≤ √(Fintype.card (ι n) : ℝ) * ‖diffInMeansX Z (x n)‖} ≤
      ∑ k : Fin K, (creSubsetMeasure (ι n) (n₁ n)).real
        {Z | M / √(Fintype.card (ι n) : ℝ) ≤ |diffInMeansX Z (x n) k|} := by
    have hsub : {Z | M ≤ √(Fintype.card (ι n) : ℝ) * ‖diffInMeansX Z (x n)‖} ⊆
        ⋃ k : Fin K, {Z | M / √(Fintype.card (ι n) : ℝ) ≤ |diffInMeansX Z (x n) k|} := by
      intro Z hZ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hZ ⊢; by_contra! hlt
      have hpi : ‖diffInMeansX Z (x n)‖ < M / √(Fintype.card (ι n) : ℝ) :=
        (pi_norm_lt_iff (div_pos hM_pos (Real.sqrt_pos.mpr hNr))).mpr hlt
      have hmul := mul_lt_mul_of_pos_left hpi (Real.sqrt_pos.mpr hNr)
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hNr).ne'] at hmul
      exact hmul.not_ge hZ
    exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  have hcheb : ∀ k : Fin K, (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | M / √(Fintype.card (ι n) : ℝ) ≤ |diffInMeansX Z (x n) k|} ≤
      (((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ) +
        (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) *
        covMatrixX (x n) k k) / M ^ 2 := fun k ↦ by
    have hε : 0 < M / √(Fintype.card (ι n) : ℝ) := div_pos hM_pos (Real.sqrt_pos.mpr hNr)
    have hm := creSubsetMeasure_real_abs_ge_le (n₁ n)
      (fun Z ↦ fpDiffInMeans Z (fun i ↦ x n i k) (fun i ↦ x n i k)) hε
    have hint : ∫ Z, fpDiffInMeans Z (fun i ↦ x n i k) (fun i ↦ x n i k) ^ 2
        ∂creSubsetMeasure (ι n) (n₁ n) =
        neymanVar (n₁ n) (fun i ↦ x n i k) (fun i ↦ x n i k) := by
      simpa only [sub_self, sub_zero] using
        integral_sq_sub_diffInMeans_creSubsetMeasure h1n (by have := hle n; omega)
          (fun i ↦ x n i k) (fun i ↦ x n i k)
    have hnv : neymanVar (n₁ n) (fun i ↦ x n i k) (fun i ↦ x n i k) =
        covMatrixX (x n) k k / (n₁ n : ℝ) +
          covMatrixX (x n) k k / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) := by
      rw [neymanVar_def, covMatrixX_apply, fpVar_def]
      simp_rw [sub_self]
      have hz : fpVar (fun _ : ι n ↦ (0 : ℝ)) = 0 := by
        rw [fpVar_def, fpCov_def]; simp [fpMean_def]
      rw [hz, zero_div, sub_zero]
    rw [hint, hnv, div_pow, Real.sq_sqrt hNr.le, div_div_eq_mul_div] at hm
    simp_rw [diffInMeansX_apply]
    refine hm.trans_eq ?_
    rw [show (covMatrixX (x n) k k / (n₁ n : ℝ) +
          covMatrixX (x n) k k / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) *
          (Fintype.card (ι n) : ℝ) / M ^ 2 =
        ((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ) +
          (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) *
          covMatrixX (x n) k k / M ^ 2 by ring]
  calc (creSubsetMeasure (ι n) (n₁ n)).real
        {Z | M ≤ √(Fintype.card (ι n) : ℝ) * ‖diffInMeansX Z (x n)‖}
      ≤ ∑ k : Fin K, (((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ) +
          (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) *
          covMatrixX (x n) k k) / M ^ 2 := h_le.trans (sum_le_sum fun k _ ↦ hcheb k)
    _ = (∑ k : Fin K, ((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ) +
          (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) *
          covMatrixX (x n) k k) / M ^ 2 := by rw [← sum_div]
    _ ≤ B / M ^ 2 := div_le_div_of_nonneg_right hsum_n (sq_nonneg M)
    _ < δ := hBM

/-- Lin (2013) linearization error is `o_p(n⁻¹/²)` under `creSubsetMeasure`:
`√n * |regEst Z (x n) A_obs - fpDiffInMeans Z (regProjRes A₁ (x n)) (regProjRes A₀ (x n))|`
converges in probability to `0`. -/
theorem tendsto_creSubsetMeasure_sqrt_card_mul_regEst_adjPot_sub_projRes {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ √(Fintype.card (ι n) : ℝ) *
        |regEst Z (x n) (obsValue Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
          fpDiffInMeans Z
            (regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
            (regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
              (x n))|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM_pos, hM_ev⟩ := tendsto_creSubsetMeasure_sqrt_card_mul_diffInMeansX_bound x
    hc3.prop_limit hc3.cov_X_limit hnN hle (by positivity : 0 < δ / 4)
  let η : ℝ := ε / (2 * ((K : ℝ) + 1) * M)
  have hη : 0 < η := div_pos hε (by positivity)
  have hdet := tendsto_creSubsetMeasure_not_isUnit_det_interactionDesign n₁ x hnN hle
    hc3.prop_limit hc3.cov_X_limit hcent hc3.max_X_decay
  have hb₁ := tendsto_creSubsetMeasure_armOlsSlope_adjPot_sub true hc3 hcent hnN hle hη
  have hb₀ := tendsto_creSubsetMeasure_armOlsSlope_adjPot_sub false hc3 hcent hnN hle hη
  filter_upwards [hnN.eventually (eventually_ge_atTop 1), hM_ev,
    (tendsto_order.1 hdet).2 (δ / 4) (by positivity),
    (tendsto_order.1 hb₁).2 (δ / 4) (by positivity),
    (tendsto_order.1 hb₀).2 (δ / 4) (by positivity)] with n hNn hMn hdn hb1n hb0n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  set P := creSubsetMeasure (ι n) (n₁ n)
  set A₁ := adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  set A₀ := adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  let E₀ : Set (ι n → Bool) := {Z | ¬ IsUnit (gramMatrix (interactionDesign Z (x n))).det}
  let E₁ : Set (ι n → Bool) :=
    {Z | η ≤ ‖armOlsSlope Z (x n) (obsValue Z A₁ A₀) true - regProjBeta A₁ (x n)‖}
  let E₂ : Set (ι n → Bool) :=
    {Z | η ≤ ‖armOlsSlope Z (x n) (obsValue Z A₁ A₀) false - regProjBeta A₀ (x n)‖}
  let E₃ : Set (ι n → Bool) := {Z | M ≤ √(Fintype.card (ι n) : ℝ) * ‖diffInMeansX Z (x n)‖}
  have hsub : {Z | ε ≤ √(Fintype.card (ι n) : ℝ) *
      |regEst Z (x n) (obsValue Z A₁ A₀) -
        fpDiffInMeans Z (regProjRes A₁ (x n)) (regProjRes A₀ (x n))|} ∩
      creAssignmentSet (ι n) (n₁ n) ⊆ E₀ ∪ E₁ ∪ E₂ ∪ E₃ := by
    rintro Z ⟨hZ, hZcre⟩; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_le,
      E₀, E₁, E₂, E₃] at hnot
    rcases hnot with ⟨⟨⟨hXn, hb1⟩, hb0⟩, hM_lt⟩
    have hmean1 : ‖armMeanX Z (x n) true‖ ≤ ‖diffInMeansX Z (x n)‖ := by
      rw [armMeanX_true_eq_diffInMeansX hZcre hNn (hcent n), norm_smul, Real.norm_eq_abs]
      have hc0 : 0 ≤ (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)) := by
        positivity
      have hc1 : (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hNn)]
        exact_mod_cast Nat.sub_le (Fintype.card (ι n)) (n₁ n)
      rw [abs_of_nonneg hc0]
      exact mul_le_of_le_one_left (norm_nonneg _) hc1
    have hmean0 : ‖armMeanX Z (x n) false‖ ≤ ‖diffInMeansX Z (x n)‖ := by
      rw [armMeanX_false_eq_diffInMeansX hZcre hNn (hcent n), norm_smul, Real.norm_eq_abs, abs_neg]
      have hle_n1 : n₁ n ≤ Fintype.card (ι n) := hle n
      have hc0 : 0 ≤ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ) := by positivity
      have hc1 : (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hNn)]; exact_mod_cast hle_n1
      rw [abs_of_nonneg hc0]
      exact mul_le_of_le_one_left (norm_nonneg _) hc1
    have hdot_le : ∀ (u v : Fin K → ℝ), |∑ k : Fin K, u k * v k| ≤ (K : ℝ) * ‖u‖ * ‖v‖ :=
      fun u v ↦ calc |∑ k : Fin K, u k * v k|
          ≤ ∑ k : Fin K, |u k * v k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin K, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm u k) (norm_le_pi_norm v k) (abs_nonneg _)
              (norm_nonneg _)
        _ = (K : ℝ) * ‖u‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h1 := hdot_le
      (fun k ↦ armOlsSlope Z (x n) (obsValue Z A₁ A₀) true k - regProjBeta A₁ (x n) k)
      (armMeanX Z (x n) true)
    have h0 := hdot_le
      (fun k ↦ armOlsSlope Z (x n) (obsValue Z A₁ A₀) false k - regProjBeta A₀ (x n) k)
      (armMeanX Z (x n) false)
    have h1' : |∑ k : Fin K,
          (armOlsSlope Z (x n) (obsValue Z A₁ A₀) true k - regProjBeta A₁ (x n) k) *
            armMeanX Z (x n) true k| ≤
        (K : ℝ) * η * ‖diffInMeansX Z (x n)‖ := by
      refine h1.trans (mul_le_mul ?_ hmean1 (norm_nonneg _) (by positivity))
      exact mul_le_mul_of_nonneg_left hb1.le (Nat.cast_nonneg _)
    have h0' : |∑ k : Fin K,
          (armOlsSlope Z (x n) (obsValue Z A₁ A₀) false k - regProjBeta A₀ (x n) k) *
            armMeanX Z (x n) false k| ≤
        (K : ℝ) * η * ‖diffInMeansX Z (x n)‖ := by
      refine h0.trans (mul_le_mul ?_ hmean0 (norm_nonneg _) (by positivity))
      exact mul_le_mul_of_nonneg_left hb0.le (Nat.cast_nonneg _)
    have hdiff := regEst_sub_diffInMeans_regProjRes hXn A₁ A₀
    have htri : |regEst Z (x n) (obsValue Z A₁ A₀) -
        fpDiffInMeans Z (regProjRes A₁ (x n)) (regProjRes A₀ (x n))| ≤
        2 * (K : ℝ) * η * ‖diffInMeansX Z (x n)‖ := by
      rw [hdiff]
      have ha := abs_add_le
        (-(∑ k : Fin K,
          (armOlsSlope Z (x n) (obsValue Z A₁ A₀) true k - regProjBeta A₁ (x n) k) *
            armMeanX Z (x n) true k))
        (∑ k : Fin K,
          (armOlsSlope Z (x n) (obsValue Z A₁ A₀) false k - regProjBeta A₀ (x n) k) *
            armMeanX Z (x n) false k)
      rw [abs_neg] at ha
      linarith
    have hmul_le : √(Fintype.card (ι n) : ℝ) *
        |regEst Z (x n) (obsValue Z A₁ A₀) -
          fpDiffInMeans Z (regProjRes A₁ (x n)) (regProjRes A₀ (x n))| < ε := by
      calc √(Fintype.card (ι n) : ℝ) *
            |regEst Z (x n) (obsValue Z A₁ A₀) -
              fpDiffInMeans Z (regProjRes A₁ (x n)) (regProjRes A₀ (x n))|
          ≤ 2 * (K : ℝ) * η * (√(Fintype.card (ι n) : ℝ) * ‖diffInMeansX Z (x n)‖) := by
            have := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (Fintype.card (ι n) : ℝ))
            linarith
        _ ≤ 2 * (K : ℝ) * η * M := mul_le_mul_of_nonneg_left hM_lt.le (by positivity)
        _ < 2 * ((K : ℝ) + 1) * η * M := by
            nlinarith [show 0 < η * M by positivity]
        _ = ε := by dsimp only [η]; field_simp [(by positivity : (K : ℝ) + 1 ≠ 0), hM_pos.ne']
    rw [Set.mem_ofPred_eq] at hZ
    exact hmul_le.not_ge hZ
  rw [show P.real {Z | ε ≤ √(Fintype.card (ι n) : ℝ) *
      |regEst Z (x n) (obsValue Z A₁ A₀) -
        fpDiffInMeans Z (regProjRes A₁ (x n)) (regProjRes A₀ (x n))|} =
      P.real ({Z | ε ≤ √(Fintype.card (ι n) : ℝ) *
        |regEst Z (x n) (obsValue Z A₁ A₀) -
          fpDiffInMeans Z (regProjRes A₁ (x n)) (regProjRes A₀ (x n))|} ∩
          creAssignmentSet (ι n) (n₁ n)) by
    dsimp only [P]
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  have hbound := (measureReal_mono (μ := P) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
  dsimp only [E₀, E₁, E₂, E₃] at hbound
  have hb1n' : P.real {Z | η ≤ ‖armOlsSlope Z (x n) (obsValue Z A₁ A₀) true -
      regProjBeta A₁ (x n)‖} < δ / 4 := by
    simpa only [↓reduceIte, P, A₁, A₀] using hb1n
  have hb0n' : P.real {Z | η ≤ ‖armOlsSlope Z (x n) (obsValue Z A₁ A₀) false -
      regProjBeta A₀ (x n)‖} < δ / 4 := by
    simpa only [Bool.false_eq_true, ↓reduceIte, P, A₁, A₀] using hb0n
  linarith

/-- Lin (2013) linearization error is `o_p(n⁻¹/²)` under Mahalanobis rerandomization
`remMeasure`. -/
theorem tendsto_remMeasure_sqrt_card_mul_regEst_adjPot_sub_projRes {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hK : 0 < K) {a : ℝ} (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ √(Fintype.card (ι n) : ℝ) *
        |regEst Z (x n) (obsValue Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
          fpDiffInMeans Z
            (regProjRes (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
            (regProjRes (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
              (x n))|}) atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  exact tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_sqrt_card_mul_regEst_adjPot_sub_projRes hc3 hcent hnN hle hε)

end SlopeAndLinearizationConvergence

end Papers.arxiv_2409_13300
end
end
