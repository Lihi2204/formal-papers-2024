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
public import PaperLib.Probability.Distributions.TruncatedGaussianQuantiles
public import PaperLib.Probability.Distributions.TruncatedGaussianMixture
public import PaperLib.Statistics.LinearModel.RobustVariance
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Fieller Interval Geometry, Variance Algebra, Delta Method, and ReM Efficiency

Finite-sample identities, Fieller-vs-Wald length comparison, ReM-vs-CRE containment,
Proposition S1 (delta method), and Appendix Section S1 (`remR2Star`) of `arXiv:2409.13300v1`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Sample LATE and Quadratic Adjusted-Outcome Identities -/
section LateAndVarianceIdentities

private lemma adjPot_eq_sub_smul {ι : Type*} (Y : ι → ℝ) (W : ι → Bool) (c : ℝ) :
    adjPot Y W c = Y - c • wReal W := by ext i; simp [adjPot_apply]
private lemma bool_cases_mono (a b : Bool) (h : b ≤ a) : (a = true ∧ b = false) ∨ a = b := by
  revert h a b; decide
private lemma mem_complierSet_of_ne {ι : Type*} [Fintype ι] {W₁ W₀ : ι → Bool}
    (hm : ∀ i, W₀ i ≤ W₁ i) {i : ι} (hne : W₁ i ≠ W₀ i) : i ∈ complierSet W₁ W₀ := by
  rw [mem_complierSet]; exact (bool_cases_mono (W₁ i) (W₀ i) (hm i)).resolve_right hne
private lemma tauW_eq_card_complierSet_div {ι : Type*} [Fintype ι] {W₁ W₀ : ι → Bool}
    (hm : ∀ i, W₀ i ≤ W₁ i) :
    tauW W₁ W₀ = ((complierSet W₁ W₀).card : ℝ) / (Fintype.card ι : ℝ) := by
  have hind : ∀ i, wReal W₁ i - wReal W₀ i =
      if W₁ i = true ∧ W₀ i = false then (1 : ℝ) else 0 := fun i ↦ by
    have h := hm i; rw [wReal_apply, wReal_apply]; revert h
    cases W₁ i <;> cases W₀ i <;>
      first | (intro h; exact absurd h (by decide)) | (intro _; norm_num)
  rw [tauW_def, ← fpMean_sub, fpMean_def]; simp_rw [hind]; rw [Finset.sum_boole, ← complierSet_def]

/-- Under Assumption 1, `τ_W > 0`. -/
theorem tauW_pos_of_assumption1 {ι : Type*} [Fintype ι] {W₁ W₀ : ι → Bool}
    (hA : Assumption1 W₁ W₀) : 0 < tauW W₁ W₀ := by
  rw [Assumption1_def] at hA; rcases hA with ⟨⟨i₀, hne⟩, hm⟩
  rw [tauW_eq_card_complierSet_div hm]
  have h1 : 0 < (complierSet W₁ W₀).card := Finset.card_pos.mpr ⟨i₀, mem_complierSet_of_ne hm hne⟩
  have h2 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  positivity

/-- Under Assumption 1, `τ_W ≤ 1`. -/
theorem tauW_le_one_of_assumption1 {ι : Type*} [Fintype ι] {W₁ W₀ : ι → Bool}
    (hA : Assumption1 W₁ W₀) : tauW W₁ W₀ ≤ 1 := by
  rw [Assumption1_def] at hA; rw [tauW_eq_card_complierSet_div hA.2]
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

/-- Under Assumption 1 and exclusion restriction, `complierDirectLATE = complierLATE`. -/
theorem complierDirectLATE_eq_complierLATE {ι : Type*} [Fintype ι] {Y₁ Y₀ : ι → ℝ}
    {W₁ W₀ : ι → Bool} (hA : Assumption1 W₁ W₀) (hER : ExclusionRestriction W₁ W₀ Y₁ Y₀) :
    complierDirectLATE Y₁ Y₀ W₁ W₀ = complierLATE Y₁ Y₀ W₁ W₀ := by
  rw [Assumption1_def] at hA; rw [ExclusionRestriction_def] at hER
  rcases hA with ⟨⟨i₀, hne⟩, hm⟩
  have hco : ((complierSet W₁ W₀).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i₀, mem_complierSet_of_ne hm hne⟩).ne'
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩).ne'
  have hsum : (∑ i ∈ complierSet W₁ W₀, (Y₁ i - Y₀ i)) = ∑ i : ι, (Y₁ i - Y₀ i) :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hn ↦ by
      rw [mem_complierSet] at hn
      rw [hER i ((bool_cases_mono (W₁ i) (W₀ i) (hm i)).resolve_left hn), sub_self]
  rw [complierDirectLATE_def, complierLATE_def, tauY_def, ← fpMean_sub, fpMean_def,
    tauW_eq_card_complierSet_div hm, hsum]; field_simp

/-- When `τ_W ≠ 0`, `fpMean (adjPot Y₁ W₁ τ) - fpMean (adjPot Y₀ W₀ τ) = 0` (`τ_A = 0`). -/
theorem fpMean_adjPot_sub_eq_zero {ι : Type*} [Fintype ι] {Y₁ Y₀ : ι → ℝ} {W₁ W₀ : ι → Bool}
    (hW : tauW W₁ W₀ ≠ 0) :
    fpMean (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀)) -
      fpMean (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)) = 0 := by
  have hsub (Y : ι → ℝ) (W : ι → Bool) (c : ℝ) :
      fpMean (adjPot Y W c) = fpMean Y - c * fpMean (wReal W) := by
    rw [adjPot_def, fpMean_sub]; exact congrArg (fpMean Y - ·) (fpMean_smul c (wReal W))
  rw [tauW_def] at hW; rw [hsub, hsub, complierLATE_def, tauY_def, tauW_def]; field_simp; ring

/-- Difference-in-means of adjusted outcomes satisfies `τ̂_A(c) = τ̂_Y - c τ̂_W`. -/
theorem diffInMeans_adjPot_eq {ι : Type*} [Fintype ι] (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) (c : ℝ) :
    fpDiffInMeans Z (adjPot Y₁ W₁ c) (adjPot Y₀ W₀ c) =
      fpDiffInMeans Z Y₁ Y₀ - c * fpDiffInMeans Z (wReal W₁) (wReal W₀) := by
  simp only [fpDiffInMeans_def, adjPot_eq_sub_smul, armMean_sub, armMean_smul]; ring

/-- Left subtraction bilinearity for `creCovEst`. -/
theorem creCovEst_sub {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (q₁ q₀ r₁ r₀ s₁ s₀ : ι → ℝ) :
    creCovEst n₁ Z (q₁ - r₁) (q₀ - r₀) s₁ s₀ =
      creCovEst n₁ Z q₁ q₀ s₁ s₀ - creCovEst n₁ Z r₁ r₀ s₁ s₀ := by
  simp only [creCovEst_def, armCov_sub_left]; ring

/-- Quadratic expansion of `creVarEst` under linear combination `q - c • r`. -/
theorem creVarEst_sub_smul {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (q₁ q₀ r₁ r₀ : ι → ℝ)
    (c : ℝ) :
    creVarEst n₁ Z (q₁ - c • r₁) (q₀ - c • r₀) = creVarEst n₁ Z q₁ q₀ -
      2 * c * creCovEst n₁ Z q₁ q₀ r₁ r₀ + c ^ 2 * creVarEst n₁ Z r₁ r₀ := by
  simp only [creVarEst_def, creCovEst_def, ← armVar_def, armVar_sub_smul]; ring

/-- Quadratic expansion `V_A(c) = V_Y - 2 c C_YW + c^2 V_W`. -/
theorem creVarEst_adjPot_eq {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) (c : ℝ) :
    creVarEst n₁ Z (adjPot Y₁ W₁ c) (adjPot Y₀ W₀ c) = creVarEst n₁ Z Y₁ Y₀ -
      2 * c * creCovEst n₁ Z Y₁ Y₀ (wReal W₁) (wReal W₀) +
        c ^ 2 * creVarEst n₁ Z (wReal W₁) (wReal W₀) := by
  rw [adjPot_eq_sub_smul, adjPot_eq_sub_smul, creVarEst_sub_smul]

/-- Plug-in CRE variance identity `V̂_A = V_Y - 2 τ̂_Wald C_YW + τ̂_Wald^2 V_W`. -/
theorem creVarEst_hat_eq {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) :
    creVarEst n₁ Z (adjPot Y₁ W₁ (tauHatWald Z Y₁ Y₀ W₁ W₀))
        (adjPot Y₀ W₀ (tauHatWald Z Y₁ Y₀ W₁ W₀)) = creVarEst n₁ Z Y₁ Y₀ -
      2 * tauHatWald Z Y₁ Y₀ W₁ W₀ * creCovEst n₁ Z Y₁ Y₀ (wReal W₁) (wReal W₀) +
        tauHatWald Z Y₁ Y₀ W₁ W₀ ^ 2 * creVarEst n₁ Z (wReal W₁) (wReal W₀) :=
  creVarEst_adjPot_eq n₁ Z Y₁ Y₀ W₁ W₀ _

/-- Nonnegativity of `creVarEst`. -/
theorem creVarEst_nonneg {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (q₁ q₀ : ι → ℝ) :
    0 ≤ creVarEst n₁ Z q₁ q₀ := by
  rw [creVarEst_def, creCovEst_def, ← armVar_def, ← armVar_def]
  exact add_nonneg (div_nonneg (armVar_nonneg Z q₁ true) (Nat.cast_nonneg _))
    (div_nonneg (armVar_nonneg Z q₀ false) (Nat.cast_nonneg _))

/-- Cauchy-Schwarz inequality `C_QR^2 ≤ V_Q V_R` for `creCovEst`. -/
theorem sq_creCovEst_le {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool) (q₁ q₀ r₁ r₀ : ι → ℝ) :
    creCovEst n₁ Z q₁ q₀ r₁ r₀ ^ 2 ≤ creVarEst n₁ Z q₁ q₀ * creVarEst n₁ Z r₁ r₀ := by
  have hd := discrim_le_zero (a := creVarEst n₁ Z r₁ r₀)
    (b := -2 * creCovEst n₁ Z q₁ q₀ r₁ r₀) (c := creVarEst n₁ Z q₁ q₀) fun t ↦ by
      have h := creVarEst_nonneg n₁ Z (q₁ - t • r₁) (q₀ - t • r₀)
      rw [creVarEst_sub_smul] at h; linear_combination h
  rw [discrim] at hd; linarith

private lemma covMatrixX_isSymm {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) : (covMatrixX x).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, covMatrixX_apply, fpCov_comm]
private lemma quadForm_inv_adjPot {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ} (hM : M.IsSymm)
    (u v : Fin K → ℝ) (c : ℝ) :
    (u - c • v) ⬝ᵥ (M⁻¹ *ᵥ (u - c • v)) =
      u ⬝ᵥ (M⁻¹ *ᵥ u) - 2 * c * (u ⬝ᵥ (M⁻¹ *ᵥ v)) + c ^ 2 * (v ⬝ᵥ (M⁻¹ *ᵥ v)) := by
  have hsym : v ⬝ᵥ (M⁻¹ *ᵥ u) = u ⬝ᵥ (M⁻¹ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.inv.eq, dotProduct_comm]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]; ring
private lemma armCovQX_adjPot {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool) (Y : ι → ℝ)
    (W : ι → Bool) (c : ℝ) (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) :
    armCovQX Z (adjPot Y W c) x z = armCovQX Z Y x z - c • armCovQX Z (wReal W) x z := by
  ext k; simp [adjPot_eq_sub_smul, armCovQX_apply, armCov_sub_left, armCov_smul_left]
private lemma dq_adjPot {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (c : ℝ) :
    (fun k ↦ armCovQX Z (adjPot Y₁ W₁ c) x true k - armCovQX Z (adjPot Y₀ W₀ c) x false k) =
      (fun k ↦ armCovQX Z Y₁ x true k - armCovQX Z Y₀ x false k) -
        c • (fun k ↦ armCovQX Z (wReal W₁) x true k - armCovQX Z (wReal W₀) x false k) := by
  ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, adjPot_eq_sub_smul, armCovQX_apply,
    armCov_sub_left, armCov_smul_left]; ring

/-- Left adjusted-outcome identity for `remCovEst`. -/
theorem remCovEst_adjPot_eq {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (r₁ r₀ : ι → ℝ) (c : ℝ) :
    remCovEst n₁ Z x (adjPot Y₁ W₁ c) (adjPot Y₀ W₀ c) r₁ r₀ =
      remCovEst n₁ Z x Y₁ Y₀ r₁ r₀ - c * remCovEst n₁ Z x (wReal W₁) (wReal W₀) r₁ r₀ := by
  have hsm : creCovEst n₁ Z (c • wReal W₁) (c • wReal W₀) r₁ r₀ =
      c * creCovEst n₁ Z (wReal W₁) (wReal W₀) r₁ r₀ := by
    simp only [creCovEst_def, armCov_smul_left]; ring
  rw [remCovEst_def, remCovEst_def, remCovEst_def, dq_adjPot, adjPot_eq_sub_smul,
    adjPot_eq_sub_smul, creCovEst_sub, hsm, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- Quadratic expansion `V_A^{ReM}(c) = V_Y^{ReM} - 2 c C_YW^{ReM} + c^2 V_W^{ReM}`. -/
theorem remVarEst_adjPot_eq {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (c : ℝ) :
    remVarEst n₁ Z x (adjPot Y₁ W₁ c) (adjPot Y₀ W₀ c) =
      remVarEst n₁ Z x Y₁ Y₀ - 2 * c * remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) +
        c ^ 2 * remVarEst n₁ Z x (wReal W₁) (wReal W₀) := by
  simp only [remVarEst_def, remCovEst_def, ← creVarEst_def]
  rw [dq_adjPot, quadForm_inv_adjPot (covMatrixX_isSymm x), adjPot_eq_sub_smul,
    adjPot_eq_sub_smul, creVarEst_sub_smul]; ring

/-- Quadratic expansion `V_{A|x}(c) = V_{Y|x} - 2 c C_{YW|x} + c^2 V_{W|x}`. -/
theorem remProjVarEst_adjPot_eq {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (c : ℝ) :
    remProjVarEst n₁ Z x (adjPot Y₁ W₁ c) (adjPot Y₀ W₀ c) =
      remProjVarEst n₁ Z x Y₁ Y₀ -
        2 * c * remProjCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) +
        c ^ 2 * remProjVarEst n₁ Z x (wReal W₁) (wReal W₀) := by
  have hsym (z : Bool) : (armCovX Z x z).IsSymm := by
    ext a b; simp only [Matrix.transpose_apply, armCovX_apply, armCov_comm]
  simp only [remProjVarEst_def, remProjCovEst_def]
  rw [dq_adjPot, armCovQX_adjPot Z Y₁, armCovQX_adjPot Z Y₀, quadForm_inv_adjPot (hsym true),
    quadForm_inv_adjPot (hsym false), quadForm_inv_adjPot (covMatrixX_isSymm x)]; ring

/-- Ratio identity `remR2Ratio ... t = V_{A|x}(t) / V_A^{ReM}(t)`. -/
theorem remR2Ratio_eq_div {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (t : ℝ) :
    remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t = remProjVarEst n₁ Z x (adjPot Y₁ W₁ t) (adjPot Y₀ W₀ t) /
      remVarEst n₁ Z x (adjPot Y₁ W₁ t) (adjPot Y₀ W₀ t) := by
  rw [remR2Ratio_def, remProjVarEst_adjPot_eq, remVarEst_adjPot_eq]

private lemma obsValue_adjPot {ι : Type*} (Z : ι → Bool) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (c : ℝ) : obsValue Z (adjPot Y₁ W₁ c) (adjPot Y₀ W₀ c) =
      obsValue Z Y₁ Y₀ - c • obsValue Z (wReal W₁) (wReal W₀) := by
  ext i; by_cases hZ : Z i <;> simp [hZ]

/-- Regression-adjusted estimator identity `τ̂_{A|x}(c) = τ̂_{Y|x} - c τ̂_{W|x}`. -/
theorem regEst_adjPot_eq {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (c : ℝ) :
    regEst Z x (obsValue Z (adjPot Y₁ W₁ c) (adjPot Y₀ W₀ c)) =
      regEst Z x (obsValue Z Y₁ Y₀) - c * regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) := by
  rw [regEst_def, regEst_def, regEst_def, obsValue_adjPot, sub_eq_add_neg, ← neg_smul,
    multipleOlsEstimate_add, multipleOlsEstimate_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Quadratic expansion `V_A^†(c) = V_Y^† - 2 c C_{YW}^† + c^2 V_W^†`. -/
theorem regVarEst_adjPot_eq {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (c : ℝ) :
    regVarEst m Z x (obsValue Z (adjPot Y₁ W₁ c) (adjPot Y₀ W₀ c)) =
      regVarEst m Z x (obsValue Z Y₁ Y₀) -
        2 * c * regCovEst m Z x (obsValue Z Y₁ Y₀) (obsValue Z (wReal W₁) (wReal W₀)) +
        c ^ 2 * regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀)) := by
  rw [regVarEst_def, regVarEst_def, regVarEst_def, regCovEst_def, obsValue_adjPot,
    hcCovMatrix_sub_smul]; simp

/-- Nonnegativity of `regVarEst`. -/
theorem regVarEst_nonneg {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q : ι → ℝ) : 0 ≤ regVarEst m Z x q := by
  rw [regVarEst_def]; exact hcCovMatrix_diag_nonneg m (interactionDesign Z x) q (Sum.inl 1)

/-- Cauchy-Schwarz inequality `(C_{QR}^†)^2 ≤ V_Q^† V_R^†`. -/
theorem sq_regCovEst_le {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q r : ι → ℝ) :
    regCovEst m Z x q r ^ 2 ≤ regVarEst m Z x q * regVarEst m Z x r := by
  rw [regCovEst_def, regVarEst_def, regVarEst_def]
  exact sq_hcCrossCovMatrix_diag_le m (interactionDesign Z x) q r (Sum.inl 1)

/-- Positive semidefiniteness of the HC covariance matrix for `interactionDesign`. -/
theorem regCovMatrix_psd {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q : ι → ℝ) :
    (hcCovMatrix m (interactionDesign Z x) q).PosSemidef :=
  posSemidef_hcCovMatrix m (interactionDesign Z x) q

end LateAndVarianceIdentities

/-! ### 2. Fieller Interval Geometry, Length Comparison, and First-Stage Helpers -/
section FiellerAndFirstStage

/-- Nonnegativity of `vY - 2 t cYW + t^2 vW` when `0 ≤ vY`, `0 ≤ vW`, `cYW^2 ≤ vY * vW`. -/
theorem quadForm_nonneg {vY cYW vW : ℝ} (hY : 0 ≤ vY) (hW : 0 ≤ vW) (hc : cYW ^ 2 ≤ vY * vW)
    (t : ℝ) : 0 ≤ vY - 2 * t * cYW + t ^ 2 * vW := by
  rcases eq_or_lt_of_le hW with rfl | hWpos
  · have hc0 : cYW = 0 := by nlinarith [sq_nonneg cYW]
    simp [hc0, hY]
  · refine nonneg_of_mul_nonneg_right ?_ hWpos
    rw [show vW * (vY - 2 * t * cYW + t ^ 2 * vW) = (t * vW - cYW) ^ 2 + (vY * vW - cYW ^ 2) by
      ring]
    exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr hc)

/-- Whenever `τ̂_W ≠ 0` and the quadratic covariance condition holds, `τ̂_Y / τ̂_W ∈ farSet`. -/
theorem tauHatWald_mem_farSet {τHatY τHatW vY cYW vW zStar : ℝ} (hY : 0 ≤ vY) (hW : 0 ≤ vW)
    (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0) :
    τHatY / τHatW ∈ farSet τHatY τHatW vY cYW vW zStar := by
  rw [mem_farSet, div_mul_cancel₀ _ hτW, sub_self, sq, zero_mul]
  exact mul_nonneg (sq_nonneg _) (quadForm_nonneg hY hW hc _)

private lemma fieller_cross_eq {vY vW zStar τWald cYW : ℝ} (hW : 0 ≤ vW) (hc : cYW ^ 2 ≤ vY * vW)
    (τHatW : ℝ) : (zStar ^ 2 / τHatW ^ 2) * (τWald * vW - cYW) ^ 2 =
      ((zStar ^ 2 * vW / τHatW ^ 2) / vW) * (τWald * vW - cYW) ^ 2 := by
  rcases eq_or_lt_of_le hW with rfl | hWpos
  · have hc0 : cYW = 0 := by nlinarith [sq_nonneg cYW]
    simp [hc0]
  · field_simp

/-- Fieller interval midpoint `(τ̂_Wald - g C_YW / (τ̂_W^2 vW)) / (1 - g)` when `g < 1`. -/
def fiellerMid (τHatY τHatW cYW vW zStar : ℝ) : ℝ :=
  (τHatY / τHatW - zStar ^ 2 * cYW / τHatW ^ 2) / (1 - zStar ^ 2 * vW / τHatW ^ 2)

lemma fiellerMid_def (τHatY τHatW cYW vW zStar : ℝ) :
    fiellerMid τHatY τHatW cYW vW zStar =
      (τHatY / τHatW - zStar ^ 2 * cYW / τHatW ^ 2) / (1 - zStar ^ 2 * vW / τHatW ^ 2) := by rfl

/-- Fieller interval half-width (radius) when `g = zStar^2 vW / τHatW^2 < 1`. -/
def fiellerRad (τHatY τHatW vY cYW vW zStar : ℝ) : ℝ :=
  let τWald := τHatY / τHatW; let g := zStar ^ 2 * vW / τHatW ^ 2
  let vAHat := vY - 2 * τWald * cYW + τWald ^ 2 * vW
  let disc := (1 - g) * vAHat + (g / vW) * (τWald * vW - cYW) ^ 2
  zStar / (|τHatW| * (1 - g)) * √disc

lemma fiellerRad_def (τHatY τHatW vY cYW vW zStar : ℝ) :
    fiellerRad τHatY τHatW vY cYW vW zStar =
      zStar / (|τHatW| * (1 - zStar ^ 2 * vW / τHatW ^ 2)) *
        √((1 - zStar ^ 2 * vW / τHatW ^ 2) *
            (vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW) +
          (zStar ^ 2 * vW / τHatW ^ 2 / vW) * ((τHatY / τHatW) * vW - cYW) ^ 2) := by rfl

/-- Nonnegativity of `fiellerRad` when `0 ≤ zStar` and `zStar ^ 2 * vW / τHatW ^ 2 < 1`. -/
theorem fiellerRad_nonneg {τHatY τHatW vY cYW vW zStar : ℝ} (hz : 0 ≤ zStar)
    (hg : zStar ^ 2 * vW / τHatW ^ 2 < 1) :
    0 ≤ fiellerRad τHatY τHatW vY cYW vW zStar := by
  rw [fiellerRad_def]
  exact mul_nonneg (div_nonneg hz (mul_nonneg (abs_nonneg _) (sub_pos.mpr hg).le))
    (Real.sqrt_nonneg _)

/-- When `g < 1`, `farSet` equals `Icc (mid - rad) (mid + rad)` with the Fieller endpoints. -/
theorem farSet_eq_Icc_of_lt_one {τHatY τHatW vY cYW vW zStar : ℝ} (hY : 0 ≤ vY) (hW : 0 ≤ vW)
    (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0) (hz : 0 ≤ zStar)
    (hg : zStar ^ 2 * vW / τHatW ^ 2 < 1) :
    farSet τHatY τHatW vY cYW vW zStar =
      Icc (fiellerMid τHatY τHatW cYW vW zStar - fiellerRad τHatY τHatW vY cYW vW zStar)
        (fiellerMid τHatY τHatW cYW vW zStar + fiellerRad τHatY τHatW vY cYW vW zStar) := by
  set τWald := τHatY / τHatW; set g := zStar ^ 2 * vW / τHatW ^ 2
  set vAHat := vY - 2 * τWald * cYW + τWald ^ 2 * vW
  set disc := (1 - g) * vAHat + (g / vW) * (τWald * vW - cYW) ^ 2
  set mid := fiellerMid τHatY τHatW cYW vW zStar
  set rad := fiellerRad τHatY τHatW vY cYW vW zStar
  have hg1 : 0 < 1 - g := sub_pos.mpr hg
  have hdisc_eq : disc = (1 - g) * vAHat + (zStar ^ 2 / τHatW ^ 2) * (τWald * vW - cYW) ^ 2 := by
    dsimp only [disc, g]; rw [fieller_cross_eq hW hc]
  have hdisc0 : 0 ≤ disc := by
    rw [hdisc_eq]
    exact add_nonneg (mul_nonneg hg1.le (quadForm_nonneg hY hW hc τWald)) (by positivity)
  have hrad0 : 0 ≤ rad := fiellerRad_nonneg hz hg
  ext t; rw [mem_farSet, Set.mem_Icc]
  have hmul : 0 < (1 - g) / τHatW ^ 2 := div_pos hg1 (sq_pos_iff.mpr hτW)
  have halg : ((1 - g) / τHatW ^ 2) *
      ((τHatY - t * τHatW) ^ 2 - zStar ^ 2 * (vY - 2 * t * cYW + t ^ 2 * vW)) =
      ((1 - g) * t - (τWald - zStar ^ 2 * cYW / τHatW ^ 2)) ^ 2 -
        (zStar ^ 2 / τHatW ^ 2) * disc := by
    rw [hdisc_eq]; dsimp only [τWald, g, vAHat]; field_simp; ring
  have hsub_ne : τHatW ^ 2 - zStar ^ 2 * vW ≠ 0 := by
    have := mul_pos hg1 (sq_pos_iff.mpr hτW)
    dsimp only [g] at this; field_simp at this; linarith
  rw [← sub_nonpos, ← mul_le_mul_iff_right₀ hmul, mul_zero, halg, sub_nonpos,
    show ((1 - g) * t - (τWald - zStar ^ 2 * cYW / τHatW ^ 2)) ^ 2 = (1 - g) ^ 2 * (t - mid) ^ 2 by
      dsimp only [mid, g, τWald]; rw [fiellerMid_def]; field_simp [hsub_ne],
    show (zStar ^ 2 / τHatW ^ 2) * disc = (1 - g) ^ 2 * rad ^ 2 by
      dsimp only [rad]; rw [fiellerRad_def, mul_pow, div_pow, Real.sq_sqrt hdisc0, mul_pow, sq_abs]
      dsimp only [g]; field_simp [hsub_ne],
    mul_le_mul_iff_right₀ (sq_pos_of_pos hg1), sq_le_sq, abs_of_nonneg hrad0, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Specialization of `farSet_eq_Icc_of_lt_one` when `vW = 0`: Wald interval. -/
theorem farSet_eq_Icc_of_vW_eq_zero {τHatY τHatW vY cYW zStar : ℝ} (hY : 0 ≤ vY)
    (hc : cYW ^ 2 ≤ vY * 0) (hτW : τHatW ≠ 0) (hz : 0 ≤ zStar) :
    farSet τHatY τHatW vY cYW 0 zStar =
      Icc (τHatY / τHatW - zStar * √vY / |τHatW|) (τHatY / τHatW + zStar * √vY / |τHatW|) := by
  have h := farSet_eq_Icc_of_lt_one (τHatY := τHatY) hY le_rfl hc hτW hz (by simp)
  have hc0 : cYW = 0 := by nlinarith [sq_nonneg cYW]
  convert h using 2 <;> simp [fiellerMid_def, fiellerRad_def, hc0] <;> ring

private lemma fieller_rad_lower {τHatW vY cYW vW zStar τWald vAHat : ℝ} (hW : 0 ≤ vW)
    (hc : cYW ^ 2 ≤ vY * vW) (hz : 0 ≤ zStar) (hg1 : 0 < 1 - zStar ^ 2 * vW / τHatW ^ 2) :
    let g := zStar ^ 2 * vW / τHatW ^ 2
    let disc := (1 - g) * vAHat + (g / vW) * (τWald * vW - cYW) ^ 2
    zStar * √vAHat / (|τHatW| * √(1 - g)) ≤ zStar / (|τHatW| * (1 - g)) * √disc := by
  intro g disc
  have hge : (1 - g) * vAHat ≤ disc := by
    dsimp only [disc, g]; rw [← fieller_cross_eq hW hc]
    exact le_add_of_nonneg_right (by positivity)
  have hsqrt : √(1 - g) * √vAHat ≤ √disc := by
    rw [← Real.sqrt_mul hg1.le]; exact Real.sqrt_le_sqrt hge
  rw [show zStar * √vAHat / (|τHatW| * √(1 - g)) =
      zStar / (|τHatW| * (1 - g)) * (√(1 - g) * √vAHat) by
    rw [← mul_div_mul_right _ _ (Real.sqrt_pos.mpr hg1).ne', mul_assoc |τHatW|,
      Real.mul_self_sqrt hg1.le]; ring]
  exact mul_le_mul_of_nonneg_left hsqrt (div_nonneg hz (mul_nonneg (abs_nonneg _) hg1.le))

private lemma fieller_wald_le {τHatW vY cYW vW zHat zStar τWald vAHat : ℝ} (hW : 0 ≤ vW)
    (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0) (hzStar : 0 < zStar) (hzHat : zHat ≤ zStar)
    (hg1 : 0 < 1 - zStar ^ 2 * vW / τHatW ^ 2) :
    let g := zStar ^ 2 * vW / τHatW ^ 2
    let disc := (1 - g) * vAHat + (g / vW) * (τWald * vW - cYW) ^ 2
    2 * zHat * √vAHat / |τHatW| ≤ 2 * (zStar / (|τHatW| * (1 - g)) * √disc) := by
  intro g disc
  have hτabs : 0 < |τHatW| := abs_pos.mpr hτW
  have hsqrt1 : √(1 - g) ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (by dsimp only [g]; positivity))
  have h1 : 2 * zHat * √vAHat / |τHatW| ≤ 2 * zStar * √vAHat / |τHatW| :=
    div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg vAHat]) hτabs.le
  have h2 : 2 * zStar * √vAHat / |τHatW| ≤ 2 * (zStar * √vAHat / (|τHatW| * √(1 - g))) := by
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_pos hτabs (Real.sqrt_pos.mpr hg1)) (mul_le_of_le_one_right hτabs.le hsqrt1)
  linarith [fieller_rad_lower (τWald := τWald) (vAHat := vAHat) hW hc hzStar.le hg1]

private lemma fieller_strict_of_vA_pos {τHatW vY cYW vW zHat zStar τWald vAHat : ℝ} (hW : 0 ≤ vW)
    (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0) (hzStar : 0 < zStar) (hzHat : zHat ≤ zStar)
    (hglt : zStar ^ 2 * vW / τHatW ^ 2 < 1) (hvApos : 0 < vAHat) (hb : 0 < vW ∨ zHat < zStar) :
    let g := zStar ^ 2 * vW / τHatW ^ 2
    let disc := (1 - g) * vAHat + (g / vW) * (τWald * vW - cYW) ^ 2
    2 * zHat * √vAHat / |τHatW| < 2 * (zStar / (|τHatW| * (1 - g)) * √disc) := by
  intro g disc
  have hg1 : 0 < 1 - g := sub_pos.mpr hglt; have hτabs : 0 < |τHatW| := abs_pos.mpr hτW
  have hrad := fieller_rad_lower (τWald := τWald) (vAHat := vAHat) hW hc hzStar.le hg1
  have hnum : 0 < 2 * zStar * √vAHat := by positivity [Real.sqrt_pos.mpr hvApos]
  rcases hb with hWpos | hzlt
  · have hgpos : 0 < g := by dsimp only [g]; positivity
    have h1 : 2 * zHat * √vAHat / |τHatW| ≤ 2 * zStar * √vAHat / |τHatW| :=
      div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_pos.mpr hvApos]) hτabs.le
    have h2 : 2 * zStar * √vAHat / |τHatW| < 2 * (zStar * √vAHat / (|τHatW| * √(1 - g))) := by
      rw [← mul_div_assoc, ← mul_assoc]
      exact div_lt_div_of_pos_left hnum (mul_pos hτabs (Real.sqrt_pos.mpr hg1))
        (mul_lt_of_lt_one_right hτabs ((Real.sqrt_lt' one_pos).mpr (by linarith)))
    linarith
  · have h1 : 2 * zHat * √vAHat / |τHatW| < 2 * zStar * √vAHat / |τHatW| :=
      div_lt_div_of_pos_right (by nlinarith [Real.sqrt_pos.mpr hvApos]) hτabs
    have h2 : 2 * zStar * √vAHat / |τHatW| ≤ 2 * (zStar * √vAHat / (|τHatW| * √(1 - g))) := by
      rw [← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_left hnum.le (mul_pos hτabs (Real.sqrt_pos.mpr hg1))
        (mul_le_of_le_one_right hτabs.le
          (Real.sqrt_le_one.mpr (sub_le_self _ (by dsimp only [g]; positivity))))
    linarith

/-- Unconditional Fieller-vs-Wald length inequality (`\eqref{length_ineq}`) for `g < 1`. -/
theorem farSet_diam_ge_wald {τHatY τHatW vY cYW vW zHat zStar : ℝ} (hY : 0 ≤ vY) (hW : 0 ≤ vW)
    (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0) (hzStar : 0 < zStar) (hzHat : zHat ≤ zStar)
    (hg : zStar ^ 2 * vW / τHatW ^ 2 < 1) :
    2 * zHat * √(vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW) / |τHatW| ≤
      2 * fiellerRad τHatY τHatW vY cYW vW zStar := by
  have _ := quadForm_nonneg hY hW hc (τHatY / τHatW)
  rw [fiellerRad_def]
  exact fieller_wald_le hW hc hτW hzStar hzHat (sub_pos.mpr hg)

/-- Exact equivalence for strict Fieller-vs-Wald diameter inequality when `g < 1`. -/
theorem farSet_diam_gt_wald_iff {τHatY τHatW vY cYW vW zHat zStar : ℝ} (hY : 0 ≤ vY) (hW : 0 ≤ vW)
    (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0) (hzStar : 0 < zStar) (hzHat : zHat ≤ zStar)
    (hg : zStar ^ 2 * vW / τHatW ^ 2 < 1) :
    2 * zHat * √(vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW) / |τHatW| <
        2 * fiellerRad τHatY τHatW vY cYW vW zStar ↔
      (0 < vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW ∧
        (0 < vW ∨ zHat < zStar)) ∨ (τHatY / τHatW) * vW ≠ cYW := by
  set τWald := τHatY / τHatW; set g := zStar ^ 2 * vW / τHatW ^ 2
  set vAHat := vY - 2 * τWald * cYW + τWald ^ 2 * vW
  set disc := (1 - g) * vAHat + (g / vW) * (τWald * vW - cYW) ^ 2
  have hvA : 0 ≤ vAHat := quadForm_nonneg hY hW hc τWald
  have hg1 : 0 < 1 - g := sub_pos.mpr hg
  have hdisc_eq : disc = (1 - g) * vAHat + (zStar ^ 2 / τHatW ^ 2) * (τWald * vW - cYW) ^ 2 := by
    dsimp only [disc, g]; rw [fieller_cross_eq hW hc]
  rw [fiellerRad_def]
  set rad := zStar / (|τHatW| * (1 - g)) * √disc
  change 2 * zHat * √vAHat / |τHatW| < 2 * rad ↔ _
  constructor
  · intro hlt; by_contra hnot; push Not at hnot; rcases hnot with ⟨hnot1, hcol⟩
    rcases eq_or_lt_of_le hvA with hvA0 | hvApos
    · have h0 : disc = 0 := by rw [hdisc_eq, hcol, ← hvA0]; simp
      have h1 : 2 * zHat * √vAHat / |τHatW| = 0 := by rw [← hvA0, Real.sqrt_zero]; simp
      dsimp only [rad] at hlt; rw [h0, Real.sqrt_zero, mul_zero, h1] at hlt; linarith
    · have ⟨hW0, hzEq⟩ := hnot1 hvApos
      have hg0 : g = 0 := by dsimp only [g]; rw [le_antisymm hW0 hW]; simp
      have hr : rad = zStar * √vAHat / |τHatW| := by
        dsimp only [rad]; rw [hg0, show disc = vAHat by rw [hdisc_eq, hg0, hcol]; simp]; ring
      rw [hr, le_antisymm hzHat hzEq] at hlt; ring_nf at hlt; exact lt_irrefl _ hlt
  · rintro (⟨hvApos, hb⟩ | hne)
    · exact fieller_strict_of_vA_pos hW hc hτW hzStar hzHat hg hvApos hb
    · rcases eq_or_lt_of_le hvA with hvA0 | hvApos
      · have hdp : 0 < disc := by
          rw [hdisc_eq, ← hvA0]; positivity [sq_pos_iff.mpr (sub_ne_zero.mpr hne)]
        have hrp : 0 < rad :=
          mul_pos (div_pos hzStar (mul_pos (abs_pos.mpr hτW) hg1)) (Real.sqrt_pos.mpr hdp)
        have h1 : 2 * zHat * √vAHat / |τHatW| = 0 := by rw [← hvA0, Real.sqrt_zero]; simp
        linarith
      · refine fieller_strict_of_vA_pos hW hc hτW hzStar hzHat hg hvApos (Or.inl (lt_of_le_of_ne hW
          fun hW0 ↦ hne ?_))
        have hc0 : cYW = 0 := by nlinarith [sq_nonneg cYW, hW0, hc]
        simp [← hW0, hc0]

/-- Strict Fieller-vs-Wald diameter inequality when `0 < vAHat` and `(0 < vW ∨ zHat < zStar)`. -/
theorem farSet_diam_gt_wald {τHatY τHatW vY cYW vW zHat zStar : ℝ} (hY : 0 ≤ vY) (hW : 0 ≤ vW)
    (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0) (hzStar : 0 < zStar) (hzHat : zHat ≤ zStar)
    (hg : zStar ^ 2 * vW / τHatW ^ 2 < 1)
    (hvA : 0 < vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW)
    (hstrict : 0 < vW ∨ zHat < zStar) :
    2 * zHat * √(vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW) / |τHatW| <
      2 * fiellerRad τHatY τHatW vY cYW vW zStar :=
  (farSet_diam_gt_wald_iff hY hW hc hτW hzStar hzHat hg).mpr (Or.inl ⟨hvA, hstrict⟩)


/-- When `1 ≤ g` and `τ̂_W ≠ 0`, `farSet` is unbounded (`¬ Bornology.IsBounded`). -/
theorem not_isBounded_farSet_of_one_le {τHatY τHatW vY cYW vW zStar : ℝ} (hY : 0 ≤ vY)
    (hW : 0 ≤ vW) (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0) (hg : 1 ≤ zStar ^ 2 * vW / τHatW ^ 2) :
    ¬ Bornology.IsBounded (farSet τHatY τHatW vY cYW vW zStar) := by
  intro hbdd; obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
  have hbound : ∀ t ∈ farSet τHatY τHatW vY cYW vW zStar, |t| ≤ R := fun t ht ↦ by
    simpa [Real.dist_eq] using hR ht
  have hlead : τHatW ^ 2 - zStar ^ 2 * vW ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_right hg (sq_nonneg τHatW)
    rw [div_mul_cancel₀ _ (sq_pos_iff.mpr hτW).ne', one_mul] at h1; linarith
  let b := -2 * (τHatY * τHatW - zStar ^ 2 * cYW); let c0 := τHatY ^ 2 - zStar ^ 2 * vY
  have hpoly : ∀ t : ℝ, t ∈ farSet τHatY τHatW vY cYW vW zStar ↔
      (τHatW ^ 2 - zStar ^ 2 * vW) * t ^ 2 + b * t + c0 ≤ 0 := fun t ↦ by
    rw [mem_farSet]; dsimp only [b, c0]; constructor <;> intro h <;> linarith
  rcases eq_or_lt_of_le hlead with hlead0 | hleadlt
  · rcases eq_or_ne b 0 with hb0 | hbne
    · have hc0 : c0 ≤ 0 := by
        have hm := (hpoly _).mp (tauHatWald_mem_farSet hY hW hc hτW)
        rw [hlead0, hb0] at hm; linarith
      have hall : R + 1 ∈ farSet τHatY τHatW vY cYW vW zStar := by rw [hpoly, hlead0, hb0]; linarith
      linarith [hbound _ hall, le_abs_self (R + 1)]
    · let t := -(b⁻¹) * (|b| * (max (0 : ℝ) R + 1) + |c0|)
      have hmul : b * t = -(|b| * (max (0 : ℝ) R + 1) + |c0|) := by
        dsimp only [t]; rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hbne, one_mul]
      have hmem : t ∈ farSet τHatY τHatW vY cYW vW zStar := by
        rw [hpoly, hlead0, zero_mul, zero_add, hmul]
        nlinarith [abs_nonneg b, le_max_left (0 : ℝ) R, le_abs_self c0]
      have hpos : 0 ≤ |b| * (max (0 : ℝ) R + 1) + |c0| := by
        nlinarith [abs_nonneg b, le_max_left (0 : ℝ) R, abs_nonneg c0]
      have htabs : max (0 : ℝ) R + 1 ≤ |t| := by
        dsimp only [t]; rw [abs_mul, abs_neg, abs_inv, abs_of_nonneg hpos, mul_add,
          ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hbne), one_mul]
        linarith [mul_nonneg (inv_nonneg.mpr (abs_nonneg b)) (abs_nonneg c0)]
      linarith [hbound t hmem, le_max_right (0 : ℝ) R]
  · let a0 := zStar ^ 2 * vW - τHatW ^ 2; have ha0 : 0 < a0 := by linarith
    let t := max 1 (max (R + 1) ((|b| + |c0| + 1) / a0))
    have ht1 : 1 ≤ t := le_max_left _ _
    have htR : R + 1 ≤ t := (le_max_left (R + 1) _).trans (le_max_right 1 _)
    have hat : |b| + |c0| + 1 ≤ a0 * t := by
      linarith [(div_le_iff₀ ha0).mp
        ((le_max_right (R + 1) ((|b| + |c0| + 1) / a0)).trans (le_max_right 1 _))]
    have hmem : t ∈ farSet τHatY τHatW vY cYW vW zStar := by
      rw [hpoly]
      have hb : b * t ≤ |b| * t := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
      have hc1 : c0 ≤ |c0| * t := (le_abs_self c0).trans (le_mul_of_one_le_right (abs_nonneg _) ht1)
      nlinarith
    linarith [hbound t hmem, le_abs_self t]

/-- For `γ ∈ (0, 1 / 2]`, the upper standard normal quantile satisfies `0 ≤ z_γ`. -/
theorem stdNormalUpperQuantile_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    0 ≤ stdNormalUpperQuantile γ := by
  rw [stdNormalUpperQuantile_apply, ← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile.monotoneOn ⟨by norm_num, by norm_num⟩
    ⟨by linarith, by linarith⟩ (by linarith)

private lemma cdf_truncGaussianMixLaw_zero {K : ℕ} {a ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : cdf (truncGaussianMixLaw K a ρ) 0 = 1 / 2 := by
  have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
  have := nullSingletonClass_truncGaussianMixLaw hK ha hρ
  have := isNegInvariant_truncGaussianMixLaw K a ρ
  have h := Measure.cdf_map_abs_of_isNegInvariant (truncGaussianMixLaw K a ρ) le_rfl
  rw [Measure.cdf_map _ _ (by fun_prop), show (|·|) ⁻¹' Iic (0 : ℝ) = {0} by ext x; simp,
    Measure.real_def, measure_singleton, ENNReal.toReal_zero] at h; linarith

/-- For `0 < K`, `0 < a`, `α ∈ (0, 1]`, `ρ ∈ [0, 1]`, `0 ≤ truncGaussianMixQuantile K a α ρ`. -/
theorem truncGaussianMixQuantile_nonneg {K : ℕ} {a α ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    0 ≤ truncGaussianMixQuantile K a α ρ := by
  rcases lt_or_eq_of_le hα1 with hαlt | rfl
  · exact (truncGaussianMixQuantile_pos hK ha hα0 hαlt hρ).le
  · rw [truncGaussianMixQuantile_def, show (1 - (1 : ℝ) / 2) = 1 / 2 by norm_num,
      Measure.quantile_def]
    have hlt : ∀ q < (0 : ℝ), cdf (truncGaussianMixLaw K a ρ) q < 1 / 2 := fun q hq ↦ by
      rw [← cdf_truncGaussianMixLaw_zero hK ha hρ]
      rcases lt_or_eq_of_le hρ.2 with hρlt | hρ1
      · exact strictMono_cdf_truncGaussianMixLaw_of_lt_one hK ha hρlt hq
      · rw [hρ1, truncGaussianMixLaw_one]
        let q' := max q (-(√a) / 2)
        have hq'0 : q' < 0 := max_lt hq (by linarith [Real.sqrt_pos.mpr ha])
        have hq'_mem : q' ∈ Icc (-√a) (√a) :=
          ⟨le_trans (by linarith [Real.sqrt_nonneg a]) (le_max_right _ _),
            hq'0.le.trans (Real.sqrt_nonneg a)⟩
        exact (monotone_cdf _ (le_max_left _ _)).trans_lt (strictMonoOn_cdf_truncNormCoordLaw hK ha
          hq'_mem ⟨neg_nonpos.mpr (Real.sqrt_nonneg a), Real.sqrt_nonneg a⟩ hq'0)
    exact le_csInf ⟨0, (cdf_truncGaussianMixLaw_zero hK ha hρ).ge⟩ fun x hx ↦ by
      by_contra hlt0; exact (hlt x (not_le.mp hlt0)).not_ge hx

private lemma pos_of_div_sqrt_pos {a p s z : ℝ} (hz : 0 ≤ z) (hp : 0 < p)
    (h : z < (a - p) / √s) : p < a ∧ 0 < a := by
  have h1 : 0 < (a - p) / √s := hz.trans_lt h
  have hgt : p < a := by
    by_contra hle
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hle)) (Real.sqrt_nonneg s)]
  exact ⟨hgt, hp.trans hgt⟩

/-- If `creTestStat > z_γ` with `γ ∈ (0, 1/2]` and `0 < pPlus`, then `τ̂_W > pPlus > 0`. -/
theorem diffInMeans_wReal_pos_of_creTestStat_gt {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool)
    (W₁ W₀ : ι → Bool) {pPlus γ : ℝ} (hp : 0 < pPlus) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hT : stdNormalUpperQuantile γ < creTestStat n₁ Z W₁ W₀ pPlus) :
    pPlus < fpDiffInMeans Z (wReal W₁) (wReal W₀) ∧ 0 < fpDiffInMeans Z (wReal W₁) (wReal W₀) := by
  rw [creTestStat_def] at hT
  exact pos_of_div_sqrt_pos (stdNormalUpperQuantile_nonneg hγ0 hγ1) hp hT

/-- If `remTestStat > λ_γ(R_W^2)` with `0 < K`, `0 < a`, `γ ∈ (0, 1/2]`, `0 < pPlus`, then
`τ̂_W > pPlus > 0`. -/
theorem diffInMeans_wReal_pos_of_remTestStat_gt {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) {a pPlus γ : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hp : 0 < pPlus) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hT : truncGaussianMixQuantile K a (2 * γ) (remR2W n₁ Z x W₁ W₀) <
      remTestStat n₁ Z x W₁ W₀ pPlus) :
    pPlus < fpDiffInMeans Z (wReal W₁) (wReal W₀) ∧ 0 < fpDiffInMeans Z (wReal W₁) (wReal W₀) := by
  have hrho : remR2W n₁ Z x W₁ W₀ ∈ Icc (0 : ℝ) 1 := by
    rw [remR2W_def]; exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  rw [remTestStat_def] at hT
  exact pos_of_div_sqrt_pos (truncGaussianMixQuantile_nonneg hK ha (by linarith) (by linarith) hrho)
    hp hT

/-- If `regTestStat > z_γ` with `γ ∈ (0, 1/2]` and `0 < pPlus`, then `τ̂_{W|x} > pPlus > 0`. -/
theorem regEst_wReal_pos_of_regTestStat_gt {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) {pPlus γ : ℝ} (hp : 0 < pPlus)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (hT : stdNormalUpperQuantile γ < regTestStat m Z x W₁ W₀ pPlus) :
    pPlus < regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) ∧
      0 < regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) := by
  rw [regTestStat_def] at hT
  exact pos_of_div_sqrt_pos (stdNormalUpperQuantile_nonneg hγ0 hγ1) hp hT

/-- Cleared-denominator CRE first-stage equivalence when `0 < V_W`. -/
theorem creTwoStage_cond_iff_testStat_gt {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool)
    (W₁ W₀ : ι → Bool) {pPlus γ : ℝ} (hv : 0 < creVarEst n₁ Z (wReal W₁) (wReal W₀)) :
    pPlus + stdNormalUpperQuantile γ * √(creVarEst n₁ Z (wReal W₁) (wReal W₀)) <
        fpDiffInMeans Z (wReal W₁) (wReal W₀) ↔
      stdNormalUpperQuantile γ < creTestStat n₁ Z W₁ W₀ pPlus := by
  rw [creTestStat_def, lt_div_iff₀ (Real.sqrt_pos.mpr hv)]
  constructor <;> intro h <;> linarith

/-- Cleared-denominator ReM first-stage equivalence when `0 < V_W^{ReM}`. -/
theorem remTwoStage_cond_iff_testStat_gt {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) {a pPlus γ : ℝ}
    (hv : 0 < remVarEst n₁ Z x (wReal W₁) (wReal W₀)) :
    pPlus + truncGaussianMixQuantile K a (2 * γ) (remR2W n₁ Z x W₁ W₀) *
          √(max 0 (remVarEst n₁ Z x (wReal W₁) (wReal W₀))) <
        fpDiffInMeans Z (wReal W₁) (wReal W₀) ↔
      truncGaussianMixQuantile K a (2 * γ) (remR2W n₁ Z x W₁ W₀) <
        remTestStat n₁ Z x W₁ W₀ pPlus := by
  rw [remTestStat_def, lt_div_iff₀ (Real.sqrt_pos.mpr (lt_max_of_lt_right hv))]
  constructor <;> intro h <;> linarith

/-- Cleared-denominator regression-adjusted first-stage equivalence when `0 < V_W^†`. -/
theorem regTwoStage_cond_iff_testStat_gt {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ι → Bool) {pPlus γ : ℝ}
    (hv : 0 < regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀))) :
    pPlus + stdNormalUpperQuantile γ *
          √(regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀))) <
        regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) ↔
      stdNormalUpperQuantile γ < regTestStat m Z x W₁ W₀ pPlus := by
  rw [regTestStat_def, lt_div_iff₀ (Real.sqrt_pos.mpr hv)]
  constructor <;> intro h <;> linarith

/-- From `p + q * √v < a` with `0 < p` and `0 ≤ q`, conclude `p < a` and `0 < a`. -/
theorem pos_of_add_mul_sqrt_lt {p q v a : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (h : p + q * √v < a) :
    p < a ∧ 0 < a := by
  have h1 : 0 ≤ q * √v := mul_nonneg hq (Real.sqrt_nonneg v)
  exact ⟨by linarith, by linarith⟩

/-- Symmetry of the upper standard normal quantile: `|z_γ| = z_{min γ (1 - γ)}` on `(0, 1)`. -/
theorem abs_stdNormalUpperQuantile_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    |stdNormalUpperQuantile γ| = stdNormalUpperQuantile (min γ (1 - γ)) := by
  rcases le_or_gt γ (1 / 2) with hγ | hγ
  · rw [min_eq_left (by linarith), abs_of_nonneg (stdNormalUpperQuantile_nonneg hγ0 hγ)]
  · rw [min_eq_right (by linarith), stdNormalUpperQuantile_apply, stdNormalUpperQuantile_apply,
      sub_sub_cancel, stdNormalQuantile_one_sub hγ0 hγ1, abs_neg,
      abs_of_nonneg (by simpa [stdNormalUpperQuantile_apply, sub_sub_cancel] using
        stdNormalUpperQuantile_nonneg (sub_pos.mpr hγ1) (by linarith))]

private lemma cdf_neg_eq_one_sub_of_isNegInvariant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] [NullSingletonClass μ] (x : ℝ) : cdf μ (-x) = 1 - cdf μ x := by
  have h1 : cdf μ (-x) = μ.real (Set.Iic (-x)) := cdf_eq_real μ (-x)
  have h2 : μ.real (Set.Iic (-x)) = μ.real (Set.Ici x) := by
    conv_lhs => rw [← Measure.map_neg_eq_self μ, Measure.real_def,
      Measure.map_apply measurable_neg measurableSet_Iic,
      show Neg.neg ⁻¹' Set.Iic (-x) = Set.Ici x by ext y; simp]
    rfl
  have hdisj : Disjoint (Set.Ici x) (Set.Iio x) :=
    Set.disjoint_left.mpr fun _ (hy1 : x ≤ _) (hy2 : _ < x) ↦ hy1.not_gt hy2
  have hunion : Set.Ici x ∪ Set.Iio x = Set.univ := by ext y; simp
  have h3 : μ.real (Set.Ici x) + μ.real (Set.Iio x) = 1 := by
    rw [← measureReal_union hdisj measurableSet_Iio, hunion]; simp [Measure.real]
  have h4 : μ.real (Set.Iic x) = μ.real (Set.Iio x) := by
    rw [show Set.Iic x = Set.Iio x ∪ {x} by ext y; exact le_iff_lt_or_eq,
      measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
        (measurableSet_singleton x)]
    simp [Measure.real]
  have h5 : cdf μ x = μ.real (Set.Iic x) := cdf_eq_real μ x
  linarith

/-- Symmetry of one-sided `truncGaussianMixQuantile` under `γ ↦ 1 - γ` for `γ ∈ (0, 1)`. -/
theorem truncGaussianMixQuantile_two_mul_one_sub {K : ℕ} {a γ ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    truncGaussianMixQuantile K a (2 * (1 - γ)) ρ = -truncGaussianMixQuantile K a (2 * γ) ρ := by
  let μ := truncGaussianMixLaw K a ρ
  have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
  have := nullSingletonClass_truncGaussianMixLaw hK ha hρ
  have := isNegInvariant_truncGaussianMixLaw K a ρ
  have hcdf_sym : ∀ u ∈ Ioo (0 : ℝ) 1,
      μ.quantile (1 - u) = -(μ.quantile u) := fun u hu ↦ by
    have hq_u : cdf μ (μ.quantile u) = u := Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2
    have hq_neg : cdf μ (-(μ.quantile u)) = 1 - u := by
      rw [cdf_neg_eq_one_sub_of_isNegInvariant, hq_u]
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff _ (by linarith [hu.2]) (by linarith [hu.1])]
      exact hq_neg.ge
    · by_contra! hlt
      have hq_1mu : cdf μ (μ.quantile (1 - u)) = 1 - u :=
        Measure.cdf_quantile_of_noAtoms μ (sub_pos.mpr hu.2) (sub_lt_self _ hu.1)
      have hmem1 : μ.quantile (1 - u) ∈ cdf μ ⁻¹' Ioo 0 1 := by
        rw [Set.mem_preimage, hq_1mu]; exact ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩
      have hmem2 : -(μ.quantile u) ∈ cdf μ ⁻¹' Ioo 0 1 := by
        rw [Set.mem_preimage, hq_neg]; exact ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩
      have hlt_cdf := strictMonoOn_cdf_truncGaussianMixLaw hK ha hρ hmem1 hmem2 hlt
      linarith
  have hres := hcdf_sym (1 - γ) ⟨sub_pos.mpr hγ1, sub_lt_self _ hγ0⟩
  rw [sub_sub_cancel] at hres
  rw [truncGaussianMixQuantile_def, truncGaussianMixQuantile_def,
    show 1 - 2 * (1 - γ) / 2 = γ by ring, show 1 - 2 * γ / 2 = 1 - γ by ring]
  linarith

/-- Uniform absolute bound `|λ_γ(ρ)| ≤ z_{min γ (1 - γ)}` for `γ ∈ (0, 1)` and `ρ ∈ [0, 1]`. -/
theorem abs_truncGaussianMixQuantile_two_mul_le {K : ℕ} {a γ ρ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    |truncGaussianMixQuantile K a (2 * γ) ρ| ≤ stdNormalUpperQuantile (min γ (1 - γ)) := by
  rcases le_or_gt γ (1 / 2) with hγ | hγ
  · rw [min_eq_left (by linarith),
      abs_of_nonneg (truncGaussianMixQuantile_nonneg hK ha (by linarith) (by linarith) hρ)]
    rcases lt_or_eq_of_le hγ with hγlt | rfl
    · rw [stdNormalUpperQuantile_apply]
      convert truncGaussianMixQuantile_le_stdNormal (ρ := ρ) hK ha
        (by linarith : 0 < 2 * γ) (by linarith : 2 * γ < 1) hρ using 2; ring
    · rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, truncGaussianMixQuantile_def,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, stdNormalUpperQuantile_apply,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, stdNormalQuantile_one_half]
      have := isProbabilityMeasure_truncGaussianMixLaw hK ha ρ
      have := nullSingletonClass_truncGaussianMixLaw hK ha hρ
      have h0 : cdf (truncGaussianMixLaw K a ρ) 0 = 1 / 2 := cdf_truncGaussianMixLaw_zero hK ha hρ
      exact (Measure.quantile_le_iff _ (by norm_num) (by norm_num)).mpr h0.ge
  · rw [min_eq_right (by linarith), ← neg_neg (truncGaussianMixQuantile K a (2 * γ) ρ),
      abs_neg, ← truncGaussianMixQuantile_two_mul_one_sub hK ha hγ0 hγ1 hρ,
      abs_of_nonneg (truncGaussianMixQuantile_nonneg hK ha (by linarith) (by linarith) hρ),
      stdNormalUpperQuantile_apply, sub_sub_cancel]
    convert truncGaussianMixQuantile_le_stdNormal (ρ := ρ) hK ha
      (by linarith : 0 < 2 * (1 - γ)) (by linarith : 2 * (1 - γ) < 1) hρ using 2; ring

/-- `Metric.ediam` of a `waldInterval`. -/
theorem ediam_waldInterval (τHat se z : ℝ) :
    Metric.ediam (waldInterval τHat se z) = ENNReal.ofReal (2 * z * se) := by
  rw [waldInterval_def, Real.ediam_Icc]
  congr 1; ring

/-- Unboundedness (`Metric.ediam = ⊤`) of `farSet` when `1 ≤ g` and `τ̂_W ≠ 0`. -/
theorem ediam_farSet_eq_top_of_one_le {τHatY τHatW vY cYW vW zStar : ℝ} (hY : 0 ≤ vY)
    (hW : 0 ≤ vW) (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0)
    (hg : 1 ≤ zStar ^ 2 * vW / τHatW ^ 2) :
    Metric.ediam (farSet τHatY τHatW vY cYW vW zStar) = ⊤ :=
  Metric.ediam_eq_top_iff_unbounded.mpr
    (not_isBounded_farSet_of_one_le hY hW hc hτW hg)

/-- Unboundedness (`Metric.ediam = ⊤`) of `farSet` when `τ̂_W = 0`, `0 < vW`, and `0 < zStar`. -/
theorem ediam_farSet_eq_top_of_tauHatW_zero {τHatY vY cYW vW zStar : ℝ} (hW : 0 < vW)
    (hz : 0 < zStar) :
    Metric.ediam (farSet τHatY 0 vY cYW vW zStar) = ⊤ := by
  refine Metric.ediam_eq_top_iff_unbounded.mpr fun hbdd ↦ ?_
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
  let t : ℝ := max 1 (max (R + 1) ((τHatY ^ 2 / zStar ^ 2 + |vY| + 2 * |cYW| + 1) / vW))
  have ht1 : 1 ≤ t := le_max_left _ _
  have htR : R + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have htW : τHatY ^ 2 / zStar ^ 2 + |vY| + 2 * |cYW| + 1 ≤ t * vW :=
    (div_le_iff₀ hW).mp (le_trans (le_max_right _ _) (le_max_right _ _))
  have hmem : t ∈ farSet τHatY 0 vY cYW vW zStar := by
    rw [mem_farSet, mul_zero, sub_zero, ← div_le_iff₀' (sq_pos_of_pos hz)]
    have h1 : 2 * t * cYW ≤ 2 * t * |cYW| :=
      mul_le_mul_of_nonneg_left (le_abs_self cYW) (by linarith)
    have h2 : |vY| ≤ t * |vY| := le_mul_of_one_le_left (abs_nonneg _) ht1
    have h3 : τHatY ^ 2 / zStar ^ 2 ≤ t * (τHatY ^ 2 / zStar ^ 2) :=
      le_mul_of_one_le_left (by positivity) ht1
    have h4 : t * (τHatY ^ 2 / zStar ^ 2 + |vY| + 2 * |cYW| + 1) ≤ t ^ 2 * vW := by
      nlinarith [mul_le_mul_of_nonneg_left htW (by linarith : 0 ≤ t)]
    linarith [neg_abs_le vY]
  have hbd : |t| ≤ R := by simpa [Real.dist_eq] using hR hmem
  linarith [le_abs_self t]

/-- Extended diameter of `farSet` when `g < 1` and `τ̂_W ≠ 0`. -/
theorem ediam_farSet_of_lt_one {τHatY τHatW vY cYW vW zStar : ℝ} (hY : 0 ≤ vY) (hW : 0 ≤ vW)
    (hc : cYW ^ 2 ≤ vY * vW) (hτW : τHatW ≠ 0) (hz : 0 ≤ zStar)
    (hg : zStar ^ 2 * vW / τHatW ^ 2 < 1) :
    Metric.ediam (farSet τHatY τHatW vY cYW vW zStar) =
      ENNReal.ofReal (2 * fiellerRad τHatY τHatW vY cYW vW zStar) := by
  rw [farSet_eq_Icc_of_lt_one hY hW hc hτW hz hg, Real.ediam_Icc]
  congr 1; ring

/-- Unconditional `Metric.ediam` inequality `ediam waldInterval ≤ ediam farSet` whenever
`0 < vW ∨ τ̂_W ≠ 0` (covering every realization with `pPlus + q * √vW < τ̂_W` for `0 < pPlus`). -/
theorem ediam_waldInterval_le_ediam_farSet {τHatY τHatW vY cYW vW zHat zStar : ℝ} (hY : 0 ≤ vY)
    (hW : 0 ≤ vW) (hc : cYW ^ 2 ≤ vY * vW) (hzStar : 0 < zStar) (hzHat : zHat ≤ zStar)
    (hdeg : 0 < vW ∨ τHatW ≠ 0) :
    Metric.ediam (waldInterval (τHatY / τHatW)
      (√(max 0 (vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW)) / |τHatW|) zHat) ≤
      Metric.ediam (farSet τHatY τHatW vY cYW vW zStar) := by
  have hvA : 0 ≤ vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW :=
    quadForm_nonneg hY hW hc _
  rw [max_eq_right hvA, ediam_waldInterval]
  by_cases hτW : τHatW = 0
  · subst hτW
    have hWpos : 0 < vW := hdeg.resolve_right (not_not.mpr rfl)
    rw [ediam_farSet_eq_top_of_tauHatW_zero hWpos hzStar]; exact le_top
  · rcases lt_or_ge (zStar ^ 2 * vW / τHatW ^ 2) 1 with hg | hg
    · rw [ediam_farSet_of_lt_one hY hW hc hτW hzStar.le hg]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [mul_div_assoc'] using
        farSet_diam_ge_wald hY hW hc hτW hzStar hzHat hg
    · rw [ediam_farSet_eq_top_of_one_le hY hW hc hτW hg]; exact le_top

/-- Exact characterization of strict `Metric.ediam waldInterval < Metric.ediam farSet` when
`0 < vW ∨ τ̂_W ≠ 0`. -/
theorem ediam_waldInterval_lt_ediam_farSet_iff {τHatY τHatW vY cYW vW zHat zStar : ℝ}
    (hY : 0 ≤ vY) (hW : 0 ≤ vW) (hc : cYW ^ 2 ≤ vY * vW) (hzHat0 : 0 ≤ zHat) (hzStar : 0 < zStar)
    (hzHat : zHat ≤ zStar) (hdeg : 0 < vW ∨ τHatW ≠ 0) :
    Metric.ediam (waldInterval (τHatY / τHatW)
        (√(max 0 (vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW)) / |τHatW|) zHat) <
        Metric.ediam (farSet τHatY τHatW vY cYW vW zStar) ↔
      (τHatW = 0 ∧ 0 < vW) ∨
        (τHatW ≠ 0 ∧ 1 ≤ zStar ^ 2 * vW / τHatW ^ 2) ∨
        (τHatW ≠ 0 ∧ zStar ^ 2 * vW / τHatW ^ 2 < 1 ∧
          ((0 < vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW ∧
            (0 < vW ∨ zHat < zStar)) ∨ (τHatY / τHatW) * vW ≠ cYW)) := by
  have hvA : 0 ≤ vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW :=
    quadForm_nonneg hY hW hc _
  rw [max_eq_right hvA, ediam_waldInterval]
  by_cases hτW : τHatW = 0
  · have hWpos : 0 < vW := hdeg.resolve_right (not_not.mpr hτW)
    subst hτW
    rw [ediam_farSet_eq_top_of_tauHatW_zero hWpos hzStar]
    simp [hWpos]
  · rcases lt_or_ge (zStar ^ 2 * vW / τHatW ^ 2) 1 with hg | hg
    · rw [ediam_farSet_of_lt_one hY hW hc hτW hzStar.le hg,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hzHat0)
          (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))),
        show 2 * zHat * (√(vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW) / |τHatW|) =
          2 * zHat * √(vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW) / |τHatW| by
            ring,
        farSet_diam_gt_wald_iff hY hW hc hτW hzStar hzHat hg]
      simp [hτW, hg, hg.not_ge]
    · rw [ediam_farSet_eq_top_of_one_le hY hW hc hτW hg]
      simp [hτW, hg, ENNReal.ofReal_lt_top]

end FiellerAndFirstStage

/-! ### 3. ReM-vs-CRE Variance Ordering and FAR Containment (Section 5.2) -/
section RemVsCreContainment

/-- Quadratic form of `covMatrixX x` equals `fpVar` of `∑ k, u k * x i k`. -/
theorem dotProduct_covMatrixX_mulVec {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) (u : Fin K → ℝ) :
    u ⬝ᵥ (covMatrixX x *ᵥ u) = fpVar (fun i ↦ ∑ k : Fin K, u k * x i k) := by
  have hmean : fpMean (fun i ↦ ∑ k : Fin K, u k * x i k) =
      ∑ k : Fin K, u k * fpMean (fun i ↦ x i k) := by
    simp only [fpMean_def, Finset.sum_div, Finset.mul_sum, mul_div_assoc]; exact Finset.sum_comm
  have hdev : ∀ i : ι, (∑ k : Fin K, u k * x i k) - fpMean (fun j ↦ ∑ k : Fin K, u k * x j k) =
      ∑ k : Fin K, u k * (x i k - fpMean (fun j ↦ x j k)) := fun i ↦ by
    rw [hmean, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  let c := fun (i : ι) (k : Fin K) ↦ x i k - fpMean (fun j ↦ x j k)
  calc u ⬝ᵥ (covMatrixX x *ᵥ u)
      = ∑ a, ∑ b, ∑ i, (u a * c i a) * (u b * c i b) / ((Fintype.card ι : ℝ) - 1) := by
        simp only [dotProduct, Matrix.mulVec, covMatrixX_apply, fpCov_def, Finset.mul_sum,
          Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c]; ring
    _ = ∑ i, ∑ a, ∑ b, (u a * c i a) * (u b * c i b) / ((Fintype.card ι : ℝ) - 1) :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = fpVar (fun i ↦ ∑ k : Fin K, u k * x i k) := by
        rw [fpVar_eq_sum_sq]
        simp_rw [hdev, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]; rfl

/-- The covariate covariance matrix `covMatrixX x` is positive semidefinite. -/
theorem covMatrixX_posSemidef {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) : (covMatrixX x).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (covMatrixX_isSymm x), fun u ↦ ?_⟩
  rw [star_trivial, dotProduct_covMatrixX_mulVec]; exact fpVar_nonneg _

/-- `(covMatrixX x)⁻¹` (including the singular zero case) is positive semidefinite. -/
theorem covMatrixX_inv_posSemidef {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) : (covMatrixX x)⁻¹.PosSemidef := by
  by_cases hunit : IsUnit (covMatrixX x).det
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr (covMatrixX_isSymm x).inv, fun u ↦ ?_⟩
    rw [star_trivial]
    have hmul : (covMatrixX x) *ᵥ ((covMatrixX x)⁻¹ *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hquad := (covMatrixX_posSemidef x).dotProduct_mulVec_nonneg ((covMatrixX x)⁻¹ *ᵥ u)
    rwa [star_trivial, hmul, dotProduct_comm] at hquad
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hunit]; exact Matrix.PosSemidef.zero

/-- ReM variance estimator is at most the CRE variance estimator: `V_Q^{ReM} ≤ V_Q`. -/
theorem remVarEst_le_creVarEst {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ : ι → ℝ) :
    remVarEst n₁ Z x q₁ q₀ ≤ creVarEst n₁ Z q₁ q₀ := by
  rw [remVarEst_def, remCovEst_def, ← creVarEst_def]
  have hpsd := (covMatrixX_inv_posSemidef x).dotProduct_mulVec_nonneg
    (fun k ↦ armCovQX Z q₁ x true k - armCovQX Z q₀ x false k)
  rw [star_trivial] at hpsd; exact sub_le_self _ (div_nonneg hpsd (Nat.cast_nonneg _))

private lemma remR2Star_mem_Icc_aux {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    remR2Star n₁ Z x Y₁ Y₀ W₁ W₀ ∈ Icc (0 : ℝ) 1 := by
  rw [remR2Star_def]
  have hlb : (0 : ℝ) ∈ lowerBounds (Set.range fun s : ℝ ↦
      min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ s))) := by
    rintro _ ⟨s, rfl⟩; exact le_min zero_le_one (le_max_left _ _)
  exact ⟨le_csInf (Set.range_nonempty _) hlb, (csInf_le ⟨0, hlb⟩ ⟨0, rfl⟩).trans (min_le_left _ _)⟩

/-- ReM FAR confidence set containment (Section 5.2, L415): `remFarSet ⊆ creFarSet`. -/
theorem remFarSet_subset_creFarSet {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) {a α : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1) :
    remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α ⊆ creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α := by
  intro t ht
  rw [remFarSet_def, mem_farSet, ← remVarEst_adjPot_eq] at ht
  rw [creFarSet_def, mem_farSet, ← creVarEst_adjPot_eq]
  rcases le_or_gt 0 (remVarEst n₁ Z x (adjPot Y₁ W₁ t) (adjPot Y₀ W₀ t)) with hnonneg | hneg
  · have hrho := remR2Star_mem_Icc_aux n₁ Z x Y₁ Y₀ W₁ W₀
    have hq_pos := truncGaussianMixQuantile_pos hK ha hα0 hα1 hrho
    have hq_le : truncGaussianMixQuantile K a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) ≤
        stdNormalUpperQuantile (α / 2) := by
      rw [stdNormalUpperQuantile_apply]
      exact truncGaussianMixQuantile_le_stdNormal hK ha hα0 hα1 hrho
    exact ht.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq_pos.le hq_le 2) hnonneg).trans
      (mul_le_mul_of_nonneg_left (remVarEst_le_creVarEst n₁ Z x _ _) (sq_nonneg _)))
  · exact (ht.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le)).trans
      (mul_nonneg (sq_nonneg _) (creVarEst_nonneg n₁ Z _ _))

end RemVsCreContainment

/-! ### 4. Proposition S1: Super-population Delta Method (L924–936) -/
section DeltaMethod

/-- Fréchet derivative of `(y, w) ↦ y / w` on `ℝ × ℝ` at `(τY, τW)` when `τW ≠ 0`. -/
theorem hasFDerivAt_div_prod {τY τW : ℝ} (hτW : τW ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 / p.2)
      ((1 / τW) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (τY / τW ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (τY, τW) := by
  have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (τY, τW) :=
    hasFDerivAt_fst
  have hg : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(τW ^ 2)⁻¹)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (τY, τW) :=
    (hasFDerivAt_inv hτW).comp (τY, τW) hasFDerivAt_snd
  convert hf.mul hg using 1
  · ext p; exact div_eq_mul_inv p.1 p.2
  · refine ContinuousLinearMap.ext fun ⟨dy, dw⟩ ↦ ?_
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp; ring

/-- Quadratic-form delta-method variance identity (Proposition S1, L930). -/
theorem deltaMethod_quadForm_eq (τY τW vY cYW vW : ℝ) (hτW : τW ≠ 0) :
    let grad : Fin 2 → ℝ := ![1 / τW, -(τY / τW ^ 2)]
    let cov : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then vY else cYW)
        else (if j = 0 then cYW else vW)
    grad ⬝ᵥ (cov *ᵥ grad) =
      (vY - 2 * (τY / τW) * cYW + (τY / τW) ^ 2 * vW) / τW ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num; field_simp; ring

/-- Square-root delta-method plug-in SE equals CRE Wald CI standard error (Prop. S1). -/
theorem sqrt_deltaMethod_quadForm_eq_creWald_se {ι : Type*} [Fintype ι] (n₁ : ℕ) (Z : ι → Bool)
    (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (hτW : fpDiffInMeans Z (wReal W₁) (wReal W₀) ≠ 0) :
    let τHatY := fpDiffInMeans Z Y₁ Y₀; let τHatW := fpDiffInMeans Z (wReal W₁) (wReal W₀)
    let τHat := tauHatWald Z Y₁ Y₀ W₁ W₀; let vY := creVarEst n₁ Z Y₁ Y₀
    let vW := creVarEst n₁ Z (wReal W₁) (wReal W₀)
    let cYW := creCovEst n₁ Z Y₁ Y₀ (wReal W₁) (wReal W₀)
    let grad : Fin 2 → ℝ := ![1 / τHatW, -(τHatY / τHatW ^ 2)]
    let cov : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then vY else cYW)
        else (if j = 0 then cYW else vW)
    √(grad ⬝ᵥ (cov *ᵥ grad)) = √(max 0 (vY - 2 * τHat * cYW + τHat ^ 2 * vW)) / |τHatW| := by
  intro τHatY τHatW τHat vY vW cYW grad cov
  have hvA : 0 ≤ vY - 2 * τHat * cYW + τHat ^ 2 * vW := by
    rw [← creVarEst_hat_eq]; exact creVarEst_nonneg n₁ Z _ _
  rw [deltaMethod_quadForm_eq τHatY τHatW vY cYW vW hτW, ← tauHatWald_def,
    max_eq_right hvA, Real.sqrt_div hvA, Real.sqrt_sq_eq_abs]

end DeltaMethod

/-! ### 5. Appendix Section S1: Optimization of `remR2Ratio` and `remR2Star` -/
section AppendixSectionS1

/-- `remR2Hat` always lies in `[0, 1]`. -/
theorem remR2Hat_mem_Icc {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀ ∈ Icc (0 : ℝ) 1 := by
  rw [remR2Hat_def]; exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- `remR2Star` always lies in `[0, 1]` and satisfies `remR2Star ≤ remR2Hat`. -/
theorem remR2Star_mem_Icc {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) :
    remR2Star n₁ Z x Y₁ Y₀ W₁ W₀ ∈ Icc (0 : ℝ) 1 ∧
      remR2Star n₁ Z x Y₁ Y₀ W₁ W₀ ≤ remR2Hat n₁ Z x Y₁ Y₀ W₁ W₀ := by
  refine ⟨remR2Star_mem_Icc_aux n₁ Z x Y₁ Y₀ W₁ W₀, ?_⟩
  rw [remR2Star_def, remR2Hat_def]
  have hlb : (0 : ℝ) ∈ lowerBounds (Set.range fun t : ℝ ↦
      min 1 (max 0 (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t))) := by
    rintro _ ⟨t, rfl⟩; exact le_min zero_le_one (le_max_left _ _)
  exact csInf_le ⟨0, hlb⟩ ⟨tauHatWald Z Y₁ Y₀ W₁ W₀, rfl⟩

/-- Under arm-covariance full-rankness, `remProjVarEst ≤ remVarEst`. -/
theorem remProjVarEst_le_remVarEst {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ : ι → ℝ)
    (hc1 : 2 ≤ (armSet Z true).card) (hc0 : 2 ≤ (armSet Z false).card)
    (hd1 : IsUnit (armCovX Z x true).det) (hd0 : IsUnit (armCovX Z x false).det) :
    remProjVarEst n₁ Z x q₁ q₀ ≤ remVarEst n₁ Z x q₁ q₀ := by
  have harm_eq : ∀ z, armCovX Z x z = armCovariateCov Z x z := fun z ↦ by
    ext a b; simp only [armCovX_apply, armCovariateCov_apply, armCov_def, armMeanX_apply,
      olsArmMean_apply, armMean_def, armSet_def, olsArmSet_def]
  have hcross_eq : ∀ q z, armCovQX Z q x z = armCrossCov Z x q z := fun q z ↦ by
    ext k; simp only [armCovQX_apply, armCrossCov_apply, armCov_def, armMeanX_apply,
      olsArmMean_apply, armMean_def, armSet_def, olsArmSet_def]
  have hvar_eq : ∀ q z, armVar Z q z = armOutcomeVar Z q z := fun q z ↦ by
    simp only [armVar_eq_sum_sq, armOutcomeVar_apply, olsArmMean_apply, armMean_def, armSet_def,
      olsArmSet_def]
  have h1 := armCrossCov_dotProduct_cov_inv_le (by simpa [armSet_def, olsArmSet_def] using hc1)
    (by rwa [← harm_eq true]) q₁
  have h0 := armCrossCov_dotProduct_cov_inv_le (by simpa [armSet_def, olsArmSet_def] using hc0)
    (by rwa [← harm_eq false]) q₀
  rw [← hcross_eq q₁ true, ← harm_eq true, ← hvar_eq q₁ true] at h1
  rw [← hcross_eq q₀ false, ← harm_eq false, ← hvar_eq q₀ false] at h0
  rw [remProjVarEst_def, remProjCovEst_def, remVarEst_def, remCovEst_def, creCovEst_def,
    ← armVar_def, ← armVar_def]
  linarith [div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n₁),
    div_le_div_of_nonneg_right h0 (Nat.cast_nonneg (Fintype.card ι - n₁))]

private lemma quadForm_pos_of_strict {vY cYW vW : ℝ} (hW : 0 < vW) (hc : cYW ^ 2 < vY * vW)
    (t : ℝ) : 0 < vY - 2 * t * cYW + t ^ 2 * vW := by
  refine pos_of_mul_pos_right ?_ hW.le
  rw [show vW * (vY - 2 * t * cYW + t ^ 2 * vW) = (t * vW - cYW) ^ 2 + (vY * vW - cYW ^ 2) by ring]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr hc)

/-- Under strict denominator positivity and nonnegative numerator/residual quadratic forms,
`remR2Ratio ... t ∈ [0, 1]` for all `t` and `remR2Star = sInf (Set.range (remR2Ratio ...))`. -/
theorem remR2Ratio_mem_Icc_of {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (hW : 0 < remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hc : remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) ^ 2 <
      remVarEst n₁ Z x Y₁ Y₀ * remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hYx : 0 ≤ remProjVarEst n₁ Z x Y₁ Y₀) (hWx : 0 ≤ remProjVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hcx : remProjCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) ^ 2 ≤
      remProjVarEst n₁ Z x Y₁ Y₀ * remProjVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hYle : remProjVarEst n₁ Z x Y₁ Y₀ ≤ remVarEst n₁ Z x Y₁ Y₀)
    (hWle : remProjVarEst n₁ Z x (wReal W₁) (wReal W₀) ≤ remVarEst n₁ Z x (wReal W₁) (wReal W₀))
    (hcle : (remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) -
      remProjCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀)) ^ 2 ≤
      (remVarEst n₁ Z x Y₁ Y₀ - remProjVarEst n₁ Z x Y₁ Y₀) *
        (remVarEst n₁ Z x (wReal W₁) (wReal W₀) -
          remProjVarEst n₁ Z x (wReal W₁) (wReal W₀))) :
    (∀ t : ℝ, remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t ∈ Icc (0 : ℝ) 1) ∧
      remR2Star n₁ Z x Y₁ Y₀ W₁ W₀ = sInf (Set.range (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀)) := by
  have hmem : ∀ t : ℝ, remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    rw [remR2Ratio_def]
    have hden := quadForm_pos_of_strict hW hc t
    have hnum := quadForm_nonneg hYx hWx hcx t
    have hdiff := quadForm_nonneg (sub_nonneg.mpr hYle) (sub_nonneg.mpr hWle) hcle t
    exact ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr (by linarith)⟩
  refine ⟨hmem, ?_⟩
  rw [remR2Star_def]; congr 1; ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rwa [max_eq_right (hmem t).1, min_eq_right (hmem t).2] at ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by rwa [max_eq_right (hmem t).1, min_eq_right (hmem t).2]⟩⟩

private lemma hasDerivAt_quad (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a - 2 * s * b + s ^ 2 * c) (-2 * b + 2 * t * c) t := by
  have h1 := ((hasDerivAt_const t a).sub (((hasDerivAt_id t).const_mul 2).mul_const b)).add
    ((hasDerivAt_pow 2 t).mul_const c)
  convert h1 using 1
  · ext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

/-- Exact derivative of `remR2Ratio` at any `t` with nonzero denominator (`V_A^{ReM}(t) ≠ 0`). -/
theorem hasDerivAt_remR2Ratio {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) {t : ℝ}
    (hden : remVarEst n₁ Z x Y₁ Y₀ - 2 * t * remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀) +
      t ^ 2 * remVarEst n₁ Z x (wReal W₁) (wReal W₀) ≠ 0) :
    let vYx := remProjVarEst n₁ Z x Y₁ Y₀; let vWx := remProjVarEst n₁ Z x (wReal W₁) (wReal W₀)
    let cYWx := remProjCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀)
    let vY := remVarEst n₁ Z x Y₁ Y₀; let vW := remVarEst n₁ Z x (wReal W₁) (wReal W₀)
    let cYW := remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀)
    let numDeriv := (2 * (cYWx * vW - cYW * vWx)) * t ^ 2 +
      (2 * (vWx * vY - vYx * vW)) * t + (2 * (vYx * cYW - cYWx * vY))
    HasDerivAt (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀)
      (numDeriv / (vY - 2 * t * cYW + t ^ 2 * vW) ^ 2) t := by
  intro vYx vWx cYWx vY vW cYW numDeriv
  have hfun : remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀ =
      fun s ↦ (vYx - 2 * s * cYWx + s ^ 2 * vWx) / (vY - 2 * s * cYW + s ^ 2 * vW) :=
    funext (remR2Ratio_def n₁ Z x Y₁ Y₀ W₁ W₀)
  rw [hfun]
  convert (hasDerivAt_quad vYx cYWx vWx t).div (hasDerivAt_quad vY cYW vW t) hden using 1
  dsimp only [numDeriv]; ring

/-- Non-identically-zero real quadratic has at most `2` roots (Appendix Section S1, L702). -/
theorem ncard_roots_quad_le_two {a b c : ℝ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite ∧
      {t : ℝ | a * t ^ 2 + b * t + c = 0}.ncard ≤ 2 := by
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0
    · subst hb; have hc : c ≠ 0 := by tauto
      have hset : {t : ℝ | 0 * t ^ 2 + 0 * t + c = 0} = ∅ := by ext t; simp [hc]
      rw [hset]; simp
    · have hsub : {t : ℝ | 0 * t ^ 2 + b * t + c = 0} ⊆ {-c / b} := fun t ht ↦ by
        simp only [Set.mem_ofPred_eq, zero_mul, zero_add, Set.mem_singleton_iff] at ht ⊢
        rw [eq_div_iff hb]; linarith
      exact ⟨(Set.finite_singleton _).subset hsub,
        (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)⟩
  · let d := b ^ 2 / 4 - a * c
    have hsub : {t : ℝ | a * t ^ 2 + b * t + c = 0} ⊆
        {((-b / 2 + √d) / a), ((-b / 2 - √d) / a)} := fun t ht ↦ by
      simp only [Set.mem_ofPred_eq] at ht
      have hsq : (a * t + b / 2) ^ 2 = d := by dsimp only [d]; linear_combination a * ht
      have hsq2 : (a * t + b / 2) ^ 2 = (√d) ^ 2 := by rw [hsq, Real.sq_sqrt (hsq ▸ sq_nonneg _)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
      · left; rw [eq_div_iff ha]; linarith
      · right; rw [eq_div_iff ha]; linarith
    have hfin : ({((-b / 2 + √d) / a), ((-b / 2 - √d) / a)} : Set ℝ).Finite :=
      (Set.finite_singleton _).insert _
    exact ⟨hfin.subset hsub,
      (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_insert_le _ _).trans (by simp))⟩

/-- Asymptotic limit `lim_{t → ±∞} remR2Ratio ... t = V_{W|x} / V_W^{ReM}` when `V_W^{ReM} ≠ 0`. -/
theorem tendsto_remR2Ratio_cocompact {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (hW : remVarEst n₁ Z x (wReal W₁) (wReal W₀) ≠ 0) :
    Tendsto (remR2Ratio n₁ Z x Y₁ Y₀ W₁ W₀) (cocompact ℝ)
      (𝓝 (remProjVarEst n₁ Z x (wReal W₁) (wReal W₀) /
        remVarEst n₁ Z x (wReal W₁) (wReal W₀))) := by
  let vYx := remProjVarEst n₁ Z x Y₁ Y₀; let vWx := remProjVarEst n₁ Z x (wReal W₁) (wReal W₀)
  let cYWx := remProjCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀)
  let vY := remVarEst n₁ Z x Y₁ Y₀; let vW := remVarEst n₁ Z x (wReal W₁) (wReal W₀)
  let cYW := remCovEst n₁ Z x Y₁ Y₀ (wReal W₁) (wReal W₀)
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (cocompact ℝ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Function.comp_def, norm_inv] using
        tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℝ)))
  have hinv2 : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
    simpa [inv_pow, sq] using hinv.mul hinv
  have hlim (a b c : ℝ) : Tendsto (fun t : ℝ ↦ a * (t ^ 2)⁻¹ - 2 * b * t⁻¹ + c)
      (cocompact ℝ) (𝓝 c) := by
    simpa using ((tendsto_const_nhds.mul hinv2).sub
      (tendsto_const_nhds.mul hinv)).add tendsto_const_nhds
  have hne0 : ∀ᶠ t : ℝ in cocompact ℝ, t ≠ 0 := isCompact_singleton.compl_mem_cocompact
  refine ((hlim vYx cYWx vWx).div (hlim vY cYW vW) hW).congr' (hne0.mono fun t ht ↦ ?_)
  rw [remR2Ratio_def]
  change (vYx * (t ^ 2)⁻¹ - 2 * cYWx * t⁻¹ + vWx) / (vY * (t ^ 2)⁻¹ - 2 * cYW * t⁻¹ + vW) =
    (vYx - 2 * t * cYWx + t ^ 2 * vWx) / (vY - 2 * t * cYW + t ^ 2 * vW)
  field_simp

end AppendixSectionS1

end Papers.arxiv_2409_13300
end
end
