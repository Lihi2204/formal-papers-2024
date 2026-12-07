module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v2),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.RidgePrecision
public import Papers.arxiv_2401_08622.GaussMarkov
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import PaperLib.Statistics.LinearModel.StudentTCritical
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2401_08622.ConcentrationInequalities
public import TauCeti.Probability.Distributions.NoncentralT.Basic
public import TauCeti.Probability.Distributions.StudentT.ChiSquared

import PaperLib.Statistics.LinearModel.GaussianProjection
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Simple Linear Regression Estimation, Gauss--Markov BLUE, and Normal `t`-Inference

Formalization of Chapter "Statistical Modelling", Section "Simple Univariate Linear Model"
(OLS/MoM/MLE/Ridge estimation, `R^2` Pythagorean decomposition, Gauss--Markov BLUE optimality,
normal-error `Gaussian`/`ChiSquared`/`StudentT`/`NoncentralT` sampling theory, and the `n = 18`
assignment-vs-exam dataset) under standard Lean axioms.

Includes counterexamples and errata for source discrepancies:
- `n = 18` normal-equation RHS typo (`8195` vs `81195`) and intercept typo (`10.75` vs
  `198480 / 18503 ≈ 10.7269`).
- `n = 18` upper confidence-bound critical-value typo (`2.210` vs `2.120`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2401_08622

/-! ### 5. SULM OLS, MoM, Gaussian MLE, Ridge MAP, and the `n = 18` Dataset -/

section SULMEstimation

section GeneralSULM
variable {ι : Type*} [Fintype ι]

private lemma sum_centerVec_mul_centerVec (x y : ι → ℝ) :
    ∑ i : ι, centerVec x i * centerVec y i =
      (∑ i : ι, x i * y i) - (Fintype.card ι : ℝ) * sampleMean x * sampleMean y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsx : ∑ i : ι, x i = (Fintype.card ι : ℝ) * sampleMean x := by
      rw [sampleMean_apply, mul_div_cancel₀ _ hcard]
    have hsy : ∑ i : ι, y i = (Fintype.card ι : ℝ) * sampleMean y := by
      rw [sampleMean_apply, mul_div_cancel₀ _ hcard]
    simp_rw [centerVec_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsx, hsy]
    ring

/-- Exact formula $\det(X^{\mathsf{T}} X) = |\iota|^2 \mathrm{Var}_n(x)$ for `X = [1, x]`. -/
theorem gramDetTwo_one_eq (x : ι → ℝ) :
    gramDetTwo (fun _ ↦ 1) x = (Fintype.card ι : ℝ) ^ 2 * sampleVariance x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ i : ι, x i = (Fintype.card ι : ℝ) * sampleMean x := by
      rw [sampleMean_apply, mul_div_cancel₀ _ hcard]
    rw [gramDetTwo_def, sampleVariance_eq_sub_sq]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul, hsum]
    field_simp [hcard]

/-- The two-column Gram determinant of `[1, x]` is positive iff `0 < sampleVariance x`. -/
theorem gramDetTwo_one_pos_iff (x : ι → ℝ) :
    0 < gramDetTwo (fun _ ↦ 1) x ↔ 0 < sampleVariance x := by
  rw [gramDetTwo_one_eq]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact mul_pos_iff_of_pos_left (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2)

/-- Under `0 < sampleVariance x`, `(multipleOlsEstimate [1, x] y) 0 = olsIntercept x y`. -/
theorem multipleOlsEstimate_one_zero_eq_olsIntercept {x : ι → ℝ} (hx : 0 < sampleVariance x)
    (y : ι → ℝ) :
    multipleOlsEstimate (designMatrixTwo (fun _ ↦ 1) x) y 0 = olsIntercept x y := by
  have hdet : 0 < gramDetTwo (fun _ ↦ 1) x := (gramDetTwo_one_pos_iff x).mpr hx
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsx : ∑ i : ι, x i = (Fintype.card ι : ℝ) * sampleMean x := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hcard]
  have hsy : ∑ i : ι, y i = (Fintype.card ι : ℝ) * sampleMean y := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hcard]
  have hsxx : ∑ i : ι, centerVec x i ^ 2 = (Fintype.card ι : ℝ) * sampleVariance x := by
    simp_rw [centerVec_apply]; rw [sum_sq_sub_sampleMean, sampleVariance_eq_sub_sq]
    field_simp [hcard]
  rw [multipleOlsEstimate_designMatrixTwo_zero hdet y, olsTwoEstimate₁_def, gramDetTwo_one_eq,
    olsIntercept_def, olsSlope_eq_sum_centerVec_div, hsxx, sum_centerVec_mul_centerVec]
  simp only [one_mul, hsx, hsy]
  have hxx : ∑ i : ι, x i ^ 2 =
      (Fintype.card ι : ℝ) * sampleVariance x + (Fintype.card ι : ℝ) * sampleMean x ^ 2 := by
    rw [sampleVariance_eq_sub_sq]; field_simp [hcard]; ring
  rw [hxx]; field_simp [hcard, hx.ne']; ring

/-- Under `0 < sampleVariance x`, `(multipleOlsEstimate [1, x] y) 1 = olsSlope x y`. -/
theorem multipleOlsEstimate_one_one_eq_olsSlope {x : ι → ℝ} (hx : 0 < sampleVariance x)
    (y : ι → ℝ) :
    multipleOlsEstimate (designMatrixTwo (fun _ ↦ 1) x) y 1 = olsSlope x y := by
  have hdet : 0 < gramDetTwo (fun _ ↦ 1) x := (gramDetTwo_one_pos_iff x).mpr hx
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsx : ∑ i : ι, x i = (Fintype.card ι : ℝ) * sampleMean x := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hcard]
  have hsy : ∑ i : ι, y i = (Fintype.card ι : ℝ) * sampleMean y := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hcard]
  have hsxx : ∑ i : ι, centerVec x i ^ 2 = (Fintype.card ι : ℝ) * sampleVariance x := by
    simp_rw [centerVec_apply]; rw [sum_sq_sub_sampleMean, sampleVariance_eq_sub_sq]
    field_simp [hcard]
  rw [multipleOlsEstimate_designMatrixTwo_one hdet y, olsTwoEstimate₂_def, gramDetTwo_one_eq,
    olsSlope_eq_sum_centerVec_div, hsxx, sum_centerVec_mul_centerVec]
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsx, hsy]
  field_simp [hcard, hx.ne']

/-- Combined multivariate and simple OLS optimality for design matrix `[1, x]`. -/
theorem sulm_ols_global_optimality {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ)
    (β : Fin 2 → ℝ) :
    (IsMinOn (olsObjective (designMatrixTwo (fun _ ↦ 1) x) y) Set.univ β ↔
        β = ![olsIntercept x y, olsSlope x y]) ∧
      (olsRSS x y ≤ olsObjective (designMatrixTwo (fun _ ↦ 1) x) y β) := by
  have hunit : IsUnit (gramMatrix (designMatrixTwo (fun _ ↦ 1) x)).det := by
    rw [det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]
    exact ((gramDetTwo_one_pos_iff x).mpr hx).ne'
  have hest : multipleOlsEstimate (designMatrixTwo (fun _ ↦ 1) x) y =
      ![olsIntercept x y, olsSlope x y] := by
    ext j; fin_cases j
    · exact multipleOlsEstimate_one_zero_eq_olsIntercept hx y
    · exact multipleOlsEstimate_one_one_eq_olsSlope hx y
  refine ⟨?_, ?_⟩
  · rw [isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit y β, hest]
  · simpa [olsObjective_apply, designMatrixTwo_mulVec] using
      olsRSS_le_sum_sq_affine hx y (β 0) (β 1)

/-- Method of Moments equivalence: matching the first two sample moments characterizes
`(olsIntercept x y, olsSlope x y)` whenever `0 < sampleVariance x`. -/
theorem sulm_mom_iff_ols {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) (a b : ℝ) :
    (sampleMean y = a + b * sampleMean x ∧
        (∑ i : ι, x i * y i) / (Fintype.card ι : ℝ) =
          a * sampleMean x + b * ((∑ i : ι, x i ^ 2) / (Fintype.card ι : ℝ))) ↔
      a = olsIntercept x y ∧ b = olsSlope x y := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcov : sampleCovariance x y =
      (∑ i : ι, x i * y i) / (Fintype.card ι : ℝ) - sampleMean x * sampleMean y := by
    rw [sampleCovariance_eq_sum_centerVec, sum_centerVec_mul_centerVec]; field_simp [hcard]
  constructor
  · rintro ⟨h1, h2⟩
    have hcov_eq : sampleCovariance x y = b * sampleVariance x := by
      rw [hcov, sampleVariance_eq_sub_sq, h1, h2]; field_simp [hcard]; ring
    have hb : b = olsSlope x y := by rw [olsSlope_def, hcov_eq, mul_div_cancel_right₀ _ hx.ne']
    exact ⟨by rw [olsIntercept_def, ← hb]; linarith, hb⟩
  · rintro ⟨rfl, rfl⟩
    have hb : olsSlope x y * sampleVariance x = sampleCovariance x y := by
      rw [olsSlope_def, div_mul_cancel₀ _ hx.ne']
    rw [sampleVariance_eq_sub_sq, hcov] at hb
    refine ⟨by rw [olsIntercept_def]; ring, ?_⟩
    rw [olsIntercept_def]; field_simp [hcard] at hb ⊢; linarith

/-- Gaussian SULM log-likelihood $\ell(\theta_0, \theta_1, \sigma^2)$. -/
noncomputable def gaussianSULMLogLik (x y : ι → ℝ) (θ₀ θ₁ σSq : ℝ) : ℝ :=
  -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * σSq) -
    (∑ i : ι, (y i - (θ₀ + θ₁ * x i)) ^ 2) / (2 * σSq)

/-- Definitional unfolding of `gaussianSULMLogLik`. -/
theorem gaussianSULMLogLik_def : (gaussianSULMLogLik : (ι → ℝ) → (ι → ℝ) → ℝ → ℝ → ℝ → ℝ) =
    fun x y θ₀ θ₁ σSq ↦ -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * σSq) -
      (∑ i : ι, (y i - (θ₀ + θ₁ * x i)) ^ 2) / (2 * σSq) := by rfl

/-- Pointwise evaluation of `gaussianSULMLogLik`. -/
@[simp, grind =]
theorem gaussianSULMLogLik_apply (x y : ι → ℝ) (θ₀ θ₁ σSq : ℝ) :
    gaussianSULMLogLik x y θ₀ θ₁ σSq =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * σSq) -
        (∑ i : ι, (y i - (θ₀ + θ₁ * x i)) ^ 2) / (2 * σSq) := by rfl

/-- For any fixed variance $\sigma^2 > 0$, OLS uniquely maximizes the Gaussian SULM log-likelihood.
-/
theorem gaussianSULMLogLik_max_fixed_sigma {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) (θ₀ θ₁ : ℝ) :
    gaussianSULMLogLik x y θ₀ θ₁ σSq ≤
        gaussianSULMLogLik x y (olsIntercept x y) (olsSlope x y) σSq ∧
      (gaussianSULMLogLik x y θ₀ θ₁ σSq =
          gaussianSULMLogLik x y (olsIntercept x y) (olsSlope x y) σSq ↔
        θ₀ = olsIntercept x y ∧ θ₁ = olsSlope x y) := by
  have h2σ : 0 < 2 * σSq := by linarith
  have hfit : ∑ i : ι, (y i - (olsIntercept x y + olsSlope x y * x i)) ^ 2 = olsRSS x y := by
    simp [olsRSS_def, olsResidual_apply, olsFitted_apply, olsPredict_apply]
  rw [gaussianSULMLogLik_apply, gaussianSULMLogLik_apply, hfit]
  refine ⟨?_, ?_⟩
  · linarith [div_le_div_of_nonneg_right (olsRSS_le_sum_sq_affine hx y θ₀ θ₁) h2σ.le]
  · rw [sub_right_inj, div_eq_div_iff h2σ.ne' h2σ.ne', mul_right_cancel_iff_of_pos h2σ, eq_comm]
    exact olsRSS_eq_sum_sq_affine_iff hx y θ₀ θ₁

/-- Joint Gaussian MLE optimality over $(\theta_0, \theta_1, \sigma^2)$ when
$0 < \mathrm{RSS}(x, y)$. -/
theorem gaussianSULMLogLik_joint_max {x : ι → ℝ} (hx : 0 < sampleVariance x) {y : ι → ℝ}
    (hrss : 0 < olsRSS x y) {σSq : ℝ} (hσ : 0 < σSq) (θ₀ θ₁ : ℝ) :
    gaussianSULMLogLik x y θ₀ θ₁ σSq ≤
      gaussianSULMLogLik x y (olsIntercept x y) (olsSlope x y) (olsRSS x y / Fintype.card ι) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set σHat : ℝ := olsRSS x y / Fintype.card ι
  have hσHat : 0 < σHat := div_pos hrss hn
  refine (gaussianSULMLogLik_max_fixed_sigma hx y hσ θ₀ θ₁).1.trans ?_
  have hfit : ∑ i : ι, (y i - (olsIntercept x y + olsSlope x y * x i)) ^ 2 = olsRSS x y := by
    simp [olsRSS_def, olsResidual_apply, olsFitted_apply, olsPredict_apply]
  rw [gaussianSULMLogLik_apply, gaussianSULMLogLik_apply, hfit]
  have hlog : Real.log (σHat / σSq) ≤ σHat / σSq - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hσHat hσ)
  have hlog2 : Real.log (2 * Real.pi * σHat) - Real.log (2 * Real.pi * σSq) =
      Real.log (σHat / σSq) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero, hσ.ne']
  have hdiff : olsRSS x y / (2 * σSq) - olsRSS x y / (2 * σHat) =
      (Fintype.card ι : ℝ) / 2 * (σHat / σSq - 1) := by
    dsimp [σHat]; field_simp [hn.ne', hσ.ne', hrss.ne']
  nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ (Fintype.card ι : ℝ) / 2)]

/-- Ridge / isotropic Gaussian-prior MAP optimality for SULM via `RidgePrecision`. -/
theorem sulm_ridge_map_min_iff (x y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) (β : Fin 2 → ℝ) :
    let X := designMatrixTwo (fun _ ↦ 1) x
    let ψ : Fin 2 → ℝ := fun _ ↦ lam
    olsObjective X y (ridgeMean X ψ y) + lam * (ridgeMean X ψ y 0 ^ 2 + ridgeMean X ψ y 1 ^ 2) ≤
        olsObjective X y β + lam * (β 0 ^ 2 + β 1 ^ 2) ∧
      (IsMinOn (fun b ↦ olsObjective X y b + lam * (b 0 ^ 2 + b 1 ^ 2)) Set.univ β ↔
        β = ridgeMean X ψ y) := by
  intro X ψ
  have hψ : ∀ j, 0 < ψ j := fun _ ↦ hlam
  have hobj : ∀ b : Fin 2 → ℝ, olsObjective X y b + lam * (b 0 ^ 2 + b 1 ^ 2) =
      (b - ridgeMean X ψ y) ⬝ᵥ (ridgePrecision X ψ *ᵥ (b - ridgeMean X ψ y)) +
        ridgeRss X ψ y := fun b ↦ by
    have hcomp := ridge_completion_of_square X hψ y b
    have h1 : (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) = olsObjective X y b := by
      simp [olsObjective_apply, dotProduct, sq]
    have h2 : b ⬝ᵥ (Matrix.diagonal ψ *ᵥ b) = lam * (b 0 ^ 2 + b 1 ^ 2) := by
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, ψ]; ring
    linarith
  have hpd := posDef_ridgePrecision X hψ
  have hnn : ∀ b : Fin 2 → ℝ,
      0 ≤ (b - ridgeMean X ψ y) ⬝ᵥ (ridgePrecision X ψ *ᵥ (b - ridgeMean X ψ y)) := fun b ↦ by
    simpa using hpd.posSemidef.dotProduct_mulVec_nonneg (b - ridgeMean X ψ y)
  refine ⟨?_, ⟨fun hmin ↦ ?_, fun hβ b _ ↦ ?_⟩⟩
  · rw [hobj, hobj, sub_self, Matrix.mulVec_zero, zero_dotProduct, zero_add]
    linarith [hnn β]
  · have hle : olsObjective X y β + lam * (β 0 ^ 2 + β 1 ^ 2) ≤
        olsObjective X y (ridgeMean X ψ y) +
          lam * (ridgeMean X ψ y 0 ^ 2 + ridgeMean X ψ y 1 ^ 2) := hmin (Set.mem_univ _)
    rw [hobj, hobj, sub_self, Matrix.mulVec_zero, zero_dotProduct, zero_add] at hle
    by_contra hne
    have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial] at hpos
    linarith
  · subst hβ
    change olsObjective X y (ridgeMean X ψ y) +
        lam * (ridgeMean X ψ y 0 ^ 2 + ridgeMean X ψ y 1 ^ 2) ≤
      olsObjective X y b + lam * (b 0 ^ 2 + b 1 ^ 2)
    rw [hobj, hobj, sub_self, Matrix.mulVec_zero, zero_dotProduct, zero_add]
    linarith [hnn b]

end GeneralSULM

section ExamDataset

/-- Homework scores $x \in \mathbb{R}^{18}$ from Table `tab:pesulm-01` (`statmod.tex:258`). -/
def sulmExamX : Fin 18 → ℝ :=
  ![96, 77, 0, 0, 78, 64, 89, 47, 90, 93, 18, 86, 0, 30, 59, 77, 74, 67]

/-- Definitional unfolding of `sulmExamX`. -/
theorem sulmExamX_def : sulmExamX =
    ![96, 77, 0, 0, 78, 64, 89, 47, 90, 93, 18, 86, 0, 30, 59, 77, 74, 67] := by rfl

/-- End-term exam scores $y \in \mathbb{R}^{18}$ from Table `tab:pesulm-01` (`statmod.tex:260`). -/
def sulmExamY : Fin 18 → ℝ :=
  ![95, 80, 0, 0, 79, 77, 72, 66, 98, 90, 0, 95, 35, 50, 72, 55, 75, 66]

/-- Definitional unfolding of `sulmExamY`. -/
theorem sulmExamY_def : sulmExamY =
    ![95, 80, 0, 0, 79, 77, 72, 66, 98, 90, 0, 95, 35, 50, 72, 55, 75, 66] := by rfl

/-- Exact sample sums, Gram determinant, positive variance, and OLS estimates for the `n = 18`
assignment-vs-exam dataset. -/
theorem sulmExam_sums_and_ols :
    (∑ i, sulmExamX i = 1045) ∧ (∑ i, sulmExamY i = 1105) ∧
      (∑ i, sulmExamX i ^ 2 = 80199) ∧ (∑ i, sulmExamX i * sulmExamY i = 81195) ∧
      (∑ i, sulmExamY i ^ 2 = 85779) ∧ gramDetTwo (fun _ ↦ 1) sulmExamX = 351557 ∧
      0 < sampleVariance sulmExamX ∧
      olsIntercept sulmExamX sulmExamY = 198480 / 18503 ∧
      olsSlope sulmExamX sulmExamY = 306785 / 351557 ∧
      olsIntercept sulmExamX sulmExamY ∈ Ioo (10.726 : ℝ) 10.727 ∧
      olsSlope sulmExamX sulmExamY ∈ Ioo (0.8726 : ℝ) 0.8727 := by
  have hx1 : ∑ i, sulmExamX i = 1045 := by
    simp [Fin.sum_univ_succ, sulmExamX_def]; norm_num
  have hy1 : ∑ i, sulmExamY i = 1105 := by
    simp [Fin.sum_univ_succ, sulmExamY_def]; norm_num
  have hxx : ∑ i, sulmExamX i ^ 2 = 80199 := by
    simp [Fin.sum_univ_succ, sulmExamX_def]; norm_num
  have hxy : ∑ i, sulmExamX i * sulmExamY i = 81195 := by
    simp [Fin.sum_univ_succ, sulmExamX_def, sulmExamY_def]; norm_num
  have hyy : ∑ i, sulmExamY i ^ 2 = 85779 := by
    simp [Fin.sum_univ_succ, sulmExamY_def]; norm_num
  have hdet : gramDetTwo (fun _ ↦ 1) sulmExamX = 351557 := by
    rw [gramDetTwo_def]
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      hx1, hxx]
    norm_num
  have hvar_eq : sampleVariance sulmExamX = 351557 / 324 := by
    have h := gramDetTwo_one_eq sulmExamX
    rw [hdet, Fintype.card_fin] at h; norm_num at h; linarith
  have hvar : 0 < sampleVariance sulmExamX := by rw [hvar_eq]; norm_num
  have hmx : sampleMean sulmExamX = 1045 / 18 := by
    rw [sampleMean_apply, hx1, Fintype.card_fin]; norm_num
  have hmy : sampleMean sulmExamY = 1105 / 18 := by
    rw [sampleMean_apply, hy1, Fintype.card_fin]; norm_num
  have hcxy : sampleCovariance sulmExamX sulmExamY = 306785 / 324 := by
    rw [sampleCovariance_eq_sum_centerVec, sum_centerVec_mul_centerVec, Fintype.card_fin,
      hxy, hmx, hmy]
    norm_num
  have hb1 : olsSlope sulmExamX sulmExamY = 306785 / 351557 := by
    rw [olsSlope_def, hcxy, hvar_eq]; norm_num
  have hb0 : olsIntercept sulmExamX sulmExamY = 198480 / 18503 := by
    rw [olsIntercept_def, hb1, hmx, hmy]; norm_num
  refine ⟨hx1, hy1, hxx, hxy, hyy, hdet, hvar, hb0, hb1, ?_, ?_⟩
  · rw [hb0, mem_Ioo]; constructor <;> norm_num
  · rw [hb1, mem_Ioo]; constructor <;> norm_num

/-- Erratum (`statmod.tex:335`): the printed $(X^{\mathsf{T}} y)_1 = 8195$ is a typo for $81195$. -/
theorem sulmExam_transpose_mulVec_erratum :
    ((designMatrixTwo (fun _ ↦ 1) sulmExamX)ᵀ *ᵥ sulmExamY) 1 = 81195 ∧
      ((designMatrixTwo (fun _ ↦ 1) sulmExamX)ᵀ *ᵥ sulmExamY) 1 ≠ 8195 := by
  have h : ((designMatrixTwo (fun _ ↦ 1) sulmExamX)ᵀ *ᵥ sulmExamY) 1 = 81195 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, designMatrixTwo_apply_one]
    exact sulmExam_sums_and_ols.2.2.2.1
  exact ⟨h, by rw [h]; norm_num⟩

/-- Erratum (`statmod.tex:345`): the printed intercept $\hat{\theta}_0 = 10.75$ disagrees with the
exact value $198480 / 18503 < 10.727 < 10.75$. -/
theorem sulmExam_intercept_erratum :
    olsIntercept sulmExamX sulmExamY = 198480 / 18503 ∧
      olsIntercept sulmExamX sulmExamY < (10.727 : ℝ) ∧
      olsIntercept sulmExamX sulmExamY ≠ 10.75 := by
  obtain ⟨_, _, _, _, _, _, _, hb0, _, hmem, _⟩ := sulmExam_sums_and_ols
  exact ⟨hb0, hmem.2, by linarith [hmem.2]⟩

end ExamDataset

end SULMEstimation

/-! ### 6. Goodness of Fit, Gauss--Markov BLUE, Exact `t`-Sampling, and `n = 18` Test -/

section InferenceAndSampling

section R2AndGaussMarkov

variable {ι : Type*} [Fintype ι]

/-- Goodness-of-fit $R^2$ Pythagorean decomposition, deviance ratio, and $R^2 = r^2$. -/
theorem sulm_r2_pythagorean {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) :
    olsTSS y = (∑ i : ι, (olsFitted x y i - sampleMean y) ^ 2) + olsRSS x y ∧
      olsR2 x y = (∑ i : ι, (olsFitted x y i - sampleMean y) ^ 2) / olsTSS y ∧
      olsR2 x y = empiricalCorrelation x y ^ 2 ∧ 0 ≤ olsR2 x y ∧ olsR2 x y ≤ 1 := by
  have hpyth := olsTSS_eq_sum_sq_fitted_add_olsRSS hx y
  have htss : 0 < olsTSS y := (olsTSS_pos_iff_sampleVariance_pos y).mpr hy
  have hr2 : olsR2 x y = (∑ i : ι, (olsFitted x y i - sampleMean y) ^ 2) / olsTSS y := by
    rw [olsR2_def, show olsRSS x y = olsTSS y - ∑ i, (olsFitted x y i - sampleMean y) ^ 2 by
      linarith, sub_div, div_self htss.ne']
    ring
  exact ⟨hpyth, hr2, olsR2_eq_sq_empiricalCorrelation hx hy, olsR2_nonneg hx y, olsR2_le_one x y⟩

/-- Gauss--Markov BLUE/BAUE optimality for SULM OLS under `IsGaussMarkovError P u σSq 1`. -/
theorem sulm_gauss_markov_blue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → ℝ} (hx : 0 < sampleVariance x)
    {u : Ω → ι → ℝ} {σSq : ℝ} (hGM : IsGaussMarkovError P u σSq 1) (hσ : 0 ≤ σSq)
    {L : Matrix (Fin 2) ι ℝ} {l : Fin 2 → ℝ}
    (hunb : ∀ β' : Fin 2 → ℝ, estimatorMean P
      (fun ω ↦ L *ᵥ (designMatrixTwo (fun _ ↦ 1) x *ᵥ β' + u ω) + l) = β')
    (β : Fin 2 → ℝ) :
    let X := designMatrixTwo (fun _ ↦ 1) x
    estimatorMean P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) = β ∧
      estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) = σSq • (gramMatrix X)⁻¹ ∧
      estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ β + u ω)) ≤
        estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ β + u ω) + l) := by
  intro X
  have hinj : Function.Injective X.mulVec := by
    rw [← isUnit_det_gramMatrix_iff_injective, det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]
    exact ((gramDetTwo_one_pos_iff x).mpr hx).ne'
  have hblue := aitken_gauss_markov_blue hGM hσ Matrix.PosDef.one hinj hunb β
  have hmean := estimatorMean_glsEstimate hGM Matrix.PosDef.one hinj β
  have hcov := estimatorCov_glsEstimate hGM Matrix.PosDef.one hinj β
  simp only [glsEstimate_one_eq_multipleOlsEstimate, glsMatrix_one] at hblue hmean hcov
  exact ⟨hmean, hcov, hblue⟩

end R2AndGaussMarkov

section NormalSampling

variable {ι : Type*} [Fintype ι]

private noncomputable def sulmDesignSubmodule (x : ι → ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (ℝ ∙ WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))) ⊔ (ℝ ∙ WithLp.toLp 2 x)

private noncomputable def sulmSlopeDir (x : ι → ℝ) : EuclideanSpace ℝ ι :=
  ‖WithLp.toLp 2 (centerVec x)‖⁻¹ • WithLp.toLp 2 (centerVec x)

private lemma sulm_centerVec_norm_sq (x : ι → ℝ) :
    ‖WithLp.toLp 2 (centerVec x)‖ ^ 2 = (Fintype.card ι : ℝ) * sampleVariance x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [centerVec_apply]; rw [sum_sq_sub_sampleMean, sampleVariance_eq_sub_sq]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private lemma sulm_centerVec_mem (x : ι → ℝ) :
    WithLp.toLp 2 (centerVec x) ∈ sulmDesignSubmodule x := by
  refine Submodule.mem_sup.mpr ⟨(-sampleMean x) • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), WithLp.toLp 2 x,
    Submodule.mem_span_singleton_self _, ?_⟩
  ext i; simp [centerVec_apply]; ring

omit [Fintype ι] in
private lemma sulm_designVec_mem (x : ι → ℝ) (β : Fin 2 → ℝ) :
    WithLp.toLp 2 (designMatrixTwo (fun _ ↦ 1) x *ᵥ β) ∈ sulmDesignSubmodule x := by
  refine Submodule.mem_sup.mpr ⟨β 0 • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), β 1 • WithLp.toLp 2 x,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  ext i; simp [designMatrixTwo_mulVec]

private lemma sulmDesignSubmodule_finrank {x : ι → ℝ} (hx : 0 < sampleVariance x) :
    Module.finrank ℝ (sulmDesignSubmodule x) = 2 ∧
      Module.finrank ℝ ↥(sulmDesignSubmodule x)ᗮ = Fintype.card ι - 2 := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  set u₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  set cVec : EuclideanSpace ℝ ι := WithLp.toLp 2 (centerVec x)
  have hsub : sulmDesignSubmodule x = (ℝ ∙ u₁) ⊔ (ℝ ∙ cVec) := by
    refine le_antisymm ?_
      (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr (sulm_centerVec_mem x)))
    refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    refine Submodule.mem_sup.mpr ⟨sampleMean x • u₁,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), cVec,
      Submodule.mem_span_singleton_self _, ?_⟩
    ext i; simp [u₁, cVec, centerVec_apply]
  have horth : ⟪u₁, cVec⟫ = 0 := by
    rw [PiLp.inner_apply]
    dsimp only [u₁, cVec]
    simp_rw [RCLike.inner_apply, conj_trivial, mul_one]
    exact sum_centerVec x
  have hu1_ne : u₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ ι ↦ z (Classical.arbitrary ι)) h
    simp [u₁] at h0
  have hc_ne : cVec ≠ 0 := fun h ↦ by
    have hn : ‖cVec‖ ^ 2 = 0 := by simp [h]
    dsimp only [cVec] at hn
    rw [sulm_centerVec_norm_sq] at hn
    linarith [mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := ι))) hx]
  have hdisj : Disjoint (ℝ ∙ u₁) (ℝ ∙ cVec) := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv2
    have h1 : ⟪u₁, a • u₁⟫ = 0 := by rw [← hb, real_inner_smul_right, horth, mul_zero]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_eq_zero] at h1
    rcases h1 with rfl | hn
    · simp
    · simp [hu1_ne] at hn
  have hfr : Module.finrank ℝ (sulmDesignSubmodule x) = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u₁) (ℝ ∙ cVec)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu1_ne,
      finrank_span_singleton hc_ne] at hsum
    rw [hsub, hsum]
  have htot := Submodule.finrank_add_finrank_orthogonal (sulmDesignSubmodule x)
  rw [hfr, finrank_euclideanSpace] at htot
  exact ⟨hfr, by omega⟩

private lemma sulmSlope_eq_inner_slopeDir {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    olsSlope x y =
      ⟪sulmSlopeDir x, WithLp.toLp 2 y⟫ / √((Fintype.card ι : ℝ) * sampleVariance x) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  set cVec : EuclideanSpace ℝ ι := WithLp.toLp 2 (centerVec x)
  have hnorm_eq : ‖cVec‖ = √((Fintype.card ι : ℝ) * sampleVariance x) := by
    dsimp only [cVec]
    rw [← sulm_centerVec_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnum : ∑ i : ι, centerVec x i * centerVec y i = ⟪cVec, WithLp.toLp 2 y⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cVec]
    have hsplit : ∑ i : ι, centerVec x i * centerVec y i = ∑ i : ι, centerVec x i * y i := by
      have : ∀ i, centerVec x i * centerVec y i =
          centerVec x i * y i - sampleMean y * centerVec x i := fun i ↦ by
        simp only [centerVec_apply]; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_centerVec, mul_zero, sub_zero]
    rw [hsplit]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hden : ∑ i : ι, centerVec x i ^ 2 = ‖cVec‖ ^ 2 := by
    dsimp only [cVec]
    rw [sulm_centerVec_norm_sq]; simp_rw [centerVec_apply]
    rw [sum_sq_sub_sampleMean, sampleVariance_eq_sub_sq]
    field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  rw [olsSlope_eq_sum_centerVec_div, hnum, hden, sulmSlopeDir, real_inner_smul_left]
  change ⟪cVec, WithLp.toLp 2 y⟫ / ‖cVec‖ ^ 2 =
    (‖cVec‖⁻¹ * ⟪cVec, WithLp.toLp 2 y⟫) / √((Fintype.card ι : ℝ) * sampleVariance x)
  rw [hnorm_eq, inv_mul_eq_div, div_div, ← sq]

private lemma sulm_inner_slopeDir_model {x : ι → ℝ} (hx : 0 < sampleVariance x) (β : Fin 2 → ℝ)
    (σ : ℝ) (u : EuclideanSpace ℝ ι) :
    olsSlope x (designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • u.ofLp) =
      β 1 + (σ / √((Fintype.card ι : ℝ) * sampleVariance x)) * ⟪sulmSlopeDir x, u⟫ := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  set Sxx : ℝ := (Fintype.card ι : ℝ) * sampleVariance x
  have hSxx : 0 < Sxx := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hx
  set cVec : EuclideanSpace ℝ ι := WithLp.toLp 2 (centerVec x)
  have hnorm_eq : ‖cVec‖ = √Sxx := by
    dsimp only [cVec, Sxx]
    rw [← sulm_centerVec_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hu1 : ⟪sulmSlopeDir x, WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))⟫ = 0 := by
    rw [sulmSlopeDir, real_inner_smul_left]
    have hs : ⟪cVec, WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))⟫ = 0 := by
      rw [PiLp.inner_apply]
      dsimp only [cVec]
      simp_rw [RCLike.inner_apply, conj_trivial, one_mul]
      exact sum_centerVec x
    rw [hs, mul_zero]
  have hu2 : ⟪sulmSlopeDir x, WithLp.toLp 2 x⟫ = √Sxx := by
    have hx_split : WithLp.toLp 2 x = sampleMean x • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) + cVec := by
      ext i; simp [cVec, centerVec_apply]
    rw [hx_split, inner_add_right, real_inner_smul_right, hu1, mul_zero, zero_add,
      sulmSlopeDir, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change ‖cVec‖⁻¹ * ‖cVec‖ ^ 2 = √Sxx
    rw [hnorm_eq]
    field_simp [(Real.sqrt_pos.mpr hSxx).ne']
  have hYlp : WithLp.toLp 2 (designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • u.ofLp) =
      β 0 • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) + β 1 • WithLp.toLp 2 x + σ • u := by
    ext i; simp [designMatrixTwo_mulVec]
  rw [sulmSlope_eq_inner_slopeDir hx, hYlp, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hu1, hu2, mul_zero,
    zero_add]
  change (β 1 * √Sxx + σ * ⟪sulmSlopeDir x, u⟫) / √Sxx =
    β 1 + σ / √Sxx * ⟪sulmSlopeDir x, u⟫
  field_simp [(Real.sqrt_pos.mpr hSxx).ne']

private lemma olsRSS_eq_norm_sq_starProjection {x : ι → ℝ} (hx : 0 < sampleVariance x)
    (y : ι → ℝ) :
    olsRSS x y = ‖(sulmDesignSubmodule x)ᗮ.starProjection (WithLp.toLp 2 y)‖ ^ 2 := by
  have hres : (sulmDesignSubmodule x)ᗮ.starProjection (WithLp.toLp 2 y) =
      WithLp.toLp 2 (olsResidual x y) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [Submodule.mem_orthogonal]
      intro v hv
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
      have h1 : ⟪WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)), WithLp.toLp 2 (olsResidual x y)⟫ = 0 := by
        rw [PiLp.inner_apply]
        simp_rw [RCLike.inner_apply, conj_trivial, mul_one]
        exact sum_olsResidual x y
      have h2 : ⟪WithLp.toLp 2 x, WithLp.toLp 2 (olsResidual x y)⟫ = 0 := by
        rw [PiLp.inner_apply]; simp_rw [RCLike.inner_apply, conj_trivial,
          mul_comm (olsResidual x y _)]
        exact sum_mul_olsResidual hx y
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2, mul_zero, mul_zero,
        add_zero]
    · rw [Submodule.orthogonal_orthogonal]
      have heq : WithLp.toLp 2 y - WithLp.toLp 2 (olsResidual x y) =
          olsIntercept x y • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) + olsSlope x y • WithLp.toLp 2 x := by
        ext i; simp [olsResidual_apply, olsFitted_apply, olsPredict_apply]
      rw [heq]
      exact Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
        _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
  rw [hres, EuclideanSpace.real_norm_sq_eq, olsRSS_def]

private lemma sulm_starProjection_err {x : ι → ℝ} (β : Fin 2 → ℝ) (σ : ℝ)
    (u : EuclideanSpace ℝ ι) :
    (sulmDesignSubmodule x)ᗮ.starProjection
        (WithLp.toLp 2 (designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • u.ofLp)) =
      σ • (sulmDesignSubmodule x)ᗮ.starProjection u := by
  have hsplit : WithLp.toLp 2 (designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • u.ofLp) =
      WithLp.toLp 2 (designMatrixTwo (fun _ ↦ 1) x *ᵥ β) + σ • u := by ext i; simp
  rw [hsplit, map_add, Submodule.starProjection_orthogonal_apply_eq_zero (sulm_designVec_mem x β),
    zero_add, map_smul]

/-- Unbiasedness of $s^2 = \mathrm{RSS} / (n - 2)$ under `IsGaussMarkovError P u σSq 1` and $n > 2$.
-/
theorem olsResidualVar_unbiased_of_isGaussMarkovError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [DecidableEq ι] (hcard : 2 < Fintype.card ι)
    {x : ι → ℝ} (hx : 0 < sampleVariance x) {u : Ω → ι → ℝ} {σSq : ℝ}
    (hGM : IsGaussMarkovError P u σSq 1) (β : Fin 2 → ℝ) :
    ∫ ω, olsResidualVar x (designMatrixTwo (fun _ ↦ 1) x *ᵥ β + u ω) ∂P = σSq := by
  have hfin := (sulmDesignSubmodule_finrank hx).2
  set W := (sulmDesignSubmodule x)ᗮ
  let b := stdOrthonormalBasis ℝ ↥W
  have hproj (ω : Ω) : W.starProjection (WithLp.toLp 2 (designMatrixTwo (fun _ ↦ 1) x *ᵥ β + u ω)) =
      W.starProjection (WithLp.toLp 2 (u ω)) := by
    have hs : WithLp.toLp 2 (designMatrixTwo (fun _ ↦ 1) x *ᵥ β + u ω) =
        WithLp.toLp 2 (designMatrixTwo (fun _ ↦ 1) x *ᵥ β) + WithLp.toLp 2 (u ω) := rfl
    rw [hs, map_add, Submodule.starProjection_orthogonal_apply_eq_zero (sulm_designVec_mem x β),
      zero_add]
  have hnorm_sum (ω : Ω) : ‖W.starProjection (WithLp.toLp 2 (u ω))‖ ^ 2 =
      ∑ k, ((WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ u ω) ^ 2 := by
    rw [Submodule.starProjection_apply, Submodule.norm_coe,
      ← b.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (WithLp.toLp 2 (u ω)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hint_dot (k : Fin (Module.finrank ℝ ↥W)) :
      Integrable (fun ω ↦ ((WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ u ω) ^ 2) P := by
    have hmem : MemLp (fun ω ↦ (WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ u ω) 2 P := by
      simpa [dotProduct] using memLp_finsetSum Finset.univ fun i _ ↦ (hGM.memLp i).const_mul _
    exact hmem.integrable_sq
  have h_rss : ∫ ω, olsRSS x (designMatrixTwo (fun _ ↦ 1) x *ᵥ β + u ω) ∂P =
      ((Fintype.card ι : ℝ) - 2) * σSq := by
    simp_rw [olsRSS_eq_norm_sq_starProjection hx]
    change ∫ ω, ‖W.starProjection
      (WithLp.toLp 2 (designMatrixTwo (fun _ ↦ 1) x *ᵥ β + u ω))‖ ^ 2 ∂P = _
    simp_rw [hproj, hnorm_sum]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_dot k]
    have hterm : ∀ k, ∫ ω, ((WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ u ω) ^ 2 ∂P = σSq :=
      fun k ↦ by
      rw [integral_dotProduct_sq_of_isGaussMarkovError hGM, Matrix.one_mulVec]
      have hunit : (WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ
          (WithLp.ofLp (b k : EuclideanSpace ℝ ι)) = 1 := by
        have hsq : ‖(b k : EuclideanSpace ℝ ι)‖ ^ 2 = 1 := by
          rw [Submodule.norm_coe, b.orthonormal.1 k, one_pow]
        simp only [EuclideanSpace.real_norm_sq_eq] at hsq
        simpa only [dotProduct, sq] using hsq
      rw [hunit, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hfin]
    rw [Nat.cast_sub hcard.le]; norm_num
  have h2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  simp_rw [olsResidualVar_def]; rw [integral_div, h_rss, mul_div_cancel_left₀ _ h2]

private lemma hasLaw_inner_unit_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : Ω → E} (hU : HasLaw U (stdGaussian E) P)
    {v : E} (hv : ‖v‖ = 1) : HasLaw (fun ω ↦ ⟪v, U ω⟫) (gaussianReal 0 1) P := by
  have hg : HasGaussianLaw (fun ω ↦ innerSL ℝ v (U ω)) P := hU.hasGaussianLaw.map_fun (innerSL ℝ v)
  refine ⟨hg.aemeasurable, ?_⟩
  change Measure.map (fun ω ↦ innerSL ℝ v (U ω)) P = gaussianReal 0 1
  rw [hg.map_eq_gaussianReal]
  have hint : ∫ x, innerSL ℝ v (U x) ∂P = 0 := by
    rw [← integral_map hU.aemeasurable (innerSL ℝ v).continuous.aestronglyMeasurable,
      hU.map_eq, integral_strongDual_stdGaussian]
  have hvar : Var[fun ω ↦ innerSL ℝ v (U ω); P] = 1 := by
    change Var[(innerSL ℝ v) ∘ U; P] = 1
    rw [← variance_map (innerSL ℝ v).continuous.aemeasurable hU.aemeasurable,
      hU.map_eq, variance_dual_stdGaussian]
    have hnorm : ‖innerSL ℝ v‖ = 1 := by
      change ‖(InnerProductSpace.toDual ℝ E) v‖ = 1
      rw [LinearIsometryEquiv.norm_map, hv]
    rw [hnorm, one_pow]
  rw [hint, hvar, Real.toNNReal_one]

private lemma hasLaw_affine_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal m v) P) (a b : ℝ) :
    HasLaw (fun ω ↦ a + b * Z ω)
      (gaussianReal (a + b * m) (NNReal.mk (b ^ 2) (sq_nonneg b) * v)) P := by
  have hf : Measurable (fun x : ℝ ↦ a + b * x) :=
    measurable_const.add (measurable_const.mul measurable_id)
  refine ⟨hf.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change Measure.map ((fun x : ℝ ↦ a + b * x) ∘ Z) P = _
  rw [← hf.aemeasurable.map_map_of_aemeasurable hZ.aemeasurable, hZ.map_eq,
    gaussianReal_map_const_add_const_mul]

/-- Exact Gaussian law of the OLS slope $\hat{\theta}_1$ under normal errors
$Y = X \beta + \sigma U$. -/
theorem hasLaw_olsSlope_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → ℝ} (hx : 0 < sampleVariance x) {σ : ℝ} (hσ : 0 < σ) (β : Fin 2 → ℝ)
    {U : Ω → EuclideanSpace ℝ ι} (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) :
    let Y := fun ω ↦ designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • (U ω).ofLp
    HasLaw (fun ω ↦ olsSlope x (Y ω))
      (gaussianReal (β 1) ⟨σ ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x),
        by positivity⟩) P := by
  intro Y
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  set Sxx : ℝ := (Fintype.card ι : ℝ) * sampleVariance x
  have hSxx : 0 < Sxx := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hx
  have hc_pos : 0 < ‖WithLp.toLp 2 (centerVec x)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), sulm_centerVec_norm_sq]; exact Real.sqrt_pos.mpr hSxx
  have hv_norm : ‖sulmSlopeDir x‖ = 1 := by
    rw [sulmSlopeDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc_pos.ne']
  have hZ := hasLaw_affine_gaussian (hasLaw_inner_unit_stdGaussian hU hv_norm) (β 1) (σ / √Sxx)
  have hslope_eq : (fun ω ↦ olsSlope x (Y ω)) =
      fun ω ↦ β 1 + (σ / √Sxx) * ⟪sulmSlopeDir x, U ω⟫ :=
    funext fun ω ↦ sulm_inner_slopeDir_model hx β σ (U ω)
  have hmean : β 1 + (σ / √Sxx) * 0 = β 1 := by ring
  have hvar : (NNReal.mk ((σ / √Sxx) ^ 2) (sq_nonneg (σ / √Sxx)) * 1 : ℝ≥0) =
      ⟨σ ^ 2 / ((Fintype.card ι : ℝ) * sampleVariance x), by positivity⟩ := by
    apply Subtype.ext
    change (σ / √Sxx) ^ 2 * 1 = σ ^ 2 / Sxx
    rw [mul_one, div_pow, Real.sq_sqrt hSxx.le]
  rw [hmean, hvar] at hZ
  rw [hslope_eq]
  exact hZ

/-- Exact $\chi^2(n - 2)$ law of $(n - 2) s^2 / \sigma^2$ under normal errors and $n > 2$. -/
theorem hasLaw_olsResidualVar_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hcard : 2 < Fintype.card ι) {x : ι → ℝ} (hx : 0 < sampleVariance x) {σ : ℝ} (hσ : 0 < σ)
    (β : Fin 2 → ℝ) {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) :
    let Y := fun ω ↦ designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • (U ω).ofLp
    HasLaw (fun ω ↦ ((Fintype.card ι : ℝ) - 2) * olsResidualVar x (Y ω) / σ ^ 2)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - 2)) P := by
  intro Y
  set W := (sulmDesignSubmodule x)ᗮ
  have h2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have heq : (fun ω ↦ ((Fintype.card ι : ℝ) - 2) * olsResidualVar x (Y ω) / σ ^ 2) =
      fun ω ↦ ‖W.orthogonalProjectionOnto (U ω)‖ ^ 2 := funext fun ω ↦ by
    rw [olsResidualVar_def, mul_div_cancel₀ _ h2, olsRSS_eq_norm_sq_starProjection hx,
      sulm_starProjection_err, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow,
      Submodule.starProjection_apply, Submodule.norm_coe]
    change (σ ^ 2 * ‖W.orthogonalProjectionOnto (U ω)‖ ^ 2) / σ ^ 2 =
      ‖W.orthogonalProjectionOnto (U ω)‖ ^ 2
    field_simp [hσ.ne']
  have hfin : (Module.finrank ℝ ↥W : ℝ) = (Fintype.card ι : ℝ) - 2 := by
    rw [(sulmDesignSubmodule_finrank hx).2, Nat.cast_sub hcard.le]; norm_num
  rw [heq, ← hfin]
  exact hU.norm_sq_orthogonalProjectionOnto_stdGaussian W

/-- Independence of $\hat{\theta}_1$ and $s^2$ under normal errors. -/
theorem indepFun_olsSlope_olsResidualVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (_hcard : 2 < Fintype.card ι) {x : ι → ℝ} (hx : 0 < sampleVariance x) {σ : ℝ} (hσ : 0 < σ)
    (β : Fin 2 → ℝ) {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) :
    let Y := fun ω ↦ designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • (U ω).ofLp
    IndepFun (fun ω ↦ olsSlope x (Y ω)) (fun ω ↦ olsResidualVar x (Y ω)) P := by
  intro Y
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  set Sxx : ℝ := (Fintype.card ι : ℝ) * sampleVariance x
  set V₁ : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ sulmSlopeDir x
  set W : Submodule ℝ (EuclideanSpace ℝ ι) := (sulmDesignSubmodule x)ᗮ
  have hV₁_le : V₁ ≤ sulmDesignSubmodule x :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.smul_mem _ _ (sulm_centerVec_mem x))
  have horth : V₁ ⟂ W := fun u hu w hw ↦
    real_inner_comm w u ▸ (Submodule.mem_orthogonal _ w).mp hw u (hV₁_le hu)
  let K : Bool → Submodule ℝ (EuclideanSpace ℝ ι) := fun b ↦ if b then V₁ else W
  have hK : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij; cases i <;> cases j <;> simp_all [K, horth.symm]
  have hind : IndepFun (fun ω ↦ V₁.orthogonalProjectionOnto (U ω))
      (fun ω ↦ W.orthogonalProjectionOnto (U ω)) P := by
    simpa [K] using (hU.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).indepFun
      (by decide : true ≠ false)
  have h1 : (fun ω ↦ olsSlope x (Y ω)) =
      (fun z : ↥V₁ ↦ β 1 + (σ / √Sxx) * ⟪sulmSlopeDir x, (z : EuclideanSpace ℝ ι)⟫) ∘
        fun ω ↦ V₁.orthogonalProjectionOnto (U ω) := funext fun ω ↦ by
    rw [Function.comp_apply, sulm_inner_slopeDir_model hx β σ (U ω)]
    congr 2
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
      ⟨sulmSlopeDir x, Submodule.mem_span_singleton_self _⟩ (U ω)).symm
  have h2 : (fun ω ↦ olsResidualVar x (Y ω)) =
      (fun z : ↥W ↦ σ ^ 2 * ‖z‖ ^ 2 / ((Fintype.card ι : ℝ) - 2)) ∘
        fun ω ↦ W.orthogonalProjectionOnto (U ω) := funext fun ω ↦ by
    rw [Function.comp_apply, olsResidualVar_def, olsRSS_eq_norm_sq_starProjection hx,
      sulm_starProjection_err, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow,
      Submodule.starProjection_apply, Submodule.norm_coe]
  rw [h1, h2]
  exact hind.comp (φ := fun z : ↥V₁ ↦ β 1 + (σ / √Sxx) * ⟪sulmSlopeDir x, (z : EuclideanSpace ℝ ι)⟫)
    (ψ := fun z : ↥W ↦ σ ^ 2 * ‖z‖ ^ 2 / ((Fintype.card ι : ℝ) - 2)) (by fun_prop) (by fun_prop)

private lemma hasLaw_olsSlope_sub_div_tStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hcard : 2 < Fintype.card ι) {x : ι → ℝ} (hx : 0 < sampleVariance x) {σ : ℝ} (hσ : 0 < σ)
    (β : Fin 2 → ℝ) {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) (c : ℝ) :
    let Y := fun ω ↦ designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • (U ω).ofLp
    let Sxx := (Fintype.card ι : ℝ) * sampleVariance x
    HasLaw (fun ω ↦ (olsSlope x (Y ω) - c) / olsSlopeSE x (Y ω))
      (noncentralTMeasure ((Fintype.card ι : ℝ) - 2) ((β 1 - c) / (σ / √Sxx))) P := by
  intro Y Sxx
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hSxx : 0 < Sxx := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hx
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  set Z := fun ω ↦ (olsSlope x (Y ω) - β 1) / (σ / √Sxx)
  set V := fun ω ↦ ((Fintype.card ι : ℝ) - 2) * olsResidualVar x (Y ω) / σ ^ 2
  have hZ : HasLaw Z (gaussianReal 0 1) P := by
    have haff := hasLaw_affine_gaussian (hasLaw_olsSlope_gaussian hx hσ β hU)
      (-β 1 / (σ / √Sxx)) (√Sxx / σ)
    have hZ_eq : (fun ω ↦ -β 1 / (σ / √Sxx) + (√Sxx / σ) * olsSlope x (Y ω)) = Z := by
      ext ω; dsimp [Z, Y]; field_simp [hσ.ne', (Real.sqrt_pos.mpr hSxx).ne']; ring
    have hmean : -β 1 / (σ / √Sxx) + (√Sxx / σ) * β 1 = 0 := by
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hSxx).ne']; ring
    rw [hZ_eq, hmean] at haff
    convert haff using 2
    apply Subtype.ext
    change (1 : ℝ) = (√Sxx / σ) ^ 2 * (σ ^ 2 / Sxx)
    rw [div_pow, Real.sq_sqrt hSxx.le]
    field_simp [hσ.ne', hSxx.ne']
  have hV := hasLaw_olsResidualVar_chiSquared hcard hx hσ β hU
  have hind : IndepFun Z V P :=
    (indepFun_olsSlope_olsResidualVar hcard hx hσ β hU).comp
      (φ := fun t ↦ (t - β 1) / (σ / √Sxx))
      (ψ := fun s ↦ ((Fintype.card ι : ℝ) - 2) * s / σ ^ 2) (by fun_prop) (by fun_prop)
  have hratio : (fun ω ↦ (olsSlope x (Y ω) - c) / olsSlopeSE x (Y ω)) =
      fun ω ↦ (Z ω + (β 1 - c) / (σ / √Sxx)) / √(V ω / ((Fintype.card ι : ℝ) - 2)) :=
    funext fun ω ↦ by
      dsimp [Z, V]
      rw [olsSlopeSE_def, Real.sqrt_div' _ hSxx.le,
        show ((Fintype.card ι : ℝ) - 2) * olsResidualVar x (Y ω) / σ ^ 2 /
          ((Fintype.card ι : ℝ) - 2) = olsResidualVar x (Y ω) / σ ^ 2 by
          field_simp [hν.ne'],
        Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
      rw [show (olsSlope x (Y ω) - β 1) / (σ / √Sxx) + (β 1 - c) / (σ / √Sxx) =
          (olsSlope x (Y ω) - c) / (σ / √Sxx) by ring]
      by_cases hrs : √(olsResidualVar x (Y ω)) = 0
      · simp [hrs]
      · field_simp [hrs, hσ.ne', (Real.sqrt_pos.mpr hSxx).ne']
  rw [hratio]
  exact hasLaw_noncentralT_of_gaussian_chiSquared hν hind hZ hV

/-- Exact noncentral-$t$ law of $T = \hat{\theta}_1 / \mathrm{SE}(\hat{\theta}_1)$ under normal
errors (`statmod.tex:413-415`). -/
theorem hasLaw_olsSlope_tStat_noncentralT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hcard : 2 < Fintype.card ι) {x : ι → ℝ} (hx : 0 < sampleVariance x) {σ : ℝ} (hσ : 0 < σ)
    (β : Fin 2 → ℝ) {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) :
    let Y := fun ω ↦ designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • (U ω).ofLp
    let Sxx := (Fintype.card ι : ℝ) * sampleVariance x
    HasLaw (fun ω ↦ olsSlope x (Y ω) / olsSlopeSE x (Y ω))
      (noncentralTMeasure ((Fintype.card ι : ℝ) - 2) (β 1 / (σ / √Sxx))) P := by
  simpa using hasLaw_olsSlope_sub_div_tStat hcard hx hσ β hU 0

/-- Null-hypothesis central Student-$t$ law for `olsSlope / olsSlopeSE` when `β 1 = 0`. -/
theorem hasLaw_olsSlope_tStat_studentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hcard : 2 < Fintype.card ι) {x : ι → ℝ} (hx : 0 < sampleVariance x) {σ : ℝ} (hσ : 0 < σ)
    {β : Fin 2 → ℝ} (hβ1 : β 1 = 0) {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) :
    let Y := fun ω ↦ designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • (U ω).ofLp
    HasLaw (fun ω ↦ olsSlope x (Y ω) / olsSlopeSE x (Y ω))
      (studentTMeasure ((Fintype.card ι : ℝ) - 2)) P := by
  simpa [hβ1, zero_div, noncentralTMeasure_zero_noncentrality] using
    hasLaw_olsSlope_tStat_noncentralT hcard hx hσ β hU

/-- Exact central Student-$t$ pivot $(\hat{\theta}_1 - \beta_1) / \mathrm{SE}(\hat{\theta}_1)$
and $1 - \alpha$ confidence-interval coverage probability (`statmod.tex:416-418`). -/
theorem olsSlope_confidenceInterval_coverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hcard : 2 < Fintype.card ι) {x : ι → ℝ} (hx : 0 < sampleVariance x) {σ : ℝ} (hσ : 0 < σ)
    (β : Fin 2 → ℝ) {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    let Y := fun ω ↦ designMatrixTwo (fun _ ↦ 1) x *ᵥ β + σ • (U ω).ofLp
    let tCrit := studentTCritical α ((Fintype.card ι : ℝ) - 2)
    HasLaw (fun ω ↦ (olsSlope x (Y ω) - β 1) / olsSlopeSE x (Y ω))
        (studentTMeasure ((Fintype.card ι : ℝ) - 2)) P ∧
      P.real {ω | β 1 ∈ Icc (olsSlope x (Y ω) - tCrit * olsSlopeSE x (Y ω))
        (olsSlope x (Y ω) + tCrit * olsSlopeSE x (Y ω))} = 1 - α := by
  intro Y tCrit
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hSxx : 0 < (Fintype.card ι : ℝ) * sampleVariance x :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hx
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hT : HasLaw (fun ω ↦ (olsSlope x (Y ω) - β 1) / olsSlopeSE x (Y ω))
      (studentTMeasure ((Fintype.card ι : ℝ) - 2)) P := by
    simpa [sub_self, zero_div, noncentralTMeasure_zero_noncentrality] using
      hasLaw_olsSlope_sub_div_tStat hcard hx hσ β hU (β 1)
  refine ⟨hT, ?_⟩
  have hV := hasLaw_olsResidualVar_chiSquared hcard hx hσ β hU
  set V := fun ω ↦ ((Fintype.card ι : ℝ) - 2) * olsResidualVar x (Y ω) / σ ^ 2
  have hV_pos : ∀ᵐ ω ∂P, 0 < V ω :=
    (hV.ae_iff measurableSet_Ioi.mem).mpr (ae_pos_chiSquaredMeasure hν)
  have hae_set : {ω | β 1 ∈ Icc (olsSlope x (Y ω) - tCrit * olsSlopeSE x (Y ω))
      (olsSlope x (Y ω) + tCrit * olsSlopeSE x (Y ω))} =ᵐ[P]
      {ω | |(olsSlope x (Y ω) - β 1) / olsSlopeSE x (Y ω)| ≤ tCrit} := by
    filter_upwards [hV_pos] with ω hω
    have hse : 0 < olsSlopeSE x (Y ω) := by
      rw [olsSlopeSE_def, Real.sqrt_pos]
      have hV_eq : V ω = ((Fintype.card ι : ℝ) - 2) / σ ^ 2 * olsResidualVar x (Y ω) := by
        dsimp [V]; ring
      have hres_pos : 0 < olsResidualVar x (Y ω) := by
        nlinarith [div_pos hν (sq_pos_of_pos hσ)]
      exact div_pos hres_pos hSxx
    simp only [mem_Icc, abs_div, abs_of_pos hse, div_le_iff₀ hse, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [measureReal_congr hae_set]
  exact hT.measureReal_abs_le_studentTCritical hν hα

end NormalSampling

section ExamHypothesisTest

/-- Exact RSS, residual variance, slope SE, and $t$-statistic for the `n = 18` exam dataset,
plus errata refuting the printed `2.210` typo (`statmod.tex:421, 423`). -/
theorem sulmExam_test_and_ci_erratum :
    olsRSS sulmExamX sulmExamY = 1079712228 / 351557 ∧
      olsResidualVar sulmExamX sulmExamY = 269928057 / 1406228 ∧
      olsSlopeSE sulmExamX sulmExamY ^ 2 = 2429352513 / 247184648498 ∧
      (olsSlope sulmExamX sulmExamY / olsSlopeSE sulmExamX sulmExamY) ∈ Ioo (8.80 : ℝ) 8.81 ∧
      (0.8726 : ℝ) + 2.210 * 0.09914 = 1.0916994 ∧
      (0.8726 : ℝ) + 2.210 * 0.09914 ≠ 1.0828 ∧
      (0.8726 : ℝ) + 2.120 * 0.09914 = 1.0827768 := by
  obtain ⟨_, hy1, _, _, hyy, hdet, hvar, _, hb1, _, _⟩ := sulmExam_sums_and_ols
  have hm_y : sampleMean sulmExamY = 1105 / 18 := by
    rw [sampleMean_apply, hy1, Fintype.card_fin]; norm_num
  have htss : olsTSS sulmExamY = 322997 / 18 := by
    rw [olsTSS_def, sum_sq_sub_sampleMean, hyy, hm_y, Fintype.card_fin]; norm_num
  have hssr : (∑ i : Fin 18, (olsFitted sulmExamX sulmExamY i - sampleMean sulmExamY) ^ 2) =
      306785 ^ 2 / (18 * 351557) := by
    simp_rw [olsFitted_sub_sampleMean, mul_pow, ← Finset.mul_sum]
    have hsum : ∑ i : Fin 18, centerVec sulmExamX i ^ 2 = 351557 / 18 := by
      rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (centerVec sulmExamX)),
        sulm_centerVec_norm_sq, Fintype.card_fin]
      have h := gramDetTwo_one_eq sulmExamX
      rw [hdet, Fintype.card_fin] at h; norm_num at h ⊢; linarith
    rw [hb1, hsum]; norm_num
  have hrss : olsRSS sulmExamX sulmExamY = 1079712228 / 351557 := by
    linarith [olsTSS_eq_sum_sq_fitted_add_olsRSS hvar sulmExamY]
  have hs2 : olsResidualVar sulmExamX sulmExamY = 269928057 / 1406228 := by
    rw [olsResidualVar_def, hrss, Fintype.card_fin]; norm_num
  have hvar_eq : sampleVariance sulmExamX = 351557 / 324 := by
    have h := gramDetTwo_one_eq sulmExamX
    rw [hdet, Fintype.card_fin] at h; norm_num at h; linarith
  have hse2 : olsSlopeSE sulmExamX sulmExamY ^ 2 = 2429352513 / 247184648498 := by
    rw [olsSlopeSE_def, Real.sq_sqrt (div_nonneg (by rw [hs2]; norm_num)
        (mul_nonneg (Nat.cast_nonneg _) hvar.le)), hs2, hvar_eq, Fintype.card_fin]
    norm_num
  have hse_pos : 0 < olsSlopeSE sulmExamX sulmExamY := by
    rw [olsSlopeSE_def, Real.sqrt_pos, hs2, hvar_eq, Fintype.card_fin]; norm_num
  have ht_sq : (olsSlope sulmExamX sulmExamY / olsSlopeSE sulmExamX sulmExamY) ^ 2 =
      188234072450 / 2429352513 := by
    rw [div_pow, hb1, hse2]; norm_num
  have ht_pos : 0 < olsSlope sulmExamX sulmExamY / olsSlopeSE sulmExamX sulmExamY :=
    div_pos (by rw [hb1]; norm_num) hse_pos
  exact ⟨hrss, hs2, hse2, ⟨by nlinarith [ht_sq, ht_pos], by nlinarith [ht_sq, ht_pos]⟩,
    by norm_num, by norm_num, by norm_num⟩

end ExamHypothesisTest

end InferenceAndSampling

end Papers.arxiv_2401_08622
