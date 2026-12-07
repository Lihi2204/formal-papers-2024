module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import Papers.arxiv_2402_08288.Chaining
public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.MainResultHelpers
public import Papers.arxiv_2402_08288.OperatorNormEstimator
public import Papers.arxiv_2402_08288.SmallBall

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2402_08288.CorrelationTerm
import Papers.arxiv_2402_08288.DistanceOracle
import Papers.arxiv_2402_08288.Spectral
import Papers.arxiv_2402_08288.VCRelativeDeviation
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Main Result Estimator and Block-1 Concentration

Constants, explicit data-dependent PSD estimator `mainCovEstimator`, scalar parameter bounds, and
Block-1 combined concentration on `Eᗮ` for Theorem `thm:main_result` (`main.tex:212-222`) of
Pedro Abdalla & Shahar Mendelson, *Covariance estimation with direction dependence accuracy*
(`arXiv:2402.08288`, *Probability Theory and Related Fields*, 2025).
-/

public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. Constants and Explicit Data-Dependent PSD Estimator -/

/-- Absolute constant `κ_E = 1 / 4000000000` governing the dimension `r ≈ κ_E log(1/δ)` of the
high-variance subspace `E`. -/
@[expose]
noncomputable def mainKappaE : ℝ := (1 : ℝ) / 4000000000

lemma mainKappaE_def : mainKappaE = (1 : ℝ) / 4000000000 := rfl

lemma mainKappaE_pos : 0 < mainKappaE := by rw [mainKappaE_def]; norm_num

/-- Subspace dimension `r = max 1 ⌊κ_E log(1/δ)⌋` for `δ ∈ (0, exp(-1)]`. -/
@[expose]
noncomputable def mainSubspaceDim (δ : ℝ) : ℕ :=
  max 1 (Nat.floor (mainKappaE * Real.log (1 / δ)))

lemma mainSubspaceDim_def (δ : ℝ) :
    mainSubspaceDim δ = max 1 (Nat.floor (mainKappaE * Real.log (1 / δ))) := rfl

lemma one_le_mainSubspaceDim (δ : ℝ) : 1 ≤ mainSubspaceDim δ := by
  rw [mainSubspaceDim_def]; exact le_max_left _ _

/-- Effective integer confidence parameter `n_eff = 4000000000 * max 1 ⌈log(8/δ)⌉` used in
`estimation_on_E` and `estimation_correlation_term`. -/
@[expose]
noncomputable def mainEffN (δ : ℝ) : ℕ :=
  4000000000 * max 1 (Nat.ceil (Real.log (8 / δ)))

lemma mainEffN_def (δ : ℝ) :
    mainEffN δ = 4000000000 * max 1 (Nat.ceil (Real.log (8 / δ))) := rfl

lemma one_le_mainEffN (δ : ℝ) : 1 ≤ mainEffN δ := by
  rw [mainEffN_def]
  have h1 : 1 ≤ max 1 (Nat.ceil (Real.log (8 / δ))) := le_max_left _ _
  omega

/-- Sample-size constant `κ̃(κ)` from Remark `remark_N_large` (`main.tex:613-630`). -/
@[expose]
noncomputable def mainSampleConst (κ : ℝ) : ℝ :=
  4 * (1000000000000000000000 : ℝ) * (max κ 1) ^ 8

lemma mainSampleConst_def (κ : ℝ) :
    mainSampleConst κ = 4 * (1000000000000000000000 : ℝ) * (max κ 1) ^ 8 := rfl

lemma mainSampleConst_pos (κ : ℝ) : 0 < mainSampleConst κ := by
  rw [mainSampleConst_def]; positivity

/-- Upper-bound constant `κ_up(κ)` in Theorem `thm:main_result` (`main.tex:214-220`). -/
@[expose]
noncomputable def mainUpperConst (κ : ℝ) : ℝ :=
  let K := max κ 1
  let θ := oracleTheta K
  let κ₄ := subspaceKappa4 K
  (1000000000000000000000 : ℝ) * (covOpNormConst K + 1) * (κ₄ / θ ^ 2) ^ 2 * K ^ 4

lemma mainUpperConst_def (κ : ℝ) :
    mainUpperConst κ =
      let K := max κ 1
      let θ := oracleTheta K
      let κ₄ := subspaceKappa4 K
      (1000000000000000000000 : ℝ) * (covOpNormConst K + 1) * (κ₄ / θ ^ 2) ^ 2 * K ^ 4 := rfl

lemma mainUpperConst_pos (κ : ℝ) : 0 < mainUpperConst κ := by
  rw [mainUpperConst_def]
  have hK : 0 < max κ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hθ : 0 < oracleTheta (max κ 1) := oracleTheta_pos hK
  have hκ₄ : 0 < subspaceKappa4 (max κ 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_subspaceKappa4 (le_max_right _ _))
  have hc : 0 < covOpNormConst (max κ 1) := covOpNormConst_pos _
  positivity

/-- Data-dependent directional variance estimate on the high-dimensional (`r < d`) split. -/
@[expose]
noncomputable def mainDirEst {d m : ℕ} (κ δ : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hnm : (24576 * mainEffN δ) * (m / (24576 * mainEffN δ)) ≤ m)
    (x₁ x₂ x₃ : Fin m → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  have : NeZero (24576 * mainEffN δ) := ⟨by have := one_le_mainEffN δ; omega⟩
  let σHat := ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x₂))
  momVarianceEst hnm x₂ (E.starProjection u) +
    quadForm (projCovEstEPerp E κ x₁ (δ / 8)) (Eᗮ.starProjection u) +
    2 * correlationEst E σHat (mainEffN δ) x₃ u

lemma mainDirEst_def {d m : ℕ} (κ δ : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hnm : (24576 * mainEffN δ) * (m / (24576 * mainEffN δ)) ≤ m)
    (x₁ x₂ x₃ : Fin m → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    mainDirEst κ δ E hnm x₁ x₂ x₃ u =
      (have : NeZero (24576 * mainEffN δ) := ⟨by have := one_le_mainEffN δ; omega⟩
       let σHat := ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x₂))
       momVarianceEst hnm x₂ (E.starProjection u) +
         quadForm (projCovEstEPerp E κ x₁ (δ / 8)) (Eᗮ.starProjection u) +
         2 * correlationEst E σHat (mainEffN δ) x₃ u) := rfl

/-- Data-dependent error weight `ŵ` for weighted PSD matrix projection on the `r < d` split. -/
@[expose]
noncomputable def mainDirWeight {d m : ℕ} (κ δ : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hnm : (24576 * mainEffN δ) * (m / (24576 * mainEffN δ)) ≤ m)
    (x₁ x₂ : Fin m → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  have : NeZero (24576 * mainEffN δ) := ⟨by have := one_le_mainEffN δ; omega⟩
  let x₁p : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ Eᗮ.starProjection (x₁ i)
  let tHat := max 0 (traceMoMEst (Real.log (4 / δ)) x₁p)
  let lHat := max 0 (opNormTrimmedProxy κ x₁p)
  let dCorr := Real.sqrt (lHat * ((mainEffN δ : ℝ) / (m : ℝ))) + Real.sqrt (tHat / (m : ℝ))
  let θ := oracleTheta (max κ 1)
  let σHat := ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x₂))
  1256 * (max κ 1) ^ 2 * momVarianceEst hnm x₂ (E.starProjection u) *
      Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) +
    (158000 * (max κ 1) ^ 2 * Real.sqrt (2 / θ) * σHat (E.starProjection u) +
      covOpNormConst (max κ 1) * (2 / θ) * Real.sqrt lHat) * dCorr

lemma mainDirWeight_def {d m : ℕ} (κ δ : ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hnm : (24576 * mainEffN δ) * (m / (24576 * mainEffN δ)) ≤ m)
    (x₁ x₂ : Fin m → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    mainDirWeight κ δ E hnm x₁ x₂ u =
      (have : NeZero (24576 * mainEffN δ) := ⟨by have := one_le_mainEffN δ; omega⟩
       let x₁p : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ Eᗮ.starProjection (x₁ i)
       let tHat := max 0 (traceMoMEst (Real.log (4 / δ)) x₁p)
       let lHat := max 0 (opNormTrimmedProxy κ x₁p)
       let dCorr := Real.sqrt (lHat * ((mainEffN δ : ℝ) / (m : ℝ))) + Real.sqrt (tHat / (m : ℝ))
       let θ := oracleTheta (max κ 1)
       let σHat := ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x₂))
       1256 * (max κ 1) ^ 2 * momVarianceEst hnm x₂ (E.starProjection u) *
           Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) +
         (158000 * (max κ 1) ^ 2 * Real.sqrt (2 / θ) * σHat (E.starProjection u) +
           covOpNormConst (max κ 1) * (2 / θ) * Real.sqrt lHat) * dCorr) := rfl

/-- Auxiliary raw estimator before clamping confidence `δ` to `min δ (exp (-1))`. -/
@[expose]
noncomputable def mainCovEstimatorRaw {d N : ℕ} (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let m := N / 4
  let r := mainSubspaceDim δ
  let nEff := mainEffN δ
  let nb := 24576 * nEff
  have : NeZero nb := ⟨by have := one_le_mainEffN δ; omega⟩
  have hnm : nb * (m / nb) ≤ m := Nat.mul_div_le m nb
  if 0 < m then
    if d ≤ r then
      let x₂ := (split4 x).2.1
      weightedPsdProject (fun u ↦ momVarianceEst hnm x₂ u)
        (fun u ↦ 1256 * (max κ 1) ^ 2 * momVarianceEst hnm x₂ u *
          Real.sqrt ((nEff : ℝ) / (m : ℝ)))
    else
      let ((x₀, x₁), (x₂, x₃)) := split4 x
      let E := subspaceEstimator (oracleTheta κ) r x₀
      weightedPsdProject (mainDirEst κ δ E hnm x₁ x₂ x₃) (mainDirWeight κ δ E hnm x₁ x₂)
  else 0

lemma mainCovEstimatorRaw_def {d N : ℕ} (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    mainCovEstimatorRaw κ x δ =
      (let m := N / 4
       let r := mainSubspaceDim δ
       let nEff := mainEffN δ
       let nb := 24576 * nEff
       have : NeZero nb := ⟨by have := one_le_mainEffN δ; omega⟩
       have hnm : nb * (m / nb) ≤ m := Nat.mul_div_le m nb
       if 0 < m then
         if d ≤ r then
           let x₂ := (split4 x).2.1
           weightedPsdProject (fun u ↦ momVarianceEst hnm x₂ u)
             (fun u ↦ 1256 * (max κ 1) ^ 2 * momVarianceEst hnm x₂ u *
               Real.sqrt ((nEff : ℝ) / (m : ℝ)))
         else
           let ((x₀, x₁), (x₂, x₃)) := split4 x
           let E := subspaceEstimator (oracleTheta κ) r x₀
           weightedPsdProject (mainDirEst κ δ E hnm x₁ x₂ x₃) (mainDirWeight κ δ E hnm x₁ x₂)
       else 0) := rfl

/-- Explicit positive semi-definite direction-dependent covariance estimator for Theorem
`thm:main_result` (`main.tex:212-222`), defined for all `δ ∈ (0, 1)` by clamping the internal
confidence parameter to `min δ (exp (-1))`. -/
@[expose]
noncomputable def mainCovEstimator {d N : ℕ} (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  mainCovEstimatorRaw κ x (min δ (Real.exp (-1)))

lemma mainCovEstimator_def {d N : ℕ} (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    mainCovEstimator κ x δ = mainCovEstimatorRaw κ x (min δ (Real.exp (-1))) := rfl

lemma mainCovEstimator_of_le_exp_neg_one {d N : ℕ} (κ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ1 : δ ≤ Real.exp (-1)) :
    mainCovEstimator κ x δ = mainCovEstimatorRaw κ x δ := by
  rw [mainCovEstimator_def, min_eq_left hδ1]

/-- `mainCovEstimator κ` always returns a positive semi-definite matrix (`IsCovEstimator`). -/
theorem isCovEstimator_mainCovEstimator {d N : ℕ} (κ : ℝ) :
    IsCovEstimator (mainCovEstimator (d := d) (N := N) κ) := by
  intro x δ _ _
  rw [mainCovEstimator_def, mainCovEstimatorRaw_def]
  dsimp only
  split_ifs
  · exact posSemidef_weightedPsdProject _ _
  · exact posSemidef_weightedPsdProject _ _
  · exact Matrix.PosSemidef.zero

/-! ### 2. Scalar Parameter Inequalities -/

lemma log_bounds_of_le_exp_neg_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1)) :
    1 ≤ Real.log (1 / δ) ∧ Real.log (8 / δ) ≤ 4 * Real.log (1 / δ) ∧
      (mainEffN δ : ℝ) ≤ 20000000000 * Real.log (1 / δ) ∧
      Real.exp (-(mainEffN δ : ℝ)) ≤ δ / 8 ∧
      (mainSubspaceDim δ : ℝ) ≤ (mainEffN δ : ℝ) / 4000000000 ∧
      Real.log (1 / δ) ≤ 8000000000 * (mainSubspaceDim δ : ℝ) ∧
      (mainEffN δ : ℝ) ≤ (160000000000000000000 : ℝ) * (mainSubspaceDim δ : ℝ) := by
  have hinv_ge : Real.exp 1 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    have h1 := mul_le_mul_of_nonneg_right hδ1 (Real.exp_pos 1).le
    rw [← Real.exp_add, show (-1 : ℝ) + 1 = 0 by ring, Real.exp_zero] at h1
    linarith
  have hlog1 : 1 ≤ Real.log (1 / δ) := by
    have := Real.log_le_log (Real.exp_pos 1) hinv_ge
    rwa [Real.log_exp] at this
  have hlog8_le : Real.log 8 ≤ 3 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8e : (8 : ℝ) ≤ Real.exp 3 := by
      have : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2e 3
      rw [← Real.exp_nat_mul] at this
      norm_num at this
      exact this
    have := Real.log_le_log (by norm_num) h8e
    rwa [Real.log_exp] at this
  have hlog8_eq : Real.log (8 / δ) = Real.log 8 + Real.log (1 / δ) := by
    rw [show (8 : ℝ) / δ = 8 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hlog8 : Real.log (8 / δ) ≤ 4 * Real.log (1 / δ) := by linarith
  have hceil_le : max (1 : ℝ) (Nat.ceil (Real.log (8 / δ)) : ℝ) ≤ 5 * Real.log (1 / δ) := by
    refine max_le (by linarith) ?_
    have hlt : (Nat.ceil (Real.log (8 / δ)) : ℝ) < Real.log (8 / δ) + 1 :=
      Nat.ceil_lt_add_one (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 8 by norm_num)])
    linarith
  have hEff_le : (mainEffN δ : ℝ) ≤ 20000000000 * Real.log (1 / δ) := by
    rw [mainEffN_def]; push_cast; linarith
  have hEff_ge_log8 : Real.log (8 / δ) ≤ (mainEffN δ : ℝ) := by
    rw [mainEffN_def]; push_cast
    have hc : Real.log (8 / δ) ≤ max (1 : ℝ) (Nat.ceil (Real.log (8 / δ)) : ℝ) :=
      (Nat.le_ceil _).trans (le_max_right _ _)
    have hpos : (0 : ℝ) ≤ max (1 : ℝ) (Nat.ceil (Real.log (8 / δ)) : ℝ) := by positivity
    linarith
  have hexp_le : Real.exp (-(mainEffN δ : ℝ)) ≤ δ / 8 := by
    calc Real.exp (-(mainEffN δ : ℝ)) ≤ Real.exp (-Real.log (8 / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = δ / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hr_le : (mainSubspaceDim δ : ℝ) ≤ (mainEffN δ : ℝ) / 4000000000 := by
    rw [mainEffN_def, mainSubspaceDim_def]
    have hdiv : ((4000000000 * max 1 (Nat.ceil (Real.log (8 / δ))) : ℕ) : ℝ) / 4000000000 =
        (max 1 (Nat.ceil (Real.log (8 / δ))) : ℝ) := by push_cast; ring
    rw [hdiv]
    have hfl : Nat.floor (mainKappaE * Real.log (1 / δ)) ≤ Nat.ceil (Real.log (8 / δ)) := by
      refine Nat.floor_le_of_le ?_
      have h1 : mainKappaE * Real.log (1 / δ) ≤ Real.log (8 / δ) := by
        rw [mainKappaE_def]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 8 by norm_num)]
      exact h1.trans (Nat.le_ceil _)
    exact_mod_cast max_le_max le_rfl hfl
  have hlog_le_r : Real.log (1 / δ) ≤ 8000000000 * (mainSubspaceDim δ : ℝ) := by
    by_cases hbig : 2 ≤ mainKappaE * Real.log (1 / δ)
    · have hfl : mainKappaE * Real.log (1 / δ) - 1 ≤
          (Nat.floor (mainKappaE * Real.log (1 / δ)) : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      have hle_r : (Nat.floor (mainKappaE * Real.log (1 / δ)) : ℝ) ≤ (mainSubspaceDim δ : ℝ) := by
        rw [mainSubspaceDim_def]; exact_mod_cast le_max_right 1 _
      rw [mainKappaE_def] at hbig hfl hle_r
      linarith
    · push Not at hbig
      have h1r : (1 : ℝ) ≤ (mainSubspaceDim δ : ℝ) := by exact_mod_cast one_le_mainSubspaceDim δ
      rw [mainKappaE_def] at hbig
      linarith
  have hEff_le_r : (mainEffN δ : ℝ) ≤ (160000000000000000000 : ℝ) * (mainSubspaceDim δ : ℝ) := by
    linarith
  exact ⟨hlog1, hlog8, hEff_le, hexp_le, hr_le, hlog_le_r, hEff_le_r⟩

lemma quadForm_decomp {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) :
    quadForm S u = quadForm S (E.starProjection u) + quadForm S (Eᗮ.starProjection u) +
      2 * ⟪E.starProjection u, S.toEuclideanLin (Eᗮ.starProjection u)⟫ := by
  have hsum : u = E.starProjection u + Eᗮ.starProjection u := by
    have := Submodule.starProjection_add_starProjection_orthogonal (K := E) u
    exact this.symm
  conv_lhs => rw [hsum]
  exact quadForm_add_eq hS _ _

lemma block_size_bounds {N : ℕ} {B : ℝ} (hB : 8 ≤ B) (hN : B ≤ (N : ℝ)) :
    0 < N / 4 ∧ B / 8 ≤ ((N / 4 : ℕ) : ℝ) ∧ ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 ∧
      (N : ℝ) / 8 ≤ ((N / 4 : ℕ) : ℝ) := by
  have hN8 : 8 ≤ N := by exact_mod_cast hB.trans hN
  have hm_pos : 0 < N / 4 := by omega
  have h4m_le : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
  have hN_le : N ≤ 8 * (N / 4) := by omega
  have hm_le : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
    have : (4 : ℝ) * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4m_le
    linarith
  have hm_ge_N8 : (N : ℝ) / 8 ≤ ((N / 4 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ 8 * ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hN_le
    linarith
  exact ⟨hm_pos, by linarith, hm_le, hm_ge_N8⟩

/-! ### 3. Block-1 Combined Concentration on `Eᗮ` -/

lemma block1_ePerp_bad_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ δ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) (hpos : (TauCeti.covMatrix μ).PosDef)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hE_dim : Module.finrank ℝ E < d)
    (hm_ge : 40000 * (max κ 1) ^ 8 * Real.log (1 / δ) ≤ (m : ℝ)) :
    let ν := μ.map Eᗮ.starProjection
    let Sperp := TauCeti.covMatrix ν
    (Measure.pi fun _ : Fin m ↦ μ).real
      {x₁ : Fin m → EuclideanSpace ℝ (Fin d) |
        ¬ (opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) ≤
              covOpNormConst κ * opNorm Sperp *
                Real.sqrt (((Real.log (8 / δ)) + effectiveRank Sperp) / (m : ℝ)) ∧
           Sperp.trace / 2 ≤ traceMoMEst (Real.log (4 / δ)) (fun i ↦ Eᗮ.starProjection (x₁ i)) ∧
           traceMoMEst (Real.log (4 / δ)) (fun i ↦ Eᗮ.starProjection (x₁ i)) ≤ 2 * Sperp.trace ∧
           (oracleTheta κ / 2) * opNorm Sperp ≤
             opNormTrimmedProxy κ (fun i ↦ Eᗮ.starProjection (x₁ i)) ∧
           opNormTrimmedProxy κ (fun i ↦ Eᗮ.starProjection (x₁ i)) ≤
             (16 / oracleTheta κ ^ 2) * max (opNorm Sperp) (32 * Sperp.trace / (m : ℝ)))} ≤
      δ / 4 := by
  intro ν Sperp
  have : IsProbabilityMeasure μ := hL4.1
  have hL4_ν := satisfiesL4L2Equiv_map_starProjection hL4 Eᗮ
  have : IsProbabilityMeasure ν := hL4_ν.1
  have hcov_ν : Sperp = orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ :=
    covMatrix_map_starProjection hL4 Eᗮ
  have hSp_psd : Sperp.PosSemidef := TauCeti.posSemidef_covMatrix ν hL4_ν.memLp_two
  obtain ⟨hlog1, hlog8, _, _, _, _, _⟩ := log_bounds_of_le_exp_neg_one hδ0 hδ1
  have hEperp_pos : 0 < Module.finrank ℝ (Eᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    have hsum := Submodule.finrank_add_finrank_orthogonal E
    have hfd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    omega
  have hEperp_ne : ∃ v : EuclideanSpace ℝ (Fin d), v ∈ Eᗮ ∧ v ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : Eᗮ = ⊥ := (Submodule.eq_bot_iff Eᗮ).mpr fun v hv ↦ hall v hv
    rw [hbot, finrank_bot] at hEperp_pos; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hEperp_ne
  have hop_pos : 0 < opNorm Sperp := by
    have hq_pos : 0 < quadForm Sperp v₀ := by
      have hPu : (orthProjMatrix Eᗮ).toEuclideanLin v₀ = v₀ := by
        rw [orthProjMatrix_toEuclideanLin]
        exact Submodule.starProjection_mem_subspace_eq_self ⟨v₀, hv₀_mem⟩
      have hmul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)),
          (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := fun A B v ↦ by
        simp only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]; rfl
      have heq : quadForm Sperp v₀ = quadForm (TauCeti.covMatrix μ) v₀ := by
        rw [hcov_ν, quadForm_def, quadForm_def, hmul, hmul, hPu, orthProjMatrix_toEuclideanLin]
        have hsym : ⟪v₀, Eᗮ.starProjection ((TauCeti.covMatrix μ).toEuclideanLin v₀)⟫ =
            ⟪Eᗮ.starProjection v₀, (TauCeti.covMatrix μ).toEuclideanLin v₀⟫ :=
          (Eᗮ.starProjection_isSymmetric v₀ ((TauCeti.covMatrix μ).toEuclideanLin v₀)).symm
        rw [hsym, Submodule.starProjection_mem_subspace_eq_self ⟨v₀, hv₀_mem⟩]
      rw [heq]; exact quadForm_pos_of_posDef hpos hv₀_ne
    have hle := abs_inner_toEuclideanLin_le_opNorm Sperp v₀ v₀
    rw [← quadForm_def] at hle
    have hvn : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    by_contra h0; push Not at h0
    have hop0 : opNorm Sperp = 0 := le_antisymm h0 (opNorm_nonneg _)
    rw [hop0, zero_mul, zero_mul] at hle
    linarith [le_abs_self (quadForm Sperp v₀)]
  have htr_pos : 0 < Sperp.trace := by
    have hle : opNorm Sperp ≤ Sperp.trace := by
      rw [← orderedEigenvalue_one_eq_opNorm hd hSp_psd,
        ← sum_orderedEigenvalue_eq_trace hSp_psd.isHermitian]
      exact Finset.single_le_sum (f := fun i : Fin d ↦ orderedEigenvalue Sperp (i.1 + 1))
        (fun i _ ↦ orderedEigenvalue_nonneg hSp_psd _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    linarith
  have hproj_mp : MeasurePreserving (fun (x : Fin m → EuclideanSpace ℝ (Fin d)) i ↦
      Eᗮ.starProjection (x i)) (Measure.pi fun _ : Fin m ↦ μ) (Measure.pi fun _ : Fin m ↦ ν) :=
    ⟨measurable_pi_iff.mpr fun i ↦
      Eᗮ.starProjection.continuous.measurable.comp (measurable_pi_apply i),
      Measure.pi_map_pi (μ := fun _ : Fin m ↦ μ) fun _ ↦
        Eᗮ.starProjection.continuous.measurable.aemeasurable⟩
  set Pν := Measure.pi (fun _ : Fin m ↦ ν)
  set Pμ := Measure.pi (fun _ : Fin m ↦ μ)
  have hlog8_ge1 : 1 ≤ Real.log (8 / δ) := by
    have h1 : Real.log (1 / δ) ≤ Real.log (8 / δ) :=
      Real.log_le_log (by positivity) (by gcongr; norm_num)
    linarith
  set B₁ : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    {y | ¬ opNorm (covOpNormEst κ (Real.log (8 / δ)) y - Sperp) ≤
      covOpNormConst κ * opNorm Sperp *
        Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ))}
  set B₂ : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    {y | ¬ (Sperp.trace / 2 ≤ traceMoMEst (Real.log (4 / δ)) y ∧
      traceMoMEst (Real.log (4 / δ)) y ≤ 2 * Sperp.trace)}
  set B₃ : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    {y | ¬ ((oracleTheta κ / 2) * opNorm Sperp ≤ opNormTrimmedProxy κ y ∧
      opNormTrimmedProxy κ y ≤ (16 / oracleTheta κ ^ 2) *
        max (opNorm Sperp) (32 * Sperp.trace / (m : ℝ)))}
  have hB₁_le : Pν.real B₁ ≤ δ / 8 := by
    have hgood := abdalla_zhivotovskiy_covariance_estimator hd hm hL4_ν hlog8_ge1
    have hmeas : MeasurableSet B₁ᶜ := by
      have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ opNorm (M - Sperp)) := by
        simp_rw [opNorm_def]
        let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
          { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ)
            map_add' := map_add _, map_smul' := map_smul _ }
        exact continuous_norm.comp
          (L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
      have heq : B₁ᶜ = {y | opNorm (covOpNormEst κ (Real.log (8 / δ)) y - Sperp) ≤
          covOpNormConst κ * opNorm Sperp *
            Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ))} := by
        ext y; simp [B₁]
      rw [heq]
      exact measurableSet_le (hcont.measurable.comp (measurable_covOpNormEst κ _)) measurable_const
    have hcompl : Pν.real B₁ = 1 - Pν.real B₁ᶜ := by
      rw [← compl_compl B₁, probReal_compl_eq_one_sub hmeas, compl_compl]
    have hexp : Real.exp (-Real.log (8 / δ)) = δ / 8 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hB₁c : 1 - δ / 8 ≤ Pν.real B₁ᶜ := by
      rw [show B₁ᶜ = {y | opNorm (covOpNormEst κ (Real.log (8 / δ)) y - Sperp) ≤
          covOpNormConst κ * opNorm Sperp *
            Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ))} by
        ext y; simp [B₁]]
      linarith
    linarith
  have hlog4_le : Real.log (4 / δ) ≤ 4 * Real.log (1 / δ) :=
    (Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hlog8
  have hlog4_nn : 0 ≤ Real.log (4 / δ) := by
    have : (1 : ℝ) ≤ 4 / δ := by
      have := Real.exp_pos (-1)
      have hle : δ ≤ 1 := hδ1.trans (Real.exp_le_one_iff.mpr (by norm_num))
      rw [le_div_iff₀ hδ0]; linarith
    exact Real.log_nonneg this
  have hκ_le : κ ≤ max κ 1 := le_max_left _ _
  have hK1 : 1 ≤ max κ 1 := le_max_right _ _
  have hκ_nn : 0 ≤ κ := hL4.2.2.2.1
  have hB₂_le : Pν.real B₂ ≤ δ / 16 := by
    have hblk_le : (traceMoMBlocks (Real.log (4 / δ)) : ℝ) ≤ 50 * Real.log (1 / δ) := by
      rw [traceMoMBlocks_def]
      rcases le_total 1 (Nat.ceil (8 * (Real.log (4 / δ) + 2))) with hle | hge
      · rw [max_eq_right hle]
        have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * (Real.log (4 / δ) + 2))
        linarith
      · rw [max_eq_left hge]; push_cast; linarith
    have hm_req : (16 * κ ^ 4 + 1) * (traceMoMBlocks (Real.log (4 / δ)) : ℝ) ≤ (m : ℝ) := by
      have h1 : κ ^ 4 ≤ (max κ 1) ^ 8 := by
        calc κ ^ 4 ≤ (max κ 1) ^ 4 := pow_le_pow_left₀ hκ_nn hκ_le 4
          _ ≤ (max κ 1) ^ 8 := pow_le_pow_right₀ hK1 (by norm_num)
      have h2 : 16 * κ ^ 4 + 1 ≤ 17 * (max κ 1) ^ 8 := by
        have h3 : (1 : ℝ) ≤ (max κ 1) ^ 8 := one_le_pow₀ hK1
        linarith
      calc (16 * κ ^ 4 + 1) * (traceMoMBlocks (Real.log (4 / δ)) : ℝ)
          ≤ (17 * (max κ 1) ^ 8) * (50 * Real.log (1 / δ)) :=
            mul_le_mul h2 hblk_le (by positivity) (by positivity)
        _ = 850 * (max κ 1) ^ 8 * Real.log (1 / δ) := by ring
        _ ≤ (m : ℝ) := by linarith [show 0 ≤ (max κ 1) ^ 8 * Real.log (1 / δ) by positivity]
    have htr := traceMoMEst_compl hL4_ν htr_pos hm_req
    have hexp : (1 / 4 : ℝ) * Real.exp (-Real.log (4 / δ)) = δ / 16 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
    exact htr.trans_eq hexp
  have hB₃_le : Pν.real B₃ ≤ δ / 16 := by
    have hm_req : 512 * κ ^ 8 * (Real.log (4 / δ) + 3) ≤ (m : ℝ) := by
      have h1 : κ ^ 8 ≤ (max κ 1) ^ 8 := pow_le_pow_left₀ hκ_nn hκ_le 8
      calc 512 * κ ^ 8 * (Real.log (4 / δ) + 3)
          ≤ 512 * (max κ 1) ^ 8 * (7 * Real.log (1 / δ)) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        _ = 3584 * (max κ 1) ^ 8 * Real.log (1 / δ) := by ring
        _ ≤ (m : ℝ) := by linarith [show 0 ≤ (max κ 1) ^ 8 * Real.log (1 / δ) by positivity]
    have hop := opNormTrimmedProxy_compl hd hm hL4_ν hop_pos hm_req
    have hexp : (1 / 4 : ℝ) * Real.exp (-Real.log (4 / δ)) = δ / 16 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
    exact hop.trans_eq hexp
  have hB₁_meas : MeasurableSet B₁ := by
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ opNorm (M - Sperp)) := by
      simp_rw [opNorm_def]
      let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
        { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ)
          map_add' := map_add _, map_smul' := map_smul _ }
      exact continuous_norm.comp
        (L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    exact (measurableSet_le (hcont.measurable.comp (measurable_covOpNormEst κ _))
      measurable_const).compl
  have hB₂_meas : MeasurableSet B₂ :=
    ((measurableSet_le measurable_const (measurable_traceMoMEst _)).inter
      (measurableSet_le (measurable_traceMoMEst _) measurable_const)).compl
  have hB₃_meas : MeasurableSet B₃ :=
    ((measurableSet_le measurable_const (measurable_opNormTrimmedProxy κ)).inter
      (measurableSet_le (measurable_opNormTrimmedProxy κ) measurable_const)).compl
  have hsub : {x₁ : Fin m → EuclideanSpace ℝ (Fin d) |
        ¬ (opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) ≤
              covOpNormConst κ * opNorm Sperp *
                Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ)) ∧
           Sperp.trace / 2 ≤ traceMoMEst (Real.log (4 / δ)) (fun i ↦ Eᗮ.starProjection (x₁ i)) ∧
           traceMoMEst (Real.log (4 / δ)) (fun i ↦ Eᗮ.starProjection (x₁ i)) ≤ 2 * Sperp.trace ∧
           (oracleTheta κ / 2) * opNorm Sperp ≤
             opNormTrimmedProxy κ (fun i ↦ Eᗮ.starProjection (x₁ i)) ∧
           opNormTrimmedProxy κ (fun i ↦ Eᗮ.starProjection (x₁ i)) ≤
             (16 / oracleTheta κ ^ 2) * max (opNorm Sperp) (32 * Sperp.trace / (m : ℝ)))} ⊆
      (fun (x : Fin m → EuclideanSpace ℝ (Fin d)) i ↦ Eᗮ.starProjection (x i)) ⁻¹'
        (B₁ ∪ B₂ ∪ B₃) := by
    intro x₁ hx₁
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, B₁, B₂, B₃] at hx₁ ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨h1, h2a, h2b⟩, h3a, h3b⟩ := hnot
    apply hx₁
    refine ⟨?_, h2a, h2b, h3a, h3b⟩
    rw [projCovEstEPerp_def, show Real.log (δ / 8)⁻¹ = Real.log (8 / δ) by
      rw [inv_div]]
    exact h1
  calc Pμ.real _ ≤ Pμ.real ((fun x i ↦ Eᗮ.starProjection (x i)) ⁻¹' (B₁ ∪ B₂ ∪ B₃)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = Pν.real (B₁ ∪ B₂ ∪ B₃) :=
        hproj_mp.measureReal_preimage ((hB₁_meas.union hB₂_meas).union hB₃_meas).nullMeasurableSet
    _ ≤ Pν.real (B₁ ∪ B₂) + Pν.real B₃ := measureReal_union_le _ _
    _ ≤ Pν.real B₁ + Pν.real B₂ + Pν.real B₃ := by linarith [measureReal_union_le (μ := Pν) B₁ B₂]
    _ ≤ δ / 4 := by linarith

/-! ### 4. Unified Estimator on `E ∪ Eᗮ` (`prop:estimation_E_Eperp`) -/

/-- Unified directional variance estimator `ν̂(u, x)` on `E ∪ Eᗮ` for Proposition
`prop:estimation_E_Eperp` (`main.tex:876-888`), constructed by splitting the sample into two halves:
the first half estimates `σ²(u)` on `Eᗮ` via `quadForm (projCovEstEPerp E κ x₁ (exp (-n))) u` and
the second half estimates `σ²(u)` on `E` via the Median-of-Means estimator `momVarianceEst`. On
`E ∩ S^{d-1}`, `ν̂` returns the Median-of-Means variance estimate; on `Eᗮ ∩ S^{d-1}` (in
particular outside `E`), `ν̂` returns the projected quadratic-form variance estimate. -/
@[expose]
noncomputable def unifiedEEPerpEst {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (n : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let _ := Classical.propDecidable (u ∈ E)
  if u ∈ E then
    if hn : 1 ≤ n then
      let N₂ := N - N / 2
      let nb := 24576 * n
      have : NeZero nb := ⟨by omega⟩
      have hnm : nb * (N₂ / nb) ≤ N₂ := Nat.mul_div_le N₂ nb
      momVarianceEst hnm (secondHalfSample x) u
    else 0
  else
    quadForm (projCovEstEPerp E κ (firstHalfSample x) (Real.exp (-(n : ℝ)))) u

lemma unifiedEEPerpEst_def {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (n : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    unifiedEEPerpEst E κ n x u =
      let _ := Classical.propDecidable (u ∈ E)
      if u ∈ E then
        if hn : 1 ≤ n then
          let N₂ := N - N / 2
          let nb := 24576 * n
          have : NeZero nb := ⟨by omega⟩
          have hnm : nb * (N₂ / nb) ≤ N₂ := Nat.mul_div_le N₂ nb
          momVarianceEst hnm (secondHalfSample x) u
        else 0
      else
        quadForm (projCovEstEPerp E κ (firstHalfSample x) (Real.exp (-(n : ℝ)))) u := rfl

lemma unifiedEEPerpEst_nonneg {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (n : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ unifiedEEPerpEst E κ n x u := by
  classical
  rw [unifiedEEPerpEst_def]
  split_ifs with hE hn
  · have : NeZero (24576 * n) := ⟨by omega⟩
    exact momVarianceEst_nonneg _ _ _
  · exact le_rfl
  · exact quadForm_nonneg_of_posSemidef (posSemidef_projCovEstEPerp _ _ _ _) u

lemma measurable_unifiedEEPerpEst_apply {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ unifiedEEPerpEst E κ n x u) := by
  classical
  rw [show (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ unifiedEEPerpEst E κ n x u) = fun x ↦
      if u ∈ E then
        if hn : 1 ≤ n then
          let N₂ := N - N / 2
          let nb := 24576 * n
          have : NeZero nb := ⟨by omega⟩
          have hnm : nb * (N₂ / nb) ≤ N₂ := Nat.mul_div_le N₂ nb
          momVarianceEst hnm (secondHalfSample x) u
        else 0
      else
        quadForm (projCovEstEPerp E κ (firstHalfSample x) (Real.exp (-(n : ℝ)))) u from
    funext fun x ↦ unifiedEEPerpEst_def E κ n x u]
  by_cases hE : u ∈ E
  · simp only [hE, ↓reduceIte]
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceDIte]
      have : NeZero (24576 * n) := ⟨by omega⟩
      have hsec : Measurable (secondHalfSample (α := EuclideanSpace ℝ (Fin d)) (N := N)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have hmap : Measurable (fun (y : Fin (N - N / 2) → EuclideanSpace ℝ (Fin d))
          (j : Fin (24576 * n)) (i : Fin ((N - N / 2) / (24576 * n))) ↦
            ⟪y (varBlockIdx (Nat.mul_div_le (N - N / 2) (24576 * n)) j i), u⟫ ^ 2) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
          ((continuous_id.inner continuous_const).pow 2).measurable.comp (measurable_pi_apply _)
      have heq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
            momVarianceEst (Nat.mul_div_le (N - N / 2) (24576 * n)) (secondHalfSample x) u) =
          fun x ↦ ProbabilityTheory.medianOfMeans
            (fun j i ↦ ⟪secondHalfSample x (varBlockIdx _ j i), u⟫ ^ 2) :=
        funext fun x ↦ momVarianceEst_def _ _ _
      rw [heq]
      exact (ProbabilityTheory.measurable_medianOfMeans.comp hmap).comp hsec
    · simp only [hn, ↓reduceDIte]; exact measurable_const
  · simp only [hE, ↓reduceIte]
    have hfst : Measurable (firstHalfSample (α := EuclideanSpace ℝ (Fin d)) (N := N)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hquad_meas : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ quadForm M u) := by
      have heq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ quadForm M u) =
          fun M ↦ ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) M) u⟫ := funext fun M ↦ by
        rw [quadForm_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
      rw [heq]
      let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) M) u⟫
          map_add' := fun A B ↦ by simp [map_add, inner_add_right]
          map_smul' := fun c A ↦ by simp [map_smul, inner_smul_right] }
      exact L.continuous_of_finiteDimensional.measurable
    exact hquad_meas.comp ((measurable_projCovEstEPerp E κ _).comp hfst)

lemma unifiedEEPerpEst_eq_of_mem_E_perp {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ) (n : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ subspaceUnitSphere Eᗮ) :
    unifiedEEPerpEst E κ n x u =
      quadForm (projCovEstEPerp E κ (firstHalfSample x) (Real.exp (-(n : ℝ)))) u := by
  have hu_norm : ‖u‖ = 1 := (mem_subspaceUnitSphere_iff.mp hu).1
  have hu_perp : u ∈ Eᗮ := (mem_subspaceUnitSphere_iff.mp hu).2
  have hu_not_E : u ∉ E := fun huE ↦ by
    have h0 : ⟪u, u⟫ = 0 := (Submodule.mem_orthogonal E u).mp hu_perp u huE
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow] at h0
    norm_num at h0
  rw [unifiedEEPerpEst_def]
  dsimp only
  split_ifs
  rfl

lemma unifiedEEPerpEst_eq_of_mem_E {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (κ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (huE : u ∈ E) :
    have : NeZero (24576 * n) := ⟨by omega⟩
    unifiedEEPerpEst E κ n x u =
      momVarianceEst (Nat.mul_div_le (N - N / 2) (24576 * n)) (secondHalfSample x) u := by
  rw [unifiedEEPerpEst_def]
  dsimp only
  split_ifs
  rfl

private lemma measurePreserving_halfSplit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (N : ℕ) :
    MeasurePreserving (fun x : Fin N → α ↦ (firstHalfSample x, secondHalfSample x))
      (Measure.pi (fun _ : Fin N ↦ μ))
      ((Measure.pi (fun _ : Fin (N / 2) ↦ μ)).prod
        (Measure.pi (fun _ : Fin (N - N / 2) ↦ μ))) := by
  let p : Fin N → Prop := fun i ↦ i.1 < N / 2
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ μ) p
  let e1 : Fin (N / 2) ↪ {i : Fin N // p i} :=
    ⟨fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩, fun a b h ↦ Fin.ext (by
      have := congrArg (fun z : {i : Fin N // p i} ↦ z.1.1) h; simpa using this)⟩
  let e2 : Fin (N - N / 2) ↪ {i : Fin N // ¬ p i} :=
    ⟨fun i ↦ ⟨⟨N / 2 + i.1, by omega⟩, by simp [p]⟩, fun a b h ↦ Fin.ext (by
      have := congrArg (fun z : {i : Fin N // ¬ p i} ↦ z.1.1) h; dsimp at this; omega)⟩
  exact ((TauCeti.measurePreserving_pi_comp_embedding (fun _ : {i : Fin N // p i} ↦ μ) e1).prod
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : {i : Fin N // ¬ p i} ↦ μ) e2)).comp h1

/-- **Proposition `prop:estimation_E_Eperp`** (`main.tex:876-888`): given a subspace `E ⊆ ℝ^d` of
dimension `r = Module.finrank ℝ E` satisfying `1 ≤ r ≤ d`, `κE * n ≤ r ≤ n / 4000000000` (with
`1 ≤ n`, `49153 * n ≤ N`), and the Lemma `lem:construction_E_Eperp` bound
`∀ u ∈ Eᗮ ∩ S^{d-1}, σ²(u) ≤ κ₄ λ_r`, the single non-negative measurable estimator
`ν̂ := unifiedEEPerpEst E κ n` simultaneously achieves **both** (1) on `Eᗮ ∩ S^{d-1}` and (2) on
`E ∩ S^{d-1}` on a single event of `μ^N`-probability at least `1 - 2 * exp (-n)`:
1. `∀ u ∈ Eᗮ ∩ S^{d-1}, |ν̂(x, u) - σ²(u)| ≤`
   `2 * estimationEPerpConst κ κ₄ κE * √(λ_r * tailEigenSum Σ ((r + 1) / 2) / N)`.
2. `∀ u ∈ E ∩ S^{d-1}, |ν̂(x, u) - σ²(u)| ≤ (1256 * κ^2) * σ²(u) * √(n / N)`. -/
theorem estimation_on_E_and_E_perp {d N n : ℕ} (hd : 0 < d) (hn : 1 ≤ n)
    (hN : 49153 * n ≤ N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {κ₄ κE : ℝ} (hκ₄ : 1 ≤ κ₄) (hκE : 0 < κE)
    (hr1 : 1 ≤ Module.finrank ℝ E)
    (hr_lo : κE * (n : ℝ) ≤ (Module.finrank ℝ E : ℝ))
    (hr_hi : (Module.finrank ℝ E : ℝ) ≤ (n : ℝ) / 4000000000)
    (hE : ∀ u ∈ subspaceUnitSphere Eᗮ,
      marginalVar μ u ≤ κ₄ * orderedEigenvalue (TauCeti.covMatrix μ) (Module.finrank ℝ E)) :
    1 - 2 * Real.exp (-(n : ℝ)) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          (∀ u ∈ subspaceUnitSphere Eᗮ,
            |unifiedEEPerpEst E κ n x u - marginalVar μ u| ≤
              2 * estimationEPerpConst κ κ₄ κE *
                Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) (Module.finrank ℝ E) *
                  (tailEigenSum (TauCeti.covMatrix μ) ((Module.finrank ℝ E + 1) / 2) /
                    (N : ℝ)))) ∧
          (∀ u ∈ subspaceUnitSphere E,
            |unifiedEEPerpEst E κ n x u - marginalVar μ u| ≤
              (1256 * κ ^ 2) * marginalVar μ u * Real.sqrt ((n : ℝ) / (N : ℝ)))} := by
  have : IsProbabilityMeasure μ := hL4.1
  set r : ℕ := Module.finrank ℝ E
  have hrd : r ≤ d := (Submodule.finrank_le E).trans (by simp)
  set N₁ : ℕ := N / 2
  set N₂ : ℕ := N - N₁
  have hN₁_pos : 0 < N₁ := by omega
  have hN₂_pos : 0 < N₂ := by omega
  have hN₂_ge : 24576 * n ≤ N₂ := by omega
  have hN_le_4N₁ : (N : ℝ) ≤ 4 * (N₁ : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N / 2))
  have hN_le_2N₂ : (N : ℝ) ≤ 2 * (N₂ : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (N - N / 2))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₁_rpos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁_pos
  have hN₂_rpos : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂_pos
  set δ : ℝ := Real.exp (-(n : ℝ))
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hn))
  have hlog_inv : Real.log δ⁻¹ = (n : ℝ) := by
    rw [show δ⁻¹ = Real.exp (n : ℝ) by simp [δ, Real.exp_neg], Real.log_exp]
  have hr_ge : κE * Real.log δ⁻¹ ≤ (r : ℝ) := by rwa [hlog_inv]
  have hEperp := estimation_on_E_perp_quadForm hd hN₁_pos hL4 E hr1 hrd hκ₄ hκE hδ0 hδ1 hr_ge hE
  have hE_res := estimation_on_E hn hN₂_ge hL4 E hr_hi
  set Smat := TauCeti.covMatrix μ
  have hS_psd : Smat.PosSemidef := TauCeti.posSemidef_covMatrix μ hL4.memLp_two
  set lam_r : ℝ := orderedEigenvalue Smat r
  set tail_half : ℝ := tailEigenSum Smat ((r + 1) / 2)
  have hlam_tail_nn : 0 ≤ lam_r * tail_half :=
    mul_nonneg (orderedEigenvalue_nonneg hS_psd r) (tailEigenSum_nonneg hS_psd _)
  have hconst_nn : 0 ≤ estimationEPerpConst κ κ₄ κE := by
    rw [estimationEPerpConst_def]
    exact mul_nonneg (mul_nonneg (covOpNormConst_pos κ).le (by linarith)) (Real.sqrt_nonneg _)
  set G₁ : Set (Fin N₁ → EuclideanSpace ℝ (Fin d)) :=
    {x₁ | ∀ u ∈ subspaceUnitSphere Eᗮ,
      |quadForm (projCovEstEPerp E κ x₁ δ) u - marginalVar μ u| ≤
        estimationEPerpConst κ κ₄ κE * Real.sqrt (lam_r * (tail_half / (N₁ : ℝ)))}
  have : NeZero (24576 * n) := ⟨by omega⟩
  set hnm := Nat.mul_div_le N₂ (24576 * n)
  set G₂ : Set (Fin N₂ → EuclideanSpace ℝ (Fin d)) :=
    {x₂ | ∀ u ∈ E,
      |momVarianceEst hnm x₂ u - marginalVar μ u| ≤
        (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((n : ℝ) / (N₂ : ℝ))}
  set P₁ := Measure.pi (fun _ : Fin N₁ ↦ μ)
  set P₂ := Measure.pi (fun _ : Fin N₂ ↦ μ)
  set P_N := Measure.pi (fun _ : Fin N ↦ μ)
  have hprod_ge : 1 - 2 * δ ≤ (P₁.prod P₂).real (G₁ ×ˢ G₂) := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
    have hδ_lt1 : δ < 1 := hδ1.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
    have hmul := mul_le_mul hEperp hE_res (sub_nonneg.mpr hδ_lt1.le) (by positivity)
    have hsq : (1 - δ) * (1 - δ) = 1 - 2 * δ + δ ^ 2 := by ring
    linarith [sq_nonneg δ]
  have hsub : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
        (firstHalfSample x, secondHalfSample x)) ⁻¹' (G₁ ×ˢ G₂) ⊆
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        (∀ u ∈ subspaceUnitSphere Eᗮ,
          |unifiedEEPerpEst E κ n x u - marginalVar μ u| ≤
            2 * estimationEPerpConst κ κ₄ κE *
              Real.sqrt (lam_r * (tail_half / (N : ℝ)))) ∧
        (∀ u ∈ subspaceUnitSphere E,
          |unifiedEEPerpEst E κ n x u - marginalVar μ u| ≤
            (1256 * κ ^ 2) * marginalVar μ u * Real.sqrt ((n : ℝ) / (N : ℝ)))} := by
    intro x ⟨hx₁, hx₂⟩
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [unifiedEEPerpEst_eq_of_mem_E_perp E κ n x hu]
      have h1 := hx₁ u hu
      have hN₁_div : (N₁ : ℝ)⁻¹ ≤ 4 * (N : ℝ)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hN₁_rpos]
        calc (1 : ℝ) = (N : ℝ) * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hN_pos.ne').symm
          _ ≤ (4 * (N₁ : ℝ)) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hN_le_4N₁ (inv_nonneg.mpr hN_pos.le)
          _ = 4 * (N : ℝ)⁻¹ * (N₁ : ℝ) := by ring
      have hrat : Real.sqrt (lam_r * (tail_half / (N₁ : ℝ))) ≤
          2 * Real.sqrt (lam_r * (tail_half / (N : ℝ))) := by
        calc Real.sqrt (lam_r * (tail_half / (N₁ : ℝ)))
            = Real.sqrt ((lam_r * tail_half) * (N₁ : ℝ)⁻¹) := by
              congr 1; rw [div_eq_mul_inv]; ring
          _ ≤ Real.sqrt ((lam_r * tail_half) * (4 * (N : ℝ)⁻¹)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hN₁_div hlam_tail_nn)
          _ = Real.sqrt (2 ^ 2 * (lam_r * (tail_half / (N : ℝ)))) := by
              congr 1; rw [div_eq_mul_inv]; ring
          _ = 2 * Real.sqrt (lam_r * (tail_half / (N : ℝ))) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      calc |quadForm (projCovEstEPerp E κ (firstHalfSample x) δ) u - marginalVar μ u|
          ≤ estimationEPerpConst κ κ₄ κE * Real.sqrt (lam_r * (tail_half / (N₁ : ℝ))) := h1
        _ ≤ estimationEPerpConst κ κ₄ κE * (2 * Real.sqrt (lam_r * (tail_half / (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left hrat hconst_nn
        _ = 2 * estimationEPerpConst κ κ₄ κE * Real.sqrt (lam_r * (tail_half / (N : ℝ))) := by ring
    · have huE : u ∈ E := (mem_subspaceUnitSphere_iff.mp hu).2
      rw [unifiedEEPerpEst_eq_of_mem_E E κ hn x huE]
      have h2 := hx₂ u huE
      have hN₂_div : (N₂ : ℝ)⁻¹ ≤ 4 * (N : ℝ)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hN₂_rpos]
        calc (1 : ℝ) = (N : ℝ) * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hN_pos.ne').symm
          _ ≤ (2 * (N₂ : ℝ)) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hN_le_2N₂ (inv_nonneg.mpr hN_pos.le)
          _ ≤ (4 * (N₂ : ℝ)) * (N : ℝ)⁻¹ := by gcongr; linarith
          _ = 4 * (N : ℝ)⁻¹ * (N₂ : ℝ) := by ring
      have hrat : Real.sqrt ((n : ℝ) / (N₂ : ℝ)) ≤ 2 * Real.sqrt ((n : ℝ) / (N : ℝ)) := by
        calc Real.sqrt ((n : ℝ) / (N₂ : ℝ))
            = Real.sqrt ((n : ℝ) * (N₂ : ℝ)⁻¹) := by rw [div_eq_mul_inv]
          _ ≤ Real.sqrt ((n : ℝ) * (4 * (N : ℝ)⁻¹)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hN₂_div (Nat.cast_nonneg n))
          _ = Real.sqrt (2 ^ 2 * ((n : ℝ) / (N : ℝ))) := by
              congr 1; rw [div_eq_mul_inv]; ring
          _ = 2 * Real.sqrt ((n : ℝ) / (N : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hcoeff_nn : 0 ≤ (628 * κ ^ 2) * marginalVar μ u :=
        mul_nonneg (by positivity) (marginalVar_nonneg μ u)
      calc |momVarianceEst hnm (secondHalfSample x) u - marginalVar μ u|
          ≤ (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((n : ℝ) / (N₂ : ℝ)) := h2
        _ ≤ (628 * κ ^ 2) * marginalVar μ u * (2 * Real.sqrt ((n : ℝ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hrat hcoeff_nn
        _ = (1256 * κ ^ 2) * marginalVar μ u * Real.sqrt ((n : ℝ) / (N : ℝ)) := by ring
  have hmeas_G₁ : MeasurableSet G₁ := by
    obtain ⟨D₁, hD₁_sub, hD₁_count, hD₁_dense⟩ :=
      exists_countable_dense_subset (subspaceUnitSphere Eᗮ)
    let R₁ : ℝ := estimationEPerpConst κ κ₄ κE * Real.sqrt (lam_r * (tail_half / (N₁ : ℝ)))
    have heq : G₁ = ⋂ u ∈ D₁, {x₁ : Fin N₁ → EuclideanSpace ℝ (Fin d) |
        |quadForm (projCovEstEPerp E κ x₁ δ) u - marginalVar μ u| ≤ R₁} := by
      ext x₁; simp only [G₁, R₁, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hx u hu; exact hx u (hD₁_sub hu)
      · intro hx u hu
        have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
            |quadForm (projCovEstEPerp E κ x₁ δ) v - marginalVar μ v|) := by
          have hq1 : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
              quadForm (projCovEstEPerp E κ x₁ δ) v) := by
            simp_rw [quadForm_def]
            exact continuous_id.inner ((Matrix.toEuclideanCLM (𝕜 :=
              ℝ) _).continuous.comp continuous_id)
          have hq2 : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ marginalVar μ v) := by
            have hrew : (fun v : EuclideanSpace ℝ (Fin d) ↦ marginalVar μ v) =
                fun v ↦ ⟪v, Smat.toEuclideanLin v⟫ := funext fun v ↦ by
              rw [marginalVar_eq_quadForm_covMatrix hL4.memLp_two hL4.2.2.1, quadForm_def]
            rw [hrew]
            exact continuous_id.inner ((Matrix.toEuclideanCLM (𝕜 :=
              ℝ) Smat).continuous.comp continuous_id)
          exact (hq1.sub hq2).abs
        exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr
          (fun v hv ↦ hx v hv) (hD₁_dense hu)
    rw [heq]
    refine MeasurableSet.biInter hD₁_count fun u _ ↦ ?_
    have hq_meas : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ quadForm M u) := by
      have heq' : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ quadForm M u) =
          fun M ↦ ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) M) u⟫ := funext fun M ↦ by
        rw [quadForm_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
      rw [heq']
      let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M ↦ ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) M) u⟫
          map_add' := fun A B ↦ by simp [map_add, inner_add_right]
          map_smul' := fun c A ↦ by simp [map_smul, inner_smul_right] }
      exact L.continuous_of_finiteDimensional.measurable
    exact measurableSet_le
      (continuous_abs.measurable.comp ((hq_meas.comp (measurable_projCovEstEPerp E κ δ)).sub
        measurable_const))
      measurable_const
  have hmeas_G₂ : MeasurableSet G₂ := by
    obtain ⟨D₂, hD₂_sub, hD₂_count, hD₂_dense⟩ :=
      exists_countable_dense_subset (E : Set (EuclideanSpace ℝ (Fin d)))
    set R₂ : ℝ := (628 * κ ^ 2) * Real.sqrt ((n : ℝ) / (N₂ : ℝ))
    have heq : G₂ = ⋂ u ∈ D₂, {x₂ : Fin N₂ → EuclideanSpace ℝ (Fin d) |
        |momVarianceEst hnm x₂ u - marginalVar μ u| ≤ R₂ * marginalVar μ u} := by
      ext x₂; simp only [G₂, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hx u hu; exact (hx u (hD₂_sub hu)).trans_eq (by dsimp only [R₂]; ring)
      · intro hx u huE
        have hcont_mom : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
            momVarianceEst hnm x₂ v) := by
          let C : ℝ := ∑ k : Fin N₂, ‖x₂ k‖ ^ 2
          have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          refine Metric.continuous_iff.mpr fun v₀ ε hε ↦ ?_
          set Mv := C * (‖v₀‖ + 1) + C
          have hMv_nn : 0 ≤ Mv := by dsimp only [Mv]; positivity
          refine ⟨min 1 (ε / (2 * (Mv + 1))), lt_min zero_lt_one (by positivity), fun v hv ↦ ?_⟩
          have hv1 : dist v v₀ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
          have hv2 : dist v v₀ < ε / (2 * (Mv + 1)) := lt_of_lt_of_le hv (min_le_right _ _)
          have hv_norm : ‖v‖ ≤ ‖v₀‖ + 1 := by
            have := norm_sub_norm_le v v₀
            rw [← dist_eq_norm] at this
            linarith [hv1]
          have hdiff : ∀ j i,
              |⟪x₂ (varBlockIdx hnm j i), v⟫ ^ 2 - ⟪x₂ (varBlockIdx hnm j i), v₀⟫ ^ 2| ≤
                2 * Mv * dist v v₀ := fun j i ↦ by
            set y := x₂ (varBlockIdx hnm j i)
            have hy_sq : ‖y‖ ^ 2 ≤ C :=
              Finset.single_le_sum (f := fun k : Fin N₂ ↦ ‖x₂ k‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
            have h1 : |⟪y, v - v₀⟫| ≤ ‖y‖ * dist v v₀ := by
              rw [dist_eq_norm]; exact abs_real_inner_le_norm y (v - v₀)
            have h2 : |⟪y, v + v₀⟫| ≤ ‖y‖ * (2 * (‖v₀‖ + 1)) := by
              calc |⟪y, v + v₀⟫| ≤ ‖y‖ * ‖v + v₀‖ := abs_real_inner_le_norm y (v + v₀)
                _ ≤ ‖y‖ * (‖v‖ + ‖v₀‖) :=
                  mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
                _ ≤ ‖y‖ * (2 * (‖v₀‖ + 1)) :=
                  mul_le_mul_of_nonneg_left (by linarith [hv_norm]) (norm_nonneg _)
            have hid : ⟪y, v⟫ ^ 2 - ⟪y, v₀⟫ ^ 2 = ⟪y, v - v₀⟫ * ⟪y, v + v₀⟫ := by
              rw [inner_sub_right, inner_add_right]; ring
            rw [hid, abs_mul]
            calc |⟪y, v - v₀⟫| * |⟪y, v + v₀⟫|
                ≤ (‖y‖ * dist v v₀) * (‖y‖ * (2 * (‖v₀‖ + 1))) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = 2 * (‖y‖ ^ 2 * (‖v₀‖ + 1)) * dist v v₀ := by ring
              _ ≤ 2 * (C * (‖v₀‖ + 1)) * dist v v₀ := by gcongr
              _ ≤ 2 * Mv * dist v v₀ := by
                  gcongr; dsimp only [Mv]; linarith [hC_nn]
          rw [Real.dist_eq, momVarianceEst_def, momVarianceEst_def]
          have hlip :
              |medianOfMeans (fun j i ↦ ⟪x₂ (varBlockIdx hnm j i), v⟫ ^ 2) -
                medianOfMeans (fun j i ↦ ⟪x₂ (varBlockIdx hnm j i), v₀⟫ ^ 2)| ≤
                  2 * Mv * dist v v₀ := by
            set y : Fin (24576 * n) → Fin (N₂ / (24576 * n)) → ℝ :=
              fun j i ↦ ⟪x₂ (varBlockIdx hnm j i), v⟫ ^ 2
            set y₀ : Fin (24576 * n) → Fin (N₂ / (24576 * n)) → ℝ :=
              fun j i ↦ ⟪x₂ (varBlockIdx hnm j i), v₀⟫ ^ 2
            by_cases hb : N₂ / (24576 * n) = 0
            · have hzero : ∀ (b : ℕ) (hb0 : b = 0) (f : Fin (24576 * n) → Fin b → ℝ),
                  medianOfMeans f = 0 := by
                rintro b rfl f
                exact ProbabilityTheory.medianOfMeans_zero_right f
              rw [hzero _ hb y, hzero _ hb y₀, sub_self, abs_zero]
              positivity
            · have : NeZero (N₂ / (24576 * n)) := ⟨hb⟩
              have hle_up : ∀ j i, y j i ≤ y₀ j i + 2 * Mv * dist v v₀ := fun j i ↦ by
                have h := (abs_le.mp (hdiff j i)).2
                dsimp only [y, y₀]; linarith
              have hle_lo : ∀ j i, y₀ j i + (-(2 * Mv * dist v v₀)) ≤ y j i := fun j i ↦ by
                have h := (abs_le.mp (hdiff j i)).1
                dsimp only [y, y₀]; linarith
              have hup : medianOfMeans y ≤ medianOfMeans y₀ + 2 * Mv * dist v v₀ := by
                have h := ProbabilityTheory.medianOfMeans_mono hle_up
                rwa [ProbabilityTheory.medianOfMeans_add_const] at h
              have hlo : medianOfMeans y₀ + (-(2 * Mv * dist v v₀)) ≤ medianOfMeans y := by
                have h := ProbabilityTheory.medianOfMeans_mono hle_lo
                rwa [ProbabilityTheory.medianOfMeans_add_const] at h
              exact abs_le.mpr ⟨by linarith, by linarith⟩
          calc |medianOfMeans (fun j i ↦ ⟪x₂ (varBlockIdx hnm j i), v⟫ ^ 2) -
                  medianOfMeans (fun j i ↦ ⟪x₂ (varBlockIdx hnm j i), v₀⟫ ^ 2)|
              ≤ 2 * Mv * dist v v₀ := hlip
            _ ≤ 2 * (Mv + 1) * dist v v₀ := by gcongr; linarith [dist_nonneg (x := v) (y := v₀)]
            _ < 2 * (Mv + 1) * (ε / (2 * (Mv + 1))) :=
                mul_lt_mul_of_pos_left hv2 (by linarith [hMv_nn])
            _ = ε := mul_div_cancel₀ ε (by positivity)
        have hcont_var : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ marginalVar μ v) := by
          have hrew : (fun v : EuclideanSpace ℝ (Fin d) ↦ marginalVar μ v) =
              fun v ↦ ⟪v, Smat.toEuclideanLin v⟫ := funext fun v ↦ by
            rw [marginalVar_eq_quadForm_covMatrix hL4.memLp_two hL4.2.2.1, quadForm_def]
          rw [hrew]
          exact continuous_id.inner ((Matrix.toEuclideanCLM (𝕜 :=
            ℝ) Smat).continuous.comp continuous_id)
        have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
            |momVarianceEst hnm x₂ v - marginalVar μ v| - R₂ * marginalVar μ v) :=
          ((hcont_mom.sub hcont_var).abs).sub (continuous_const.mul hcont_var)
        have hcl : ∀ v ∈ closure D₂,
            |momVarianceEst hnm x₂ v - marginalVar μ v| - R₂ * marginalVar μ v ≤ 0 :=
          (isClosed_le hcont continuous_const).closure_subset_iff.mpr
            (fun v hv ↦ by simp only [Set.mem_ofPred_eq, sub_nonpos]; exact hx v hv)
        have hres := hcl u (hD₂_dense huE)
        linarith [show R₂ * marginalVar μ u =
          (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((n : ℝ) / (N₂ : ℝ)) by
          dsimp only [R₂]; ring]
    rw [heq]
    refine MeasurableSet.biInter hD₂_count fun u _ ↦ ?_
    have hmap : Measurable (fun (y : Fin N₂ → EuclideanSpace ℝ (Fin d))
        (j : Fin (24576 * n)) (i : Fin (N₂ / (24576 * n))) ↦
          ⟪y (varBlockIdx hnm j i), u⟫ ^ 2) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
        ((continuous_id.inner continuous_const).pow 2).measurable.comp (measurable_pi_apply _)
    have hmom_meas : Measurable (fun x₂ : Fin N₂ → EuclideanSpace ℝ (Fin d) ↦
        momVarianceEst hnm x₂ u) := by
      have heq' : (fun x₂ : Fin N₂ → EuclideanSpace ℝ (Fin d) ↦ momVarianceEst hnm x₂ u) =
          fun x₂ ↦ ProbabilityTheory.medianOfMeans
            (fun j i ↦ ⟪x₂ (varBlockIdx hnm j i), u⟫ ^ 2) :=
        funext fun x₂ ↦ momVarianceEst_def hnm x₂ u
      rw [heq']
      exact ProbabilityTheory.measurable_medianOfMeans.comp hmap
    exact measurableSet_le
      (continuous_abs.measurable.comp (hmom_meas.sub measurable_const))
      measurable_const
  calc 1 - 2 * Real.exp (-(n : ℝ)) = 1 - 2 * δ := rfl
    _ ≤ (P₁.prod P₂).real (G₁ ×ˢ G₂) := hprod_ge
    _ = P_N.real ((fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
          (firstHalfSample x, secondHalfSample x)) ⁻¹' (G₁ ×ˢ G₂)) :=
        ((measurePreserving_halfSplit (μ := μ) N).measureReal_preimage
          (hmeas_G₁.prod hmeas_G₂).nullMeasurableSet).symm
    _ ≤ P_N.real _ := measureReal_mono hsub (measure_ne_top _ _)

end Papers.arxiv_2402_08288
