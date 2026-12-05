module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/


public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.LowerBoundMinimax
public import Papers.arxiv_2402_08288.MainResultEst

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2402_08288.Chaining
import Papers.arxiv_2402_08288.CorrelationTerm
import Papers.arxiv_2402_08288.DistanceOracle
import Papers.arxiv_2402_08288.MainResultBounds
import Papers.arxiv_2402_08288.MainResultHelpers
import Papers.arxiv_2402_08288.OperatorNormEstimator
import Papers.arxiv_2402_08288.SmallBall
import Papers.arxiv_2402_08288.Spectral
import Papers.arxiv_2402_08288.VCRelativeDeviation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Main Result: Direction-Dependent Covariance Estimation

Assembly of Theorem `thm:main_result` (`main.tex:212-222`, under standing Assumption
`basic_assumption` and Remark `remark_N_large`) for Pedro Abdalla & Shahar Mendelson,
*Covariance estimation with direction dependence accuracy* (`arXiv:2402.08288`, *Probability Theory
and Related Fields*, 2025), proved completely under standard Lean axioms.

## Main declarations

* `main_result`: Theorem `thm:main_result` (`main.tex:212-222`), proving the uniform
  direction-dependent error bound over `u ∈ unitSphere d` with probability at least `1 - δ`.
* `remarkSampleConst`, `main_result_remark_N_large`: Remark `remark_N_large` (`main.tex:627`),
  matching the sample-size condition with the lower-bound index scale `strongTermIdxConst 0`.
* `satisfiesBasicAssumption_multivariateGaussian`, `main_result_nonvacuous_anisotropic`,
  `main_result_nonvacuous_diagCov`, `main_result_nonvacuous_stdGaussian`: intended-domain
  non-vacuity witnesses for isotropic and anisotropic centred Gaussian distributions.
-/

@[expose] public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal MatrixOrder

/-! ### 5. Main Result (Theorem `thm:main_result`) -/

/-- Auxiliary form of Theorem `thm:main_result` (`main.tex:212-222`) in the high-confidence regime
`δ ∈ (0, exp (-1)]` (`log (1 / δ) ≥ 1`). -/
private theorem main_result_le_exp_neg_one {d N : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ δ : ℝ}
    (hBasic : SatisfiesBasicAssumption μ κ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    (hN_ge : mainSampleConst κ *
      max (if mainSubspaceDim δ < d then
            tailEigenSum (TauCeti.covMatrix μ) (mainSubspaceDim δ) /
              orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ)
          else 0)
          (Real.log (1 / δ)) ≤ (N : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ unitSphere d,
            |quadForm (mainCovEstimator κ x δ - TauCeti.covMatrix μ) u| ≤
              mainUpperConst κ *
                (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                  max (marginalStd μ u)
                    (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ))) *
                    Real.sqrt (tailEigenSum (TauCeti.covMatrix μ)
                      ((mainSubspaceDim δ + 1) / 2) / (N : ℝ)))} := by
  have hL4 : SatisfiesL4L2Equiv μ κ := hBasic.1
  have hpos : (TauCeti.covMatrix μ).PosDef := hBasic.2.2.2
  have : IsProbabilityMeasure μ := hL4.1
  have hμ2 := hL4.memLp_two
  have hmean := hL4.2.2.1
  set Smat := TauCeti.covMatrix μ
  have hS_psd : Smat.PosSemidef := hpos.posSemidef
  have hκ1 : 1 ≤ κ := by
    have hv_ne : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠ 0 := by
      intro h; have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h
      simp at hc
    have hvp : 0 < marginalVar μ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) := by
      rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean]
      exact quadForm_pos_of_posDef hpos hv_ne
    exact one_le_of_satisfiesL4L2Equiv hL4 hvp
  have hmaxκ : max κ 1 = κ := max_eq_left hκ1
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  set r := mainSubspaceDim δ
  set nEff := mainEffN δ
  set nb := 24576 * nEff
  have hnEff1 : 1 ≤ nEff := one_le_mainEffN δ
  have : NeZero nb := ⟨by omega⟩
  set m := N / 4
  obtain ⟨hlog1, hlog8, hEff_le, hexp_nEff, hr_le_eff, hlog_le_r, _⟩ :=
    log_bounds_of_le_exp_neg_one hδ0 hδ1
  have hB_ge8 : 8 ≤ mainSampleConst κ *
      max (if r < d then tailEigenSum Smat r / orderedEigenvalue Smat r else 0)
        (Real.log (1 / δ)) := by
    rw [mainSampleConst_def, hmaxκ]
    have h1 : 1 ≤ κ ^ 8 := one_le_pow₀ hκ1
    have h2 : 1 ≤ max (if r < d then tailEigenSum Smat r / orderedEigenvalue Smat r else 0)
        (Real.log (1 / δ)) := hlog1.trans (le_max_right _ _)
    have hprod : 1 ≤ κ ^ 8 *
        max (if r < d then tailEigenSum Smat r / orderedEigenvalue Smat r else 0)
          (Real.log (1 / δ)) := by
      simpa [one_mul] using mul_le_mul h1 h2 zero_le_one (by positivity)
    linarith
  obtain ⟨hm_pos, hm_ge_B, _, hm_ge_N8⟩ := block_size_bounds hB_ge8 hN_ge
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) (hB_ge8.trans hN_ge)
  have hm_ge_log : (100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ) ≤ (m : ℝ) := by
    have h1 : (100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ) ≤
        (mainSampleConst κ / 8) * Real.log (1 / δ) := by
      rw [mainSampleConst_def, hmaxκ]
      have : (0 : ℝ) ≤ κ ^ 8 * Real.log (1 / δ) := by positivity
      linarith
    have h2 : (mainSampleConst κ / 8) * Real.log (1 / δ) ≤
        (mainSampleConst κ / 8) *
          max (if r < d then tailEigenSum Smat r / orderedEigenvalue Smat r else 0)
            (Real.log (1 / δ)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [mainSampleConst_pos κ])
    linarith
  have hnb_le_m : nb ≤ m := by
    have h1 : (nb : ℝ) ≤ (m : ℝ) := by
      have hnb_eq : (nb : ℝ) = 24576 * (nEff : ℝ) := by dsimp only [nb]; push_cast; ring
      have hκ8 : (1 : ℝ) ≤ κ ^ 8 := one_le_pow₀ hκ1
      have hlog_nn : 0 ≤ Real.log (1 / δ) := zero_le_one.trans hlog1
      calc (nb : ℝ) = 24576 * (nEff : ℝ) := hnb_eq
        _ ≤ 24576 * (20000000000 * Real.log (1 / δ)) :=
            mul_le_mul_of_nonneg_left hEff_le (by norm_num)
        _ = (491520000000000 : ℝ) * 1 * Real.log (1 / δ) := by ring
        _ ≤ (100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog_nn
            exact mul_le_mul (by norm_num) hκ8 zero_le_one (by norm_num)
        _ ≤ (m : ℝ) := hm_ge_log
    exact_mod_cast h1
  set P_N := Measure.pi (fun _ : Fin N ↦ μ)
  set P_m := Measure.pi (fun _ : Fin m ↦ μ)
  by_cases hdr : d ≤ r
  · -- Low-dimensional regime `d ≤ r`: `estimation_on_E` on `⊤` suffices.
    have htop_dim : (Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : ℝ) ≤
        (nEff : ℝ) / 4000000000 := by
      have hfd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
      rw [finrank_top, hfd]
      exact (show (d : ℝ) ≤ (r : ℝ) by exact_mod_cast hdr).trans hr_le_eff
    have hE_top := estimation_on_E hnEff1 hnb_le_m hL4 (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      htop_dim
    have hrel_le_half : 628 * κ ^ 2 * Real.sqrt ((nEff : ℝ) / (m : ℝ)) ≤ 1 / 2 := by
      have hsq : (628 * κ ^ 2 * Real.sqrt ((nEff : ℝ) / (m : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hm_rpos]
        have hκ4 : κ ^ 4 ≤ κ ^ 8 := pow_le_pow_right₀ hκ1 (by norm_num)
        have h2 : (κ ^ 2) ^ 2 = κ ^ 4 := by ring
        rw [h2]
        have hlog_nn : 0 ≤ Real.log (1 / δ) := zero_le_one.trans hlog1
        calc (628 : ℝ) ^ 2 * κ ^ 4 * (nEff : ℝ)
            ≤ (628 : ℝ) ^ 2 * κ ^ 8 * (20000000000 * Real.log (1 / δ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hκ4 (by positivity)) hEff_le
                (Nat.cast_nonneg _) (by positivity)
          _ = (7887680000000000 : ℝ) * (κ ^ 8 * Real.log (1 / δ)) := by ring
          _ ≤ (1 / 4 : ℝ) * ((100000000000000000000 : ℝ) * (κ ^ 8 * Real.log (1 / δ))) := by
              have hnn : 0 ≤ κ ^ 8 * Real.log (1 / δ) := by positivity
              linarith
          _ = (1 / 2 : ℝ) ^ 2 * ((100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ)) := by ring
          _ ≤ (1 / 2 : ℝ) ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge_log (by positivity)
      exact le_of_sq_le_sq hsq (by norm_num)
    set G_top : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
      {x₂ | ∀ u ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        |momVarianceEst (Nat.mul_div_le m nb) x₂ u - marginalVar μ u| ≤
          (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((nEff : ℝ) / (m : ℝ))}
    have hsub : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ (split4 x).2.1) ⁻¹' G_top ⊆
        {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ unitSphere d,
          |quadForm (mainCovEstimator κ x δ - Smat) u| ≤
            mainUpperConst κ *
              (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                max (marginalStd μ u) (Real.sqrt (orderedEigenvalue Smat r)) *
                  Real.sqrt (tailEigenSum Smat ((r + 1) / 2) / (N : ℝ)))} := by
      intro x hx u hu
      simp only [Set.mem_preimage, G_top] at hx ⊢
      have hdr' : d ≤ mainSubspaceDim δ := hdr
      rw [mainCovEstimator_of_le_exp_neg_one κ x hδ1, mainCovEstimatorRaw_def]
      dsimp only
      simp only [hm_pos, hdr', ↓reduceIte, hmaxκ]
      set x₂ := (split4 x).2.1
      have hfeas : ∀ v ∈ unitSphere d,
          |quadForm Smat v - momVarianceEst (Nat.mul_div_le m nb) x₂ v| ≤
            1256 * κ ^ 2 * momVarianceEst (Nat.mul_div_le m nb) x₂ v *
              Real.sqrt ((nEff : ℝ) / (m : ℝ)) := fun v _ ↦ by
        rw [← marginalVar_eq_quadForm_covMatrix hμ2 hmean v, abs_sub_comm]
        have hv := hx v Submodule.mem_top
        have hhalf : |momVarianceEst (Nat.mul_div_le m nb) x₂ v - marginalVar μ v| ≤
            (1 / 2 : ℝ) * marginalVar μ v := by
          have h1 : (628 * κ ^ 2) * marginalVar μ v * Real.sqrt ((nEff : ℝ) / (m : ℝ)) =
              (628 * κ ^ 2 * Real.sqrt ((nEff : ℝ) / (m : ℝ))) * marginalVar μ v := by ring
          rw [h1] at hv
          exact hv.trans (mul_le_mul_of_nonneg_right hrel_le_half (marginalVar_nonneg _ _))
        have hmv_le : marginalVar μ v ≤ 2 * momVarianceEst (Nat.mul_div_le m nb) x₂ v := by
          linarith [(abs_le.mp hhalf).1, marginalVar_nonneg μ v]
        calc |momVarianceEst (Nat.mul_div_le m nb) x₂ v - marginalVar μ v|
            ≤ (628 * κ ^ 2) * marginalVar μ v * Real.sqrt ((nEff : ℝ) / (m : ℝ)) := hv
          _ ≤ (628 * κ ^ 2) * (2 * momVarianceEst (Nat.mul_div_le m nb) x₂ v) *
                Real.sqrt ((nEff : ℝ) / (m : ℝ)) := by gcongr
          _ = 1256 * κ ^ 2 * momVarianceEst (Nat.mul_div_le m nb) x₂ v *
                Real.sqrt ((nEff : ℝ) / (m : ℝ)) := by ring
      have hproj := abs_quadForm_weightedPsdProject_sub_le hS_psd hfeas hu
      refine hproj.trans ?_
      have hu_hi : momVarianceEst (Nat.mul_div_le m nb) x₂ u ≤ (3 / 2 : ℝ) * marginalVar μ u := by
        have hv := hx u Submodule.mem_top
        have h1 : (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((nEff : ℝ) / (m : ℝ)) =
            (628 * κ ^ 2 * Real.sqrt ((nEff : ℝ) / (m : ℝ))) * marginalVar μ u := by ring
        rw [h1] at hv
        have h2 := hv.trans (mul_le_mul_of_nonneg_right hrel_le_half (marginalVar_nonneg _ _))
        linarith [(abs_le.mp h2).2]
      have hsqrt_rat : Real.sqrt ((nEff : ℝ) / (m : ℝ)) ≤
          (400000 : ℝ) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
        have h1 : (nEff : ℝ) / (m : ℝ) ≤ (400000 : ℝ) ^ 2 * (Real.log (1 / δ) / (N : ℝ)) := by
          rw [div_le_iff₀ hm_rpos]
          have hmN_one : (8 : ℝ)⁻¹ ≤ (m : ℝ) / (N : ℝ) := by
            rw [← one_div, div_le_div_iff₀ (by norm_num) hN_rpos]; linarith
          have h3 : Real.log (1 / δ) / 8 ≤ (Real.log (1 / δ) / (N : ℝ)) * (m : ℝ) := by
            rw [div_eq_mul_inv (Real.log (1 / δ)) 8, div_mul_eq_mul_div, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left hmN_one (zero_le_one.trans hlog1)
          have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ (400000 : ℝ) ^ 2)
          linarith [hEff_le]
        calc Real.sqrt ((nEff : ℝ) / (m : ℝ))
            ≤ Real.sqrt ((400000 : ℝ) ^ 2 * (Real.log (1 / δ) / (N : ℝ))) := Real.sqrt_le_sqrt h1
          _ = (400000 : ℝ) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hcoef : (1507200000 : ℝ) * κ ^ 2 ≤ mainUpperConst κ := by
        rw [mainUpperConst_def, hmaxκ]
        have hθ_pos := oracleTheta_pos hκ_pos
        have hθ_le1 := (oracleTheta_lt_one hκ1).le
        have hκ₄_ge1 := one_le_subspaceKappa4 hκ1
        have hκ2_le4 : κ ^ 2 ≤ κ ^ 4 := pow_le_pow_right₀ hκ1 (by norm_num)
        have hθsq_le1 : oracleTheta κ ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ hθ_pos.le hθ_le1 2
        have hdiv_ge1 : (1 : ℝ) ≤ subspaceKappa4 κ / oracleTheta κ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hθ_pos)]; linarith
        have hdiv_sq : (1 : ℝ) ≤ (subspaceKappa4 κ / oracleTheta κ ^ 2) ^ 2 := one_le_pow₀ hdiv_ge1
        have hc1 : (1 : ℝ) ≤ covOpNormConst κ + 1 := by linarith [covOpNormConst_pos κ]
        have h12 :
            (1 : ℝ) ≤ (covOpNormConst κ + 1) * (subspaceKappa4 κ / oracleTheta κ ^ 2) ^ 2 := by
          simpa [one_mul] using mul_le_mul hc1 hdiv_sq zero_le_one (by linarith)
        have hkk : κ ^ 2 ≤
            (covOpNormConst κ + 1) * (subspaceKappa4 κ / oracleTheta κ ^ 2) ^ 2 * κ ^ 4 := by
          simpa [one_mul] using mul_le_mul h12 hκ2_le4 (sq_nonneg κ) (by positivity)
        have hnn : 0 ≤
            (covOpNormConst κ + 1) * (subspaceKappa4 κ / oracleTheta κ ^ 2) ^ 2 * κ ^ 4 := by
          positivity
        linarith
      have hvar_nn : 0 ≤ marginalVar μ u := marginalVar_nonneg μ u
      have htail_term_nn : 0 ≤ max (marginalStd μ u) (Real.sqrt (orderedEigenvalue Smat r)) *
          Real.sqrt (tailEigenSum Smat ((r + 1) / 2) / (N : ℝ)) :=
        mul_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_right _ _)) (Real.sqrt_nonneg _)
      calc 2 * (1256 * κ ^ 2 * momVarianceEst (Nat.mul_div_le m nb) x₂ u *
              Real.sqrt ((nEff : ℝ) / (m : ℝ)))
          ≤ 2 * (1256 * κ ^ 2 * ((3 / 2 : ℝ) * marginalVar μ u) *
              ((400000 : ℝ) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)))) := by gcongr
        _ = (1507200000 : ℝ) * κ ^ 2 *
              (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) := by ring
        _ ≤ mainUpperConst κ *
              (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ ≤ mainUpperConst κ *
              (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                max (marginalStd μ u) (Real.sqrt (orderedEigenvalue Smat r)) *
                  Real.sqrt (tailEigenSum Smat ((r + 1) / 2) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (mainUpperConst_pos κ).le
    have hprob_pre : P_m.real G_top = P_N.real
        ((fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ (split4 x).2.1) ⁻¹' G_top) := by
      have hpre_eq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ (split4 x).2.1) ⁻¹' G_top =
          split4 ⁻¹' (Set.univ ×ˢ (G_top ×ˢ Set.univ)) := by
        ext x; simp
      rw [hpre_eq, measureReal_split4_preimage μ N (Set.univ ×ˢ (G_top ×ˢ Set.univ)),
        measureReal_def, measureReal_def, Measure.prod_prod, Measure.prod_prod,
        measure_univ, measure_univ, one_mul, mul_one]
    have hprob_ge : 1 - δ ≤ P_m.real G_top := by linarith [hE_top, hexp_nEff]
    exact hprob_ge.trans (hprob_pre.le.trans (measureReal_mono hsub (measure_ne_top _ _)))
  · -- High-dimensional regime `r < d`: 4-way sample split with countable conditioning.
    push Not at hdr
    have hr_lt : r < d := hdr
    have hN_ge' : mainSampleConst κ *
        max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ)) ≤ (N : ℝ) := by
      simpa [hr_lt] using hN_ge
    set idx₀ : (Fin m → EuclideanSpace ℝ (Fin d)) → ℕ :=
      subspaceEstimatorIdx (oracleTheta κ) r
    have hidx₀_meas : Measurable idx₀ := measurable_subspaceEstimatorIdx (oracleTheta κ) r
    set E_of : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun k ↦ (rationalSubspace d r k)ᗮ
    set Good₀ : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
      {x₀ | ∀ u ∈ subspaceUnitSphere (subspaceEstimator (oracleTheta κ) r x₀)ᗮ,
        marginalVar μ u ≤ subspaceKappa4 κ * orderedEigenvalue Smat r}
    have hGood₀_compl : P_m.real Good₀ᶜ ≤ δ / 4 := by
      have hr1 : 1 ≤ r := one_le_mainSubspaceDim δ
      have hlam_r_pos : 0 < orderedEigenvalue Smat r := by
        have hHerm := hS_psd.isHermitian
        let j : Fin (Fintype.card (Fin d)) := ⟨r - 1, by simp [Fintype.card_fin]; omega⟩
        let i : Fin d := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))) j
        have heq : orderedEigenvalue Smat r = hHerm.eigenvalues i := by
          simp only [orderedEigenvalue_of_mem hHerm hr1 hr_lt.le, i, j,
            Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
        rw [heq]; exact hpos.eigenvalues_pos i
      have hsample0 : oracleSampleConst κ *
          ((r : ℝ) + tailEigenSum Smat r / orderedEigenvalue Smat r) ≤ (m : ℝ) := by
        have hr_le_log : (r : ℝ) ≤ Real.log (1 / δ) := by
          dsimp only [r]
          rw [mainSubspaceDim_def]
          rcases le_total 1 (Nat.floor (mainKappaE * Real.log (1 / δ))) with hle | hge
          · rw [max_eq_right hle]
            refine (Nat.floor_le (by rw [mainKappaE_def]; linarith)).trans ?_
            rw [mainKappaE_def]; linarith
          · rw [max_eq_left hge]; push_cast; exact hlog1
        have hosc : oracleSampleConst κ ≤ 400000 * κ ^ 8 := by
          rw [oracleSampleConst_def]
          have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hκ8_nn : 0 ≤ κ ^ 8 := by positivity
          calc 262144 * Real.sqrt 2 * κ ^ 8
              ≤ 262144 * (3 / 2 : ℝ) * κ ^ 8 :=
                mul_le_mul_of_nonneg_right (by linarith) hκ8_nn
            _ ≤ 400000 * κ ^ 8 := mul_le_mul_of_nonneg_right (by norm_num) hκ8_nn
        have hsum_le : (r : ℝ) + tailEigenSum Smat r / orderedEigenvalue Smat r ≤
            2 * max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ)) := by
          have h1 : tailEigenSum Smat r / orderedEigenvalue Smat r ≤
              max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ)) :=
            le_max_left _ _
          have h2 : (r : ℝ) ≤
              max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ)) :=
            hr_le_log.trans (le_max_right _ _)
          linarith
        have hsum_nn : 0 ≤ (r : ℝ) + tailEigenSum Smat r / orderedEigenvalue Smat r :=
          add_nonneg (Nat.cast_nonneg r) (div_nonneg (tailEigenSum_nonneg hS_psd r) hlam_r_pos.le)
        have h1 : oracleSampleConst κ *
            ((r : ℝ) + tailEigenSum Smat r / orderedEigenvalue Smat r) ≤
            (400000 * κ ^ 8) *
              (2 * max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ))) :=
          mul_le_mul hosc hsum_le hsum_nn (by positivity)
        have h2 : (400000 * κ ^ 8) *
              (2 * max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ))) ≤
            (mainSampleConst κ / 8) *
              max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ)) := by
          rw [mainSampleConst_def, hmaxκ]
          have hnn : 0 ≤ κ ^ 8 * max (tailEigenSum Smat r / orderedEigenvalue Smat r)
              (Real.log (1 / δ)) :=
            mul_nonneg (by positivity) ((zero_le_one.trans hlog1).trans (le_max_right _ _))
          linarith
        have h3 : (mainSampleConst κ / 8) *
              max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ)) ≤
            (m : ℝ) := by
          rw [div_mul_eq_mul_div]
          simpa [hr_lt] using hm_ge_B
        linarith
      have hdecomp := exists_subspace_decomposition hm_pos hL4 hr1 le_rfl hr_lt.le hlam_r_pos
        hsample0
      have hexp0 : 2 * Real.exp (-oracleTheta κ ^ 2 * (m : ℝ) / 16) ≤ δ / 4 := by
        have harg : Real.log (8 / δ) ≤ oracleTheta κ ^ 2 * (m : ℝ) / 16 := by
          have hθ_sq : oracleTheta κ ^ 2 * (m : ℝ) / 16 = (m : ℝ) / (4096 * κ ^ 8) := by
            rw [oracleTheta_def, inv_pow, mul_pow]; field_simp [hκ_pos.ne']; ring
          rw [hθ_sq, le_div_iff₀ (by positivity)]
          calc Real.log (8 / δ) * (4096 * κ ^ 8)
              ≤ (4 * Real.log (1 / δ)) * (4096 * κ ^ 8) :=
                mul_le_mul_of_nonneg_right hlog8 (by positivity)
            _ = 16384 * (κ ^ 8 * Real.log (1 / δ)) := by ring
            _ ≤ (100000000000000000000 : ℝ) * (κ ^ 8 * Real.log (1 / δ)) :=
                mul_le_mul_of_nonneg_right (by norm_num)
                  (mul_nonneg (by positivity) (zero_le_one.trans hlog1))
            _ = (100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ) := by ring
            _ ≤ (m : ℝ) := hm_ge_log
        have h1 : Real.exp (-oracleTheta κ ^ 2 * (m : ℝ) / 16) ≤ Real.exp (-Real.log (8 / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
        linarith
      have hGood₀_meas : MeasurableSet Good₀ := by
        have hset : Good₀ = ⋃ k : ℕ, (idx₀ ⁻¹' {k}) ∩
            {x₀ : Fin m → EuclideanSpace ℝ (Fin d) |
              ∀ u ∈ subspaceUnitSphere (E_of k)ᗮ,
                marginalVar μ u ≤ subspaceKappa4 κ * orderedEigenvalue Smat r} := by
          ext x₀
          simp only [Good₀, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff, E_of, idx₀, subspaceEstimator_def]
          exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
        rw [hset]
        exact MeasurableSet.iUnion fun k ↦
          (hidx₀_meas (measurableSet_singleton k)).inter (MeasurableSet.const _)
      rw [probReal_compl_eq_one_sub hGood₀_meas]
      linarith [hdecomp, hexp0]
    -- Combine Blocks 0–3 via `measureReal_prod_countable_good` + `measureReal_split4_preimage`.
    set Good₁ : ℕ → Set (Fin m → EuclideanSpace ℝ (Fin d)) := fun k ↦
      let E := E_of k
      let Sperp := orthProjMatrix Eᗮ * Smat * orthProjMatrix Eᗮ
      {x₁ | opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) ≤
              covOpNormConst κ * opNorm Sperp *
                Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ)) ∧
           Sperp.trace / 2 ≤ traceMoMEst (Real.log (4 / δ)) (fun i ↦ Eᗮ.starProjection (x₁ i)) ∧
           traceMoMEst (Real.log (4 / δ)) (fun i ↦ Eᗮ.starProjection (x₁ i)) ≤ 2 * Sperp.trace ∧
           (oracleTheta κ / 2) * opNorm Sperp ≤
             opNormTrimmedProxy κ (fun i ↦ Eᗮ.starProjection (x₁ i)) ∧
           opNormTrimmedProxy κ (fun i ↦ Eᗮ.starProjection (x₁ i)) ≤
             (16 / oracleTheta κ ^ 2) * max (opNorm Sperp) (32 * Sperp.trace / (m : ℝ))}
    set Good₂ : ℕ → Set (Fin m → EuclideanSpace ℝ (Fin d)) := fun k ↦
      {x₂ | ∀ u ∈ E_of k,
        |momVarianceEst (Nat.mul_div_le m nb) x₂ u - marginalVar μ u| ≤
          (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((nEff : ℝ) / (m : ℝ))}
    set Good₃ : ℕ → ℕ → Set (Fin m → EuclideanSpace ℝ (Fin d)) := fun k j ↦
      let E := E_of k
      let σHat := ratQuadStd (ratMatrixEnum d j)
      {x₃ | ∀ u ∈ unitSphere d,
        |correlationEst E σHat nEff x₃ u -
            ⟪E.starProjection u, Smat.toEuclideanLin (Eᗮ.starProjection u)⟫| ≤
          39500 * κ ^ 2 * marginalStd μ (E.starProjection u) *
            (Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) * Real.sqrt ((nEff : ℝ) / (m : ℝ)) +
              Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (m : ℝ)))}
    set Good₂₃ : ℕ → Set ((Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d))) :=
      fun k ↦ {p | p.1 ∈ Good₂ k ∧ p.2 ∈ Good₃ k (proxyIdx (Nat.mul_div_le m nb) (E_of k) p.1)}
    set Good₁₂₃ : ℕ → Set ((Fin m → EuclideanSpace ℝ (Fin d)) ×
        ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)))) :=
      fun k ↦ {q | q.1 ∈ Good₁ k ∧ q.2 ∈ Good₂₃ k}
    have hfinrank_Ek : ∀ k : ℕ, Module.finrank ℝ (E_of k) = r := fun k ↦ by
      have h1 := Submodule.finrank_add_finrank_orthogonal (rationalSubspace d r k)
      have h2 := finrank_rationalSubspace d r k
      have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
      dsimp only [E_of]; omega
    have hδ_le1 : δ ≤ 1 := hδ1.trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hGood₁₂₃_ge : ∀ k : ℕ,
        1 - δ / 2 ≤ (P_m.prod (P_m.prod P_m)).real (Good₁₂₃ k) := fun k ↦ by
      have hG1 : 1 - δ / 4 ≤ P_m.real (Good₁ k) := by
        have hE_lt : Module.finrank ℝ (E_of k) < d := by rw [hfinrank_Ek k]; exact hr_lt
        have hm_req : 40000 * (max κ 1) ^ 8 * Real.log (1 / δ) ≤ (m : ℝ) := by
          rw [hmaxκ]; linarith [hm_ge_log, show (0 : ℝ) ≤ κ ^ 8 * Real.log (1 / δ) by positivity]
        have hblk := block1_ePerp_bad_le hd hm_pos hL4 hpos hδ0 hδ1 (E_of k) hE_lt hm_req
        have hG1_meas : MeasurableSet (Good₁ k) := by
          set E := E_of k
          set Sperp := orthProjMatrix Eᗮ * Smat * orthProjMatrix Eᗮ
          have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ opNorm (M - Sperp)) := by
            simp_rw [opNorm_def]
            let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
                (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
              { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ)
                map_add' := map_add _, map_smul' := map_smul _ }
            exact continuous_norm.comp
              (L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
          have hproj_m : Measurable (fun (x : Fin m → EuclideanSpace ℝ (Fin d)) i ↦
              Eᗮ.starProjection (x i)) :=
            measurable_pi_iff.mpr fun i ↦
              Eᗮ.starProjection.continuous.measurable.comp (measurable_pi_apply i)
          exact (measurableSet_le
              (hcont.measurable.comp (measurable_projCovEstEPerp E κ (δ / 8)))
              measurable_const).inter
            ((measurableSet_le measurable_const ((measurable_traceMoMEst _).comp hproj_m)).inter
              ((measurableSet_le ((measurable_traceMoMEst _).comp hproj_m) measurable_const).inter
                ((measurableSet_le measurable_const
                    ((measurable_opNormTrimmedProxy κ).comp hproj_m)).inter
                  (measurableSet_le ((measurable_opNormTrimmedProxy κ).comp hproj_m)
                    measurable_const))))
        have hcompl : (Good₁ k)ᶜ =
            {x₁ : Fin m → EuclideanSpace ℝ (Fin d) |
              ¬ (opNorm (projCovEstEPerp (E_of k) κ x₁ (δ / 8) -
                    TauCeti.covMatrix (μ.map (E_of k)ᗮ.starProjection)) ≤
                  covOpNormConst κ *
                    opNorm (TauCeti.covMatrix (μ.map (E_of k)ᗮ.starProjection)) *
                    Real.sqrt ((Real.log (8 / δ) +
                      effectiveRank (TauCeti.covMatrix (μ.map (E_of k)ᗮ.starProjection))) /
                        (m : ℝ)) ∧
                (TauCeti.covMatrix (μ.map (E_of k)ᗮ.starProjection)).trace / 2 ≤
                  traceMoMEst (Real.log (4 / δ)) (fun i ↦ (E_of k)ᗮ.starProjection (x₁ i)) ∧
                traceMoMEst (Real.log (4 / δ)) (fun i ↦ (E_of k)ᗮ.starProjection (x₁ i)) ≤
                  2 * (TauCeti.covMatrix (μ.map (E_of k)ᗮ.starProjection)).trace ∧
                (oracleTheta κ / 2) *
                    opNorm (TauCeti.covMatrix (μ.map (E_of k)ᗮ.starProjection)) ≤
                  opNormTrimmedProxy κ (fun i ↦ (E_of k)ᗮ.starProjection (x₁ i)) ∧
                opNormTrimmedProxy κ (fun i ↦ (E_of k)ᗮ.starProjection (x₁ i)) ≤
                  (16 / oracleTheta κ ^ 2) *
                    max (opNorm (TauCeti.covMatrix (μ.map (E_of k)ᗮ.starProjection)))
                      (32 * (TauCeti.covMatrix (μ.map (E_of k)ᗮ.starProjection)).trace /
                        (m : ℝ)))} := by
          ext x₁
          simp only [Good₁, Set.mem_compl_iff, Set.mem_ofPred_eq,
            covMatrix_map_starProjection hL4 (E_of k)ᗮ]
          rfl
        have hle := hblk
        dsimp only at hle
        rw [← hcompl, probReal_compl_eq_one_sub hG1_meas] at hle
        linarith
      have hG23 : 1 - δ / 4 ≤ (P_m.prod P_m).real (Good₂₃ k) := by
        have hG2 : 1 - δ / 8 ≤ P_m.real (Good₂ k) := by
          have hr_sm : (Module.finrank ℝ (E_of k) : ℝ) ≤ (nEff : ℝ) / 4000000000 := by
            rw [hfinrank_Ek k]; exact hr_le_eff
          have hE := estimation_on_E hnEff1 hnb_le_m hL4 (E_of k) hr_sm
          linarith [hE, hexp_nEff]
        have hG3 : ∀ j : ℕ,
            (∃ x₂ ∈ Good₂ k, proxyIdx (Nat.mul_div_le m nb) (E_of k) x₂ = j) →
            1 - δ / 8 ≤ P_m.real (Good₃ k j) := fun j ⟨x₂, hx₂, hj_eq⟩ ↦ by
          have hrel_le_tenth : 628 * κ ^ 2 * Real.sqrt ((nEff : ℝ) / (m : ℝ)) ≤ 1 / 10 := by
            have hsq : (628 * κ ^ 2 * Real.sqrt ((nEff : ℝ) / (m : ℝ))) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
                div_le_iff₀ hm_rpos]
              have hκ4 : κ ^ 4 ≤ κ ^ 8 := pow_le_pow_right₀ hκ1 (by norm_num)
              have h2 : (κ ^ 2) ^ 2 = κ ^ 4 := by ring
              rw [h2]
              calc (628 : ℝ) ^ 2 * κ ^ 4 * (nEff : ℝ)
                  ≤ (628 : ℝ) ^ 2 * κ ^ 8 * (20000000000 * Real.log (1 / δ)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hκ4 (by positivity)) hEff_le
                      (Nat.cast_nonneg _) (by positivity)
                _ = (7887680000000000 : ℝ) * (κ ^ 8 * Real.log (1 / δ)) := by ring
                _ ≤ (1 / 100 : ℝ) * ((100000000000000000000 : ℝ) * (κ ^ 8 * Real.log (1 / δ))) := by
                    have hnn : 0 ≤ κ ^ 8 * Real.log (1 / δ) :=
                      mul_nonneg (by positivity) (zero_le_one.trans hlog1)
                    linarith
                _ = (1 / 10 : ℝ) ^ 2 *
                      ((100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ)) := by
                    ring
                _ ≤ (1 / 10 : ℝ) ^ 2 * (m : ℝ) :=
                    mul_le_mul_of_nonneg_left hm_ge_log (by positivity)
            exact le_of_sq_le_sq hsq (by norm_num)
          have hx₂_tenth : ∀ u ∈ E_of k,
              |momVarianceEst (Nat.mul_div_le m nb) x₂ u - marginalVar μ u| ≤
                (1 / 10 : ℝ) * marginalVar μ u := fun u hu ↦ by
            have h := hx₂ u hu
            have h1 : (628 * κ ^ 2) * marginalVar μ u * Real.sqrt ((nEff : ℝ) / (m : ℝ)) =
                (628 * κ ^ 2 * Real.sqrt ((nEff : ℝ) / (m : ℝ))) * marginalVar μ u := by ring
            rw [h1] at h
            exact h.trans (mul_le_mul_of_nonneg_right hrel_le_tenth (marginalVar_nonneg _ _))
          have hsand := ratQuadStd_sandwich_of_good (Nat.mul_div_le m nb) hμ2 hmean hpos (E_of k)
            hx₂_tenth
          rw [hj_eq] at hsand
          have h6r : 6 * Module.finrank ℝ (E_of k) ≤ nEff := by
            rw [hfinrank_Ek k]
            have hcast : (6 * r : ℝ) ≤ (nEff : ℝ) := by linarith
            exact_mod_cast hcast
          have h600 : 600 * nEff ≤ m := by omega
          have hcorr := estimation_correlation_term hnEff1 hL4 (E_of k) h6r h600
            (σHat := ratQuadStd (ratMatrixEnum d j))
            (fun c u hc _ ↦ ratQuadStd_smul _ hc u)
            (fun u _ ↦ ratQuadStd_neg _ u)
            (fun u hu ↦ (hsand u hu).1)
            (fun u hu ↦ (hsand u hu).2)
          linarith [hcorr, hexp_nEff]
        have hcond := measureReal_prod_countable_good P_m P_m
          (Good₁ := Good₂ k) (idx := proxyIdx (Nat.mul_div_le m nb) (E_of k))
          (measurable_proxyIdx _ _) (Good₂ := Good₃ k) (ε₁ := δ / 8) (ε₂ := δ / 8)
          (by positivity) (by positivity) (by linarith) hG2 hG3
        linarith
      have hrect : Good₁₂₃ k = Good₁ k ×ˢ Good₂₃ k := rfl
      rw [hrect, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]
      have hmul : (1 - δ / 4) * (1 - δ / 4) ≤ P_m.real (Good₁ k) * (P_m.prod P_m).real (Good₂₃ k) :=
        mul_le_mul hG1 hG23 (by linarith) (by positivity)
      have hsq : (1 - δ / 4) * (1 - δ / 4) = 1 - δ / 2 + (δ / 4) ^ 2 := by ring
      linarith [sq_nonneg (δ / 4)]
    have hGood₀_ge : 1 - δ / 4 ≤ P_m.real Good₀ := by
      have hGood₀_meas : MeasurableSet Good₀ := by
        have hset : Good₀ = ⋃ k : ℕ, (idx₀ ⁻¹' {k}) ∩
            {x₀ : Fin m → EuclideanSpace ℝ (Fin d) |
              ∀ u ∈ subspaceUnitSphere (E_of k)ᗮ,
                marginalVar μ u ≤ subspaceKappa4 κ * orderedEigenvalue Smat r} := by
          ext x₀
          simp only [Good₀, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff, E_of, idx₀, subspaceEstimator_def]
          exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
        rw [hset]
        exact MeasurableSet.iUnion fun k ↦
          (hidx₀_meas (measurableSet_singleton k)).inter (MeasurableSet.const _)
      rw [probReal_compl_eq_one_sub hGood₀_meas] at hGood₀_compl
      linarith
    have hjoint_ge : 1 - (3 / 4 : ℝ) * δ ≤
        (P_m.prod (P_m.prod (P_m.prod P_m))).real
          {p : (Fin m → EuclideanSpace ℝ (Fin d)) ×
            ((Fin m → EuclideanSpace ℝ (Fin d)) ×
              ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)))) |
            p.1 ∈ Good₀ ∧ p.2 ∈ Good₁₂₃ (idx₀ p.1)} := by
      have h := measureReal_prod_countable_good P_m (P_m.prod (P_m.prod P_m))
        (Good₁ := Good₀) (idx := idx₀) hidx₀_meas (Good₂ := Good₁₂₃)
        (ε₁ := δ / 4) (ε₂ := δ / 2) (by positivity) (by positivity) (by linarith)
        hGood₀_ge (fun k _ ↦ hGood₁₂₃_ge k)
      linarith
    let eAssoc :
        ((Fin m → EuclideanSpace ℝ (Fin d)) ×
          ((Fin m → EuclideanSpace ℝ (Fin d)) ×
            ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))))) ≃ᵐ
        (((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) ×
          ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)))) :=
      MeasurableEquiv.prodAssoc.symm
    have hmp_assoc : MeasurePreserving eAssoc
        (P_m.prod (P_m.prod (P_m.prod P_m))) ((P_m.prod P_m).prod (P_m.prod P_m)) :=
      (⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩ :
        MeasurePreserving MeasurableEquiv.prodAssoc
          ((P_m.prod P_m).prod (P_m.prod P_m)) (P_m.prod (P_m.prod (P_m.prod P_m)))).symm
    set G_split : Set (((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) ×
        ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)))) :=
      {q | q.1.1 ∈ Good₀ ∧ q.1.2 ∈ Good₁ (idx₀ q.1.1) ∧
        q.2.1 ∈ Good₂ (idx₀ q.1.1) ∧
        q.2.2 ∈ Good₃ (idx₀ q.1.1) (proxyIdx (Nat.mul_div_le m nb) (E_of (idx₀ q.1.1)) q.2.1)}
    have hG_split_ge : 1 - δ ≤ ((P_m.prod P_m).prod (P_m.prod P_m)).real G_split := by
      have hpre : eAssoc ⁻¹' G_split =
          {p | p.1 ∈ Good₀ ∧ p.2 ∈ Good₁₂₃ (idx₀ p.1)} := by
        ext ⟨x₀, x₁, x₂, x₃⟩
        simp only [eAssoc, G_split, Good₁₂₃, Good₂₃, Set.mem_preimage, Set.mem_ofPred_eq]
        rfl
      have heq : (P_m.prod (P_m.prod (P_m.prod P_m))).real (eAssoc ⁻¹' G_split) =
          ((P_m.prod P_m).prod (P_m.prod P_m)).real G_split := by
        rw [measureReal_def, measureReal_def, hmp_assoc.measure_preimage_equiv G_split]
      rw [hpre] at heq
      linarith
    have hsub_main : split4 ⁻¹' G_split ⊆
        {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ unitSphere d,
          |quadForm (mainCovEstimator κ x δ - Smat) u| ≤
            mainUpperConst κ *
              (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                max (marginalStd μ u) (Real.sqrt (orderedEigenvalue Smat r)) *
                  Real.sqrt (tailEigenSum Smat ((r + 1) / 2) / (N : ℝ)))} := by
      intro x hx u hu
      simp only [Set.mem_preimage, G_split] at hx ⊢
      obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
      have hnotle : ¬ d ≤ mainSubspaceDim δ := not_le.mpr hr_lt
      rw [mainCovEstimator_of_le_exp_neg_one κ x hδ1, mainCovEstimatorRaw_def]
      dsimp only
      simp only [hm_pos, hnotle, ↓reduceIte]
      have hE_eq : E_of (idx₀ (split4 x).1.1) =
          subspaceEstimator (oracleTheta κ) r (split4 x).1.1 := by
        rw [subspaceEstimator_def]
      dsimp only [Good₁, Good₂, Good₃] at hx1 hx2 hx3
      simp only [Set.mem_ofPred_eq, hE_eq] at hx1 hx2 hx3
      exact main_deterministic_bound hd hL4 hpos hδ0 hδ1 hr_lt hN_ge' hx0 hx1 hx2 hx3 u hu
    calc 1 - δ ≤ ((P_m.prod P_m).prod (P_m.prod P_m)).real G_split := hG_split_ge
      _ = P_N.real (split4 ⁻¹' G_split) := (measureReal_split4_preimage μ N G_split).symm
      _ ≤ P_N.real _ := measureReal_mono hsub_main (measure_ne_top _ _)

/-- **Theorem `thm:main_result`** (`main.tex:212-222`, under standing Assumption `basic_assumption`
and Remark `remark_N_large`): for every `d ≥ 1`, confidence `δ ∈ (0, 1)`, probability measure `μ`
satisfying `SatisfiesBasicAssumption μ κ`, and sample size `N` satisfying Remark `remark_N_large`,
the data-dependent PSD estimator `mainCovEstimator κ` satisfies, with probability at least `1 - δ`
under `μ^{⊗ N}`,
`|⟨(Σ̂ - Σ_X) u, u⟩| ≤ 2 * mainUpperConst κ *`
`(σ²(u) √(log(1/δ)/N) + max(σ(u), √λ_r) √(∑_{i ≥ ⌈r/2⌉} λ_i / N))`
simultaneously for all `u ∈ S^{d-1}`, where `r = max 1 ⌊κ_E log(1/δ)⌋`. -/
theorem main_result {d N : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ δ : ℝ}
    (hBasic : SatisfiesBasicAssumption μ κ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN_ge : mainSampleConst κ *
      max (if mainSubspaceDim δ < d then
            tailEigenSum (TauCeti.covMatrix μ) (mainSubspaceDim δ) /
              orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ)
          else 0)
          (max 1 (Real.log (1 / δ))) ≤ (N : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ unitSphere d,
            |quadForm (mainCovEstimator κ x δ - TauCeti.covMatrix μ) u| ≤
              (2 * mainUpperConst κ) *
                (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                  max (marginalStd μ u)
                    (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ))) *
                    Real.sqrt (tailEigenSum (TauCeti.covMatrix μ)
                      ((mainSubspaceDim δ + 1) / 2) / (N : ℝ)))} := by
  have : IsProbabilityMeasure μ := hBasic.1.1
  by_cases hδe : δ ≤ Real.exp (-1)
  · have hlog1 : 1 ≤ Real.log (1 / δ) := (log_bounds_of_le_exp_neg_one hδ0 hδe).1
    have hN' : mainSampleConst κ *
        max (if mainSubspaceDim δ < d then
              tailEigenSum (TauCeti.covMatrix μ) (mainSubspaceDim δ) /
                orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ)
            else 0)
            (Real.log (1 / δ)) ≤ (N : ℝ) := by
      rwa [max_eq_right hlog1] at hN_ge
    have hres := main_result_le_exp_neg_one hd hBasic hδ0 hδe hN'
    refine hres.trans (measureReal_mono (fun x hx u hu ↦ ?_) (measure_ne_top _ _))
    have hxu := hx u hu
    have hterm_nn : 0 ≤ marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
        max (marginalStd μ u)
          (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ))) *
          Real.sqrt (tailEigenSum (TauCeti.covMatrix μ)
            ((mainSubspaceDim δ + 1) / 2) / (N : ℝ)) :=
      add_nonneg (mul_nonneg (marginalVar_nonneg μ u) (Real.sqrt_nonneg _))
        (mul_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_right _ _)) (Real.sqrt_nonneg _))
    have hc_le : mainUpperConst κ ≤ 2 * mainUpperConst κ := by linarith [mainUpperConst_pos κ]
    exact hxu.trans (mul_le_mul_of_nonneg_right hc_le hterm_nn)
  · push Not at hδe
    set δ' : ℝ := Real.exp (-1)
    have hδ'0 : 0 < δ' := Real.exp_pos (-1)
    have hδ'e : δ' ≤ Real.exp (-1) := le_rfl
    have hlog_δ' : Real.log (1 / δ') = 1 := by
      rw [one_div, show δ'⁻¹ = Real.exp 1 by simp [δ', Real.exp_neg], Real.log_exp]
    have hlog_δ_lt1 : Real.log (1 / δ) < 1 := by
      have hinv : 1 / δ < Real.exp 1 := by
        rw [div_lt_iff₀ hδ0]
        calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
          _ < Real.exp 1 * δ := mul_lt_mul_of_pos_left hδe (Real.exp_pos 1)
      calc Real.log (1 / δ) < Real.log (Real.exp 1) := Real.log_lt_log (by positivity) hinv
        _ = 1 := Real.log_exp 1
    have hlog_δ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hr_δ' : mainSubspaceDim δ' = 1 := by
      rw [mainSubspaceDim_def, hlog_δ', mul_one, mainKappaE_def,
        Nat.floor_eq_zero.mpr (by norm_num)]
      rfl
    have hr_δ : mainSubspaceDim δ = 1 := by
      rw [mainSubspaceDim_def, mainKappaE_def]
      have hlt : (1 : ℝ) / 4000000000 * Real.log (1 / δ) < 1 := by nlinarith
      rw [Nat.floor_eq_zero.mpr hlt]; rfl
    have hN' : mainSampleConst κ *
        max (if mainSubspaceDim δ' < d then
              tailEigenSum (TauCeti.covMatrix μ) (mainSubspaceDim δ') /
                orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ')
            else 0)
            (Real.log (1 / δ')) ≤ (N : ℝ) := by
      have hmax1 : max (1 : ℝ) (Real.log (1 / δ)) = 1 := max_eq_left hlog_δ_lt1.le
      rw [hr_δ', hlog_δ']
      rwa [hr_δ, hmax1] at hN_ge
    have hres := main_result_le_exp_neg_one hd hBasic hδ'0 hδ'e hN'
    have hprob_le : 1 - δ ≤ 1 - δ' := by linarith
    refine hprob_le.trans (hres.trans (measureReal_mono (fun x hx u hu ↦ ?_) (measure_ne_top _ _)))
    have hest_eq : mainCovEstimator κ x δ = mainCovEstimator κ x δ' := by
      rw [mainCovEstimator_def, mainCovEstimator_def, min_eq_right hδe.le, min_self]
    rw [hest_eq]
    have hxu := hx u hu
    rw [hlog_δ', hr_δ'] at hxu
    rw [hr_δ]
    have hS_psd : (TauCeti.covMatrix μ).PosSemidef := hBasic.2.2.2.posSemidef
    have hvar_le_tail : marginalVar μ u ≤ tailEigenSum (TauCeti.covMatrix μ) 1 := by
      rw [marginalVar_eq_quadForm_covMatrix hBasic.1.memLp_two hBasic.1.2.2.1 u,
        tailEigenSum_one hS_psd.isHermitian]
      have hle_op : quadForm (TauCeti.covMatrix μ) u ≤ opNorm (TauCeti.covMatrix μ) := by
        have h1 := abs_inner_toEuclideanLin_le_opNorm (TauCeti.covMatrix μ) u u
        rw [← quadForm_def, mem_unitSphere_iff.mp hu, mul_one, mul_one] at h1
        exact (le_abs_self _).trans h1
      have hop_le_tr : opNorm (TauCeti.covMatrix μ) ≤ (TauCeti.covMatrix μ).trace := by
        rw [← orderedEigenvalue_one_eq_opNorm hd hS_psd,
          ← sum_orderedEigenvalue_eq_trace hS_psd.isHermitian]
        exact Finset.single_le_sum (f := fun i : Fin d ↦
          orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1))
          (fun i _ ↦ orderedEigenvalue_nonneg hS_psd (i.1 + 1)) (Finset.mem_univ ⟨0, hd⟩)
      exact hle_op.trans hop_le_tr
    have hterm1_le : marginalVar μ u * Real.sqrt (1 / (N : ℝ)) ≤
        max (marginalStd μ u)
          (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) 1)) *
          Real.sqrt (tailEigenSum (TauCeti.covMatrix μ) 1 / (N : ℝ)) := by
      have hvar_sq : marginalVar μ u = marginalStd μ u * marginalStd μ u := by
        rw [← sq, marginalStd_sq]
      have hmul_sqrt : marginalStd μ u * Real.sqrt (1 / (N : ℝ)) =
          Real.sqrt (marginalVar μ u / (N : ℝ)) := by
        rw [marginalStd_def, ← Real.sqrt_mul (marginalVar_nonneg μ u), mul_one_div]
      calc marginalVar μ u * Real.sqrt (1 / (N : ℝ))
          = marginalStd μ u * (marginalStd μ u * Real.sqrt (1 / (N : ℝ))) := by
              rw [hvar_sq, mul_assoc]
        _ = marginalStd μ u * Real.sqrt (marginalVar μ u / (N : ℝ)) := by rw [hmul_sqrt]
        _ ≤ max (marginalStd μ u)
              (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) 1)) *
              Real.sqrt (tailEigenSum (TauCeti.covMatrix μ) 1 / (N : ℝ)) := by
              refine mul_le_mul (le_max_left _ _)
                (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvar_le_tail (Nat.cast_nonneg N)))
                (Real.sqrt_nonneg _)
                (le_trans (Real.sqrt_nonneg _) (le_max_right _ _))
    have hdiv1 : ((1 + 1 : ℕ) / 2) = 1 := rfl
    rw [hdiv1] at hxu ⊢
    have hfirst_nn : 0 ≤ marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) :=
      mul_nonneg (marginalVar_nonneg μ u) (Real.sqrt_nonneg _)
    calc |quadForm (mainCovEstimator κ x δ' - TauCeti.covMatrix μ) u|
        ≤ mainUpperConst κ *
            (marginalVar μ u * Real.sqrt (1 / (N : ℝ)) +
              max (marginalStd μ u)
                (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) 1)) *
                Real.sqrt (tailEigenSum (TauCeti.covMatrix μ) 1 / (N : ℝ))) := hxu
      _ ≤ mainUpperConst κ *
            (2 * (max (marginalStd μ u)
                (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) 1)) *
                Real.sqrt (tailEigenSum (TauCeti.covMatrix μ) 1 / (N : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (mainUpperConst_pos κ).le
            linarith
      _ = (2 * mainUpperConst κ) *
            (max (marginalStd μ u)
              (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) 1)) *
              Real.sqrt (tailEigenSum (TauCeti.covMatrix μ) 1 / (N : ℝ))) := by ring
      _ ≤ (2 * mainUpperConst κ) *
            (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
              max (marginalStd μ u)
                (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) 1)) *
                Real.sqrt (tailEigenSum (TauCeti.covMatrix μ) 1 / (N : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith [mainUpperConst_pos κ])
            linarith

/-- Corollary of `main_result` matching the unrounded `κ_E * log(1/δ)` index form in Theorem
`thm:main_result` (`main.tex:212-222`): with `κ_E = mainKappaE / 2 > 0`, the upper-bound tail index
`⌈κ_E log(1/δ)⌉` is dominated by `mainSubspaceDim δ = max 1 ⌊mainKappaE * log(1/δ)⌋` and the
tail sum starts below `(mainSubspaceDim δ + 1) / 2`. -/
theorem main_result_kappaE {d N : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ δ : ℝ}
    (hBasic : SatisfiesBasicAssumption μ κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN_ge : mainSampleConst κ * max (if mainSubspaceDim δ < d then
      tailEigenSum (TauCeti.covMatrix μ) (mainSubspaceDim δ) /
        orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ) else 0)
      (max 1 (Real.log (1 / δ))) ≤ (N : ℝ)) :
    let κ_E : ℝ := mainKappaE / 2
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real {x : Fin N → EuclideanSpace ℝ (Fin d) |
      ∀ u ∈ unitSphere d, |quadForm (mainCovEstimator κ x δ - TauCeti.covMatrix μ) u| ≤
        (2 * mainUpperConst κ) * (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
          max (marginalStd μ u) (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ)
            (max 1 (Nat.ceil (κ_E * Real.log (1 / δ)))))) *
          Real.sqrt ((∑ i : Fin d, if (κ_E / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
            orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1) else 0) / (N : ℝ)))} := by
  intro κ_E
  have : IsProbabilityMeasure μ := hBasic.1.1
  have hmain := main_result hd hBasic hδ0 hδ1 hN_ge
  refine hmain.trans (measureReal_mono (fun x hx u hu ↦ ?_) (measure_ne_top _ _))
  have hxu := hx u hu
  set S : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix μ
  have hS_psd : S.PosSemidef := hBasic.2.2.2.posSemidef
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  set y : ℝ := mainKappaE * Real.log (1 / δ)
  have hy_nn : 0 ≤ y := mul_nonneg mainKappaE_pos.le hlog_nn
  have hkE_eq : κ_E * Real.log (1 / δ) = y / 2 := by dsimp only [κ_E, y]; ring
  have hkE2_eq : (κ_E / 2) * Real.log (1 / δ) = y / 4 := by dsimp only [κ_E, y]; ring
  set r : ℕ := mainSubspaceDim δ
  have hr1 : 1 ≤ r := one_le_mainSubspaceDim δ
  have hceil_le_r : max 1 (Nat.ceil (κ_E * Real.log (1 / δ))) ≤ r := by
    rw [hkE_eq]
    dsimp only [r]
    rw [mainSubspaceDim_def]
    by_cases hy2 : y ≤ 2
    · have hceil1 : Nat.ceil (y / 2) ≤ 1 := Nat.ceil_le.mpr (by norm_num; linarith)
      rw [max_eq_left hceil1]
      exact le_max_left 1 _
    · push Not at hy2
      have hfloor_ge : y / 2 ≤ (Nat.floor y : ℝ) := by
        have h1 : y - 1 < (Nat.floor y : ℝ) := Nat.sub_one_lt_floor y
        linarith
      have hceil_le : Nat.ceil (y / 2) ≤ Nat.floor y := Nat.ceil_le.mpr hfloor_ge
      exact (max_le (le_max_left 1 _) (hceil_le.trans (le_max_right 1 _)))
  have hlam_le : orderedEigenvalue S r ≤
      orderedEigenvalue S (max 1 (Nat.ceil (κ_E * Real.log (1 / δ)))) :=
    orderedEigenvalue_antitone hS_psd (le_max_left 1 _) hceil_le_r
  have hquarter_le : (κ_E / 2) * Real.log (1 / δ) ≤ (((r + 1) / 2 : ℕ) : ℝ) := by
    rw [hkE2_eq]
    by_cases hy4 : y ≤ 4
    · have h1 : (1 : ℝ) ≤ (((r + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (r + 1) / 2)
      linarith
    · push Not at hy4
      have hfl_lt : y - 1 < (Nat.floor y : ℝ) := Nat.sub_one_lt_floor y
      have hfl_le_r : (Nat.floor y : ℝ) ≤ (r : ℝ) := by
        dsimp only [r]
        rw [mainSubspaceDim_def]
        exact_mod_cast le_max_right 1 (Nat.floor y)
      have hr_le_div : (r : ℝ) ≤ 2 * (((r + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r ≤ 2 * ((r + 1) / 2))
      linarith
  have htail_le : tailEigenSum S ((r + 1) / 2) ≤
      ∑ i : Fin d, if (κ_E / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
        orderedEigenvalue S (i.1 + 1) else 0 := by
    rw [tailEigenSum_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · have hi : (((r + 1) / 2 : ℕ) : ℝ) ≤ (i.1 + 1 : ℝ) := by exact_mod_cast h1
      exact absurd (hquarter_le.trans hi) h2
    · exact orderedEigenvalue_nonneg hS_psd (i.1 + 1)
    · exact le_rfl
  have hsqrt_lam : Real.sqrt (orderedEigenvalue S r) ≤
      Real.sqrt (orderedEigenvalue S (max 1 (Nat.ceil (κ_E * Real.log (1 / δ))))) :=
    Real.sqrt_le_sqrt hlam_le
  have hsqrt_tail : Real.sqrt (tailEigenSum S ((r + 1) / 2) / (N : ℝ)) ≤
      Real.sqrt ((∑ i : Fin d, if (κ_E / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
        orderedEigenvalue S (i.1 + 1) else 0) / (N : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right htail_le (Nat.cast_nonneg N))
  have hmax_le : max (marginalStd μ u) (Real.sqrt (orderedEigenvalue S r)) ≤
      max (marginalStd μ u)
        (Real.sqrt (orderedEigenvalue S (max 1 (Nat.ceil (κ_E * Real.log (1 / δ)))))) :=
    max_le_max le_rfl hsqrt_lam
  have hprod_le :
      max (marginalStd μ u) (Real.sqrt (orderedEigenvalue S r)) *
        Real.sqrt (tailEigenSum S ((r + 1) / 2) / (N : ℝ)) ≤
      max (marginalStd μ u)
        (Real.sqrt (orderedEigenvalue S (max 1 (Nat.ceil (κ_E * Real.log (1 / δ)))))) *
        Real.sqrt ((∑ i : Fin d, if (κ_E / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
          orderedEigenvalue S (i.1 + 1) else 0) / (N : ℝ)) :=
    mul_le_mul hmax_le hsqrt_tail (Real.sqrt_nonneg _)
      (le_trans (Real.sqrt_nonneg _) (le_max_right _ _))
  have hconst_nn : 0 ≤ 2 * mainUpperConst κ := by linarith [mainUpperConst_pos κ]
  exact hxu.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hprod_le (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ))))
    hconst_nn)

/-! ### 6. Sample-Size Threshold in Remark `remark_N_large` -/

/-- Sample-size constant `(1 + κ₀(0)) κ̃(κ)` in Remark `remark_N_large` (`main.tex:627`). -/
noncomputable def remarkSampleConst (κ : ℝ) : ℝ :=
  (1 + strongTermIdxConst 0) * mainSampleConst κ

@[simp]
lemma remarkSampleConst_def (κ : ℝ) :
    remarkSampleConst κ = (1 + strongTermIdxConst 0) * mainSampleConst κ := rfl

lemma remarkSampleConst_pos (κ : ℝ) : 0 < remarkSampleConst κ := by
  rw [remarkSampleConst_def]
  have h1 : 0 < 1 + strongTermIdxConst 0 := by linarith [strongTermIdxConst_pos 0]
  exact mul_pos h1 (mainSampleConst_pos κ)

private lemma orderedEigenvalue_pos_of_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    0 < orderedEigenvalue S k := by
  rw [orderedEigenvalue_of_mem hS.isHermitian hk1 hkd]
  have heq : hS.isHermitian.eigenvalues₀ ⟨k - 1, by simp [Fintype.card_fin]; omega⟩ =
      hS.1.eigenvalues
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
          ⟨k - 1, by simp [Fintype.card_fin]; omega⟩) := by
    simp [Matrix.IsHermitian.eigenvalues]
  rw [heq]
  exact hS.eigenvalues_pos _

private lemma tailEigenSum_le_mul_add_tailEigenSum {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {r k₀ : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k₀) :
    tailEigenSum S r ≤
      (k₀ : ℝ) * orderedEigenvalue S r +
        (if k₀ < d then tailEigenSum S k₀ else 0) := by
  by_cases hkd : k₀ < d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkd h]
    have hsplit : ∀ i : Fin d,
        (if r ≤ i.1 + 1 then orderedEigenvalue S (i.1 + 1) else 0) =
          (if r ≤ i.1 + 1 ∧ i.1 + 1 < k₀ then orderedEigenvalue S (i.1 + 1) else 0) +
            (if k₀ ≤ i.1 + 1 then orderedEigenvalue S (i.1 + 1) else 0) := by
      intro i
      split_ifs <;> first | omega | ring
    have hsum_eq : tailEigenSum S r =
        (∑ i : Fin d, if r ≤ i.1 + 1 ∧ i.1 + 1 < k₀ then orderedEigenvalue S (i.1 + 1) else 0) +
          tailEigenSum S k₀ := by
      rw [tailEigenSum_def, tailEigenSum_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hsplit i
    set F : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1 + 1 ∧ i.1 + 1 < k₀)
    have hF_card : F.card ≤ k₀ := by
      have hsub : F.image Fin.val ⊆ Finset.range k₀ := by
        intro m hm
        rw [Finset.mem_image] at hm
        obtain ⟨i, hi, rfl⟩ := hm
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_range]
        omega
      calc F.card = (F.image Fin.val).card :=
            (Finset.card_image_of_injective F Fin.val_injective).symm
        _ ≤ (Finset.range k₀).card := Finset.card_le_card hsub
        _ = k₀ := Finset.card_range k₀
    have hhead_le :
        (∑ i : Fin d, if r ≤ i.1 + 1 ∧ i.1 + 1 < k₀ then orderedEigenvalue S (i.1 + 1) else 0) ≤
          (k₀ : ℝ) * orderedEigenvalue S r := by
      rw [← Finset.sum_filter]
      calc ∑ i ∈ F, orderedEigenvalue S (i.1 + 1)
          ≤ ∑ _i ∈ F, orderedEigenvalue S r := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact orderedEigenvalue_antitone hS hr1 hi.1
        _ = (F.card : ℝ) * orderedEigenvalue S r := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k₀ : ℝ) * orderedEigenvalue S r :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card) (orderedEigenvalue_nonneg hS r)
    rw [hsum_eq]
    exact add_le_add_left hhead_le _
  · have hdk : d ≤ k₀ := not_lt.mp hkd
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd, add_zero, tailEigenSum_def]
    calc (∑ i : Fin d, if r ≤ i.1 + 1 then orderedEigenvalue S (i.1 + 1) else 0)
        ≤ ∑ _i : Fin d, orderedEigenvalue S r := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hri
          · exact orderedEigenvalue_antitone hS hr1 hri
          · exact orderedEigenvalue_nonneg hS r
      _ = (d : ℝ) * orderedEigenvalue S r := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k₀ : ℝ) * orderedEigenvalue S r :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdk) (orderedEigenvalue_nonneg hS r)

/-- Remark `remark_N_large` (`main.tex:627`): Theorem `thm:main_result` holds whenever the
sample size `N` exceeds `remarkSampleConst κ * max (if k₀ < d then tailEigenSum Σ k₀ / λ_{k₀}
else 0) (max 1 (log (1 / δ)))`, where `k₀ = max 1 ⌊strongTermIdxConst 0 * max 1 (log (1 / δ))⌋`
is the lower-bound index scale from `prop_lowerbound_strongterm`. -/
theorem main_result_remark_N_large {d N : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ δ : ℝ}
    (hBasic : SatisfiesBasicAssumption μ κ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN_ge : remarkSampleConst κ *
      max (let k₀ := max 1 (Nat.floor (strongTermIdxConst 0 * max 1 (Real.log (1 / δ))))
           if k₀ < d then
             tailEigenSum (TauCeti.covMatrix μ) k₀ /
               orderedEigenvalue (TauCeti.covMatrix μ) k₀
           else 0)
          (max 1 (Real.log (1 / δ))) ≤ (N : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ unitSphere d,
            |quadForm (mainCovEstimator κ x δ - TauCeti.covMatrix μ) u| ≤
              (2 * mainUpperConst κ) *
                (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                  max (marginalStd μ u)
                    (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ))) *
                    Real.sqrt (tailEigenSum (TauCeti.covMatrix μ)
                      ((mainSubspaceDim δ + 1) / 2) / (N : ℝ)))} := by
  set S := TauCeti.covMatrix μ
  have hS : S.PosDef := hBasic.2.2.2
  have hS_psd : S.PosSemidef := hS.posSemidef
  set r : ℕ := mainSubspaceDim δ
  set L : ℝ := max 1 (Real.log (1 / δ))
  set k₀ : ℕ := max 1 (Nat.floor (strongTermIdxConst 0 * L))
  have hL1 : 1 ≤ L := le_max_left 1 _
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hidx1 : 1 ≤ strongTermIdxConst 0 := by
    rw [strongTermIdxConst_def]
    linarith [sq_nonneg ((strongTermConst 0 + max 0 0) / louniciKappa)]
  have hidx_pos : 0 < strongTermIdxConst 0 := lt_of_lt_of_le zero_lt_one hidx1
  have hr_le_k₀ : r ≤ k₀ := by
    have hke_le : mainKappaE ≤ strongTermIdxConst 0 := by
      have : mainKappaE ≤ 1 := by rw [mainKappaE_def]; norm_num
      exact this.trans hidx1
    have hprod : mainKappaE * Real.log (1 / δ) ≤ strongTermIdxConst 0 * L :=
      mul_le_mul hke_le (le_max_right 1 _) hlog_nn hidx_pos.le
    exact max_le_max le_rfl (Nat.floor_mono hprod)
  have hk₀_le : (k₀ : ℝ) ≤ strongTermIdxConst 0 * L := by
    have hprod1 : 1 ≤ strongTermIdxConst 0 * L := by nlinarith
    dsimp only [k₀]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hprod1 (Nat.floor_le (by positivity))
  set A : ℝ := if k₀ < d then tailEigenSum S k₀ / orderedEigenvalue S k₀ else 0
  have hA_nn : 0 ≤ A := by
    dsimp only [A]
    split_ifs
    · exact div_nonneg (tailEigenSum_nonneg hS_psd k₀) (orderedEigenvalue_nonneg hS_psd k₀)
    · exact le_rfl
  have hratio_le : (if r < d then tailEigenSum S r / orderedEigenvalue S r else 0) ≤
      (k₀ : ℝ) + A := by
    split_ifs with hrd
    · have hr1 : 1 ≤ r := one_le_mainSubspaceDim δ
      have hlam_r_pos : 0 < orderedEigenvalue S r := orderedEigenvalue_pos_of_posDef hS hr1 hrd.le
      have htail_bound := tailEigenSum_le_mul_add_tailEigenSum hS_psd hr1 hr_le_k₀
      rw [div_le_iff₀ hlam_r_pos]
      calc tailEigenSum S r
          ≤ (k₀ : ℝ) * orderedEigenvalue S r + (if k₀ < d then tailEigenSum S k₀ else 0) :=
            htail_bound
        _ ≤ (k₀ : ℝ) * orderedEigenvalue S r + A * orderedEigenvalue S r := by
            refine add_le_add_right ?_ _
            dsimp only [A]
            split_ifs with hk₀d
            · have hk₀1 : 1 ≤ k₀ := le_max_left 1 _
              have hlam_k₀_pos : 0 < orderedEigenvalue S k₀ :=
                orderedEigenvalue_pos_of_posDef hS hk₀1 hk₀d.le
              have hlam_le : orderedEigenvalue S k₀ ≤ orderedEigenvalue S r :=
                orderedEigenvalue_antitone hS_psd hr1 hr_le_k₀
              rw [div_mul_eq_mul_div, le_div_iff₀ hlam_k₀_pos]
              exact mul_le_mul_of_nonneg_left hlam_le (tailEigenSum_nonneg hS_psd k₀)
            · simp
        _ = ((k₀ : ℝ) + A) * orderedEigenvalue S r := by ring
    · positivity
  have hmax_le : max (if r < d then tailEigenSum S r / orderedEigenvalue S r else 0) L ≤
      (1 + strongTermIdxConst 0) * max A L := by
    have hM_nn : 0 ≤ max A L := le_trans hL_pos.le (le_max_right A L)
    refine max_le ?_ ?_
    · calc (if r < d then tailEigenSum S r / orderedEigenvalue S r else 0)
          ≤ (k₀ : ℝ) + A := hratio_le
        _ ≤ strongTermIdxConst 0 * L + A := add_le_add_left hk₀_le A
        _ ≤ strongTermIdxConst 0 * max A L + 1 * max A L :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_right A L) hidx_pos.le)
              (by simp)
        _ = (1 + strongTermIdxConst 0) * max A L := by ring
    · calc L ≤ max A L := le_max_right A L
        _ = 1 * max A L := (one_mul _).symm
        _ ≤ (1 + strongTermIdxConst 0) * max A L :=
            mul_le_mul_of_nonneg_right (by linarith) hM_nn
  have hN' : mainSampleConst κ *
      max (if mainSubspaceDim δ < d then
            tailEigenSum (TauCeti.covMatrix μ) (mainSubspaceDim δ) /
              orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ)
          else 0)
          (max 1 (Real.log (1 / δ))) ≤ (N : ℝ) := by
    calc mainSampleConst κ *
          max (if mainSubspaceDim δ < d then
                tailEigenSum (TauCeti.covMatrix μ) (mainSubspaceDim δ) /
                  orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ)
              else 0)
              (max 1 (Real.log (1 / δ)))
        ≤ mainSampleConst κ * ((1 + strongTermIdxConst 0) * max A L) :=
          mul_le_mul_of_nonneg_left hmax_le (mainSampleConst_pos κ).le
      _ = remarkSampleConst κ * max A L := by rw [remarkSampleConst_def]; ring
      _ ≤ (N : ℝ) := hN_ge
  exact main_result hd hBasic hδ0 hδ1 hN'

/-! ### 7. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain witness: every centred multivariate Gaussian `N(0, S)` with positive definite
covariance `S` satisfies `SatisfiesBasicAssumption` with `L₄–L₂` constant `3^(1/4)`
(`main.tex:203-205`). -/
theorem satisfiesBasicAssumption_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    SatisfiesBasicAssumption (multivariateGaussian 0 S) ((3 : ℝ) ^ (1 / 4 : ℝ)) := by
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 S
  set γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  set R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hR_tr : Rᵀ = R := by
    ext i j
    simpa [Matrix.conjTranspose] using congrFun (congrFun hR_herm i) j
  have hRR : R * R = S := by
    have h : R * Rᵀ = S := hS.posSemidef.sqrt_mul_transpose_sqrt
    rwa [hR_tr] at h
  have hR_det_ne : R.det ≠ 0 := by
    intro h0
    have hd0 : S.det = 0 := by rw [← hRR, Matrix.det_mul, h0, mul_zero]
    exact hS.det_pos.ne' hd0
  have hR_unit : IsUnit R.det := hR_det_ne.isUnit
  let eR : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearEquiv :=
        { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ) R
          map_add' := map_add _
          map_smul' := map_smul _
          invFun := Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹
          left_inv := fun x ↦ by
            change (Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) R) x = x
            rw [← map_mul, Matrix.nonsing_inv_mul R hR_unit, map_one, one_apply_eq_self]
          right_inv := fun x ↦ by
            change (Matrix.toEuclideanCLM (𝕜 := ℝ) R * Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹) x = x
            rw [← map_mul, Matrix.mul_nonsing_inv R hR_unit, map_one, one_apply_eq_self] }
      continuous_toFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous
      continuous_invFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹).continuous }
  have hμ_eq : μ = γ.map eR :=
    TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S
  have hcov : TauCeti.covMatrix μ = S :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS.posSemidef
  have hγ_basic := satisfiesBasicAssumption_stdGaussian d
  have hγ_cov : TauCeti.covMatrix γ = 1 := by
    rw [show γ = multivariateGaussian 0 1 from multivariateGaussian_zero_one.symm]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have hmem4 : MemLp id 4 μ := IsGaussian.memLp_id μ 4 (by norm_num)
  have hmean : ∫ x, x ∂μ = 0 := by
    have hint : ∫ x, x ∂μ = ∫ x, eR.toContinuousLinearMap x ∂γ := by
      rw [hμ_eq]
      exact integral_map eR.continuous.measurable.aemeasurable aestronglyMeasurable_id
    rw [hint, eR.toContinuousLinearMap.integral_comp_id_comm
      (hγ_basic.1.memLp_two.integrable one_le_two), hγ_basic.1.2.2.1, map_zero]
  have heR_adj : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪eR x, y⟫ = ⟪x, eR y⟫ := by
    intro x y
    change ⟪R.toEuclideanLin x, y⟫ = ⟪x, R.toEuclideanLin y⟫
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hR_herm x y
  have hL4L2 : SatisfiesL4L2Equiv μ ((3 : ℝ) ^ (1 / 4 : ℝ)) := by
    refine ⟨inferInstance, hmem4, hmean, by positivity, fun u _ ↦ ?_⟩
    set w : EuclideanSpace ℝ (Fin d) := eR u
    have h4_eq : ∫ x, ⟪x, u⟫ ^ 4 ∂μ = ∫ x, ⟪x, w⟫ ^ 4 ∂γ := by
      rw [hμ_eq, integral_map eR.continuous.measurable.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply, w]
      rw [heR_adj]
    have hw_sq : ‖w‖ ^ 2 = marginalVar μ u := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : ⟪w, w⟫ = quadForm S u := by
        calc ⟪w, w⟫ = ⟪eR u, w⟫ := rfl
          _ = ⟪u, eR w⟫ := heR_adj u w
          _ = quadForm S u := by
              change ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) R)
                ((Matrix.toEuclideanCLM (𝕜 := ℝ) R) u)⟫ = quadForm S u
              rw [← mul_apply_eq_comp, ← map_mul, hRR]
              rfl
      rw [h1, ← hcov, ← marginalVar_eq_quadForm_covMatrix
        (hmem4.mono_exponent (by norm_num)) hmean u]
    have hγ_var_w : marginalVar γ w = marginalVar μ u := by
      rw [marginalVar_eq_quadForm_covMatrix hγ_basic.1.memLp_two hγ_basic.1.2.2.1 w, hγ_cov,
        quadForm_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_one]
      simp [hw_sq]
    have h4_le : ∫ x, ⟪x, u⟫ ^ 4 ∂μ ≤ ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (marginalVar μ u) ^ 2 := by
      rw [h4_eq, ← hγ_var_w]
      exact hγ_basic.1.fourth_moment_le w
    have hnn_int : 0 ≤ ∫ x, ⟪x, u⟫ ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
    have hrpow := Real.rpow_le_rpow hnn_int h4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hrhs_nn : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * marginalStd μ u :=
      mul_nonneg (by positivity) (marginalStd_nonneg μ u)
    have hrhs_eq : (((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (marginalVar μ u) ^ 2) ^ (1 / 4 : ℝ) =
        (3 : ℝ) ^ (1 / 4 : ℝ) * marginalStd μ u := by
      have hpow4 : ((3 : ℝ) ^ (1 / 4 : ℝ) * marginalStd μ u) ^ (4 : ℝ) =
          ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (marginalVar μ u) ^ 2 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
          show marginalStd μ u ^ 4 = (marginalStd μ u ^ 2) ^ 2 by ring, marginalStd_sq]
      rw [← hpow4, ← Real.rpow_mul hrhs_nn, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    rwa [hrhs_eq] at hrpow
  have hsym : μ.map Neg.neg = μ := by
    nth_rw 1 [hμ_eq]
    rw [Measure.map_map measurable_neg eR.continuous.measurable]
    have hcomp : (Neg.neg ∘ eR) = (eR ∘ Neg.neg) := by
      funext x
      exact (map_neg eR x).symm
    rw [hcomp, ← Measure.map_map eR.continuous.measurable measurable_neg, hγ_basic.2.1, ← hμ_eq]
  have hac : μ ≪ volume := by
    rw [hμ_eq]
    have h1 : γ.map eR ≪ volume.map eR := hγ_basic.2.2.1.map eR.continuous.measurable
    have h2 : volume.map (eR : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≪ volume :=
      (Measure.LinearMap.quasiMeasurePreserving volume
        (eR : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
        (LinearEquiv.isUnit_det' eR.toLinearEquiv).ne_zero).absolutelyContinuous
    exact h1.trans h2
  exact ⟨hL4L2, hsym, hac, by rw [hcov]; exact hS⟩

/-- Anisotropic intended-domain witness for Theorem `thm:main_result`: for every `d ≥ 1`, positive
definite covariance matrix `S`, and confidence `δ ∈ (0, 1)`, `multivariateGaussian 0 S` satisfies
`SatisfiesBasicAssumption` with `κ = 3^(1/4)` and achieves the direction-dependent error bound
whenever `N` meets the sample-size threshold. -/
theorem main_result_nonvacuous_anisotropic {d N : ℕ} (hd : 0 < d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN_ge : mainSampleConst ((3 : ℝ) ^ (1 / 4 : ℝ)) *
      max (if mainSubspaceDim δ < d then
            tailEigenSum S (mainSubspaceDim δ) /
              orderedEigenvalue S (mainSubspaceDim δ)
          else 0)
          (max 1 (Real.log (1 / δ))) ≤ (N : ℝ)) :
    1 - δ ≤
      (Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 S).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ unitSphere d,
            |quadForm (mainCovEstimator ((3 : ℝ) ^ (1 / 4 : ℝ)) x δ - S) u| ≤
              (2 * mainUpperConst ((3 : ℝ) ^ (1 / 4 : ℝ))) *
                (marginalVar (multivariateGaussian 0 S) u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                  max (marginalStd (multivariateGaussian 0 S) u)
                    (Real.sqrt (orderedEigenvalue S (mainSubspaceDim δ))) *
                    Real.sqrt (tailEigenSum S ((mainSubspaceDim δ + 1) / 2) / (N : ℝ)))} := by
  have hBasic := satisfiesBasicAssumption_multivariateGaussian hS
  have hcov : TauCeti.covMatrix (multivariateGaussian 0 S) = S :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS.posSemidef
  have hN' : mainSampleConst ((3 : ℝ) ^ (1 / 4 : ℝ)) *
      max (if mainSubspaceDim δ < d then
            tailEigenSum (TauCeti.covMatrix (multivariateGaussian 0 S)) (mainSubspaceDim δ) /
              orderedEigenvalue (TauCeti.covMatrix (multivariateGaussian 0 S)) (mainSubspaceDim δ)
          else 0)
          (max 1 (Real.log (1 / δ))) ≤ (N : ℝ) := by
    rwa [hcov]
  simpa only [hcov] using main_result hd hBasic hδ0 hδ1 hN'

private lemma sum_desc_nat (d : ℕ) :
    (∑ i : Fin d, ((d - i.1 : ℕ) : ℝ)) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  have hnat : 2 * (∑ i : Fin d, (d - i.1)) = d * (d + 1) := by
    induction d with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, tsub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      linarith
  have hreal : (2 : ℝ) * (∑ i : Fin d, ((d - i.1 : ℕ) : ℝ)) = (d : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast hnat
  linarith

private lemma orderedEigenvalue_one_diag_desc {d : ℕ} (hd : 0 < d) :
    orderedEigenvalue (Matrix.diagonal (fun i : Fin d ↦ ((d - i.1 : ℕ) : ℝ))) 1 = (d : ℝ) := by
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i : Fin d ↦ ((d - i.1 : ℕ) : ℝ))
  have hS : S.PosDef := Matrix.PosDef.diagonal fun i ↦ Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.2)
  rw [orderedEigenvalue_one_eq_opNorm hd hS.posSemidef]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_of_forall_quadForm hS.isHermitian (Nat.cast_nonneg d) fun u hu ↦ ?_
    rw [mem_unitSphere_iff] at hu
    have hq_nonneg : 0 ≤ quadForm S u := quadForm_nonneg_of_posSemidef hS.posSemidef u
    rw [abs_of_nonneg hq_nonneg, quadForm_eq_dotProduct]
    have hdot : u.ofLp ⬝ᵥ S *ᵥ u.ofLp =
        ∑ i : Fin d, ((d - i.1 : ℕ) : ℝ) * u.ofLp i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, S]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_sq : (∑ i : Fin d, u.ofLp i ^ 2) = 1 := by
      have hn : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    rw [hdot]
    calc ∑ i : Fin d, ((d - i.1 : ℕ) : ℝ) * u.ofLp i ^ 2
        ≤ ∑ i : Fin d, (d : ℝ) * u.ofLp i ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle : ((d - i.1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d i.1
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (d : ℝ) * ∑ i : Fin d, u.ofLp i ^ 2 := by rw [← Finset.mul_sum]
      _ = (d : ℝ) := by rw [hsum_sq, mul_one]
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hq : quadForm S e₀ = (d : ℝ) := by
      rw [quadForm_eq_dotProduct]
      simp [S, e₀, dotProduct, Matrix.mulVec_diagonal]
    have h1 := abs_inner_toEuclideanLin_le_opNorm S e₀ e₀
    rw [← quadForm_def, hq, he₀_norm, mul_one, mul_one, abs_of_nonneg (Nat.cast_nonneg d)] at h1
    exact h1

private lemma mainSampleConst_mul_max_le_ceil {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {κ δ M : ℝ}
    (hM : max (if mainSubspaceDim δ < d then
      tailEigenSum S (mainSubspaceDim δ) / orderedEigenvalue S (mainSubspaceDim δ) else 0)
      (max 1 (Real.log (1 / δ))) ≤ M) :
    mainSampleConst κ *
      max (if mainSubspaceDim δ < d then
            tailEigenSum S (mainSubspaceDim δ) /
              orderedEigenvalue S (mainSubspaceDim δ)
          else 0)
          (max 1 (Real.log (1 / δ))) ≤ (Nat.ceil (mainSampleConst κ * M) : ℝ) :=
  le_trans (mul_le_mul_of_nonneg_left hM (mainSampleConst_pos κ).le) (Nat.le_ceil _)

/-- Closed-form anisotropic non-vacuity witness for Theorem `thm:main_result`: for every `d ≥ 1`,
the centred Gaussian `N(0, diag(d, d - 1, ..., 1))` (with distinct eigenvalues whenever `d ≥ 2`),
confidence `δ = exp (-1)`, and sample size `N = Nat.ceil (mainSampleConst (3^(1/4)) *
(d * (d + 1) / 2))` jointly satisfy all hypotheses and the direction-dependent bound of
`main_result`. -/
theorem main_result_nonvacuous_diagCov (d : ℕ) (hd : 0 < d) :
    let S : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal (fun i : Fin d ↦ ((d - i.1 : ℕ) : ℝ))
    let μ := multivariateGaussian 0 S
    let κ : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
    let δ : ℝ := Real.exp (-1)
    let N : ℕ := Nat.ceil (mainSampleConst κ * ((d : ℝ) * (d + 1) / 2))
    1 - δ ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ unitSphere d,
            |quadForm (mainCovEstimator κ x δ - S) u| ≤
              (2 * mainUpperConst κ) *
                (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                  max (marginalStd μ u)
                    (Real.sqrt (orderedEigenvalue S (mainSubspaceDim δ))) *
                    Real.sqrt (tailEigenSum S
                      ((mainSubspaceDim δ + 1) / 2) / (N : ℝ)))} := by
  intro S μ κ δ N
  have hS : S.PosDef := Matrix.PosDef.diagonal fun i ↦ Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.2)
  have hδ0 : 0 < δ := Real.exp_pos (-1)
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog_eq : Real.log (1 / δ) = 1 := by
    rw [one_div, show δ⁻¹ = Real.exp 1 by simp [δ, Real.exp_neg], Real.log_exp]
  have hr_eq : mainSubspaceDim δ = 1 := by
    rw [mainSubspaceDim_def, hlog_eq, mul_one, mainKappaE_def]
    have hfl : Nat.floor ((1 : ℝ) / 4000000000) = 0 :=
      Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfl]; rfl
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hM : max (if mainSubspaceDim δ < d then
        tailEigenSum S (mainSubspaceDim δ) / orderedEigenvalue S (mainSubspaceDim δ) else 0)
      (max 1 (Real.log (1 / δ))) ≤ (d : ℝ) * ((d : ℝ) + 1) / 2 := by
    rw [hlog_eq, max_self, hr_eq]
    refine max_le ?_ (by nlinarith)
    split_ifs with h1d
    · have htail1 : tailEigenSum S 1 = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
        rw [tailEigenSum_one hS.isHermitian, Matrix.trace_diagonal]
        exact sum_desc_nat d
      have hlam1 : orderedEigenvalue S 1 = (d : ℝ) := orderedEigenvalue_one_diag_desc hd
      rw [htail1, hlam1]
      have hdiv : ((d : ℝ) * ((d : ℝ) + 1) / 2) / (d : ℝ) = ((d : ℝ) + 1) / 2 := by
        field_simp [hd_pos.ne']
      rw [hdiv]
      nlinarith
    · positivity
  exact main_result_nonvacuous_anisotropic hd hS hδ0 hδ1 (mainSampleConst_mul_max_le_ceil hM)

/-- Joint intended-domain non-vacuity witness for Theorem `thm:main_result`: for every
dimension `d ≥ 1`, the standard Gaussian `N(0, I_d)` satisfies `SatisfiesBasicAssumption` with
`κ = 3^(1/4)`, confidence `δ = exp (-1)`, and explicit sample size
`N = Nat.ceil (mainSampleConst (3^(1/4)) * d)`, jointly inhabiting every hypothesis of
`main_result` with a genuine high-dimensional distribution. -/
theorem main_result_nonvacuous_stdGaussian (d : ℕ) (hd : 0 < d) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let κ : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ)
    let δ : ℝ := Real.exp (-1)
    let N : ℕ := Nat.ceil (mainSampleConst κ * (d : ℝ))
    1 - δ ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ unitSphere d,
            |quadForm (mainCovEstimator κ x δ - TauCeti.covMatrix μ) u| ≤
              (2 * mainUpperConst κ) *
                (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                  max (marginalStd μ u)
                    (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ))) *
                    Real.sqrt (tailEigenSum (TauCeti.covMatrix μ)
                      ((mainSubspaceDim δ + 1) / 2) / (N : ℝ)))} := by
  intro μ κ δ N
  have hBasic : SatisfiesBasicAssumption μ κ := satisfiesBasicAssumption_stdGaussian d
  have hδ0 : 0 < δ := Real.exp_pos (-1)
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog_eq : Real.log (1 / δ) = 1 := by
    rw [one_div, show δ⁻¹ = Real.exp 1 by simp [δ, Real.exp_neg], Real.log_exp]
  have hr_eq : mainSubspaceDim δ = 1 := by
    rw [mainSubspaceDim_def, hlog_eq, mul_one, mainKappaE_def]
    have hfl : Nat.floor ((1 : ℝ) / 4000000000) = 0 :=
      Nat.floor_eq_zero.mpr (by norm_num)
    rw [hfl]; rfl
  have hcov : TauCeti.covMatrix μ = 1 := by
    have h1 := hBasic.1
    rw [show μ = multivariateGaussian 0 1 from multivariateGaussian_zero_one.symm]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have hM : max (if mainSubspaceDim δ < d then
        tailEigenSum (TauCeti.covMatrix μ) (mainSubspaceDim δ) /
          orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ) else 0)
      (max 1 (Real.log (1 / δ))) ≤ (d : ℝ) := by
    rw [hlog_eq, max_self, hr_eq, hcov]
    refine max_le ?_ (by exact_mod_cast hd)
    split_ifs with h1d
    · have htail1 : tailEigenSum (1 : Matrix (Fin d) (Fin d) ℝ) 1 = (d : ℝ) := by
        rw [tailEigenSum_one Matrix.PosSemidef.one.isHermitian, Matrix.trace_one, Fintype.card_fin]
      have hlam1 : orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) 1 = 1 := by
        rw [orderedEigenvalue_one_eq_opNorm hd Matrix.PosSemidef.one]
        have hne : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠ 0 := by
          intro h; have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h
          simp at hc
        have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨_, 0, hne⟩
        rw [opNorm_def, map_one]
        exact ContinuousLinearMap.norm_id
      rw [htail1, hlam1, div_one]
    · exact Nat.cast_nonneg d
  exact main_result hd hBasic hδ0 hδ1 (mainSampleConst_mul_max_le_ceil hM)

end Papers.arxiv_2402_08288

