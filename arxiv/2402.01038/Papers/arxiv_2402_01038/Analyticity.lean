/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Improved regularity and analyticity of Cannone-Karch solutions
   of the three-dimensional Navier-Stokes equations on the torus", arXiv:2402.01038,
   https://arxiv.org/abs/2402.01038, DOI: https://doi.org/10.1007/s00605-024-02012-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01038.WeightedEstimates
public import PaperLib.Analysis.Fourier.Pseudomeasure.StripAnalyticity

/-!
# Spatial Analyticity of Small Cannone--Karch Navier--Stokes Solutions

Formalization under standard Lean axioms of Theorem 2 and the weighted fixed-point
identification in Section 4 of David M. Ambrose, Milton C. Lopes Filho, and
Helena J. Nussenzveig Lopes, *Improved regularity and analyticity of Cannone-Karch solutions of
the three-dimensional Navier-Stokes equations on the torus* (`arXiv:2402.01038v1`,
`improved-regularity-ns-pm_-_Lopes2.tex`).

## Main declarations

* `Papers.arxiv_2402_01038.analyticitySmallDataRadius`,
  `Papers.arxiv_2402_01038.weightedSolutionSqrt`,
  `Papers.arxiv_2402_01038.weightedSolutionLinear`,
  `Papers.arxiv_2402_01038.backwardExpSqrt_weightedSolutionSqrt_eq`,
  `Papers.arxiv_2402_01038.backwardExpLinear_weightedSolutionLinear_eq`: weighted fixed points
  $V_{\sqrt{\cdot}}, V_{\alpha\cdot} \in X$ and identification of $e^{-\mu b(t)|D|} V_b$ with
  `cannoneKarchSolution`.
* `Papers.arxiv_2402_01038.hasExpFourierDecay_cannoneKarchSolution`,
  `Papers.arxiv_2402_01038.memPseudomeasure_cannoneKarchSolution`,
  `Papers.arxiv_2402_01038.analyticity_theorem`,
  `Papers.arxiv_2402_01038.analyticity_real_theorem`: exponential Fourier decay at rate
  $R_\alpha = \max\{\mu \sqrt{t}, \mu \alpha t\}$, $PM^a$ regularity for all $a \ge 0$, strip
  holomorphic extension on $\mathcal{S}_{R_\alpha}$, Taylor power series on balls of radius
  $R_\alpha$, and real-analyticity for real-valued initial data at all $t > 0$ (Theorem 2).

## Source correspondence

Anchored to `improved-regularity-ns-pm_-_Lopes2.tex`
(`arXiv:2402.01038v1`):
* Equation (`\label{Duhamelweighted}`, lines 419–424) & Theorem 2 (`\label{analyticityTheorem}`,
  lines 402–406, 638–645): `Papers.arxiv_2402_01038.analyticitySmallDataRadius`,
  `Papers.arxiv_2402_01038.weightedSolutionSqrt`,
  `Papers.arxiv_2402_01038.weightedSolutionLinear`,
  `Papers.arxiv_2402_01038.backwardExpSqrt_weightedSolutionSqrt_eq`,
  `Papers.arxiv_2402_01038.backwardExpLinear_weightedSolutionLinear_eq`,
  `Papers.arxiv_2402_01038.hasExpFourierDecay_cannoneKarchSolution`,
  `Papers.arxiv_2402_01038.memPseudomeasure_cannoneKarchSolution`,
  `Papers.arxiv_2402_01038.analyticity_theorem`,
  `Papers.arxiv_2402_01038.analyticity_real_theorem`.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal NNReal

namespace Papers.arxiv_2402_01038

/-! ### 5. Weighted Fixed-Point Solutions and Identification with `cannoneKarchSolution` -/

/-- Explicit small-data radius $\varepsilon(\mu, \alpha) > 0$ guaranteeing simultaneous existence
and open-ball uniqueness of the unweighted Cannone--Karch solution $v$ and both weighted solutions
$V_{\sqrt{\cdot}} = e^{\mu \sqrt{t} |D|} v$ and $V_{\alpha\cdot} = e^{\mu \alpha t |D|} v$. -/
@[expose] def analyticitySmallDataRadius (μ α : ℝ) : ℝ :=
  1 / (8 * max (weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ)
    (weightedBilinearConstLinear μ α * weightedLinearConstLinear μ α))

/-- Unfolding formula for `analyticitySmallDataRadius`. -/
theorem analyticitySmallDataRadius_def (μ α : ℝ) :
    analyticitySmallDataRadius μ α =
      1 / (8 * max (weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ)
        (weightedBilinearConstLinear μ α * weightedLinearConstLinear μ α)) := rfl

/-- Positivity of `analyticitySmallDataRadius μ α` for $\mu > 0$ and $\alpha \in (0, 1)$. -/
theorem analyticitySmallDataRadius_pos {μ α : ℝ} (hμ : 0 < μ) (hα1 : α < 1) :
    0 < analyticitySmallDataRadius μ α := by
  rw [analyticitySmallDataRadius_def]
  have h1 := mul_pos (weightedBilinearConstSqrt_pos hμ) (weightedLinearConstSqrt_pos hμ)
  have hmax : 0 < max (weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ)
      (weightedBilinearConstLinear μ α * weightedLinearConstLinear μ α) := lt_max_of_lt_left h1
  have _ := hα1
  positivity

private theorem navierStokesBilinearConst_le_weightedSqrt {μ : ℝ} (hμ : 0 < μ) :
    navierStokesBilinearConst μ ≤ weightedBilinearConstSqrt μ := by
  rw [navierStokesBilinearConst_def, weightedBilinearConstSqrt_def]
  have hexp : 1 ≤ Real.exp (μ / 2) := Real.one_le_exp (by positivity)
  have hinv : 1 + μ⁻¹ ≤ 1 + (μ / 2)⁻¹ := by
    linarith [inv_anti₀ (half_pos hμ) (by linarith : μ / 2 ≤ μ)]
  have h36 : 0 < 36 * Fourier.latticeConvThreeConst :=
    mul_pos (by positivity) Fourier.latticeConvThreeConst_pos
  have hpos : 0 < 1 + (μ / 2)⁻¹ := by positivity
  calc 36 * Fourier.latticeConvThreeConst * (1 + μ⁻¹)
      ≤ 36 * Fourier.latticeConvThreeConst * (1 + (μ / 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hinv h36.le
    _ = (36 * Fourier.latticeConvThreeConst * 1) * (1 + (μ / 2)⁻¹) := by ring
    _ ≤ (36 * Fourier.latticeConvThreeConst * Real.exp (μ / 2)) * (1 + (μ / 2)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp h36.le) hpos.le

/-- The analyticity small-data radius is at most `existenceSmallDataRadius μ`. -/
theorem analyticitySmallDataRadius_le_existenceSmallDataRadius {μ α : ℝ} (hμ : 0 < μ)
    (hα1 : α < 1) :
    analyticitySmallDataRadius μ α ≤ existenceSmallDataRadius μ := by
  rw [analyticitySmallDataRadius_def, existenceSmallDataRadius_def]
  have h1 : 1 + μ⁻¹ ≤ weightedLinearConstSqrt μ := by
    rw [weightedLinearConstSqrt_def]
    have hexp : 1 ≤ Real.exp (μ / 2) := Real.one_le_exp (by positivity)
    have hinv : 1 + μ⁻¹ ≤ 1 + (μ / 2)⁻¹ := by
      linarith [inv_anti₀ (half_pos hμ) (by linarith : μ / 2 ≤ μ)]
    calc 1 + μ⁻¹ ≤ 1 * (1 + (μ / 2)⁻¹) := by linarith
      _ ≤ Real.exp (μ / 2) * (1 + (μ / 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
  have h2 := navierStokesBilinearConst_le_weightedSqrt hμ
  have hprod : (1 + μ⁻¹) * navierStokesBilinearConst μ ≤
      weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ := by
    rw [mul_comm (1 + μ⁻¹)]
    exact mul_le_mul h2 h1 (by positivity) (weightedBilinearConstSqrt_pos hμ).le
  have hden1 : 0 < 8 * ((1 + μ⁻¹) * navierStokesBilinearConst μ) := by
    have := navierStokesBilinearConst_pos hμ; positivity
  have hden2 : 8 * ((1 + μ⁻¹) * navierStokesBilinearConst μ) ≤
      8 * max (weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ)
        (weightedBilinearConstLinear μ α * weightedLinearConstLinear μ α) :=
    mul_le_mul_of_nonneg_left (hprod.trans (le_max_left _ _)) (by positivity)
  have _ := hα1
  simpa [mul_assoc] using one_div_le_one_div_of_le hden1 hden2

private theorem subcritical_sqrt {μ α : ℝ} (hμ : 0 < μ) (_ : α < 1) {v₀ : ZeroMeanVecPM3 2}
    (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ α) :
    4 * weightedBilinearConstSqrt μ * ‖weightedHeatSqrt hμ v₀‖ < 1 := by
  have hη := weightedBilinearConstSqrt_pos hμ
  have hCL := weightedLinearConstSqrt_pos hμ
  have hmax : 0 < max (weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ)
      (weightedBilinearConstLinear μ α * weightedLinearConstLinear μ α) :=
    lt_max_of_lt_left (mul_pos hη hCL)
  calc 4 * weightedBilinearConstSqrt μ * ‖weightedHeatSqrt hμ v₀‖
      ≤ 4 * weightedBilinearConstSqrt μ * (weightedLinearConstSqrt μ * ‖v₀‖) :=
        mul_le_mul_of_nonneg_left (norm_weightedHeatSqrt_le hμ v₀) (by positivity)
    _ = 4 * (weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ) * ‖v₀‖ := by ring
    _ ≤ 4 * max (weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ)
          (weightedBilinearConstLinear μ α * weightedLinearConstLinear μ α) *
          analyticitySmallDataRadius μ α :=
        mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hv₀
          (norm_nonneg v₀) (by positivity)
    _ = 1 / 2 := by rw [analyticitySmallDataRadius_def]; field_simp [hmax.ne']; ring
    _ < 1 := by norm_num

private theorem subcritical_linear {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    {v₀ : ZeroMeanVecPM3 2} (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ α) :
    4 * weightedBilinearConstLinear μ α * ‖weightedHeatLinear hμ hα0 hα1 v₀‖ < 1 := by
  have hη := weightedBilinearConstLinear_pos hμ hα1
  have hCL := weightedLinearConstLinear_pos hμ hα1
  have hmax : 0 < max (weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ)
      (weightedBilinearConstLinear μ α * weightedLinearConstLinear μ α) :=
    lt_max_of_lt_right (mul_pos hη hCL)
  calc 4 * weightedBilinearConstLinear μ α * ‖weightedHeatLinear hμ hα0 hα1 v₀‖
      ≤ 4 * weightedBilinearConstLinear μ α * (weightedLinearConstLinear μ α * ‖v₀‖) :=
        mul_le_mul_of_nonneg_left (norm_weightedHeatLinear_le hμ hα0 hα1 v₀) (by positivity)
    _ = 4 * (weightedBilinearConstLinear μ α * weightedLinearConstLinear μ α) * ‖v₀‖ := by ring
    _ ≤ 4 * max (weightedBilinearConstSqrt μ * weightedLinearConstSqrt μ)
          (weightedBilinearConstLinear μ α * weightedLinearConstLinear μ α) *
          analyticitySmallDataRadius μ α :=
        mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hv₀
          (norm_nonneg v₀) (by positivity)
    _ = 1 / 2 := by rw [analyticitySmallDataRadius_def]; field_simp [hmax.ne']; ring
    _ < 1 := by norm_num

/-- The canonical $\sqrt{t}$-weighted solution $V_{\sqrt{\cdot}} \in X$ solving
$V_{\sqrt{\cdot}} = e^{\mu \sqrt{t} |D|} e^{\mu t \Delta} v_0 +
B_{\sqrt{\cdot}}(V_{\sqrt{\cdot}}, V_{\sqrt{\cdot}})$. -/
def weightedSolutionSqrt {μ α : ℝ} (hμ : 0 < μ) (hα1 : α < 1)
    (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ α) : SolutionSpaceX :=
  (weightedBilinearSqrt hμ).bilinearFixedPoint (weightedBilinearConstSqrt_pos hμ)
    (opNorm_weightedBilinearSqrt_le hμ) (weightedHeatSqrt hμ v₀)
    (subcritical_sqrt hμ hα1 hv₀)

/-- The canonical $\alpha t$-weighted solution $V_{\alpha\cdot} \in X$ solving
$V_{\alpha\cdot} = e^{\mu \alpha t |D|} e^{\mu t \Delta} v_0 +
B_{\alpha\cdot}(V_{\alpha\cdot}, V_{\alpha\cdot}})$. -/
def weightedSolutionLinear {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ α) : SolutionSpaceX :=
  (weightedBilinearLinear hμ hα0 hα1).bilinearFixedPoint
    (weightedBilinearConstLinear_pos hμ hα1) (opNorm_weightedBilinearLinear_le hμ hα0 hα1)
    (weightedHeatLinear hμ hα0 hα1 v₀) (subcritical_linear hμ hα0 hα1 hv₀)

/-- Identification $e^{-\mu \sqrt{t} |D|} V_{\sqrt{\cdot}} = v$, where $v$ is the canonical
small-data Cannone--Karch solution. -/
theorem backwardExpSqrt_weightedSolutionSqrt_eq {μ α : ℝ} (hμ : 0 < μ) (hα1 : α < 1)
    (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ α) :
    backwardExpSqrt hμ.le (weightedSolutionSqrt hμ hα1 v₀ hv₀) =
      cannoneKarchSolution hμ v₀
        (hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ hα1)) := by
  set V := weightedSolutionSqrt hμ hα1 v₀ hv₀
  have hV_eq : V = weightedHeatSqrt hμ v₀ + weightedBilinearSqrt hμ V V :=
    (weightedBilinearSqrt hμ).bilinearFixedPoint_eq (weightedBilinearConstSqrt_pos hμ)
      (opNorm_weightedBilinearSqrt_le hμ) (weightedHeatSqrt hμ v₀) (subcritical_sqrt hμ hα1 hv₀)
  have hV_lt : ‖V‖ < 1 / (2 * weightedBilinearConstSqrt μ) :=
    (weightedBilinearSqrt hμ).norm_bilinearFixedPoint_lt (weightedBilinearConstSqrt_pos hμ)
      (opNorm_weightedBilinearSqrt_le hμ) (weightedHeatSqrt hμ v₀) (subcritical_sqrt hμ hα1 hv₀)
  have hmild : IsMildNavierStokesSolution hμ v₀ (backwardExpSqrt hμ.le V) := by
    rw [isMildNavierStokesSolution_iff]
    calc backwardExpSqrt hμ.le V
        = backwardExpSqrt hμ.le (weightedHeatSqrt hμ v₀ + weightedBilinearSqrt hμ V V) :=
          congrArg (backwardExpSqrt hμ.le) hV_eq
      _ = backwardExpSqrt hμ.le (weightedHeatSqrt hμ v₀) +
            backwardExpSqrt hμ.le (weightedBilinearSqrt hμ V V) := map_add _ _ _
      _ = heatSemigroupX hμ v₀ +
            navierStokesBilinear hμ (backwardExpSqrt hμ.le V) (backwardExpSqrt hμ.le V) := by
          rw [backwardExpSqrt_weightedHeatSqrt, backwardExpSqrt_weightedBilinearSqrt]
  have hnorm_lt : ‖backwardExpSqrt hμ.le V‖ < 1 / (2 * navierStokesBilinearConst μ) :=
    (norm_backwardExpSqrt_le hμ.le V).trans_lt <| hV_lt.trans_le <|
      one_div_le_one_div_of_le (by have := navierStokesBilinearConst_pos hμ; positivity)
        (mul_le_mul_of_nonneg_left (navierStokesBilinearConst_le_weightedSqrt hμ) zero_le_two)
  exact eq_cannoneKarchSolution_of_isMild hμ v₀ _ hmild hnorm_lt

/-- Identification $e^{-\mu \alpha t |D|} V_{\alpha\cdot} = v$, where $v$ is the canonical
small-data Cannone--Karch solution. -/
theorem backwardExpLinear_weightedSolutionLinear_eq {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α)
    (hα1 : α < 1) (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ α) :
    backwardExpLinear hμ.le hα0.le (weightedSolutionLinear hμ hα0 hα1 v₀ hv₀) =
      cannoneKarchSolution hμ v₀
        (hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ hα1)) := by
  set V := weightedSolutionLinear hμ hα0 hα1 v₀ hv₀
  have hV_eq : V = weightedHeatLinear hμ hα0 hα1 v₀ + weightedBilinearLinear hμ hα0 hα1 V V :=
    (weightedBilinearLinear hμ hα0 hα1).bilinearFixedPoint_eq
      (weightedBilinearConstLinear_pos hμ hα1) (opNorm_weightedBilinearLinear_le hμ hα0 hα1)
      (weightedHeatLinear hμ hα0 hα1 v₀) (subcritical_linear hμ hα0 hα1 hv₀)
  have hV_lt : ‖V‖ < 1 / (2 * weightedBilinearConstLinear μ α) :=
    (weightedBilinearLinear hμ hα0 hα1).norm_bilinearFixedPoint_lt
      (weightedBilinearConstLinear_pos hμ hα1) (opNorm_weightedBilinearLinear_le hμ hα0 hα1)
      (weightedHeatLinear hμ hα0 hα1 v₀) (subcritical_linear hμ hα0 hα1 hv₀)
  have hmild : IsMildNavierStokesSolution hμ v₀ (backwardExpLinear hμ.le hα0.le V) := by
    rw [isMildNavierStokesSolution_iff]
    calc backwardExpLinear hμ.le hα0.le V
        = backwardExpLinear hμ.le hα0.le
            (weightedHeatLinear hμ hα0 hα1 v₀ + weightedBilinearLinear hμ hα0 hα1 V V) :=
          congrArg (backwardExpLinear hμ.le hα0.le) hV_eq
      _ = backwardExpLinear hμ.le hα0.le (weightedHeatLinear hμ hα0 hα1 v₀) +
            backwardExpLinear hμ.le hα0.le (weightedBilinearLinear hμ hα0 hα1 V V) :=
          map_add _ _ _
      _ = heatSemigroupX hμ v₀ +
            navierStokesBilinear hμ (backwardExpLinear hμ.le hα0.le V)
              (backwardExpLinear hμ.le hα0.le V) := by
          rw [backwardExpLinear_weightedHeatLinear, backwardExpLinear_weightedBilinearLinear]
  have hη_le : navierStokesBilinearConst μ ≤ weightedBilinearConstLinear μ α := by
    rw [navierStokesBilinearConst_def, weightedBilinearConstLinear_def]
    have hmul_lt : (1 - α) * μ < μ := by nlinarith
    have hinv : μ⁻¹ ≤ ((1 - α) * μ)⁻¹ := inv_anti₀ (mul_pos (sub_pos.2 hα1) hμ) hmul_lt.le
    have h36 : 0 < 36 * Fourier.latticeConvThreeConst :=
      mul_pos (by positivity) Fourier.latticeConvThreeConst_pos
    exact mul_le_mul_of_nonneg_left (by linarith) h36.le
  have hnorm_lt : ‖backwardExpLinear hμ.le hα0.le V‖ < 1 / (2 * navierStokesBilinearConst μ) :=
    (norm_backwardExpLinear_le hμ.le hα0.le V).trans_lt <| hV_lt.trans_le <|
      one_div_le_one_div_of_le (by have := navierStokesBilinearConst_pos hμ; positivity)
        (mul_le_mul_of_nonneg_left hη_le zero_le_two)
  exact eq_cannoneKarchSolution_of_isMild hμ v₀ _ hmild hnorm_lt

/-! ### 6. Exponential Fourier Decay, $PM^a$ Regularity, and Strip Analyticity (Theorem 2) -/

private theorem hasExpFourierDecay_sqrt_cannoneKarchSolution {μ α : ℝ} (hμ : 0 < μ) (hα1 : α < 1)
    (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ α)
    {t : ℝ} (ht : 0 < t) :
    Fourier.HasExpFourierDecay (μ * Real.sqrt t)
      (cannoneKarchSolution hμ v₀
        (hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ hα1))
        (Real.toNNReal t)) := by
  set V := weightedSolutionSqrt hμ hα1 v₀ hv₀
  have hR : 0 < μ * Real.sqrt t := mul_pos hμ (Real.sqrt_pos.2 ht)
  refine Fourier.hasExpFourierDecay_of_exp_mul_rpow_le hR (by positivity : (0 : ℝ) ≤ 2)
    (norm_nonneg V) fun k hk ↦ ?_
  rw [← backwardExpSqrt_weightedSolutionSqrt_eq hμ hα1 v₀ hv₀, fourierCoeffDist_backwardExpSqrt,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.coe_toNNReal t ht.le]
  calc ‖Fourier.intVec k‖ ^ (2 : ℝ) * Real.exp (μ * Real.sqrt t * ‖Fourier.intVec k‖) *
        (Real.exp (-(μ * Real.sqrt t) * ‖Fourier.intVec k‖) *
          ‖Fourier.fourierCoeffDist (V (Real.toNNReal t)) k‖)
      = ‖Fourier.intVec k‖ ^ (2 : ℝ) *
          (Real.exp (μ * Real.sqrt t * ‖Fourier.intVec k‖ +
              -(μ * Real.sqrt t) * ‖Fourier.intVec k‖)) *
          ‖Fourier.fourierCoeffDist (V (Real.toNNReal t)) k‖ := by rw [Real.exp_add]; ring
    _ = ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖Fourier.fourierCoeffDist (V (Real.toNNReal t)) k‖ := by
        simp
    _ ≤ ‖V.toSpaceTimePM‖ := V.toSpaceTimePM.mul_norm_fourierCoeff_le_norm hk (Real.toNNReal t)
    _ ≤ ‖V‖ := norm_toSpaceTimePM_le_solutionSpaceX V

private theorem hasExpFourierDecay_linear_cannoneKarchSolution {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α)
    (hα1 : α < 1) (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ α)
    {t : ℝ} (ht : 0 < t) :
    Fourier.HasExpFourierDecay (μ * (α * t))
      (cannoneKarchSolution hμ v₀
        (hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ hα1))
        (Real.toNNReal t)) := by
  set V := weightedSolutionLinear hμ hα0 hα1 v₀ hv₀
  have hR : 0 < μ * (α * t) := mul_pos hμ (mul_pos hα0 ht)
  refine Fourier.hasExpFourierDecay_of_exp_mul_rpow_le hR (by positivity : (0 : ℝ) ≤ 2)
    (norm_nonneg V) fun k hk ↦ ?_
  rw [← backwardExpLinear_weightedSolutionLinear_eq hμ hα0 hα1 v₀ hv₀,
    fourierCoeffDist_backwardExpLinear, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.coe_toNNReal t ht.le]
  calc ‖Fourier.intVec k‖ ^ (2 : ℝ) * Real.exp (μ * (α * t) * ‖Fourier.intVec k‖) *
        (Real.exp (-(μ * (α * t)) * ‖Fourier.intVec k‖) *
          ‖Fourier.fourierCoeffDist (V (Real.toNNReal t)) k‖)
      = ‖Fourier.intVec k‖ ^ (2 : ℝ) *
          (Real.exp (μ * (α * t) * ‖Fourier.intVec k‖ +
              -(μ * (α * t)) * ‖Fourier.intVec k‖)) *
          ‖Fourier.fourierCoeffDist (V (Real.toNNReal t)) k‖ := by rw [Real.exp_add]; ring
    _ = ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖Fourier.fourierCoeffDist (V (Real.toNNReal t)) k‖ := by
        simp
    _ ≤ ‖V.toSpaceTimePM‖ := V.toSpaceTimePM.mul_norm_fourierCoeff_le_norm hk (Real.toNNReal t)
    _ ≤ ‖V‖ := norm_toSpaceTimePM_le_solutionSpaceX V

/-- Exponential Fourier decay of `cannoneKarchSolution` at every positive time $t > 0$ with decay
rate $R_\alpha = \max\{\mu \sqrt{t}, \mu \alpha t\}$. -/
theorem hasExpFourierDecay_cannoneKarchSolution {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α)
    (hα1 : α < 1) (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ α)
    {t : ℝ} (ht : 0 < t) :
    Fourier.HasExpFourierDecay (max (μ * Real.sqrt t) (μ * α * t))
      (cannoneKarchSolution hμ v₀
        (hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ hα1))
        (Real.toNNReal t)) := by
  have hlin : Fourier.HasExpFourierDecay (μ * α * t)
      (cannoneKarchSolution hμ v₀
        (hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ hα1))
        (Real.toNNReal t)) := by
    simpa only [mul_assoc] using hasExpFourierDecay_linear_cannoneKarchSolution hμ hα0 hα1 v₀ hv₀ ht
  rcases le_total (μ * Real.sqrt t) (μ * α * t) with hle | hle
  · rw [max_eq_right hle]; exact hlin
  · rw [max_eq_left hle]; exact hasExpFourierDecay_sqrt_cannoneKarchSolution hμ hα1 v₀ hv₀ ht

private theorem memPseudomeasure_of_hasExpFourierDecay {R a : ℝ} {u : PeriodicDist3 Vec3C}
    (hu : Fourier.HasExpFourierDecay R u) (_ : 0 ≤ a) :
    Fourier.MemPseudomeasure a u := by
  have hR : 0 < R := hu.pos
  obtain ⟨C, hC, hck⟩ := hu.exists_bound_forall (half_pos hR) (half_lt_self hR)
  set N : ℕ := ⌈a⌉₊
  set δ : ℝ := R / 2
  have hδ : 0 < δ := half_pos hR
  refine ⟨‖Fourier.fourierCoeffDist u 0‖ + C * ((N.factorial : ℝ) * δ⁻¹ ^ N), ?_⟩
  rintro _ ⟨k, rfl⟩; dsimp only
  by_cases hk : k = 0
  · subst hk
    have hr0 : (0 : ℝ) ^ a ≤ 1 := by
      by_cases ha0 : a = 0; · simp [ha0]
      simp [Real.zero_rpow ha0]
    rw [Fourier.intVec_zero, norm_zero]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr0).trans (le_add_of_nonneg_right (by positivity))
  · have h1 : 1 ≤ ‖Fourier.intVec k‖ := Fourier.one_le_norm_intVec_of_ne_zero hk
    have hpow : ‖Fourier.intVec k‖ ^ a ≤ ‖Fourier.intVec k‖ ^ N :=
      (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil a)).trans_eq (Real.rpow_natCast _ _)
    have hterm : (δ * ‖Fourier.intVec k‖) ^ N / N.factorial ≤ Real.exp (δ * ‖Fourier.intVec k‖) :=
      Real.pow_div_factorial_le_exp _ (by positivity) N
    have hfact_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.2 N.factorial_pos
    have hexp_bound : ‖Fourier.intVec k‖ ^ N * Real.exp (-δ * ‖Fourier.intVec k‖) ≤
        (N.factorial : ℝ) * δ⁻¹ ^ N := by
      have hmul : δ ^ N * (‖Fourier.intVec k‖ ^ N * Real.exp (-δ * ‖Fourier.intVec k‖)) ≤
          N.factorial := by
        calc δ ^ N * (‖Fourier.intVec k‖ ^ N * Real.exp (-δ * ‖Fourier.intVec k‖))
            = (N.factorial : ℝ) *
                (((δ * ‖Fourier.intVec k‖) ^ N / N.factorial) *
                  Real.exp (-δ * ‖Fourier.intVec k‖)) := by
              rw [mul_pow]; field_simp [hfact_pos.ne']
          _ ≤ (N.factorial : ℝ) *
                (Real.exp (δ * ‖Fourier.intVec k‖) * Real.exp (-δ * ‖Fourier.intVec k‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le) hfact_pos.le
          _ = N.factorial := by rw [← Real.exp_add]; simp
      calc ‖Fourier.intVec k‖ ^ N * Real.exp (-δ * ‖Fourier.intVec k‖)
          = δ⁻¹ ^ N * (δ ^ N * (‖Fourier.intVec k‖ ^ N * Real.exp (-δ * ‖Fourier.intVec k‖))) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
        _ ≤ δ⁻¹ ^ N * N.factorial := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (N.factorial : ℝ) * δ⁻¹ ^ N := mul_comm _ _
    calc ‖Fourier.intVec k‖ ^ a * ‖Fourier.fourierCoeffDist u k‖
        ≤ ‖Fourier.intVec k‖ ^ N * (C * Real.exp (-δ * ‖Fourier.intVec k‖)) :=
          mul_le_mul hpow (hck k) (norm_nonneg _) (by positivity)
      _ = C * (‖Fourier.intVec k‖ ^ N * Real.exp (-δ * ‖Fourier.intVec k‖)) := by ring
      _ ≤ C * ((N.factorial : ℝ) * δ⁻¹ ^ N) := mul_le_mul_of_nonneg_left hexp_bound hC
      _ ≤ _ := le_add_of_nonneg_left (norm_nonneg _)

/-- Smooth spatial pseudomeasure regularity: for small initial data, `cannoneKarchSolution`
belongs to $PM^a(\mathbb{T}^3)$ for **every** $a \ge 0$ at **every** positive time $t > 0$. -/
theorem memPseudomeasure_cannoneKarchSolution {μ : ℝ} (hμ : 0 < μ)
    (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ analyticitySmallDataRadius μ (1 / 2))
    {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 ≤ a) :
    Fourier.MemPseudomeasure a
      (cannoneKarchSolution hμ v₀
        (hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ (by norm_num)))
        (Real.toNNReal t)) :=
  memPseudomeasure_of_hasExpFourierDecay
    (hasExpFourierDecay_cannoneKarchSolution hμ (by norm_num) (by norm_num) v₀ hv₀ ht) ha

/-- **Spatial Analyticity of Small Cannone--Karch Solutions (Theorem 2)**:
for any $\mu > 0$ and $\alpha \in (0, 1)$, there exists $\varepsilon > 0$ such that for every
$v_0 \in PM^2_0(\mathbb{T}^3; \mathbb{C}^3)$ with $\|v_0\|_{PM^2} \le \varepsilon$, the global
mild Cannone--Karch solution $v \in \mathcal{PM}^2 \cap \mathcal{Z}^4$ is spatially analytic at
every positive time $t > 0$ on the complex periodic strip
$\mathcal{S}_{R_\alpha} = \{z \in \mathbb{C}^3 : \|\mathrm{Im}(z)\|_2 < R_\alpha\}$ of radius
$R_\alpha = \max\{\mu \sqrt{t}, \mu \alpha t\} > 0$, with convergent complex and real Taylor power
series on balls of full radius $R_\alpha$ and $PM^a$ regularity for all $a \ge 0$. -/
theorem analyticity_theorem {μ : ℝ} (hμ : 0 < μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v₀ : ZeroMeanVecPM3 2) (_ : ‖v₀‖ ≤ ε),
      ∃ (hv₀_exist : ‖v₀‖ ≤ existenceSmallDataRadius μ),
        ∀ (t : ℝ) (_ : 0 < t),
          let v_t := cannoneKarchSolution hμ v₀ hv₀_exist (Real.toNNReal t)
          let Rα := max (μ * Real.sqrt t) (μ * α * t)
          0 < Rα ∧
          Fourier.HasExpFourierDecay Rα v_t ∧
          DifferentiableOn ℂ (Fourier.holomorphicExt v_t) (Fourier.periodicStrip 3 Rα) ∧
          AnalyticOnNhd ℂ (Fourier.holomorphicExt v_t) (Fourier.periodicStrip 3 Rα) ∧
          (∀ z ∈ Fourier.periodicStrip 3 Rα, ∀ m : Fin 3 → ℤ,
            Fourier.holomorphicExt v_t
              (z + (2 * Real.pi : ℂ) • Fourier.ofRealVec (Fourier.intVec m)) =
              Fourier.holomorphicExt v_t z) ∧
          (∀ x : EuclideanSpace ℝ (Fin 3),
            Fourier.holomorphicExt v_t (Fourier.ofRealVec x) =
              Fourier.evalTorus v_t (Fourier.twoPiQuot x)) ∧
          (∀ x₀ : EuclideanSpace ℝ (Fin 3),
            ∃ p : FormalMultilinearSeries ℂ (Fourier.CVec 3) Vec3C,
              HasFPowerSeriesOnBall (Fourier.holomorphicExt v_t) p
                (Fourier.ofRealVec x₀) (ENNReal.ofReal Rα)) ∧
          (∀ x₀ : EuclideanSpace ℝ (Fin 3),
            ∃ q : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 3)) Vec3C,
              HasFPowerSeriesOnBall (fun x ↦ Fourier.evalTorus v_t (Fourier.twoPiQuot x))
                q x₀ (ENNReal.ofReal Rα)) ∧
          (∀ a : ℝ, 0 ≤ a → Fourier.MemPseudomeasure a v_t) := by
  refine ⟨analyticitySmallDataRadius μ α, analyticitySmallDataRadius_pos hμ hα1, fun v₀ hv₀ ↦ ?_⟩
  refine ⟨hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ hα1), fun t ht ↦ ?_⟩
  have hdec := hasExpFourierDecay_cannoneKarchSolution hμ hα0 hα1 v₀ hv₀ ht
  exact ⟨hdec.pos, hdec, hdec.differentiableOn_holomorphicExt, hdec.analyticOnNhd_holomorphicExt,
    fun z _ m ↦ Fourier.holomorphicExt_add_two_pi_intVec _ z m,
    fun x ↦ Fourier.holomorphicExt_ofRealVec _ x,
    fun x₀ ↦ hdec.exists_hasFPowerSeriesOnBall_holomorphicExt_ofRealVec x₀,
    fun x₀ ↦ hdec.exists_hasFPowerSeriesOnBall_evalTorus_twoPiQuot x₀,
    fun _ ha ↦ memPseudomeasure_of_hasExpFourierDecay hdec ha⟩

/-- Real-valued specialization of Theorem 2: when the small initial data $v_0 \in PM^2_0$ is
real-valued (`Fourier.IsRealVecDist v₀.toDist`), at every positive time $t > 0$ the classical
torus velocity field $u(t, x) = \mathrm{Re}(v(t, x)) \in \mathbb{R}^3$ is globally real-analytic
with convergent real power series on open Euclidean balls of radius
$R_\alpha = \max\{\mu \sqrt{t}, \mu \alpha t\}$. -/
theorem analyticity_real_theorem {μ : ℝ} (hμ : 0 < μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v₀ : ZeroMeanVecPM3 2) (_ : ‖v₀‖ ≤ ε)
      (_ : Fourier.IsRealVecDist v₀.toDist),
      ∃ (hv₀_exist : ‖v₀‖ ≤ existenceSmallDataRadius μ),
        ∀ (t : ℝ) (_ : 0 < t),
          let v_t := cannoneKarchSolution hμ v₀ hv₀_exist (Real.toNNReal t)
          let Rα := max (μ * Real.sqrt t) (μ * α * t)
          (∀ x : EuclideanSpace ℝ (Fin 3),
            Fourier.ofRealVec (Fourier.realEvalTorus v_t (Fourier.twoPiQuot x)) =
              Fourier.holomorphicExt v_t (Fourier.ofRealVec x)) ∧
          AnalyticOnNhd ℝ (fun x ↦ Fourier.realEvalTorus v_t (Fourier.twoPiQuot x)) Set.univ ∧
          ∀ x₀ : EuclideanSpace ℝ (Fin 3),
            ∃ q : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
              HasFPowerSeriesOnBall (fun x ↦ Fourier.realEvalTorus v_t (Fourier.twoPiQuot x))
                q x₀ (ENNReal.ofReal Rα) := by
  refine ⟨analyticitySmallDataRadius μ α, analyticitySmallDataRadius_pos hμ hα1,
    fun v₀ hv₀ hreal ↦ ?_⟩
  have hv₀_ex := hv₀.trans (analyticitySmallDataRadius_le_existenceSmallDataRadius hμ hα1)
  refine ⟨hv₀_ex, fun t ht ↦ ?_⟩
  exact
    (hasExpFourierDecay_cannoneKarchSolution hμ hα0 hα1 v₀ hv₀ ht).real_analytic_of_isRealVecDist
      (isRealVecDist_cannoneKarchSolution hμ v₀ hv₀_ex hreal (Real.toNNReal t))

end Papers.arxiv_2402_01038
