module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.HighDimensional.WeightedBoundedRIP
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2404_03761.BestSTerm
public import Papers.arxiv_2404_03761.WeightedCSCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Near-Optimal Polynomial Learning via Weighted Square-Root LASSO

This module formalizes Section 6.5 (Theorem `thm:main-res-poly`, Remark `rem:postprocess-sparse`,
and the sample-complexity analysis `\label{Ldef}`, `\label{universal-samp-disc}`,
`\label{samp-comp-CS}`) of Adcock, Brugiapaglia, Dexter, and Moraga (`arXiv:2404.03761v1`).

## Main declarations

* **Sample complexity (`\label{Ldef}`)**: `polyLearningL`, `polyTruncSize`,
  `one_lt_polyLearningL`, `one_le_polyTruncSize`, `polyTruncSize_le`.
* **Legendre BOS, wRIP bridge, and high-probability w-rNSP (`\label{universal-samp-disc}`,
  `\label{samp-comp-CS}`)**: `isBoundedOrthonormalSystem_legendre`,
  `polyWRIPConst`, `lamPoly`,
  `exists_highProb_legendre_wRIP_and_heavyCol_matrix`,
  `exists_highProb_legendre_wRIP_and_heavyCol`.
* **Projection residuals, empirical tail concentration, and `\label{thm:main-res-poly}`**:
  `norm_apply_le_one_of_inHoloClass`, `starProjection_legendreCoeff`,
  `hilbertL2Norm_matActHilbert_proj_sub_data_le`, `l2BochnerNorm_sub_legendreSum_le`,
  `prob_empirical_hyperbolicCross_tail_le`, `l2_poly_oracle_residual_bound`,
  `near_optimal_learning_poly`.
* **Post-processing sparse approximation (`\label{rem:postprocess-sparse}`)**:
  `polyPruneVec`, `polyTopSupport`, `postprocess_sparse_poly_of_error_bounds`,
  `postprocess_sparse_poly_recovery`.
* **Source-discrepancy counterexamples**: `ab_cs_def_double_sqrt_m_counterexample`,
  `thm_main_res_poly_unrestricted_lambda_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

private lemma matActHilbert_eq_sum {ι J V : Type*} [Fintype J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (A : Matrix ι J ℝ) (z : J → V) (i : ι) :
    matActHilbert A z i = ∑ j, A i j • z j := by rfl

private lemma hilbertL2Norm_eq_sqrt {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (z : J → V) : hilbertL2Norm z = Real.sqrt (∑ j, ‖z j‖ ^ 2) := by rfl

private lemma hilbertWeightedL1Norm_eq_sum {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (w : J → ℝ) (z : J → V) : hilbertWeightedL1Norm w z = ∑ j, w j * ‖z j‖ := by rfl

private lemma weightedSqrtLassoObj_eq {ι J V : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : J → ℝ) (lam : ℝ) (A : Matrix ι J ℝ)
    (f : ι → V) (z : J → V) :
    weightedSqrtLassoObj w lam A f z =
      lam * hilbertWeightedL1Norm w z + hilbertL2Norm (matActHilbert A z - f) := by rfl

/-! ### 1. Sample-Complexity Logarithm `L(m, ε)` and Truncation Size `n = ⌈m / L⌉` -/

section SampleComplexity

/-- Sample-complexity logarithmic factor `L(m, ε) = log m * (log^3 m + log ε⁻¹)`
(`\label{Ldef}`). -/
noncomputable def polyLearningL (m : ℕ) (ε : ℝ) : ℝ :=
  Real.log (m : ℝ) * (Real.log (m : ℝ) ^ 3 + Real.log ε⁻¹)

theorem polyLearningL_def (m : ℕ) (ε : ℝ) :
    polyLearningL m ε = Real.log (m : ℝ) * (Real.log (m : ℝ) ^ 3 + Real.log ε⁻¹) := by rfl

/-- Hyperbolic-cross truncation parameter `n = ⌈m / L(m, ε)⌉`. -/
noncomputable def polyTruncSize (m : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((m : ℝ) / polyLearningL m ε)

theorem polyTruncSize_def (m : ℕ) (ε : ℝ) :
    polyTruncSize m ε = Nat.ceil ((m : ℝ) / polyLearningL m ε) := by rfl

private lemma one_lt_log_of_three_le {m : ℕ} (hm : 3 ≤ m) : 1 < Real.log (m : ℝ) := by
  have he3 : Real.exp 1 < (m : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) (by exact_mod_cast hm)
  simpa using Real.log_lt_log (Real.exp_pos 1) he3

theorem one_lt_polyLearningL {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < polyLearningL m ε := by
  have hlogm := one_lt_log_of_three_le hm
  have hlogε : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
  have hpow : 1 < Real.log (m : ℝ) ^ 3 := one_lt_pow₀ hlogm (by norm_num)
  rw [polyLearningL_def]; nlinarith

theorem polyLearningL_pos {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < polyLearningL m ε := zero_lt_one.trans (one_lt_polyLearningL hm hε0 hε1)

theorem one_le_polyTruncSize {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ polyTruncSize m ε := by
  rw [polyTruncSize_def]
  exact Nat.ceil_pos.mpr
    (div_pos (by exact_mod_cast (by omega : 0 < m)) (polyLearningL_pos hm hε0 hε1))

theorem polyTruncSize_le {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    polyTruncSize m ε ≤ m := by
  rw [polyTruncSize_def, Nat.ceil_le]
  exact div_le_self (Nat.cast_nonneg m) (one_lt_polyLearningL hm hε0 hε1).le

theorem div_polyLearningL_le_polyTruncSize (m : ℕ) (ε : ℝ) :
    (m : ℝ) / polyLearningL m ε ≤ (polyTruncSize m ε : ℝ) := by
  rw [polyTruncSize_def]; exact Nat.le_ceil _

theorem polyTruncSize_le_two_mul_div {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hle : polyLearningL m ε ≤ (m : ℝ)) :
    (polyTruncSize m ε : ℝ) ≤ 2 * ((m : ℝ) / polyLearningL m ε) := by
  have h1 : 1 ≤ (m : ℝ) / polyLearningL m ε := (one_le_div (polyLearningL_pos hm hε0 hε1)).mpr hle
  have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ (m : ℝ) / polyLearningL m ε)
  rw [polyTruncSize_def]; linarith

end SampleComplexity

/-! ### 2. Legendre BOS, wRIP Bridge, and High-Probability w-rNSP -/

section LegendreBOSAndWRIP

/-- Multivariate Legendre polynomials `(Ψ_ν)_{ν ∈ Λ}` with weights `legendreWeight ν` form a
bounded orthonormal system on `(UnitCubeInf, uniformCubeMeasure)`. -/
theorem isBoundedOrthonormalSystem_legendre (Λ : Finset (ℕ →₀ ℕ)) :
    MeasureTheory.IsBoundedOrthonormalSystem uniformCubeMeasure
      (fun j : ↥Λ ↦ legendreMultiCube j.1) (fun j : ↥Λ ↦ legendreWeight j.1) := by
  rw [MeasureTheory.isBoundedOrthonormalSystem_iff]
  refine ⟨fun j ↦ measurable_legendreMultiCube j.1, fun j ↦ legendreWeight_pos j.1,
    fun j y ↦ abs_legendreMultiCube_le j.1 y, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa [sq] using integral_legendreMultiCube_mul j.1 j.1
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    simpa [hne] using integral_legendreMultiCube_mul i.1 j.1

/-- Universal constant `C_big ≥ 5` governing the high-probability w-rNSP regime
`m ≥ C_big * L(m, ε)`. -/
noncomputable def polyWRIPConst : ℝ :=
  max 5 (225 * (bounded_orthonormal_wrip_and_heavy_col_of_floor.{0, 0}
    (by norm_num : (0 : ℝ) < 1 / 5)).choose)

theorem polyWRIPConst_def :
    polyWRIPConst = max 5 (225 * (bounded_orthonormal_wrip_and_heavy_col_of_floor.{0, 0}
      (by norm_num : (0 : ℝ) < 1 / 5)).choose) := by rfl

theorem five_le_polyWRIPConst : 5 ≤ polyWRIPConst := le_max_left _ _

theorem polyWRIPConst_pos : 0 < polyWRIPConst := by linarith [five_le_polyWRIPConst]

/-- Canonical regularization parameter `λ(m, ε)` for `\label{thm:main-res-poly}`. -/
noncomputable def lamPoly (m : ℕ) (ε : ℝ) : ℝ :=
  1 / (2 * (1 / Real.sqrt (4 / 5)) *
    Real.sqrt (max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε))))

theorem lamPoly_def (m : ℕ) (ε : ℝ) :
    lamPoly m ε = 1 / (2 * (1 / Real.sqrt (4 / 5)) *
      Real.sqrt (max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε)))) := by rfl

theorem lamPoly_pos (m : ℕ) (ε : ℝ) : 0 < lamPoly m ε := by
  rw [lamPoly_def]
  have h1 : 0 < Real.sqrt (4 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have h2 : 0 < Real.sqrt (max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε))) :=
    Real.sqrt_pos.mpr (by positivity)
  positivity

theorem lamPoly_eq_of_le {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_large : polyWRIPConst * polyLearningL m ε ≤ (m : ℝ)) :
    lamPoly m ε = 1 / (2 * (1 / Real.sqrt (4 / 5)) *
      Real.sqrt ((m : ℝ) / (polyWRIPConst * polyLearningL m ε))) := by
  have hden : 0 < polyWRIPConst * polyLearningL m ε :=
    mul_pos polyWRIPConst_pos (polyLearningL_pos hm hε0 hε1)
  rw [lamPoly_def, max_eq_right ((one_le_div hden).mpr hm_large)]

theorem inv_lamPoly_le_of_lt {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_small : (m : ℝ) < polyWRIPConst * polyLearningL m ε) :
    (lamPoly m ε)⁻¹ ≤ 3 := by
  have hden : 0 < polyWRIPConst * polyLearningL m ε :=
    mul_pos polyWRIPConst_pos (polyLearningL_pos hm hε0 hε1)
  rw [lamPoly_def, max_eq_left ((div_le_one hden).mpr hm_small.le), Real.sqrt_one, mul_one,
    one_div, inv_inv]
  refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma log_two_div_eps_le_mul_polyLearningL {m : ℕ} (hm : 3 ≤ m) {ε ε₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {r : ℕ} (hr : 1 ≤ r) (hε₀ : ε / 2 ^ (r - 1) ≤ ε₀) :
    Real.log (2 / ε₀) ≤ (r : ℝ) * polyLearningL m ε := by
  have hlogm := one_lt_log_of_three_le hm
  have hlog2 : Real.log 2 < 1 := by
    simpa using Real.log_lt_log (by norm_num)
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
  have hlogε : 0 ≤ Real.log ε⁻¹ := (Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)).le
  have hdiv : 2 / ε₀ ≤ (2 : ℝ) ^ r * ε⁻¹ := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hε₀).trans_eq ?_
    rw [show (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hr]]
    field_simp [hε0.ne']
  have h1 : Real.log (2 / ε₀) ≤ (r : ℝ) * Real.log 2 + Real.log ε⁻¹ :=
    (Real.log_le_log (div_pos (by norm_num) (lt_of_lt_of_le (by positivity) hε₀)) hdiv).trans_eq
      (by rw [Real.log_mul (by positivity) (inv_pos.mpr hε0).ne', Real.log_pow])
  have hterm1 : (r : ℝ) * Real.log 2 ≤ (r : ℝ) * Real.log (m : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_left (hlog2.le.trans (one_le_pow₀ hlogm.le)) (by positivity)
  have hterm2 : Real.log ε⁻¹ ≤ (r : ℝ) * (Real.log (m : ℝ) * Real.log ε⁻¹) :=
    (le_mul_of_one_le_left hlogε hlogm.le).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hlogm.le) hlogε)
        (by exact_mod_cast hr))
  rw [polyLearningL_def]; nlinarith

private lemma log_exp_one_mul_card_hyperbolicCross_le {m : ℕ} (hm : 3 ≤ m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log (Real.exp 1 * ((hyperbolicCross (polyTruncSize m ε)).card : ℝ)) ≤
      6 * Real.log (m : ℝ) ^ 2 := by
  let n := polyTruncSize m ε
  have hn1 := one_le_polyTruncSize hm hε0 hε1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hcard_pos : (0 : ℝ) < ((hyperbolicCross n).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_hyperbolicCross hn1⟩
  have hlog_card : Real.log (Real.exp 1 * ((hyperbolicCross n).card : ℝ)) ≤
      2 + (2 + Real.logb 2 (n : ℝ)) * Real.log (n : ℝ) := by
    refine (Real.log_le_log (mul_pos (Real.exp_pos 1) hcard_pos)
      (mul_le_mul_of_nonneg_left (card_hyperbolicCross_le n hn1) (Real.exp_pos 1).le)).trans_eq ?_
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_rpow hn_pos]
    ring
  have hlogm := one_lt_log_of_three_le hm
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast polyTruncSize_le hm hε0 hε1)
  have hlogb : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (m : ℝ) :=
    (div_le_div₀ (zero_le_one.trans hlogm.le) hlogn_le (by norm_num)
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2)).trans_eq (by ring)
  have hquad : 2 + (2 + Real.logb 2 (n : ℝ)) * Real.log (n : ℝ) ≤
      2 + (2 + 2 * Real.log (m : ℝ)) * Real.log (m : ℝ) := by gcongr
  nlinarith

theorem measurableSet_legendre_wRIP_and_heavyCol (m : ℕ) (Λ : Finset (ℕ →₀ ℕ)) (k δ : ℝ) :
    MeasurableSet {y : Fin m → UnitCubeInf |
      (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1)
          y).IsWeightedRestrictedIsometry (fun j ↦ legendreWeight j.1) (74 * k) δ ∧
        ∀ j : ↥Λ, 36 * k < (legendreWeight j.1) ^ 2 →
          Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m
            (fun j : ↥Λ ↦ legendreMultiCube j.1) y i j) ^ 2) ≤
            (1 / 4) * (legendreWeight j.1 / Real.sqrt k)} :=
  ((isBoundedOrthonormalSystem_legendre Λ).measurableSet_isWeightedRestrictedIsometry m
      (74 * k) δ).inter
    ((isBoundedOrthonormalSystem_legendre Λ).measurableSet_heavy_col_norm_le m k)

/-- High-probability matrix-level wRIP and heavy-column bound on the hyperbolic cross
`Λ = hyperbolicCross (polyTruncSize m ε)` for `ε₀ ∈ [ε / 4, 1)` whenever
`m ≥ polyWRIPConst * L(m, ε)`. -/
theorem exists_highProb_legendre_wRIP_and_heavyCol_matrix {m : ℕ} (hm : 3 ≤ m) {ε ε₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε₀_lo : ε / 4 ≤ ε₀) (hε₀_hi : ε₀ < 1)
    (hm_large : polyWRIPConst * polyLearningL m ε ≤ (m : ℝ)) :
    let Λ := hyperbolicCross (polyTruncSize m ε)
    let w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
    let k : ℝ := (m : ℝ) / (polyWRIPConst * polyLearningL m ε)
    1 - ε₀ ≤ (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure).real
      {y : Fin m → UnitCubeInf |
        (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1)
            y).IsWeightedRestrictedIsometry w (74 * k) (1 / 5) ∧
          ∀ j : ↥Λ, 36 * k < (w j) ^ 2 →
            Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m
              (fun j : ↥Λ ↦ legendreMultiCube j.1) y i j) ^ 2) ≤
              (1 / 4) * (w j / Real.sqrt k)} := by
  intro Λ w k
  have hL_pos := polyLearningL_pos hm hε0 hε1
  have hk1 : 1 ≤ k := (one_le_div (mul_pos polyWRIPConst_pos hL_pos)).mpr hm_large
  have hnonempty : Nonempty ↥Λ :=
    ⟨⟨0, zero_mem_hyperbolicCross (one_le_polyTruncSize hm hε0 hε1)⟩⟩
  have hlogm := one_lt_log_of_three_le hm
  have hCL : 5 ≤ polyWRIPConst * polyLearningL m ε := by
    nlinarith [five_le_polyWRIPConst, one_lt_polyLearningL hm hε0 hε1]
  have h5k_le_m : k / (1 / 5 : ℝ) ≤ (m : ℝ) := by
    linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) < 5) hCL]
  have hlogk : Real.log (k / (1 / 5 : ℝ)) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) h5k_le_m
  have hlogN : Real.log (Real.exp 1 * (Fintype.card ↥Λ : ℝ)) ≤ 6 * Real.log (m : ℝ) ^ 2 := by
    simpa [Fintype.card_coe] using log_exp_one_mul_card_hyperbolicCross_le hm hε0 hε1
  have hlogε : Real.log (2 / ε₀) ≤ 3 * polyLearningL m ε := by
    simpa using log_two_div_eps_le_mul_polyLearningL hm hε0 hε1 (r := 3) (by omega)
      (by norm_num; exact hε₀_lo)
  have hC₀_spec := (bounded_orthonormal_wrip_and_heavy_col_of_floor.{0, 0}
    (by norm_num : (0 : ℝ) < 1 / 5)).choose_spec
  set C₀ := (bounded_orthonormal_wrip_and_heavy_col_of_floor.{0, 0}
    (by norm_num : (0 : ℝ) < 1 / 5)).choose
  have hfirst : Real.log (Real.exp 1 * (Fintype.card ↥Λ : ℝ)) *
      Real.log (k / (1 / 5 : ℝ)) ^ 2 ≤ 6 * Real.log (m : ℝ) ^ 4 :=
    (mul_le_mul hlogN (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogk 2)
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hlogε_nn' : 0 ≤ Real.log ε⁻¹ := (Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)).le
  have hinner : Real.log (Real.exp 1 * (Fintype.card ↥Λ : ℝ)) *
      Real.log (k / (1 / 5 : ℝ)) ^ 2 + Real.log (2 / ε₀) ≤ 9 * polyLearningL m ε := by
    rw [polyLearningL_def] at hlogε ⊢
    nlinarith [mul_nonneg (zero_le_one.trans hlogm.le) hlogε_nn']
  have hm_bound : C₀ * (1 / 5 : ℝ)⁻¹ ^ 2 * k *
      (Real.log (Real.exp 1 * (Fintype.card ↥Λ : ℝ)) *
        Real.log (k / (1 / 5 : ℝ)) ^ 2 + Real.log (2 / ε₀)) ≤ (m : ℝ) := by
    have hC₀_nn : 0 ≤ C₀ := zero_le_one.trans hC₀_spec.1
    refine (mul_le_mul_of_nonneg_left hinner (by positivity)).trans ?_
    rw [show C₀ * (1 / 5 : ℝ)⁻¹ ^ 2 * k * (9 * polyLearningL m ε) =
        (225 * C₀) / polyWRIPConst * (m : ℝ) by
      dsimp only [k]; field_simp [polyWRIPConst_pos.ne', hL_pos.ne']; ring]
    exact mul_le_of_le_one_left (Nat.cast_nonneg m)
      ((div_le_one polyWRIPConst_pos).mpr (le_max_right _ _))
  exact hC₀_spec.2 uniformCubeMeasure (isBoundedOrthonormalSystem_legendre Λ) (by omega) hk1
    (by norm_num) (by norm_num) (by linarith) (lt_of_lt_of_le (by positivity) hε₀_lo)
    hε₀_hi hm_bound

/-- High-probability Hilbert-valued weighted rNSP on `Λ = hyperbolicCross (polyTruncSize m ε)`
whenever `m ≥ polyWRIPConst * L(m, ε)` (`\label{universal-samp-disc}`,
`\label{samp-comp-CS}`). -/
theorem exists_highProb_legendre_wRIP_and_heavyCol {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (hm_large : polyWRIPConst * polyLearningL m ε ≤ (m : ℝ))
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    let Λ := hyperbolicCross (polyTruncSize m ε)
    let w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
    let k : ℝ := (m : ℝ) / (polyWRIPConst * polyLearningL m ε)
    1 - ε ≤ (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure).real
      {y : Fin m → UnitCubeInf |
        HasHilbertWeightedRNSP w k (1 / 2) (1 / Real.sqrt (4 / 5))
          (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y) V} := by
  intro Λ w k
  refine (exists_highProb_legendre_wRIP_and_heavyCol_matrix hm hε0 hε1
    (by linarith) hε1 hm_large).trans (measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _))
  have hk_pos : 0 < k := div_pos (by exact_mod_cast (by omega : 0 < m))
    (mul_pos polyWRIPConst_pos (polyLearningL_pos hm hε0 hε1))
  have hRNSP := hasHilbertWeightedRNSP_of_hasWeightedRIP (V := V) (w := w) hk_pos
    (fun j ↦ legendreWeight_pos j.1) le_rfl hy.1 hy.2
  rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at hRNSP
  exact hRNSP

end LegendreBOSAndWRIP

/-! ### 3. Projection Residuals and Empirical Tail Concentration -/

section ProjectionAndChernoff

/-- Every function in `InHoloClass b` is bounded in norm by `1` on `UnitCubeInf`. -/
theorem norm_apply_le_one_of_inHoloClass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : ℕ → ℝ} {f : UnitCubeInf → V} (hf : InHoloClass b f) (y : UnitCubeInf) : ‖f y‖ ≤ 1 := by
  rcases hf with ⟨_, F, _, _, _, _, hext, hbdd⟩
  rw [← TauCeti.Complexification.norm_ofReal, ← hext y]
  exact hbdd _ (unitCubeToComplex_mem_bernsteinRegion zero_le_one y)

/-- Orthogonal projection `V_h.starProjection` commutes with Bochner Legendre coefficients. -/
theorem starProjection_legendreCoeff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] {f : UnitCubeInf → V}
    (hf : Continuous f) (ν : ℕ →₀ ℕ) :
    V_h.starProjection (legendreCoeff f ν) =
      legendreCoeff (fun y ↦ V_h.starProjection (f y)) ν := by
  have hcont : Continuous (fun y : UnitCubeInf ↦ legendreMultiCube ν y • f y) :=
    (continuous_legendreMultiCube ν).smul hf
  obtain ⟨M, hM⟩ := (isCompact_range hcont.norm).bddAbove
  have hint : Integrable (fun y : UnitCubeInf ↦ legendreMultiCube ν y • f y)
      uniformCubeMeasure :=
    Integrable.of_bound hcont.aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall fun y ↦ (hM ⟨y, rfl⟩).trans (le_max_left M 0))
  rw [legendreCoeff_def, legendreCoeff_def, ← V_h.starProjection.integral_comp_comm hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    map_smul V_h.starProjection (legendreMultiCube ν y) (f y))

/-- Matrix action of `normalizedSamplingMatrix` on `z0 j = V_h.starProjection (c_j)` equals
`(1 / √m) • V_h.starProjection (f_Λ(y_i))`. -/
theorem matActHilbert_normalizedSamplingMatrix_proj_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    {m : ℕ} (Λ : Finset (ℕ →₀ ℕ)) (f : UnitCubeInf → V) (y : Fin m → UnitCubeInf) (i : Fin m) :
    matActHilbert (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y)
        (fun j ↦ V_h.starProjection (legendreCoeff f j.1)) i =
      (1 / Real.sqrt (m : ℝ)) •
        V_h.starProjection (legendrePartialSum Λ (legendreCoeff f) (y i)) := by
  rw [matActHilbert_eq_sum, legendrePartialSum_def,
    ← Finset.sum_coe_sort Λ (fun ν ↦ legendreMultiCube ν (y i) • legendreCoeff f ν),
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.normalizedSamplingMatrix_apply, map_smul, smul_smul, div_eq_mul_inv, mul_comm,
    one_div]

private lemma hilbertL2Norm_smul_le_const {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {v : Fin m → V} {E : ℝ} (hE : 0 ≤ E)
    (hv : ∀ i, ‖v i‖ ≤ E) :
    hilbertL2Norm (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) • v i) ≤ E := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [hilbertL2Norm_eq_sqrt, Real.sqrt_le_iff]; refine ⟨hE, ?_⟩
  calc ∑ i : Fin m, ‖(1 / Real.sqrt (m : ℝ)) • v i‖ ^ 2
      ≤ ∑ _i : Fin m, (1 / (m : ℝ)) * E ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
          Real.sq_sqrt hm_pos.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2)
          (by positivity)
    _ = E ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']

private lemma bddAbove_sub_starProjection {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    {b : ℕ → ℝ} {f : UnitCubeInf → V} (hf : InHoloClass b f) :
    BddAbove (Set.range fun x : UnitCubeInf ↦ ‖f x - V_h.starProjection (f x)‖) := by
  refine ⟨2, ?_⟩; rintro _ ⟨x, rfl⟩
  have hx := norm_apply_le_one_of_inHoloClass hf x
  exact (norm_sub_le _ _).trans (by linarith [V_h.norm_starProjection_apply_le (f x)])

/-- Deterministic residual bound for the projected hyperbolic-cross vector
`z0 j = V_h.starProjection (legendreCoeff f j.1)` against noisy measurements. -/
theorem hilbertL2Norm_matActHilbert_proj_sub_data_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    {m : ℕ} (hm : 1 ≤ m) (Λ : Finset (ℕ →₀ ℕ)) {b : ℕ → ℝ} {f : UnitCubeInf → V}
    (hf : InHoloClass b f) (y : Fin m → UnitCubeInf) (e : Fin m → V) :
    let A := Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y
    let z0 : ↥Λ → V := fun j ↦ V_h.starProjection (legendreCoeff f j.1)
    let d : Fin m → V := fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + e i)
    hilbertL2Norm (matActHilbert A z0 - d) ≤
      hilbertL2Norm (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) •
          (f (y i) - legendrePartialSum Λ (legendreCoeff f) (y i))) +
        sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - V_h.starProjection (f x)‖) +
        hilbertL2Norm e / Real.sqrt (m : ℝ) := by
  intro A z0 d
  let P_h := V_h.starProjection
  let f_Λ := legendrePartialSum Λ (legendreCoeff f)
  let t1 : Fin m → V := fun i ↦ (1 / Real.sqrt (m : ℝ)) • P_h (f_Λ (y i) - f (y i))
  let t2 : Fin m → V := fun i ↦ (1 / Real.sqrt (m : ℝ)) • (P_h (f (y i)) - f (y i))
  let t3 : Fin m → V := fun i ↦ (1 / Real.sqrt (m : ℝ)) • e i
  have hdecomp : matActHilbert A z0 - d = t1 + t2 - t3 := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, t1, t2, t3, d]
    rw [matActHilbert_normalizedSamplingMatrix_proj_eq V_h Λ f y i, map_sub]
    simp only [P_h, f_Λ, smul_sub, smul_add]; abel
  have ht1 : hilbertL2Norm t1 ≤
      hilbertL2Norm (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) - f_Λ (y i))) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((V_h.norm_starProjection_apply_le _).trans_eq (norm_sub_rev _ _)) (norm_nonneg _)
  have hEh_nn : 0 ≤ sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - P_h (f x)‖) :=
    Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact norm_nonneg _)
  have ht2 := hilbertL2Norm_smul_le_const hm hEh_nn (v := fun i ↦ P_h (f (y i)) - f (y i))
    fun i ↦ by rw [norm_sub_rev]; exact le_csSup (bddAbove_sub_starProjection V_h hf) ⟨y i, rfl⟩
  have ht3 : hilbertL2Norm t3 = hilbertL2Norm e / Real.sqrt (m : ℝ) :=
    (hilbertL2Norm_smul (1 / Real.sqrt (m : ℝ)) e).trans
      (by rw [abs_of_nonneg (by positivity), one_div_mul_eq_div])
  rw [hdecomp, ← ht3]
  exact (hilbertL2Norm_sub_le _ _).trans
    (add_le_add ((hilbertL2Norm_add_le t1 t2).trans (add_le_add ht1 ht2)) le_rfl)

private lemma l2BochnerNorm_comp_starProjection_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    {g : UnitCubeInf → V} (hg : Continuous g) :
    l2BochnerNorm (fun x ↦ V_h.starProjection (g x)) ≤ l2BochnerNorm g := by
  have hint : ∀ {h : UnitCubeInf → V}, Continuous h →
      Integrable (fun x : UnitCubeInf ↦ ‖h x‖ ^ 2) uniformCubeMeasure := fun hh ↦ by
    obtain ⟨M, hM⟩ := (isCompact_range (hh.norm.pow 2)).bddAbove
    exact Integrable.of_bound (hh.norm.pow 2).aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hM ⟨x, rfl⟩).trans (le_max_left M 0))
  rw [l2BochnerNorm_def, l2BochnerNorm_def]
  exact Real.sqrt_le_sqrt (integral_mono (hint (V_h.starProjection.continuous.comp hg)) (hint hg)
    fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (V_h.norm_starProjection_apply_le (g x)) 2)

/-- Deterministic `L^2_ϱ` error decomposition comparing `∑_{j ∈ Λ} Ψ_j cHat_j` with `f`. -/
theorem l2BochnerNorm_sub_legendreSum_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (Λ : Finset (ℕ →₀ ℕ)) {b : ℕ → ℝ} {f : UnitCubeInf → V} (hf : InHoloClass b f)
    (cHat : ↥Λ → V) :
    let z0 : ↥Λ → V := fun j ↦ V_h.starProjection (legendreCoeff f j.1)
    l2BochnerNorm (fun x ↦ f x - ∑ j : ↥Λ, legendreMultiCube j.1 x • cHat j) ≤
      sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - V_h.starProjection (f x)‖) +
        l2BochnerNorm (fun x ↦ f x - legendrePartialSum Λ (legendreCoeff f) x) +
        hilbertL2Norm (cHat - z0) := by
  intro z0; classical
  let P_h := V_h.starProjection; let f_Λ := legendrePartialSum Λ (legendreCoeff f)
  have hf_cont := continuous_of_inHoloClass hf
  have hfΛ_cont := continuous_legendrePartialSum Λ (legendreCoeff f)
  let cExt : (ℕ →₀ ℕ) → V := fun ν ↦ if h : ν ∈ Λ then z0 ⟨ν, h⟩ - cHat ⟨ν, h⟩ else 0
  have hsum_eq : ∀ x : UnitCubeInf,
      P_h (f_Λ x) - ∑ j : ↥Λ, legendreMultiCube j.1 x • cHat j =
        legendrePartialSum Λ cExt x := fun x ↦ by
    dsimp only [f_Λ]; rw [legendrePartialSum_def, legendrePartialSum_def,
      ← Finset.sum_coe_sort Λ (fun ν ↦ legendreMultiCube ν x • legendreCoeff f ν),
      map_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_coe_sort Λ (fun ν ↦ legendreMultiCube ν x • cExt ν)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [cExt, z0, P_h, smul_sub]
  have hdecomp : (fun x : UnitCubeInf ↦ f x - ∑ j : ↥Λ, legendreMultiCube j.1 x • cHat j) =
      ((fun x ↦ f x - P_h (f x)) + (fun x ↦ P_h (f x - f_Λ x))) +
        legendrePartialSum Λ cExt := by
    ext x; simp only [Pi.add_apply, map_sub, ← hsum_eq x]; abel
  have h1 := l2BochnerNorm_le_of_norm_le
    (Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact norm_nonneg _))
    (f := fun x ↦ f x - P_h (f x)) fun x ↦ le_csSup (bddAbove_sub_starProjection V_h hf) ⟨x, rfl⟩
  have h3 : l2BochnerNorm (legendrePartialSum Λ cExt) = hilbertL2Norm (cHat - z0) := by
    rw [l2BochnerNorm_def, l2BochnerNorm_legendrePartialSum,
      ← Finset.sum_coe_sort Λ (fun ν ↦ ‖cExt ν‖ ^ 2), hilbertL2Norm_sub_comm,
      hilbertL2Norm_eq_sqrt]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [cExt]
  rw [hdecomp, ← h3]
  exact (l2BochnerNorm_add_le_of_continuous ((hf_cont.sub (P_h.continuous.comp hf_cont)).add
      (P_h.continuous.comp (hf_cont.sub hfΛ_cont))) (continuous_legendrePartialSum Λ cExt)).trans
    (add_le_add ((l2BochnerNorm_add_le_of_continuous (hf_cont.sub (P_h.continuous.comp hf_cont))
      (P_h.continuous.comp (hf_cont.sub hfΛ_cont))).trans
        (add_le_add h1 (l2BochnerNorm_comp_starProjection_le V_h (hf_cont.sub hfΛ_cont)))) le_rfl)

private lemma exp_mul_log_two_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * Real.log 2) ≤ 1 + t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv; linarith

/-- One-sided empirical mean Chernoff bound for i.i.d. bounded nonnegative random variables
`0 ≤ g ≤ B` on a probability product space. -/
theorem bounded_nonneg_empirical_mean_chernoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_meas : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    {B : ℝ} (hB : 0 < B) (hgB : ∀ x, g x ≤ B) {m : ℕ} (hm : 1 ≤ m) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    let T := 2 * (∫ x, g x ∂μ) + 2 * (B / (m : ℝ)) * Real.log (2 / ε₀)
    MeasurableSet {y : Fin m → Ω | (m : ℝ)⁻¹ * ∑ i : Fin m, g (y i) ≤ T} ∧
      1 - ε₀ / 2 ≤ (Measure.pi fun _ : Fin m ↦ μ).real
        {y : Fin m → Ω | (m : ℝ)⁻¹ * ∑ i : Fin m, g (y i) ≤ T} := by
  intro T; let μProd : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  have hE_meas : MeasurableSet {y : Fin m → Ω | (m : ℝ)⁻¹ * ∑ i : Fin m, g (y i) ≤ T} :=
    measurableSet_le
      ((Finset.measurable_sum _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)).const_mul _)
      measurable_const
  refine ⟨hE_meas, ?_⟩
  by_cases hε₀2 : 2 ≤ ε₀
  · exact (sub_nonpos.mpr (by linarith)).trans measureReal_nonneg
  push Not at hε₀2
  let t : ℝ := Real.log 2 / B; have ht_pos : 0 < t := div_pos (Real.log_pos (by norm_num)) hB
  have hg_int : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg0 x)]; exact hgB x)
  have hexp_pt : ∀ x, Real.exp (t * g x) ≤ 1 + g x / B := fun x ↦ by
    rw [show t * g x = (g x / B) * Real.log 2 by dsimp [t]; ring]
    exact exp_mul_log_two_le_one_add (div_nonneg (hg0 x) hB.le) ((div_le_one hB).mpr (hgB x))
  have hexp_int : Integrable (fun x ↦ Real.exp (t * g x)) μ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp
      (hg_meas.const_mul t)).aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (hexp_pt x).trans (by linarith [(div_le_one hB).mpr (hgB x)]))
  have hmgf1 : ∫ x, Real.exp (t * g x) ∂μ ≤ Real.exp ((∫ x, g x ∂μ) / B) := by
    have hi := integral_mono hexp_int ((integrable_const 1).add (hg_int.div_const B)) hexp_pt
    dsimp only [Pi.add_apply] at hi
    rw [integral_add (integrable_const 1) (hg_int.div_const B), integral_const,
      probReal_univ, one_smul, integral_div] at hi
    exact hi.trans (by linarith [Real.add_one_le_exp ((∫ x, g x ∂μ) / B)])
  let M : (Fin m → Ω) → ℝ := fun y ↦ Real.exp (t * ∑ i : Fin m, g (y i))
  have hM_meas : Measurable M := Real.continuous_exp.measurable.comp
    ((Finset.measurable_sum _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)).const_mul t)
  have hM_int : Integrable M μProd := Integrable.of_bound hM_meas.aestronglyMeasurable
    (Real.exp (t * ((m : ℝ) * B))) (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun i _ ↦ hgB (y i)).trans_eq (by simp [nsmul_eq_mul])) ht_pos.le))
  have hM_prod : ∫ y, M y ∂μProd ≤ Real.exp ((m : ℝ) * (∫ x, g x ∂μ) / B) := by
    simp_rw [show ∀ y : Fin m → Ω, M y = ∏ i : Fin m, Real.exp (t * g (y i)) from fun y ↦ by
      simp only [M, Finset.mul_sum, Real.exp_sum]]
    rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (t * g x)), Fintype.card_fin]
    exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf1 m).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let τ : ℝ := Real.exp (t * (m : ℝ) * T)
  have hsub : {y : Fin m → Ω | (m : ℝ)⁻¹ * ∑ i : Fin m, g (y i) ≤ T}ᶜ ⊆
      {y : Fin m → Ω | τ ≤ M y} := fun y hy ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
    have h1 : (m : ℝ) * T < ∑ i : Fin m, g (y i) :=
      (mul_lt_mul_of_pos_left hy hm_pos).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul])
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h1.le ht_pos.le).trans_eq' (by ring))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hM_int τ
  have hcompl_le : μProd.real {y : Fin m → Ω | (m : ℝ)⁻¹ * ∑ i : Fin m, g (y i) ≤ T}ᶜ ≤
      ε₀ / 2 := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      (((le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hM_prod)).trans ?_)
    rw [← Real.exp_sub, show ε₀ / 2 = Real.exp (-Real.log (2 / ε₀)) by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]]
    refine Real.exp_le_exp.mpr ?_
    have hsum_nn : 0 ≤ (m : ℝ) * (∫ x, g x ∂μ) / B + Real.log (2 / ε₀) := add_nonneg
      (div_nonneg (mul_nonneg hm_pos.le (integral_nonneg hg0)) hB.le)
      (Real.log_nonneg ((one_le_div hε₀).mpr hε₀2.le))
    have hT_eq : t * (m : ℝ) * T =
        (2 * Real.log 2) * ((m : ℝ) * (∫ x, g x ∂μ) / B + Real.log (2 / ε₀)) := by
      dsimp only [t, T]; field_simp [hB.ne', hm_pos.ne']
    linarith [le_mul_of_one_le_left hsum_nn (by linarith [Real.log_two_gt_d9] :
      (1 : ℝ) ≤ 2 * Real.log 2)]
  have hcompl := measureReal_compl hE_meas (μ := μProd); rw [probReal_univ] at hcompl; linarith

/-- High-probability empirical hyperbolic-cross truncation tail concentration. -/
theorem prob_empirical_hyperbolicCross_tail_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hb_mon : InMonotoneLp p b) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {m : ℕ}, 3 ≤ m → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        {f : UnitCubeInf → V}, InHoloClass b f →
        let Λ := hyperbolicCross (polyTruncSize m ε)
        let E : Set (Fin m → UnitCubeInf) :=
          {y | hilbertL2Norm (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) •
              (f (y i) - legendrePartialSum Λ (legendreCoeff f) (y i))) ≤
            C_tail * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p)}
        MeasurableSet E ∧
          1 - ε / 2 ≤ (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure).real E := by
  obtain ⟨C₂, hC₂_pos, hL2⟩ := l2BochnerNorm_sub_hyperbolicCross_le hp0 hp1 hb hb_mon
  obtain ⟨Cinf, hCinf_pos, hLinf⟩ := norm_sub_hyperbolicCross_le hp0 hp1 hb hb_mon
  refine ⟨Real.sqrt (2 * C₂ ^ 2 + 4 * Cinf ^ 2), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro m hm ε hε0 hε1 V _ _ _ f hf Λ E
  let n := polyTruncSize m ε; have hn1 := one_le_polyTruncSize hm hε0 hε1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hL_pos := polyLearningL_pos hm hε0 hε1
  let g : UnitCubeInf → ℝ := fun x ↦ ‖f x - legendrePartialSum Λ (legendreCoeff f) x‖ ^ 2
  have hg_meas : Measurable g :=
    (((continuous_of_inHoloClass hf).sub
      (continuous_legendrePartialSum Λ _)).norm.pow 2).measurable
  have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ sq_nonneg _
  let B : ℝ := Cinf ^ 2 * (n : ℝ) ^ (2 - 2 / p)
  have hB_pos : 0 < B :=
    mul_pos (sq_pos_of_pos hCinf_pos) (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _)
  have hgB : ∀ x, g x ≤ B := fun x ↦ (pow_le_pow_left₀ (norm_nonneg _)
    ((hLinf hn1 hf).1 x) 2).trans_eq (by
      dsimp only [B]; rw [mul_pow]; congr 1
      rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring)
  have hmu_le : ∫ x, g x ∂uniformCubeMeasure ≤ C₂ ^ 2 * (n : ℝ) ^ (1 - 2 / p) := by
    have hsq := pow_le_pow_left₀ (l2BochnerNorm_nonneg _) (hL2 hn1 hf) 2
    rw [l2BochnerNorm_def, Real.sq_sqrt (integral_nonneg hg0)] at hsq
    refine hsq.trans_eq ?_
    rw [mul_pow]; congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
  obtain ⟨_, hEm_prob⟩ := bounded_nonneg_empirical_mean_chernoff uniformCubeMeasure hg_meas
    hg0 hB_pos hgB hm1 (by positivity : 0 < ε / 2)
  have hmL_pos : 0 < (m : ℝ) / polyLearningL m ε := div_pos hm_pos hL_pos
  have h2p : 2 < 2 / p := (lt_div_iff₀ hp0).mpr (by linarith)
  have hrpow1 := Real.rpow_le_rpow_of_nonpos hmL_pos (div_polyLearningL_le_polyTruncSize m ε)
    (by linarith : 1 - 2 / p ≤ 0)
  have hrpow2 := Real.rpow_le_rpow_of_nonpos hmL_pos (div_polyLearningL_le_polyTruncSize m ε)
    (by linarith : 2 - 2 / p ≤ 0)
  have hlog_bd : Real.log (2 / (ε / 2)) ≤ 2 * polyLearningL m ε := by
    simpa using log_two_div_eps_le_mul_polyLearningL hm hε0 hε1 (r := 2) (by omega) (by norm_num)
  have hB_m : B / (m : ℝ) * Real.log (2 / (ε / 2)) ≤
      2 * Cinf ^ 2 * ((m : ℝ) / polyLearningL m ε) ^ (1 - 2 / p) := by
    have h1 := mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow2 (sq_nonneg Cinf)) hm_pos.le) hlog_bd
      (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)) (by positivity)
    refine h1.trans_eq ?_
    rw [show ((m : ℝ) / polyLearningL m ε) ^ (2 - 2 / p) =
        ((m : ℝ) / polyLearningL m ε) ^ (1 : ℝ) *
          ((m : ℝ) / polyLearningL m ε) ^ (1 - 2 / p) by
      rw [← Real.rpow_add hmL_pos]; congr 1; ring, Real.rpow_one]
    field_simp [hm_pos.ne', hL_pos.ne']
  have hT_le : 2 * (∫ x, g x ∂uniformCubeMeasure) + 2 * (B / (m : ℝ)) * Real.log (2 / (ε / 2)) ≤
      (2 * C₂ ^ 2 + 4 * Cinf ^ 2) * ((m : ℝ) / polyLearningL m ε) ^ (1 - 2 / p) := by
    have h2mu := mul_le_mul_of_nonneg_left (hmu_le.trans (mul_le_mul_of_nonneg_left hrpow1
      (sq_nonneg C₂))) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hE_eq_sqrt : E = {y : Fin m → UnitCubeInf | Real.sqrt ((m : ℝ)⁻¹ * ∑ i : Fin m, g (y i)) ≤
      Real.sqrt (2 * C₂ ^ 2 + 4 * Cinf ^ 2) *
        ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p)} := by
    ext y; simp only [E, Set.mem_ofPred_eq, hilbertL2Norm_eq_sqrt]
    rw [show ∑ i : Fin m, ‖(1 / Real.sqrt (m : ℝ)) •
        (f (y i) - legendrePartialSum Λ (legendreCoeff f) (y i))‖ ^ 2 =
        (m : ℝ)⁻¹ * ∑ i : Fin m, g (y i) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
        Real.sq_sqrt hm_pos.le, one_div]]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq_sqrt]; exact measurableSet_le (Real.continuous_sqrt.measurable.comp
      ((Finset.measurable_sum _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)).const_mul _))
      measurable_const
  refine ⟨hE_meas, (by linarith : 1 - ε / 2 ≤ 1 - (ε / 2) / 2).trans
    (hEm_prob.trans (measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _)))⟩
  rw [hE_eq_sqrt, Set.mem_ofPred_eq]
  refine (Real.sqrt_le_sqrt (hy.trans hT_le)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity)]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hmL_pos.le]; congr 1; ring

end ProjectionAndChernoff

/-! ### 4. Deterministic Recovery, Theorem `thm:main-res-poly`, and Sparse Post-Processing -/

section MainPolyTheoremAndPruning

/-- Uniform weighted best `k`-term tail bound on `↥Λ` for the projected Legendre coefficient
vector `z0 j = V_h.starProjection (legendreCoeff f j.1)`. -/
theorem exists_weighted_oracle_tail_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hb_mon : InMonotoneLp p b) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ (Λ : Finset (ℕ →₀ ℕ)) {k : ℝ}, 0 < k →
      ∃ S_Λ : Finset ↥Λ, Matrix.weightedSupportCard (fun j : ↥Λ ↦ legendreWeight j.1) S_Λ ≤ k ∧
        ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
          (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
          {f : UnitCubeInf → V}, InHoloClass b f →
            ∑ j ∈ S_Λᶜ, legendreWeight j.1 * ‖V_h.starProjection (legendreCoeff f j.1)‖ ≤
              C_w * k ^ (1 - 1 / p) := by
  obtain ⟨C_w, hCw_pos, hmain⟩ :=
    best_s_term_weighted_convergence hp0 hp1 hb (hb_mon.inLpSeq hp0.le)
  refine ⟨C_w, hCw_pos, fun Λ {k} hk ↦ ?_⟩
  obtain ⟨S, hScard, hS⟩ := hmain hk (by linarith) (by norm_num : (1 : ℝ) ≤ 2)
  let S_Λ : Finset ↥Λ := Finset.univ.filter fun j : ↥Λ ↦ j.1 ∈ S
  have hinj : Function.Injective (fun j : ↥Λ ↦ j.1) := Subtype.val_injective
  refine ⟨S_Λ, ?_, fun {V} _ _ _ V_h _ {f} hf ↦ ?_⟩
  · have himg : S_Λ.image (fun j : ↥Λ ↦ j.1) ⊆ S := fun ν hν ↦ by
      rcases Finset.mem_image.mp hν with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
    rw [Matrix.weightedSupportCard_def, ← Finset.sum_image (f := fun ν ↦ (legendreWeight ν) ^ 2)
      (g := fun j : ↥Λ ↦ j.1) (s := S_Λ) fun _ _ _ _ h ↦ hinj h]
    exact (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ sq_nonneg _).trans
      ((Matrix.weightedSupportCard_def legendreWeight S).symm ▸ hScard)
  · have hbound := hS hf
    have hnn : ∀ ν : ℕ →₀ ℕ, 0 ≤ if ν ∈ S then 0 else legendreWeight ν * ‖legendreCoeff f ν‖ :=
      fun ν ↦ by
        by_cases h : ν ∈ S <;> simp [h, mul_nonneg (legendreWeight_pos ν).le (norm_nonneg _)]
    have hsum_tail := (summable_legendreWeight_mul_norm_legendreCoeff hp0 hp1 hb
      (hb_mon.inLpSeq hp0.le) hf).of_nonneg_of_le hnn fun ν ↦ by
        by_cases h : ν ∈ S <;> simp [h, mul_nonneg (legendreWeight_pos ν).le (norm_nonneg _)]
    have hwl1 : weightedLpNorm 1 legendreWeight (fun ν ↦ if ν ∈ S then 0 else legendreCoeff f ν) =
        ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else legendreWeight ν * ‖legendreCoeff f ν‖ := by
      rw [weightedLpNorm_def, div_one, Real.rpow_one]
      exact tsum_congr fun ν ↦ by
        by_cases hν : ν ∈ S <;> simp [hν, show (2 : ℝ) - 1 = 1 by norm_num]
    rw [hwl1, div_one] at hbound
    have hproj : ∑ j ∈ S_Λᶜ, legendreWeight j.1 * ‖V_h.starProjection (legendreCoeff f j.1)‖ ≤
        ∑ j ∈ S_Λᶜ, (if j.1 ∈ S then 0 else legendreWeight j.1 * ‖legendreCoeff f j.1‖) :=
      Finset.sum_le_sum fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [S_Λ] using Finset.mem_compl.mp hj)]
        exact mul_le_mul_of_nonneg_left (V_h.norm_starProjection_apply_le _)
          (legendreWeight_pos j.1).le
    refine hproj.trans ?_
    rw [← Finset.sum_image (g := fun j : ↥Λ ↦ j.1) (s := S_Λᶜ)
      (f := fun ν ↦ if ν ∈ S then 0 else legendreWeight ν * ‖legendreCoeff f ν‖)
      fun _ _ _ _ h ↦ hinj h]
    exact (hsum_tail.sum_le_tsum _ fun ν _ ↦ hnn ν).trans hbound

/-- Deterministic oracle recovery bound on a good weighted-rNSP realization. -/
theorem l2_poly_oracle_residual_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    {m : ℕ} (hm : 1 ≤ m) (Λ : Finset (ℕ →₀ ℕ)) {k ρ τ γ : ℝ} (hk : 0 < k) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hτ : 0 < τ) {b : ℕ → ℝ} {f : UnitCubeInf → V} (hf : InHoloClass b f)
    (y : Fin m → UnitCubeInf) (e : Fin m → V)
    (hRNSP : HasHilbertWeightedRNSP (fun j : ↥Λ ↦ legendreWeight j.1) k ρ τ
      (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y) V)
    {cHat : ↥Λ → V}
    (hcHat : IsGammaMinimizer V_h (weightedSqrtLassoObj (fun j : ↥Λ ↦ legendreWeight j.1)
      (1 / (2 * τ * Real.sqrt k))
      (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y)
      (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + e i))) γ cHat)
    {S_Λ : Finset ↥Λ} (hS : Matrix.weightedSupportCard (fun j : ↥Λ ↦ legendreWeight j.1) S_Λ ≤ k) :
    let w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
    let z0 : ↥Λ → V := fun j ↦ V_h.starProjection (legendreCoeff f j.1)
    let tail_coef := (∑ j ∈ S_Λᶜ, w j * ‖z0 j‖) / Real.sqrt k
    let tail_emp := hilbertL2Norm (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) •
      (f (y i) - legendrePartialSum Λ (legendreCoeff f) (y i)))
    let E_h := sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - V_h.starProjection (f x)‖)
    let R_data := tail_emp + E_h + hilbertL2Norm e / Real.sqrt (m : ℝ)
    hilbertWeightedL1Norm w (cHat - z0) / Real.sqrt k ≤
        (4 / (1 - ρ)) * tail_coef + ((7 - ρ) / (1 - ρ)) * τ * R_data + (4 / (1 - ρ)) * τ * γ ∧
      hilbertL2Norm (cHat - z0) ≤
        (2 * (3 + ρ) / (1 - ρ)) * tail_coef +
          ((11 + 2 * ρ - ρ ^ 2) / (1 - ρ)) * τ * R_data +
          (2 * (3 + ρ) / (1 - ρ)) * τ * γ ∧
      l2BochnerNorm (fun x ↦ f x - ∑ j : ↥Λ, legendreMultiCube j.1 x • cHat j) ≤
        E_h + l2BochnerNorm (fun x ↦ f x - legendrePartialSum Λ (legendreCoeff f) x) +
          (2 * (3 + ρ) / (1 - ρ)) * tail_coef +
          ((11 + 2 * ρ - ρ ^ 2) / (1 - ρ)) * τ * R_data +
          (2 * (3 + ρ) / (1 - ρ)) * τ * γ := by
  intro w z0 tail_coef tail_emp E_h R_data
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hw_pos : ∀ j : ↥Λ, 0 < w j := fun j ↦ legendreWeight_pos j.1
  have hz0_mem : ∀ j : ↥Λ, z0 j ∈ V_h := fun j ↦ V_h.starProjection_apply_mem _
  have hres := hilbertL2Norm_matActHilbert_proj_sub_data_le V_h hm Λ hf y e
  have hl1 := (weightedSqrtLasso_l1_recovery hRNSP hk hρ0 hρ1 hτ (fun j ↦ (hw_pos j).le)
    hcHat hz0_mem hS).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hres
      (mul_nonneg (div_nonneg (by linarith) h1mρ.le) hτ.le))) le_rfl)
  have hl2 := (weightedSqrtLasso_l2_recovery hRNSP hk hρ0 hρ1 hτ hw_pos hcHat hz0_mem hS).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hres
      (mul_nonneg (div_nonneg (by nlinarith) h1mρ.le) hτ.le))) le_rfl)
  exact ⟨hl1, hl2, ((l2BochnerNorm_sub_legendreSum_le V_h Λ hf cHat).trans
    (add_le_add le_rfl hl2)).trans_eq (by ring)⟩

private lemma hilbertL2Norm_le_hilbertWeightedL1Norm {J V : Type*} [Fintype J]
    [NormedAddCommGroup V] {w : J → ℝ} (hw : ∀ j, 1 ≤ w j) (z : J → V) :
    hilbertL2Norm z ≤ hilbertWeightedL1Norm w z := by
  have h1 : hilbertL2Norm z ≤ ∑ j : J, ‖z j‖ := by
    rw [hilbertL2Norm_eq_sqrt, Real.sqrt_le_iff]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
  exact h1.trans (Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_left (norm_nonneg _) (hw j))

private lemma l2BochnerNorm_sub_sum_le_of_weightedL1 {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (Λ : Finset (ℕ →₀ ℕ)) {b : ℕ → ℝ} {f : UnitCubeInf → V}
    (hf : InHoloClass b f) (S : Finset ↥Λ) (cHat : ↥Λ → V) :
    l2BochnerNorm (fun x ↦ f x - ∑ j ∈ S, legendreMultiCube j.1 x • cHat j) ≤
      1 + hilbertWeightedL1Norm (fun j : ↥Λ ↦ legendreWeight j.1) cHat := by
  classical
  let cExt : (ℕ →₀ ℕ) → V := fun ν ↦
    if h : ν ∈ Λ then if (⟨ν, h⟩ : ↥Λ) ∈ S then cHat ⟨ν, h⟩ else 0 else 0
  have hsum_eq : (fun x : UnitCubeInf ↦ ∑ j ∈ S, legendreMultiCube j.1 x • cHat j) =
      legendrePartialSum Λ cExt := by
    ext x; rw [legendrePartialSum_def,
      ← Finset.sum_coe_sort Λ (fun ν ↦ legendreMultiCube ν x • cExt ν)]
    simp_rw [show ∀ j : ↥Λ, legendreMultiCube j.1 x • cExt j.1 =
      if j ∈ S then legendreMultiCube j.1 x • cHat j else 0 from fun j ↦ by
        by_cases hj : j ∈ S <;> simp [cExt, hj], Finset.sum_ite_mem, Finset.univ_inter]
  have hf_l2 := l2BochnerNorm_le_of_norm_le zero_le_one (norm_apply_le_one_of_inHoloClass hf)
  have hnorm_l2 : l2BochnerNorm (legendrePartialSum Λ cExt) ≤ hilbertL2Norm cHat := by
    rw [l2BochnerNorm_def, l2BochnerNorm_legendrePartialSum,
      ← Finset.sum_coe_sort Λ (fun ν ↦ ‖cExt ν‖ ^ 2), hilbertL2Norm_eq_sqrt]
    exact Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun j _ ↦ by by_cases hj : j ∈ S <;> simp [cExt, hj])
  have hfHat_l2 := (hsum_eq ▸ hnorm_l2).trans (@hilbertL2Norm_le_hilbertWeightedL1Norm ↥Λ V _ _
    (fun j : ↥Λ ↦ legendreWeight j.1) (fun j : ↥Λ ↦ one_le_legendreWeight j.1) cHat)
  have hsub := l2BochnerNorm_sub_le_of_continuous (continuous_of_inHoloClass hf)
    (continuous_legendrePartialSum Λ cExt)
  rw [← hsum_eq] at hsub; exact hsub.trans (add_le_add hf_l2 hfHat_l2)

/-- Deterministic small-sample bound when `m < polyWRIPConst * L(m, ε)`. -/
theorem small_sample_poly_recovery {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (V_h : Submodule ℝ V) {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_small : (m : ℝ) < polyWRIPConst * polyLearningL m ε) {b : ℕ → ℝ} {f : UnitCubeInf → V}
    (hf : InHoloClass b f) (y : Fin m → UnitCubeInf) (e : Fin m → V) {γ : ℝ} (hγ : 0 ≤ γ)
    {cHat : ↥(hyperbolicCross (polyTruncSize m ε)) → V}
    (hcHat : IsGammaMinimizer V_h (weightedSqrtLassoObj
      (fun j ↦ legendreWeight j.1) (lamPoly m ε)
      (Matrix.normalizedSamplingMatrix m (fun j ↦ legendreMultiCube j.1) y)
      (fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + e i))) γ cHat) :
    hilbertWeightedL1Norm (fun j ↦ legendreWeight j.1) cHat ≤
        3 * (1 + hilbertL2Norm e / Real.sqrt (m : ℝ) + γ) ∧
      l2BochnerNorm (fun x ↦ f x - ∑ j : ↥(hyperbolicCross (polyTruncSize m ε)),
          legendreMultiCube j.1 x • cHat j) ≤
        4 + 3 * (hilbertL2Norm e / Real.sqrt (m : ℝ)) + 3 * γ := by
  let Λ := hyperbolicCross (polyTruncSize m ε)
  let w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
  let d : Fin m → V := fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + e i)
  have hopt := hcHat.2 0 (fun _ ↦ V_h.zero_mem)
  simp only [weightedSqrtLassoObj_eq, hilbertWeightedL1Norm_zero, mul_zero, zero_add,
    matActHilbert_zero, zero_sub, hilbertL2Norm_neg] at hopt
  have hd_le : hilbertL2Norm d ≤ 1 + hilbertL2Norm e / Real.sqrt (m : ℝ) := by
    have hsplit : d = (fun i ↦ (1 / Real.sqrt (m : ℝ)) • f (y i)) +
        (fun i ↦ (1 / Real.sqrt (m : ℝ)) • e i) := by ext i; simp [d, smul_add]
    have h1 := hilbertL2Norm_smul_le_const (by omega : 1 ≤ m) zero_le_one fun i ↦
      norm_apply_le_one_of_inHoloClass hf (y i)
    have h2 : hilbertL2Norm (fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) • e i) =
        hilbertL2Norm e / Real.sqrt (m : ℝ) :=
      (hilbertL2Norm_smul (1 / Real.sqrt (m : ℝ)) e).trans
        (by rw [abs_of_nonneg (by positivity), one_div_mul_eq_div])
    rw [hsplit]; exact (hilbertL2Norm_add_le _ _).trans (h2 ▸ add_le_add h1 le_rfl)
  have hL1_le : hilbertWeightedL1Norm w cHat ≤
      3 * (1 + hilbertL2Norm e / Real.sqrt (m : ℝ) + γ) := by
    have hlam_mul : lamPoly m ε * hilbertWeightedL1Norm w cHat ≤
        1 + hilbertL2Norm e / Real.sqrt (m : ℝ) + γ :=
      (le_add_of_nonneg_right (hilbertL2Norm_nonneg _)).trans
        (hopt.trans (add_le_add hd_le le_rfl))
    rw [← le_div_iff₀' (lamPoly_pos m ε), div_eq_inv_mul] at hlam_mul
    exact hlam_mul.trans (mul_le_mul_of_nonneg_right (inv_lamPoly_le_of_lt hm hε0 hε1 hm_small)
      (add_nonneg (add_nonneg zero_le_one
        (div_nonneg (hilbertL2Norm_nonneg _) (Real.sqrt_nonneg _))) hγ))
  have hsub : l2BochnerNorm (fun x ↦ f x - ∑ j : ↥Λ, legendreMultiCube j.1 x • cHat j) ≤
      1 + hilbertWeightedL1Norm w cHat :=
    l2BochnerNorm_sub_sum_le_of_weightedL1 Λ hf Finset.univ cHat
  exact ⟨hL1_le, by linarith only [hsub, hL1_le]⟩

/-- Coordinatewise hard-thresholding operator keeping entries in `S` and zeroing `Sᶜ`. -/
def polyPruneVec {J V : Type*} [Zero V] [DecidableEq J] (S : Finset J) (z : J → V) (j : J) :
    V :=
  if j ∈ S then z j else 0

theorem polyPruneVec_def {J V : Type*} [Zero V] [DecidableEq J] (S : Finset J) (z : J → V) :
    polyPruneVec S z = fun j ↦ if j ∈ S then z j else 0 := by rfl

@[simp, grind =]
theorem polyPruneVec_apply {J V : Type*} [Zero V] [DecidableEq J] (S : Finset J) (z : J → V)
    (j : J) : polyPruneVec S z j = if j ∈ S then z j else 0 := by rfl

section PolyTopSupport

variable {J V : Type*} [Fintype J] [NormedAddCommGroup V]

private lemma exists_poly_top_support (s : ℕ) (z : J → V) :
    ∃ S : Finset J, S.card = min s (Fintype.card J) ∧ ∀ j ∈ S, ∀ j' ∉ S, ‖z j'‖ ≤ ‖z j‖ := by
  classical
  induction s with
  | zero => exact ⟨∅, by simp, fun _ hj ↦ absurd hj (Finset.notMem_empty _)⟩
  | succ s ih =>
    obtain ⟨S₀, hcard₀, hord₀⟩ := ih
    by_cases hne : (S₀ᶜ : Finset J).Nonempty
    · obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image S₀ᶜ (fun j ↦ ‖z j‖) hne
      have := Finset.card_pos.mpr hne; have := Finset.card_add_card_compl S₀
      refine ⟨insert j₀ S₀, by rw [Finset.card_insert_of_notMem
        (Finset.mem_compl.mp hj₀_mem)]; omega, fun j hj j' hj' ↦ ?_⟩
      have hj'_not₀ : j' ∉ S₀ := fun h ↦ hj' (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp hj with rfl | hj₀
      · exact hj₀_max j' (Finset.mem_compl.mpr hj'_not₀)
      · exact hord₀ j hj₀ j' hj'_not₀
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hne; subst hne
      have : Fintype.card J ≤ s := by simpa [Finset.card_univ] using hcard₀
      exact ⟨Finset.univ, by rw [Finset.card_univ]; omega,
        fun _ _ j' hj' ↦ absurd (Finset.mem_univ j') hj'⟩

/-- Deterministic top-`s` index set selecting `min s |J|` entries of largest norm `‖z j‖`. -/
noncomputable def polyTopSupport (s : ℕ) (z : J → V) : Finset J :=
  (exists_poly_top_support s z).choose

theorem card_polyTopSupport (s : ℕ) (z : J → V) :
    (polyTopSupport s z).card = min s (Fintype.card J) :=
  (exists_poly_top_support s z).choose_spec.1

theorem card_polyTopSupport_le (s : ℕ) (z : J → V) : (polyTopSupport s z).card ≤ s :=
  (card_polyTopSupport s z).trans_le (min_le_left _ _)

theorem norm_le_of_mem_polyTopSupport {s : ℕ} {z : J → V} {j j' : J}
    (hj : j ∈ polyTopSupport s z) (hj' : j' ∉ polyTopSupport s z) : ‖z j'‖ ≤ ‖z j‖ :=
  (exists_poly_top_support s z).choose_spec.2 j hj j' hj'

end PolyTopSupport

private lemma sum_compl_le_of_poly_top_set {J : Type*} [Fintype J] [DecidableEq J] {f : J → ℝ}
    (hf : ∀ j, 0 ≤ f j) {S T : Finset J} (hcard : T.card ≤ S.card)
    (hord : ∀ j ∈ S, ∀ j' ∉ S, f j' ≤ f j) : ∑ j ∈ Sᶜ, f j ≤ ∑ j ∈ Tᶜ, f j := by
  have hsdiff_card : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T; rw [Finset.inter_comm] at h1; omega
  have hsdiff_sum : ∑ j ∈ T \ S, f j ≤ ∑ j ∈ S \ T, f j := by
    by_cases hne : (T \ S).Nonempty
    · obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_max_image (T \ S) f hne
      calc ∑ j ∈ T \ S, f j ≤ ((T \ S).card : ℝ) * f j₀ :=
            (Finset.sum_le_sum fun j hj ↦ hj₀_max j hj).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ ((S \ T).card : ℝ) * f j₀ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hsdiff_card) (hf j₀)
        _ ≤ ∑ j ∈ S \ T, f j := (by rw [Finset.sum_const, nsmul_eq_mul] :
            ((S \ T).card : ℝ) * f j₀ = ∑ _j ∈ S \ T, f j₀).symm ▸ Finset.sum_le_sum fun j hj ↦
              hord j (Finset.mem_sdiff.mp hj).1 j₀ (Finset.mem_sdiff.mp hj₀).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun j _ ↦ hf j
  rw [show Sᶜ = (T \ S) ∪ (S ∪ T)ᶜ by ext x; simp; tauto,
    show Tᶜ = (S \ T) ∪ (S ∪ T)ᶜ by ext x; simp; tauto,
    Finset.sum_union (by rw [Finset.disjoint_left]; simp; tauto),
    Finset.sum_union (by rw [Finset.disjoint_left]; simp; tauto)]
  linarith

theorem hilbertL2Norm_sub_polyTopSupport_le {J V : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] (z : J → V) {s t : ℕ} (hts : t < s) {T : Finset J}
    (hT : T.card ≤ t) :
    hilbertL2Norm (z - polyPruneVec (polyTopSupport s z) z) ≤
      (1 / Real.sqrt ((s - t : ℕ) : ℝ)) * ∑ j ∈ Tᶜ, ‖z j‖ := by
  set S := polyTopSupport s z
  have htail : ∑ j : J, ‖(z - polyPruneVec S z) j‖ ^ 2 = ∑ j ∈ Sᶜ, ‖z j‖ ^ 2 := by
    simp_rw [show ∀ j : J, ‖(z - polyPruneVec S z) j‖ ^ 2 = if j ∈ Sᶜ then ‖z j‖ ^ 2 else 0 from
      fun j ↦ by by_cases hj : j ∈ S <;> simp [polyPruneVec_apply, hj],
      Finset.sum_ite_mem, Finset.univ_inter]
  rw [hilbertL2Norm_eq_sqrt, htail]
  have hT_nn : 0 ≤ ∑ j ∈ Tᶜ, ‖z j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  by_cases hne : (Sᶜ : Finset J).Nonempty
  · have hScard : S.card = s := by
      have := Finset.card_pos.mpr hne; have := Finset.card_add_card_compl S
      have hc : S.card = min s (Fintype.card J) := card_polyTopSupport s z
      rw [Nat.min_def] at hc; split_ifs at hc <;> omega
    let c : ℝ := ((s - t : ℕ) : ℝ)
    have hsub : 0 < c := by dsimp only [c]; exact_mod_cast Nat.sub_pos_of_lt hts
    have hsdiff : s - t ≤ (S \ T).card := by have := Finset.le_card_sdiff T S; omega
    have hmax : ∀ j' ∈ Sᶜ, ‖z j'‖ ≤ (1 / c) * ∑ j ∈ Tᶜ, ‖z j‖ := fun j' hj' ↦ by
      rw [one_div_mul_eq_div, le_div_iff₀' hsub]
      calc c * ‖z j'‖ ≤ ((S \ T).card : ℝ) * ‖z j'‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [c]; exact_mod_cast hsdiff) (norm_nonneg _)
        _ ≤ ∑ j ∈ S \ T, ‖z j‖ := (by rw [Finset.sum_const, nsmul_eq_mul] :
            ((S \ T).card : ℝ) * ‖z j'‖ = ∑ _j ∈ S \ T, ‖z j'‖).symm ▸ Finset.sum_le_sum
              fun j hj ↦ norm_le_of_mem_polyTopSupport (Finset.mem_sdiff.mp hj).1
                (Finset.mem_compl.mp hj')
        _ ≤ ∑ j ∈ Tᶜ, ‖z j‖ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2) fun _ _ _ ↦ norm_nonneg _
    have hsum_le := sum_compl_le_of_poly_top_set (fun _ ↦ norm_nonneg _)
      (by omega : T.card ≤ S.card) fun j hj j' hj' ↦ norm_le_of_mem_polyTopSupport hj hj'
    refine (Real.sqrt_le_iff).mpr ⟨mul_nonneg (by positivity) hT_nn, ?_⟩
    calc ∑ j' ∈ Sᶜ, ‖z j'‖ ^ 2
        ≤ ∑ j' ∈ Sᶜ, ((1 / c) * ∑ j ∈ Tᶜ, ‖z j‖) * ‖z j'‖ := Finset.sum_le_sum fun j' hj' ↦
            (sq (‖z j'‖)).symm ▸ mul_le_mul_of_nonneg_right (hmax j' hj') (norm_nonneg _)
      _ ≤ (1 / c) * (∑ j ∈ Tᶜ, ‖z j‖) * (∑ j ∈ Tᶜ, ‖z j‖) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by positivity) hT_nn)
      _ = ((1 / Real.sqrt c) * ∑ j ∈ Tᶜ, ‖z j‖) ^ 2 := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hsub.le]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Real.sqrt_zero]
    exact mul_nonneg (by positivity) hT_nn

theorem hilbertL2Norm_polyPruneVec_topSupport_sub_le {J V : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] {w : J → ℝ} (hw : ∀ j, 1 ≤ w j) {s : ℕ} (hs : 1 ≤ s)
    (zHat zTrue : J → V) {T : Finset J} (hT : Matrix.weightedSupportCard w T ≤ (s : ℝ) / 2) :
    hilbertL2Norm (polyPruneVec (polyTopSupport s zHat) zHat - zTrue) ≤
      hilbertL2Norm (zHat - zTrue) + Real.sqrt (2 / (s : ℝ)) *
        (hilbertWeightedL1Norm w (zHat - zTrue) + ∑ j ∈ Tᶜ, w j * ‖zTrue j‖) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hTw : (T.card : ℝ) ≤ Matrix.weightedSupportCard w T := by
    rw [Matrix.weightedSupportCard_def, show (T.card : ℝ) = ∑ _j ∈ T, (1 : ℝ) by simp]
    exact Finset.sum_le_sum fun j _ ↦ by nlinarith [hw j]
  have hTcard : T.card ≤ s / 2 := by
    have : 2 * T.card ≤ s := by exact_mod_cast (by linarith [hTw.trans hT] : 2 * (T.card : ℝ) ≤ s)
    omega
  have hts : s / 2 < s := Nat.div_lt_self hs (by decide)
  have hsub : (0 : ℝ) < ((s - s / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hts
  have hcoef : 1 / Real.sqrt ((s - s / 2 : ℕ) : ℝ) ≤ Real.sqrt (2 / (s : ℝ)) := by
    refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [div_pow, one_pow, Real.sq_sqrt hsub.le, Real.sq_sqrt (by positivity),
      div_le_div_iff₀ hsub hs_pos, one_mul]
    exact_mod_cast (by omega : s ≤ 2 * (s - s / 2))
  have hl1 : ∑ j ∈ Tᶜ, ‖zHat j‖ ≤
      hilbertWeightedL1Norm w (zHat - zTrue) + ∑ j ∈ Tᶜ, w j * ‖zTrue j‖ := by
    calc ∑ j ∈ Tᶜ, ‖zHat j‖
        ≤ ∑ j ∈ Tᶜ, (w j * ‖(zHat - zTrue) j‖ + w j * ‖zTrue j‖) :=
          Finset.sum_le_sum fun j _ ↦ by
            have htri : ‖zHat j‖ ≤ ‖(zHat - zTrue) j‖ + ‖zTrue j‖ := by
              simpa using norm_add_le (zHat j - zTrue j) (zTrue j)
            nlinarith [hw j, norm_nonneg (zHat j)]
      _ ≤ hilbertWeightedL1Norm w (zHat - zTrue) + ∑ j ∈ Tᶜ, w j * ‖zTrue j‖ := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ mul_nonneg (zero_le_one.trans (hw j)) (norm_nonneg _)) le_rfl
  have htri : hilbertL2Norm (polyPruneVec (polyTopSupport s zHat) zHat - zTrue) ≤
      hilbertL2Norm (zHat - zTrue) +
        hilbertL2Norm (zHat - polyPruneVec (polyTopSupport s zHat) zHat) := by
    rw [show polyPruneVec (polyTopSupport s zHat) zHat - zTrue =
        (zHat - zTrue) - (zHat - polyPruneVec (polyTopSupport s zHat) zHat) by abel]
    exact hilbertL2Norm_sub_le _ _
  exact htri.trans (add_le_add le_rfl ((hilbertL2Norm_sub_polyTopSupport_le zHat hts hTcard).trans
    (mul_le_mul hcoef hl1 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Real.sqrt_nonneg _))))

/-- Deterministic post-processing pruning bound. -/
theorem postprocess_sparse_poly_of_error_bounds {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (Λ : Finset (ℕ →₀ ℕ)) {b : ℕ → ℝ} {f : UnitCubeInf → V} (hf : InHoloClass b f)
    {s : ℕ} (hs : 1 ≤ s) {k : ℝ} (hk : 0 < k) (hks : k ≤ (s : ℝ) / 2)
    {T : Finset ↥Λ} (hT : Matrix.weightedSupportCard (fun j : ↥Λ ↦ legendreWeight j.1) T ≤ k)
    (cHat : ↥Λ → V) :
    let z0 : ↥Λ → V := fun j ↦ V_h.starProjection (legendreCoeff f j.1)
    let w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
    let S_top := polyTopSupport s cHat
    S_top.card ≤ s ∧
      l2BochnerNorm (fun x ↦ f x - ∑ j ∈ S_top, legendreMultiCube j.1 x • cHat j) ≤
        sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - V_h.starProjection (f x)‖) +
          l2BochnerNorm (fun x ↦ f x - legendrePartialSum Λ (legendreCoeff f) x) +
          hilbertL2Norm (cHat - z0) +
          hilbertWeightedL1Norm w (cHat - z0) / Real.sqrt k +
          (∑ j ∈ Tᶜ, w j * ‖z0 j‖) / Real.sqrt k := by
  intro z0 w S_top
  refine ⟨card_polyTopSupport_le s cHat, ?_⟩
  have hsum_eq : (fun x : UnitCubeInf ↦ f x - ∑ j ∈ S_top, legendreMultiCube j.1 x • cHat j) =
      fun x ↦ f x - ∑ j : ↥Λ, legendreMultiCube j.1 x • polyPruneVec S_top cHat j := by
    ext x; congr 1
    simp_rw [show ∀ j : ↥Λ, legendreMultiCube j.1 x • polyPruneVec S_top cHat j =
      if j ∈ S_top then legendreMultiCube j.1 x • cHat j else 0 from fun j ↦ by
        by_cases hj : j ∈ S_top <;> simp [polyPruneVec_apply, hj],
      Finset.sum_ite_mem, Finset.univ_inter]
  have hprune := hilbertL2Norm_polyPruneVec_topSupport_sub_le
    (fun j : ↥Λ ↦ one_le_legendreWeight j.1) hs cHat z0 (hT.trans hks)
  have hcoef : Real.sqrt (2 / (s : ℝ)) ≤ 1 / Real.sqrt k := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity), div_pow, one_pow, Real.sq_sqrt hk.le,
      div_le_div_iff₀ (by exact_mod_cast hs) hk]; linarith
  have hnn : 0 ≤ hilbertWeightedL1Norm w (cHat - z0) + ∑ j ∈ Tᶜ, w j * ‖z0 j‖ :=
    add_nonneg (hilbertWeightedL1Norm_nonneg (w := w) (fun j ↦ (legendreWeight_pos j.1).le) _)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (legendreWeight_pos j.1).le (norm_nonneg _))
  have hmul := (mul_le_mul_of_nonneg_right hcoef hnn).trans_eq (by ring :
    (1 / Real.sqrt k) * (hilbertWeightedL1Norm w (cHat - z0) + ∑ j ∈ Tᶜ, w j * ‖z0 j‖) =
      hilbertWeightedL1Norm w (cHat - z0) / Real.sqrt k + (∑ j ∈ Tᶜ, w j * ‖z0 j‖) / Real.sqrt k)
  rw [hsum_eq]
  exact (l2BochnerNorm_sub_legendreSum_le V_h Λ hf (polyPruneVec S_top cHat)).trans
    ((add_le_add le_rfl (hprune.trans (add_le_add le_rfl hmul))).trans_eq (by ring))

private lemma tau_wrip_le : 1 / Real.sqrt (4 / 5) ≤ (6 / 5 : ℝ) := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  refine (sq_le_sq₀ (by norm_num) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma prob_inter_ge_one_sub {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {E₁ E₂ : Set α} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) {ε : ℝ} (h₁ : 1 - ε / 2 ≤ ν.real E₁)
    (h₂ : 1 - ε / 2 ≤ ν.real E₂) : 1 - ε ≤ ν.real (E₁ ∩ E₂) := by
  have hc1 := measureReal_compl hE₁ (μ := ν); have hc2 := measureReal_compl hE₂ (μ := ν)
  have h := measureReal_compl (hE₁.inter hE₂) (μ := ν); rw [probReal_univ] at hc1 hc2 h
  have hc12 : ν.real (E₁ ∩ E₂)ᶜ ≤ ε := by
    rw [Set.compl_inter]; exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
  linarith

private lemma combine_large_sample_full
    {L_err E_h B_l2 tail_c R_d rpow E_e γ C₂ CwCs C_tail C τ : ℝ}
    (hE_e : 0 ≤ E_e) (hγ : 0 ≤ γ) (hrpow : 0 ≤ rpow)
    (hτ1 : τ ≤ 6 / 5) (hRd0 : 0 ≤ R_d) (hB : B_l2 ≤ C₂ * rpow) (htc : tail_c ≤ CwCs * rpow)
    (hRd : R_d ≤ C_tail * rpow + E_h + E_e) (hC : C₂ + CwCs + C_tail ≤ C)
    (hC₂ : 0 ≤ C₂) (hCwCs : 0 ≤ CwCs) (hC_tail : 0 ≤ C_tail)
    (hl2 : L_err ≤ E_h + B_l2 + 14 * tail_c + (47 / 2) * τ * R_d + 14 * τ * γ) :
    L_err ≤ 30 * (C * rpow + E_e + E_h + γ) := by
  have h1 : (47 / 2 : ℝ) * τ * R_d ≤ 29 * (C_tail * rpow + E_h + E_e) := by
    nlinarith [mul_nonneg hC_tail hrpow]
  have h2 : 14 * τ * γ ≤ 17 * γ := by nlinarith
  have h3 : (C₂ + 14 * CwCs + 29 * C_tail) * rpow ≤ 30 * C * rpow :=
    mul_le_mul_of_nonneg_right (by linarith) hrpow
  linarith

private lemma combine_large_sample_pruned
    {L_err E_h B_l2 l2_err l1_err tail_c R_d rpow E_e γ C₂ CwCs C_tail C τ : ℝ}
    (hE_h : 0 ≤ E_h) (hE_e : 0 ≤ E_e) (hγ : 0 ≤ γ) (hrpow : 0 ≤ rpow)
    (hτ1 : τ ≤ 6 / 5) (hRd0 : 0 ≤ R_d) (hB : B_l2 ≤ C₂ * rpow) (htc : tail_c ≤ CwCs * rpow)
    (hRd : R_d ≤ C_tail * rpow + E_h + E_e) (hC : C₂ + CwCs + C_tail ≤ C)
    (hC₂ : 0 ≤ C₂) (hCwCs : 0 ≤ CwCs) (hC_tail : 0 ≤ C_tail)
    (hl1 : l1_err ≤ 8 * tail_c + 13 * τ * R_d + 8 * τ * γ)
    (hl2 : l2_err ≤ 14 * tail_c + (47 / 2) * τ * R_d + 14 * τ * γ)
    (hprune : L_err ≤ E_h + B_l2 + l2_err + l1_err + tail_c) :
    L_err ≤ 46 * (C * rpow + E_e + E_h + γ) := by
  have h1 : (73 / 2 : ℝ) * τ * R_d ≤ 44 * (C_tail * rpow + E_h + E_e) := by
    nlinarith [mul_nonneg hC_tail hrpow]
  have h2 : 22 * τ * γ ≤ 27 * γ := by nlinarith
  have h3 : (C₂ + 23 * CwCs + 44 * C_tail) * rpow ≤ 46 * C * rpow :=
    mul_le_mul_of_nonneg_right (by linarith) hrpow
  linarith

private lemma near_optimal_learning_poly_joint {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hb_mon : InMonotoneLp p b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℕ}, 3 ≤ m → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] {f : UnitCubeInf → V}, InHoloClass b f →
      1 - ε ≤ (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure).real
        {y : Fin m → UnitCubeInf | ∀ (e : Fin m → V) {γ : ℝ}, 0 ≤ γ →
          ∀ cHat : ↥(hyperbolicCross (polyTruncSize m ε)) → V,
            IsGammaMinimizer V_h (weightedSqrtLassoObj (fun j ↦ legendreWeight j.1) (lamPoly m ε)
              (Matrix.normalizedSamplingMatrix m (fun j ↦ legendreMultiCube j.1) y)
              (fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + e i))) γ cHat →
            let S_top := polyTopSupport (polyTruncSize m ε) cHat
            let ζ := C * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
              hilbertL2Norm e / Real.sqrt (m : ℝ) +
              sSup (Set.range fun x ↦ ‖f x - V_h.starProjection (f x)‖) + γ
            l2BochnerNorm (fun x ↦ f x - ∑ j, legendreMultiCube j.1 x • cHat j) ≤ 30 * ζ ∧
              S_top.card ≤ polyTruncSize m ε ∧
              l2BochnerNorm (fun x ↦ f x - ∑ j ∈ S_top, legendreMultiCube j.1 x • cHat j) ≤
                46 * ζ} := by
  obtain ⟨C₂, hC₂_pos, hL2⟩ := l2BochnerNorm_sub_hyperbolicCross_le hp0 hp1 hb hb_mon
  obtain ⟨C_tail, hCtail_pos, htail_prob⟩ :=
    prob_empirical_hyperbolicCross_tail_le hp0 hp1 hb hb_mon
  obtain ⟨C_w, hCw_pos, hCw⟩ := exists_weighted_oracle_tail_le hp0 hp1 hb hb_mon
  let C_small : ℝ := polyWRIPConst ^ (1 / p - 1 / (2 : ℝ))
  let C : ℝ := max C_small (C₂ + C_w * C_small + C_tail)
  have hCsmall_pos : 0 < C_small := Real.rpow_pos_of_pos polyWRIPConst_pos _
  have hC_pos : 0 < C := lt_of_lt_of_le hCsmall_pos (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro m hm ε hε0 hε1 V _ _ _ V_h _ f hf
  let Λ := hyperbolicCross (polyTruncSize m ε)
  let w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
  let lam := lamPoly m ε
  let P_h := V_h.starProjection
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hL_pos := polyLearningL_pos hm hε0 hε1
  have hmL_pos : 0 < (m : ℝ) / polyLearningL m ε := div_pos hm_pos hL_pos
  have hn1 := one_le_polyTruncSize hm hε0 hε1
  have hexp_le : 1 / (2 : ℝ) - 1 / p ≤ 0 := by
    have : 1 < 1 / p := (one_lt_div hp0).mpr hp1; linarith
  by_cases hm_large : polyWRIPConst * polyLearningL m ε ≤ (m : ℝ)
  · let k : ℝ := (m : ℝ) / (polyWRIPConst * polyLearningL m ε)
    have hk_pos : 0 < k := div_pos hm_pos (mul_pos polyWRIPConst_pos hL_pos)
    have hlam_eq := lamPoly_eq_of_le hm hε0 hε1 hm_large
    obtain ⟨S_Λ, hS_Λ, htail_z0⟩ := hCw Λ hk_pos
    have hprob1 := exists_highProb_legendre_wRIP_and_heavyCol_matrix hm hε0 hε1
      (ε₀ := ε / 2) (by linarith) (by linarith) hm_large
    obtain ⟨hE2_meas, hprob2⟩ := htail_prob hm hε0 hε1 hf
    refine (prob_inter_ge_one_sub (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure)
      (measurableSet_legendre_wRIP_and_heavyCol m Λ k (1 / 5)) hE2_meas hprob1 hprob2).trans
      (measureReal_mono (fun y ⟨hy1, hy2⟩ ↦ ?_) (measure_ne_top _ _))
    dsimp only [Set.mem_ofPred_eq] at hy2
    have hRNSP := hasHilbertWeightedRNSP_of_hasWeightedRIP (V := V) (w := w) hk_pos
      (fun j ↦ legendreWeight_pos j.1) le_rfl hy1.1 hy1.2
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at hRNSP
    have hks : k ≤ (polyTruncSize m ε : ℝ) / 2 := by
      have hk5 : k ≤ ((m : ℝ) / polyLearningL m ε) / 5 :=
        (show k = ((m : ℝ) / polyLearningL m ε) / polyWRIPConst by dsimp only [k]; ring).symm ▸
          div_le_div_of_nonneg_left hmL_pos.le (by norm_num) five_le_polyWRIPConst
      linarith [div_polyLearningL_le_polyTruncSize m ε]
    intro e γ hγ cHat hcHat
    have hcHat' : IsGammaMinimizer V_h (weightedSqrtLassoObj w
        (1 / (2 * (1 / Real.sqrt (4 / 5)) * Real.sqrt k))
        (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y)
        (fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + e i))) γ cHat := hlam_eq ▸ hcHat
    obtain ⟨hl1_det, hl2_det, hfull_det⟩ := l2_poly_oracle_residual_bound V_h hm1 Λ hk_pos
      (by norm_num) (by norm_num) (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num)))
      hf y e hRNSP hcHat' hS_Λ
    obtain ⟨hcard_top, hprune⟩ := postprocess_sparse_poly_of_error_bounds V_h Λ hf hn1 hk_pos hks
      hS_Λ cHat
    have htail_k : (∑ j ∈ S_Λᶜ, w j * ‖P_h (legendreCoeff f j.1)‖) / Real.sqrt k ≤
        C_w * C_small * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) := by
      refine (div_le_div_of_nonneg_right (htail_z0 V_h hf) (Real.sqrt_nonneg k)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hk_pos,
        show 1 - 1 / p - 1 / (2 : ℝ) = 1 / (2 : ℝ) - 1 / p by ring,
        show k = ((m : ℝ) / polyLearningL m ε) / polyWRIPConst by dsimp only [k]; ring,
        Real.div_rpow hmL_pos.le polyWRIPConst_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg polyWRIPConst_pos.le,
        show -(1 / (2 : ℝ) - 1 / p) = 1 / p - 1 / 2 by ring]
      dsimp only [C_small]; ring
    have hboch_tail : l2BochnerNorm (fun x ↦ f x - legendrePartialSum Λ (legendreCoeff f) x) ≤
        C₂ * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) :=
      (hL2 hn1 hf).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hmL_pos (div_polyLearningL_le_polyTruncSize m ε) hexp_le)
        hC₂_pos.le)
    have hEh_nn : 0 ≤ sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - P_h (f x)‖) :=
      Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact norm_nonneg _)
    have he_nn := div_nonneg (hilbertL2Norm_nonneg e) (Real.sqrt_nonneg (m : ℝ))
    have hR_nn := add_nonneg (add_nonneg (hilbertL2Norm_nonneg (fun i : Fin m ↦
      (1 / Real.sqrt (m : ℝ)) • (f (y i) - legendrePartialSum Λ (legendreCoeff f) (y i))))
      hEh_nn) he_nn
    rw [show (4 / (1 - (1 / 2 : ℝ))) = 8 by norm_num,
      show ((7 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) = 13 by norm_num] at hl1_det
    rw [show (2 * (3 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) = 14 by norm_num,
      show ((11 + 2 * (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ))) = 47 / 2 by norm_num]
      at hl2_det hfull_det
    have hrpow_nn := Real.rpow_nonneg hmL_pos.le (1 / (2 : ℝ) - 1 / p)
    exact ⟨combine_large_sample_full he_nn hγ hrpow_nn tau_wrip_le hR_nn
        hboch_tail htail_k (by linarith only [hy2]) (le_max_right _ _) hC₂_pos.le
        (mul_nonneg hCw_pos.le hCsmall_pos.le) hCtail_pos.le hfull_det,
      hcard_top,
      combine_large_sample_pruned hEh_nn he_nn hγ hrpow_nn tau_wrip_le hR_nn
        hboch_tail htail_k (by linarith only [hy2]) (le_max_right _ _) hC₂_pos.le
        (mul_nonneg hCw_pos.le hCsmall_pos.le) hCtail_pos.le hl1_det hl2_det hprune⟩
  · push Not at hm_large
    refine (by linarith : 1 - ε ≤ 1).trans (probReal_univ.symm.trans_le
      (measureReal_mono (fun y _ ↦ ?_) (measure_ne_top _ _)))
    intro e γ hγ cHat hcHat S_top ζ
    obtain ⟨hL1_sm, hL2_sm⟩ :=
      small_sample_poly_recovery V_h hm hε0 hε1 hm_large hf y e hγ hcHat
    have hpruned_sm := (l2BochnerNorm_sub_sum_le_of_weightedL1 Λ hf S_top cHat).trans
      (add_le_add le_rfl hL1_sm)
    have hone : 1 ≤ C * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) := by
      have h1 : 1 = C_small * polyWRIPConst ^ (1 / (2 : ℝ) - 1 / p) := by
        dsimp only [C_small]; rw [← Real.rpow_add polyWRIPConst_pos,
          show 1 / p - 1 / (2 : ℝ) + (1 / (2 : ℝ) - 1 / p) = 0 by ring, Real.rpow_zero]
      exact h1.trans_le (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_nonpos hmL_pos ((div_lt_iff₀ hL_pos).mpr hm_large).le hexp_le)
        (Real.rpow_nonneg polyWRIPConst_pos.le _) hC_pos.le)
    have hEh_nn : 0 ≤ sSup (Set.range fun x : UnitCubeInf ↦ ‖f x - P_h (f x)‖) :=
      Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact norm_nonneg _)
    have he_nn := div_nonneg (hilbertL2Norm_nonneg e) (Real.sqrt_nonneg (m : ℝ))
    refine ⟨?_, card_polyTopSupport_le _ _, ?_⟩ <;> dsimp only [ζ] <;>
      linarith only [hL2_sm, hpruned_sm, hone, hEh_nn, he_nn, hγ]

/-- **Theorem `\label{thm:main-res-poly}` (`near_optimal_learning_poly`)**:
Near-optimal learning of `(b, 1)`-holomorphic Hilbert-valued functions from `m ≥ 3` i.i.d.
uniform cube samples via weighted square-root LASSO with `λ = lamPoly m ε` and hyperbolic-cross
index set `Λ = hyperbolicCross (polyTruncSize m ε)`. -/
theorem near_optimal_learning_poly :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {p : ℝ}, 0 < p → p < 1 → ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → InMonotoneLp p b →
      ∃ C : ℝ, 0 < C ∧
        ∀ {m : ℕ}, 3 ≤ m → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
          (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
          {f : UnitCubeInf → V}, InHoloClass b f →
          let Λ := hyperbolicCross (polyTruncSize m ε)
          let w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
          let lam := lamPoly m ε
          let P_h := V_h.starProjection
          1 - ε ≤ (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure).real
            {y : Fin m → UnitCubeInf |
              ∀ (e : Fin m → V) {γ : ℝ}, 0 ≤ γ → ∀ cHat : ↥Λ → V,
                IsGammaMinimizer V_h
                  (weightedSqrtLassoObj w lam
                    (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y)
                    (fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + e i)))
                  γ cHat →
                let ζ := C * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
                  hilbertL2Norm e / Real.sqrt (m : ℝ) +
                  sSup (Set.range fun x ↦ ‖f x - P_h (f x)‖) + γ
                l2BochnerNorm (fun x ↦ f x - ∑ j : ↥Λ, legendreMultiCube j.1 x • cHat j) ≤
                  c * ζ} := by
  refine ⟨30, by norm_num, fun {p} hp0 hp1 {b} hb hb_mon ↦ ?_⟩
  obtain ⟨C, hC_pos, hmain⟩ := near_optimal_learning_poly_joint hp0 hp1 hb hb_mon
  refine ⟨C, hC_pos, ?_⟩
  intro m hm ε hε0 hε1 V _ _ _ V_h _ f hf Λ w lam P_h
  refine (hmain hm hε0 hε1 V_h hf).trans (measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _))
  dsimp only [Set.mem_ofPred_eq] at hy ⊢; exact fun e γ hγ cHat hcHat ↦ (hy e hγ cHat hcHat).1

/-- **Remark `\label{rem:postprocess-sparse}` (`postprocess_sparse_poly_recovery`)**:
Truncating any `γ`-minimizer `cHat` of the weighted square-root LASSO program at `λ = lamPoly m ε`
to its `n = polyTruncSize m ε` largest-norm entries yields an `n`-sparse polynomial approximation
`fCheck = ∑_{j ∈ S_top} cHat_j Ψ_j` achieving the same near-optimal learning rate
`(m / L(m, ε))^{1/2 - 1/p}` with probability at least `1 - ε`. -/
theorem postprocess_sparse_poly_recovery :
    ∃ c' : ℝ, 1 ≤ c' ∧
      ∀ {p : ℝ}, 0 < p → p < 1 → ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → InMonotoneLp p b →
      ∃ C : ℝ, 0 < C ∧
        ∀ {m : ℕ}, 3 ≤ m → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
          (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
          {f : UnitCubeInf → V}, InHoloClass b f →
          let Λ := hyperbolicCross (polyTruncSize m ε)
          let w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
          let lam := lamPoly m ε
          let P_h := V_h.starProjection
          1 - ε ≤ (Measure.pi fun _ : Fin m ↦ uniformCubeMeasure).real
            {y : Fin m → UnitCubeInf |
              ∀ (e : Fin m → V) {γ : ℝ}, 0 ≤ γ → ∀ cHat : ↥Λ → V,
                IsGammaMinimizer V_h
                  (weightedSqrtLassoObj w lam
                    (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y)
                    (fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + e i)))
                  γ cHat →
                let S_top := polyTopSupport (polyTruncSize m ε) cHat
                let ζ := C * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
                  hilbertL2Norm e / Real.sqrt (m : ℝ) +
                  sSup (Set.range fun x ↦ ‖f x - P_h (f x)‖) + γ
                S_top.card ≤ polyTruncSize m ε ∧
                  l2BochnerNorm (fun x ↦ f x - ∑ j ∈ S_top, legendreMultiCube j.1 x • cHat j) ≤
                    c' * ζ} := by
  refine ⟨46, by norm_num, fun {p} hp0 hp1 {b} hb hb_mon ↦ ?_⟩
  obtain ⟨C, hC_pos, hmain⟩ := near_optimal_learning_poly_joint hp0 hp1 hb hb_mon
  refine ⟨C, hC_pos, ?_⟩
  intro m hm ε hε0 hε1 V _ _ _ V_h _ f hf Λ w lam P_h
  refine (hmain hm hε0 hε1 V_h hf).trans (measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _))
  dsimp only [Set.mem_ofPred_eq] at hy ⊢; exact fun e γ hγ cHat hcHat ↦ (hy e hγ cHat hcHat).2

end MainPolyTheoremAndPruning

/-! ### 5. Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Counterexample refuting `\label{AcLambda}` under the double `1 / √m` factor printed in
`\label{Ab-CS-def}`: at `m = 2`, `Λ = {0}`, `f ≡ 1`, `e = 0`,
`(A_lit c_Λ) 0 = 1 / 2 ≠ 1 / √2 = f_vec 0`, whereas `Matrix.normalizedSamplingMatrix` satisfies
`matActHilbert A c_Λ = f_vec`. -/
theorem ab_cs_def_double_sqrt_m_counterexample :
    let Λ : Finset (ℕ →₀ ℕ) := {0}
    let f : UnitCubeInf → ℝ := fun _ ↦ 1
    let y : Fin 2 → UnitCubeInf := fun _ _ ↦ ⟨0, by norm_num⟩
    let c_Λ : ↥Λ → ℝ := fun j ↦ legendreCoeff f j.1
    let f_vec : Fin 2 → ℝ := fun i ↦ (1 / Real.sqrt 2) • (f (y i) + 0)
    let A := Matrix.normalizedSamplingMatrix 2 (fun j : ↥Λ ↦ legendreMultiCube j.1) y
    let A_lit : Matrix (Fin 2) ↥Λ ℝ := (1 / Real.sqrt 2) • A
    matActHilbert A c_Λ = f_vec ∧ matActHilbert A_lit c_Λ ≠ f_vec := by
  intro Λ f y c_Λ f_vec A A_lit
  have hc0 : legendreCoeff f 0 = 1 := by rw [legendreCoeff_def]; simp [f]
  have hact : ∀ (M : Matrix (Fin 2) ↥Λ ℝ) (i : Fin 2),
      matActHilbert M c_Λ i = M i ⟨0, Finset.mem_singleton_self 0⟩ := fun M i ↦ by
    rw [matActHilbert_eq_sum, Finset.sum_eq_single ⟨0, Finset.mem_singleton_self 0⟩]
    · simp [c_Λ, hc0]
    · intro j _ hj; exact absurd (Subtype.ext (Finset.mem_singleton.mp j.2)) hj
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨funext fun i ↦ ?_, fun h ↦ ?_⟩
  · rw [hact A i]; simp [A, Matrix.normalizedSamplingMatrix_apply, f, f_vec, div_eq_mul_inv]
  · have h0 := congrFun h 0; rw [hact A_lit 0] at h0
    simp only [A_lit, A, Matrix.smul_apply, Matrix.normalizedSamplingMatrix_apply,
      legendreMultiCube_zero, smul_eq_mul, Nat.cast_ofNat, f_vec, f, add_zero, mul_one] at h0
    have hm := congrArg (fun t ↦ t * (Real.sqrt 2 * 2)) h0
    field_simp [(Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 2).ne'] at hm
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) (by linarith : Real.sqrt 2 = 1)
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

private lemma hilbertL2Norm_matActHilbert_normalizedSamplingMatrix_le {m : ℕ} (hm : 0 < m)
    (Λ : Finset (ℕ →₀ ℕ)) (y : Fin m → UnitCubeInf) (z : ↥Λ → ℝ) :
    hilbertL2Norm (matActHilbert (Matrix.normalizedSamplingMatrix m
        (fun j : ↥Λ ↦ legendreMultiCube j.1) y) z) ≤
      hilbertWeightedL1Norm (fun j : ↥Λ ↦ legendreWeight j.1) z := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set A := Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y
  set w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
  have hrow : ∀ i : Fin m,
      ‖matActHilbert A z i‖ ≤ (1 / Real.sqrt (m : ℝ)) * hilbertWeightedL1Norm w z := fun i ↦ calc
    ‖matActHilbert A z i‖ ≤ ∑ j : ↥Λ, ‖A i j • z j‖ := norm_sum_le _ _
    _ ≤ ∑ j : ↥Λ, (w j / Real.sqrt (m : ℝ)) * ‖z j‖ := Finset.sum_le_sum fun j _ ↦ by
        dsimp only [A]; rw [norm_smul, Real.norm_eq_abs, Matrix.normalizedSamplingMatrix_apply,
          abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (abs_legendreMultiCube_le j.1 (y i)) (Real.sqrt_nonneg _)) (norm_nonneg _)
    _ = (1 / Real.sqrt (m : ℝ)) * hilbertWeightedL1Norm w z := by
        rw [hilbertWeightedL1Norm_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine (Real.sqrt_le_iff).mpr ⟨hilbertWeightedL1Norm_nonneg (w := w)
    (fun j ↦ (legendreWeight_pos j.1).le) z, (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2).trans_eq ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, div_pow,
    one_pow, Real.sq_sqrt hm_pos.le, ← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul]

/-- Counterexample showing Theorem `\label{thm:main-res-poly}` fails if `λ` in `\label{fdef1}`
is left unrestricted (`λ = 2`, `V = ℝ`, `V_h = ⊤`, `f ≡ 1`, `e = 0`, `γ = 0`). -/
theorem thm_main_res_poly_unrestricted_lambda_counterexample :
    ∀ {c C : ℝ}, 0 < c → 0 < C → ∀ {p : ℝ}, 0 < p → p < 1 →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ (m : ℕ), 3 ≤ m ∧ ∃ (f : UnitCubeInf → ℝ), InHoloClass (0 : ℕ → ℝ) f ∧
        ∀ y : Fin m → UnitCubeInf,
          let Λ := hyperbolicCross (polyTruncSize m ε)
          let w : ↥Λ → ℝ := fun j ↦ legendreWeight j.1
          let A := Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y
          let d : Fin m → ℝ := fun i ↦ (1 / Real.sqrt (m : ℝ)) • (f (y i) + 0)
          IsGammaMinimizer (⊤ : Submodule ℝ ℝ) (weightedSqrtLassoObj w 2 A d) 0 (0 : ↥Λ → ℝ) ∧
            c * (C * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) +
              hilbertL2Norm (0 : Fin m → ℝ) / Real.sqrt (m : ℝ) +
              sSup (Set.range fun x ↦ ‖f x - (⊤ : Submodule ℝ ℝ).starProjection (f x)‖) +
              0) <
              l2BochnerNorm (fun x ↦ f x - ∑ j : ↥Λ, legendreMultiCube j.1 x • (0 : ↥Λ → ℝ) j)
    := by
  intro c C hc hC p hp0 hp1 ε hε0 hε1
  let α : ℝ := 1 / p - 1 / (2 : ℝ)
  have hα : 0 < α := by have : 1 < 1 / p := (one_lt_div hp0).mpr hp1; dsimp only [α]; linarith
  have hlogε_nn : 0 ≤ Real.log ε⁻¹ := (Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)).le
  let M₀ : ℝ := 4096 + 8 * Real.log ε⁻¹; have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (M₀ * (c * C + 1) ^ (1 / α) + 3)
  have hK3 : 3 ≤ K := by
    by_contra hlt
    have hle2 : (K : ℝ) ≤ 2 := by exact_mod_cast (by omega : K ≤ 2)
    linarith only [hle2, show 0 ≤ M₀ * (c * C + 1) ^ (1 / α) by positivity, hK_gt]
  let m : ℕ := K ^ 2; have hm3 : 3 ≤ m := by dsimp only [m]; nlinarith
  let f : UnitCubeInf → ℝ := fun _ ↦ 1
  have hf_hol : InHoloClass (0 : ℕ → ℝ) f :=
    inHoloClass_real_iff.mpr ⟨Set.univ, fun _ ↦ 1, isLInfOpen_univ, Set.subset_univ _,
      fun _ _ _ ↦ differentiableAt_const _, fun _ _ _ ↦ continuousOn_const,
      fun _ ↦ rfl, fun _ _ ↦ norm_one.le⟩
  refine ⟨m, hm3, f, hf_hol, ?_⟩
  intro y Λ w A d
  refine ⟨⟨fun _ ↦ Submodule.mem_top, fun z _ ↦ ?_⟩, ?_⟩
  · have hAz_le :=
      hilbertL2Norm_matActHilbert_normalizedSamplingMatrix_le (by omega : 0 < m) Λ y z
    have htri := (hilbertL2Norm_sub_le (matActHilbert A z) (matActHilbert A z - d)).trans_eq
      (add_comm _ _)
    rw [show matActHilbert A z - (matActHilbert A z - d) = d by abel] at htri
    have hw1_nn := hilbertWeightedL1Norm_nonneg (w := w) (fun j ↦ (legendreWeight_pos j.1).le) z
    simp only [weightedSqrtLassoObj_eq, hilbertWeightedL1Norm_zero, mul_zero, zero_add,
      matActHilbert_zero, zero_sub, hilbertL2Norm_neg]
    linarith only [htri.trans (add_le_add le_rfl hAz_le), hw1_nn]
  · have hne : Nonempty UnitCubeInf := ⟨fun _ ↦ ⟨0, by norm_num⟩⟩
    have hproj0 : sSup (Set.range fun x : UnitCubeInf ↦
        ‖f x - (⊤ : Submodule ℝ ℝ).starProjection (f x)‖) = 0 := by
      simp [Submodule.starProjection_top]
    have hl2_1 : l2BochnerNorm (fun x : UnitCubeInf ↦
        f x - ∑ j : ↥Λ, legendreMultiCube j.1 x • (0 : ↥Λ → ℝ) j) = 1 := by
      simp [f, l2BochnerNorm_def]
    rw [hproj0, hl2_1, hilbertL2Norm_zero, zero_div, add_zero, add_zero, add_zero]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlogm_le : Real.log (m : ℝ) ≤ 8 * (m : ℝ) ^ (1 / (8 : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos (1 / (8 : ℝ)))
      rw [Real.log_rpow hm_pos] at this; linarith
    have hm_cast : (m : ℝ) = (K : ℝ) ^ 2 := by dsimp only [m]; push_cast; ring
    have hm_sqrt : (m : ℝ) ^ (1 / (2 : ℝ)) = (K : ℝ) := by
      rw [← Real.sqrt_eq_rpow, hm_cast, Real.sqrt_sq (Nat.cast_nonneg K)]
    have hpow4 : Real.log (m : ℝ) ^ 4 ≤ 4096 * (K : ℝ) := by
      refine (pow_le_pow_left₀ (Real.log_nonneg hm1) hlogm_le 4).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / (8 : ℝ))) 4, ← Real.rpow_mul hm_pos.le,
        show (1 / (8 : ℝ)) * (4 : ℕ) = 1 / 2 by norm_num, hm_sqrt]; norm_num
    have hterm2 := mul_le_mul_of_nonneg_right (hlogm_le.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)).trans_eq
        hm_sqrt) (by norm_num))) hlogε_nn
    have hL_le : polyLearningL m ε ≤ M₀ * (K : ℝ) := by
      rw [polyLearningL_def]; dsimp only [M₀]; nlinarith only [hpow4, hterm2]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hdiv_ge : (K : ℝ) / M₀ ≤ (m : ℝ) / polyLearningL m ε :=
      (show (K : ℝ) / M₀ = (m : ℝ) / (M₀ * (K : ℝ)) by
        rw [hm_cast]; field_simp [hK_pos.ne', hM₀_pos.ne']).trans_le
        (div_le_div_of_nonneg_left hm_pos.le (polyLearningL_pos hm3 hε0 hε1) hL_le)
    have hlt : (c * C + 1) ^ (1 / α) < (m : ℝ) / polyLearningL m ε :=
      ((lt_div_iff₀ hM₀_pos).mpr (by linarith only [hK_gt])).trans_le hdiv_ge
    have hrpow_lt : ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) < (c * C + 1)⁻¹ := by
      rw [show 1 / (2 : ℝ) - 1 / p = -α by dsimp only [α]; ring,
        Real.rpow_neg (div_nonneg hm_pos.le (polyLearningL_pos hm3 hε0 hε1).le)]
      refine (inv_strictAnti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_lt_rpow (by positivity) hlt hα)).trans_eq ?_
      rw [← Real.rpow_mul (by positivity : 0 ≤ c * C + 1),
        show (1 / α) * α = 1 by field_simp [hα.ne'], Real.rpow_one]
    calc c * (C * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p))
        = (c * C) * ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) := by ring
      _ ≤ (c * C) * (c * C + 1)⁻¹ := mul_le_mul_of_nonneg_left hrpow_lt.le (by positivity)
      _ < (c * C + 1) * (c * C + 1)⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ (by positivity)

end ErrataCounterexamples

end Papers.arxiv_2404_03761
