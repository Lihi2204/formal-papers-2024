module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Sanjeev Kulkarni, H. Vincent
   Poor, Taposh Banerjee, Vahid Tarokh, "Asymptotically Optimal Change Detection for
   Unnormalized Pre- and Post-Change Distributions", arXiv:2410.14615 (v2),
   https://arxiv.org/abs/2410.14615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2410_14615.Defs
public import Papers.arxiv_2410_14615.Delay
public import Papers.arxiv_2410_14615.FalseAlarm

import PaperLib.Probability.Moments.Cumulant
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Moments.Basic

/-!
# Sample Size Calibration and Asymptotic Optimality for LPA-CUSUM

This module formalizes Section 5.3 and Appendix E (Theorem `thm:asy_opt` and Remark 1) of
Adibi et al., *Asymptotically Optimal Change Detection for Unnormalized Pre- and Post-Change
Distributions* (`arXiv:2410.14615v2`), under standard Lean axioms:

- Definition and basic properties of the calibrated scaling parameter
  `gammaCalibrated σSq ε D i = 1 - (σSq + 2 * ε) / (2 * i * D)`, including positivity for large
  `i`, convergence to `1` as `i → ∞`, and the delay-rate identity
  `gammaCalibrated σSq ε D i * D = D - (σSq + 2 * ε) / (2 * i)`.
- Centered oracle moment generating function `centeredOracleMgf` and exact factorization
  `exp_lpaIncrement_eq_mul_pow` (Appendix E, eq. 41) for the pre-change exponential moment of
  the LPA-CUSUM increment.
- Analytic asymptotics: left derivative `hasDerivWithinAt_likRatioMgf_one` of
  `γ ↦ ∫ exp (γ * log (p₁ / p₀)) dP₀` at `γ = 1` via dominated convergence, and second-order
  cumulant expansion `tendsto_cgf_div_sq_zero` of `cgf Y Q₀ θ / θ^2 → Var[Y; Q₀] / 2` as `θ → 0`.
- Theorem 3 (`thm_asy_opt_exp_le_one`, `thm_asy_opt_exp_lpaIncrement_le_one`,
  `thm_asy_opt_cadd_asymptotic`, `thm_asy_opt_wadd_asymptotic`, and the combined `thm_asy_opt`):
  for any `ε > 0` and all sufficiently large oracle sample sizes `i`, the calibrated parameter
  `γ₀` satisfies the unit exponential moment bound, the ARL lower bound `h ≤ E₀[τ]`, and the
  first-order delay asymptotics `L_CADD ~ L_WADD ~ log h / (D_KL(P₁, P₀) - (σ^2 + 2ε) / (2i))`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory InformationTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2410_14615

/-! ### Calibrated scaling parameter `γ₀` (§5.3, Theorem `thm:asy_opt`, Remark 1) -/

section CalibratedGamma

/-- Calibrated scaling parameter `γ₀ = 1 - (σ² + 2ε) / (2 i D)`. -/
noncomputable def gammaCalibrated (σSq ε D : ℝ) (i : ℕ) : ℝ :=
  1 - (σSq + 2 * ε) / (2 * (i : ℝ) * D)

/-- Definitional formula for `gammaCalibrated`. -/
@[simp] theorem gammaCalibrated_apply (σSq ε D : ℝ) (i : ℕ) :
    gammaCalibrated σSq ε D i = 1 - (σSq + 2 * ε) / (2 * (i : ℝ) * D) := by
  unfold gammaCalibrated; rfl

/-- Deviation `1 - γ₀ = (σ² + 2ε) / (2 i D)`. -/
theorem one_sub_gammaCalibrated (σSq ε D : ℝ) (i : ℕ) :
    1 - gammaCalibrated σSq ε D i = (σSq + 2 * ε) / (2 * (i : ℝ) * D) := by
  rw [gammaCalibrated_apply]
  ring

/-- Effective post-change drift identity `γ₀ * D = D - (σ² + 2ε) / (2 i)` for `D > 0` and
`i ≥ 1`. -/
theorem gammaCalibrated_mul_kl {σSq ε D : ℝ} {i : ℕ} (hD : 0 < D) (hi : 1 ≤ i) :
    gammaCalibrated σSq ε D i * D = D - (σSq + 2 * ε) / (2 * (i : ℝ)) := by
  rw [gammaCalibrated_apply]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hD.ne', hi0]

/-- Strict inequality `γ₀ < 1` whenever `σ² ≥ 0`, `ε > 0`, `D > 0`, and `i ≥ 1`. -/
theorem gammaCalibrated_lt_one {σSq ε D : ℝ} {i : ℕ} (hσ : 0 ≤ σSq) (hε : 0 < ε)
    (hD : 0 < D) (hi : 1 ≤ i) :
    gammaCalibrated σSq ε D i < 1 := by
  rw [gammaCalibrated_apply]
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hfrac : 0 < (σSq + 2 * ε) / (2 * (i : ℝ) * D) := by positivity
  linarith

/-- Characterization of positivity of `gammaCalibrated σSq ε D i` for `D > 0` and `i ≥ 1`. -/
theorem gammaCalibrated_pos_iff {σSq ε D : ℝ} {i : ℕ} (hD : 0 < D) (hi : 1 ≤ i) :
    0 < gammaCalibrated σSq ε D i ↔ (σSq + 2 * ε) / (2 * (i : ℝ)) < D := by
  rw [← mul_pos_iff_of_pos_right hD, gammaCalibrated_mul_kl hD hi, sub_pos]

/-- As the oracle sample size `i → ∞`, the calibrated scaling parameter converges to `1`. -/
theorem tendsto_gammaCalibrated_one (σSq ε D : ℝ) :
    Tendsto (fun i : ℕ ↦ gammaCalibrated σSq ε D i) atTop (𝓝 1) := by
  simp_rw [gammaCalibrated_apply]
  rcases eq_or_ne D 0 with rfl | hD0
  · simp
  · have hdiv : Tendsto (fun i : ℕ ↦ (σSq + 2 * ε) / (2 * (i : ℝ) * D)) atTop (𝓝 0) := by
      have heq : (fun i : ℕ ↦ (σSq + 2 * ε) / (2 * (i : ℝ) * D)) =
          fun i : ℕ ↦ ((σSq + 2 * ε) / (2 * D)) * ((i : ℝ)⁻¹) := by
        ext i
        by_cases hi : (i : ℝ) = 0
        · simp [hi]
        · field_simp [hD0, hi]
      rw [heq]
      have hinv : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using hinv.const_mul ((σSq + 2 * ε) / (2 * D))
    simpa using tendsto_const_nhds.sub hdiv

/-- For `D > 0`, the calibrated scaling parameter `gammaCalibrated σSq ε D i` is strictly
positive for all sufficiently large `i`. -/
theorem eventually_gammaCalibrated_pos (σSq ε : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ i : ℕ in atTop, 0 < gammaCalibrated σSq ε D i := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((σSq + 2 * ε) / (2 * D))
  refine eventually_atTop.mpr ⟨max N 1, fun i hi ↦ ?_⟩
  have hi1 : 1 ≤ i := le_trans (le_max_right N 1) hi
  have hiN : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hi)
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [gammaCalibrated_pos_iff hD hi1, div_lt_iff₀ (by positivity)]
  have hlt : (σSq + 2 * ε) / (2 * D) < (i : ℝ) := lt_of_lt_of_le hN hiN
  have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * D)).mp hlt
  linarith

end CalibratedGamma

/-! ### Centered oracle MGF and exact factorization (Appendix E, eq. 41) -/

section CenteredOracleFactorization

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {mΩ : MeasurableSpace Ω}

/-- Moment generating function `M_Y(γ) = E₀[exp (γ * (Y₀ - c))]` of the centered oracle
output. -/
noncomputable def centeredOracleMgf (Y₀ : Ω → ℝ) (c : ℝ) (Q₀ : @Measure Ω mΩ) (γ : ℝ) : ℝ :=
  mgf (fun ω ↦ Y₀ ω - c) Q₀ γ

/-- Definitional formula for `centeredOracleMgf`. -/
@[simp] theorem centeredOracleMgf_apply (Y₀ : Ω → ℝ) (c : ℝ) (Q₀ : @Measure Ω mΩ) (γ : ℝ) :
    centeredOracleMgf Y₀ c Q₀ γ = mgf (fun ω ↦ Y₀ ω - c) Q₀ γ := by
  unfold centeredOracleMgf; rfl

/-- Pointwise a.e. equality between the exponential of `lpaIncrement` and the normalized
log-likelihood ratio representation used in Theorem `thm:asy_opt`. -/
theorem exp_lpaIncrement_eq_normalized {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q₀ : @Measure Ω mΩ}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i n : ℕ}
    (hX_law : HasLaw (X n) (normalizedMeasure μ p₀Tilde) Q₀) :
    ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) ∂Q₀ =
      ∫ ω, Real.exp
        (γ * Real.log (normalizedDensity μ p₁Tilde (X n ω) /
            normalizedDensity μ p₀Tilde (X n ω)) +
          γ * oracleAverage Y i n ω -
          γ * Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) ∂Q₀ := by
  have hP₀_ac : normalizedMeasure μ p₀Tilde ≪ μ :=
    normalizedMeasure_absolutelyContinuous μ p₀Tilde
  have hp₀_Q₀ : ∀ᵐ ω ∂Q₀, 0 < p₀Tilde (X n ω) :=
    ae_of_ae_map hX_law.aemeasurable (by rw [hX_law.map_eq]; exact hP₀_ac hp₀_pos)
  have hp₁_Q₀ : ∀ᵐ ω ∂Q₀, 0 < p₁Tilde (X n ω) :=
    ae_of_ae_map hX_law.aemeasurable (by rw [hX_law.map_eq]; exact hP₀_ac hp₁_pos)
  refine integral_congr_ae ?_
  filter_upwards [hp₀_Q₀, hp₁_Q₀] with ω h0 h1
  simp only [lpaIncrement_apply]
  congr 1
  have hadd := unnormalizedLogRatio_add_log_ratio_eq_normalized h0 h1 hZ₀ hZ₁
  rw [← hadd]
  ring

/-- Exact factorization of the pre-change exponential moment of the LPA-CUSUM increment:
`E₀[exp (γ log (p₁(X)/p₀(X)) + γ T_{i,n} - γ log (Z₀/Z₁))]` equals
`E₀[exp (γ log (p₁(X)/p₀(X)))] * M_Y(γ/i)^i`. -/
theorem exp_lpaIncrement_eq_mul_pow {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    {Q₀ : @Measure Ω mΩ}
    {X : Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {Y₀ : Ω → ℝ} {γ : ℝ} {i n : ℕ} (hi : 1 ≤ i)
    (hX_law : HasLaw X (normalizedMeasure μ p₀Tilde) Q₀)
    (hXT_indep : IndepFun X (oracleAverage Y i n) Q₀)
    (hY_indep : iIndepFun (fun k : Fin i ↦ Y k n) Q₀)
    (hY_ident : ∀ k : Fin i, IdentDistrib (Y k n) Y₀ Q₀ Q₀) :
    ∫ ω, Real.exp
        (γ * Real.log (normalizedDensity μ p₁Tilde (X ω) / normalizedDensity μ p₀Tilde (X ω)) +
          γ * oracleAverage Y i n ω -
          γ * Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) ∂Q₀ =
      (∫ x, Real.exp
          (γ * Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x))
          ∂(normalizedMeasure μ p₀Tilde)) *
        (centeredOracleMgf Y₀ (Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀
          (γ / (i : ℝ))) ^ i := by
  set P₀ := normalizedMeasure μ p₀Tilde
  set c := Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)
  set L : 𝒳 → ℝ :=
    fun x ↦ Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)
  have hP₀_ac : P₀ ≪ μ := normalizedMeasure_absolutelyContinuous μ p₀Tilde
  have hL_eq : L = fun x ↦ Real.log ((p₁Tilde x / partitionFn μ p₁Tilde) /
      (p₀Tilde x / partitionFn μ p₀Tilde)) := by
    ext x; simp [L, normalizedDensity_apply]
  have hL_meas : AEMeasurable L P₀ := by
    rw [hL_eq]
    exact (((hp₁_int.aemeasurable.div_const _).div
      (hp₀_int.aemeasurable.div_const _)).log).mono_ac hP₀_ac
  set L_mk : 𝒳 → ℝ := hL_meas.mk L
  have hL_mk_meas : Measurable L_mk := hL_meas.measurable_mk
  have hL_mk_ae : L =ᵐ[P₀] L_mk := hL_meas.ae_eq_mk
  have hL_mk_Q₀ : ∀ᵐ ω ∂Q₀, L (X ω) = L_mk (X ω) :=
    ae_of_ae_map hX_law.aemeasurable (by rw [hX_law.map_eq]; exact hL_mk_ae)
  have hT_meas : AEMeasurable (fun ω ↦ oracleAverage Y i n ω - c) Q₀ := by
    have heq : (fun ω ↦ oracleAverage Y i n ω - c) =
        fun ω ↦ (∑ k : Fin i, Y k n ω) / (i : ℝ) - c := by
      ext ω
      rw [oracleAverage_apply, Fin.sum_univ_eq_sum_range (fun k ↦ Y k n ω) i]
    rw [heq]
    have hsum_m : AEMeasurable (fun ω ↦ ∑ k : Fin i, Y k n ω) Q₀ :=
      Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin i))
        (f := fun (k : Fin i) ω ↦ Y k n ω) fun k _ ↦ (hY_ident k).aemeasurable_fst
    exact (hsum_m.div_const _).sub_const c
  have hlhs : ∫ ω, Real.exp (γ * L (X ω) + γ * oracleAverage Y i n ω - γ * c) ∂Q₀ =
      mgf (L_mk ∘ X + fun ω ↦ oracleAverage Y i n ω - c) Q₀ γ := by
    rw [mgf]
    refine integral_congr_ae ?_
    filter_upwards [hL_mk_Q₀] with ω hmk
    simp only [Pi.add_apply, Function.comp_apply]
    rw [← hmk]
    congr 1
    ring
  have hind : IndepFun (L_mk ∘ X) (fun ω ↦ oracleAverage Y i n ω - c) Q₀ :=
    hXT_indep.comp hL_mk_meas (measurable_id.sub_const c)
  have hLmkX_meas : AEStronglyMeasurable (L_mk ∘ X) Q₀ :=
    (hL_mk_meas.comp_aemeasurable hX_law.aemeasurable).aestronglyMeasurable
  rw [hlhs, hind.mgf_add' hLmkX_meas hT_meas.aestronglyMeasurable]
  have hmgf_X : mgf (L_mk ∘ X) Q₀ γ = ∫ x, Real.exp (γ * L x) ∂P₀ := by
    rw [mgf]
    have hsm : AEStronglyMeasurable (fun x : 𝒳 ↦ Real.exp (γ * L_mk x)) (Q₀.map X) :=
      (Real.continuous_exp.measurable.comp
        ((measurable_const_mul γ).comp hL_mk_meas)).aestronglyMeasurable
    have hmap := integral_map hX_law.aemeasurable hsm
    rw [hX_law.map_eq] at hmap
    dsimp only [Function.comp_apply]
    rw [← hmap]
    refine integral_congr_ae ?_
    filter_upwards [hL_mk_ae] with x hx
    rw [hx]
  have hmgf_T : mgf (fun ω ↦ oracleAverage Y i n ω - c) Q₀ γ =
      (centeredOracleMgf Y₀ c Q₀ (γ / (i : ℝ))) ^ i := by
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let U : Fin i → Ω → ℝ := fun k ω ↦ Y k n ω - c
    have hU_indep : iIndepFun U Q₀ :=
      hY_indep.comp (fun _ ↦ fun y ↦ y - c) (fun _ ↦ measurable_id.sub_const c)
    have hU_ident : ∀ k : Fin i, IdentDistrib (U k) (fun ω ↦ Y₀ ω - c) Q₀ Q₀ := fun k ↦
      (hY_ident k).comp (measurable_id.sub_const c)
    have hU_meas : ∀ k : Fin i, AEMeasurable (U k) Q₀ := fun k ↦
      (hU_ident k).aemeasurable_fst
    have hfun : (fun ω ↦ Real.exp (γ * (oracleAverage Y i n ω - c))) =
        fun ω ↦ Real.exp ((γ / (i : ℝ)) * (∑ k : Fin i, U k ω)) := by
      ext ω
      congr 1
      rw [oracleAverage_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦ Y k n ω) i]
      simp only [U, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hi0]
    rw [mgf, hfun]
    change mgf (fun ω ↦ ∑ k : Fin i, U k ω) Q₀ (γ / (i : ℝ)) = _
    have hsum : (fun ω ↦ ∑ k : Fin i, U k ω) = ∑ k ∈ (Finset.univ : Finset (Fin i)), U k := by
      ext ω; simp
    rw [hsum, hU_indep.mgf_sum₀ hU_meas Finset.univ]
    have hprod : ∏ k : Fin i, mgf (U k) Q₀ (γ / (i : ℝ)) =
        ∏ _k : Fin i, centeredOracleMgf Y₀ c Q₀ (γ / (i : ℝ)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [centeredOracleMgf_apply, mgf, mgf]
      exact ((hU_ident k).comp
        (Real.continuous_exp.measurable.comp (measurable_const_mul _))).integral_eq
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hmgf_X, hmgf_T]

/-- Exact factorization of `E₀[exp (lpaIncrement ...)]` combining
`exp_lpaIncrement_eq_normalized` and `exp_lpaIncrement_eq_mul_pow`. -/
theorem exp_lpaIncrement_factorization {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q₀ : @Measure Ω mΩ}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {Y₀ : Ω → ℝ} {γ : ℝ} {i n : ℕ} (hi : 1 ≤ i)
    (hX_law : HasLaw (X n) (normalizedMeasure μ p₀Tilde) Q₀)
    (hXT_indep : IndepFun (X n) (oracleAverage Y i n) Q₀)
    (hY_indep : iIndepFun (fun k : Fin i ↦ Y k n) Q₀)
    (hY_ident : ∀ k : Fin i, IdentDistrib (Y k n) Y₀ Q₀ Q₀) :
    ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) ∂Q₀ =
      (∫ x, Real.exp
          (γ * Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x))
          ∂(normalizedMeasure μ p₀Tilde)) *
        (centeredOracleMgf Y₀ (Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀
          (γ / (i : ℝ))) ^ i := by
  rw [exp_lpaIncrement_eq_normalized hp₀_pos hp₁_pos hZ₀ hZ₁ hX_law]
  exact exp_lpaIncrement_eq_mul_pow hp₀_int hp₁_int hi hX_law hXT_indep hY_indep hY_ident

end CenteredOracleFactorization

/-! ### Analytic asymptotics for Theorem 3 (Appendix E) -/

section AnalyticAsymptotics

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {mΩ : MeasurableSpace Ω}

private lemma exp_t_mul_le_one_add_exp' {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : ℝ) :
    Real.exp (t * u) ≤ 1 + Real.exp u := by
  rcases le_or_gt u 0 with hu | hu
  · calc Real.exp (t * u) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos ht0 hu)
      _ = 1 := Real.exp_zero
      _ ≤ 1 + Real.exp u := le_add_of_nonneg_right (Real.exp_pos u).le
  · calc Real.exp (t * u) ≤ Real.exp (1 * u) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht1 hu.le)
      _ = Real.exp u := by rw [one_mul]
      _ ≤ 1 + Real.exp u := le_add_of_nonneg_left zero_le_one

private lemma norm_one_sub_exp_neg_mul_div_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (u : ℝ) :
    ‖(1 - Real.exp (-(t * u))) / t‖ ≤ |u| + Real.exp (-u) := by
  rw [Real.norm_eq_abs]
  rcases le_or_gt 0 u with hu | hu
  · have hnonneg : 0 ≤ (1 - Real.exp (-(t * u))) / t := by
      refine div_nonneg ?_ ht0.le
      have hle : Real.exp (-(t * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht0.le hu))
      linarith
    have hupper : (1 - Real.exp (-(t * u))) / t ≤ u := by
      rw [div_le_iff₀ ht0]
      linarith [Real.add_one_le_exp (-(t * u))]
    rw [abs_of_nonneg hnonneg, abs_of_nonneg hu]
    linarith [Real.exp_pos (-u)]
  · have hnonpos : (1 - Real.exp (-(t * u))) / t ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ ht0.le
      have hge : 1 ≤ Real.exp (-(t * u)) :=
        Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht0.le hu.le))
      linarith
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-u))
      (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have harg : t * -u = -(t * u) := by ring
    rw [harg] at hconv
    have hlower : -Real.exp (-u) ≤ (1 - Real.exp (-(t * u))) / t := by
      rw [le_div_iff₀ ht0]
      linarith
    rw [abs_of_nonpos hnonpos, abs_of_neg hu]
    linarith

private lemma likRatioMgf_eq_postChange {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde) (γ : ℝ) :
    ∫ x, Real.exp
        (γ * Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x))
        ∂(normalizedMeasure μ p₀Tilde) =
      ∫ x, Real.exp
        (-(1 - γ) * Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x))
        ∂(normalizedMeasure μ p₁Tilde) := by
  have hm₀ : AEMeasurable (fun x ↦ ENNReal.ofReal (normalizedDensity μ p₀Tilde x)) μ := by
    simp_rw [normalizedDensity_apply]
    exact (hp₀_int.aemeasurable.div_const _).ennreal_ofReal
  have hm₁ : AEMeasurable (fun x ↦ ENNReal.ofReal (normalizedDensity μ p₁Tilde x)) μ := by
    simp_rw [normalizedDensity_apply]
    exact (hp₁_int.aemeasurable.div_const _).ennreal_ofReal
  have hnn₀ : ∀ᵐ x ∂μ, 0 ≤ normalizedDensity μ p₀Tilde x :=
    hp₀_pos.mono fun x hx ↦ by rw [normalizedDensity_apply]; exact (div_pos hx hZ₀).le
  have hnn₁ : ∀ᵐ x ∂μ, 0 ≤ normalizedDensity μ p₁Tilde x :=
    hp₁_pos.mono fun x hx ↦ by rw [normalizedDensity_apply]; exact (div_pos hx hZ₁).le
  rw [integral_normalizedMeasure hm₀ hnn₀, integral_normalizedMeasure hm₁ hnn₁]
  refine integral_congr_ae ?_
  filter_upwards [hp₀_pos, hp₁_pos] with x h0 h1
  have h0' : 0 < normalizedDensity μ p₀Tilde x := by
    rw [normalizedDensity_apply]; exact div_pos h0 hZ₀
  have h1' : 0 < normalizedDensity μ p₁Tilde x := by
    rw [normalizedDensity_apply]; exact div_pos h1 hZ₁
  set Lx := Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)
  have hexp_neg : Real.exp (-Lx) =
      normalizedDensity μ p₀Tilde x / normalizedDensity μ p₁Tilde x := by
    rw [Real.exp_neg, Real.exp_log (div_pos h1' h0'), inv_div]
  have hdecomp : -(1 - γ) * Lx = -Lx + γ * Lx := by ring
  rw [hdecomp, Real.exp_add, hexp_neg, ← mul_assoc, mul_div_cancel₀ _ h1'.ne']

/-- At `γ = 1`, the likelihood-ratio MGF `A(1) = ∫ (p₁ / p₀) dP₀` equals `1`. -/
theorem likRatioMgf_one_eq_one {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde) :
    ∫ x, Real.exp
        ((1 : ℝ) * Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x))
        ∂(normalizedMeasure μ p₀Tilde) = 1 := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₁Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₁_int (hp₁_pos.mono fun _ h ↦ h.le) hZ₁
  rw [likRatioMgf_eq_postChange hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ 1]
  simp

/-- Left derivative of the likelihood-ratio MGF `A(γ) = ∫ exp (γ * log (p₁(x) / p₀(x))) dP₀` at
`γ = 1` equals `D_KL(P₁, P₀)` whenever `klDiv P₁ P₀ ≠ ⊤`, proved by dominated convergence without
extra moment assumptions. -/
theorem hasDerivWithinAt_likRatioMgf_one {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hkl_fin : klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde) ≠ ⊤) :
    HasDerivWithinAt
      (fun γ : ℝ ↦ ∫ x, Real.exp
        (γ * Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x))
        ∂(normalizedMeasure μ p₀Tilde))
      (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal
      (Set.Iic 1) 1 := by
  set P₀ := normalizedMeasure μ p₀Tilde
  set P₁ := normalizedMeasure μ p₁Tilde
  set L : 𝒳 → ℝ :=
    fun x ↦ Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)
  have : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_normalizedMeasure hp₁_int (hp₁_pos.mono fun _ h ↦ h.le) hZ₁
  have hP₁_ac_μ : P₁ ≪ μ := normalizedMeasure_absolutelyContinuous μ p₁Tilde
  have hp₀_pos_P₁ : ∀ᵐ x ∂P₁, 0 < p₀Tilde x := hP₁_ac_μ hp₀_pos
  have hp₁_pos_P₁ : ∀ᵐ x ∂P₁, 0 < p₁Tilde x := hP₁_ac_μ hp₁_pos
  have hL_eq : L = fun x ↦ Real.log ((p₁Tilde x / partitionFn μ p₁Tilde) /
      (p₀Tilde x / partitionFn μ p₀Tilde)) := by
    ext x; simp [L, normalizedDensity_apply]
  have hL_meas : AEMeasurable L P₁ := by
    rw [hL_eq]
    exact (((hp₁_int.aemeasurable.div_const _).div
      (hp₀_int.aemeasurable.div_const _)).log).mono_ac hP₁_ac_μ
  have hllr_int : Integrable (llr P₁ P₀) P₁ := by
    by_contra hnot
    exact hkl_fin (klDiv_eq_top_iff.mpr fun _ ↦ hnot)
  have hrn := rnDeriv_normalizedMeasure hp₀_int.aemeasurable hp₁_int.aemeasurable hp₀_pos hZ₀
  have hL_eq_llr : L =ᵐ[P₁] llr P₁ P₀ := by
    filter_upwards [hP₁_ac_μ hrn, hp₀_pos_P₁, hp₁_pos_P₁] with x hrx h0 h1
    have h0' : 0 < normalizedDensity μ p₀Tilde x := by
      rw [normalizedDensity_apply]; exact div_pos h0 hZ₀
    have h1' : 0 < normalizedDensity μ p₁Tilde x := by
      rw [normalizedDensity_apply]; exact div_pos h1 hZ₁
    dsimp only [L, P₀, P₁]
    rw [llr_def]
    dsimp only
    rw [hrx, ENNReal.toReal_ofReal (div_pos h1' h0').le]
  have hL_int : Integrable L P₁ := hllr_int.congr hL_eq_llr.symm
  have hexpNegL_int : Integrable (fun x ↦ Real.exp (-L x)) P₁ := by
    have hratio_eq : (fun x ↦ Real.exp (-L x)) =ᵐ[P₁]
        fun x ↦ normalizedDensity μ p₀Tilde x / normalizedDensity μ p₁Tilde x := by
      filter_upwards [hp₀_pos_P₁, hp₁_pos_P₁] with x h0 h1
      have h0' : 0 < normalizedDensity μ p₀Tilde x := by
        rw [normalizedDensity_apply]; exact div_pos h0 hZ₀
      have h1' : 0 < normalizedDensity μ p₁Tilde x := by
        rw [normalizedDensity_apply]; exact div_pos h1 hZ₁
      rw [Real.exp_neg, Real.exp_log (div_pos h1' h0'), inv_div]
    refine Integrable.congr ?_ hratio_eq.symm
    dsimp only [P₁]
    rw [normalizedMeasure_def]
    have hm_dens : AEMeasurable (fun x ↦ ENNReal.ofReal (normalizedDensity μ p₁Tilde x)) μ := by
      simp_rw [normalizedDensity_apply]
      exact (hp₁_int.aemeasurable.div_const _).ennreal_ofReal
    rw [integrable_withDensity_iff_integrable_smul₀' hm_dens
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsmul_eq : (fun x ↦ (ENNReal.ofReal (normalizedDensity μ p₁Tilde x)).toReal •
        (normalizedDensity μ p₀Tilde x / normalizedDensity μ p₁Tilde x)) =ᵐ[μ]
        fun x ↦ p₀Tilde x / partitionFn μ p₀Tilde := by
      filter_upwards [hp₁_pos] with x h1
      have h1' : 0 < normalizedDensity μ p₁Tilde x := by
        rw [normalizedDensity_apply]; exact div_pos h1 hZ₁
      rw [ENNReal.toReal_ofReal h1'.le, smul_eq_mul, mul_div_cancel₀ _ h1'.ne',
        normalizedDensity_apply]
    exact (hp₀_int.div_const (partitionFn μ p₀Tilde)).congr hsmul_eq.symm
  have hint_L : ∫ x, L x ∂P₁ = (klDiv P₁ P₀).toReal :=
    (toReal_klDiv_normalizedMeasure hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁).symm
  rw [← hint_L, hasDerivWithinAt_iff_tendsto_slope]
  have hnhds_eq : 𝓝[Set.Iic (1 : ℝ) \ {1}] (1 : ℝ) = 𝓝[<] (1 : ℝ) := by
    congr 1; ext x; simp [lt_iff_le_and_ne]
  rw [hnhds_eq]
  have hF_meas : ∀ᶠ γ : ℝ in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (fun x ↦ (1 - Real.exp (-((1 - γ) * L x))) / (1 - γ)) P₁ := by
    refine Eventually.of_forall fun γ ↦ ?_
    exact ((aemeasurable_const.sub
      ((hL_meas.const_mul (1 - γ)).neg.exp)).div_const (1 - γ)).aestronglyMeasurable
  have hbound_int : Integrable (fun x ↦ |L x| + Real.exp (-L x)) P₁ :=
    hL_int.abs.add hexpNegL_int
  have hIco_mem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT zero_lt_one
  have hF_bound : ∀ᶠ γ : ℝ in 𝓝[<] (1 : ℝ),
      ∀ᵐ x ∂P₁, ‖(1 - Real.exp (-((1 - γ) * L x))) / (1 - γ)‖ ≤ |L x| + Real.exp (-L x) := by
    filter_upwards [hIco_mem] with γ ⟨hγ0, hγ1⟩
    exact Eventually.of_forall fun x ↦
      norm_one_sub_exp_neg_mul_div_le (sub_pos.mpr hγ1) (by linarith) (L x)
  have hF_lim : ∀ᵐ x ∂P₁,
      Tendsto (fun γ : ℝ ↦ (1 - Real.exp (-((1 - γ) * L x))) / (1 - γ))
        (𝓝[<] (1 : ℝ)) (𝓝 (L x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hd : HasDerivAt (fun γ : ℝ ↦ Real.exp (-((1 - γ) * L x))) (L x) 1 := by
      have hfun : (fun γ : ℝ ↦ -((1 - γ) * L x)) = fun γ ↦ (γ - 1) * L x := by
        ext γ; ring
      have h1 : HasDerivAt (fun γ : ℝ ↦ -((1 - γ) * L x)) (L x) 1 := by
        rw [hfun]
        simpa using ((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).mul_const (L x)
      simpa using h1.exp
    have hsub : Set.Iio (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ := fun γ hγ ↦ ne_of_lt hγ
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (1 : ℝ) hsub)
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ < 1)
    rw [slope_def_field]
    simp only [sub_self, zero_mul, neg_zero, Real.exp_zero]
    have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.ne'
    have hne' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne
    field_simp [hne, hne']
    ring
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ |L x| + Real.exp (-L x)) hF_meas hF_bound hbound_int hF_lim
  refine htend.congr' ?_
  filter_upwards [hIco_mem] with γ ⟨hγ0, hγ1⟩
  have ht0 : 0 < 1 - γ := sub_pos.mpr hγ1
  have ht1 : 1 - γ ≤ 1 := by linarith
  have hexpt_int : Integrable (fun x ↦ Real.exp (-((1 - γ) * L x))) P₁ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hexpNegL_int) ?_ ?_
    · exact ((hL_meas.const_mul (1 - γ)).neg.exp).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have harg : -((1 - γ) * L x) = (1 - γ) * (-L x) := by ring
      rw [harg]
      exact exp_t_mul_le_one_add_exp' ht0.le ht1 (-L x)
  rw [slope_def_field, likRatioMgf_one_eq_one hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁,
    likRatioMgf_eq_postChange hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ γ]
  rw [integral_div, integral_sub (integrable_const (1 : ℝ)) hexpt_int, integral_const,
    probReal_univ, one_smul]
  have hne : 1 - γ ≠ 0 := ht0.ne'
  have hne' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1.ne
  have hneg : ∫ x, Real.exp (-(1 - γ) * L x) ∂P₁ =
      ∫ x, Real.exp (-((1 - γ) * L x)) ∂P₁ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [neg_mul]
  rw [hneg]
  field_simp [hne, hne']
  ring

/-- Second-order cumulant expansion at `0`: for any centered random variable `Y` with
`0 ∈ interior (integrableExpSet Y Q₀)`, `cgf Y Q₀ θ / θ^2 → Var[Y; Q₀] / 2` as `θ → 0`. -/
theorem tendsto_cgf_div_sq_zero {Q₀ : @Measure Ω mΩ} [IsProbabilityMeasure Q₀]
    {Y : Ω → ℝ}
    (hY_mgf : (0 : ℝ) ∈ interior (integrableExpSet Y Q₀))
    (hY_mean : ∫ ω, Y ω ∂Q₀ = 0) :
    Tendsto (fun θ : ℝ ↦ cgf Y Q₀ θ / θ ^ 2) (𝓝[≠] 0) (𝓝 (Var[Y; Q₀] / 2)) := by
  let f : ℝ → ℝ := cgf Y Q₀
  have hf0 : f 0 = 0 := cgf_zero
  have hderiv0 : deriv f 0 = 0 := by
    have h1 := cumulant_one_eq_integral hY_mgf
    rw [cumulant_def, iteratedDeriv_one] at h1
    exact h1.trans hY_mean
  have hderiv2_0 : deriv (deriv f) 0 = Var[Y; Q₀] := by
    have h2 := cumulant_two_eq_variance hY_mgf
    rw [cumulant_def, iteratedDeriv_succ, iteratedDeriv_one] at h2
    exact h2
  have hsmooth : ContDiffAt ℝ (2 : WithTop ℕ∞) f 0 := contDiffAt_cgf_of_mem_interior hY_mgf
  have hdiff_deriv : DifferentiableAt ℝ (deriv f) 0 := by
    have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (deriv f) 0 :=
      hsmooth.derivWithin (m := (1 : WithTop ℕ∞)) (by norm_num)
    exact h1.differentiableAt (by simp)
  have hhasDeriv_deriv : HasDerivAt (deriv f) Var[Y; Q₀] 0 := by
    rw [← hderiv2_0]
    exact hdiff_deriv.hasDerivAt
  have hslope_deriv : Tendsto (fun c : ℝ ↦ deriv f c / c) (𝓝[≠] 0) (𝓝 Var[Y; Q₀]) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hhasDeriv_deriv
    have hseq : slope (deriv f) 0 = fun c : ℝ ↦ deriv f c / c := by
      ext c
      simp [slope_def_field, hderiv0]
    rwa [hseq] at hs
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hY_mgf
  have hdiff_ball : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt f (deriv f t) t := fun t ht ↦
    ((contDiffAt_cgf_of_mem_interior (k := (1 : WithTop ℕ∞)) (hr_sub ht)).differentiableAt
      (by simp)).hasDerivAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := Metric.tendsto_nhds.mp hslope_deriv (2 * ε) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev ⊢
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
  refine ⟨min δ₀ r, lt_min hδ₀_pos hr_pos, fun θ hθ_ball hθ_ne ↦ ?_⟩
  have hθ_δ₀ : dist θ 0 < δ₀ := lt_of_lt_of_le hθ_ball (min_le_left _ _)
  have hθ_r : dist θ 0 < r := lt_of_lt_of_le hθ_ball (min_le_right _ _)
  have hθ_ne' : θ ≠ 0 := by simpa using hθ_ne
  have hcmvt : ∃ c : ℝ, c ≠ 0 ∧ dist c 0 < δ₀ ∧ f θ / θ ^ 2 = (deriv f c / c) / 2 := by
    rcases lt_or_gt_of_ne hθ_ne' with hθ_neg | hθ_pos
    · have hsub_Icc : Set.Icc θ 0 ⊆ Metric.ball (0 : ℝ) r := fun t ht ↦ by
        rw [Metric.mem_ball]
        rw [Real.dist_eq, sub_zero] at hθ_r ⊢
        rw [abs_of_nonpos ht.2]
        rw [abs_of_neg hθ_neg] at hθ_r
        linarith [ht.1]
      have hf_cont : ContinuousOn f (Set.Icc θ 0) := fun t ht ↦
        (hdiff_ball t (hsub_Icc ht)).continuousAt.continuousWithinAt
      have hf_deriv : ∀ t ∈ Set.Ioo θ 0, HasDerivAt f (deriv f t) t := fun t ht ↦
        hdiff_ball t (hsub_Icc (Set.Ioo_subset_Icc_self ht))
      have hg_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Set.Icc θ 0) :=
        (continuous_pow 2).continuousOn
      have hg_deriv : ∀ t ∈ Set.Ioo θ 0, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := fun t _ ↦ by
        simpa using hasDerivAt_pow 2 t
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) hθ_neg hg_cont hg_deriv f (deriv f) hf_cont hf_deriv
      have hc_ne : c ≠ 0 := ne_of_lt hc_mem.2
      have hc_δ₀ : dist c 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero] at hθ_δ₀ ⊢
        rw [abs_of_neg hc_mem.2]
        rw [abs_of_neg hθ_neg] at hθ_δ₀
        linarith [hc_mem.1]
      refine ⟨c, hc_ne, hc_δ₀, ?_⟩
      simp only [hf0, zero_pow (by norm_num : 2 ≠ 0), zero_sub] at hc_eq
      have hmul : f θ * (2 * c) = θ ^ 2 * deriv f c := by linarith
      field_simp [hθ_ne', hc_ne]
      linarith
    · have hsub_Icc : Set.Icc 0 θ ⊆ Metric.ball (0 : ℝ) r := fun t ht ↦ by
        rw [Metric.mem_ball]
        rw [Real.dist_eq, sub_zero] at hθ_r ⊢
        rw [abs_of_nonneg ht.1]
        rw [abs_of_pos hθ_pos] at hθ_r
        linarith [ht.2]
      have hf_cont : ContinuousOn f (Set.Icc 0 θ) := fun t ht ↦
        (hdiff_ball t (hsub_Icc ht)).continuousAt.continuousWithinAt
      have hf_deriv : ∀ t ∈ Set.Ioo 0 θ, HasDerivAt f (deriv f t) t := fun t ht ↦
        hdiff_ball t (hsub_Icc (Set.Ioo_subset_Icc_self ht))
      have hg_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 θ) :=
        (continuous_pow 2).continuousOn
      have hg_deriv : ∀ t ∈ Set.Ioo 0 θ, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := fun t _ ↦ by
        simpa using hasDerivAt_pow 2 t
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (fun x : ℝ ↦ x ^ 2) (fun x ↦ 2 * x) hθ_pos hg_cont hg_deriv f (deriv f) hf_cont hf_deriv
      have hc_ne : c ≠ 0 := ne_of_gt hc_mem.1
      have hc_δ₀ : dist c 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero] at hθ_δ₀ ⊢
        rw [abs_of_pos hc_mem.1]
        rw [abs_of_pos hθ_pos] at hθ_δ₀
        linarith [hc_mem.2]
      refine ⟨c, hc_ne, hc_δ₀, ?_⟩
      simp only [hf0, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hc_eq
      field_simp [hθ_ne', hc_ne]
      linarith
  rcases hcmvt with ⟨c, hc_ne, hc_δ₀, hratio⟩
  have hdist_c := hδ₀ hc_δ₀ (by simpa using hc_ne)
  rw [Real.dist_eq] at hdist_c ⊢
  change |f θ / θ ^ 2 - Var[Y; Q₀] / 2| < ε
  rw [hratio]
  have hsub : (deriv f c / c) / 2 - Var[Y; Q₀] / 2 = (deriv f c / c - Var[Y; Q₀]) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma eventually_likRatioMgf_mul_centeredOracleMgf_pow_le_one
    {μ : Measure 𝒳} [SigmaFinite μ] {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    {Q₀ : @Measure Ω mΩ} [IsProbabilityMeasure Q₀]
    {Y₀ : Ω → ℝ}
    (hY_mean : ∫ ω, Y₀ ω ∂Q₀ = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hY_mgf : (0 : ℝ) ∈ interior (integrableExpSet
      (fun ω ↦ Y₀ ω - Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      (∫ x, Real.exp
          (gammaCalibrated Var[Y₀; Q₀] ε
              (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i *
            Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x))
          ∂(normalizedMeasure μ p₀Tilde)) *
        (centeredOracleMgf Y₀ (Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀
          (gammaCalibrated Var[Y₀; Q₀] ε
              (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i /
            (i : ℝ))) ^ i ≤ 1 := by
  set P₀ := normalizedMeasure μ p₀Tilde
  set P₁ := normalizedMeasure μ p₁Tilde
  set D := (klDiv P₁ P₀).toReal
  set c := Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)
  set σSq := Var[Y₀; Q₀]
  set Yt : Ω → ℝ := fun ω ↦ Y₀ ω - c
  set A : ℝ → ℝ := fun γ ↦ ∫ x, Real.exp
    (γ * Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)) ∂P₀
  set γ₀ : ℕ → ℝ := gammaCalibrated σSq ε D
  have hkl_fin : klDiv P₁ P₀ ≠ ⊤ := by
    intro htop
    have : D = 0 := by simp [D, htop]
    linarith
  have hA1 : A 1 = 1 := likRatioMgf_one_eq_one hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁
  have hA_deriv : HasDerivWithinAt A D (Set.Iic 1) 1 :=
    hasDerivWithinAt_likRatioMgf_one hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hkl_fin
  have hlogA_deriv : HasDerivWithinAt (fun γ ↦ Real.log (A γ)) D (Set.Iic 1) 1 := by
    have hA1_ne : A 1 ≠ 0 := by rw [hA1]; exact one_ne_zero
    have hlog := (Real.hasDerivAt_log hA1_ne).comp_hasDerivWithinAt 1 hA_deriv
    rw [hA1, inv_one, one_mul] at hlog
    exact hlog
  have hσSq_nn : 0 ≤ σSq := variance_nonneg Y₀ Q₀
  have hγ₀_tendsto_lt : Tendsto γ₀ atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_gammaCalibrated_one σSq ε D, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with i hi
    exact gammaCalibrated_lt_one hσSq_nn hε hD hi
  have hlogA_slope : Tendsto (fun γ : ℝ ↦ Real.log (A γ) / (γ - 1)) (𝓝[<] 1) (𝓝 D) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hlogA_deriv
    have hnhds : 𝓝[Set.Iic (1 : ℝ) \ {1}] (1 : ℝ) = 𝓝[<] (1 : ℝ) := by
      congr 1; ext x; simp [lt_iff_le_and_ne]
    rw [hnhds] at hs
    have hseq : slope (fun γ ↦ Real.log (A γ)) 1 = fun γ ↦ Real.log (A γ) / (γ - 1) := by
      ext γ
      simp [slope_def_field, hA1]
    rwa [hseq] at hs
  have hterm1 : Tendsto (fun i : ℕ ↦ (i : ℝ) * Real.log (A (γ₀ i))) atTop
      (𝓝 (-((σSq + 2 * ε) / 2))) := by
    have hcomp := (hlogA_slope.comp hγ₀_tendsto_lt).const_mul (-((σSq + 2 * ε) / (2 * D)))
    have hlim : -((σSq + 2 * ε) / (2 * D)) * D = -((σSq + 2 * ε) / 2) := by
      field_simp [hD.ne']
    rw [hlim] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlt1 : γ₀ i < 1 := gammaCalibrated_lt_one hσSq_nn hε hD hi
    have hsub_ne : γ₀ i - 1 ≠ 0 := sub_ne_zero.mpr hlt1.ne
    have hγsub : γ₀ i - 1 = -((σSq + 2 * ε) / (2 * (i : ℝ) * D)) := by
      simp only [γ₀, gammaCalibrated_apply]; ring
    dsimp only [Function.comp_apply]
    have hmul : -((σSq + 2 * ε) / (2 * D)) = (i : ℝ) * (γ₀ i - 1) := by
      rw [hγsub]
      field_simp [hD.ne', hi0]
    rw [hmul, mul_assoc, mul_div_cancel₀ _ hsub_ne]
  have hY₀_mgf : (0 : ℝ) ∈ interior (integrableExpSet Y₀ Q₀) := by
    have heq : integrableExpSet Yt Q₀ = integrableExpSet Y₀ Q₀ := by
      simp [Yt, sub_eq_add_neg, integrableExpSet_add_const]
    rwa [heq] at hY_mgf
  have hY₀_int : Integrable Y₀ Q₀ := integrable_of_mem_interior_integrableExpSet hY₀_mgf
  have hYt_mean : ∫ ω, Yt ω ∂Q₀ = 0 := by
    simp only [Yt]
    rw [integral_sub hY₀_int (integrable_const c), hY_mean, integral_const, probReal_univ,
      one_smul, sub_self]
  have hYt_var : Var[Yt; Q₀] = σSq :=
    variance_sub_const hY₀_int.aestronglyMeasurable c
  have hcgf_lim : Tendsto (fun θ : ℝ ↦ cgf Yt Q₀ θ / θ ^ 2) (𝓝[≠] 0) (𝓝 (σSq / 2)) := by
    rw [← hYt_var]
    exact tendsto_cgf_div_sq_zero hY_mgf hYt_mean
  have hθ_tendsto : Tendsto (fun i : ℕ ↦ γ₀ i / (i : ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hinv : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hprod := (tendsto_gammaCalibrated_one σSq ε D).mul hinv
      rw [one_mul] at hprod
      simpa only [div_eq_mul_inv] using hprod
    · filter_upwards [eventually_ge_atTop 1,
        eventually_gammaCalibrated_pos σSq ε hD] with i hi hpos
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      exact ne_of_gt (div_pos hpos hi_pos)
  have hterm2 : Tendsto (fun i : ℕ ↦ (i : ℝ) ^ 2 * cgf Yt Q₀ (γ₀ i / (i : ℝ))) atTop
      (𝓝 (σSq / 2)) := by
    have hsq : Tendsto (fun i : ℕ ↦ (γ₀ i) ^ 2) atTop (𝓝 1) := by
      have h := (tendsto_gammaCalibrated_one σSq ε D).pow 2
      simpa only [one_pow] using h
    have hprod := hsq.mul (hcgf_lim.comp hθ_tendsto)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_gammaCalibrated_pos σSq ε hD] with i hi hpos
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hγi0 : γ₀ i ≠ 0 := hpos.ne'
    dsimp only [Function.comp_apply]
    field_simp [hi0, hγi0]
  have hsum : Tendsto (fun i : ℕ ↦
      (i : ℝ) * Real.log (A (γ₀ i)) + (i : ℝ) ^ 2 * cgf Yt Q₀ (γ₀ i / (i : ℝ))) atTop
      (𝓝 (-ε)) := by
    have h := hterm1.add hterm2
    have hval : -((σSq + 2 * ε) / 2) + σSq / 2 = -ε := by ring
    rwa [hval] at h
  have hev_neg : ∀ᶠ i : ℕ in atTop,
      (i : ℝ) * Real.log (A (γ₀ i)) + (i : ℝ) ^ 2 * cgf Yt Q₀ (γ₀ i / (i : ℝ)) < 0 :=
    hsum.eventually (Iio_mem_nhds (neg_lt_zero.mpr hε))
  have hA_pos : ∀ᶠ i : ℕ in atTop, 0 < A (γ₀ i) := by
    have hcont : Tendsto A (𝓝[<] 1) (𝓝 (A 1)) :=
      hA_deriv.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 1 Set.Iio_subset_Iic_self)
    rw [hA1] at hcont
    exact (hcont.comp hγ₀_tendsto_lt).eventually (Ioi_mem_nhds zero_lt_one)
  have hθ_mem : ∀ᶠ i : ℕ in atTop, γ₀ i / (i : ℝ) ∈ integrableExpSet Yt Q₀ :=
    (tendsto_nhdsWithin_iff.mp hθ_tendsto).1.eventually (mem_interior_iff_mem_nhds.mp hY_mgf)
  filter_upwards [eventually_ge_atTop 1, hev_neg, hA_pos, hθ_mem] with i hi hneg hAi_pos hθi_mem
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hM_pos : 0 < mgf Yt Q₀ (γ₀ i / (i : ℝ)) := mgf_pos hθi_mem
  have hlog_neg : Real.log (A (γ₀ i)) + (i : ℝ) * cgf Yt Q₀ (γ₀ i / (i : ℝ)) < 0 := by
    have hfac : (i : ℝ) * (Real.log (A (γ₀ i)) + (i : ℝ) * cgf Yt Q₀ (γ₀ i / (i : ℝ))) < 0 := by
      linarith
    exact (mul_neg_iff.mp hfac).resolve_right (fun h ↦ h.1.not_ge hi_pos.le) |>.2
  have hlog_eq : Real.log (A (γ₀ i) * (mgf Yt Q₀ (γ₀ i / (i : ℝ))) ^ i) =
      Real.log (A (γ₀ i)) + (i : ℝ) * cgf Yt Q₀ (γ₀ i / (i : ℝ)) := by
    rw [Real.log_mul hAi_pos.ne' (pow_pos hM_pos i).ne', Real.log_pow, cgf]
  have hprod_pos : 0 < A (γ₀ i) * (mgf Yt Q₀ (γ₀ i / (i : ℝ))) ^ i :=
    mul_pos hAi_pos (pow_pos hM_pos i)
  have hlt1 : A (γ₀ i) * (mgf Yt Q₀ (γ₀ i / (i : ℝ))) ^ i < 1 := by
    rw [← Real.exp_log hprod_pos, hlog_eq, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hlog_neg
  simpa only [centeredOracleMgf_apply] using hlt1.le

end AnalyticAsymptotics

/-! ### Sample size calibration and asymptotic optimality (§5.3, Theorem `thm:asy_opt`) -/

section AsymptoticOptimality

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {mΩ : MeasurableSpace Ω}

/-- For any `ε > 0` and all sufficiently large oracle sample sizes `i`, the calibrated parameter
`γ₀ = gammaCalibrated σ² ε D i` satisfies
`E₀[exp (γ₀ log (p₁(X)/p₀(X)) + γ₀ T_{i,n} - γ₀ log (Z₀/Z₁))] ≤ 1`. -/
theorem thm_asy_opt_exp_le_one {μ : Measure 𝒳} [SigmaFinite μ] {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    {Q₀ : @Measure Ω mΩ} [IsProbabilityMeasure Q₀]
    {X : Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {Y₀ : Ω → ℝ} {n : ℕ}
    (hX_law : HasLaw X (normalizedMeasure μ p₀Tilde) Q₀)
    (hXT_indep : ∀ i ≥ 1, IndepFun X (oracleAverage Y i n) Q₀)
    (hY_indep : iIndepFun (fun k : ℕ ↦ Y k n) Q₀)
    (hY_ident : ∀ k : ℕ, IdentDistrib (Y k n) Y₀ Q₀ Q₀)
    (hY_mean : ∫ ω, Y₀ ω ∂Q₀ = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hY_mgf : (0 : ℝ) ∈ interior (integrableExpSet
      (fun ω ↦ Y₀ ω - Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      ∫ ω, Real.exp
        (gammaCalibrated Var[Y₀; Q₀] ε
            (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i *
          Real.log (normalizedDensity μ p₁Tilde (X ω) / normalizedDensity μ p₀Tilde (X ω)) +
        gammaCalibrated Var[Y₀; Q₀] ε
            (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i *
          oracleAverage Y i n ω -
        gammaCalibrated Var[Y₀; Q₀] ε
            (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i *
          Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) ∂Q₀ ≤ 1 := by
  have hev := eventually_likRatioMgf_mul_centeredOracleMgf_pow_le_one
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hD hY_mean hY_mgf hε
  filter_upwards [eventually_ge_atTop 1, hev] with i hi hle
  rw [exp_lpaIncrement_eq_mul_pow hp₀_int hp₁_int hi hX_law (hXT_indep i hi)
    (hY_indep.precomp Fin.val_injective) (fun k ↦ hY_ident k.val)]
  exact hle

/-- Uniform pre-change exponential-moment bound in `lpaIncrement` form: for any `ε > 0` and all
sufficiently large `i`, every step `n` satisfies `E₀[exp (lpaIncrement ... γ₀ i n)] ≤ 1`. -/
theorem thm_asy_opt_exp_lpaIncrement_le_one {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    {Q₀ : @Measure Ω mΩ} [IsProbabilityMeasure Q₀]
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {Y₀ : Ω → ℝ}
    (hX_law : ∀ n, HasLaw (X n) (normalizedMeasure μ p₀Tilde) Q₀)
    (hXT_indep : ∀ i ≥ 1, ∀ n, IndepFun (X n) (oracleAverage Y i n) Q₀)
    (hY_indep : ∀ n, iIndepFun (fun k : ℕ ↦ Y k n) Q₀)
    (hY_ident : ∀ n k, IdentDistrib (Y k n) Y₀ Q₀ Q₀)
    (hY_mean : ∫ ω, Y₀ ω ∂Q₀ = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hY_mgf : (0 : ℝ) ∈ interior (integrableExpSet
      (fun ω ↦ Y₀ ω - Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      ∀ n, ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y
        (gammaCalibrated Var[Y₀; Q₀] ε
          (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i) i n ω)
        ∂Q₀ ≤ 1 := by
  have hev := eventually_likRatioMgf_mul_centeredOracleMgf_pow_le_one
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hD hY_mean hY_mgf hε
  filter_upwards [eventually_ge_atTop 1, hev] with i hi hle n
  rw [exp_lpaIncrement_factorization hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hi
    (hX_law n) (hXT_indep i hi n) ((hY_indep n).precomp Fin.val_injective)
    (fun k ↦ hY_ident n k.val)]
  exact hle

/-- First-order asymptotic equivalence for Pollak's conditional average detection delay `L_CADD`
under the calibrated scaling parameter `γ = gammaCalibrated σSq ε D i`:
`L_CADD(τ_{log h}) ~ log h / (D_KL(P₁, P₀) - (σSq + 2ε) / (2i))` as `h → ∞`. -/
theorem thm_asy_opt_cadd_asymptotic {μ : Measure 𝒳} [SigmaFinite μ] {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ}
    {σSq ε : ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    (hγ_pos : 0 < gammaCalibrated σSq ε
      (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
    (hX_law₁ : HasLaw (X 0) (normalizedMeasure μ p₁Tilde) (Q 1))
    (hY_int₁ : ∀ k < i, Integrable (Y k 0) (Q 1))
    (hY_mean₁ : ∀ k < i,
      ∫ ω, Y k 0 ω ∂(Q 1) = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (lpaIncrement p₀Tilde p₁Tilde X Y
        (gammaCalibrated σSq ε
          (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i) i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y
        (gammaCalibrated σSq ε
          (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
        i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib
        (lpaIncrement p₀Tilde p₁Tilde X Y
          (gammaCalibrated σSq ε
            (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
          i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y
          (gammaCalibrated σSq ε
            (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i) i 0)
        (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y
            (gammaCalibrated σSq ε
              (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
            i (ν - 1 + j)) inferInstance)
        (Q ν)) :
    Tendsto (fun h : ℝ ↦
        (cadd Q (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y
          (gammaCalibrated σSq ε
            (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
          i (Real.log h))).toReal /
        (Real.log h /
          ((klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal -
            (σSq + 2 * ε) / (2 * (i : ℝ)))))
      atTop (𝓝 1) := by
  have h := lpaCusum_cadd_asymptotic hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁
    hi hγ_pos hD hX_law₁ hY_int₁ hY_mean₁ hS_meas hS_indep hS_ident hS_pre
  rwa [gammaCalibrated_mul_kl hD hi] at h

/-- First-order asymptotic equivalence for Lorden's worst-case average detection delay `L_WADD`
under the calibrated scaling parameter `γ = gammaCalibrated σSq ε D i`:
`L_WADD(τ_{log h}) ~ log h / (D_KL(P₁, P₀) - (σSq + 2ε) / (2i))` as `h → ∞`. -/
theorem thm_asy_opt_wadd_asymptotic {μ : Measure 𝒳} [SigmaFinite μ] {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ}
    {σSq ε : ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    (hγ_pos : 0 < gammaCalibrated σSq ε
      (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
    (hX_law₁ : HasLaw (X 0) (normalizedMeasure μ p₁Tilde) (Q 1))
    (hY_int₁ : ∀ k < i, Integrable (Y k 0) (Q 1))
    (hY_mean₁ : ∀ k < i,
      ∫ ω, Y k 0 ω ∂(Q 1) = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (lpaIncrement p₀Tilde p₁Tilde X Y
        (gammaCalibrated σSq ε
          (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i) i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y
        (gammaCalibrated σSq ε
          (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
        i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib
        (lpaIncrement p₀Tilde p₁Tilde X Y
          (gammaCalibrated σSq ε
            (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
          i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y
          (gammaCalibrated σSq ε
            (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i) i 0)
        (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y
            (gammaCalibrated σSq ε
              (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
            i (ν - 1 + j)) inferInstance)
        (Q ν)) :
    Tendsto (fun h : ℝ ↦
        (wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y
          (gammaCalibrated σSq ε
            (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal i)
          i (Real.log h))).toReal /
        (Real.log h /
          ((klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal -
            (σSq + 2 * ε) / (2 * (i : ℝ)))))
      atTop (𝓝 1) := by
  have h := lpaCusum_wadd_asymptotic hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁
    hi hγ_pos hD hX_law₁ hY_int₁ hY_mean₁ hS_meas hS_indep hS_ident hS_pre
  rwa [gammaCalibrated_mul_kl hD hi] at h

omit [MeasurableSpace 𝒳] in
private lemma lpaIncrement_eq_mul_one (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i n : ℕ) :
    lpaIncrement p₀Tilde p₁Tilde X Y γ i n =
      fun ω ↦ γ * lpaIncrement p₀Tilde p₁Tilde X Y 1 i n ω := by
  ext ω
  simp only [lpaIncrement_apply, one_mul]
  ring

private lemma integrable_exp_lpaIncrement_of_mem {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q₀ : @Measure Ω mΩ} [IsProbabilityMeasure Q₀]
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {Y₀ : Ω → ℝ} {γ : ℝ} {i n : ℕ}
    (hi : 1 ≤ i) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hX_law : HasLaw (X n) (normalizedMeasure μ p₀Tilde) Q₀)
    (hXT_indep : IndepFun (X n) (oracleAverage Y i n) Q₀)
    (hY_indep : iIndepFun (fun k : Fin i ↦ Y k n) Q₀)
    (hY_ident : ∀ k : Fin i, IdentDistrib (Y k n) Y₀ Q₀ Q₀)
    (hθ_mem : γ / (i : ℝ) ∈ integrableExpSet
      (fun ω ↦ Y₀ ω - Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀) :
    Integrable (fun ω ↦ Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω)) Q₀ := by
  set P₀ := normalizedMeasure μ p₀Tilde
  set c := Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)
  set L : 𝒳 → ℝ :=
    fun x ↦ Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)
  have : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have hP₀_ac : P₀ ≪ μ := normalizedMeasure_absolutelyContinuous μ p₀Tilde
  have hp₀_pos_P₀ : ∀ᵐ x ∂P₀, 0 < p₀Tilde x := hP₀_ac hp₀_pos
  have hp₁_pos_P₀ : ∀ᵐ x ∂P₀, 0 < p₁Tilde x := hP₀_ac hp₁_pos
  have hL_eq : L = fun x ↦ Real.log ((p₁Tilde x / partitionFn μ p₁Tilde) /
      (p₀Tilde x / partitionFn μ p₀Tilde)) := by
    ext x; simp [L, normalizedDensity_apply]
  have hL_meas : AEMeasurable L P₀ := by
    rw [hL_eq]
    exact (((hp₁_int.aemeasurable.div_const _).div
      (hp₀_int.aemeasurable.div_const _)).log).mono_ac hP₀_ac
  set L_mk : 𝒳 → ℝ := hL_meas.mk L
  have hL_mk_meas : Measurable L_mk := hL_meas.measurable_mk
  have hL_mk_ae : L =ᵐ[P₀] L_mk := hL_meas.ae_eq_mk
  have hexpL_int : Integrable (fun x ↦ Real.exp (L x)) P₀ := by
    have hratio_eq : (fun x ↦ Real.exp (L x)) =ᵐ[P₀]
        fun x ↦ normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x := by
      filter_upwards [hp₀_pos_P₀, hp₁_pos_P₀] with x h0 h1
      have h0' : 0 < normalizedDensity μ p₀Tilde x := by
        rw [normalizedDensity_apply]; exact div_pos h0 hZ₀
      have h1' : 0 < normalizedDensity μ p₁Tilde x := by
        rw [normalizedDensity_apply]; exact div_pos h1 hZ₁
      exact Real.exp_log (div_pos h1' h0')
    refine Integrable.congr ?_ hratio_eq.symm
    dsimp only [P₀]
    rw [normalizedMeasure_def]
    have hm_dens : AEMeasurable (fun x ↦ ENNReal.ofReal (normalizedDensity μ p₀Tilde x)) μ := by
      simp_rw [normalizedDensity_apply]
      exact (hp₀_int.aemeasurable.div_const _).ennreal_ofReal
    rw [integrable_withDensity_iff_integrable_smul₀' hm_dens
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsmul_eq : (fun x ↦ (ENNReal.ofReal (normalizedDensity μ p₀Tilde x)).toReal •
        (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)) =ᵐ[μ]
        fun x ↦ p₁Tilde x / partitionFn μ p₁Tilde := by
      filter_upwards [hp₀_pos] with x h0
      have h0' : 0 < normalizedDensity μ p₀Tilde x := by
        rw [normalizedDensity_apply]; exact div_pos h0 hZ₀
      rw [ENNReal.toReal_ofReal h0'.le, smul_eq_mul, mul_div_cancel₀ _ h0'.ne',
        normalizedDensity_apply]
    exact (hp₁_int.div_const (partitionFn μ p₁Tilde)).congr hsmul_eq.symm
  have hexpγL_int_P₀ : Integrable (fun x ↦ Real.exp (γ * L_mk x)) P₀ := by
    have h1 : Integrable (fun x ↦ Real.exp (γ * L x)) P₀ := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add hexpL_int) ?_ ?_
      · exact (hL_meas.const_mul γ).exp.aestronglyMeasurable
      · refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact exp_t_mul_le_one_add_exp' hγ0 hγ1 (L x)
    exact h1.congr (hL_mk_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hexpγL_int_Q₀ : Integrable (fun ω ↦ Real.exp (γ * L_mk (X n ω))) Q₀ := by
    have hsm : AEStronglyMeasurable (fun x ↦ Real.exp (γ * L_mk x)) (Q₀.map (X n)) :=
      (Real.continuous_exp.measurable.comp
        ((measurable_const_mul γ).comp hL_mk_meas)).aestronglyMeasurable
    refine (integrable_map_measure hsm hX_law.aemeasurable).mp ?_
    rwa [hX_law.map_eq]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let V : Fin i → Ω → ℝ := fun k ω ↦ Y k n ω - c
  have hV_indep : iIndepFun V Q₀ :=
    hY_indep.comp (fun _ y ↦ y - c) (fun _ ↦ measurable_id.sub_const c)
  have hV_ident : ∀ k : Fin i, IdentDistrib (V k) (fun ω ↦ Y₀ ω - c) Q₀ Q₀ := fun k ↦
    (hY_ident k).comp (measurable_id.sub_const c)
  have hV_meas : ∀ k ∈ (Finset.univ : Finset (Fin i)), AEMeasurable (V k) Q₀ := fun k _ ↦
    (hV_ident k).aemeasurable_fst
  have hV_int : ∀ k ∈ (Finset.univ : Finset (Fin i)),
      Integrable (fun ω ↦ Real.exp ((γ / (i : ℝ)) * V k ω)) Q₀ := fun k _ ↦ by
    have hident : IdentDistrib (fun ω ↦ Real.exp ((γ / (i : ℝ)) * V k ω))
        (fun ω ↦ Real.exp ((γ / (i : ℝ)) * (Y₀ ω - c))) Q₀ Q₀ :=
      (hV_ident k).comp (Real.continuous_exp.measurable.comp (measurable_const_mul _))
    exact hident.integrable_iff.mpr hθ_mem
  have hprod_int : Integrable (fun ω ↦ Real.exp ((γ / (i : ℝ)) * ∑ k : Fin i, V k ω)) Q₀ :=
    hV_indep.integrable_exp_mul_sum_of_aemeasurable hV_meas hV_int
  have hexpT_eq : (fun ω ↦ Real.exp (γ * (oracleAverage Y i n ω - c))) =
      fun ω ↦ Real.exp ((γ / (i : ℝ)) * ∑ k : Fin i, V k ω) := by
    ext ω
    congr 1
    rw [oracleAverage_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦ Y k n ω) i]
    simp only [V, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hi0]
  have hexpT_int : Integrable (fun ω ↦ Real.exp (γ * (oracleAverage Y i n ω - c))) Q₀ := by
    rw [hexpT_eq]
    exact hprod_int
  have hind_exp : IndepFun (fun ω ↦ Real.exp (γ * L_mk (X n ω)))
      (fun ω ↦ Real.exp (γ * (oracleAverage Y i n ω - c))) Q₀ :=
    hXT_indep.comp
      (Real.continuous_exp.measurable.comp ((measurable_const_mul γ).comp hL_mk_meas))
      (Real.continuous_exp.measurable.comp
        ((measurable_const_mul γ).comp (measurable_id.sub_const c)))
  have hmul_int : Integrable (fun ω ↦
      Real.exp (γ * L_mk (X n ω)) * Real.exp (γ * (oracleAverage Y i n ω - c))) Q₀ :=
    hind_exp.integrable_mul hexpγL_int_Q₀ hexpT_int
  have hp₀_Q₀ : ∀ᵐ ω ∂Q₀, 0 < p₀Tilde (X n ω) :=
    ae_of_ae_map hX_law.aemeasurable (by rw [hX_law.map_eq]; exact hP₀_ac hp₀_pos)
  have hp₁_Q₀ : ∀ᵐ ω ∂Q₀, 0 < p₁Tilde (X n ω) :=
    ae_of_ae_map hX_law.aemeasurable (by rw [hX_law.map_eq]; exact hP₀_ac hp₁_pos)
  have hL_mk_Q₀ : ∀ᵐ ω ∂Q₀, L (X n ω) = L_mk (X n ω) :=
    ae_of_ae_map hX_law.aemeasurable (by rw [hX_law.map_eq]; exact hL_mk_ae)
  refine hmul_int.congr ?_
  filter_upwards [hp₀_Q₀, hp₁_Q₀, hL_mk_Q₀] with ω h0 h1 hmk
  rw [← Real.exp_add, ← hmk, lpaIncrement_apply]
  congr 1
  have hadd := unnormalizedLogRatio_add_log_ratio_eq_normalized h0 h1 hZ₀ hZ₁
  dsimp only [L, c]
  rw [← hadd]
  ring

/-- Combined asymptotic-optimality result: for any `ε > 0` and all sufficiently large oracle
sample sizes `i`, the calibrated parameter `γ₀ = gammaCalibrated Var[Y₀; Q₀] ε D i`
simultaneously satisfies:
1. `0 < γ₀`;
2. the pre-change unit exponential-moment bound `E₀[exp (lpaIncrement ... γ₀ i n)] ≤ 1` for all
   time steps `n`;
3. the ARL lower bound `h ≤ E₀[τ_{log h}]` for every threshold `h > 1`;
4. Pollak's conditional delay asymptotic `L_CADD(τ_{log h}) ~ log h / (D - (σ² + 2ε) / (2i))`;
5. Lorden's worst-case delay asymptotic `L_WADD(τ_{log h}) ~ log h / (D - (σ² + 2ε) / (2i))`. -/
theorem thm_asy_opt {μ : Measure 𝒳} [SigmaFinite μ] {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    {Q₀ : @Measure Ω mΩ} [IsProbabilityMeasure Q₀]
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {Y₀ : Ω → ℝ}
    (hX_law : ∀ n, HasLaw (X n) (normalizedMeasure μ p₀Tilde) Q₀)
    (hXT_indep : ∀ i ≥ 1, ∀ n, IndepFun (X n) (oracleAverage Y i n) Q₀)
    (hY_indep : ∀ n, iIndepFun (fun k : ℕ ↦ Y k n) Q₀)
    (hY_ident : ∀ n k, IdentDistrib (Y k n) Y₀ Q₀ Q₀)
    (hY_mean : ∫ ω, Y₀ ω ∂Q₀ = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hY_mgf : (0 : ℝ) ∈ interior (integrableExpSet
      (fun ω ↦ Y₀ ω - Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) Q₀))
    (hX_law₁ : HasLaw (X 0) (normalizedMeasure μ p₁Tilde) (Q 1))
    (hY_int₁ : ∀ k, Integrable (Y k 0) (Q 1))
    (hY_mean₁ : ∀ k,
      ∫ ω, Y k 0 ω ∂(Q 1) = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hS_meas : ∀ i ≥ 1, ∀ n,
      StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y 1 i n))
    (hS_pre_Q₀ : ∀ i ≥ 1, ∀ n,
      Indep (MeasurableSpace.comap (lpaIncrement p₀Tilde p₁Tilde X Y 1 i n) inferInstance)
        (ℱ n) Q₀)
    (hS_indep : ∀ i ≥ 1, ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y 1 i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ i ≥ 1, ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y 1 i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y 1 i 0) (Q ν) (Q 1))
    (hS_pre : ∀ i ≥ 1, ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y 1 i (ν - 1 + j)) inferInstance)
        (Q ν))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      let D := (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal
      let γ₀ := gammaCalibrated Var[Y₀; Q₀] ε D i
      0 < γ₀ ∧
      (∀ n, ∫ ω, Real.exp (lpaIncrement p₀Tilde p₁Tilde X Y γ₀ i n ω) ∂Q₀ ≤ 1) ∧
      (∀ h : ℝ, 1 < h →
        ENNReal.ofReal h ≤
          ∫⁻ ω, ENat.toENNReal (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ₀ i (Real.log h) ω)
            ∂Q₀) ∧
      Tendsto (fun h : ℝ ↦
          (cadd Q (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ₀ i (Real.log h))).toReal /
          (Real.log h / (D - (Var[Y₀; Q₀] + 2 * ε) / (2 * (i : ℝ)))))
        atTop (𝓝 1) ∧
      Tendsto (fun h : ℝ ↦
          (wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ₀ i (Real.log h))).toReal /
          (Real.log h / (D - (Var[Y₀; Q₀] + 2 * ε) / (2 * (i : ℝ)))))
        atTop (𝓝 1) := by
  set P₀ := normalizedMeasure μ p₀Tilde
  set P₁ := normalizedMeasure μ p₁Tilde
  set D := (klDiv P₁ P₀).toReal
  set σSq := Var[Y₀; Q₀]
  set c := Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)
  have hσSq_nn : 0 ≤ σSq := variance_nonneg Y₀ Q₀
  have hev_exp := thm_asy_opt_exp_lpaIncrement_le_one
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hD hX_law hXT_indep hY_indep hY_ident
    hY_mean hY_mgf hε
  have hev_pos := eventually_gammaCalibrated_pos σSq ε hD
  have hev_θ_mem : ∀ᶠ i : ℕ in atTop,
      gammaCalibrated σSq ε D i / (i : ℝ) ∈ integrableExpSet (fun ω ↦ Y₀ ω - c) Q₀ := by
    have hθ : Tendsto (fun i : ℕ ↦ gammaCalibrated σSq ε D i / (i : ℝ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_gammaCalibrated_one σSq ε D).mul hinv
    exact hθ.eventually (mem_interior_iff_mem_nhds.mp hY_mgf)
  filter_upwards [eventually_ge_atTop 1, hev_pos, hev_exp, hev_θ_mem] with i hi hγ_pos hexp hθ_mem
  dsimp only
  set γ₀ := gammaCalibrated σSq ε D i
  have hγ_lt1 : γ₀ < 1 := gammaCalibrated_lt_one hσSq_nn hε hD hi
  have hS_meas_γ : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ₀ i n) :=
    fun n ↦ by
      rw [lpaIncrement_eq_mul_one]
      exact (hS_meas i hi n).const_mul γ₀
  have hS_pre_Q₀_γ : ∀ n,
      Indep (MeasurableSpace.comap (lpaIncrement p₀Tilde p₁Tilde X Y γ₀ i n) inferInstance)
        (ℱ n) Q₀ := fun n ↦ by
    refine indep_of_indep_of_le_left (hS_pre_Q₀ i hi n) ?_
    rw [lpaIncrement_eq_mul_one]
    exact ((measurable_const_mul γ₀).comp (comap_measurable _)).comap_le
  have hS_indep_γ : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ₀ i (ν - 1 + j)) (Q ν) :=
    fun ν hν ↦ by
      have hfun : (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ₀ i (ν - 1 + j)) =
          fun j ↦ (fun r ↦ γ₀ * r) ∘ lpaIncrement p₀Tilde p₁Tilde X Y 1 i (ν - 1 + j) := by
        ext j ω; exact congrFun (lpaIncrement_eq_mul_one p₀Tilde p₁Tilde X Y γ₀ i (ν - 1 + j)) ω
      rw [hfun]
      exact (hS_indep i hi ν hν).comp (fun _ r ↦ γ₀ * r) (fun _ ↦ measurable_const_mul γ₀)
  have hS_ident_γ : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ₀ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ₀ i 0) (Q ν) (Q 1) := fun ν hν j ↦ by
    rw [lpaIncrement_eq_mul_one p₀Tilde p₁Tilde X Y γ₀ i (ν - 1 + j),
      lpaIncrement_eq_mul_one p₀Tilde p₁Tilde X Y γ₀ i 0]
    exact (hS_ident i hi ν hν j).comp (measurable_const_mul γ₀)
  have hS_pre_γ : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ₀ i (ν - 1 + j)) inferInstance)
        (Q ν) := fun ν hν ↦ by
    refine indep_of_indep_of_le_right (hS_pre i hi ν hν) ?_
    refine iSup_le fun j ↦ ?_
    refine le_trans ?_ (le_iSup (fun j : ℕ ↦ MeasurableSpace.comap
      (lpaIncrement p₀Tilde p₁Tilde X Y 1 i (ν - 1 + j)) inferInstance) j)
    rw [lpaIncrement_eq_mul_one]
    exact ((measurable_const_mul γ₀).comp (comap_measurable _)).comap_le
  refine ⟨hγ_pos, hexp, fun h hh ↦ ?_, ?_, ?_⟩
  · refine arl_lower_bound_algorithm_one_of_indep hh hS_meas_γ (fun n ↦ ?_) hS_pre_Q₀_γ hexp
    exact integrable_exp_lpaIncrement_of_mem hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁
      hi hγ_pos.le hγ_lt1.le (hX_law n) (hXT_indep i hi n)
      ((hY_indep n).precomp Fin.val_injective) (fun k ↦ hY_ident n k.val) hθ_mem
  · exact thm_asy_opt_cadd_asymptotic hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hi hD hγ_pos
      hX_law₁ (fun k _ ↦ hY_int₁ k) (fun k _ ↦ hY_mean₁ k)
      hS_meas_γ hS_indep_γ hS_ident_γ hS_pre_γ
  · exact thm_asy_opt_wadd_asymptotic hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hi hD hγ_pos
      hX_law₁ (fun k _ ↦ hY_int₁ k) (fun k _ ↦ hY_mean₁ k)
      hS_meas_γ hS_indep_γ hS_ident_γ hS_pre_γ

end AsymptoticOptimality

end Papers.arxiv_2410_14615
