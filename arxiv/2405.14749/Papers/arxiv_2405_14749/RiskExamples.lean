module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.RiskGradients
public import PaperLib.Optimization.Minimax.DanskinEnvelope

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Coherent Risk Examples and Mean–Semideviation Disproof (`arXiv:2405.14749v3`)

Formalization of the concrete static coherent risk measure gradient formulas in Yu, Xiao, and Ying
(`arXiv:2405.14749v3`, Section 2.2, `root.tex:207–224`, and Section 4.2, `root.tex:458–493`),
proved under standard Lean axioms:

1. **Expectation (`eq:gradient-expectation`, Remark 1, `root.tex:218–224`)**:
   `hasFDerivAt_expectation_density_of_measurable`, `hasFDerivAt_expectation_density`,
   `expectation_grad_eq_law_score`, and categorical `hasFDerivAt_finExpectation` (`root.tex:492`).
2. **Conditional Value-at-Risk (`eq:gradient-CVaR`, `eq:CVaR_Grad`, `root.tex:207–215, 458–471`)**:
   finite and general density risk-envelope attainment (`isGreatest_cvarDensityEnvelope_fintype`,
   `isGreatest_cvarDensityEnvelope_of_tail_eq`), Rockafellar–Uryasev Danskin gradient theorem
   (`hasFDerivAt_upperTailCVaR_density`), and categorical CVaR derivative
   (`hasFDerivAt_finUpperTailCVaR`).
3. **Mean–semideviation (`remark:Categorical-other`, `root.tex:482–492`)**: exact repaired
   `1 / 2`-factor gradient formula (`hasFDerivAt_meanSemideviation_density_of_measurable`,
   `hasFDerivAt_meanSemideviation_density`) together with concrete rational disproofs of the
   un-halved source-paper formula (`root.tex:490`) on both `bernoulliRVMeasure` (`θ = 1 / 4`) and
   `logisticPdfGradientBound` (`θ = -Real.log 3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

private lemma integrable_mul_of_mem_densitySimplex' {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {f_Z ξ Z : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f_Z ω)
    (hξ : ξ ∈ densitySimplex μ₀ f_Z) (hZ_meas : AEStronglyMeasurable Z μ₀)
    {M : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ M) :
    Integrable (fun ω ↦ ξ ω * f_Z ω * Z ω) μ₀ ∧
      |∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀| ≤ max M 0 := by
  rcases mem_densitySimplex_iff.mp hξ with ⟨_, hξ_nn, hξ_int1⟩
  have hξf_int := integrable_of_integral_eq_one hξ_int1
  have hξf_nn : ∀ ω, 0 ≤ ξ ω * f_Z ω := fun ω ↦ mul_nonneg (hξ_nn ω) (hf_nn ω)
  have hpt : ∀ᵐ ω ∂μ₀, ‖ξ ω * f_Z ω * Z ω‖ ≤ max M 0 * (ξ ω * f_Z ω) :=
    hZ_bdd.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hξf_nn ω), mul_comm]
      exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left M 0)) (hξf_nn ω)
  have hint :=
    (hξf_int.const_mul (max M 0)).mono' (hξf_int.aestronglyMeasurable.mul hZ_meas) hpt
  refine ⟨hint, ?_⟩
  calc |∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀|
      = ‖∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖ξ ω * f_Z ω * Z ω‖ ∂μ₀ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, max M 0 * (ξ ω * f_Z ω) ∂μ₀ :=
        integral_mono_ae hint.norm (hξf_int.const_mul _) hpt
    _ = max M 0 := by rw [integral_const_mul, hξ_int1, mul_one]

/-! ### 1. Expectation Gradient (`eq:gradient-expectation`, Remark 1) -/

section ExpectationExample

/-- **Expectation Example (`eq:gradient-expectation`, Remark 1, `root.tex:218–224`)**. -/
theorem hasFDerivAt_expectation_density_of_measurable {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    (P : PdfGradientBound Θ Ω μ₀) {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z μ₀)
    {MZ : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ) {θ₀ : Θ}
    (hgrad_meas : AEStronglyMeasurable (P.gradDensity θ₀) μ₀) :
    HasFDerivAt (fun θ ↦ ∫ ω, Z ω * P.density θ ω ∂μ₀)
      (∫ ω, Z ω • P.gradDensity θ₀ ω ∂μ₀) θ₀ :=
  (hasFDerivAt_integral_weight_mul_density P hZ_meas hZ_bdd hgrad_meas).2

/-- Finite-dimensional specialization of `hasFDerivAt_expectation_density_of_measurable`. -/
theorem hasFDerivAt_expectation_density {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsFiniteMeasure μ₀] (P : PdfGradientBound Θ Ω μ₀) {Z : Ω → ℝ}
    (hZ_meas : AEStronglyMeasurable Z μ₀) {MZ : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ)
    (θ₀ : Θ) :
    HasFDerivAt (fun θ ↦ ∫ ω, Z ω * P.density θ ω ∂μ₀)
      (∫ ω, Z ω • P.gradDensity θ₀ ω ∂μ₀) θ₀ :=
  hasFDerivAt_expectation_density_of_measurable P hZ_meas hZ_bdd
    (P.aestronglyMeasurable_gradDensity θ₀)

/-- Score-function identity `∫ Z • ∇_θ f = ∫ Z • ∇_θ log f d(P.law θ₀)` (`root.tex:222`). -/
theorem expectation_grad_eq_law_score {Θ Ω : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace Ω] {μ₀ : Measure Ω} (P : PdfGradientBound Θ Ω μ₀) (Z : Ω → ℝ) (θ₀ : Θ)
    (hpos : ∀ᵐ ω ∂μ₀, Z ω ≠ 0 → P.density θ₀ ω ≠ 0) :
    ∫ ω, Z ω • P.gradDensity θ₀ ω ∂μ₀ =
      ∫ ω, Z ω • ((P.density θ₀ ω)⁻¹ • P.gradDensity θ₀ ω) ∂(P.law θ₀) := by
  rw [P.integral_law_eq θ₀]; refine integral_congr_ae (hpos.mono fun ω hω ↦ ?_); dsimp only
  by_cases hZ : Z ω = 0
  · simp [hZ]
  · rw [smul_smul, smul_smul]
    congr 1
    rw [show P.density θ₀ ω * Z ω * (P.density θ₀ ω)⁻¹ =
        Z ω * (P.density θ₀ ω * (P.density θ₀ ω)⁻¹) by ring,
      mul_inv_cancel₀ (hω hZ), mul_one]

/-- Discrete categorical expectation gradient (`remark:Categorical-other`, `root.tex:492`) on
`[Fintype Ω]`. -/
theorem hasFDerivAt_finExpectation {Θ Ω : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype Ω] (Z : Ω → ℝ) {p : Θ → Ω → ℝ} {dp : Ω → Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hp_deriv : ∀ ω, HasFDerivAt (fun θ ↦ p θ ω) (dp ω) θ₀) :
    HasFDerivAt (fun θ ↦ ∑ ω : Ω, p θ ω * Z ω) (∑ ω : Ω, Z ω • dp ω) θ₀ :=
  HasFDerivAt.fun_sum fun ω _ ↦ by simpa [mul_comm] using (hp_deriv ω).mul_const (Z ω)

end ExpectationExample

/-! ### 2. Conditional Value-at-Risk (`eq:gradient-CVaR`, `eq:CVaR_Grad`) -/

section CVaRExample

/-- **CVaR Risk Envelope on Finite Spaces (Section 2.2, `root.tex:207–210`)**:
for strictly positive `f_Z` and `α ∈ (0, 1)`, `finUpperTailCVaR f_Z α Z` maximizes
`ξ ↦ ∑ ξ ω * f_Z ω * Z ω` over `{ξ | (∀ ω, ξ ω ∈ [0, α⁻¹]) ∧ ∑ ξ ω * f_Z ω = 1}`. -/
theorem isGreatest_cvarDensityEnvelope_fintype {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {f_Z : Ω → ℝ} (hf : IsProbDist f_Z) (hf_pos : ∀ ω, 0 < f_Z ω)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    IsGreatest ((fun ξ : Ω → ℝ ↦ ∑ ω, ξ ω * f_Z ω * Z ω) ''
      {ξ | (∀ ω, ξ ω ∈ Set.Icc 0 α⁻¹) ∧ ∑ ω, ξ ω * f_Z ω = 1})
      (finUpperTailCVaR f_Z α Z) := by
  classical
  have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hα_pos : 0 < α := hα.1
  set q : ℝ := finVaR f_Z (1 - α) Z
  have hcvar : finUpperTailCVaR f_Z α Z =
      q + α⁻¹ * ∑ ω : Ω, f_Z ω * max (Z ω - q) 0 := by
    rw [finUpperTailCVaR_apply, finCVaR_of_mem_Ioo f_Z hβ Z, sub_sub_cancel]
  have hlt : ∑ ω : Ω, {ω | Z ω < q}.indicator f_Z ω < 1 - α :=
    sum_lt_finVaR_lt hf ⟨hβ.1, hβ.2.le⟩ Z
  have hle : 1 - α ≤ ∑ ω : Ω, {ω | Z ω ≤ q}.indicator f_Z ω := by
    simpa [finCdf_apply] using le_finCdf_finVaR hf ⟨hβ.1, hβ.2.le⟩ Z
  set p_gt : ℝ := ∑ ω : Ω, {ω | q < Z ω}.indicator f_Z ω
  set p_eq : ℝ := ∑ ω : Ω, {ω | Z ω = q}.indicator f_Z ω
  have hpart_le : (∑ ω : Ω, {ω | Z ω ≤ q}.indicator f_Z ω) + p_gt = 1 := by
    rw [← Finset.sum_add_distrib, ← hf.sum_eq_one]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : Z ω ≤ q
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hpart_eq : (∑ ω : Ω, {ω | Z ω < q}.indicator f_Z ω) + p_eq =
      ∑ ω : Ω, {ω | Z ω ≤ q}.indicator f_Z ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rcases lt_trichotomy (Z ω) q with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.not_gt, h.not_ge, h.ne']
  have hp_gt_le : p_gt ≤ α := by linarith
  have hp_eq_pos : 0 < p_eq := by linarith
  have hrem_le : α - p_gt ≤ p_eq := by linarith
  set c : ℝ := (α - p_gt) / p_eq
  have hc_nn : 0 ≤ c := div_nonneg (sub_nonneg.mpr hp_gt_le) hp_eq_pos.le
  have hc_le : c ≤ 1 := (div_le_one hp_eq_pos).mpr hrem_le
  let ξs : Ω → ℝ := fun ω ↦ if q < Z ω then α⁻¹ else if Z ω = q then α⁻¹ * c else 0
  refine ⟨⟨ξs, ⟨fun ω ↦ ?_, ?_⟩, ?_⟩, ?_⟩
  · dsimp only [ξs]
    split_ifs
    · exact ⟨inv_nonneg.mpr hα_pos.le, le_rfl⟩
    · exact ⟨mul_nonneg (inv_nonneg.mpr hα_pos.le) hc_nn,
        mul_le_of_le_one_right (inv_nonneg.mpr hα_pos.le) hc_le⟩
    · exact ⟨le_rfl, inv_nonneg.mpr hα_pos.le⟩
  · have hsum_ξ : ∑ ω : Ω, ξs ω * f_Z ω =
        α⁻¹ * p_gt + (α⁻¹ * c) * p_eq := by
      simp_rw [p_gt, p_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [ξs]
      rcases lt_trichotomy (Z ω) q with h | h | h
      · simp [h.not_gt, h.ne]
      · simp [h]
      · simp [h, h.ne']
    rw [hsum_ξ, show α⁻¹ * p_gt + α⁻¹ * c * p_eq = α⁻¹ * (p_gt + c * p_eq) by ring,
      show c * p_eq = α - p_gt from div_mul_cancel₀ _ hp_eq_pos.ne',
      add_sub_cancel, inv_mul_cancel₀ hα_pos.ne']
  · rw [hcvar]
    have hsum1 : ∑ ω : Ω, ξs ω * f_Z ω = 1 := by
      have hsum_ξ : ∑ ω : Ω, ξs ω * f_Z ω = α⁻¹ * p_gt + (α⁻¹ * c) * p_eq := by
        simp_rw [p_gt, p_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        dsimp only [ξs]
        rcases lt_trichotomy (Z ω) q with h | h | h
        · simp [h.not_gt, h.ne]
        · simp [h]
        · simp [h, h.ne']
      rw [hsum_ξ, show α⁻¹ * p_gt + α⁻¹ * c * p_eq = α⁻¹ * (p_gt + c * p_eq) by ring,
        show c * p_eq = α - p_gt from div_mul_cancel₀ _ hp_eq_pos.ne',
        add_sub_cancel, inv_mul_cancel₀ hα_pos.ne']
    have hdecomp : ∑ ω : Ω, ξs ω * f_Z ω * Z ω =
        q + ∑ ω : Ω, ξs ω * f_Z ω * (Z ω - q) := by
      have h1 : ∀ ω, ξs ω * f_Z ω * Z ω =
          q * (ξs ω * f_Z ω) + ξs ω * f_Z ω * (Z ω - q) := fun ω ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, mul_one]
    dsimp only; rw [hdecomp, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    dsimp only [ξs]
    rcases lt_trichotomy (Z ω) q with h | h | h
    · simp [h.not_gt, h.ne, max_eq_right (sub_nonpos.mpr h.le)]
    · simp [h]
    · simp [h, max_eq_left (sub_nonneg.mpr h.le)]
      ring
  · rintro _ ⟨ξ, ⟨hξ_b, hξ_sum⟩, rfl⟩
    rw [hcvar]
    have hdecomp : ∑ ω : Ω, ξ ω * f_Z ω * Z ω =
        q + ∑ ω : Ω, ξ ω * f_Z ω * (Z ω - q) := by
      have h1 : ∀ ω, ξ ω * f_Z ω * Z ω =
          q * (ξ ω * f_Z ω) + ξ ω * f_Z ω * (Z ω - q) := fun ω ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hξ_sum, mul_one]
    dsimp only; rw [hdecomp, Finset.mul_sum]
    refine add_le_add_right (Finset.sum_le_sum fun ω _ ↦ ?_) q
    calc ξ ω * f_Z ω * (Z ω - q)
        ≤ ξ ω * f_Z ω * max (Z ω - q) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _)
            (mul_nonneg (hξ_b ω).1 (hf_pos ω).le)
      _ ≤ α⁻¹ * f_Z ω * max (Z ω - q) 0 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hξ_b ω).2 (hf_pos ω).le) (le_max_right _ _)
      _ = α⁻¹ * (f_Z ω * max (Z ω - q) 0) := by ring

private lemma abs_max_sub_max_zero_le (a b c : ℝ) :
    |max (a - b) 0 - max (a - c) 0| ≤ |b - c| :=
  (abs_max_sub_max_le_abs (a - b) (a - c) 0).trans_eq (by
    rw [show a - b - (a - c) = -(b - c) by ring, abs_neg])

/-- **CVaR Risk Envelope Attainment on General Measure Spaces (Section 2.2, `root.tex:207–210`)**:
when `(P.law).map Z` assigns exact tail mass `α` to `{ω | q < Z ω}` at
`q = valueAtRisk (P.map Z) (1 - α)`, `ξ*(ω) = α⁻¹ * 1_{q < Z(ω)}` attains `upperTailCVaR`. -/
theorem isGreatest_cvarDensityEnvelope_of_tail_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {f_Z Z : Ω → ℝ} (hf_meas : Measurable f_Z) (hf_nn : ∀ ω, 0 ≤ f_Z ω)
    (hf_int1 : ∫ ω, f_Z ω ∂μ₀ = 1) (hZ_meas : Measurable Z) {MZ : ℝ}
    (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (htail : ∫ ω in {ω | valueAtRisk ((μ₀.withDensity (fun ω ↦ ENNReal.ofReal (f_Z ω))).map Z)
      (1 - α) < Z ω}, f_Z ω ∂μ₀ = α) :
    let P := μ₀.withDensity (fun ω ↦ ENNReal.ofReal (f_Z ω))
    let q := valueAtRisk (P.map Z) (1 - α)
    let U_cvar : Set (Ω → ℝ) :=
      {ξ | Measurable ξ ∧ (∀ ω, ξ ω ∈ Set.Icc 0 α⁻¹) ∧ ∫ ω, ξ ω * f_Z ω ∂μ₀ = 1}
    α⁻¹ • ({ω | q < Z ω}.indicator (fun _ ↦ (1 : ℝ))) ∈ U_cvar ∧
      IsGreatest ((fun ξ : Ω → ℝ ↦ ∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀) '' U_cvar)
        (upperTailCVaR (P.map Z) α) := by
  intro P q U_cvar
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_int1)
        (ae_of_all _ hf_nn), hf_int1, ENNReal.ofReal_one]⟩
  have hPZ_prob : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr hP_prob
  have hid_int : Integrable (fun x : ℝ ↦ x) (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ_meas.aemeasurable).mpr
      ((integrable_const (max MZ 0)).mono' hZ_meas.aestronglyMeasurable
        ((withDensity_absolutelyContinuous _ _).ae_le
          (hZ_bdd.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω.trans (le_max_left MZ 0))))
  have hru_eq : upperTailCVaR (P.map Z) α = q + α⁻¹ * ∫ ω, max (Z ω - q) 0 * f_Z ω ∂μ₀ := by
    rw [upperTailCVaR_apply, ← rockafellarUryasevObj_valueAtRisk hid_int
      ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩, rockafellarUryasevObj_apply, sub_sub_cancel]
    congr 2
    rw [integral_map hZ_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_withDensity_eq_integral_toReal_smul (hf_meas.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hf_nn ω), smul_eq_mul, mul_comm])
  have hset : MeasurableSet {ω | q < Z ω} := measurableSet_lt measurable_const hZ_meas
  let ξs : Ω → ℝ := α⁻¹ • ({ω | q < Z ω}.indicator (fun _ ↦ (1 : ℝ)))
  have hξs_meas : Measurable ξs := (measurable_const.indicator hset).const_smul α⁻¹
  have hξs_icc : ∀ ω, ξs ω ∈ Set.Icc 0 α⁻¹ := fun ω ↦ by
    dsimp only [ξs, Pi.smul_apply, smul_eq_mul]
    by_cases hω : q < Z ω <;> simp [hω, inv_nonneg.mpr hα.1.le]
  have hξs_int1 : ∫ ω, ξs ω * f_Z ω ∂μ₀ = 1 := by
    have hpt : (fun ω ↦ ξs ω * f_Z ω) = fun ω ↦ α⁻¹ * ({ω | q < Z ω}.indicator f_Z ω) := by
      ext ω; dsimp only [ξs, Pi.smul_apply, smul_eq_mul]; by_cases hω : q < Z ω <;> simp [hω]
    rw [hpt, integral_const_mul, integral_indicator hset, htail, inv_mul_cancel₀ hα.1.ne']
  have hξs_mem : ξs ∈ U_cvar := ⟨hξs_meas, hξs_icc, hξs_int1⟩
  have hmax_int : Integrable (fun ω ↦ max (Z ω - q) 0 * f_Z ω) μ₀ := by
    refine ((integrable_of_integral_eq_one hf_int1).const_mul (max MZ 0 + |q|)).mono'
      (((hZ_meas.sub measurable_const).max measurable_const).aestronglyMeasurable.mul
        hf_meas.aestronglyMeasurable) ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn ω)]
    refine mul_le_mul_of_nonneg_right ?_ (hf_nn ω)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((abs_le.mp ((abs_sub _ _).trans
      (add_le_add (hω.trans (le_max_left MZ 0)) le_rfl))).2) (by positivity)
  have hξs_val : ∫ ω, ξs ω * f_Z ω * Z ω ∂μ₀ = upperTailCVaR (P.map Z) α := by
    have hξs_f_int := integrable_of_integral_eq_one hξs_int1
    have hξs_fZ_int := (integrable_mul_of_mem_densitySimplex' hf_nn
      (mem_densitySimplex_iff.mpr ⟨hξs_meas, fun ω ↦ (hξs_icc ω).1, hξs_int1⟩)
      hZ_meas.aestronglyMeasurable hZ_bdd).1
    have hsub_eq : ∫ ω, ξs ω * f_Z ω * (Z ω - q) ∂μ₀ =
        α⁻¹ * ∫ ω, max (Z ω - q) 0 * f_Z ω ∂μ₀ := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [ξs, Pi.smul_apply, smul_eq_mul]
      rcases lt_trichotomy q (Z ω) with h | h | h
      · simp [h, max_eq_left (sub_nonneg.mpr h.le)]; ring
      · simp [← h]
      · simp [h.not_gt, max_eq_right (sub_nonpos.mpr h.le)]
    have hfn : (fun ω ↦ ξs ω * f_Z ω * (Z ω - q)) =
        fun ω ↦ ξs ω * f_Z ω * Z ω - q * (ξs ω * f_Z ω) := by ext ω; ring
    have hsplit : ∫ ω, ξs ω * f_Z ω * (Z ω - q) ∂μ₀ = (∫ ω, ξs ω * f_Z ω * Z ω ∂μ₀) - q := by
      rw [hfn, integral_sub hξs_fZ_int (hξs_f_int.const_mul q), integral_const_mul,
        hξs_int1, mul_one]
    linarith [hru_eq, hsub_eq, hsplit]
  refine ⟨hξs_mem, ⟨ξs, hξs_mem, hξs_val⟩, ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
  have hξ_f_int := integrable_of_integral_eq_one hξ.2.2
  have hξ_fZ_int := (integrable_mul_of_mem_densitySimplex' hf_nn
    (mem_densitySimplex_iff.mpr ⟨hξ.1, fun ω ↦ (hξ.2.1 ω).1, hξ.2.2⟩)
    hZ_meas.aestronglyMeasurable hZ_bdd).1
  have hfn : (fun ω ↦ ξ ω * f_Z ω * (Z ω - q)) =
      fun ω ↦ ξ ω * f_Z ω * Z ω - q * (ξ ω * f_Z ω) := by ext ω; ring
  have hsplit : (∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀) - q = ∫ ω, ξ ω * f_Z ω * (Z ω - q) ∂μ₀ := by
    rw [hfn, integral_sub hξ_fZ_int (hξ_f_int.const_mul q), integral_const_mul, hξ.2.2, mul_one]
  have hint_le : ∫ ω, ξ ω * f_Z ω * (Z ω - q) ∂μ₀ ≤
      α⁻¹ * ∫ ω, max (Z ω - q) 0 * f_Z ω ∂μ₀ := by
    rw [← integral_const_mul]
    refine integral_mono (hfn ▸ hξ_fZ_int.sub (hξ_f_int.const_mul q))
      (hmax_int.const_mul α⁻¹) fun ω ↦ ?_
    have h1 : ξ ω * (Z ω - q) ≤ α⁻¹ * max (Z ω - q) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (hξ.2.1 ω).1).trans
        (mul_le_mul_of_nonneg_right (hξ.2.1 ω).2 (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_right h1 (hf_nn ω)]
  linarith [hru_eq, hsplit, hint_le]

/-- **CVaR Gradient Theorem (`eq:gradient-CVaR`, `root.tex:212–215`)**:
via Rockafellar–Uryasev + Danskin envelope (`Optimization.hasFDerivAt_eval_of_isMaxOn`). -/
theorem hasFDerivAt_upperTailCVaR_density {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsFiniteMeasure μ₀] (P : PdfGradientBound Θ Ω μ₀) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) {MZ : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {θ₀ : Θ}
    (hq_cont : ContinuousAt (fun θ ↦ valueAtRisk ((P.law θ).map Z) (1 - α)) θ₀)
    (hgrad_cont : ∀ᵐ ω ∂μ₀, ContinuousAt (fun θ ↦ P.gradDensity θ ω) θ₀) :
    let q₀ := valueAtRisk ((P.law θ₀).map Z) (1 - α)
    HasFDerivAt (fun θ ↦ upperTailCVaR ((P.law θ).map Z) α)
      (α⁻¹ • ∫ ω in {ω | q₀ < Z ω}, (Z ω - q₀) • P.gradDensity θ₀ ω ∂μ₀) θ₀ := by
  intro q₀; have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  let u : Θ → ℝ := fun θ ↦ valueAtRisk ((P.law θ).map Z) (1 - α)
  let φ : Θ → ℝ → ℝ := fun θ t ↦ -(t + α⁻¹ * ∫ ω, max (Z ω - t) 0 * P.density θ ω ∂μ₀)
  let dx : Θ → ℝ → Θ →L[ℝ] ℝ := fun θ t ↦
    -(α⁻¹ • ∫ ω, max (Z ω - t) 0 • P.gradDensity θ ω ∂μ₀)
  have hu_max : ∀ θ : Θ, u θ ∈ Set.univ ∧ IsMaxOn (φ θ) Set.univ (u θ) ∧
      φ θ (u θ) = -upperTailCVaR ((P.law θ).map Z) α := fun θ ↦ by
    have hP_prob : IsProbabilityMeasure (P.law θ) := P.isProbabilityMeasure_law θ
    have hPZ_prob : IsProbabilityMeasure ((P.law θ).map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr hP_prob
    have hZ_bdd' : ∀ᵐ ω ∂(P.law θ), ‖Z ω‖ ≤ max MZ 0 := (P.law_absolutelyContinuous θ).ae_le
      (hZ_bdd.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω.trans (le_max_left MZ 0))
    have hid_int : Integrable (fun x : ℝ ↦ x) ((P.law θ).map Z) :=
      (integrable_map_measure aestronglyMeasurable_id hZ_meas.aemeasurable).mpr
        ((integrable_const (max MZ 0)).mono' hZ_meas.aestronglyMeasurable hZ_bdd')
    have hru : ∀ t : ℝ, rockafellarUryasevObj ((P.law θ).map Z) (1 - α) t = -φ θ t := fun t ↦ by
      simp only [rockafellarUryasevObj_apply, φ, sub_sub_cancel, neg_neg]; congr 2
      rw [integral_map hZ_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
        P.integral_law_eq θ]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
    have hmin := isMinOn_rockafellarUryasevObj_valueAtRisk hid_int hβ
    have heq := rockafellarUryasevObj_valueAtRisk hid_int hβ
    refine ⟨mem_univ _, fun t _ ↦ ?_, ?_⟩
    · have ht := hmin (mem_univ t)
      change rockafellarUryasevObj ((P.law θ).map Z) (1 - α) (u θ) ≤
        rockafellarUryasevObj ((P.law θ).map Z) (1 - α) t at ht
      rw [hru (u θ), hru t] at ht; exact neg_le_neg_iff.mp ht
    · have h1 := hru (u θ); rw [heq, ← upperTailCVaR_apply] at h1; linarith
  have hmax_bdd : ∀ t : ℝ, ∀ᵐ ω ∂μ₀, |max (Z ω - t) 0| ≤ max MZ 0 + |t| := fun t ↦
    hZ_bdd.mono fun ω hω ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((abs_le.mp ((abs_sub _ _).trans
        (add_le_add (hω.trans (le_max_left MZ 0)) le_rfl))).2) (by positivity)
  have hφ_deriv : ∀ p : Θ × ℝ, HasFDerivAt (fun θ ↦ φ θ p.2) (dx p.1 p.2) p.1 := fun p ↦ by
    have hd := (hasFDerivAt_integral_weight_mul_density P (w := fun ω ↦ max (Z ω - p.2) 0)
      (((hZ_meas.sub measurable_const).max measurable_const).aestronglyMeasurable)
      (hmax_bdd p.2) (P.aestronglyMeasurable_gradDensity p.1)).2
    have h1 := ((hd.const_mul α⁻¹).const_add p.2).neg; convert h1 using 1
  have hdx_cont : ContinuousAt (fun p : Θ × ℝ ↦ dx p.1 p.2) (θ₀, q₀) := by
    let g : Θ → ℝ → Θ →L[ℝ] ℝ := fun θ t ↦ ∫ ω, max (Z ω - t) 0 • P.gradDensity θ ω ∂μ₀
    suffices hgc : ContinuousAt (fun p : Θ × ℝ ↦ g p.1 p.2) (θ₀, q₀) from (hgc.const_smul α⁻¹).neg
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hgrad_int : ∀ (θ : Θ) (t : ℝ),
        Integrable (fun ω ↦ max (Z ω - t) 0 • P.gradDensity θ ω) μ₀ := fun θ t ↦
      (hasFDerivAt_integral_weight_mul_density P (w := fun ω ↦ max (Z ω - t) 0)
        (((hZ_meas.sub measurable_const).max measurable_const).aestronglyMeasurable)
        (hmax_bdd t) (P.aestronglyMeasurable_gradDensity θ)).1
    have hlim_θ : Tendsto (fun θ ↦ g θ q₀) (𝓝 θ₀) (𝓝 (g θ₀ q₀)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ : Ω ↦ (max MZ 0 + |q₀|) * P.bound)
        (Eventually.of_forall fun θ ↦ (hgrad_int θ q₀).aestronglyMeasurable) ?_
        (integrable_const _) ?_
      · refine Eventually.of_forall fun θ ↦ ?_
        filter_upwards [hmax_bdd q₀, P.norm_gradDensity_le] with ω hZω hg
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hZω (hg θ) (norm_nonneg _) (by positivity)
      · filter_upwards [hgrad_cont] with ω hω
        exact ((continuous_const (y := max (Z ω - q₀) 0)).smul continuous_id).continuousAt.comp hω
    have hθ_ball : ∀ᶠ p : Θ × ℝ in 𝓝 (θ₀, q₀), ‖g p.1 q₀ - g θ₀ q₀‖ < ε / 2 := by
      have h1 := (Metric.tendsto_nhds.mp hlim_θ) (ε / 2) (half_pos hε)
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds h1] with p hp
      simpa [dist_eq_norm] using hp
    set K := P.bound * μ₀.real Set.univ + 1; have hK_pos : 0 < K := by positivity [P.bound_nonneg]
    have ht_ball : ∀ᶠ p : Θ × ℝ in 𝓝 (θ₀, q₀), |p.2 - q₀| < ε / (2 * K) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds q₀ (div_pos hε (by positivity : 0 < 2 * K)))] with p hp
      simpa [Metric.mem_ball, Real.dist_eq] using hp
    filter_upwards [hθ_ball, ht_ball] with p hθb htb
    have hdiff_t : ‖g p.1 p.2 - g p.1 q₀‖ ≤ |p.2 - q₀| * (P.bound * μ₀.real Set.univ) := by
      dsimp only [g]; rw [← integral_sub (hgrad_int p.1 p.2) (hgrad_int p.1 q₀)]
      calc ‖∫ ω, (max (Z ω - p.2) 0 • P.gradDensity p.1 ω -
              max (Z ω - q₀) 0 • P.gradDensity p.1 ω) ∂μ₀‖
          ≤ ∫ ω, ‖max (Z ω - p.2) 0 • P.gradDensity p.1 ω -
              max (Z ω - q₀) 0 • P.gradDensity p.1 ω‖ ∂μ₀ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Ω, |p.2 - q₀| * P.bound ∂μ₀ := by
            refine integral_mono_ae ((hgrad_int p.1 p.2).sub (hgrad_int p.1 q₀)).norm
              (integrable_const _) ?_
            filter_upwards [P.norm_gradDensity_le] with ω hg
            have hsub : max (Z ω - p.2) 0 • P.gradDensity p.1 ω -
                max (Z ω - q₀) 0 • P.gradDensity p.1 ω =
                (max (Z ω - p.2) 0 - max (Z ω - q₀) 0) • P.gradDensity p.1 ω :=
              (sub_smul _ _ _).symm
            rw [hsub, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (abs_max_sub_max_zero_le (Z ω) p.2 q₀) (hg p.1) (norm_nonneg _)
              (abs_nonneg _)
        _ = |p.2 - q₀| * (P.bound * μ₀.real Set.univ) := by rw [integral_const, smul_eq_mul]; ring
    have hdiff_t_lt : ‖g p.1 p.2 - g p.1 q₀‖ < ε / 2 :=
      hdiff_t.trans_lt ((mul_le_mul_of_nonneg_left (by simp [K]) (abs_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right htb hK_pos).trans_eq (by field_simp [hK_pos.ne'])))
    rw [dist_eq_norm]
    calc ‖g p.1 p.2 - g θ₀ q₀‖ = ‖(g p.1 p.2 - g p.1 q₀) + (g p.1 q₀ - g θ₀ q₀)‖ := by
          congr 1; abel
      _ ≤ ‖g p.1 p.2 - g p.1 q₀‖ + ‖g p.1 q₀ - g θ₀ q₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff_t_lt hθb
      _ = ε := add_halves ε
  have hdanskin := (Optimization.hasFDerivAt_eval_of_isMaxOn
    (Eventually.of_forall fun θ ↦ ⟨(hu_max θ).1, (hu_max θ).2.1⟩) hq_cont
    (Eventually.of_forall hφ_deriv) hdx_cont).neg
  have hind : ∫ ω, max (Z ω - q₀) 0 • P.gradDensity θ₀ ω ∂μ₀ =
      ∫ ω in {ω | q₀ < Z ω}, (Z ω - q₀) • P.gradDensity θ₀ ω ∂μ₀ := by
    rw [← integral_indicator (measurableSet_lt measurable_const hZ_meas)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    rcases lt_trichotomy q₀ (Z ω) with h | h | h
    · simp [h, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [← h]
    · simp [h.not_gt, max_eq_right (sub_nonpos.mpr h.le)]
  convert hdanskin using 1
  · ext θ; simp only [Pi.neg_apply, (hu_max θ).2.2, neg_neg]
  · simp only [dx, neg_neg, hind, u, q₀]

/-- **Categorical CVaR Gradient (`eq:CVaR_Grad`, Remark 2, `root.tex:465–470`)**. -/
theorem hasFDerivAt_finUpperTailCVaR {Θ Ω : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype Ω] [Nonempty Ω] {p : Θ → Ω → ℝ} {dp : Ω → Θ →L[ℝ] ℝ} (Z : Ω → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {θ₀ : Θ}
    (hp_prob : ∀ᶠ θ in 𝓝 θ₀, IsProbDist (p θ))
    (hp_deriv : ∀ ω, HasFDerivAt (fun θ ↦ p θ ω) (dp ω) θ₀)
    (hq_const : ∀ᶠ θ in 𝓝 θ₀, finVaR (p θ) (1 - α) Z = finVaR (p θ₀) (1 - α) Z) :
    let q₀ := finVaR (p θ₀) (1 - α) Z
    HasFDerivAt (fun θ ↦ finUpperTailCVaR (p θ) α Z)
      (α⁻¹ • ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ q₀ < Z ω), (Z ω - q₀) • dp ω) θ₀ := by
  classical
  intro q₀; have hβ : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hsum : HasFDerivAt (fun θ ↦ q₀ + α⁻¹ * ∑ ω : Ω, p θ ω * max (Z ω - q₀) 0)
      (α⁻¹ • ∑ ω : Ω, max (Z ω - q₀) 0 • dp ω) θ₀ :=
    ((HasFDerivAt.fun_sum fun ω _ ↦ (hp_deriv ω).mul_const (max (Z ω - q₀) 0)).const_mul
      α⁻¹).const_add q₀
  have heq : (fun θ ↦ finUpperTailCVaR (p θ) α Z) =ᶠ[𝓝 θ₀]
      (fun θ ↦ q₀ + α⁻¹ * ∑ ω : Ω, p θ ω * max (Z ω - q₀) 0) := by
    filter_upwards [hp_prob, hq_const] with θ _ hq
    rw [finUpperTailCVaR_apply, finCVaR_of_mem_Ioo (p θ) hβ Z, sub_sub_cancel, hq]
  have hfilt : ∑ ω : Ω, max (Z ω - q₀) 0 • dp ω =
      ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ q₀ < Z ω), (Z ω - q₀) • dp ω := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω ↦ q₀ < Z ω)]
    have hz : ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ¬ q₀ < Z ω),
        max (Z ω - q₀) 0 • dp ω = 0 := Finset.sum_eq_zero fun ω hω ↦ by
      simp [max_eq_right (sub_nonpos.mpr (not_lt.mp (Finset.mem_filter.mp hω).2))]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun ω hω ↦ by
      rw [max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hω).2.le)]
  exact (hfilt ▸ hsum).congr_of_eventuallyEq heq

end CVaRExample

/-! ### 3. Mean–Semideviation Gradient & Erratum Disproofs (`remark:Categorical-other`) -/

section MeanSemideviationExample

/-- Upper semideviation `SD_+(μ) = (∫ (x - E[x])_+^2 dμ)^{1/2}`
(`remark:Categorical-other`, `root.tex:484, 490`). -/
def semideviation (μ : Measure ℝ) : ℝ :=
  Real.sqrt (∫ x, (max (x - ∫ y, y ∂μ) 0) ^ 2 ∂μ)

/-- Pointwise evaluation of `semideviation`. -/
@[simp, grind =]
lemma semideviation_apply (μ : Measure ℝ) :
    semideviation μ = Real.sqrt (∫ x, (max (x - ∫ y, y ∂μ) 0) ^ 2 ∂μ) := by rfl

/-- `semideviation μ` is always nonnegative. -/
lemma semideviation_nonneg (μ : Measure ℝ) : 0 ≤ semideviation μ := Real.sqrt_nonneg _

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hconst : (fun x : ℝ ↦ (max x 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x hx; simp [max_eq_right (le_of_lt hx)]
    simpa [max_eq_right ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hconst
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    simp only [sub_zero, max_self, mul_zero, smul_zero, zero_pow two_ne_zero, Real.norm_eq_abs]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero, abs_zero]; exact mul_nonneg hε.le (abs_nonneg x)
    · rw [max_eq_left h, abs_of_nonneg (sq_nonneg x), sq, abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_right (hx.le.trans' (le_abs_self x)) h
  · have hid : (fun x : ℝ ↦ (max x 0) ^ 2) =ᶠ[𝓝 t] fun x ↦ x ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx; simp [max_eq_left (le_of_lt hx)]
    simpa [max_eq_left ht.le] using ((hasDerivAt_pow 2 t).congr_of_eventuallyEq hid)

/-- **Repaired Mean–Semideviation Gradient (`remark:Categorical-other`, `root.tex:482–492`)**:
for `P : PdfGradientBound Θ Ω μ₀`, bounded measurable `Z`, and `0 < sd`, differentiating
`ρ_MSD(Z_θ; α)` yields the exact **`1 / 2` factor** on `P.gradDensity θ₀` (missing on
`root.tex:490`). -/
theorem hasFDerivAt_meanSemideviation_density_of_measurable {Θ Ω : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsFiniteMeasure μ₀] (P : PdfGradientBound Θ Ω μ₀) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) {MZ : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ)
    (α : ℝ) {θ₀ : Θ} (hsd : 0 < semideviation ((P.law θ₀).map Z))
    (hgrad_meas : AEStronglyMeasurable (P.gradDensity θ₀) μ₀) :
    let μZ0 := ∫ ω, Z ω * P.density θ₀ ω ∂μ₀
    let gμ := ∫ ω, Z ω • P.gradDensity θ₀ ω ∂μ₀
    let sd := semideviation ((P.law θ₀).map Z)
    HasFDerivAt (fun θ ↦ meanSemideviation ((P.law θ).map Z) α)
      (gμ + (α / sd) • ∫ ω, max (Z ω - μZ0) 0 •
        (((1 / 2 : ℝ) * (Z ω - μZ0)) • P.gradDensity θ₀ ω - P.density θ₀ ω • gμ) ∂μ₀) θ₀ := by
  intro μZ0 gμ sd; let μZ : Θ → ℝ := fun θ ↦ ∫ ω, Z ω * P.density θ ω ∂μ₀
  have hμ_deriv :=
    hasFDerivAt_expectation_density_of_measurable P hZ_meas.aestronglyMeasurable hZ_bdd hgrad_meas
  have hlaw_mean : ∀ θ : Θ, ∫ x, x ∂((P.law θ).map Z) = μZ θ := fun θ ↦ by
    have h1 := integral_map (μ := P.law θ) (φ := Z) (f := fun x : ℝ ↦ x)
      hZ_meas.aemeasurable aestronglyMeasurable_id
    rw [h1, P.integral_law_eq θ]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  let F : Θ → Ω → ℝ := fun θ ω ↦ (max (Z ω - μZ θ) 0) ^ 2 * P.density θ ω
  have hlaw_sd2 : ∀ θ : Θ, ∫ x, (max (x - ∫ y, y ∂((P.law θ).map Z)) 0) ^ 2 ∂((P.law θ).map Z) =
      ∫ ω, F θ ω ∂μ₀ := fun θ ↦ by
    rw [hlaw_mean θ, integral_map hZ_meas.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), P.integral_law_eq θ]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only [F]; rw [smul_eq_mul, mul_comm])
  set B := 2 * max MZ 0
  have hμZ_bdd : ∀ θ : Θ, |μZ θ| ≤ max MZ 0 := fun θ ↦ by
    have h1 := (integrable_mul_of_mem_densitySimplex' (P.density_nonneg θ)
      (mem_densitySimplex_iff.mpr
        ⟨measurable_const, fun _ ↦ zero_le_one, by simpa using P.integral_density θ⟩)
      hZ_meas.aestronglyMeasurable hZ_bdd).2
    simpa only [μZ, one_mul, mul_comm (P.density θ _)] using h1
  have hμZ_lip : ∀ θ : Θ, |μZ θ - μZ θ₀| ≤ (max MZ 0 * P.bound * μ₀.real Set.univ) * ‖θ - θ₀‖ :=
    fun θ ↦ by
      have hiθ := integrable_mul_density_of_bdd P θ hZ_meas.aestronglyMeasurable hZ_bdd
      have hi₀ := integrable_mul_density_of_bdd P θ₀ hZ_meas.aestronglyMeasurable hZ_bdd
      have hsub : μZ θ - μZ θ₀ = ∫ ω, Z ω * (P.density θ ω - P.density θ₀ ω) ∂μ₀ := by
        rw [← integral_sub hiθ hi₀]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      rw [hsub]
      calc |∫ ω, Z ω * (P.density θ ω - P.density θ₀ ω) ∂μ₀|
          = ‖∫ ω, Z ω * (P.density θ ω - P.density θ₀ ω) ∂μ₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖Z ω * (P.density θ ω - P.density θ₀ ω)‖ ∂μ₀ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Ω, max MZ 0 * (P.bound * ‖θ - θ₀‖) ∂μ₀ := by
            refine integral_mono_ae ((hiθ.sub hi₀).congr (ae_of_all _ fun ω ↦ by
              simp only [Pi.sub_apply]; ring)).norm (integrable_const _) ?_
            filter_upwards [hZ_bdd, P.ae_abs_density_sub_le θ θ₀] with ω hZω hdens
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hZω.trans (le_max_left MZ 0)) hdens
              (abs_nonneg _) (le_max_right MZ 0)
        _ = (max MZ 0 * P.bound * μ₀.real Set.univ) * ‖θ - θ₀‖ := by
            rw [integral_const, smul_eq_mul]; ring
  set Γ : Ω → ℝ := fun ω ↦
    (2 * B * (max MZ 0 * P.bound * μ₀.real Set.univ)) * P.density θ₀ ω + B ^ 2 * P.bound
  have hΓ_int : Integrable Γ μ₀ :=
    ((integrable_of_integral_eq_one (P.integral_density θ₀)).const_mul _).add (integrable_const _)
  have hF_lip : ∀ᵐ ω ∂μ₀, ∀ θ ∈ (Set.univ : Set Θ), ‖F θ ω - F θ₀ ω‖ ≤ Γ ω * ‖θ - θ₀‖ := by
    filter_upwards [hZ_bdd, P.hasFDerivAt_density, P.norm_gradDensity_le] with ω hZω hdens hgb θ _
    have hmθ_le : max (Z ω - μZ θ) 0 ≤ B := max_le ((abs_le.mp ((abs_sub _ _).trans (by
      linarith [hZω.trans (le_max_left MZ 0), hμZ_bdd θ]))).2) (by positivity)
    have hm0_le : max (Z ω - μZ θ₀) 0 ≤ B := max_le ((abs_le.mp ((abs_sub _ _).trans (by
      linarith [hZω.trans (le_max_left MZ 0), hμZ_bdd θ₀]))).2) (by positivity)
    have hsq_sub : |(max (Z ω - μZ θ) 0) ^ 2 - (max (Z ω - μZ θ₀) 0) ^ 2| ≤
        2 * B * |μZ θ - μZ θ₀| := by
      have hid : (max (Z ω - μZ θ) 0) ^ 2 - (max (Z ω - μZ θ₀) 0) ^ 2 =
          (max (Z ω - μZ θ) 0 + max (Z ω - μZ θ₀) 0) *
            (max (Z ω - μZ θ) 0 - max (Z ω - μZ θ₀) 0) := by ring
      rw [hid, abs_mul, abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
      exact mul_le_mul (by linarith) (abs_max_sub_max_zero_le (Z ω) (μZ θ) (μZ θ₀))
        (abs_nonneg _) (by positivity)
    have hdens_sub : |P.density θ ω - P.density θ₀ ω| ≤ P.bound * ‖θ - θ₀‖ := by
      rw [← Real.norm_eq_abs]
      exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ (hdens z).hasFDerivWithinAt) (fun z _ ↦ hgb z) (mem_univ θ₀) (mem_univ θ)
    have hsplit : F θ ω - F θ₀ ω =
        ((max (Z ω - μZ θ) 0) ^ 2 - (max (Z ω - μZ θ₀) 0) ^ 2) * P.density θ₀ ω +
        (max (Z ω - μZ θ) 0) ^ 2 * (P.density θ ω - P.density θ₀ ω) := by dsimp only [F]; ring
    have hsq_le : (max (Z ω - μZ θ) 0) ^ 2 ≤ B ^ 2 :=
      sq_le_sq' (by linarith [le_max_right (Z ω - μZ θ) 0]) hmθ_le
    rw [Real.norm_eq_abs, hsplit]
    calc |((max (Z ω - μZ θ) 0) ^ 2 - (max (Z ω - μZ θ₀) 0) ^ 2) * P.density θ₀ ω +
          (max (Z ω - μZ θ) 0) ^ 2 * (P.density θ ω - P.density θ₀ ω)|
        ≤ |(max (Z ω - μZ θ) 0) ^ 2 - (max (Z ω - μZ θ₀) 0) ^ 2| * P.density θ₀ ω +
          (max (Z ω - μZ θ) 0) ^ 2 * |P.density θ ω - P.density θ₀ ω| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (P.density_nonneg θ₀ ω),
              abs_of_nonneg (sq_nonneg (max (Z ω - μZ θ) 0))]
      _ ≤ (2 * B * ((max MZ 0 * P.bound * μ₀.real Set.univ) * ‖θ - θ₀‖)) * P.density θ₀ ω +
            B ^ 2 * (P.bound * ‖θ - θ₀‖) := add_le_add
            (mul_le_mul_of_nonneg_right (hsq_sub.trans (mul_le_mul_of_nonneg_left (hμZ_lip θ)
              (by positivity))) (P.density_nonneg θ₀ ω))
            (mul_le_mul hsq_le hdens_sub (abs_nonneg _) (sq_nonneg B))
      _ = Γ ω * ‖θ - θ₀‖ := by dsimp only [Γ]; ring
  let F' : Ω → Θ →L[ℝ] ℝ := fun ω ↦
    (max (Z ω - μZ0) 0) ^ 2 • P.gradDensity θ₀ ω -
      (2 * max (Z ω - μZ0) 0 * P.density θ₀ ω) • gμ
  have hF_meas : ∀ θ : Θ, AEStronglyMeasurable (F θ) μ₀ := fun θ ↦
    (((hZ_meas.sub measurable_const).max measurable_const).pow_const 2).aestronglyMeasurable.mul
      (P.measurable_density θ).aestronglyMeasurable
  have hF₀_int : Integrable (F θ₀) μ₀ := by
    refine ((integrable_of_integral_eq_one (P.integral_density θ₀)).const_mul (B ^ 2)).mono'
      (hF_meas θ₀) ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (P.density_nonneg θ₀ ω)]
    have hm0 : max (Z ω - μZ θ₀) 0 ≤ B := max_le ((abs_le.mp ((abs_sub _ _).trans (by
      linarith [hω.trans (le_max_left MZ 0), hμZ_bdd θ₀]))).2) (by positivity)
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [le_max_right (Z ω - μZ θ₀) 0]) hm0)
      (P.density_nonneg θ₀ ω)
  have hF'_meas : AEStronglyMeasurable F' μ₀ :=
    ((((hZ_meas.sub measurable_const).max measurable_const).pow_const
      2).aestronglyMeasurable.smul hgrad_meas).sub
      ((((((hZ_meas.sub measurable_const).max measurable_const).const_mul 2).mul
        (P.measurable_density θ₀)).aestronglyMeasurable).smul aestronglyMeasurable_const)
  have hF_diff : ∀ᵐ ω ∂μ₀, HasFDerivAt (fun θ ↦ F θ ω) (F' ω) θ₀ := by
    filter_upwards [P.hasFDerivAt_density] with ω hω
    have hsub : HasFDerivAt (fun θ ↦ Z ω - μZ θ) (-gμ) θ₀ := by
      have h1 := (hasFDerivAt_const (Z ω) θ₀).sub hμ_deriv; convert h1 using 1; rw [zero_sub]
    have hsq : HasFDerivAt (fun θ ↦ (max (Z ω - μZ θ) 0) ^ 2)
        ((2 * max (Z ω - μZ0) 0) • (-gμ)) θ₀ := by
      simpa only [Function.comp_def] using
        (hasDerivAt_max_zero_sq (Z ω - μZ0)).comp_hasFDerivAt θ₀ hsub
    convert hsq.mul (hω θ₀) using 1; ext v; simp [F', μZ0, μZ]; ring
  have hsd2_deriv := (hasFDerivAt_integral_of_dominated_loc_of_lip' univ_mem
    (fun θ _ ↦ hF_meas θ) hF₀_int hF'_meas hF_lip hΓ_int hF_diff).2
  have hsd2_pos : ∫ ω, F θ₀ ω ∂μ₀ ≠ 0 := by
    rw [← hlaw_sd2 θ₀]; intro h0; exact hsd.ne' (by simp [semideviation_apply, h0])
  have hsd_deriv : HasFDerivAt (fun θ ↦ Real.sqrt (∫ ω, F θ ω ∂μ₀))
      ((1 / (2 * sd)) • ∫ ω, F' ω ∂μ₀) θ₀ := by
    have hrt := (Real.hasDerivAt_sqrt hsd2_pos).comp_hasFDerivAt θ₀ hsd2_deriv
    have hsq_eq : Real.sqrt (∫ ω, F θ₀ ω ∂μ₀) = sd := by rw [← hlaw_sd2 θ₀]; rfl
    rw [hsq_eq] at hrt; exact hrt
  have hrhs_eq : gμ + α • ((1 / (2 * sd)) • ∫ ω, F' ω ∂μ₀) =
      gμ + (α / sd) • ∫ ω, max (Z ω - μZ0) 0 •
        (((1 / 2 : ℝ) * (Z ω - μZ0)) • P.gradDensity θ₀ ω - P.density θ₀ ω • gμ) ∂μ₀ := by
    have hsmul : α • ((1 / (2 * sd)) • ∫ ω, F' ω ∂μ₀) =
        (α / sd) • ∫ ω, (1 / 2 : ℝ) • F' ω ∂μ₀ := by
      rw [integral_smul, smul_smul, smul_smul]; congr 1; field_simp [hsd.ne']
    rw [hsmul]; congr 2; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [F']
    rcases le_total (Z ω - μZ0) 0 with h | h
    · simp [max_eq_right h]
    · rw [max_eq_left h]; ext v; simp only [smul_apply, sub_apply, smul_eq_mul]; ring
  convert hrhs_eq ▸ (hμ_deriv.add (hsd_deriv.const_mul α)) using 1
  ext θ; rw [meanSemideviation_apply, hlaw_sd2 θ, hlaw_mean θ]; rfl

/-- Finite-dimensional specialization of `hasFDerivAt_meanSemideviation_density_of_measurable`. -/
theorem hasFDerivAt_meanSemideviation_density {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    [IsFiniteMeasure μ₀] (P : PdfGradientBound Θ Ω μ₀) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) {MZ : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ)
    (α : ℝ) {θ₀ : Θ} (hsd : 0 < semideviation ((P.law θ₀).map Z)) :
    let μZ0 := ∫ ω, Z ω * P.density θ₀ ω ∂μ₀
    let gμ := ∫ ω, Z ω • P.gradDensity θ₀ ω ∂μ₀
    let sd := semideviation ((P.law θ₀).map Z)
    HasFDerivAt (fun θ ↦ meanSemideviation ((P.law θ).map Z) α)
      (gμ + (α / sd) • ∫ ω, max (Z ω - μZ0) 0 •
        (((1 / 2 : ℝ) * (Z ω - μZ0)) • P.gradDensity θ₀ ω - P.density θ₀ ω • gμ) ∂μ₀) θ₀ :=
  hasFDerivAt_meanSemideviation_density_of_measurable P hZ_meas hZ_bdd α hsd
    (P.aestronglyMeasurable_gradDensity θ₀)

/-- Bernoulli(`θ`) law on `ℝ` (`P(Z = 1) = θ`, `P(Z = 0) = 1 - θ`). -/
def bernoulliRVMeasure (θ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - θ) • Measure.dirac 0 + ENNReal.ofReal θ • Measure.dirac 1

private lemma integral_bernoulliRVMeasure {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (g : ℝ → ℝ) :
    ∫ x, g x ∂(bernoulliRVMeasure θ) = (1 - θ) * g 0 + θ * g 1 := by
  rw [bernoulliRVMeasure, integral_add_measure
    ((integrable_dirac (by simp : ‖g 0‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp : ‖g 1‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1), ENNReal.toReal_ofReal hθ0,
    smul_eq_mul, smul_eq_mul]

/-- Closed form of `meanSemideviation (bernoulliRVMeasure θ) α` for `θ ∈ [0, 1]`. -/
theorem bernoulliMeanSemideviation_val {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (α : ℝ) :
    meanSemideviation (bernoulliRVMeasure θ) α = θ + α * Real.sqrt θ * (1 - θ) := by
  have hmean : ∫ x, x ∂(bernoulliRVMeasure θ) = θ := by
    rw [integral_bernoulliRVMeasure hθ0 hθ1 (fun x : ℝ ↦ x)]; ring
  have hsd2 : ∫ x, (max (x - θ) 0) ^ 2 ∂(bernoulliRVMeasure θ) = θ * (1 - θ) ^ 2 := by
    rw [integral_bernoulliRVMeasure hθ0 hθ1]; simp [hθ0, max_eq_left (sub_nonneg.mpr hθ1)]
  rw [meanSemideviation_apply, hmean, hsd2, Real.sqrt_mul hθ0, Real.sqrt_sq (sub_nonneg.mpr hθ1)]
  ring

/-- **Exact rational derivative at `θ = 1 / 4` (`remark:Categorical-other`, `root.tex:490`)**:
for Bernoulli(`θ`) with `α = 1`, `d/dθ ρ_MSD(Z_θ; 1) |_{θ = 1/4} = 5 / 4`, whereas the un-halved
formula (`root.tex:490`) evaluates to `2 ≠ 5 / 4` and the `1 / 2`-factor gives `5 / 4`. -/
theorem bernoulliMeanSemideviation_quarter_disproof :
    HasDerivAt (fun θ ↦ meanSemideviation (bernoulliRVMeasure θ) 1) (5 / 4 : ℝ) (1 / 4 : ℝ) ∧
      ((1 : ℝ) + ((1 / 4 : ℝ) * (3 / 4 : ℝ) * (4 * (3 / 4 : ℝ) - 1)) / (3 / 8 : ℝ) = 2 ∧
        (2 : ℝ) ≠ 5 / 4) ∧
      (1 : ℝ) + ((1 / 4 : ℝ) * (3 / 4 : ℝ) * ((1 / 2 : ℝ) * 4 * (3 / 4 : ℝ) - 1)) / (3 / 8 : ℝ) =
        5 / 4 := by
  have hclosed : (fun θ ↦ meanSemideviation (bernoulliRVMeasure θ) 1) =ᶠ[𝓝 (1 / 4 : ℝ)]
      (fun θ ↦ θ + Real.sqrt θ * (1 - θ)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)]
      with θ hθ
    rw [bernoulliMeanSemideviation_val hθ.1.le hθ.2.le 1, one_mul]
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt : HasDerivAt Real.sqrt (1 : ℝ) (1 / 4 : ℝ) := by
    have h := Real.hasDerivAt_sqrt (by norm_num : (1 / 4 : ℝ) ≠ 0)
    rwa [hsq, show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num] at h
  have hd : HasDerivAt (fun θ ↦ θ + Real.sqrt θ * (1 - θ)) (5 / 4 : ℝ) (1 / 4 : ℝ) := by
    have hlin : HasDerivAt (fun θ : ℝ ↦ 1 - θ) (-1 : ℝ) (1 / 4 : ℝ) := by
      simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_sub 1
    have hmul := hrt.mul hlin; rw [hsq] at hmul
    convert (hasDerivAt_id (1 / 4 : ℝ)).add hmul using 1
    · ext θ; simp
    · norm_num
  exact ⟨hd.congr_of_eventuallyEq hclosed, ⟨by norm_num, by norm_num⟩, by norm_num⟩

private lemma hasDerivAt_sig' (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
      (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-θ)) θ := by
    simpa using ((hasDerivAt_id θ).neg.exp).const_add 1
  convert h1.inv (by positivity : 1 + Real.exp (-θ) ≠ 0) using 1; ring

/-- **Disproof of `root.tex:490` directly on `logisticPdfGradientBound`**. -/
theorem logisticPdf_meanSemideviation_disproof :
    let P := logisticPdfGradientBound
    let Z : Bool → ℝ := fun b ↦ if b then 1 else 0
    let θ₀ : ℝ := -Real.log 3
    let μZ0 := ∫ b, Z b * P.density θ₀ b ∂Measure.count
    let gμ := ∫ b, Z b • P.gradDensity θ₀ b ∂Measure.count
    let sd := semideviation ((P.law θ₀).map Z)
    let unhalved := gμ + (1 / sd) • ∫ b, max (Z b - μZ0) 0 •
      ((Z b - μZ0) • P.gradDensity θ₀ b - P.density θ₀ b • gμ) ∂Measure.count
    HasDerivAt (fun θ ↦ meanSemideviation ((P.law θ).map Z) 1) (15 / 64 : ℝ) θ₀ ∧
      unhalved 1 = 24 / 64 ∧ (24 / 64 : ℝ) ≠ 15 / 64 := by
  intro P Z θ₀ μZ0 gμ sd unhalved
  have hexp : Real.exp (-θ₀) = 3 := by
    simp only [θ₀, neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hlaw_eq : ∀ θ : ℝ,
      (P.law θ).map Z = bernoulliRVMeasure ((1 + Real.exp (-θ))⁻¹) := fun θ ↦ by
    ext s hs; have hZ_meas : Measurable Z := measurable_of_countable Z
    rw [Measure.map_apply hZ_meas hs, P.law_def, withDensity_apply _ (hZ_meas hs),
      ← lintegral_indicator (hZ_meas hs), lintegral_fintype, bernoulliRVMeasure]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, Fintype.sum_bool]
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
      simp [P, logisticPdfGradientBound_density, Z, h0, h1, add_comm]
  have hσ_val : (1 + Real.exp (-θ₀))⁻¹ = (1 / 4 : ℝ) := by rw [hexp]; norm_num
  have hσ_deriv : HasDerivAt (fun θ : ℝ ↦ (1 + Real.exp (-θ))⁻¹) (3 / 16 : ℝ) θ₀ := by
    convert hasDerivAt_sig' θ₀ using 1; rw [hexp]; norm_num
  have hder : HasDerivAt (fun θ ↦ meanSemideviation ((P.law θ).map Z) 1) (15 / 64 : ℝ) θ₀ := by
    convert (hσ_val ▸ bernoulliMeanSemideviation_quarter_disproof.1).comp θ₀ hσ_deriv using 1
    · ext θ; rw [hlaw_eq θ]; rfl
    · norm_num
  have hμZ0 : μZ0 = 1 / 4 := by
    dsimp only [μZ0]; rw [integral_fintype Integrable.of_finite]
    simp [P, logisticPdfGradientBound_density, Z, hσ_val]
  have hgμ1 : gμ 1 = 3 / 16 := by
    dsimp only [gμ]; rw [integral_fintype Integrable.of_finite]
    simp [P, logisticPdfGradientBound_gradDensity, Z, hexp]; norm_num
  have hsd_val : sd = 3 / 8 := by
    dsimp only [sd]; rw [hlaw_eq θ₀, hσ_val, semideviation_apply]
    have hmean : ∫ x, x ∂(bernoulliRVMeasure (1 / 4 : ℝ)) = 1 / 4 := by
      rw [integral_bernoulliRVMeasure (by norm_num) (by norm_num)]; norm_num
    rw [hmean, integral_bernoulliRVMeasure (by norm_num) (by norm_num)]
    rw [show (1 - (1 / 4 : ℝ)) * max (0 - 1 / 4) 0 ^ 2 + 1 / 4 * max (1 - 1 / 4) 0 ^ 2 =
      (3 / 8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hunhalved : unhalved 1 = 24 / 64 := by
    dsimp only [unhalved]; rw [add_apply, smul_apply, smul_eq_mul, hgμ1, hsd_val]
    have hint_val : (∫ b, max (Z b - μZ0) 0 •
        ((Z b - μZ0) • P.gradDensity θ₀ b - P.density θ₀ b • gμ) ∂Measure.count) 1 = 9 / 128 := by
      rw [integral_count]
      simp only [Fintype.sum_bool, hμZ0, P, logisticPdfGradientBound_density,
        logisticPdfGradientBound_gradDensity, Z, hexp, ↓reduceIte, Bool.false_eq_true,
        add_apply, smul_apply, sub_apply, smul_eq_mul,
        ContinuousLinearMap.toSpanSingleton_apply, hgμ1]
      norm_num
    rw [hint_val]; norm_num
  exact ⟨hder, hunhalved, by norm_num⟩

end MeanSemideviationExample

end Papers.arxiv_2405_14749

end
