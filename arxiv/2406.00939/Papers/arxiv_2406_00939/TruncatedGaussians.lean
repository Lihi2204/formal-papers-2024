module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinchun Yu, Shuangqing Wei, Xiao-Ping
   Zhang, "Bounds on f-Divergences between Distributions within Generalized
   Quasi-$\varepsilon$-Neighborhood", arXiv:2406.00939 (v1), https://arxiv.org/abs/2406.00939.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00939.NeighborhoodBounds
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.Distributions.ChiSquaredLimit
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Section IV.C: Truncated Gaussians and Sphere Hardening

Formalization of Section IV.C and Figure 1 (`V.pdf`) of Yu–Wei–Zhang (`arXiv:2406.00939v1`),
built on `Papers/arxiv-2406.00939/NeighborhoodBounds.lean` and verified under standard Lean axioms:

* **General truncated measures**: `truncatedMeasure`, `truncatedMeasure_def`,
  `isProbabilityMeasure_truncatedMeasure`, `truncatedMeasure_absolutelyContinuous`,
  `rnDeriv_truncatedMeasure_ae`, `toReal_rnDeriv_truncatedMeasure_ae`,
  `probTvDist_truncatedMeasure_eq`, `chiSqDiv_truncatedMeasure_ne_top_and_eq`,
  `tail_div_chiSqDivReal_truncatedMeasure_eq`, `inv_sub_one_mem_Icc_iff`, and
  `isInGenQuasiEps_truncatedMeasure`.
* **Low-dimensional truncated Gaussians**: `isotropicGaussian`, `isotropicGaussian_def`,
  `isProbabilityMeasure_isotropicGaussian`, `lowDimBall`, `measurableSet_lowDimBall`,
  `isotropicGaussian_real_lowDimBall_eq`, `isotropicGaussian_real_lowDimBall_pos_lt_one`,
  `lowDim_truncatedGaussian_properties`, `isInGenQuasiEps_lowDim_truncated`, and
  `tendsto_lowDim_ball_compl_and_exp_bound`.
* **High-dimensional sphere hardening (Figure 1 `V.pdf`)**: `highDimAnnulus`,
  `measurableSet_highDimAnnulus`, `isotropicGaussian_real_highDimAnnulus_eq`,
  `highDimAnnulus_mass_pos_lt_one`, `highDim_truncatedGaussian_properties`,
  `isInGenQuasiEps_highDim_truncated`, `sphere_hardening_upper_rate_pos`,
  `sphere_hardening_lower_rate_pos`, `sphere_hardening_tail_le_exp_add_exp`,
  `tendsto_sphere_hardening_tail_atTop`, and `eventually_isInGenQuasiEps_highDim_truncated`.

## Source correspondence

* `arXiv:2406.00939`
  `Bounds_on_f-Divergences_between_Distributions_within_Generalized_Quasi--Neighborhood.tex`
  (compiled lines 1422–1534) and Figure 1 (`V.pdf`): Section IV.C.1 (`lines 1422–1470`) and
  Section IV.C.2 (`lines 1472–1534`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_00939

/-! ### Section IV.C: Truncated Gaussians and Sphere Hardening -/

section TruncatedGaussians

/-- Normalized truncation `(ENNReal.ofReal (μ.real S))⁻¹ • μ.restrict S` of a measure `μ` to
`S`. -/
noncomputable def truncatedMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) : Measure Ω :=
  (ENNReal.ofReal (μ.real S))⁻¹ • μ.restrict S

/-- Definitional unfolding of `truncatedMeasure`. -/
theorem truncatedMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω) :
    truncatedMeasure μ S = (ENNReal.ofReal (μ.real S))⁻¹ • μ.restrict S := rfl

/-- When `0 < P₀.real S`, `truncatedMeasure P₀ S` is a probability measure. -/
theorem isProbabilityMeasure_truncatedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω} (hS_pos : 0 < P₀.real S) :
    IsProbabilityMeasure (truncatedMeasure P₀ S) := ⟨by
  rw [truncatedMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ofReal_measureReal]
  exact ENNReal.inv_mul_cancel
    (fun h0 ↦ hS_pos.ne' (by simp [Measure.real, h0])) (measure_ne_top P₀ S)⟩

/-- `truncatedMeasure P₀ S ≪ P₀`. -/
theorem truncatedMeasure_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (S : Set Ω) : truncatedMeasure P₀ S ≪ P₀ := by
  rw [truncatedMeasure_def]; exact Measure.absolutelyContinuous_restrict.smul_left _

/-- Exact Radon–Nikodym derivative of `truncatedMeasure P₀ S` with respect to `P₀`:
`(P₀.real S)⁻¹` on `S` and `0` on `Sᶜ`. -/
theorem rnDeriv_truncatedMeasure_ae {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < P₀.real S) :
    (truncatedMeasure P₀ S).rnDeriv P₀ =ᵐ[P₀]
      S.indicator (fun _ ↦ ENNReal.ofReal (P₀.real S)⁻¹) := by
  let c : ℝ≥0 := Real.toNNReal (P₀.real S)⁻¹
  have hc_eq : (ENNReal.ofReal (P₀.real S))⁻¹ = (c : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_inv_of_pos hS_pos]; rfl
  have hsmul_eq : truncatedMeasure P₀ S = c • P₀.restrict S := by
    rw [truncatedMeasure_def, hc_eq, Measure.coe_nnreal_smul]
  rw [hsmul_eq]
  filter_upwards [Measure.rnDeriv_smul_left' (P₀.restrict S) P₀ c,
    Measure.rnDeriv_restrict_self P₀ hS_meas] with x hsmul hres
  simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hsmul
  rw [Measure.coe_nnreal_smul] at hsmul
  rw [hsmul, hres, ← hc_eq, ← ENNReal.ofReal_inv_of_pos hS_pos]
  by_cases hx : x ∈ S <;> simp [hx]

/-- Real-valued Radon–Nikodym derivative of `truncatedMeasure P₀ S` with respect to `P₀` `P₀`-a.e.
-/
theorem toReal_rnDeriv_truncatedMeasure_ae {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < P₀.real S) :
    ∀ᵐ x ∂P₀, ((truncatedMeasure P₀ S).rnDeriv P₀ x).toReal =
      S.indicator (fun _ ↦ (P₀.real S)⁻¹) x := by
  filter_upwards [rnDeriv_truncatedMeasure_ae hS_meas hS_pos] with x hx
  rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS, ENNReal.toReal_ofReal (inv_pos.mpr hS_pos).le]

/-- Exact total variation distance `probTvDist (truncatedMeasure P₀ S) P₀ = 1 - P₀.real S`. -/
theorem probTvDist_truncatedMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < P₀.real S) :
    ProbabilityTheory.probTvDist (truncatedMeasure P₀ S) P₀ = 1 - P₀.real S := by
  let _ := isProbabilityMeasure_truncatedMeasure hS_pos
  have h1_le : 1 ≤ (P₀.real S)⁻¹ := (one_le_inv₀ hS_pos).mpr measureReal_le_one
  let g : Ω → ℝ := fun x ↦ |S.indicator (fun _ ↦ (P₀.real S)⁻¹) x - 1|
  have hg_meas : Measurable g :=
    continuous_abs.measurable.comp ((measurable_const.indicator hS_meas).sub measurable_const)
  have hint_abs : Integrable g P₀ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max |(P₀.real S)⁻¹ - 1| 1)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        by_cases hx : x ∈ S <;> simp [hx])
  have hcongr : ∫ x, |1 - ((truncatedMeasure P₀ S).rnDeriv P₀ x).toReal| ∂P₀ = ∫ x, g x ∂P₀ := by
    refine integral_congr_ae ?_
    filter_upwards [toReal_rnDeriv_truncatedMeasure_ae hS_meas hS_pos] with x hx
    dsimp only [g]
    rw [hx, abs_sub_comm]
  have hS_eq1 : Set.EqOn g (fun _ ↦ (P₀.real S)⁻¹ - 1) S := fun x hx ↦ by
    simp [g, hx, abs_of_nonneg (sub_nonneg.mpr h1_le)]
  have hSc_eq1 : Set.EqOn g (fun _ ↦ 1) Sᶜ := fun x hx ↦ by
    simp [g, Set.indicator_of_notMem hx]
  have hS_int : ∫ x in S, g x ∂P₀ = ((P₀.real S)⁻¹ - 1) * P₀.real S := by
    rw [setIntegral_congr_fun hS_meas hS_eq1, setIntegral_const, smul_eq_mul, mul_comm]
  have hSc_int : ∫ x in Sᶜ, g x ∂P₀ = 1 - P₀.real S := by
    rw [setIntegral_congr_fun hS_meas.compl hSc_eq1, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_compl hS_meas, probReal_univ]
  rw [ProbabilityTheory.probTvDist_def,
    MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac (truncatedMeasure_absolutelyContinuous P₀ S),
    hcongr, ← integral_add_compl hS_meas hint_abs, hS_int, hSc_int]
  field_simp [hS_pos.ne']; ring

/-- Finiteness and closed form `chiSqDivReal (truncatedMeasure P₀ S) P₀ = (1 - Θ) / Θ` for
`Θ = P₀.real S > 0`. -/
theorem chiSqDiv_truncatedMeasure_ne_top_and_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < P₀.real S) :
    InformationTheory.chiSqDiv (truncatedMeasure P₀ S) P₀ ≠ ⊤ ∧
      chiSqDivReal (truncatedMeasure P₀ S) P₀ = (1 - P₀.real S) / P₀.real S := by
  let g : Ω → ℝ := fun x ↦ (S.indicator (fun _ ↦ (P₀.real S)⁻¹) x - 1) ^ 2
  have hg_meas : Measurable g :=
    ((measurable_const.indicator hS_meas).sub measurable_const).pow_const 2
  have hint : Integrable g P₀ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max (((P₀.real S)⁻¹ - 1) ^ 2) 1)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ S <;> simp [hx])
  have hae_enn : (fun x : Ω ↦ ENNReal.ofReal
        ((((truncatedMeasure P₀ S).rnDeriv P₀ x).toReal - 1) ^ 2)) =ᵐ[P₀]
      fun x ↦ ENNReal.ofReal (g x) := by
    filter_upwards [toReal_rnDeriv_truncatedMeasure_ae hS_meas hS_pos] with x hx
    dsimp only [g]
    rw [hx]
  have hfin : InformationTheory.chiSqDiv (truncatedMeasure P₀ S) P₀ ≠ ⊤ := by
    rw [InformationTheory.chiSqDiv_of_ac (truncatedMeasure_absolutelyContinuous P₀ S),
      lintegral_congr_ae hae_enn,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  refine ⟨hfin, ?_⟩
  have hcongr : ∫ x, (((truncatedMeasure P₀ S).rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ =
      ∫ x, g x ∂P₀ := by
    refine integral_congr_ae ?_
    filter_upwards [toReal_rnDeriv_truncatedMeasure_ae hS_meas hS_pos] with x hx
    dsimp only [g]
    rw [hx]
  have hS_eq2 : Set.EqOn g (fun _ ↦ ((P₀.real S)⁻¹ - 1) ^ 2) S := fun x hx ↦ by
    simp [g, hx]
  have hSc_eq2 : Set.EqOn g (fun _ ↦ 1) Sᶜ := fun x hx ↦ by
    simp [g, Set.indicator_of_notMem hx]
  have hS_int : ∫ x in S, g x ∂P₀ = ((P₀.real S)⁻¹ - 1) ^ 2 * P₀.real S := by
    rw [setIntegral_congr_fun hS_meas hS_eq2, setIntegral_const, smul_eq_mul, mul_comm]
  have hSc_int : ∫ x in Sᶜ, g x ∂P₀ = 1 - P₀.real S := by
    rw [setIntegral_congr_fun hS_meas.compl hSc_eq2, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_compl hS_meas, probReal_univ]
  rw [chiSqDivReal_eq_integral_of_ac hfin, hcongr, ← integral_add_compl hS_meas hint,
    hS_int, hSc_int]
  field_simp [hS_pos.ne']; ring

/-- Exact tail ratio identity `P₀.real Sᶜ / chiSqDivReal (truncatedMeasure P₀ S) P₀ = P₀.real S`
when `0 < P₀.real S < 1`. -/
theorem tail_div_chiSqDivReal_truncatedMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < P₀.real S) (hS_lt : P₀.real S < 1) :
    P₀.real Sᶜ / chiSqDivReal (truncatedMeasure P₀ S) P₀ = P₀.real S := by
  rw [(chiSqDiv_truncatedMeasure_ne_top_and_eq hS_meas hS_pos).2,
    measureReal_compl hS_meas, probReal_univ]
  have h1 : 1 - P₀.real S ≠ 0 := (sub_pos.mpr hS_lt).ne'
  field_simp [hS_pos.ne', h1]

/-- Exact algebraic equivalences for `Θ⁻¹ - 1 ∈ [-ε m, M ε]`. -/
theorem inv_sub_one_mem_Icc_iff {Θ ε m M : ℝ} (hΘ : 0 < Θ) (hMε : 0 < 1 + M * ε)
    (hmε : 0 < 1 - m * ε) :
    (-ε * m ≤ 1 / Θ - 1 ∧ 1 / Θ - 1 ≤ M * ε ↔
        (1 + M * ε)⁻¹ ≤ Θ ∧ Θ ≤ (1 - m * ε)⁻¹) ∧
      ((1 + M * ε)⁻¹ ≤ Θ ∧ Θ ≤ (1 - m * ε)⁻¹ ↔
        -(ε * m) / (1 - ε * m) ≤ 1 - Θ ∧ 1 - Θ ≤ M * ε / (1 + ε * M)) := by
  have h1 : -ε * m ≤ 1 / Θ - 1 ∧ 1 / Θ - 1 ≤ M * ε ↔
      (1 + M * ε)⁻¹ ≤ Θ ∧ Θ ≤ (1 - m * ε)⁻¹ := by
    constructor
    · rintro ⟨hlo, hhi⟩
      have ha : 1 ≤ Θ * (1 + M * ε) := by
        have := mul_le_mul_of_nonneg_right hhi hΘ.le
        rw [sub_mul, div_mul_cancel₀ 1 hΘ.ne'] at this; linarith
      have hb : Θ * (1 - m * ε) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hlo hΘ.le
        rw [sub_mul, div_mul_cancel₀ 1 hΘ.ne'] at this; linarith
      exact ⟨(inv_le_iff_one_le_mul₀ hMε).mpr ha, by rw [← one_div, le_div_iff₀ hmε]; exact hb⟩
    · rintro ⟨hlo, hhi⟩
      have ha : 1 ≤ Θ * (1 + M * ε) := (inv_le_iff_one_le_mul₀ hMε).mp hlo
      have hb : Θ * (1 - m * ε) ≤ 1 := by rw [← one_div, le_div_iff₀ hmε] at hhi; exact hhi
      exact ⟨(le_sub_iff_add_le).mpr ((le_div_iff₀ hΘ).mpr (by linarith)),
        (sub_le_iff_le_add).mpr ((div_le_iff₀ hΘ).mpr (by linarith))⟩
  have heq1 : 1 - (1 - m * ε)⁻¹ = -(ε * m) / (1 - ε * m) := by
    rw [mul_comm m ε, ← one_div]
    field_simp [(by linarith : 1 - ε * m ≠ 0)]
    ring
  have heq2 : 1 - (1 + M * ε)⁻¹ = M * ε / (1 + ε * M) := by
    rw [mul_comm M ε, ← one_div]
    field_simp [(by linarith : 1 + ε * M ≠ 0)]
    ring
  exact ⟨h1, ⟨fun ⟨hlo, hhi⟩ ↦ ⟨by linarith [heq1], by linarith [heq2]⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨by linarith [heq2], by linarith [heq1]⟩⟩⟩

/-- `IsInGenQuasiEps` instantiation for `truncatedMeasure P₀ S` against `P₀` on `S` whenever
`P₀.real S < cTilde < 1` and `(1 + M * ε)⁻¹ ≤ P₀.real S ≤ (1 - m * ε)⁻¹`. -/
theorem isInGenQuasiEps_truncatedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {ε m M cTilde : ℝ} (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Set Ω}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < P₀.real S) (hS_lt : P₀.real S < cTilde)
    (hcT1 : cTilde < 1)
    (hbd : (1 + M * ε)⁻¹ ≤ P₀.real S ∧ P₀.real S ≤ (1 - m * ε)⁻¹) :
    IsInGenQuasiEps ε m M cTilde (truncatedMeasure P₀ S) P₀ S := by
  let _ := isProbabilityMeasure_truncatedMeasure hS_pos
  obtain ⟨hchi, hchi_eq⟩ := chiSqDiv_truncatedMeasure_ne_top_and_eq hS_meas hS_pos
  have hinv := ((inv_sub_one_mem_Icc_iff hS_pos (by positivity) hmε).1).mpr hbd
  have hae_bd : ∀ᵐ x ∂P₀.restrict S,
      -m ≤ relPerturb ε (truncatedMeasure P₀ S) P₀ x ∧
        relPerturb ε (truncatedMeasure P₀ S) P₀ x ≤ M := by
    rw [ae_restrict_iff' hS_meas]
    rw [one_div] at hinv
    filter_upwards [toReal_rnDeriv_truncatedMeasure_ae hS_meas hS_pos] with x hx hxS
    rw [relPerturb_def, hx, Set.indicator_of_mem hxS, ← div_eq_inv_mul]
    exact ⟨(le_div_iff₀ hε).mpr (by linarith [hinv.1]), (div_le_iff₀ hε).mpr (by linarith [hinv.2])⟩
  have hae : ∀ᵐ x ∂P₀, x ∈ Sᶜ → (((truncatedMeasure P₀ S).rnDeriv P₀ x).toReal - 1) ^ 2 = (1 : ℝ) :=
    by filter_upwards [toReal_rnDeriv_truncatedMeasure_ae hS_meas hS_pos] with x hx hxSc
       rw [hx, Set.indicator_of_notMem hxSc]; norm_num
  have htail_lt :
      ∫ x in Sᶜ, (((truncatedMeasure P₀ S).rnDeriv P₀ x).toReal - 1) ^ 2 ∂P₀ <
        cTilde * chiSqDivReal (truncatedMeasure P₀ S) P₀ := by
    rw [setIntegral_congr_ae hS_meas.compl hae, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_compl hS_meas, probReal_univ, hchi_eq, ← mul_div_assoc, lt_div_iff₀ hS_pos]
    nlinarith only [sub_pos.mpr (hS_lt.trans hcT1), hS_lt]
  exact ⟨hε, hm, hM, hcT1, truncatedMeasure_absolutelyContinuous P₀ S, hchi, hS_meas, hae_bd,
    htail_lt⟩

/-- Isotropic `n`-dimensional Gaussian law `N(0, P₀ Iₙ)` constructed via scaling `stdGaussian`. -/
noncomputable def isotropicGaussian (n : ℕ) (P₀ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ Real.sqrt P₀ • x)

/-- Definitional unfolding of `isotropicGaussian`. -/
theorem isotropicGaussian_def (n : ℕ) (P₀ : ℝ) :
    isotropicGaussian n P₀ =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ Real.sqrt P₀ • x) := rfl

/-- `isotropicGaussian n P₀` is a probability measure for all `n` and `P₀`. -/
theorem isProbabilityMeasure_isotropicGaussian (n : ℕ) (P₀ : ℝ) :
    IsProbabilityMeasure (isotropicGaussian n P₀) := by
  rw [isotropicGaussian_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Low-dimensional truncation ball `{x | ‖x‖ ≤ √(y * P₀)}`. -/
def lowDimBall (n : ℕ) (P₀ y : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ ≤ Real.sqrt (y * P₀)}

/-- Closed ball measurability of `lowDimBall`. -/
theorem measurableSet_lowDimBall (n : ℕ) (P₀ y : ℝ) : MeasurableSet (lowDimBall n P₀ y) :=
  measurableSet_le continuous_norm.measurable measurable_const

private lemma preimage_lowDimBall_eq {n : ℕ} {P₀ y : ℝ} (hP₀ : 0 < P₀) (hy : 0 ≤ y) :
    ((fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt P₀ • x) ⁻¹' lowDimBall n P₀ y) =
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ⁻¹' Set.Iic y) := by
  ext x
  simp only [Set.mem_preimage, lowDimBall, Set.mem_ofPred_eq, Set.mem_Iic, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg P₀)]
  rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg P₀) (norm_nonneg x))
    (Real.sqrt_nonneg (y * P₀)), mul_pow, Real.sq_sqrt hP₀.le,
    Real.sq_sqrt (mul_nonneg hy hP₀.le)]
  exact ⟨fun h ↦ by nlinarith only [h, hP₀], fun h ↦ by nlinarith only [h, hP₀]⟩

/-- Exact incomplete-Gamma evaluation of the low-dimensional ball probability:
`(isotropicGaussian n P₀).real (lowDimBall n P₀ y) = TauCeti.regularizedGamma (n / 2) (y / 2)`
for `1 ≤ n`, `0 < P₀`, and `0 ≤ y`. -/
theorem isotropicGaussian_real_lowDimBall_eq {n : ℕ} (hn : 1 ≤ n) {P₀ y : ℝ}
    (hP₀ : 0 < P₀) (hy : 0 ≤ y) :
    (isotropicGaussian n P₀).real (lowDimBall n P₀ y) =
      TauCeti.regularizedGamma ((n : ℝ) / 2) (y / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  rw [isotropicGaussian_def, map_measureReal_apply (by fun_prop) (measurableSet_lowDimBall n P₀ y),
    preimage_lowDimBall_eq hP₀ hy,
    ← map_measureReal_apply (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      measurableSet_Iic,
    TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin, ← cdf_eq_real,
    TauCeti.Probability.cdf_chiSquaredMeasure_eq hn_pos]

/-- For `1 ≤ n`, `0 < P₀`, and `0 < y`, the ball probability `Θ = (isotropicGaussian n P₀).real
(lowDimBall n P₀ y)` satisfies `0 < Θ < 1`. -/
theorem isotropicGaussian_real_lowDimBall_pos_lt_one {n : ℕ} (hn : 1 ≤ n) {P₀ y : ℝ}
    (hP₀ : 0 < P₀) (hy : 0 < y) :
    0 < (isotropicGaussian n P₀).real (lowDimBall n P₀ y) ∧
      (isotropicGaussian n P₀).real (lowDimBall n P₀ y) < 1 := by
  rw [isotropicGaussian_real_lowDimBall_eq hn hP₀ hy.le]
  exact ⟨TauCeti.regularizedGamma_pos (by positivity) (half_pos hy),
    TauCeti.regularizedGamma_lt_one ((n : ℝ) / 2) (y / 2)⟩

/-- Low-dimensional truncated Gaussian identities: `probTvDist = 1 - Θ`,
`chiSqDivReal = (1 - Θ) / Θ`, and exact tail ratio `= Θ`. -/
theorem lowDim_truncatedGaussian_properties {n : ℕ} (hn : 1 ≤ n) {P₀ y : ℝ}
    (hP₀ : 0 < P₀) (hy : 0 < y) :
    let G := isotropicGaussian n P₀
    let B := lowDimBall n P₀ y
    let T := truncatedMeasure G B
    let Θ := G.real B
    IsProbabilityMeasure T ∧ T ≪ G ∧
      ProbabilityTheory.probTvDist T G = 1 - Θ ∧
      chiSqDivReal T G = (1 - Θ) / Θ ∧
      G.real Bᶜ / chiSqDivReal T G = Θ := by
  let _ := isProbabilityMeasure_isotropicGaussian n P₀
  obtain ⟨hpos, hlt⟩ := isotropicGaussian_real_lowDimBall_pos_lt_one hn hP₀ hy
  have hm := measurableSet_lowDimBall n P₀ y
  exact ⟨isProbabilityMeasure_truncatedMeasure hpos, truncatedMeasure_absolutelyContinuous _ _,
    probTvDist_truncatedMeasure_eq hm hpos,
    (chiSqDiv_truncatedMeasure_ne_top_and_eq hm hpos).2,
    tail_div_chiSqDivReal_truncatedMeasure_eq hm hpos hlt⟩

/-- Low-dimensional `IsInGenQuasiEps` instantiation on `B = lowDimBall n P₀ y`. -/
theorem isInGenQuasiEps_lowDim_truncated {n : ℕ} (hn : 1 ≤ n) {P₀ y ε m M cTilde : ℝ}
    (hP₀ : 0 < P₀) (hy : 0 < y) (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε)
    (hcT_gt : (isotropicGaussian n P₀).real (lowDimBall n P₀ y) < cTilde) (hcT1 : cTilde < 1)
    (hbd : (1 + M * ε)⁻¹ ≤ (isotropicGaussian n P₀).real (lowDimBall n P₀ y) ∧
      (isotropicGaussian n P₀).real (lowDimBall n P₀ y) ≤ (1 - m * ε)⁻¹) :
    IsInGenQuasiEps ε m M cTilde
      (truncatedMeasure (isotropicGaussian n P₀) (lowDimBall n P₀ y))
      (isotropicGaussian n P₀) (lowDimBall n P₀ y) := by
  let _ := isProbabilityMeasure_isotropicGaussian n P₀
  exact isInGenQuasiEps_truncatedMeasure hε hm hM hmε (measurableSet_lowDimBall n P₀ y)
    (isotropicGaussian_real_lowDimBall_pos_lt_one hn hP₀ hy).1 hcT_gt hcT1 hbd

/-- Low-dimensional tail decay: `1 - (isotropicGaussian n P₀).real (lowDimBall n P₀ y)`
tends to `0` as `y → ∞`, and decays exponentially (`≤ exp (-y / 16)`) for `y ≥ 2 * n`. -/
theorem tendsto_lowDim_ball_compl_and_exp_bound {n : ℕ} (hn : 1 ≤ n) {P₀ : ℝ} (hP₀ : 0 < P₀) :
    Tendsto (fun y : ℝ ↦ 1 - (isotropicGaussian n P₀).real (lowDimBall n P₀ y)) atTop (𝓝 0) ∧
      ∀ y : ℝ, 2 * (n : ℝ) ≤ y →
        1 - (isotropicGaussian n P₀).real (lowDimBall n P₀ y) ≤ Real.exp (-y / 16) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨?_, fun y hy ↦ ?_⟩
  · have hlim := (Real.tendsto_regularizedUpperGamma_atTop ((n : ℝ) / 2)).comp
      ((tendsto_id : Tendsto id atTop atTop).atTop_div_const two_pos)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    simp only [Function.comp_apply, id_eq, isotropicGaussian_real_lowDimBall_eq hn hP₀ hy,
      Real.regularizedUpperGamma_eq_one_sub (half_pos hn_pos)]
  · have hy_pos : 0 ≤ y := by linarith
    have hy_div : 0 < y / n - 1 := by
      have := (div_le_div_iff_of_pos_right hn_pos).mpr hy
      rw [mul_div_cancel_right₀ 2 hn_pos.ne'] at this; linarith
    have hch := measureReal_chiSquaredMeasure_Ici_le_exp (k := (n : ℝ)) (ε := y / n - 1)
      hn_pos hy_div
    rw [add_sub_cancel, show y / (n : ℝ) * n = y by field_simp [hn_pos.ne']] at hch
    have hIci : 1 - (isotropicGaussian n P₀).real (lowDimBall n P₀ y) ≤
        (TauCeti.Probability.chiSquaredMeasure n).real (Set.Ici y) := by
      let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
      rw [isotropicGaussian_real_lowDimBall_eq hn hP₀ hy_pos,
        ← TauCeti.Probability.cdf_chiSquaredMeasure_eq hn_pos,
        ← Measure.measureReal_Ioi_eq_one_sub_cdf]
      exact measureReal_mono Set.Ioi_subset_Ici_self
    refine hIci.trans (hch.trans (Real.exp_le_exp.mpr ?_))
    set u : ℝ := y / n
    have hu2 : 2 ≤ u := (le_div_iff₀ hn_pos).mpr (by linarith)
    have hlog_u : Real.log u ≤ Real.log 2 + (u - 2) / 2 := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 2)
      rw [Real.log_div (by linarith) two_ne_zero] at this; linarith
    have hlog2 : Real.log 2 ≤ 3 / 4 := by
      have h18 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1 / 8 : ℝ)) 6
      rw [← Real.exp_nat_mul] at h18
      norm_num at h18
      exact (Real.log_le_iff_le_exp two_pos).mpr
        ((by norm_num : (2 : ℝ) ≤ 531441 / 262144).trans h18)
    have hneg : -(n : ℝ) * (u - 1 - Real.log u) / 2 ≤ -(n : ℝ) * (u / 8) / 2 := by
      nlinarith only [hn_pos, show u / 8 ≤ u - 1 - Real.log u by linarith only [hu2, hlog_u, hlog2]]
    exact hneg.trans_eq (by dsimp only [u]; field_simp [hn_pos.ne']; ring)

/-- High-dimension sphere-hardening annulus `{x | √(μ ^ 2 * n * P₀) ≤ ‖x‖ ∧ ‖x‖ ≤ √(n * P₀)}`.
-/
def highDimAnnulus (n : ℕ) (μ P₀ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Real.sqrt (μ ^ 2 * n * P₀) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt (n * P₀)}

/-- Measurability of `highDimAnnulus`. -/
theorem measurableSet_highDimAnnulus (n : ℕ) (μ P₀ : ℝ) :
    MeasurableSet (highDimAnnulus n μ P₀) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

private lemma preimage_highDimAnnulus_eq {n : ℕ} {μ P₀ : ℝ} (hμ : 0 < μ) (hP₀ : 0 < P₀) :
    ((fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (μ * P₀) • x) ⁻¹'
        highDimAnnulus n μ P₀) =
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ⁻¹' Set.Icc ((n : ℝ) * μ) ((n : ℝ) / μ)) := by
  ext x
  simp only [Set.mem_preimage, highDimAnnulus, Set.mem_ofPred_eq, Set.mem_Icc, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg (μ * P₀))]
  have h1 : Real.sqrt (μ ^ 2 * n * P₀) ≤ Real.sqrt (μ * P₀) * ‖x‖ ↔ (n : ℝ) * μ ≤ ‖x‖ ^ 2 := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)),
      mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact ⟨fun h ↦ by nlinarith only [h, mul_pos hμ hP₀],
      fun h ↦ by nlinarith only [h, mul_pos hμ hP₀]⟩
  have h2 : Real.sqrt (μ * P₀) * ‖x‖ ≤ Real.sqrt (n * P₀) ↔ ‖x‖ ^ 2 ≤ (n : ℝ) / μ := by
    rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), le_div_iff₀ hμ]
    exact ⟨fun h ↦ by nlinarith only [h, hP₀], fun h ↦ by nlinarith only [h, hP₀]⟩
  exact and_congr h1 h2

/-- Exact incomplete-Gamma formula for the high-dimensional annulus probability `Δ`:
`TauCeti.regularizedGamma (n / 2) (n / (2 * μ)) - TauCeti.regularizedGamma (n / 2) (n * μ / 2)`
for `1 ≤ n`, `0 < μ < 1`, and `0 < P₀`. -/
theorem isotropicGaussian_real_highDimAnnulus_eq {n : ℕ} (hn : 1 ≤ n) {μ P₀ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hP₀ : 0 < P₀) :
    (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) =
      TauCeti.regularizedGamma ((n : ℝ) / 2) ((n : ℝ) / (2 * μ)) -
        TauCeti.regularizedGamma ((n : ℝ) / 2) ((n : ℝ) * μ / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ2 : μ * μ < 1 := by nlinarith
  have hle : (n : ℝ) * μ ≤ (n : ℝ) / μ := by
    rw [le_div_iff₀ hμ₀]; nlinarith only [hn_pos, hμ₀, hμ2]
  have hsub : (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) =
      (TauCeti.Probability.chiSquaredMeasure n).real (Set.Icc ((n : ℝ) * μ) ((n : ℝ) / μ)) := by
    rw [isotropicGaussian_def,
      map_measureReal_apply (by fun_prop) (measurableSet_highDimAnnulus n μ P₀),
      preimage_highDimAnnulus_eq hμ₀ hP₀,
      ← map_measureReal_apply (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        measurableSet_Icc,
      TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin]
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  let _ := TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hn_pos
  have hcdf_sub :
      (TauCeti.Probability.chiSquaredMeasure n).real (Set.Icc ((n : ℝ) * μ) ((n : ℝ) / μ)) =
        cdf (TauCeti.Probability.chiSquaredMeasure n) ((n : ℝ) / μ) -
          cdf (TauCeti.Probability.chiSquaredMeasure n) ((n : ℝ) * μ) := by
    have h1 := Measure.measureReal_eq_sub_of_preimage_Ioo_subset
      (μ := TauCeti.Probability.chiSquaredMeasure n) (s := Set.Icc ((n : ℝ) * μ) ((n : ℝ) / μ))
      (EReal.coe_le_coe_iff.2 hle)
      (by rw [EReal.preimage_coe_Ioo]; exact Set.Ioo_subset_Icc_self)
      (by rw [EReal.preimage_coe_Icc])
    simpa only [EReal.preimage_coe_Iic, ← cdf_eq_real] using h1
  rw [hsub, hcdf_sub, TauCeti.Probability.cdf_chiSquaredMeasure_eq hn_pos,
    TauCeti.Probability.cdf_chiSquaredMeasure_eq hn_pos]
  congr 2; ring

/-- Strict `(0, 1)` bounds `0 < Δ < 1` for the high-dimensional annulus mass `Δ`. -/
theorem highDimAnnulus_mass_pos_lt_one {n : ℕ} (hn : 1 ≤ n) {μ P₀ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hP₀ : 0 < P₀) :
    0 < (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) ∧
      (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) < 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ2 : μ * μ < 1 := by nlinarith
  have hlt : (n : ℝ) * μ / 2 < (n : ℝ) / (2 * μ) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith only [hn_pos, hμ₀, hμ2]
  rw [isotropicGaussian_real_highDimAnnulus_eq hn hμ₀ hμ₁ hP₀]
  have h1 := TauCeti.strictMonoOn_regularizedGamma (half_pos hn_pos)
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) hlt
  have h2 := TauCeti.regularizedGamma_pos (half_pos hn_pos) (by positivity : 0 < (n : ℝ) * μ / 2)
  have h3 := TauCeti.regularizedGamma_lt_one ((n : ℝ) / 2) ((n : ℝ) / (2 * μ))
  exact ⟨sub_pos.mpr h1, by linarith⟩

/-- High-dimensional truncated Gaussian identities: `probTvDist = 1 - Δ`,
`chiSqDivReal = (1 - Δ) / Δ`, and exact tail ratio `= Δ`. -/
theorem highDim_truncatedGaussian_properties {n : ℕ} (hn : 1 ≤ n) {μ P₀ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hP₀ : 0 < P₀) :
    let Gbar := isotropicGaussian n (μ * P₀)
    let A := highDimAnnulus n μ P₀
    let Tbar := truncatedMeasure Gbar A
    let Δ := Gbar.real A
    IsProbabilityMeasure Tbar ∧ Tbar ≪ Gbar ∧
      ProbabilityTheory.probTvDist Tbar Gbar = 1 - Δ ∧
      chiSqDivReal Tbar Gbar = (1 - Δ) / Δ ∧
      Gbar.real Aᶜ / chiSqDivReal Tbar Gbar = Δ := by
  let _ := isProbabilityMeasure_isotropicGaussian n (μ * P₀)
  obtain ⟨hpos, hlt⟩ := highDimAnnulus_mass_pos_lt_one hn hμ₀ hμ₁ hP₀
  have hm := measurableSet_highDimAnnulus n μ P₀
  exact ⟨isProbabilityMeasure_truncatedMeasure hpos, truncatedMeasure_absolutelyContinuous _ _,
    probTvDist_truncatedMeasure_eq hm hpos,
    (chiSqDiv_truncatedMeasure_ne_top_and_eq hm hpos).2,
    tail_div_chiSqDivReal_truncatedMeasure_eq hm hpos hlt⟩

/-- High-dimensional `IsInGenQuasiEps` instantiation on `A = highDimAnnulus n μ P₀`. -/
theorem isInGenQuasiEps_highDim_truncated {n : ℕ} (hn : 1 ≤ n) {μ P₀ ε m M cTilde : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hP₀ : 0 < P₀) (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε)
    (hcT_gt : (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) < cTilde)
    (hcT1 : cTilde < 1)
    (hbd : (1 + M * ε)⁻¹ ≤ (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) ∧
      (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) ≤ (1 - m * ε)⁻¹) :
    IsInGenQuasiEps ε m M cTilde
      (truncatedMeasure (isotropicGaussian n (μ * P₀)) (highDimAnnulus n μ P₀))
      (isotropicGaussian n (μ * P₀)) (highDimAnnulus n μ P₀) := by
  let _ := isProbabilityMeasure_isotropicGaussian n (μ * P₀)
  exact isInGenQuasiEps_truncatedMeasure hε hm hM hmε (measurableSet_highDimAnnulus n μ P₀)
    (highDimAnnulus_mass_pos_lt_one hn hμ₀ hμ₁ hP₀).1 hcT_gt hcT1 hbd

/-- Positivity of the sphere-hardening upper-tail Cramér–Chernoff rate exponent for `0 < μ < 1`. -/
theorem sphere_hardening_upper_rate_pos {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    0 < μ⁻¹ - 1 - Real.log (μ⁻¹) :=
  by linarith [Real.log_lt_sub_one_of_pos (inv_pos.mpr hμ₀) (inv_ne_one.mpr hμ₁.ne)]

/-- Positivity of the sphere-hardening lower-tail Cramér–Chernoff rate exponent for `0 < μ < 1`. -/
theorem sphere_hardening_lower_rate_pos {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    0 < -(1 - μ) - Real.log μ :=
  by linarith [Real.log_lt_sub_one_of_pos hμ₀ hμ₁.ne]

/-- Sphere-hardening Cramér–Chernoff exponential decay bound: for `1 ≤ n`, `0 < μ < 1`, and
`0 < P₀`, `1 - Δ ≤ exp (-n * (μ⁻¹ - 1 - log (μ⁻¹)) / 2) + exp (-n * (-(1 - μ) - log μ) / 2)`. -/
theorem sphere_hardening_tail_le_exp_add_exp {n : ℕ} (hn : 1 ≤ n) {μ P₀ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hP₀ : 0 < P₀) :
    1 - (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) ≤
      Real.exp (-(n : ℝ) * (μ⁻¹ - 1 - Real.log (μ⁻¹)) / 2) +
        Real.exp (-(n : ℝ) * (-(1 - μ) - Real.log μ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let _ := isProbabilityMeasure_isotropicGaussian n (μ * P₀)
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hcompl_icc : (Set.Icc ((n : ℝ) * μ) ((n : ℝ) / μ))ᶜ =
      Set.Iio ((n : ℝ) * μ) ∪ Set.Ioi ((n : ℝ) / μ) := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hcompl_eq : 1 - (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) =
      (TauCeti.Probability.chiSquaredMeasure n).real
        (Set.Iio ((n : ℝ) * μ) ∪ Set.Ioi ((n : ℝ) / μ)) := by
    rw [← probReal_univ (μ := isotropicGaussian n (μ * P₀)),
      ← measureReal_compl (measurableSet_highDimAnnulus n μ P₀), isotropicGaussian_def,
      map_measureReal_apply (by fun_prop) (measurableSet_highDimAnnulus n μ P₀).compl,
      Set.preimage_compl, preimage_highDimAnnulus_eq hμ₀ hP₀, ← Set.preimage_compl,
      ← map_measureReal_apply (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        measurableSet_Icc.compl,
      TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin, hcompl_icc]
  have hup := measureReal_chiSquaredMeasure_Ioi_le_exp hn_pos (ε := μ⁻¹ - 1)
    (sub_pos.mpr ((one_lt_inv₀ hμ₀).mpr hμ₁))
  have hlo := measureReal_chiSquaredMeasure_Iio_le_exp hn_pos (ε := 1 - μ)
    (sub_pos.mpr hμ₁) (sub_lt_self 1 hμ₀)
  rw [show (1 + (μ⁻¹ - 1)) * (n : ℝ) = (n : ℝ) / μ by ring,
    show 1 + (μ⁻¹ - 1) = μ⁻¹ by ring] at hup
  rw [show (1 - (1 - μ)) * (n : ℝ) = (n : ℝ) * μ by ring,
    show 1 - (1 - μ) = μ by ring] at hlo
  have hunion := measureReal_union_le (μ := TauCeti.Probability.chiSquaredMeasure n)
    (Set.Iio ((n : ℝ) * μ)) (Set.Ioi ((n : ℝ) / μ))
  linarith

/-- Sphere-hardening convergence: for fixed `0 < μ < 1` and `0 < P₀`, `1 - Δ_n → 0` as `n → ∞`. -/
theorem tendsto_sphere_hardening_tail_atTop {μ P₀ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hP₀ : 0 < P₀) :
    Tendsto (fun n : ℕ ↦ 1 - (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀))
      atTop (𝓝 0) := by
  have hexp_lim (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * r / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hr).atTop_div_const two_pos)).congr
      fun n ↦ by dsimp; ring)
  have hsum := (hexp_lim _ (sphere_hardening_upper_rate_pos hμ₀ hμ₁)).add
    (hexp_lim _ (sphere_hardening_lower_rate_pos hμ₀ hμ₁))
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact sub_nonneg.mpr (highDimAnnulus_mass_pos_lt_one hn hμ₀ hμ₁ hP₀).2.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact sphere_hardening_tail_le_exp_add_exp hn hμ₀ hμ₁ hP₀

/-- For any fixed `ε, m, M > 0` with `1 - m * ε > 0`, `0 < μ < 1`, and `0 < P₀`, the high-dim
truncated Gaussian pair `(Tbar_n, Gbar_n)` lies in `IsInGenQuasiEps ε m M ((1 + Δ_n) / 2)` for
all sufficiently large `n`. -/
theorem eventually_isInGenQuasiEps_highDim_truncated {μ P₀ ε m M : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hP₀ : 0 < P₀) (hε : 0 < ε) (hm : 0 < m) (hM : 0 < M)
    (hmε : 0 < 1 - m * ε) :
    ∀ᶠ n : ℕ in atTop,
      let Gbar := isotropicGaussian n (μ * P₀)
      let A := highDimAnnulus n μ P₀
      let Δ := Gbar.real A
      IsInGenQuasiEps ε m M ((1 + Δ) / 2) (truncatedMeasure Gbar A) Gbar A := by
  have hΔ_lim : Tendsto (fun n : ℕ ↦ (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_sphere_hardening_tail_atTop hμ₀ hμ₁ hP₀)
  have hlt1 : (1 + M * ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [mul_pos hM hε])
  filter_upwards [eventually_ge_atTop 1, hΔ_lim.eventually (Ioi_mem_nhds hlt1)] with n hn hgt
  obtain ⟨_, hΔ_lt1⟩ := highDimAnnulus_mass_pos_lt_one hn hμ₀ hμ₁ hP₀
  have hle_hi : (isotropicGaussian n (μ * P₀)).real (highDimAnnulus n μ P₀) ≤ (1 - m * ε)⁻¹ :=
    hΔ_lt1.le.trans ((one_le_inv₀ hmε).mpr (by linarith [mul_pos hm hε]))
  exact isInGenQuasiEps_highDim_truncated hn hμ₀ hμ₁ hP₀ hε hm hM hmε
    (by linarith) (by linarith) ⟨hgt.le, hle_hi⟩

end TruncatedGaussians

end Papers.arxiv_2406_00939
