module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.MainResults
public import Papers.arxiv_2405_19553.PowerTempering

import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Power Tempering for Gaussian Mixtures: Mixture Decomposition and TV Bounds (§3.2.1)

This module formalizes the second half of Section 3.2.1 (`main.tex:788–815`) of Holden Lee &
Matheau Santana-Gijzen (`arXiv:2405.19553v1`), building on
`Papers.arxiv_2405_19553.PowerTempering`:

1. **Power Tempering `Proposition`, Part 3 (`main.tex:740–746, 776–795`)**:
   - `isProbabilityMeasure_powerTemperingCompMeasure`, `powerTempering_eq_mixtureMeasure`,
     `isProbabilityMeasure_powerTemperingMeasure`: exact soft mixture representation
     `π_i = mixtureMeasure (powerTemperingWeight ...) (powerTemperingCompMeasure ..)` with positive
     weights summing to `1`.
   - `powerTempering_weight_ge`, `powerTempering_weight_ge_equal_cov`: sharp weight lower bound
     `(∫ q_k^{β_i} / ∑_j α_j ∫ q_j^{β_i}) * α_min² ≤ w_k^{(i)}` (fixing the subscript typo
     `q(x; μ_k, Σ_j)` → `q(x; μ_j, Σ_j)` in `main.tex:745`, matching the proof at `main.tex:792`),
     specializing to `α_min² ≤ w_k^{(i)}` when all covariances equal a common matrix `S0`.
   - `powerTempering_rn_eq`: Radon–Nikodym integral identity between consecutive power-tempered
     measures.
2. **Total Variation Bounds for Power Tempering (`Corollary`, `main.tex:797–815`)**:
   - `probTvDist_powerTempering_le`: derives `probTvDist μhat_n μ_n ≤ ε` from
     `probTvDist_smcMarginal_le` (`Corollary \ref{t:main}`) on equal-covariance Gaussian mixtures
     under `wStar = α_min²` and `γ = (1 / α_min) * βRatio^{d/2}` (with the exact propagated
     exponents `32 M / (ε² α_min³)` and `128 M^{7/4} / α_min^{37/4} * βRatio^{21 d / 8}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Set Matrix
open TauCeti.Probability (multivariateGaussianPDFReal multivariateGaussianPDF
  multivariateGaussianPDFReal_def multivariateGaussianPDF_def multivariateGaussianPDFReal_pos
  multivariateGaussianPDFReal_nonneg measurable_multivariateGaussianPDFReal
  measurable_multivariateGaussianPDF multivariateGaussian_eq_withDensity)
open scoped ENNReal NNReal BigOperators RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_19553

/-! ### 1. Mixture Decomposition, Weight Lower Bounds, and Radon–Nikodym Identity -/

section PowerTemperingMixture

lemma isProbabilityMeasure_powerTemperingCompMeasure {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j : Fin M, α j = 1)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : Fin M) :
    IsProbabilityMeasure (powerTemperingCompMeasure α m S β k) := by
  have : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ α Finset.univ_nonempty
  rw [powerTemperingCompMeasure_def]
  refine isProbabilityMeasure_tilted (Integrable.of_bound
    (measurable_powerTemperingTilt α m S β).exp.aestronglyMeasurable (1 / α kmin)
    (ae_of_all _ fun x ↦ ?_))
  have htm_pos := temperedMixDensity_pos hα_pos hα_sum m hS β x
  have htd_pos := temperedDensity_pos hα_pos hα_sum m hS β x
  have hsand := temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum (hα_pos kmin)
    (fun j ↦ hkmin j (Finset.mem_univ j)) m S hβ0 hβ1 x
  rw [powerTemperingTilt_def, Real.exp_log (div_pos htd_pos htm_pos),
    Real.norm_of_nonneg (div_pos htd_pos htm_pos).le]
  exact (div_le_iff₀ htm_pos).mpr hsand.2

/-- Exact soft mixture decomposition `powerTemperingMeasure = mixtureMeasure w ν` (`main.tex:740,
776–777, 790`). -/
theorem powerTempering_eq_mixtureMeasure {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j : Fin M, α j = 1)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    powerTemperingMeasure α m S β =
      mixtureMeasure (powerTemperingWeight α m S β) (powerTemperingCompMeasure α m S β) ∧
    (∀ k, 0 < powerTemperingWeight α m S β k) ∧
    ∑ k : Fin M, powerTemperingWeight α m S β k = 1 := by
  have : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ α Finset.univ_nonempty
  let Z := ∫ y, temperedDensity α m S β y ∂volume
  have hZ_pos : 0 < Z := integral_temperedDensity_pos hα_pos hα_sum m hS hβ0 hβ1
  have hpart : ∀ x, ∑ k : Fin M, α k * powerTemperingCompUnnorm α m S β k x =
      temperedDensity α m S β x := fun x ↦ by
    have htm_pos := temperedMixDensity_pos hα_pos hα_sum m hS β x
    calc ∑ k : Fin M, α k * powerTemperingCompUnnorm α m S β k x
        = (temperedDensity α m S β x / temperedMixDensity α m S β x) *
            ∑ k : Fin M, α k * multivariateGaussianPDFReal (m k) (S k) x ^ β := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
            rw [powerTemperingCompUnnorm_def]; ring
      _ = (temperedDensity α m S β x / temperedMixDensity α m S β x) *
            temperedMixDensity α m S β x := by
          rw [← temperedMixDensity_def]
      _ = temperedDensity α m S β x := div_mul_cancel₀ _ htm_pos.ne'
  have hunnorm_eq : ∀ k x, powerTemperingCompUnnorm α m S β k x =
      gaussianPowerNorm d β (S k).det *
        (Real.exp (powerTemperingTilt α m S β x) *
          multivariateGaussianPDFReal (m k) (β⁻¹ • S k) x) := fun k x ↦ by
    rw [powerTemperingCompUnnorm_def, powerTemperingTilt_def]
    rw [Real.exp_log (div_pos (temperedDensity_pos hα_pos hα_sum m hS β x)
        (temperedMixDensity_pos hα_pos hα_sum m hS β x)),
      multivariateGaussianPDFReal_rpow (m k) (hS k) hβ0 x]
    ring
  have hunnorm_int : ∀ k, Integrable (powerTemperingCompUnnorm α m S β k) volume :=
    integrable_powerTemperingCompUnnorm hα_pos hα_sum m hS hβ0 hβ1
  have hunnorm_int_pos : ∀ k, 0 < ∫ x, powerTemperingCompUnnorm α m S β k x ∂volume := fun k ↦ by
    have hlb : ∫ x, multivariateGaussianPDFReal (m k) (S k) x ^ β ∂volume ≤
        ∫ x, powerTemperingCompUnnorm α m S β k x ∂volume := by
      refine integral_mono (integrable_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ0)
        (hunnorm_int k) fun x ↦ ?_
      have htm_pos := temperedMixDensity_pos hα_pos hα_sum m hS β x
      have hsand := temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum (hα_pos kmin)
        (fun j ↦ hkmin j (Finset.mem_univ j)) m S hβ0 hβ1 x
      rw [powerTemperingCompUnnorm_def]
      exact le_mul_of_one_le_left
        (rpow_nonneg (multivariateGaussianPDFReal_nonneg (m k) (S k) x) β)
        ((one_le_div htm_pos).mpr hsand.1)
    rw [integral_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ0] at hlb
    exact (gaussianPowerNorm_pos d hβ0 (hS k).det_pos).trans_le hlb
  have hw_pos : ∀ k, 0 < powerTemperingWeight α m S β k := fun k ↦ by
    rw [powerTemperingWeight_def]
    exact div_pos (mul_pos (hα_pos k) (hunnorm_int_pos k)) hZ_pos
  have hw_sum : ∑ k : Fin M, powerTemperingWeight α m S β k = 1 := by
    simp_rw [powerTemperingWeight_def]
    rw [← Finset.sum_div]
    have hsum_int : ∑ k : Fin M, α k * ∫ x, powerTemperingCompUnnorm α m S β k x ∂volume = Z := by
      calc ∑ k : Fin M, α k * ∫ x, powerTemperingCompUnnorm α m S β k x ∂volume
          = ∑ k : Fin M, ∫ x, α k * powerTemperingCompUnnorm α m S β k x ∂volume :=
            Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
        _ = ∫ x, ∑ k : Fin M, α k * powerTemperingCompUnnorm α m S β k x ∂volume :=
            (integral_finsetSum Finset.univ fun k _ ↦ (hunnorm_int k).const_mul (α k)).symm
        _ = Z := integral_congr_ae (ae_of_all _ hpart)
    rw [hsum_int, div_self hZ_pos.ne']
  have hcomp_wd : ∀ k, powerTemperingCompMeasure α m S β k =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (powerTemperingCompUnnorm α m S β k x /
          ∫ y, powerTemperingCompUnnorm α m S β k y ∂volume) := fun k ↦ by
    have hS' : (β⁻¹ • S k).PosDef := (hS k).smul (inv_pos.mpr hβ0)
    rw [powerTemperingCompMeasure_def, Measure.tilted]
    rw [multivariateGaussian_eq_withDensity hS' (m k),
      ← withDensity_mul _ (measurable_multivariateGaussianPDF (m k) (β⁻¹ • S k))
        (((measurable_powerTemperingTilt α m S β).exp.div_const _).ennreal_ofReal)]
    have hint_exp_eq : ∫ y, Real.exp (powerTemperingTilt α m S β y)
        ∂(volume.withDensity (multivariateGaussianPDF (m k) (β⁻¹ • S k))) =
        (∫ y, powerTemperingCompUnnorm α m S β k y ∂volume) /
          gaussianPowerNorm d β (S k).det := by
      rw [integral_withDensity_eq_integral_toReal_smul
          (measurable_multivariateGaussianPDF (m k) (β⁻¹ • S k))
          (ae_of_all _ fun y ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ y)]
      have hgn_pos := gaussianPowerNorm_pos d hβ0 (hS k).det_pos
      rw [eq_div_iff hgn_pos.ne']
      calc (∫ y, (multivariateGaussianPDF (m k) (β⁻¹ • S k) y).toReal •
              Real.exp (powerTemperingTilt α m S β y) ∂volume) * gaussianPowerNorm d β (S k).det
          = gaussianPowerNorm d β (S k).det *
              ∫ y, Real.exp (powerTemperingTilt α m S β y) *
                multivariateGaussianPDFReal (m k) (β⁻¹ • S k) y ∂volume := by
            rw [mul_comm]; congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only
            rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
        _ = ∫ y, gaussianPowerNorm d β (S k).det *
              (Real.exp (powerTemperingTilt α m S β y) *
                multivariateGaussianPDFReal (m k) (β⁻¹ • S k) y) ∂volume :=
            (integral_const_mul _ _).symm
        _ = ∫ y, powerTemperingCompUnnorm α m S β k y ∂volume :=
            integral_congr_ae (ae_of_all _ fun y ↦ (hunnorm_eq k y).symm)
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [hint_exp_eq, multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg (m k) (β⁻¹ • S k) x)]
    congr 1
    have hgn_ne := (gaussianPowerNorm_pos d hβ0 (hS k).det_pos).ne'
    have hu_ne := (hunnorm_int_pos k).ne'
    rw [hunnorm_eq k x]
    field_simp [hgn_ne, hu_ne]
  refine ⟨?_, hw_pos, hw_sum⟩
  ext s hs
  rw [powerTemperingMeasure_def, withDensity_apply _ hs, mixtureMeasure_apply]
  have hmeas_term : ∀ k : Fin M, Measurable fun x ↦
      ENNReal.ofReal (α k * powerTemperingCompUnnorm α m S β k x / Z) :=
    fun k ↦ ((measurable_const.mul (measurable_powerTemperingCompUnnorm α m S β k)).div_const Z)
      |>.ennreal_ofReal
  have hsum_lint : ∑ k : Fin M,
      ENNReal.ofReal (powerTemperingWeight α m S β k) * powerTemperingCompMeasure α m S β k s =
      ∫⁻ x in s, ∑ k : Fin M, ENNReal.ofReal
        (α k * powerTemperingCompUnnorm α m S β k x / Z) ∂volume := by
    rw [lintegral_finsetSum Finset.univ fun k _ ↦ hmeas_term k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcomp_wd k, withDensity_apply _ hs,
      ← lintegral_const_mul _
        (((measurable_powerTemperingCompUnnorm α m S β k).div_const _).ennreal_ofReal)]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (hw_pos k).le]
    congr 1
    rw [powerTemperingWeight_def]
    have hu_ne := (hunnorm_int_pos k).ne'
    change ((α k * ∫ y, powerTemperingCompUnnorm α m S β k y ∂volume) / Z) *
        (powerTemperingCompUnnorm α m S β k x /
          ∫ y, powerTemperingCompUnnorm α m S β k y ∂volume) =
      α k * powerTemperingCompUnnorm α m S β k x / Z
    field_simp [hu_ne, hZ_pos.ne']
  rw [hsum_lint]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  have hnn_term : ∀ k : Fin M, 0 ≤ α k * powerTemperingCompUnnorm α m S β k x / Z := fun k ↦ by
    rw [powerTemperingCompUnnorm_def]
    exact div_nonneg (mul_nonneg (hα_pos k).le (mul_nonneg
      (div_pos (temperedDensity_pos hα_pos hα_sum m hS β x)
        (temperedMixDensity_pos hα_pos hα_sum m hS β x)).le
      (rpow_nonneg (multivariateGaussianPDFReal_nonneg (m k) (S k) x) β))) hZ_pos.le
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn_term k, ← Finset.sum_div, hpart x,
    powerTemperingPDF_def]

lemma isProbabilityMeasure_powerTemperingMeasure {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j : Fin M, α j = 1)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsProbabilityMeasure (powerTemperingMeasure α m S β) := by
  obtain ⟨heq, hw_pos, hw_sum⟩ := powerTempering_eq_mixtureMeasure hα_pos hα_sum m hS hβ0 hβ1
  have : ∀ k, IsProbabilityMeasure (powerTemperingCompMeasure α m S β k) :=
    isProbabilityMeasure_powerTemperingCompMeasure hα_pos hα_sum m hS hβ0 hβ1
  rw [heq]
  exact isProbabilityMeasure_mixtureMeasure (fun k ↦ (hw_pos k).le) hw_sum _

/-- **Power Tempering Weight Lower Bound (`Proposition`, Part 3, `main.tex:744–746, 788–794`)**:
for `0 < β ≤ 1` and `0 < α_min ≤ α_j`, each soft mixture weight `w_k^{(i)}` satisfies
`(∫ q(x; μ_k, Σ_k)^β dx / ∑_j α_j ∫ q(x; μ_j, Σ_j)^β dx) * α_min^2 ≤ w_k^{(i)}`
(matching the proof at `main.tex:790–792`; `main.tex:745` contains a minor subscript typo
`q(x; μ_k, Σ_j)` in the denominator). -/
theorem powerTempering_weight_ge {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j : Fin M, α j = 1)
    {α_min : ℝ} (hα_min_pos : 0 < α_min) (hα_min : ∀ j, α_min ≤ α j)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : Fin M) :
    ((∫ x, multivariateGaussianPDFReal (m k) (S k) x ^ β ∂volume) /
        ∑ j : Fin M, α j * ∫ x, multivariateGaussianPDFReal (m j) (S j) x ^ β ∂volume) *
      α_min ^ 2 ≤ powerTemperingWeight α m S β k := by
  have : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  have hZ_pos := integral_temperedDensity_pos hα_pos hα_sum m hS hβ0 hβ1
  have hZ_ub : ∫ x, temperedDensity α m S β x ∂volume ≤
      (1 / α_min) *
        ∑ j : Fin M, α j * ∫ x, multivariateGaussianPDFReal (m j) (S j) x ^ β ∂volume := by
    calc ∫ x, temperedDensity α m S β x ∂volume
        ≤ ∫ x, (1 / α_min) * temperedMixDensity α m S β x ∂volume :=
          integral_mono (integrable_temperedDensity hα_pos hα_sum m hS hβ0 hβ1)
            ((integrable_temperedMixDensity α m hS hβ0).const_mul _) fun x ↦
            (temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum hα_min_pos hα_min m S
              hβ0 hβ1 x).2
      _ = (1 / α_min) * ∫ x, temperedMixDensity α m S β x ∂volume := integral_const_mul _ _
      _ = (1 / α_min) *
            ∑ j : Fin M, α j * ∫ x, multivariateGaussianPDFReal (m j) (S j) x ^ β ∂volume := by
          congr 1; simp_rw [temperedMixDensity_def]
          rw [integral_finsetSum Finset.univ fun j _ ↦
            (integrable_multivariateGaussianPDFReal_rpow (m j) (hS j) hβ0).const_mul (α j)]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hnum_lb : ∫ x, multivariateGaussianPDFReal (m k) (S k) x ^ β ∂volume ≤
      ∫ x, powerTemperingCompUnnorm α m S β k x ∂volume := by
    refine integral_mono (integrable_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ0)
      (integrable_powerTemperingCompUnnorm hα_pos hα_sum m hS hβ0 hβ1 k) fun x ↦ ?_
    have htm_pos := temperedMixDensity_pos hα_pos hα_sum m hS β x
    have hsand := temperedMixDensity_le_temperedDensity_and_le hα_pos hα_sum hα_min_pos hα_min
      m S hβ0 hβ1 x
    rw [powerTemperingCompUnnorm_def]
    exact le_mul_of_one_le_left
      (rpow_nonneg (multivariateGaussianPDFReal_nonneg (m k) (S k) x) β)
      ((one_le_div htm_pos).mpr hsand.1)
  have hsum_pos : 0 < ∑ j : Fin M, α j *
      ∫ x, multivariateGaussianPDFReal (m j) (S j) x ^ β ∂volume := by
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    rw [integral_multivariateGaussianPDFReal_rpow (m j) (hS j) hβ0]
    exact mul_pos (hα_pos j) (gaussianPowerNorm_pos d hβ0 (hS j).det_pos)
  have hnum_pos : 0 < ∫ x, multivariateGaussianPDFReal (m k) (S k) x ^ β ∂volume := by
    rw [integral_multivariateGaussianPDFReal_rpow (m k) (hS k) hβ0]
    exact gaussianPowerNorm_pos d hβ0 (hS k).det_pos
  rw [powerTemperingWeight_def]
  calc ((∫ x, multivariateGaussianPDFReal (m k) (S k) x ^ β ∂volume) /
          ∑ j : Fin M, α j * ∫ x, multivariateGaussianPDFReal (m j) (S j) x ^ β ∂volume) *
        α_min ^ 2
      = (α_min * ∫ x, multivariateGaussianPDFReal (m k) (S k) x ^ β ∂volume) /
          ((1 / α_min) *
            ∑ j : Fin M, α j * ∫ x, multivariateGaussianPDFReal (m j) (S j) x ^ β ∂volume) := by
        field_simp [hα_min_pos.ne', hsum_pos.ne']
    _ ≤ (α k * ∫ x, powerTemperingCompUnnorm α m S β k x ∂volume) /
          ((1 / α_min) *
            ∑ j : Fin M, α j * ∫ x, multivariateGaussianPDFReal (m j) (S j) x ^ β ∂volume) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (hα_min k) hnum_lb hnum_pos.le (hα_pos k).le) (by positivity)
    _ ≤ (α k * ∫ x, powerTemperingCompUnnorm α m S β k x ∂volume) /
          ∫ x, temperedDensity α m S β x ∂volume :=
        div_le_div_of_nonneg_left (mul_nonneg (hα_pos k).le (hnum_pos.le.trans hnum_lb))
          hZ_pos hZ_ub

/-- **Equal-Covariance Weight Lower Bound (`Proposition`, Part 3, `main.tex:746, 794`)**:
when all mixture components share a common positive-definite covariance `S0`, every soft mixture
weight satisfies `α_min ^ 2 ≤ w_k^{(i)}`. -/
theorem powerTempering_weight_ge_equal_cov {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j : Fin M, α j = 1)
    {α_min : ℝ} (hα_min_pos : 0 < α_min) (hα_min : ∀ j, α_min ≤ α j)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S0 : Matrix (Fin d) (Fin d) ℝ} (hS0 : S0.PosDef)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : Fin M) :
    α_min ^ 2 ≤ powerTemperingWeight α m (fun _ ↦ S0) β k := by
  have h1 := powerTempering_weight_ge hα_pos hα_sum hα_min_pos hα_min m (fun _ ↦ hS0) hβ0 hβ1 k
  have hint_eq : ∀ j, ∫ x, multivariateGaussianPDFReal (m j) S0 x ^ β ∂volume =
      gaussianPowerNorm d β S0.det :=
    fun j ↦ integral_multivariateGaussianPDFReal_rpow (m j) hS0 hβ0
  simp_rw [hint_eq] at h1
  rwa [← Finset.sum_mul, hα_sum, one_mul,
    div_self (gaussianPowerNorm_pos d hβ0 hS0.det_pos).ne', one_mul] at h1

/-- Radon–Nikodym integral identity between consecutive power-tempered measures:
`∫ (π_curr / π_prev) * h dπ_prev = ∫ h dπ_curr` (`Assumption \ref{a}(2)`). -/
theorem powerTempering_rn_eq {d M : ℕ} {α : Fin M → ℝ}
    (hα_pos : ∀ j, 0 < α j) (hα_sum : ∑ j : Fin M, α j = 1)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ j, (S j).PosDef)
    {β_prev β_curr : ℝ} (hβ_prev0 : 0 < β_prev) (hβ_prev1 : β_prev ≤ 1)
    (hβ_curr0 : 0 < β_curr) (hβ_curr1 : β_curr ≤ 1)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, (powerTemperingPDF α m S β_curr x / powerTemperingPDF α m S β_prev x) * h x
        ∂(powerTemperingMeasure α m S β_prev) =
      ∫ x, h x ∂(powerTemperingMeasure α m S β_curr) := by
  have hpos_prev : ∀ x, 0 < powerTemperingPDF α m S β_prev x := fun x ↦ by
    rw [powerTemperingPDF_def]
    exact div_pos (temperedDensity_pos hα_pos hα_sum m hS β_prev x)
      (integral_temperedDensity_pos hα_pos hα_sum m hS hβ_prev0 hβ_prev1)
  have hpos_curr : ∀ x, 0 < powerTemperingPDF α m S β_curr x := fun x ↦ by
    rw [powerTemperingPDF_def]
    exact div_pos (temperedDensity_pos hα_pos hα_sum m hS β_curr x)
      (integral_temperedDensity_pos hα_pos hα_sum m hS hβ_curr0 hβ_curr1)
  rw [powerTemperingMeasure_def, powerTemperingMeasure_def]
  rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_powerTemperingPDF α m S β_prev).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul
      (measurable_powerTemperingPDF α m S β_curr).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpos_prev x).le, ENNReal.toReal_ofReal (hpos_curr x).le,
    smul_eq_mul, smul_eq_mul]
  have hne := (hpos_prev x).ne'
  field_simp [hne]

end PowerTemperingMixture

/-! ### 2. Total Variation Bounds for Power Tempering (`Corollary`, `main.tex:797–815`) -/

section PowerTemperingTVCorollary

/-- **Total Variation Bounds for Power Tempering (`Corollary`, `main.tex:797–815`)**:
for an equal-covariance `M`-Gaussian mixture `π(x) = ∑_{k=1}^M α_k q(x; μ_k, S0)`
(`α_k ≥ α_min > 0`, `∑ α_k = 1`, `S0 ≻ 0`), temperature schedule `0 < β_0 ≤ ⋯ ≤ β_{steps} = 1`
with consecutive ratio bounded by `βRatio ≥ 1`, and reversible Markov semigroups `S_i`,
`Scomp_{i,k}` satisfying the generator soft decomposition and component LSI with constant `Cstar i`,
choosing `t_i ≥ 2 * C*_i * γ ^ 7` (`γ = (1 / α_min) * βRatio ^ (d / 2)`) and
`N ≥ (steps + 1) * max (32 M βRatio^{d/2} / (ε² α_min³))`
`(128 M^{7/4} βRatio^{21 d / 8} / α_min^{37/4})` yields `probTvDist μhat_n μ_n ≤ ε`. -/
theorem probTvDist_powerTempering_le {d M steps N : ℕ} [NeZero N]
    {α : Fin M → ℝ} (hα_pos : ∀ k, 0 < α k) (hα_sum : ∑ k : Fin M, α k = 1)
    {α_min : ℝ} (hα_min_pos : 0 < α_min) (hα_min : ∀ k, α_min ≤ α k)
    (m : Fin M → EuclideanSpace ℝ (Fin d)) {S0 : Matrix (Fin d) (Fin d) ℝ} (hS0 : S0.PosDef)
    (β : Fin (steps + 1) → ℝ) (hβ_pos : ∀ i, 0 < β i)
    (hβ_mono : ∀ j : Fin steps, β j.castSucc ≤ β j.succ)
    (hβ_last : β ⟨steps, Nat.lt_succ_self steps⟩ = 1)
    {βRatio : ℝ} (hβRatio_ge : 1 ≤ βRatio)
    (hβRatio : ∀ j : Fin steps, β j.succ / β j.castSucc ≤ βRatio)
    (S : (i : Fin (steps + 1)) → ReversibleMarkovSemigroup
      (mixtureMeasure (powerTemperingWeight α m (fun _ ↦ S0) (β i))
        (powerTemperingCompMeasure α m (fun _ ↦ S0) (β i))))
    (Scomp : (i : Fin (steps + 1)) → (k : Fin M) → ReversibleMarkovSemigroup
      (powerTemperingCompMeasure α m (fun _ ↦ S0) (β i) k))
    (hsoft : ∀ (i : Fin (steps + 1)) {g : EuclideanSpace ℝ (Fin d) → ℝ}, (S i).InCore g →
      ∫ x, g x * (S i).L g x ∂(mixtureMeasure (powerTemperingWeight α m (fun _ ↦ S0) (β i))
        (powerTemperingCompMeasure α m (fun _ ↦ S0) (β i))) ≤
        ∑ k : Fin M, powerTemperingWeight α m (fun _ ↦ S0) (β i) k *
          ∫ x, g x * (Scomp i k).L g x ∂(powerTemperingCompMeasure α m (fun _ ↦ S0) (β i) k))
    (hcore : ∀ (i : Fin (steps + 1)) (k : Fin M) {g : EuclideanSpace ℝ (Fin d) → ℝ},
      (S i).InCore g → (Scomp i k).InCore g)
    {Cstar : Fin (steps + 1) → ℝ} (hCstar_pos : ∀ i, 0 < Cstar i)
    (hlsi_gen : ∀ (i : Fin (steps + 1)) (k : Fin M) {g : EuclideanSpace ℝ (Fin d) → ℝ},
      (Scomp i k).InCore g → (∀ x, 0 ≤ g x) →
      (powerTemperingCompMeasure α m (fun _ ↦ S0) (β i) k).entropy (fun x ↦ g x ^ 2) ≤
        2 * Cstar i *
          (-∫ x, g x * (Scomp i k).L g x ∂(powerTemperingCompMeasure α m (fun _ ↦ S0) (β i) k)))
    {ε : ℝ} (hε : 0 < ε)
    (t : Fin (steps + 1) → ℝ)
    (ht : ∀ i, 2 * Cstar i * ((1 / α_min) * βRatio ^ ((d : ℝ) / 2)) ^ 7 ≤ t i)
    (hN_tv : ((steps : ℝ) + 1) *
        (32 * (M : ℝ) * βRatio ^ ((d : ℝ) / 2) / (ε ^ 2 * α_min ^ 3)) ≤ (N : ℝ))
    (hN_stab : ((steps : ℝ) + 1) *
        (128 * (M : ℝ) ^ (7 / 4 : ℝ) * βRatio ^ (21 * (d : ℝ) / 8) /
          α_min ^ (37 / 4 : ℝ)) ≤ (N : ℝ)) :
    let gBar : Fin steps → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
      powerTemperingPDF α m (fun _ ↦ S0) (β j.succ) x /
        powerTemperingPDF α m (fun _ ↦ S0) (β j.castSucc) x
    let P : Fin (steps + 1) → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
      fun i ↦ (S i).P (t i)
    have hmeas_gBar : ∀ j, Measurable (gBar j) := fun j ↦
      (measurable_powerTemperingPDF α m (fun _ ↦ S0) (β j.succ)).div
        (measurable_powerTemperingPDF α m (fun _ ↦ S0) (β j.castSucc))
    have hnn_gBar : ∀ j x, 0 ≤ gBar j x := fun j x ↦ by
      have hmono_fin : Monotone β := Fin.monotone_iff_le_succ.mpr hβ_mono
      dsimp only [gBar]
      rw [powerTemperingPDF_def, powerTemperingPDF_def]
      exact div_nonneg
        (div_pos (temperedDensity_pos hα_pos hα_sum m (fun _ ↦ hS0) (β j.succ) x)
          (integral_temperedDensity_pos hα_pos hα_sum m (fun _ ↦ hS0) (hβ_pos j.succ)
            ((hmono_fin (Fin.le_last j.succ)).trans_eq hβ_last))).le
        (div_pos (temperedDensity_pos hα_pos hα_sum m (fun _ ↦ hS0) (β j.castSucc) x)
          (integral_temperedDensity_pos hα_pos hα_sum m (fun _ ↦ hS0) (hβ_pos j.castSucc)
            ((hmono_fin (Fin.le_last j.castSucc)).trans_eq hβ_last))).le
    have : ∀ i, IsMarkovKernel (P i) := fun i ↦ (S i).isMarkovKernel
      (le_trans (mul_nonneg (mul_nonneg zero_le_two (hCstar_pos i).le)
        (pow_nonneg (by positivity) 7)) (ht i))
    probTvDist
      (smcMarginal (N := N) (powerTemperingMeasure α m (fun _ ↦ S0) (β 0)) P hnn_gBar hmeas_gBar)
      (powerTemperingMeasure α m (fun _ ↦ S0) 1) ≤ ε := by
  dsimp only
  have hmono_fin : Monotone β := Fin.monotone_iff_le_succ.mpr hβ_mono
  have hβ_le_one : ∀ i, β i ≤ 1 := fun i ↦ (hmono_fin (Fin.le_last i)).trans_eq hβ_last
  have hne : Nonempty (Fin M) := nonempty_fin_of_sum_eq_one hα_sum
  have hα_min_le_one : α_min ≤ 1 := (hα_min hne.some).trans (by
    rw [← hα_sum]; exact Finset.single_le_sum (fun j _ ↦ (hα_pos j).le) (Finset.mem_univ hne.some))
  let γ : ℝ := (1 / α_min) * βRatio ^ ((d : ℝ) / 2)
  have hγ_ge_one : 1 ≤ γ := by
    dsimp only [γ]
    have h1 : 1 ≤ 1 / α_min := (one_le_div hα_min_pos).mpr hα_min_le_one
    have h2 : 1 ≤ βRatio ^ ((d : ℝ) / 2) := Real.one_le_rpow hβRatio_ge (by positivity)
    nlinarith
  let gBar : Fin steps → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    powerTemperingPDF α m (fun _ ↦ S0) (β j.succ) x /
      powerTemperingPDF α m (fun _ ↦ S0) (β j.castSucc) x
  have hgBar_le : ∀ j x, gBar j x ≤ γ := fun j x ↦ by
    have h1 := powerTempering_density_ratio_le hα_pos hα_sum hα_min_pos hα_min m (fun _ ↦ hS0)
      hS0.det_pos (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (hβ_pos j.castSucc) (hβ_mono j) (hβ_le_one j.succ) x
    rw [div_self hS0.det_pos.ne', Real.one_rpow, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_pos (hβ_pos j.succ) (hβ_pos j.castSucc)).le
        (hβRatio j) (by positivity)) (by positivity))
  have hgBar_nn : ∀ j x, 0 ≤ gBar j x := fun j x ↦ by
    dsimp only [gBar]
    rw [powerTemperingPDF_def, powerTemperingPDF_def]
    exact div_nonneg
      (div_pos (temperedDensity_pos hα_pos hα_sum m (fun _ ↦ hS0) (β j.succ) x)
        (integral_temperedDensity_pos hα_pos hα_sum m (fun _ ↦ hS0)
          (hβ_pos j.succ) (hβ_le_one j.succ))).le
      (div_pos (temperedDensity_pos hα_pos hα_sum m (fun _ ↦ hS0) (β j.castSucc) x)
        (integral_temperedDensity_pos hα_pos hα_sum m (fun _ ↦ hS0)
          (hβ_pos j.castSucc) (hβ_le_one j.castSucc))).le
  have hgBar_meas : ∀ j, Measurable (gBar j) := fun j ↦
    (measurable_powerTemperingPDF α m (fun _ ↦ S0) (β j.succ)).div
      (measurable_powerTemperingPDF α m (fun _ ↦ S0) (β j.castSucc))
  have hgBar_bm : ∀ j, IsBoundedMeasurable (gBar j) := fun j ↦
    ⟨hgBar_meas j, γ, fun x ↦ by rw [abs_of_nonneg (hgBar_nn j x)]; exact hgBar_le j x⟩
  have hmix_eq : ∀ i, powerTemperingMeasure α m (fun _ ↦ S0) (β i) =
      mixtureMeasure (powerTemperingWeight α m (fun _ ↦ S0) (β i))
        (powerTemperingCompMeasure α m (fun _ ↦ S0) (β i)) :=
    fun i ↦ (powerTempering_eq_mixtureMeasure hα_pos hα_sum m (fun _ ↦ hS0)
      (hβ_pos i) (hβ_le_one i)).1
  let A : SoftMixtureSMCAssumptions (E := EuclideanSpace ℝ (Fin d)) steps :=
    { numComp := fun _ ↦ M
      w := fun i ↦ powerTemperingWeight α m (fun _ ↦ S0) (β i)
      w_pos := fun i ↦ (powerTempering_eq_mixtureMeasure hα_pos hα_sum m (fun _ ↦ hS0)
        (hβ_pos i) (hβ_le_one i)).2.1
      w_sum_one := fun i ↦ (powerTempering_eq_mixtureMeasure hα_pos hα_sum m (fun _ ↦ hS0)
        (hβ_pos i) (hβ_le_one i)).2.2
      ν := fun i ↦ powerTemperingCompMeasure α m (fun _ ↦ S0) (β i)
      ν_prob := fun i ↦ isProbabilityMeasure_powerTemperingCompMeasure hα_pos hα_sum m
        (fun _ ↦ hS0) (hβ_pos i) (hβ_le_one i)
      gBar := gBar
      gBar_bm := hgBar_bm
      gBar_nn := hgBar_nn
      γ := γ
      γ_ge_one := hγ_ge_one
      gBar_le := hgBar_le
      gBar_rn := fun j h _ ↦ by
        rw [← hmix_eq j.castSucc, ← hmix_eq j.succ]
        exact powerTempering_rn_eq hα_pos hα_sum m (fun _ ↦ hS0)
          (hβ_pos j.castSucc) (hβ_le_one j.castSucc) (hβ_pos j.succ) (hβ_le_one j.succ) h
      S := S
      Scomp := Scomp
      core_le := fun i k {_} hg ↦ hcore i k hg
      soft_decomp := fun i {_} hg ↦ hsoft i hg
      Cstar := Cstar
      Cstar_pos := hCstar_pos
      comp_lsi := fun i k {_} hg hgnn ↦ hlsi_gen i k hg hgnn }
  have hN_tv' : ((steps : ℝ) + 1) * (32 * A.γ * (M : ℝ) / (α_min ^ 2 * ε ^ 2)) ≤ (N : ℝ) := by
    have heq : 32 * A.γ * (M : ℝ) / (α_min ^ 2 * ε ^ 2) =
        32 * (M : ℝ) * βRatio ^ ((d : ℝ) / 2) / (ε ^ 2 * α_min ^ 3) := by
      change 32 * ((1 / α_min) * βRatio ^ ((d : ℝ) / 2)) * (M : ℝ) / (α_min ^ 2 * ε ^ 2) = _
      field_simp [hα_min_pos.ne', hε.ne']
    rwa [heq]
  have hN_stab' : ((steps : ℝ) + 1) *
      (128 * A.γ ^ (21 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) / (α_min ^ 2) ^ 2) ≤ (N : ℝ) := by
    have hγ_rpow : A.γ ^ (21 / 4 : ℝ) =
        α_min ^ (-(21 / 4 : ℝ)) * βRatio ^ (21 * (d : ℝ) / 8) := by
      change ((1 / α_min) * βRatio ^ ((d : ℝ) / 2)) ^ (21 / 4 : ℝ) = _
      rw [Real.mul_rpow (by positivity) (by positivity), one_div,
        ← Real.rpow_neg_one α_min, ← Real.rpow_mul hα_min_pos.le,
        ← Real.rpow_mul (by linarith [hβRatio_ge] : 0 ≤ βRatio)]
      congr 2 <;> ring
    have hα_comb : α_min ^ (-(21 / 4 : ℝ)) / (α_min ^ 2) ^ 2 = 1 / α_min ^ (37 / 4 : ℝ) := by
      have h4 : (α_min ^ 2) ^ 2 = α_min ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast α_min 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hα_min_pos.le]
        norm_num
      rw [h4, div_eq_mul_inv, ← Real.rpow_neg hα_min_pos.le, ← Real.rpow_add hα_min_pos]
      have hexp : -(21 / 4 : ℝ) + -(4 : ℝ) = -(37 / 4 : ℝ) := by ring
      rw [hexp, Real.rpow_neg hα_min_pos.le, one_div]
    have heq : 128 * A.γ ^ (21 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) / (α_min ^ 2) ^ 2 =
        128 * (M : ℝ) ^ (7 / 4 : ℝ) * βRatio ^ (21 * (d : ℝ) / 8) / α_min ^ (37 / 4 : ℝ) := by
      rw [hγ_rpow]
      calc 128 * (α_min ^ (-(21 / 4 : ℝ)) * βRatio ^ (21 * (d : ℝ) / 8)) *
            (M : ℝ) ^ (7 / 4 : ℝ) / (α_min ^ 2) ^ 2
          = 128 * (M : ℝ) ^ (7 / 4 : ℝ) * βRatio ^ (21 * (d : ℝ) / 8) *
              (α_min ^ (-(21 / 4 : ℝ)) / (α_min ^ 2) ^ 2) := by ring
        _ = 128 * (M : ℝ) ^ (7 / 4 : ℝ) * βRatio ^ (21 * (d : ℝ) / 8) /
              α_min ^ (37 / 4 : ℝ) := by rw [hα_comb]; ring
    rwa [heq]
  have hmain := probTvDist_smcMarginal_le A (fun _ ↦ le_rfl) (sq_pos_of_pos hα_min_pos) hε
    (fun i k ↦ powerTempering_weight_ge_equal_cov hα_pos hα_sum hα_min_pos hα_min m hS0
      (hβ_pos i) (hβ_le_one i) k)
    t ht hN_tv' hN_stab'
  have hμ0 : A.μ 0 = powerTemperingMeasure α m (fun _ ↦ S0) (β 0) := by
    rw [SoftMixtureSMCAssumptions.μ_def]
    exact (hmix_eq 0).symm
  have hμn : A.μ ⟨steps, Nat.lt_succ_self steps⟩ = powerTemperingMeasure α m (fun _ ↦ S0) 1 := by
    rw [SoftMixtureSMCAssumptions.μ_def]
    dsimp only [A]
    rw [← hmix_eq ⟨steps, Nat.lt_succ_self steps⟩, hβ_last]
  have hP : A.kernelAt t = fun i ↦ (S i).P (t i) := A.kernelAt_def t
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦
    le_trans (mul_nonneg (mul_nonneg zero_le_two (hCstar_pos i).le)
      (pow_nonneg (by positivity) 7)) (ht i)
  have hmkA : ∀ k, IsMarkovKernel (A.kernelAt t k) := A.isMarkovKernel_kernelAt ht_nn
  have hmkS : ∀ i, IsMarkovKernel ((S i).P (t i)) := fun i ↦ (S i).isMarkovKernel (ht_nn i)
  have hmarg : @smcMarginal _ _ steps N _ (A.μ 0) (A.kernelAt t) hmkA gBar
      A.gBar_nn (fun j ↦ (A.gBar_bm j).measurable) =
      @smcMarginal _ _ steps N _ (powerTemperingMeasure α m (fun _ ↦ S0) (β 0))
        (fun i ↦ (S i).P (t i)) hmkS gBar hgBar_nn hgBar_meas :=
    @smcMarginal_congr _ _ steps N _ _ _ hμ0 _ _ hmkA hmkS hP gBar _ _ _ _
  dsimp only at hmain
  rwa [hmarg, hμn] at hmain

end PowerTemperingTVCorollary

end Papers.arxiv_2405_19553
