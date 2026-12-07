module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v2, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08902.AngularAndJacobianLagrangians
public import Papers.arxiv_2405_08902.FreeLagrangians
public import Papers.arxiv_2405_08902.JacobianPullbackLagrangian
public import Papers.arxiv_2405_08902.PointwiseBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Dirichlet Energy Minimization Under and Below the Degree-$j$ Nitsche Bound

This module establishes the global Dirichlet energy lower bounds on
$\mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ from David Kalaj,
*Minimization of Dirichlet energy of $j$-degree mappings between annuli*
(`arXiv:2405.08902v2`, Sections 4.1 and 4.2):

1. **Conformal regime** ($R = r^j$, $c_1 = 0$, Section 4.1(i)):
   $\mathcal{E}[h] \ge 2\pi j (R^2 - 1) = \mathcal{E}[g^\circ]$.
2. **Elastic regime** ($R > r^j$, $c_1 > 0$, Section 4.1(ii)):
   $\mathcal{E}[h] \ge 2\pi c_1 \log r + 4\pi j^2 \int_1^r \frac{G(t)^2}{t}\,dt =
   \mathcal{E}[g^\circ]$.
3. **Non-elastic regime** (`generalNitscheBound j r R` and $R < r^j$, $-j^2 \le c_1 < 0$,
   Section 4.1(iii)):
   $\mathcal{E}[h] \ge 2\pi c_1 \log r + 4\pi j^2 \int_1^r \frac{G(t)^2}{t}\,dt =
   \mathcal{E}[g^\circ]$.
4. **Below the Nitsche bound** (`¬ generalNitscheBound j r R`, $c_1 = -j^2$ on
   $\mathbb{A}(r_\circ / r, r_\circ)$, Section 4.2):
   $\mathcal{E}[h] \ge 4\pi j^2 \int_1^{r_\circ} \frac{G_\circ(t)^2}{t}\,dt -
   2\pi j^2 \log\!\left(\frac{r_\circ}{r}\cdot r_\circ\right) = \mathcal{E}[g^\diamond]$.

## Main declarations

* `Papers.arxiv_2405_08902.planarDirichletEnergy_stationaryHarmonicMap_le_conformal`:
  conformal minimization ($R = r^j$).
* `Papers.arxiv_2405_08902.planarDirichletEnergy_stationaryHarmonicMap_le_elastic`:
  elastic minimization ($r^j < R$).
* `Papers.arxiv_2405_08902.planarDirichletEnergy_stationaryHarmonicMap_le_nonelastic`:
  non-elastic minimization (`generalNitscheBound j r R` and $R < r^j$).
* `Papers.arxiv_2405_08902.planarDirichletEnergy_stationaryHarmonicMap_le_of_generalNitscheBound`:
  unified minimization under `generalNitscheBound j r R`.
* `Papers.arxiv_2405_08902.planarDirichletEnergy_squeezingHarmonicMap_le`,
  `planarDirichletEnergy_unitSqueezingHarmonicMap_le_of_not_generalNitscheBound`
  (minimization below `generalNitscheBound j r R`).
* `Papers.arxiv_2405_08902.not_nonelasticBeta_eq_paper_beta1`: counterexample refuting the
  missing $j^2$ factor in the second expression of `\label{beta1}` (`arXiv:2405.08902v2`, line 457).

## Source correspondence

Corresponds to `arXiv:2405.08902v2` (`DegreeJEnergy.tex`), Sections 4.1–4.3:

* Section 4.1(i) (`conformal case`):
  `Papers.arxiv_2405_08902.planarDirichletEnergy_stationaryHarmonicMap_le_conformal`.
* Section 4.1(ii):
  `Papers.arxiv_2405_08902.planarDirichletEnergy_stationaryHarmonicMap_le_elastic`.
* Section 4.1(iii):
  `Papers.arxiv_2405_08902.planarDirichletEnergy_stationaryHarmonicMap_le_nonelastic`.
* Section 4.2:
  `Papers.arxiv_2405_08902.planarDirichletEnergy_squeezingHarmonicMap_le` and
  `planarDirichletEnergy_unitSqueezingHarmonicMap_le_of_not_generalNitscheBound`.
* Section 4.3: `Papers.arxiv_2405_08902.not_nonelasticBeta_eq_paper_beta1`.

## Formalization Notes

* Section 4.3, `\label{beta1}` (`arXiv:2405.08902v2`, line 457): writes
  $\beta = \sqrt{j^2 s^2 + c_1}/(j s) = \sqrt{G(t)^2 + c_1}/(j G(t))$, omitting the factor $j^2$
  multiplying $G(t)^2$ in the second numerator. Disproved at $(j, r, R, t) = (2, 2, 17/8, 3/2)$ in
  `Papers.arxiv_2405_08902.not_nonelasticBeta_eq_paper_beta1`.
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2405_08902

open Complex

/-! ### 1. Integrability and Free-Lagrangian Integral Evaluations on Annuli -/

section IntegrabilityAndLagrangians

private lemma integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {h : ℂ → ℂ} (hW12 : MemW12Planar (annulusOpens r₁ r₂) h) :
    IntegrableOn (fun z ↦ hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens r₁ r₂) h z))
      (openAnnulus r₁ r₂) volume := by
  have _ := lt_trans hr₁ hr
  obtain ⟨_, Dh, hDh, hDhLp⟩ := hW12
  have hweak_Lp : MemLp (weakFDerivPlanar (annulusOpens r₁ r₂) h) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    hDhLp.ae_eq (weakFDerivPlanar_ae_eq hDh).symm
  have h1 : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z 1) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ 1 : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have hI : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z I) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have h1_int : Integrable (fun z ↦ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z 1‖ ^ 2)
      (volume.restrict (openAnnulus r₁ r₂)) := by
    simpa using h1.integrable_norm_rpow (by norm_num) (by norm_num)
  have hI_int : Integrable (fun z ↦ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z I‖ ^ 2)
      (volume.restrict (openAnnulus r₁ r₂)) := by
    simpa using hI.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [IntegrableOn]
  exact h1_int.add hI_int

private lemma integrableOn_det_weakFDerivPlanar {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {h : ℂ → ℂ} (hW12 : MemW12Planar (annulusOpens r₁ r₂) h) :
    IntegrableOn (fun z ↦ (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det)
      (openAnnulus r₁ r₂) volume := by
  have _ := lt_trans hr₁ hr
  obtain ⟨_, Dh, hDh, hDhLp⟩ := hW12
  have hweak_Lp : MemLp (weakFDerivPlanar (annulusOpens r₁ r₂) h) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    hDhLp.ae_eq (weakFDerivPlanar_ae_eq hDh).symm
  have h1 : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z 1) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ 1 : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have hI : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z I) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  rw [IntegrableOn]
  convert ((reCLM.comp_memLp' h1).integrable_mul (imCLM.comp_memLp' hI)).sub
    ((reCLM.comp_memLp' hI).integrable_mul (imCLM.comp_memLp' h1)) using 1
  ext z
  change LinearMap.det (weakFDerivPlanar (annulusOpens r₁ r₂) h z : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private lemma integrableOn_weakRadialModulusDeriv_div {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {h : ℂ → ℂ} (hW12 : MemW12Planar (annulusOpens r₁ r₂) h) :
    IntegrableOn (fun z ↦ weakRadialModulusDeriv (annulusOpens r₁ r₂) h z / ‖z‖)
      (openAnnulus r₁ r₂) volume := by
  have _ := lt_trans hr₁ hr
  have : IsFiniteMeasure (volume.restrict (openAnnulus r₁ r₂)) :=
    isFiniteMeasure_restrict.2 (isBounded_openAnnulus r₁ r₂).measure_lt_top.ne
  obtain ⟨hh_meas, Dh, hDh, hDhLp⟩ := hW12
  have hweak_Lp : MemLp (weakFDerivPlanar (annulusOpens r₁ r₂) h) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    hDhLp.ae_eq (weakFDerivPlanar_ae_eq hDh).symm
  have h1_lp : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z 1) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ 1 : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have hI_lp : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z I) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have h1_int : Integrable (fun z ↦ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z 1‖)
      (volume.restrict (openAnnulus r₁ r₂)) := h1_lp.norm.integrable one_le_two
  have hI_int : Integrable (fun z ↦ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z I‖)
      (volume.restrict (openAnnulus r₁ r₂)) := hI_lp.norm.integrable one_le_two
  have hmeas : AEStronglyMeasurable
      (fun z ↦ weakRadialModulusDeriv (annulusOpens r₁ r₂) h z / ‖z‖)
      (volume.restrict (openAnnulus r₁ r₂)) := by
    have hrad_meas : AEStronglyMeasurable (weakRadialDeriv (annulusOpens r₁ r₂) h)
        (volume.restrict (openAnnulus r₁ r₂)) := by
      have hu_cont : ContinuousOn (fun z : ℂ ↦ z / (‖z‖ : ℂ)) (openAnnulus r₁ r₂) :=
        continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
          fun z hz ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
            (ne_zero_of_mem_openAnnulus hr₁.le hz))
      exact isBoundedBilinearMap_apply.continuous.aestronglyMeasurable.comp_aemeasurable
        (hweak_Lp.aemeasurable.prodMk
          (hu_cont.aemeasurable (isOpen_openAnnulus r₁ r₂).measurableSet))
    simp only [weakRadialModulusDeriv_def, div_eq_mul_inv]
    exact ((continuous_re.comp_aestronglyMeasurable
      (hh_meas.aestronglyMeasurable.star.mul hrad_meas)).mul
      (continuous_norm.aemeasurable.comp_aemeasurable
        hh_meas.aestronglyMeasurable.aemeasurable).inv.aestronglyMeasurable).mul
      continuous_norm.aemeasurable.inv.aestronglyMeasurable
  rw [IntegrableOn]
  refine Integrable.mono' ((h1_int.add hI_int).const_mul r₁⁻¹) hmeas ?_
  filter_upwards [ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet] with z hz
  have hzn : r₁ < ‖z‖ := (mem_openAnnulus.mp hz).1
  have hrad_le : ‖weakRadialDeriv (annulusOpens r₁ r₂) h z‖ ≤
      ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z 1‖ +
        ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z I‖ := by
    set L := weakFDerivPlanar (annulusOpens r₁ r₂) h z
    set u := z / (‖z‖ : ℂ)
    have hLu : L u = u.re • L 1 + u.im • L I :=
      (L : ℂ →ₗ[ℝ] ℂ).apply_eq_re_smul_one_add_im_smul_I u
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulus hr₁.le hz))]
    have hre_le : |u.re| ≤ 1 := hu_norm ▸ abs_re_le_norm u
    have him_le : |u.im| ≤ 1 := hu_norm ▸ abs_im_le_norm u
    rw [weakRadialDeriv_def]
    change ‖L u‖ ≤ ‖L 1‖ + ‖L I‖
    calc ‖L u‖ = ‖u.re • L 1 + u.im • L I‖ := by rw [hLu]
      _ ≤ ‖u.re • L 1‖ + ‖u.im • L I‖ := norm_add_le _ _
      _ = |u.re| * ‖L 1‖ + |u.im| * ‖L I‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ 1 * ‖L 1‖ + 1 * ‖L I‖ := by gcongr
      _ = ‖L 1‖ + ‖L I‖ := by ring
  rw [Real.norm_eq_abs, abs_div, abs_norm]
  calc |weakRadialModulusDeriv (annulusOpens r₁ r₂) h z| / ‖z‖
      ≤ (‖weakFDerivPlanar (annulusOpens r₁ r₂) h z 1‖ +
          ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z I‖) / ‖z‖ := by
        gcongr
        exact (abs_weakRadialModulusDeriv_le _ _ _).trans hrad_le
    _ ≤ r₁⁻¹ * (‖weakFDerivPlanar (annulusOpens r₁ r₂) h z 1‖ +
          ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z I‖) := by
        rw [div_eq_mul_inv, mul_comm]; gcongr

private lemma integrableOn_im_weakAngularDeriv_div {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂) :
    IntegrableOn (fun z ↦ (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im)
      (openAnnulus r₁ r₂) volume := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨⟨hr₁, hr, hR₁, _⟩, hW12, hmaps, -, -⟩
  have : IsFiniteMeasure (volume.restrict (openAnnulus r₁ r₂)) :=
    isFiniteMeasure_restrict.2 (isBounded_openAnnulus r₁ r₂).measure_lt_top.ne
  obtain ⟨hh_meas, Dh, hDh, hDhLp⟩ := hW12
  have hweak_Lp : MemLp (weakFDerivPlanar (annulusOpens r₁ r₂) h) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    hDhLp.ae_eq (weakFDerivPlanar_ae_eq hDh).symm
  have h1_lp : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z 1) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ 1 : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have hI_lp : MemLp (fun z ↦ weakFDerivPlanar (annulusOpens r₁ r₂) h z I) 2
      (volume.restrict (openAnnulus r₁ r₂)) :=
    (ContinuousLinearMap.apply ℝ ℂ I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ).comp_memLp' hweak_Lp
  have h1_int : Integrable (fun z ↦ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z 1‖)
      (volume.restrict (openAnnulus r₁ r₂)) := h1_lp.norm.integrable one_le_two
  have hI_int : Integrable (fun z ↦ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z I‖)
      (volume.restrict (openAnnulus r₁ r₂)) := hI_lp.norm.integrable one_le_two
  have hang_meas : AEStronglyMeasurable (weakAngularDeriv (annulusOpens r₁ r₂) h)
      (volume.restrict (openAnnulus r₁ r₂)) := by
    have hu_cont : ContinuousOn (fun z : ℂ ↦ I * (z / (‖z‖ : ℂ))) (openAnnulus r₁ r₂) :=
      continuousOn_const.mul (continuousOn_id.div
        (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun z hz ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
          (ne_zero_of_mem_openAnnulus hr₁.le hz)))
    exact isBoundedBilinearMap_apply.continuous.aestronglyMeasurable.comp_aemeasurable
      (hweak_Lp.aemeasurable.prodMk
        (hu_cont.aemeasurable (isOpen_openAnnulus r₁ r₂).measurableSet))
  have hmeas : AEStronglyMeasurable
      (fun z ↦ (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im)
      (volume.restrict (openAnnulus r₁ r₂)) := by
    simp only [div_eq_mul_inv]
    exact continuous_im.comp_aestronglyMeasurable
      (hang_meas.mul (measurable_inv.comp_aemeasurable hh_meas.aemeasurable).aestronglyMeasurable)
  rw [IntegrableOn]
  refine Integrable.mono' ((h1_int.add hI_int).const_mul R₁⁻¹) hmeas ?_
  filter_upwards [hmaps, ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet] with z hzm hz
  have hR₁_le : R₁ ≤ ‖h z‖ := (mem_closedAnnulus.mp hzm).1
  have hang_le : ‖weakAngularDeriv (annulusOpens r₁ r₂) h z‖ ≤
      ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z 1‖ +
        ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z I‖ := by
    set L := weakFDerivPlanar (annulusOpens r₁ r₂) h z
    set v := I * (z / (‖z‖ : ℂ))
    have hLv : L v = v.re • L 1 + v.im • L I :=
      (L : ℂ →ₗ[ℝ] ℂ).apply_eq_re_smul_one_add_im_smul_I v
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_mul, norm_I, one_mul, norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulus hr₁.le hz))]
    have hre_le : |v.re| ≤ 1 := hv_norm ▸ abs_re_le_norm v
    have him_le : |v.im| ≤ 1 := hv_norm ▸ abs_im_le_norm v
    rw [weakAngularDeriv_def]
    change ‖L v‖ ≤ ‖L 1‖ + ‖L I‖
    calc ‖L v‖ = ‖v.re • L 1 + v.im • L I‖ := by rw [hLv]
      _ ≤ ‖v.re • L 1‖ + ‖v.im • L I‖ := norm_add_le _ _
      _ = |v.re| * ‖L 1‖ + |v.im| * ‖L I‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ 1 * ‖L 1‖ + 1 * ‖L I‖ := by gcongr
      _ = ‖L 1‖ + ‖L I‖ := by ring
  rw [Real.norm_eq_abs]
  calc |(weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im|
      ≤ ‖weakAngularDeriv (annulusOpens r₁ r₂) h z / h z‖ := abs_im_le_norm _
    _ = ‖weakAngularDeriv (annulusOpens r₁ r₂) h z‖ / ‖h z‖ := norm_div _ _
    _ ≤ R₁⁻¹ * (‖weakFDerivPlanar (annulusOpens r₁ r₂) h z 1‖ +
          ‖weakFDerivPlanar (annulusOpens r₁ r₂) h z I‖) := by
        rw [div_eq_mul_inv, mul_comm]; gcongr

private lemma integral_inv_eq_log_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    ∫ t in a..b, t⁻¹ = Real.log (b / a) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ Real.hasDerivAt_log (lt_of_lt_of_le ha (mem_Icc.mp (uIcc_of_le hab ▸ hx)).1).ne')
    ((continuousOn_id.inv₀ fun x hx ↦
      (lt_of_lt_of_le ha (mem_Icc.mp (uIcc_of_le hab ▸ hx)).1).ne').intervalIntegrable)
  rw [h, Real.log_div hb.ne' ha.ne']

private lemma integral_id_eq_half_sub_sq (a b : ℝ) :
    ∫ s in a..b, s = (b ^ 2 - a ^ 2) / 2 := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    convert ((hasDerivAt_pow 2 x).div_const 2) using 1
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuousOn_id : ContinuousOn (fun x : ℝ ↦ x) _).intervalIntegrable]
  ring

private lemma integrableOn_comp_norm_of_continuousOn {r₁ r₂ R₁ R₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hR : R₁ ≤ R₂) {h : ℂ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (openAnnulus r₁ r₂)))
    (hmaps : ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂), h z ∈ closedAnnulus R₁ R₂)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc R₁ R₂)) :
    AEStronglyMeasurable (fun z ↦ F ‖h z‖) (volume.restrict (openAnnulus r₁ r₂)) ∧
      ∃ M : ℝ, ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂), ‖F ‖h z‖‖ ≤ M := by
  have _ := lt_trans hr₁ hr
  let F_ext : ℝ → ℝ := fun s ↦ F (projIcc R₁ R₂ hR s)
  have hF_cont : Continuous F_ext :=
    hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (projIcc R₁ R₂ hR s).2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  refine ⟨(hF_cont.aestronglyMeasurable.comp_aemeasurable hh_meas.norm.aemeasurable).congr ?_,
    M, ?_⟩
  · filter_upwards [hmaps] with z hzm
    dsimp [F_ext]
    rw [projIcc_of_mem hR (mem_closedAnnulus.mp hzm)]
  · filter_upwards [hmaps] with z hzm
    exact hM ‖h z‖ (mem_closedAnnulus.mp hzm)

private lemma integrableOn_radial_comp_norm_of_continuousOn {r₁ r₂ : ℝ}
    (hr : r₁ < r₂) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc r₁ r₂)) :
    IntegrableOn (fun z : ℂ ↦ F ‖z‖) (openAnnulus r₁ r₂) volume := by
  have : IsFiniteMeasure (volume.restrict (openAnnulus r₁ r₂)) :=
    isFiniteMeasure_restrict.2 (isBounded_openAnnulus r₁ r₂).measure_lt_top.ne
  let F_ext : ℝ → ℝ := fun t ↦ F (projIcc r₁ r₂ hr.le t)
  have hF_cont : Continuous F_ext :=
    hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc r₁ r₂ hr.le t).2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have haes : AEStronglyMeasurable (fun z : ℂ ↦ F ‖z‖) (volume.restrict (openAnnulus r₁ r₂)) := by
    refine (hF_cont.comp continuous_norm).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet] with z hz
    dsimp [F_ext]
    rw [projIcc_of_mem hr.le ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩]
  have hbnd : ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂), ‖F ‖z‖‖ ≤ M := by
    filter_upwards [ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet] with z hz
    exact hM ‖z‖ ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩
  exact (memLp_top_of_bound haes M hbnd).integrable le_top

private lemma integral_sqrt_stationaryConst_eq {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    (∫ s in (1 : ℝ)..R, √((j : ℝ) ^ 2 * s ^ 2 + stationaryConst j r R)) =
      stationaryConst j r R * Real.log r +
        (j : ℝ) ^ 2 * ∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t := by
  set c₁ := stationaryConst j r R
  have hG_cont : ContinuousOn (stationaryRadialProfile j r R) (Icc 1 r) :=
    continuousOn_stationaryRadialProfile.mono fun t ht ↦ zero_lt_one.trans_le ht.1
  have hG_deriv : ∀ t ∈ Ioo 1 r,
      HasDerivAt (stationaryRadialProfile j r R) (deriv (stationaryRadialProfile j r R) t) t :=
    fun t ht ↦
      (hasDerivAt_stationaryRadialProfile (zero_lt_one.trans ht.1)).differentiableAt.hasDerivAt
  have hG_nn : ∀ t ∈ Ioo 1 r, 0 ≤ deriv (stationaryRadialProfile j r R) t := fun t ht ↦ by
    rw [(hasDerivAt_stationaryRadialProfile (zero_lt_one.trans ht.1)).deriv]
    exact hasDerivAt_stationaryRadialProfile_nonneg hj hr hR hnb ht.1.le
  let g : ℝ → ℝ := fun s ↦ √((j : ℝ) ^ 2 * s ^ 2 + c₁)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := stationaryRadialProfile j r R) (f' := deriv (stationaryRadialProfile j r R)) (g := g)
    (by rw [uIcc_of_le hr.le]; exact hG_cont)
    (by rw [min_eq_left hr.le, max_eq_right hr.le]; exact hG_deriv)
    (by rw [min_eq_left hr.le, max_eq_right hr.le]; exact hG_nn)
  rw [stationaryRadialProfile_one hj hr, stationaryRadialProfile_self hj hr] at hsub
  have hcongr : (∫ t in (1 : ℝ)..r,
        (g ∘ stationaryRadialProfile j r R) t * deriv (stationaryRadialProfile j r R) t) =
      ∫ t in (1 : ℝ)..r,
        ((j : ℝ) ^ 2 * (stationaryRadialProfile j r R t ^ 2 / t) + c₁ * t⁻¹) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hr.le] at ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have hrad_nn : 0 ≤ (j : ℝ) ^ 2 * stationaryRadialProfile j r R t ^ 2 + c₁ := by
      have hsq := deriv_stationaryRadialProfile_sq (R := R) hj hr ht0
      have h_eq : ((j : ℝ) ^ 2 * stationaryRadialProfile j r R t ^ 2 + c₁) =
          (deriv (stationaryRadialProfile j r R) t * t) ^ 2 := by
        dsimp only [c₁]
        rw [mul_pow, hsq]; field_simp [ht0.ne']
      rw [h_eq]; exact sq_nonneg _
    dsimp only [g, Function.comp_apply]
    rw [deriv_stationaryRadialProfile_eq_sqrt hj hr hR hnb ht.1, mul_div_assoc',
      Real.mul_self_sqrt hrad_nn]
    field_simp [ht0.ne']
  have hG_int : IntervalIntegrable
      (fun t ↦ stationaryRadialProfile j r R t ^ 2 / t) volume 1 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr.le]
    exact (hG_cont.pow 2).div continuousOn_id fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr.le]
    exact continuousOn_id.inv₀ fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
  rw [← hsub, hcongr, intervalIntegral.integral_add (hG_int.const_mul _) (hinv_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_eq_log_div_min zero_lt_one (zero_lt_one.trans hr) hr.le, div_one]
  ring

end IntegrabilityAndLagrangians

/-! ### 2. Section 4.1: Minimization Under the Degree-$j$ Nitsche Bound -/

section UnderNitscheBound

private lemma planarDirichletEnergy_openAnnulus_eq {r₁ r₂ : ℝ} (h : ℂ → ℂ) :
    planarDirichletEnergy (openAnnulus r₁ r₂) h =
      ∫ z in openAnnulus r₁ r₂,
        hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens r₁ r₂) h z) := by
  have hO : (⟨interior (openAnnulus r₁ r₂), isOpen_interior⟩ : Opens ℂ) = annulusOpens r₁ r₂ :=
    Opens.ext (isOpen_openAnnulus r₁ r₂).interior_eq
  rw [planarDirichletEnergy_def, hO]
  rfl

/-- **Section 4.1(i) (Conformal case, $R = r^j$, $c_1 = 0$)**: for $0 < j$, $1 < r$, and
$R = r^j$, every mapping $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ satisfies
$\mathcal{E}[g^\circ] \le \mathcal{E}[h]$. -/
theorem planarDirichletEnergy_stationaryHarmonicMap_le_conformal {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR_eq : R = r ^ j) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R) :
    planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) ≤
      planarDirichletEnergy (openAnnulus 1 r) h := by
  have hR : 1 < R := hR_eq ▸ one_lt_pow₀ hr hj.ne'
  have hnb : generalNitscheBound j r R := by
    rw [generalNitscheBound_iff, hR_eq, zpow_neg, zpow_natCast, mul_comm 2 j, pow_mul]
    have hrj_gt : 1 < r ^ j := one_lt_pow₀ hr hj.ne'
    have hrj_pos : 0 < r ^ j := zero_lt_one.trans hrj_gt
    have hsq : 0 ≤ (r ^ j - 1) ^ 2 := sq_nonneg _
    have hinv : (r ^ j)⁻¹ * (r ^ j) ^ 2 = r ^ j := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hrj_pos.ne', one_mul]
    have hinv_le : (r ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrj_gt.le
    nlinarith
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, _, _, _⟩
  have hdet_int := integrableOn_det_weakFDerivPlanar zero_lt_one hr hW12
  have hhs_int := integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar zero_lt_one hr hW12
  have hle_int : (∫ z in openAnnulus 1 r,
      2 * (weakFDerivPlanar (annulusOpens 1 r) h z).det) ≤
      ∫ z in openAnnulus 1 r,
        hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens 1 r) h z) :=
    integral_mono (hdet_int.const_mul 2) hhs_int fun _ ↦
      two_mul_det_le_hilbertSchmidtNormSq _
  have hjac := integral_jacobian_pullback_openAnnulus hh (N := fun _ ↦ (1 : ℝ)) continuousOn_const
  simp only [one_mul, mul_one, one_pow, Int.cast_natCast, integral_id_eq_half_sub_sq] at hjac
  have hE_h := planarDirichletEnergy_openAnnulus_eq (r₁ := 1) (r₂ := r) h
  have hc1_zero : stationaryConst j r R = 0 :=
    (stationaryConst_eq_zero_iff hj hr).mpr (Or.inl hR_eq)
  have hE_st := planarDirichletEnergy_stationaryHarmonicMap hj hr hR
  have hG_int : (∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t) =
      (R ^ 2 - 1) / (2 * (j : ℝ)) := by
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have hder : ∀ t ∈ uIcc (1 : ℝ) r,
        HasDerivAt (fun s : ℝ ↦ s ^ (2 * j) / (2 * (j : ℝ))) (t ^ (2 * j) / t) t := by
      intro t ht
      rw [uIcc_of_le hr.le] at ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
      convert ((hasDerivAt_pow (2 * j) t).div_const (2 * (j : ℝ))) using 1
      cases j with
      | zero => omega
      | succ n =>
        have hpow : t ^ (2 * (n + 1)) = t ^ (2 * (n + 1) - 1) * t := by
          rw [← pow_succ]
          congr 1
        push_cast
        rw [hpow]
        field_simp [ht0]
    have hcongr : ∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t =
        ∫ t in (1 : ℝ)..r, t ^ (2 * j) / t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hr.le] at ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have hst : stationaryHarmonicMap j r R (t : ℂ) = (t : ℂ) ^ j := by
        rw [hR_eq]; exact stationaryHarmonicMap_conformal hj hr (t : ℂ)
      have hpol := stationaryHarmonicMap_eq_radialDegreeJMap j r R (ofReal_ne_zero.mpr ht0.ne')
      have hnorm_st : ‖stationaryHarmonicMap j r R (t : ℂ)‖ = stationaryRadialProfile j r R t := by
        have hG_nn : 0 ≤ stationaryRadialProfile j r R t :=
          (zero_lt_one.trans_le ((stationaryRadialProfile_bijOn_Icc hj hr hR hnb).mapsTo ht).1).le
        have hG_nn' : 0 ≤ stationaryRadialProfile j r R ‖(t : ℂ)‖ := by
          rwa [norm_real, Real.norm_of_nonneg ht0.le]
        rw [hpol, norm_radialDegreeJMap_of_nonneg j (ofReal_ne_zero.mpr ht0.ne') hG_nn',
          norm_real, Real.norm_of_nonneg ht0.le]
      rw [← hnorm_st, hst, norm_pow, norm_real, Real.norm_of_nonneg ht0.le, ← pow_mul,
        mul_comm j 2]
    have hint_cont : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * j) / t) volume 1 r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr.le]
      exact (continuousOn_pow (2 * j)).div continuousOn_id fun t ht ↦
        (zero_lt_one.trans_le ht.1).ne'
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_cont, one_pow, hR_eq,
      ← pow_mul, mul_comm j 2]
    ring
  rw [hE_st, hc1_zero, hG_int, hE_h]
  rw [integral_const_mul] at hle_int
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hval : 2 * (2 * Real.pi * (j : ℝ) * ((R ^ 2 - 1) / 2)) =
      4 * Real.pi * (j : ℝ) ^ 2 * ((R ^ 2 - 1) / (2 * (j : ℝ))) +
        2 * Real.pi * 0 * Real.log r := by
    field_simp [hj_ne]; ring
  linarith

/-- Integrability and integral evaluation of the elastic sub-gradient Lagrangian on
`openAnnulus 1 r` when $r^j < R$. -/
theorem integrableOn_and_integral_elastic_subgradient {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hel : r ^ j < R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R) :
    IntegrableOn (fun z ↦
        elasticGamma j (stationaryConst j r R) ‖h z‖ *
            (weakRadialModulusDeriv (annulusOpens 1 r) h z / ‖z‖) +
          2 * elasticAlpha j (stationaryConst j r R) ‖h z‖ *
            (weakFDerivPlanar (annulusOpens 1 r) h z).det +
          elasticDelta (stationaryConst j r R) ‖z‖)
      (openAnnulus 1 r) volume ∧
    (∫ z in openAnnulus 1 r,
        (elasticGamma j (stationaryConst j r R) ‖h z‖ *
            (weakRadialModulusDeriv (annulusOpens 1 r) h z / ‖z‖) +
          2 * elasticAlpha j (stationaryConst j r R) ‖h z‖ *
            (weakFDerivPlanar (annulusOpens 1 r) h z).det +
          elasticDelta (stationaryConst j r R) ‖z‖)) =
      planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) := by
  set c₁ := stationaryConst j r R
  have hc₁ : 0 < c₁ := (stationaryConst_pos_iff hj hr hR).mpr hel
  have hnb : generalNitscheBound j r R := by
    rw [generalNitscheBound_iff, zpow_neg, zpow_natCast, mul_comm 2 j, pow_mul]
    have hrj_gt : 1 < r ^ j := one_lt_pow₀ hr hj.ne'
    have hrj_pos : 0 < r ^ j := zero_lt_one.trans hrj_gt
    have hinv : (r ^ j)⁻¹ * (r ^ j) ^ 2 = r ^ j := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hrj_pos.ne', one_mul]
    have hinv_le : (r ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrj_gt.le
    nlinarith
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, hmaps, -, -⟩
  have hγ_cont : ContinuousOn (elasticGamma j c₁) (Icc 1 R) := by
    refine continuousOn_const.div (ContinuousOn.sqrt ?_)
      fun s _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (continuousOn_const.mul (continuousOn_pow 2)).add continuousOn_const
  have hα_cont : ContinuousOn (fun s ↦ 2 * elasticAlpha j c₁ s) (Icc 1 R) := by
    refine continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).div
      (ContinuousOn.sqrt ?_) fun s _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_pow 2))
  have hδ_cont : ContinuousOn (elasticDelta c₁) (Icc 1 r) :=
    continuousOn_const.div (continuousOn_pow 2)
      fun t ht ↦ pow_ne_zero 2 (zero_lt_one.trans_le ht.1).ne'
  obtain ⟨hγ_meas, _, hγ_bnd⟩ := integrableOn_comp_norm_of_continuousOn
    zero_lt_one hr hR.le hW12.1.aestronglyMeasurable hmaps hγ_cont
  obtain ⟨hα_meas, _, hα_bnd⟩ := integrableOn_comp_norm_of_continuousOn
    zero_lt_one hr hR.le hW12.1.aestronglyMeasurable hmaps hα_cont
  have hδ_int := integrableOn_radial_comp_norm_of_continuousOn hr hδ_cont
  have hterm1_int : IntegrableOn (fun z ↦
      elasticGamma j c₁ ‖h z‖ * (weakRadialModulusDeriv (annulusOpens 1 r) h z / ‖z‖))
      (openAnnulus 1 r) volume :=
    (integrableOn_weakRadialModulusDeriv_div zero_lt_one hr hW12).bdd_mul hγ_meas hγ_bnd
  have hterm2_int : IntegrableOn (fun z ↦
      2 * elasticAlpha j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens 1 r) h z).det)
      (openAnnulus 1 r) volume :=
    (integrableOn_det_weakFDerivPlanar zero_lt_one hr hW12).bdd_mul hα_meas hα_bnd
  refine ⟨(hterm1_int.add hterm2_int).add hδ_int, ?_⟩
  have hint123 := integral_add (hterm1_int.add hterm2_int) hδ_int
  have hint12 := integral_add hterm1_int hterm2_int
  have h1 := integral_radial_freeLagrangian_openAnnulus hh hγ_cont
  have h2 := integral_jacobian_pullback_openAnnulus hh hα_cont
  have h3 := integral_radial_density_openAnnulus zero_le_one hr hδ_cont
  have h1_eval : (2 * Real.pi * ∫ s in (1 : ℝ)..R, elasticGamma j c₁ s) =
      4 * Real.pi * c₁ * Real.log r := by
    have hcongr : (∫ s in (1 : ℝ)..R, elasticGamma j c₁ s) =
        (2 * c₁) * ∫ s in (1 : ℝ)..R, 1 / √((j : ℝ) ^ 2 * s ^ 2 + c₁) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [elasticGamma_def]; ring
    have hlog := integral_inv_sqrt_stationaryConst_eq_log hj hr hR hnb (right_mem_Icc.mpr hr.le)
    rw [stationaryRadialProfile_self hj hr] at hlog
    rw [hcongr, hlog]; ring
  have h2_eval : (2 * Real.pi * (j : ℝ) * ∫ s in (1 : ℝ)..R, s * (2 * elasticAlpha j c₁ s)) =
      4 * Real.pi * (j : ℝ) ^ 2 *
        ∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t := by
    have hcongr : (∫ s in (1 : ℝ)..R, s * (2 * elasticAlpha j c₁ s)) =
        (2 * (j : ℝ)) * ∫ s in (1 : ℝ)..R,
          s ^ 2 *
            (deriv (stationaryInverseProfile j r R) s / stationaryInverseProfile j r R s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ R := by
        change volume {s : ℝ | ¬ s ≠ R} = 0
        simp only [not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
      rw [uIoc_of_le hR.le]
      filter_upwards [hne] with s hs_ne hs_mem
      have hs_ioo : s ∈ Ioo 1 R := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
      rw [deriv_stationaryInverseProfile_div hj hr hR hnb hs_ioo, elasticAlpha_def]
      dsimp only [c₁]
      ring_nf
    rw [hcongr, integral_sq_mul_deriv_stationaryInverseProfile_div hj hr hR hnb]; ring
  have h3_eval : (2 * Real.pi * ∫ t in (1 : ℝ)..r, t * elasticDelta c₁ t) =
      -2 * Real.pi * c₁ * Real.log r := by
    have hcongr : (∫ t in (1 : ℝ)..r, t * elasticDelta c₁ t) =
        (-c₁) * ∫ t in (1 : ℝ)..r, t⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hr.le] at ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
      rw [elasticDelta_def]; field_simp [ht0]
    rw [hcongr, integral_inv_eq_log_div_min zero_lt_one (zero_lt_one.trans hr) hr.le, div_one]; ring
  have hE_st := planarDirichletEnergy_stationaryHarmonicMap hj hr hR
  calc (∫ z in openAnnulus 1 r,
      (elasticGamma j c₁ ‖h z‖ * (weakRadialModulusDeriv (annulusOpens 1 r) h z / ‖z‖) +
          2 * elasticAlpha j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens 1 r) h z).det +
        elasticDelta c₁ ‖z‖))
      = (∫ z in openAnnulus 1 r,
          (elasticGamma j c₁ ‖h z‖ * (weakRadialModulusDeriv (annulusOpens 1 r) h z / ‖z‖) +
            2 * elasticAlpha j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens 1 r) h z).det)) +
          ∫ z in openAnnulus 1 r, elasticDelta c₁ ‖z‖ := hint123
    _ = (∫ z in openAnnulus 1 r,
          elasticGamma j c₁ ‖h z‖ * (weakRadialModulusDeriv (annulusOpens 1 r) h z / ‖z‖)) +
        (∫ z in openAnnulus 1 r,
          2 * elasticAlpha j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens 1 r) h z).det) +
        ∫ z in openAnnulus 1 r, elasticDelta c₁ ‖z‖ := by rw [hint12]
    _ = planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) := by
        simp only [Int.cast_natCast] at h2
        dsimp only [c₁] at h1 h2 h3 h1_eval h2_eval h3_eval hE_st ⊢
        linarith

/-- **Section 4.1(ii) (Elastic case, $R > r^j$, $c_1 > 0$)**: for $0 < j$, $1 < r$, $1 < R$
with $r^j < R$, every mapping $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ satisfies
$\mathcal{E}[g^\circ] \le \mathcal{E}[h]$. -/
theorem planarDirichletEnergy_stationaryHarmonicMap_le_elastic {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hel : r ^ j < R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R) :
    planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) ≤
      planarDirichletEnergy (openAnnulus 1 r) h := by
  set c₁ := stationaryConst j r R
  have hc₁ : 0 < c₁ := (stationaryConst_pos_iff hj hr hR).mpr hel
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, hmaps, -, -⟩
  obtain ⟨hsub_int, hsub_eq⟩ := integrableOn_and_integral_elastic_subgradient hj hr hR hel hh
  have hhs_int := integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar zero_lt_one hr hW12
  have hae : ∀ᵐ z ∂volume.restrict (openAnnulus 1 r),
      elasticGamma j c₁ ‖h z‖ * (weakRadialModulusDeriv (annulusOpens 1 r) h z / ‖z‖) +
        2 * elasticAlpha j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens 1 r) h z).det +
        elasticDelta c₁ ‖z‖ ≤
      hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens 1 r) h z) := by
    filter_upwards [hmaps, ae_restrict_mem (isOpen_openAnnulus 1 r).measurableSet] with z hzm hz
    have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
    have hhz : h z ≠ 0 := norm_ne_zero_iff.mp (by linarith [(mem_closedAnnulus.mp hzm).1])
    rw [weakRadialModulusDeriv_def, weakRadialDeriv_def]
    exact elastic_subgradient_le_hilbertSchmidtNormSq hj hc₁ hzn hu hhz _
  have hE_h := planarDirichletEnergy_openAnnulus_eq (r₁ := 1) (r₂ := r) h
  rw [← hsub_eq, hE_h]
  exact integral_mono_ae hsub_int hhs_int hae

/-- Integrability and integral evaluation of the non-elastic sub-gradient Lagrangian on
`openAnnulus r₁ r₂`. -/
theorem integrableOn_and_integral_nonelastic_subgradient {j : ℕ} {r₁ r₂ r₀ R : ℝ}
    (hj : 0 < j) (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hr₀ : 1 < r₀) (hR : 1 < R)
    (hnb₀ : generalNitscheBound j r₀ R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) r₁ r₂ 1 R) :
    IntegrableOn (fun z ↦
        nonelasticNu j (stationaryConst j r₀ R) ‖z‖ *
            (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im +
          2 * nonelasticBeta j (stationaryConst j r₀ R) ‖h z‖ *
            (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det +
          nonelasticMu (stationaryConst j r₀ R) ‖z‖)
      (openAnnulus r₁ r₂) volume ∧
    (∫ z in openAnnulus r₁ r₂,
        (nonelasticNu j (stationaryConst j r₀ R) ‖z‖ *
            (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im +
          2 * nonelasticBeta j (stationaryConst j r₀ R) ‖h z‖ *
            (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det +
          nonelasticMu (stationaryConst j r₀ R) ‖z‖)) =
      4 * Real.pi * (j : ℝ) ^ 2 *
          (∫ t in (1 : ℝ)..r₀, stationaryRadialProfile j r₀ R t ^ 2 / t) +
        4 * Real.pi * stationaryConst j r₀ R * Real.log r₀ -
        2 * Real.pi * stationaryConst j r₀ R * Real.log (r₂ / r₁) := by
  set c₁ := stationaryConst j r₀ R
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, hmaps, -, -⟩
  have hν_cont : ContinuousOn (nonelasticNu j c₁) (Icc r₁ r₂) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun t ht ↦ mul_ne_zero (Nat.cast_pos.mpr hj).ne' (lt_of_lt_of_le hr₁ ht.1).ne'
  have hβ_cont : ContinuousOn (fun s ↦ 2 * nonelasticBeta j c₁ s) (Icc 1 R) := by
    refine continuousOn_const.mul ((ContinuousOn.sqrt ?_).div
      (continuousOn_const.mul continuousOn_id)
      fun s hs ↦ mul_ne_zero (Nat.cast_pos.mpr hj).ne' (zero_lt_one.trans_le hs.1).ne')
    exact (continuousOn_const.mul (continuousOn_pow 2)).add continuousOn_const
  have hμ_cont : ContinuousOn (nonelasticMu c₁) (Icc r₁ r₂) :=
    continuousOn_const.div (continuousOn_pow 2)
      fun t ht ↦ pow_ne_zero 2 (lt_of_lt_of_le hr₁ ht.1).ne'
  have hν_int := integrableOn_radial_comp_norm_of_continuousOn hr hν_cont
  obtain ⟨M_ν, hM_ν⟩ := isCompact_Icc.exists_bound_of_continuousOn hν_cont
  have hν_bnd : ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂), ‖nonelasticNu j c₁ ‖z‖‖ ≤ M_ν := by
    filter_upwards [ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet] with z hz
    exact hM_ν ‖z‖ ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩
  obtain ⟨hβ_meas, _, hβ_bnd⟩ := integrableOn_comp_norm_of_continuousOn
    hr₁ hr hR.le hW12.1.aestronglyMeasurable hmaps hβ_cont
  have hμ_int := integrableOn_radial_comp_norm_of_continuousOn hr hμ_cont
  have hterm1_int : IntegrableOn (fun z ↦
      nonelasticNu j c₁ ‖z‖ * (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im)
      (openAnnulus r₁ r₂) volume :=
    (integrableOn_im_weakAngularDeriv_div hh).bdd_mul hν_int.aestronglyMeasurable hν_bnd
  have hterm2_int : IntegrableOn (fun z ↦
      2 * nonelasticBeta j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det)
      (openAnnulus r₁ r₂) volume :=
    (integrableOn_det_weakFDerivPlanar hr₁ hr hW12).bdd_mul hβ_meas hβ_bnd
  refine ⟨(hterm1_int.add hterm2_int).add hμ_int, ?_⟩
  have hint123 := integral_add (hterm1_int.add hterm2_int) hμ_int
  have hint12 := integral_add hterm1_int hterm2_int
  have h1 := integral_angular_freeLagrangian_openAnnulus hh hν_cont
  have h2 := integral_jacobian_pullback_openAnnulus hh hβ_cont
  have h3 := integral_radial_density_openAnnulus hr₁.le hr hμ_cont
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have h1_eval : (2 * Real.pi * ((j : ℤ) : ℝ) * ∫ t in r₁..r₂, nonelasticNu j c₁ t) =
      -4 * Real.pi * c₁ * Real.log (r₂ / r₁) := by
    have hcongr : (∫ t in r₁..r₂, nonelasticNu j c₁ t) =
        (-2 * c₁ / (j : ℝ)) * ∫ t in r₁..r₂, t⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [nonelasticNu_def]; ring
    rw [hcongr, integral_inv_eq_log_div_min hr₁ (lt_trans hr₁ hr) hr.le]
    simp only [Int.cast_natCast]
    field_simp [hj_ne]; ring
  have h2_eval : (2 * Real.pi * ((j : ℤ) : ℝ) *
        ∫ s in (1 : ℝ)..R, s * (2 * nonelasticBeta j c₁ s)) =
      4 * Real.pi * c₁ * Real.log r₀ +
        4 * Real.pi * (j : ℝ) ^ 2 *
          ∫ t in (1 : ℝ)..r₀, stationaryRadialProfile j r₀ R t ^ 2 / t := by
    have hcongr : (∫ s in (1 : ℝ)..R, s * (2 * nonelasticBeta j c₁ s)) =
        (2 / (j : ℝ)) * ∫ s in (1 : ℝ)..R, √((j : ℝ) ^ 2 * s ^ 2 + c₁) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hR.le] at hs
      have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs.1).ne'
      rw [nonelasticBeta_def]; field_simp [hj_ne, hs0]
    rw [hcongr, integral_sqrt_stationaryConst_eq hj hr₀ hR hnb₀]
    simp only [Int.cast_natCast]
    field_simp [hj_ne]; ring
  have h3_eval : (2 * Real.pi * ∫ t in r₁..r₂, t * nonelasticMu c₁ t) =
      2 * Real.pi * c₁ * Real.log (r₂ / r₁) := by
    have hcongr : (∫ t in r₁..r₂, t * nonelasticMu c₁ t) = c₁ * ∫ t in r₁..r₂, t⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hr.le] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hr₁ ht.1).ne'
      rw [nonelasticMu_def]; field_simp [ht0]
    rw [hcongr, integral_inv_eq_log_div_min hr₁ (lt_trans hr₁ hr) hr.le]; ring
  calc (∫ z in openAnnulus r₁ r₂,
      (nonelasticNu j c₁ ‖z‖ * (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im +
          2 * nonelasticBeta j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det +
        nonelasticMu c₁ ‖z‖))
      = (∫ z in openAnnulus r₁ r₂,
          (nonelasticNu j c₁ ‖z‖ * (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im +
            2 * nonelasticBeta j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det)) +
          ∫ z in openAnnulus r₁ r₂, nonelasticMu c₁ ‖z‖ := hint123
    _ = (∫ z in openAnnulus r₁ r₂,
          nonelasticNu j c₁ ‖z‖ * (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im) +
        (∫ z in openAnnulus r₁ r₂,
          2 * nonelasticBeta j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det) +
        ∫ z in openAnnulus r₁ r₂, nonelasticMu c₁ ‖z‖ := by rw [hint12]
    _ = 4 * Real.pi * (j : ℝ) ^ 2 *
          (∫ t in (1 : ℝ)..r₀, stationaryRadialProfile j r₀ R t ^ 2 / t) +
        4 * Real.pi * c₁ * Real.log r₀ -
        2 * Real.pi * c₁ * Real.log (r₂ / r₁) := by linarith

/-- **Section 4.1(iii) (Non-elastic case, `generalNitscheBound j r R` and $R < r^j$,
$-j^2 \le c_1 < 0$)**: every mapping $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$
satisfies $\mathcal{E}[g^\circ] \le \mathcal{E}[h]$. -/
theorem planarDirichletEnergy_stationaryHarmonicMap_le_nonelastic {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    (hnonel : R < r ^ j) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R) :
    planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) ≤
      planarDirichletEnergy (openAnnulus 1 r) h := by
  set c₁ := stationaryConst j r R
  have hc₁_lo : -(j : ℝ) ^ 2 ≤ c₁ := neg_sq_le_stationaryConst hj hr
  have hc₁_hi : c₁ < 0 := by
    have hnot_pos : ¬ 0 < c₁ := by
      rw [stationaryConst_pos_iff hj hr hR]; exact not_lt.mpr hnonel.le
    have hne_zero : c₁ ≠ 0 := by
      intro h0
      rcases (stationaryConst_eq_zero_iff hj hr).mp h0 with h1 | h2
      · linarith
      · have hinv_lt : r ^ (-(j : ℤ)) < 1 := by
          rw [zpow_neg, zpow_natCast]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hr hj.ne')
        linarith
    exact lt_of_le_of_ne (not_lt.mp hnot_pos) hne_zero
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, hmaps, -, -⟩
  obtain ⟨hsub_int, hsub_eq⟩ :=
    integrableOn_and_integral_nonelastic_subgradient hj zero_lt_one hr hr hR hnb hh
  have hhs_int := integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar zero_lt_one hr hW12
  have hae : ∀ᵐ z ∂volume.restrict (openAnnulus 1 r),
      nonelasticNu j c₁ ‖z‖ * (weakAngularDeriv (annulusOpens 1 r) h z / h z).im +
        2 * nonelasticBeta j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens 1 r) h z).det +
        nonelasticMu c₁ ‖z‖ ≤
      hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens 1 r) h z) := by
    filter_upwards [hmaps, ae_restrict_mem (isOpen_openAnnulus 1 r).measurableSet] with z hzm hz
    have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
    rw [weakAngularDeriv_def]
    exact nonelastic_subgradient_le_hilbertSchmidtNormSq hj hc₁_lo hc₁_hi hzn hu
      (mem_closedAnnulus.mp hzm).1 _
  rw [div_one] at hsub_eq
  have hE_st := planarDirichletEnergy_stationaryHarmonicMap hj hr hR
  have hE_h := planarDirichletEnergy_openAnnulus_eq (r₁ := 1) (r₂ := r) h
  rw [hE_st, hE_h]
  calc 4 * Real.pi * (j : ℝ) ^ 2 *
          (∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t) +
        2 * Real.pi * c₁ * Real.log r
      = 4 * Real.pi * (j : ℝ) ^ 2 *
            (∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t) +
          4 * Real.pi * c₁ * Real.log r - 2 * Real.pi * c₁ * Real.log r := by ring
    _ = ∫ z in openAnnulus 1 r,
          (nonelasticNu j c₁ ‖z‖ * (weakAngularDeriv (annulusOpens 1 r) h z / h z).im +
            2 * nonelasticBeta j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens 1 r) h z).det +
            nonelasticMu c₁ ‖z‖) := hsub_eq.symm
    _ ≤ ∫ z in openAnnulus 1 r,
          hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens 1 r) h z) :=
        integral_mono_ae hsub_int hhs_int hae

/-- **Unified Section 4.1 Minimization Theorem (Under the Degree-$j$ Nitsche Bound)**:
for $0 < j$, $1 < r$, and $1 < R$ satisfying `generalNitscheBound j r R`, the stationary
degree-$j$ radial harmonic mapping `stationaryHarmonicMap j r R` minimizes `planarDirichletEnergy`
over all $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$. -/
theorem planarDirichletEnergy_stationaryHarmonicMap_le_of_generalNitscheBound {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R) :
    planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) ≤
      planarDirichletEnergy (openAnnulus 1 r) h := by
  rcases lt_trichotomy R (r ^ j) with hlt | heq | hgt
  · exact planarDirichletEnergy_stationaryHarmonicMap_le_nonelastic hj hr hR hnb hlt hh
  · exact planarDirichletEnergy_stationaryHarmonicMap_le_conformal hj hr heq hh
  · exact planarDirichletEnergy_stationaryHarmonicMap_le_elastic hj hr hR hgt hh

end UnderNitscheBound

/-! ### 3. Section 4.2: Minimization Below the Degree-$j$ Nitsche Bound -/

section BelowNitscheBound

/-- **Section 4.2 (Rescaled domain $\mathbb{A}(r_\circ / r, r_\circ)$, $c_1 = -j^2$)**: below the
degree-$j$ Nitsche bound (`0 < j`, `1 < r`, `1 < R`, `¬ generalNitscheBound j r R`),
`squeezingHarmonicMap j R` minimizes `planarDirichletEnergy` over
$\mathcal{H}_j(\mathbb{A}(r_\circ / r, r_\circ), \mathbb{A}(1, R))$. -/
theorem planarDirichletEnergy_squeezingHarmonicMap_le {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ)
      (criticalNitscheRadius j R / r) (criticalNitscheRadius j R) 1 R) :
    planarDirichletEnergy
        (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R))
        (squeezingHarmonicMap j R) ≤
      planarDirichletEnergy
        (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)) h := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hr₀_lt_r : r₀ < r :=
    not_le.mp (mt (generalNitscheBound_iff_le_criticalNitscheRadius hj hr hR).mpr hnb)
  have hρ_pos : 0 < ρ := div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr)
  have hρ_lt_r₀ : ρ < r₀ :=
    lt_trans ((div_lt_one (zero_lt_one.trans hr)).mpr hr₀_lt_r) hr₀
  have hnb₀ : generalNitscheBound j r₀ R :=
    (generalNitscheBound_iff_le_criticalNitscheRadius hj hr₀ hR).mpr le_rfl
  have hc₁_eq : stationaryConst j r₀ R = -(j : ℝ) ^ 2 :=
    (stationaryConst_eq_neg_sq_iff hj hr₀ hR).mpr rfl
  have hc₁_lo : -(j : ℝ) ^ 2 ≤ stationaryConst j r₀ R := hc₁_eq.ge
  have hc₁_hi : stationaryConst j r₀ R < 0 := by
    rw [hc₁_eq]; exact neg_lt_zero.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hj))
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, hmaps, -, -⟩
  obtain ⟨hsub_int, hsub_eq⟩ :=
    integrableOn_and_integral_nonelastic_subgradient hj hρ_pos hρ_lt_r₀ hr₀ hR hnb₀ hh
  have hhs_int := integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar hρ_pos hρ_lt_r₀ hW12
  have hae : ∀ᵐ z ∂volume.restrict (openAnnulus ρ r₀),
      nonelasticNu j (stationaryConst j r₀ R) ‖z‖ *
          (weakAngularDeriv (annulusOpens ρ r₀) h z / h z).im +
        2 * nonelasticBeta j (stationaryConst j r₀ R) ‖h z‖ *
          (weakFDerivPlanar (annulusOpens ρ r₀) h z).det +
        nonelasticMu (stationaryConst j r₀ R) ‖z‖ ≤
      hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens ρ r₀) h z) := by
    filter_upwards [hmaps, ae_restrict_mem (isOpen_openAnnulus ρ r₀).measurableSet] with z hzm hz
    have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus hρ_pos.le hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
    rw [weakAngularDeriv_def]
    exact nonelastic_subgradient_le_hilbertSchmidtNormSq hj hc₁_lo hc₁_hi hzn hu
      (mem_closedAnnulus.mp hzm).1 _
  have hlog_eq : Real.log (ρ * r₀) = 2 * Real.log r₀ - Real.log (r₀ / ρ) := by
    rw [Real.log_mul hρ_pos.ne' (zero_lt_one.trans hr₀).ne',
      Real.log_div (zero_lt_one.trans hr₀).ne' hρ_pos.ne']
    ring
  have hE_sq := planarDirichletEnergy_squeezingHarmonicMap hj hr hR hnb
  have hE_h := planarDirichletEnergy_openAnnulus_eq (r₁ := ρ) (r₂ := r₀) h
  rw [hE_sq, hE_h]
  calc 4 * Real.pi * (j : ℝ) ^ 2 *
          (∫ t in (1 : ℝ)..r₀, stationaryRadialProfile j r₀ R t ^ 2 / t) -
        2 * Real.pi * (j : ℝ) ^ 2 * Real.log (ρ * r₀)
      = 4 * Real.pi * (j : ℝ) ^ 2 *
            (∫ t in (1 : ℝ)..r₀, stationaryRadialProfile j r₀ R t ^ 2 / t) +
          4 * Real.pi * stationaryConst j r₀ R * Real.log r₀ -
          2 * Real.pi * stationaryConst j r₀ R * Real.log (r₀ / ρ) := by
        rw [hc₁_eq, hlog_eq]; ring
    _ = ∫ z in openAnnulus ρ r₀,
          (nonelasticNu j (stationaryConst j r₀ R) ‖z‖ *
              (weakAngularDeriv (annulusOpens ρ r₀) h z / h z).im +
            2 * nonelasticBeta j (stationaryConst j r₀ R) ‖h z‖ *
              (weakFDerivPlanar (annulusOpens ρ r₀) h z).det +
            nonelasticMu (stationaryConst j r₀ R) ‖z‖) := hsub_eq.symm
    _ ≤ ∫ z in openAnnulus ρ r₀,
          hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens ρ r₀) h z) :=
        integral_mono_ae hsub_int hhs_int hae

/-- **Section 4.2 Minimization Theorem on $\mathbb{A}(1, r)$ (Below the Degree-$j$ Nitsche Bound)**:
for $0 < j$, $1 < r$, and $1 < R$ with `¬ generalNitscheBound j r R`, the rescaled
squeezing-harmonic mapping `unitSqueezingHarmonicMap j r R` minimizes `planarDirichletEnergy`
over all $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$. -/
theorem planarDirichletEnergy_unitSqueezingHarmonicMap_le_of_not_generalNitscheBound
    {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r) (hR : 1 < R)
    (hnb : ¬ generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R) :
    planarDirichletEnergy (openAnnulus 1 r) (unitSqueezingHarmonicMap j r R) ≤
      planarDirichletEnergy (openAnnulus 1 r) h := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hρ_pos : 0 < ρ := div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr)
  have hscale_mem := mem_degreeJSobolevAnnulusClass_scale (α := 1) (β := ρ⁻¹)
    zero_lt_one (inv_pos.mpr hρ_pos) hh
  have h1 : 1 / ρ⁻¹ = ρ := by rw [one_div, inv_inv]
  have hr_eq : r / ρ⁻¹ = r₀ := by
    dsimp [ρ]; field_simp [(zero_lt_one.trans hr₀).ne', (zero_lt_one.trans hr).ne']
  rw [h1, hr_eq, one_mul, one_mul] at hscale_mem
  have hmin := planarDirichletEnergy_squeezingHarmonicMap_le hj hr hR hnb hscale_mem
  have hscale_E := planarDirichletEnergy_scale 1 r zero_lt_one (inv_pos.mpr hρ_pos) h
  rw [h1, hr_eq, one_pow, one_mul] at hscale_E
  rw [planarDirichletEnergy_unitSqueezingHarmonicMap hj hr hR hnb,
    ← planarDirichletEnergy_squeezingHarmonicMap hj hr hR hnb, ← hscale_E]
  exact hmin

end BelowNitscheBound

/-! ### 4. Source Erratum #3 Disproof -/

section Errata

/-- Disproof of the literal second expression in `\label{beta1}` (`arXiv:2405.08902v2`, Section 4.3,
line 457), which writes $\sqrt{G(t)^2 + c_1} / (j G(t))$ instead of
$\sqrt{j^2 G(t)^2 + c_1} / (j G(t))$: evaluated at $j = 2$, $r = 2$, $R = 17/8$, and
$t = 3/2$. -/
theorem not_nonelasticBeta_eq_paper_beta1 :
    nonelasticBeta 2 (stationaryConst 2 2 (17 / 8)) (stationaryRadialProfile 2 2 (17 / 8) (3 / 2)) ≠
      √(stationaryRadialProfile 2 2 (17 / 8) (3 / 2) ^ 2 + stationaryConst 2 2 (17 / 8)) /
        (2 * stationaryRadialProfile 2 2 (17 / 8) (3 / 2)) := by
  have hj : (0 : ℕ) < 2 := by decide
  have hr : (1 : ℝ) < 2 := by norm_num
  have hR : (1 : ℝ) < 17 / 8 := by norm_num
  have hnb : generalNitscheBound 2 2 (17 / 8) := by rw [generalNitscheBound_iff]; norm_num
  set s := stationaryRadialProfile 2 2 (17 / 8) (3 / 2)
  set c₁ := stationaryConst 2 2 (17 / 8)
  have hs_gt : 1 < s := by
    have h1 := (strictMonoOn_stationaryRadialProfile_iff_generalNitscheBound hj hr hR).mpr hnb
      (left_mem_Icc.mpr hr.le) ⟨by norm_num, by norm_num⟩ (by norm_num : (1 : ℝ) < 3 / 2)
    rwa [stationaryRadialProfile_one hj hr] at h1
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt
  have hc₁_lo : -(2 : ℝ) ^ 2 ≤ c₁ := neg_sq_le_stationaryConst hj hr
  have hrad_pos : 0 < (2 : ℝ) ^ 2 * s ^ 2 + c₁ := by
    have hs2 : 1 < s ^ 2 := by nlinarith
    nlinarith
  rw [nonelasticBeta_def]
  push_cast
  intro heq
  have hden : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs_pos.ne'
  have hsqrt_eq : √((2 : ℝ) ^ 2 * s ^ 2 + c₁) = √(s ^ 2 + c₁) :=
    div_left_inj₀ hden |>.mp heq
  rcases le_or_gt 0 (s ^ 2 + c₁) with hnn | hneg
  · have hsq := congrArg (· ^ 2) hsqrt_eq
    simp only [Real.sq_sqrt hrad_pos.le, Real.sq_sqrt hnn] at hsq
    nlinarith
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hsqrt_eq
    linarith [Real.sqrt_pos.mpr hrad_pos]

end Errata

end Papers.arxiv_2405_08902

end
