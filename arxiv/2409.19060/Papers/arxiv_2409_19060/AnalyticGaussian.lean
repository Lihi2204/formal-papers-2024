module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2409_19060.Defs

import TauCeti.Probability.Distributions.Gaussian.Affine

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal

public section

/-!
# Analytic Gaussian Mechanism (Balle–Wang 2018)

Formalizes Section 2, Definition 5 and Equation `\eqref{sigma}` (`(1)`, `main.tex:195–202`) of
Bhattacharjee and Tandon (2024), *CURATE: Scaling-up Differentially Private Causal Graph Discovery*
(`arXiv:2409.19060v1`), including the exact 1D necessity-and-sufficiency equivalence, scalar
`(ε, δ)`-DP equivalence, and full inhabitance across all `Δ₂ > 0`, `ε ≥ 0`, and `δ > 0`.
-/

section AnalyticGaussian

/-- Standard normal cumulative distribution function `Φ(x) = Real.standardNormalCDF x`. -/
noncomputable abbrev stdGaussianCDF := Real.standardNormalCDF

@[simp]
lemma stdGaussianCDF_def (x : ℝ) : stdGaussianCDF x = Real.standardNormalCDF x := by rfl

/-- Equivalence between `Real.standardNormalCDF` and `cdf (gaussianReal 0 1)`. -/
theorem stdGaussianCDF_eq_cdf_gaussianReal (x : ℝ) :
    Real.standardNormalCDF x = cdf (gaussianReal 0 1) x := by
  rw [Real.standardNormalCDF_def, cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _)]

/-- Connection between `stdGaussianCDF` and the complementary Gaussian tail `gaussianQ`. -/
theorem stdGaussianCDF_eq_one_sub_gaussianQ (x : ℝ) :
    stdGaussianCDF x = 1 - gaussianQ x := by
  rw [stdGaussianCDF_def, stdGaussianCDF_eq_cdf_gaussianReal, gaussianQ_eq_one_sub_cdf]
  ring

theorem stdGaussianCDF_eq_gaussianQ_neg (x : ℝ) :
    stdGaussianCDF x = gaussianQ (-x) := by
  rw [stdGaussianCDF_eq_one_sub_gaussianQ, gaussianQ_neg]

/-- Left-hand side of the Analytic Gaussian Mechanism criterion (Equation `(1)` / `\label{sigma}`,
main.tex:199):
`Φ(Δ₂ / (2σ) - εσ / Δ₂) - exp(ε) * Φ(-Δ₂ / (2σ) - εσ / Δ₂)`. -/
noncomputable def analyticGaussianLHS (Δ₂ ε σ : ℝ) : ℝ :=
  stdGaussianCDF (Δ₂ / (2 * σ) - ε * σ / Δ₂) -
    Real.exp ε * stdGaussianCDF (-Δ₂ / (2 * σ) - ε * σ / Δ₂)

lemma analyticGaussianLHS_def (Δ₂ ε σ : ℝ) :
    analyticGaussianLHS Δ₂ ε σ =
      stdGaussianCDF (Δ₂ / (2 * σ) - ε * σ / Δ₂) -
        Real.exp ε * stdGaussianCDF (-Δ₂ / (2 * σ) - ε * σ / Δ₂) := by rfl

/-- **Definition 5 (Analytic Gaussian Mechanism, Balle–Wang 2018, Equation `\eqref{sigma}`,
main.tex:195–202)**:
Noise scale `σ > 0` satisfies the `(ε, δ)`-Analytic Gaussian Mechanism condition for
`ℓ₂`-sensitivity `Δ₂ > 0`. -/
def SatisfiesAnalyticGaussian (Δ₂ ε δ σ : ℝ) : Prop :=
  0 < σ ∧ 0 < Δ₂ ∧ analyticGaussianLHS Δ₂ ε σ ≤ δ

lemma satisfiesAnalyticGaussian_def (Δ₂ ε δ σ : ℝ) :
    SatisfiesAnalyticGaussian Δ₂ ε δ σ =
      (0 < σ ∧ 0 < Δ₂ ∧ analyticGaussianLHS Δ₂ ε σ ≤ δ) := by rfl

@[simp]
lemma satisfiesAnalyticGaussian_iff (Δ₂ ε δ σ : ℝ) :
    SatisfiesAnalyticGaussian Δ₂ ε δ σ ↔
      0 < σ ∧ 0 < Δ₂ ∧ analyticGaussianLHS Δ₂ ε σ ≤ δ := by rfl

/-- Equivalent formulation of `analyticGaussianLHS` via `gaussianQ`. -/
theorem analyticGaussianLHS_eq_gaussianQ (Δ₂ ε σ : ℝ) :
    analyticGaussianLHS Δ₂ ε σ =
      gaussianQ (ε * σ / Δ₂ - Δ₂ / (2 * σ)) -
        Real.exp ε * gaussianQ (ε * σ / Δ₂ + Δ₂ / (2 * σ)) := by
  rw [analyticGaussianLHS_def, stdGaussianCDF_eq_gaussianQ_neg, stdGaussianCDF_eq_gaussianQ_neg]
  congr 1
  · congr 1; ring
  · congr 2; ring

/-- Balle–Wang Gaussian density ratio identity underlying Equation `\eqref{sigma}`:
`exp(ε) * φ(-Δ₂ / (2σ) - εσ / Δ₂) = φ(Δ₂ / (2σ) - εσ / Δ₂)` for `Δ₂ ≠ 0` and `σ ≠ 0`. -/
theorem exp_mul_gaussianPDFReal_analytic_eq {Δ₂ ε σ : ℝ} (hΔ : Δ₂ ≠ 0) (hσ : σ ≠ 0) :
    Real.exp ε * gaussianPDFReal 0 1 (-Δ₂ / (2 * σ) - ε * σ / Δ₂) =
      gaussianPDFReal 0 1 (Δ₂ / (2 * σ) - ε * σ / Δ₂) := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero]
  have hexp :
      ε + -(-Δ₂ / (2 * σ) - ε * σ / Δ₂) ^ 2 / (2 * 1) =
        -(Δ₂ / (2 * σ) - ε * σ / Δ₂) ^ 2 / (2 * 1) := by
    field_simp
    ring
  calc
    Real.exp ε * ((Real.sqrt (2 * Real.pi * 1))⁻¹ *
        Real.exp (-(-Δ₂ / (2 * σ) - ε * σ / Δ₂) ^ 2 / (2 * 1)))
      = (Real.sqrt (2 * Real.pi * 1))⁻¹ *
          (Real.exp ε * Real.exp (-(-Δ₂ / (2 * σ) - ε * σ / Δ₂) ^ 2 / (2 * 1))) := by ring
    _ = (Real.sqrt (2 * Real.pi * 1))⁻¹ *
          Real.exp (ε + -(-Δ₂ / (2 * σ) - ε * σ / Δ₂) ^ 2 / (2 * 1)) := by
        rw [← Real.exp_add]
    _ = (Real.sqrt (2 * Real.pi * 1))⁻¹ *
          Real.exp (-(Δ₂ / (2 * σ) - ε * σ / Δ₂) ^ 2 / (2 * 1)) := by
        rw [hexp]

private lemma gaussianPDFReal_zero_one_even (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal]

private lemma hasDerivAt_analyticGaussianLHS_sensitivity {ε σ d : ℝ}
    (hσ : 0 < σ) (hd : 0 < d) :
    HasDerivAt (fun x ↦ analyticGaussianLHS x ε σ)
      (gaussianPDFReal 0 1 (ε * σ / d - d / (2 * σ)) / σ) d := by
  have hd_ne : d ≠ 0 := hd.ne'
  have h1 : HasDerivAt (fun x ↦ ε * σ / x - x / (2 * σ))
      (-(ε * σ) / d ^ 2 - 1 / (2 * σ)) d := by
    have hinv : HasDerivAt (fun x : ℝ ↦ (ε * σ) * x⁻¹) ((ε * σ) * (-1 / d ^ 2)) d :=
      ((hasDerivAt_id d).inv hd_ne).const_mul (ε * σ)
    have hsub1 := hinv.sub ((hasDerivAt_id d).div_const (2 * σ))
    convert hsub1 using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  have h2 : HasDerivAt (fun x ↦ ε * σ / x + x / (2 * σ))
      (-(ε * σ) / d ^ 2 + 1 / (2 * σ)) d := by
    have hinv : HasDerivAt (fun x : ℝ ↦ (ε * σ) * x⁻¹) ((ε * σ) * (-1 / d ^ 2)) d :=
      ((hasDerivAt_id d).inv hd_ne).const_mul (ε * σ)
    have hadd1 := hinv.add ((hasDerivAt_id d).div_const (2 * σ))
    convert hadd1 using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  have hq1 := (hasDerivAt_gaussianQ (ε * σ / d - d / (2 * σ))).comp d h1
  have hq2 := ((hasDerivAt_gaussianQ (ε * σ / d + d / (2 * σ))).comp d h2).const_mul (Real.exp ε)
  have hsub := hq1.sub hq2
  have heq : (fun x ↦ analyticGaussianLHS x ε σ) =
      (gaussianQ ∘ fun x ↦ ε * σ / x - x / (2 * σ)) -
        (fun y ↦ Real.exp ε * (gaussianQ ∘ fun x ↦ ε * σ / x + x / (2 * σ)) y) := by
    ext x; exact analyticGaussianLHS_eq_gaussianQ x ε σ
  rw [heq]
  convert hsub using 1
  have hpdf := exp_mul_gaussianPDFReal_analytic_eq (ε := ε) hd_ne hσ.ne'
  have harg1 : -d / (2 * σ) - ε * σ / d = -(ε * σ / d + d / (2 * σ)) := by ring
  have harg2 : d / (2 * σ) - ε * σ / d = -(ε * σ / d - d / (2 * σ)) := by ring
  rw [harg1, harg2, gaussianPDFReal_zero_one_even, gaussianPDFReal_zero_one_even] at hpdf
  calc
    gaussianPDFReal 0 1 (ε * σ / d - d / (2 * σ)) / σ
      = gaussianPDFReal 0 1 (ε * σ / d - d / (2 * σ)) *
          (-(-(ε * σ) / d ^ 2 - 1 / (2 * σ)) + (-(ε * σ) / d ^ 2 + 1 / (2 * σ))) := by
        field_simp [hσ.ne', hd_ne]; ring
    _ = -gaussianPDFReal 0 1 (ε * σ / d - d / (2 * σ)) * (-(ε * σ) / d ^ 2 - 1 / (2 * σ)) -
          Real.exp ε * (-gaussianPDFReal 0 1 (ε * σ / d + d / (2 * σ)) *
            (-(ε * σ) / d ^ 2 + 1 / (2 * σ))) := by
        rw [← hpdf]; ring

/-- `analyticGaussianLHS Δ₂ ε σ` is strictly increasing in `Δ₂ > 0`. -/
theorem strictMonoOn_analyticGaussianLHS {ε σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (fun d ↦ analyticGaussianLHS d ε σ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro d hd
    exact (hasDerivAt_analyticGaussianLHS_sensitivity hσ hd).continuousAt.continuousWithinAt
  · intro d hd
    rw [interior_Ioi] at hd
    rw [(hasDerivAt_analyticGaussianLHS_sensitivity hσ hd).deriv]
    exact div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) hσ

/-- `analyticGaussianLHS Δ₂ ε σ > 0` whenever `Δ₂ > 0` and `σ > 0`. -/
theorem analyticGaussianLHS_pos {Δ₂ ε σ : ℝ} (hΔ : 0 < Δ₂) (hσ : 0 < σ) :
    0 < analyticGaussianLHS Δ₂ ε σ := by
  let a : ℝ := ε * σ / Δ₂ - Δ₂ / (2 * σ)
  let c : ℝ := Δ₂ / σ
  have hc : 0 < c := div_pos hΔ hσ
  have hb : ε * σ / Δ₂ + Δ₂ / (2 * σ) = a + c := by
    dsimp only [a, c]; field_simp [hΔ.ne', hσ.ne']; ring
  rw [analyticGaussianLHS_eq_gaussianQ, hb,
    gaussianQ_eq_integral_gaussianPDFReal a, gaussianQ_eq_integral_gaussianPDFReal (a + c)]
  have hshift : ∫ u in Set.Ioi (a + c), gaussianPDFReal 0 1 u =
      ∫ v in Set.Ioi a, gaussianPDFReal 0 1 (v + c) := by
    have hpre : (fun v : ℝ ↦ v + c) ⁻¹' Set.Ioi (a + c) = Set.Ioi a := by
      ext v; simp
    have hmp := (measurePreserving_add_right volume c).setIntegral_preimage_emb
      (measurableEmbedding_addRight c) (gaussianPDFReal 0 1) (Set.Ioi (a + c))
    rw [hpre] at hmp
    exact hmp.symm
  rw [hshift, ← integral_const_mul,
    ← integral_sub (integrable_gaussianPDFReal 0 1).integrableOn
      (((integrable_gaussianPDFReal 0 1).comp_add_right c).const_mul (Real.exp ε)).integrableOn]
  have hdiff_nonneg : ∀ v : ℝ, a ≤ v →
      0 ≤ gaussianPDFReal 0 1 v - Real.exp ε * gaussianPDFReal 0 1 (v + c) := by
    intro v hv
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    have h1 : ε + -(v + c) ^ 2 / 2 ≤ -v ^ 2 / 2 := by
      have hid : -v ^ 2 / 2 - (ε + -(v + c) ^ 2 / 2) = c * (v - a) := by
        dsimp only [a, c]; field_simp [hΔ.ne', hσ.ne']; ring
      have hpos : 0 ≤ c * (v - a) := mul_nonneg hc.le (sub_nonneg.mpr hv)
      linarith
    have hexp : Real.exp ε * Real.exp (-(v + c) ^ 2 / 2) ≤ Real.exp (-v ^ 2 / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr h1
    have hpref : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hexp hpref]
  let m0 : ℝ := gaussianPDFReal 0 1 (|a| + 2) * (1 - Real.exp (-c))
  have hm0_pos : 0 < m0 := mul_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))
  have hsub_set : Set.Icc (a + 1) (a + 2) ⊆ Set.Ioi a := by
    intro v ⟨hv1, _⟩
    dsimp only [a] at hv1 ⊢
    simp only [Set.mem_Ioi]
    linarith
  have hlow : ∀ v ∈ Set.Icc (a + 1) (a + 2),
      m0 ≤ gaussianPDFReal 0 1 v - Real.exp ε * gaussianPDFReal 0 1 (v + c) := by
    intro v ⟨hv1, hv2⟩
    have h1 : Real.exp ε * gaussianPDFReal 0 1 (v + c) ≤
        Real.exp (-c) * gaussianPDFReal 0 1 v := by
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      have hid : ε + -(v + c) ^ 2 / 2 = -v ^ 2 / 2 - c * (v - a) := by
        dsimp only [a, c]; field_simp [hΔ.ne', hσ.ne']; ring
      have hge_c : c ≤ c * (v - a) := by
        have hv_ge : 1 ≤ v - a := by dsimp only [a] at hv1 ⊢; linarith
        nlinarith
      have hexp : Real.exp ε * Real.exp (-(v + c) ^ 2 / 2) ≤
          Real.exp (-c) * Real.exp (-v ^ 2 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hpref : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hexp hpref]
    have h2 : gaussianPDFReal 0 1 (|a| + 2) ≤ gaussianPDFReal 0 1 v := by
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      have hsq : v ^ 2 ≤ (|a| + 2) ^ 2 := by
        have ha_neg : -|a| ≤ a := neg_abs_le a
        have ha_pos : a ≤ |a| := le_abs_self a
        have habs : |v| ≤ |(|a| + 2)| := by
          rw [abs_le, abs_of_nonneg (add_nonneg (abs_nonneg a) zero_le_two)]
          dsimp only [a] at hv1 hv2 ha_neg ha_pos ⊢
          constructor <;> linarith
        exact sq_le_sq.mpr habs
      have hexp : Real.exp (-(|a| + 2) ^ 2 / 2) ≤ Real.exp (-v ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hpref : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      exact mul_le_mul_of_nonneg_left hexp hpref
    have h1m : 0 ≤ 1 - Real.exp (-c) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.le))
    have h3 : m0 ≤ (1 - Real.exp (-c)) * gaussianPDFReal 0 1 v := by
      dsimp only [m0]
      nlinarith [mul_le_mul_of_nonneg_left h2 h1m]
    linarith
  have hint_mono : ∫ v in Set.Icc (a + 1) (a + 2),
      (gaussianPDFReal 0 1 v - Real.exp ε * gaussianPDFReal 0 1 (v + c)) ≤
      ∫ v in Set.Ioi a,
      (gaussianPDFReal 0 1 v - Real.exp ε * gaussianPDFReal 0 1 (v + c)) := by
    refine setIntegral_mono_set
      ((integrable_gaussianPDFReal 0 1).sub
        (((integrable_gaussianPDFReal 0 1).comp_add_right c).const_mul (Real.exp ε))).integrableOn
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hdiff_nonneg v (le_of_lt hv))
      hsub_set.eventuallySubset
  have hint_icc : m0 ≤ ∫ v in Set.Icc (a + 1) (a + 2),
      (gaussianPDFReal 0 1 v - Real.exp ε * gaussianPDFReal 0 1 (v + c)) := by
    have hconst : ∫ _v in Set.Icc (a + 1) (a + 2), m0 = m0 := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul]
      dsimp only [a]
      have hsub2 : ε * σ / Δ₂ - Δ₂ / (2 * σ) + 2 - (ε * σ / Δ₂ - Δ₂ / (2 * σ) + 1) = 1 := by
        ring
      rw [hsub2, ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      ((integrable_gaussianPDFReal 0 1).sub
        (((integrable_gaussianPDFReal 0 1).comp_add_right c).const_mul (Real.exp ε))).integrableOn
      measurableSet_Icc hlow
  linarith

/-- Inhabitance of `SatisfiesAnalyticGaussian` for **all** `Δ₂ > 0`, `ε ≥ 0`, and `δ > 0`. -/
theorem exists_satisfiesAnalyticGaussian {Δ₂ ε δ : ℝ}
    (hΔ : 0 < Δ₂) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∃ σ : ℝ, SatisfiesAnalyticGaussian Δ₂ ε δ σ := by
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨1, zero_lt_one, hΔ, ?_⟩
    rw [analyticGaussianLHS_def]
    have hle1 : stdGaussianCDF (Δ₂ / (2 * 1) - ε * 1 / Δ₂) ≤ 1 := Real.standardNormalCDF_le_one _
    have hnonneg2 : 0 ≤ stdGaussianCDF (-Δ₂ / (2 * 1) - ε * 1 / Δ₂) :=
      Real.standardNormalCDF_nonneg _
    have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
    nlinarith
  · push Not at hδ1
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · have ht : Filter.Tendsto (fun σ : ℝ ↦ 1 - 2 * gaussianQ (Δ₂ / (2 * σ)))
          Filter.atTop (nhds 0) := by
        have hdiv : Filter.Tendsto (fun σ : ℝ ↦ Δ₂ / (2 * σ)) Filter.atTop (nhds 0) :=
          Filter.Tendsto.div_atTop tendsto_const_nhds
            (Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id)
        have hq := (continuous_gaussianQ.tendsto 0).comp hdiv
        rw [gaussianQ_zero] at hq
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hq.const_mul 2)
      have hev := (ht.eventually (gt_mem_nhds hδ)).and (Filter.eventually_gt_atTop (0 : ℝ))
      rcases hev.exists with ⟨σ, hσ_lt, hσ_pos⟩
      refine ⟨σ, hσ_pos, hΔ, ?_⟩
      rw [analyticGaussianLHS_eq_gaussianQ]
      have h0 : 0 * σ / Δ₂ - Δ₂ / (2 * σ) = -(Δ₂ / (2 * σ)) := by ring
      have h1 : 0 * σ / Δ₂ + Δ₂ / (2 * σ) = Δ₂ / (2 * σ) := by ring
      rw [h0, h1, Real.exp_zero, one_mul, gaussianQ_neg]
      linarith
    · have harg : Filter.Tendsto (fun σ : ℝ ↦ ε * σ / Δ₂ - Δ₂ / (2 * σ))
          Filter.atTop Filter.atTop := by
        have ht1 : Filter.Tendsto (fun σ : ℝ ↦ ε * σ / Δ₂) Filter.atTop Filter.atTop := by
          have hd : Filter.Tendsto (fun σ : ℝ ↦ σ / Δ₂) Filter.atTop Filter.atTop :=
            Filter.Tendsto.atTop_div_const hΔ Filter.tendsto_id
          simpa [mul_div_assoc] using Filter.Tendsto.const_mul_atTop hε_pos hd
        have ht2 : Filter.Tendsto (fun σ : ℝ ↦ -(Δ₂ / (2 * σ))) Filter.atTop (nhds 0) := by
          have hd : Filter.Tendsto (fun σ : ℝ ↦ Δ₂ / (2 * σ)) Filter.atTop (nhds 0) :=
            Filter.Tendsto.div_atTop tendsto_const_nhds
              (Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id)
          simpa using hd.neg
        simpa [sub_eq_add_neg] using Filter.Tendsto.atTop_add ht1 ht2
      have hq := tendsto_gaussianQ_atTop.comp harg
      have hev := (hq.eventually (gt_mem_nhds hδ)).and (Filter.eventually_gt_atTop (0 : ℝ))
      rcases hev.exists with ⟨σ, hq_lt, hσ_pos⟩
      refine ⟨σ, hσ_pos, hΔ, ?_⟩
      rw [analyticGaussianLHS_eq_gaussianQ]
      dsimp only [Function.comp_apply] at hq_lt
      have hnonneg : 0 ≤ Real.exp ε * gaussianQ (ε * σ / Δ₂ + Δ₂ / (2 * σ)) :=
        mul_nonneg (Real.exp_pos ε).le (gaussianQ_nonneg _)
      linarith

private lemma measureReal_gaussianReal_Ioi_eq_gaussianQ' {μ σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioi t) =
      gaussianQ ((t - μ) / σ) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hm_meas : Measurable (fun z : ℝ ↦ μ + σ * z) := by fun_prop
  have hmap : gaussianReal μ v = (gaussianReal 0 1).map (fun z : ℝ ↦ μ + σ * z) := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · ext; simp [v]
  have hpre : (fun z : ℝ ↦ μ + σ * z) ⁻¹' Set.Ioi t = Set.Ioi ((t - μ) / σ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor
    · intro hz
      rw [div_lt_iff₀ hσ]
      linarith
    · intro hz
      rw [div_lt_iff₀ hσ] at hz
      linarith
  rw [hmap, map_measureReal_apply hm_meas measurableSet_Ioi, hpre, gaussianQ_eq_measureReal_Ioi]

private lemma gaussianPDFReal_le_exp_mul_of_le' {μ₁ μ₂ σ ε x : ℝ}
    (hσ : 0 < σ) (hμ : μ₂ < μ₁) (hx : x ≤ (μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂)) :
    gaussianPDFReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x ≤
      Real.exp ε * gaussianPDFReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x := by
  simp only [gaussianPDFReal, NNReal.coe_mk]
  have hdiff : 0 < μ₁ - μ₂ := sub_pos.mpr hμ
  have h2s : 0 < 2 * σ ^ 2 := by positivity
  have hid : 2 * σ ^ 2 * ε - ((x - μ₂) ^ 2 - (x - μ₁) ^ 2) =
      2 * (μ₁ - μ₂) * (((μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂)) - x) := by
    field_simp [hdiff.ne']
    ring
  have hnonneg : 0 ≤ 2 * (μ₁ - μ₂) * (((μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂)) - x) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hx)
  have hpoly : -(x - μ₁) ^ 2 ≤ 2 * σ ^ 2 * ε - (x - μ₂) ^ 2 := by linarith
  have hdiv : -(x - μ₁) ^ 2 / (2 * σ ^ 2) ≤ (2 * σ ^ 2 * ε - (x - μ₂) ^ 2) / (2 * σ ^ 2) :=
    div_le_div_of_nonneg_right hpoly h2s.le
  have hexp_le : Real.exp (-(x - μ₁) ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp ε * Real.exp (-(x - μ₂) ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (hdiv.trans_eq ?_)
    field_simp [hσ.ne']
    ring
  have hpref : 0 ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by positivity
  calc
    (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ₁) ^ 2 / (2 * σ ^ 2))
      ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          (Real.exp ε * Real.exp (-(x - μ₂) ^ 2 / (2 * σ ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp_le hpref
    _ = Real.exp ε *
          ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ₂) ^ 2 / (2 * σ ^ 2))) := by
        ring

private lemma exp_mul_gaussianPDFReal_le_of_ge' {μ₁ μ₂ σ ε x : ℝ}
    (hσ : 0 < σ) (hμ : μ₂ < μ₁) (hx : (μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂) ≤ x) :
    Real.exp ε * gaussianPDFReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x ≤
      gaussianPDFReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x := by
  simp only [gaussianPDFReal, NNReal.coe_mk]
  have hdiff : 0 < μ₁ - μ₂ := sub_pos.mpr hμ
  have h2s : 0 < 2 * σ ^ 2 := by positivity
  have hid : ((x - μ₂) ^ 2 - (x - μ₁) ^ 2) - 2 * σ ^ 2 * ε =
      2 * (μ₁ - μ₂) * (x - ((μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂))) := by
    field_simp [hdiff.ne']
    ring
  have hnonneg : 0 ≤ 2 * (μ₁ - μ₂) * (x - ((μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hx)
  have hpoly : 2 * σ ^ 2 * ε - (x - μ₂) ^ 2 ≤ -(x - μ₁) ^ 2 := by linarith
  have hdiv : (2 * σ ^ 2 * ε - (x - μ₂) ^ 2) / (2 * σ ^ 2) ≤ -(x - μ₁) ^ 2 / (2 * σ ^ 2) :=
    div_le_div_of_nonneg_right hpoly h2s.le
  have hexp_le : Real.exp ε * Real.exp (-(x - μ₂) ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (-(x - μ₁) ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ((Eq.le ?_).trans hdiv)
    field_simp [hσ.ne']
    ring
  have hpref : 0 ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by positivity
  calc
    Real.exp ε *
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ₂) ^ 2 / (2 * σ ^ 2)))
      = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          (Real.exp ε * Real.exp (-(x - μ₂) ^ 2 / (2 * σ ^ 2))) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ₁) ^ 2 / (2 * σ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le hpref

private lemma measureReal_gaussianReal_le_analyticGaussianLHS_of_lt {μ₁ μ₂ σ : ℝ} (ε : ℝ)
    (hσ : 0 < σ) (hμ : μ₂ < μ₁) {E : Set ℝ} (hE : MeasurableSet E) :
    (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real E ≤
      Real.exp ε * (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real E +
        analyticGaussianLHS |μ₁ - μ₂| ε σ := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp h0)
  let t₀ : ℝ := (μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂)
  let E₁ : Set ℝ := E ∩ Set.Iic t₀
  let E₂ : Set ℝ := E ∩ Set.Ioi t₀
  have hE₁ : MeasurableSet E₁ := hE.inter measurableSet_Iic
  have hE₂ : MeasurableSet E₂ := hE.inter measurableSet_Ioi
  have hdisj : Disjoint E₁ E₂ :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.2
  have hEq : E = E₁ ∪ E₂ := by
    ext x
    simp only [E₁, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    exact ⟨fun hx ↦ (le_or_gt x t₀).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
      by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx⟩
  have hsplit₁ : (gaussianReal μ₁ v).real E =
      (gaussianReal μ₁ v).real E₁ + (gaussianReal μ₁ v).real E₂ := by
    rw [hEq, measureReal_union hdisj hE₂]
  have hsplit₂ : (gaussianReal μ₂ v).real E =
      (gaussianReal μ₂ v).real E₁ + (gaussianReal μ₂ v).real E₂ := by
    rw [hEq, measureReal_union hdisj hE₂]
  have hreal_int : ∀ m : ℝ, ∀ s : Set ℝ, MeasurableSet s →
      (gaussianReal m v).real s = ∫ x in s, gaussianPDFReal m v x := by
    intro m s hs
    rw [measureReal_def, gaussianReal_apply_eq_integral m hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun _ _ ↦ gaussianPDFReal_nonneg m v _)]
  have h1 : (gaussianReal μ₁ v).real E₁ ≤ Real.exp ε * (gaussianReal μ₂ v).real E₁ := by
    rw [hreal_int μ₁ E₁ hE₁, hreal_int μ₂ E₁ hE₁, ← integral_const_mul]
    exact setIntegral_mono_on (integrable_gaussianPDFReal μ₁ v).integrableOn
      ((integrable_gaussianPDFReal μ₂ v).const_mul (Real.exp ε)).integrableOn hE₁
      fun x hx ↦ gaussianPDFReal_le_exp_mul_of_le' hσ hμ hx.2
  have h2 : (gaussianReal μ₁ v).real E₂ - Real.exp ε * (gaussianReal μ₂ v).real E₂ ≤
      analyticGaussianLHS |μ₁ - μ₂| ε σ := by
    have hset : ∫ x in E₂, (gaussianPDFReal μ₁ v x - Real.exp ε * gaussianPDFReal μ₂ v x) ≤
        ∫ x in Set.Ioi t₀, (gaussianPDFReal μ₁ v x - Real.exp ε * gaussianPDFReal μ₂ v x) := by
      refine setIntegral_mono_set
        ((integrable_gaussianPDFReal μ₁ v).sub
          ((integrable_gaussianPDFReal μ₂ v).const_mul (Real.exp ε))).integrableOn
        ?_ Set.inter_subset_right.eventuallySubset
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_
      have hge := exp_mul_gaussianPDFReal_le_of_ge' hσ hμ (le_of_lt hx)
      change 0 ≤ gaussianPDFReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x -
        Real.exp ε * gaussianPDFReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x
      linarith
    have hsub_E₂ : (gaussianReal μ₁ v).real E₂ - Real.exp ε * (gaussianReal μ₂ v).real E₂ =
        ∫ x in E₂, (gaussianPDFReal μ₁ v x - Real.exp ε * gaussianPDFReal μ₂ v x) := by
      rw [hreal_int μ₁ E₂ hE₂, hreal_int μ₂ E₂ hE₂, ← integral_const_mul,
        ← integral_sub (integrable_gaussianPDFReal μ₁ v).integrableOn
          ((integrable_gaussianPDFReal μ₂ v).const_mul (Real.exp ε)).integrableOn]
    have hsub_Ioi : ∫ x in Set.Ioi t₀,
        (gaussianPDFReal μ₁ v x - Real.exp ε * gaussianPDFReal μ₂ v x) =
        analyticGaussianLHS |μ₁ - μ₂| ε σ := by
      rw [integral_sub (integrable_gaussianPDFReal μ₁ v).integrableOn
          ((integrable_gaussianPDFReal μ₂ v).const_mul (Real.exp ε)).integrableOn,
        integral_const_mul, ← hreal_int μ₁ (Set.Ioi t₀) measurableSet_Ioi,
        ← hreal_int μ₂ (Set.Ioi t₀) measurableSet_Ioi]
      dsimp only [v]
      rw [measureReal_gaussianReal_Ioi_eq_gaussianQ' hσ t₀,
        measureReal_gaussianReal_Ioi_eq_gaussianQ' hσ t₀]
      have hdiff : 0 < μ₁ - μ₂ := sub_pos.mpr hμ
      have ha1 : (t₀ - μ₁) / σ = ε * σ / |μ₁ - μ₂| - |μ₁ - μ₂| / (2 * σ) := by
        rw [abs_of_pos hdiff]; dsimp only [t₀]; field_simp [hσ.ne', hdiff.ne']; ring
      have ha2 : (t₀ - μ₂) / σ = ε * σ / |μ₁ - μ₂| + |μ₁ - μ₂| / (2 * σ) := by
        rw [abs_of_pos hdiff]; dsimp only [t₀]; field_simp [hσ.ne', hdiff.ne']; ring
      rw [ha1, ha2, ← analyticGaussianLHS_eq_gaussianQ]
    rwa [hsub_E₂, ← hsub_Ioi]
  calc
    (gaussianReal μ₁ v).real E
      = (gaussianReal μ₁ v).real E₁ + (gaussianReal μ₁ v).real E₂ := hsplit₁
    _ ≤ Real.exp ε * (gaussianReal μ₂ v).real E₁ +
          (Real.exp ε * (gaussianReal μ₂ v).real E₂ + analyticGaussianLHS |μ₁ - μ₂| ε σ) := by
        linarith
    _ = Real.exp ε * ((gaussianReal μ₂ v).real E₁ + (gaussianReal μ₂ v).real E₂) +
          analyticGaussianLHS |μ₁ - μ₂| ε σ := by ring
    _ = Real.exp ε * (gaussianReal μ₂ v).real E + analyticGaussianLHS |μ₁ - μ₂| ε σ := by
        rw [← hsplit₂]

/-- **Balle–Wang 1D Gaussian Tail Bound**: for any `σ > 0`, `μ₁ ≠ μ₂`, `ε ∈ ℝ`, and measurable
`E ⊆ ℝ`, `𝒩(μ₁, σ²)(E) ≤ e^ε 𝒩(μ₂, σ²)(E) + analyticGaussianLHS |μ₁ - μ₂| ε σ`, with
equality at the half-line `{x | (x - μ₁)² - (x - μ₂)² ≤ -2 σ² ε}`. -/
theorem measureReal_gaussianReal_le_analyticGaussianLHS {μ₁ μ₂ σ : ℝ} (ε : ℝ) (hσ : 0 < σ)
    (hne : μ₁ ≠ μ₂) {E : Set ℝ} (hE : MeasurableSet E) :
    (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real E ≤
      Real.exp ε * (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real E +
        analyticGaussianLHS |μ₁ - μ₂| ε σ := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let E' : Set ℝ := (fun x : ℝ ↦ -x) ⁻¹' E
    have hE' : MeasurableSet E' := measurable_neg hE
    have hspec :=
      measureReal_gaussianReal_le_analyticGaussianLHS_of_lt ε hσ (neg_lt_neg hlt) hE'
    have hm1 : (gaussianReal (-μ₁) v).real E' = (gaussianReal μ₁ v).real E := by
      rw [← map_measureReal_apply measurable_neg hE, gaussianReal_map_neg, neg_neg]
    have hm2 : (gaussianReal (-μ₂) v).real E' = (gaussianReal μ₂ v).real E := by
      rw [← map_measureReal_apply measurable_neg hE, gaussianReal_map_neg, neg_neg]
    have habs : |-μ₁ - -μ₂| = |μ₁ - μ₂| := by
      rw [show -μ₁ - -μ₂ = -(μ₁ - μ₂) by ring, abs_neg]
    rwa [hm1, hm2, habs] at hspec
  · exact measureReal_gaussianReal_le_analyticGaussianLHS_of_lt ε hσ hgt hE

/-- **Balle–Wang Analytic Gaussian Mechanism Theorem (1D)**: if `|μ₁ - μ₂| ≤ Δ₂`, `0 ≤ ε`, and
`SatisfiesAnalyticGaussian Δ₂ ε δ σ`, then `𝒩(μ₁, σ²)` and `𝒩(μ₂, σ²)` are
`(ε, δ)`-indistinguishable. -/
theorem isApproxIndistinguishable_gaussianReal_of_satisfiesAnalyticGaussian
    {μ₁ μ₂ Δ₂ ε δ σ : ℝ} (hμ : |μ₁ - μ₂| ≤ Δ₂) (hε : 0 ≤ ε)
    (hsat : SatisfiesAnalyticGaussian Δ₂ ε δ σ) :
    IsApproxIndistinguishable ε δ
      (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  rcases hsat with ⟨hσ, hΔ, hlhs⟩
  by_cases hne : μ₁ = μ₂
  · subst hne
    have hδ : 0 ≤ δ := (analyticGaussianLHS_pos hΔ hσ).le.trans hlhs
    exact isApproxIndistinguishable_refl
      (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) hε hδ
  · have hpos : 0 < |μ₁ - μ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hmono : analyticGaussianLHS |μ₁ - μ₂| ε σ ≤ analyticGaussianLHS Δ₂ ε σ := by
      rcases eq_or_lt_of_le hμ with rfl | hlt
      · exact le_rfl
      · exact (strictMonoOn_analyticGaussianLHS hσ hpos hΔ hlt).le
    rw [isApproxIndistinguishable_iff]
    refine ⟨measure_ne_top _ _, measure_ne_top _ _, fun E hE ↦ ⟨?_, ?_⟩⟩
    · exact (measureReal_gaussianReal_le_analyticGaussianLHS ε hσ hne hE).trans
        (by linarith [hmono.trans hlhs])
    · have hrev := measureReal_gaussianReal_le_analyticGaussianLHS ε hσ (Ne.symm hne) hE
      rw [abs_sub_comm] at hrev
      exact hrev.trans (by linarith [hmono.trans hlhs])

/-- Exact necessity and sufficiency of Balle–Wang's Equation `\eqref{sigma}` in 1D when
`μ₁ ≠ μ₂`. -/
theorem isApproxIndistinguishable_gaussianReal_iff
    {μ₁ μ₂ ε δ σ : ℝ} (hσ : 0 < σ) (hne : μ₁ ≠ μ₂) (hε : 0 ≤ ε) :
    IsApproxIndistinguishable ε δ
      (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ↔
      analyticGaussianLHS |μ₁ - μ₂| ε σ ≤ δ := by
  constructor
  · intro hind
    rw [isApproxIndistinguishable_iff] at hind
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let t₀ : ℝ := (μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂)
      have hspec := (hind.2.2 (Set.Iio t₀) measurableSet_Iio).1
      have hm1 : (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iio t₀) =
          gaussianQ ((μ₁ - t₀) / σ) := by
        have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (-t₀) = Set.Iio t₀ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, neg_lt_neg_iff]
        rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Ioi,
          gaussianReal_map_neg, measureReal_gaussianReal_Ioi_eq_gaussianQ' hσ (-t₀)]
        congr 1; ring
      have hm2 : (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iio t₀) =
          gaussianQ ((μ₂ - t₀) / σ) := by
        have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (-t₀) = Set.Iio t₀ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, neg_lt_neg_iff]
        rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Ioi,
          gaussianReal_map_neg, measureReal_gaussianReal_Ioi_eq_gaussianQ' hσ (-t₀)]
        congr 1; ring
      rw [hm1, hm2] at hspec
      have hdiff : 0 < μ₂ - μ₁ := sub_pos.mpr hlt
      have habs : |μ₁ - μ₂| = μ₂ - μ₁ := by
        rw [abs_sub_comm, abs_of_pos hdiff]
      have ha1 : (μ₁ - t₀) / σ = ε * σ / |μ₁ - μ₂| - |μ₁ - μ₂| / (2 * σ) := by
        rw [habs]; dsimp only [t₀]; field_simp [hσ.ne', hdiff.ne']; ring
      have ha2 : (μ₂ - t₀) / σ = ε * σ / |μ₁ - μ₂| + |μ₁ - μ₂| / (2 * σ) := by
        rw [habs]; dsimp only [t₀]; field_simp [hσ.ne', hdiff.ne']; ring
      rw [ha1, ha2] at hspec
      rw [analyticGaussianLHS_eq_gaussianQ]
      linarith
    · let t₀ : ℝ := (μ₁ + μ₂) / 2 + ε * σ ^ 2 / (μ₁ - μ₂)
      have hspec := (hind.2.2 (Set.Ioi t₀) measurableSet_Ioi).1
      rw [measureReal_gaussianReal_Ioi_eq_gaussianQ' hσ t₀,
        measureReal_gaussianReal_Ioi_eq_gaussianQ' hσ t₀] at hspec
      have hdiff : 0 < μ₁ - μ₂ := sub_pos.mpr hgt
      have ha1 : (t₀ - μ₁) / σ = ε * σ / |μ₁ - μ₂| - |μ₁ - μ₂| / (2 * σ) := by
        rw [abs_of_pos hdiff]; dsimp only [t₀]; field_simp [hσ.ne', hdiff.ne']; ring
      have ha2 : (t₀ - μ₂) / σ = ε * σ / |μ₁ - μ₂| + |μ₁ - μ₂| / (2 * σ) := by
        rw [abs_of_pos hdiff]; dsimp only [t₀]; field_simp [hσ.ne', hdiff.ne']; ring
      rw [ha1, ha2] at hspec
      rw [analyticGaussianLHS_eq_gaussianQ]
      linarith
  · intro hlhs
    have hpos : 0 < |μ₁ - μ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact isApproxIndistinguishable_gaussianReal_of_satisfiesAnalyticGaussian
      le_rfl hε ⟨hσ, hpos, hlhs⟩

/-- Unconditional necessity and sufficiency of Balle–Wang's Equation `\eqref{sigma}` in 1D across
both identical (`μ₁ = μ₂`) and distinct (`μ₁ ≠ μ₂`) means. -/
theorem isApproxIndistinguishable_gaussianReal_iff_full
    {μ₁ μ₂ ε δ σ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    IsApproxIndistinguishable ε δ
      (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ↔
      (μ₁ = μ₂ ∧ 0 ≤ δ) ∨ (μ₁ ≠ μ₂ ∧ analyticGaussianLHS |μ₁ - μ₂| ε σ ≤ δ) := by
  by_cases hne : μ₁ = μ₂
  · subst hne
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    refine ⟨fun hind ↦ ?_, fun hδ ↦ isApproxIndistinguishable_refl _ hε hδ⟩
    rw [isApproxIndistinguishable_iff] at hind
    have h0 := (hind.2.2 ∅ MeasurableSet.empty).1
    simp only [measureReal_empty, mul_zero, zero_add] at h0
    exact h0
  · simp only [hne, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    exact isApproxIndistinguishable_gaussianReal_iff hσ hne hε

/-- `(ε, δ)`-Differential Privacy of the scalar Analytic Gaussian mechanism on `(Fin n → Z) → ℝ`.
-/
theorem isDifferentiallyPrivate_analyticGaussianScalar {Z : Type*} {n : ℕ}
    {q : (Fin n → Z) → ℝ} {Δ₂ ε δ σ : ℝ}
    (hq : HasScalarL1Sensitivity q Δ₂) (hε : 0 ≤ ε)
    (hsat : SatisfiesAnalyticGaussian Δ₂ ε δ σ) :
    IsApproxDPMechanism
      (fun D ↦ gaussianReal (q D) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ε δ := by
  rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
  intro D D' hadj
  exact isApproxIndistinguishable_gaussianReal_of_satisfiesAnalyticGaussian
    ((hasScalarL1Sensitivity_iff q Δ₂).mp hq D D' hadj) hε hsat

/-- Exact `(ε, δ)`-Differential Privacy equivalence for the scalar Analytic Gaussian mechanism
when sensitivity `Δ₂ > 0` is attained on an adjacent dataset pair `(D₀, D₀')`. -/
theorem isDifferentiallyPrivate_analyticGaussianScalar_iff {Z : Type*} {n : ℕ}
    {q : (Fin n → Z) → ℝ} {Δ₂ ε δ σ : ℝ}
    (hΔ : 0 < Δ₂) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hq : HasScalarL1Sensitivity q Δ₂)
    {D₀ D₀' : Fin n → Z} (hadj₀ : AdjacentDatasets D₀ D₀') (htight : |q D₀ - q D₀'| = Δ₂) :
    IsApproxDPMechanism
      (fun D ↦ gaussianReal (q D) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ε δ ↔
      SatisfiesAnalyticGaussian Δ₂ ε δ σ := by
  constructor
  · intro hdp
    rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff] at hdp
    have hind := hdp D₀ D₀' hadj₀
    have hne : q D₀ ≠ q D₀' := by
      intro heq
      rw [heq, sub_self, abs_zero] at htight
      linarith
    have hlhs := (isApproxIndistinguishable_gaussianReal_iff hσ hne hε).mp hind
    rw [htight] at hlhs
    exact ⟨hσ, hΔ, hlhs⟩
  · intro hsat
    exact isDifferentiallyPrivate_analyticGaussianScalar hq hε hsat

end AnalyticGaussian

end

end Papers.arxiv_2409_19060
