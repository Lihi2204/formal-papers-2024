module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tino Werner, "Robust Statistics meets
   elicitability: When fair model validation breaks down", arXiv:2405.09943,
   https://arxiv.org/abs/2405.09943v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09943.MeasureElicitability
public import PaperLib.Statistics.Robust.Contamination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2405_09943.Errata
public import Papers.arxiv_2405_09943.Preliminaries
public import Papers.arxiv_2405_09943.TrimmingAndSimulation
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.StrongLaw

/-!
# Contamination Breakdown, Trimmed Means, Oracle Thinning, and Clipped/Transformed Losses

Formalization of Sections 1.3, 3.1–3.3, and 6 of Tino Werner, *Robust Statistics meets
elicitability: When fair model validation breaks down* (`arXiv:2405.09943`):

1. **Cauchy contamination & body comparability (Sec. 1.3)**: `cauchyContaminatedLaw`, loss of
   moments, linear-regression squared-loss non-integrability, and mutual interval/density bounds
   between `gaussianReal 0 1` and `cauchyMeasure 0 1`.
2. **Mean elicitability breakdown & target mismatch (Sec. 3.1, Sec. 6)**: failure of `squaredLoss`
   and quadratically lower-bounded scores under `cauchyContaminatedLaw`, failure of
   `linearIdentFun` identifiability, and ideal-mean suboptimality under contaminated test data.
3. **Trimmed mean non-elicitability & trimmed test evaluation (Sec. 3.2)**: proof in Lean with
   standard axioms that `trimmedMeanSet α β` (`0 < α < β < 1`) fails `IsMeasureElicitable` and
   `IsMeasureIdentifiable` on `secondMomentMeasures`, plus Huber–trimming duality for
   `TauCeti.Probability.empiricalFiniteMeasure` and `trimmedTestMSE`.
4. **Oracle thinning, clipped losses & transforms (Sec. 3.3)**: `oracleThinnedLaw` self-normalized
   SLLN and preserved strict consistency vs. deterministic tail-trimming bias on
   `uniformMeasure 0 2`; `uniformNoiseMix` clipped-loss shift invariance;
   `Real.arctan ∘ squaredLoss` non-elicitability counterexample; and Cauchy non-integrability under
   affine transforms.

## Main declarations

- `cauchyContaminatedLaw`, `not_integrable_linearRegression_squaredLoss_cauchyContaminatedLaw`,
  `gaussianReal_and_cauchyMeasure_Ioo_pos`, `gaussianPDFReal_div_cauchyPDFReal_bounds_on_Icc`,
  `gaussianReal_cauchyMeasure_comparable_on_Icc`.
- `squaredLoss_not_isMeasureConsistent_of_mem_cauchyContaminatedLaw`,
  `ideal_mean_suboptimal_under_contamination`,
  `strictlyConsistent_mean_not_consistent_ideal_target`.
- `trimmedMean`, `trimmedMeanSet`, `trimmedMean_not_isMeasureElicitable`,
  `trimmedMean_not_isMeasureIdentifiable`,
  `empiricalFiniteMeasure_trimmed_mem_measureTrimmingSet`,
  `trimmedTestMSE_eq_integral_empiricalFiniteMeasure`.
- `oracleThinnedLaw`, `oracleThinnedSelfNormAvg_preserves_strict_consistency`,
  `uniformNoiseMix`, `clippedLoss_intercept_shift_invariant`,
  `arctan_squaredLoss_not_isMeasureConsistent_mean`,
  `not_integrable_affine_squaredLoss_cauchyContaminatedLaw`.

## Source correspondence

From `RobElic.tex`: Sec. 1.3 (lines 130–155), Sec. 3.1 (lines
224–231), Sec. 3.2 (lines 234–243), Sec. 3.3 (lines 249–270),
and Sec. 6 (line 555).

## Formalization Notes

None (the scaling discrepancy in the oracle cleaning example of Sec. 3.3 is formalized separately
in `Papers.arxiv_2405_09943.Errata`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2405_09943

/-! ### 1. Cauchy Contamination Breakdown and Body Non-Identifiability (Sec. 1.3) -/

section ContaminationAndBody

/-- Convex-contaminated real law `(1 - t) • F + t • cauchyMeasure x0 gamma`. -/
noncomputable def cauchyContaminatedLaw (t : ℝ) (F : Measure ℝ) (x0 : ℝ) (gamma : ℝ≥0) :
    Measure ℝ :=
  ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • cauchyMeasure x0 gamma

theorem cauchyContaminatedLaw_def (t : ℝ) (F : Measure ℝ) (x0 : ℝ) (gamma : ℝ≥0) :
    cauchyContaminatedLaw t F x0 gamma =
      ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • cauchyMeasure x0 gamma := rfl

/-- For `t ∈ [0, 1]` and a probability measure `F`, `cauchyContaminatedLaw t F x0 gamma` is a
probability measure. -/
theorem isProbabilityMeasure_cauchyContaminatedLaw {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (F : Measure ℝ) [IsProbabilityMeasure F] (x0 : ℝ) (gamma : ℝ≥0) :
    IsProbabilityMeasure (cauchyContaminatedLaw t F x0 gamma) := by
  rw [cauchyContaminatedLaw_def]
  exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
    (by rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one])
    F (cauchyMeasure x0 gamma)

/-- For `t ∈ [0, 1]`, `cauchyContaminatedLaw t F x0 gamma` belongs to Huber's neighborhood. -/
theorem cauchyContaminatedLaw_mem_contaminationNeighborhood {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (F : Measure ℝ) [IsProbabilityMeasure F] (x0 : ℝ) (gamma : ℝ≥0) :
    cauchyContaminatedLaw t F x0 gamma ∈ ProbabilityTheory.contaminationNeighborhood t F := by
  have hprob := isProbabilityMeasure_cauchyContaminatedLaw ht F x0 gamma
  rw [ProbabilityTheory.mem_contaminationNeighborhood_iff]
  exact ⟨hprob, cauchyMeasure x0 gamma, inferInstance, cauchyContaminatedLaw_def t F x0 gamma⟩

/-- For `t ∈ [0, 1]`, `cauchyContaminatedLaw t F x0 gamma` lies in `convexContaminationBall F t`.
-/
theorem cauchyContaminatedLaw_mem_convexContaminationBall {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (F : Measure ℝ) [IsProbabilityMeasure F] (x0 : ℝ) (gamma : ℝ≥0) :
    cauchyContaminatedLaw t F x0 gamma ∈ convexContaminationBall F t := by
  rw [convexContaminationBall_eq_contaminationNeighborhood F ht]
  exact cauchyContaminatedLaw_mem_contaminationNeighborhood ht F x0 gamma

/-- For `0 < t` and `gamma ≠ 0`, `cauchyContaminatedLaw t F x0 gamma` has no finite first moment.
-/
theorem not_integrable_id_cauchyContaminatedLaw (F : Measure ℝ) {t : ℝ} (ht : 0 < t)
    (x0 : ℝ) {gamma : ℝ≥0} (hgamma : gamma ≠ 0) :
    ¬ Integrable id (cauchyContaminatedLaw t F x0 gamma) := by
  rw [cauchyContaminatedLaw_def]
  exact Statistics.not_integrable_id_convexMix_cauchyMeasure F ht x0 hgamma

/-- For `0 < t` and `gamma ≠ 0`, `cauchyContaminatedLaw t F x0 gamma` has no finite second moment
around any center `c : ℝ`. -/
theorem not_integrable_sq_sub_cauchyContaminatedLaw (F : Measure ℝ) {t : ℝ} (ht : 0 < t)
    (x0 : ℝ) {gamma : ℝ≥0} (hgamma : gamma ≠ 0) (c : ℝ) :
    ¬ Integrable (fun y : ℝ ↦ (y - c) ^ 2) (cauchyContaminatedLaw t F x0 gamma) := by
  rw [cauchyContaminatedLaw_def]
  exact Statistics.not_integrable_sq_sub_convexMix_cauchyMeasure F ht x0 hgamma c

private lemma sfinite_cauchyContaminatedLaw (t : ℝ) (F : Measure ℝ) [SFinite F] (x0 : ℝ)
    (gamma : ℝ≥0) : SFinite (cauchyContaminatedLaw t F x0 gamma) := by
  rw [cauchyContaminatedLaw_def]; infer_instance

/-- **Linear regression squared-loss breakdown**: under contaminated noise
`F_t = cauchyContaminatedLaw t F x0 gamma` (`0 < t`, `gamma ≠ 0`), the squared test loss
`((⟪X, β⟫ + ε) - ⟪X, βHat⟫)^2` is not integrable on `P_X.prod F_t` for any probability
predictor law `P_X` and any estimate `βHat`. -/
theorem not_integrable_linearRegression_squaredLoss_cauchyContaminatedLaw {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (F : Measure ℝ) [SFinite F] {t : ℝ} (ht : 0 < t) (x0 : ℝ) {gamma : ℝ≥0}
    (hgamma : gamma ≠ 0) (β βHat : EuclideanSpace ℝ (Fin p)) :
    ¬ Integrable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ ((⟪q.1, β⟫ + q.2) - ⟪q.1, βHat⟫) ^ 2)
      (P_X.prod (cauchyContaminatedLaw t F x0 gamma)) := by
  have : SFinite (cauchyContaminatedLaw t F x0 gamma) :=
    sfinite_cauchyContaminatedLaw t F x0 gamma
  intro hint
  obtain ⟨x, hx⟩ := hint.prod_right_ae.exists
  have hsub : (fun y : ℝ ↦ ((⟪x, β⟫ + y) - ⟪x, βHat⟫) ^ 2) =
      fun y : ℝ ↦ (y - (⟪x, βHat⟫ - ⟪x, β⟫)) ^ 2 := by ext y; ring
  rw [hsub] at hx
  exact not_integrable_sq_sub_cauchyContaminatedLaw F ht x0 hgamma (⟪x, βHat⟫ - ⟪x, β⟫) hx

/-- Even for the true parameter vector `βHat = β`, the linear regression squared test loss is not
integrable under Cauchy-contaminated noise. -/
theorem not_integrable_linearRegression_squaredLoss_cauchyContaminatedLaw_self {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (F : Measure ℝ) [SFinite F] {t : ℝ} (ht : 0 < t) (x0 : ℝ) {gamma : ℝ≥0}
    (hgamma : gamma ≠ 0) (β : EuclideanSpace ℝ (Fin p)) :
    ¬ Integrable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ ((⟪q.1, β⟫ + q.2) - ⟪q.1, β⟫) ^ 2)
      (P_X.prod (cauchyContaminatedLaw t F x0 gamma)) :=
  not_integrable_linearRegression_squaredLoss_cauchyContaminatedLaw P_X F ht x0 hgamma β β

/-- Concrete benchmark breakdown: under `F_t = 0.95 N(0, 1) + 0.05 Cauchy(0, 1)`, the regression
squared test loss is not integrable for any predictor distribution `P_X` and any `βHat`. -/
theorem not_integrable_linearRegression_squaredLoss_benchmark {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (β βHat : EuclideanSpace ℝ (Fin p)) :
    ¬ Integrable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ ((⟪q.1, β⟫ + q.2) - ⟪q.1, βHat⟫) ^ 2)
      (P_X.prod (cauchyContaminatedLaw (1 / 20) (gaussianReal 0 1) 0 1)) :=
  not_integrable_linearRegression_squaredLoss_cauchyContaminatedLaw
    P_X (gaussianReal 0 1) (by norm_num) 0 one_ne_zero β βHat

/-- Every nonempty open interval `(a, b)` receives strictly positive probability under any
nondegenerate Gaussian measure. -/
theorem gaussianReal_Ioo_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal m v (Set.Ioo a b) := by
  have h := TauCeti.Probability.gaussianReal_preimage_Ioo_pos m hv
    (EReal.coe_lt_coe_iff.2 hab)
  rwa [EReal.preimage_coe_Ioo] at h

/-- Every nonempty open interval `(a, b)` receives strictly positive probability under any
nondegenerate Cauchy measure. -/
theorem cauchyMeasure_Ioo_pos (x0 : ℝ) {gamma : ℝ≥0} (hgamma : gamma ≠ 0) {a b : ℝ}
    (hab : a < b) : 0 < cauchyMeasure x0 gamma (Set.Ioo a b) := by
  by_contra h0
  have hzero : cauchyMeasure x0 gamma (Set.Ioo a b) = 0 := le_antisymm (not_lt.mp h0) bot_le
  rw [cauchyMeasure_of_scale_ne_zero x0 hgamma, withDensity_apply' _ (Set.Ioo a b)] at hzero
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), cauchyPDF x0 gamma x = 0 :=
    (lintegral_eq_zero_iff (measurable_cauchyPDF x0 gamma)).mp hzero
  have hne : (volume.restrict (Set.Ioo a b)) ≠ 0 := by
    intro heq
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) heq
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioo] at h1
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h1
  have : NeZero (volume.restrict (Set.Ioo a b)) := ⟨hne⟩
  obtain ⟨x, hx⟩ := hae.exists
  have hpos := ENNReal.ofReal_pos.mpr (cauchyPDF_pos x0 hgamma x)
  rw [← cauchyPDF_def, hx] at hpos
  exact lt_irrefl _ hpos

/-- **Body overlap**: `gaussianReal 0 1` and `cauchyMeasure 0 1` both assign strictly positive mass
(and real probability) to every nonempty open interval `(a, b)`. -/
theorem gaussianReal_and_cauchyMeasure_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Set.Ioo a b) ∧ 0 < cauchyMeasure 0 1 (Set.Ioo a b) ∧
      0 < (gaussianReal 0 1).real (Set.Ioo a b) ∧
      0 < (cauchyMeasure 0 1).real (Set.Ioo a b) := by
  have hg := gaussianReal_Ioo_pos 0 one_ne_zero hab
  have hc := cauchyMeasure_Ioo_pos 0 one_ne_zero hab
  exact ⟨hg, hc, ENNReal.toReal_pos hg.ne' (measure_ne_top _ _),
    ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)⟩

/-- **Body comparability (density ratio bounds)**: on any compact interval `[a, b]`, the density
ratio `gaussianPDFReal 0 1 y / cauchyPDFReal 0 1 y` is uniformly bounded above and away from zero.
-/
theorem gaussianPDFReal_div_cauchyPDFReal_bounds_on_Icc (a b : ℝ) :
    let R := max |a| |b|
    let m := √(Real.pi / 2) * Real.exp (-R ^ 2 / 2)
    let M := √(Real.pi / 2) * (R ^ 2 + 1)
    0 < m ∧ m ≤ M ∧
      ∀ y ∈ Set.Icc a b,
        m ≤ gaussianPDFReal 0 1 y / cauchyPDFReal 0 1 y ∧
        gaussianPDFReal 0 1 y / cauchyPDFReal 0 1 y ≤ M ∧
        m * cauchyPDFReal 0 1 y ≤ gaussianPDFReal 0 1 y ∧
        gaussianPDFReal 0 1 y ≤ M * cauchyPDFReal 0 1 y := by
  dsimp only
  set R := max |a| |b|
  set m := √(Real.pi / 2) * Real.exp (-R ^ 2 / 2)
  set M := √(Real.pi / 2) * (R ^ 2 + 1)
  have hsqrt_pos : 0 < √(Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have hm_pos : 0 < m := mul_pos hsqrt_pos (Real.exp_pos _)
  have hexp_le_one : Real.exp (-R ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg R)) (by norm_num)
  refine ⟨hm_pos, mul_le_mul_of_nonneg_left (hexp_le_one.trans
    (by linarith [sq_nonneg R])) hsqrt_pos.le, fun y hy ↦ ?_⟩
  have hy_abs : |y| ≤ R := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hy.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hy.2]⟩
  have hy_sq : y ^ 2 ≤ R ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg y, hy_abs]) hy_abs
  have hc_pos : 0 < cauchyPDFReal 0 1 y := cauchyPDF_pos 0 one_ne_zero y
  have hratio_eq : gaussianPDFReal 0 1 y / cauchyPDFReal 0 1 y =
      √(Real.pi / 2) * (y ^ 2 + 1) * Real.exp (-y ^ 2 / 2) := by
    rw [gaussianPDFReal_def, cauchyPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, one_pow]
    have hsqrt_rel : (√(2 * Real.pi))⁻¹ * Real.pi = √(Real.pi / 2) := by
      have h1 : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) Real.pi
      have h2 : √(Real.pi / 2) = √Real.pi / √2 := Real.sqrt_div Real.pi_pos.le 2
      have hpi_sq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hsp : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      calc (√(2 * Real.pi))⁻¹ * Real.pi
          = (√2 * √Real.pi)⁻¹ * (√Real.pi * √Real.pi) := by rw [h1, hpi_sq]
        _ = √Real.pi / √2 := by field_simp [hs2, hsp]
        _ = √(Real.pi / 2) := h2.symm
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) / (Real.pi⁻¹ * (y ^ 2 + 1)⁻¹)
        = ((√(2 * Real.pi))⁻¹ * Real.pi) * (y ^ 2 + 1) * Real.exp (-y ^ 2 / 2) := by
          field_simp [Real.pi_pos.ne']
      _ = √(Real.pi / 2) * (y ^ 2 + 1) * Real.exp (-y ^ 2 / 2) := by rw [hsqrt_rel]
  have hexp_ge : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-y ^ 2 / 2) := by
    rw [Real.exp_le_exp]; linarith
  have hexp_le : Real.exp (-y ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) (by norm_num)
  have hlo : m ≤ gaussianPDFReal 0 1 y / cauchyPDFReal 0 1 y := by
    rw [hratio_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
    calc Real.exp (-R ^ 2 / 2) = 1 * Real.exp (-R ^ 2 / 2) := (one_mul _).symm
      _ ≤ (y ^ 2 + 1) * Real.exp (-y ^ 2 / 2) :=
        mul_le_mul (by linarith [sq_nonneg y]) hexp_ge (Real.exp_pos _).le (by positivity)
  have hhi : gaussianPDFReal 0 1 y / cauchyPDFReal 0 1 y ≤ M := by
    rw [hratio_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
    calc (y ^ 2 + 1) * Real.exp (-y ^ 2 / 2) ≤ (R ^ 2 + 1) * 1 :=
          mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
      _ = R ^ 2 + 1 := mul_one _
  exact ⟨hlo, hhi, (le_div_iff₀ hc_pos).mp hlo, (div_le_iff₀ hc_pos).mp hhi⟩

/-- **Body comparability at the measure level**: on every compact interval `[a, b]`,
`gaussianReal 0 1` and `cauchyMeasure 0 1` are mutually bounded up to positive constants on all
measurable sets `B ⊆ [a, b]`. -/
theorem gaussianReal_cauchyMeasure_comparable_on_Icc (a b : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ B, MeasurableSet B → B ⊆ Set.Icc a b →
        ENNReal.ofReal m * cauchyMeasure 0 1 B ≤ gaussianReal 0 1 B ∧
        gaussianReal 0 1 B ≤ ENNReal.ofReal M * cauchyMeasure 0 1 B := by
  obtain ⟨hm_pos, hm_le_M, hpt⟩ := gaussianPDFReal_div_cauchyPDFReal_bounds_on_Icc a b
  refine ⟨_, _, hm_pos, hm_le_M, fun B hBm hB ↦ ?_⟩
  rw [gaussianReal_apply 0 one_ne_zero B, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    withDensity_apply' _ B]
  constructor
  · rw [← lintegral_const_mul _ (measurable_cauchyPDF 0 1)]
    refine setLIntegral_mono_ae' hBm (ae_of_all _ fun y hy ↦ ?_)
    rw [cauchyPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul hm_pos.le]
    exact ENNReal.ofReal_le_ofReal (hpt y (hB hy)).2.2.1
  · rw [← lintegral_const_mul _ (measurable_cauchyPDF 0 1)]
    refine setLIntegral_mono_ae' hBm (ae_of_all _ fun y hy ↦ ?_)
    rw [cauchyPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul (hm_pos.le.trans hm_le_M)]
    exact ENNReal.ofReal_le_ofReal (hpt y (hB hy)).2.2.2

end ContaminationAndBody

/-! ### 2. Mean Elicitability Failure Under Contamination and Target Mismatch (Sec. 3.1, Sec. 6) -/

section ContaminationMeanMismatch

/-- `squaredLoss` fails measure consistency on any family containing a nontrivial
Cauchy-contaminated distribution `cauchyContaminatedLaw t F x0 gamma` (`0 < t`, `gamma ≠ 0`). -/
theorem squaredLoss_not_isMeasureConsistent_of_mem_cauchyContaminatedLaw
    {ℱ : Set (Measure ℝ)} (T : Measure ℝ → Set ℝ) {F : Measure ℝ} {t : ℝ} (ht : 0 < t)
    {x0 : ℝ} {gamma : ℝ≥0} (hgamma : gamma ≠ 0)
    (hmem : cauchyContaminatedLaw t F x0 gamma ∈ ℱ) :
    ¬ Statistics.IsMeasureConsistent ℱ T (fun p : ℝ × ℝ ↦ squaredLoss p.2 p.1) := by
  intro hcons
  have hint := ((Statistics.isMeasureConsistent_iff.mp hcons).2 _ hmem 0).1
  simp only [squaredLoss_apply] at hint
  exact not_integrable_sq_sub_cauchyContaminatedLaw F ht x0 hgamma 0 hint

/-- Curried `squaredLoss` fails consistency (`isConsistentFor`) on any family containing
`cauchyContaminatedLaw t F x0 gamma` (`0 < t`, `gamma ≠ 0`). -/
theorem squaredLoss_not_isConsistentFor_of_mem_cauchyContaminatedLaw
    {ℱ : Set (Measure ℝ)} (T : Measure ℝ → Set ℝ) {F : Measure ℝ} {t : ℝ} (ht : 0 < t)
    {x0 : ℝ} {gamma : ℝ≥0} (hgamma : gamma ≠ 0)
    (hmem : cauchyContaminatedLaw t F x0 gamma ∈ ℱ) :
    ¬ isConsistentFor ℱ T (fun yHat y ↦ squaredLoss y yHat) :=
  squaredLoss_not_isMeasureConsistent_of_mem_cauchyContaminatedLaw T ht hgamma hmem

/-- `squaredLoss` fails strict consistency on any family containing `cauchyContaminatedLaw`. -/
theorem squaredLoss_not_isMeasureStrictlyConsistent_of_mem_cauchyContaminatedLaw
    {ℱ : Set (Measure ℝ)} (T : Measure ℝ → Set ℝ) {F : Measure ℝ} {t : ℝ} (ht : 0 < t)
    {x0 : ℝ} {gamma : ℝ≥0} (hgamma : gamma ≠ 0)
    (hmem : cauchyContaminatedLaw t F x0 gamma ∈ ℱ) :
    ¬ Statistics.IsMeasureStrictlyConsistent ℱ T (fun p : ℝ × ℝ ↦ squaredLoss p.2 p.1) :=
  fun hs ↦ squaredLoss_not_isMeasureConsistent_of_mem_cauchyContaminatedLaw T ht hgamma hmem
    hs.isMeasureConsistent

/-- Any scoring function quadratically lower-bounded at some prediction `x₀` fails consistency
on any family containing `cauchyContaminatedLaw t F x0 gamma` (`0 < t`, `gamma ≠ 0`). -/
theorem not_isMeasureConsistent_of_quadLowerBound_of_mem_cauchyContaminatedLaw
    {ℱ : Set (Measure ℝ)} (T : Measure ℝ → Set ℝ) {s : ℝ × ℝ → ℝ}
    {x₀ c C : ℝ} (hc : 0 < c) (hlb : ∀ y : ℝ, c * (y - x₀) ^ 2 ≤ ‖s (x₀, y)‖ + C)
    {F : Measure ℝ} {t : ℝ} (ht : 0 < t) {x0 : ℝ} {gamma : ℝ≥0} (hgamma : gamma ≠ 0)
    (hmem : cauchyContaminatedLaw t F x0 gamma ∈ ℱ) :
    ¬ Statistics.IsMeasureConsistent ℱ T s := by
  intro hcons
  have hint := ((Statistics.isMeasureConsistent_iff.mp hcons).2 _ hmem x₀).1
  rw [cauchyContaminatedLaw_def] at hint
  have hsmul : Integrable (fun y : ℝ ↦ s (x₀, y)) (ENNReal.ofReal t • cauchyMeasure x0 gamma) :=
    hint.mono_measure (Measure.le_add_left le_rfl)
  have hc0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hintC : Integrable (fun y : ℝ ↦ s (x₀, y)) (cauchyMeasure x0 gamma) :=
    (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).mp hsmul
  have hsq : Integrable (fun y : ℝ ↦ (y - x₀) ^ 2) (cauchyMeasure x0 gamma) := by
    refine ((hintC.norm.add (integrable_const C)).const_mul c⁻¹).mono'
      (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    rw [show (y - x₀) ^ 2 = c⁻¹ * (c * (y - x₀) ^ 2) by field_simp [hc.ne']]
    exact mul_le_mul_of_nonneg_left (hlb y) (inv_nonneg.mpr hc.le)
  exact Statistics.not_integrable_sq_cauchyMeasure x0 hgamma x₀ hsq

/-- The linear moment function `v (x, y) = x - y` fails strict identifiability on any family
containing `cauchyContaminatedLaw t F x0 gamma` (`0 < t`, `gamma ≠ 0`). -/
theorem linearIdentFun_not_isMeasureStrictlyIdentifiable_of_mem_cauchyContaminatedLaw
    {ℱ : Set (Measure ℝ)} (T : Measure ℝ → Set ℝ) {F : Measure ℝ} {t : ℝ} (ht : 0 < t)
    {x0 : ℝ} {gamma : ℝ≥0} (hgamma : gamma ≠ 0)
    (hmem : cauchyContaminatedLaw t F x0 gamma ∈ ℱ) :
    ¬ Statistics.IsMeasureStrictlyIdentifiable ℱ T (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
  intro hv
  have hint := hv.integrable hmem 0
  have heq : (id : ℝ → ℝ) = fun y ↦ -((0 : ℝ) - y) := by ext y; simp
  exact not_integrable_id_cauchyContaminatedLaw F ht x0 hgamma (heq ▸ hint.neg)

/-- Mean of a convex mixture `F_t = (1 - t) • F + t • G` of second-moment probability measures.
-/
theorem integral_id_convexMix_eq {F G : Measure ℝ} (hF : F ∈ secondMomentMeasures)
    (hG : G ∈ secondMomentMeasures) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y : ℝ, y ∂(ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • G) =
      (1 - t) * ∫ y, y ∂F + t * ∫ y, y ∂G := by
  have hF1 := integrable_id_of_mem_secondMomentMeasures hF
  have hG1 := integrable_id_of_mem_secondMomentMeasures hG
  rw [integral_add_measure (hF1.smul_measure ENNReal.ofReal_ne_top)
      (hG1.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1]

/-- When `t ∈ (0, 1]` and `E_G[Y] ≠ E_F[Y]`, the contaminated mean `E_{F_t}[Y]` differs from the
ideal mean `E_F[Y]`. -/
theorem integral_id_convexMix_ne_of_ne {F G : Measure ℝ} (hF : F ∈ secondMomentMeasures)
    (hG : G ∈ secondMomentMeasures) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hne : ∫ y, y ∂G ≠ ∫ y, y ∂F) :
    ∫ y : ℝ, y ∂(ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • G) ≠ ∫ y, y ∂F := by
  rw [integral_id_convexMix_eq hF hG ⟨ht.1.le, ht.2⟩]
  intro heq
  have hmul : t * (∫ y, y ∂G - ∫ y, y ∂F) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with ht0 | hdiff0
  · exact ht.1.ne' ht0
  · exact hne (sub_eq_zero.mp hdiff0)

/-- **Target mismatch / ideal-mean suboptimality (Sec. 3.1, Sec. 6)**: if
`F, G ∈ secondMomentMeasures` have distinct means and `t ∈ (0, 1]`, then
`F_t := (1 - t) • F + t • G` lies in `secondMomentMeasures` and any loss `L` strictly consistent
for `Statistics.meanMeasureSet` on `secondMomentMeasures` assigns strictly smaller expected risk
under `F_t` to `E_{F_t}[Y]` than to the ideal target `E_F[Y]`. -/
theorem ideal_mean_suboptimal_under_contamination {F G : Measure ℝ}
    (hF : F ∈ secondMomentMeasures) (hG : G ∈ secondMomentMeasures) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hne : ∫ y, y ∂G ≠ ∫ y, y ∂F)
    {L : ℝ × ℝ → ℝ}
    (hL : Statistics.IsMeasureStrictlyConsistent secondMomentMeasures Statistics.meanMeasureSet L) :
    let F_t := ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • G
    F_t ∈ secondMomentMeasures ∧ ∫ y, y ∂F_t ≠ ∫ y, y ∂F ∧
      ∫ y, L (∫ u, u ∂F_t, y) ∂F_t < ∫ y, L (∫ u, u ∂F, y) ∂F_t := by
  dsimp only
  have hFt : ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • G ∈ secondMomentMeasures := by
    simpa only [sub_sub_cancel] using
      convexMix_mem_secondMomentMeasures (sub_nonneg.mpr ht.2) (by linarith [ht.1]) hF hG
  have hne_t := integral_id_convexMix_ne_of_ne hF hG ht hne
  refine ⟨hFt, hne_t, hL.expectedScore_lt hFt rfl ?_⟩
  simpa [Statistics.mem_meanMeasureSet_iff] using hne_t.symm

/-- Exact squared-loss risk gap under target mismatch:
`E_{F_t}[(Y - E_F[Y])^2] - E_{F_t}[(Y - E_{F_t}[Y])^2] = t^2 (E_G[Y] - E_F[Y])^2 > 0`. -/
theorem ideal_mean_squaredLoss_gap_under_contamination {F G : Measure ℝ}
    (hF : F ∈ secondMomentMeasures) (hG : G ∈ secondMomentMeasures) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hne : ∫ y, y ∂G ≠ ∫ y, y ∂F) :
    let F_t := ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • G
    ∫ y, squaredLoss y (∫ u, u ∂F) ∂F_t - ∫ y, squaredLoss y (∫ u, u ∂F_t) ∂F_t =
      t ^ 2 * (∫ y, y ∂G - ∫ y, y ∂F) ^ 2 ∧
    0 < ∫ y, squaredLoss y (∫ u, u ∂F) ∂F_t - ∫ y, squaredLoss y (∫ u, u ∂F_t) ∂F_t := by
  dsimp only
  set F_t := ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • G
  have hFt : F_t ∈ secondMomentMeasures := by
    simpa only [F_t, sub_sub_cancel] using
      convexMix_mem_secondMomentMeasures (sub_nonneg.mpr ht.2) (by linarith [ht.1]) hF hG
  have hsub := integral_squaredLoss_sub hFt (∫ u, u ∂F_t) (∫ u, u ∂F)
  rw [sub_self, zero_pow two_ne_zero, sub_zero] at hsub
  have hmean : ∫ u, u ∂F - ∫ u, u ∂F_t = -t * (∫ y, y ∂G - ∫ y, y ∂F) := by
    rw [integral_id_convexMix_eq hF hG ⟨ht.1.le, ht.2⟩]; ring
  rw [hmean, show (-t * (∫ y, y ∂G - ∫ y, y ∂F)) ^ 2 =
    t ^ 2 * (∫ y, y ∂G - ∫ y, y ∂F) ^ 2 by ring] at hsub
  refine ⟨hsub, ?_⟩
  rw [hsub]
  exact mul_pos (sq_pos_of_pos ht.1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

/-- Under contamination `F_t`, any loss strictly consistent for `meanMeasureSet` fails to be
consistent on `{F_t}` for the ideal target functional `P ↦ meanMeasureSet F`. -/
theorem strictlyConsistent_mean_not_consistent_ideal_target {F G : Measure ℝ}
    (hF : F ∈ secondMomentMeasures) (hG : G ∈ secondMomentMeasures) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hne : ∫ y, y ∂G ≠ ∫ y, y ∂F)
    {L : ℝ × ℝ → ℝ}
    (hL : Statistics.IsMeasureStrictlyConsistent secondMomentMeasures Statistics.meanMeasureSet L) :
    let F_t := ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • G
    ¬ Statistics.IsMeasureConsistent {F_t} (fun _ ↦ Statistics.meanMeasureSet F) L := by
  intro F_t hcons
  have hsub := (ideal_mean_suboptimal_under_contamination hF hG ht hne hL).2.2
  have hle := ((Statistics.isMeasureConsistent_iff.mp hcons).2 F_t (Set.mem_singleton F_t)
    (∫ u, u ∂F_t)).2 (∫ u, u ∂F) rfl
  linarith

end ContaminationMeanMismatch

/-! ### 3. Trimmed Mean Non-Elicitability and Trimmed Test Evaluation (Sec. 3.2) -/

section TrimmedMeanAndTrimming

/-- `(α, β)`-trimmed mean (range value at risk / RVaR):
`(β - α)⁻¹ * ∫ u in Ioo α β, P.quantile u ∂volume`. -/
noncomputable def trimmedMean (α β : ℝ) (P : Measure ℝ) : ℝ :=
  (β - α)⁻¹ * ∫ u in Set.Ioo α β, P.quantile u ∂volume

theorem trimmedMean_def (α β : ℝ) (P : Measure ℝ) :
    trimmedMean α β P = (β - α)⁻¹ * ∫ u in Set.Ioo α β, P.quantile u ∂volume := rfl

/-- Set-valued trimmed mean functional `P ↦ {trimmedMean α β P}`. -/
noncomputable def trimmedMeanSet (α β : ℝ) (P : Measure ℝ) : Set ℝ :=
  {trimmedMean α β P}

theorem trimmedMeanSet_def (α β : ℝ) (P : Measure ℝ) :
    trimmedMeanSet α β P = {trimmedMean α β P} := rfl

@[simp, grind =]
theorem mem_trimmedMeanSet_iff {α β : ℝ} {P : Measure ℝ} {x : ℝ} :
    x ∈ trimmedMeanSet α β P ↔ x = trimmedMean α β P := Iff.rfl

/-- For `0 ≤ α < β ≤ 1`, the `(α, β)`-trimmed mean of `Measure.dirac a` equals `a`. -/
theorem trimmedMean_dirac {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) (a : ℝ) :
    trimmedMean α β (Measure.dirac a) = a := by
  rw [trimmedMean_def]
  have hconst : Set.EqOn (Measure.dirac a).quantile (fun _ ↦ a) (Set.Ioo α β) := fun u hu ↦
    Measure.quantile_dirac a (hα.trans_lt hu.1) (hu.2.le.trans hβ)
  rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le hαβ.le]
  have hne : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
  field_simp [hne]

private lemma cdf_convexMix_measure {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    cdf (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) x =
      c * cdf P₁ x + (1 - c) * cdf P₂ x := by
  have : IsProbabilityMeasure (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) :=
    TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
      (by rw [← ENNReal.ofReal_add hc0 (sub_nonneg.mpr hc1), add_sub_cancel, ENNReal.ofReal_one])
      P₁ P₂
  rw [cdf_eq_real, cdf_eq_real, cdf_eq_real]
  simp only [Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₂ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc1)]

private lemma dirac_mem_secondMomentMeasures (a : ℝ) : Measure.dirac a ∈ secondMomentMeasures :=
  ⟨inferInstance, integrable_dirac (by simp)⟩

private lemma exists_p_for_trimmedMean {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ∃ p ∈ Set.Ioo α β, (p - α) / p < (β - p) / (1 - p) := by
  have hcont1 : ContinuousAt (fun p : ℝ ↦ (p - α) / p) α :=
    (continuousAt_id.sub continuousAt_const).div continuousAt_id hα.ne'
  have hcont2 : ContinuousAt (fun p : ℝ ↦ (β - p) / (1 - p)) α :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      (sub_pos.mpr (hαβ.trans hβ)).ne'
  have hval : 0 < (β - α) / (1 - α) - (α - α) / α := by
    rw [sub_self, zero_div, sub_zero]
    exact div_pos (sub_pos.mpr hαβ) (sub_pos.mpr (hαβ.trans hβ))
  have hev : ∀ᶠ p in 𝓝[>] α, 0 < (β - p) / (1 - p) - (p - α) / p :=
    ((hcont2.sub hcont1).tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hval)
  obtain ⟨p, hp_pos, hp_mem⟩ := (hev.and (Ioo_mem_nhdsGT hαβ)).exists
  exact ⟨p, hp_mem, sub_pos.mp hp_pos⟩

/-- **Non-convexity witness for `trimmedMean` level sets**: for every `0 < α < β < 1`, there exist
`P₁, P₂ ∈ secondMomentMeasures` and `c ∈ (0, 1)` with `trimmedMean α β P₁ = 0 = trimmedMean α β P₂`
while `0 < trimmedMean α β (c • P₁ + (1 - c) • P₂)`. -/
theorem exists_trimmedMean_nonconvex_witness {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ∃ (P₁ P₂ : Measure ℝ) (c : ℝ),
      P₁ ∈ secondMomentMeasures ∧ P₂ ∈ secondMomentMeasures ∧ c ∈ Set.Ioo (0 : ℝ) 1 ∧
      ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂ ∈ secondMomentMeasures ∧
      trimmedMean α β P₁ = 0 ∧ trimmedMean α β P₂ = 0 ∧
      0 < trimmedMean α β (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) := by
  obtain ⟨p, ⟨hαp, hpβ⟩, hp_ineq⟩ := exists_p_for_trimmedMean hα hαβ hβ
  have hp0 : 0 < p := hα.trans hαp
  have hp1 : p < 1 := hpβ.trans hβ
  let b : ℝ := (p - α) / (β - p)
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hαp) (sub_pos.mpr hpβ)
  let P₁ : Measure ℝ := Measure.dirac 0
  let P₂ : Measure ℝ := ENNReal.ofReal p • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal (1 - p) • Measure.dirac b
  have hP₁ : P₁ ∈ secondMomentMeasures := dirac_mem_secondMomentMeasures 0
  have hP₂ : P₂ ∈ secondMomentMeasures :=
    convexMix_mem_secondMomentMeasures hp0.le hp1.le
      (dirac_mem_secondMomentMeasures (-1)) (dirac_mem_secondMomentMeasures b)
  have : IsProbabilityMeasure P₁ := hP₁.1
  have : IsProbabilityMeasure P₂ := hP₂.1
  have h1c_lo : 0 < 1 - α / p := by
    rw [show 1 - α / p = (p - α) / p by field_simp [hp0.ne']]
    exact div_pos (sub_pos.mpr hαp) hp0
  have hhi_lt_one : (β - p) / (1 - p) < 1 := (div_lt_one (sub_pos.mpr hp1)).mpr (by linarith)
  have hlo_lt_hi : 1 - α / p < (β - p) / (1 - p) := by
    rwa [show 1 - α / p = (p - α) / p by field_simp [hp0.ne']]
  let c : ℝ := ((1 - α / p) + (β - p) / (1 - p)) / 2
  have hc_lo : 1 - α / p < c := by dsimp [c]; linarith
  have hc_hi : c < (β - p) / (1 - p) := by dsimp [c]; linarith
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let P_mix : Measure ℝ := ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂
  have hP_mix : P_mix ∈ secondMomentMeasures :=
    convexMix_mem_secondMomentMeasures hc_mem.1.le hc_mem.2.le hP₁ hP₂
  have : IsProbabilityMeasure P_mix := hP_mix.1
  have htrim1 : trimmedMean α β P₁ = 0 := trimmedMean_dirac hα.le hαβ hβ.le 0
  have hcdf2 : ∀ x : ℝ, cdf P₂ x =
      p * (if (-1 : ℝ) ≤ x then 1 else 0) + (1 - p) * (if b ≤ x then 1 else 0) := fun x ↦ by
    rw [cdf_convexMix_measure hp0.le hp1.le, TauCeti.Probability.cdf_dirac,
      TauCeti.Probability.cdf_dirac]
  have hq2_le : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → u ≤ p → P₂.quantile u = -1 := by
    intro u hu hup
    refine le_antisymm ((Measure.quantile_le_iff P₂ hu.1 hu.2).mpr ?_) ?_
    · rw [hcdf2 (-1), ite_eq_left (le_refl (-1 : ℝ)),
        ite_eq_right (not_le.mpr (by linarith : (-1 : ℝ) < b))]; linarith
    · by_contra hlt; push Not at hlt
      have hle := Measure.le_cdf_quantile P₂ hu.2
      rw [hcdf2 (P₂.quantile u), ite_eq_right (not_le.mpr hlt),
        ite_eq_right (not_le.mpr (hlt.trans (by linarith : (-1 : ℝ) < b)))] at hle
      linarith [hu.1]
  have hq2_gt : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → p < u → P₂.quantile u = b := by
    intro u hu hpu
    refine le_antisymm ?_ ?_
    · refine (Measure.quantile_le_iff P₂ hu.1 hu.2).mpr ?_
      rw [hcdf2 b, ite_eq_left (by linarith : (-1 : ℝ) ≤ b), ite_eq_left le_rfl]; linarith [hu.2]
    · by_contra hlt; push Not at hlt
      have hle := Measure.le_cdf_quantile P₂ hu.2
      rw [hcdf2 (P₂.quantile u), ite_eq_right (not_le.mpr hlt), mul_zero, add_zero] at hle
      have hbound : p * (if (-1 : ℝ) ≤ P₂.quantile u then 1 else 0) ≤ p := by
        split_ifs <;> linarith
      linarith
  have hint_q2 : IntegrableOn P₂.quantile (Set.Ioo α β) :=
    ((Measure.integrableOn_quantile_iff P₂).mpr
      (integrable_id_of_mem_secondMomentMeasures hP₂)).mono_set
      (Ioo_subset_Ioo hα.le hβ.le)
  have hdisj : Disjoint (Set.Ioc α p) (Set.Ioo p β) :=
    Set.disjoint_left.2 fun u h1 h2 ↦ by linarith [h1.2, h2.1]
  have hunion : Set.Ioo α β = Set.Ioc α p ∪ Set.Ioo p β := by
    ext u
    simp only [Set.mem_Ioo, Set.mem_Ioc, Set.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ if h : u ≤ p then Or.inl ⟨h1, h⟩ else Or.inr ⟨lt_of_not_ge h, h2⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_lt hpβ⟩) fun ⟨h1, h2⟩ ↦ ⟨hαp.trans h1, h2⟩⟩
  have htrim2 : trimmedMean α β P₂ = 0 := by
    rw [trimmedMean_def, hunion,
      setIntegral_union hdisj measurableSet_Ioo (hint_q2.mono_set (hunion ▸ subset_union_left))
        (hint_q2.mono_set (hunion ▸ subset_union_right))]
    have hq_left : Set.EqOn P₂.quantile (fun _ ↦ (-1 : ℝ)) (Set.Ioc α p) := fun u hu ↦
      hq2_le ⟨hα.trans hu.1, hu.2.trans_lt (hpβ.trans hβ)⟩ hu.2
    have hq_right : Set.EqOn P₂.quantile (fun _ ↦ b) (Set.Ioo p β) := fun u hu ↦
      hq2_gt ⟨hα.trans (hαp.trans hu.1), hu.2.trans hβ⟩ hu.1
    rw [setIntegral_congr_fun measurableSet_Ioc hq_left,
      setIntegral_congr_fun measurableSet_Ioo hq_right, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, Real.volume_real_Ioc_of_le hαp.le,
      Real.volume_real_Ioo_of_le hpβ.le]
    have hcancel : (β - p) * b = p - α := by
      dsimp [b]; have hne : β - p ≠ 0 := (sub_pos.mpr hpβ).ne'; field_simp [hne]
    rw [show (p - α) * (-1) + (β - p) * b = 0 by linarith [hcancel], mul_zero]
  have hmix_below_zero : ∀ x < (0 : ℝ), cdf P_mix x < α := fun x hx ↦ by
    rw [cdf_convexMix_measure hc_mem.1.le hc_mem.2.le, TauCeti.Probability.cdf_dirac,
      ite_eq_right (not_le.mpr hx), mul_zero, zero_add, hcdf2 x,
      ite_eq_right (not_le.mpr (hx.trans hb_pos)), mul_zero, add_zero]
    have h2le : p * (if (-1 : ℝ) ≤ x then 1 else 0) ≤ p := by split_ifs <;> linarith
    have h1cp : (1 - c) * p < α := (lt_div_iff₀ hp0).mp (by linarith)
    linarith [mul_le_mul_of_nonneg_left h2le (sub_nonneg.mpr hc_mem.2.le)]
  have hmix_nonneg : ∀ u ∈ Set.Ioo α β, 0 ≤ P_mix.quantile u := fun u hu ↦ by
    by_contra hlt; push Not at hlt
    linarith [Measure.le_cdf_quantile P_mix (hu.2.trans hβ), hmix_below_zero _ hlt, hu.1]
  let u₀ : ℝ := (1 - c) * p + c
  have hu₀_lt : u₀ < β := by
    have hmul : c * (1 - p) < β - p := (lt_div_iff₀ (sub_pos.mpr hp1)).mp hc_hi
    dsimp [u₀]; linarith
  have hmix_below_b : ∀ x < b, cdf P_mix x ≤ u₀ := fun x hx ↦ by
    rw [cdf_convexMix_measure hc_mem.1.le hc_mem.2.le, hcdf2 x,
      ite_eq_right (not_le.mpr hx), mul_zero, add_zero]
    have h1le : cdf P₁ x ≤ 1 := cdf_le_one P₁ x
    have h2le : p * (if (-1 : ℝ) ≤ x then 1 else 0) ≤ p := by split_ifs <;> linarith
    dsimp [u₀]; nlinarith [hc_mem.1, sub_nonneg.mpr hc_mem.2.le]
  let a₀ : ℝ := max α u₀
  have ha₀_lt : a₀ < β := max_lt hαβ hu₀_lt
  have hmix_ge_b : ∀ u ∈ Set.Ioo a₀ β, b ≤ P_mix.quantile u := fun u hu ↦ by
    by_contra hlt; push Not at hlt
    have hua : u₀ < u := (le_max_right α u₀).trans_lt hu.1
    linarith [Measure.le_cdf_quantile P_mix (hu.2.trans hβ), hmix_below_b _ hlt]
  have hint_mix : IntegrableOn P_mix.quantile (Set.Ioo α β) :=
    ((Measure.integrableOn_quantile_iff P_mix).mpr
      (integrable_id_of_mem_secondMomentMeasures hP_mix)).mono_set
      (Ioo_subset_Ioo hα.le hβ.le)
  have hsub_int : Set.Ioo a₀ β ⊆ Set.Ioo α β := Ioo_subset_Ioo (le_max_left α u₀) le_rfl
  have hint_pos : 0 < ∫ u in Set.Ioo α β, P_mix.quantile u ∂volume := by
    have h1 : 0 < ∫ _ in Set.Ioo a₀ β, b ∂volume := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ha₀_lt.le]
      exact mul_pos (sub_pos.mpr ha₀_lt) hb_pos
    have h2 : ∫ _ in Set.Ioo a₀ β, b ∂volume ≤ ∫ u in Set.Ioo a₀ β, P_mix.quantile u ∂volume :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hint_mix.mono_set hsub_int) measurableSet_Ioo hmix_ge_b
    have h3 : ∫ u in Set.Ioo a₀ β, P_mix.quantile u ∂volume ≤
        ∫ u in Set.Ioo α β, P_mix.quantile u ∂volume :=
      setIntegral_mono_set hint_mix (ae_restrict_of_forall_mem measurableSet_Ioo hmix_nonneg)
        hsub_int.eventuallySubset
    linarith
  exact ⟨P₁, P₂, c, hP₁, hP₂, hc_mem, hP_mix, htrim1, htrim2,
    by rw [trimmedMean_def]; exact mul_pos (inv_pos.mpr (sub_pos.mpr hαβ)) hint_pos⟩

/-- **Non-elicitability of the trimmed mean / RVaR**: for every `0 < α < β < 1`,
`trimmedMeanSet α β` is not measure-elicitable on `secondMomentMeasures`. -/
theorem trimmedMean_not_isMeasureElicitable {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ¬ Statistics.IsMeasureElicitable secondMomentMeasures (trimmedMeanSet α β) := by
  intro helic
  obtain ⟨s, hs⟩ := Statistics.isMeasureElicitable_iff.mp helic
  obtain ⟨P₁, P₂, c, hP₁, hP₂, hc, hmix, h1, h2, hmix_pos⟩ :=
    exists_trimmedMean_nonconvex_witness hα hαβ hβ
  have h01 : (0 : ℝ) ∈ trimmedMeanSet α β P₁ := by simp [mem_trimmedMeanSet_iff, h1]
  have h02 : (0 : ℝ) ∈ trimmedMeanSet α β P₂ := by simp [mem_trimmedMeanSet_iff, h2]
  have h0_mix : (0 : ℝ) ∈
      trimmedMeanSet α β (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) :=
    hs.levelSet_convex_subset hc.1.le hc.2.le hP₁ hP₂ hmix ⟨_, rfl⟩ ⟨h01, h02⟩
  rw [mem_trimmedMeanSet_iff] at h0_mix
  linarith

/-- Curried non-elicitability of `trimmedMeanSet α β` on `secondMomentMeasures`. -/
theorem trimmedMean_not_isElicitableOn {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ¬ isElicitableOn secondMomentMeasures (trimmedMeanSet α β) :=
  trimmedMean_not_isMeasureElicitable hα hαβ hβ

/-- **Non-identifiability of the trimmed mean / RVaR**: for every `0 < α < β < 1`,
`trimmedMeanSet α β` is not measure-identifiable on `secondMomentMeasures`. -/
theorem trimmedMean_not_isMeasureIdentifiable {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ¬ Statistics.IsMeasureIdentifiable secondMomentMeasures (trimmedMeanSet α β) := by
  intro hident
  obtain ⟨v, hv⟩ := Statistics.isMeasureIdentifiable_iff.mp hident
  obtain ⟨P₁, P₂, c, hP₁, hP₂, hc, hmix, h1, h2, hmix_pos⟩ :=
    exists_trimmedMean_nonconvex_witness hα hαβ hβ
  have h01 : (0 : ℝ) ∈ trimmedMeanSet α β P₁ := by simp [mem_trimmedMeanSet_iff, h1]
  have h02 : (0 : ℝ) ∈ trimmedMeanSet α β P₂ := by simp [mem_trimmedMeanSet_iff, h2]
  have h0_mix : (0 : ℝ) ∈
      trimmedMeanSet α β (ENNReal.ofReal c • P₁ + ENNReal.ofReal (1 - c) • P₂) :=
    hv.levelSet_convex_subset hc.1.le hc.2.le hP₁ hP₂ hmix ⟨h01, h02⟩
  rw [mem_trimmedMeanSet_iff] at h0_mix
  linarith

/-- Symmetric `α`-trimmed mean (`0 < α < 1 / 2`) is not measure-elicitable on
`secondMomentMeasures`. -/
theorem symmetric_trimmedMean_not_isMeasureElicitable {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    ¬ Statistics.IsMeasureElicitable secondMomentMeasures (trimmedMeanSet α (1 - α)) :=
  trimmedMean_not_isMeasureElicitable hα (by linarith) (by linarith)

/-- Symmetric `α`-trimmed mean (`0 < α < 1 / 2`) is not measure-identifiable on
`secondMomentMeasures`. -/
theorem symmetric_trimmedMean_not_isMeasureIdentifiable {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    ¬ Statistics.IsMeasureIdentifiable secondMomentMeasures (trimmedMeanSet α (1 - α)) :=
  trimmedMean_not_isMeasureIdentifiable hα (by linarith) (by linarith)

/-- Any `α`-trimming (`α ∈ [0, 1)`) of a second-moment measure retains a finite second moment. -/
theorem measureTrimmingSet_subset_secondMomentMeasures {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {F_t : Measure ℝ} (hFt : F_t ∈ secondMomentMeasures) :
    ProbabilityTheory.measureTrimmingSet α F_t ⊆ secondMomentMeasures := by
  intro P hP
  rw [ProbabilityTheory.mem_measureTrimmingSet_iff] at hP
  refine ⟨hP.1, ?_⟩
  have hle : ENNReal.ofReal (1 - α) • P ≤ F_t := Measure.le_iff.mpr fun B hB ↦ by
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using hP.2 B hB
  have hc0 : ENNReal.ofReal (1 - α) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα.2)).ne'
  exact (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).mp (hFt.2.mono_measure hle)

/-- **Variant 2 (trimmed test evaluation preserves mean elicitability)**: `squaredLoss` remains
strictly consistent for `meanMeasureSet` on `measureTrimmingSet t F_t ∩ secondMomentMeasures`. -/
theorem squaredLoss_strictlyConsistent_on_measureTrimmingSet (t : ℝ) (F_t : Measure ℝ) :
    Statistics.IsMeasureStrictlyConsistent
      (ProbabilityTheory.measureTrimmingSet t F_t ∩ secondMomentMeasures)
      Statistics.meanMeasureSet (fun p : ℝ × ℝ ↦ squaredLoss p.2 p.1) :=
  squaredLoss_isMeasureStrictlyConsistent_mean.mono Set.inter_subset_right

/-- Under Huber–trimming duality (`F ∈ measureTrimmingSet t F_t ↔`
`F_t ∈ contaminationNeighborhood t F` for `t ∈ [0, 1)`), `squaredLoss` remains strictly consistent
for the clean distribution's mean `∫ y, y ∂F` whenever `F ∈ secondMomentMeasures`. -/
theorem squaredLoss_strict_min_of_mem_measureTrimmingSet {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    {F F_t : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure F_t]
    (hclean : F ∈ ProbabilityTheory.measureTrimmingSet t F_t)
    (hF : F ∈ secondMomentMeasures) :
    F_t ∈ ProbabilityTheory.contaminationNeighborhood t F ∧
      ∀ x : ℝ, x ≠ ∫ y, y ∂F →
        ∫ y, squaredLoss y (∫ u, u ∂F) ∂F < ∫ y, squaredLoss y x ∂F :=
  ⟨(ProbabilityTheory.mem_contaminationNeighborhood_iff_mem_measureTrimmingSet ht F_t F).mpr
    hclean, fun _ hx ↦ integral_squaredLoss_lt_of_ne_mean hF hx⟩

/-- **Finite-sample trimming bridge**: for `n > 0` and `α ∈ [0, 1)`, the empirical measure on the
retained test instances `R := Finset.univ \ trimmedIndexSet scores α` belongs to
`ProbabilityTheory.measureTrimmingSet α (TauCeti.Probability.empiricalFiniteMeasure z)`. -/
theorem empiricalFiniteMeasure_trimmed_mem_measureTrimmingSet {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hn : 0 < n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (scores : Fin n → ℝ) (z : Fin n → Ω) :
    let R : Finset (Fin n) := Finset.univ \ trimmedIndexSet scores α
    (TauCeti.Probability.empiricalFiniteMeasure (fun i : R ↦ z i.1) : Measure Ω) ∈
      ProbabilityTheory.measureTrimmingSet α
        (TauCeti.Probability.empiricalFiniteMeasure z : Measure Ω) := by
  intro R
  have hS_le : (trimmedIndexSet scores α).card ≤ ⌊(n : ℝ) * α⌋₊ := card_trimmedIndexSet_le scores α
  have hfloor_lt : ⌊(n : ℝ) * α⌋₊ < n := by
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact Nat.cast_lt.mp ((Nat.floor_le (mul_nonneg hnr.le h0)).trans_lt (by nlinarith))
  have hR_card_eq : R.card = n - (trimmedIndexSet scores α).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hR_pos : 0 < R.card := by omega
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.empiricalFiniteMeasure (fun i : R ↦ z i.1) : Measure Ω) := by
    refine ⟨?_⟩
    rw [TauCeti.Probability.empiricalFiniteMeasure_apply MeasurableSet.univ, Fintype.card_coe]
    simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR_pos.ne') (ENNReal.natCast_ne_top _)
  rw [ProbabilityTheory.mem_measureTrimmingSet_iff]
  refine ⟨hprob, fun B hB ↦ ?_⟩
  have hceil_le : (1 - α) * (n : ℝ) ≤ (R.card : ℝ) := by
    have hnat_le : ⌈(1 - α) * (n : ℝ)⌉₊ ≤ R.card := by
      rw [natCeil_one_sub_mul_eq_sub_natFloor h0 h1.le, hR_card_eq]; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat_le)
  have hdiv_le : (1 - α) / (R.card : ℝ) ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hR_pos) (Nat.cast_pos.mpr hn)]; linarith
  have hscale_le : ENNReal.ofReal (1 - α) * (R.card : ℝ≥0∞)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := by
    have h_l : ENNReal.ofReal (1 - α) * (R.card : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal ((1 - α) / (R.card : ℝ)) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (sub_nonneg.mpr h1.le),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hR_pos), ENNReal.ofReal_natCast]
    have h_r : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (n : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast]
    rw [h_l, h_r]
    exact ENNReal.ofReal_le_ofReal hdiv_le
  have hsum_le : (∑ i : R, B.indicator (1 : Ω → ℝ≥0∞) (z i.1)) ≤
      ∑ i : Fin n, B.indicator (1 : Ω → ℝ≥0∞) (z i) := by
    rw [Finset.sum_coe_sort R (fun i ↦ B.indicator (1 : Ω → ℝ≥0∞) (z i))]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ R)
  rw [TauCeti.Probability.empiricalFiniteMeasure_apply hB,
    TauCeti.Probability.empiricalFiniteMeasure_apply hB, Fintype.card_coe, Fintype.card_fin,
    ← mul_assoc]
  exact mul_le_mul' hscale_le hsum_le

/-- Equality between `trimmedTestMSE` and the integral under
`TauCeti.Probability.empiricalFiniteMeasure` on the retained subset, paired with its upper bound by
the untrimmed MSE. -/
theorem trimmedTestMSE_eq_integral_empiricalFiniteMeasure {n p : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (βHat : EuclideanSpace ℝ (Fin p))
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hcard : (trimmedIndexSet (sqResidual x y βHat) α).card = ⌊(n : ℝ) * α⌋₊) :
    let R : Finset (Fin n) := Finset.univ \ trimmedIndexSet (sqResidual x y βHat) α
    trimmedTestMSE x y βHat α =
      ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, (q.2 - ⟪q.1, βHat⟫) ^ 2
        ∂(TauCeti.Probability.empiricalFiniteMeasure (fun i : R ↦ (x i.1, y i.1)) :
          Measure (EuclideanSpace ℝ (Fin p) × ℝ)) ∧
    trimmedTestMSE x y βHat α ≤ trimmedTestMSE x y βHat 0 := by
  intro R
  have hRcard : R.card = ⌈(1 - α) * (n : ℝ)⌉₊ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard, natCeil_one_sub_mul_eq_sub_natFloor h0 h1]
  refine ⟨?_, trimmedTestMSE_le_untrimmed x y βHat h0 h1 hcard⟩
  have hsm : StronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (q.2 - ⟪q.1, βHat⟫) ^ 2) :=
    Continuous.stronglyMeasurable (by fun_prop)
  rw [trimmedTestMSE_def, TauCeti.Probability.integral_empiricalFiniteMeasure hsm,
    Fintype.card_coe, hRcard, smul_eq_mul, div_eq_inv_mul,
    ← Finset.sum_coe_sort R (fun i ↦ sqResidual x y βHat i)]
  rfl

end TrimmedMeanAndTrimming

/-! ### 4. Oracle Thinning, Clipped Losses, and Monotone Loss Transformations (Sec. 3.3) -/

section OracleClippedAndTransforms

section OracleThinning

/-- General oracle/random-thinning mixture law on `Bool × O`:
clean instances from `F` survive with probability `p` (`true`), discarded clean instances receive
weight `(1 - t) * (1 - p)` (`false`), and all contaminated instances from `G` are flagged (`false`).
-/
noncomputable def oracleThinnedLaw {O : Type*} [MeasurableSpace O] (t p : ℝ) (F G : Measure O) :
    Measure (Bool × O) :=
  ENNReal.ofReal ((1 - t) * p) • (Measure.dirac true).prod F +
    (ENNReal.ofReal ((1 - t) * (1 - p)) • (Measure.dirac false).prod F +
      ENNReal.ofReal t • (Measure.dirac false).prod G)

theorem oracleThinnedLaw_def {O : Type*} [MeasurableSpace O] (t p : ℝ) (F G : Measure O) :
    oracleThinnedLaw t p F G =
      ENNReal.ofReal ((1 - t) * p) • (Measure.dirac true).prod F +
        (ENNReal.ofReal ((1 - t) * (1 - p)) • (Measure.dirac false).prod F +
          ENNReal.ofReal t • (Measure.dirac false).prod G) := rfl

/-- When `p = 1` and `O = ℝ`, `oracleThinnedLaw t 1 F G` recovers `oracleMixtureLaw t F G`. -/
theorem oracleThinnedLaw_one_eq_oracleMixtureLaw (t : ℝ) (F G : Measure ℝ) :
    oracleThinnedLaw t 1 F G = oracleMixtureLaw t F G := by
  rw [oracleThinnedLaw_def, oracleMixtureLaw_def]; simp

/-- Unnormalized empirical thinned average loss `n⁻¹ ∑_{i < n} 1_{(ω_i).1} L x (ω_i).2`. -/
noncomputable def oracleThinnedCleanedAvg {A O : Type*} (L : A → O → ℝ) (x : A) (n : ℕ)
    (ω : ℕ → Bool × O) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if (ω i).1 then L x (ω i).2 else 0

theorem oracleThinnedCleanedAvg_def {A O : Type*} (L : A → O → ℝ) (x : A) (n : ℕ)
    (ω : ℕ → Bool × O) :
    oracleThinnedCleanedAvg L x n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if (ω i).1 then L x (ω i).2 else 0 := rfl

/-- Empirical surviving-weight average `n⁻¹ ∑_{i < n} 1_{(ω_i).1}`. -/
noncomputable def oracleThinnedWeightAvg {O : Type*} (n : ℕ) (ω : ℕ → Bool × O) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if (ω i).1 then (1 : ℝ) else 0

theorem oracleThinnedWeightAvg_def {O : Type*} (n : ℕ) (ω : ℕ → Bool × O) :
    oracleThinnedWeightAvg n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if (ω i).1 then (1 : ℝ) else 0 := rfl

/-- Self-normalized thinned empirical average loss
`(∑_{i < n} 1_{(ω_i).1})⁻¹ ∑_{i < n} 1_{(ω_i).1} L x (ω_i).2`. -/
noncomputable def oracleThinnedSelfNormAvg {A O : Type*} (L : A → O → ℝ) (x : A) (n : ℕ)
    (ω : ℕ → Bool × O) : ℝ :=
  (∑ i ∈ Finset.range n, if (ω i).1 then (1 : ℝ) else 0)⁻¹ *
    ∑ i ∈ Finset.range n, if (ω i).1 then L x (ω i).2 else 0

theorem oracleThinnedSelfNormAvg_def {A O : Type*} (L : A → O → ℝ) (x : A) (n : ℕ)
    (ω : ℕ → Bool × O) :
    oracleThinnedSelfNormAvg L x n ω =
      (∑ i ∈ Finset.range n, if (ω i).1 then (1 : ℝ) else 0)⁻¹ *
        ∑ i ∈ Finset.range n, if (ω i).1 then L x (ω i).2 else 0 := rfl

variable {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]

/-- For `t, p ∈ [0, 1]` and probability measures `F, G`, `oracleThinnedLaw t p F G` is a
probability measure. -/
theorem isProbabilityMeasure_oracleThinnedLaw {t p : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (F G : Measure O) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] :
    IsProbabilityMeasure (oracleThinnedLaw t p F G) := by
  refine ⟨?_⟩
  rw [oracleThinnedLaw_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp.2)) ht.1,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2) hp.1)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp.2)) ht.1),
    show (1 - t) * p + ((1 - t) * (1 - p) + t) = 1 by ring, ENNReal.ofReal_one]

/-- The observation marginal `(oracleThinnedLaw t p F G).map Prod.snd` is `(1 - t) • F + t • G`.
-/
theorem map_snd_oracleThinnedLaw {t p : ℝ} (ht : t ≤ 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (F G : Measure O) [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    (oracleThinnedLaw t p F G).map Prod.snd =
      ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • G := by
  rw [oracleThinnedLaw_def, Measure.map_add _ _ measurable_snd,
    Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.dirac_prod, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map measurable_snd measurable_prodMk_left,
    Measure.map_map measurable_snd measurable_prodMk_left,
    Measure.map_map measurable_snd measurable_prodMk_left]
  simp only [Function.comp_def]
  rw [Measure.map_id', Measure.map_id', ← add_assoc, ← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht) hp.1)
      (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hp.2)),
    show (1 - t) * p + (1 - t) * (1 - p) = 1 - t by ring]

private lemma oracleThinnedZeroFun_integrable_and_integral {t p : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (F G : Measure O) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] (h : O → ℝ) (hh : Measurable h) (hhF : Integrable h F) :
    Integrable (fun q : Bool × O ↦ if q.1 then h q.2 else 0) (oracleThinnedLaw t p F G) ∧
      ∫ q : Bool × O, (if q.1 then h q.2 else 0) ∂(oracleThinnedLaw t p F G) =
        ((1 - t) * p) * ∫ y, h y ∂F := by
  let g : Bool × O → ℝ := fun q ↦ if q.1 then h q.2 else 0
  have hg : Measurable g := Measurable.ite (measurable_fst (measurableSet_singleton true))
    (hh.comp measurable_snd) measurable_const
  have hm (b : Bool) : Measurable (Prod.mk b : O → Bool × O) := measurable_prodMk_left
  have h1 : Integrable g ((Measure.dirac true).prod F) := by
    rw [Measure.dirac_prod]
    exact (integrable_map_measure hg.aestronglyMeasurable (hm true).aemeasurable).mpr
      (by change Integrable h F; exact hhF)
  have h2 : Integrable g ((Measure.dirac false).prod F) := by
    rw [Measure.dirac_prod]
    exact (integrable_map_measure hg.aestronglyMeasurable (hm false).aemeasurable).mpr
      (by change Integrable (0 : O → ℝ) F; exact integrable_zero O ℝ F)
  have h3 : Integrable g ((Measure.dirac false).prod G) := by
    rw [Measure.dirac_prod]
    exact (integrable_map_measure hg.aestronglyMeasurable (hm false).aemeasurable).mpr
      (by change Integrable (0 : O → ℝ) G; exact integrable_zero O ℝ G)
  have hs1 := h1.smul_measure (ENNReal.ofReal_ne_top : ENNReal.ofReal ((1 - t) * p) ≠ ∞)
  have hs2 := h2.smul_measure (ENNReal.ofReal_ne_top : ENNReal.ofReal ((1 - t) * (1 - p)) ≠ ∞)
  have hs3 := h3.smul_measure (ENNReal.ofReal_ne_top : ENNReal.ofReal t ≠ ∞)
  refine ⟨hs1.add_measure (hs2.add_measure hs3), ?_⟩
  change ∫ q, g q ∂(oracleThinnedLaw t p F G) = _
  rw [oracleThinnedLaw_def, integral_add_measure hs1 (hs2.add_measure hs3),
    integral_add_measure hs2 hs3, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr ht.2) hp.1),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp.2)),
    ENNReal.toReal_ofReal ht.1, Measure.dirac_prod, Measure.dirac_prod, Measure.dirac_prod,
    integral_map (hm true).aemeasurable hg.aestronglyMeasurable,
    integral_map (hm false).aemeasurable hg.aestronglyMeasurable,
    integral_map (hm false).aemeasurable hg.aestronglyMeasurable]
  simp [g]

/-- Almost sure convergence of `oracleThinnedWeightAvg` to `(1 - t) * p`. -/
theorem oracleThinnedWeightAvg_tendsto_ae {t p : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (F G : Measure O) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ oracleThinnedLaw t p F G),
      Tendsto (fun n : ℕ ↦ oracleThinnedWeightAvg (O := O) n ω) atTop (𝓝 ((1 - t) * p)) := by
  have : IsProbabilityMeasure (oracleThinnedLaw t p F G) :=
    isProbabilityMeasure_oracleThinnedLaw ht hp F G
  have hw := oracleThinnedZeroFun_integrable_and_integral ht hp F G (fun _ : O ↦ (1 : ℝ))
    measurable_const (integrable_const (1 : ℝ))
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi (oracleThinnedLaw t p F G) hw.1
  rw [hw.2, integral_const, probReal_univ, one_smul, mul_one] at hsl
  simpa only [oracleThinnedWeightAvg_def, smul_eq_mul] using hsl

/-- Almost sure convergence of `oracleThinnedCleanedAvg L x` to `(1 - t) * p * ∫ y, L x y ∂F`.
-/
theorem oracleThinnedCleanedAvg_tendsto_ae {t p : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (F G : Measure O) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] {L : A → O → ℝ} (hLm : Measurable (Function.uncurry L))
    (x : A) (hxF : Integrable (fun y ↦ L x y) F) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ oracleThinnedLaw t p F G),
      Tendsto (fun n : ℕ ↦ oracleThinnedCleanedAvg L x n ω) atTop
        (𝓝 (((1 - t) * p) * ∫ y, L x y ∂F)) := by
  have : IsProbabilityMeasure (oracleThinnedLaw t p F G) :=
    isProbabilityMeasure_oracleThinnedLaw ht hp F G
  have hpair := oracleThinnedZeroFun_integrable_and_integral ht hp F G (fun y ↦ L x y)
    (hLm.comp (measurable_const.prodMk measurable_id)) hxF
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi (oracleThinnedLaw t p F G) hpair.1
  rw [hpair.2] at hsl
  simpa only [oracleThinnedCleanedAvg_def, smul_eq_mul] using hsl

/-- **Strong law for self-normalized oracle thinning**: for `t ∈ [0, 1)` and `p ∈ (0, 1]`,
`oracleThinnedSelfNormAvg L x n ω → ∫ y, L x y ∂F` almost surely under
`(oracleThinnedLaw t p F G)^{⊗ℕ}`. -/
theorem oracleThinnedSelfNormAvg_tendsto_ae {t p : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (F G : Measure O) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] {L : A → O → ℝ} (hLm : Measurable (Function.uncurry L))
    (x : A) (hxF : Integrable (fun y ↦ L x y) F) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ oracleThinnedLaw t p F G),
      (∀ᶠ n : ℕ in atTop, 0 < ∑ i ∈ Finset.range n, if (ω i).1 then (1 : ℝ) else 0) ∧
        Tendsto (fun n : ℕ ↦ oracleThinnedSelfNormAvg L x n ω) atTop (𝓝 (∫ y, L x y ∂F)) := by
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
  have hpos : 0 < (1 - t) * p := mul_pos (sub_pos.mpr ht.2) hp.1
  filter_upwards [oracleThinnedCleanedAvg_tendsto_ae ht_icc hp_icc F G hLm x hxF,
    oracleThinnedWeightAvg_tendsto_ae ht_icc hp_icc F G] with ω hω1 hω2
  have h2' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      if (ω i).1 then (1 : ℝ) else 0) atTop (𝓝 ((1 - t) * p)) := by
    simpa only [oracleThinnedWeightAvg_def] using hω2
  refine ⟨?_, ?_⟩
  · filter_upwards [h2'.eventually (Ioi_mem_nhds hpos), eventually_ge_atTop (1 : ℕ)]
      with n hn_pos hn1
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr (Nat.cast_pos.mpr hn1))).mp hn_pos
  · have hratio := (h2'.inv₀ hpos.ne').mul hω1
    rw [show ((1 - t) * p)⁻¹ * (((1 - t) * p) * ∫ y, L x y ∂F) = ∫ y, L x y ∂F by
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]] at hratio
    refine hratio.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
      rw [oracleThinnedSelfNormAvg_def, oracleThinnedCleanedAvg_def, mul_inv, inv_inv]
      field_simp [hn_ne])

/-- **Preservation of strict consistency under random thinning**: if `L` is strictly consistent for
`T` on `ℱ`, `F ∈ ℱ`, `t ∈ [0, 1)`, `p ∈ (0, 1]`, `t₀ ∈ T F`, and `x ∉ T F`, then `L` maintains the
strict population risk inequality `∫ y, L t₀ y ∂F < ∫ y, L x y ∂F`, and the self-normalized
thinned empirical averages converge a.s. to those clean expectations and eventually separate
`t₀` from `x`. -/
theorem oracleThinnedSelfNormAvg_preserves_strict_consistency {ℱ : Set (Measure O)}
    {T : Measure O → Set A} {L : A → O → ℝ} (hL : isStrictlyConsistentFor ℱ T L)
    {F G : Measure O} (hF : F ∈ ℱ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    {t p : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    {t₀ x : A} (ht₀ : t₀ ∈ T F) (hx : x ∉ T F) :
    ∫ y, L t₀ y ∂F < ∫ y, L x y ∂F ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ oracleThinnedLaw t p F G),
        Tendsto (fun n ↦ oracleThinnedSelfNormAvg L t₀ n ω) atTop (𝓝 (∫ y, L t₀ y ∂F)) ∧
        Tendsto (fun n ↦ oracleThinnedSelfNormAvg L x n ω) atTop (𝓝 (∫ y, L x y ∂F)) ∧
        ∀ᶠ n in atTop, oracleThinnedSelfNormAvg L t₀ n ω < oracleThinnedSelfNormAvg L x n ω := by
  have hpop : ∫ y, L t₀ y ∂F < ∫ y, L x y ∂F := hL.expectedScore_lt hF ht₀ hx
  have hL_meas : Measurable (Function.uncurry L) := hL.measurable
  have ht₀_int : Integrable (fun y ↦ L t₀ y) F := hL.integrable hF t₀
  have hx_int : Integrable (fun y ↦ L x y) F := hL.integrable hF x
  refine ⟨hpop, ?_⟩
  filter_upwards [(oracleThinnedSelfNormAvg_tendsto_ae ht hp F G hL_meas t₀ ht₀_int),
    (oracleThinnedSelfNormAvg_tendsto_ae ht hp F G hL_meas x hx_int)] with ω hωt hωx
  refine ⟨hωt.2, hωx.2, ?_⟩
  let mid : ℝ := (∫ y, L t₀ y ∂F + ∫ y, L x y ∂F) / 2
  have hm1 : ∫ y, L t₀ y ∂F < mid := by dsimp [mid]; linarith
  have hm2 : mid < ∫ y, L x y ∂F := by dsimp [mid]; linarith
  filter_upwards [hωt.2.eventually (Iio_mem_nhds hm1),
    hωx.2.eventually (Ioi_mem_nhds hm2)] with n hn1 hn2
  exact hn1.trans hn2

/-- Deterministic upper-tail conditioning of `uniformMeasure 0 2` on `(-∞, 1]` yields
`uniformMeasure 0 1`. -/
theorem cond_uniformMeasure_zero_two_Iic_one :
    ProbabilityTheory.cond (TauCeti.Probability.uniformMeasure (0 : ℝ) 2) (Set.Iic 1) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have hIic : TauCeti.Probability.uniformMeasure (0 : ℝ) 2 (Set.Iic 1) = (2 : ℝ≥0∞)⁻¹ := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hinter : Set.Iic (1 : ℝ) ∩ Set.Ioc 0 2 = Set.Ioc 0 1 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans (by norm_num)⟩⟩
    rw [hinter, Real.volume_Ioc]; norm_num
  ext B _
  rw [ProbabilityTheory.cond_apply measurableSet_Iic, hIic,
    TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  have hinter2 : (Set.Iic (1 : ℝ) ∩ B) ∩ Set.Ioc 0 2 = B ∩ Set.Ioc 0 1 := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨⟨hy1, hyB⟩, hy0, _⟩ ↦ ⟨hyB, hy0, hy1⟩,
      fun ⟨hyB, hy0, hy1⟩ ↦ ⟨⟨hy1, hyB⟩, hy0, hy1.trans (by norm_num)⟩⟩
  rw [hinter2]
  norm_num [← mul_assoc]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Contrast with random thinning: deterministic tail conditioning on `Iic 1` shifts the mean of
`uniformMeasure 0 2` from `1` to `1 / 2`. -/
theorem integral_id_cond_uniformMeasure_zero_two_ne :
    ∫ y, y ∂(ProbabilityTheory.cond (TauCeti.Probability.uniformMeasure (0 : ℝ) 2) (Set.Iic 1)) =
        1 / 2 ∧
      ∫ y, y ∂(TauCeti.Probability.uniformMeasure (0 : ℝ) 2) = 1 ∧
      ∫ y, y ∂(ProbabilityTheory.cond (TauCeti.Probability.uniformMeasure (0 : ℝ) 2) (Set.Iic 1)) ≠
        ∫ y, y ∂(TauCeti.Probability.uniformMeasure (0 : ℝ) 2) := by
  rw [cond_uniformMeasure_zero_two_Iic_one,
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (0 : ℝ) < 1),
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- `uniformMeasure 0 1` belongs to `measureTrimmingSet (1 / 2) (uniformMeasure 0 2)` despite
having a shifted mean. -/
theorem uniformMeasure_zero_one_mem_measureTrimmingSet :
    TauCeti.Probability.uniformMeasure (0 : ℝ) 1 ∈
      ProbabilityTheory.measureTrimmingSet (1 / 2) (TauCeti.Probability.uniformMeasure 0 2) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [ProbabilityTheory.mem_measureTrimmingSet_iff]
  refine ⟨this, fun B _ ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  have hle : volume (B ∩ Set.Ioc (0 : ℝ) 1) ≤ volume (B ∩ Set.Ioc (0 : ℝ) 2) :=
    measure_mono (Set.inter_subset_inter_right B (Set.Ioc_subset_Ioc_right (by norm_num)))
  have hcoef : ENNReal.ofReal (1 - 1 / 2) * (ENNReal.ofReal (1 - 0))⁻¹ =
      (ENNReal.ofReal (2 - 0))⁻¹ := by
    norm_num
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  rw [← mul_assoc, hcoef]
  exact mul_le_mul_right hle _

/-- Zero-out tail truncation `y ↦ if y ≤ 1 then y else 0` under `uniformMeasure 0 2` also shifts
the expectation away from `1` (to `1 / 4`). -/
theorem integral_tailTrimmed_uniformMeasure_zero_two :
    ∫ y : ℝ, (if y ≤ 1 then y else 0) ∂(TauCeti.Probability.uniformMeasure (0 : ℝ) 2) = 1 / 4 := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 2)]
  have hi01 : IntervalIntegrable (fun y : ℝ ↦ if y ≤ 1 then y else 0) volume 0 1 := by
    refine (continuous_id.intervalIntegrable 0 1).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun y hy ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact (ite_eq_left hy.2).symm
  have hi12 : IntervalIntegrable (fun y : ℝ ↦ if y ≤ 1 then y else 0) volume 1 2 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun y hy ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
    exact (ite_eq_right (not_le.mpr hy.1)).symm
  have h1 : ∫ y in (0 : ℝ)..1, (if y ≤ 1 then y else 0) = ∫ y in (0 : ℝ)..1, y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact ite_eq_left hy.2
  have h2 : ∫ y in (1 : ℝ)..2, (if y ≤ 1 then y else 0) = ∫ _ in (1 : ℝ)..2, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
    exact ite_eq_right (not_le.mpr hy.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi12, h1, h2]
  simp only [integral_id, intervalIntegral.integral_zero, add_zero, smul_eq_mul]
  norm_num

end OracleThinning

section ClippedLosses

/-- Symmetric bimodal uniform noise `0.5 * U(-20, -10) + 0.5 * U(10, 20)`. -/
noncomputable def uniformNoiseMix : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • TauCeti.Probability.uniformMeasure (-20) (-10) +
    ENNReal.ofReal (1 / 2) • TauCeti.Probability.uniformMeasure 10 20

theorem uniformNoiseMix_def :
    uniformNoiseMix =
      ENNReal.ofReal (1 / 2) • TauCeti.Probability.uniformMeasure (-20) (-10) +
        ENNReal.ofReal (1 / 2) • TauCeti.Probability.uniformMeasure 10 20 := rfl

/-- `uniformNoiseMix` is a probability measure. -/
instance isProbabilityMeasure_uniformNoiseMix : IsProbabilityMeasure uniformNoiseMix := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-20) (-10)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 10 20) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [uniformNoiseMix_def]
  exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
    (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num) _ _

/-- Almost every realization of `uniformNoiseMix` satisfies `10 ≤ |ε|`. -/
theorem ae_abs_ge_ten_uniformNoiseMix : ∀ᵐ ε ∂uniformNoiseMix, (10 : ℝ) ≤ |ε| := by
  rw [ae_iff, uniformNoiseMix_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : TauCeti.Probability.uniformMeasure (-20) (-10) {ε : ℝ | ¬ (10 : ℝ) ≤ |ε|} = 0 := by
    rw [← ae_iff]
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with ε hε
    rw [abs_of_neg (by linarith [hε.2])]; linarith [hε.2]
  have h2 : TauCeti.Probability.uniformMeasure 10 20 {ε : ℝ | ¬ (10 : ℝ) ≤ |ε|} = 0 := by
    rw [← ae_iff]
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with ε hε
    rw [abs_of_pos (by linarith [hε.1])]; linarith [hε.1]
  rw [h1, h2]
  simp

/-- `uniformNoiseMix` puts zero mass on the open gap `(-10, 10)`. -/
theorem uniformNoiseMix_Ioo_neg_ten_ten : uniformNoiseMix (Set.Ioo (-10 : ℝ) 10) = 0 := by
  refine measure_mono_null (fun ε hε ↦ ?_) (ae_iff.mp ae_abs_ge_ten_uniformNoiseMix)
  simp only [Set.mem_ofPred_eq, not_le, abs_lt]
  exact hε

/-- **Intercept-shift invariance of clipped losses**: under `uniformNoiseMix`, any loss
`L(y, ŷ) = ℓ |y - ŷ|` constant (`= c`) on `[5, ∞)` assigns identical risk `c` to every shifted
intercept `β₀ + δ₀` with `|δ₀| ≤ 5`. -/
theorem clippedLoss_intercept_shift_invariant {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (ℓ : ℝ → ℝ) {c : ℝ} (hℓ_const : ∀ z : ℝ, 5 ≤ z → ℓ z = c)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 5) :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        ℓ |((β₀ + ⟪q.1, β⟫ + q.2) - (β₀ + δ₀ + ⟪q.1, β⟫))|)
      (P_X.prod uniformNoiseMix) ∧
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ℓ |((β₀ + ⟪q.1, β⟫ + q.2) - (β₀ + δ₀ + ⟪q.1, β⟫))| ∂(P_X.prod uniformNoiseMix) = c := by
  have hae : ∀ᵐ q : EuclideanSpace ℝ (Fin p) × ℝ ∂(P_X.prod uniformNoiseMix),
      ℓ |((β₀ + ⟪q.1, β⟫ + q.2) - (β₀ + δ₀ + ⟪q.1, β⟫))| = c := by
    have hsnd := (measurePreserving_snd (μ := P_X) (ν := uniformNoiseMix)).quasiMeasurePreserving.ae
      ae_abs_ge_ten_uniformNoiseMix
    filter_upwards [hsnd] with q hq
    have hge : 5 ≤ |q.2 - δ₀| := by
      have htri : |q.2| ≤ |q.2 - δ₀| + |δ₀| := by
        calc |q.2| = |(q.2 - δ₀) + δ₀| := by ring_nf
          _ ≤ |q.2 - δ₀| + |δ₀| := abs_add_le _ _
      linarith
    rw [show (β₀ + ⟪q.1, β⟫ + q.2) - (β₀ + δ₀ + ⟪q.1, β⟫) = q.2 - δ₀ by ring, hℓ_const _ hge]
  refine ⟨(integrable_const c).congr (ae_eq_symm hae), ?_⟩
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Bounded-predictor shift invariance of clipped losses**: when `‖X‖ ≤ 1` `P_X`-a.s. and
`‖δ‖ ≤ 5`, every shifted coefficient vector `β + δ` achieves identical expected loss `c`. -/
theorem clippedLoss_boundedPredictor_shift_invariant {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (ℓ : ℝ → ℝ) {c : ℝ} (hℓ_const : ∀ z : ℝ, 5 ≤ z → ℓ z = c)
    (β δ : EuclideanSpace ℝ (Fin p)) (hX : ∀ᵐ x ∂P_X, ‖x‖ ≤ 1) (hδ : ‖δ‖ ≤ 5) :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ ℓ |((⟪q.1, β⟫ + q.2) - ⟪q.1, β + δ⟫)|)
      (P_X.prod uniformNoiseMix) ∧
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        ℓ |((⟪q.1, β⟫ + q.2) - ⟪q.1, β + δ⟫)| ∂(P_X.prod uniformNoiseMix) = c := by
  have hae : ∀ᵐ q : EuclideanSpace ℝ (Fin p) × ℝ ∂(P_X.prod uniformNoiseMix),
      ℓ |((⟪q.1, β⟫ + q.2) - ⟪q.1, β + δ⟫)| = c := by
    have hfst := (measurePreserving_fst (μ := P_X) (ν := uniformNoiseMix)).quasiMeasurePreserving.ae
      hX
    have hsnd := (measurePreserving_snd (μ := P_X) (ν := uniformNoiseMix)).quasiMeasurePreserving.ae
      ae_abs_ge_ten_uniformNoiseMix
    filter_upwards [hfst, hsnd] with q hq1 hq2
    have hcs : |⟪q.1, δ⟫| ≤ 5 := by
      calc |⟪q.1, δ⟫| ≤ ‖q.1‖ * ‖δ‖ := abs_real_inner_le_norm q.1 δ
        _ ≤ 1 * 5 := mul_le_mul hq1 hδ (norm_nonneg δ) zero_le_one
        _ = 5 := one_mul 5
    have hge : 5 ≤ |q.2 - ⟪q.1, δ⟫| := by
      have htri : |q.2| ≤ |q.2 - ⟪q.1, δ⟫| + |⟪q.1, δ⟫| := by
        calc |q.2| = |(q.2 - ⟪q.1, δ⟫) + ⟪q.1, δ⟫| := by ring_nf
          _ ≤ |q.2 - ⟪q.1, δ⟫| + |⟪q.1, δ⟫| := abs_add_le _ _
      linarith
    rw [show (⟪q.1, β⟫ + q.2) - ⟪q.1, β + δ⟫ = q.2 - ⟪q.1, δ⟫ by rw [inner_add_right]; ring,
      hℓ_const _ hge]
  refine ⟨(integrable_const c).congr (ae_eq_symm hae), ?_⟩
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Clipped squared loss `min ((y - ŷ)^2) M`. -/
def clippedSqLoss (M y yHat : ℝ) : ℝ := min ((y - yHat) ^ 2) M

theorem clippedSqLoss_def (M y yHat : ℝ) : clippedSqLoss M y yHat = min ((y - yHat) ^ 2) M := rfl

@[simp, grind =]
theorem clippedSqLoss_apply (M y yHat : ℝ) :
    clippedSqLoss M y yHat = min ((y - yHat) ^ 2) M := rfl

/-- Under `uniformNoiseMix` and `clippedSqLoss 25`, all intercept shifts `|δ₀| ≤ 5` yield
identical expected test loss `25`. -/
theorem clippedSqLoss_intercept_shift_indistinguishable {p : ℕ}
    (P_X : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure P_X]
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 5) :
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        clippedSqLoss 25 (β₀ + ⟪q.1, β⟫ + q.2) (β₀ + δ₀ + ⟪q.1, β⟫)
          ∂(P_X.prod uniformNoiseMix) = 25 := by
  let ℓ : ℝ → ℝ := fun z ↦ min (z ^ 2) 25
  have hℓ_const : ∀ z : ℝ, 5 ≤ z → ℓ z = 25 := fun z hz ↦ min_eq_right (by nlinarith)
  have hinv := clippedLoss_intercept_shift_invariant P_X ℓ hℓ_const β₀ β hδ₀
  simpa only [ℓ, clippedSqLoss_apply, sq_abs] using hinv.2

end ClippedLosses

section MonotoneLossTransforms

/-- Two-point probability measure `0.75 δ₀ + 0.25 δ₄` with mean `1` demonstrating bias under
`Real.arctan ∘ squaredLoss`. -/
noncomputable def arctanBiasWitness : Measure ℝ :=
  ENNReal.ofReal (3 / 4) • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 / 4) • Measure.dirac (4 : ℝ)

theorem arctanBiasWitness_def :
    arctanBiasWitness =
      ENNReal.ofReal (3 / 4) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (4 : ℝ) := rfl

/-- `arctanBiasWitness` belongs to `secondMomentMeasures`. -/
theorem arctanBiasWitness_mem_secondMomentMeasures : arctanBiasWitness ∈ secondMomentMeasures := by
  rw [arctanBiasWitness_def, show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num]
  exact convexMix_mem_secondMomentMeasures (by norm_num) (by norm_num)
    (dirac_mem_secondMomentMeasures 0) (dirac_mem_secondMomentMeasures 4)

private lemma integral_arctanBiasWitness (f : ℝ → ℝ) :
    ∫ y : ℝ, f y ∂arctanBiasWitness = (3 / 4 : ℝ) * f 0 + (1 / 4 : ℝ) * f 4 := by
  rw [arctanBiasWitness_def,
    integral_add_measure
      ((integrable_dirac (by simp) : Integrable f (Measure.dirac (0 : ℝ))).smul_measure
        ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp) : Integrable f (Measure.dirac (4 : ℝ))).smul_measure
        ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    integral_dirac, integral_dirac]

/-- `arctanBiasWitness` has mean `1`. -/
theorem integral_id_arctanBiasWitness : ∫ y : ℝ, y ∂arctanBiasWitness = 1 := by
  change ∫ y : ℝ, (id : ℝ → ℝ) y ∂arctanBiasWitness = 1
  rw [integral_arctanBiasWitness id]; norm_num

/-- **Non-commutativity of monotone bounded transformation and expectation (Sec. 3.3)**:
for `h = Real.arctan` and `L = squaredLoss` at the mean `t = 1` of `arctanBiasWitness`,
`E[arctan(L(Y, 1))] < arctan(E[L(Y, 1)])`. -/
theorem arctan_squaredLoss_noncommute :
    ∫ y : ℝ, Real.arctan (squaredLoss y 1) ∂arctanBiasWitness <
        Real.arctan (∫ y : ℝ, squaredLoss y 1 ∂arctanBiasWitness) ∧
      ∫ y : ℝ, Real.arctan (squaredLoss y 1) ∂arctanBiasWitness ≠
        Real.arctan (∫ y : ℝ, squaredLoss y 1 ∂arctanBiasWitness) := by
  have hlhs : ∫ y : ℝ, Real.arctan (squaredLoss y 1) ∂arctanBiasWitness =
      (3 / 4 : ℝ) * (Real.pi / 4) + (1 / 4 : ℝ) * Real.arctan 9 := by
    rw [integral_arctanBiasWitness]; norm_num [squaredLoss_apply, Real.arctan_one]
  have hrhs_arg : ∫ y : ℝ, squaredLoss y 1 ∂arctanBiasWitness = 3 := by
    rw [integral_arctanBiasWitness]; norm_num [squaredLoss_apply]
  have harc9 : Real.arctan 9 < Real.pi / 2 := Real.arctan_lt_pi_div_two 9
  have hpi_div3_lt : Real.pi / 3 < Real.arctan 3 := by
    rw [← Real.arctan_sqrt_three]
    exact Real.arctan_strictMono (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  have hlt : ∫ y : ℝ, Real.arctan (squaredLoss y 1) ∂arctanBiasWitness <
      Real.arctan (∫ y : ℝ, squaredLoss y 1 ∂arctanBiasWitness) := by
    rw [hlhs, hrhs_arg]; linarith [Real.pi_pos]
  exact ⟨hlt, hlt.ne⟩

/-- **Bias under `Real.arctan ∘ squaredLoss`**: on `arctanBiasWitness ∈ secondMomentMeasures`,
the true mean `1` has strictly higher `arctan`-transformed squared risk than the wrong prediction
`0`. -/
theorem arctan_squaredLoss_strictly_prefers_wrong_action :
    (1 : ℝ) ∈ Statistics.meanMeasureSet arctanBiasWitness ∧
      (0 : ℝ) ∉ Statistics.meanMeasureSet arctanBiasWitness ∧
      ∫ y : ℝ, Real.arctan (squaredLoss y 0) ∂arctanBiasWitness <
        ∫ y : ℝ, Real.arctan (squaredLoss y 1) ∂arctanBiasWitness := by
  have hmean : (1 : ℝ) ∈ Statistics.meanMeasureSet arctanBiasWitness := by
    rw [Statistics.mem_meanMeasureSet_iff, integral_id_arctanBiasWitness]
  have hnot : (0 : ℝ) ∉ Statistics.meanMeasureSet arctanBiasWitness := by
    rw [Statistics.mem_meanMeasureSet_iff, integral_id_arctanBiasWitness]; norm_num
  have h0 : ∫ y : ℝ, Real.arctan (squaredLoss y 0) ∂arctanBiasWitness =
      (1 / 4 : ℝ) * Real.arctan 16 := by
    rw [integral_arctanBiasWitness]; norm_num [squaredLoss_apply]
  have h1 : ∫ y : ℝ, Real.arctan (squaredLoss y 1) ∂arctanBiasWitness =
      (3 / 4 : ℝ) * (Real.pi / 4) + (1 / 4 : ℝ) * Real.arctan 9 := by
    rw [integral_arctanBiasWitness]; norm_num [squaredLoss_apply, Real.arctan_one]
  have harc9_pos : 0 < Real.arctan 9 := Real.arctan_pos.mpr (by norm_num)
  have harc16 : Real.arctan 16 < Real.pi / 2 := Real.arctan_lt_pi_div_two 16
  refine ⟨hmean, hnot, ?_⟩
  rw [h0, h1]; linarith [Real.pi_pos]

/-- `Real.arctan ∘ squaredLoss` fails measure consistency (and strict consistency) for
`Statistics.meanMeasureSet` on `secondMomentMeasures`. -/
theorem arctan_squaredLoss_not_isMeasureConsistent_mean :
    ¬ Statistics.IsMeasureConsistent secondMomentMeasures Statistics.meanMeasureSet
        (fun p : ℝ × ℝ ↦ Real.arctan (squaredLoss p.2 p.1)) := by
  intro hcons
  have h := arctan_squaredLoss_strictly_prefers_wrong_action
  have hle := ((Statistics.isMeasureConsistent_iff.mp hcons).2
    arctanBiasWitness arctanBiasWitness_mem_secondMomentMeasures 0).2 1 h.1
  linarith [h.2.2]

theorem arctan_squaredLoss_not_isConsistentFor_mean :
    ¬ isConsistentFor secondMomentMeasures Statistics.meanMeasureSet
        (fun yHat y ↦ Real.arctan (squaredLoss y yHat)) :=
  arctan_squaredLoss_not_isMeasureConsistent_mean

/-- Positive affine transformations `z ↦ a * z + b` (`0 < a`) preserve measure-level strict
consistency on any family of probability measures. -/
theorem isMeasureStrictlyConsistent_affine {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ℱ : Set (Measure α)} (hprob : ∀ P ∈ ℱ, IsProbabilityMeasure P) {T : Measure α → Set β}
    {s : β × α → ℝ} (hs : Statistics.IsMeasureStrictlyConsistent ℱ T s)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Statistics.IsMeasureStrictlyConsistent ℱ T (fun p ↦ a * s p + b) := by
  refine Statistics.isMeasureStrictlyConsistent_iff.mpr
    ⟨(measurable_const.mul hs.measurable).add measurable_const, fun P hP x ↦ ?_⟩
  have : IsProbabilityMeasure P := hprob P hP
  refine ⟨((hs.integrable hP x).const_mul a).add (integrable_const b), fun t ht ↦ ?_⟩
  have hint_t : Integrable (fun y ↦ a * s (t, y)) P := (hs.integrable hP t).const_mul a
  have hint_x : Integrable (fun y ↦ a * s (x, y)) P := (hs.integrable hP x).const_mul a
  rw [integral_add hint_t (integrable_const b), integral_add hint_x (integrable_const b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hle := hs.expectedScore_le hP ht x
  refine ⟨by nlinarith [ha], fun heq ↦ ?_⟩
  have hmul_eq : a * ∫ y, s (x, y) ∂P = a * ∫ y, s (t, y) ∂P := by linarith
  exact ((Statistics.isMeasureStrictlyConsistent_iff.mp hs).2 P hP x).2 t ht
    |>.2 (mul_left_cancel₀ ha.ne' hmul_eq)

/-- **Affine transformations do not cure Cauchy non-integrability**: for `a ≠ 0`, `b : ℝ`,
`0 < t`, and `gamma ≠ 0`, `(y ↦ a * (x - y)^2 + b)` is not integrable under
`cauchyContaminatedLaw t F x0 gamma`. -/
theorem not_integrable_affine_squaredLoss_cauchyContaminatedLaw (F : Measure ℝ) {t : ℝ}
    (ht : 0 < t) (x0 : ℝ) {gamma : ℝ≥0} (hgamma : gamma ≠ 0) {a : ℝ} (ha : a ≠ 0) (b x : ℝ) :
    ¬ Integrable (fun y : ℝ ↦ a * squaredLoss y x + b) (cauchyContaminatedLaw t F x0 gamma) := by
  intro hint
  rw [cauchyContaminatedLaw_def] at hint
  have hsmul : Integrable (fun y : ℝ ↦ a * squaredLoss y x + b)
      (ENNReal.ofReal t • cauchyMeasure x0 gamma) :=
    hint.mono_measure (Measure.le_add_left le_rfl)
  have hc0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hintC : Integrable (fun y : ℝ ↦ a * squaredLoss y x + b) (cauchyMeasure x0 gamma) :=
    (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).mp hsmul
  have hsq : Integrable (fun y : ℝ ↦ (y - x) ^ 2) (cauchyMeasure x0 gamma) := by
    have hfun : (fun y : ℝ ↦ (y - x) ^ 2) =
        fun y : ℝ ↦ a⁻¹ * ((a * squaredLoss y x + b) - b) := by
      ext y; simp only [squaredLoss_apply]; field_simp [ha]; ring
    rw [hfun]
    exact (hintC.sub (integrable_const b)).const_mul a⁻¹
  exact Statistics.not_integrable_sq_cauchyMeasure x0 hgamma x hsq

/-- Any nondegenerate affine transformation of `squaredLoss` fails measure consistency on any
family containing `cauchyContaminatedLaw t F x0 gamma` (`0 < t`, `gamma ≠ 0`). -/
theorem affine_squaredLoss_not_isMeasureConsistent_of_mem_cauchyContaminatedLaw
    {ℱ : Set (Measure ℝ)} (T : Measure ℝ → Set ℝ) {F : Measure ℝ} {t : ℝ} (ht : 0 < t)
    {x0 : ℝ} {gamma : ℝ≥0} (hgamma : gamma ≠ 0)
    (hmem : cauchyContaminatedLaw t F x0 gamma ∈ ℱ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ¬ Statistics.IsMeasureConsistent ℱ T (fun p : ℝ × ℝ ↦ a * squaredLoss p.2 p.1 + b) := by
  intro hcons
  exact not_integrable_affine_squaredLoss_cauchyContaminatedLaw F ht x0 hgamma ha b 0
    ((Statistics.isMeasureConsistent_iff.mp hcons).2 _ hmem 0).1

end MonotoneLossTransforms

end OracleClippedAndTransforms

end Papers.arxiv_2405_09943
