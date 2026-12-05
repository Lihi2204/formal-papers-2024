module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Medovikov, Valentyn Panchenko, Artem
   Prokhorov, "Efficient estimation of parameters in marginals in semiparametric multivariate
   models", arXiv:2401.17334 (v1), https://arxiv.org/abs/2401.17334. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2401_17334.BernsteinSieve

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Location Witness Setup and Shared Verification Lemmas

Shared bivariate Gaussian location marginal family, compact parameter domain, bounded interior
Hölder copula density class, independence and FGM (`θ = 1 / 2`) copula instances, and general
verification lemmas for Assumptions A1 and A2 used by non-vacuity witnesses and errata disproofs.

## Main declarations

* `Papers.«arxiv-2401.17334».gaussLocPDF`, `Papers.«arxiv-2401.17334».gaussLocParamBall`,
  `Papers.«arxiv-2401.17334».boundedHolderCopulaSpace`,
  `Papers.«arxiv-2401.17334».gaussLocIndepCopula`, `Papers.«arxiv-2401.17334».fgmHalfCopula`,
  `Papers.«arxiv-2401.17334».gaussLocSampleMean`, `Papers.«arxiv-2401.17334».gaussLocRate`:
  concrete bivariate unit-variance Gaussian location family, parameter ball `closedBall 0 1`,
  bounded Hölder copula class, copula density instances, sample mean, and rate sequence.
* `Papers.«arxiv-2401.17334».gaussLoc_assumptionA1_of_mem`,
  `Papers.«arxiv-2401.17334».gaussLoc_assumptionA2_of_bound`: reusable verification theorems for
  `AssumptionA1` and `AssumptionA2` on `boundedHolderCopulaSpace 2 1`.

## Source correspondence

* Supports intended-domain non-vacuity and source discrepancies verification for Assumptions
  A1–A4 in
  `sieve_v2.tex` (`arXiv:2401.17334v1`, Section `\label{section::sieve_mle}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17334

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Gaussian Location Family and Bounded-Density Copula Space -/

section GaussianLocationSetup

/-- Bivariate unit-variance Gaussian location marginal density `f_j(x; β) = φ(x - β_j)`. -/
def gaussLocPDF (j : Fin 2) (β : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (β.ofLp j) 1 x
theorem gaussLocPDF_def : gaussLocPDF = fun (j : Fin 2) (β : EuclideanSpace ℝ (Fin 2)) x ↦
    ProbabilityTheory.gaussianPDFReal (β.ofLp j) 1 x := (rfl)
@[simp, grind =]
theorem gaussLocPDF_apply (j : Fin 2) (β : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    gaussLocPDF j β x = ProbabilityTheory.gaussianPDFReal (β.ofLp j) 1 x := (rfl)

/-- Compact parameter domain `B = closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def gaussLocParamBall : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
theorem gaussLocParamBall_def :
    gaussLocParamBall = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := (rfl)
@[simp, grind =]
theorem mem_gaussLocParamBall_iff {β : EuclideanSpace ℝ (Fin 2)} :
    β ∈ gaussLocParamBall ↔ β ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := Iff.rfl

/-- Interior Hölder log-copula densities bounded above and away from zero on `[0, 1]^m`. -/
def boundedHolderCopulaSpace (m : ℕ) (r : ℝ) : Set ((Fin m → ℝ) → ℝ) :=
  {c | IsHolderLogCopulaDensity m r c ∧
    ∃ δ > (0 : ℝ), ∀ u ∈ copulaUnitCube (Fin m), δ ≤ c u ∧ c u ≤ δ⁻¹}
theorem boundedHolderCopulaSpace_def (m : ℕ) (r : ℝ) : boundedHolderCopulaSpace m r =
    {c | IsHolderLogCopulaDensity m r c ∧
      ∃ δ > (0 : ℝ), ∀ u ∈ copulaUnitCube (Fin m), δ ≤ c u ∧ c u ≤ δ⁻¹} := (rfl)
@[simp, grind =]
theorem mem_boundedHolderCopulaSpace_iff {m : ℕ} {r : ℝ} {c : (Fin m → ℝ) → ℝ} :
    c ∈ boundedHolderCopulaSpace m r ↔ IsHolderLogCopulaDensity m r c ∧
      ∃ δ > (0 : ℝ), ∀ u ∈ copulaUnitCube (Fin m), δ ≤ c u ∧ c u ≤ δ⁻¹ := Iff.rfl

/-- Bivariate independence copula density `(MultivariateCopulaDensity.indep 2 : _ → ℝ)`. -/
def gaussLocIndepCopula : (Fin 2 → ℝ) → ℝ :=
  (MultivariateCopulaDensity.indep 2 : (Fin 2 → ℝ) → ℝ)
theorem gaussLocIndepCopula_def :
    gaussLocIndepCopula = (MultivariateCopulaDensity.indep 2 : (Fin 2 → ℝ) → ℝ) := (rfl)
@[simp, grind =]
theorem gaussLocIndepCopula_apply (u : Fin 2 → ℝ) : gaussLocIndepCopula u = 1 :=
  MultivariateCopulaDensity.indep_apply 2 u

/-- Bivariate FGM copula density with dependence parameter `θ = 1 / 2`. -/
def fgmHalfCopula : (Fin 2 → ℝ) → ℝ :=
  (MultivariateCopulaDensity.fgm (d := 2) (1 / 2)
    (show (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) : (Fin 2 → ℝ) → ℝ)
theorem fgmHalfCopula_def : fgmHalfCopula =
    (MultivariateCopulaDensity.fgm (d := 2) (1 / 2)
      (show (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) :
      (Fin 2 → ℝ) → ℝ) := (rfl)
@[simp, grind =]
theorem fgmHalfCopula_apply (u : Fin 2 → ℝ) :
    fgmHalfCopula u = 1 + (1 / 2 : ℝ) * ((1 - 2 * u 0) * (1 - 2 * u 1)) := by
  rw [fgmHalfCopula_def, MultivariateCopulaDensity.fgm_apply, Fin.prod_univ_two]

/-- Sample mean estimator `(1 / N) ∑ i, ω i` for `gaussLocPDF`. -/
def gaussLocSampleMean (N : ℕ) (ω : Fin N → Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, WithLp.toLp 2 (ω i)
theorem gaussLocSampleMean_def (N : ℕ) :
    gaussLocSampleMean N = fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, WithLp.toLp 2 (ω i) := (rfl)
@[simp, grind =]
theorem gaussLocSampleMean_apply (N : ℕ) (ω : Fin N → Fin 2 → ℝ) :
    gaussLocSampleMean N ω = (N : ℝ)⁻¹ • ∑ i : Fin N, WithLp.toLp 2 (ω i) := (rfl)

/-- Rate sequence `δ_N = (N + 1) ^ (-1 / 2)` for `AssumptionA4`. -/
def gaussLocRate (N : ℕ) : ℝ := ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))
theorem gaussLocRate_def : gaussLocRate = fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := (rfl)
@[simp, grind =]
theorem gaussLocRate_apply (N : ℕ) : gaussLocRate N = ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := (rfl)

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (h : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (h.map_eq ▸ hg)]

private lemma abs_one_sub_two_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |1 - 2 * x| ≤ 1 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform `[1 / 2, 3 / 2]` bounds on `fgmHalfCopula` over `[0, 1]^2`. -/
theorem fgmHalfCopula_bounds {u : Fin 2 → ℝ} (hu : u ∈ copulaUnitCube (Fin 2)) :
    1 / 2 ≤ fgmHalfCopula u ∧ fgmHalfCopula u ≤ 3 / 2 := by
  rw [mem_copulaUnitCube_iff] at hu
  have h01 : |(1 / 2 : ℝ) * ((1 - 2 * u 0) * (1 - 2 * u 1))| ≤ 1 / 2 := by
    have h0 := abs_one_sub_two_le_one (hu 0).1 (hu 0).2
    have h1 := abs_one_sub_two_le_one (hu 1).1 (hu 1).2
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [abs_nonneg (1 - 2 * u 0), abs_nonneg (1 - 2 * u 1)]
  rw [fgmHalfCopula_apply]; constructor <;> linarith [(abs_le.mp h01).1, (abs_le.mp h01).2]

/-- Every `β : EuclideanSpace ℝ (Fin 2)` defines valid Gaussian location marginal densities. -/
theorem isMarginalDensityAt_gaussLocPDF (β : EuclideanSpace ℝ (Fin 2)) :
    IsMarginalDensityAt gaussLocPDF β :=
  isMarginalDensityAt_iff.mpr fun _ ↦ ⟨integrable_gaussianPDFReal _ _,
    ae_of_all _ fun x ↦ gaussianPDFReal_nonneg _ _ x, integral_gaussianPDFReal_eq_one _ one_ne_zero⟩

/-- Each marginal measure of `gaussLocPDF` equals `gaussianReal (β.ofLp j) 1`. -/
theorem marginalMeasure_gaussLocPDF (β : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    marginalMeasure gaussLocPDF β j = gaussianReal (β.ofLp j) 1 := by
  rw [marginalMeasure_def, gaussianReal_of_var_ne_zero _ one_ne_zero]
  simp only [gaussianPDF_def, gaussLocPDF_apply]

/-- Each marginal CDF of `gaussLocPDF` shifts `cdf (gaussianReal 0 1)`. -/
theorem marginalCDF_gaussLocPDF (β : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) (x : ℝ) :
    marginalCDF gaussLocPDF β j x = cdf (gaussianReal 0 1) (x - β.ofLp j) := by
  rw [marginalCDF_apply, marginalMeasure_gaussLocPDF,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ one_ne_zero]; simp

/-- The CDF transform of `gaussLocPDF` always lands inside the open unit cube `(0, 1)^2`. -/
theorem cdfTransform_gaussLocPDF_mem_openCube (β : EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ) :
    cdfTransform gaussLocPDF β y ∈ copulaOpenCube (Fin 2) := by
  rw [mem_copulaOpenCube_iff]; intro j; rw [cdfTransform_apply, marginalCDF_gaussLocPDF]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- Under `gaussLocIndepCopula`, `jointMeasure` is the product of coordinate Gaussians. -/
theorem jointMeasure_gaussLocPDF_indep (β : EuclideanSpace ℝ (Fin 2)) :
    jointMeasure gaussLocPDF β gaussLocIndepCopula =
      Measure.pi fun j : Fin 2 ↦ gaussianReal (β.ofLp j) 1 := by
  rw [jointMeasure_eq_withDensity, volume_pi]
  simp_rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianPDF_def]
  rw [TauCeti.pi_withDensity (fun _ : Fin 2 ↦ (volume : Measure ℝ))
    (fun j ↦ (measurable_gaussianPDFReal (β.ofLp j) 1).ennreal_ofReal)]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [jointPDF_apply, gaussLocIndepCopula_apply, mul_one]; simp_rw [gaussLocPDF_apply]
  exact ENNReal.ofReal_prod_of_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _

/-- `gaussLocIndepCopula` lies in `boundedHolderCopulaSpace 2 1`. -/
theorem gaussLocIndepCopula_mem_boundedHolderCopulaSpace :
    gaussLocIndepCopula ∈ boundedHolderCopulaSpace 2 1 :=
  mem_boundedHolderCopulaSpace_iff.mpr
    ⟨bernsteinSieveSpace_subset_holderLogCopula 2 2 one_pos (indep_mem_bernsteinSieveSpace 2 2),
      1, one_pos, fun _ _ ↦ by simp⟩

/-- `fgmHalfCopula` lies in `boundedHolderCopulaSpace 2 1`. -/
theorem fgmHalfCopula_mem_boundedHolderCopulaSpace :
    fgmHalfCopula ∈ boundedHolderCopulaSpace 2 1 :=
  mem_boundedHolderCopulaSpace_iff.mpr
    ⟨bernsteinSieveSpace_subset_holderLogCopula 2 2 one_pos
      (fgm_mem_bernsteinSieveSpace_two ⟨by norm_num, by norm_num⟩), 1 / 2, by norm_num,
      fun _ hu ↦ ⟨(fgmHalfCopula_bounds hu).1, (fgmHalfCopula_bounds hu).2.trans (by norm_num)⟩⟩

/-- Every marginal density `gaussLocPDF j b x` is bounded above by `1`. -/
theorem gaussLocPDF_le_one (j : Fin 2) (b : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    gaussLocPDF j b x ≤ 1 := by
  rw [gaussLocPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  exact (mul_le_mul (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])))
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      two_pos.le)) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

/-- Explicit log-marginal density formula `log (gaussLocPDF j b x)`. -/
theorem log_gaussLocPDF_eq (j : Fin 2) (b : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    Real.log (gaussLocPDF j b x) =
      Real.log ((Real.sqrt (2 * Real.pi))⁻¹) - (x - b.ofLp j) ^ 2 / 2 := by
  rw [gaussLocPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))).ne'
    (Real.exp_pos _).ne', Real.log_exp]; ring

private lemma log_gaussLocPDF_fun_eq (j : Fin 2) (x : ℝ) :
    (fun b' : EuclideanSpace ℝ (Fin 2) ↦ Real.log (gaussLocPDF j b' x)) = fun b' ↦
      Real.log ((Real.sqrt (2 * Real.pi))⁻¹) -
        ((x - EuclideanSpace.proj (𝕜 := ℝ) j b') ^ 2) * (1 / 2 : ℝ) := by
  ext b'; rw [log_gaussLocPDF_eq]; change _ = _ - (x - b'.ofLp j) ^ 2 * (1 / 2); ring

/-- Fréchet derivative of `b ↦ log (gaussLocPDF j b x)`. -/
theorem hasFDerivAt_log_gaussLocPDF (j : Fin 2) (b : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    HasFDerivAt (fun b' ↦ Real.log (gaussLocPDF j b' x))
      ((x - b.ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j) b := by
  rw [log_gaussLocPDF_fun_eq]
  convert ((((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := b)).const_sub x).pow 2
    |>.mul_const (1 / 2 : ℝ)).const_sub (Real.log ((Real.sqrt (2 * Real.pi))⁻¹)) using 2
  ext v; simp; ring

/-- Fréchet derivative of `b ↦ marginalCDF gaussLocPDF b j x`. -/
theorem hasFDerivAt_marginalCDF_gaussLocPDF (j : Fin 2) (b : EuclideanSpace ℝ (Fin 2))
    (x : ℝ) : HasFDerivAt (fun b' ↦ marginalCDF gaussLocPDF b' j x)
      ((-gaussLocPDF j b x) • EuclideanSpace.proj (𝕜 := ℝ) j) b := by
  have heq : (fun b' : EuclideanSpace ℝ (Fin 2) ↦ marginalCDF gaussLocPDF b' j x) =
      (cdf (gaussianReal 0 1)) ∘ (fun b' ↦ x - EuclideanSpace.proj (𝕜 := ℝ) j b') := by
    ext b'; rw [marginalCDF_gaussLocPDF]; rfl
  have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 (x - b.ofLp j) = gaussLocPDF j b x := by
    rw [gaussLocPDF_apply, ProbabilityTheory.gaussianPDFReal_sub, zero_add]
  rw [heq]
  simpa [hpdf, smul_neg, neg_smul] using (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0
    one_ne_zero (x - b.ofLp j)).comp_hasFDerivAt b
    (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := b)).const_sub x)

private lemma norm_proj_le_one (j : Fin 2) : ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using PiLp.norm_apply_le v j

/-- Strict positivity of `jointPDF gaussLocPDF β c y` for bounded Hölder copulas. -/
theorem jointPDF_pos_of_mem {c : (Fin 2 → ℝ) → ℝ}
    (hc : c ∈ boundedHolderCopulaSpace 2 1) (β : EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ) :
    0 < jointPDF gaussLocPDF β c y := by
  rcases mem_boundedHolderCopulaSpace_iff.mp hc with ⟨_, δ, hδ, hbd⟩
  rw [jointPDF_apply]
  exact mul_pos (Finset.prod_pos fun _ _ ↦ gaussianPDFReal_pos _ _ _ one_ne_zero)
    (lt_of_lt_of_le hδ (hbd _ (copulaOpenCube_subset_copulaUnitCube _
      (cdfTransform_gaussLocPDF_mem_openCube β y))).1)

/-- Pushing the independent Gaussian location joint measure forward by `cdfTransform` gives
`unitCubeMeasure (Fin 2)`. -/
theorem map_cdfTransform_gaussLoc_indep (β : EuclideanSpace ℝ (Fin 2)) :
    (jointMeasure gaussLocPDF β gaussLocIndepCopula).map (cdfTransform gaussLocPDF β) =
      unitCubeMeasure (Fin 2) := by
  have hci := (isHolderLogCopulaDensity_iff.mp
    (mem_boundedHolderCopulaSpace_iff.mp gaussLocIndepCopula_mem_boundedHolderCopulaSpace).1).1
  have h1 := map_cdfTransform_jointMeasure (isMarginalDensityAt_gaussLocPDF β) hci
  have hme : hci.measure = unitCubeMeasure (Fin 2) := by
    rw [IsMultivariateCopulaDensity.measure_def]; simp [gaussLocIndepCopula_apply]
  rwa [hme] at h1

/-- Lebesgue measure is absolutely continuous with respect to `jointMeasure gaussLocPDF β c`
whenever `c ∈ boundedHolderCopulaSpace 2 1`. -/
theorem volume_ac_jointMeasure_of_mem {c : (Fin 2 → ℝ) → ℝ}
    (hc : c ∈ boundedHolderCopulaSpace 2 1) (β : EuclideanSpace ℝ (Fin 2)) :
    (volume : Measure (Fin 2 → ℝ)) ≪ jointMeasure gaussLocPDF β c := by
  rw [jointMeasure_eq_withDensity gaussLocPDF β c]
  have hc_cop := (isHolderLogCopulaDensity_iff.mp (mem_boundedHolderCopulaSpace_iff.mp hc).1).1
  exact MeasureTheory.withDensity_absolutelyContinuous'
    (integrable_jointPDF (isMarginalDensityAt_gaussLocPDF β) hc_cop).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (jointPDF_pos_of_mem hc β y)).ne')

/-- Quadratic growth envelope criterion for integrability under `jointMeasure gaussLocPDF 0 c₀`. -/
theorem integrable_gaussLoc_of_quad {c₀ : (Fin 2 → ℝ) → ℝ}
    (hc₀ : c₀ ∈ boundedHolderCopulaSpace 2 1) {g : (Fin 2 → ℝ) → ℝ}
    (hg_meas : AEStronglyMeasurable g (jointMeasure gaussLocPDF 0 c₀))
    {A B : ℝ} (hg_bd : ∀ y : Fin 2 → ℝ, |g y| ≤ A + B * ∑ j : Fin 2, (y j) ^ 2) :
    Integrable g (jointMeasure gaussLocPDF 0 c₀) := by
  rcases mem_boundedHolderCopulaSpace_iff.mp hc₀ with ⟨hc₀_hold, δ₀, hδ₀, hc₀_bd⟩
  have hc₀_cop := (isHolderLogCopulaDensity_iff.mp hc₀_hold).1
  have hci_cop := (isHolderLogCopulaDensity_iff.mp
    (mem_boundedHolderCopulaSpace_iff.mp gaussLocIndepCopula_mem_boundedHolderCopulaSpace).1).1
  have h0_marg := isMarginalDensityAt_gaussLocPDF 0
  have _ : IsProbabilityMeasure (jointMeasure gaussLocPDF 0 gaussLocIndepCopula) :=
    isProbabilityMeasure_jointMeasure h0_marg hci_cop
  have hint_sq : ∀ j : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ (y j) ^ 2)
      (jointMeasure gaussLocPDF 0 gaussLocIndepCopula) := fun j ↦ by
    rw [jointMeasure_gaussLocPDF_indep 0]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) j
      ).integrable_comp_of_integrable
      (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hint_env_vol : Integrable (fun y : Fin 2 → ℝ ↦
      jointPDF gaussLocPDF 0 gaussLocIndepCopula y * (A + B * ∑ j : Fin 2, (y j) ^ 2)) volume := by
    simp_rw [← smul_eq_mul]
    rw [← TauCeti.Probability.integrable_withDensity_ofReal_iff
      (integrable_jointPDF h0_marg hci_cop).aemeasurable (ae_nonneg_jointPDF h0_marg hci_cop),
      ← jointMeasure_eq_withDensity]
    simp_rw [Fin.sum_univ_two]
    exact (integrable_const A).add (((hint_sq 0).add (hint_sq 1)).const_mul B)
  have hcont_env : Continuous (fun y : Fin 2 → ℝ ↦ A + B * ∑ j : Fin 2, (y j) ^ 2) := by
    simp_rw [Fin.sum_univ_two]
    exact continuous_const.add (continuous_const.mul
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)))
  have hint_env_c₀ : Integrable (fun y : Fin 2 → ℝ ↦ A + B * ∑ j : Fin 2, (y j) ^ 2)
      (jointMeasure gaussLocPDF 0 c₀) := by
    rw [jointMeasure_eq_withDensity, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (integrable_jointPDF h0_marg hc₀_cop).aemeasurable (ae_nonneg_jointPDF h0_marg hc₀_cop)]
    refine (hint_env_vol.const_mul δ₀⁻¹).mono'
      ((integrable_jointPDF h0_marg hc₀_cop).aestronglyMeasurable.mul
        hcont_env.measurable.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    have hc_bd := hc₀_bd _ (copulaOpenCube_subset_copulaUnitCube _
      (cdfTransform_gaussLocPDF_mem_openCube 0 y))
    have hA_nn : 0 ≤ A + B * ∑ j : Fin 2, (y j) ^ 2 := (abs_nonneg (g y)).trans (hg_bd y)
    have hf_nn : 0 ≤ ∏ j : Fin 2, gaussLocPDF j 0 (y j) :=
      Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, jointPDF_apply,
      abs_of_nonneg (mul_nonneg hf_nn (hδ₀.le.trans hc_bd.1)), abs_of_nonneg hA_nn,
      jointPDF_apply, gaussLocIndepCopula_apply, mul_one]
    calc (∏ j : Fin 2, gaussLocPDF j 0 (y j)) * c₀ (cdfTransform gaussLocPDF 0 y) *
          (A + B * ∑ j : Fin 2, (y j) ^ 2)
        ≤ (∏ j : Fin 2, gaussLocPDF j 0 (y j)) * δ₀⁻¹ * (A + B * ∑ j : Fin 2, (y j) ^ 2) := by
          gcongr; exact hc_bd.2
      _ = _ := by ring
  exact hint_env_c₀.mono' hg_meas (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bd y)

private lemma integrable_logJointPDF_gaussLoc {c₀ : (Fin 2 → ℝ) → ℝ}
    (hc₀ : c₀ ∈ boundedHolderCopulaSpace 2 1) (β : EuclideanSpace ℝ (Fin 2))
    {c : (Fin 2 → ℝ) → ℝ} (hc : c ∈ boundedHolderCopulaSpace 2 1) :
    Integrable (logJointPDF gaussLocPDF β c) (jointMeasure gaussLocPDF 0 c₀) := by
  rcases mem_boundedHolderCopulaSpace_iff.mp hc with ⟨hc_hold, δ, hδ, hc_bd⟩
  have hqmp : QuasiMeasurePreserving (cdfTransform gaussLocPDF β)
      (jointMeasure gaussLocPDF β gaussLocIndepCopula) (unitCubeMeasure (Fin 2)) :=
    ⟨(measurable_cdfTransform gaussLocPDF β).aemeasurable,
      by rw [map_cdfTransform_gaussLoc_indep β]⟩
  have hac : jointMeasure gaussLocPDF 0 c₀ ≪ jointMeasure gaussLocPDF β gaussLocIndepCopula :=
    (jointMeasure_absolutelyContinuous_volume _ _ _).trans
      (volume_ac_jointMeasure_of_mem gaussLocIndepCopula_mem_boundedHolderCopulaSpace β)
  have hc_meas_u : AEStronglyMeasurable (fun u ↦ Real.log (c u)) (unitCubeMeasure (Fin 2)) :=
    (Real.measurable_log.comp_aemeasurable
      (isHolderLogCopulaDensity_iff.mp hc_hold).1.integrable.aemeasurable).aestronglyMeasurable
  have hlog_meas : AEStronglyMeasurable (logJointPDF gaussLocPDF β c)
      (jointMeasure gaussLocPDF 0 c₀) := by
    have heq : logJointPDF gaussLocPDF β c = fun y ↦
        (Real.log (gaussLocPDF 0 β (y 0)) + Real.log (gaussLocPDF 1 β (y 1))) +
          Real.log (c (cdfTransform gaussLocPDF β y)) := funext fun y ↦ by
      rw [logJointPDF_eq gaussLocPDF β c y (fun _ ↦ gaussianPDFReal_pos _ _ _ one_ne_zero)
        (lt_of_lt_of_le hδ (hc_bd _ (copulaOpenCube_subset_copulaUnitCube _
          (cdfTransform_gaussLocPDF_mem_openCube β y))).1), Fin.sum_univ_two]
    have hf_m : ∀ j : Fin 2, AEStronglyMeasurable
        (fun y : Fin 2 → ℝ ↦ Real.log (gaussLocPDF j β (y j))) (jointMeasure gaussLocPDF 0 c₀) :=
      fun j ↦ (Real.measurable_log.comp ((measurable_gaussianPDFReal (β.ofLp j) 1).comp
        (measurable_pi_apply j))).aestronglyMeasurable
    rw [heq]; exact ((hf_m 0).add (hf_m 1)).add
      ((hc_meas_u.comp_quasiMeasurePreserving hqmp).mono_ac hac)
  let A₀ := 2 * |Real.log ((Real.sqrt (2 * Real.pi))⁻¹)| +
    (β.ofLp 0) ^ 2 + (β.ofLp 1) ^ 2 + max |Real.log δ| |Real.log δ⁻¹|
  refine integrable_gaussLoc_of_quad hc₀ hlog_meas (A := A₀) (B := 1) fun y ↦ ?_
  have hbd := hc_bd _ (copulaOpenCube_subset_copulaUnitCube _
    (cdfTransform_gaussLocPDF_mem_openCube β y))
  have hc_pos : 0 < c (cdfTransform gaussLocPDF β y) := lt_of_lt_of_le hδ hbd.1
  have hc_log_bd : |Real.log (c (cdfTransform gaussLocPDF β y))| ≤
      max |Real.log δ| |Real.log δ⁻¹| := abs_le.mpr
    ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) (Real.log_le_log hδ hbd.1)),
      le_trans (Real.log_le_log hc_pos hbd.2) (le_trans (le_abs_self _) (le_max_right _ _))⟩
  have hf_bd : ∀ j : Fin 2, |Real.log (gaussLocPDF j β (y j))| ≤
      |Real.log ((Real.sqrt (2 * Real.pi))⁻¹)| + (y j) ^ 2 + (β.ofLp j) ^ 2 := fun j ↦ by
    rw [log_gaussLocPDF_eq]
    have hsq : (y j - β.ofLp j) ^ 2 / 2 ≤ (y j) ^ 2 + (β.ofLp j) ^ 2 := by
      nlinarith [sq_nonneg (y j + β.ofLp j)]
    have habs : |(y j - β.ofLp j) ^ 2 / 2| = (y j - β.ofLp j) ^ 2 / 2 :=
      abs_of_nonneg (by positivity)
    exact (abs_sub _ _).trans (by rw [habs]; linarith)
  rw [logJointPDF_eq gaussLocPDF β c y (fun _ ↦ gaussianPDFReal_pos _ _ _ one_ne_zero) hc_pos,
    Fin.sum_univ_two]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hc_log_bd)).trans
    (by rw [Fin.sum_univ_two]; linarith [hf_bd 0, hf_bd 1])

/-- Assumption A1 holds on `gaussLocPDF` and `gaussLocParamBall` for any
`c₀ ∈ boundedHolderCopulaSpace 2 1`. -/
theorem gaussLoc_assumptionA1_of_mem {c₀ : (Fin 2 → ℝ) → ℝ}
    (hc₀ : c₀ ∈ boundedHolderCopulaSpace 2 1) :
    AssumptionA1 gaussLocPDF gaussLocParamBall (boundedHolderCopulaSpace 2 1) 0 c₀ := by
  have hc₀_cop := (isHolderLogCopulaDensity_iff.mp (mem_boundedHolderCopulaSpace_iff.mp hc₀).1).1
  have h0_marg := isMarginalDensityAt_gaussLocPDF 0
  have _ : IsProbabilityMeasure (jointMeasure gaussLocPDF 0 c₀) :=
    isProbabilityMeasure_jointMeasure h0_marg hc₀_cop
  refine assumptionA1_iff.mpr ⟨isCompact_closedBall 0 1, ?_, hc₀, h0_marg, hc₀_cop,
    integrable_logJointPDF_gaussLoc hc₀ 0 hc₀, fun β _ c hc hβ_marg hc_cop ↦ ?_⟩
  · rw [gaussLocParamBall_def, interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  · have hlog_int := integrable_logJointPDF_gaussLoc hc₀ β hc
    have hlog0_int := integrable_logJointPDF_gaussLoc hc₀ 0 hc₀
    have hint_ratio : Integrable (fun y ↦ jointPDF gaussLocPDF β c y /
        jointPDF gaussLocPDF 0 c₀ y) (jointMeasure gaussLocPDF 0 c₀) := by
      rw [jointMeasure_eq_withDensity, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (integrable_jointPDF h0_marg hc₀_cop).aemeasurable (ae_nonneg_jointPDF h0_marg hc₀_cop)]
      exact (integrable_jointPDF hβ_marg hc_cop).congr (ae_of_all _ fun y ↦ by
        dsimp only; rw [smul_eq_mul, mul_div_cancel₀ _ (jointPDF_pos_of_mem hc₀ 0 y).ne'])
    have hint_val : ∫ y, jointPDF gaussLocPDF β c y / jointPDF gaussLocPDF 0 c₀ y
        ∂jointMeasure gaussLocPDF 0 c₀ = 1 := by
      rw [jointMeasure_eq_withDensity, TauCeti.Probability.integral_withDensity_ofReal
        (integrable_jointPDF h0_marg hc₀_cop).aemeasurable (ae_nonneg_jointPDF h0_marg hc₀_cop),
        show (fun y ↦ jointPDF gaussLocPDF 0 c₀ y •
          (jointPDF gaussLocPDF β c y / jointPDF gaussLocPDF 0 c₀ y)) = jointPDF gaussLocPDF β c
          from funext fun y ↦ by
            rw [smul_eq_mul, mul_div_cancel₀ _ (jointPDF_pos_of_mem hc₀ 0 y).ne']]
      exact integral_jointPDF_eq_one hβ_marg hc_cop
    let D : (Fin 2 → ℝ) → ℝ := fun y ↦
      (jointPDF gaussLocPDF β c y / jointPDF gaussLocPDF 0 c₀ y - 1) -
        (logJointPDF gaussLocPDF β c y - logJointPDF gaussLocPDF 0 c₀ y)
    have hD_nn : ∀ y, 0 ≤ D y := fun y ↦ by
      dsimp [D]; rw [logJointPDF_apply, logJointPDF_apply, ← Real.log_div
        (jointPDF_pos_of_mem hc β y).ne' (jointPDF_pos_of_mem hc₀ 0 y).ne']
      linarith [Real.log_le_sub_one_of_pos
        (div_pos (jointPDF_pos_of_mem hc β y) (jointPDF_pos_of_mem hc₀ 0 y))]
    have hD_int : Integrable D (jointMeasure gaussLocPDF 0 c₀) :=
      (hint_ratio.sub (integrable_const 1)).sub (hlog_int.sub hlog0_int)
    have hD_eq : ∫ y, D y ∂jointMeasure gaussLocPDF 0 c₀ =
        ∫ y, logJointPDF gaussLocPDF 0 c₀ y ∂jointMeasure gaussLocPDF 0 c₀ -
          ∫ y, logJointPDF gaussLocPDF β c y ∂jointMeasure gaussLocPDF 0 c₀ := by
      have h1 : ∫ y, (jointPDF gaussLocPDF β c y / jointPDF gaussLocPDF 0 c₀ y - 1)
          ∂jointMeasure gaussLocPDF 0 c₀ = 0 := by
        rw [integral_sub hint_ratio (integrable_const 1), hint_val, integral_const,
          Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, sub_self]
      have h2 := integral_sub (hint_ratio.sub (integrable_const 1)) (hlog_int.sub hlog0_int)
      have h3 := integral_sub hlog_int hlog0_int
      dsimp [D] at *; rw [h2, h1, zero_sub, h3, neg_sub]
    have hD_ge : 0 ≤ ∫ y, D y ∂jointMeasure gaussLocPDF 0 c₀ := integral_nonneg hD_nn
    refine ⟨hlog_int, by linarith, fun hge ↦ ?_⟩
    have hD_ae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hD_nn) hD_int).mp
      (le_antisymm (by linarith) hD_ge)
    have hpdf_ae_vol : jointPDF gaussLocPDF β c =ᵐ[volume] jointPDF gaussLocPDF 0 c₀ := by
      refine (volume_ac_jointMeasure_of_mem hc₀ 0).ae_le ?_
      filter_upwards [hD_ae] with y hy
      dsimp [D] at hy
      rw [logJointPDF_apply, logJointPDF_apply, ← Real.log_div
        (jointPDF_pos_of_mem hc β y).ne' (jointPDF_pos_of_mem hc₀ 0 y).ne', sub_eq_zero] at hy
      set r := jointPDF gaussLocPDF β c y / jointPDF gaussLocPDF 0 c₀ y
      have hexp : r = Real.exp (r - 1) := by
        rw [hy, Real.exp_log
          (div_pos (jointPDF_pos_of_mem hc β y) (jointPDF_pos_of_mem hc₀ 0 y))]
      have hr1 : r = 1 := by
        by_contra hrne; linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hrne)]
      exact (div_eq_one_iff_eq (jointPDF_pos_of_mem hc₀ 0 y).ne').mp hr1
    have hmeas_eq : jointMeasure gaussLocPDF β c = jointMeasure gaussLocPDF 0 c₀ := by
      rw [jointMeasure_eq_withDensity, jointMeasure_eq_withDensity]
      exact withDensity_congr_ae (hpdf_ae_vol.mono fun y hy ↦ by dsimp only; rw [hy])
    have hbeta : β = 0 := by
      ext j
      have hm := congrArg (fun μ : Measure (Fin 2 → ℝ) ↦ μ.map (fun y ↦ y j)) hmeas_eq
      rw [map_eval_jointMeasure hβ_marg hc_cop j, map_eval_jointMeasure h0_marg hc₀_cop j,
        marginalMeasure_gaussLocPDF, marginalMeasure_gaussLocPDF] at hm
      exact (ProbabilityTheory.gaussianReal_ext_iff.mp hm).1
    refine ⟨hbeta, ?_⟩; subst hbeta
    have hc_ae : ∀ᵐ y ∂jointMeasure gaussLocPDF 0 gaussLocIndepCopula,
        c (cdfTransform gaussLocPDF 0 y) = c₀ (cdfTransform gaussLocPDF 0 y) := by
      filter_upwards [(jointMeasure_absolutelyContinuous_volume _ _ _).ae_le hpdf_ae_vol]
        with y hy
      rw [jointPDF_apply, jointPDF_apply] at hy
      exact mul_left_cancel₀
        (Finset.prod_pos fun _ _ ↦ gaussianPDFReal_pos _ _ _ one_ne_zero).ne' hy
    have hdiff_meas : AEStronglyMeasurable (fun u ↦ |c u - c₀ u|) (unitCubeMeasure (Fin 2)) :=
      continuous_abs.comp_aestronglyMeasurable
        (hc_cop.integrable.aestronglyMeasurable.sub hc₀_cop.integrable.aestronglyMeasurable)
    have hint_zero : ∫ u, |c u - c₀ u| ∂unitCubeMeasure (Fin 2) = 0 := by
      rw [← map_cdfTransform_gaussLoc_indep 0,
        integral_map (measurable_cdfTransform gaussLocPDF 0).aemeasurable
          ((map_cdfTransform_gaussLoc_indep 0).symm ▸ hdiff_meas)]
      exact integral_eq_zero_of_ae (hc_ae.mono fun y hy ↦ by simp [hy])
    exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (hc_cop.integrable.sub hc₀_cop.integrable).abs).mp hint_zero).mono fun u hu ↦
        sub_eq_zero.mp (abs_eq_zero.mp hu)

/-- Assumption A2 holds on `gaussLocPDF` and `gaussLocParamBall` for any differentiable
`c₀ ∈ boundedHolderCopulaSpace 2 1` with bounded gradient on `(0, 1)^2`. -/
theorem gaussLoc_assumptionA2_of_bound {c₀ : (Fin 2 → ℝ) → ℝ}
    (hc₀ : c₀ ∈ boundedHolderCopulaSpace 2 1)
    (hc₀_diff : ∀ u ∈ copulaOpenCube (Fin 2), DifferentiableAt ℝ c₀ u)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hc₀_grad : ∀ u ∈ copulaOpenCube (Fin 2), ∀ j : Fin 2, |fderiv ℝ c₀ u (Pi.single j 1)| ≤ K) :
    AssumptionA2 gaussLocPDF gaussLocParamBall 1 0 c₀ := by
  rcases mem_boundedHolderCopulaSpace_iff.mp hc₀ with ⟨hc₀_hold, δ₀, hδ₀, hc₀_bd⟩
  let bound : (Fin 2 → ℝ) → ℝ := fun y ↦ (|y 0| + 1 + δ₀⁻¹ * K) + (|y 1| + 1 + δ₀⁻¹ * K)
  have hbound_meas : AEStronglyMeasurable bound (jointMeasure gaussLocPDF 0 c₀) :=
    ((((continuous_abs.comp (continuous_apply 0)).measurable.add_const 1).add_const _).add
      (((continuous_abs.comp (continuous_apply 1)).measurable.add_const 1).add_const _)
      ).aestronglyMeasurable
  have hbound_int : Integrable bound (jointMeasure gaussLocPDF 0 c₀) :=
    integrable_gaussLoc_of_quad hc₀ hbound_meas (A := 2 * (2 + δ₀⁻¹ * K)) (B := 1) fun y ↦ by
      have h01 : ∀ j : Fin 2, |y j| ≤ 1 + (y j) ^ 2 := fun j ↦ by
        nlinarith [sq_nonneg (|y j| - 1), abs_nonneg (y j), sq_abs (y j)]
      rw [abs_of_nonneg (by dsimp [bound]; positivity), Fin.sum_univ_two]
      change (|y 0| + 1 + δ₀⁻¹ * K) + (|y 1| + 1 + δ₀⁻¹ * K) ≤ _; linarith [h01 0, h01 1]
  refine assumptionA2_iff.mpr ⟨by norm_num, hc₀_hold, fun j x β _ ↦ ?_, 1, one_pos,
    Metric.ball_subset_closedBall, fun b _ ↦ isMarginalDensityAt_gaussLocPDF b, bound, hbound_int,
    ae_of_all _ fun y b hb ↦ ?_⟩
  · rw [log_gaussLocPDF_fun_eq]; exact contDiffAt_const.sub (((contDiffAt_const.sub
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt).pow 2).mul contDiffAt_const)
  have hu := cdfTransform_gaussLocPDF_mem_openCube b y
  have hcu_bd := hc₀_bd _ (copulaOpenCube_subset_copulaUnitCube _ hu)
  have hdiff : IsScoreDifferentiableAt gaussLocPDF b c₀ y := by
    refine isScoreDifferentiableAt_iff.mpr ⟨fun _ ↦ gaussianPDFReal_pos _ _ _ one_ne_zero,
      lt_of_lt_of_le hδ₀ hcu_bd.1,
      fun j ↦ ⟨?_, (hasFDerivAt_marginalCDF_gaussLocPDF j b (y j)).differentiableAt⟩,
      hc₀_diff _ hu⟩
    have heq : (fun b' ↦ gaussLocPDF j b' (y j)) =
        fun b' ↦ Real.exp (Real.log (gaussLocPDF j b' (y j))) :=
      funext fun b' ↦ (Real.exp_log (gaussianPDFReal_pos _ _ _ one_ne_zero)).symm
    rw [heq]; exact (hasFDerivAt_log_gaussLocPDF j b (y j)).differentiableAt.exp
  refine ⟨hdiff, ?_⟩
  rw [(hasFDerivAt_logJointPDF_wrt_beta gaussLocPDF b c₀ y hdiff).fderiv]
  have hterm : ∀ j : Fin 2, ‖fderiv ℝ (fun b' ↦ Real.log (gaussLocPDF j b' (y j))) b +
      ((c₀ (cdfTransform gaussLocPDF b y))⁻¹ * fderiv ℝ c₀ (cdfTransform gaussLocPDF b y)
        (Pi.single j 1)) • fderiv ℝ (fun b' ↦ marginalCDF gaussLocPDF b' j (y j)) b‖ ≤
      |y j| + 1 + δ₀⁻¹ * K := fun j ↦ by
    have h1 : ‖fderiv ℝ (fun b' ↦ Real.log (gaussLocPDF j b' (y j))) b‖ ≤ |y j| + 1 := by
      rw [(hasFDerivAt_log_gaussLocPDF j b (y j)).fderiv, norm_smul, Real.norm_eq_abs]
      have hbn : |b.ofLp j| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b j :
        |b.ofLp j| ≤ ‖b‖).trans (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hb))
      exact (mul_le_mul (abs_sub _ _) (norm_proj_le_one j) (norm_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (by linarith)
    have h2 : ‖((c₀ (cdfTransform gaussLocPDF b y))⁻¹ *
          fderiv ℝ c₀ (cdfTransform gaussLocPDF b y) (Pi.single j 1)) •
        fderiv ℝ (fun b' ↦ marginalCDF gaussLocPDF b' j (y j)) b‖ ≤ δ₀⁻¹ * K := by
      rw [(hasFDerivAt_marginalCDF_gaussLocPDF j b (y j)).fderiv, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hc_inv : |(c₀ (cdfTransform gaussLocPDF b y))⁻¹| ≤ δ₀⁻¹ := by
        rw [abs_of_nonneg (inv_nonneg.mpr (hδ₀.le.trans hcu_bd.1))]
        exact inv_anti₀ hδ₀ hcu_bd.1
      have hpdf_nn : |-gaussLocPDF j b (y j)| ≤ 1 := by
        rw [abs_neg, gaussLocPDF_apply, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        simpa [gaussLocPDF_apply] using gaussLocPDF_le_one j b (y j)
      calc (|(c₀ (cdfTransform gaussLocPDF b y))⁻¹| *
              |fderiv ℝ c₀ (cdfTransform gaussLocPDF b y) (Pi.single j 1)|) *
            (|-gaussLocPDF j b (y j)| * ‖EuclideanSpace.proj (𝕜 := ℝ) j‖)
          ≤ (δ₀⁻¹ * K) * (1 * 1) := mul_le_mul
            (mul_le_mul hc_inv (hc₀_grad _ hu j) (abs_nonneg _) (inv_nonneg.mpr hδ₀.le))
            (mul_le_mul hpdf_nn (norm_proj_le_one j) (norm_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (mul_nonneg (inv_nonneg.mpr hδ₀.le) hK_nn)
        _ = δ₀⁻¹ * K := by ring
    exact (norm_add_le _ _).trans (by linarith)
  refine (norm_sum_le _ _).trans ?_; rw [Fin.sum_univ_two]; exact add_le_add (hterm 0) (hterm 1)

/-- Any copula tangent density `g` on `[0, 1]^2` is orthogonal to one-dimensional functions
`u ↦ φ (u q)` in `L¹(unitCubeMeasure (Fin 2))`. -/
theorem integral_copulaTangent_mul_coord {g : (Fin 2 → ℝ) → ℝ}
    (hg : IsCopulaTangentDensity 2 g) (q : Fin 2) {φ : ℝ → ℝ}
    (hint : Integrable (fun u : Fin 2 → ℝ ↦ g u * φ (u q)) (unitCubeMeasure (Fin 2))) :
    ∫ u, g u * φ (u q) ∂unitCubeMeasure (Fin 2) = 0 := by
  let e : ℝ × ({j : Fin 2 // j ≠ q} → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    { toFun := fun p ↦ splitInsert q p.1 p.2, invFun := fun f ↦ (f q, fun j ↦ f j.1)
      left_inv := fun p ↦ Prod.ext (splitInsert_self q p.1 p.2)
        (funext fun j ↦ splitInsert_of_ne q p.1 p.2 j.2)
      right_inv := fun f ↦ funext fun j ↦ by
        rcases eq_or_ne j q with rfl | hj <;> simp [splitInsert_of_ne, *]
      measurable_toFun := measurable_splitInsert q
      measurable_invFun := (measurable_pi_apply q).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1) }
  have hmp_inv : MeasurePreserving e.symm (unitCubeMeasure (Fin 2))
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin 2 // j ≠ q})) := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [unitCubeMeasure_eq_pi_unitUniformMeasure (Fin 2),
      unitCubeMeasure_eq_pi_unitUniformMeasure {j : Fin 2 // j ≠ q}]
    exact (TauCeti.measurePreserving_piSplitAt (fun _ : Fin 2 ↦ unitUniformMeasure) q).map_eq
  have hmp : MeasurePreserving e
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin 2 // j ≠ q}))
      (unitCubeMeasure (Fin 2)) := hmp_inv.symm
  rw [← integral_comp_mp hmp (fun u ↦ g u * φ (u q)) hint.aestronglyMeasurable,
    integral_prod (fun p : ℝ × ({j : Fin 2 // j ≠ q} → ℝ) ↦ g (e p) * φ (e p q))
      (hmp.integrable_comp_of_integrable hint)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(isCopulaTangentDensity_iff.mp hg).2 q] with t ht
  have hslice : ∫ w : {j : Fin 2 // j ≠ q} → ℝ,
      g (e (t, w)) * φ (e (t, w) q) ∂unitCubeMeasure {j : Fin 2 // j ≠ q} =
      (∫ w : {j : Fin 2 // j ≠ q} → ℝ,
        g (splitInsert q t w) ∂unitCubeMeasure {j : Fin 2 // j ≠ q}) * φ t := by
    change ∫ w : {j : Fin 2 // j ≠ q} → ℝ, g (splitInsert q t w) * φ (splitInsert q t w q)
      ∂unitCubeMeasure {j : Fin 2 // j ≠ q} = _
    simp_rw [splitInsert_self, integral_mul_const]
  rw [hslice, ht, zero_mul]; rfl

end GaussianLocationSetup

end Papers.arxiv_2401_17334

end
