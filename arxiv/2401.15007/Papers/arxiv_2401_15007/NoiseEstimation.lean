module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Lou, Shigeng Sun, Jorge Nocedal,
   "Design Guidelines for Noise-Tolerant Optimization with Applications in Robust Design",
   arXiv:2401.15007v2, https://arxiv.org/abs/2401.15007v2, DOI: https://doi.org/10.1137/24m1632279.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Noise Estimation and Finite-Difference Gradient Bounds

Formalization under standard Lean axioms of the statistical and deterministic noise models,
pointwise and global noise-level estimators, empirical deterministic error-bound estimators, and
noisy finite-difference gradient estimation from Yuchen Lou, Shigeng Sun, and Jorge Nocedal,
*Design Guidelines for Noise-Tolerant Optimization with Applications in Robust Design*
(`arXiv:2401.15007v2`).

## Main declarations

- **Noise levels and estimators**: `noiseLevel`, `IsUniformErrorBound`,
  `two_le_and_unbiasedSampleVariance_pos_of_unbiasedSampleStdDev_pos`,
  `integral_unbiasedSampleVariance_eq`, `integral_unbiasedSampleStdDev_le`,
  `integral_unbiasedSampleVariance_eq_of_iIndepFun`,
  `integral_unbiasedSampleStdDev_le_of_iIndepFun`, `exists_iid_integral_unbiasedSampleStdDev_lt`,
  `globalNoiseMeasure`, `avgNoiseEst`, `relaxedMargin`, `noiseResidual`, `chebyshevNoiseEst`,
  `maxAbsNoiseEst`, `rangeNoiseEst`, `rangeNoiseEst_eq_rangeNoiseEst_noiseResidual`,
  `rangeNoiseEst_noiseResidual_le_two_mul`.
- **Finite-difference gradient estimation**: `forwardFDGrad`, `twoBatchFDGrad`,
  `twoBatchFDGrad_same`, `abs_forwardFDGrad_sub_gradient_le`,
  `norm_forwardFDGrad_sub_gradient_le`, `norm_forwardFDGrad_sub_gradient_le_univ`,
  `fdMSEBound`, `optimalFDMSEInterval`, `optimalFDMSEInterval_pos`,
  `fdMSEBound_optimalFDMSEInterval`, `fdMSEBound_optimalFDMSEInterval_le`,
  `fdMSEBound_eq_optimal_iff`, `integral_forwardFDGrad_sub_gradient_sq_le_fdMSEBound`.

## Source correspondence

Anchored to `siam_arxiv.tex` (`arXiv:2401.15007v2`):
- Section 2, Equations `(2.3)`–`(2.7)`: stochastic noise level, uniform deterministic error bound,
  pointwise sample variance and standard deviation estimators (`ProbabilityTheory.sampleMean`,
  `ProbabilityTheory.unbiasedSampleVariance`, `ProbabilityTheory.unbiasedSampleStdDev`) together
  with finite-sample expectation properties (unbiasedness of sample variance, Jensen upper bound
  and strict downward gap of sample standard deviation), global noise measure, and Monte Carlo
  average estimator.
- Sections 4.1–4.2 (Equations `(4.2)`–`(4.3)`), Section 6 (Assumption 6.3 and finite-difference
  remark), and Appendix C: relaxed Armijo margin choice, forward and two-batch finite-difference
  gradient estimators, deterministic coordinate and Euclidean gradient error bounds from Lipschitz
  gradient and bounded function error, and Moré–Wild optimal MSE finite-difference interval.
- Appendix B, Equations `(B.1)`–`(B.4)`: empirical Chebyshev, maximum-magnitude, and sample-range
  noise bound estimators.
-/

public section

open MeasureTheory Filter Set
open scoped Topology BigOperators Gradient RealInnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2401_15007

/-! ### 1. Noise Levels and Statistical / Deterministic Estimators -/

section NoiseDefinitions

/-- Pointwise stochastic noise level $\sigma_f(x) = \sqrt{\mathbb{V}[\tilde f(x)]}$ of a random
objective evaluation `fTilde x : Ω → ℝ` under measure `μ`. -/
noncomputable def noiseLevel {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fTilde : X → Ω → ℝ) (x : X) : ℝ :=
  Real.sqrt (ProbabilityTheory.variance (fTilde x) μ)

theorem noiseLevel_def {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (fTilde : X → Ω → ℝ) :
    noiseLevel μ fTilde = fun x ↦ Real.sqrt (ProbabilityTheory.variance (fTilde x) μ) := by rfl

@[simp, grind =] theorem noiseLevel_apply {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fTilde : X → Ω → ℝ) (x : X) :
    noiseLevel μ fTilde x = Real.sqrt (ProbabilityTheory.variance (fTilde x) μ) := by rfl

/-- The stochastic noise level `noiseLevel μ fTilde x` is everywhere nonnegative. -/
theorem noiseLevel_nonneg {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (fTilde : X → Ω → ℝ) (x : X) : 0 ≤ noiseLevel μ fTilde x := Real.sqrt_nonneg _

/-- Under the additive stochastic noise decomposition $\tilde f(x, \omega) = f(x) + \Delta(x,
\omega)$ on a probability space, the deterministic value $f(x)$ cancels out of `noiseLevel`. -/
theorem noiseLevel_const_add {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : X → ℝ) {Δ : X → Ω → ℝ} {x : X}
    (hΔ : AEStronglyMeasurable (Δ x) μ) :
    noiseLevel μ (fun z ω ↦ f z + Δ z ω) x = noiseLevel μ Δ x := by
  simp only [noiseLevel_apply, ProbabilityTheory.variance_const_add hΔ (f x)]

/-- Uniform deterministic error bound $|\tilde f(x) - f(x)| \le \epsilon_b$ over `R : Set X`. -/
def IsUniformErrorBound {X : Type*} (R : Set X) (f fTilde : X → ℝ) (εb : ℝ) : Prop :=
  ∀ x ∈ R, |fTilde x - f x| ≤ εb

theorem isUniformErrorBound_def {X : Type*} (R : Set X) (f fTilde : X → ℝ) (εb : ℝ) :
    IsUniformErrorBound R f fTilde εb = (∀ x ∈ R, |fTilde x - f x| ≤ εb) := by rfl

@[simp, grind =] theorem isUniformErrorBound_iff {X : Type*} (R : Set X) (f fTilde : X → ℝ)
    (εb : ℝ) : IsUniformErrorBound R f fTilde εb ↔ ∀ x ∈ R, |fTilde x - f x| ≤ εb := Iff.rfl

/-- Symmetric form $|f(x) - \tilde f(x)| \le \epsilon_b$ of `IsUniformErrorBound`. -/
theorem IsUniformErrorBound.abs_sub_symm {X : Type*} {R : Set X} {f fTilde : X → ℝ} {εb : ℝ}
    (h : IsUniformErrorBound R f fTilde εb) {x : X} (hx : x ∈ R) : |f x - fTilde x| ≤ εb := by
  rw [abs_sub_comm]; exact h x hx

/-- Any uniform error bound over a nonempty region `R` is nonnegative. -/
theorem IsUniformErrorBound.nonneg_of_nonempty {X : Type*} {R : Set X} {f fTilde : X → ℝ}
    {εb : ℝ} (h : IsUniformErrorBound R f fTilde εb) (hR : R.Nonempty) : 0 ≤ εb :=
  let ⟨x, hx⟩ := hR; (abs_nonneg _).trans (h x hx)

/-- Monotonicity of `IsUniformErrorBound` in both the region and the error threshold. -/
theorem IsUniformErrorBound.mono {X : Type*} {R₁ R₂ : Set X} {f fTilde : X → ℝ} {ε₁ ε₂ : ℝ}
    (h : IsUniformErrorBound R₂ f fTilde ε₁) (hR : R₁ ⊆ R₂) (hε : ε₁ ≤ ε₂) :
    IsUniformErrorBound R₁ f fTilde ε₂ := fun x hx ↦ (h x (hR hx)).trans hε

/-- Two-point perturbation inequality $f(y) - f(x) \le \tilde f(y) - \tilde f(x) + 2\epsilon_b$
under a uniform error bound on `R`. -/
theorem IsUniformErrorBound.sub_le_sub_add_two_mul {X : Type*} {R : Set X} {f fTilde : X → ℝ}
    {εb : ℝ} (h : IsUniformErrorBound R f fTilde εb) {x y : X} (hx : x ∈ R) (hy : y ∈ R) :
    f y - f x ≤ fTilde y - fTilde x + 2 * εb := by
  linarith [(abs_le.mp (h x hx)).2, (abs_le.mp (h y hy)).1]

/-- Converse two-point perturbation inequality $\tilde f(y) - \tilde f(x) \le f(y) - f(x) +
2\epsilon_b$ under a uniform error bound on `R`. -/
theorem IsUniformErrorBound.fTilde_sub_le_sub_add_two_mul {X : Type*} {R : Set X}
    {f fTilde : X → ℝ} {εb : ℝ} (h : IsUniformErrorBound R f fTilde εb) {x y : X}
    (hx : x ∈ R) (hy : y ∈ R) : fTilde y - fTilde x ≤ f y - f x + 2 * εb := by
  linarith [(abs_le.mp (h x hx)).1, (abs_le.mp (h y hy)).2]

end NoiseDefinitions

section PointwiseSampleEstimators

/-- Strictly positive `ProbabilityTheory.unbiasedSampleStdDev` automatically implies `2 ≤ m` and
strictly positive `ProbabilityTheory.unbiasedSampleVariance`. -/
theorem two_le_and_unbiasedSampleVariance_pos_of_unbiasedSampleStdDev_pos {m : ℕ}
    {samples : Fin m → ℝ} (hpos : 0 < ProbabilityTheory.unbiasedSampleStdDev samples) :
    2 ≤ m ∧ 0 < ProbabilityTheory.unbiasedSampleVariance samples := by
  rw [ProbabilityTheory.unbiasedSampleStdDev_def] at hpos
  have hvar_pos : 0 < ProbabilityTheory.unbiasedSampleVariance samples := Real.sqrt_pos.mp hpos
  refine ⟨?_, hvar_pos⟩
  by_contra hm
  have hcard : Fintype.card (Fin m) ≤ 1 := by simp; omega
  have : Subsingleton (Fin m) := Fintype.card_le_one_iff_subsingleton.mp hcard
  rw [ProbabilityTheory.unbiasedSampleVariance_of_subsingleton] at hvar_pos
  exact lt_irrefl 0 hvar_pos

private lemma sum_sub_sampleMean_sq {m : ℕ} (hm : 1 ≤ m) (z : Fin m → ℝ) :
    ∑ j, (z j - ProbabilityTheory.sampleMean z) ^ 2 =
      (∑ j, z j ^ 2) - (∑ i, ∑ j, z i * z j) / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : ℝ := ∑ j, z j
  have hsq : ∑ i, ∑ j, z i * z j = S ^ 2 := by
    calc ∑ i, ∑ j, z i * z j = ∑ i, z i * S :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = S * S := (Finset.sum_mul _ _ _).symm
      _ = S ^ 2 := (sq S).symm
  calc ∑ j, (z j - ProbabilityTheory.sampleMean z) ^ 2
      = ∑ j, (z j ^ 2 - 2 * (S / (m : ℝ)) * z j + (S / (m : ℝ)) ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, S]; ring
    _ = (∑ j, z j ^ 2) - 2 * (S / (m : ℝ)) * S + (m : ℝ) * (S / (m : ℝ)) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, S]
    _ = (∑ j, z j ^ 2) - S ^ 2 / (m : ℝ) := by field_simp [hm0]; ring
    _ = (∑ j, z j ^ 2) - (∑ i, ∑ j, z i * z j) / (m : ℝ) := by rw [hsq]

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ} (hV_nonneg : ∀ ω, 0 ≤ V ω) (hV_int : Integrable V μ) :
    Integrable (fun ω ↦ Real.sqrt (V ω)) μ ∧
      ∫ ω, Real.sqrt (V ω) ∂μ ≤ Real.sqrt (∫ ω, V ω ∂μ) := by
  have hsqrt_meas : AEStronglyMeasurable (fun ω ↦ Real.sqrt (V ω)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hV_int.aestronglyMeasurable
  have hsqrt_bound : ∀ ω, ‖Real.sqrt (V ω)‖ ≤ V ω + 1 := fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : 2 * Real.sqrt (V ω) ≤ V ω + 1 := by
      nlinarith [sq_nonneg (Real.sqrt (V ω) - 1), Real.sq_sqrt (hV_nonneg ω)]
    linarith [Real.sqrt_nonneg (V ω)]
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (V ω)) μ :=
    (hV_int.add (integrable_const 1)).mono' hsqrt_meas (ae_of_all μ hsqrt_bound)
  refine ⟨hsqrt_int, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let s : ℝ := Real.sqrt (∫ ω, V ω ∂μ)
  let c : ℝ := s + ε
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hc_pos : 0 < c := by positivity
  have hpw : ∀ ω, Real.sqrt (V ω) ≤ (1 / (2 * c)) * V ω + c / 2 := fun ω ↦ by
    have h2 : 2 * c * Real.sqrt (V ω) ≤ V ω + c ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (V ω) - c), Real.sq_sqrt (hV_nonneg ω)]
    calc Real.sqrt (V ω) ≤ (V ω + c ^ 2) / (2 * c) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ = (1 / (2 * c)) * V ω + c / 2 := by field_simp [hc_pos.ne']
  have hint_le : ∫ ω, Real.sqrt (V ω) ∂μ ≤ ∫ ω, ((1 / (2 * c)) * V ω + c / 2) ∂μ :=
    integral_mono hsqrt_int ((hV_int.const_mul _).add (integrable_const _)) hpw
  have hrhs : ∫ ω, ((1 / (2 * c)) * V ω + c / 2) ∂μ =
      (1 / (2 * c)) * s ^ 2 + c / 2 := by
    rw [integral_add (hV_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, ← Real.sq_sqrt (integral_nonneg hV_nonneg)]
  have hstep : (1 / (2 * c)) * s ^ 2 + c / 2 ≤ s + ε := by
    have hnum : s ^ 2 + c ^ 2 ≤ 2 * c * (s + ε) := by dsimp [c]; nlinarith
    calc (1 / (2 * c)) * s ^ 2 + c / 2 = (s ^ 2 + c ^ 2) / (2 * c) := by field_simp [hc_pos.ne']
      _ ≤ s + ε := (div_le_iff₀ (by positivity)).mpr (by linarith)
  change ∫ ω, Real.sqrt (V ω) ∂μ ≤ s + ε
  linarith [hint_le, hrhs, hstep]

private lemma integrable_and_integral_unbiasedSampleVariance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ}
    {μ₀ σSq : ℝ} (hLp : ∀ j, MemLp (Y j) 2 μ) (hmean : ∀ j, ∫ ω, Y j ω ∂μ = μ₀)
    (hvar : ∀ j, ProbabilityTheory.variance (Y j) μ = σSq)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, (Y i ω - μ₀) * (Y j ω - μ₀) ∂μ = 0) :
    Integrable (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun j ↦ Y j ω)) μ ∧
      ∫ ω, ProbabilityTheory.unbiasedSampleVariance (fun j ↦ Y j ω) ∂μ = σSq := by
  let Z : Fin m → Ω → ℝ := fun j ω ↦ Y j ω - μ₀
  have hZ_Lp : ∀ j, MemLp (Z j) 2 μ := fun j ↦ (hLp j).sub (memLp_const μ₀)
  have hZ_sq_int : ∀ j, Integrable (fun ω ↦ Z j ω ^ 2) μ := fun j ↦ (hZ_Lp j).integrable_sq
  have hZ_mul_int : ∀ i j, Integrable (fun ω ↦ Z i ω * Z j ω) μ :=
    fun i j ↦ (hZ_Lp i).integrable_mul (hZ_Lp j)
  have hZ_sq_eq : ∀ j, ∫ ω, Z j ω ^ 2 ∂μ = σSq := fun j ↦ by
    have hv := ProbabilityTheory.variance_eq_integral (hLp j).aemeasurable
    rw [hvar j, hmean j] at hv; exact hv.symm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_sub : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hSV_eq : ∀ ω, ProbabilityTheory.unbiasedSampleVariance (fun j ↦ Y j ω) =
      ((∑ j, Z j ω ^ 2) - (∑ i, ∑ j, Z i ω * Z j ω) / (m : ℝ)) / ((m : ℝ) - 1) := fun ω ↦ by
    have hshift : (fun j ↦ Y j ω) = fun j ↦ Z j ω + μ₀ := by ext j; simp [Z]
    rw [hshift, ProbabilityTheory.unbiasedSampleVariance_add_const,
      ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin, sum_sub_sampleMean_sq hm1]
  have hsum1_int : Integrable (fun ω ↦ ∑ j, Z j ω ^ 2) μ :=
    integrable_finsetSum _ fun j _ ↦ hZ_sq_int j
  have hsum2_int : Integrable (fun ω ↦ ∑ i, ∑ j, Z i ω * Z j ω) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hZ_mul_int i j
  have hSV_int :
      Integrable (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance (fun j ↦ Y j ω)) μ := by
    simp only [hSV_eq]
    exact (hsum1_int.sub (hsum2_int.div_const (m : ℝ))).div_const ((m : ℝ) - 1)
  refine ⟨hSV_int, ?_⟩
  simp only [hSV_eq]
  rw [integral_div, integral_sub hsum1_int (hsum2_int.div_const (m : ℝ)), integral_div,
    integral_finsetSum _ fun j _ ↦ hZ_sq_int j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hZ_mul_int i j]
  have h1 : ∑ j : Fin m, ∫ ω, Z j ω ^ 2 ∂μ = (m : ℝ) * σSq := by
    simp only [hZ_sq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ i : Fin m, ∫ ω, (∑ j : Fin m, Z i ω * Z j ω) ∂μ = (m : ℝ) * σSq := by
    have hinner : ∀ i : Fin m, ∫ ω, (∑ j : Fin m, Z i ω * Z j ω) ∂μ = σSq := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hZ_mul_int i j, Finset.sum_eq_single i]
      · simpa only [sq] using hZ_sq_eq i
      · exact fun j _ hij ↦ huncorr i j hij.symm
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2]; field_simp [hm0, hm_sub]

/-- **Unbiasedness of Bessel-corrected sample variance**: for `2 ≤ m` pairwise uncorrelated
$L^2$ random variables with common mean `μ₀` and common variance `σSq`, the expectation of
`ProbabilityTheory.unbiasedSampleVariance` equals `σSq`. -/
theorem integral_unbiasedSampleVariance_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ} {μ₀ σSq : ℝ}
    (hLp : ∀ j, MemLp (Y j) 2 μ) (hmean : ∀ j, ∫ ω, Y j ω ∂μ = μ₀)
    (hvar : ∀ j, ProbabilityTheory.variance (Y j) μ = σSq)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, (Y i ω - μ₀) * (Y j ω - μ₀) ∂μ = 0) :
    ∫ ω, ProbabilityTheory.unbiasedSampleVariance (fun j ↦ Y j ω) ∂μ = σSq :=
  (integrable_and_integral_unbiasedSampleVariance hm hLp hmean hvar huncorr).2

/-- **Jensen upper bound for `ProbabilityTheory.unbiasedSampleStdDev`**: for `2 ≤ m` pairwise
uncorrelated $L^2$ random variables with common mean `μ₀` and common variance `σSq`, the
expectation of the sample standard deviation `ProbabilityTheory.unbiasedSampleStdDev` is at most
`Real.sqrt σSq`. -/
theorem integral_unbiasedSampleStdDev_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ} {μ₀ σSq : ℝ}
    (hLp : ∀ j, MemLp (Y j) 2 μ) (hmean : ∀ j, ∫ ω, Y j ω ∂μ = μ₀)
    (hvar : ∀ j, ProbabilityTheory.variance (Y j) μ = σSq)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, (Y i ω - μ₀) * (Y j ω - μ₀) ∂μ = 0) :
    ∫ ω, ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j ω) ∂μ ≤ Real.sqrt σSq := by
  obtain ⟨hSV_int, hSV_eq⟩ :=
    integrable_and_integral_unbiasedSampleVariance hm hLp hmean hvar huncorr
  have hle := (integral_sqrt_le_sqrt_integral
    (fun ω ↦ ProbabilityTheory.unbiasedSampleVariance_nonneg (fun j ↦ Y j ω)) hSV_int).2
  simpa only [ProbabilityTheory.unbiasedSampleStdDev_def, hSV_eq] using hle

/-- **Unbiasedness of `ProbabilityTheory.unbiasedSampleVariance` for independent samples**:
specialization of `integral_unbiasedSampleVariance_eq` under mutual independence
`ProbabilityTheory.iIndepFun Y μ`. -/
theorem integral_unbiasedSampleVariance_eq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ}
    {μ₀ σSq : ℝ} (hLp : ∀ j, MemLp (Y j) 2 μ) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂μ = μ₀)
    (hvar : ∀ j, ProbabilityTheory.variance (Y j) μ = σSq) :
    ∫ ω, ProbabilityTheory.unbiasedSampleVariance (fun j ↦ Y j ω) ∂μ = σSq := by
  refine integral_unbiasedSampleVariance_eq hm hLp hmean hvar fun i j hij ↦ ?_
  have hcov := (hindep.indepFun hij).covariance_eq_zero (hLp i) (hLp j)
  simpa only [ProbabilityTheory.covariance, hmean i, hmean j] using hcov

/-- **Jensen upper bound for `ProbabilityTheory.unbiasedSampleStdDev` on independent samples**:
specialization of `integral_unbiasedSampleStdDev_le` under `ProbabilityTheory.iIndepFun Y μ`. -/
theorem integral_unbiasedSampleStdDev_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ}
    {μ₀ σSq : ℝ} (hLp : ∀ j, MemLp (Y j) 2 μ) (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂μ = μ₀)
    (hvar : ∀ j, ProbabilityTheory.variance (Y j) μ = σSq) :
    ∫ ω, ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j ω) ∂μ ≤ Real.sqrt σSq := by
  refine integral_unbiasedSampleStdDev_le hm hLp hmean hvar fun i j hij ↦ ?_
  have hcov := (hindep.indepFun hij).covariance_eq_zero (hLp i) (hLp j)
  simpa only [ProbabilityTheory.covariance, hmean i, hmean j] using hcov

/-- **Strict Jensen gap for `ProbabilityTheory.unbiasedSampleStdDev` on i.i.d. Rademacher
samples**: on `Bool × Bool` equipped with the uniform product probability measure and `m = 2`
independent Rademacher draws `Y 0, Y 1 ∈ {-1, 1}`, the true noise level is
`Real.sqrt (ProbabilityTheory.variance (Y 0) μ) = 1`, whereas
`∫ ω, ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j ω) ∂μ = Real.sqrt 2 / 2 < 1`. -/
theorem exists_iid_integral_unbiasedSampleStdDev_lt :
    ∃ (μ : Measure (Bool × Bool)) (Y : Fin 2 → Bool × Bool → ℝ),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun Y μ ∧
      ProbabilityTheory.IdentDistrib (Y 0) (Y 1) μ μ ∧
      Real.sqrt (ProbabilityTheory.variance (Y 0) μ) = 1 ∧
      ∫ ω, ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j ω) ∂μ = Real.sqrt 2 / 2 ∧
      ∫ ω, ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j ω) ∂μ <
        Real.sqrt (ProbabilityTheory.variance (Y 0) μ) := by
  let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  let μ : Measure (Bool × Bool) := ν.prod ν
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  let Y : Fin 2 → Bool × Bool → ℝ := ![fun ω ↦ g ω.1, fun ω ↦ g ω.2]
  have h01 : ProbabilityTheory.IndepFun (Y 0) (Y 1) μ :=
    ProbabilityTheory.indepFun_prod (μ := ν) (ν := ν)
      (measurable_of_finite g) (measurable_of_finite g)
  have hindep : ProbabilityTheory.iIndepFun Y μ := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS
      simpa [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] using
        h01.measure_inter_preimage_eq_mul (sets 0) (sets 1)
          (hsets 0 (by simp)) (hsets 1 (by simp))
    · have hS : S = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = ∅ := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
  have hident : ProbabilityTheory.IdentDistrib (Y 0) (Y 1) μ μ := by
    have hproj : ProbabilityTheory.IdentDistrib Prod.fst Prod.snd μ μ :=
      { aemeasurable_fst := measurable_fst.aemeasurable
        aemeasurable_snd := measurable_snd.aemeasurable
        map_eq := by simp [μ, Measure.map_fst_prod, Measure.map_snd_prod] }
    exact hproj.comp (measurable_of_finite g)
  have hν_singleton : ∀ b : Bool, ν {b} = (2 : ℝ≥0∞)⁻¹ := by
    rintro (_ | _) <;> simp [ν]
  have hμ_real : ∀ ω : Bool × Bool, μ.real {ω} = 1 / 4 := fun ⟨b₁, b₂⟩ ↦ by
    have hprod : ({(b₁, b₂)} : Set (Bool × Bool)) = {b₁} ×ˢ {b₂} :=
      Set.singleton_prod_singleton.symm
    rw [measureReal_def, hprod, Measure.prod_prod, hν_singleton b₁, hν_singleton b₂]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hint : ∀ F : Bool × Bool → ℝ, ∫ ω, F ω ∂μ =
      (1 / 4 : ℝ) * (F (true, true) + F (true, false) + F (false, true) + F (false, false)) :=
    fun F ↦ by
      rw [integral_fintype Integrable.of_finite]
      simp only [hμ_real, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
      ring
  have hmean0 : ∫ ω, Y 0 ω ∂μ = 0 := by rw [hint]; simp [Y, g]
  have hvar0 : ProbabilityTheory.variance (Y 0) μ = 1 := by
    rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite _).aemeasurable, hmean0, hint]
    simp [Y, g]; norm_num
  have hstd0 : Real.sqrt (ProbabilityTheory.variance (Y 0) μ) = 1 := by rw [hvar0, Real.sqrt_one]
  have hp_tt : ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j (true, true)) = 0 := by
    have heq : (fun j ↦ Y j (true, true)) = fun _ : Fin 2 ↦ (1 : ℝ) := by
      ext j; fin_cases j <;> rfl
    rw [heq, ProbabilityTheory.unbiasedSampleStdDev_def,
      ProbabilityTheory.unbiasedSampleVariance_const, Real.sqrt_zero]
  have hp_ff : ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j (false, false)) = 0 := by
    have heq : (fun j ↦ Y j (false, false)) = fun _ : Fin 2 ↦ (-1 : ℝ) := by
      ext j; fin_cases j <;> rfl
    rw [heq, ProbabilityTheory.unbiasedSampleStdDev_def,
      ProbabilityTheory.unbiasedSampleVariance_const, Real.sqrt_zero]
  have hp_tf : ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j (true, false)) =
      Real.sqrt 2 := by
    simp only [ProbabilityTheory.unbiasedSampleStdDev_def,
      ProbabilityTheory.unbiasedSampleVariance_def, ProbabilityTheory.sampleMean_apply,
      Fintype.card_fin, Fin.sum_univ_two]
    simp [Y, g]; norm_num
  have hp_ft : ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j (false, true)) =
      Real.sqrt 2 := by
    simp only [ProbabilityTheory.unbiasedSampleStdDev_def,
      ProbabilityTheory.unbiasedSampleVariance_def, ProbabilityTheory.sampleMean_apply,
      Fintype.card_fin, Fin.sum_univ_two]
    simp [Y, g]; norm_num
  have hint_est :
      ∫ ω, ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j ω) ∂μ = Real.sqrt 2 / 2 := by
    rw [hint, hp_tt, hp_tf, hp_ft, hp_ff]; ring
  have hlt : ∫ ω, ProbabilityTheory.unbiasedSampleStdDev (fun j ↦ Y j ω) ∂μ <
      Real.sqrt (ProbabilityTheory.variance (Y 0) μ) := by
    rw [hint_est, hstd0]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    linarith
  exact ⟨μ, Y, hμ_prob, hindep, hident, hstd0, hint_est, hlt⟩

end PointwiseSampleEstimators

section GlobalAndBoundEstimators

/-- Global average noise level $\bar\sigma_f = \frac{1}{|\mathcal{R}|}\int_{\mathcal{R}}
\sigma_f(x)\,d\mu_{\mathcal{R}}(x)$ with respect to a region measure `μR`. -/
noncomputable def globalNoiseMeasure {X : Type*} [MeasurableSpace X] (μR : Measure X)
    (σf : X → ℝ) : ℝ := (μR.real Set.univ)⁻¹ * ∫ x, σf x ∂μR

theorem globalNoiseMeasure_def {X : Type*} [MeasurableSpace X] (μR : Measure X) :
    globalNoiseMeasure μR = fun σf ↦ (μR.real Set.univ)⁻¹ * ∫ x, σf x ∂μR := by rfl

@[simp, grind =] theorem globalNoiseMeasure_apply {X : Type*} [MeasurableSpace X] (μR : Measure X)
    (σf : X → ℝ) : globalNoiseMeasure μR σf = (μR.real Set.univ)⁻¹ * ∫ x, σf x ∂μR := by rfl

/-- Monte Carlo sample-average global noise estimate $\frac{1}{M}\sum_{i=0}^{M-1} \epsilon_f(x_i)$
over `M` sampled points, defined via `ProbabilityTheory.sampleMean`. -/
noncomputable def avgNoiseEst {X : Type*} {M : ℕ} (εf : X → ℝ) (pts : Fin M → X) : ℝ :=
  ProbabilityTheory.sampleMean (fun i ↦ εf (pts i))

theorem avgNoiseEst_def {X : Type*} {M : ℕ} (εf : X → ℝ) :
    avgNoiseEst (M := M) εf = fun pts ↦ ProbabilityTheory.sampleMean (fun i ↦ εf (pts i)) := by rfl

@[simp, grind =] theorem avgNoiseEst_apply {X : Type*} {M : ℕ} (εf : X → ℝ) (pts : Fin M → X) :
    avgNoiseEst εf pts = ProbabilityTheory.sampleMean (fun i ↦ εf (pts i)) := by rfl

/-- On any finite-measure space of positive total measure, `globalNoiseMeasure` recovers a
constant noise level `c` exactly. -/
theorem globalNoiseMeasure_const {X : Type*} [MeasurableSpace X] (μR : Measure X)
    (hpos : 0 < μR.real Set.univ) (c : ℝ) : globalNoiseMeasure μR (fun _ ↦ c) = c := by
  simp only [globalNoiseMeasure_apply, integral_const, smul_eq_mul]
  exact inv_mul_cancel_left₀ hpos.ne' c

/-- For any `1 ≤ M` sample points, `avgNoiseEst` recovers a constant noise level `c` exactly. -/
theorem avgNoiseEst_const {X : Type*} {M : ℕ} (hM : 1 ≤ M) (pts : Fin M → X) (c : ℝ) :
    avgNoiseEst (fun _ ↦ c) pts = c := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  rw [avgNoiseEst_apply, ProbabilityTheory.sampleMean_const]

/-- Exactness of `avgNoiseEst` against `globalNoiseMeasure` on spatially constant noise levels. -/
theorem avgNoiseEst_const_eq_globalNoiseMeasure {X : Type*} [MeasurableSpace X] (μR : Measure X)
    {M : ℕ} (hM : 1 ≤ M) (hpos : 0 < μR.real Set.univ) (pts : Fin M → X) (c : ℝ) :
    avgNoiseEst (fun _ ↦ c) pts = globalNoiseMeasure μR (fun _ ↦ c) := by
  rw [avgNoiseEst_const hM pts c, globalNoiseMeasure_const μR hpos c]

/-- Practical Armijo line-search relaxation rule $\epsilon_A = \lambda \epsilon_f$ scaling an
estimated noise level `εf` by a safety factor `lam`. -/
def relaxedMargin (lam εf : ℝ) : ℝ := lam * εf

theorem relaxedMargin_def : relaxedMargin = fun lam εf ↦ lam * εf := by rfl

@[simp, grind =] theorem relaxedMargin_apply (lam εf : ℝ) :
    relaxedMargin lam εf = lam * εf := by rfl

/-- Nonnegativity of `relaxedMargin lam εf` for `0 ≤ lam` and `0 ≤ εf`. -/
theorem relaxedMargin_nonneg {lam εf : ℝ} (hlam : 0 ≤ lam) (hεf : 0 ≤ εf) :
    0 ≤ relaxedMargin lam εf := mul_nonneg hlam hεf

/-- Pointwise stochastic noise residual $\delta_j = \tilde f_j(x) - \widehat f(x)$ relative to a
reference objective estimate `fHat`. -/
def noiseResidual {m : ℕ} (fTildeSample : Fin m → ℝ) (fHat : ℝ) (j : Fin m) : ℝ :=
  fTildeSample j - fHat

theorem noiseResidual_def {m : ℕ} (fTildeSample : Fin m → ℝ) (fHat : ℝ) :
    noiseResidual fTildeSample fHat = fun j ↦ fTildeSample j - fHat := by rfl

@[simp, grind =] theorem noiseResidual_apply {m : ℕ} (fTildeSample : Fin m → ℝ) (fHat : ℝ)
    (j : Fin m) : noiseResidual fTildeSample fHat j = fTildeSample j - fHat := by rfl

/-- Empirical Chebyshev noise-bound estimator $\hat\epsilon_b^1 = \bar\delta + \lambda
\epsilon_f(\delta)$ defined via `ProbabilityTheory.sampleMean` and
`ProbabilityTheory.unbiasedSampleStdDev`. -/
noncomputable def chebyshevNoiseEst (lam : ℝ) {m : ℕ} (δ : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean δ + lam * ProbabilityTheory.unbiasedSampleStdDev δ

theorem chebyshevNoiseEst_def (lam : ℝ) {m : ℕ} : chebyshevNoiseEst lam (m := m) =
    fun δ ↦ ProbabilityTheory.sampleMean δ + lam * ProbabilityTheory.unbiasedSampleStdDev δ := by
  rfl

@[simp, grind =] theorem chebyshevNoiseEst_apply (lam : ℝ) {m : ℕ} (δ : Fin m → ℝ) :
    chebyshevNoiseEst lam δ =
      ProbabilityTheory.sampleMean δ + lam * ProbabilityTheory.unbiasedSampleStdDev δ := by rfl

/-- Maximum-magnitude noise-bound estimator $\hat\epsilon_b^2 = \max_j |\delta_j|$ over a
nonempty finite sample. -/
def maxAbsNoiseEst {m : ℕ} [NeZero m] (δ : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |δ j|)

theorem maxAbsNoiseEst_def {m : ℕ} [NeZero m] : maxAbsNoiseEst (m := m) =
    fun δ ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |δ j|) := by rfl

@[simp, grind =] theorem maxAbsNoiseEst_apply {m : ℕ} [NeZero m] (δ : Fin m → ℝ) :
    maxAbsNoiseEst δ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |δ j|) := by rfl

/-- Sample-range noise-bound estimator $\hat\epsilon_b^3 = \max_j v_j - \min_j v_j$ over a
nonempty finite sample. -/
def rangeNoiseEst {m : ℕ} [NeZero m] (vals : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty vals - Finset.univ.inf' Finset.univ_nonempty vals

theorem rangeNoiseEst_def {m : ℕ} [NeZero m] : rangeNoiseEst (m := m) = fun vals ↦
    Finset.univ.sup' Finset.univ_nonempty vals - Finset.univ.inf' Finset.univ_nonempty vals := by
  rfl

@[simp, grind =] theorem rangeNoiseEst_apply {m : ℕ} [NeZero m] (vals : Fin m → ℝ) :
    rangeNoiseEst vals =
      Finset.univ.sup' Finset.univ_nonempty vals - Finset.univ.inf' Finset.univ_nonempty vals := by
  rfl

/-- Nonnegativity of `maxAbsNoiseEst`. -/
theorem maxAbsNoiseEst_nonneg {m : ℕ} [NeZero m] (δ : Fin m → ℝ) : 0 ≤ maxAbsNoiseEst δ :=
  let j₀ : Fin m := ⟨0, NeZero.pos m⟩
  (abs_nonneg (δ j₀)).trans (Finset.le_sup' (fun j : Fin m ↦ |δ j|) (Finset.mem_univ j₀))

/-- Nonnegativity of `rangeNoiseEst`. -/
theorem rangeNoiseEst_nonneg {m : ℕ} [NeZero m] (vals : Fin m → ℝ) : 0 ≤ rangeNoiseEst vals := by
  have j₀ : Fin m := ⟨0, NeZero.pos m⟩
  rw [rangeNoiseEst_apply, sub_nonneg]
  exact (Finset.inf'_le vals (Finset.mem_univ j₀)).trans (Finset.le_sup' vals (Finset.mem_univ j₀))

/-- If every sample residual satisfies $|\delta_j| \le \epsilon_b$, then
`maxAbsNoiseEst δ ≤ εb`. -/
theorem maxAbsNoiseEst_le {m : ℕ} [NeZero m] {δ : Fin m → ℝ} {εb : ℝ} (hδ : ∀ j, |δ j| ≤ εb) :
    maxAbsNoiseEst δ ≤ εb := by
  rw [maxAbsNoiseEst_apply, Finset.sup'_le_iff]; exact fun j _ ↦ hδ j

/-- Reference-value invariance of `rangeNoiseEst`: subtracting any baseline estimate `fHat` via
`noiseResidual` leaves the sample range unchanged, formalizing why $\hat\epsilon_b^3$ requires no
access to $\widehat f(x)$. -/
theorem rangeNoiseEst_eq_rangeNoiseEst_noiseResidual {m : ℕ} [NeZero m]
    (fTildeSample : Fin m → ℝ) (fHat : ℝ) :
    rangeNoiseEst fTildeSample = rangeNoiseEst (noiseResidual fTildeSample fHat) := by
  simp only [rangeNoiseEst_apply]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (noiseResidual fTildeSample fHat) =
      Finset.univ.sup' Finset.univ_nonempty fTildeSample - fHat := by
    refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ sub_le_sub_right
      (Finset.le_sup' fTildeSample hj) fHat) ?_
    rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro j hj
    linarith [Finset.le_sup' (noiseResidual fTildeSample fHat) hj,
      noiseResidual_apply fTildeSample fHat j]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (noiseResidual fTildeSample fHat) =
      Finset.univ.inf' Finset.univ_nonempty fTildeSample - fHat := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun j hj ↦ sub_le_sub_right
      (Finset.inf'_le fTildeSample hj) fHat)
    rw [le_sub_iff_add_le, Finset.le_inf'_iff]
    intro j hj
    linarith [Finset.inf'_le (noiseResidual fTildeSample fHat) hj,
      noiseResidual_apply fTildeSample fHat j]
  rw [hsup, hinf]; ring

/-- The range of noise residuals is bounded above by twice their maximum magnitude:
`rangeNoiseEst δ ≤ 2 * maxAbsNoiseEst δ`. -/
theorem rangeNoiseEst_le_two_mul_maxAbsNoiseEst {m : ℕ} [NeZero m] (δ : Fin m → ℝ) :
    rangeNoiseEst δ ≤ 2 * maxAbsNoiseEst δ := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty δ ≤ maxAbsNoiseEst δ :=
    Finset.sup'_le _ _ fun j hj ↦ (le_abs_self (δ j)).trans
      (Finset.le_sup' (fun i : Fin m ↦ |δ i|) hj)
  have hinf : -maxAbsNoiseEst δ ≤ Finset.univ.inf' Finset.univ_nonempty δ := by
    rw [Finset.le_inf'_iff]
    intro j hj
    have hle : |δ j| ≤ maxAbsNoiseEst δ := Finset.le_sup' (fun i : Fin m ↦ |δ i|) hj
    linarith [neg_abs_le (δ j)]
  rw [rangeNoiseEst_apply]; linarith

/-- Specialization of `rangeNoiseEst_le_two_mul_maxAbsNoiseEst` to `noiseResidual`:
$\hat\epsilon_b^3 \le 2\,\hat\epsilon_b^2$. -/
theorem rangeNoiseEst_noiseResidual_le_two_mul {m : ℕ} [NeZero m]
    (fTildeSample : Fin m → ℝ) (fHat : ℝ) :
    rangeNoiseEst (noiseResidual fTildeSample fHat) ≤
      2 * maxAbsNoiseEst (noiseResidual fTildeSample fHat) :=
  rangeNoiseEst_le_two_mul_maxAbsNoiseEst (noiseResidual fTildeSample fHat)

end GlobalAndBoundEstimators

/-! ### 2. Finite-Difference Gradient Estimation and Moré–Wild Optimal MSE Interval -/

section FiniteDifferenceGradients

/-- Forward finite-difference gradient estimator on `EuclideanSpace ℝ (Fin n)` with differencing
interval `h`: $[\tilde g^{\mathrm{FD}}(x)]_i = (\tilde f(x + h e_i) - \tilde f(x)) / h$. -/
noncomputable def forwardFDGrad {n : ℕ} (fTilde : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    (fTilde (x + h • EuclideanSpace.single i 1) - fTilde x) / h)

theorem forwardFDGrad_def {n : ℕ} (fTilde : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : forwardFDGrad fTilde h x =
      WithLp.toLp 2 (fun i : Fin n ↦
        (fTilde (x + h • EuclideanSpace.single i 1) - fTilde x) / h) := by rfl

@[simp, grind =]
theorem forwardFDGrad_apply {n : ℕ} (fTilde : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : forwardFDGrad fTilde h x i =
      (fTilde (x + h • EuclideanSpace.single i 1) - fTilde x) / h := by rfl

/-- Two-batch forward finite-difference gradient estimator $[\tilde g]_i = (\tilde f(x + h e_i,
\Xi_2) - \tilde f(x, \Xi_1)) / h$, allowing sample inconsistency ($\Xi_1 \ne \Xi_2$) as well as
common random numbers ($\Xi_1 = \Xi_2$). -/
noncomputable def twoBatchFDGrad {n : ℕ} {Batch : Type*}
    (fBatch : EuclideanSpace ℝ (Fin n) → Batch → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (b₁ b₂ : Batch) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    (fBatch (x + h • EuclideanSpace.single i 1) b₂ - fBatch x b₁) / h)

theorem twoBatchFDGrad_def {n : ℕ} {Batch : Type*}
    (fBatch : EuclideanSpace ℝ (Fin n) → Batch → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (b₁ b₂ : Batch) : twoBatchFDGrad fBatch h x b₁ b₂ =
      WithLp.toLp 2 (fun i : Fin n ↦
        (fBatch (x + h • EuclideanSpace.single i 1) b₂ - fBatch x b₁) / h) := by rfl

@[simp, grind =]
theorem twoBatchFDGrad_apply {n : ℕ} {Batch : Type*}
    (fBatch : EuclideanSpace ℝ (Fin n) → Batch → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (b₁ b₂ : Batch) (i : Fin n) :
    twoBatchFDGrad fBatch h x b₁ b₂ i =
      (fBatch (x + h • EuclideanSpace.single i 1) b₂ - fBatch x b₁) / h := by rfl

/-- Sample-consistency reduction: when the same batch `b` is reused for both evaluations,
`twoBatchFDGrad` reduces to `forwardFDGrad` on the fixed-sample objective `z ↦ fBatch z b`. -/
@[simp, grind =]
theorem twoBatchFDGrad_same {n : ℕ} {Batch : Type*}
    (fBatch : EuclideanSpace ℝ (Fin n) → Batch → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (b : Batch) :
    twoBatchFDGrad fBatch h x b b = forwardFDGrad (fun z ↦ fBatch z b) h x := by rfl

private lemma abs_coord_truncation_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {h L : ℝ} {i : Fin n}
    (hS : Convex ℝ S) (hh : 0 < h) (hx : x ∈ S)
    (hx_step : x + h • EuclideanSpace.single i 1 ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖) :
    |f (x + h • EuclideanSpace.single i 1) - f x - h * gradient f x i| ≤ (L / 2) * h ^ 2 := by
  let eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hseg : ∀ t ∈ Set.Icc 0 h, x + t • eᵢ ∈ S := fun t ht ↦ by
    have hmem := hS hx hx_step (sub_nonneg.mpr ((div_le_one hh).mpr ht.2))
      (div_nonneg ht.1 hh.le) (sub_add_cancel _ _)
    have heq : (1 - t / h) • x + (t / h) • (x + h • eᵢ) = x + t • eᵢ := by
      rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hh.ne']; abel
    rwa [heq] at hmem
  have htaylor :=
    Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment hh.le hseg hdiff hlip
  have hinner : ⟪gradient f x, eᵢ⟫ = gradient f x i := by
    simpa [eᵢ] using EuclideanSpace.inner_single_right i (1 : ℝ) (gradient f x)
  have hnorm_e : ‖eᵢ‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).norm_eq_one i
  rwa [hinner, hnorm_e, one_pow, mul_one] at htaylor

/-- **Deterministic coordinatewise forward-FD gradient error bound**: if `S` is convex, `0 < h`,
`x ∈ S`, `x + h • e_i ∈ S`, `f` is differentiable on `S` with `L`-Lipschitz gradient, and
`IsUniformErrorBound S f fTilde εb` holds, then the `i`-th coordinate error of `forwardFDGrad` is
at most `(L / 2) * h + 2 * εb / h`. -/
theorem abs_forwardFDGrad_sub_gradient_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f fTilde : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {h L εb : ℝ}
    (hS : Convex ℝ S) (hh : 0 < h) (hx : x ∈ S)
    (hx_step : ∀ i : Fin n, x + h • EuclideanSpace.single i 1 ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (herr : IsUniformErrorBound S f fTilde εb) (i : Fin n) :
    |forwardFDGrad fTilde h x i - gradient f x i| ≤ (L / 2) * h + 2 * εb / h := by
  let eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have htaylor := abs_coord_truncation_le hS hh hx (hx_step i) hdiff hlip
  have herr_x := herr x hx
  have herr_step := herr (x + h • eᵢ) (hx_step i)
  have hnum_abs : |(fTilde (x + h • eᵢ) - fTilde x) - h * gradient f x i| ≤
      (L / 2) * h ^ 2 + 2 * εb := by
    rw [abs_le] at htaylor herr_x herr_step ⊢; constructor <;> linarith
  have hquot_eq : forwardFDGrad fTilde h x i - gradient f x i =
      ((fTilde (x + h • eᵢ) - fTilde x) - h * gradient f x i) / h := by
    simp only [forwardFDGrad_apply, eᵢ]; field_simp [hh.ne']
  rw [hquot_eq, abs_div, abs_of_pos hh]
  calc |(fTilde (x + h • eᵢ) - fTilde x) - h * gradient f x i| / h
      ≤ ((L / 2) * h ^ 2 + 2 * εb) / h := div_le_div_of_nonneg_right hnum_abs hh.le
    _ = (L / 2) * h + 2 * εb / h := by field_simp [hh.ne']

/-- **Deterministic Euclidean-norm forward-FD gradient error bound**: under Lipschitz gradient and
uniform function error bound on a convex set `S`, the forward finite-difference gradient satisfies
a uniform gradient-error bound with $\epsilon_g = \sqrt{n}\,((L/2) h + 2\epsilon_b / h)$. -/
theorem norm_forwardFDGrad_sub_gradient_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f fTilde : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {h L εb : ℝ}
    (hS : Convex ℝ S) (hh : 0 < h) (hx : x ∈ S)
    (hx_step : ∀ i : Fin n, x + h • EuclideanSpace.single i 1 ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (herr : IsUniformErrorBound S f fTilde εb) :
    ‖forwardFDGrad fTilde h x - gradient f x‖ ≤
      Real.sqrt (n : ℝ) * ((L / 2) * h + 2 * εb / h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim (forwardFDGrad fTilde h x - gradient f x) 0]
  · let B : ℝ := (L / 2) * h + 2 * εb / h
    have hcoord := abs_forwardFDGrad_sub_gradient_le hS hh hx hx_step hdiff hlip herr
    have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans (hcoord ⟨0, hn⟩)
    have hsq : ‖forwardFDGrad fTilde h x - gradient f x‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * B) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i : Fin n, (forwardFDGrad fTilde h x - gradient f x) i ^ 2
          ≤ ∑ _ : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa only [PiLp.sub_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = (n : ℝ) * B ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hB_nonneg)

/-- Unconstrained specialization of `norm_forwardFDGrad_sub_gradient_le` on `Set.univ`. -/
theorem norm_forwardFDGrad_sub_gradient_le_univ {n : ℕ}
    {f fTilde : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {h L εb : ℝ}
    (hh : 0 < h) (hdiff : Differentiable ℝ f)
    (hlip : ∀ y z, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (herr : ∀ z, |fTilde z - f z| ≤ εb) :
    ‖forwardFDGrad fTilde h x - gradient f x‖ ≤
      Real.sqrt (n : ℝ) * ((L / 2) * h + 2 * εb / h) :=
  norm_forwardFDGrad_sub_gradient_le convex_univ hh (Set.mem_univ x)
    (fun _ ↦ Set.mem_univ _) (fun z _ ↦ hdiff z) (fun y _ z _ ↦ hlip y z) (fun z _ ↦ herr z)

/-- Moré–Wild coordinate mean-squared-error upper bound $\frac{1}{4} L^2 h^2 + 2\epsilon_f^2 /
h^2$ balancing truncation bias and stochastic evaluation variance in forward finite differences. -/
noncomputable def fdMSEBound (L εf h : ℝ) : ℝ := (1 / 4) * L ^ 2 * h ^ 2 + 2 * εf ^ 2 / h ^ 2

theorem fdMSEBound_def (L εf : ℝ) :
    fdMSEBound L εf = fun h ↦ (1 / 4) * L ^ 2 * h ^ 2 + 2 * εf ^ 2 / h ^ 2 := by rfl

@[simp, grind =]
theorem fdMSEBound_apply (L εf h : ℝ) :
    fdMSEBound L εf h = (1 / 4) * L ^ 2 * h ^ 2 + 2 * εf ^ 2 / h ^ 2 := by rfl

/-- Moré–Wild MSE-optimal forward finite-difference step size $h^* = 8^{1/4}\sqrt{\epsilon_f /
L}$. -/
noncomputable def optimalFDMSEInterval (L εf : ℝ) : ℝ :=
  (8 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (εf / L)

theorem optimalFDMSEInterval_def (L : ℝ) :
    optimalFDMSEInterval L = fun εf ↦ (8 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (εf / L) := by rfl

@[simp, grind =]
theorem optimalFDMSEInterval_apply (L εf : ℝ) :
    optimalFDMSEInterval L εf = (8 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (εf / L) := by rfl

/-- Strict positivity of `optimalFDMSEInterval L εf` for `0 < L` and `0 < εf`. -/
theorem optimalFDMSEInterval_pos {L εf : ℝ} (hL : 0 < L) (hεf : 0 < εf) :
    0 < optimalFDMSEInterval L εf :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (div_pos hεf hL))

private lemma optimalFDMSEInterval_sq {L εf : ℝ} (hL : 0 < L) (hεf : 0 < εf) :
    optimalFDMSEInterval L εf ^ 2 = 2 * Real.sqrt 2 * (εf / L) := by
  rw [optimalFDMSEInterval_apply, mul_pow, Real.sq_sqrt (div_nonneg hεf.le hL.le)]
  have h8 : ((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 2 * Real.sqrt 2 := by
    calc ((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2
        = ((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (8 : ℝ) ^ (((1 : ℝ) / 4) * 2) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (8 : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
      _ = Real.sqrt 8 := (Real.sqrt_eq_rpow 8).symm
      _ = Real.sqrt (2 ^ 2 * 2) := by norm_num
      _ = 2 * Real.sqrt 2 := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [h8]

private lemma fdMSEBound_sub_sqrt_two {L εf h : ℝ} (hh : h ≠ 0) :
    fdMSEBound L εf h - Real.sqrt 2 * L * εf =
      ((1 / 2) * L * h - Real.sqrt 2 * εf / h) ^ 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hterm : (Real.sqrt 2 * εf / h) ^ 2 = 2 * εf ^ 2 / h ^ 2 := by rw [div_pow, mul_pow, hsq2]
  calc fdMSEBound L εf h - Real.sqrt 2 * L * εf
      = ((1 / 2) * L * h) ^ 2 - 2 * ((1 / 2) * L * h) * (Real.sqrt 2 * εf / h) +
          2 * εf ^ 2 / h ^ 2 := by rw [fdMSEBound_apply]; field_simp [hh]; ring
    _ = ((1 / 2) * L * h) ^ 2 - 2 * ((1 / 2) * L * h) * (Real.sqrt 2 * εf / h) +
          (Real.sqrt 2 * εf / h) ^ 2 := by rw [hterm]
    _ = ((1 / 2) * L * h - Real.sqrt 2 * εf / h) ^ 2 := by ring

/-- Exact minimum value `fdMSEBound L εf (optimalFDMSEInterval L εf) = √2 * L * εf` for `0 < L`
and `0 < εf`. -/
theorem fdMSEBound_optimalFDMSEInterval {L εf : ℝ} (hL : 0 < L) (hεf : 0 < εf) :
    fdMSEBound L εf (optimalFDMSEInterval L εf) = Real.sqrt 2 * L * εf := by
  let hOpt := optimalFDMSEInterval L εf
  have hhOpt : 0 < hOpt := optimalFDMSEInterval_pos hL hεf
  have hzero : (1 / 2) * L * hOpt - Real.sqrt 2 * εf / hOpt = 0 := by
    have hmul : L * hOpt ^ 2 = 2 * Real.sqrt 2 * εf := by
      calc L * hOpt ^ 2 = L * (2 * Real.sqrt 2 * (εf / L)) := by
            rw [optimalFDMSEInterval_sq hL hεf]
        _ = 2 * Real.sqrt 2 * εf := by field_simp [hL.ne']
    field_simp [hhOpt.ne']; linarith
  have hdiff := fdMSEBound_sub_sqrt_two (L := L) (εf := εf) hhOpt.ne'
  change fdMSEBound L εf hOpt = Real.sqrt 2 * L * εf
  rw [hzero, zero_pow two_ne_zero] at hdiff; linarith

/-- Global optimality of `optimalFDMSEInterval L εf` over all positive finite-difference intervals
`0 < h`. -/
theorem fdMSEBound_optimalFDMSEInterval_le {L εf h : ℝ} (hL : 0 < L) (hεf : 0 < εf) (hh : 0 < h) :
    fdMSEBound L εf (optimalFDMSEInterval L εf) ≤ fdMSEBound L εf h := by
  rw [fdMSEBound_optimalFDMSEInterval hL hεf]
  linarith [fdMSEBound_sub_sqrt_two (L := L) (εf := εf) hh.ne',
    sq_nonneg ((1 / 2) * L * h - Real.sqrt 2 * εf / h)]

/-- Uniqueness of the Moré–Wild optimal finite-difference interval: for `0 < L`, `0 < εf`, and
`0 < h`, `fdMSEBound L εf h` attains its minimum value if and only if
`h = optimalFDMSEInterval L εf`. -/
theorem fdMSEBound_eq_optimal_iff {L εf h : ℝ} (hL : 0 < L) (hεf : 0 < εf) (hh : 0 < h) :
    fdMSEBound L εf h = fdMSEBound L εf (optimalFDMSEInterval L εf) ↔
      h = optimalFDMSEInterval L εf := by
  refine ⟨fun heq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  rw [fdMSEBound_optimalFDMSEInterval hL hεf] at heq
  have hdiff := fdMSEBound_sub_sqrt_two (L := L) (εf := εf) hh.ne'
  rw [heq, sub_self] at hdiff
  have hlin : (1 / 2) * L * h - Real.sqrt 2 * εf / h = 0 := sq_eq_zero_iff.mp hdiff.symm
  have hsq_eq : h ^ 2 = optimalFDMSEInterval L εf ^ 2 := by
    rw [optimalFDMSEInterval_sq hL hεf]
    have hmul : L * h ^ 2 = 2 * Real.sqrt 2 * εf := by field_simp [hh.ne'] at hlin; linarith
    field_simp [hL.ne']; linarith
  have hhOpt : 0 < optimalFDMSEInterval L εf := optimalFDMSEInterval_pos hL hεf
  nlinarith [sq_nonneg (h - optimalFDMSEInterval L εf)]

/-- **Stochastic mean-squared-error bound for `forwardFDGrad`**: for `fTilde z ω = f z + Δ z ω` on
a probability space `(Ω, μ)` where `Δ x` and `Δ (x + h • e_i)` are uncorrelated $L^2$ noise
variables with common mean `μ₀` (which cancels in the difference) and variances bounded by
`εf ^ 2`, if `f` has `L`-Lipschitz gradient on a convex set `S` containing `x` and `x + h • e_i`,
then the coordinate mean squared error satisfies
`∫ ω, (forwardFDGrad (fun z ↦ fTilde z ω) h x i - gradient f x i) ^ 2 ∂μ ≤ fdMSEBound L εf h`. -/
theorem integral_forwardFDGrad_sub_gradient_sq_le_fdMSEBound {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Δ : EuclideanSpace ℝ (Fin n) → Ω → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {h L εf μ₀ : ℝ} {i : Fin n}
    (hS : Convex ℝ S) (hh : 0 < h) (hx : x ∈ S)
    (hx_step : x + h • EuclideanSpace.single i 1 ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hLp_x : MemLp (Δ x) 2 μ)
    (hLp_step : MemLp (Δ (x + h • EuclideanSpace.single i 1)) 2 μ)
    (hmean_x : ∫ ω, Δ x ω ∂μ = μ₀)
    (hmean_step : ∫ ω, Δ (x + h • EuclideanSpace.single i 1) ω ∂μ = μ₀)
    (hvar_x : ProbabilityTheory.variance (Δ x) μ ≤ εf ^ 2)
    (hvar_step : ProbabilityTheory.variance (Δ (x + h • EuclideanSpace.single i 1)) μ ≤ εf ^ 2)
    (huncorr : ∫ ω, (Δ (x + h • EuclideanSpace.single i 1) ω - μ₀) * (Δ x ω - μ₀) ∂μ = 0) :
    ∫ ω, (forwardFDGrad (fun z ↦ f z + Δ z ω) h x i - gradient f x i) ^ 2 ∂μ ≤
      fdMSEBound L εf h := by
  let eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let B : ℝ := (f (x + h • eᵢ) - f x) / h - gradient f x i
  let Z₁ : Ω → ℝ := fun ω ↦ Δ (x + h • eᵢ) ω - μ₀
  let Z₀ : Ω → ℝ := fun ω ↦ Δ x ω - μ₀
  let W : Ω → ℝ := fun ω ↦ h⁻¹ * (Z₁ ω - Z₀ ω)
  have htaylor := abs_coord_truncation_le hS hh hx hx_step hdiff hlip
  have hB_abs : |B| ≤ (L / 2) * h := by
    have hB_eq : B = (f (x + h • eᵢ) - f x - h * gradient f x i) / h := by
      dsimp [B]; field_simp [hh.ne']
    rw [hB_eq, abs_div, abs_of_pos hh]
    calc |f (x + h • eᵢ) - f x - h * gradient f x i| / h
        ≤ ((L / 2) * h ^ 2) / h := div_le_div_of_nonneg_right htaylor hh.le
      _ = (L / 2) * h := by field_simp [hh.ne']
  have hB_sq : B ^ 2 ≤ (1 / 4) * L ^ 2 * h ^ 2 := by
    have hle : B ^ 2 ≤ ((L / 2) * h) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg B) hB_abs 2
    linarith [hle, show ((L / 2) * h) ^ 2 = (1 / 4) * L ^ 2 * h ^ 2 by ring]
  have hZ₁_Lp : MemLp Z₁ 2 μ := hLp_step.sub (memLp_const μ₀)
  have hZ₀_Lp : MemLp Z₀ 2 μ := hLp_x.sub (memLp_const μ₀)
  have hW_Lp : MemLp W 2 μ := (hZ₁_Lp.sub hZ₀_Lp).const_mul h⁻¹
  have hW_int : Integrable W μ := hW_Lp.integrable one_le_two
  have hW_mean : ∫ ω, W ω ∂μ = 0 := by
    simp only [W, Z₁, Z₀]
    rw [integral_const_mul,
      integral_sub (hZ₁_Lp.integrable one_le_two) (hZ₀_Lp.integrable one_le_two),
      integral_sub (hLp_step.integrable one_le_two) (integrable_const μ₀),
      integral_sub (hLp_x.integrable one_le_two) (integrable_const μ₀),
      hmean_step, hmean_x, integral_const, probReal_univ, one_smul]
    ring
  have hZ₁_sq_int : Integrable (fun ω ↦ Z₁ ω ^ 2) μ := hZ₁_Lp.integrable_sq
  have hZ₀_sq_int : Integrable (fun ω ↦ Z₀ ω ^ 2) μ := hZ₀_Lp.integrable_sq
  have hZ₁₀_int : Integrable (fun ω ↦ Z₁ ω * Z₀ ω) μ := hZ₁_Lp.integrable_mul hZ₀_Lp
  have hZ₁_sq : ∫ ω, Z₁ ω ^ 2 ∂μ = ProbabilityTheory.variance (Δ (x + h • eᵢ)) μ := by
    rw [ProbabilityTheory.variance_eq_integral hLp_step.aemeasurable, hmean_step]
  have hZ₀_sq : ∫ ω, Z₀ ω ^ 2 ∂μ = ProbabilityTheory.variance (Δ x) μ := by
    rw [ProbabilityTheory.variance_eq_integral hLp_x.aemeasurable, hmean_x]
  have hW_sq_le : ∫ ω, W ω ^ 2 ∂μ ≤ 2 * εf ^ 2 / h ^ 2 := by
    have hpw : (fun ω ↦ W ω ^ 2) =
        fun ω ↦ ((Z₁ ω ^ 2 - 2 * (Z₁ ω * Z₀ ω)) + Z₀ ω ^ 2) / h ^ 2 := by
      ext ω; simp only [W]; field_simp [hh.ne']; ring
    have hsub_int : Integrable (fun ω ↦ Z₁ ω ^ 2 - 2 * (Z₁ ω * Z₀ ω)) μ :=
      hZ₁_sq_int.sub (hZ₁₀_int.const_mul 2)
    rw [hpw, integral_div, integral_add hsub_int hZ₀_sq_int,
      integral_sub hZ₁_sq_int (hZ₁₀_int.const_mul 2), integral_const_mul, hZ₁_sq, hZ₀_sq, huncorr]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg h)
  have hdecomp : (fun ω ↦ (forwardFDGrad (fun z ↦ f z + Δ z ω) h x i - gradient f x i) ^ 2) =
      fun ω ↦ (B ^ 2 + 2 * B * W ω) + W ω ^ 2 := by
    ext ω
    have hlin : forwardFDGrad (fun z ↦ f z + Δ z ω) h x i - gradient f x i = B + W ω := by
      simp only [forwardFDGrad_apply, B, W, Z₁, Z₀, eᵢ]; field_simp [hh.ne']; ring
    rw [hlin]; ring
  have hBW_int : Integrable (fun ω ↦ B ^ 2 + 2 * B * W ω) μ :=
    (integrable_const (B ^ 2)).add (hW_int.const_mul (2 * B))
  rw [hdecomp, integral_add hBW_int hW_Lp.integrable_sq,
    integral_add (integrable_const (B ^ 2)) (hW_int.const_mul (2 * B)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hW_mean, mul_zero, add_zero,
    fdMSEBound_apply]
  linarith

end FiniteDifferenceGradients

end Papers.arxiv_2401_15007
