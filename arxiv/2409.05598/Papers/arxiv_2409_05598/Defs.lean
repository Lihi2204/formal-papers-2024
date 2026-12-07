module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Obuchi, Toshiyuki Tanaka, "When
   resampling/reweighting improves feature learning in imbalanced classification?: A toy-model
   study", arXiv:2409.05598 (v2), https://arxiv.org/abs/2409.05598v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Definitions and Canonical Model Carriers for `arxiv-2409.05598`

Core definitions for the Gaussian class-conditional model (GCCM), symmetric feature-based
classifiers, symmetric losses, class-wise reweighted empirical loss, spherical Boltzmann
distribution, replica-symmetric (RS) functionals, and zero-temperature equations of state (EOS).

## Main declarations

- `Papers.arxiv_2409_05598.gaussianNoiseDensity`, `gaussianNoiseMeasure`,
  `gccmConditionalSampleMeasure`, `gccmSampleMeasure`, `gccmDatasetMeasure`,
  `datasetLikelihood`, `datasetConditionalLikelihood`
- `Papers.arxiv_2409_05598.perceptronClassifier`, `logisticClassifier`,
  `IsSymmetricClassifier`, `crossEntropyLoss`, `IsSymmetricLoss`,
  `zeroOnePerceptronLoss`, `crossEntropyLogisticLoss`, `smoothedZeroOneLoss`
- `Papers.arxiv_2409_05598.reweightedEmpiricalLoss`, `featureOverlap`,
  `sphereShellVolume`, `sphereTrace`, `partitionFunction`, `boltzmannMeasure`, `freeEnergy`
- `Papers.arxiv_2409_05598.singleSampleL`, `rsField`, `rsReplicaL`,
  `rsFreeEnergyFunctional`, `saddleG`, `rsZeroTempField`, `rsZeroTempSupG`,
  `rsZeroTempFunctional`, `IsEOSSolution`, `IsPrintedEq34e`

## Source correspondence

- `paper_ver1_submitarXiv_finalver_20250423.tex`: Sections 2.1–2.3 (Eqs. 1–14),
  Section 3.2 (Eqs. 15–36).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2409_05598

/-! ### Section 2.1: Gaussian class-conditional data-generation model -/

/-- Sign map sending boolean label `true`/`false` to `+1`/`-1` in `ℝ`. -/
noncomputable def labelSign (y : Bool) : ℝ :=
  if y then 1 else -1

@[simp]
lemma labelSign_true : labelSign true = 1 := by rfl

@[simp]
lemma labelSign_false : labelSign false = -1 := by rfl

@[simp]
lemma labelSign_not (y : Bool) : labelSign (!y) = -labelSign y := by
  cases y <;> simp [labelSign]

@[simp]
lemma labelSign_sq (y : Bool) : labelSign y ^ 2 = 1 := by
  cases y <;> simp [labelSign]

@[simp]
lemma labelSign_mul_self (y : Bool) : labelSign y * labelSign y = 1 := by
  cases y <;> simp [labelSign]

@[simp]
lemma abs_labelSign (y : Bool) : |labelSign y| = 1 := by
  cases y <;> simp [labelSign]

lemma labelSign_ne_zero (y : Bool) : labelSign y ≠ 0 := by
  cases y <;> simp [labelSign]

/-- Class prior probability `r_y` for class imbalance parameter `r = r_+ ∈ [0, 1]`. -/
noncomputable def classPriorProb (r : ℝ) (y : Bool) : ℝ :=
  if y then r else 1 - r

@[simp]
lemma classPriorProb_true (r : ℝ) : classPriorProb r true = r := by rfl

@[simp]
lemma classPriorProb_false (r : ℝ) : classPriorProb r false = 1 - r := by rfl

lemma classPriorProb_add (r : ℝ) :
    classPriorProb r true + classPriorProb r false = 1 := by
  simp [classPriorProb]

lemma classPriorProb_nonneg {r : ℝ} (hr : r ∈ Set.Icc 0 1) (y : Bool) :
    0 ≤ classPriorProb r y := by
  cases y <;> simp [classPriorProb] <;> linarith [hr.1, hr.2]

lemma classPriorProb_pos {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (y : Bool) :
    0 < classPriorProb r y := by
  cases y <;> simp [classPriorProb] <;> linarith [hr.1, hr.2]

/-- Class-wise noise standard deviation `σ_y`. -/
noncomputable def classStd (σPos σNeg : ℝ) (y : Bool) : ℝ :=
  if y then σPos else σNeg

@[simp]
lemma classStd_true (σPos σNeg : ℝ) : classStd σPos σNeg true = σPos := by rfl

@[simp]
lemma classStd_false (σPos σNeg : ℝ) : classStd σPos σNeg false = σNeg := by rfl

/-- Class-wise reweighting factor `s_y` with `s_+ = s` and `s_- = 1 - s`. -/
noncomputable def reweightFactor (s : ℝ) (y : Bool) : ℝ :=
  if y then s else 1 - s

@[simp]
lemma reweightFactor_true (s : ℝ) : reweightFactor s true = s := by rfl

@[simp]
lemma reweightFactor_false (s : ℝ) : reweightFactor s false = 1 - s := by rfl

lemma reweightFactor_add (s : ℝ) :
    reweightFactor s true + reweightFactor s false = 1 := by
  simp [reweightFactor]

/-- Isotropic zero-mean Gaussian density `P_{\Xi | Y}(\xi | \sigma^2)` on `ℝ^N`. -/
noncomputable def gaussianNoiseDensity (N : ℕ) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (2 * σ ^ 2))

lemma gaussianNoiseDensity_def (N : ℕ) (σ : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    gaussianNoiseDensity N σ ξ =
      (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (2 * σ ^ 2)) := by rfl

lemma gaussianNoiseDensity_pos {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ξ : EuclideanSpace ℝ (Fin N)) : 0 < gaussianNoiseDensity N σ ξ := by
  rw [gaussianNoiseDensity_def]
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- Isotropic Gaussian noise law `𝓝(0, σ^2 I_N)` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def gaussianNoiseMeasure (N : ℕ) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin N))).map (fun ξ ↦ σ • ξ)

lemma gaussianNoiseMeasure_def (N : ℕ) (σ : ℝ) :
    gaussianNoiseMeasure N σ =
      (stdGaussian (EuclideanSpace ℝ (Fin N))).map (fun ξ ↦ σ • ξ) := by rfl

scoped instance instIsProbabilityMeasureGaussianNoiseMeasure (N : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseMeasure N σ) := by
  rw [gaussianNoiseMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul σ).aemeasurable).mpr inferInstance

/-- Class-conditional input measure of `x = y w_0 / √N + ξ(y)` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def gccmConditionalSampleMeasure {N : ℕ}
    (w₀ : EuclideanSpace ℝ (Fin N)) (σ : ℝ) (y : Bool) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  (gaussianNoiseMeasure N σ).map (fun ξ ↦ (labelSign y / Real.sqrt N) • w₀ + ξ)

lemma gccmConditionalSampleMeasure_def {N : ℕ}
    (w₀ : EuclideanSpace ℝ (Fin N)) (σ : ℝ) (y : Bool) :
    gccmConditionalSampleMeasure w₀ σ y =
      (gaussianNoiseMeasure N σ).map (fun ξ ↦ (labelSign y / Real.sqrt N) • w₀ + ξ) := by rfl

scoped instance instIsProbabilityMeasureGccmConditionalSampleMeasure {N : ℕ}
    (w₀ : EuclideanSpace ℝ (Fin N)) (σ : ℝ) (y : Bool) :
    IsProbabilityMeasure (gccmConditionalSampleMeasure w₀ σ y) := by
  rw [gccmConditionalSampleMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const.add continuous_id).aemeasurable).mpr inferInstance

/-- Joint single-datapoint measure `P(x, y | w_0)` on `EuclideanSpace ℝ (Fin N) × Bool`. -/
noncomputable def gccmSampleMeasure {N : ℕ}
    (w₀ : EuclideanSpace ℝ (Fin N)) (r σPos σNeg : ℝ) :
    Measure (EuclideanSpace ℝ (Fin N) × Bool) :=
  ENNReal.ofReal r • (gccmConditionalSampleMeasure w₀ σPos true).map (fun x ↦ (x, true)) +
    ENNReal.ofReal (1 - r) •
      (gccmConditionalSampleMeasure w₀ σNeg false).map (fun x ↦ (x, false))

lemma gccmSampleMeasure_def {N : ℕ}
    (w₀ : EuclideanSpace ℝ (Fin N)) (r σPos σNeg : ℝ) :
    gccmSampleMeasure w₀ r σPos σNeg =
      ENNReal.ofReal r • (gccmConditionalSampleMeasure w₀ σPos true).map (fun x ↦ (x, true)) +
        ENNReal.ofReal (1 - r) •
          (gccmConditionalSampleMeasure w₀ σNeg false).map (fun x ↦ (x, false)) := by rfl

lemma isProbabilityMeasure_gccmSampleMeasure {N : ℕ}
    (w₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    (σPos σNeg : ℝ) :
    IsProbabilityMeasure (gccmSampleMeasure w₀ r σPos σNeg) := by
  refine ⟨?_⟩
  rw [gccmSampleMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hr.1 (sub_nonneg.mpr hr.2)]
  simp

/-- I.i.d. dataset measure `P(D^M | w_0)` for `M` samples. -/
noncomputable def gccmDatasetMeasure {N : ℕ} (M : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (r σPos σNeg : ℝ) :
    Measure (Fin M → EuclideanSpace ℝ (Fin N) × Bool) :=
  Measure.pi fun _ : Fin M ↦ gccmSampleMeasure w₀ r σPos σNeg

lemma gccmDatasetMeasure_def {N : ℕ} (M : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin N)) (r σPos σNeg : ℝ) :
    gccmDatasetMeasure M w₀ r σPos σNeg =
      Measure.pi fun _ : Fin M ↦ gccmSampleMeasure w₀ r σPos σNeg := by rfl

lemma isProbabilityMeasure_gccmDatasetMeasure {N : ℕ} (M : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    (σPos σNeg : ℝ) :
    IsProbabilityMeasure (gccmDatasetMeasure M w₀ r σPos σNeg) := by
  have := isProbabilityMeasure_gccmSampleMeasure w₀ hr σPos σNeg
  rw [gccmDatasetMeasure_def]
  infer_instance

/-- Likelihood `P(D^M | w)` of dataset `D` under parameter vector `w` and prior `r`. -/
noncomputable def datasetLikelihood {N M : ℕ} (w : EuclideanSpace ℝ (Fin N))
    (r σPos σNeg : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) : ℝ :=
  ∏ μ : Fin M, classPriorProb r (D μ).2 *
    gaussianNoiseDensity N (classStd σPos σNeg (D μ).2)
      ((D μ).1 - (labelSign (D μ).2 / Real.sqrt N) • w)

lemma datasetLikelihood_def {N M : ℕ} (w : EuclideanSpace ℝ (Fin N))
    (r σPos σNeg : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    datasetLikelihood w r σPos σNeg D =
      ∏ μ : Fin M, classPriorProb r (D μ).2 *
        gaussianNoiseDensity N (classStd σPos σNeg (D μ).2)
          ((D μ).1 - (labelSign (D μ).2 / Real.sqrt N) • w) := by rfl

/-- Conditional likelihood `∏_μ P_{\Xi | Y}(x_μ - y_μ w / √N | σ_{y_μ}^2)` without `r_y`. -/
noncomputable def datasetConditionalLikelihood {N M : ℕ}
    (w : EuclideanSpace ℝ (Fin N)) (σPos σNeg : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) : ℝ :=
  ∏ μ : Fin M, gaussianNoiseDensity N (classStd σPos σNeg (D μ).2)
    ((D μ).1 - (labelSign (D μ).2 / Real.sqrt N) • w)

lemma datasetConditionalLikelihood_def {N M : ℕ}
    (w : EuclideanSpace ℝ (Fin N)) (σPos σNeg : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    datasetConditionalLikelihood w σPos σNeg D =
      ∏ μ : Fin M, gaussianNoiseDensity N (classStd σPos σNeg (D μ).2)
        ((D μ).1 - (labelSign (D μ).2 / Real.sqrt N) • w) := by rfl

lemma datasetConditionalLikelihood_pos {N M : ℕ}
    (w : EuclideanSpace ℝ (Fin N)) {σPos σNeg : ℝ} (hPos : 0 < σPos) (hNeg : 0 < σNeg)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    0 < datasetConditionalLikelihood w σPos σNeg D := by
  rw [datasetConditionalLikelihood_def]
  refine Finset.prod_pos fun μ _ ↦ gaussianNoiseDensity_pos ?_ _
  cases (D μ).2 <;> simp [classStd, hPos, hNeg]

/-! ### Section 2.2: Classifiers, symmetric losses, and reweighted empirical risk -/

/-- Perceptron classifier `M_{pe}(h) = (1 + sgn(h)) / 2`. -/
noncomputable def perceptronClassifier (h : ℝ) : ℝ :=
  (1 + Real.sign h) / 2

lemma perceptronClassifier_def (h : ℝ) :
    perceptronClassifier h = (1 + Real.sign h) / 2 := by rfl

/-- Logistic classifier `M_{lo}(h) = exp(h) / (2 cosh(h))`. -/
noncomputable def logisticClassifier (h : ℝ) : ℝ :=
  Real.exp h / (2 * Real.cosh h)

lemma logisticClassifier_def (h : ℝ) :
    logisticClassifier h = Real.exp h / (2 * Real.cosh h) := by rfl

/-- Symmetry condition `M(h) ∈ [0, 1]` and `M(h) + M(-h) = 1` for a feature classifier. -/
def IsSymmetricClassifier (M : ℝ → ℝ) : Prop :=
  (∀ h, M h ∈ Set.Icc 0 1) ∧ (∀ h, M h + M (-h) = 1)

lemma isSymmetricClassifier_iff (M : ℝ → ℝ) :
    IsSymmetricClassifier M ↔ (∀ h, M h ∈ Set.Icc 0 1) ∧ (∀ h, M h + M (-h) = 1) :=
  Iff.rfl

lemma isSymmetricClassifier_perceptron : IsSymmetricClassifier perceptronClassifier := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy h 0 with hh | rfl | hh
    · simp [perceptronClassifier_def, Real.sign_of_neg hh]
    · norm_num [perceptronClassifier_def]
    · simp [perceptronClassifier_def, Real.sign_of_pos hh]
  · simp [perceptronClassifier_def, Real.sign_neg]
    ring

lemma logisticClassifier_pos (h : ℝ) : 0 < logisticClassifier h := by
  rw [logisticClassifier_def]
  exact div_pos (Real.exp_pos h) (mul_pos zero_lt_two (Real.cosh_pos h))

lemma logisticClassifier_lt_one (h : ℝ) : logisticClassifier h < 1 := by
  rw [logisticClassifier_def, div_lt_one (mul_pos zero_lt_two (Real.cosh_pos h))]
  rw [Real.cosh_eq]
  have hneg : 0 < Real.exp (-h) := Real.exp_pos (-h)
  linarith

lemma isSymmetricClassifier_logistic : IsSymmetricClassifier logisticClassifier := by
  refine ⟨fun h ↦ ⟨(logisticClassifier_pos h).le, (logisticClassifier_lt_one h).le⟩, fun h ↦ ?_⟩
  simp only [logisticClassifier_def, Real.cosh_neg]
  have hpos : 2 * Real.cosh h ≠ 0 := (mul_pos zero_lt_two (Real.cosh_pos h)).ne'
  rw [← add_div, div_eq_one_iff_eq hpos, Real.cosh_eq]
  ring

/-- Cross-entropy loss `ℓ_{CE}(h, y) = -log M(y h)` associated with classifier `M`. -/
noncomputable def crossEntropyLoss (M : ℝ → ℝ) (h : ℝ) (y : Bool) : ℝ :=
  -Real.log (M (labelSign y * h))

lemma crossEntropyLoss_def (M : ℝ → ℝ) (h : ℝ) (y : Bool) :
    crossEntropyLoss M h y = -Real.log (M (labelSign y * h)) := by rfl

/-- Symmetry `ℓ(-h, -y) = ℓ(h, y)` of a binary classification loss. -/
def IsSymmetricLoss (ℓ : ℝ → Bool → ℝ) : Prop :=
  ∀ h y, ℓ (-h) (!y) = ℓ h y

lemma isSymmetricLoss_iff (ℓ : ℝ → Bool → ℝ) :
    IsSymmetricLoss ℓ ↔ ∀ h y, ℓ (-h) (!y) = ℓ h y := Iff.rfl

lemma isSymmetricLoss_crossEntropy (M : ℝ → ℝ) :
    IsSymmetricLoss (crossEntropyLoss M) := by
  intro h y
  simp [crossEntropyLoss_def]

/-- Single-argument shorthand `ℓ(h) := ℓ(h, +1)` for a symmetric loss. -/
noncomputable def singleArgLoss (ℓ : ℝ → Bool → ℝ) (h : ℝ) : ℝ :=
  ℓ h true

lemma singleArgLoss_def (ℓ : ℝ → Bool → ℝ) (h : ℝ) :
    singleArgLoss ℓ h = ℓ h true := by rfl

lemma IsSymmetricLoss.eq_singleArgLoss {ℓ : ℝ → Bool → ℝ} (hℓ : IsSymmetricLoss ℓ)
    (h : ℝ) (y : Bool) :
    ℓ h y = singleArgLoss ℓ (labelSign y * h) := by
  cases y
  · simp only [labelSign_false, neg_one_mul, singleArgLoss_def]
    exact (hℓ h false).symm
  · simp [singleArgLoss_def]

/-- Zero-one loss with perceptron `ℓ_{01pe}(h, y) = (1 - sgn(y h)) / 2`. -/
noncomputable def zeroOnePerceptronLoss (h : ℝ) (y : Bool) : ℝ :=
  (1 - Real.sign (labelSign y * h)) / 2

lemma zeroOnePerceptronLoss_def (h : ℝ) (y : Bool) :
    zeroOnePerceptronLoss h y = (1 - Real.sign (labelSign y * h)) / 2 := by rfl

lemma isSymmetricLoss_zeroOnePerceptron : IsSymmetricLoss zeroOnePerceptronLoss := by
  intro h y
  simp [zeroOnePerceptronLoss_def]

lemma zeroOnePerceptronLoss_nonneg (h : ℝ) (y : Bool) :
    0 ≤ zeroOnePerceptronLoss h y := by
  rw [zeroOnePerceptronLoss_def]
  have hs : Real.sign (labelSign y * h) ≤ 1 := by
    rcases Real.sign_apply_eq (labelSign y * h) with h1 | h1 | h1 <;> linarith
  linarith

/-- Logistic cross-entropy loss `ℓ_{CElo}(h, y) = -h y + log(2 cosh(h))`. -/
noncomputable def crossEntropyLogisticLoss (h : ℝ) (y : Bool) : ℝ :=
  -h * labelSign y + Real.log (2 * Real.cosh h)

lemma crossEntropyLogisticLoss_def (h : ℝ) (y : Bool) :
    crossEntropyLogisticLoss h y = -h * labelSign y + Real.log (2 * Real.cosh h) := by rfl

lemma crossEntropyLoss_logistic_eq (h : ℝ) (y : Bool) :
    crossEntropyLoss logisticClassifier h y = crossEntropyLogisticLoss h y := by
  rw [crossEntropyLoss_def, logisticClassifier_def, crossEntropyLogisticLoss_def]
  have hcosh : 0 < 2 * Real.cosh (labelSign y * h) := mul_pos zero_lt_two (Real.cosh_pos _)
  rw [Real.log_div (Real.exp_pos _).ne' hcosh.ne', Real.log_exp]
  have hcosh_eq : Real.cosh (labelSign y * h) = Real.cosh h := by
    cases y <;> simp [labelSign]
  rw [hcosh_eq]
  ring

lemma isSymmetricLoss_crossEntropyLogistic :
    IsSymmetricLoss crossEntropyLogisticLoss := by
  intro h y
  simp only [crossEntropyLogisticLoss_def, labelSign_not, Real.cosh_neg]
  ring

lemma crossEntropyLogisticLoss_pos (h : ℝ) (y : Bool) :
    0 < crossEntropyLogisticLoss h y := by
  rw [← crossEntropyLoss_logistic_eq, crossEntropyLoss_def, neg_pos]
  exact Real.log_neg (logisticClassifier_pos _) (logisticClassifier_lt_one _)

lemma contDiff_singleArg_crossEntropyLogistic :
    ContDiff ℝ (⊤ : ℕ∞) (singleArgLoss crossEntropyLogisticLoss) := by
  have hfn : singleArgLoss crossEntropyLogisticLoss =
      fun h : ℝ ↦ -h + Real.log (2 * Real.cosh h) := by
    ext h; simp [singleArgLoss_def, crossEntropyLogisticLoss_def]
  rw [hfn]
  refine ContDiff.add contDiff_id.neg ?_
  refine ContDiff.log (contDiff_const.mul Real.contDiff_cosh) fun x ↦ ?_
  exact (mul_pos zero_lt_two (Real.cosh_pos x)).ne'

lemma deriv_singleArg_crossEntropyLogistic (h : ℝ) :
    deriv (singleArgLoss crossEntropyLogisticLoss) h = -(1 - Real.tanh h) := by
  have hfn : singleArgLoss crossEntropyLogisticLoss =
      fun x : ℝ ↦ -x + Real.log (2 * Real.cosh x) := by
    ext x; simp [singleArgLoss_def, crossEntropyLogisticLoss_def]
  rw [hfn]
  have hd1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) h := (hasDerivAt_id h).neg
  have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.cosh x) (2 * Real.sinh h) h :=
    (Real.hasDerivAt_cosh h).const_mul 2
  have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log (2 * Real.cosh x))
      ((2 * Real.sinh h) / (2 * Real.cosh h)) h :=
    hd2.log (mul_pos zero_lt_two (Real.cosh_pos h)).ne'
  rw [(hd1.fun_add hd3).deriv, mul_div_mul_left _ _ two_ne_zero, ← Real.tanh_eq_sinh_div_cosh]
  ring

lemma deriv_neg_deriv_singleArg_crossEntropyLogistic (h : ℝ) :
    deriv (fun x : ℝ ↦ -deriv (singleArgLoss crossEntropyLogisticLoss) x) h =
      -(Real.cosh h ^ 2)⁻¹ := by
  have hfn : (fun x : ℝ ↦ -deriv (singleArgLoss crossEntropyLogisticLoss) x) =
      fun x : ℝ ↦ 1 - Real.sinh x / Real.cosh x := by
    ext x
    rw [deriv_singleArg_crossEntropyLogistic, Real.tanh_eq_sinh_div_cosh]
    ring
  rw [hfn]
  have hd : HasDerivAt (fun x : ℝ ↦ Real.sinh x / Real.cosh x)
      ((Real.cosh h * Real.cosh h - Real.sinh h * Real.sinh h) / Real.cosh h ^ 2) h :=
    (Real.hasDerivAt_sinh h).div (Real.hasDerivAt_cosh h) (Real.cosh_pos h).ne'
  have hsub := (hasDerivAt_const h (1 : ℝ)).fun_sub hd
  rw [hsub.deriv]
  have hid : Real.cosh h ^ 2 - Real.sinh h ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq h
  have heq : Real.cosh h * Real.cosh h - Real.sinh h * Real.sinh h = 1 := by
    linear_combination hid
  rw [heq]
  ring

/-- Smoothed zero-one loss `ℓ_{01,γ}(h) = (1 - tanh(γ h)) / 2` from Eq. (36). -/
noncomputable def smoothedZeroOneLoss (γ h : ℝ) : ℝ :=
  (1 - Real.tanh (γ * h)) / 2

lemma smoothedZeroOneLoss_def (γ h : ℝ) :
    smoothedZeroOneLoss γ h = (1 - Real.tanh (γ * h)) / 2 := by rfl

/-- Linear feature `f(x) = w^T x / √N`. -/
noncomputable def linearFeature {N : ℕ} (w x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪w, x⟫_ℝ / Real.sqrt N

lemma linearFeature_def {N : ℕ} (w x : EuclideanSpace ℝ (Fin N)) :
    linearFeature w x = ⟪w, x⟫_ℝ / Real.sqrt N := by rfl

/-- Class-wise reweighted empirical loss `H(w | D^M; b, s)` from Eq. (8). -/
noncomputable def reweightedEmpiricalLoss {N M : ℕ} (ℓ : ℝ → Bool → ℝ)
    (b s : ℝ) (w : EuclideanSpace ℝ (Fin N))
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) : ℝ :=
  ∑ μ : Fin M, reweightFactor s (D μ).2 *
    ℓ (linearFeature w (D μ).1 + b) (D μ).2

lemma reweightedEmpiricalLoss_def {N M : ℕ} (ℓ : ℝ → Bool → ℝ)
    (b s : ℝ) (w : EuclideanSpace ℝ (Fin N))
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    reweightedEmpiricalLoss ℓ b s w D =
      ∑ μ : Fin M, reweightFactor s (D μ).2 *
        ℓ (linearFeature w (D μ).1 + b) (D μ).2 := by rfl

/-- Overlap `m = w^T w_0 / N` between estimator `w` and true direction `w_0`. -/
noncomputable def featureOverlap {N : ℕ} (w w₀ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪w, w₀⟫_ℝ / N

lemma featureOverlap_def {N : ℕ} (w w₀ : EuclideanSpace ℝ (Fin N)) :
    featureOverlap w w₀ = ⟪w, w₀⟫_ℝ / N := by rfl

/-! ### Section 2.3: Spherical trace, Boltzmann distribution, and free energy -/

private lemma coe_sqrt_smul_mem_sphere {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    Real.sqrt N • (u : EuclideanSpace ℝ (Fin N)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N) := by
  simp only [Metric.mem_sphere, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hu : ‖(u : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
  rw [hu, mul_one]

/-- Scaling map from the unit sphere to the sphere of radius `√N`. -/
noncomputable def scaleUnitSphere (N : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N) :=
  ⟨Real.sqrt N • (u : EuclideanSpace ℝ (Fin N)), coe_sqrt_smul_mem_sphere u⟩

@[simp]
lemma coe_scaleUnitSphere {N : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    (scaleUnitSphere N u : EuclideanSpace ℝ (Fin N)) =
      Real.sqrt N • (u : EuclideanSpace ℝ (Fin N)) := by rfl

lemma measurable_scaleUnitSphere (N : ℕ) :
    Measurable (scaleUnitSphere N) := by
  have h1 : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      (u : EuclideanSpace ℝ (Fin N))) := continuous_subtype_val
  have h2 : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      Real.sqrt N • (u : EuclideanSpace ℝ (Fin N))) := h1.const_smul (Real.sqrt N)
  have h3 : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      (⟨Real.sqrt N • (u : EuclideanSpace ℝ (Fin N)),
        coe_sqrt_smul_mem_sphere u⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N))) :=
    h2.subtype_mk _
  unfold scaleUnitSphere
  exact h3.measurable

/-- Total coarea mass `C_N = ∫_{ℝ^N} δ(N - ‖w‖²) dw = π^(N/2) N^(N/2 - 1) / Γ(N/2)` of the
Dirac-shell measure on `{w ∈ ℝ^N : ‖w‖² = N}` (Eqs. 11–12). -/
noncomputable def sphereShellVolume (N : ℕ) : ℝ :=
  Real.pi ^ ((N : ℝ) / 2) * (N : ℝ) ^ ((N : ℝ) / 2 - 1) / Real.Gamma ((N : ℝ) / 2)

lemma sphereShellVolume_def (N : ℕ) :
    sphereShellVolume N =
      Real.pi ^ ((N : ℝ) / 2) * (N : ℝ) ^ ((N : ℝ) / 2 - 1) / Real.Gamma ((N : ℝ) / 2) := by rfl

lemma sphereShellVolume_pos (N : ℕ) [NeZero N] : 0 < sphereShellVolume N := by
  rw [sphereShellVolume_def]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hhalf : (0 : ℝ) < (N : ℝ) / 2 := half_pos hN
  exact div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos hN _))
    (Real.Gamma_pos_of_pos hhalf)

/-- Unnormalized Dirac-shell trace measure `Tr_w = ∫ dw δ(N - ‖w‖²)` on the sphere
`{w ∈ ℝ^N : ‖w‖ = √N}` (Eqs. 11–12), with total mass `sphereShellVolume N`. -/
noncomputable def sphereTrace (N : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N)) :=
  ENNReal.ofReal (sphereShellVolume N) •
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).map
      (scaleUnitSphere N)

lemma sphereTrace_def (N : ℕ) :
    sphereTrace N = ENNReal.ofReal (sphereShellVolume N) •
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).map
        (scaleUnitSphere N) := by rfl

scoped instance instIsFiniteMeasureSphereTrace (N : ℕ) : IsFiniteMeasure (sphereTrace N) := by
  refine ⟨?_⟩
  rw [sphereTrace_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_scaleUnitSphere N) MeasurableSet.univ, Set.preimage_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma sphereTrace_univ (N : ℕ) [NeZero N] :
    sphereTrace N Set.univ = ENNReal.ofReal (sphereShellVolume N) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1, ?_⟩⟩
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) ⟨0, NeZero.pos N⟩
    simp at h0
  rw [sphereTrace_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_scaleUnitSphere N) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, mul_one]

lemma sphereTrace_real_univ (N : ℕ) [NeZero N] :
    (sphereTrace N).real Set.univ = sphereShellVolume N := by
  rw [Measure.real, sphereTrace_univ, ENNReal.toReal_ofReal (sphereShellVolume_pos N).le]

scoped instance instNeZeroSphereTrace (N : ℕ) [NeZero N] : NeZero (sphereTrace N) := by
  refine ⟨fun h ↦ ?_⟩
  have huniv := sphereTrace_univ N
  rw [h, FunLike.coe_zero, Pi.zero_apply] at huniv
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (sphereShellVolume N) :=
    ENNReal.ofReal_pos.mpr (sphereShellVolume_pos N)
  exact hpos.ne huniv

/-- Partition function `Z(D^M; b, s) = ∫ exp(-β H(w | D^M; b, s)) dTr_w` (Eq. 11),
reusing `MeasureTheory.gibbsPartition`. -/
noncomputable def partitionFunction {N M : ℕ} (ℓ : ℝ → Bool → ℝ)
    (β b s : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) : ℝ :=
  MeasureTheory.gibbsPartition (sphereTrace N) β
    (fun w ↦ reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D)

lemma partitionFunction_def {N M : ℕ} (ℓ : ℝ → Bool → ℝ)
    (β b s : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    partitionFunction ℓ β b s D =
      ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N),
        Real.exp (-β * reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D)
          ∂sphereTrace N := by
  rw [partitionFunction, MeasureTheory.gibbsPartition_def]
  simp_rw [neg_mul]

/-- Boltzmann distribution `P_β(w | D^M; b, s)` on `{‖w‖ = √N}` (Eq. 10),
reusing `MeasureTheory.gibbsMeasure`. -/
noncomputable def boltzmannMeasure {N M : ℕ} (ℓ : ℝ → Bool → ℝ)
    (β b s : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N)) :=
  MeasureTheory.gibbsMeasure (sphereTrace N) β
    (fun w ↦ reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D)

lemma boltzmannMeasure_def {N M : ℕ} (ℓ : ℝ → Bool → ℝ)
    (β b s : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    boltzmannMeasure ℓ β b s D =
      MeasureTheory.gibbsMeasure (sphereTrace N) β
        (fun w ↦ reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D) := by rfl

lemma boltzmannMeasure_apply {N M : ℕ} (ℓ : ℝ → Bool → ℝ) (β b s : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool)
    (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N))) :
    boltzmannMeasure ℓ β b s D A =
      ∫⁻ w in A, ENNReal.ofReal
        (Real.exp (-β * reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D) /
          partitionFunction ℓ β b s D) ∂sphereTrace N := by
  rw [boltzmannMeasure, MeasureTheory.gibbsMeasure_apply, partitionFunction]
  simp_rw [neg_mul]

lemma continuous_linearFeature {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    Continuous fun w : EuclideanSpace ℝ (Fin N) ↦ linearFeature w x := by
  have heq : (fun w ↦ linearFeature w x) = fun w ↦ ⟪w, x⟫_ℝ / Real.sqrt N :=
    funext fun w ↦ linearFeature_def w x
  rw [heq]
  exact (continuous_id.inner continuous_const).div_const _

lemma continuous_reweightedEmpiricalLoss {N M : ℕ} {ℓ : ℝ → Bool → ℝ}
    (hℓ : ∀ y, Continuous fun h ↦ ℓ h y) (b s : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    Continuous fun w : EuclideanSpace ℝ (Fin N) ↦ reweightedEmpiricalLoss ℓ b s w D := by
  have heq : (fun w ↦ reweightedEmpiricalLoss ℓ b s w D) =
      fun w ↦ ∑ μ : Fin M, reweightFactor s (D μ).2 *
        ℓ (linearFeature w (D μ).1 + b) (D μ).2 :=
    funext fun w ↦ reweightedEmpiricalLoss_def ℓ b s w D
  rw [heq]
  simp_rw [linearFeature_def]
  have hℓc : ∀ y, Continuous (fun h : ℝ ↦ ℓ h y) := hℓ
  fun_prop

lemma integrable_exp_reweightedEmpiricalLoss_of_continuous {N M : ℕ} {ℓ : ℝ → Bool → ℝ}
    (hℓ : ∀ y, Continuous fun h ↦ ℓ h y) (β b s : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    Integrable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N) ↦
      Real.exp (-β * reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D))
      (sphereTrace N) := by
  have hcont : Continuous
      (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N) ↦
        Real.exp (-β * reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D)) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_reweightedEmpiricalLoss hℓ b s D).comp
        continuous_subtype_val))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma partitionFunction_pos_of_continuous {N M : ℕ} [NeZero N] {ℓ : ℝ → Bool → ℝ}
    (hℓ : ∀ y, Continuous fun h ↦ ℓ h y) (β b s : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    0 < partitionFunction ℓ β b s D :=
  MeasureTheory.gibbsPartition_pos <| by
    simpa only [neg_mul] using integrable_exp_reweightedEmpiricalLoss_of_continuous hℓ β b s D

lemma isProbabilityMeasure_boltzmannMeasure_of_continuous {N M : ℕ} [NeZero N]
    {ℓ : ℝ → Bool → ℝ} (hℓ : ∀ y, Continuous fun h ↦ ℓ h y) (β b s : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    IsProbabilityMeasure (boltzmannMeasure ℓ β b s D) :=
  MeasureTheory.isProbabilityMeasure_gibbsMeasure <| by
    simpa only [neg_mul] using integrable_exp_reweightedEmpiricalLoss_of_continuous hℓ β b s D

/-- Finite-size free energy `φ = -(β N)^{-1} log Z` (Section 2.3),
reusing `MeasureTheory.helmholtzFreeEnergy`. -/
noncomputable def freeEnergy {N M : ℕ} (ℓ : ℝ → Bool → ℝ)
    (β b s : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) : ℝ :=
  MeasureTheory.helmholtzFreeEnergy (sphereTrace N) β
    (fun w ↦ reweightedEmpiricalLoss ℓ b s (w : EuclideanSpace ℝ (Fin N)) D) / N

lemma freeEnergy_def {N M : ℕ} (ℓ : ℝ → Bool → ℝ)
    (β b s : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    freeEnergy ℓ β b s D =
      -(β * N)⁻¹ * Real.log (partitionFunction ℓ β b s D) := by
  rw [freeEnergy, partitionFunction, MeasureTheory.helmholtzFreeEnergy_def,
    MeasureTheory.logPartition_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, neg_mul]
  ring

/-! ### Section 3.2: Replica quantities, RS free energy, and Equations of State -/

/-- Replicated single-sample factor `L` from Eq. (17). -/
noncomputable def singleSampleL {N : ℕ} (ℓ : ℝ → Bool → ℝ) (β b s r σPos σNeg : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) {n : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ y : Bool, classPriorProb r y *
    ∫ x : EuclideanSpace ℝ (Fin N),
      Real.exp (-β * reweightFactor s y * ∑ a : Fin n, ℓ (linearFeature (w a) x + b) y)
        ∂gccmConditionalSampleMeasure w₀ (classStd σPos σNeg y) y

lemma singleSampleL_def {N : ℕ} (ℓ : ℝ → Bool → ℝ) (β b s r σPos σNeg : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) {n : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin N)) :
    singleSampleL ℓ β b s r σPos σNeg w₀ w =
      ∑ y : Bool, classPriorProb r y *
        ∫ x : EuclideanSpace ℝ (Fin N),
          Real.exp (-β * reweightFactor s y * ∑ a : Fin n, ℓ (linearFeature (w a) x + b) y)
            ∂gccmConditionalSampleMeasure w₀ (classStd σPos σNeg y) y := by rfl

/-- Effective field `h(t, z, Q, q, m, σ, b) = σ (√(Q - q) t + √q z) + m + b` (Eq. 24). -/
noncomputable def rsField (t z Q q m σ b : ℝ) : ℝ :=
  σ * (Real.sqrt (Q - q) * t + Real.sqrt q * z) + m + b

lemma rsField_def (t z Q q m σ b : ℝ) :
    rsField t z Q q m σ b =
      σ * (Real.sqrt (Q - q) * t + Real.sqrt q * z) + m + b := by rfl

/-- Replica-symmetric single-sample integral `L(Q, q, m)` from Eq. (23). -/
noncomputable def rsReplicaL (ℓ : ℝ → ℝ) (β b s r σPos σNeg Q q m : ℝ) (n : ℕ) : ℝ :=
  ∑ y : Bool, classPriorProb r y *
    ∫ z : ℝ,
      (∫ t : ℝ, Real.exp (-β * reweightFactor s y *
          ℓ (rsField t z Q q m (classStd σPos σNeg y) (labelSign y * b)))
        ∂gaussianReal 0 1) ^ n
      ∂gaussianReal 0 1

lemma rsReplicaL_def (ℓ : ℝ → ℝ) (β b s r σPos σNeg Q q m : ℝ) (n : ℕ) :
    rsReplicaL ℓ β b s r σPos σNeg Q q m n =
      ∑ y : Bool, classPriorProb r y *
        ∫ z : ℝ,
          (∫ t : ℝ, Real.exp (-β * reweightFactor s y *
              ℓ (rsField t z Q q m (classStd σPos σNeg y) (labelSign y * b)))
            ∂gaussianReal 0 1) ^ n
          ∂gaussianReal 0 1 := by rfl

/-- RS finite-temperature free energy functional `φ_{RS}` from Eq. (28). -/
noncomputable def rsFreeEnergyFunctional (ℓ : ℝ → ℝ)
    (β α b s r σPos σNeg Qhat qhat mhat q m : ℝ) : ℝ :=
  -β⁻¹ * (Qhat / 2 + qhat * q / 2 - mhat * m + Real.log (2 * Real.pi) / 2 -
    Real.log (Qhat + qhat) / 2 + (mhat ^ 2 + qhat) / (2 * (Qhat + qhat)) +
    α * ∑ y : Bool, classPriorProb r y *
      ∫ z : ℝ, Real.log
        (∫ t : ℝ, Real.exp (-β * reweightFactor s y *
            ℓ (rsField t z 1 q m (classStd σPos σNeg y) (labelSign y * b)))
          ∂gaussianReal 0 1)
        ∂gaussianReal 0 1)

lemma rsFreeEnergyFunctional_def (ℓ : ℝ → ℝ)
    (β α b s r σPos σNeg Qhat qhat mhat q m : ℝ) :
    rsFreeEnergyFunctional ℓ β α b s r σPos σNeg Qhat qhat mhat q m =
      -β⁻¹ * (Qhat / 2 + qhat * q / 2 - mhat * m + Real.log (2 * Real.pi) / 2 -
        Real.log (Qhat + qhat) / 2 + (mhat ^ 2 + qhat) / (2 * (Qhat + qhat)) +
        α * ∑ y : Bool, classPriorProb r y *
          ∫ z : ℝ, Real.log
            (∫ t : ℝ, Real.exp (-β * reweightFactor s y *
                ℓ (rsField t z 1 q m (classStd σPos σNeg y) (labelSign y * b)))
              ∂gaussianReal 0 1)
            ∂gaussianReal 0 1) := by rfl

/-- Zero-temperature saddle function `G(v, h, s) = -v^2 / 2 - s ℓ(h)` from Eq. (31). -/
noncomputable def saddleG (ℓ : ℝ → ℝ) (s v h : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * v ^ 2 - s * ℓ h

lemma saddleG_def (ℓ : ℝ → ℝ) (s v h : ℝ) :
    saddleG ℓ s v h = -(1 / 2 : ℝ) * v ^ 2 - s * ℓ h := by rfl

/-- Zero-temperature local field `h_y(v, z) = σ_y (√χ v + z) + m + y b` from Eq. (33). -/
noncomputable def rsZeroTempField (σ χ v z m b : ℝ) : ℝ :=
  σ * (Real.sqrt χ * v + z) + m + b

lemma rsZeroTempField_def (σ χ v z m b : ℝ) :
    rsZeroTempField σ χ v z m b = σ * (Real.sqrt χ * v + z) + m + b := by rfl

/-- Supremum `sup_v G(v, σ (√χ v + z) + m + b, s)` in the `β → ∞` limit of Eq. (32). -/
noncomputable def rsZeroTempSupG (ℓ : ℝ → ℝ) (s σ χ z m b : ℝ) : ℝ :=
  ⨆ v : ℝ, saddleG ℓ s v (rsZeroTempField σ χ v z m b)

lemma rsZeroTempSupG_def (ℓ : ℝ → ℝ) (s σ χ z m b : ℝ) :
    rsZeroTempSupG ℓ s σ χ z m b =
      ⨆ v : ℝ, saddleG ℓ s v (rsZeroTempField σ χ v z m b) := by rfl

/-- RS zero-temperature energy functional `u_{RS}` from Eq. (30). -/
noncomputable def rsZeroTempFunctional (ℓ : ℝ → ℝ)
    (α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ) : ℝ :=
  -Qtilde / 2 + chitilde * χ / 2 + mtilde * m - (mtilde ^ 2 + chitilde) / (2 * Qtilde) -
    α * ∑ y : Bool, classPriorProb r y *
      ∫ z : ℝ, rsZeroTempSupG ℓ (reweightFactor s y) (classStd σPos σNeg y)
        χ z m (labelSign y * b) ∂gaussianReal 0 1

lemma rsZeroTempFunctional_def (ℓ : ℝ → ℝ)
    (α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ) :
    rsZeroTempFunctional ℓ α b s r σPos σNeg Qtilde chitilde mtilde χ m =
      -Qtilde / 2 + chitilde * χ / 2 + mtilde * m - (mtilde ^ 2 + chitilde) / (2 * Qtilde) -
        α * ∑ y : Bool, classPriorProb r y *
          ∫ z : ℝ, rsZeroTempSupG ℓ (reweightFactor s y) (classStd σPos σNeg y)
            χ z m (labelSign y * b) ∂gaussianReal 0 1 := by rfl

/-- Zero-temperature Equations of State (EOS), Eqs. (34a)–(34d), (35), and repaired (34e). -/
structure IsEOSSolution (ℓ : ℝ → ℝ) (α b s r σPos σNeg Qtilde chitilde mtilde χ m : ℝ)
    (v : Bool → ℝ → ℝ) : Prop where
  /-- Positivity `Qtilde > 0`. -/
  Qtilde_pos : 0 < Qtilde
  /-- Positivity `χ > 0`. -/
  chi_pos : 0 < χ
  /-- Eq. (34a): `Qtilde^2 = mtilde^2 + chitilde`. -/
  Qtilde_sq : Qtilde ^ 2 = mtilde ^ 2 + chitilde
  /-- Eq. (34b): `m = mtilde / Qtilde`. -/
  m_eq : m = mtilde / Qtilde
  /-- Eq. (34c): `χ = 1 / Qtilde`. -/
  chi_eq : χ = Qtilde⁻¹
  /-- Eq. (35): `v_y = s_y σ_y √χ g(h_y)` with `g = -ℓ'`. -/
  saddle_v : ∀ y z,
    v y z = reweightFactor s y * classStd σPos σNeg y * Real.sqrt χ *
      (-(deriv ℓ (rsZeroTempField (classStd σPos σNeg y) χ (v y z) z m (labelSign y * b))))
  /-- Eq. (34d): `mtilde = (α / √χ) ∑_y (r_y / σ_y) ∫ Dz v_y`. -/
  mtilde_eq :
    mtilde = α / Real.sqrt χ *
      ∑ y : Bool, classPriorProb r y / classStd σPos σNeg y *
        ∫ z : ℝ, v y z ∂gaussianReal 0 1
  /-- Repaired Eq. (34e): `chitilde = (α / χ) ∑_y r_y ∫ Dz v_y^2`. -/
  chitilde_eq :
    chitilde = α / χ *
      ∑ y : Bool, classPriorProb r y *
        ∫ z : ℝ, (v y z) ^ 2 ∂gaussianReal 0 1

/-- Literal printed Eq. (34e) (with `σ_y^2` instead of `χ⁻¹`), recorded for comparison and
disproof in `ZeroTempAndEOS.lean`. -/
def IsPrintedEq34e (r σPos σNeg chitilde α : ℝ) (v : Bool → ℝ → ℝ) : Prop :=
  chitilde = α * ∑ y : Bool, classPriorProb r y * classStd σPos σNeg y ^ 2 *
    ∫ z : ℝ, (v y z) ^ 2 ∂gaussianReal 0 1

lemma isPrintedEq34e_iff (r σPos σNeg chitilde α : ℝ) (v : Bool → ℝ → ℝ) :
    IsPrintedEq34e r σPos σNeg chitilde α v ↔
      chitilde = α * ∑ y : Bool, classPriorProb r y * classStd σPos σNeg y ^ 2 *
        ∫ z : ℝ, (v y z) ^ 2 ∂gaussianReal 0 1 := Iff.rfl

end Papers.arxiv_2409_05598
