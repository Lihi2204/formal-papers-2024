module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhan Zhang, Meiyu Zhong, Ravi Tandon,
   Marwan Krunz, "Filtered Randomized Smoothing: A New Defense for Robust Modulation
   Classification", arXiv:2410.06339, https://arxiv.org/abs/2410.06339v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density


/-!
# Core Definitions for Filtered Randomized Smoothing

This module defines the core mathematical objects of Zhang, Zhong, Tandon, and Krunz
(`arXiv:2410.06339v1`, Sections II and IV):

- `IQWindow W`: Euclidean space `ℝ^(2 × W)` representing a window of `W` in-phase/quadrature
  (I/Q) samples;
- `signalEnergy` and `signalToPerturbationRatio`: signal energy and Signal-to-Perturbation Ratio
  (`SPR = E(x) / E(δ)`);
- `advTrainingLoss`: adversarial training objective from Equation (1);
- `IsCertifiedRobust`, `IsCertifiedRobustAt`, `IsDetCertifiedRobust`, and
  `IsStrictDetCertifiedRobust`: `(ε, α)` certified robustness from Definition 1 and pointwise
  deterministic specializations;
- `isotropicGaussian`, `classSmoothingProb`, and `smoothedClassifier`: randomized smoothing base
  classifier from Equation (2);
- `preFilteredClassifier`, `postFilteredBaseClassifier`, and `postFilteredSmoothedClassifier`:
  the pre-smoothing and post-smoothing filtered randomized smoothing architectures;
- `stdGaussianCDF`, `stdGaussianCDFInv`, and `stdGaussianCDFInvEReal`: the standard normal CDF `Φ`
  and its quantile inverse `Φ⁻¹` on `(0, 1)` and `[0, 1]`.
-/

namespace Papers.arxiv_2410_06339

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Topology

public section

/-! ### Signal Space, Energy, and Adversarial Training Objective -/

/-- A window of `W` in-phase/quadrature (I/Q) samples in `ℝ^(2 × W)` equipped with the standard
Euclidean `ℓ₂` norm (Section II). -/
abbrev IQWindow (W : ℕ) := EuclideanSpace ℝ (Fin 2 × Fin W)

/-- Squared `ℓ₂` energy `E(x) = ‖x‖₂²` of a signal vector `x` (Section II). -/
@[expose] noncomputable def signalEnergy {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ :=
  ‖x‖ ^ 2

@[simp]
lemma signalEnergy_apply {E : Type*} [NormedAddCommGroup E] (x : E) :
    signalEnergy x = ‖x‖ ^ 2 := rfl

lemma signalEnergy_nonneg {E : Type*} [NormedAddCommGroup E] (x : E) :
    0 ≤ signalEnergy x :=
  sq_nonneg ‖x‖

lemma signalEnergy_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (x : E) :
    signalEnergy x = 0 ↔ x = 0 := by
  simp [signalEnergy]

/-- Signal-to-Perturbation Ratio `SPR(x, δ) = E(x) / E(δ)` (Section II). -/
@[expose] noncomputable def signalToPerturbationRatio {E : Type*} [NormedAddCommGroup E]
    (x δ : E) : ℝ :=
  signalEnergy x / signalEnergy δ

@[simp]
lemma signalToPerturbationRatio_apply {E : Type*} [NormedAddCommGroup E] (x δ : E) :
    signalToPerturbationRatio x δ = signalEnergy x / signalEnergy δ := rfl

lemma signalToPerturbationRatio_nonneg {E : Type*} [NormedAddCommGroup E] (x δ : E) :
    0 ≤ signalToPerturbationRatio x δ :=
  div_nonneg (signalEnergy_nonneg x) (signalEnergy_nonneg δ)

lemma signalToPerturbationRatio_ge_of_norm_le {E : Type*} [NormedAddCommGroup E]
    (x δ : E) {ε : ℝ} (hδ : 0 < ‖δ‖) (hε : ‖δ‖ ≤ ε) :
    signalEnergy x / ε ^ 2 ≤ signalToPerturbationRatio x δ := by
  rw [signalToPerturbationRatio_apply, signalEnergy_apply]
  exact div_le_div_of_nonneg_left (signalEnergy_nonneg x) (sq_pos_of_pos hδ)
    (sq_le_sq.mpr (by rwa [abs_of_pos hδ, abs_of_pos (lt_of_lt_of_le hδ hε)]))

/-- Adversarial training loss `L̃(x, y; θ) = γ L(x, y; θ) + (1 - γ) L(x_adv, y; θ)`
(Section II, Equation (1)). -/
@[expose] def advTrainingLoss {X Y Θ : Type*} (L : X → Y → Θ → ℝ) (γ : ℝ)
    (x x_adv : X) (y : Y) (θ : Θ) : ℝ :=
  γ * L x y θ + (1 - γ) * L x_adv y θ

@[simp]
lemma advTrainingLoss_apply {X Y Θ : Type*} (L : X → Y → Θ → ℝ) (γ : ℝ)
    (x x_adv : X) (y : Y) (θ : Θ) :
    advTrainingLoss L γ x x_adv y θ = γ * L x y θ + (1 - γ) * L x_adv y θ := rfl

lemma advTrainingLoss_half {X Y Θ : Type*} (L : X → Y → Θ → ℝ)
    (x x_adv : X) (y : Y) (θ : Θ) :
    advTrainingLoss L (1 / 2) x x_adv y θ = (L x y θ + L x_adv y θ) / 2 := by
  simp only [advTrainingLoss_apply]
  ring

lemma advTrainingLoss_nonneg {X Y Θ : Type*} {L : X → Y → Θ → ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {x x_adv : X} {y : Y} {θ : Θ}
    (h1 : 0 ≤ L x y θ) (h2 : 0 ≤ L x_adv y θ) :
    0 ≤ advTrainingLoss L γ x x_adv y θ :=
  add_nonneg (mul_nonneg hγ0 h1) (mul_nonneg (sub_nonneg.mpr hγ1) h2)

/-! ### Certified Robustness (Definition 1) -/

/-- `(ε, α)`-certified robustness of a randomized classifier `f` under probability measure `μ`:
for every input `x` and every perturbation `δ` with `‖δ‖ ≤ ε`, `ℙ(f(x) = f(x + δ)) ≥ 1 - α`
(Definition 1). -/
@[expose] def IsCertifiedRobust {Ω E 𝒴 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SeminormedAddCommGroup E] (f : Ω → E → 𝒴) (ε α : ℝ) : Prop :=
  ∀ x δ : E, ‖δ‖ ≤ ε → 1 - α ≤ μ.real {ω | f ω x = f ω (x + δ)}

lemma isCertifiedRobust_iff_dist {Ω E 𝒴 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SeminormedAddCommGroup E] (f : Ω → E → 𝒴) (ε α : ℝ) :
    IsCertifiedRobust μ f ε α ↔
      ∀ x x' : E, dist x' x ≤ ε → 1 - α ≤ μ.real {ω | f ω x = f ω x'} := by
  constructor
  · intro h x x' hdist
    have hδ : ‖x' - x‖ ≤ ε := by rwa [dist_eq_norm] at hdist
    simpa [add_sub_cancel] using h x (x' - x) hδ
  · intro h x δ hδ
    have hdist : dist (x + δ) x ≤ ε := by simpa [dist_eq_norm] using hδ
    exact h x (x + δ) hdist

/-- Pointwise `(ε, α)`-certified robustness of a randomized classifier `f` at input `x`
under probability measure `μ`: for every perturbation `δ` with `‖δ‖ ≤ ε`,
`ℙ(f(x) = f(x + δ)) ≥ 1 - α`. -/
@[expose] def IsCertifiedRobustAt {Ω E 𝒴 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SeminormedAddCommGroup E] (f : Ω → E → 𝒴) (x : E) (ε α : ℝ) : Prop :=
  ∀ δ : E, ‖δ‖ ≤ ε → 1 - α ≤ μ.real {ω | f ω x = f ω (x + δ)}

lemma isCertifiedRobust_iff_forall_at {Ω E 𝒴 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SeminormedAddCommGroup E] (f : Ω → E → 𝒴) (ε α : ℝ) :
    IsCertifiedRobust μ f ε α ↔ ∀ x : E, IsCertifiedRobustAt μ f x ε α :=
  Iff.rfl

/-- Pointwise deterministic closed-radius certified robustness at `x`:
`g(x) = g(x + δ)` whenever `‖δ‖ ≤ ε`. -/
@[expose] def IsDetCertifiedRobust {E 𝒴 : Type*} [SeminormedAddCommGroup E]
    (g : E → 𝒴) (x : E) (ε : ℝ) : Prop :=
  ∀ δ : E, ‖δ‖ ≤ ε → g x = g (x + δ)

/-- Pointwise deterministic open-radius certified robustness at `x`:
`g(x) = g(x + δ)` whenever `‖δ‖ < R` (as in Theorem 1). -/
@[expose] def IsStrictDetCertifiedRobust {E 𝒴 : Type*} [SeminormedAddCommGroup E]
    (g : E → 𝒴) (x : E) (R : ℝ) : Prop :=
  ∀ δ : E, ‖δ‖ < R → g x = g (x + δ)

lemma IsDetCertifiedRobust.isCertifiedRobustAt {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [SeminormedAddCommGroup E]
    {g : E → 𝒴} {x : E} {ε α : ℝ} (hg : IsDetCertifiedRobust g x ε) (hα : 0 ≤ α) :
    IsCertifiedRobustAt μ (fun _ => g) x ε α := by
  intro δ hδ
  have heq : {ω : Ω | g x = g (x + δ)} = Set.univ := Set.eq_univ_of_forall fun _ => hg δ hδ
  rw [heq]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one]
  linarith

/-! ### Randomized Smoothing and Filtered Classifiers (Section II & Section IV) -/

/-- Centered isotropic Gaussian distribution `𝒩(0, σ² I)` on a finite-dimensional real inner
product space `E`. -/
@[expose] noncomputable def isotropicGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (σ : ℝ) : Measure E :=
  (stdGaussian E).map (fun z => σ • z)

lemma isotropicGaussian_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (σ : ℝ) :
    isotropicGaussian E σ = (stdGaussian E).map (fun z => σ • z) :=
  rfl

scoped instance isProbabilityMeasure_isotropicGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (σ : ℝ) : IsProbabilityMeasure (isotropicGaussian E σ) where
  measure_univ := by
    rw [isotropicGaussian, Measure.map_apply (measurable_const_smul σ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Smoothed class prediction probability `ℙ(f(x + noise) = c)` for class `c ∈ 𝒴`. -/
@[expose] noncomputable def classSmoothingProb {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Add E] (noise : Ω → E) (f : Ω → E → 𝒴)
    (x : E) (c : 𝒴) : ℝ :=
  μ.real {ω | f ω (x + noise ω) = c}

@[simp]
lemma classSmoothingProb_apply {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Add E] (noise : Ω → E) (f : Ω → E → 𝒴)
    (x : E) (c : 𝒴) :
    classSmoothingProb μ noise f x c = μ.real {ω | f ω (x + noise ω) = c} :=
  rfl

lemma classSmoothingProb_nonneg {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Add E] (noise : Ω → E) (f : Ω → E → 𝒴)
    (x : E) (c : 𝒴) :
    0 ≤ classSmoothingProb μ noise f x c :=
  measureReal_nonneg

lemma classSmoothingProb_le_one {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Add E] (noise : Ω → E) (f : Ω → E → 𝒴)
    (x : E) (c : 𝒴) :
    classSmoothingProb μ noise f x c ≤ 1 := by
  calc
    classSmoothingProb μ noise f x c ≤ μ.real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp [Measure.real]

/-- Randomized smoothing classifier `g(x) = argmax_{c ∈ 𝒴} ℙ(f(x + noise) = c)`
(Section II, Equation (2)). -/
@[expose] noncomputable def smoothedClassifier {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Add E] (noise : Ω → E) (f : Ω → E → 𝒴)
    [Fintype 𝒴] [Nonempty 𝒴] (x : E) : 𝒴 :=
  Classical.choose
    (Finset.univ.exists_max_image (fun c => classSmoothingProb μ noise f x c)
      Finset.univ_nonempty)

lemma smoothedClassifier_congr {Ω₁ Ω₂ E 𝒴 : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [Add E] (noise₁ : Ω₁ → E) (noise₂ : Ω₂ → E)
    (f₁ : Ω₁ → E → 𝒴) (f₂ : Ω₂ → E → 𝒴) [Fintype 𝒴] [Nonempty 𝒴] (x : E)
    (h : ∀ c : 𝒴, classSmoothingProb μ₁ noise₁ f₁ x c = classSmoothingProb μ₂ noise₂ f₂ x c) :
    smoothedClassifier μ₁ noise₁ f₁ x = smoothedClassifier μ₂ noise₂ f₂ x := by
  simp only [smoothedClassifier, h]

lemma classSmoothingProb_le_smoothedClassifier {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Add E] (noise : Ω → E) (f : Ω → E → 𝒴)
    [Fintype 𝒴] [Nonempty 𝒴] (x : E) (c : 𝒴) :
    classSmoothingProb μ noise f x c ≤
      classSmoothingProb μ noise f x (smoothedClassifier μ noise f x) :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image (fun c' => classSmoothingProb μ noise f x c')
      Finset.univ_nonempty)).2 c (Finset.mem_univ c)

lemma smoothedClassifier_eq_of_strict_max {Ω E 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Add E] (noise : Ω → E) (f : Ω → E → 𝒴)
    [Fintype 𝒴] [Nonempty 𝒴] {x : E} {cA : 𝒴}
    (hstrict : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb μ noise f x c < classSmoothingProb μ noise f x cA) :
    smoothedClassifier μ noise f x = cA := by
  by_contra hne
  have hlt := hstrict (smoothedClassifier μ noise f x) hne
  have hle := classSmoothingProb_le_smoothedClassifier μ noise f x cA
  linarith

/-- Deterministic-base randomized smoothing classifier under `δ ~ 𝒩(0, σ² I)`. -/
@[expose] noncomputable def detSmoothedClassifier {E 𝒴 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (f : E → 𝒴) [Fintype 𝒴] [Nonempty 𝒴] (σ : ℝ) (x : E) : 𝒴 :=
  smoothedClassifier (isotropicGaussian E σ) id (fun _ => f) x

@[simp]
lemma detSmoothedClassifier_apply {E 𝒴 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (f : E → 𝒴) [Fintype 𝒴] [Nonempty 𝒴] (σ : ℝ) (x : E) :
    detSmoothedClassifier f σ x =
      smoothedClassifier (isotropicGaussian E σ) id (fun _ => f) x :=
  rfl

/-- Pre-smoothing filtered classifier `f_rs ∘ f_filter` (Section IV, Theorem 2). -/
@[expose] def preFilteredClassifier {E F 𝒴 : Type*} (f_filter : E → F) (f_rs : F → 𝒴)
    (x : E) : 𝒴 :=
  f_rs (f_filter x)

@[simp]
lemma preFilteredClassifier_apply {E F 𝒴 : Type*} (f_filter : E → F) (f_rs : F → 𝒴) (x : E) :
    preFilteredClassifier f_filter f_rs x = f_rs (f_filter x) := rfl

/-- Post-filter base classifier `f_base ∘ f_filter` evaluated on noisy inputs `x + ε`
(Section IV, Theorem 1). -/
@[expose] def postFilteredBaseClassifier {Ω E F 𝒴 : Type*} (f_filter : E → F)
    (f_base : Ω → F → 𝒴) (ω : Ω) (z : E) : 𝒴 :=
  f_base ω (f_filter z)

@[simp]
lemma postFilteredBaseClassifier_apply {Ω E F 𝒴 : Type*} (f_filter : E → F)
    (f_base : Ω → F → 𝒴) (ω : Ω) (z : E) :
    postFilteredBaseClassifier f_filter f_base ω z = f_base ω (f_filter z) := rfl

/-- Post-smoothing filtered classifier: randomized smoothing applied to `f_base ∘ f_filter`
(Section IV, Theorem 1). -/
@[expose] noncomputable def postFilteredSmoothedClassifier {Ω E F 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Add E] (noise : Ω → E) (f_filter : E → F) (f_base : Ω → F → 𝒴)
    [Fintype 𝒴] [Nonempty 𝒴] (x : E) : 𝒴 :=
  smoothedClassifier μ noise (postFilteredBaseClassifier f_filter f_base) x

/-! ### Standard Normal CDF `Φ` and Quantile Inverse `Φ⁻¹` -/

/-- Standard normal cumulative distribution function `Φ(t) = ℙ_{Z ~ 𝒩(0, 1)}(Z ≤ t)`. -/
@[expose] noncomputable def stdGaussianCDF (t : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) t

lemma stdGaussianCDF_apply (t : ℝ) :
    stdGaussianCDF t = cdf (gaussianReal 0 1) t :=
  rfl

lemma stdGaussianCDF_pos (t : ℝ) : 0 < stdGaussianCDF t :=
  cdf_gaussianReal_pos 0 one_ne_zero t

lemma stdGaussianCDF_lt_one (t : ℝ) : stdGaussianCDF t < 1 :=
  cdf_gaussianReal_lt_one 0 one_ne_zero t

lemma stdGaussianCDF_mem_Ioo (t : ℝ) : stdGaussianCDF t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨stdGaussianCDF_pos t, stdGaussianCDF_lt_one t⟩

lemma strictMono_stdGaussianCDF : StrictMono stdGaussianCDF :=
  strictMono_cdf_gaussianReal 0 one_ne_zero

lemma continuous_stdGaussianCDF : Continuous stdGaussianCDF :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

lemma stdGaussianCDF_neg (t : ℝ) : stdGaussianCDF (-t) = 1 - stdGaussianCDF t :=
  cdf_gaussianReal_zero_one_neg t

lemma stdGaussianCDF_zero : stdGaussianCDF 0 = 1 / 2 :=
  cdf_gaussianReal_self 0 one_ne_zero

lemma tendsto_stdGaussianCDF_atBot : Tendsto stdGaussianCDF atBot (𝓝 0) :=
  tendsto_cdf_atBot (gaussianReal 0 1)

lemma tendsto_stdGaussianCDF_atTop : Tendsto stdGaussianCDF atTop (𝓝 1) :=
  tendsto_cdf_atTop (gaussianReal 0 1)

lemma surjOn_stdGaussianCDF : Set.SurjOn stdGaussianCDF Set.univ (Set.Ioo (0 : ℝ) 1) := by
  intro p hp
  have h1 : ∀ᶠ a in atBot, stdGaussianCDF a < p :=
    tendsto_stdGaussianCDF_atBot.eventually (gt_mem_nhds hp.1)
  have h2 : ∀ᶠ b in atTop, p < stdGaussianCDF b :=
    tendsto_stdGaussianCDF_atTop.eventually (lt_mem_nhds hp.2)
  obtain ⟨a, ha⟩ := h1.exists
  obtain ⟨b, hb⟩ := h2.exists
  have hab : a ≤ b := strictMono_stdGaussianCDF.le_iff_le.mp (le_of_lt (lt_trans ha hb))
  have hp_mem : p ∈ Set.Icc (stdGaussianCDF a) (stdGaussianCDF b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨t, -, ht⟩ :=
    intermediate_value_Icc hab continuous_stdGaussianCDF.continuousOn hp_mem
  exact ⟨t, Set.mem_univ t, ht⟩

/-- Inverse standard normal cumulative distribution function `Φ⁻¹ : (0, 1) → ℝ`. -/
@[expose] noncomputable def stdGaussianCDFInv (p : ℝ) : ℝ :=
  Function.invFun stdGaussianCDF p

@[simp]
lemma stdGaussianCDF_stdGaussianCDFInv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdGaussianCDF (stdGaussianCDFInv p) = p :=
  Function.invFun_eq (by simpa using surjOn_stdGaussianCDF hp)

@[simp]
lemma stdGaussianCDFInv_stdGaussianCDF (t : ℝ) :
    stdGaussianCDFInv (stdGaussianCDF t) = t :=
  Function.leftInverse_invFun strictMono_stdGaussianCDF.injective t

lemma strictMonoOn_stdGaussianCDFInv : StrictMonoOn stdGaussianCDFInv (Set.Ioo (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  by_contra hle
  push Not at hle
  have hcdf : stdGaussianCDF (stdGaussianCDFInv p₂) ≤ stdGaussianCDF (stdGaussianCDFInv p₁) :=
    strictMono_stdGaussianCDF.monotone hle
  rw [stdGaussianCDF_stdGaussianCDFInv hp₂, stdGaussianCDF_stdGaussianCDFInv hp₁] at hcdf
  linarith

lemma stdGaussianCDFInv_lt_stdGaussianCDFInv_iff {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) :
    stdGaussianCDFInv p₁ < stdGaussianCDFInv p₂ ↔ p₁ < p₂ :=
  ⟨fun h => by
    have := strictMono_stdGaussianCDF h
    rwa [stdGaussianCDF_stdGaussianCDFInv hp₁, stdGaussianCDF_stdGaussianCDFInv hp₂] at this,
   fun h => strictMonoOn_stdGaussianCDFInv hp₁ hp₂ h⟩

lemma stdGaussianCDFInv_le_stdGaussianCDFInv_iff {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Ioo (0 : ℝ) 1) :
    stdGaussianCDFInv p₁ ≤ stdGaussianCDFInv p₂ ↔ p₁ ≤ p₂ := by
  rw [← not_lt, ← not_lt, stdGaussianCDFInv_lt_stdGaussianCDFInv_iff hp₂ hp₁]

lemma stdGaussianCDFInv_one_sub {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdGaussianCDFInv (1 - p) = -stdGaussianCDFInv p := by
  apply strictMono_stdGaussianCDF.injective
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [stdGaussianCDF_stdGaussianCDFInv h1p, stdGaussianCDF_neg, stdGaussianCDF_stdGaussianCDFInv hp]

lemma stdGaussianCDFInv_half : stdGaussianCDFInv (1 / 2) = 0 := by
  rw [← stdGaussianCDF_zero, stdGaussianCDFInv_stdGaussianCDF]

/-- Extended-real inverse standard normal cumulative distribution function
`Φ⁻¹ : [0, 1] → EReal`, sending `0 ↦ -∞`, `1 ↦ +∞`, and `p ∈ (0, 1) ↦ (Φ⁻¹(p) : EReal)`. -/
@[expose] noncomputable def stdGaussianCDFInvEReal (p : ℝ) : EReal :=
  if p ≤ 0 then ⊥ else if 1 ≤ p then ⊤ else (stdGaussianCDFInv p : EReal)

@[simp]
lemma stdGaussianCDFInvEReal_zero : stdGaussianCDFInvEReal 0 = ⊥ := by
  simp [stdGaussianCDFInvEReal]

@[simp]
lemma stdGaussianCDFInvEReal_one : stdGaussianCDFInvEReal 1 = ⊤ := by
  simp [stdGaussianCDFInvEReal]

lemma stdGaussianCDFInvEReal_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdGaussianCDFInvEReal p = (stdGaussianCDFInv p : EReal) := by
  simp [stdGaussianCDFInvEReal, not_le.mpr hp.1, not_le.mpr hp.2]

lemma stdGaussianCDFInvEReal_ne_top {p : ℝ} (hp : p < 1) :
    stdGaussianCDFInvEReal p ≠ ⊤ := by
  by_cases hp0 : p ≤ 0
  · simp [stdGaussianCDFInvEReal, hp0]
  · simp [stdGaussianCDFInvEReal, hp0, not_le.mpr hp]

lemma stdGaussianCDFInvEReal_ne_bot {p : ℝ} (hp : 0 < p) :
    stdGaussianCDFInvEReal p ≠ ⊥ := by
  by_cases hp1 : 1 ≤ p
  · simp [stdGaussianCDFInvEReal, not_le.mpr hp, hp1]
  · simp [stdGaussianCDFInvEReal, not_le.mpr hp, hp1]

lemma stdGaussianCDFInvEReal_one_sub {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    stdGaussianCDFInvEReal (1 - p) = -stdGaussianCDFInvEReal p := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · simp
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · simp
    · have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp1, sub_lt_self 1 hp0⟩
      rw [stdGaussianCDFInvEReal_of_mem_Ioo h1p, stdGaussianCDFInvEReal_of_mem_Ioo ⟨hp0, hp1⟩,
        stdGaussianCDFInv_one_sub ⟨hp0, hp1⟩, EReal.coe_neg]

end

end Papers.arxiv_2410_06339
