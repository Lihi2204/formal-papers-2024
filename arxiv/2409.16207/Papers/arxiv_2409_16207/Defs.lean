module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Density
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import PaperLib.Probability.Distributions.BernsteinMixture
public import PaperLib.Probability.RandomMeasure.GammaProcess
public import PaperLib.Statistics.Bayesian.GibbsPosterior

/-!
# Core Definitions and Model Assumptions for Semiparametric Linear Regression with Time Series

This module defines the shared mathematical objects, likelihoods, nonparametric priors, and model
assumptions of Claudia Kirch, Alexander Meier, Renate Meyer, and Yifu Tang, *"Asymptotic
considerations in a Bayesian linear model with nonparametrically modelled time series innovations"*
(`arXiv:2409.16207v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16207».SpecDom`, `Papers.«arxiv-2409.16207».SpecFun`: compact frequency
  interval `[0, π]` and continuous spectral density space `C([0, π], ℝ)`.
- `Papers.«arxiv-2409.16207».foldToSpecDom`, `Papers.«arxiv-2409.16207».evenExtendSpec`,
  `Papers.«arxiv-2409.16207».specAutocov`, `Papers.«arxiv-2409.16207».trueInnovationCov`,
  `Papers.«arxiv-2409.16207».trueObsLaw`: `2π`-periodic even extension of a spectral density,
  autocovariance sequence `γ₀(h)`, exact Toeplitz innovation covariance `Σ_n(f₀)`, and exact
  Gaussian linear-model observation law `P₀ⁿ`.
- `Papers.«arxiv-2409.16207».whittleFreq`, `Papers.«arxiv-2409.16207».realDFTMatrix`,
  `Papers.«arxiv-2409.16207».freqDesign`, `Papers.«arxiv-2409.16207».freqObs`,
  `Papers.«arxiv-2409.16207».whittleDiag`, `Papers.«arxiv-2409.16207».whittleLinearPDFReal`,
  `Papers.«arxiv-2409.16207».whittleLinearLaw`, `Papers.«arxiv-2409.16207».whittleFreqLaw`:
  Fourier frequencies, real orthogonal discrete Fourier transform matrix `F_n`, diagonal frequency
  covariance `D_n(f)`, and time- and frequency-domain Whittle likelihoods.
- `Papers.«arxiv-2409.16207».specLipSlope`, `Papers.«arxiv-2409.16207».specLipNorm`,
  `Papers.«arxiv-2409.16207».IsSpecC1`, `Papers.«arxiv-2409.16207».specTruncSet`,
  `Papers.«arxiv-2409.16207».bernsteinGridPart`, `Papers.«arxiv-2409.16207».bernsteinSpecCurve`,
  `Papers.«arxiv-2409.16207».bernsteinGammaFunc`, `Papers.«arxiv-2409.16207».bernsteinGammaPrior`,
  `Papers.«arxiv-2409.16207».truncBernsteinGammaPrior`,
  `Papers.«arxiv-2409.16207».jointTruncPrior`: `C^1` Lipschitz truncation set `𝒞_{τ₀,τ₁}` and
  Bernstein–Gamma process prior.
- `Papers.«arxiv-2409.16207».densityPosterior`,
  `Papers.«arxiv-2409.16207».marginalThetaPosterior`,
  `Papers.«arxiv-2409.16207».whittleJointPosterior`,
  `Papers.«arxiv-2409.16207».whittleMarginalPosterior`,
  `Papers.«arxiv-2409.16207».flatWhittleJointPosterior`: Bayesian posterior and pseudo-posterior
  distributions under proper and flat regression priors.
- `Papers.«arxiv-2409.16207».whittlePrecision`, `Papers.«arxiv-2409.16207».whittleAsympCov`,
  `Papers.«arxiv-2409.16207».whittlePMLE`, `Papers.«arxiv-2409.16207».truePMLECov`,
  `Papers.«arxiv-2409.16207».tvDistHalf`, `Papers.«arxiv-2409.16207».thetaConcSet`,
  `Papers.«arxiv-2409.16207».nuisanceConcSet`, `Papers.«arxiv-2409.16207».whittleSemiHellingerSq`,
  `Papers.«arxiv-2409.16207».whittleKLDensity`, `Papers.«arxiv-2409.16207».whittleKLVar`,
  `Papers.«arxiv-2409.16207».whittleKLBall`: Whittle pseudo-MLE, asymptotic covariances, total
  variation distance, concentration neighborhoods, root-average Hellinger distance, and KL balls.
- `Papers.«arxiv-2409.16207».IsDesignMatrixAssump`,
  `Papers.«arxiv-2409.16207».HasDesignGramLimit`,
  `Papers.«arxiv-2409.16207».IsSpectralModelAssump`,
  `Papers.«arxiv-2409.16207».IsThetaPriorAssump`,
  `Papers.«arxiv-2409.16207».IsGammaProcessAssump`,
  `Papers.«arxiv-2409.16207».IsDegreePriorAssump`,
  `Papers.«arxiv-2409.16207».HasBvMLinearModelSetup`: standing model and prior assumptions.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - `\label{eq:linearModelTS}` (L132–135): `trueInnovationCov`, `trueObsLaw`.
  - `\label{ass:designMatrix}` (L142–145) & `\label{stand_ass_regr}` (L150–152):
    `IsDesignMatrixAssump`, `HasDesignGramLimit`.
  - `\label{ass:fModel}` (L163–170): `evenExtendSpec`, `specAutocov`, `IsSpectralModelAssump`.
  - `\label{eq:whittleLinearModel}` (L236–239), `\label{eq_def_Dn}` (L241–246),
    `\label{eq_formular_Fn}` (L251–258): `whittleFreq`, `realDFTMatrix`, `freqDesign`, `freqObs`,
    `whittleDiag`, `whittleLinearPDFReal`, `whittleLinearLaw`, `whittleFreqLaw`.
  - `\label{eq:truncationSetForBvm}` (L270–275) & `\label{eq:truncationForBvMSet}` (L286–293):
    `specLipSlope`, `specLipNorm`, `IsSpecC1`, `specTruncSet`, `bernsteinGridPart`,
    `bernsteinSpecCurve`, `bernsteinGammaFunc`, `bernsteinGammaPrior`, `truncBernsteinGammaPrior`,
    `jointTruncPrior`, `whittleJointPosterior`, `whittleMarginalPosterior`.
  - `\label{ass:thetaPrior}` (L296–300), `\label{ass:GPBVM}` (L304–308),
    `\label{ass:kPrior}` (L312–318): `IsThetaPriorAssump`, `IsGammaProcessAssump`,
    `IsDegreePriorAssump`.
  - `\label{eq:bvmLinearModel}` (L324–336), `\label{eq_cov_true}` (L345–349),
    `\label{eq_second_order}` (L352–354), `\label{eq_asym_equiv}` (L363–368):
    `whittlePrecision`, `whittleAsympCov`, `whittlePMLE`, `truePMLECov`, `tvDistHalf`,
    `HasBvMLinearModelSetup`.
  - `\label{eq:ThetaNHNDefT}` (L626–630), `\label{eq:ThetaNHNDefH}` (L697–699),
    `\label{eq:hellingerDefSemi}` (L779–784), `\label{eq:klTypeNeighborhood}` (L797–801):
    `thetaConcSet`, `nuisanceConcSet`, `whittleSemiHellingerSq`, `whittleKLDensity`,
    `whittleKLVar`, `whittleKLBall`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### Frequency Domain `[0, π]`, Even `2π`-Periodic Extension, and Stationary Covariance -/

/-- The compact frequency domain `[0, π]` on which real stationary spectral densities are
modeled. -/
abbrev SpecDom : Type := Set.Icc (0 : ℝ) Real.pi

/-- Continuous real-valued functions on `[0, π]`, equipped with the supremum norm and Borel
σ-algebra. -/
abbrev SpecFun : Type := C(SpecDom, ℝ)

/-- Zero frequency `0 ∈ [0, π]`. -/
def zeroSpecDom : SpecDom := ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩

/-- Unfolding equation for `zeroSpecDom`. -/
theorem zeroSpecDom_def : zeroSpecDom = ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩ := by rfl

@[simp, grind =]
theorem coe_zeroSpecDom : (zeroSpecDom : ℝ) = 0 := by rfl

/-- Nyquist frequency `π ∈ [0, π]`. -/
def piSpecDom : SpecDom := ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩⟩

/-- Unfolding equation for `piSpecDom`. -/
theorem piSpecDom_def : piSpecDom = ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩⟩ := by rfl

@[simp, grind =]
theorem coe_piSpecDom : (piSpecDom : ℝ) = Real.pi := by rfl

/-- Nonemptiness of `[0, π]`. -/
scoped instance instNonemptySpecDom : Nonempty SpecDom := ⟨zeroSpecDom⟩

/-- Folding map `ℝ → [0, π]` sending `ω` to `|ω - 2π ⌊(ω + π) / (2π)⌋| ∈ [0, π]`, which is
even, `2π`-periodic, and equal to the identity on `[0, π]`. -/
def foldToSpecDom (ω : ℝ) : SpecDom :=
  let p := 2 * Real.pi
  let r := ω - p * (⌊(ω + Real.pi) / p⌋ : ℝ)
  ⟨|r|, by
    have hp : 0 < p := by positivity
    have hlow : -Real.pi ≤ r := by
      have h1 : ((⌊(ω + Real.pi) / p⌋ : ℤ) : ℝ) ≤ (ω + Real.pi) / p := Int.floor_le _
      have h2 : p * ((⌊(ω + Real.pi) / p⌋ : ℤ) : ℝ) ≤ ω + Real.pi := by
        have := mul_le_mul_of_nonneg_left h1 hp.le
        rwa [mul_div_cancel₀ _ hp.ne'] at this
      linarith
    have hhigh : r < Real.pi := by
      have h1 : (ω + Real.pi) / p < ((⌊(ω + Real.pi) / p⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : ω + Real.pi < p * (((⌊(ω + Real.pi) / p⌋ : ℤ) : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left h1 hp
        rwa [mul_div_cancel₀ _ hp.ne'] at this
      linarith
    exact ⟨abs_nonneg r, abs_le.mpr ⟨hlow, hhigh.le⟩⟩⟩

/-- Unfolding equation for `foldToSpecDom`. -/
theorem foldToSpecDom_def (ω : ℝ) :
    (foldToSpecDom ω : ℝ) = |ω - 2 * Real.pi * (⌊(ω + Real.pi) / (2 * Real.pi)⌋ : ℝ)| := by rfl

@[simp]
theorem coe_foldToSpecDom_of_mem {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) Real.pi) :
    (foldToSpecDom ω : ℝ) = ω := by
  rw [foldToSpecDom_def]
  have hp : 0 < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le hω.2 with rfl | hlt
  · have hdiv : (Real.pi + Real.pi) / (2 * Real.pi) = 1 := by
      rw [← two_mul, div_self hp.ne']
    rw [hdiv, Int.floor_one, Int.cast_one, mul_one]
    have hsub : Real.pi - 2 * Real.pi = -Real.pi := by ring
    rw [hsub, abs_neg, abs_of_pos Real.pi_pos]
  · have hfl : ⌊(ω + Real.pi) / (2 * Real.pi)⌋ = 0 := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · simp only [Int.cast_zero]
        exact div_nonneg (by linarith [hω.1, Real.pi_pos]) hp.le
      · simp only [Int.cast_zero, zero_add]
        exact (div_lt_one hp).mpr (by linarith)
    simp [hfl, abs_of_nonneg hω.1]

@[simp, grind =]
theorem foldToSpecDom_coe (ω : SpecDom) : foldToSpecDom (ω : ℝ) = ω := by
  ext
  exact coe_foldToSpecDom_of_mem ω.2

/-- Even `2π`-periodic extension of `f : C([0, π], ℝ)` to `ℝ`, agreeing with `f` on `[0, π]`. -/
def evenExtendSpec (f : SpecFun) (ω : ℝ) : ℝ :=
  f (foldToSpecDom ω)

/-- Unfolding equation for `evenExtendSpec`. -/
theorem evenExtendSpec_def (f : SpecFun) :
    evenExtendSpec f = fun ω ↦ f (foldToSpecDom ω) := by rfl

@[simp, grind =]
theorem evenExtendSpec_apply (f : SpecFun) (ω : ℝ) :
    evenExtendSpec f ω = f (foldToSpecDom ω) := by rfl

@[grind =]
theorem evenExtendSpec_coe (f : SpecFun) (ω : SpecDom) :
    evenExtendSpec f (ω : ℝ) = f ω := by
  simp

/-- Autocovariance sequence `γ(h) = ∫₀^{2π} f(ω) cos(h ω) dω` of a real stationary time series
with even `2π`-periodic spectral density `f`. Because `f` is even and `2π`-periodic, the
imaginary sine integral `∫₀^{2π} f(ω) sin(h ω) dω` vanishes identically. -/
def specAutocov (f : SpecFun) (h : ℤ) : ℝ :=
  ∫ ω in (0 : ℝ)..(2 * Real.pi), evenExtendSpec f ω * Real.cos ((h : ℝ) * ω)

/-- Unfolding equation for `specAutocov`. -/
theorem specAutocov_def (f : SpecFun) :
    specAutocov f = fun h : ℤ ↦
      ∫ ω in (0 : ℝ)..(2 * Real.pi), evenExtendSpec f ω * Real.cos ((h : ℝ) * ω) := by rfl

@[simp, grind =]
theorem specAutocov_apply (f : SpecFun) (h : ℤ) :
    specAutocov f h =
      ∫ ω in (0 : ℝ)..(2 * Real.pi), evenExtendSpec f ω * Real.cos ((h : ℝ) * ω) := by rfl

/-- Exact `n × n` Toeplitz innovation covariance matrix `Σ_n = (γ₀(s - t))_{s, t ∈ Fin n}`
generated by spectral density `f₀`, expressed on canonical `Matrix.realToeplitzSymbol`. -/
def trueInnovationCov (n : ℕ) (f₀ : SpecFun) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.realToeplitzSymbol n (fun ω ↦ 2 * Real.pi * evenExtendSpec f₀ ω)

/-- Unfolding equation for `trueInnovationCov`. -/
theorem trueInnovationCov_def (n : ℕ) (f₀ : SpecFun) :
    trueInnovationCov n f₀ =
      Matrix.realToeplitzSymbol n (fun ω ↦ 2 * Real.pi * evenExtendSpec f₀ ω) := by rfl

/-- Exact Gaussian observation law `P₀ⁿ = N_n(X_n θ₀, Σ_n)` of `Z_n = X_n θ₀ + e_n` in
`EuclideanSpace ℝ (Fin n)`. -/
def trueObsLaw {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r))
    (f₀ : SpecFun) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian (X.toEuclideanLin θ₀) (trueInnovationCov n f₀)

/-- Unfolding equation for `trueObsLaw`. -/
theorem trueObsLaw_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r))
    (f₀ : SpecFun) :
    trueObsLaw X θ₀ f₀ =
      ProbabilityTheory.multivariateGaussian (X.toEuclideanLin θ₀) (trueInnovationCov n f₀) := by
  rfl

/-! ### Fourier Frequencies, Real Orthogonal DFT `F_n`, and Whittle Pseudo-Likelihood -/

/-- Frequency index `j ∈ {0, ..., ⌊n / 2⌋}` attached to row `k : Fin n` of the real DFT matrix
`F_n`: row `0` has `j = 0`, interior paired rows `2j - 1, 2j` (`1 ≤ j ≤ ⌊(n - 1) / 2⌋`) share
frequency index `j = (k + 1) / 2`, and for even `n` the last row `n - 1` has Nyquist index
`n / 2`. -/
def whittleFreqIdx (n : ℕ) (k : Fin n) : ℕ :=
  if k.1 = 0 then 0
  else if Even n ∧ k.1 = n - 1 then n / 2
  else (k.1 + 1) / 2

/-- Unfolding equation for `whittleFreqIdx`. -/
theorem whittleFreqIdx_def (n : ℕ) (k : Fin n) :
    whittleFreqIdx n k =
      if k.1 = 0 then 0
      else if Even n ∧ k.1 = n - 1 then n / 2
      else (k.1 + 1) / 2 := by rfl

private theorem two_mul_whittleFreqIdx_le (n : ℕ) (k : Fin n) :
    2 * whittleFreqIdx n k ≤ n := by
  rw [whittleFreqIdx_def]
  have hlt : k.1 < n := k.2
  split_ifs with h0 hev
  · omega
  · omega
  · have hnot : ¬ (Even n ∧ k.1 = n - 1) := hev
    by_cases hkn : k.1 = n - 1
    · have hodd : ¬ Even n := fun he ↦ hnot ⟨he, hkn⟩
      rw [Nat.not_even_iff_odd] at hodd
      rcases hodd with ⟨m, rfl⟩
      omega
    · omega

/-- Fourier frequency `ω_k = 2π j / n ∈ [0, π]` associated with the `k`-th row of `F_n`. -/
def whittleFreq (n : ℕ) (k : Fin n) : SpecDom :=
  ⟨2 * Real.pi * (whittleFreqIdx n k : ℝ) / (n : ℝ), by
    have hn0 : 0 < n := Nat.zero_lt_of_lt k.2
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn]
    have h2 : (2 : ℝ) * (whittleFreqIdx n k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast two_mul_whittleFreqIdx_le n k
    nlinarith [Real.pi_pos]⟩

/-- Unfolding equation for `whittleFreq`. -/
theorem whittleFreq_def (n : ℕ) (k : Fin n) :
    (whittleFreq n k : ℝ) = 2 * Real.pi * (whittleFreqIdx n k : ℝ) / (n : ℝ) := by rfl

@[simp, grind =]
theorem coe_whittleFreq (n : ℕ) (k : Fin n) :
    (whittleFreq n k : ℝ) = 2 * Real.pi * (whittleFreqIdx n k : ℝ) / (n : ℝ) := by rfl

/-- The real orthogonal discrete Fourier transform matrix `F_n ∈ ℝ^{n × n}` using `1`-indexed
time `t + 1` (`t : Fin n`): row `0` is `n^{-1/2} (1, ..., 1)`; interior odd rows `2j - 1` are
`c_j = √2 Re e_j` with entries `√(2/n) cos(2π j (t + 1) / n)`; interior even rows `2j` are
`s_j = √2 Im e_j` with entries `-√(2/n) sin(2π j (t + 1) / n)`; and when `n` is even, row `n - 1`
is `e_{n/2}` with entries `n^{-1/2} (-1)^{t + 1}`. -/
def realDFTMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k t : Fin n ↦
    if k.1 = 0 then
      (Real.sqrt (n : ℝ))⁻¹
    else if Even n ∧ k.1 = n - 1 then
      (Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (t.1 + 1)
    else if Odd k.1 then
      Real.sqrt (2 / (n : ℝ)) *
        Real.cos (2 * Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))
    else
      -Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))

/-- Unfolding equation for `realDFTMatrix`. -/
theorem realDFTMatrix_def (n : ℕ) :
    realDFTMatrix n = Matrix.of fun k t : Fin n ↦
      if k.1 = 0 then
        (Real.sqrt (n : ℝ))⁻¹
      else if Even n ∧ k.1 = n - 1 then
        (Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (t.1 + 1)
      else if Odd k.1 then
        Real.sqrt (2 / (n : ℝ)) *
          Real.cos (2 * Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))
      else
        -Real.sqrt (2 / (n : ℝ)) *
          Real.sin (2 * Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem realDFTMatrix_apply (n : ℕ) (k t : Fin n) :
    realDFTMatrix n k t =
      if k.1 = 0 then
        (Real.sqrt (n : ℝ))⁻¹
      else if Even n ∧ k.1 = n - 1 then
        (Real.sqrt (n : ℝ))⁻¹ * (-1 : ℝ) ^ (t.1 + 1)
      else if Odd k.1 then
        Real.sqrt (2 / (n : ℝ)) *
          Real.cos (2 * Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ))
      else
        -Real.sqrt (2 / (n : ℝ)) *
          Real.sin (2 * Real.pi * (((k.1 + 1) / 2 : ℕ) : ℝ) * ((t.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  rfl

/-- Frequency-domain design matrix `\tilde X_n = F_n X_n`. -/
def freqDesign {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  realDFTMatrix n * X

/-- Unfolding equation for `freqDesign`. -/
theorem freqDesign_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    freqDesign X = realDFTMatrix n * X := by rfl

/-- Frequency-domain observation vector `\tilde Z_n = F_n Z_n`. -/
def freqObs {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (realDFTMatrix n).toEuclideanLin z

/-- Unfolding equation for `freqObs`. -/
theorem freqObs_def {n : ℕ} :
    freqObs (n := n) = (realDFTMatrix n).toEuclideanLin := by rfl

@[simp, grind =]
theorem freqObs_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    freqObs z = (realDFTMatrix n).toEuclideanLin z := by rfl

/-- Frequency-domain innovation covariance `\tilde Σ_n = F_n Σ_n F_nᵀ`. -/
def freqTrueCov (n : ℕ) (f₀ : SpecFun) : Matrix (Fin n) (Fin n) ℝ :=
  realDFTMatrix n * trueInnovationCov n f₀ * (realDFTMatrix n)ᵀ

/-- Unfolding equation for `freqTrueCov`. -/
theorem freqTrueCov_def (n : ℕ) (f₀ : SpecFun) :
    freqTrueCov n f₀ = realDFTMatrix n * trueInnovationCov n f₀ * (realDFTMatrix n)ᵀ := by rfl

/-- Diagonal Whittle frequency-domain covariance matrix `D_n(f) = 2π diag(f(ω_k))`. -/
def whittleDiag (n : ℕ) (f : SpecFun) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k : Fin n ↦ 2 * Real.pi * f (whittleFreq n k)

/-- Unfolding equation for `whittleDiag`. -/
theorem whittleDiag_def (n : ℕ) (f : SpecFun) :
    whittleDiag n f = Matrix.diagonal fun k : Fin n ↦ 2 * Real.pi * f (whittleFreq n k) := by rfl

@[simp, grind =]
theorem whittleDiag_apply_same (n : ℕ) (f : SpecFun) (k : Fin n) :
    whittleDiag n f k k = 2 * Real.pi * f (whittleFreq n k) := by
  simp [whittleDiag_def]

/-- Entrywise evaluation of `whittleDiag`. -/
theorem whittleDiag_apply (n : ℕ) (f : SpecFun) (i j : Fin n) :
    whittleDiag n f i j = if i = j then 2 * Real.pi * f (whittleFreq n i) else 0 := by
  simp [whittleDiag_def, Matrix.diagonal_apply]

/-- Whittle pseudo-likelihood Lebesgue density `p_W^n(z_n | θ, f)`, i.e. the
multivariate Gaussian density with mean `\tilde X_n θ` and diagonal covariance `D_n(f)`
evaluated at `\tilde z_n = F_n z_n`. -/
def whittleLinearPDFReal {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    ((freqDesign X).toEuclideanLin θ) (whittleDiag n f) (freqObs z)

/-- Unfolding equation for `whittleLinearPDFReal`. -/
theorem whittleLinearPDFReal_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) :
    whittleLinearPDFReal X θ f = fun z ↦
      TauCeti.Probability.multivariateGaussianPDFReal
        ((freqDesign X).toEuclideanLin θ) (whittleDiag n f) (freqObs z) := by rfl

@[simp, grind =]
theorem whittleLinearPDFReal_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) (z : EuclideanSpace ℝ (Fin n)) :
    whittleLinearPDFReal X θ f z =
      TauCeti.Probability.multivariateGaussianPDFReal
        ((freqDesign X).toEuclideanLin θ) (whittleDiag n f) (freqObs z) := by rfl

/-- Time-domain Whittle pseudo-likelihood distribution
`P_W^n(· | θ, f) = N_n(X_n θ, F_nᵀ D_n(f) F_n)` on `EuclideanSpace ℝ (Fin n)`. Because `F_n` is
orthogonal, its Lebesgue density when `D_n(f)` is positive definite is `whittleLinearPDFReal`. -/
def whittleLinearLaw {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian
    (X.toEuclideanLin θ) ((realDFTMatrix n)ᵀ * whittleDiag n f * realDFTMatrix n)

/-- Unfolding equation for `whittleLinearLaw`. -/
theorem whittleLinearLaw_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) :
    whittleLinearLaw X θ f =
      ProbabilityTheory.multivariateGaussian
        (X.toEuclideanLin θ) ((realDFTMatrix n)ᵀ * whittleDiag n f * realDFTMatrix n) := by rfl

/-- Frequency-domain Whittle distribution `N_n(\tilde X_n θ, D_n(f))` of `\tilde Z_n = F_n Z_n`
under `P_W^n(· | θ, f)`. -/
def whittleFreqLaw {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian ((freqDesign X).toEuclideanLin θ) (whittleDiag n f)

/-- Unfolding equation for `whittleFreqLaw`. -/
theorem whittleFreqLaw_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) :
    whittleFreqLaw X θ f =
      ProbabilityTheory.multivariateGaussian
        ((freqDesign X).toEuclideanLin θ) (whittleDiag n f) := by rfl

/-- One-dimensional Whittle density `p_j(· | θ, f)` of the `j`-th Fourier coefficient `\tilde Z_j`
under `P_W^n(· | θ, f)`, i.e. the `N((\tilde X_n θ)_j, 2π f(ω_j))` Lebesgue density. -/
def whittleCoordPDFReal {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) (j : Fin n) (z : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (((freqDesign X).toEuclideanLin θ) j)
    (Real.toNNReal (2 * Real.pi * f (whittleFreq n j))) z

/-- Unfolding equation for `whittleCoordPDFReal`. -/
theorem whittleCoordPDFReal_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) (j : Fin n) :
    whittleCoordPDFReal X θ f j =
      ProbabilityTheory.gaussianPDFReal (((freqDesign X).toEuclideanLin θ) j)
        (Real.toNNReal (2 * Real.pi * f (whittleFreq n j))) := by rfl

@[simp, grind =]
theorem whittleCoordPDFReal_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) (j : Fin n) (z : ℝ) :
    whittleCoordPDFReal X θ f j z =
      ProbabilityTheory.gaussianPDFReal (((freqDesign X).toEuclideanLin θ) j)
        (Real.toNNReal (2 * Real.pi * f (whittleFreq n j))) z := by rfl

/-! ### `C^1` Lipschitz Truncation Set `𝒞_{τ₀,τ₁}` and Bernstein–Gamma Prior -/

/-- Difference quotient `Δf(ω₁, ω₂) = |f(ω₁) - f(ω₂)| / |ω₁ - ω₂|`. -/
def specDiffQuot (f : SpecFun) (ω₁ ω₂ : SpecDom) : ℝ :=
  |f ω₁ - f ω₂| / |(ω₁ : ℝ) - (ω₂ : ℝ)|

/-- Unfolding equation for `specDiffQuot`. -/
theorem specDiffQuot_def (f : SpecFun) (ω₁ ω₂ : SpecDom) :
    specDiffQuot f ω₁ ω₂ = |f ω₁ - f ω₂| / |(ω₁ : ℝ) - (ω₂ : ℝ)| := by rfl

@[simp, grind =]
theorem specDiffQuot_apply (f : SpecFun) (ω₁ ω₂ : SpecDom) :
    specDiffQuot f ω₁ ω₂ = |f ω₁ - f ω₂| / |(ω₁ : ℝ) - (ω₂ : ℝ)| := by rfl

/-- Supremum Lipschitz seminorm `‖Δf‖_∞ = sup_{ω₁ ≠ ω₂} |f(ω₁) - f(ω₂)| / |ω₁ - ω₂|` on `[0, π]`.
Because `[0, π]` has distinct points `0 ≠ π`, the set of difference quotients is nonempty and its
supremum coincides with `‖f'‖_∞` when `f ∈ C^1([0, π])`. -/
def specLipSlope (f : SpecFun) : ℝ :=
  sSup {q : ℝ | ∃ ω₁ ω₂ : SpecDom, ω₁ ≠ ω₂ ∧ q = specDiffQuot f ω₁ ω₂}

/-- Unfolding equation for `specLipSlope`. -/
theorem specLipSlope_def (f : SpecFun) :
    specLipSlope f = sSup {q : ℝ | ∃ ω₁ ω₂ : SpecDom, ω₁ ≠ ω₂ ∧ q = specDiffQuot f ω₁ ω₂} := by
  rfl

/-- Predicate that `f : C([0, π], ℝ)` has bounded difference quotients on `[0, π]`, guarding the
`sSup` in `specLipSlope`. Automatically satisfied whenever `IsSpecC1 f` holds. -/
def HasBoundedSpecSlope (f : SpecFun) : Prop :=
  BddAbove {q : ℝ | ∃ ω₁ ω₂ : SpecDom, ω₁ ≠ ω₂ ∧ q = specDiffQuot f ω₁ ω₂}

/-- Unfolding equation for `HasBoundedSpecSlope`. -/
theorem hasBoundedSpecSlope_def (f : SpecFun) :
    HasBoundedSpecSlope f =
      BddAbove {q : ℝ | ∃ ω₁ ω₂ : SpecDom, ω₁ ≠ ω₂ ∧ q = specDiffQuot f ω₁ ω₂} := by rfl

@[simp, grind =]
theorem hasBoundedSpecSlope_iff {f : SpecFun} :
    HasBoundedSpecSlope f ↔
      BddAbove {q : ℝ | ∃ ω₁ ω₂ : SpecDom, ω₁ ≠ ω₂ ∧ q = specDiffQuot f ω₁ ω₂} := by
  rw [hasBoundedSpecSlope_def]

/-- Lipschitz norm `‖f‖_L = ‖f‖_∞ + ‖Δf‖_∞` on `C([0, π], ℝ)`. -/
def specLipNorm (f : SpecFun) : ℝ :=
  ‖f‖ + specLipSlope f

/-- Unfolding equation for `specLipNorm`. -/
theorem specLipNorm_def (f : SpecFun) :
    specLipNorm f = ‖f‖ + specLipSlope f := by rfl

@[simp, grind =]
theorem specLipNorm_apply (f : SpecFun) :
    specLipNorm f = ‖f‖ + specLipSlope f := by rfl

/-- Continuous differentiability `f ∈ C^1([0, π])`: there exists a continuous derivative
`f' : C([0, π], ℝ)` such that `f` extended by endpoint clamping has derivative `f'(ω)` within
`[0, π]` at every `ω ∈ [0, π]`. -/
def IsSpecC1 (f : SpecFun) : Prop :=
  ∃ f' : SpecFun, ∀ ω : SpecDom,
    HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f) (f' ω) (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ)

/-- Unfolding equation for `IsSpecC1`. -/
theorem isSpecC1_def (f : SpecFun) :
    IsSpecC1 f = ∃ f' : SpecFun, ∀ ω : SpecDom,
      HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f) (f' ω)
        (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) := by rfl

@[simp, grind =]
theorem isSpecC1_iff {f : SpecFun} :
    IsSpecC1 f ↔ ∃ f' : SpecFun, ∀ ω : SpecDom,
      HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f) (f' ω)
        (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) := by
  rw [isSpecC1_def]

/-- The truncation set `𝒞_{τ₀,τ₁} = {f ∈ C^1([0, π]) : ‖f⁻¹‖_∞ ≤ τ₀⁻¹, ‖f‖_L ≤ τ₁}`.
Under `0 < τ₀`, non-vanishing `f > 0` with `sup_ω |f(ω)|⁻¹ ≤ τ₀⁻¹` is equivalent to
`∀ ω, τ₀ ≤ f ω`, and `IsSpecC1 f` automatically implies `HasBoundedSpecSlope f`. -/
def specTruncSet (τ₀ τ₁ : ℝ) : Set SpecFun :=
  {f : SpecFun | IsSpecC1 f ∧ (∀ ω : SpecDom, τ₀ ≤ f ω) ∧ specLipNorm f ≤ τ₁}

/-- Unfolding equation for `specTruncSet`. -/
theorem specTruncSet_def (τ₀ τ₁ : ℝ) :
    specTruncSet τ₀ τ₁ =
      {f : SpecFun | IsSpecC1 f ∧ (∀ ω : SpecDom, τ₀ ≤ f ω) ∧ specLipNorm f ≤ τ₁} := by rfl

@[simp, grind =]
theorem mem_specTruncSet_iff {τ₀ τ₁ : ℝ} {f : SpecFun} :
    f ∈ specTruncSet τ₀ τ₁ ↔
      IsSpecC1 f ∧ (∀ ω : SpecDom, τ₀ ≤ f ω) ∧ specLipNorm f ≤ τ₁ := by
  rw [specTruncSet_def]
  rfl

/-- Equidistant half-open partition cell `I_{j+1, k} = (j π / k, (j + 1) π / k]` of `(0, π]` for
`j : Fin k`. -/
def bernsteinGridPart (k : ℕ) (j : Fin k) : Set ℝ :=
  Set.Ioc ((j.1 : ℝ) * Real.pi / (k : ℝ)) (((j.1 : ℝ) + 1) * Real.pi / (k : ℝ))

/-- Unfolding equation for `bernsteinGridPart`. -/
theorem bernsteinGridPart_def (k : ℕ) (j : Fin k) :
    bernsteinGridPart k j =
      Set.Ioc ((j.1 : ℝ) * Real.pi / (k : ℝ)) (((j.1 : ℝ) + 1) * Real.pi / (k : ℝ)) := by rfl

@[simp, grind =]
theorem mem_bernsteinGridPart_iff {k : ℕ} {j : Fin k} {x : ℝ} :
    x ∈ bernsteinGridPart k j ↔
      (j.1 : ℝ) * Real.pi / (k : ℝ) < x ∧ x ≤ ((j.1 : ℝ) + 1) * Real.pi / (k : ℝ) := by
  rw [bernsteinGridPart_def]
  rfl

/-- Bernstein polynomial spectral expansion operator
`𝔅(k, w)(ω) = ∑_{j=0}^{k-1} w_j b(ω / π | j + 1, k - j)` on `[0, π]`, where `b(· | j + 1, k - j)`
is the `Beta(j + 1, k - j)` density `bernsteinBetaPDFReal (k - 1) j`. -/
def bernsteinSpecCurve (k : ℕ) (w : Fin k → ℝ) : SpecFun :=
  ⟨fun ω : SpecDom ↦
    ∑ j : Fin k, w j * ProbabilityTheory.bernsteinBetaPDFReal (k - 1) j.1 ((ω : ℝ) / Real.pi),
    by
      have h (j : Fin k) : Continuous (fun ω : SpecDom ↦
          w j * ProbabilityTheory.bernsteinBetaPDFReal (k - 1) j.1 ((ω : ℝ) / Real.pi)) :=
        continuous_const.mul
          ((ProbabilityTheory.contDiff_bernsteinBetaPDFReal (k - 1) j.1 ⊤).continuous.comp
            (continuous_subtype_val.div_const Real.pi))
      fun_prop⟩

/-- Unfolding equation for `bernsteinSpecCurve`. -/
theorem bernsteinSpecCurve_def (k : ℕ) (w : Fin k → ℝ) :
    (bernsteinSpecCurve k w : SpecDom → ℝ) = fun ω : SpecDom ↦
      ∑ j : Fin k, w j * ProbabilityTheory.bernsteinBetaPDFReal (k - 1) j.1 ((ω : ℝ) / Real.pi) :=
  by rfl

@[simp, grind =]
theorem bernsteinSpecCurve_apply (k : ℕ) (w : Fin k → ℝ) (ω : SpecDom) :
    bernsteinSpecCurve k w ω =
      ∑ j : Fin k, w j * ProbabilityTheory.bernsteinBetaPDFReal (k - 1) j.1 ((ω : ℝ) / Real.pi) :=
  by rfl

/-- Realized spectral density `f(· | Φ, k) = ∑_{j=1}^k Φ(I_{j,k}) b(· / π | j, k - j + 1)` from a
random measure `Φ` on `ℝ` and polynomial degree `k : ℕ`. -/
def bernsteinGammaFunc (Φ : Measure ℝ) (k : ℕ) : SpecFun :=
  bernsteinSpecCurve k (fun j : Fin k ↦ (Φ (bernsteinGridPart k j)).toReal)

/-- Unfolding equation for `bernsteinGammaFunc`. -/
theorem bernsteinGammaFunc_def (Φ : Measure ℝ) (k : ℕ) :
    bernsteinGammaFunc Φ k =
      bernsteinSpecCurve k (fun j : Fin k ↦ (Φ (bernsteinGridPart k j)).toReal) := by rfl

@[simp, grind =]
theorem bernsteinGammaFunc_apply (Φ : Measure ℝ) (k : ℕ) (ω : SpecDom) :
    bernsteinGammaFunc Φ k ω =
      ∑ j : Fin k, (Φ (bernsteinGridPart k j)).toReal *
        ProbabilityTheory.bernsteinBetaPDFReal (k - 1) j.1 ((ω : ℝ) / Real.pi) := by rfl

/-- Base Lebesgue measure restricted to `[0, π]` for the univariate Gamma process `GP(α, β)` on
`𝒳 = [0, π]`. -/
def specBaseMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) Real.pi)

/-- Unfolding equation for `specBaseMeasure`. -/
theorem specBaseMeasure_def :
    specBaseMeasure = (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) Real.pi) := by rfl

/-- Finiteness of `specBaseMeasure` on `[0, π]`. -/
instance instIsFiniteMeasureSpecBaseMeasure : IsFiniteMeasure specBaseMeasure := by
  rw [specBaseMeasure_def]
  have h : Fact (volume (Set.Icc (0 : ℝ) Real.pi) < ∞) := ⟨by simp⟩
  infer_instance

/-- Discrete prior measure on `ℕ` induced by a degree probability mass function `p : ℕ → ℝ`. -/
def degreePriorMeasure (p : ℕ → ℝ) : Measure ℕ :=
  Measure.count.withDensity (fun k : ℕ ↦ ENNReal.ofReal (p k))

/-- Unfolding equation for `degreePriorMeasure`. -/
theorem degreePriorMeasure_def (p : ℕ → ℝ) :
    degreePriorMeasure p = Measure.count.withDensity (fun k : ℕ ↦ ENNReal.ofReal (p k)) := by rfl

/-- Untruncated Bernstein–Gamma prior `P(df)` on `SpecFun = C([0, π], ℝ)` obtained as the
pushforward of `GP(α, β) ⊗ p` under `(Φ, k) ↦ f(· | Φ, k)`. -/
def bernsteinGammaPrior (α β : ℝ → ℝ) (p : ℕ → ℝ) : Measure SpecFun :=
  ((ProbabilityTheory.gammaProcessLaw α β specBaseMeasure).prod (degreePriorMeasure p)).map
    (fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2)

/-- Unfolding equation for `bernsteinGammaPrior`. -/
theorem bernsteinGammaPrior_def (α β : ℝ → ℝ) (p : ℕ → ℝ) :
    bernsteinGammaPrior α β p =
      ((ProbabilityTheory.gammaProcessLaw α β specBaseMeasure).prod (degreePriorMeasure p)).map
        (fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2) := by rfl

/-- Truncated Bernstein–Gamma prior `P_{τ₀,τ₁}(F) = P(F ∩ 𝒞_{τ₀,τ₁}) / P(𝒞_{τ₀,τ₁})` defined via
Mathlib's canonical conditional probability `ProbabilityTheory.cond`. -/
def truncBernsteinGammaPrior (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ) : Measure SpecFun :=
  (bernsteinGammaPrior α β p)[|specTruncSet τ₀ τ₁]

/-- Unfolding equation for `truncBernsteinGammaPrior`. -/
theorem truncBernsteinGammaPrior_def (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ) :
    truncBernsteinGammaPrior α β p τ₀ τ₁ =
      (bernsteinGammaPrior α β p)[|specTruncSet τ₀ τ₁] := by rfl

/-- Joint truncated prior `P_{τ₀,τ₁}(dθ, df) = P(dθ) ⊗ P_{τ₀,τ₁}(df)` on
`EuclideanSpace ℝ (Fin r) × SpecFun`. -/
def jointTruncPrior {r : ℕ} (πθ : Measure (EuclideanSpace ℝ (Fin r)))
    (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin r) × SpecFun) :=
  πθ.prod (truncBernsteinGammaPrior α β p τ₀ τ₁)

/-- Unfolding equation for `jointTruncPrior`. -/
theorem jointTruncPrior_def {r : ℕ} (πθ : Measure (EuclideanSpace ℝ (Fin r)))
    (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ) :
    jointTruncPrior πθ α β p τ₀ τ₁ = πθ.prod (truncBernsteinGammaPrior α β p τ₀ τ₁) := by rfl

/-! ### Bayesian Posteriors, Pseudo-Posteriors, and Flat-Prior Posteriors -/

/-- General density-updated posterior `P^n(dϑ | z) = (∫ L(ϑ, z) dπ₀(ϑ))⁻¹ L(ϑ, z) dπ₀(ϑ)` on a
measurable parameter space `Θ` given prior `π₀ : Measure Θ` and nonnegative likelihood function
`L : Θ → ℝ` at fixed observation `z`. -/
def densityPosterior {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ) (L : Θ → ℝ) : Measure Θ :=
  (∫⁻ ϑ, ENNReal.ofReal (L ϑ) ∂π₀)⁻¹ • π₀.withDensity (fun ϑ ↦ ENNReal.ofReal (L ϑ))

/-- Unfolding equation for `densityPosterior`. -/
theorem densityPosterior_def {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ) (L : Θ → ℝ) :
    densityPosterior π₀ L =
      (∫⁻ ϑ, ENNReal.ofReal (L ϑ) ∂π₀)⁻¹ • π₀.withDensity (fun ϑ ↦ ENNReal.ofReal (L ϑ)) := by
  rfl

/-- Marginal `θ`-posterior `P^n(θ ∈ · | z)` obtained by projecting a joint posterior on `Θ × ℋ`
onto its first factor `Θ`. -/
def marginalThetaPosterior {Θ ℋ : Type*} [MeasurableSpace Θ] [MeasurableSpace ℋ]
    (πθ : Measure Θ) (πη : Measure ℋ) (lik : Θ → ℋ → ℝ) : Measure Θ :=
  (densityPosterior (πθ.prod πη) (fun q : Θ × ℋ ↦ lik q.1 q.2)).fst

/-- Unfolding equation for `marginalThetaPosterior`. -/
theorem marginalThetaPosterior_def {Θ ℋ : Type*} [MeasurableSpace Θ] [MeasurableSpace ℋ]
    (πθ : Measure Θ) (πη : Measure ℋ) (lik : Θ → ℋ → ℝ) :
    marginalThetaPosterior πθ πη lik =
      (densityPosterior (πθ.prod πη) (fun q : Θ × ℋ ↦ lik q.1 q.2)).fst := by rfl

/-- Joint Whittle pseudo-posterior `P_{W;τ₀,τ₁}^n(dθ, df | Z_n)` obtained by updating
`jointTruncPrior πθ α β p τ₀ τ₁` with Whittle's likelihood `whittleLinearPDFReal`. -/
def whittleJointPosterior {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin r) × SpecFun) :=
  densityPosterior (jointTruncPrior πθ α β p τ₀ τ₁)
    (fun q : EuclideanSpace ℝ (Fin r) × SpecFun ↦ whittleLinearPDFReal X q.1 q.2 z)

/-- Unfolding equation for `whittleJointPosterior`. -/
theorem whittleJointPosterior_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    whittleJointPosterior X πθ α β p τ₀ τ₁ z =
      densityPosterior (jointTruncPrior πθ α β p τ₀ τ₁)
        (fun q : EuclideanSpace ℝ (Fin r) × SpecFun ↦ whittleLinearPDFReal X q.1 q.2 z) := by rfl

/-- Marginal Whittle pseudo-posterior `P_{W;τ₀,τ₁}^n(θ ∈ · | Z_n)` of the linear regression
coefficients `θ ∈ ℝ^r`. -/
def whittleMarginalPosterior {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin r)) :=
  (whittleJointPosterior X πθ α β p τ₀ τ₁ z).fst

/-- Unfolding equation for `whittleMarginalPosterior`. -/
theorem whittleMarginalPosterior_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    whittleMarginalPosterior X πθ α β p τ₀ τ₁ z =
      (whittleJointPosterior X πθ α β p τ₀ τ₁ z).fst := by rfl

/-- Joint Whittle pseudo-posterior `\widehat{P}_{W;τ₀,τ₁}^n(dθ, df | Z_n)` under the flat Lebesgue
improper prior `volume` on `θ ∈ ℝ^r`. -/
def flatWhittleJointPosterior {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin r) × SpecFun) :=
  densityPosterior ((volume : Measure (EuclideanSpace ℝ (Fin r))).prod
      (truncBernsteinGammaPrior α β p τ₀ τ₁))
    (fun q : EuclideanSpace ℝ (Fin r) × SpecFun ↦ whittleLinearPDFReal X q.1 q.2 z)

/-- Unfolding equation for `flatWhittleJointPosterior`. -/
theorem flatWhittleJointPosterior_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    flatWhittleJointPosterior X α β p τ₀ τ₁ z =
      densityPosterior ((volume : Measure (EuclideanSpace ℝ (Fin r))).prod
          (truncBernsteinGammaPrior α β p τ₀ τ₁))
        (fun q : EuclideanSpace ℝ (Fin r) × SpecFun ↦ whittleLinearPDFReal X q.1 q.2 z) := by rfl

/-! ### Whittle Pseudo-MLE, Asymptotic Covariances, TV Distance, Hellinger, and KL Balls -/

/-- Normalized total variation distance `δ_TV(P, Q) = (1 / 2) tvDist P Q = sup_A |P(A) - Q(A)|`
between probability measures, taking values in `[0, 1]`. Mathlib's `MeasureTheory.tvDist` equals
`∫ |p - q| ∈ [0, 2]`; the `1 / 2` factor is a fixed non-zero constant so convergence `δ_TV → 0`
and `tvDist → 0` are equivalent. -/
def tvDistHalf {𝓧 : Type*} [MeasurableSpace 𝓧] (μ ν : Measure 𝓧) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

/-- Unfolding equation for `tvDistHalf`. -/
theorem tvDistHalf_def {𝓧 : Type*} [MeasurableSpace 𝓧] (μ ν : Measure 𝓧) :
    tvDistHalf μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by rfl

@[simp, grind =]
theorem tvDistHalf_apply {𝓧 : Type*} [MeasurableSpace 𝓧] (μ ν : Measure 𝓧) :
    tvDistHalf μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by rfl

/-- Whittle precision matrix `S_n(f) = \tilde X_nᵀ D_n(f)⁻¹ \tilde X_n ∈ ℝ^{r × r}`. -/
def whittlePrecision {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f : SpecFun) :
    Matrix (Fin r) (Fin r) ℝ :=
  (freqDesign X)ᵀ * (whittleDiag n f)⁻¹ * freqDesign X

/-- Unfolding equation for `whittlePrecision`. -/
theorem whittlePrecision_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f : SpecFun) :
    whittlePrecision X f = (freqDesign X)ᵀ * (whittleDiag n f)⁻¹ * freqDesign X := by rfl

/-- Whittle asymptotic covariance matrix `V_{W;n}(f) = (\tilde X_nᵀ D_n(f)⁻¹ \tilde X_n)⁻¹`. -/
def whittleAsympCov {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f : SpecFun) :
    Matrix (Fin r) (Fin r) ℝ :=
  (whittlePrecision X f)⁻¹

/-- Unfolding equation for `whittleAsympCov`. -/
theorem whittleAsympCov_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f : SpecFun) :
    whittleAsympCov X f = (whittlePrecision X f)⁻¹ := by rfl

/-- Whittle pseudo-maximum-likelihood (weighted least squares) estimator
`\hat θ_n(f) = V_{W;n}(f) \tilde X_nᵀ D_n(f)⁻¹ \tilde Z_n ∈ ℝ^r`. -/
def whittlePMLE {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f : SpecFun)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin r) :=
  (whittleAsympCov X f * (freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (freqObs z)

/-- Unfolding equation for `whittlePMLE`. -/
theorem whittlePMLE_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f : SpecFun) :
    whittlePMLE X f = fun z ↦
      (whittleAsympCov X f * (freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (freqObs z) :=
  by rfl

@[simp, grind =]
theorem whittlePMLE_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f : SpecFun)
    (z : EuclideanSpace ℝ (Fin n)) :
    whittlePMLE X f z =
      (whittleAsympCov X f * (freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (freqObs z) :=
  by rfl

/-- Exact frequentist covariance
`V_{0;n} = V_{W;n} \tilde X_nᵀ D_{n,0}⁻¹ \tilde Σ_n D_{n,0}⁻¹ \tilde X_n V_{W;n}`
of the Whittle pseudo-MLE under the true stationary Gaussian innovation law `P₀ⁿ`. -/
def truePMLECov {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f₀ : SpecFun) :
    Matrix (Fin r) (Fin r) ℝ :=
  whittleAsympCov X f₀ * (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ *
    freqTrueCov n f₀ *
    (whittleDiag n f₀)⁻¹ * freqDesign X * whittleAsympCov X f₀

/-- Unfolding equation for `truePMLECov`. -/
theorem truePMLECov_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f₀ : SpecFun) :
    truePMLECov X f₀ =
      whittleAsympCov X f₀ * (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ *
        freqTrueCov n f₀ *
        (whittleDiag n f₀)⁻¹ * freqDesign X * whittleAsympCov X f₀ := by rfl

/-- Parametric concentration ellipsoid
`Θ_n = {θ ∈ Θ : (θ - θ₀)ᵀ S_n (θ - θ₀) ≤ √(λ_min(S_n))}`. -/
def thetaConcSet {r : ℕ} [NeZero r] (Θ : Set (EuclideanSpace ℝ (Fin r)))
    (θ₀ : EuclideanSpace ℝ (Fin r)) (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsHermitian) :
    Set (EuclideanSpace ℝ (Fin r)) :=
  {θ ∈ Θ | ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ ≤ Real.sqrt hS.minEigenvalue}

/-- Unfolding equation for `thetaConcSet`. -/
theorem thetaConcSet_def {r : ℕ} [NeZero r] (Θ : Set (EuclideanSpace ℝ (Fin r)))
    (θ₀ : EuclideanSpace ℝ (Fin r)) (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsHermitian) :
    thetaConcSet Θ θ₀ S hS =
      {θ ∈ Θ | ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ ≤ Real.sqrt hS.minEigenvalue} := by rfl

@[simp, grind =]
theorem mem_thetaConcSet_iff {r : ℕ} [NeZero r] {Θ : Set (EuclideanSpace ℝ (Fin r))}
    {θ₀ θ : EuclideanSpace ℝ (Fin r)} {S : Matrix (Fin r) (Fin r) ℝ} {hS : S.IsHermitian} :
    θ ∈ thetaConcSet Θ θ₀ S hS ↔
      θ ∈ Θ ∧ ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ ≤ Real.sqrt hS.minEigenvalue := by
  rw [thetaConcSet_def]
  rfl

/-- Nuisance spectral concentration neighborhood
`ℋ_n = {f ∈ 𝒞_{τ₀,τ₁} : ‖f - f₀‖_∞ ≤ 1 / log n}`. -/
def nuisanceConcSet (τ₀ τ₁ : ℝ) (f₀ : SpecFun) (n : ℕ) : Set SpecFun :=
  {f ∈ specTruncSet τ₀ τ₁ | ‖f - f₀‖ ≤ 1 / Real.log (n : ℝ)}

/-- Unfolding equation for `nuisanceConcSet`. -/
theorem nuisanceConcSet_def (τ₀ τ₁ : ℝ) (f₀ : SpecFun) (n : ℕ) :
    nuisanceConcSet τ₀ τ₁ f₀ n =
      {f ∈ specTruncSet τ₀ τ₁ | ‖f - f₀‖ ≤ 1 / Real.log (n : ℝ)} := by rfl

@[simp, grind =]
theorem mem_nuisanceConcSet_iff {τ₀ τ₁ : ℝ} {f₀ f : SpecFun} {n : ℕ} :
    f ∈ nuisanceConcSet τ₀ τ₁ f₀ n ↔
      f ∈ specTruncSet τ₀ τ₁ ∧ ‖f - f₀‖ ≤ 1 / Real.log (n : ℝ) := by
  rw [nuisanceConcSet_def]
  rfl

/-- Average squared Hellinger distance
`d_{n,H}^2((θ₀, f₀), (θ, f)) = n⁻¹ ∑_{j=1}^n d_H^2(p_j(· | θ₀, f₀), p_j(· | θ, f))`
across the `n` frequency-domain Whittle coordinate densities. -/
def whittleSemiHellingerSq {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (q₀ q : EuclideanSpace ℝ (Fin r) × SpecFun) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n,
    ProbabilityTheory.densityHellingerSq volume
      (whittleCoordPDFReal X q₀.1 q₀.2 j) (whittleCoordPDFReal X q.1 q.2 j)

/-- Unfolding equation for `whittleSemiHellingerSq`. -/
theorem whittleSemiHellingerSq_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (q₀ q : EuclideanSpace ℝ (Fin r) × SpecFun) :
    whittleSemiHellingerSq X q₀ q =
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        ProbabilityTheory.densityHellingerSq volume
          (whittleCoordPDFReal X q₀.1 q₀.2 j) (whittleCoordPDFReal X q.1 q.2 j) := by rfl

/-- Root average squared Hellinger distance `d_{n,H}((θ₀, f₀), (θ, f))`. -/
def whittleSemiHellingerDist {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (q₀ q : EuclideanSpace ℝ (Fin r) × SpecFun) : ℝ :=
  Real.sqrt (whittleSemiHellingerSq X q₀ q)

/-- Unfolding equation for `whittleSemiHellingerDist`. -/
theorem whittleSemiHellingerDist_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (q₀ q : EuclideanSpace ℝ (Fin r) × SpecFun) :
    whittleSemiHellingerDist X q₀ q = Real.sqrt (whittleSemiHellingerSq X q₀ q) := by rfl

/-- Sample-normalized Whittle KL divergence
`K_n((θ₀, f₀), (θ, f)) = n⁻¹ E_{W;0}[log (p_W^n(Z_n | θ₀, f₀) / p_W^n(Z_n | θ, f))]`.
Note `p_W^n(Z_n | ·)` depends on `Z_n` through `\tilde Z_n = F_n Z_n`, which has law
`whittleFreqLaw X θ₀ f₀` under `P_{W;0}^n`. -/
def whittleKLDensity {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (q₀ q : EuclideanSpace ℝ (Fin r) × SpecFun) : ℝ :=
  (n : ℝ)⁻¹ * ∫ z, Real.log
    (TauCeti.Probability.multivariateGaussianPDFReal
      ((freqDesign X).toEuclideanLin q₀.1) (whittleDiag n q₀.2) z /
    TauCeti.Probability.multivariateGaussianPDFReal
      ((freqDesign X).toEuclideanLin q.1) (whittleDiag n q.2) z)
    ∂whittleFreqLaw X q₀.1 q₀.2

/-- Unfolding equation for `whittleKLDensity`. -/
theorem whittleKLDensity_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (q₀ q : EuclideanSpace ℝ (Fin r) × SpecFun) :
    whittleKLDensity X q₀ q =
      (n : ℝ)⁻¹ * ∫ z, Real.log
        (TauCeti.Probability.multivariateGaussianPDFReal
          ((freqDesign X).toEuclideanLin q₀.1) (whittleDiag n q₀.2) z /
        TauCeti.Probability.multivariateGaussianPDFReal
          ((freqDesign X).toEuclideanLin q.1) (whittleDiag n q.2) z)
        ∂whittleFreqLaw X q₀.1 q₀.2 := by rfl

/-- Sample-normalized Whittle log-likelihood-ratio variance
`V_n((θ₀, f₀), (θ, f)) = n⁻¹ Var_{W;0}[log (p_W^n(Z_n | θ₀, f₀) / p_W^n(Z_n | θ, f))]`. -/
def whittleKLVar {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (q₀ q : EuclideanSpace ℝ (Fin r) × SpecFun) : ℝ :=
  (n : ℝ)⁻¹ * ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.log
    (TauCeti.Probability.multivariateGaussianPDFReal
      ((freqDesign X).toEuclideanLin q₀.1) (whittleDiag n q₀.2) z /
    TauCeti.Probability.multivariateGaussianPDFReal
      ((freqDesign X).toEuclideanLin q.1) (whittleDiag n q.2) z))
    (whittleFreqLaw X q₀.1 q₀.2)

/-- Unfolding equation for `whittleKLVar`. -/
theorem whittleKLVar_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (q₀ q : EuclideanSpace ℝ (Fin r) × SpecFun) :
    whittleKLVar X q₀ q =
      (n : ℝ)⁻¹ * ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.log
        (TauCeti.Probability.multivariateGaussianPDFReal
          ((freqDesign X).toEuclideanLin q₀.1) (whittleDiag n q₀.2) z /
        TauCeti.Probability.multivariateGaussianPDFReal
          ((freqDesign X).toEuclideanLin q.1) (whittleDiag n q.2) z))
        (whittleFreqLaw X q₀.1 q₀.2) := by rfl

/-- KL-type neighborhood `B_n(θ₀, f₀, ε) = {(θ, f) ∈ A_n : K_n < ε^2 ∧ V_n < ε^2}` restricted to a
parameter or sieve subset `A_n`. Passing `A_n = Set.univ ×ˢ specTruncSet τ₀ τ₁` gives the ambient
KL neighborhood in `ℝ^r × 𝒞_{τ₀,τ₁}`. -/
def whittleKLBall {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin r) × SpecFun))
    (q₀ : EuclideanSpace ℝ (Fin r) × SpecFun) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin r) × SpecFun) :=
  {q ∈ A | whittleKLDensity X q₀ q < ε ^ 2 ∧ whittleKLVar X q₀ q < ε ^ 2}

/-- Unfolding equation for `whittleKLBall`. -/
theorem whittleKLBall_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin r) × SpecFun))
    (q₀ : EuclideanSpace ℝ (Fin r) × SpecFun) (ε : ℝ) :
    whittleKLBall X A q₀ ε =
      {q ∈ A | whittleKLDensity X q₀ q < ε ^ 2 ∧ whittleKLVar X q₀ q < ε ^ 2} := by rfl

@[simp, grind =]
theorem mem_whittleKLBall_iff {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    {A : Set (EuclideanSpace ℝ (Fin r) × SpecFun)}
    {q₀ q : EuclideanSpace ℝ (Fin r) × SpecFun} {ε : ℝ} :
    q ∈ whittleKLBall X A q₀ ε ↔
      q ∈ A ∧ whittleKLDensity X q₀ q < ε ^ 2 ∧ whittleKLVar X q₀ q < ε ^ 2 := by
  rw [whittleKLBall_def]
  rfl

/-! ### Standing Model and Prior Assumptions -/

/-- Hermitian symmetry of the real Gram matrix `Mᵀ * M`. -/
theorem isHermitian_gram {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    (Mᵀ * M).IsHermitian :=
  (Matrix.posSemidef_transpose_mul_self M).isHermitian

/-- Assumption on the design matrices: `X_n ∈ ℝ^{n × r}` (`r ≥ 1`) has full column rank `r` for all
sufficiently large `n`, and
`0 < liminf_{n → ∞} n⁻¹ λ_min(X_nᵀ X_n) ≤ limsup_{n → ∞} n⁻¹ λ_max(X_nᵀ X_n) < ∞`
(with explicit `IsBoundedUnder` guards preventing conditional-complete-lattice junk values). -/
def IsDesignMatrixAssump {r : ℕ} [NeZero r] (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ) : Prop :=
  let minSeq : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * (isHermitian_gram (X n)).minEigenvalue
  let maxSeq : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * (isHermitian_gram (X n)).maxEigenvalue
  (∀ᶠ n in atTop, (X n).rank = r) ∧
    IsBoundedUnder (· ≤ ·) atTop maxSeq ∧
    IsCoboundedUnder (· ≥ ·) atTop minSeq ∧
    0 < Filter.liminf minSeq atTop ∧
    Filter.liminf minSeq atTop ≤ Filter.limsup maxSeq atTop

/-- Unfolding equation for `IsDesignMatrixAssump`. -/
theorem isDesignMatrixAssump_def {r : ℕ} [NeZero r]
    (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ) :
    IsDesignMatrixAssump X =
      ((∀ᶠ n in atTop, (X n).rank = r) ∧
        IsBoundedUnder (· ≤ ·) atTop
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * (isHermitian_gram (X n)).maxEigenvalue) ∧
        IsCoboundedUnder (· ≥ ·) atTop
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * (isHermitian_gram (X n)).minEigenvalue) ∧
        0 < Filter.liminf
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * (isHermitian_gram (X n)).minEigenvalue) atTop ∧
        Filter.liminf
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * (isHermitian_gram (X n)).minEigenvalue) atTop ≤
        Filter.limsup
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * (isHermitian_gram (X n)).maxEigenvalue) atTop) := by rfl

/-- Standard regression Gram-matrix convergence condition `\frac{1}{n} X_nᵀ X_n → V ∈ 𝒮_r^+`. -/
def HasDesignGramLimit {r : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  V.PosDef ∧ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ((X n)ᵀ * X n)) atTop (𝓝 V)

/-- Unfolding equation for `HasDesignGramLimit`. -/
theorem hasDesignGramLimit_def {r : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin r) ℝ) :
    HasDesignGramLimit X V =
      (V.PosDef ∧ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ((X n)ᵀ * X n)) atTop (𝓝 V)) := by rfl

@[simp, grind =]
theorem hasDesignGramLimit_iff {r : ℕ} {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin r) ℝ} :
    HasDesignGramLimit X V ↔
      V.PosDef ∧ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ((X n)ᵀ * X n)) atTop (𝓝 V) := by
  rw [hasDesignGramLimit_def]

/-- Spectral density and autocovariance decay assumption at smoothness parameter `a`:
`f₀ : C([0, π], ℝ)` is uniformly bounded and bounded away from `0` (`∃ m M, 0 < m ∧ f₀ ∈ [m, M]`),
`1 < a ≤ 2`, and `∑_{h ≥ 0} |γ₀(h)| h^a < ∞`. -/
def IsSpectralModelAssump (f₀ : SpecFun) (a : ℝ) : Prop :=
  (∃ m M : ℝ, 0 < m ∧ ∀ ω : SpecDom, m ≤ f₀ ω ∧ f₀ ω ≤ M) ∧
    1 < a ∧ a ≤ 2 ∧
    Summable (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)| * (h : ℝ) ^ a)

/-- Unfolding equation for `IsSpectralModelAssump`. -/
theorem isSpectralModelAssump_def (f₀ : SpecFun) (a : ℝ) :
    IsSpectralModelAssump f₀ a =
      ((∃ m M : ℝ, 0 < m ∧ ∀ ω : SpecDom, m ≤ f₀ ω ∧ f₀ ω ≤ M) ∧
        1 < a ∧ a ≤ 2 ∧
        Summable (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)| * (h : ℝ) ^ a)) := by rfl

@[simp, grind =]
theorem isSpectralModelAssump_iff {f₀ : SpecFun} {a : ℝ} :
    IsSpectralModelAssump f₀ a ↔
      (∃ m M : ℝ, 0 < m ∧ ∀ ω : SpecDom, m ≤ f₀ ω ∧ f₀ ω ≤ M) ∧
        1 < a ∧ a ≤ 2 ∧
        Summable (fun h : ℕ ↦ |specAutocov f₀ (h : ℤ)| * (h : ℝ) ^ a) := by
  rw [isSpectralModelAssump_def]

/-- Regression coefficient prior assumption: `πθ` is a probability measure on `ℝ^r` with finite
`ν`-th moment `∫ ‖θ‖^ν dπθ < ∞` for some `ν > 0` and a bounded Lebesgue density `g : ℝ^r → ℝ`
(`0 ≤ g ≤ C`) that is continuous and strictly positive on an open neighborhood of `θ₀`. -/
def IsThetaPriorAssump {r : ℕ} (πθ : Measure (EuclideanSpace ℝ (Fin r)))
    (θ₀ : EuclideanSpace ℝ (Fin r)) : Prop :=
  IsProbabilityMeasure πθ ∧
    (∃ ν : ℝ, 0 < ν ∧ Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦ ‖θ‖ ^ ν) πθ) ∧
    ∃ (g : EuclideanSpace ℝ (Fin r) → ℝ) (C : ℝ) (U : Set (EuclideanSpace ℝ (Fin r))),
      Measurable g ∧ 0 < C ∧ (∀ θ, 0 ≤ g θ ∧ g θ ≤ C) ∧
      πθ = volume.withDensity (fun θ ↦ ENNReal.ofReal (g θ)) ∧
      IsOpen U ∧ θ₀ ∈ U ∧ ContinuousOn g U ∧ ∀ θ ∈ U, 0 < g θ

/-- Unfolding equation for `IsThetaPriorAssump`. -/
theorem isThetaPriorAssump_def {r : ℕ} (πθ : Measure (EuclideanSpace ℝ (Fin r)))
    (θ₀ : EuclideanSpace ℝ (Fin r)) :
    IsThetaPriorAssump πθ θ₀ =
      (IsProbabilityMeasure πθ ∧
        (∃ ν : ℝ, 0 < ν ∧ Integrable (fun θ : EuclideanSpace ℝ (Fin r) ↦ ‖θ‖ ^ ν) πθ) ∧
        ∃ (g : EuclideanSpace ℝ (Fin r) → ℝ) (C : ℝ) (U : Set (EuclideanSpace ℝ (Fin r))),
          Measurable g ∧ 0 < C ∧ (∀ θ, 0 ≤ g θ ∧ g θ ≤ C) ∧
          πθ = volume.withDensity (fun θ ↦ ENNReal.ofReal (g θ)) ∧
          IsOpen U ∧ θ₀ ∈ U ∧ ContinuousOn g U ∧ ∀ θ ∈ U, 0 < g θ) := by rfl

/-- Gamma-process hyperparameter assumption: measurable functions `α, β : ℝ → ℝ` taking values in
`(0, ∞)` on `[0, π]` and bounded a.e. with respect to Lebesgue measure on `[0, π]` between
positive constants `0 < g₀ ≤ g₁`. -/
def IsGammaProcessAssump (α β : ℝ → ℝ) : Prop :=
  Measurable α ∧ Measurable β ∧
    (∀ x ∈ Set.Icc (0 : ℝ) Real.pi, 0 < α x ∧ 0 < β x) ∧
    ∃ g₀ g₁ : ℝ, 0 < g₀ ∧ g₀ ≤ g₁ ∧
      ∀ᵐ x ∂specBaseMeasure, (g₀ ≤ α x ∧ α x ≤ g₁) ∧ (g₀ ≤ β x ∧ β x ≤ g₁)

/-- Unfolding equation for `IsGammaProcessAssump`. -/
theorem isGammaProcessAssump_def (α β : ℝ → ℝ) :
    IsGammaProcessAssump α β =
      (Measurable α ∧ Measurable β ∧
        (∀ x ∈ Set.Icc (0 : ℝ) Real.pi, 0 < α x ∧ 0 < β x) ∧
        ∃ g₀ g₁ : ℝ, 0 < g₀ ∧ g₀ ≤ g₁ ∧
          ∀ᵐ x ∂specBaseMeasure, (g₀ ≤ α x ∧ α x ≤ g₁) ∧ (g₀ ≤ β x ∧ β x ≤ g₁)) := by rfl

/-- Bernstein polynomial degree prior assumption: `p : ℕ → ℝ` is a probability mass function
supported on positive degrees `j ≥ 1` (`p 0 = 0`, `∑' j, p j = 1`) satisfying
`A₁ exp(-κ₁ j log j) ≤ p(j) ≤ A₂ exp(-κ₂ j)` for all `j ≥ 1`. -/
def IsDegreePriorAssump (p : ℕ → ℝ) : Prop :=
  p 0 = 0 ∧ (∀ j : ℕ, 0 ≤ p j) ∧ Summable p ∧ (∑' j : ℕ, p j) = 1 ∧
    ∃ A₁ A₂ κ₁ κ₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
      ∀ j : ℕ, 1 ≤ j →
        A₁ * Real.exp (-κ₁ * (j : ℝ) * Real.log (j : ℝ)) ≤ p j ∧
          p j ≤ A₂ * Real.exp (-κ₂ * (j : ℝ))

/-- Unfolding equation for `IsDegreePriorAssump`. -/
theorem isDegreePriorAssump_def (p : ℕ → ℝ) :
    IsDegreePriorAssump p =
      (p 0 = 0 ∧ (∀ j : ℕ, 0 ≤ p j) ∧ Summable p ∧ (∑' j : ℕ, p j) = 1 ∧
        ∃ A₁ A₂ κ₁ κ₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
          ∀ j : ℕ, 1 ≤ j →
            A₁ * Real.exp (-κ₁ * (j : ℝ) * Real.log (j : ℝ)) ≤ p j ∧
              p j ≤ A₂ * Real.exp (-κ₂ * (j : ℝ))) := by rfl

/-- Combined standing hypotheses of the semiparametric linear-model Bernstein–von Mises theorem
(with the `specLipNorm f₀ < τ₁` interior condition documented in
`README.md#formalization-notes`). -/
structure HasBvMLinearModelSetup {r : ℕ} [NeZero r]
    (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun) (a : ℝ)
    (πθ : Measure (EuclideanSpace ℝ (Fin r)))
    (α β : ℝ → ℝ) (p : ℕ → ℝ) (τ₀ τ₁ : ℝ) : Prop where
  /-- Design matrix rank and extreme-eigenvalue scaling assumption. -/
  design : IsDesignMatrixAssump X
  /-- True spectral density positivity, boundedness, and autocovariance decay assumption. -/
  spectral : IsSpectralModelAssump f₀ a
  /-- Strict positivity of lower truncation threshold `τ₀ > 0`. -/
  tau_zero_pos : 0 < τ₀
  /-- Strict lower margin `τ₀ < f₀(ω)` on `[0, π]`. -/
  tau_zero_lt_f : ∀ ω : SpecDom, τ₀ < f₀ ω
  /-- Strict upper Lipschitz-norm margin `‖f₀‖_L < τ₁` (see `README.md#formalization-notes`; implies
  `max f₀ < τ₁`). -/
  lipNorm_lt_tau_one : specLipNorm f₀ < τ₁
  /-- Regression coefficient prior regularity and moment assumption. -/
  thetaPrior : IsThetaPriorAssump πθ θ₀
  /-- Gamma process hyperparameter boundedness assumption. -/
  gammaPrior : IsGammaProcessAssump α β
  /-- Bernstein polynomial degree prior tail-bound assumption. -/
  degreePrior : IsDegreePriorAssump p

end Papers.arxiv_2409_16207
