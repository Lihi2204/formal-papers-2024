module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Carini, Isabella Furci, Sara
   Sommariva, "Sparse optimization for estimating the cross-power spectrum in linear inverse
   models : from theory to the application in brain connectivity", arXiv:2411.19225 (v1),
   https://arxiv.org/abs/2411.19225. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Independence.Integration

/-!
# Cross-Power Spectrum and Linear Forward Modeling

This module formalizes the continuous-time multivariate cross-power spectrum and linear forward
modeling framework from Section 2 of Carini, Furci, and Sommariva (`arXiv:2411.19225v1`), proved
under standard Lean axioms.

## Main declarations

- `IsStationaryZeroMean`: second-order stationarity and standing zero-mean condition for a
  continuous-time real-valued multivariate process $X : \mathbb{R} \to \Omega \to (\iota \to
  \mathbb{R})$.
- `crossCovariance`, `autoCovariance`: lag-$\tau$ cross-covariance and auto-covariance matrices,
  with transpose-negation symmetry `autoCovariance_transpose_neg` and second-moment representation
  `crossCovariance_apply_eq_integral_mul`.
- `crossPowerSpectrum`, `autoPowerSpectrum`: componentwise Fourier transform of the covariance
  matrix function, with `autoPowerSpectrum_isHermitian`.
- `linearForwardProcess`, `isStationaryZeroMean_linearForwardProcess`,
  `autoCovariance_linearForwardProcess`, `integrable_autoCovariance_linearForwardProcess`,
  `autoPowerSpectrum_linearForwardProcess`: linear mixture forward model $Y(t) = G X(t) + E(t)$
  with independent additive noise.
- `vec_autoPowerSpectrum_linearForwardProcess`, `fwdBlockMatrix`, `realImagVec`,
  `fwdBlockMatrix_mulVec_realImagVec_add`: Kronecker vectorization and real/imaginary block
  splitting of the forward model, plus symmetry and antisymmetry of real and imaginary parts
  (`isSymm_map_re_autoPowerSpectrum`, `transpose_map_im_autoPowerSpectrum`).
- `WitnessSampleSpace`, `witnessMeasure`, `witnessSignalProcess`, `witnessNoiseProcess`,
  `witnessForwardMatrix`, `exists_joint_nonvacuity_witness`: joint non-vacuity witness built
  from phase-randomized Rademacher processes.

## Source correspondence

Corresponds to `template.tex` Section `\label{sec:problem}`:

- Standing zero-mean and stationarity assumptions: `IsStationaryZeroMean`,
  `isStationaryZeroMean_def`, `isStationaryZeroMean_iff`.
- `\label{def:cps}` and the auto-power spectrum remark: `crossCovariance`, `autoCovariance`,
  `crossPowerSpectrum`, `autoPowerSpectrum`, `autoPowerSpectrum_isHermitian`.
- `\label{teo:fwd_model}` and `\eqref{eq:fwd}`–`\eqref{eq:fwd_matrix}`: `linearForwardProcess`,
  `isStationaryZeroMean_linearForwardProcess`, `autoCovariance_linearForwardProcess`,
  `integrable_autoCovariance_linearForwardProcess`, `autoPowerSpectrum_linearForwardProcess`.
- `\eqref{eq:fwd_vec}`, `\eqref{eq:fwd_vec2}`, and the Hermitian real/imaginary symmetry remark:
  `vec_autoPowerSpectrum_linearForwardProcess`, `fwdBlockMatrix`, `realImagVec`,
  `fwdBlockMatrix_mulVec_realImagVec_add`, `isSymm_map_re_of_isHermitian`,
  `transpose_map_im_of_isHermitian`, `isSymm_map_re_autoPowerSpectrum`,
  `transpose_map_im_autoPowerSpectrum`.

## Formalization Notes

None.
-/

@[expose] public section

open ComplexConjugate MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix ProbabilityTheory

namespace Papers.arxiv_2411_19225

/-! ### Stationary zero-mean processes and covariance matrices -/

section StationaryProcesses

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- A continuous-time real-valued multivariate process $X : \mathbb{R} \to \Omega \to (\iota \to
\mathbb{R})$ is second-order stationary with zero mean wrt $\mu$ if every coordinate at every
time belongs to $L^2(\mu)$, has zero expectation, and has time-shift-invariant covariances. -/
def IsStationaryZeroMean (X : ℝ → Ω → (ι → ℝ)) (μ : Measure Ω) : Prop :=
  (∀ (t : ℝ) (j : ι), MemLp (fun ω ↦ X t ω j) 2 μ) ∧
    (∀ (t : ℝ) (j : ι), ∫ ω, X t ω j ∂μ = 0) ∧
    (∀ (t s : ℝ) (j k : ι),
      cov[fun ω ↦ X t ω j, fun ω ↦ X s ω k; μ] =
        cov[fun ω ↦ X 0 ω j, fun ω ↦ X (s - t) ω k; μ])

/-- Definitional equality for `IsStationaryZeroMean`. -/
lemma isStationaryZeroMean_def (X : ℝ → Ω → (ι → ℝ)) (μ : Measure Ω) :
    IsStationaryZeroMean X μ =
      ((∀ (t : ℝ) (j : ι), MemLp (fun ω ↦ X t ω j) 2 μ) ∧
        (∀ (t : ℝ) (j : ι), ∫ ω, X t ω j ∂μ = 0) ∧
        (∀ (t s : ℝ) (j k : ι),
          cov[fun ω ↦ X t ω j, fun ω ↦ X s ω k; μ] =
            cov[fun ω ↦ X 0 ω j, fun ω ↦ X (s - t) ω k; μ])) :=
  rfl

/-- Equivalence characterization for `IsStationaryZeroMean`. -/
@[simp, grind =]
lemma isStationaryZeroMean_iff {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω} :
    IsStationaryZeroMean X μ ↔
      (∀ (t : ℝ) (j : ι), MemLp (fun ω ↦ X t ω j) 2 μ) ∧
        (∀ (t : ℝ) (j : ι), ∫ ω, X t ω j ∂μ = 0) ∧
        (∀ (t s : ℝ) (j k : ι),
          cov[fun ω ↦ X t ω j, fun ω ↦ X s ω k; μ] =
            cov[fun ω ↦ X 0 ω j, fun ω ↦ X (s - t) ω k; μ]) :=
  Iff.rfl

/-- Every coordinate at every time of a stationary zero-mean process lies in $L^2(\mu)$. -/
lemma IsStationaryZeroMean.memLp {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω}
    (hX : IsStationaryZeroMean X μ) (t : ℝ) (j : ι) :
    MemLp (fun ω ↦ X t ω j) 2 μ :=
  hX.1 t j

/-- Every coordinate at every time of a stationary zero-mean process has zero expectation. -/
lemma IsStationaryZeroMean.integral_eq_zero {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω}
    (hX : IsStationaryZeroMean X μ) (t : ℝ) (j : ι) :
    ∫ ω, X t ω j ∂μ = 0 :=
  hX.2.1 t j

/-- Covariance of a stationary zero-mean process depends only on the time lag $s - t$. -/
lemma IsStationaryZeroMean.cov_eq {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω}
    (hX : IsStationaryZeroMean X μ) (t s : ℝ) (j k : ι) :
    cov[fun ω ↦ X t ω j, fun ω ↦ X s ω k; μ] =
      cov[fun ω ↦ X 0 ω j, fun ω ↦ X (s - t) ω k; μ] :=
  hX.2.2 t s j k

/-- Pulling a stationary zero-mean process back along a measure-preserving map preserves
`IsStationaryZeroMean`. -/
theorem isStationaryZeroMean_comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {p : Ω → Ω'} (hp : MeasurePreserving p μ ν)
    {X : ℝ → Ω' → (ι → ℝ)} (hX : IsStationaryZeroMean X ν) :
    IsStationaryZeroMean (fun t ω ↦ X t (p ω)) μ := by
  refine ⟨fun t j ↦ (hX.memLp t j).comp_measurePreserving hp, fun t j ↦ ?_, fun t s j k ↦ ?_⟩
  · have hm := (hX.memLp t j).aestronglyMeasurable
    rw [← hp.map_eq] at hm
    have hint : ∫ ω, X t (p ω) j ∂μ = ∫ ω', X t ω' j ∂ν := by
      rw [← hp.map_eq, integral_map hp.aemeasurable hm]
    exact hint.trans (hX.integral_eq_zero t j)
  · have hm1 := (hX.memLp t j).aestronglyMeasurable
    have hm2 := (hX.memLp s k).aestronglyMeasurable
    have hm3 := (hX.memLp 0 j).aestronglyMeasurable
    have hm4 := (hX.memLp (s - t) k).aestronglyMeasurable
    rw [← hp.map_eq] at hm1 hm2 hm3 hm4
    have hcov1 : cov[fun ω ↦ X t (p ω) j, fun ω ↦ X s (p ω) k; μ] =
        cov[fun ω' ↦ X t ω' j, fun ω' ↦ X s ω' k; ν] := by
      rw [← hp.map_eq, covariance_map_fun hm1 hm2 hp.aemeasurable]
    have hcov2 : cov[fun ω ↦ X 0 (p ω) j, fun ω ↦ X (s - t) (p ω) k; μ] =
        cov[fun ω' ↦ X 0 ω' j, fun ω' ↦ X (s - t) ω' k; ν] := by
      rw [← hp.map_eq, covariance_map_fun hm3 hm4 hp.aemeasurable]
    rw [hcov1, hcov2, hX.cov_eq t s j k]

end StationaryProcesses

section CrossAndAutoCovariance

variable {ι₁ ι₂ ι Ω : Type*} [MeasurableSpace Ω]

/-- Lag-$\tau$ cross-covariance matrix $\Gamma^{XE}(\tau)$ whose $(j, k)$-entry is
$\mathrm{Cov}_\mu(X_j(0), E_k(\tau))$. -/
noncomputable def crossCovariance (X : ℝ → Ω → (ι₁ → ℝ)) (E : ℝ → Ω → (ι₂ → ℝ))
    (μ : Measure Ω) (τ : ℝ) : Matrix ι₁ ι₂ ℝ :=
  Matrix.of fun j k ↦ cov[fun ω ↦ X 0 ω j, fun ω ↦ E τ ω k; μ]

/-- Definitional equality for `crossCovariance`. -/
lemma crossCovariance_def (X : ℝ → Ω → (ι₁ → ℝ)) (E : ℝ → Ω → (ι₂ → ℝ))
    (μ : Measure Ω) (τ : ℝ) :
    crossCovariance X E μ τ =
      Matrix.of fun j k ↦ cov[fun ω ↦ X 0 ω j, fun ω ↦ E τ ω k; μ] :=
  rfl

/-- Entrywise evaluation of `crossCovariance`. -/
@[simp, grind =]
lemma crossCovariance_apply (X : ℝ → Ω → (ι₁ → ℝ)) (E : ℝ → Ω → (ι₂ → ℝ))
    (μ : Measure Ω) (τ : ℝ) (j : ι₁) (k : ι₂) :
    crossCovariance X E μ τ j k = cov[fun ω ↦ X 0 ω j, fun ω ↦ E τ ω k; μ] :=
  rfl

/-- Lag-$\tau$ auto-covariance matrix $\Gamma^X(\tau) := \Gamma^{XX}(\tau)$. -/
noncomputable def autoCovariance (X : ℝ → Ω → (ι → ℝ)) (μ : Measure Ω) (τ : ℝ) :
    Matrix ι ι ℝ :=
  crossCovariance X X μ τ

/-- Definitional equality for `autoCovariance`. -/
lemma autoCovariance_def (X : ℝ → Ω → (ι → ℝ)) (μ : Measure Ω) (τ : ℝ) :
    autoCovariance X μ τ = crossCovariance X X μ τ :=
  rfl

/-- Entrywise evaluation of `autoCovariance`. -/
@[simp, grind =]
lemma autoCovariance_apply (X : ℝ → Ω → (ι → ℝ)) (μ : Measure Ω) (τ : ℝ) (j k : ι) :
    autoCovariance X μ τ j k = cov[fun ω ↦ X 0 ω j, fun ω ↦ X τ ω k; μ] :=
  rfl

/-- Transpose-negation symmetry for the auto-covariance matrix of a stationary zero-mean process:
$\Gamma^X(-\tau)^\top = \Gamma^X(\tau)$. -/
theorem autoCovariance_transpose_neg {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω}
    (hX : IsStationaryZeroMean X μ) (τ : ℝ) :
    (autoCovariance X μ (-τ))ᵀ = autoCovariance X μ τ := by
  ext j k
  rw [Matrix.transpose_apply, autoCovariance_apply, autoCovariance_apply,
    covariance_comm, hX.cov_eq (-τ) 0 j k, sub_neg_eq_add, zero_add]

/-- Negating the lag of the auto-covariance matrix transposes it:
$\Gamma^X(-\tau) = \Gamma^X(\tau)^\top$. -/
theorem autoCovariance_neg_eq_transpose {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω}
    (hX : IsStationaryZeroMean X μ) (τ : ℝ) :
    autoCovariance X μ (-τ) = (autoCovariance X μ τ)ᵀ := by
  rw [← autoCovariance_transpose_neg hX (-τ), neg_neg]

/-- Under zero mean and finite second moments on a probability space, the $(j, k)$-entry of
`crossCovariance X E μ τ` equals the raw second moment $\mathbb{E}[X_j(0) E_k(\tau)]$. -/
theorem crossCovariance_apply_eq_integral_mul {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)} {τ : ℝ} {j : ι₁} {k : ι₂}
    (hX_L2 : MemLp (fun ω ↦ X 0 ω j) 2 μ) (hE_L2 : MemLp (fun ω ↦ E τ ω k) 2 μ)
    (hX_mean : ∫ ω, X 0 ω j ∂μ = 0) (hE_mean : ∫ ω, E τ ω k ∂μ = 0) :
    crossCovariance X E μ τ j k = ∫ ω, X 0 ω j * E τ ω k ∂μ := by
  rw [crossCovariance_apply, covariance_eq_sub hX_L2 hE_L2]
  change (∫ ω, X 0 ω j * E τ ω k ∂μ) - (∫ ω, X 0 ω j ∂μ) * (∫ ω, E τ ω k ∂μ) =
    ∫ ω, X 0 ω j * E τ ω k ∂μ
  rw [hX_mean, hE_mean, zero_mul, sub_zero]

/-- Stationary zero-mean specialization of `crossCovariance_apply_eq_integral_mul`. -/
theorem crossCovariance_apply_eq_integral_mul_of_stationary {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)} (hX : IsStationaryZeroMean X μ)
    (hE : IsStationaryZeroMean E μ) (τ : ℝ) (j : ι₁) (k : ι₂) :
    crossCovariance X E μ τ j k = ∫ ω, X 0 ω j * E τ ω k ∂μ :=
  crossCovariance_apply_eq_integral_mul (hX.memLp 0 j) (hE.memLp τ k)
    (hX.integral_eq_zero 0 j) (hE.integral_eq_zero τ k)

/-- Independence of processes forces their cross-covariance matrix to vanish at every lag. -/
theorem crossCovariance_eq_zero_of_indepFun {μ : Measure Ω}
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)}
    (hX : IsStationaryZeroMean X μ) (hE : IsStationaryZeroMean E μ)
    (hXE : IndepFun (fun ω (t : ℝ) ↦ X t ω) (fun ω (t : ℝ) ↦ E t ω) μ) (τ : ℝ) :
    crossCovariance X E μ τ = 0 := by
  ext j k
  rw [crossCovariance_apply, Matrix.zero_apply]
  have hind : IndepFun (fun ω ↦ X 0 ω j) (fun ω ↦ E τ ω k) μ :=
    hXE.comp ((measurable_pi_apply j).comp (measurable_pi_apply 0))
      ((measurable_pi_apply k).comp (measurable_pi_apply τ))
  exact hind.covariance_eq_zero (hX.memLp 0 j) (hE.memLp τ k)

/-- Pulling a process back along a measure-preserving map preserves `autoCovariance`. -/
theorem autoCovariance_comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {p : Ω → Ω'} (hp : MeasurePreserving p μ ν)
    {X : ℝ → Ω' → (ι → ℝ)} (hX : IsStationaryZeroMean X ν) (τ : ℝ) :
    autoCovariance (fun t ω ↦ X t (p ω)) μ τ = autoCovariance X ν τ := by
  ext j k
  have hm1 := (hX.memLp 0 j).aestronglyMeasurable
  have hm2 := (hX.memLp τ k).aestronglyMeasurable
  rw [← hp.map_eq] at hm1 hm2
  rw [autoCovariance_apply, autoCovariance_apply, ← hp.map_eq,
    covariance_map_fun hm1 hm2 hp.aemeasurable]

end CrossAndAutoCovariance

/-! ### Cross-power spectrum and Hermitian symmetry -/

section CrossAndAutoPowerSpectrum

variable {ι₁ ι₂ ι Ω : Type*} [MeasurableSpace Ω]

/-- Componentwise Fourier transform defining the cross-power spectrum $S^{XE}(f)$ of two
processes $X$ and $E$ wrt $\mu$. -/
noncomputable def crossPowerSpectrum (X : ℝ → Ω → (ι₁ → ℝ)) (E : ℝ → Ω → (ι₂ → ℝ))
    (μ : Measure Ω) (f : ℝ) : Matrix ι₁ ι₂ ℂ :=
  Matrix.of fun j k ↦
    ∫ τ : ℝ, ((crossCovariance X E μ τ j k : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * f * τ)

/-- Definitional equality for `crossPowerSpectrum`. -/
lemma crossPowerSpectrum_def (X : ℝ → Ω → (ι₁ → ℝ)) (E : ℝ → Ω → (ι₂ → ℝ))
    (μ : Measure Ω) (f : ℝ) :
    crossPowerSpectrum X E μ f =
      Matrix.of fun j k ↦
        ∫ τ : ℝ, ((crossCovariance X E μ τ j k : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * f * τ) :=
  rfl

/-- Entrywise evaluation of `crossPowerSpectrum`. -/
@[simp, grind =]
lemma crossPowerSpectrum_apply (X : ℝ → Ω → (ι₁ → ℝ)) (E : ℝ → Ω → (ι₂ → ℝ))
    (μ : Measure Ω) (f : ℝ) (j : ι₁) (k : ι₂) :
    crossPowerSpectrum X E μ f j k =
      ∫ τ : ℝ, ((crossCovariance X E μ τ j k : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * f * τ) :=
  rfl

/-- Auto-power spectrum $S^X(f) := S^{XX}(f)$ of a process $X$ wrt $\mu$. -/
noncomputable def autoPowerSpectrum (X : ℝ → Ω → (ι → ℝ)) (μ : Measure Ω) (f : ℝ) :
    Matrix ι ι ℂ :=
  crossPowerSpectrum X X μ f

/-- Definitional equality for `autoPowerSpectrum`. -/
lemma autoPowerSpectrum_def (X : ℝ → Ω → (ι → ℝ)) (μ : Measure Ω) (f : ℝ) :
    autoPowerSpectrum X μ f = crossPowerSpectrum X X μ f :=
  rfl

/-- Entrywise evaluation of `autoPowerSpectrum`. -/
@[simp, grind =]
lemma autoPowerSpectrum_apply (X : ℝ → Ω → (ι → ℝ)) (μ : Measure Ω) (f : ℝ) (j k : ι) :
    autoPowerSpectrum X μ f j k =
      ∫ τ : ℝ, ((autoCovariance X μ τ j k : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * f * τ) :=
  rfl

/-- Multiplying an integrable real-valued function on $\mathbb{R}$ by the Fourier kernel
$\tau \mapsto e^{-2\pi i f \tau}$ yields a Bochner-integrable complex-valued function. -/
theorem integrable_real_mul_fourierExp {g : ℝ → ℝ} (hg : Integrable g volume) (f : ℝ) :
    Integrable (fun τ : ℝ ↦ (g τ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * f * τ)) volume := by
  have hcont_exp : Continuous fun τ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * f * τ) := by
    fun_prop
  have hm : AEStronglyMeasurable
      (fun τ : ℝ ↦ (g τ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * f * τ)) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
      hcont_exp.aestronglyMeasurable
  refine hg.mono hm (ae_of_all _ fun τ ↦ ?_)
  have hexp_eq : Complex.exp (-2 * Real.pi * Complex.I * f * τ) =
      Complex.exp (((-2 * Real.pi * f * τ : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

/-- Integrability of the $(j, k)$-integrand of `crossPowerSpectrum` follows from integrability of
$\tau \mapsto \Gamma_{jk}^{XE}(\tau)$. -/
theorem integrable_crossCovariance_mul_fourierExp {X : ℝ → Ω → (ι₁ → ℝ)}
    {E : ℝ → Ω → (ι₂ → ℝ)} {μ : Measure Ω} {j : ι₁} {k : ι₂}
    (h_int : Integrable (fun τ : ℝ ↦ crossCovariance X E μ τ j k) volume) (f : ℝ) :
    Integrable (fun τ : ℝ ↦ ((crossCovariance X E μ τ j k : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * f * τ)) volume :=
  integrable_real_mul_fourierExp h_int f

/-- Integrability of the $(j, k)$-integrand of `autoPowerSpectrum` follows from integrability of
$\tau \mapsto \Gamma_{jk}^X(\tau)$. -/
theorem integrable_autoCovariance_mul_fourierExp {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω}
    {j k : ι} (h_int : Integrable (fun τ : ℝ ↦ autoCovariance X μ τ j k) volume) (f : ℝ) :
    Integrable (fun τ : ℝ ↦ ((autoCovariance X μ τ j k : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * f * τ)) volume :=
  integrable_real_mul_fourierExp h_int f

/-- The auto-power spectrum matrix $S^X(f)$ of any stationary zero-mean process is Hermitian. -/
theorem autoPowerSpectrum_isHermitian {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω}
    (hX : IsStationaryZeroMean X μ) (f : ℝ) :
    (autoPowerSpectrum X μ f).IsHermitian := by
  refine Matrix.IsHermitian.ext fun j k ↦ ?_
  rw [autoPowerSpectrum_apply, autoPowerSpectrum_apply, Complex.star_def, ← integral_conj]
  have hconj : (fun τ : ℝ ↦ conj (((autoCovariance X μ τ k j : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * f * τ))) =
      fun τ : ℝ ↦ ((autoCovariance X μ τ k j : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * f * (-τ)) := by
    ext τ
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj]
  have hneg : (∫ τ : ℝ, ((autoCovariance X μ τ k j : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * f * (-τ))) =
      ∫ τ : ℝ, ((autoCovariance X μ (-τ) k j : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * f * τ) := by
    have hme : MeasurableEmbedding fun τ : ℝ ↦ -τ :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    have hmap := hme.integral_map (μ := volume) fun τ : ℝ ↦
      ((autoCovariance X μ (-τ) k j : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * f * τ)
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
    simpa only [Function.comp_def, Complex.ofReal_neg, neg_neg] using hmap.symm
  rw [hneg]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  have htr : autoCovariance X μ (-τ) k j = autoCovariance X μ τ j k := by
    rw [← Matrix.transpose_apply (autoCovariance X μ (-τ)) j k,
      autoCovariance_transpose_neg hX τ]
  rw [htr]

/-- Pulling a stationary zero-mean process back along a measure-preserving map preserves
`autoPowerSpectrum`. -/
theorem autoPowerSpectrum_comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {p : Ω → Ω'} (hp : MeasurePreserving p μ ν)
    {X : ℝ → Ω' → (ι → ℝ)} (hX : IsStationaryZeroMean X ν) (f : ℝ) :
    autoPowerSpectrum (fun t ω ↦ X t (p ω)) μ f = autoPowerSpectrum X ν f := by
  ext j k
  simp_rw [autoPowerSpectrum_apply, autoCovariance_comp_measurePreserving hp hX]

end CrossAndAutoPowerSpectrum

/-! ### Linear forward model in covariance and spectral domains -/

section LinearForwardProcessDef

variable {ι₁ ι₂ Ω : Type*} [Fintype ι₁]

/-- Linear forward mixture process $Y(t) = G X(t) + E(t)$ combining a source process $X$ through
leadfield matrix $G$ and additive noise $E$. -/
def linearForwardProcess (G : Matrix ι₂ ι₁ ℝ) (X : ℝ → Ω → (ι₁ → ℝ))
    (E : ℝ → Ω → (ι₂ → ℝ)) (t : ℝ) (ω : Ω) : ι₂ → ℝ :=
  G *ᵥ X t ω + E t ω

/-- Definitional equality for `linearForwardProcess`. -/
lemma linearForwardProcess_def (G : Matrix ι₂ ι₁ ℝ) (X : ℝ → Ω → (ι₁ → ℝ))
    (E : ℝ → Ω → (ι₂ → ℝ)) (t : ℝ) (ω : Ω) :
    linearForwardProcess G X E t ω = G *ᵥ X t ω + E t ω :=
  rfl

/-- Pointwise evaluation of `linearForwardProcess`. -/
@[simp, grind =]
lemma linearForwardProcess_apply (G : Matrix ι₂ ι₁ ℝ) (X : ℝ → Ω → (ι₁ → ℝ))
    (E : ℝ → Ω → (ι₂ → ℝ)) (t : ℝ) (ω : Ω) (a : ι₂) :
    linearForwardProcess G X E t ω a = (∑ j : ι₁, G a j * X t ω j) + E t ω a := by
  simp only [linearForwardProcess, Pi.add_apply, Matrix.mulVec, dotProduct]

end LinearForwardProcessDef

section LinearForwardModel

variable {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [MeasurableSpace Ω]

private lemma memLp_linearForwardProcess_coord {μ : Measure Ω}
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)}
    (hX : IsStationaryZeroMean X μ) (hE : IsStationaryZeroMean E μ)
    (G : Matrix ι₂ ι₁ ℝ) (t : ℝ) (a : ι₂) :
    MemLp (fun ω ↦ linearForwardProcess G X E t ω a) 2 μ := by
  have heq : (fun ω ↦ ∑ j : ι₁, G a j * X t ω j) = ∑ j : ι₁, fun ω ↦ G a j * X t ω j := by
    ext ω
    simp only [Finset.sum_apply]
  have hsum : MemLp (fun ω ↦ ∑ j : ι₁, G a j * X t ω j) 2 μ := by
    rw [heq]
    exact memLp_finsetSum' (Finset.univ : Finset ι₁) fun j _ ↦ (hX.memLp t j).const_mul (G a j)
  change MemLp ((fun ω ↦ ∑ j : ι₁, G a j * X t ω j) + fun ω ↦ E t ω a) 2 μ
  exact hsum.add (hE.memLp t a)

private lemma cov_linearForwardProcess_expand {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)}
    (hX : IsStationaryZeroMean X μ) (hE : IsStationaryZeroMean E μ)
    (hXE : IndepFun (fun ω (t : ℝ) ↦ X t ω) (fun ω (t : ℝ) ↦ E t ω) μ)
    (G : Matrix ι₂ ι₁ ℝ) (t s : ℝ) (a b : ι₂) :
    cov[fun ω ↦ linearForwardProcess G X E t ω a,
        fun ω ↦ linearForwardProcess G X E s ω b; μ] =
      (∑ j : ι₁, ∑ k : ι₁, G a j * G b k *
          cov[fun ω ↦ X t ω j, fun ω ↦ X s ω k; μ]) +
        cov[fun ω ↦ E t ω a, fun ω ↦ E s ω b; μ] := by
  have hX_L2 : ∀ j : ι₁, MemLp (fun ω ↦ G a j * X t ω j) 2 μ := fun j ↦
    (hX.memLp t j).const_mul (G a j)
  have hX_L2' : ∀ k : ι₁, MemLp (fun ω ↦ G b k * X s ω k) 2 μ := fun k ↦
    (hX.memLp s k).const_mul (G b k)
  have heq1 : (fun ω ↦ ∑ j : ι₁, G a j * X t ω j) = ∑ j : ι₁, fun ω ↦ G a j * X t ω j := by
    ext ω
    simp only [Finset.sum_apply]
  have heq2 : (fun ω ↦ ∑ k : ι₁, G b k * X s ω k) = ∑ k : ι₁, fun ω ↦ G b k * X s ω k := by
    ext ω
    simp only [Finset.sum_apply]
  have hS1 : MemLp (fun ω ↦ ∑ j : ι₁, G a j * X t ω j) 2 μ := by
    rw [heq1]
    exact memLp_finsetSum' (Finset.univ : Finset ι₁) fun j _ ↦ hX_L2 j
  have hS2 : MemLp (fun ω ↦ ∑ k : ι₁, G b k * X s ω k) 2 μ := by
    rw [heq2]
    exact memLp_finsetSum' (Finset.univ : Finset ι₁) fun k _ ↦ hX_L2' k
  have hsplit :
      cov[fun ω ↦ (∑ j : ι₁, G a j * X t ω j) + E t ω a,
          fun ω ↦ (∑ k : ι₁, G b k * X s ω k) + E s ω b; μ] =
        (cov[fun ω ↦ ∑ j : ι₁, G a j * X t ω j,
            fun ω ↦ ∑ k : ι₁, G b k * X s ω k; μ] +
          cov[fun ω ↦ ∑ j : ι₁, G a j * X t ω j, fun ω ↦ E s ω b; μ]) +
        (cov[fun ω ↦ E t ω a, fun ω ↦ ∑ k : ι₁, G b k * X s ω k; μ] +
          cov[fun ω ↦ E t ω a, fun ω ↦ E s ω b; μ]) := by
    rw [show (fun ω ↦ (∑ j : ι₁, G a j * X t ω j) + E t ω a) =
        (fun ω ↦ ∑ j : ι₁, G a j * X t ω j) + (fun ω ↦ E t ω a) from rfl,
      show (fun ω ↦ (∑ k : ι₁, G b k * X s ω k) + E s ω b) =
        (fun ω ↦ ∑ k : ι₁, G b k * X s ω k) + (fun ω ↦ E s ω b) from rfl,
      covariance_add_left hS1 (hE.memLp t a) (hS2.add (hE.memLp s b)),
      covariance_add_right hS1 hS2 (hE.memLp s b),
      covariance_add_right (hE.memLp t a) hS2 (hE.memLp s b)]
  have hcross1 : cov[fun ω ↦ ∑ j : ι₁, G a j * X t ω j, fun ω ↦ E s ω b; μ] = 0 := by
    rw [covariance_fun_sum_left hX_L2 (hE.memLp s b)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hind : IndepFun (fun ω ↦ X t ω j) (fun ω ↦ E s ω b) μ :=
      hXE.comp ((measurable_pi_apply j).comp (measurable_pi_apply t))
        ((measurable_pi_apply b).comp (measurable_pi_apply s))
    rw [covariance_const_mul_left, hind.covariance_eq_zero (hX.memLp t j) (hE.memLp s b),
      mul_zero]
  have hcross2 : cov[fun ω ↦ E t ω a, fun ω ↦ ∑ k : ι₁, G b k * X s ω k; μ] = 0 := by
    rw [covariance_fun_sum_right hX_L2' (hE.memLp t a)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hind : IndepFun (fun ω ↦ E t ω a) (fun ω ↦ X s ω k) μ :=
      hXE.symm.comp ((measurable_pi_apply a).comp (measurable_pi_apply t))
        ((measurable_pi_apply k).comp (measurable_pi_apply s))
    rw [covariance_const_mul_right, hind.covariance_eq_zero (hE.memLp t a) (hX.memLp s k),
      mul_zero]
  have hmain :
      cov[fun ω ↦ ∑ j : ι₁, G a j * X t ω j,
          fun ω ↦ ∑ k : ι₁, G b k * X s ω k; μ] =
        ∑ j : ι₁, ∑ k : ι₁, G a j * G b k * cov[fun ω ↦ X t ω j, fun ω ↦ X s ω k; μ] := by
    rw [covariance_fun_sum_fun_sum hX_L2 hX_L2']
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  simp_rw [linearForwardProcess_apply]
  rw [hsplit, hcross1, hcross2, add_zero, zero_add, hmain]

/-- The linear mixture process $Y(t) = G X(t) + E(t)$ of independent stationary zero-mean
processes is itself stationary with zero mean. -/
theorem isStationaryZeroMean_linearForwardProcess {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)}
    (hX : IsStationaryZeroMean X μ) (hE : IsStationaryZeroMean E μ)
    (hXE : IndepFun (fun ω (t : ℝ) ↦ X t ω) (fun ω (t : ℝ) ↦ E t ω) μ)
    (G : Matrix ι₂ ι₁ ℝ) :
    IsStationaryZeroMean (linearForwardProcess G X E) μ := by
  refine ⟨memLp_linearForwardProcess_coord hX hE G, fun t a ↦ ?_, fun t s a b ↦ ?_⟩
  · simp_rw [linearForwardProcess_apply]
    have hsum_int : Integrable (fun ω ↦ ∑ j : ι₁, G a j * X t ω j) μ :=
      integrable_finsetSum _ fun j _ ↦ ((hX.memLp t j).const_mul (G a j)).integrable one_le_two
    rw [integral_add hsum_int ((hE.memLp t a).integrable one_le_two),
      integral_finsetSum _ fun j _ ↦ ((hX.memLp t j).const_mul (G a j)).integrable one_le_two]
    have hzero : ∑ j : ι₁, ∫ ω, G a j * X t ω j ∂μ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hX.integral_eq_zero t j, mul_zero]
    rw [hzero, hE.integral_eq_zero t a, zero_add]
  · rw [cov_linearForwardProcess_expand hX hE hXE G t s a b,
      cov_linearForwardProcess_expand hX hE hXE G 0 (s - t) a b, hE.cov_eq t s a b]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hX.cov_eq t s j k]

/-- Exact covariance identity for the linear forward model:
$\Gamma^Y(\tau) = G \Gamma^X(\tau) G^\top + \Gamma^E(\tau)$. -/
theorem autoCovariance_linearForwardProcess {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)}
    (hX : IsStationaryZeroMean X μ) (hE : IsStationaryZeroMean E μ)
    (hXE : IndepFun (fun ω (t : ℝ) ↦ X t ω) (fun ω (t : ℝ) ↦ E t ω) μ)
    (G : Matrix ι₂ ι₁ ℝ) (τ : ℝ) :
    autoCovariance (linearForwardProcess G X E) μ τ =
      G * autoCovariance X μ τ * Gᵀ + autoCovariance E μ τ := by
  ext a b
  rw [autoCovariance_apply, cov_linearForwardProcess_expand hX hE hXE G 0 τ a b,
    Matrix.add_apply, autoCovariance_apply]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, autoCovariance_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Integrability of the entries of $\tau \mapsto \Gamma^Y(\tau)$ inherited from $\Gamma^X$ and
$\Gamma^E$. -/
theorem integrable_autoCovariance_linearForwardProcess {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)}
    (hX : IsStationaryZeroMean X μ) (hE : IsStationaryZeroMean E μ)
    (hXE : IndepFun (fun ω (t : ℝ) ↦ X t ω) (fun ω (t : ℝ) ↦ E t ω) μ)
    (hX_int : ∀ j k : ι₁, Integrable (fun τ : ℝ ↦ autoCovariance X μ τ j k) volume)
    (hE_int : ∀ a b : ι₂, Integrable (fun τ : ℝ ↦ autoCovariance E μ τ a b) volume)
    (G : Matrix ι₂ ι₁ ℝ) (a b : ι₂) :
    Integrable (fun τ : ℝ ↦ autoCovariance (linearForwardProcess G X E) μ τ a b) volume := by
  have heq : (fun τ : ℝ ↦ autoCovariance (linearForwardProcess G X E) μ τ a b) =
      fun τ : ℝ ↦ (∑ k : ι₁, ∑ j : ι₁,
        G a j * autoCovariance X μ τ j k * G b k) + autoCovariance E μ τ a b := by
    ext τ
    rw [autoCovariance_linearForwardProcess hX hE hXE G τ, Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [heq]
  refine (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ ?_).add
    (hE_int a b)
  exact ((hX_int j k).const_mul (G a j)).mul_const (G b k)

/-- Forward spectral equation for $Y(t) = G X(t) + E(t)$:
$S^Y(f) = G S^X(f) G^\top + S^E(f)$. -/
theorem autoPowerSpectrum_linearForwardProcess {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)}
    (hX : IsStationaryZeroMean X μ) (hE : IsStationaryZeroMean E μ)
    (hXE : IndepFun (fun ω (t : ℝ) ↦ X t ω) (fun ω (t : ℝ) ↦ E t ω) μ)
    (hX_int : ∀ j k : ι₁, Integrable (fun τ : ℝ ↦ autoCovariance X μ τ j k) volume)
    (hE_int : ∀ a b : ι₂, Integrable (fun τ : ℝ ↦ autoCovariance E μ τ a b) volume)
    (G : Matrix ι₂ ι₁ ℝ) (f : ℝ) :
    autoPowerSpectrum (linearForwardProcess G X E) μ f =
      G.map ((↑) : ℝ → ℂ) * autoPowerSpectrum X μ f * (G.map ((↑) : ℝ → ℂ))ᵀ +
        autoPowerSpectrum E μ f := by
  let e : ℝ → ℂ := fun τ ↦ Complex.exp (-2 * Real.pi * Complex.I * f * τ)
  have hX_cint : ∀ j k : ι₁,
      Integrable (fun τ : ℝ ↦ ((autoCovariance X μ τ j k : ℝ) : ℂ) * e τ) volume :=
    fun j k ↦ integrable_autoCovariance_mul_fourierExp (hX_int j k) f
  have hE_cint : ∀ a b : ι₂,
      Integrable (fun τ : ℝ ↦ ((autoCovariance E μ τ a b : ℝ) : ℂ) * e τ) volume :=
    fun a b ↦ integrable_autoCovariance_mul_fourierExp (hE_int a b) f
  ext a b
  rw [autoPowerSpectrum_apply]
  have heq :
      (fun τ : ℝ ↦ ((autoCovariance (linearForwardProcess G X E) μ τ a b : ℝ) : ℂ) * e τ) =
        fun τ : ℝ ↦ (∑ k : ι₁, ∑ j : ι₁,
          (G a j : ℂ) * (G b k : ℂ) * (((autoCovariance X μ τ j k : ℝ) : ℂ) * e τ)) +
          ((autoCovariance E μ τ a b : ℝ) : ℂ) * e τ := by
    ext τ
    rw [autoCovariance_linearForwardProcess hX hE hXE G τ, Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    push_cast
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  change (∫ τ : ℝ, ((autoCovariance (linearForwardProcess G X E) μ τ a b : ℝ) : ℂ) * e τ) =
    (G.map ((↑) : ℝ → ℂ) * autoPowerSpectrum X μ f * (G.map ((↑) : ℝ → ℂ))ᵀ +
      autoPowerSpectrum E μ f) a b
  rw [heq, integral_add
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
        (hX_cint j k).const_mul _)
      (hE_cint a b),
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
      (hX_cint j k).const_mul _]
  rw [Matrix.add_apply, Matrix.mul_apply, autoPowerSpectrum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hX_cint j k).const_mul _, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, Matrix.map_apply, autoPowerSpectrum_apply]
  change (G a j : ℂ) * (G b k : ℂ) * (∫ τ : ℝ, ((autoCovariance X μ τ j k : ℝ) : ℂ) * e τ) =
    (G a j : ℂ) * (∫ τ : ℝ, ((autoCovariance X μ τ j k : ℝ) : ℂ) * e τ) * (G b k : ℂ)
  ring

end LinearForwardModel

/-! ### Vectorization, real/imaginary splitting, and Hermitian symmetries -/

section VectorizationAndRealImagSplit

variable {ι₁ ι₂ ι Ω : Type*}

/-- Vectorized linear forward spectral equation:
$\mathrm{vec}(S^Y(f)) = (G_{\mathbb{C}} \otimes G_{\mathbb{C}}) \, \mathrm{vec}(S^X(f)) +
\mathrm{vec}(S^E(f))$. -/
theorem vec_autoPowerSpectrum_linearForwardProcess [Fintype ι₁] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)}
    (hX : IsStationaryZeroMean X μ) (hE : IsStationaryZeroMean E μ)
    (hXE : IndepFun (fun ω (t : ℝ) ↦ X t ω) (fun ω (t : ℝ) ↦ E t ω) μ)
    (hX_int : ∀ j k : ι₁, Integrable (fun τ : ℝ ↦ autoCovariance X μ τ j k) volume)
    (hE_int : ∀ a b : ι₂, Integrable (fun τ : ℝ ↦ autoCovariance E μ τ a b) volume)
    (G : Matrix ι₂ ι₁ ℝ) (f : ℝ) :
    (autoPowerSpectrum (linearForwardProcess G X E) μ f).vec =
      (G.map ((↑) : ℝ → ℂ) ⊗ₖ G.map ((↑) : ℝ → ℂ)) *ᵥ (autoPowerSpectrum X μ f).vec +
        (autoPowerSpectrum E μ f).vec := by
  rw [autoPowerSpectrum_linearForwardProcess hX hE hXE hX_int hE_int G f, Matrix.vec_add,
    Matrix.kronecker_mulVec_vec]

/-- Real block-diagonal forward matrix $\mathrm{diag}(G \otimes G, G \otimes G)$ acting on
stacked real and imaginary vectorized spectra. -/
def fwdBlockMatrix (G : Matrix ι₂ ι₁ ℝ) :
    Matrix ((ι₂ × ι₂) ⊕ (ι₂ × ι₂)) ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)) ℝ :=
  Matrix.fromBlocks (G ⊗ₖ G) 0 0 (G ⊗ₖ G)

/-- Definitional equality for `fwdBlockMatrix`. -/
lemma fwdBlockMatrix_def (G : Matrix ι₂ ι₁ ℝ) :
    fwdBlockMatrix G = Matrix.fromBlocks (G ⊗ₖ G) 0 0 (G ⊗ₖ G) :=
  rfl

/-- Top-left block evaluation of `fwdBlockMatrix`. -/
@[simp, grind =]
lemma fwdBlockMatrix_apply₁₁ (G : Matrix ι₂ ι₁ ℝ) (i : ι₂ × ι₂) (j : ι₁ × ι₁) :
    fwdBlockMatrix G (Sum.inl i) (Sum.inl j) = (G ⊗ₖ G) i j :=
  rfl

/-- Top-right block evaluation of `fwdBlockMatrix`. -/
@[simp, grind =]
lemma fwdBlockMatrix_apply₁₂ (G : Matrix ι₂ ι₁ ℝ) (i : ι₂ × ι₂) (j : ι₁ × ι₁) :
    fwdBlockMatrix G (Sum.inl i) (Sum.inr j) = 0 :=
  rfl

/-- Bottom-left block evaluation of `fwdBlockMatrix`. -/
@[simp, grind =]
lemma fwdBlockMatrix_apply₂₁ (G : Matrix ι₂ ι₁ ℝ) (i : ι₂ × ι₂) (j : ι₁ × ι₁) :
    fwdBlockMatrix G (Sum.inr i) (Sum.inl j) = 0 :=
  rfl

/-- Bottom-right block evaluation of `fwdBlockMatrix`. -/
@[simp, grind =]
lemma fwdBlockMatrix_apply₂₂ (G : Matrix ι₂ ι₁ ℝ) (i : ι₂ × ι₂) (j : ι₁ × ι₁) :
    fwdBlockMatrix G (Sum.inr i) (Sum.inr j) = (G ⊗ₖ G) i j :=
  rfl

/-- Stacked real-and-imaginary vector $(\mathrm{Re}(\mathrm{vec}(S)),
\mathrm{Im}(\mathrm{vec}(S)))$ of a complex matrix $S$. -/
def realImagVec (S : Matrix ι₁ ι₁ ℂ) : (ι₁ × ι₁) ⊕ (ι₁ × ι₁) → ℝ :=
  Sum.elim (S.map Complex.re).vec (S.map Complex.im).vec

/-- Definitional equality for `realImagVec`. -/
lemma realImagVec_def (S : Matrix ι₁ ι₁ ℂ) :
    realImagVec S = Sum.elim (S.map Complex.re).vec (S.map Complex.im).vec :=
  rfl

/-- Left-branch evaluation of `realImagVec`. -/
@[simp, grind =]
lemma realImagVec_apply_inl (S : Matrix ι₁ ι₁ ℂ) (i : ι₁ × ι₁) :
    realImagVec S (Sum.inl i) = (S i.2 i.1).re :=
  rfl

/-- Right-branch evaluation of `realImagVec`. -/
@[simp, grind =]
lemma realImagVec_apply_inr (S : Matrix ι₁ ι₁ ℂ) (i : ι₁ × ι₁) :
    realImagVec S (Sum.inr i) = (S i.2 i.1).im :=
  rfl

/-- Real-valued stacked forward equation splitting real and imaginary parts:
$(\mathrm{Re}(\mathrm{vec}(S^Y)), \mathrm{Im}(\mathrm{vec}(S^Y))) =
\mathrm{fwdBlockMatrix}(G)\, (\mathrm{Re}(\mathrm{vec}(S^X)), \mathrm{Im}(\mathrm{vec}(S^X)))
+ (\mathrm{Re}(\mathrm{vec}(S^E)), \mathrm{Im}(\mathrm{vec}(S^E)))$. -/
theorem fwdBlockMatrix_mulVec_realImagVec_add [Fintype ι₁] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → (ι₁ → ℝ)} {E : ℝ → Ω → (ι₂ → ℝ)}
    (hX : IsStationaryZeroMean X μ) (hE : IsStationaryZeroMean E μ)
    (hXE : IndepFun (fun ω (t : ℝ) ↦ X t ω) (fun ω (t : ℝ) ↦ E t ω) μ)
    (hX_int : ∀ j k : ι₁, Integrable (fun τ : ℝ ↦ autoCovariance X μ τ j k) volume)
    (hE_int : ∀ a b : ι₂, Integrable (fun τ : ℝ ↦ autoCovariance E μ τ a b) volume)
    (G : Matrix ι₂ ι₁ ℝ) (f : ℝ) :
    realImagVec (autoPowerSpectrum (linearForwardProcess G X E) μ f) =
      fwdBlockMatrix G *ᵥ realImagVec (autoPowerSpectrum X μ f) +
        realImagVec (autoPowerSpectrum E μ f) := by
  have hvec := vec_autoPowerSpectrum_linearForwardProcess hX hE hXE hX_int hE_int G f
  have hblock :
      fwdBlockMatrix G *ᵥ realImagVec (autoPowerSpectrum X μ f) =
        Sum.elim ((G ⊗ₖ G) *ᵥ ((autoPowerSpectrum X μ f).map Complex.re).vec)
          ((G ⊗ₖ G) *ᵥ ((autoPowerSpectrum X μ f).map Complex.im).vec) := by
    rw [fwdBlockMatrix_def, realImagVec_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
  ext p
  rcases p with ⟨a, b⟩ | ⟨a, b⟩
  · have hcomp : (autoPowerSpectrum (linearForwardProcess G X E) μ f b a).re =
        Complex.re (((G.map ((↑) : ℝ → ℂ) ⊗ₖ G.map ((↑) : ℝ → ℂ)) *ᵥ
            (autoPowerSpectrum X μ f).vec) (a, b)) +
          (autoPowerSpectrum E μ f b a).re := by
      simpa only [Matrix.vec, Pi.add_apply, Complex.add_re] using
        congr_arg Complex.re (congrFun hvec (a, b))
    simp only [realImagVec_apply_inl, Pi.add_apply, hblock, Sum.elim_inl]
    rw [hcomp]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.vec]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  · have hcomp : (autoPowerSpectrum (linearForwardProcess G X E) μ f b a).im =
        Complex.im (((G.map ((↑) : ℝ → ℂ) ⊗ₖ G.map ((↑) : ℝ → ℂ)) *ᵥ
            (autoPowerSpectrum X μ f).vec) (a, b)) +
          (autoPowerSpectrum E μ f b a).im := by
      simpa only [Matrix.vec, Pi.add_apply, Complex.add_im] using
        congr_arg Complex.im (congrFun hvec (a, b))
    simp only [realImagVec_apply_inr, Pi.add_apply, hblock, Sum.elim_inr]
    rw [hcomp]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.vec]
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.im_ofReal_mul]

/-- The real part of any Hermitian complex matrix is symmetric. -/
theorem isSymm_map_re_of_isHermitian {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (M.map Complex.re).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.map_apply, ← hM.apply j k,
    Complex.star_def, Complex.conj_re]

/-- The imaginary part of any Hermitian complex matrix is antisymmetric. -/
theorem transpose_map_im_of_isHermitian {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (M.map Complex.im)ᵀ = -(M.map Complex.im) := by
  ext j k
  rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.map_apply, ← hM.apply j k,
    Complex.star_def, Complex.conj_im, neg_neg]

/-- The real part of the auto-power spectrum $S^X(f)$ of a stationary zero-mean process is
symmetric. -/
theorem isSymm_map_re_autoPowerSpectrum [MeasurableSpace Ω]
    {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω} (hX : IsStationaryZeroMean X μ) (f : ℝ) :
    ((autoPowerSpectrum X μ f).map Complex.re).IsSymm :=
  isSymm_map_re_of_isHermitian (autoPowerSpectrum_isHermitian hX f)

/-- The imaginary part of the auto-power spectrum $S^X(f)$ of a stationary zero-mean process is
antisymmetric. -/
theorem transpose_map_im_autoPowerSpectrum [MeasurableSpace Ω]
    {X : ℝ → Ω → (ι → ℝ)} {μ : Measure Ω} (hX : IsStationaryZeroMean X μ) (f : ℝ) :
    ((autoPowerSpectrum X μ f).map Complex.im)ᵀ = -((autoPowerSpectrum X μ f).map Complex.im) :=
  transpose_map_im_of_isHermitian (autoPowerSpectrum_isHermitian hX f)

end VectorizationAndRealImagSplit

/-! ### Joint non-vacuity witness -/

section JointNonVacuityWitness

/-- Uniform probability measure on $[0, 1) \subseteq \mathbb{R}$ for phase randomization. -/
noncomputable def phaseRademacherUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Definitional equality for `phaseRademacherUniformMeasure`. -/
lemma phaseRademacherUniformMeasure_def :
    phaseRademacherUniformMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) :=
  rfl

/-- `phaseRademacherUniformMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasurePhaseRademacherUniformMeasure :
    IsProbabilityMeasure phaseRademacherUniformMeasure := by
  refine ⟨?_⟩
  rw [phaseRademacherUniformMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

/-- Sample space for a phase-randomized $n$-dimensional Rademacher process. -/
abbrev PhaseRademacherSpace (n : ℕ) : Type :=
  (Fin n → (ℤ → Bool)) × ℝ

/-- Product probability measure on `PhaseRademacherSpace n`. -/
noncomputable def phaseRademacherMeasure (n : ℕ) : Measure (PhaseRademacherSpace n) :=
  (Measure.pi (fun _ : Fin n ↦
    Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure))).prod
      phaseRademacherUniformMeasure

/-- `phaseRademacherMeasure n` is a probability measure. -/
instance instIsProbabilityMeasurePhaseRademacherMeasure (n : ℕ) :
    IsProbabilityMeasure (phaseRademacherMeasure n) := by
  rw [phaseRademacherMeasure]
  infer_instance

/-- Continuous-time $n$-dimensional stationary zero-mean process obtained by sampling
independent Rademacher white-noise coordinates at $\lfloor t + u \rfloor$. -/
noncomputable def phaseRademacherProcess (n : ℕ) (t : ℝ) (ω : PhaseRademacherSpace n)
    (j : Fin n) : ℝ :=
  ProbabilityTheory.rademacherCoordProcess ⌊t + ω.2⌋ (ω.1 j)

/-- Definitional equality for `phaseRademacherProcess`. -/
lemma phaseRademacherProcess_def (n : ℕ) (t : ℝ) (ω : PhaseRademacherSpace n) (j : Fin n) :
    phaseRademacherProcess n t ω j =
      ProbabilityTheory.rademacherCoordProcess ⌊t + ω.2⌋ (ω.1 j) :=
  rfl

private lemma measurable_rademacherCoordProcess (m : ℤ) :
    Measurable (ProbabilityTheory.rademacherCoordProcess m) := by
  have hφ : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
  exact hφ.comp (measurable_pi_apply m)

private lemma measurable_phaseRademacherProcess_eval (n : ℕ) (t : ℝ) (j : Fin n) :
    Measurable (fun ω ↦ phaseRademacherProcess n t ω j) := by
  have h1 : Measurable (fun p : (ℤ → Bool) × ℤ ↦
      ProbabilityTheory.rademacherCoordProcess p.2 p.1) :=
    measurable_from_prod_countable_left measurable_rademacherCoordProcess
  exact h1.comp (Measurable.prodMk ((measurable_pi_apply j).comp measurable_fst)
    (Int.measurable_floor.comp (measurable_const.add measurable_snd)))

/-- Measurability of the trajectory map $\omega \mapsto (t \mapsto X(t, \omega))$ for
`phaseRademacherProcess n`. -/
theorem measurable_phaseRademacherProcess (n : ℕ) :
    Measurable (fun ω (t : ℝ) ↦ phaseRademacherProcess n t ω) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
    measurable_phaseRademacherProcess_eval n t j

private lemma phaseRademacherProcess_memLp (n : ℕ) (t : ℝ) (j : Fin n) :
    MemLp (fun ω ↦ phaseRademacherProcess n t ω j) 2 (phaseRademacherMeasure n) := by
  have hm := measurable_phaseRademacherProcess_eval n t j
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, phaseRademacherProcess_def, ProbabilityTheory.rademacherCoordProcess_apply]
  cases ω.1 j ⌊t + ω.2⌋ <;> norm_num

private lemma phaseRademacher_pi_integral_mul (n : ℕ) (m₁ m₂ : ℤ) (j k : Fin n) :
    (∫ c : Fin n → (ℤ → Bool),
      ProbabilityTheory.rademacherCoordProcess m₁ (c j) *
        ProbabilityTheory.rademacherCoordProcess m₂ (c k)
      ∂Measure.pi (fun _ : Fin n ↦
        Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure))) =
      if j = k ∧ m₁ = m₂ then 1 else 0 := by
  let μ₀ := Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure)
  let πμ := Measure.pi (fun _ : Fin n ↦ μ₀)
  have hwn := ProbabilityTheory.isWhiteNoise_rademacherCoordProcess
  by_cases hjk : j = k
  · subst hjk
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ₀) j
    have hm_mul : AEStronglyMeasurable (fun ω : ℤ → Bool ↦
        ProbabilityTheory.rademacherCoordProcess m₁ ω *
          ProbabilityTheory.rademacherCoordProcess m₂ ω) μ₀ :=
      ((measurable_rademacherCoordProcess m₁).mul
        (measurable_rademacherCoordProcess m₂)).aestronglyMeasurable
    have hint :
        (∫ c : Fin n → (ℤ → Bool),
          ProbabilityTheory.rademacherCoordProcess m₁ (c j) *
            ProbabilityTheory.rademacherCoordProcess m₂ (c j) ∂πμ) =
          ∫ ω : ℤ → Bool,
            ProbabilityTheory.rademacherCoordProcess m₁ ω *
              ProbabilityTheory.rademacherCoordProcess m₂ ω ∂μ₀ := by
      rw [← hmp.map_eq, integral_map hmp.aemeasurable]
      simpa only [hmp.map_eq] using hm_mul
    rw [hint]
    by_cases hm : m₁ = m₂
    · subst hm
      rw [ite_eq_left ⟨rfl, rfl⟩]
      simpa only [sq] using hwn.integral_sq_eq m₁
    · rw [ite_eq_right (fun h ↦ hm h.2)]
      exact hwn.integral_mul_eq_zero hm
  · rw [ite_eq_right (fun h ↦ hjk h.1)]
    have hind_coord : iIndepFun (fun (i : Fin n) (c : Fin n → (ℤ → Bool)) ↦ c i) πμ :=
      iIndepFun_pi (X := fun _ : Fin n ↦ id) (fun _ ↦ aemeasurable_id)
    have hind : IndepFun (fun c ↦ ProbabilityTheory.rademacherCoordProcess m₁ (c j))
        (fun c ↦ ProbabilityTheory.rademacherCoordProcess m₂ (c k)) πμ :=
      (hind_coord.indepFun hjk).comp (measurable_rademacherCoordProcess m₁)
        (measurable_rademacherCoordProcess m₂)
    have hm1 : AEStronglyMeasurable
        (fun c : Fin n → (ℤ → Bool) ↦ ProbabilityTheory.rademacherCoordProcess m₁ (c j)) πμ :=
      ((measurable_rademacherCoordProcess m₁).comp (measurable_pi_apply j)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun c : Fin n → (ℤ → Bool) ↦ ProbabilityTheory.rademacherCoordProcess m₂ (c k)) πμ :=
      ((measurable_rademacherCoordProcess m₂).comp (measurable_pi_apply k)).aestronglyMeasurable
    change (∫ c : Fin n → (ℤ → Bool),
      ((fun c : Fin n → (ℤ → Bool) ↦ ProbabilityTheory.rademacherCoordProcess m₁ (c j)) *
        (fun c : Fin n → (ℤ → Bool) ↦ ProbabilityTheory.rademacherCoordProcess m₂ (c k))) c
      ∂πμ) = 0
    rw [hind.integral_mul_eq_mul_integral hm1 hm2]
    have hmp_j := measurePreserving_eval (fun _ : Fin n ↦ μ₀) j
    have hj0 : (∫ c : Fin n → (ℤ → Bool),
        ProbabilityTheory.rademacherCoordProcess m₁ (c j) ∂πμ) = 0 := by
      have h1 : (∫ c : Fin n → (ℤ → Bool),
          ProbabilityTheory.rademacherCoordProcess m₁ (c j) ∂πμ) =
          ∫ ω : ℤ → Bool, ProbabilityTheory.rademacherCoordProcess m₁ ω ∂μ₀ := by
        rw [← hmp_j.map_eq, integral_map hmp_j.aemeasurable]
        simpa only [hmp_j.map_eq] using
          (measurable_rademacherCoordProcess m₁).aestronglyMeasurable
      exact h1.trans (hwn.integral_eq_zero m₁)
    rw [hj0, zero_mul]

private lemma integral_phaseRademacherProcess_eq_zero (n : ℕ) (t : ℝ) (j : Fin n) :
    ∫ ω, phaseRademacherProcess n t ω j ∂phaseRademacherMeasure n = 0 := by
  let μ₀ := Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure)
  let πμ := Measure.pi (fun _ : Fin n ↦ μ₀)
  have hint : Integrable (fun ω ↦ phaseRademacherProcess n t ω j) (phaseRademacherMeasure n) :=
    (phaseRademacherProcess_memLp n t j).integrable one_le_two
  rw [phaseRademacherMeasure, integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ₀) j
  have h1 : (∫ c : Fin n → (ℤ → Bool),
      ProbabilityTheory.rademacherCoordProcess ⌊t + u⌋ (c j) ∂πμ) =
      ∫ ω : ℤ → Bool, ProbabilityTheory.rademacherCoordProcess ⌊t + u⌋ ω ∂μ₀ := by
    rw [← hmp.map_eq, integral_map hmp.aemeasurable]
    simpa only [hmp.map_eq] using
      (measurable_rademacherCoordProcess ⌊t + u⌋).aestronglyMeasurable
  exact h1.trans (ProbabilityTheory.isWhiteNoise_rademacherCoordProcess.integral_eq_zero ⌊t + u⌋)

private lemma integral_floor_eq_periodic_shift (t s : ℝ) :
    (∫ u : ℝ, (if ⌊t + u⌋ = ⌊s + u⌋ then (1 : ℝ) else 0)
      ∂phaseRademacherUniformMeasure) =
      max (1 - |s - t|) 0 := by
  let τ : ℝ := s - t
  let g : ℝ → ℝ := fun x ↦ if ⌊x⌋ = ⌊x + τ⌋ then 1 else 0
  have hg_per : Function.Periodic g 1 := by
    intro x
    dsimp only [g]
    have h1 : ⌊x + 1⌋ = ⌊x⌋ + 1 := Int.floor_add_one x
    have h2 : ⌊x + 1 + τ⌋ = ⌊x + τ⌋ + 1 := by
      rw [show x + 1 + τ = (x + τ) + 1 by ring, Int.floor_add_one]
    rw [h1, h2]
    exact if_congr (add_right_cancel_iff (a := (1 : ℤ))) rfl rfl
  have hIco :
      (∫ u : ℝ, (if ⌊t + u⌋ = ⌊s + u⌋ then (1 : ℝ) else 0)
        ∂phaseRademacherUniformMeasure) =
        ∫ u in (0 : ℝ)..1, g (t + u) := by
    rw [phaseRademacherUniformMeasure_def, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [g, τ]
    rw [show t + u + (s - t) = s + u by ring]
  have hshift : (∫ u in (0 : ℝ)..1, g (t + u)) = ∫ x in t..(t + 1), g x := by
    simpa only [add_zero] using intervalIntegral.integral_comp_add_left g t (a := 0) (b := 1)
  have hper_eq : (∫ x in t..(t + 1), g x) = ∫ u in (0 : ℝ)..1, g u := by
    simpa only [zero_add] using hg_per.intervalIntegral_add_eq t 0
  have hset : (∫ u in (0 : ℝ)..1, g u) =
      ∫ u in Set.Ico (0 : ℝ) 1, g u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hind_eq : (∫ u in Set.Ico (0 : ℝ) 1, g u) =
      ∫ u in Set.Ico (0 : ℝ) 1, Set.indicator (Set.Ico (-τ) (1 - τ)) (fun _ ↦ (1 : ℝ)) u := by
    refine setIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
    have hfl0 : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr hu
    have hiff : (0 : ℤ) = ⌊u + τ⌋ ↔ u ∈ Set.Ico (-τ) (1 - τ) := by
      rw [eq_comm, Int.floor_eq_zero_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    dsimp only [g]
    rw [hfl0]
    by_cases hmem : u ∈ Set.Ico (-τ) (1 - τ)
    · rw [ite_eq_left (hiff.mpr hmem), Set.indicator_of_mem hmem]
    · rw [ite_eq_right (fun h ↦ hmem (hiff.mp h)), Set.indicator_of_notMem hmem]
  have hinter :
      (∫ u in Set.Ico (0 : ℝ) 1, Set.indicator (Set.Ico (-τ) (1 - τ)) (fun _ ↦ (1 : ℝ)) u) =
        (volume (Set.Ico (0 : ℝ) 1 ∩ Set.Ico (-τ) (1 - τ))).toReal := by
    rw [setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
  have hdiff : min 1 (1 - τ) - max 0 (-τ) = 1 - |τ| := by
    rcases le_total τ 0 with hτ | hτ
    · rw [abs_of_nonpos hτ, min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [abs_of_nonneg hτ, min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  rw [hIco, hshift, hper_eq, hset, hind_eq, hinter, Set.Ico_inter_Ico, Real.volume_Ico,
    ENNReal.toReal_ofReal', hdiff]

private lemma cov_phaseRademacherProcess_eq (n : ℕ) (t s : ℝ) (j k : Fin n) :
    cov[fun ω ↦ phaseRademacherProcess n t ω j,
        fun ω ↦ phaseRademacherProcess n s ω k; phaseRademacherMeasure n] =
      if j = k then max (1 - |s - t|) 0 else 0 := by
  let μ := phaseRademacherMeasure n
  have h1 := phaseRademacherProcess_memLp n t j
  have h2 := phaseRademacherProcess_memLp n s k
  rw [covariance_eq_sub h1 h2]
  change (∫ ω, phaseRademacherProcess n t ω j * phaseRademacherProcess n s ω k ∂μ) -
      (∫ ω, phaseRademacherProcess n t ω j ∂μ) *
      (∫ ω, phaseRademacherProcess n s ω k ∂μ) =
    if j = k then max (1 - |s - t|) 0 else 0
  rw [integral_phaseRademacherProcess_eq_zero n t j,
    integral_phaseRademacherProcess_eq_zero n s k, zero_mul, sub_zero]
  have hint_prod : Integrable
      (fun ω ↦ phaseRademacherProcess n t ω j * phaseRademacherProcess n s ω k) μ :=
    h1.integrable_mul h2
  rw [show μ = (Measure.pi (fun _ : Fin n ↦
      Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure))).prod
        phaseRademacherUniformMeasure from rfl,
    integral_prod_symm _ hint_prod]
  have hinner : ∀ u : ℝ,
      (∫ c : Fin n → (ℤ → Bool),
        phaseRademacherProcess n t (c, u) j * phaseRademacherProcess n s (c, u) k
        ∂Measure.pi (fun _ : Fin n ↦
          Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure))) =
        if j = k then (if ⌊t + u⌋ = ⌊s + u⌋ then (1 : ℝ) else 0) else 0 := by
    intro u
    simp_rw [phaseRademacherProcess_def]
    rw [phaseRademacher_pi_integral_mul]
    split_ifs <;> simp_all
  simp_rw [hinner]
  by_cases hjk : j = k
  · simp only [ite_eq_left hjk]
    exact integral_floor_eq_periodic_shift t s
  · simp only [ite_eq_right hjk, integral_zero]

private lemma hasCompactSupport_tent :
    HasCompactSupport (fun τ : ℝ ↦ max (1 - |τ|) 0) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro τ hτ
  rw [Function.mem_support] at hτ
  have hpos : 0 < 1 - |τ| := by
    by_contra hle
    exact hτ (max_eq_right (not_lt.mp hle))
  have habs : |τ| ≤ 1 := by linarith
  exact abs_le.mp habs

/-- `phaseRademacherProcess n` is stationary and zero-mean wrt `phaseRademacherMeasure n`. -/
theorem isStationaryZeroMean_phaseRademacherProcess (n : ℕ) :
    IsStationaryZeroMean (phaseRademacherProcess n) (phaseRademacherMeasure n) := by
  refine ⟨phaseRademacherProcess_memLp n, integral_phaseRademacherProcess_eq_zero n,
    fun t s j k ↦ ?_⟩
  rw [cov_phaseRademacherProcess_eq n t s j k, cov_phaseRademacherProcess_eq n 0 (s - t) j k,
    sub_zero]

/-- Exact tent-kernel auto-covariance of `phaseRademacherProcess n`. -/
theorem autoCovariance_phaseRademacherProcess_apply (n : ℕ) (τ : ℝ) (j k : Fin n) :
    autoCovariance (phaseRademacherProcess n) (phaseRademacherMeasure n) τ j k =
      if j = k then max (1 - |τ|) 0 else 0 := by
  rw [autoCovariance_apply, cov_phaseRademacherProcess_eq n 0 τ j k, sub_zero]

/-- Every entry of the auto-covariance function of `phaseRademacherProcess n` is integrable over
$\mathbb{R}$. -/
theorem integrable_autoCovariance_phaseRademacherProcess (n : ℕ) (j k : Fin n) :
    Integrable (fun τ : ℝ ↦
      autoCovariance (phaseRademacherProcess n) (phaseRademacherMeasure n) τ j k) volume := by
  simp_rw [autoCovariance_phaseRademacherProcess_apply]
  by_cases hjk : j = k
  · simp only [ite_eq_left hjk]
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hasCompactSupport_tent
  · simp only [ite_eq_right hjk]
    exact integrable_zero _ _ _

/-- Strictly positive diagonal spectral density at frequency $f = 0$ for `phaseRademacherProcess n`.
-/
theorem autoPowerSpectrum_phaseRademacherProcess_zero_diag_re_pos (n : ℕ) (j : Fin n) :
    0 < (autoPowerSpectrum (phaseRademacherProcess n) (phaseRademacherMeasure n) 0 j j).re := by
  have hspec :
      autoPowerSpectrum (phaseRademacherProcess n) (phaseRademacherMeasure n) 0 j j =
        ((∫ τ : ℝ, max (1 - |τ|) 0 : ℝ) : ℂ) := by
    rw [autoPowerSpectrum_apply]
    simp only [autoCovariance_phaseRademacherProcess_apply, ↓reduceIte, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact integral_ofReal
  rw [hspec, Complex.ofReal_re]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (by fun_prop) hasCompactSupport_tent (fun τ ↦ le_max_right _ _) (x := (0 : ℝ)) ?_
  norm_num

/-- Joint product sample space supporting independent $3$-dimensional signal and $2$-dimensional
noise processes. -/
abbrev WitnessSampleSpace : Type :=
  PhaseRademacherSpace 3 × PhaseRademacherSpace 2

/-- Joint product probability measure on `WitnessSampleSpace`. -/
noncomputable def witnessMeasure : Measure WitnessSampleSpace :=
  (phaseRademacherMeasure 3).prod (phaseRademacherMeasure 2)

/-- `witnessMeasure` is a probability measure. -/
instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure]
  infer_instance

/-- $3$-dimensional continuous-time stationary zero-mean signal process on `WitnessSampleSpace`.
-/
noncomputable def witnessSignalProcess (t : ℝ) (ω : WitnessSampleSpace) (j : Fin 3) : ℝ :=
  phaseRademacherProcess 3 t ω.1 j

/-- $2$-dimensional continuous-time stationary zero-mean additive noise process on
`WitnessSampleSpace`, independent of `witnessSignalProcess`. -/
noncomputable def witnessNoiseProcess (t : ℝ) (ω : WitnessSampleSpace) (a : Fin 2) : ℝ :=
  phaseRademacherProcess 2 t ω.2 a

/-- Nontrivial $2 \times 3$ real leadfield matrix for the joint non-vacuity witness. -/
def witnessForwardMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else if (j : ℕ) = 2 then 1 else 0

/-- `witnessSignalProcess` is stationary and zero-mean wrt `witnessMeasure`. -/
theorem isStationaryZeroMean_witnessSignalProcess :
    IsStationaryZeroMean witnessSignalProcess witnessMeasure :=
  isStationaryZeroMean_comp_measurePreserving
    (measurePreserving_fst (μ := phaseRademacherMeasure 3) (ν := phaseRademacherMeasure 2))
    (isStationaryZeroMean_phaseRademacherProcess 3)

/-- `witnessNoiseProcess` is stationary and zero-mean wrt `witnessMeasure`. -/
theorem isStationaryZeroMean_witnessNoiseProcess :
    IsStationaryZeroMean witnessNoiseProcess witnessMeasure :=
  isStationaryZeroMean_comp_measurePreserving
    (measurePreserving_snd (μ := phaseRademacherMeasure 3) (ν := phaseRademacherMeasure 2))
    (isStationaryZeroMean_phaseRademacherProcess 2)

/-- Full-trajectory independence between `witnessSignalProcess` and `witnessNoiseProcess`. -/
theorem indepFun_witnessSignalProcess_witnessNoiseProcess :
    IndepFun (fun ω (t : ℝ) ↦ witnessSignalProcess t ω)
      (fun ω (t : ℝ) ↦ witnessNoiseProcess t ω) witnessMeasure :=
  indepFun_prod (measurable_phaseRademacherProcess 3) (measurable_phaseRademacherProcess 2)

/-- Every entry of the auto-covariance function of `witnessSignalProcess` is integrable. -/
theorem integrable_autoCovariance_witnessSignalProcess (j k : Fin 3) :
    Integrable (fun τ : ℝ ↦ autoCovariance witnessSignalProcess witnessMeasure τ j k) volume := by
  have heq : (fun τ : ℝ ↦ autoCovariance witnessSignalProcess witnessMeasure τ j k) =
      fun τ : ℝ ↦ autoCovariance (phaseRademacherProcess 3) (phaseRademacherMeasure 3) τ j k := by
    ext τ
    change autoCovariance (fun t ω ↦ phaseRademacherProcess 3 t ω.1) witnessMeasure τ j k = _
    have hcomp := autoCovariance_comp_measurePreserving
      (measurePreserving_fst (μ := phaseRademacherMeasure 3) (ν := phaseRademacherMeasure 2))
      (isStationaryZeroMean_phaseRademacherProcess 3) τ
    exact congr_fun (congr_fun hcomp j) k
  rw [heq]
  exact integrable_autoCovariance_phaseRademacherProcess 3 j k

/-- Every entry of the auto-covariance function of `witnessNoiseProcess` is integrable. -/
theorem integrable_autoCovariance_witnessNoiseProcess (a b : Fin 2) :
    Integrable (fun τ : ℝ ↦ autoCovariance witnessNoiseProcess witnessMeasure τ a b) volume := by
  have heq : (fun τ : ℝ ↦ autoCovariance witnessNoiseProcess witnessMeasure τ a b) =
      fun τ : ℝ ↦ autoCovariance (phaseRademacherProcess 2) (phaseRademacherMeasure 2) τ a b := by
    ext τ
    change autoCovariance (fun t ω ↦ phaseRademacherProcess 2 t ω.2) witnessMeasure τ a b = _
    have hcomp := autoCovariance_comp_measurePreserving
      (measurePreserving_snd (μ := phaseRademacherMeasure 3) (ν := phaseRademacherMeasure 2))
      (isStationaryZeroMean_phaseRademacherProcess 2) τ
    exact congr_fun (congr_fun hcomp a) b
  rw [heq]
  exact integrable_autoCovariance_phaseRademacherProcess 2 a b

/-- The auto-power spectrum of `witnessSignalProcess` at zero frequency is nonzero. -/
theorem autoPowerSpectrum_witnessSignalProcess_zero_ne_zero :
    autoPowerSpectrum witnessSignalProcess witnessMeasure 0 ≠ 0 := by
  have hcomp : autoPowerSpectrum witnessSignalProcess witnessMeasure 0 =
      autoPowerSpectrum (phaseRademacherProcess 3) (phaseRademacherMeasure 3) 0 :=
    autoPowerSpectrum_comp_measurePreserving
      (measurePreserving_fst (μ := phaseRademacherMeasure 3) (ν := phaseRademacherMeasure 2))
      (isStationaryZeroMean_phaseRademacherProcess 3) 0
  have hpos := autoPowerSpectrum_phaseRademacherProcess_zero_diag_re_pos 3 0
  intro hzero
  rw [← hcomp] at hpos
  rw [hzero, Matrix.zero_apply, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- `witnessForwardMatrix` is nonzero. -/
theorem witnessForwardMatrix_ne_zero : witnessForwardMatrix ≠ 0 := by
  intro hzero
  have h00 := congr_fun (congr_fun hzero 0) 0
  simp only [witnessForwardMatrix, Matrix.of_apply, Matrix.zero_apply, Fin.val_zero,
    ite_true] at h00
  exact one_ne_zero h00

/-- Joint non-vacuity witness showing that all hypotheses of the linear forward spectral model
hold simultaneously on a nontrivial probability space with a nontrivial leadfield matrix and a
nonzero auto-power spectrum. -/
theorem exists_joint_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℝ → Ω → (Fin 3 → ℝ)) (E : ℝ → Ω → (Fin 2 → ℝ)) (G : Matrix (Fin 2) (Fin 3) ℝ),
      Nontrivial Ω ∧
        IsStationaryZeroMean X μ ∧
        IsStationaryZeroMean E μ ∧
        IndepFun (fun ω (t : ℝ) ↦ X t ω) (fun ω (t : ℝ) ↦ E t ω) μ ∧
        (∀ j k : Fin 3, Integrable (fun τ : ℝ ↦ autoCovariance X μ τ j k) volume) ∧
        (∀ a b : Fin 2, Integrable (fun τ : ℝ ↦ autoCovariance E μ τ a b) volume) ∧
        G ≠ 0 ∧
        autoPowerSpectrum X μ 0 ≠ 0 := by
  refine ⟨WitnessSampleSpace, inferInstance, witnessMeasure,
    instIsProbabilityMeasureWitnessMeasure, witnessSignalProcess, witnessNoiseProcess,
    witnessForwardMatrix, inferInstance, isStationaryZeroMean_witnessSignalProcess,
    isStationaryZeroMean_witnessNoiseProcess, indepFun_witnessSignalProcess_witnessNoiseProcess,
    integrable_autoCovariance_witnessSignalProcess, integrable_autoCovariance_witnessNoiseProcess,
    witnessForwardMatrix_ne_zero, autoPowerSpectrum_witnessSignalProcess_zero_ne_zero⟩

/-- Instantiation of the spectral forward equation on the joint non-vacuity witness. -/
theorem witnessForward_autoPowerSpectrum (f : ℝ) :
    autoPowerSpectrum
        (linearForwardProcess witnessForwardMatrix witnessSignalProcess witnessNoiseProcess)
        witnessMeasure f =
      witnessForwardMatrix.map ((↑) : ℝ → ℂ) *
          autoPowerSpectrum witnessSignalProcess witnessMeasure f *
          (witnessForwardMatrix.map ((↑) : ℝ → ℂ))ᵀ +
        autoPowerSpectrum witnessNoiseProcess witnessMeasure f :=
  autoPowerSpectrum_linearForwardProcess isStationaryZeroMean_witnessSignalProcess
    isStationaryZeroMean_witnessNoiseProcess indepFun_witnessSignalProcess_witnessNoiseProcess
    integrable_autoCovariance_witnessSignalProcess integrable_autoCovariance_witnessNoiseProcess
    witnessForwardMatrix f

end JointNonVacuityWitness

end Papers.arxiv_2411_19225
