module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v1), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2404_17263.SystemDefs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Channel Model and Uplink Pilot Training for Cell-Free Massive MIMO ISAC

Canonical space `uplinkPilotMeasure`, Rayleigh channels `g_{mk} = √β_{mk} h_{mk}`, orthonormal
pilots `Φᴴ * Φ = 1`, despreading interference cancellation, LMMSE estimator `gHat`, error
`gTilde`, and scalar LMMSE optimality under `uplinkPilotMeasure`. Exact proper complex Gaussian
laws and joint mutual independence are proved in `Papers.arxiv_2404_17263.UplinkGaussianLaws`.

## Main declarations

- `Papers.arxiv_2404_17263.UplinkPilotSpace`,
  `Papers.arxiv_2404_17263.uplinkPilotMeasure`: canonical product probability space of
  independent Rayleigh small-scale fading vectors and complex Gaussian pilot noise matrices.
- `Papers.arxiv_2404_17263.exists_orthonormalPilotMatrix`: non-vacuity construction of an
  orthonormal pilot matrix `Φ` satisfying `Φᴴ * Φ = 1` whenever `K ≤ τ_t`.
- `Papers.arxiv_2404_17263.pilotReception`, `Papers.arxiv_2404_17263.despreadPilot`,
  `Papers.arxiv_2404_17263.despreadPilot_eq`: received pilot signal and exact interference
  cancellation under `Φᴴ * Φ = 1`.
- `Papers.arxiv_2404_17263.mmseWeight`, `Papers.arxiv_2404_17263.gHat`,
  `Papers.arxiv_2404_17263.gTilde`, `Papers.arxiv_2404_17263.linearPilotEstimate`,
  `Papers.arxiv_2404_17263.mse_linearPilotEstimate`,
  `Papers.arxiv_2404_17263.mse_gHat_eq`,
  `Papers.arxiv_2404_17263.mse_gHat_le`,
  `Papers.arxiv_2404_17263.mse_linearPilotEstimate_eq_min_iff`: LMMSE estimator and unique
  mean-square error minimization among scalar linear estimators.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v1`), Section II-A (`L498–504`):
  Rayleigh fading `g_{mk} = √β_{mk} h_{mk}`, orthogonal pilots `τ_t ≥ K`, MMSE channel estimate
  `ĝ_{mk}`, estimation error `g̃_{mk}`, and LMMSE optimality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17263

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

/-! ### Section 1: Sample Space, Canonical Channels, and Orthonormal Pilots -/

/-- Canonical sample space for `M` APs, `K` UEs, pilot length `τt`, and `N` antennas per AP:
each AP `m` receives small-scale fading vectors `(h_{mk})_{k : Fin K}` and pilot noise
`W_{p,m} ∈ ℂ^{N × τt}`. -/
abbrev UplinkPilotSpace (M K τt N : ℕ) : Type :=
  Fin M → (Fin K → Fin N → ℂ) × Matrix (Fin N) (Fin τt) ℂ

/-- Canonical probability measure on `UplinkPilotSpace M K τt N`: independent across APs `m`,
independent between small-scale fading `(h_{mk})_k` and pilot noise `W_{p,m}`, with i.i.d.
`CN(0, I_N)` fading vectors and `stdComplexGaussianMatrix N τt` pilot noise. -/
noncomputable def uplinkPilotMeasure (M K τt N : ℕ) : Measure (UplinkPilotSpace M K τt N) :=
  Measure.pi fun _ : Fin M ↦
    (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
      (stdComplexGaussianMatrix N τt)

lemma uplinkPilotMeasure_def (M K τt N : ℕ) :
    uplinkPilotMeasure M K τt N =
      Measure.pi fun _ : Fin M ↦
        (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
          (stdComplexGaussianMatrix N τt) :=
  (rfl)

instance isProbabilityMeasure_uplinkPilotMeasure (M K τt N : ℕ) :
    IsProbabilityMeasure (uplinkPilotMeasure M K τt N) := by
  rw [uplinkPilotMeasure_def]
  infer_instance

/-- Small-scale Rayleigh fading vector `h_{mk}` at AP `m` for UE `k`. -/
def smallScaleFading {M K τt N : ℕ} (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) : Fin N → ℂ :=
  (ω m).1 k

lemma smallScaleFading_def {M K τt N : ℕ} (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) : smallScaleFading ω m k = (ω m).1 k :=
  (rfl)

lemma smallScaleFading_apply {M K τt N : ℕ} (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) (n : Fin N) : smallScaleFading ω m k n = (ω m).1 k n :=
  (rfl)

@[fun_prop]
lemma measurable_smallScaleFading {M K τt N : ℕ} (m : Fin M) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ smallScaleFading ω m k) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  exact (measurable_pi_apply n).comp ((measurable_pi_apply k).comp
    (measurable_fst.comp (measurable_pi_apply m)))

/-- Pilot thermal noise matrix `W_{p,m}` at AP `m`. -/
def pilotNoise {M K τt N : ℕ} (ω : UplinkPilotSpace M K τt N) (m : Fin M) :
    Matrix (Fin N) (Fin τt) ℂ :=
  (ω m).2

lemma pilotNoise_def {M K τt N : ℕ} (ω : UplinkPilotSpace M K τt N) (m : Fin M) :
    pilotNoise ω m = (ω m).2 :=
  (rfl)

@[fun_prop]
lemma measurable_pilotNoise {M K τt N : ℕ} (m : Fin M) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ pilotNoise ω m) :=
  measurable_snd.comp (measurable_pi_apply m)

/-- Physical channel vector `g_{mk} = √β_{mk} h_{mk}` between AP `m` and UE `k`. -/
noncomputable def channelVec {M K τt N : ℕ} (β : Fin M → Fin K → ℝ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) : Fin N → ℂ :=
  (Real.sqrt (β m k) : ℂ) • (ω m).1 k

lemma channelVec_def {M K τt N : ℕ} (β : Fin M → Fin K → ℝ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    channelVec β ω m k = (Real.sqrt (β m k) : ℂ) • (ω m).1 k :=
  (rfl)

lemma channelVec_apply {M K τt N : ℕ} (β : Fin M → Fin K → ℝ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) (n : Fin N) :
    channelVec β ω m k n = (Real.sqrt (β m k) : ℂ) * (ω m).1 k n :=
  (rfl)

@[fun_prop]
lemma measurable_channelVec {M K τt N : ℕ} (β : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ channelVec β ω m k) := by
  have h : (fun ω : UplinkPilotSpace M K τt N ↦ channelVec β ω m k) =
      fun ω ↦ (Real.sqrt (β m k) : ℂ) • smallScaleFading ω m k :=
    funext fun ω ↦ channelVec_def β ω m k
  rw [h]
  exact (measurable_smallScaleFading m k).const_smul (Real.sqrt (β m k) : ℂ)

/-- Channel matrix `G_m ∈ ℂ^{N × K}` at AP `m` whose `k`-th column is `channelVec β ω m k`. -/
noncomputable def channelMatrix {M K τt N : ℕ} (β : Fin M → Fin K → ℝ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) : Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun n k ↦ channelVec β ω m k n

lemma channelMatrix_def {M K τt N : ℕ} (β : Fin M → Fin K → ℝ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) :
    channelMatrix β ω m = Matrix.of fun n k ↦ channelVec β ω m k n :=
  (rfl)

lemma channelMatrix_apply {M K τt N : ℕ} (β : Fin M → Fin K → ℝ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (n : Fin N) (k : Fin K) :
    channelMatrix β ω m n k = channelVec β ω m k n :=
  (rfl)

@[fun_prop]
lemma measurable_channelMatrix {M K τt N : ℕ} (β : Fin M → Fin K → ℝ) (m : Fin M) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ channelMatrix β ω m) :=
  Measurable.of_eval_matrix _ fun n k ↦
    (measurable_pi_apply n).comp (measurable_channelVec β m k)

/-- Existence of a column-orthonormal pilot matrix `Φ ∈ ℂ^{τt × K}` (`Φᴴ * Φ = 1`) whenever
`K ≤ τt`. -/
theorem exists_orthonormalPilotMatrix {K τt : ℕ} (hK : K ≤ τt) :
    ∃ Φ : Matrix (Fin τt) (Fin K) ℂ, Φᴴ * Φ = 1 := by
  let Φ : Matrix (Fin τt) (Fin K) ℂ :=
    Matrix.submatrix (1 : Matrix (Fin τt) (Fin τt) ℂ) id (Fin.castLE hK)
  refine ⟨Φ, ?_⟩
  ext j₁ j₂
  simp only [Φ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  have hterm (i : Fin τt) :
      star (if i = Fin.castLE hK j₁ then (1 : ℂ) else 0) *
          (if i = Fin.castLE hK j₂ then (1 : ℂ) else 0) =
        if i = Fin.castLE hK j₁ then (if j₁ = j₂ then (1 : ℂ) else 0) else 0 := by
    by_cases hi1 : i = Fin.castLE hK j₁ <;> by_cases h12 : j₁ = j₂ <;>
      simp [hi1, h12]
  simp_rw [hterm, Finset.sum_ite_eq']
  simp

/-- Received uplink pilot signal `Y_{p,m} = √(τt ρt) G_m Φᴴ + W_{p,m}` at AP `m`. -/
noncomputable def pilotReception {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) :
    Matrix (Fin N) (Fin τt) ℂ :=
  (Real.sqrt ((τt : ℝ) * ρt) : ℂ) • (channelMatrix β ω m * Φᴴ) + (ω m).2

lemma pilotReception_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) :
    pilotReception ρt β Φ ω m =
      (Real.sqrt ((τt : ℝ) * ρt) : ℂ) • (channelMatrix β ω m * Φᴴ) + (ω m).2 :=
  (rfl)

@[fun_prop]
lemma measurable_pilotReception {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ pilotReception ρt β Φ ω m) := by
  refine Measurable.of_eval_matrix _ fun n t ↦ ?_
  simp only [pilotReception_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  refine (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply n).comp (measurable_channelVec β m k)).mul measurable_const)).add ?_
  exact Matrix.measurable_apply.comp (measurable_pilotNoise m)

/-- Despread pilot observation `y_{p,mk} = (Y_{p,m} Φ)_k` at AP `m` for UE `k`. -/
noncomputable def despreadPilot {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    Fin N → ℂ :=
  fun n ↦ (pilotReception ρt β Φ ω m * Φ) n k

lemma despreadPilot_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    despreadPilot ρt β Φ ω m k = fun n ↦ (pilotReception ρt β Φ ω m * Φ) n k :=
  (rfl)

lemma despreadPilot_apply {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) (n : Fin N) :
    despreadPilot ρt β Φ ω m k n = (pilotReception ρt β Φ ω m * Φ) n k :=
  (rfl)

@[fun_prop]
lemma measurable_despreadPilot {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ despreadPilot ρt β Φ ω m k) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  simp only [despreadPilot_apply, Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    (Matrix.measurable_apply.comp (measurable_pilotReception ρt β Φ m)).mul measurable_const

/-- Despread noise matrix `W_{p,m} Φ` at AP `m`. -/
def despreadNoise {M K τt N : ℕ} (Φ : Matrix (Fin τt) (Fin K) ℂ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) : Matrix (Fin N) (Fin K) ℂ :=
  (ω m).2 * Φ

lemma despreadNoise_def {M K τt N : ℕ} (Φ : Matrix (Fin τt) (Fin K) ℂ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) :
    despreadNoise Φ ω m = (ω m).2 * Φ :=
  (rfl)

lemma despreadNoise_apply {M K τt N : ℕ} (Φ : Matrix (Fin τt) (Fin K) ℂ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (n : Fin N) (k : Fin K) :
    despreadNoise Φ ω m n k = ((ω m).2 * Φ) n k :=
  (rfl)

@[fun_prop]
lemma measurable_despreadNoise {M K τt N : ℕ} (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ despreadNoise Φ ω m) := by
  refine Measurable.of_eval_matrix _ fun n k ↦ ?_
  simp only [despreadNoise_def, Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    (Matrix.measurable_apply.comp (measurable_pilotNoise m)).mul measurable_const

/-- Exact pilot interference cancellation: when `Φᴴ * Φ = 1`, despreading isolates UE `k`'s
channel `√(τt ρt) g_{mk}` plus the despread thermal noise column `(W_{p,m} Φ)_k`. -/
theorem despreadPilot_eq {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) :
    despreadPilot ρt β Φ ω m k =
      (Real.sqrt ((τt : ℝ) * ρt) : ℂ) • channelVec β ω m k + fun n ↦ ((ω m).2 * Φ) n k := by
  have hmat : pilotReception ρt β Φ ω m * Φ =
      (Real.sqrt ((τt : ℝ) * ρt) : ℂ) • channelMatrix β ω m + (ω m).2 * Φ := by
    rw [pilotReception_def, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hΦ, Matrix.mul_one]
  ext n
  rw [despreadPilot_apply, hmat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    channelMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-! ### Section 2: Linear MMSE Weight, Estimator, and Error -/

/-- Scalar linear MMSE weight `√(τt ρt) β / (τt ρt β + 1)`. -/
noncomputable def mmseWeight (τt ρt β : ℝ) : ℝ :=
  Real.sqrt (τt * ρt) * β / (τt * ρt * β + 1)

lemma mmseWeight_def (τt ρt β : ℝ) :
    mmseWeight τt ρt β = Real.sqrt (τt * ρt) * β / (τt * ρt * β + 1) :=
  (rfl)

theorem mmseWeight_nonneg {τt ρt β : ℝ} (hτ : 0 ≤ τt) (hρ : 0 ≤ ρt) (hβ : 0 ≤ β) :
    0 ≤ mmseWeight τt ρt β := by
  rw [mmseWeight_def]
  positivity

theorem mmseWeight_mul_sqrt_eq {τt ρt β : ℝ} (hτ : 0 ≤ τt) (hρ : 0 ≤ ρt) :
    mmseWeight τt ρt β * Real.sqrt (τt * ρt) = τt * ρt * β / (τt * ρt * β + 1) := by
  rw [mmseWeight_def, div_mul_eq_mul_div, mul_assoc, mul_comm β (Real.sqrt (τt * ρt)),
    ← mul_assoc, Real.mul_self_sqrt (mul_nonneg hτ hρ)]

theorem one_sub_mmseWeight_mul_sqrt {τt ρt β : ℝ} (hτ : 0 ≤ τt) (hρ : 0 ≤ ρt) (hβ : 0 ≤ β) :
    1 - mmseWeight τt ρt β * Real.sqrt (τt * ρt) = 1 / (τt * ρt * β + 1) := by
  have hden : τt * ρt * β + 1 ≠ 0 := by positivity
  rw [mmseWeight_mul_sqrt_eq hτ hρ, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden, one_mul]
  ring

theorem mmseWeight_sq_mul_den {τt ρt β : ℝ} (hτ : 0 ≤ τt) (hρ : 0 ≤ ρt) (hβ : 0 ≤ β) :
    mmseWeight τt ρt β ^ 2 * (τt * ρt * β + 1) = mmseGain τt ρt β := by
  have hden : τt * ρt * β + 1 ≠ 0 := by positivity
  rw [mmseWeight_def, mmseGain_def, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hτ hρ)]
  field_simp [hden]

/-- LMMSE channel estimate `ĝ_{mk} = (√(τt ρt) β_{mk} / (τt ρt β_{mk} + 1)) y_{p,mk}`. -/
noncomputable def gHat {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    Fin N → ℂ :=
  (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) • despreadPilot ρt β Φ ω m k

lemma gHat_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    gHat ρt β Φ ω m k = (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) • despreadPilot ρt β Φ ω m k :=
  (rfl)

lemma gHat_apply {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) (n : Fin N) :
    gHat ρt β Φ ω m k n =
      (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) * despreadPilot ρt β Φ ω m k n :=
  (rfl)

@[fun_prop]
lemma measurable_gHat {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ gHat ρt β Φ ω m k) := by
  have h : (fun ω : UplinkPilotSpace M K τt N ↦ gHat ρt β Φ ω m k) =
      fun ω ↦ (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) • despreadPilot ρt β Φ ω m k :=
    funext fun ω ↦ gHat_def ρt β Φ ω m k
  rw [h]
  exact (measurable_despreadPilot ρt β Φ m k).const_smul (mmseWeight (τt : ℝ) ρt (β m k) : ℂ)

/-- Channel estimation error `g̃_{mk} = g_{mk} - ĝ_{mk}`. -/
noncomputable def gTilde {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    Fin N → ℂ :=
  channelVec β ω m k - gHat ρt β Φ ω m k

lemma gTilde_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    gTilde ρt β Φ ω m k = channelVec β ω m k - gHat ρt β Φ ω m k :=
  (rfl)

lemma gTilde_apply {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) (n : Fin N) :
    gTilde ρt β Φ ω m k n = channelVec β ω m k n - gHat ρt β Φ ω m k n :=
  (rfl)

@[fun_prop]
lemma measurable_gTilde {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) (k : Fin K) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ gTilde ρt β Φ ω m k) :=
  (measurable_channelVec β m k).sub (measurable_gHat ρt β Φ m k)

theorem channelVec_eq_gHat_add_gTilde {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    channelVec β ω m k = gHat ρt β Φ ω m k + gTilde ρt β Φ ω m k := by
  rw [gTilde_def, add_sub_cancel]

/-- Linear representation of `gHat` in terms of small-scale fading `(ω m).1 k` and despread
noise `(ω m).2 * Φ`. -/
theorem gHat_eq_linear {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) :
    gHat ρt β Φ ω m k =
      ((mmseWeight (τt : ℝ) ρt (β m k) *
        Real.sqrt ((τt : ℝ) * ρt) * Real.sqrt (β m k) : ℝ) : ℂ) • (ω m).1 k +
      ((mmseWeight (τt : ℝ) ρt (β m k) : ℝ) : ℂ) • fun n ↦ ((ω m).2 * Φ) n k := by
  rw [gHat_def, despreadPilot_eq ρt β hΦ, channelVec_def, smul_add, smul_smul, smul_smul]
  push_cast
  ring_nf

/-- Linear representation of `gTilde` in terms of small-scale fading `(ω m).1 k` and despread
noise `(ω m).2 * Φ`. -/
theorem gTilde_eq_linear {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt)
    {m : Fin M} {k : Fin K} (hβ : 0 ≤ β m k) (ω : UplinkPilotSpace M K τt N) :
    gTilde ρt β Φ ω m k =
      ((Real.sqrt (β m k) / ((τt : ℝ) * ρt * β m k + 1) : ℝ) : ℂ) • (ω m).1 k +
      ((-mmseWeight (τt : ℝ) ρt (β m k) : ℝ) : ℂ) • fun n ↦ ((ω m).2 * Φ) n k := by
  have hτ : (0 : ℝ) ≤ (τt : ℝ) := Nat.cast_nonneg τt
  have h1 := one_sub_mmseWeight_mul_sqrt hτ hρ hβ
  rw [gTilde_def, gHat_eq_linear ρt β hΦ, channelVec_def]
  ext n
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_natCast]
  have h1c : (1 : ℂ) -
      (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) * (Real.sqrt ((τt : ℝ) * ρt) : ℂ) =
      (1 : ℂ) / ((τt : ℂ) * (ρt : ℂ) * (β m k : ℂ) + 1) := by
    exact_mod_cast h1
  calc
    (Real.sqrt (β m k) : ℂ) * (ω m).1 k n -
        ((mmseWeight (τt : ℝ) ρt (β m k) : ℂ) * (Real.sqrt ((τt : ℝ) * ρt) : ℂ) *
          (Real.sqrt (β m k) : ℂ) * (ω m).1 k n +
          (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) * ((ω m).2 * Φ) n k)
        = ((1 : ℂ) - (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) *
            (Real.sqrt ((τt : ℝ) * ρt) : ℂ)) *
            (Real.sqrt (β m k) : ℂ) * (ω m).1 k n +
          (-(mmseWeight (τt : ℝ) ρt (β m k) : ℂ)) * ((ω m).2 * Φ) n k := by
      ring
    _ = (Real.sqrt (β m k) : ℂ) / ((τt : ℂ) * (ρt : ℂ) * (β m k : ℂ) + 1) * (ω m).1 k n +
          (-(mmseWeight (τt : ℝ) ρt (β m k) : ℂ)) * ((ω m).2 * Φ) n k := by
      rw [h1c]
      ring

/-! ### Section 3: Scalar Linear Estimators and LMMSE Optimality -/

/-- Scalar linear channel estimator `w • y_{p,mk}` applied to the despread pilot observation. -/
noncomputable def linearPilotEstimate {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (w : ℂ) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) : Fin N → ℂ :=
  w • despreadPilot ρt β Φ ω m k

lemma linearPilotEstimate_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (w : ℂ) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) :
    linearPilotEstimate ρt β Φ w ω m k = w • despreadPilot ρt β Φ ω m k :=
  (rfl)

lemma linearPilotEstimate_apply {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (w : ℂ) (ω : UplinkPilotSpace M K τt N)
    (m : Fin M) (k : Fin K) (n : Fin N) :
    linearPilotEstimate ρt β Φ w ω m k n = w * despreadPilot ρt β Φ ω m k n :=
  (rfl)

lemma linearPilotEstimate_mmseWeight {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    linearPilotEstimate ρt β Φ (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) ω m k =
      gHat ρt β Φ ω m k :=
  (rfl)

private lemma linearPilotEstimate_sub_channelVec {M K τt N : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (w : ℂ)
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (k : Fin K) :
    linearPilotEstimate ρt β Φ w ω m k - channelVec β ω m k =
      ((w * (Real.sqrt ((τt : ℝ) * ρt) : ℂ) - 1) * (Real.sqrt (β m k) : ℂ)) • (ω m).1 k +
      w • fun n ↦ ((ω m).2 * Φ) n k := by
  rw [linearPilotEstimate_def, despreadPilot_eq ρt β hΦ, channelVec_def]
  ext n
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasLaw_smallScaleFading_internal {M K τt N : ℕ} (m : Fin M) (k : Fin K) :
    HasLaw (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).1 k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) (uplinkPilotMeasure M K τt N) := by
  rw [uplinkPilotMeasure_def]
  set μAP := (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
    (stdComplexGaussianMatrix N τt)
  exact ((measurePreserving_eval _ k).comp
    (measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin M ↦ μAP) m))).hasLaw

private lemma hasLaw_despreadNoise_internal {M K τt N : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) (m : Fin M) :
    HasLaw (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).2 * Φ)
      (stdComplexGaussianMatrix N K) (uplinkPilotMeasure M K τt N) := by
  rw [uplinkPilotMeasure_def]
  set μAP := (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
    (stdComplexGaussianMatrix N τt)
  have hmul : HasLaw (fun X : Matrix (Fin N) (Fin τt) ℂ ↦ X * Φ)
      (stdComplexGaussianMatrix N K) (stdComplexGaussianMatrix N τt) := by
    refine ⟨(Measurable.of_eval_matrix _ fun _ _ ↦ ?_).aemeasurable, ?_⟩
    · simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply.mul_const _
    · simpa [stdComplexGaussianMatrix_def, hΦ] using map_mul_right_complexGaussianMatrix
        N τt K (0 : Matrix (Fin N) (Fin τt) ℂ) Matrix.PosDef.one.posSemidef Φ
  exact hmul.comp
    (measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin M ↦ μAP) m)).hasLaw

private lemma indepFun_fading_pilotNoise {M K τt N : ℕ} (m : Fin M) :
    (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).1) ⟂ᵢ[uplinkPilotMeasure M K τt N]
      (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).2) := by
  rw [uplinkPilotMeasure_def]
  set μAP := (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
    (stdComplexGaussianMatrix N τt)
  have hm : (Measure.pi fun _ : Fin M ↦ μAP).map (Function.eval m) = μAP :=
    (measurePreserving_eval _ m).map_eq
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (f := fun ω : UplinkPilotSpace M K τt N ↦ (ω m).1)
    (g := fun ω : UplinkPilotSpace M K τt N ↦ (ω m).2)
    (measurable_fst.comp (measurable_pi_apply m)).aemeasurable
    (measurable_snd.comp (measurable_pi_apply m)).aemeasurable).mpr ?_
  have hpair : (Measure.pi fun _ : Fin M ↦ μAP).map
      (fun ω : UplinkPilotSpace M K τt N ↦ ((ω m).1, (ω m).2)) = μAP := by
    simpa [Function.eval] using hm
  have hfst : (Measure.pi fun _ : Fin M ↦ μAP).map
      (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).1) =
      Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1 := by
    rw [show (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).1) = Prod.fst ∘ Function.eval m from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply m), hm]
    simp [μAP, Measure.map_fst_prod]
  have hsnd : (Measure.pi fun _ : Fin M ↦ μAP).map
      (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).2) = stdComplexGaussianMatrix N τt := by
    rw [show (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).2) = Prod.snd ∘ Function.eval m from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply m), hm]
    simp [μAP, Measure.map_snd_prod]
  rw [hpair, hfst, hsnd]

private lemma memLp_fading_coord {M K τt N : ℕ} (m : Fin M) (k : Fin K) (n : Fin N) :
    MemLp (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).1 k n) 2 (uplinkPilotMeasure M K τt N) := by
  have hmem := memLp_apply_properComplexGaussianMeasure (0 : Fin N → ℂ)
    (1 : Matrix (Fin N) (Fin N) ℂ) n 2 (by simp)
  simpa [Function.comp_def] using
    (hasLaw_smallScaleFading_internal (M := M) (K := K) (τt := τt) (N := N) m k).memLp_comp hmem

private lemma memLp_despreadNoise_coord {M K τt N : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K) (n : Fin N) :
    MemLp (fun ω : UplinkPilotSpace M K τt N ↦ ((ω m).2 * Φ) n k) 2
      (uplinkPilotMeasure M K τt N) := by
  have hmem := memLp_apply_complexGaussianMatrix N K 0 1 n k 2 (by simp)
  simpa [Function.comp_def, stdComplexGaussianMatrix_def] using
    (hasLaw_despreadNoise_internal (M := M) (K := K) (τt := τt) (N := N) hΦ m).memLp_comp hmem

private lemma coord_second_moment {M K τt N : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K) (n : Fin N) (c₁ c₂ : ℂ) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖c₁ * (ω m).1 k n + c₂ * ((ω m).2 * Φ) n k‖ ^ 2 ∂uplinkPilotMeasure M K τt N =
      ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
  let P := uplinkPilotMeasure M K τt N
  let z₁ : UplinkPilotSpace M K τt N → ℂ := fun ω ↦ (ω m).1 k n
  let z₂ : UplinkPilotSpace M K τt N → ℂ := fun ω ↦ ((ω m).2 * Φ) n k
  have hz₁_law := hasLaw_smallScaleFading_internal (M := M) (K := K) (τt := τt) (N := N) m k
  have hz₂_law := hasLaw_despreadNoise_internal (M := M) (K := K) (τt := τt) (N := N) hΦ m
  have hz₁_mem : MemLp z₁ 2 P := memLp_fading_coord m k n
  have hz₂_mem : MemLp z₂ 2 P := memLp_despreadNoise_coord hΦ m k n
  have hz₁_sq : ∫ ω, ‖z₁ ω‖ ^ 2 ∂P = 1 := by
    have h1 := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
      Matrix.PosDef.one.posSemidef n
    simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] at h1
    have hc : Continuous fun z : Fin N → ℂ ↦ ‖z n‖ ^ 2 := by fun_prop
    have h2 := hz₁_law.integral_comp hc.aestronglyMeasurable
    simpa [z₁, Function.comp_def] using h2.trans h1
  have hz₂_sq : ∫ ω, ‖z₂ ω‖ ^ 2 ∂P = 1 := by
    have hrow := hasLaw_star_row_complexGaussianMatrix N K 0 (1 : Matrix (Fin K) (Fin K) ℂ) n
    have h0 : (star ((0 : Matrix (Fin N) (Fin K) ℂ) n) : Fin K → ℂ) = 0 := by ext; simp
    rw [h0] at hrow
    have h1 := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin K → ℂ)
      Matrix.PosDef.one.posSemidef k
    simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] at h1
    have hstar : (fun X : Matrix (Fin N) (Fin K) ℂ ↦ ‖X n k‖ ^ 2) =
        (fun z : Fin K → ℂ ↦ ‖z k‖ ^ 2) ∘ fun X ↦ star (X n) := by funext X; simp
    have hev1 : ∫ X : Matrix (Fin N) (Fin K) ℂ, ‖X n k‖ ^ 2 ∂stdComplexGaussianMatrix N K =
        ∫ z : Fin K → ℂ, ‖z k‖ ^ 2 ∂properComplexGaussianMeasure (0 : Fin K → ℂ) 1 := by
      rw [stdComplexGaussianMatrix_def, hstar]
      exact hrow.integral_comp
        (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun z : Fin K → ℂ ↦ ‖z k‖ ^ 2))
    have hev2 : ∫ ω, ‖z₂ ω‖ ^ 2 ∂P =
        ∫ X : Matrix (Fin N) (Fin K) ℂ, ‖X n k‖ ^ 2 ∂stdComplexGaussianMatrix N K := by
      simpa [z₂, Function.comp_def] using hz₂_law.integral_comp
        (Continuous.aestronglyMeasurable
          (by fun_prop : Continuous fun X : Matrix (Fin N) (Fin K) ℂ ↦ ‖X n k‖ ^ 2))
    exact hev2.trans (hev1.trans h1)
  have hz₁_int : ∫ ω, z₁ ω ∂P = 0 := by
    have hproj := (ContinuousLinearMap.proj n : (Fin N → ℂ) →L[ℝ] ℂ).integral_comp_comm
      (IsGaussian.integrable_id (μ := properComplexGaussianMeasure (0 : Fin N → ℂ) 1))
    simp only [id_eq, integral_id_properComplexGaussianMeasure, ContinuousLinearMap.proj_apply,
      Pi.zero_apply] at hproj
    have hc : Continuous fun z : Fin N → ℂ ↦ z n := by fun_prop
    have h2 := hz₁_law.integral_comp hc.aestronglyMeasurable
    simpa [z₁, Function.comp_def] using h2.trans hproj
  have hz₁₂_indep : z₁ ⟂ᵢ[P] z₂ := by
    have hm₂ : Measurable (fun X : Matrix (Fin N) (Fin τt) ℂ ↦ (X * Φ) n k) := by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun t _ ↦ Matrix.measurable_apply.mul_const _
    exact (indepFun_fading_pilotNoise m).comp ((measurable_pi_apply n).comp (measurable_pi_apply k))
      hm₂
  have hcross_mem : Integrable (fun ω ↦ (c₁ * z₁ ω) * star (c₂ * z₂ ω)) P :=
    (hz₁_mem.const_mul c₁).integrable_mul (hz₂_mem.const_mul c₂).star
  have hcross_zero : ∫ ω, (c₁ * z₁ ω * star (c₂ * z₂ ω)).re ∂P = 0 := by
    have hcross_indep : (fun ω ↦ c₁ * z₁ ω) ⟂ᵢ[P] (fun ω ↦ star (c₂ * z₂ ω)) :=
      hz₁₂_indep.comp (measurable_const.mul measurable_id)
        (continuous_star.measurable.comp (measurable_const.mul measurable_id))
    have hre : ∫ ω, (c₁ * z₁ ω * star (c₂ * z₂ ω)).re ∂P =
        (∫ ω, c₁ * z₁ ω * star (c₂ * z₂ ω) ∂P).re := by
      simpa only [RCLike.re_eq_complex_re] using integral_re hcross_mem
    have hmul := hcross_indep.integral_fun_mul_eq_mul_integral
      ((hz₁_mem.const_mul c₁).aestronglyMeasurable)
      ((hz₂_mem.const_mul c₂).star.aestronglyMeasurable)
    have hcz₁ : ∫ ω, c₁ * z₁ ω ∂P = 0 := by rw [integral_const_mul, hz₁_int, mul_zero]
    rw [hre, hmul, hcz₁, zero_mul, Complex.zero_re]
  have hsplit (ω : UplinkPilotSpace M K τt N) :
      ‖c₁ * z₁ ω + c₂ * z₂ ω‖ ^ 2 =
        ‖c₁‖ ^ 2 * ‖z₁ ω‖ ^ 2 + ‖c₂‖ ^ 2 * ‖z₂ ω‖ ^ 2 +
          2 * (c₁ * z₁ ω * star (c₂ * z₂ ω)).re := by
    have h := congrArg Complex.re
      (show (c₁ * z₁ ω + c₂ * z₂ ω) * star (c₁ * z₁ ω + c₂ * z₂ ω) =
          (c₁ * z₁ ω) * star (c₁ * z₁ ω) + (c₂ * z₂ ω) * star (c₂ * z₂ ω) +
          ((c₁ * z₁ ω) * star (c₂ * z₂ ω) + star ((c₁ * z₁ ω) * star (c₂ * z₂ ω))) by
        simp only [star_add, star_mul, star_star]; ring)
    simp only [Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.conj_re, norm_mul, mul_pow] at h
    rw [Complex.star_def]; linarith
  have hi1 : Integrable (fun ω ↦ ‖c₁‖ ^ 2 * ‖z₁ ω‖ ^ 2) P :=
    (hz₁_mem.integrable_norm_pow two_ne_zero).const_mul _
  have hi2 : Integrable (fun ω ↦ ‖c₂‖ ^ 2 * ‖z₂ ω‖ ^ 2) P :=
    (hz₂_mem.integrable_norm_pow two_ne_zero).const_mul _
  have hi3 : Integrable (fun ω ↦ 2 * (c₁ * z₁ ω * star (c₂ * z₂ ω)).re) P :=
    (hcross_mem.re).const_mul 2
  have ha1 := integral_add (hi1.add hi2) hi3
  have ha2 := integral_add hi1 hi2
  simp only [Pi.add_apply] at ha1 ha2
  change ∫ ω, ‖c₁ * z₁ ω + c₂ * z₂ ω‖ ^ 2 ∂P = _
  rw [show (fun ω ↦ ‖c₁ * z₁ ω + c₂ * z₂ ω‖ ^ 2) = fun ω ↦ ‖c₁‖ ^ 2 * ‖z₁ ω‖ ^ 2 +
      ‖c₂‖ ^ 2 * ‖z₂ ω‖ ^ 2 + 2 * (c₁ * z₁ ω * star (c₂ * z₂ ω)).re from funext hsplit,
    ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul, hz₁_sq, hz₂_sq,
    hcross_zero]
  ring

private lemma mse_linear_coeff {M K τt N : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K) (c₁ c₂ : ℂ) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖WithLp.toLp 2 (c₁ • (ω m).1 k + c₂ • fun n ↦ ((ω m).2 * Φ) n k)‖ ^ 2
          ∂uplinkPilotMeasure M K τt N =
      (N : ℝ) * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
  let P := uplinkPilotMeasure M K τt N
  have hnorm (ω : UplinkPilotSpace M K τt N) :
      ‖WithLp.toLp 2 (c₁ • (ω m).1 k + c₂ • fun n ↦ ((ω m).2 * Φ) n k)‖ ^ 2 =
        ∑ n : Fin N, ‖c₁ * (ω m).1 k n + c₂ * ((ω m).2 * Φ) n k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hint : ∀ n : Fin N,
      Integrable (fun ω : UplinkPilotSpace M K τt N ↦
        ‖c₁ * (ω m).1 k n + c₂ * ((ω m).2 * Φ) n k‖ ^ 2) P := fun n ↦
    (((memLp_fading_coord m k n).const_mul c₁).add
      ((memLp_despreadNoise_coord hΦ m k n).const_mul c₂)).integrable_norm_pow two_ne_zero
  change ∫ ω : UplinkPilotSpace M K τt N,
      ‖WithLp.toLp 2 (c₁ • (ω m).1 k + c₂ • fun n ↦ ((ω m).2 * Φ) n k)‖ ^ 2 ∂P = _
  rw [show (fun ω : UplinkPilotSpace M K τt N ↦
      ‖WithLp.toLp 2 (c₁ • (ω m).1 k + c₂ • fun n ↦ ((ω m).2 * Φ) n k)‖ ^ 2) =
      fun ω ↦ ∑ n : Fin N, ‖c₁ * (ω m).1 k n + c₂ * ((ω m).2 * Φ) n k‖ ^ 2 from funext hnorm]
  rw [integral_finsetSum Finset.univ fun n _ ↦ hint n,
    Finset.sum_congr rfl fun n _ ↦ coord_second_moment hΦ m k n c₁ c₂]
  simp
  ring

/-- Exact mean-square error of an arbitrary scalar linear estimator `w • y_{p,mk}`. -/
theorem mse_linearPilotEstimate {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) {m : Fin M} {k : Fin K}
    (hβ : 0 ≤ β m k) (w : ℂ) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖WithLp.toLp 2 (linearPilotEstimate ρt β Φ w ω m k - channelVec β ω m k)‖ ^ 2
          ∂uplinkPilotMeasure M K τt N =
      (N : ℝ) * (‖w * (Real.sqrt ((τt : ℝ) * ρt) : ℂ) - 1‖ ^ 2 * β m k + ‖w‖ ^ 2) := by
  have hfn : (fun ω : UplinkPilotSpace M K τt N ↦
      ‖WithLp.toLp 2 (linearPilotEstimate ρt β Φ w ω m k - channelVec β ω m k)‖ ^ 2) =
      fun ω ↦ ‖WithLp.toLp 2
        (((w * (Real.sqrt ((τt : ℝ) * ρt) : ℂ) - 1) * (Real.sqrt (β m k) : ℂ)) • (ω m).1 k +
          w • fun n ↦ ((ω m).2 * Φ) n k)‖ ^ 2 := by
    funext ω
    rw [linearPilotEstimate_sub_channelVec ρt β hΦ]
  rw [hfn, mse_linear_coeff hΦ m k _ w, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hβ]

private lemma mse_quadratic_identity (τt ρt B : ℝ) (hτ : 0 ≤ τt) (hρ : 0 ≤ ρt) (hB : 0 ≤ B)
    (w : ℂ) :
    ‖w * (Real.sqrt (τt * ρt) : ℂ) - 1‖ ^ 2 * B + ‖w‖ ^ 2 =
      (τt * ρt * B + 1) * ‖w - (mmseWeight τt ρt B : ℂ)‖ ^ 2 +
        (B - mmseGain τt ρt B) := by
  set s := Real.sqrt (τt * ρt)
  have hs : s ^ 2 = τt * ρt := Real.sq_sqrt (mul_nonneg hτ hρ)
  have hsqrt : Real.sqrt (τt * ρt) = s := rfl
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, mul_zero, sub_zero]
  rw [mmseWeight_def, mmseGain_def, hsqrt, ← hs]
  field_simp
  ring

/-- Completing-the-square identity for scalar linear estimator MSE around `mmseWeight`. -/
theorem mse_linearPilotEstimate_eq_add {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt)
    {m : Fin M} {k : Fin K} (hβ : 0 ≤ β m k) (w : ℂ) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖WithLp.toLp 2 (linearPilotEstimate ρt β Φ w ω m k - channelVec β ω m k)‖ ^ 2
          ∂uplinkPilotMeasure M K τt N =
      (N : ℝ) * (((τt : ℝ) * ρt * β m k + 1) *
        ‖w - (mmseWeight (τt : ℝ) ρt (β m k) : ℂ)‖ ^ 2 +
          (β m k - mmseGain (τt : ℝ) ρt (β m k))) := by
  rw [mse_linearPilotEstimate ρt β hΦ hβ w,
    mse_quadratic_identity (τt : ℝ) ρt (β m k) (Nat.cast_nonneg τt) hρ hβ w]

/-- Exact MMSE achieved by `gHat`: `N * (β_{mk} - γ_{mk})`. -/
theorem mse_gHat_eq {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt)
    {m : Fin M} {k : Fin K} (hβ : 0 ≤ β m k) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖WithLp.toLp 2 (gHat ρt β Φ ω m k - channelVec β ω m k)‖ ^ 2
          ∂uplinkPilotMeasure M K τt N =
      (N : ℝ) * (β m k - mmseGain (τt : ℝ) ρt (β m k)) := by
  have h := mse_linearPilotEstimate_eq_add (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ hρ hβ (mmseWeight (τt : ℝ) ρt (β m k) : ℂ)
  simpa [linearPilotEstimate_mmseWeight] using h

/-- Optimality of `gHat`: its MSE is at most that of every scalar linear estimator
`w • y_{p,mk}`. -/
theorem mse_gHat_le {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt)
    {m : Fin M} {k : Fin K} (hβ : 0 ≤ β m k) (w : ℂ) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖WithLp.toLp 2 (gHat ρt β Φ ω m k - channelVec β ω m k)‖ ^ 2
          ∂uplinkPilotMeasure M K τt N ≤
      ∫ ω : UplinkPilotSpace M K τt N,
        ‖WithLp.toLp 2 (linearPilotEstimate ρt β Φ w ω m k - channelVec β ω m k)‖ ^ 2
          ∂uplinkPilotMeasure M K τt N := by
  rw [mse_gHat_eq ρt β hΦ hρ hβ, mse_linearPilotEstimate_eq_add ρt β hΦ hρ hβ w]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  have hden : 0 ≤ (τt : ℝ) * ρt * β m k + 1 := by positivity
  nlinarith [sq_nonneg ‖w - (mmseWeight (τt : ℝ) ρt (β m k) : ℂ)‖]

/-- Unique LMMSE characterization: when `0 < N`, `0 ≤ ρt`, and `0 ≤ β_{mk}`, a scalar linear
estimator achieves the minimum MSE if and only if `w = mmseWeight τt ρt (β m k)`. -/
theorem mse_linearPilotEstimate_eq_min_iff {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hN : 0 < N) (hρ : 0 ≤ ρt)
    {m : Fin M} {k : Fin K} (hβ : 0 ≤ β m k) (w : ℂ) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖WithLp.toLp 2 (linearPilotEstimate ρt β Φ w ω m k - channelVec β ω m k)‖ ^ 2
          ∂uplinkPilotMeasure M K τt N =
      ∫ ω : UplinkPilotSpace M K τt N,
        ‖WithLp.toLp 2 (gHat ρt β Φ ω m k - channelVec β ω m k)‖ ^ 2
          ∂uplinkPilotMeasure M K τt N ↔
      w = (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) := by
  rw [mse_linearPilotEstimate_eq_add ρt β hΦ hρ hβ w, mse_gHat_eq ρt β hΦ hρ hβ]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : (0 : ℝ) < (τt : ℝ) * ρt * β m k + 1 := by positivity
  constructor
  · intro h
    have hmul := mul_left_cancel₀ hNpos.ne' h
    have hzero : ((τt : ℝ) * ρt * β m k + 1) *
        ‖w - (mmseWeight (τt : ℝ) ρt (β m k) : ℂ)‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact absurd h1 hden.ne'
    · rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h2
      exact h2
  · intro hw
    rw [hw, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]

end Papers.arxiv_2404_17263
