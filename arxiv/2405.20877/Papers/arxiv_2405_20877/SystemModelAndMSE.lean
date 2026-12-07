module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos,
   George K. Karagiannidis, "Waveform Design for Over-the-Air Computing", arXiv:2405.20877 (v2),
   https://arxiv.org/abs/2405.20877v2, DOI: https://doi.org/10.1109/TWC.2025.3613838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20877.Waveforms
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Over-the-Air Computing System Model and MSE Analysis

This module formalizes the narrowband over-the-air (OTA) computing system model under transmitter
synchronization errors and intersymbol interference (ISI), together with the exact conditional and
expected mean squared error (MSE) derivations and the equivalence between multi-transmitter
synchronization errors and a single common receiver synchronization error.

## Main declarations

- `waveformEnergy`, `waveformEnergy_nonneg`, `abs_le_sqrt_div_iff`: pulse waveform energy and
  equivalence between the transmit power constraint `b ^ 2 * E ≤ Pmax` and
  `|b| ≤ √(Pmax / E)`.
- `receivedSignalNoISI`, `isiIndexSet`, `receivedSignalISI`, `idealTargetSignal`,
  `receivedSignalSingleSync`: baseband received signals without ISI, with ISI across `2 * halfMu`
  adjacent symbol intervals, and under a single receiver synchronization error, alongside the
  ideal sum target.
- `condMSENoISI`, `condMSEISI`, `otaMSENoISI`, `otaMSEISI`, `effectiveISIMoment`,
  `otaMSEISI_eq_otaMSENoISI`: conditional MSE given synchronization offsets, expected MSE in
  terms of first and second desynchronized waveform moments, and reduction of the ISI MSE to
  the no-ISI form via the effective second moment `∑ q ∈ [-halfMu, halfMu], tildeEps q`.
- `OTAStochasticVariables`, `IsNormalizedOTAVariables`: stochastic system variables and normalized
  second-order statistical assumptions.
- `integral_sq_sub_receivedSignalNoISI_eq`, `integral_condMSENoISI_eq_otaMSENoISI`,
  `integral_sq_sub_receivedSignalISI_eq`, `integral_condMSEISI_eq_otaMSEISI`: exact MSE
  identities without and with ISI.
- `singleReceiverSync_mse_eq_otaMSEISI`, `multiTransmitterSync_mse_eq_otaMSEISI`,
  `singleReceiverSync_mse_eq_multiTransmitterSync_mse`: invariance of expected OTA MSE when
  replacing independent/identical-law transmitter synchronization errors by a single common
  receiver synchronization error.
- `exists_normalizedOTAVariables`, `appendixC_intermediate_sq_ne`: non-vacuity witness on a
  Gaussian product probability space and counterexample to the squared-moment typographical slip in
  the intermediate display of Appendix C.

## Source correspondence

Formalized from `arXiv:2405.20877v2` (`Final.tex`):
- Section II-C: waveform energy `E = ∫ |z(t)|^2 dt`, transmit power constraint
  `|b_k|^2 E ≤ P_max ↔ |b_k| ≤ √(P_max / E)`, and Eqs. (6)–(8).
- Section III-A: Eqs. (9) and (15).
- Section III-B: Eqs. (26) and (27) and
  effective moment `\hat{ε} = ∑_{q=-μ/2}^{μ/2} \tilde{ε}_q`.
- Section IV-A & Appendix C: Proposition 3, Eqs. (59)–(61), and proof `\label{app:lemma3}`.

## Formalization Notes

All main definitions, MSE identities, and Proposition 3 hold as stated.
In the unnumbered intermediate display of Appendix C (`\label{app:lemma3}`, `Final.tex` line 2391,
immediately preceding `= \mathrm{MSE}^{\mathrm{ISI}}(a, \bm{b})`), the source writes
`(a b_k h_k \tilde{\epsilon}_q)^2` instead of `(a b_k h_k)^2 \tilde{\epsilon}_q`; this step is
repaired in `singleReceiverSync_mse_eq_otaMSEISI` and refuted literally on genuine carriers in
`appendixC_intermediate_sq_ne`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_20877

/-! ### Waveform Energy and Transmit Power Constraint -/

/-- Total energy `∫ t, (z t) ^ 2` of a real-valued pulse waveform `z : ℝ → ℝ`. -/
noncomputable def waveformEnergy (z : ℝ → ℝ) : ℝ := ∫ t : ℝ, (z t) ^ 2

/-- Unfolding lemma for `waveformEnergy`. -/
theorem waveformEnergy_def (z : ℝ → ℝ) : waveformEnergy z = ∫ t : ℝ, (z t) ^ 2 := rfl

/-- The energy of any real-valued waveform is nonnegative. -/
theorem waveformEnergy_nonneg (z : ℝ → ℝ) : 0 ≤ waveformEnergy z :=
  integral_nonneg fun t ↦ sq_nonneg (z t)

/-- Equivalence between the quadratic transmit power constraint `b ^ 2 * E ≤ Pmax` and the
amplitude bound `|b| ≤ √(Pmax / E)` for positive waveform energy `0 < E` and nonnegative power
budget `0 ≤ Pmax`. -/
theorem abs_le_sqrt_div_iff {b E Pmax : ℝ} (hE : 0 < E) (hP : 0 ≤ Pmax) :
    b ^ 2 * E ≤ Pmax ↔ |b| ≤ Real.sqrt (Pmax / E) := by
  rw [← le_div_iff₀ hE, ← sq_abs b]
  refine ⟨Real.le_sqrt_of_sq_le, fun h ↦ ?_⟩
  calc
    |b| ^ 2 ≤ (Real.sqrt (Pmax / E)) ^ 2 := pow_le_pow_left₀ (abs_nonneg b) h 2
    _ = Pmax / E := Real.sq_sqrt (div_nonneg hP hE.le)

/-! ### Deterministic Signal and MSE Formulas -/

/-- Received baseband signal at the fusion center in the absence of ISI, with symbol period `T`,
receiver gain `a`, waveforms `z`, transmit equalization factors `b`, real channel gains `h`,
current symbols `x₀`, normalized synchronization offsets `ε`, and additive noise `n`. -/
def receivedSignalNoISI {K : ℕ} (T a : ℝ) (z : Fin K → ℝ → ℝ) (b h x₀ ε : Fin K → ℝ)
    (n : ℝ) : ℝ :=
  a * ((∑ k : Fin K, x₀ k * z k (ε k * T) * b k * h k) + n)

/-- Unfolding lemma for `receivedSignalNoISI`. -/
theorem receivedSignalNoISI_def {K : ℕ} (T a : ℝ) (z : Fin K → ℝ → ℝ) (b h x₀ ε : Fin K → ℝ)
    (n : ℝ) :
    receivedSignalNoISI T a z b h x₀ ε n =
      a * ((∑ k : Fin K, x₀ k * z k (ε k * T) * b k * h k) + n) := rfl

/-- Finite index set `{-halfMu, ..., halfMu} \ {0}` of nonzero relative symbol offsets
contributing to intersymbol interference when `μ = 2 * halfMu` adjacent symbols interfere. -/
def isiIndexSet (halfMu : ℕ) : Finset ℤ :=
  (Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ)).erase 0

/-- Unfolding lemma for `isiIndexSet`. -/
theorem isiIndexSet_def (halfMu : ℕ) :
    isiIndexSet halfMu = (Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ)).erase 0 := rfl

/-- Membership characterization for `isiIndexSet`. -/
@[simp, grind =]
theorem mem_isiIndexSet {halfMu : ℕ} {q : ℤ} :
    q ∈ isiIndexSet halfMu ↔ -(halfMu : ℤ) ≤ q ∧ q ≤ halfMu ∧ q ≠ 0 := by
  rw [isiIndexSet, Finset.mem_erase, Finset.mem_Icc]
  tauto

/-- Received baseband signal at the fusion center in the presence of both per-device
synchronization offsets `ε` and intersymbol interference across `isiIndexSet halfMu`. -/
def receivedSignalISI {K : ℕ} (halfMu : ℕ) (T a : ℝ) (z : Fin K → ℝ → ℝ) (b h : Fin K → ℝ)
    (x : Fin K → ℤ → ℝ) (ε : Fin K → ℝ) (n : ℝ) : ℝ :=
  a * ((∑ k : Fin K, x k 0 * z k (ε k * T) * b k * h k) + n) +
    a * (∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, x k q * z k (T * (q + ε k)) * b k * h k)

/-- Unfolding lemma for `receivedSignalISI`. -/
theorem receivedSignalISI_def {K : ℕ} (halfMu : ℕ) (T a : ℝ) (z : Fin K → ℝ → ℝ)
    (b h : Fin K → ℝ) (x : Fin K → ℤ → ℝ) (ε : Fin K → ℝ) (n : ℝ) :
    receivedSignalISI halfMu T a z b h x ε n =
      a * ((∑ k : Fin K, x k 0 * z k (ε k * T) * b k * h k) + n) +
        a * (∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K,
          x k q * z k (T * (q + ε k)) * b k * h k) := rfl

/-- Ideal target sum `∑ k, x₀ k` of the current transmitted symbols across all `K` devices. -/
def idealTargetSignal {K : ℕ} (x₀ : Fin K → ℝ) : ℝ := ∑ k : Fin K, x₀ k

/-- Unfolding lemma for `idealTargetSignal`. -/
theorem idealTargetSignal_def {K : ℕ} (x₀ : Fin K → ℝ) :
    idealTargetSignal x₀ = ∑ k : Fin K, x₀ k := rfl

/-- Received baseband signal with ISI when all devices share a single common receiver
synchronization offset `ε`. -/
def receivedSignalSingleSync {K : ℕ} (halfMu : ℕ) (T a : ℝ) (z : Fin K → ℝ → ℝ)
    (b h : Fin K → ℝ) (x : Fin K → ℤ → ℝ) (ε n : ℝ) : ℝ :=
  receivedSignalISI halfMu T a z b h x (fun _ ↦ ε) n

/-- Unfolding lemma for `receivedSignalSingleSync`. -/
theorem receivedSignalSingleSync_def {K : ℕ} (halfMu : ℕ) (T a : ℝ) (z : Fin K → ℝ → ℝ)
    (b h : Fin K → ℝ) (x : Fin K → ℤ → ℝ) (ε n : ℝ) :
    receivedSignalSingleSync halfMu T a z b h x ε n =
      receivedSignalISI halfMu T a z b h x (fun _ ↦ ε) n := rfl

/-- Conditional MSE without ISI given fixed synchronization offsets `ε`, after taking expectation
over normalized zero-mean unit-variance data symbols and zero-mean noise of variance `σSq`. -/
def condMSENoISI {K : ℕ} (T a σSq : ℝ) (z : Fin K → ℝ → ℝ) (b h ε : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, (a * z k (ε k * T) * b k * h k - 1) ^ 2) + σSq * a ^ 2

/-- Unfolding lemma for `condMSENoISI`. -/
theorem condMSENoISI_def {K : ℕ} (T a σSq : ℝ) (z : Fin K → ℝ → ℝ) (b h ε : Fin K → ℝ) :
    condMSENoISI T a σSq z b h ε =
      (∑ k : Fin K, (a * z k (ε k * T) * b k * h k - 1) ^ 2) + σSq * a ^ 2 := rfl

/-- Conditional MSE with ISI across `isiIndexSet halfMu` given fixed synchronization offsets `ε`,
after taking expectation over normalized data symbols and noise of variance `σSq`. -/
def condMSEISI {K : ℕ} (halfMu : ℕ) (T a σSq : ℝ) (z : Fin K → ℝ → ℝ)
    (b h ε : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, (a * z k (ε k * T) * b k * h k - 1) ^ 2) + σSq * a ^ 2 +
    ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, (a * z k (T * (q + ε k)) * b k * h k) ^ 2

/-- Unfolding lemma for `condMSEISI`. -/
theorem condMSEISI_def {K : ℕ} (halfMu : ℕ) (T a σSq : ℝ) (z : Fin K → ℝ → ℝ)
    (b h ε : Fin K → ℝ) :
    condMSEISI halfMu T a σSq z b h ε =
      (∑ k : Fin K, (a * z k (ε k * T) * b k * h k - 1) ^ 2) + σSq * a ^ 2 +
        ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, (a * z k (T * (q + ε k)) * b k * h k) ^ 2 := rfl

/-- Expected OTA MSE without ISI expressed in terms of the first moment `ε₁` and second moment
`ε₂` of the desynchronized waveform at `t = 0`. -/
def otaMSENoISI {K : ℕ} (ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ) (b : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, ((a * b k * h k) ^ 2 * ε₂ + 1)) -
    2 * (∑ k : Fin K, a * b k * h k * ε₁) + σSq * a ^ 2

/-- Unfolding lemma for `otaMSENoISI`. -/
theorem otaMSENoISI_def {K : ℕ} (ε₁ ε₂ σSq : ℝ) (h : Fin K → ℝ) (a : ℝ) (b : Fin K → ℝ) :
    otaMSENoISI ε₁ ε₂ σSq h a b =
      (∑ k : Fin K, ((a * b k * h k) ^ 2 * ε₂ + 1)) -
        2 * (∑ k : Fin K, a * b k * h k * ε₁) + σSq * a ^ 2 := rfl

/-- Expected OTA MSE with ISI expressed in terms of the first moment `checkEps` at `q = 0` and
the second moments `tildeEps q` at relative symbol offsets `q ∈ [-halfMu, halfMu]`. -/
def otaMSEISI {K : ℕ} (halfMu : ℕ) (checkEps : ℝ) (tildeEps : ℤ → ℝ) (σSq : ℝ)
    (h : Fin K → ℝ) (a : ℝ) (b : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, ((a * b k * h k) ^ 2 * tildeEps 0 + 1)) -
    2 * (∑ k : Fin K, a * b k * h k * checkEps) +
    (∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, (a * b k * h k) ^ 2 * tildeEps q) +
    σSq * a ^ 2

/-- Unfolding lemma for `otaMSEISI`. -/
theorem otaMSEISI_def {K : ℕ} (halfMu : ℕ) (checkEps : ℝ) (tildeEps : ℤ → ℝ) (σSq : ℝ)
    (h : Fin K → ℝ) (a : ℝ) (b : Fin K → ℝ) :
    otaMSEISI halfMu checkEps tildeEps σSq h a b =
      (∑ k : Fin K, ((a * b k * h k) ^ 2 * tildeEps 0 + 1)) -
        2 * (∑ k : Fin K, a * b k * h k * checkEps) +
        (∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, (a * b k * h k) ^ 2 * tildeEps q) +
        σSq * a ^ 2 := rfl

/-- Effective total second-order waveform moment `∑ q ∈ [-halfMu, halfMu], tildeEps q`
aggregating the desired symbol slot `q = 0` and all ISI slots `q ≠ 0`. -/
def effectiveISIMoment (halfMu : ℕ) (tildeEps : ℤ → ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ), tildeEps q

/-- Unfolding lemma for `effectiveISIMoment`. -/
theorem effectiveISIMoment_def (halfMu : ℕ) (tildeEps : ℤ → ℝ) :
    effectiveISIMoment halfMu tildeEps =
      ∑ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ), tildeEps q := rfl

/-- Structural reduction showing that the expected OTA MSE with ISI equals the no-ISI OTA MSE
with first moment `checkEps` and second moment `effectiveISIMoment halfMu tildeEps`. -/
theorem otaMSEISI_eq_otaMSENoISI {K : ℕ} (halfMu : ℕ) (checkEps : ℝ) (tildeEps : ℤ → ℝ)
    (σSq : ℝ) (h : Fin K → ℝ) (a : ℝ) (b : Fin K → ℝ) :
    otaMSEISI halfMu checkEps tildeEps σSq h a b =
      otaMSENoISI checkEps (effectiveISIMoment halfMu tildeEps) σSq h a b := by
  have hZeroMem : (0 : ℤ) ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ) :=
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hSplit :
      effectiveISIMoment halfMu tildeEps =
        tildeEps 0 + ∑ q ∈ isiIndexSet halfMu, tildeEps q := by
    rw [effectiveISIMoment, isiIndexSet]
    exact (Finset.add_sum_erase (Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ)) tildeEps hZeroMem).symm
  rw [otaMSEISI, otaMSENoISI, hSplit]
  have hSwap :
      (∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, (a * b k * h k) ^ 2 * tildeEps q) =
        ∑ k : Fin K, (a * b k * h k) ^ 2 * (∑ q ∈ isiIndexSet halfMu, tildeEps q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hSwap]
  have hCombine :
      (∑ k : Fin K, ((a * b k * h k) ^ 2 * tildeEps 0 + 1)) +
          ∑ k : Fin K, (a * b k * h k) ^ 2 * (∑ q ∈ isiIndexSet halfMu, tildeEps q) =
        ∑ k : Fin K, ((a * b k * h k) ^ 2 * (tildeEps 0 + ∑ q ∈ isiIndexSet halfMu, tildeEps q) +
          1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-! ### Stochastic Signal Model, Expected MSE Derivations, and Proposition 3 -/

/-- Random variables on sample space `Ω` for a `K`-device OTA computing
system: device symbol streams `x`, additive receiver noise `n`, per-device transmitter
synchronization errors `ε`, and a common receiver synchronization error `εCommon`. -/
structure OTAStochasticVariables (Ω : Type*) (K : ℕ) where
  /-- Transmitted symbol of device `k` at relative time slot `q`. -/
  x : Fin K → ℤ → Ω → ℝ
  /-- Additive receiver noise. -/
  n : Ω → ℝ
  /-- Per-device normalized transmitter synchronization error. -/
  ε : Fin K → Ω → ℝ
  /-- Common normalized receiver synchronization error. -/
  εCommon : Ω → ℝ

/-- Normalized statistical assumptions for `v : OTAStochasticVariables Ω K` with ISI window
half-width `halfMu`, noise variance `σSq`, and synchronization-error marginal law `μEps`:
1. All active symbols `v.x k q` (`|q| ≤ halfMu`) and noise `v.n` are square-integrable, zero-mean,
   with unit symbol variance and noise second moment `σSq`.
2. Distinct active slots `(k₁, q₁) ≠ (k₂, q₂)` are uncorrelated, and each `v.x k q` is
   uncorrelated with `v.n`.
3. Every `v.ε k` and `v.εCommon` is measurable with marginal distribution `μEps`.
4. The synchronization errors `(v.ε, v.εCommon)` are independent of `(v.x, v.n)`. -/
def IsNormalizedOTAVariables {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (halfMu : ℕ) (σSq : ℝ) (μEps : Measure ℝ) (v : OTAStochasticVariables Ω K) : Prop :=
  (∀ k : Fin K, ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ), MemLp (v.x k q) 2 P) ∧
  (∀ k : Fin K, ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ), ∫ ω, v.x k q ω ∂P = 0) ∧
  (∀ k : Fin K, ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
    ∫ ω, (v.x k q ω) ^ 2 ∂P = 1) ∧
  (∀ k₁ : Fin K, ∀ q₁ ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
    ∀ k₂ : Fin K, ∀ q₂ ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      (k₁, q₁) ≠ (k₂, q₂) → ∫ ω, v.x k₁ q₁ ω * v.x k₂ q₂ ω ∂P = 0) ∧
  MemLp v.n 2 P ∧
  ∫ ω, v.n ω ∂P = 0 ∧
  ∫ ω, (v.n ω) ^ 2 ∂P = σSq ∧
  (∀ k : Fin K, ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
    ∫ ω, v.x k q ω * v.n ω ∂P = 0) ∧
  (∀ k : Fin K, Measurable (v.ε k)) ∧
  Measurable v.εCommon ∧
  (∀ k : Fin K, P.map (v.ε k) = μEps) ∧
  P.map v.εCommon = μEps ∧
  IndepFun (fun ω ↦ ((fun k ↦ v.ε k ω), v.εCommon ω))
    (fun ω ↦ ((fun k q ↦ v.x k q ω), v.n ω)) P

section StochasticHelpers

private lemma zero_mem_windowIcc (halfMu : ℕ) :
    (0 : ℤ) ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ) :=
  Finset.mem_Icc.2 ⟨by omega, by omega⟩

private lemma integrable_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma IsNormalizedOTAVariables.x_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ} {v : OTAStochasticVariables Ω K}
    (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) {k : Fin K} {q : ℤ}
    (hq : q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ)) : MemLp (v.x k q) 2 P :=
  hv.1 k q hq

private lemma IsNormalizedOTAVariables.x_sq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v)
    {k : Fin K} {q : ℤ} (hq : q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ)) :
    ∫ ω, (v.x k q ω) ^ 2 ∂P = 1 :=
  hv.2.2.1 k q hq

private lemma IsNormalizedOTAVariables.x_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v)
    {k₁ : Fin K} {q₁ : ℤ} (hq₁ : q₁ ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ))
    {k₂ : Fin K} {q₂ : ℤ} (hq₂ : q₂ ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ))
    (hne : (k₁, q₁) ≠ (k₂, q₂)) : ∫ ω, v.x k₁ q₁ ω * v.x k₂ q₂ ω ∂P = 0 :=
  hv.2.2.2.1 k₁ q₁ hq₁ k₂ q₂ hq₂ hne

private lemma IsNormalizedOTAVariables.n_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ} {v : OTAStochasticVariables Ω K}
    (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) : MemLp v.n 2 P :=
  hv.2.2.2.2.1

private lemma IsNormalizedOTAVariables.n_sq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) :
    ∫ ω, (v.n ω) ^ 2 ∂P = σSq :=
  hv.2.2.2.2.2.2.1

private lemma IsNormalizedOTAVariables.x_mul_n_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v)
    {k : Fin K} {q : ℤ} (hq : q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ)) :
    ∫ ω, v.x k q ω * v.n ω ∂P = 0 :=
  hv.2.2.2.2.2.2.2.1 k q hq

private lemma IsNormalizedOTAVariables.ε_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ} {v : OTAStochasticVariables Ω K}
    (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) (k : Fin K) :
    Measurable (v.ε k) :=
  hv.2.2.2.2.2.2.2.2.1 k

private lemma IsNormalizedOTAVariables.εCommon_meas {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) :
    Measurable v.εCommon :=
  hv.2.2.2.2.2.2.2.2.2.1

private lemma IsNormalizedOTAVariables.ε_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ} {v : OTAStochasticVariables Ω K}
    (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) (k : Fin K) :
    P.map (v.ε k) = μEps :=
  hv.2.2.2.2.2.2.2.2.2.2.1 k

private lemma IsNormalizedOTAVariables.εCommon_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) :
    P.map v.εCommon = μEps :=
  hv.2.2.2.2.2.2.2.2.2.2.2.1

private lemma IsNormalizedOTAVariables.indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ} {v : OTAStochasticVariables Ω K}
    (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) :
    IndepFun (fun ω ↦ ((fun k ↦ v.ε k ω), v.εCommon ω))
      (fun ω ↦ ((fun k q ↦ v.x k q ω), v.n ω)) P :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2

private lemma IsNormalizedOTAVariables.restrictZero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) :
    IsNormalizedOTAVariables P 0 σSq μEps v := by
  have hMem : ∀ q ∈ Finset.Icc (-(0 : ℤ)) (0 : ℤ),
      q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ) := by
    intro q hq
    rw [Finset.mem_Icc] at hq ⊢
    omega
  exact ⟨fun k q hq ↦ hv.1 k q (hMem q hq),
    fun k q hq ↦ hv.2.1 k q (hMem q hq),
    fun k q hq ↦ hv.2.2.1 k q (hMem q hq),
    fun k₁ q₁ hq₁ k₂ q₂ hq₂ hne ↦ hv.2.2.2.1 k₁ q₁ (hMem q₁ hq₁) k₂ q₂ (hMem q₂ hq₂) hne,
    hv.n_memLp, hv.2.2.2.2.2.1, hv.n_sq_integral,
    fun k q hq ↦ hv.x_mul_n_integral (hMem q hq),
    hv.ε_meas, hv.εCommon_meas, hv.ε_map, hv.εCommon_map, hv.indep⟩

private def withCommonSync {Ω : Type*} {K : ℕ} (v : OTAStochasticVariables Ω K) :
    OTAStochasticVariables Ω K :=
  { v with ε := fun _ ↦ v.εCommon }

private lemma IsNormalizedOTAVariables.withCommonSync {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K halfMu : ℕ} {σSq : ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) :
    IsNormalizedOTAVariables P halfMu σSq μEps (Papers.arxiv_2405_20877.withCommonSync v) := by
  refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.n_memLp, hv.2.2.2.2.2.1, hv.n_sq_integral,
    hv.2.2.2.2.2.2.2.1, fun _ ↦ hv.εCommon_meas, hv.εCommon_meas,
    fun _ ↦ hv.εCommon_map, hv.εCommon_map, ?_⟩
  let φ : (Fin K → ℝ) × ℝ → (Fin K → ℝ) × ℝ := fun p ↦ ((fun _ ↦ p.2), p.2)
  have hProj : Measurable φ :=
    Measurable.prodMk (Measurable.of_eval fun _ ↦ measurable_snd) measurable_snd
  exact hv.indep.comp hProj measurable_id

private def slotGain {K : ℕ} (T a : ℝ) (z : Fin K → ℝ → ℝ) (b h : Fin K → ℝ)
    (k : Fin K) (q : ℤ) (t : ℝ) : ℝ :=
  if q = 0 then a * z k (t * T) * b k * h k - 1
  else a * z k (T * (q + t)) * b k * h k

private lemma measurable_slotGain {K : ℕ} (T a : ℝ) {z : Fin K → ℝ → ℝ}
    (hz : ∀ k : Fin K, Measurable (z k)) (b h : Fin K → ℝ) (k : Fin K) (q : ℤ) :
    Measurable (slotGain T a z b h k q) := by
  by_cases hq : q = 0
  · have hEq : slotGain T a z b h k q = fun t ↦ a * z k (t * T) * b k * h k - 1 := by
      ext t; simp [slotGain, hq]
    rw [hEq]
    exact ((((hz k).comp (measurable_id.mul_const T)).const_mul a).mul_const (b k)).mul_const
      (h k) |>.sub_const 1
  · have hEq : slotGain T a z b h k q = fun t ↦ a * z k (T * (q + t)) * b k * h k := by
      ext t; simp [slotGain, hq]
    rw [hEq]
    have hArg : Measurable (fun t : ℝ ↦ T * ((q : ℝ) + t)) :=
      (measurable_const.add measurable_id).const_mul T
    exact ((((hz k).comp hArg).const_mul a).mul_const (b k)).mul_const (h k)

private lemma memLp_slotGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K halfMu : ℕ} {T a : ℝ} {z : Fin K → ℝ → ℝ}
    {μEps : Measure ℝ}
    (hzMemLp : ∀ k : Fin K, ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      MemLp (fun t ↦ z k (T * (q + t))) 2 μEps)
    (b h : Fin K → ℝ) {ε : Fin K → Ω → ℝ} (hEpsMeas : ∀ k : Fin K, Measurable (ε k))
    (hEpsMap : ∀ k : Fin K, P.map (ε k) = μEps)
    {k : Fin K} {q : ℤ} (hq : q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ)) :
    MemLp (fun ω ↦ slotGain T a z b h k q (ε k ω)) 2 P := by
  have hBase : MemLp (fun ω ↦ z k (T * ((q : ℝ) + ε k ω))) 2 P := by
    have hMapMem : MemLp (fun t : ℝ ↦ z k (T * ((q : ℝ) + t))) 2 (P.map (ε k)) := by
      rw [hEpsMap k]
      exact hzMemLp k q hq
    exact hMapMem.comp_of_map (hEpsMeas k).aemeasurable
  by_cases hq0 : q = 0
  · subst hq0
    have hEq : (fun ω ↦ slotGain T a z b h k 0 (ε k ω)) =
        (fun ω ↦ (a * b k * h k) * z k (T * (((0 : ℤ) : ℝ) + ε k ω)) - 1) := by
      ext ω
      simp only [slotGain, ↓reduceIte, Int.cast_zero, zero_add, mul_comm (ε k ω) T]
      ring
    rw [hEq]
    exact (hBase.const_mul (a * b k * h k)).sub (memLp_const 1)
  · have hEq : (fun ω ↦ slotGain T a z b h k q (ε k ω)) =
        (fun ω ↦ (a * b k * h k) * z k (T * ((q : ℝ) + ε k ω))) := by
      ext ω
      simp only [slotGain, hq0, ite_false]
      ring
    rw [hEq]
    exact hBase.const_mul (a * b k * h k)

private lemma receivedSignalISI_sub_idealTargetSignal_eq {K : ℕ} (halfMu : ℕ) (T a : ℝ)
    (z : Fin K → ℝ → ℝ) (b h : Fin K → ℝ) (x : Fin K → ℤ → ℝ) (ε : Fin K → ℝ) (n : ℝ) :
    receivedSignalISI halfMu T a z b h x ε n - idealTargetSignal (fun k ↦ x k 0) =
      (∑ p ∈ (Finset.univ : Finset (Fin K)) ×ˢ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
        slotGain T a z b h p.1 p.2 (ε p.1) * x p.1 p.2) + a * n := by
  rw [receivedSignalISI, idealTargetSignal, Finset.sum_product]
  have hSplit :
      (∑ k : Fin K, ∑ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
        slotGain T a z b h k q (ε k) * x k q) =
      (∑ k : Fin K, (a * z k (ε k * T) * b k * h k - 1) * x k 0) +
        ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, a * (x k q * z k (T * (q + ε k)) * b k * h k) := by
    have hInner : ∀ k : Fin K,
        (∑ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
          slotGain T a z b h k q (ε k) * x k q) =
        (a * z k (ε k * T) * b k * h k - 1) * x k 0 +
          ∑ q ∈ isiIndexSet halfMu, a * (x k q * z k (T * (q + ε k)) * b k * h k) := by
      intro k
      rw [← Finset.add_sum_erase _ _ (zero_mem_windowIcc halfMu)]
      simp only [slotGain, ite_true, isiIndexSet]
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq0 : q ≠ 0 := (Finset.mem_erase.1 hq).1
      simp only [hq0, ite_false]
      ring
    simp_rw [hInner, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hSplit, mul_add]
  simp_rw [Finset.mul_sum]
  have hSub :
      (∑ k : Fin K, (a * z k (ε k * T) * b k * h k - 1) * x k 0) =
        (∑ k : Fin K, a * (x k 0 * z k (ε k * T) * b k * h k)) - ∑ k : Fin K, x k 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

private lemma condMSEISI_eq_sum_slotGain_sq {K : ℕ} (halfMu : ℕ) (T a σSq : ℝ)
    (z : Fin K → ℝ → ℝ) (b h ε : Fin K → ℝ) :
    condMSEISI halfMu T a σSq z b h ε =
      (∑ p ∈ (Finset.univ : Finset (Fin K)) ×ˢ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
        (slotGain T a z b h p.1 p.2 (ε p.1)) ^ 2) + σSq * a ^ 2 := by
  rw [condMSEISI, Finset.sum_product]
  have hSplit :
      (∑ k : Fin K, ∑ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
        (slotGain T a z b h k q (ε k)) ^ 2) =
      (∑ k : Fin K, (a * z k (ε k * T) * b k * h k - 1) ^ 2) +
        ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, (a * z k (T * (q + ε k)) * b k * h k) ^ 2 := by
    have hInner : ∀ k : Fin K,
        (∑ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
          (slotGain T a z b h k q (ε k)) ^ 2) =
        (a * z k (ε k * T) * b k * h k - 1) ^ 2 +
          ∑ q ∈ isiIndexSet halfMu, (a * z k (T * (q + ε k)) * b k * h k) ^ 2 := by
      intro k
      rw [← Finset.add_sum_erase _ _ (zero_mem_windowIcc halfMu)]
      simp only [slotGain, ite_true, isiIndexSet]
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq0 : q ≠ 0 := (Finset.mem_erase.1 hq).1
      simp only [hq0, ite_false]
    simp_rw [hInner, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  linarith

end StochasticHelpers

/-- Expected squared error with ISI equals the expectation of the conditional ISI MSE
`condMSEISI` over the synchronization offsets `v.ε`. -/
theorem integral_sq_sub_receivedSignalISI_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K halfMu : ℕ} {T a σSq : ℝ} {z : Fin K → ℝ → ℝ}
    {b h : Fin K → ℝ} {μEps : Measure ℝ} {v : OTAStochasticVariables Ω K}
    (hv : IsNormalizedOTAVariables P halfMu σSq μEps v)
    (hzMeas : ∀ k : Fin K, Measurable (z k))
    (hzMemLp : ∀ k : Fin K, ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      MemLp (fun t ↦ z k (T * (q + t))) 2 μEps) :
    ∫ ω, (receivedSignalISI halfMu T a z b h (fun k q ↦ v.x k q ω) (fun k ↦ v.ε k ω) (v.n ω) -
        idealTargetSignal (fun k ↦ v.x k 0 ω)) ^ 2 ∂P =
      ∫ ω, condMSEISI halfMu T a σSq z b h (fun k ↦ v.ε k ω) ∂P := by
  let idxSet : Finset (Fin K × ℤ) :=
    (Finset.univ : Finset (Fin K)) ×ˢ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ)
  let C : Fin K × ℤ → Ω → ℝ := fun p ω ↦ slotGain T a z b h p.1 p.2 (v.ε p.1 ω)
  let X : Fin K × ℤ → Ω → ℝ := fun p ω ↦ v.x p.1 p.2 ω
  have hC_meas : ∀ p, Measurable (C p) := fun p ↦
    (measurable_slotGain T a hzMeas b h p.1 p.2).comp (hv.ε_meas p.1)
  have hC_memLp : ∀ p ∈ idxSet, MemLp (C p) 2 P := fun p hp ↦
    memLp_slotGain hzMemLp b h hv.ε_meas hv.ε_map (Finset.mem_product.1 hp).2
  have hX_memLp : ∀ p ∈ idxSet, MemLp (X p) 2 P := fun p hp ↦
    hv.x_memLp (Finset.mem_product.1 hp).2
  have hExpand : ∀ ω,
      (receivedSignalISI halfMu T a z b h (fun k q ↦ v.x k q ω) (fun k ↦ v.ε k ω) (v.n ω) -
        idealTargetSignal (fun k ↦ v.x k 0 ω)) ^ 2 =
      (∑ p₁ ∈ idxSet, ∑ p₂ ∈ idxSet, (C p₁ ω * C p₂ ω) * (X p₁ ω * X p₂ ω)) +
        (∑ p ∈ idxSet, (2 * a * C p ω) * (X p ω * v.n ω)) + a ^ 2 * (v.n ω) ^ 2 := by
    intro ω
    rw [receivedSignalISI_sub_idealTargetSignal_eq]
    have hSq :
        ((∑ p ∈ idxSet, C p ω * X p ω) + a * v.n ω) ^ 2 =
        (∑ p ∈ idxSet, C p ω * X p ω) ^ 2 + (∑ p ∈ idxSet, C p ω * X p ω) * (2 * a * v.n ω) +
          a ^ 2 * (v.n ω) ^ 2 := by ring
    rw [hSq, sq, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
  simp_rw [hExpand]
  have hPairTerm : ∀ p₁ ∈ idxSet, ∀ p₂ ∈ idxSet,
      Integrable (fun ω ↦ (C p₁ ω * C p₂ ω) * (X p₁ ω * X p₂ ω)) P ∧
      ∫ ω, (C p₁ ω * C p₂ ω) * (X p₁ ω * X p₂ ω) ∂P =
        if p₁ = p₂ then ∫ ω, (C p₁ ω) ^ 2 ∂P else 0 := by
    intro p₁ hp₁ p₂ hp₂
    let φ : (Fin K → ℝ) × ℝ → ℝ := fun u ↦
      slotGain T a z b h p₁.1 p₁.2 (u.1 p₁.1) * slotGain T a z b h p₂.1 p₂.2 (u.1 p₂.1)
    let ψ : (Fin K → ℤ → ℝ) × ℝ → ℝ := fun w ↦ w.1 p₁.1 p₁.2 * w.1 p₂.1 p₂.2
    let f : Ω → ℝ := φ ∘ fun ω ↦ ((fun k ↦ v.ε k ω), v.εCommon ω)
    let g : Ω → ℝ := ψ ∘ fun ω ↦ ((fun k q ↦ v.x k q ω), v.n ω)
    have hf_meas : Measurable f := (hC_meas p₁).mul (hC_meas p₂)
    have hf_int : Integrable f P := (hC_memLp p₁ hp₁).integrable_mul (hC_memLp p₂ hp₂)
    have hg_meas : AEStronglyMeasurable g P :=
      (hX_memLp p₁ hp₁).aestronglyMeasurable.mul (hX_memLp p₂ hp₂).aestronglyMeasurable
    have hg_int : Integrable g P := (hX_memLp p₁ hp₁).integrable_mul (hX_memLp p₂ hp₂)
    have hφ1 : Measurable (fun u : (Fin K → ℝ) × ℝ ↦ slotGain T a z b h p₁.1 p₁.2 (u.1 p₁.1)) :=
      (measurable_slotGain T a hzMeas b h p₁.1 p₁.2).comp
        ((measurable_pi_apply p₁.1).comp measurable_fst)
    have hφ2 : Measurable (fun u : (Fin K → ℝ) × ℝ ↦ slotGain T a z b h p₂.1 p₂.2 (u.1 p₂.1)) :=
      (measurable_slotGain T a hzMeas b h p₂.1 p₂.2).comp
        ((measurable_pi_apply p₂.1).comp measurable_fst)
    have hψ1 : Measurable (fun w : (Fin K → ℤ → ℝ) × ℝ ↦ w.1 p₁.1 p₁.2) :=
      (measurable_pi_apply p₁.2).comp ((measurable_pi_apply p₁.1).comp measurable_fst)
    have hψ2 : Measurable (fun w : (Fin K → ℤ → ℝ) × ℝ ↦ w.1 p₂.1 p₂.2) :=
      (measurable_pi_apply p₂.2).comp ((measurable_pi_apply p₂.1).comp measurable_fst)
    have hInd : IndepFun f g P := hv.indep.comp (hφ1.mul hφ2) (hψ1.mul hψ2)
    refine ⟨hInd.integrable_mul hf_int hg_int, ?_⟩
    change ∫ ω, f ω * g ω ∂P = if p₁ = p₂ then ∫ ω, (C p₁ ω) ^ 2 ∂P else 0
    rw [hInd.integral_fun_mul_eq_mul_integral hf_meas.aestronglyMeasurable hg_meas]
    by_cases heq : p₁ = p₂
    · subst heq
      have hg1 : ∫ ω, g ω ∂P = 1 := by
        simpa [g, ψ, sq] using hv.x_sq_integral (Finset.mem_product.1 hp₁).2
      simp only [↓reduceIte, hg1, mul_one]
      congr 1
      ext ω
      exact (sq (C p₁ ω)).symm
    · have hne : (p₁.1, p₁.2) ≠ (p₂.1, p₂.2) := by
        intro h
        exact heq (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      have hg0 : ∫ ω, g ω ∂P = 0 :=
        hv.x_mul_integral (Finset.mem_product.1 hp₁).2 (Finset.mem_product.1 hp₂).2 hne
      simp only [heq, ↓reduceIte, hg0, mul_zero]
  have hNoiseCross : ∀ p ∈ idxSet,
      Integrable (fun ω ↦ (2 * a * C p ω) * (X p ω * v.n ω)) P ∧
      ∫ ω, (2 * a * C p ω) * (X p ω * v.n ω) ∂P = 0 := by
    intro p hp
    let φ : (Fin K → ℝ) × ℝ → ℝ := fun u ↦ 2 * a * slotGain T a z b h p.1 p.2 (u.1 p.1)
    let ψ : (Fin K → ℤ → ℝ) × ℝ → ℝ := fun w ↦ w.1 p.1 p.2 * w.2
    let f : Ω → ℝ := φ ∘ fun ω ↦ ((fun k ↦ v.ε k ω), v.εCommon ω)
    let g : Ω → ℝ := ψ ∘ fun ω ↦ ((fun k q ↦ v.x k q ω), v.n ω)
    have hf_meas : Measurable f := (hC_meas p).const_mul (2 * a)
    have hf_int : Integrable f P := ((hC_memLp p hp).integrable (by norm_num)).const_mul (2 * a)
    have hg_meas : AEStronglyMeasurable g P :=
      (hX_memLp p hp).aestronglyMeasurable.mul hv.n_memLp.aestronglyMeasurable
    have hg_int : Integrable g P := (hX_memLp p hp).integrable_mul hv.n_memLp
    have hφ : Measurable φ :=
      ((measurable_slotGain T a hzMeas b h p.1 p.2).comp
        ((measurable_pi_apply p.1).comp measurable_fst)).const_mul (2 * a)
    have hψ1 : Measurable (fun w : (Fin K → ℤ → ℝ) × ℝ ↦ w.1 p.1 p.2) :=
      (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp measurable_fst)
    have hInd : IndepFun f g P := hv.indep.comp hφ (hψ1.mul measurable_snd)
    refine ⟨hInd.integrable_mul hf_int hg_int, ?_⟩
    change ∫ ω, f ω * g ω ∂P = 0
    have hg0 : ∫ ω, g ω ∂P = 0 := hv.x_mul_n_integral (Finset.mem_product.1 hp).2
    rw [hInd.integral_fun_mul_eq_mul_integral hf_meas.aestronglyMeasurable hg_meas, hg0, mul_zero]
  have hDoubleInt :
      Integrable (fun ω ↦ ∑ p₁ ∈ idxSet, ∑ p₂ ∈ idxSet,
        (C p₁ ω * C p₂ ω) * (X p₁ ω * X p₂ ω)) P :=
    integrable_sum _ fun p₁ hp₁ ↦
      integrable_sum _ fun p₂ hp₂ ↦ (hPairTerm p₁ hp₁ p₂ hp₂).1
  have hCrossInt :
      Integrable (fun ω ↦ ∑ p ∈ idxSet, (2 * a * C p ω) * (X p ω * v.n ω)) P :=
    integrable_sum _ fun p hp ↦ (hNoiseCross p hp).1
  have hDoublePlusCross :
      Integrable (fun ω ↦
        (∑ p₁ ∈ idxSet, ∑ p₂ ∈ idxSet, (C p₁ ω * C p₂ ω) * (X p₁ ω * X p₂ ω)) +
        (∑ p ∈ idxSet, (2 * a * C p ω) * (X p ω * v.n ω))) P :=
    hDoubleInt.add hCrossInt
  have hNoiseSqInt : Integrable (fun ω ↦ a ^ 2 * (v.n ω) ^ 2) P := by
    have hEq : (fun ω ↦ a ^ 2 * (v.n ω) ^ 2) = (fun ω ↦ a ^ 2 * (v.n * v.n) ω) := by
      ext ω; simp [sq]
    rw [hEq]
    exact (hv.n_memLp.integrable_mul hv.n_memLp).const_mul (a ^ 2)
  rw [integral_add hDoublePlusCross hNoiseSqInt, integral_add hDoubleInt hCrossInt]
  rw [integral_finsetSum _ fun p₁ hp₁ ↦
    integrable_sum _ fun p₂ hp₂ ↦ (hPairTerm p₁ hp₁ p₂ hp₂).1]
  have hDoubleVal :
      (∑ p₁ ∈ idxSet, ∫ ω, ∑ p₂ ∈ idxSet, (C p₁ ω * C p₂ ω) * (X p₁ ω * X p₂ ω) ∂P) =
        ∑ p ∈ idxSet, ∫ ω, (C p ω) ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    rw [integral_finsetSum _ fun p₂ hp₂ ↦ (hPairTerm p₁ hp₁ p₂ hp₂).1]
    rw [Finset.sum_congr rfl fun p₂ hp₂ ↦ (hPairTerm p₁ hp₁ p₂ hp₂).2]
    simp [hp₁]
  have hCrossVal :
      (∫ ω, ∑ p ∈ idxSet, (2 * a * C p ω) * (X p ω * v.n ω) ∂P) = 0 := by
    rw [integral_finsetSum _ fun p hp ↦ (hNoiseCross p hp).1]
    exact Finset.sum_eq_zero fun p hp ↦ (hNoiseCross p hp).2
  have hNoiseVal : (∫ ω, a ^ 2 * (v.n ω) ^ 2 ∂P) = σSq * a ^ 2 := by
    rw [integral_const_mul, hv.n_sq_integral, mul_comm]
  rw [hDoubleVal, hCrossVal, hNoiseVal, add_zero]
  simp_rw [condMSEISI_eq_sum_slotGain_sq]
  have hCSqInt : ∀ p ∈ idxSet, Integrable (fun ω ↦ (C p ω) ^ 2) P := by
    intro p hp
    have hEq : (fun ω ↦ (C p ω) ^ 2) = C p * C p := by ext ω; simp [sq]
    rw [hEq]
    exact (hC_memLp p hp).integrable_mul (hC_memLp p hp)
  rw [integral_add (integrable_sum _ hCSqInt) (integrable_const _),
    integral_finsetSum _ hCSqInt, integral_const]
  simp

/-- Expected squared error without ISI equals the expectation of the conditional no-ISI MSE
`condMSENoISI` over the synchronization offsets `v.ε`. -/
theorem integral_sq_sub_receivedSignalNoISI_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K halfMu : ℕ} {T a σSq : ℝ} {z : Fin K → ℝ → ℝ}
    {b h : Fin K → ℝ} {μEps : Measure ℝ} {v : OTAStochasticVariables Ω K}
    (hv : IsNormalizedOTAVariables P halfMu σSq μEps v)
    (hzMeas : ∀ k : Fin K, Measurable (z k))
    (hzMemLp : ∀ k : Fin K, MemLp (fun t ↦ z k (t * T)) 2 μEps) :
    ∫ ω, (receivedSignalNoISI T a z b h (fun k ↦ v.x k 0 ω) (fun k ↦ v.ε k ω) (v.n ω) -
        idealTargetSignal (fun k ↦ v.x k 0 ω)) ^ 2 ∂P =
      ∫ ω, condMSENoISI T a σSq z b h (fun k ↦ v.ε k ω) ∂P := by
  have hzMemLp0 : ∀ k : Fin K, ∀ q ∈ Finset.Icc (-(0 : ℤ)) (0 : ℤ),
      MemLp (fun t ↦ z k (T * (q + t))) 2 μEps := by
    intro k q hq
    rw [Finset.mem_Icc] at hq
    have hq0 : q = 0 := by omega
    subst hq0
    simpa [zero_add, mul_comm] using hzMemLp k
  have hISI := integral_sq_sub_receivedSignalISI_eq (a := a) (b := b) (h := h)
    hv.restrictZero hzMeas hzMemLp0
  have hRecEq : ∀ ω,
      receivedSignalISI 0 T a z b h (fun k q ↦ v.x k q ω) (fun k ↦ v.ε k ω) (v.n ω) =
        receivedSignalNoISI T a z b h (fun k ↦ v.x k 0 ω) (fun k ↦ v.ε k ω) (v.n ω) := by
    intro ω
    simp [receivedSignalISI, receivedSignalNoISI, isiIndexSet]
  have hCondEq : ∀ ω,
      condMSEISI 0 T a σSq z b h (fun k ↦ v.ε k ω) =
        condMSENoISI T a σSq z b h (fun k ↦ v.ε k ω) := by
    intro ω
    simp [condMSEISI, condMSENoISI, isiIndexSet]
  simpa [hRecEq, hCondEq] using hISI

private lemma integrable_slotZero_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {T a : ℝ} {z : Fin K → ℝ → ℝ} {b h : Fin K → ℝ}
    {ε : Fin K → Ω → ℝ} (hMemLp : ∀ k : Fin K, MemLp (fun ω ↦ z k (ε k ω * T)) 2 P)
    (k : Fin K) :
    Integrable (fun ω ↦ (a * z k (ε k ω * T) * b k * h k - 1) ^ 2) P := by
  have hLin : MemLp (fun ω ↦ a * z k (ε k ω * T) * b k * h k - 1) 2 P := by
    have hEq : (fun ω ↦ a * z k (ε k ω * T) * b k * h k - 1) =
        (fun ω ↦ (a * b k * h k) * z k (ε k ω * T) - 1) := by
      ext ω; ring
    rw [hEq]
    exact ((hMemLp k).const_mul (a * b k * h k)).sub (memLp_const 1)
  have hSqEq : (fun ω ↦ (a * z k (ε k ω * T) * b k * h k - 1) ^ 2) =
      (fun ω ↦ a * z k (ε k ω * T) * b k * h k - 1) *
      (fun ω ↦ a * z k (ε k ω * T) * b k * h k - 1) := by
    ext ω; simp [sq]
  rw [hSqEq]
  exact hLin.integrable_mul hLin

/-- Expected conditional MSE without ISI equals `otaMSENoISI ε₁ ε₂ σSq h a b` whenever the
desynchronized waveform samples `z k (ε k · * T)` are square-integrable with first moment `ε₁`
and second moment `ε₂`. -/
theorem integral_condMSENoISI_eq_otaMSENoISI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {T a ε₁ ε₂ σSq : ℝ} {z : Fin K → ℝ → ℝ}
    {b h : Fin K → ℝ} {ε : Fin K → Ω → ℝ}
    (hMemLp : ∀ k : Fin K, MemLp (fun ω ↦ z k (ε k ω * T)) 2 P)
    (hMean : ∀ k : Fin K, ∫ ω, z k (ε k ω * T) ∂P = ε₁)
    (hSec : ∀ k : Fin K, ∫ ω, (z k (ε k ω * T)) ^ 2 ∂P = ε₂) :
    ∫ ω, condMSENoISI T a σSq z b h (fun k ↦ ε k ω) ∂P =
      otaMSENoISI ε₁ ε₂ σSq h a b := by
  have hTermVal : ∀ k : Fin K,
      (∫ ω, (a * z k (ε k ω * T) * b k * h k - 1) ^ 2 ∂P) =
        ((a * b k * h k) ^ 2 * ε₂ + 1) - 2 * (a * b k * h k * ε₁) := by
    intro k
    have hExp : ∀ ω, (a * z k (ε k ω * T) * b k * h k - 1) ^ 2 =
        (a * b k * h k) ^ 2 * (z k (ε k ω * T)) ^ 2 -
          (2 * (a * b k * h k)) * z k (ε k ω * T) + 1 := by
      intro ω; ring
    simp_rw [hExp]
    have h1 : Integrable (fun ω ↦ (a * b k * h k) ^ 2 * (z k (ε k ω * T)) ^ 2) P := by
      have hEq : (fun ω ↦ (a * b k * h k) ^ 2 * (z k (ε k ω * T)) ^ 2) =
          (fun ω ↦ (a * b k * h k) ^ 2 *
            ((fun ω ↦ z k (ε k ω * T)) * (fun ω ↦ z k (ε k ω * T))) ω) := by
        ext ω; simp [sq]
      rw [hEq]
      exact ((hMemLp k).integrable_mul (hMemLp k)).const_mul ((a * b k * h k) ^ 2)
    have h2 : Integrable (fun ω ↦ (2 * (a * b k * h k)) * z k (ε k ω * T)) P :=
      ((hMemLp k).integrable (by norm_num)).const_mul (2 * (a * b k * h k))
    have h12 : Integrable (fun ω ↦ (a * b k * h k) ^ 2 * (z k (ε k ω * T)) ^ 2 -
        (2 * (a * b k * h k)) * z k (ε k ω * T)) P := h1.sub h2
    rw [integral_add h12 (integrable_const 1), integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const, hSec k, hMean k]
    simp only [smul_eq_mul, probReal_univ, one_mul]
    ring
  simp_rw [condMSENoISI]
  rw [integral_add (integrable_sum _ fun k _ ↦ integrable_slotZero_sq hMemLp k)
      (integrable_const _),
    integral_finsetSum _ fun k _ ↦ integrable_slotZero_sq hMemLp k, integral_const]
  simp only [smul_eq_mul, probReal_univ, one_mul]
  simp_rw [hTermVal, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [otaMSENoISI]

/-- Expected conditional MSE with ISI equals `otaMSEISI halfMu checkEps tildeEps σSq h a b`
whenever `z k (ε k · * T)` has mean `checkEps` and each `z k (T * (q + ε k ·))` is
square-integrable with second moment `tildeEps q`. -/
theorem integral_condMSEISI_eq_otaMSEISI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K halfMu : ℕ} {T a checkEps : ℝ} {tildeEps : ℤ → ℝ}
    {σSq : ℝ} {z : Fin K → ℝ → ℝ} {b h : Fin K → ℝ} {ε : Fin K → Ω → ℝ}
    (hMemLp : ∀ k : Fin K, ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      MemLp (fun ω ↦ z k (T * (q + ε k ω))) 2 P)
    (hMean : ∀ k : Fin K, ∫ ω, z k (ε k ω * T) ∂P = checkEps)
    (hSec : ∀ k : Fin K, ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      ∫ ω, (z k (T * (q + ε k ω))) ^ 2 ∂P = tildeEps q) :
    ∫ ω, condMSEISI halfMu T a σSq z b h (fun k ↦ ε k ω) ∂P =
      otaMSEISI halfMu checkEps tildeEps σSq h a b := by
  have hMemLp0 : ∀ k : Fin K, MemLp (fun ω ↦ z k (ε k ω * T)) 2 P := by
    intro k
    simpa [Int.cast_zero, zero_add, mul_comm] using hMemLp k 0 (zero_mem_windowIcc halfMu)
  have hSec0 : ∀ k : Fin K, ∫ ω, (z k (ε k ω * T)) ^ 2 ∂P = tildeEps 0 := by
    intro k
    simpa [Int.cast_zero, zero_add, mul_comm] using hSec k 0 (zero_mem_windowIcc halfMu)
  have hNoISI :
      ∫ ω, condMSENoISI T a σSq z b h (fun k ↦ ε k ω) ∂P =
        otaMSENoISI checkEps (tildeEps 0) σSq h a b :=
    integral_condMSENoISI_eq_otaMSENoISI hMemLp0 hMean hSec0
  have hCondNoISIInt : Integrable (fun ω ↦ condMSENoISI T a σSq z b h (fun k ↦ ε k ω)) P :=
    (integrable_sum _ fun k _ ↦ integrable_slotZero_sq hMemLp0 k).add (integrable_const _)
  have hISITermInt : ∀ q ∈ isiIndexSet halfMu, ∀ k : Fin K,
      Integrable (fun ω ↦ (a * z k (T * (q + ε k ω)) * b k * h k) ^ 2) P := by
    intro q hq k
    have hqIcc : q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ) :=
      Finset.erase_subset _ _ hq
    have hEq : (fun ω ↦ (a * z k (T * (q + ε k ω)) * b k * h k) ^ 2) =
        (fun ω ↦ (a * b k * h k) ^ 2 *
          ((fun ω ↦ z k (T * (q + ε k ω))) * (fun ω ↦ z k (T * (q + ε k ω)))) ω) := by
      ext ω; simp [sq]; ring
    rw [hEq]
    exact ((hMemLp k q hqIcc).integrable_mul (hMemLp k q hqIcc)).const_mul ((a * b k * h k) ^ 2)
  have hISIInt :
      Integrable (fun ω ↦ ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K,
        (a * z k (T * (q + ε k ω)) * b k * h k) ^ 2) P :=
    integrable_sum _ fun q hq ↦ integrable_sum _ fun k _ ↦ hISITermInt q hq k
  have hCondSplit : ∀ ω, condMSEISI halfMu T a σSq z b h (fun k ↦ ε k ω) =
      condMSENoISI T a σSq z b h (fun k ↦ ε k ω) +
        ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K,
          (a * z k (T * (q + ε k ω)) * b k * h k) ^ 2 := fun _ ↦ rfl
  simp_rw [hCondSplit]
  rw [integral_add hCondNoISIInt hISIInt, hNoISI,
    integral_finsetSum _ fun q hq ↦ integrable_sum _ fun k _ ↦ hISITermInt q hq k]
  have hISIVal :
      (∑ q ∈ isiIndexSet halfMu, ∫ ω, ∑ k : Fin K,
        (a * z k (T * (q + ε k ω)) * b k * h k) ^ 2 ∂P) =
      ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, (a * b k * h k) ^ 2 * tildeEps q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hISITermInt q hq k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hqIcc : q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ) :=
      Finset.erase_subset _ _ hq
    have hEq : (fun ω ↦ (a * z k (T * (q + ε k ω)) * b k * h k) ^ 2) =
        (fun ω ↦ (a * b k * h k) ^ 2 * (z k (T * (q + ε k ω))) ^ 2) := by
      ext ω; ring
    rw [hEq, integral_const_mul, hSec k q hqIcc]
  rw [hISIVal, otaMSENoISI, otaMSEISI]
  ring

private lemma memLp_comp_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {halfMu : ℕ} {T : ℝ} {z₀ : ℝ → ℝ} {μEps : Measure ℝ}
    (hz₀MemLp : ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      MemLp (fun t ↦ z₀ (T * (q + t))) 2 μEps)
    {ε : Ω → ℝ} (hEpsMeas : Measurable ε) (hEpsMap : P.map ε = μEps)
    {q : ℤ} (hq : q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ)) :
    MemLp (fun ω ↦ z₀ (T * (q + ε ω))) 2 P := by
  have hMap : MemLp (fun t : ℝ ↦ z₀ (T * ((q : ℝ) + t))) 2 (P.map ε) := by
    rw [hEpsMap]
    exact hz₀MemLp q hq
  exact hMap.comp_of_map hEpsMeas.aemeasurable

/-- Expected OTA MSE under a single common receiver synchronization error `v.εCommon` equals
`otaMSEISI halfMu checkEps tildeEps σSq h a b`. -/
theorem singleReceiverSync_mse_eq_otaMSEISI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K halfMu : ℕ} {T a checkEps : ℝ} {tildeEps : ℤ → ℝ}
    {σSq : ℝ} {z₀ : ℝ → ℝ} {b h : Fin K → ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v)
    (hz₀Meas : Measurable z₀)
    (hz₀MemLp : ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      MemLp (fun t ↦ z₀ (T * (q + t))) 2 μEps)
    (hCheck : ∫ t, z₀ (t * T) ∂μEps = checkEps)
    (hTilde : ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      ∫ t, (z₀ (T * (q + t))) ^ 2 ∂μEps = tildeEps q) :
    ∫ ω, (receivedSignalSingleSync halfMu T a (fun _ ↦ z₀) b h
        (fun k q ↦ v.x k q ω) (v.εCommon ω) (v.n ω) -
        idealTargetSignal (fun k ↦ v.x k 0 ω)) ^ 2 ∂P =
      otaMSEISI halfMu checkEps tildeEps σSq h a b := by
  have hSingle :
      (fun ω ↦ (receivedSignalSingleSync halfMu T a (fun _ ↦ z₀) b h
        (fun k q ↦ v.x k q ω) (v.εCommon ω) (v.n ω) -
        idealTargetSignal (fun k ↦ v.x k 0 ω)) ^ 2) =
      (fun ω ↦ (receivedSignalISI halfMu T a (fun _ ↦ z₀) b h
        (fun k q ↦ (withCommonSync v).x k q ω) (fun k ↦ (withCommonSync v).ε k ω)
        ((withCommonSync v).n ω) -
        idealTargetSignal (fun k ↦ (withCommonSync v).x k 0 ω)) ^ 2) := rfl
  rw [hSingle, integral_sq_sub_receivedSignalISI_eq hv.withCommonSync (fun _ ↦ hz₀Meas)
    (fun _ q hq ↦ hz₀MemLp q hq)]
  have hEpsCommon : ∀ k ω, (withCommonSync v).ε k ω = v.εCommon ω := fun _ _ ↦ rfl
  simp_rw [hEpsCommon]
  refine integral_condMSEISI_eq_otaMSEISI
    (fun _ q hq ↦ memLp_comp_of_map hz₀MemLp hv.εCommon_meas hv.εCommon_map hq)
    (fun _ ↦ ?_) (fun _ q hq ↦ ?_)
  · have hMeas : Measurable (fun t : ℝ ↦ z₀ (t * T)) :=
      hz₀Meas.comp (measurable_id.mul_const T)
    rw [← integral_map hv.εCommon_meas.aemeasurable hMeas.aestronglyMeasurable,
      hv.εCommon_map, hCheck]
  · have hMeas : Measurable (fun t : ℝ ↦ (z₀ (T * ((q : ℝ) + t))) ^ 2) :=
      (hz₀Meas.comp ((measurable_const.add measurable_id).const_mul T)).pow_const 2
    have hMapSq :
        (∫ t : ℝ, (z₀ (T * ((q : ℝ) + t))) ^ 2 ∂(P.map v.εCommon)) =
          ∫ ω, (z₀ (T * ((q : ℝ) + v.εCommon ω))) ^ 2 ∂P :=
      integral_map hv.εCommon_meas.aemeasurable hMeas.aestronglyMeasurable
    rw [← hMapSq, hv.εCommon_map, hTilde q hq]

/-- Expected OTA MSE under multiple per-device transmitter synchronization errors `v.ε` equals
`otaMSEISI halfMu checkEps tildeEps σSq h a b`. -/
theorem multiTransmitterSync_mse_eq_otaMSEISI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K halfMu : ℕ} {T a checkEps : ℝ} {tildeEps : ℤ → ℝ}
    {σSq : ℝ} {z₀ : ℝ → ℝ} {b h : Fin K → ℝ} {μEps : Measure ℝ}
    {v : OTAStochasticVariables Ω K} (hv : IsNormalizedOTAVariables P halfMu σSq μEps v)
    (hz₀Meas : Measurable z₀)
    (hz₀MemLp : ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      MemLp (fun t ↦ z₀ (T * (q + t))) 2 μEps)
    (hCheck : ∫ t, z₀ (t * T) ∂μEps = checkEps)
    (hTilde : ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      ∫ t, (z₀ (T * (q + t))) ^ 2 ∂μEps = tildeEps q) :
    ∫ ω, (receivedSignalISI halfMu T a (fun _ ↦ z₀) b h
        (fun k q ↦ v.x k q ω) (fun k ↦ v.ε k ω) (v.n ω) -
        idealTargetSignal (fun k ↦ v.x k 0 ω)) ^ 2 ∂P =
      otaMSEISI halfMu checkEps tildeEps σSq h a b := by
  rw [integral_sq_sub_receivedSignalISI_eq hv (fun _ ↦ hz₀Meas) (fun _ q hq ↦ hz₀MemLp q hq)]
  refine integral_condMSEISI_eq_otaMSEISI
    (fun k q hq ↦ memLp_comp_of_map hz₀MemLp (hv.ε_meas k) (hv.ε_map k) hq)
    (fun k ↦ ?_) (fun k q hq ↦ ?_)
  · have hMeas : Measurable (fun t : ℝ ↦ z₀ (t * T)) :=
      hz₀Meas.comp (measurable_id.mul_const T)
    rw [← integral_map (hv.ε_meas k).aemeasurable hMeas.aestronglyMeasurable,
      hv.ε_map k, hCheck]
  · have hMeas : Measurable (fun t : ℝ ↦ (z₀ (T * ((q : ℝ) + t))) ^ 2) :=
      (hz₀Meas.comp ((measurable_const.add measurable_id).const_mul T)).pow_const 2
    have hMapSq :
        (∫ t : ℝ, (z₀ (T * ((q : ℝ) + t))) ^ 2 ∂(P.map (v.ε k))) =
          ∫ ω, (z₀ (T * ((q : ℝ) + v.ε k ω))) ^ 2 ∂P :=
      integral_map (hv.ε_meas k).aemeasurable hMeas.aestronglyMeasurable
    rw [← hMapSq, hv.ε_map k, hTilde q hq]

/-- Equivalence between a single common receiver synchronization error and multiple transmitter
synchronization errors with identical marginal distribution `μEps`: both yield the exact same
expected OTA MSE. -/
theorem singleReceiverSync_mse_eq_multiTransmitterSync_mse {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K halfMu : ℕ} {T a : ℝ} {z₀ : ℝ → ℝ}
    {b h : Fin K → ℝ} {σSq : ℝ} {μEps : Measure ℝ} {v : OTAStochasticVariables Ω K}
    (hv : IsNormalizedOTAVariables P halfMu σSq μEps v) (hz₀Meas : Measurable z₀)
    (hz₀MemLp : ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      MemLp (fun t ↦ z₀ (T * (q + t))) 2 μEps) :
    ∫ ω, (receivedSignalSingleSync halfMu T a (fun _ ↦ z₀) b h
        (fun k q ↦ v.x k q ω) (v.εCommon ω) (v.n ω) -
        idealTargetSignal (fun k ↦ v.x k 0 ω)) ^ 2 ∂P =
      ∫ ω, (receivedSignalISI halfMu T a (fun _ ↦ z₀) b h
        (fun k q ↦ v.x k q ω) (fun k ↦ v.ε k ω) (v.n ω) -
        idealTargetSignal (fun k ↦ v.x k 0 ω)) ^ 2 ∂P :=
  (singleReceiverSync_mse_eq_otaMSEISI hv hz₀Meas hz₀MemLp rfl fun _ _ ↦ rfl).trans
    (multiTransmitterSync_mse_eq_otaMSEISI hv hz₀Meas hz₀MemLp rfl fun _ _ ↦ rfl).symm

/-! ### Non-Vacuity Witness on a Standard Gaussian Product Space -/

private lemma stdGaussian_sq_integral :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hVar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hVar
  simpa using hVar

/-- Existence witness showing that `IsNormalizedOTAVariables` is inhabited on a concrete
probability space with `K = 2` devices, ISI window half-width `halfMu = 1`, unit noise
variance `σSq = 1`, and standard normal synchronization error law `gaussianReal 0 1`. -/
theorem exists_normalizedOTAVariables :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : OTAStochasticVariables Ω 2),
      IsProbabilityMeasure P ∧ IsNormalizedOTAVariables P 1 1 (gaussianReal 0 1) v := by
  let ι : Type := (Fin 2 × ℤ) ⊕ Unit ⊕ Fin 2 ⊕ Unit
  obtain ⟨Ω, mΩ, P, Y, hYMeas, hYLaw, hYIndep, hPProb⟩ :=
    exists_hasLaw_indepFun (fun _ : ι ↦ ℝ) (fun _ : ι ↦ gaussianReal 0 1)
  let v : OTAStochasticVariables Ω 2 :=
    { x := fun k q ω ↦ Y (Sum.inl (k, q)) ω
      n := fun ω ↦ Y (Sum.inr (Sum.inl ())) ω
      ε := fun k ω ↦ Y (Sum.inr (Sum.inr (Sum.inl k))) ω
      εCommon := fun ω ↦ Y (Sum.inr (Sum.inr (Sum.inr ()))) ω }
  have hMem2 : ∀ i : ι, MemLp (Y i) 2 P := by
    intro i
    have hMapMem : MemLp id 2 (P.map (Y i)) := by
      rw [(hYLaw i).map_eq]
      exact memLp_id_gaussianReal 2
    exact hMapMem.comp_of_map (hYMeas i).aemeasurable
  have hMean0 : ∀ i : ι, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    have hMapMean : (∫ x : ℝ, x ∂(P.map (Y i))) = ∫ ω, Y i ω ∂P :=
      integral_map (hYMeas i).aemeasurable measurable_id.aestronglyMeasurable
    rw [← hMapMean, (hYLaw i).map_eq, integral_id_gaussianReal]
  have hSq1 : ∀ i : ι, ∫ ω, (Y i ω) ^ 2 ∂P = 1 := fun i ↦ by
    have hMapSq : (∫ x : ℝ, x ^ 2 ∂(P.map (Y i))) = ∫ ω, (Y i ω) ^ 2 ∂P :=
      integral_map (hYMeas i).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
    rw [← hMapSq, (hYLaw i).map_eq, stdGaussian_sq_integral]
  have hProd0 : ∀ i j : ι, i ≠ j → ∫ ω, Y i ω * Y j ω ∂P = 0 := fun i j hij ↦ by
    have hijIndep : Y i ⟂ᵢ[P] Y j := hYIndep.indepFun hij
    rw [hijIndep.integral_fun_mul_eq_mul_integral (hYMeas i).aestronglyMeasurable
      (hYMeas j).aestronglyMeasurable, hMean0 i, zero_mul]
  let S : Set ι :=
    { i | ∃ k, i = Sum.inr (Sum.inr (Sum.inl k)) } ∪ { Sum.inr (Sum.inr (Sum.inr ())) }
  let T : Set ι :=
    { i | ∃ k q, i = Sum.inl (k, q) } ∪ { Sum.inr (Sum.inl ()) }
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hiS hiT
    rcases hiS with ⟨k, rfl⟩ | rfl <;> rcases hiT with ⟨k', q', hEq⟩ | hEq <;>
      cases hEq
  have hSetIndep := hYIndep.indepFun_set S T hST hYMeas
  let φ : (S → ℝ) → (Fin 2 → ℝ) × ℝ := fun u ↦
    ((fun k : Fin 2 ↦ u ⟨Sum.inr (Sum.inr (Sum.inl k)), Or.inl ⟨k, rfl⟩⟩),
     u ⟨Sum.inr (Sum.inr (Sum.inr ())), Or.inr rfl⟩)
  have hφ : Measurable φ :=
    Measurable.prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply _)
      (measurable_pi_apply _)
  let ψ : (T → ℝ) → (Fin 2 → ℤ → ℝ) × ℝ := fun w ↦
    ((fun (k : Fin 2) (q : ℤ) ↦ w ⟨Sum.inl (k, q), Or.inl ⟨k, q, rfl⟩⟩),
     w ⟨Sum.inr (Sum.inl ()), Or.inr rfl⟩)
  have hψ : Measurable ψ :=
    Measurable.prodMk
      (Measurable.of_eval fun k ↦ Measurable.of_eval fun q ↦ measurable_pi_apply _)
      (measurable_pi_apply _)
  refine ⟨Ω, mΩ, P, v, hPProb, ?_⟩
  refine ⟨fun k q _ ↦ hMem2 _, fun k q _ ↦ hMean0 _, fun k q _ ↦ hSq1 _,
    fun k₁ q₁ _ k₂ q₂ _ hne ↦ hProd0 _ _ (fun h ↦ hne (Sum.inl.inj h)),
    hMem2 _, hMean0 _, hSq1 _,
    fun k q _ ↦ hProd0 _ _ (by simp),
    fun k ↦ hYMeas _, hYMeas _,
    fun k ↦ (hYLaw _).map_eq, (hYLaw _).map_eq,
    hSetIndep.comp hφ hψ⟩

/-- For the non-constant cosine-series waveform
`z = cosineFittedWaveform ⟨1/2, 1/4, 0, 0, 0, 0, 0, 1⟩`, any symbol period `T : ℝ`, any Gaussian
synchronization standard deviation `σEps : ℝ`, and `K = 2` devices with channels `h = ![1, 2]`,
`b = ![1, 1]`, `a = 1`, and `halfMu = 1`, squaring `tildeEps q = ∫ ε, z(T(q + ε))^2 ∂N(0, σEps^2)`
inside `(a * b k * h k * tildeEps q)^2` disagrees strictly with `(a * b k * h k)^2 * tildeEps q`. -/
theorem appendixC_intermediate_sq_ne (T σEps : ℝ) :
    let c : CosineSeriesFit := ⟨1 / 2, 1 / 4, 0, 0, 0, 0, 0, 1⟩
    let z : ℝ → ℝ := cosineFittedWaveform c
    let μ : Measure ℝ := gaussianReal 0 ⟨σEps ^ 2, sq_nonneg σEps⟩
    let tildeEps : ℤ → ℝ := fun q ↦ ∫ ε : ℝ, (z (T * ((q : ℝ) + ε))) ^ 2 ∂μ
    let h : Fin 2 → ℝ := ![1, 2]
    let b : Fin 2 → ℝ := ![1, 1]
    let a : ℝ := 1
    (∑ q ∈ isiIndexSet 1, ∑ k : Fin 2, (a * b k * h k * tildeEps q) ^ 2) ≠
      ∑ q ∈ isiIndexSet 1, ∑ k : Fin 2, (a * b k * h k) ^ 2 * tildeEps q := by
  dsimp only
  let c : CosineSeriesFit := ⟨1 / 2, 1 / 4, 0, 0, 0, 0, 0, 1⟩
  let v : NNReal := ⟨σEps ^ 2, sq_nonneg σEps⟩
  have hBounds : ∀ t : ℝ, 1 / 16 ≤ (cosineFittedWaveform c t) ^ 2 ∧
      (cosineFittedWaveform c t) ^ 2 ≤ 9 / 16 := fun t ↦ by
    have hval : cosineFittedWaveform c t = 1 / 2 + 1 / 4 * Real.cos t := by
      simp [cosineFittedWaveform_def, c]
    have hc1 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    have hc2 : Real.cos t ≤ 1 := Real.cos_le_one t
    rw [hval]; constructor <;> nlinarith
  have hTilde : ∀ q : ℤ,
      let tq := ∫ ε : ℝ, (cosineFittedWaveform c (T * ((q : ℝ) + ε))) ^ 2 ∂gaussianReal 0 v
      tq ^ 2 < tq := fun q ↦ by
    dsimp only
    let fq : ℝ → ℝ := fun ε ↦ (cosineFittedWaveform c (T * ((q : ℝ) + ε))) ^ 2
    have hCont : Continuous fq :=
      ((continuous_cosineFittedWaveform c).comp
        (continuous_const.mul (continuous_const.add continuous_id))).pow 2
    have hInt : Integrable fq (gaussianReal 0 v) :=
      Integrable.of_bound hCont.aestronglyMeasurable (9 / 16)
        (Filter.Eventually.of_forall fun ε ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (hBounds _).2)
    have hLo : (1 / 16 : ℝ) ≤ ∫ ε, fq ε ∂gaussianReal 0 v := by
      calc (1 / 16 : ℝ) = ∫ _ : ℝ, (1 / 16 : ℝ) ∂gaussianReal 0 v := by simp
        _ ≤ ∫ ε, fq ε ∂gaussianReal 0 v :=
          integral_mono (integrable_const _) hInt fun ε ↦ (hBounds _).1
    have hHi : (∫ ε, fq ε ∂gaussianReal 0 v) ≤ 9 / 16 := by
      calc (∫ ε, fq ε ∂gaussianReal 0 v)
          ≤ ∫ _ : ℝ, (9 / 16 : ℝ) ∂gaussianReal 0 v :=
            integral_mono hInt (integrable_const _) fun ε ↦ (hBounds _).2
        _ = 9 / 16 := by simp
    nlinarith
  have hStrict :
      (∑ q ∈ isiIndexSet 1, ∑ k : Fin 2,
          ((1 : ℝ) * (![1, 1] : Fin 2 → ℝ) k * (![1, 2] : Fin 2 → ℝ) k *
            ∫ ε : ℝ, (cosineFittedWaveform c (T * ((q : ℝ) + ε))) ^ 2 ∂gaussianReal 0 v) ^ 2) <
        ∑ q ∈ isiIndexSet 1, ∑ k : Fin 2,
          ((1 : ℝ) * (![1, 1] : Fin 2 → ℝ) k * (![1, 2] : Fin 2 → ℝ) k) ^ 2 *
            ∫ ε : ℝ, (cosineFittedWaveform c (T * ((q : ℝ) + ε))) ^ 2 ∂gaussianReal 0 v := by
    have hNonempty : (isiIndexSet 1).Nonempty :=
      ⟨1, by
        rw [isiIndexSet]
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    refine Finset.sum_lt_sum_of_nonempty hNonempty fun q _ ↦ ?_
    have hq := hTilde q
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp at hq ⊢; nlinarith
  exact hStrict.ne

end Papers.arxiv_2405_20877
