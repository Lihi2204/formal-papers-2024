module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos,
   George K. Karagiannidis, "Waveform Design for Over-the-Air Computing", arXiv:2405.20877 (v1),
   https://arxiv.org/abs/2405.20877v1, DOI: https://doi.org/10.1109/TWC.2025.3613838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousOn
public import PaperLib.NumericalAnalysis.Approximation.DeSinc

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Over-the-Air Computing Waveforms and Nomographic Functions

This module formalizes the nomographic computation model, power series identities for the
normalized sinc function `Approximation.normSinc`, the raised cosine (RC) and
better-than-raised-cosine (BTRC) pulse-shaping waveforms, utilized bandwidth scaling, and the
six-harmonic cosine-series waveform approximation with its tabulated coefficients.

## Main declarations

* `IsNomographic`, `isNomographic_def`, `isNomographic_sum`, `nomographicEval`,
  `nomographicEval_def`, `noisyNomographicReception`, `noisyNomographicReception_def`,
  `noisyNomographicReception_ideal`: nomographic function decomposition and noisy flat-fading
  over-the-air reception.
* `hasSum_normSinc`, `normSinc_eq_tsum`: power series expansion for `Approximation.normSinc`.
* `rcWaveform`, `rcWaveform_def`, `rcWaveform_neg`, `rcWaveform_zero`, `rcWaveform_alpha_zero`,
  `rcWaveform_nyquist_zero`, `continuousOn_rcWaveform`: raised cosine (RC) waveform and its
  symmetry, center-tap value, zero roll-off limit, Nyquist zeros, and continuity away from
  denominator singularities.
* `btrcBeta`, `btrcBeta_def`, `btrcBeta_pos`, `btrcWaveform`, `btrcWaveform_def`,
  `btrcWaveform_neg`, `btrcWaveform_zero`, `btrcWaveform_nyquist_zero`, `continuous_btrcWaveform`:
  better-than-raised-cosine (BTRC) waveform and its symmetry, center-tap value, Nyquist zeros,
  and global continuity.
* `utilizedBandwidth`, `utilizedBandwidth_def`, `utilizedBandwidth_zero`, `utilizedBandwidth_one`,
  `utilizedBandwidth_mono`, `utilizedBandwidth_mem_Icc`: roll-off bandwidth scaling and bounds.
* `CosineSeriesFit`, `cosineFittedWaveform`, `cosineFittedWaveform_def`,
  `cosineFittedWaveform_neg`, `cosineFittedWaveform_zero`, `continuous_cosineFittedWaveform`,
  `tableCoefAlpha02`, `tableCoefAlpha05`, `tableCoefAlpha08`,
  `cosineFittedWaveform_tableCoefAlpha02_zero`, `cosineFittedWaveform_tableCoefAlpha05_zero`,
  `cosineFittedWaveform_tableCoefAlpha08_zero`, `cosineFittedWaveform_tableCoefAlpha02_neg`,
  `cosineFittedWaveform_tableCoefAlpha05_neg`, `cosineFittedWaveform_tableCoefAlpha08_neg`:
  six-harmonic cosine-series waveform approximation and tabulated parameter evaluations.

## Source correspondence

* `arXiv:2405.20877v1` Section II-A (Eqs. (1)–(2)): `IsNomographic`, `nomographicEval`,
  `noisyNomographicReception`, `noisyNomographicReception_ideal`.
* `arXiv:2405.20877v1` Section II-B (Eqs. (3)–(5)): `rcWaveform`, `btrcBeta`,
  `btrcWaveform`, `utilizedBandwidth` (built on `Approximation.normSinc`).
* `arXiv:2405.20877v1` Section V-B (Eq. (49), and Table I): `CosineSeriesFit`,
  `cosineFittedWaveform`, `tableCoefAlpha02`,
  `tableCoefAlpha05`, `tableCoefAlpha08`.

## Formalization Notes

None.
-/

open Approximation
open scoped Nat

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_20877

/-! ### Nomographic Functions -/

/-- A multivariate function `f : (Fin K → ℝ) → ℝ` is nomographic if it admits a decomposition
`f x = ψ (∑ k : Fin K, ϕ k (x k))` for univariate pre-processing functions `ϕ k` and a
post-processing function `ψ`. -/
def IsNomographic {K : ℕ} (f : (Fin K → ℝ) → ℝ) : Prop :=
  ∃ (ϕ : Fin K → ℝ → ℝ) (ψ : ℝ → ℝ), ∀ x, f x = ψ (∑ k : Fin K, ϕ k (x k))

/-- Unfolding equivalence for `IsNomographic`. -/
theorem isNomographic_def {K : ℕ} (f : (Fin K → ℝ) → ℝ) :
    IsNomographic f ↔
      ∃ (ϕ : Fin K → ℝ → ℝ) (ψ : ℝ → ℝ), ∀ x, f x = ψ (∑ k : Fin K, ϕ k (x k)) :=
  Iff.rfl

/-- The coordinate sum `x ↦ ∑ k : Fin K, x k` is nomographic. -/
theorem isNomographic_sum (K : ℕ) :
    IsNomographic (fun x : Fin K → ℝ ↦ ∑ k : Fin K, x k) :=
  ⟨fun _ y ↦ y, fun y ↦ y, fun _ ↦ rfl⟩

/-- Ideal over-the-air evaluation of a nomographic decomposition with pre-processing functions
`ϕ` and post-processing function `ψ` at input vector `x`. -/
def nomographicEval {K : ℕ} (ϕ : Fin K → ℝ → ℝ) (ψ : ℝ → ℝ) (x : Fin K → ℝ) : ℝ :=
  ψ (∑ k : Fin K, ϕ k (x k))

/-- Unfolding identity for `nomographicEval`. -/
theorem nomographicEval_def {K : ℕ} (ϕ : Fin K → ℝ → ℝ) (ψ : ℝ → ℝ) (x : Fin K → ℝ) :
    nomographicEval ϕ ψ x = ψ (∑ k : Fin K, ϕ k (x k)) :=
  rfl

/-- Over-the-air nomographic reception over flat-fading channels `h` with additive receiver
noise `n`. -/
def noisyNomographicReception {K : ℕ} (h : Fin K → ℝ) (ϕ : Fin K → ℝ → ℝ) (ψ : ℝ → ℝ)
    (x : Fin K → ℝ) (n : ℝ) : ℝ :=
  ψ (∑ k : Fin K, h k * ϕ k (x k) + n)

/-- Unfolding identity for `noisyNomographicReception`. -/
theorem noisyNomographicReception_def {K : ℕ} (h : Fin K → ℝ) (ϕ : Fin K → ℝ → ℝ) (ψ : ℝ → ℝ)
    (x : Fin K → ℝ) (n : ℝ) :
    noisyNomographicReception h ϕ ψ x n = ψ (∑ k : Fin K, h k * ϕ k (x k) + n) :=
  rfl

/-- Under unit channel gains `h = 1` and zero noise `n = 0`, noisy nomographic reception
coincides with ideal nomographic evaluation. -/
theorem noisyNomographicReception_ideal {K : ℕ} (ϕ : Fin K → ℝ → ℝ) (ψ : ℝ → ℝ)
    (x : Fin K → ℝ) :
    noisyNomographicReception 1 ϕ ψ x 0 = nomographicEval ϕ ψ x := by
  simp [noisyNomographicReception, nomographicEval]

/-! ### Normalized Sinc Power Series -/

/-- Power series expansion of `Approximation.normSinc`:
`HasSum (fun n ↦ (-1) ^ n * (π * x) ^ (2 * n) / (2 * n + 1)!) (normSinc x)`. -/
theorem hasSum_normSinc (x : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Real.pi * x) ^ (2 * n) / ((2 * n + 1)! : ℝ))
      (normSinc x) := by
  by_cases hx : x = 0
  · subst hx
    rw [normSinc_zero]
    have hterm :
        (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Real.pi * 0) ^ (2 * n) / ((2 * n + 1)! : ℝ)) =
          fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext n
      cases n with
      | zero => simp
      | succ k => simp [mul_comm 2 (k + 1)]
    rw [hterm]
    exact hasSum_ite_eq 0 (1 : ℝ)
  · have hu : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    have hsin :
        HasSum (fun n : ℕ ↦
            ((-1 : ℝ) ^ n * (Real.pi * x) ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) / (Real.pi * x))
          (Real.sin (Real.pi * x) / (Real.pi * x)) :=
      (Real.hasSum_sin (Real.pi * x)).div_const (Real.pi * x)
    rw [← normSinc_of_ne_zero hx] at hsin
    refine hsin.congr_fun fun n ↦ ?_
    rw [pow_succ, ← mul_assoc, div_div, mul_comm ((2 * n + 1)! : ℝ) (Real.pi * x), ← div_div,
      mul_div_cancel_right₀ _ hu]

/-- Infinite series representation of `Approximation.normSinc` via `tsum`. -/
theorem normSinc_eq_tsum (x : ℝ) :
    normSinc x =
      ∑' n : ℕ, (-1 : ℝ) ^ n * (Real.pi * x) ^ (2 * n) / ((2 * n + 1)! : ℝ) :=
  (hasSum_normSinc x).tsum_eq.symm

/-! ### Raised Cosine (RC) Waveform -/

/-- Raised cosine (RC) pulse-shaping waveform with symbol period `T` and roll-off factor `α`. -/
def rcWaveform (T α t : ℝ) : ℝ :=
  (1 / T) * normSinc (t / T) *
    (Real.cos (Real.pi * α * (t / T)) / (1 - (2 * α * (t / T)) ^ 2))

/-- Unfolding identity for `rcWaveform`. -/
theorem rcWaveform_def (T α t : ℝ) :
    rcWaveform T α t =
      (1 / T) * normSinc (t / T) *
        (Real.cos (Real.pi * α * (t / T)) / (1 - (2 * α * (t / T)) ^ 2)) :=
  rfl

/-- Even symmetry of the raised cosine waveform: `rcWaveform T α (-t) = rcWaveform T α t`. -/
theorem rcWaveform_neg (T α t : ℝ) : rcWaveform T α (-t) = rcWaveform T α t := by
  rw [rcWaveform_def, rcWaveform_def, neg_div, normSinc_neg]
  have hcos : Real.cos (Real.pi * α * -(t / T)) = Real.cos (Real.pi * α * (t / T)) := by
    rw [mul_neg, Real.cos_neg]
  have hsq : (2 * α * -(t / T)) ^ 2 = (2 * α * (t / T)) ^ 2 := by ring
  rw [hcos, hsq]

/-- Center-tap value of the raised cosine waveform at `t = 0` for `T ≠ 0`. -/
theorem rcWaveform_zero {T α : ℝ} (hT : T ≠ 0) : rcWaveform T α 0 = 1 / T := by
  have h0 : (0 : ℝ) / T = 0 := (div_eq_iff hT).mpr (zero_mul T).symm
  rw [rcWaveform_def, h0, normSinc_zero, mul_zero, Real.cos_zero, mul_zero]
  norm_num

/-- When the roll-off factor `α = 0`, the raised cosine waveform reduces to the scaled
normalized sinc pulse `(1 / T) * normSinc (t / T)`. -/
theorem rcWaveform_alpha_zero (T t : ℝ) : rcWaveform T 0 t = (1 / T) * normSinc (t / T) := by
  rw [rcWaveform_def]
  simp

/-- Nyquist zero-crossing property of the raised cosine waveform at nonzero integer multiples
`q * T` of the symbol period `T`. -/
theorem rcWaveform_nyquist_zero {T α : ℝ} (hT : T ≠ 0) (q : ℤ) (hq : q ≠ 0)
    (hden : 1 - (2 * α * q) ^ 2 ≠ 0) : rcWaveform T α (q * T) = 0 := by
  rw [rcWaveform_def, mul_div_cancel_right₀ _ hT, ← mul_div_assoc]
  refine (div_eq_iff hden).mpr ?_
  simp only [normSinc_intCast, hq, ↓reduceIte, mul_zero, zero_mul]

/-- The raised cosine waveform is continuous away from the denominator singularities where
`1 - (2 * α * (t / T)) ^ 2 = 0`. -/
theorem continuousOn_rcWaveform {T α : ℝ} (hT : T ≠ 0) :
    ContinuousOn (rcWaveform T α) {t | 1 - (2 * α * (t / T)) ^ 2 ≠ 0} := by
  have heq : rcWaveform T α = fun t ↦ (1 / T) * normSinc (t / T) *
      (Real.cos (Real.pi * α * (t / T)) / (1 - (2 * α * (t / T)) ^ 2)) :=
    funext (rcWaveform_def T α)
  have hdiv : Continuous fun t : ℝ ↦ t / T :=
    continuous_id.div continuous_const fun _ ↦ hT
  rw [heq]
  refine ContinuousOn.mul ?_ (ContinuousOn.div ?_ ?_ fun _ ht ↦ ht)
  · exact (continuous_const.mul (continuous_normSinc.comp hdiv)).continuousOn
  · exact (Real.continuous_cos.comp (continuous_const.mul hdiv)).continuousOn
  · exact (continuous_const.sub ((continuous_const.mul hdiv).pow 2)).continuousOn

/-! ### Better-Than-Raised-Cosine (BTRC) Waveform -/

/-- Auxiliary parameter `β = (2 * T * log 2) / α` for the better-than-raised-cosine (BTRC)
waveform. -/
def btrcBeta (T α : ℝ) : ℝ := (2 * T * Real.log 2) / α

/-- Unfolding identity for `btrcBeta`. -/
theorem btrcBeta_def (T α : ℝ) : btrcBeta T α = (2 * T * Real.log 2) / α := rfl

/-- Positivity of `btrcBeta T α` for `0 < T` and `0 < α`. -/
theorem btrcBeta_pos {T α : ℝ} (hT : 0 < T) (hα : 0 < α) : 0 < btrcBeta T α := by
  rw [btrcBeta_def]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Better-than-raised-cosine (BTRC) pulse-shaping waveform with symbol period `T` and roll-off
factor `α`. -/
def btrcWaveform (T α t : ℝ) : ℝ :=
  let β := btrcBeta T α
  (1 / T) * normSinc (t / T) *
    ((4 * β * Real.pi * t * Real.sin (Real.pi * α * t / T) +
      2 * β ^ 2 * Real.cos (Real.pi * α * t / T) - β ^ 2) /
      ((2 * Real.pi * t) ^ 2 + β ^ 2))

/-- Unfolding identity for `btrcWaveform`. -/
theorem btrcWaveform_def (T α t : ℝ) :
    btrcWaveform T α t =
      let β := btrcBeta T α
      (1 / T) * normSinc (t / T) *
        ((4 * β * Real.pi * t * Real.sin (Real.pi * α * t / T) +
          2 * β ^ 2 * Real.cos (Real.pi * α * t / T) - β ^ 2) /
          ((2 * Real.pi * t) ^ 2 + β ^ 2)) :=
  rfl

/-- Even symmetry of the BTRC waveform: `btrcWaveform T α (-t) = btrcWaveform T α t`. -/
theorem btrcWaveform_neg (T α t : ℝ) : btrcWaveform T α (-t) = btrcWaveform T α t := by
  rw [btrcWaveform_def, btrcWaveform_def]
  dsimp only
  rw [neg_div, normSinc_neg]
  have hsin : Real.sin (Real.pi * α * -t / T) = -Real.sin (Real.pi * α * t / T) := by
    rw [mul_neg, neg_div, Real.sin_neg]
  have hcos : Real.cos (Real.pi * α * -t / T) = Real.cos (Real.pi * α * t / T) := by
    rw [mul_neg, neg_div, Real.cos_neg]
  rw [hsin, hcos]
  have hnum :
      4 * btrcBeta T α * Real.pi * -t * -Real.sin (Real.pi * α * t / T) +
          2 * btrcBeta T α ^ 2 * Real.cos (Real.pi * α * t / T) - btrcBeta T α ^ 2 =
        4 * btrcBeta T α * Real.pi * t * Real.sin (Real.pi * α * t / T) +
          2 * btrcBeta T α ^ 2 * Real.cos (Real.pi * α * t / T) - btrcBeta T α ^ 2 := by
    ring
  have hden : (2 * Real.pi * -t) ^ 2 + btrcBeta T α ^ 2 =
      (2 * Real.pi * t) ^ 2 + btrcBeta T α ^ 2 := by
    ring
  rw [hnum, hden]

/-- Center-tap value of the BTRC waveform at `t = 0` for `0 < T` and `0 < α`. -/
theorem btrcWaveform_zero {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    btrcWaveform T α 0 = 1 / T := by
  rw [btrcWaveform_def]
  dsimp only
  have hβ : btrcBeta T α ^ 2 ≠ 0 := pow_ne_zero 2 (btrcBeta_pos hT hα).ne'
  rw [zero_div, normSinc_zero, mul_zero, mul_zero, zero_div, Real.sin_zero, Real.cos_zero]
  have hnum :
      0 * 0 + 2 * btrcBeta T α ^ 2 * 1 - btrcBeta T α ^ 2 = btrcBeta T α ^ 2 := by
    ring
  have hden : (2 * Real.pi * 0) ^ 2 + btrcBeta T α ^ 2 = btrcBeta T α ^ 2 := by
    ring
  rw [hnum, hden, div_self hβ, mul_one, mul_one]

/-- Nyquist zero-crossing property of the BTRC waveform at nonzero integer multiples `q * T`
of the symbol period `T`. -/
theorem btrcWaveform_nyquist_zero {T α : ℝ} (hT : 0 < T) (hα : 0 < α) (q : ℤ) (hq : q ≠ 0) :
    btrcWaveform T α (q * T) = 0 := by
  have hβ : 0 < btrcBeta T α := btrcBeta_pos hT hα
  have hden : (2 * Real.pi * (q * T)) ^ 2 + btrcBeta T α ^ 2 ≠ 0 := by positivity
  rw [btrcWaveform_def]
  dsimp only
  rw [← mul_div_assoc]
  refine (div_eq_iff hden).mpr ?_
  rw [mul_div_cancel_right₀ _ hT.ne']
  simp only [normSinc_intCast, hq, ↓reduceIte, mul_zero, zero_mul]

/-- Continuity of the BTRC waveform on `ℝ` for `0 < T` and `0 < α`. -/
theorem continuous_btrcWaveform {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    Continuous (btrcWaveform T α) := by
  have heq : btrcWaveform T α = fun t ↦
      let β := btrcBeta T α
      (1 / T) * normSinc (t / T) *
        ((4 * β * Real.pi * t * Real.sin (Real.pi * α * t / T) +
          2 * β ^ 2 * Real.cos (Real.pi * α * t / T) - β ^ 2) /
          ((2 * Real.pi * t) ^ 2 + β ^ 2)) :=
    funext (btrcWaveform_def T α)
  rw [heq]
  have hβ : 0 < btrcBeta T α ^ 2 := sq_pos_of_pos (btrcBeta_pos hT hα)
  refine Continuous.mul ?_ (Continuous.div ?_ ?_ fun t ↦ by positivity)
  · exact continuous_const.mul (continuous_normSinc.comp (continuous_id.div_const T))
  · refine Continuous.sub (Continuous.add ?_ ?_) continuous_const
    · exact (continuous_const.mul continuous_id).mul
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const T))
    · exact continuous_const.mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T))
  · exact ((continuous_const.mul continuous_id).pow 2).add continuous_const

/-! ### Utilized Bandwidth -/

/-- Total utilized bandwidth `(1 + α) * W` for roll-off factor `α` and base bandwidth `W`. -/
def utilizedBandwidth (α W : ℝ) : ℝ := (1 + α) * W

/-- Unfolding identity for `utilizedBandwidth`. -/
theorem utilizedBandwidth_def (α W : ℝ) : utilizedBandwidth α W = (1 + α) * W := rfl

/-- At zero roll-off `α = 0`, the utilized bandwidth equals the base bandwidth `W`. -/
theorem utilizedBandwidth_zero (W : ℝ) : utilizedBandwidth 0 W = W := by
  rw [utilizedBandwidth_def, add_zero, one_mul]

/-- At full roll-off `α = 1`, the utilized bandwidth doubles to `2 * W`. -/
theorem utilizedBandwidth_one (W : ℝ) : utilizedBandwidth 1 W = 2 * W := by
  rw [utilizedBandwidth_def, one_add_one_eq_two]

/-- Monotonicity of utilized bandwidth with respect to the roll-off factor for `0 ≤ W`. -/
theorem utilizedBandwidth_mono {W α₁ α₂ : ℝ} (hW : 0 ≤ W) (hα : α₁ ≤ α₂) :
    utilizedBandwidth α₁ W ≤ utilizedBandwidth α₂ W := by
  rw [utilizedBandwidth_def, utilizedBandwidth_def]
  exact mul_le_mul_of_nonneg_right (add_le_add_right hα 1) hW

/-- For `0 ≤ W` and `α ∈ [0, 1]`, the utilized bandwidth lies in `[W, 2 * W]`. -/
theorem utilizedBandwidth_mem_Icc {W α : ℝ} (hW : 0 ≤ W) (hα : α ∈ Set.Icc 0 1) :
    utilizedBandwidth α W ∈ Set.Icc W (2 * W) := by
  refine ⟨?_, ?_⟩
  · calc
      W = utilizedBandwidth 0 W := (utilizedBandwidth_zero W).symm
      _ ≤ utilizedBandwidth α W := utilizedBandwidth_mono hW hα.1
  · calc
      utilizedBandwidth α W ≤ utilizedBandwidth 1 W := utilizedBandwidth_mono hW hα.2
      _ = 2 * W := utilizedBandwidth_one W

/-! ### Cosine-Series Fitted Waveform and Tabulated Parameters -/

/-- Curve-fitting parameter tuple `(a₀, a₁, a₂, a₃, a₄, a₅, a₆, p)` for the six-harmonic cosine
series waveform approximation. -/
@[ext]
structure CosineSeriesFit where
  /-- Constant DC coefficient `a₀`. -/
  a₀ : ℝ
  /-- First harmonic coefficient `a₁`. -/
  a₁ : ℝ
  /-- Second harmonic coefficient `a₂`. -/
  a₂ : ℝ
  /-- Third harmonic coefficient `a₃`. -/
  a₃ : ℝ
  /-- Fourth harmonic coefficient `a₄`. -/
  a₄ : ℝ
  /-- Fifth harmonic coefficient `a₅`. -/
  a₅ : ℝ
  /-- Sixth harmonic coefficient `a₆`. -/
  a₆ : ℝ
  /-- Fundamental angular frequency parameter `p`. -/
  p : ℝ

/-- Six-harmonic cosine-series approximation of a learned waveform. -/
def cosineFittedWaveform (c : CosineSeriesFit) (t : ℝ) : ℝ :=
  c.a₀ + c.a₁ * Real.cos (c.p * t) + c.a₂ * Real.cos (2 * c.p * t) +
    c.a₃ * Real.cos (3 * c.p * t) + c.a₄ * Real.cos (4 * c.p * t) +
    c.a₅ * Real.cos (5 * c.p * t) + c.a₆ * Real.cos (6 * c.p * t)

/-- Unfolding identity for `cosineFittedWaveform`. -/
theorem cosineFittedWaveform_def (c : CosineSeriesFit) (t : ℝ) :
    cosineFittedWaveform c t =
      c.a₀ + c.a₁ * Real.cos (c.p * t) + c.a₂ * Real.cos (2 * c.p * t) +
        c.a₃ * Real.cos (3 * c.p * t) + c.a₄ * Real.cos (4 * c.p * t) +
        c.a₅ * Real.cos (5 * c.p * t) + c.a₆ * Real.cos (6 * c.p * t) :=
  rfl

/-- Even symmetry of the cosine-series fitted waveform:
`cosineFittedWaveform c (-t) = cosineFittedWaveform c t`. -/
theorem cosineFittedWaveform_neg (c : CosineSeriesFit) (t : ℝ) :
    cosineFittedWaveform c (-t) = cosineFittedWaveform c t := by
  rw [cosineFittedWaveform_def, cosineFittedWaveform_def]
  simp only [mul_neg, Real.cos_neg]

/-- Center-tap value of the cosine-series fitted waveform at `t = 0`. -/
theorem cosineFittedWaveform_zero (c : CosineSeriesFit) :
    cosineFittedWaveform c 0 = c.a₀ + c.a₁ + c.a₂ + c.a₃ + c.a₄ + c.a₅ + c.a₆ := by
  rw [cosineFittedWaveform_def]
  simp only [mul_zero, Real.cos_zero, mul_one]

/-- Continuity of the cosine-series fitted waveform on `ℝ`. -/
theorem continuous_cosineFittedWaveform (c : CosineSeriesFit) :
    Continuous (cosineFittedWaveform c) := by
  have heq : cosineFittedWaveform c = fun t ↦
      c.a₀ + c.a₁ * Real.cos (c.p * t) + c.a₂ * Real.cos (2 * c.p * t) +
        c.a₃ * Real.cos (3 * c.p * t) + c.a₄ * Real.cos (4 * c.p * t) +
        c.a₅ * Real.cos (5 * c.p * t) + c.a₆ * Real.cos (6 * c.p * t) :=
    funext (cosineFittedWaveform_def c)
  rw [heq]
  fun_prop

/-- Fitted cosine-series parameters for roll-off factor `α = 0.2`. -/
def tableCoefAlpha02 : CosineSeriesFit where
  a₀ := 939 / 10000
  a₁ := 2168 / 10000
  a₂ := 1841 / 10000
  a₃ := 2092 / 10000
  a₄ := 1647 / 10000
  a₅ := 950 / 10000
  a₆ := 121 / 10000
  p := 6481 / 10000

/-- Fitted cosine-series parameters for roll-off factor `α = 0.5`. -/
def tableCoefAlpha05 : CosineSeriesFit where
  a₀ := 1313 / 10000
  a₁ := 2638 / 10000
  a₂ := 2371 / 10000
  a₃ := 1676 / 10000
  a₄ := 1406 / 10000
  a₅ := 764 / 10000
  a₆ := 53 / 10000
  p := 8378 / 10000

/-- Fitted cosine-series parameters for roll-off factor `α = 0.8`. -/
def tableCoefAlpha08 : CosineSeriesFit where
  a₀ := 1360 / 10000
  a₁ := 2507 / 10000
  a₂ := 2046 / 10000
  a₃ := 1712 / 10000
  a₄ := 1315 / 10000
  a₅ := 994 / 10000
  a₆ := 405 / 10000
  p := 8739 / 10000

/-- Peak value at `t = 0` of the fitted waveform for `α = 0.2`. -/
theorem cosineFittedWaveform_tableCoefAlpha02_zero :
    cosineFittedWaveform tableCoefAlpha02 0 = 9758 / 10000 := by
  rw [cosineFittedWaveform_zero]
  dsimp only [tableCoefAlpha02]
  norm_num

/-- Peak value at `t = 0` of the fitted waveform for `α = 0.5`. -/
theorem cosineFittedWaveform_tableCoefAlpha05_zero :
    cosineFittedWaveform tableCoefAlpha05 0 = 10221 / 10000 := by
  rw [cosineFittedWaveform_zero]
  dsimp only [tableCoefAlpha05]
  norm_num

/-- Peak value at `t = 0` of the fitted waveform for `α = 0.8`. -/
theorem cosineFittedWaveform_tableCoefAlpha08_zero :
    cosineFittedWaveform tableCoefAlpha08 0 = 10339 / 10000 := by
  rw [cosineFittedWaveform_zero]
  dsimp only [tableCoefAlpha08]
  norm_num

/-- Even symmetry of the fitted waveform for `α = 0.2`. -/
theorem cosineFittedWaveform_tableCoefAlpha02_neg (t : ℝ) :
    cosineFittedWaveform tableCoefAlpha02 (-t) = cosineFittedWaveform tableCoefAlpha02 t :=
  cosineFittedWaveform_neg tableCoefAlpha02 t

/-- Even symmetry of the fitted waveform for `α = 0.5`. -/
theorem cosineFittedWaveform_tableCoefAlpha05_neg (t : ℝ) :
    cosineFittedWaveform tableCoefAlpha05 (-t) = cosineFittedWaveform tableCoefAlpha05 t :=
  cosineFittedWaveform_neg tableCoefAlpha05 t

/-- Even symmetry of the fitted waveform for `α = 0.8`. -/
theorem cosineFittedWaveform_tableCoefAlpha08_neg (t : ℝ) :
    cosineFittedWaveform tableCoefAlpha08 (-t) = cosineFittedWaveform tableCoefAlpha08 t :=
  cosineFittedWaveform_neg tableCoefAlpha08 t

end Papers.arxiv_2405_20877
