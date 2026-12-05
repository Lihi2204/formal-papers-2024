module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.SobolevBridge
public import Papers.arxiv_2401_17102.Wavepackets.Builder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.Wronskian

/-!
# Smooth Mode-1 Euler–Poisson Wavepacket Solutions and Positive-Time Acoustic Vanishing

This module constructs genuine smooth (`IsStripSmooth2` and `HasOrder2VerticalEnvelopes`),
non-stationary, zero-$x$-mean first-harmonic (`k = ±1`) wavepacket solutions to both the
linearized ion (`IonLinearizedSolution`) and electron (`ElectronLinearizedSolution`) 2D
Euler–Poisson systems around Couette flow on `PeriodicStrip` (`arXiv:2401.17102`), from arbitrary
$C^2$ compactly-supported initial Fourier profiles `η₀, ψ₀, ω₀ : ℝ → ℂ` vanishing for `2 ≤ |ξ|`.
It also proves Sobolev-norm positivity criteria and constructs explicit non-trivial solutions whose
acoustic/irrotational components `(Q[u], η)` vanish identically at some positive time `∃ t₀ > 0`
while the solenoidal velocity `P[u]` remains nonzero and initial data have positive Sobolev norms.

## Main declarations

* `Papers.«arxiv-2401.17102».pos_norm_ofFun_aniso_of_fourier_one_ne_zero`,
  `Papers.«arxiv-2401.17102».pos_norm_ofFun_iso_of_fourier_one_ne_zero`:
  strict positivity of `StripAnisoSobolev.ofFun` and `StripSobolev.ofFun` norms from continuous
  nonvanishing `k = 1` Fourier density at `ξ = 0`.
* `Papers.«arxiv-2401.17102».ionWavepacket`,
  `Papers.«arxiv-2401.17102».ionWavepacket_zero_x_mean`,
  `Papers.«arxiv-2401.17102».ionWavepacket_mem_sobolev`,
  `Papers.«arxiv-2401.17102».ionWavepacket_init_fourier`,
  `Papers.«arxiv-2401.17102».ionVanishingWavepacket`:
  smooth mode-`±1` linearized ion Euler–Poisson wavepackets and positive-time acoustic vanishing.
* `Papers.«arxiv-2401.17102».electronWavepacket`,
  `Papers.«arxiv-2401.17102».electronWavepacket_zero_x_mean`,
  `Papers.«arxiv-2401.17102».electronWavepacket_mem_sobolev`,
  `Papers.«arxiv-2401.17102».electronWavepacket_init_fourier`,
  `Papers.«arxiv-2401.17102».electronVanishingWavepacket`:
  smooth mode-`±1` linearized electron Euler–Poisson wavepackets and positive-time vanishing.

## Source correspondence

* Section 1 (`\label{se:1}`), eqs. `\eqref{fl:ndu}`–`\eqref{fl:phi}`,
  `\eqref{eepfl:ndu}`–`\eqref{eepfl:phi}`, and the positive-time vanishing remark following
  Theorem `\ref{th:que}` ↔ `ionWavepacket`, `electronWavepacket`, `ionVanishingWavepacket`, and
  `electronVanishingWavepacket`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology ContDiff Interval InnerProductSpace

/-! ### Sobolev-Norm Positivity from Continuous Mode-1 Data -/

section PositivityHelpers

private lemma pos_integral_of_cont_nonneg_pos_zero {g : ℝ → ℝ} (hg_c : Continuous g)
    (hg_nn : ∀ ξ, 0 ≤ g ξ) (hg_i : Integrable g volume) (hg0 : 0 < g 0) :
    0 < ∫ ξ : ℝ, g ξ := by
  obtain ⟨δ, hδ, hmem⟩ := Metric.continuousAt_iff.1 (hg_c.continuousAt (x := 0)) (g 0 / 2)
    (half_pos hg0)
  set δ' : ℝ := δ / 2
  have hδ'_eq : δ' = δ / 2 := rfl
  have hδ' : 0 < δ' := half_pos hδ
  have hle_on : ∀ ξ ∈ Set.Icc (-δ') δ', g 0 / 2 ≤ g ξ := fun ξ hξ ↦ by
    have hdist : dist ξ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hξ.1, hδ'_eq, hδ], by linarith [hξ.2, hδ'_eq, hδ]⟩
    have hdg := hmem hdist
    rw [Real.dist_eq, abs_lt] at hdg
    linarith [hdg.1]
  have hmono_int : (δ' - -δ') * (g 0 / 2) ≤ ∫ ξ in (-δ')..δ', g ξ := by
    have hc := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -δ' ≤ δ')
      (continuous_const.intervalIntegrable _ _) (hg_c.intervalIntegrable _ _) hle_on
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hc
    linarith [hc]
  have hind : ∫ ξ in (-δ')..δ', g ξ ≤ ∫ ξ : ℝ, g ξ := by
    rw [intervalIntegral.integral_of_le (by linarith : -δ' ≤ δ'),
      ← integral_indicator measurableSet_Ioc]
    exact integral_mono (hg_i.indicator measurableSet_Ioc) hg_i
      fun ξ ↦ by by_cases h : ξ ∈ Set.Ioc (-δ') δ' <;> simp [h, hg_nn ξ]
  have hpos : 0 < (δ' - -δ') * (g 0 / 2) := mul_pos (by linarith) (half_pos hg0)
  linarith

private lemma pos_of_sq_pos_and_nonneg {x : ℝ} (hx_nn : 0 ≤ x) (hx2 : 0 < x ^ 2) : 0 < x :=
  hx_nn.lt_of_ne' fun h0 ↦ by simp [h0] at hx2

/-- Strict positivity of `‖StripAnisoSobolev.ofFun f hf‖` when `k = 1` Fourier slice is
continuous and nonvanishing at `ξ = 0`. -/
theorem pos_norm_ofFun_aniso_of_fourier_one_ne_zero (r s : ℝ) {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripAnisoSobolev r s f)
    (hc : Continuous (fun ξ : ℝ ↦ stripFourier f 1 ξ)) (hne : stripFourier f 1 0 ≠ 0) :
    0 < ‖StripAnisoSobolev.ofFun f hf‖ := by
  let g : ℝ → ℝ := fun ξ ↦
    stripBracket (1 : ℝ) ^ (2 * r) * stripBracket ξ ^ (2 * s) * ‖stripFourier f 1 ξ‖ ^ 2
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (stripBracket_pos _).le _)
      (Real.rpow_nonneg (stripBracket_pos _).le _)) (sq_nonneg _)
  have hbr : Continuous (fun ξ : ℝ ↦ stripBracket ξ) := by
    simp only [stripBracket_apply]
    exact Real.continuous_sqrt.comp (by fun_prop)
  have hg_c : Continuous g :=
    (continuous_const.mul (hbr.rpow_const fun ξ ↦ Or.inl (stripBracket_pos ξ).ne')).mul
      (hc.norm.pow 2)
  have hg_i : Integrable g volume := by
    simpa [g] using integrable_aniso_slice_ofFun hf₁ hf 1
  have hg0 : 0 < g 0 := mul_pos (mul_pos (Real.rpow_pos_of_pos (stripBracket_pos _) _)
    (Real.rpow_pos_of_pos (stripBracket_pos _) _)) (sq_pos_of_pos (norm_pos_iff.2 hne))
  have hint_pos := pos_integral_of_cont_nonneg_pos_zero hg_c hg_nn hg_i hg0
  have hsum := summable_aniso_ofFun hf₁ hf
  have hle_tsum := hsum.le_tsum 1 fun k _ ↦ integral_nonneg fun ξ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (stripBracket_pos _).le _)
      (Real.rpow_nonneg (stripBracket_pos _).le _)) (sq_nonneg _)
  have hsq_pos : 0 < ‖StripAnisoSobolev.ofFun f hf‖ ^ 2 := by
    rw [norm_sq_ofFun_aniso_eq_tsum hf₁ hf]
    simp only [Int.cast_one] at hle_tsum
    exact hint_pos.trans_le hle_tsum
  exact pos_of_sq_pos_and_nonneg (norm_nonneg _) hsq_pos

/-- Strict positivity of `‖StripSobolev.ofFun f hf‖` when `k = 1` Fourier slice is continuous
and nonvanishing at `ξ = 0`. -/
theorem pos_norm_ofFun_iso_of_fourier_one_ne_zero (s : ℝ) {f : PeriodicStrip → ℂ}
    (hf₁ : Integrable f stripVolume) (hf : MemStripSobolev s f)
    (hc : Continuous (fun ξ : ℝ ↦ stripFourier f 1 ξ)) (hne : stripFourier f 1 0 ≠ 0) :
    0 < ‖StripSobolev.ofFun f hf‖ := by
  let g : ℝ → ℝ := fun ξ ↦ stripBracket₂ (1 : ℝ) ξ ^ (2 * s) * ‖stripFourier f 1 ξ‖ ^ 2
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦
    mul_nonneg (Real.rpow_nonneg (stripBracket₂_pos _ _).le _) (sq_nonneg _)
  have hg_c : Continuous g := by
    have hbr : Continuous (fun ξ : ℝ ↦ stripBracket₂ (1 : ℝ) ξ) := by
      simp only [stripBracket₂_apply]; exact Real.continuous_sqrt.comp (by fun_prop)
    exact (hbr.rpow_const fun ξ ↦ Or.inl (stripBracket₂_pos _ _).ne').mul (hc.norm.pow 2)
  have hg_i : Integrable g volume := by
    simpa [g] using integrable_iso_slice_ofFun hf₁ hf 1
  have hg0 : 0 < g 0 :=
    mul_pos (Real.rpow_pos_of_pos (stripBracket₂_pos _ _) _) (sq_pos_of_pos (norm_pos_iff.2 hne))
  have hint_pos := pos_integral_of_cont_nonneg_pos_zero hg_c hg_nn hg_i hg0
  have hsum := summable_iso_ofFun hf₁ hf
  have hle_tsum := hsum.le_tsum 1 fun k _ ↦ integral_nonneg fun ξ ↦
    mul_nonneg (Real.rpow_nonneg (stripBracket₂_pos _ _).le _) (sq_nonneg _)
  have hsq_pos : 0 < ‖StripSobolev.ofFun f hf‖ ^ 2 := by
    rw [norm_sq_ofFun_iso_eq_tsum hf₁ hf]
    simp only [Int.cast_one] at hle_tsum
    exact hint_pos.trans_le hle_tsum
  exact pos_of_sq_pos_and_nonneg (norm_nonneg _) hsq_pos

end PositivityHelpers

/-! ### Shared Mode-1 Wavepacket Constructors and Vanishing Helper -/

section SharedWavepacket

private def mode1A (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (c : ℝ) (η₀ ψ₀ ω₀ : ℝ → ℂ) (r : ℝ × ℝ) : ℂ × ℂ :=
  propFn r.2 r.1 0
      ((Real.sqrt c : ℂ) * ((stripAlpha 0 1 r.2 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * η₀ r.2,
        ((stripAlpha 0 1 r.2 ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * ψ₀ r.2) +
    ∫ s in (0 : ℝ)..r.1, propFn r.2 r.1 s ((η₀ r.2 + ω₀ r.2) • ionForcingVec 1 r.2 s)

private def mode1Gη (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (c : ℝ) (η₀ ψ₀ ω₀ : ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  (Real.sqrt c⁻¹ : ℂ) * ((stripAlpha r.1 1 r.2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    (mode1A propFn c η₀ ψ₀ ω₀ r).1

private def mode1Gψ (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (c : ℝ) (η₀ ψ₀ ω₀ : ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  ((stripAlpha r.1 1 r.2 ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (mode1A propFn c η₀ ψ₀ ω₀ r).2

private def mode1Gω (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (c : ℝ) (η₀ ψ₀ ω₀ : ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  (η₀ r.2 + ω₀ r.2) - mode1Gη propFn c η₀ ψ₀ ω₀ r

private def mode1Gux (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (c : ℝ) (η₀ ψ₀ ω₀ : ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  (-Complex.I * mode1Gψ propFn c η₀ ψ₀ ω₀ r +
      Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * mode1Gω propFn c η₀ ψ₀ ω₀ r) /
    (stripAlpha r.1 1 r.2 : ℂ)

private def mode1Guy (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (c : ℝ) (η₀ ψ₀ ω₀ : ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  (-Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * mode1Gψ propFn c η₀ ψ₀ ω₀ r -
      Complex.I * mode1Gω propFn c η₀ ψ₀ ω₀ r) /
    (stripAlpha r.1 1 r.2 : ℂ)

private def mode1Gφ (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (c : ℝ) (φCoeff : ℝ × ℝ → ℝ) (η₀ ψ₀ ω₀ : ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  (φCoeff r : ℂ) * mode1Gη propFn c η₀ ψ₀ ω₀ r

private lemma rpow_neg_three_fourths_mul_quarter {α : ℝ} (hα : 0 < α) :
    α ^ (-(3 / 4 : ℝ)) * α ^ (1 / 4 : ℝ) = (Real.sqrt α)⁻¹ := by
  rw [← Real.rpow_add hα, Real.sqrt_eq_rpow, ← Real.rpow_neg hα.le]
  norm_num

private lemma rpow_neg_three_fourths_mul_mul_quarter {α : ℝ} (hα : 0 < α) :
    α ^ (-(3 / 4 : ℝ)) * (α * α ^ (1 / 4 : ℝ)) = Real.sqrt α := by
  calc α ^ (-(3 / 4 : ℝ)) * (α * α ^ (1 / 4 : ℝ))
      = α * (α ^ (-(3 / 4 : ℝ)) * α ^ (1 / 4 : ℝ)) := by ring
    _ = α * (Real.sqrt α)⁻¹ := by rw [rpow_neg_three_fourths_mul_quarter hα]
    _ = Real.sqrt α := by
      nth_rw 1 [← Real.mul_self_sqrt hα.le]
      rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hα).ne', mul_one]

private lemma rpow_neg_three_fourths_mul_quarter_div {α : ℝ} (hα : 0 < α) :
    α ^ (-(3 / 4 : ℝ)) * (α ^ (1 / 4 : ℝ) / α) = (α * Real.sqrt α)⁻¹ := by
  calc α ^ (-(3 / 4 : ℝ)) * (α ^ (1 / 4 : ℝ) / α)
      = (α ^ (-(3 / 4 : ℝ)) * α ^ (1 / 4 : ℝ)) * α⁻¹ := by rw [div_eq_mul_inv]; ring
    _ = (Real.sqrt α)⁻¹ * α⁻¹ := by rw [rpow_neg_three_fourths_mul_quarter hα]
    _ = (α * Real.sqrt α)⁻¹ := by rw [mul_inv, mul_comm]

private abbrev Mode1BundleProp (c cEta cPhi : ℝ)
    (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (φCoeff : ℝ × ℝ → ℝ) (η₀ ψ₀ ω₀ : ℝ → ℂ) : Prop :=
  let Gη := mode1Gη propFn c η₀ ψ₀ ω₀
  let Gux := mode1Gux propFn c η₀ ψ₀ ω₀
  let Guy := mode1Guy propFn c η₀ ψ₀ ω₀
  let Gφ := mode1Gφ propFn c φCoeff η₀ ψ₀ ω₀
  let Gψ := mode1Gψ propFn c η₀ ψ₀ ω₀
  let Gω := mode1Gω propFn c η₀ ψ₀ ω₀
  (IsStripSmooth2 (synthMode1 Gη) ∧ IsStripSmooth2 (synthMode1 Gux) ∧
    IsStripSmooth2 (synthMode1 Guy) ∧ IsStripSmooth2 (synthMode1 Gφ)) ∧
  (HasOrder2VerticalEnvelopes (synthMode1 Gη) ∧ HasOrder2VerticalEnvelopes (synthMode1 Gux) ∧
    HasOrder2VerticalEnvelopes (synthMode1 Guy) ∧ HasOrder2VerticalEnvelopes (synthMode1 Gφ)) ∧
  (∀ t q, stripDerivT (synthMode1 Gη) t q + q.2 * stripDerivX (synthMode1 Gη t) q +
    stripDiv (synthMode1 Gux t) (synthMode1 Guy t) q = 0) ∧
  (∀ t q, stripDerivT (synthMode1 Gux) t q + q.2 * stripDerivX (synthMode1 Gux t) q +
    synthMode1 Guy t q + cEta * stripDerivX (synthMode1 Gη t) q =
    -cPhi * stripDerivX (synthMode1 Gφ t) q) ∧
  (∀ t q, stripDerivT (synthMode1 Guy) t q + q.2 * stripDerivX (synthMode1 Guy t) q +
    cEta * stripDerivY (synthMode1 Gη t) q = -cPhi * stripDerivY (synthMode1 Gφ t) q) ∧
  (∀ t q, stripDiv (synthMode1 Gux t) (synthMode1 Guy t) q = synthMode1 Gψ t q) ∧
  (∀ t q, stripCurl (synthMode1 Gux t) (synthMode1 Guy t) q = synthMode1 Gω t q) ∧
  (∀ y, stripXAvg (fun q ↦ (synthMode1 Gη 0 q : ℂ)) y = 0 ∧
    stripXAvg (fun q ↦ (stripDiv (synthMode1 Gux 0) (synthMode1 Guy 0) q : ℂ)) y = 0 ∧
    stripXAvg (fun q ↦ (stripCurl (synthMode1 Gux 0) (synthMode1 Guy 0) q : ℂ)) y = 0) ∧
  (∀ t ξ, stripFourier (fun q ↦ (synthMode1 Gη t (stripShear t q) : ℂ)) 1 ξ = Gη (t, ξ) ∧
    stripFourier (fun q ↦ (stripDiv (synthMode1 Gux t) (synthMode1 Guy t)
      (stripShear t q) : ℂ)) 1 ξ = Gψ (t, ξ) ∧
    stripFourier (fun q ↦ (stripCurl (synthMode1 Gux t) (synthMode1 Guy t)
      (stripShear t q) : ℂ)) 1 ξ = Gω (t, ξ)) ∧
  (∀ t {k : ℤ} (_hk1 : k ≠ 1) (_hk2 : k ≠ -1) (ξ : ℝ),
    stripFourier (fun q ↦ (synthMode1 Gη t (stripShear t q) : ℂ)) k ξ = 0 ∧
    stripFourier (fun q ↦ (stripDiv (synthMode1 Gux t) (synthMode1 Guy t)
      (stripShear t q) : ℂ)) k ξ = 0 ∧
    stripFourier (fun q ↦ (stripCurl (synthMode1 Gux t) (synthMode1 Guy t)
      (stripShear t q) : ℂ)) k ξ = 0) ∧
  (∀ t ξ,
    stripFourier (fun q ↦ (synthMode1 Gη t (stripShear t q) : ℂ)) (-1) ξ =
      starRingEnd ℂ (Gη (t, -ξ)) ∧
    stripFourier (fun q ↦ (stripDiv (synthMode1 Gux t) (synthMode1 Guy t)
      (stripShear t q) : ℂ)) (-1) ξ = starRingEnd ℂ (Gψ (t, -ξ)) ∧
    stripFourier (fun q ↦ (stripCurl (synthMode1 Gux t) (synthMode1 Guy t)
      (stripShear t q) : ℂ)) (-1) ξ = starRingEnd ℂ (Gω (t, -ξ))) ∧
  (∀ ξ, Gη (0, ξ) = η₀ ξ ∧ Gψ (0, ξ) = ψ₀ ξ ∧ Gω (0, ξ) = ω₀ ξ) ∧
  (∀ r s, MemStripAnisoSobolev r s (stripInitEtaC (synthMode1 Gη)) ∧
    MemStripAnisoSobolev r s (stripInitDivC (synthMode1 Gux) (synthMode1 Guy)) ∧
    MemStripAnisoSobolev r s (stripInitOmegaC (synthMode1 Gux) (synthMode1 Guy)) ∧
    MemStripAnisoSobolev r s
      (stripInitSumC (synthMode1 Gη) (synthMode1 Gux) (synthMode1 Guy))) ∧
  (∀ s, MemStripSobolev s (stripInitEtaC (synthMode1 Gη)) ∧
    MemStripSobolev s (stripInitDivC (synthMode1 Gux) (synthMode1 Guy)) ∧
    MemStripSobolev s (stripInitOmegaC (synthMode1 Gux) (synthMode1 Guy)) ∧
    MemStripSobolev s (stripInitSumC (synthMode1 Gη) (synthMode1 Gux) (synthMode1 Guy)))

private lemma mode1_wavepacket_bundle
    (c cEta cPhi : ℝ) (hc : 0 < c)
    (mfn pfn : ℝ → ℝ → ℝ)
    (hm_c : ∀ ξ, Continuous (mfn ξ)) (hp_c : ∀ ξ, Continuous (pfn ξ))
    (hm_eq : ∀ ξ t, mfn ξ t = Real.sqrt c * Real.sqrt (stripAlpha t 1 ξ))
    (φCoeff : ℝ × ℝ → ℝ) (hφ_cd : ContDiff ℝ 2 φCoeff)
    (hp_eq : ∀ ξ τ (v : ℂ × ℂ), (pfn ξ τ : ℂ) * v.1 =
      ((stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        ((2 / stripAlpha τ 1 ξ + cEta * stripAlpha τ 1 ξ : ℝ) *
            ((Real.sqrt c⁻¹ : ℂ) * ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * v.1) +
          (cPhi * stripAlpha τ 1 ξ : ℝ) *
            ((φCoeff (τ, ξ) : ℂ) *
              ((Real.sqrt c⁻¹ : ℂ) * ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * v.1))))
    (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (hprop_def : ∀ ξ t s, propFn ξ t s = symmPropagator (ionH 1 ξ) (mfn ξ) (pfn ξ) t s)
    (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0)
    (hA_cd : ∀ {a₀ : ℝ → ℂ × ℂ} {f₀ : ℝ → ℂ}, ContDiff ℝ 2 a₀ → ContDiff ℝ 2 f₀ →
      ContDiff ℝ 2 (fun r : ℝ × ℝ ↦
        propFn r.2 r.1 0 (a₀ r.2) +
          ∫ s in (0 : ℝ)..r.1, propFn r.2 r.1 s (f₀ r.2 • ionForcingVec 1 r.2 s))) :
    Mode1BundleProp c cEta cPhi propFn φCoeff η₀ ψ₀ ω₀ := by
  dsimp only [Mode1BundleProp]
  set Gη := mode1Gη propFn c η₀ ψ₀ ω₀
  set Gux := mode1Gux propFn c η₀ ψ₀ ω₀
  set Guy := mode1Guy propFn c η₀ ψ₀ ω₀
  set Gφ := mode1Gφ propFn c φCoeff η₀ ψ₀ ω₀
  set Gψ := mode1Gψ propFn c η₀ ψ₀ ω₀
  set Gω := mode1Gω propFn c η₀ ψ₀ ω₀
  have hprof := buildMode1WavepacketProfiles c cEta cPhi hc mfn pfn hm_c hp_c hm_eq
    φCoeff hφ_cd hp_eq propFn hprop_def η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω hA_cd
  rcases hprof with ⟨⟨hGη_cd, hGux_cd, hGuy_cd, hGφ_cd, hGψ_cd, hGω_cd⟩,
    hsupp_all, hinit, hderiv⟩
  change ContDiff ℝ 2 Gη at hGη_cd
  change ContDiff ℝ 2 Gux at hGux_cd
  change ContDiff ℝ 2 Guy at hGuy_cd
  change ContDiff ℝ 2 Gφ at hGφ_cd
  change ContDiff ℝ 2 Gψ at hGψ_cd
  change ContDiff ℝ 2 Gω at hGω_cd
  have hGη_s : ∀ t ξ, 2 ≤ |ξ| → Gη (t, ξ) = 0 := fun t ξ hξ ↦ (hsupp_all t ξ hξ).1
  have hGux_s : ∀ t ξ, 2 ≤ |ξ| → Gux (t, ξ) = 0 := fun t ξ hξ ↦ (hsupp_all t ξ hξ).2.1
  have hGuy_s : ∀ t ξ, 2 ≤ |ξ| → Guy (t, ξ) = 0 := fun t ξ hξ ↦ (hsupp_all t ξ hξ).2.2.1
  have hGφ_s : ∀ t ξ, 2 ≤ |ξ| → Gφ (t, ξ) = 0 := fun t ξ hξ ↦ (hsupp_all t ξ hξ).2.2.2.1
  have hGψ_s : ∀ t ξ, 2 ≤ |ξ| → Gψ (t, ξ) = 0 := fun t ξ hξ ↦ (hsupp_all t ξ hξ).2.2.2.2.1
  have hGω_s : ∀ t ξ, 2 ≤ |ξ| → Gω (t, ξ) = 0 := fun t ξ hξ ↦ (hsupp_all t ξ hξ).2.2.2.2.2
  have hdiv_rel : ∀ τ ξ, Complex.I * Gux (τ, ξ) + Complex.I * ((ξ - τ : ℝ) : ℂ) * Guy (τ, ξ) =
      Gψ (τ, ξ) := fun τ ξ ↦ by
    dsimp only [Gux, Guy, Gψ, Gω, Gη, mode1Gux, mode1Guy, mode1Gψ, mode1Gω, mode1Gη, mode1A]
    exact (hderiv τ ξ).2.2.2.1
  have hcurl_rel : ∀ τ ξ, Complex.I * Guy (τ, ξ) - Complex.I * ((ξ - τ : ℝ) : ℂ) * Gux (τ, ξ) =
      Gω (τ, ξ) := fun τ ξ ↦ by
    dsimp only [Gux, Guy, Gψ, Gω, Gη, mode1Gux, mode1Guy, mode1Gψ, mode1Gω, mode1Gη, mode1A]
    exact (hderiv τ ξ).2.2.2.2
  have hdiv : ∀ t q, stripDiv (synthMode1 Gux t) (synthMode1 Guy t) q = synthMode1 Gψ t q :=
    fun t q ↦ wp_stripDiv_eq hGux_cd.continuous (hGuy_cd.of_le (by norm_num)) hdiv_rel t q
  have hcurl : ∀ t q, stripCurl (synthMode1 Gux t) (synthMode1 Guy t) q = synthMode1 Gω t q :=
    fun t q ↦ wp_stripCurl_eq (hGux_cd.of_le (by norm_num)) hGuy_cd.continuous hcurl_rel t q
  have hmom := wp_eq_ux_uy cEta cPhi hGux_cd hGuy_cd hGψ_cd hGω_cd hGη_cd hGφ_cd
    (fun τ ξ ↦ (hderiv τ ξ).2.1) (fun τ ξ ↦ (hderiv τ ξ).2.2.1) hdiv_rel hcurl_rel
  have heta_eq : ∀ t q, stripDerivT (synthMode1 Gη) t q + q.2 * stripDerivX (synthMode1 Gη t) q +
      stripDiv (synthMode1 Gux t) (synthMode1 Guy t) q = 0 := fun t q ↦
    wp_eq_eta (hGη_cd.of_le (by norm_num)) (hGuy_cd.of_le (by norm_num)) hGψ_cd.continuous
      hGux_cd.continuous hGuy_cd.continuous (fun τ ξ ↦ (hderiv τ ξ).1) hdiv_rel t q
  have hGsum_cd : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ Gη r + Gω r) := hGη_cd.add hGω_cd
  have hGsum_s : ∀ t ξ, 2 ≤ |ξ| → Gη (t, ξ) + Gω (t, ξ) = 0 := fun t ξ hξ ↦ by
    rw [hGη_s t ξ hξ, hGω_s t ξ hξ, add_zero]
  have hsum_eq : stripInitSumC (synthMode1 Gη) (synthMode1 Gux) (synthMode1 Guy) =
      fun q ↦ (synthMode1 (fun r ↦ Gη r + Gω r) 0 q : ℂ) := by
    ext q
    rw [stripInitSumC_apply, hcurl 0 q, ← Complex.ofReal_add,
      ← synthMode1_add hGη_cd.continuous hGω_cd.continuous 0 q]
  refine ⟨⟨isStripSmooth2_synthMode1 hGη_cd, isStripSmooth2_synthMode1 hGux_cd,
      isStripSmooth2_synthMode1 hGuy_cd, isStripSmooth2_synthMode1 hGφ_cd⟩,
    ⟨hasOrder2VerticalEnvelopes_synthMode1 hGη_cd hGη_s,
      hasOrder2VerticalEnvelopes_synthMode1 hGux_cd hGux_s,
      hasOrder2VerticalEnvelopes_synthMode1 hGuy_cd hGuy_s,
      hasOrder2VerticalEnvelopes_synthMode1 hGφ_cd hGφ_s⟩,
    heta_eq, hmom.1, hmom.2, hdiv, hcurl,
    fun y ↦ ⟨stripXAvg_synthMode1 Gη 0 y,
      by simp_rw [hdiv]; exact stripXAvg_synthMode1 Gψ 0 y,
      by simp_rw [hcurl]; exact stripXAvg_synthMode1 Gω 0 y⟩,
    fun t ξ ↦ ⟨stripFourier_synthMode1_shear_one hGη_cd hGη_s t ξ,
      by simp_rw [hdiv]; exact stripFourier_synthMode1_shear_one hGψ_cd hGψ_s t ξ,
      by simp_rw [hcurl]; exact stripFourier_synthMode1_shear_one hGω_cd hGω_s t ξ⟩,
    fun t k hk1 hk2 ξ ↦ ⟨stripFourier_synthMode1_shear_other hGη_cd hGη_s t hk1 hk2 ξ,
      by simp_rw [hdiv]; exact stripFourier_synthMode1_shear_other hGψ_cd hGψ_s t hk1 hk2 ξ,
      by simp_rw [hcurl]; exact stripFourier_synthMode1_shear_other hGω_cd hGω_s t hk1 hk2 ξ⟩,
    fun t ξ ↦ ⟨stripFourier_synthMode1_shear_neg_one hGη_cd hGη_s t ξ,
      by simp_rw [hdiv]; exact stripFourier_synthMode1_shear_neg_one hGψ_cd hGψ_s t ξ,
      by simp_rw [hcurl]; exact stripFourier_synthMode1_shear_neg_one hGω_cd hGω_s t ξ⟩,
    hinit,
    fun r s ↦
      ⟨by rw [stripInitEtaC_def]; exact memStripAnisoSobolev_synthMode1_zero hGη_cd hGη_s r s,
      by rw [stripInitDivC_def]; simp_rw [hdiv 0]
         exact memStripAnisoSobolev_synthMode1_zero hGψ_cd hGψ_s r s,
      by rw [stripInitOmegaC_def]; simp_rw [hcurl 0]
         exact memStripAnisoSobolev_synthMode1_zero hGω_cd hGω_s r s,
      by rw [hsum_eq]; exact memStripAnisoSobolev_synthMode1_zero hGsum_cd hGsum_s r s⟩,
    fun s ↦
      ⟨by rw [stripInitEtaC_def]; exact memStripSobolev_synthMode1_zero hGη_cd hGη_s s,
      by rw [stripInitDivC_def]; simp_rw [hdiv 0]
         exact memStripSobolev_synthMode1_zero hGψ_cd hGψ_s s,
      by rw [stripInitOmegaC_def]; simp_rw [hcurl 0]
         exact memStripSobolev_synthMode1_zero hGω_cd hGω_s s,
      by rw [hsum_eq]; exact memStripSobolev_synthMode1_zero hGsum_cd hGsum_s s⟩⟩

private lemma continuous_ionH_wp' (k : ℤ) (hk : k ≠ 0) (ξ : ℝ) : Continuous (ionH k ξ) := by
  have heq : ionH k ξ = fun t ↦ (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) / (4 * stripAlpha t k ξ) :=
    funext fun t ↦ ionH_apply k ξ t
  rw [heq]
  exact ((by fun_prop : Continuous fun t : ℝ ↦ -2 * (k : ℝ) * (ξ - (k : ℝ) * t)).div
    (continuous_const.mul (continuous_stripAlpha k ξ))
    fun t ↦ mul_ne_zero (by norm_num) (stripAlpha_pos t hk ξ).ne')

private lemma continuous_ionForcingVec_wp' (k : ℤ) (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (ionForcingVec k ξ) := by
  have heq : ionForcingVec k ξ = fun t ↦
      ((0 : ℂ), -(((2 * (k : ℝ) ^ 2) / (stripAlpha t k ξ) ^ (7 / 4 : ℝ) : ℝ) : ℂ)) :=
    funext fun t ↦ ionForcingVec_apply k ξ t
  rw [heq]
  refine continuous_const.prodMk (Complex.continuous_ofReal.comp ?_).neg
  exact continuous_const.div ((continuous_stripAlpha k ξ).rpow continuous_const
    (fun s ↦ Or.inl (stripAlpha_pos s hk ξ).ne'))
    (fun s ↦ (Real.rpow_pos_of_pos (stripAlpha_pos s hk ξ) _).ne')

private lemma contDiff_ofReal_wp' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private lemma contDiff_two_stripAlpha0_rpow (r : ℝ) :
    ContDiff ℝ 2 (fun ξ : ℝ ↦ ((stripAlpha 0 1 ξ ^ r : ℝ) : ℂ)) :=
  contDiff_ofReal_wp' (((contDiff_stripAlpha_prod 1).comp
    (contDiff_const.prodMk contDiff_id)).rpow contDiff_const
    (fun ξ ↦ (stripAlpha_pos 0 (by decide : (1 : ℤ) ≠ 0) ξ).ne'))

private lemma contDiff_two_stdFreqBump : ContDiff ℝ 2 stdFreqBump :=
  contDiff_stdFreqBump.of_le (WithTop.coe_le_coe.2 le_top)

private lemma symm_vanishing_init_construct
    (c : ℝ) (hc : 0 < c)
    (mfn pfn : ℝ → ℝ → ℝ)
    (hm_c : ∀ ξ, Continuous (mfn ξ)) (hp_c : ∀ ξ, Continuous (pfn ξ))
    (propFn : ℝ → ℝ → ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (hprop_def : ∀ ξ t s, propFn ξ t s = symmPropagator (ionH 1 ξ) (mfn ξ) (pfn ξ) t s)
    (t₀ : ℝ)
    (hI : let I := ∫ s in (0 : ℝ)..t₀, propFn 0 0 s (ionForcingVec 1 0 s)
      0 < -I.1.re ∧ |I.1.re| < Real.sqrt c / 2 ∧ I.2.re < 0)
    (hProp_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ propFn q.2 q.1 t₀))
    (hDuh_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      propFn q.2 q.1 0 0 +
        ∫ s in (0 : ℝ)..q.1, propFn q.2 q.1 s ((stdFreqBump q.2 : ℂ) • ionForcingVec 1 q.2 s))) :
    let f₀ : ℝ → ℂ := fun ξ ↦ (stdFreqBump ξ : ℂ)
    let B : ℝ → ℂ × ℂ := fun ξ ↦
      ∫ s in (0 : ℝ)..t₀, propFn ξ t₀ s (f₀ ξ • ionForcingVec 1 ξ s)
    let a₀ : ℝ → ℂ × ℂ := fun ξ ↦ -(propFn ξ 0 t₀ (B ξ))
    let η₀ : ℝ → ℂ := fun ξ ↦
      (Real.sqrt c⁻¹ : ℂ) * ((stripAlpha 0 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (a₀ ξ).1
    let ψ₀ : ℝ → ℂ := fun ξ ↦
      ((stripAlpha 0 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (a₀ ξ).2
    let ω₀ : ℝ → ℂ := fun ξ ↦ f₀ ξ - η₀ ξ
    (ContDiff ℝ 2 η₀ ∧ ContDiff ℝ 2 ψ₀ ∧ ContDiff ℝ 2 ω₀) ∧
    ((∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) ∧ (∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0) ∧
      (∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0)) ∧
    (∀ ξ : ℝ, mode1Gη propFn c η₀ ψ₀ ω₀ (t₀, ξ) = 0 ∧
      mode1Gψ propFn c η₀ ψ₀ ω₀ (t₀, ξ) = 0 ∧
      mode1Gω propFn c η₀ ψ₀ ω₀ (t₀, ξ) = f₀ ξ) ∧
    (η₀ 0 ≠ 0 ∧ ψ₀ 0 ≠ 0 ∧ ω₀ 0 ≠ 0 ∧ (η₀ 0 + ω₀ 0) ≠ 0) := by
  intro f₀ B a₀ η₀ ψ₀ ω₀
  have hk1 : (1 : ℤ) ≠ 0 := by decide
  have hf₀_cd : ContDiff ℝ 2 f₀ := contDiff_ofReal_wp' contDiff_two_stdFreqBump
  have hB_cd : ContDiff ℝ 2 B := by
    have hcomp := hDuh_cd.comp (contDiff_const (c := t₀) |>.prodMk contDiff_id)
    have hcongr : ContDiff ℝ 2 (fun ξ ↦
        propFn ξ t₀ 0 0 +
          ∫ s in (0 : ℝ)..t₀, propFn ξ t₀ s ((stdFreqBump ξ : ℂ) • ionForcingVec 1 ξ s)) :=
      hcomp
    refine contDiffOn_univ.1 ((contDiffOn_univ.2 hcongr).congr fun ξ _ ↦ ?_)
    dsimp only [B, f₀]; rw [map_zero, zero_add]
  have ha₀_cd : ContDiff ℝ 2 a₀ :=
    ((hProp_cd.comp (contDiff_const.prodMk contDiff_id)).clm_apply hB_cd).neg
  have hη₀_cd : ContDiff ℝ 2 η₀ :=
    ((contDiff_const.mul (contDiff_two_stripAlpha0_rpow (1 / 4 : ℝ))).mul
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.comp ha₀_cd))
  have hψ₀_cd : ContDiff ℝ 2 ψ₀ :=
    (contDiff_two_stripAlpha0_rpow (3 / 4 : ℝ)).mul
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.comp ha₀_cd)
  have hω₀_cd : ContDiff ℝ 2 ω₀ := hf₀_cd.sub hη₀_cd
  have hsupp : (∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) ∧ (∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0) ∧
      (∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) := by
    have ha0_supp : ∀ ξ, 2 ≤ |ξ| → a₀ ξ = 0 := fun ξ hξ ↦ by
      have hf0 : f₀ ξ = 0 := by dsimp only [f₀]; rw [stdFreqBump_eq_zero_of_two_le hξ]; rfl
      have hB0 : B ξ = 0 := by
        dsimp only [B]
        have hfn : (fun s : ℝ ↦ propFn ξ t₀ s (f₀ ξ • ionForcingVec 1 ξ s)) = fun _ ↦ 0 := by
          ext1 s; simp [hf0]
        rw [hfn, intervalIntegral.integral_zero]
      simp [a₀, hB0]
    refine ⟨fun ξ hξ ↦ by simp [η₀, ha0_supp ξ hξ],
      fun ξ hξ ↦ by simp [ψ₀, ha0_supp ξ hξ], fun ξ hξ ↦ by
      dsimp only [ω₀, f₀, η₀]
      rw [stdFreqBump_eq_zero_of_two_le hξ, ha0_supp ξ hξ]
      simp⟩
  have hvan_t0 : ∀ ξ : ℝ, mode1Gη propFn c η₀ ψ₀ ω₀ (t₀, ξ) = 0 ∧
      mode1Gψ propFn c η₀ ψ₀ ω₀ (t₀, ξ) = 0 ∧
      mode1Gω propFn c η₀ ψ₀ ω₀ (t₀, ξ) = f₀ ξ := by
    intro ξ
    have hα0_pos : 0 < stripAlpha 0 1 ξ := stripAlpha_pos 0 hk1 ξ
    have hsq : Real.sqrt c * Real.sqrt c⁻¹ = 1 := by
      rw [← Real.sqrt_mul hc.le, mul_inv_cancel₀ hc.ne', Real.sqrt_one]
    have hr14 : stripAlpha 0 1 ξ ^ (-(1 / 4 : ℝ)) * stripAlpha 0 1 ξ ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hα0_pos]; norm_num
    have hr34 : stripAlpha 0 1 ξ ^ (-(3 / 4 : ℝ)) * stripAlpha 0 1 ξ ^ (3 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hα0_pos]; norm_num
    have ha_eq : ((Real.sqrt c : ℂ) * ((stripAlpha 0 1 ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * η₀ ξ,
        ((stripAlpha 0 1 ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * ψ₀ ξ) = a₀ ξ := by
      ext
      · dsimp only [η₀]
        calc (Real.sqrt c : ℂ) * ((stripAlpha 0 1 ξ ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt c⁻¹ : ℂ) * ((stripAlpha 0 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (a₀ ξ).1)
            = ((Real.sqrt c * Real.sqrt c⁻¹ : ℝ) : ℂ) *
                ((stripAlpha 0 1 ξ ^ (-(1 / 4 : ℝ)) * stripAlpha 0 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
                (a₀ ξ).1 := by push_cast; ring
          _ = (a₀ ξ).1 := by rw [hsq, hr14]; simp
      · dsimp only [ψ₀]
        rw [← mul_assoc, ← Complex.ofReal_mul, hr34]; simp
    have hsum_eq : η₀ ξ + ω₀ ξ = f₀ ξ := by dsimp only [ω₀]; ring
    have hmul_swap : propFn ξ t₀ 0 * propFn ξ 0 t₀ = 1 := by
      rw [hprop_def ξ t₀ 0, hprop_def ξ 0 t₀, symmPropagator_def, symmPropagator_def]
      exact TauCeti.linearPropagator_mul_swap
        (continuous_symmGeneratorCLM (continuous_ionH_wp' 1 hk1 ξ) (hm_c ξ) (hp_c ξ)) t₀ 0
    have hA0 : mode1A propFn c η₀ ψ₀ ω₀ (t₀, ξ) = 0 := by
      dsimp only [mode1A]
      rw [ha_eq, hsum_eq]
      change propFn ξ t₀ 0 (-(propFn ξ 0 t₀ (B ξ))) + B ξ = 0
      rw [map_neg]
      change -((propFn ξ t₀ 0 * propFn ξ 0 t₀) (B ξ)) + B ξ = 0
      rw [hmul_swap, _root_.one_apply_eq_self, neg_add_cancel]
    have h1 : mode1Gη propFn c η₀ ψ₀ ω₀ (t₀, ξ) = 0 := by simp [mode1Gη, hA0]
    have h2 : mode1Gψ propFn c η₀ ψ₀ ω₀ (t₀, ξ) = 0 := by simp [mode1Gψ, hA0]
    have h3 : mode1Gω propFn c η₀ ψ₀ ω₀ (t₀, ξ) = f₀ ξ := by
      dsimp only [mode1Gω]; rw [h1, hsum_eq, sub_zero]
    exact ⟨h1, h2, h3⟩
  have hne0 : η₀ 0 ≠ 0 ∧ ψ₀ 0 ≠ 0 ∧ ω₀ 0 ≠ 0 ∧ (η₀ 0 + ω₀ 0) ≠ 0 := by
    have hf00 : f₀ 0 = 1 := by dsimp only [f₀]; rw [stdFreqBump_zero]; rfl
    have hα00 : stripAlpha 0 1 0 = 1 := by simp [stripAlpha_apply]
    have hi : IntervalIntegrable (fun s ↦ propFn 0 t₀ s (ionForcingVec 1 0 s)) volume 0 t₀ := by
      simp_rw [hprop_def]
      exact (((continuous_symmPropagator (continuous_ionH_wp' 1 hk1 0) (hm_c 0) (hp_c 0)).comp
        (continuous_const.prodMk continuous_id)).clm_apply
        (continuous_ionForcingVec_wp' 1 hk1 0)).intervalIntegrable 0 t₀
    have ha00 : a₀ 0 = -(∫ s in (0 : ℝ)..t₀, propFn 0 0 s (ionForcingVec 1 0 s)) := by
      dsimp only [a₀, B]
      have hB0 : (∫ s in (0 : ℝ)..t₀, propFn 0 t₀ s (f₀ 0 • ionForcingVec 1 0 s)) =
          ∫ s in (0 : ℝ)..t₀, propFn 0 t₀ s (ionForcingVec 1 0 s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [hf00, one_smul]
      rw [hB0, ← ContinuousLinearMap.intervalIntegral_comp_comm (propFn 0 0 t₀) hi]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change (propFn 0 0 t₀ * propFn 0 t₀ s) (ionForcingVec 1 0 s) = _
      rw [hprop_def, hprop_def, hprop_def, symmPropagator_def, symmPropagator_def,
        symmPropagator_def]
      rw [TauCeti.linearPropagator_mul_linearPropagator
        (continuous_symmGeneratorCLM (continuous_ionH_wp' 1 hk1 0) (hm_c 0) (hp_c 0)) 0 t₀ s]
    dsimp only at hI
    set I := ∫ s in (0 : ℝ)..t₀, propFn 0 0 s (ionForcingVec 1 0 s)
    have hη_re : 0 < (η₀ 0).re ∧ (η₀ 0).re < 1 / 2 := by
      have heq : η₀ 0 = (Real.sqrt c⁻¹ : ℂ) * (-I.1) := by
        dsimp only [η₀]; rw [ha00, hα00, Real.one_rpow]; simp [I]
      rw [heq, Complex.re_ofReal_mul, Complex.neg_re]
      have hsqrt_pos : 0 < Real.sqrt c⁻¹ := Real.sqrt_pos.2 (inv_pos.2 hc)
      have hsq_id : Real.sqrt c⁻¹ * Real.sqrt c = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne', Real.sqrt_one]
      have hlt' : -I.1.re < Real.sqrt c / 2 := by linarith [(abs_lt.1 hI.2.1).1, hI.1]
      refine ⟨mul_pos hsqrt_pos hI.1, ?_⟩
      calc Real.sqrt c⁻¹ * -I.1.re
          < Real.sqrt c⁻¹ * (Real.sqrt c / 2) := mul_lt_mul_of_pos_left hlt' hsqrt_pos
        _ = (Real.sqrt c⁻¹ * Real.sqrt c) / 2 := by ring
        _ = 1 / 2 := by rw [hsq_id]
    have hψ_re : 0 < (ψ₀ 0).re := by
      have heq : ψ₀ 0 = -I.2 := by dsimp only [ψ₀]; rw [ha00, hα00, Real.one_rpow]; simp [I]
      rw [heq, Complex.neg_re]; linarith [hI.2.2]
    have hω_re : 0 < (ω₀ 0).re := by
      dsimp only [ω₀]; rw [Complex.sub_re, hf00, Complex.one_re]; linarith [hη_re.2]
    have hsum_ne : η₀ 0 + ω₀ 0 ≠ 0 := by
      dsimp only [ω₀]; rw [add_sub_cancel, hf00]; exact one_ne_zero
    exact ⟨fun h ↦ by simp [h] at hη_re, fun h ↦ by simp [h] at hψ_re,
      fun h ↦ by simp [h] at hω_re, hsum_ne⟩
  exact ⟨⟨hη₀_cd, hψ₀_cd, hω₀_cd⟩, hsupp, hvan_t0, hne0⟩

private lemma vanishing_helmholtz_witness
    {Gη Gψ Gω : ℝ × ℝ → ℂ} {t₀ : ℝ}
    (hvan : ∀ ξ : ℝ, Gη (t₀, ξ) = 0 ∧ Gψ (t₀, ξ) = 0 ∧ Gω (t₀, ξ) = (stdFreqBump ξ : ℂ))
    {ηLp : ℝ → Lp ℂ 2 stripVolume}
    {helmholtzQ helmholtzP : ℝ → Lp ℂ 2 stripVolume × Lp ℂ 2 stripVolume}
    {fourierLagEta fourierLagPsi fourierLagOmega : ℝ → ℤ → ℝ → ℂ}
    (hnorms : ‖(helmholtzQ t₀).1‖ ^ 2 + ‖(helmholtzQ t₀).2‖ ^ 2 =
        ∑' k : ℤ, ∫ ξ : ℝ, (stripAlpha t₀ k ξ)⁻¹ * ‖fourierLagPsi t₀ k ξ‖ ^ 2 ∧
      ‖(helmholtzP t₀).1‖ ^ 2 + ‖(helmholtzP t₀).2‖ ^ 2 =
        ∑' k : ℤ, ∫ ξ : ℝ, (stripAlpha t₀ k ξ)⁻¹ * ‖fourierLagOmega t₀ k ξ‖ ^ 2 ∧
      ‖ηLp t₀‖ ^ 2 = ∑' k : ℤ, ∫ ξ : ℝ, ‖fourierLagEta t₀ k ξ‖ ^ 2)
    (h1 : ∀ ξ, fourierLagEta t₀ 1 ξ = Gη (t₀, ξ) ∧ fourierLagPsi t₀ 1 ξ = Gψ (t₀, ξ) ∧
      fourierLagOmega t₀ 1 ξ = Gω (t₀, ξ))
    (hm1 : ∀ ξ, fourierLagEta t₀ (-1) ξ = starRingEnd ℂ (Gη (t₀, -ξ)) ∧
      fourierLagPsi t₀ (-1) ξ = starRingEnd ℂ (Gψ (t₀, -ξ)) ∧
      fourierLagOmega t₀ (-1) ξ = starRingEnd ℂ (Gω (t₀, -ξ)))
    (hother : ∀ {k : ℤ}, k ≠ 1 → k ≠ -1 → ∀ ξ,
      fourierLagEta t₀ k ξ = 0 ∧ fourierLagPsi t₀ k ξ = 0 ∧ fourierLagOmega t₀ k ξ = 0) :
    helmholtzQ t₀ = 0 ∧ ηLp t₀ = 0 ∧ helmholtzP t₀ ≠ 0 := by
  have hη_all : ∀ k ξ, fourierLagEta t₀ k ξ = 0 := fun k ξ ↦ by
    by_cases hk1 : k = 1
    · subst hk1; rw [(h1 ξ).1, (hvan ξ).1]
    · by_cases hk2 : k = -1
      · subst hk2; rw [(hm1 ξ).1, (hvan (-ξ)).1, map_zero]
      · exact (hother hk1 hk2 ξ).1
  have hψ_all : ∀ k ξ, fourierLagPsi t₀ k ξ = 0 := fun k ξ ↦ by
    by_cases hk1 : k = 1
    · subst hk1; rw [(h1 ξ).2.1, (hvan ξ).2.1]
    · by_cases hk2 : k = -1
      · subst hk2; rw [(hm1 ξ).2.1, (hvan (-ξ)).2.1, map_zero]
      · exact (hother hk1 hk2 ξ).2.1
  have hQ0 : helmholtzQ t₀ = 0 := by
    have hsum0 := hnorms.1
    simp only [hψ_all, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, integral_zero, tsum_zero] at hsum0
    have h1n : ‖(helmholtzQ t₀).1‖ = 0 :=
      sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg ‖(helmholtzQ t₀).2‖]) (sq_nonneg _))
    have h2n : ‖(helmholtzQ t₀).2‖ = 0 :=
      sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg ‖(helmholtzQ t₀).1‖]) (sq_nonneg _))
    exact Prod.ext (norm_eq_zero.1 h1n) (norm_eq_zero.1 h2n)
  have hη0 : ηLp t₀ = 0 := by
    have hsum0 := hnorms.2.2
    simp only [hη_all, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, tsum_zero, sq_eq_zero_iff] at hsum0
    exact norm_eq_zero.1 hsum0
  have hPne : helmholtzP t₀ ≠ 0 := by
    let g : ℝ → ℝ := fun ξ ↦ (stripAlpha t₀ 1 ξ)⁻¹ * ‖(stdFreqBump ξ : ℂ)‖ ^ 2
    have hα_c : Continuous (fun ξ : ℝ ↦ stripAlpha t₀ 1 ξ) := by
      simp_rw [stripAlpha_apply]; fun_prop
    have hg_c : Continuous g :=
      (hα_c.inv₀ fun ξ ↦ (stripAlpha_pos t₀ (by decide : (1 : ℤ) ≠ 0) ξ).ne').mul
        ((contDiff_ofReal_wp' contDiff_two_stdFreqBump).continuous.norm.pow 2)
    have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦
      mul_nonneg (inv_nonneg.2 (stripAlpha_nonneg t₀ 1 ξ)) (sq_nonneg _)
    have hg_i : Integrable g volume := by
      refine hg_c.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
          fun ξ hξ ↦ ?_)
      rw [Function.mem_support] at hξ
      by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hge : 1 ≤ |ξ| := by
        rcases hnot with h | h
        · linarith [neg_le_abs ξ]
        · linarith [le_abs_self ξ]
      have h0 : stdFreqBump ξ = 0 := stdFreqBump_eq_zero_of_one_le hge
      exact hξ (by dsimp only [g]; rw [h0]; simp)
    have hg0 : 0 < g 0 := by
      have hα1 : 0 < stripAlpha t₀ 1 0 := stripAlpha_pos t₀ (by decide : (1 : ℤ) ≠ 0) 0
      have h0 : g 0 = (stripAlpha t₀ 1 0)⁻¹ := by
        dsimp only [g]; rw [stdFreqBump_zero]; simp
      rw [h0]; exact inv_pos.2 hα1
    have hint_pos := pos_integral_of_cont_nonneg_pos_zero hg_c hg_nn hg_i hg0
    have hsum_P : Summable (fun k : ℤ ↦
        ∫ ξ : ℝ, (stripAlpha t₀ k ξ)⁻¹ * ‖fourierLagOmega t₀ k ξ‖ ^ 2) := by
      refine summable_of_ne_finset_zero (s := ({1, -1} : Finset ℤ)) fun k hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [(hother hk.1 hk.2 _).2.2]
    have h1_eq : (∫ ξ : ℝ, (stripAlpha t₀ 1 ξ)⁻¹ * ‖fourierLagOmega t₀ 1 ξ‖ ^ 2) =
        ∫ ξ : ℝ, g ξ :=
      integral_congr_ae (.of_forall fun ξ ↦ by dsimp only [g]; rw [(h1 ξ).2.2, (hvan ξ).2.2])
    have hle_tsum := hsum_P.le_tsum 1 fun k _ ↦ integral_nonneg fun ξ ↦
      mul_nonneg (inv_nonneg.2 (stripAlpha_nonneg t₀ k ξ)) (sq_nonneg _)
    have hpos_P : 0 < ‖(helmholtzP t₀).1‖ ^ 2 + ‖(helmholtzP t₀).2‖ ^ 2 := by
      rw [hnorms.2.1]; exact hint_pos.trans_le (h1_eq ▸ hle_tsum)
    intro h0
    simp [h0] at hpos_P
  exact ⟨hQ0, hη0, hPne⟩

end SharedWavepacket

/-! ### Ion Wavepacket Solutions and Positive-Time Vanishing -/

section IonWavepackets

private def ionPhiCoeff (p : IonParams) (r : ℝ × ℝ) : ℝ :=
  4 * Real.pi * p.e / (stripAlpha r.1 1 r.2 + 4 * Real.pi * p.e ^ 2 / p.T_neg)

private lemma contDiff_two_ionPhiCoeff (p : IonParams) :
    ContDiff ℝ 2 (ionPhiCoeff p) := by
  have hk1 : (1 : ℤ) ≠ 0 := by decide
  have hpi := Real.pi_pos.le
  have hden : ∀ r : ℝ × ℝ,
      stripAlpha r.1 1 r.2 + 4 * Real.pi * p.e ^ 2 / p.T_neg ≠ 0 := fun r ↦
    (add_pos_of_pos_of_nonneg (stripAlpha_pos r.1 hk1 r.2)
      (div_nonneg (by positivity) p.hT_neg.le)).ne'
  exact contDiff_const.div ((contDiff_stripAlpha_prod 1).add contDiff_const) hden

private lemma continuous_ionM_wp (p : IonParams) {k : ℤ} (_hk : k ≠ 0) (ξ : ℝ) :
    Continuous (ionM p k ξ) := by
  have heq : ionM p k ξ = fun t ↦ Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) :=
    funext fun t ↦ ionM_apply p k ξ t
  rw [heq]; exact continuous_const.mul (continuous_stripAlpha k ξ).sqrt

private lemma continuous_ionP_wp (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (ionP p k ξ) := by
  have hpi := Real.pi_pos.le
  have heq : ionP p k ξ = fun t ↦
      (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
        Real.sqrt (p.m_pos / p.T_pos) *
          (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) +
        Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) :=
    funext fun t ↦ ionP_apply p k ξ t
  rw [heq]
  have hα := continuous_stripAlpha k ξ
  have hsq : Continuous (fun t ↦ Real.sqrt (stripAlpha t k ξ)) := hα.sqrt
  have h1 : Continuous (fun t ↦ Real.sqrt (stripAlpha t k ξ) /
      (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) :=
    hsq.div (hα.add continuous_const) fun t ↦
      (add_pos_of_pos_of_nonneg (stripAlpha_pos t hk ξ)
        (div_nonneg (by positivity) p.hT_neg.le)).ne'
  have h2 : Continuous (fun t ↦ 2 * (k : ℝ) ^ 2 /
      (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) :=
    continuous_const.div (hα.mul hsq) fun t ↦
      mul_ne_zero (stripAlpha_pos t hk ξ).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne'
  exact ((continuous_const.mul h1).add (continuous_const.mul h2)).add (continuous_const.mul hsq)

private lemma ion_wp_hp_eq (p : IonParams) (ξ τ : ℝ) (v : ℂ × ℂ) :
    (ionP p 1 ξ τ : ℂ) * v.1 =
      ((stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        ((2 / stripAlpha τ 1 ξ + (p.T_pos / p.m_pos) * stripAlpha τ 1 ξ : ℝ) *
            ((Real.sqrt (p.T_pos / p.m_pos)⁻¹ : ℂ) *
              ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * v.1) +
          ((p.e / p.m_pos) * stripAlpha τ 1 ξ : ℝ) *
            ((ionPhiCoeff p (τ, ξ) : ℂ) *
              ((Real.sqrt (p.T_pos / p.m_pos)⁻¹ : ℂ) *
                ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * v.1))) := by
  have hk1 : (1 : ℤ) ≠ 0 := by decide
  have hc_pos : 0 < p.T_pos / p.m_pos := div_pos p.hT_pos p.hm_pos
  have hα := stripAlpha_pos τ hk1 ξ
  have hsq_r : (Real.sqrt (p.m_pos * p.T_pos))⁻¹ =
      (p.m_pos)⁻¹ * Real.sqrt (p.T_pos / p.m_pos)⁻¹ := by
    have h1 : p.m_pos * p.T_pos = p.m_pos ^ 2 * (p.T_pos / p.m_pos) := by
      field_simp [p.hm_pos.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.hm_pos.le, mul_inv, Real.sqrt_inv]
  have hsq_id : Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (p.T_pos / p.m_pos)⁻¹ = 1 := by
    rw [← Real.sqrt_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', Real.sqrt_one]
  have hsq_t : Real.sqrt (p.T_pos / p.m_pos) =
      (p.T_pos / p.m_pos) * Real.sqrt (p.T_pos / p.m_pos)⁻¹ := by
    have hs1 : Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (p.T_pos / p.m_pos) =
        p.T_pos / p.m_pos := Real.mul_self_sqrt hc_pos.le
    calc Real.sqrt (p.T_pos / p.m_pos)
        = Real.sqrt (p.T_pos / p.m_pos) *
            (Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (p.T_pos / p.m_pos)⁻¹) := by
            rw [hsq_id, mul_one]
      _ = (Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (p.T_pos / p.m_pos)) *
            Real.sqrt (p.T_pos / p.m_pos)⁻¹ := by ring
      _ = (p.T_pos / p.m_pos) * Real.sqrt (p.T_pos / p.m_pos)⁻¹ := by rw [hs1]
  have hsq_m : Real.sqrt (p.m_pos / p.T_pos) = Real.sqrt (p.T_pos / p.m_pos)⁻¹ := by rw [inv_div]
  have h_div : 4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos) =
      4 * Real.pi * p.e ^ 2 * ((p.m_pos)⁻¹ * Real.sqrt (p.T_pos / p.m_pos)⁻¹) := by
    rw [div_eq_mul_inv, hsq_r]
  have hr_eq : ionP p 1 ξ τ =
      stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) *
        ((2 / stripAlpha τ 1 ξ + p.T_pos / p.m_pos * stripAlpha τ 1 ξ) *
            (Real.sqrt (p.T_pos / p.m_pos)⁻¹ * stripAlpha τ 1 ξ ^ (1 / 4 : ℝ)) +
          (p.e / p.m_pos * stripAlpha τ 1 ξ) *
            (ionPhiCoeff p (τ, ξ) *
              (Real.sqrt (p.T_pos / p.m_pos)⁻¹ * stripAlpha τ 1 ξ ^ (1 / 4 : ℝ)))) := by
    rw [ionP_apply, ionPhiCoeff, Int.cast_one, one_pow, mul_one]
    calc (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha τ 1 ξ) /
            (stripAlpha τ 1 ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
          Real.sqrt (p.m_pos / p.T_pos) *
            (2 / (stripAlpha τ 1 ξ * Real.sqrt (stripAlpha τ 1 ξ))) +
          Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha τ 1 ξ)
        = 4 * Real.pi * p.e ^ 2 * ((p.m_pos)⁻¹ * Real.sqrt (p.T_pos / p.m_pos)⁻¹) *
            ((stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) *
              (stripAlpha τ 1 ξ * stripAlpha τ 1 ξ ^ (1 / 4 : ℝ))) /
              (stripAlpha τ 1 ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
          Real.sqrt (p.T_pos / p.m_pos)⁻¹ *
            (2 * (stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) *
              (stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) / stripAlpha τ 1 ξ))) +
          (p.T_pos / p.m_pos * Real.sqrt (p.T_pos / p.m_pos)⁻¹) *
            (stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) *
              (stripAlpha τ 1 ξ * stripAlpha τ 1 ξ ^ (1 / 4 : ℝ))) := by
            rw [h_div, rpow_neg_three_fourths_mul_mul_quarter hα, hsq_m,
              rpow_neg_three_fourths_mul_quarter_div hα, ← hsq_t]
            simp only [div_eq_mul_inv]
      _ = _ := by ring
  have hcC := congrArg (fun r : ℝ ↦ (r : ℂ) * v.1) hr_eq
  push_cast at hcC ⊢
  linear_combination hcC

private lemma ion_wp_bundle (p : IonParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) :
    Mode1BundleProp (p.T_pos / p.m_pos) (p.T_pos / p.m_pos) (p.e / p.m_pos)
      (fun ξ t s ↦ ionPropagator p 1 ξ t s) (ionPhiCoeff p) η₀ ψ₀ ω₀ :=
  mode1_wavepacket_bundle (p.T_pos / p.m_pos) (p.T_pos / p.m_pos) (p.e / p.m_pos)
    (div_pos p.hT_pos p.hm_pos) (fun ξ t ↦ ionM p 1 ξ t) (fun ξ t ↦ ionP p 1 ξ t)
    (fun ξ ↦ continuous_ionM_wp p (by decide) ξ) (fun ξ ↦ continuous_ionP_wp p (by decide) ξ)
    (fun ξ t ↦ ionM_apply p 1 ξ t) (ionPhiCoeff p) (contDiff_two_ionPhiCoeff p)
    (ion_wp_hp_eq p) (fun ξ t s ↦ ionPropagator p 1 ξ t s)
    (fun ξ t s ↦ ionPropagator_def p 1 ξ t s) η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
    (fun ha hf ↦ contDiff_two_ionDuhamel p (by decide) ha hf)

/-- Smooth mode-`±1` linearized ion Euler–Poisson wavepacket solution synthesized from $C^2$
compactly-supported initial Fourier profiles `(η₀, ψ₀, ω₀)` vanishing for `2 ≤ |ξ|`. -/
def ionWavepacket (p : IonParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) : IonLinearizedSolution p :=
  let b := ion_wp_bundle p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
  let prop := fun ξ t s ↦ ionPropagator p 1 ξ t s
  let c := p.T_pos / p.m_pos
  { eta := synthMode1 (mode1Gη prop c η₀ ψ₀ ω₀)
    ux := synthMode1 (mode1Gux prop c η₀ ψ₀ ω₀)
    uy := synthMode1 (mode1Guy prop c η₀ ψ₀ ω₀)
    phi := synthMode1 (mode1Gφ prop c (ionPhiCoeff p) η₀ ψ₀ ω₀)
    eta_smooth := b.1.1
    ux_smooth := b.1.2.1
    uy_smooth := b.1.2.2.1
    phi_smooth := b.1.2.2.2
    eta_env := b.2.1.1
    ux_env := b.2.1.2.1
    uy_env := b.2.1.2.2.1
    phi_env := b.2.1.2.2.2
    eq_eta := b.2.2.1
    eq_ux := fun t q ↦ by
      have h := b.2.2.2.1 t q
      simpa only [neg_div, neg_mul] using h
    eq_uy := fun t q ↦ by
      have h := b.2.2.2.2.1 t q
      simpa only [neg_div, neg_mul] using h
    eq_phi := fun t q ↦ by
      have hprof := buildMode1WavepacketProfiles c c (p.e / p.m_pos) (div_pos p.hT_pos p.hm_pos)
        (fun ξ t ↦ ionM p 1 ξ t) (fun ξ t ↦ ionP p 1 ξ t)
        (fun ξ ↦ continuous_ionM_wp p (by decide) ξ)
        (fun ξ ↦ continuous_ionP_wp p (by decide) ξ)
        (fun ξ t ↦ ionM_apply p 1 ξ t) (ionPhiCoeff p) (contDiff_two_ionPhiCoeff p)
        (ion_wp_hp_eq p) prop (fun ξ t s ↦ ionPropagator_def p 1 ξ t s) η₀ ψ₀ ω₀ hη hψ hω
        hsupp_η hsupp_ψ hsupp_ω (fun ha hf ↦ contDiff_two_ionDuhamel p (by decide) ha hf)
      have hGη_c : Continuous (mode1Gη prop c η₀ ψ₀ ω₀) := hprof.1.1.continuous
      have hGφ_cd : ContDiff ℝ 2 (mode1Gφ prop c (ionPhiCoeff p) η₀ ψ₀ ω₀) :=
        hprof.1.2.2.2.1
      have hlin := wp_eq_phi_linear hGη_c hGφ_cd (4 * Real.pi * p.e ^ 2 / p.T_neg)
        (-(4 * Real.pi * p.e)) (fun r ↦ by
          have hα := stripAlpha_pos r.1 (by decide : (1 : ℤ) ≠ 0) r.2
          have hpi := Real.pi_pos.le
          have hden : stripAlpha r.1 1 r.2 + 4 * Real.pi * p.e ^ 2 / p.T_neg ≠ 0 :=
            (add_pos_of_pos_of_nonneg hα (div_nonneg (by positivity) p.hT_neg.le)).ne'
          have hreal : -(stripAlpha r.1 1 r.2) * ionPhiCoeff p r =
              (4 * Real.pi * p.e ^ 2 / p.T_neg) * ionPhiCoeff p r + (-(4 * Real.pi * p.e)) := by
            dsimp only [ionPhiCoeff]
            set φ := 4 * Real.pi * p.e / (stripAlpha r.1 1 r.2 + 4 * Real.pi * p.e ^ 2 / p.T_neg)
            have h1 : (stripAlpha r.1 1 r.2 + 4 * Real.pi * p.e ^ 2 / p.T_neg) * φ =
                4 * Real.pi * p.e := mul_div_cancel₀ _ hden
            linear_combination -h1
          have hC := congrArg (fun x : ℝ ↦ (x : ℂ) * mode1Gη prop c η₀ ψ₀ ω₀ r) hreal
          dsimp only [mode1Gφ]
          push_cast at hC ⊢
          linear_combination hC) t q
      rw [hlin]; ring }

/-- Vanishing initial `x`-averages of `η_+`, `ψ_+`, `ω_+`, `u_+^x`, `u_+^y` for `ionWavepacket`. -/
theorem ionWavepacket_zero_x_mean (p : IonParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) :
    let w := ionWavepacket p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
    (∀ y, stripXAvg (fun q ↦ (w.eta 0 q : ℂ)) y = 0) ∧
    (∀ y, stripXAvg (fun q ↦ (stripDiv (w.ux 0) (w.uy 0) q : ℂ)) y = 0) ∧
    (∀ y, stripXAvg (fun q ↦ (stripCurl (w.ux 0) (w.uy 0) q : ℂ)) y = 0) ∧
    (∀ y, stripXAvg (fun q ↦ (w.ux 0 q : ℂ)) y = 0) ∧
    (∀ y, stripXAvg (fun q ↦ (w.uy 0 q : ℂ)) y = 0) :=
  let b := ion_wp_bundle p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
  ⟨fun y ↦ (b.2.2.2.2.2.2.2.1 y).1, fun y ↦ (b.2.2.2.2.2.2.2.1 y).2.1,
    fun y ↦ (b.2.2.2.2.2.2.2.1 y).2.2, fun y ↦ stripXAvg_synthMode1 _ 0 y,
    fun y ↦ stripXAvg_synthMode1 _ 0 y⟩

/-- Initial data of `ionWavepacket` lie in every `StripAnisoSobolev` and `StripSobolev` space. -/
theorem ionWavepacket_mem_sobolev (p : IonParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) :
    let w := ionWavepacket p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
    (∀ r s, MemStripAnisoSobolev r s (stripInitEtaC w.eta) ∧
      MemStripAnisoSobolev r s (stripInitDivC w.ux w.uy) ∧
      MemStripAnisoSobolev r s (stripInitOmegaC w.ux w.uy) ∧
      MemStripAnisoSobolev r s (stripInitSumC w.eta w.ux w.uy)) ∧
    (∀ s, MemStripSobolev s (stripInitEtaC w.eta) ∧
      MemStripSobolev s (stripInitDivC w.ux w.uy) ∧
      MemStripSobolev s (stripInitOmegaC w.ux w.uy) ∧
      MemStripSobolev s (stripInitSumC w.eta w.ux w.uy)) :=
  let b := ion_wp_bundle p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
  ⟨b.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Initial (`t = 0`, `k = 1`) Fourier evaluation for `ionWavepacket`. -/
theorem ionWavepacket_init_fourier (p : IonParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) (ξ : ℝ) :
    let w := ionWavepacket p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
    w.fourierLagEta 0 1 ξ = η₀ ξ ∧ w.fourierLagPsi 0 1 ξ = ψ₀ ξ ∧
      w.fourierLagOmega 0 1 ξ = ω₀ ξ := by
  have b := ion_wp_bundle p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
  have h1 := b.2.2.2.2.2.2.2.2.1 0 ξ
  have h0 := b.2.2.2.2.2.2.2.2.2.2.2.1 ξ
  dsimp only [ionWavepacket]
  simpa only [IonLinearizedSolution.fourierLagEta_apply,
    IonLinearizedSolution.fourierLagPsi_apply, IonLinearizedSolution.fourierLagOmega_apply] using
    ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.trans h0.2.2⟩

/-- Positive-time acoustic/irrotational vanishing witness for the linearized ion Euler–Poisson
system (`Q[u](t₀) = 0`, `η(t₀) = 0`, `P[u](t₀) ≠ 0`) with strictly positive Sobolev initial
norms. -/
theorem ionVanishingWavepacket (p : IonParams) :
    ∃ (s : IonLinearizedSolution p) (t₀ : ℝ), 0 < t₀ ∧
      (∀ y, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0) ∧
      (∀ y, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0) ∧
      (∀ y, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0) ∧
      (∀ r r' : ℝ, MemStripAnisoSobolev r r' (stripInitEtaC s.eta) ∧
        MemStripAnisoSobolev r r' (stripInitDivC s.ux s.uy) ∧
        MemStripAnisoSobolev r r' (stripInitOmegaC s.ux s.uy) ∧
        MemStripAnisoSobolev r r' (stripInitSumC s.eta s.ux s.uy)) ∧
      (∀ r' : ℝ, MemStripSobolev r' (stripInitEtaC s.eta) ∧
        MemStripSobolev r' (stripInitDivC s.ux s.uy) ∧
        MemStripSobolev r' (stripInitOmegaC s.ux s.uy) ∧
        MemStripSobolev r' (stripInitSumC s.eta s.ux s.uy)) ∧
      (∀ (r r' : ℝ) (hη : MemStripAnisoSobolev r r' (stripInitEtaC s.eta))
          (hψ : MemStripAnisoSobolev r r' (stripInitDivC s.ux s.uy))
          (hω : MemStripAnisoSobolev r r' (stripInitOmegaC s.ux s.uy))
          (hf : MemStripAnisoSobolev r r' (stripInitSumC s.eta s.ux s.uy)),
        0 < ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf‖) ∧
      (∀ (r' : ℝ) (hη : MemStripSobolev r' (stripInitEtaC s.eta))
          (hψ : MemStripSobolev r' (stripInitDivC s.ux s.uy))
          (hω : MemStripSobolev r' (stripInitOmegaC s.ux s.uy))
          (hf : MemStripSobolev r' (stripInitSumC s.eta s.ux s.uy)),
        0 < ‖StripSobolev.ofFun (stripInitEtaC s.eta) hη‖ ∧
        0 < ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ∧
        0 < ‖StripSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ ∧
        0 < ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf‖) ∧
      s.helmholtzQ t₀ = 0 ∧ s.etaLp t₀ = 0 ∧ s.helmholtzP t₀ ≠ 0 := by
  have hk1 : (1 : ℤ) ≠ 0 := by decide
  have hc_pos : 0 < p.T_pos / p.m_pos := div_pos p.hT_pos p.hm_pos
  obtain ⟨t₀, ht₀, hI⟩ := exists_small_time_ion_forcing_integral_bound p hk1 0
    (half_pos (Real.sqrt_pos.2 hc_pos))
  have hvan := symm_vanishing_init_construct (p.T_pos / p.m_pos) hc_pos
    (fun ξ t ↦ ionM p 1 ξ t) (fun ξ t ↦ ionP p 1 ξ t)
    (fun ξ ↦ continuous_ionM_wp p hk1 ξ) (fun ξ ↦ continuous_ionP_wp p hk1 ξ)
    (fun ξ t s ↦ ionPropagator p 1 ξ t s) (fun ξ t s ↦ ionPropagator_def p 1 ξ t s)
    t₀ hI (contDiff_two_ionPropagator_right p hk1 t₀)
    (contDiff_two_ionDuhamel p hk1 (aIn := 0) contDiff_const
      (contDiff_ofReal_wp' contDiff_two_stdFreqBump))
  rcases hvan with ⟨⟨hη_cd, hψ_cd, hω_cd⟩, ⟨hsη, hsψ, hsω⟩, hvan_t0, hne0⟩
  set f₀ : ℝ → ℂ := fun ξ ↦ (stdFreqBump ξ : ℂ)
  set B : ℝ → ℂ × ℂ := fun ξ ↦
    ∫ s in (0 : ℝ)..t₀, ionPropagator p 1 ξ t₀ s (f₀ ξ • ionForcingVec 1 ξ s)
  set a₀ : ℝ → ℂ × ℂ := fun ξ ↦ -(ionPropagator p 1 ξ 0 t₀ (B ξ))
  set η₀ : ℝ → ℂ := fun ξ ↦
    (Real.sqrt (p.T_pos / p.m_pos)⁻¹ : ℂ) * ((stripAlpha 0 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (a₀ ξ).1
  set ψ₀ : ℝ → ℂ := fun ξ ↦ ((stripAlpha 0 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (a₀ ξ).2
  set ω₀ : ℝ → ℂ := fun ξ ↦ f₀ ξ - η₀ ξ
  let w := ionWavepacket p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω
  have hzm := ionWavepacket_zero_x_mean p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω
  have hmem := ionWavepacket_mem_sobolev p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω
  have hinit := fun ξ ↦ ionWavepacket_init_fourier p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω ξ
  have hb := ion_wp_bundle p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω
  have hf_c1 : Continuous (fun ξ : ℝ ↦ stripFourier (stripInitEtaC w.eta) 1 ξ) := by
    simp_rw [w.stripFourier_stripInitEtaC]; exact w.continuous_fourierLagEta 0 1
  have hf_c2 : Continuous (fun ξ : ℝ ↦ stripFourier (stripInitDivC w.ux w.uy) 1 ξ) := by
    simp_rw [w.stripFourier_stripInitDivC]; exact w.continuous_fourierLagPsi 0 1
  have hf_c3 : Continuous (fun ξ : ℝ ↦ stripFourier (stripInitOmegaC w.ux w.uy) 1 ξ) := by
    simp_rw [w.stripFourier_stripInitOmegaC]; exact w.continuous_fourierLagOmega 0 1
  have hf_c4 : Continuous (fun ξ : ℝ ↦ stripFourier (stripInitSumC w.eta w.ux w.uy) 1 ξ) := by
    simp_rw [w.stripFourier_stripInitSumC]
    exact (w.continuous_fourierLagOmega 0 1).add (w.continuous_fourierLagEta 0 1)
  have hf_ne1 : stripFourier (stripInitEtaC w.eta) 1 0 ≠ 0 := by
    rw [w.stripFourier_stripInitEtaC, (hinit 0).1]; exact hne0.1
  have hf_ne2 : stripFourier (stripInitDivC w.ux w.uy) 1 0 ≠ 0 := by
    rw [w.stripFourier_stripInitDivC, (hinit 0).2.1]; exact hne0.2.1
  have hf_ne3 : stripFourier (stripInitOmegaC w.ux w.uy) 1 0 ≠ 0 := by
    rw [w.stripFourier_stripInitOmegaC, (hinit 0).2.2]; exact hne0.2.2.1
  have hf_ne4 : stripFourier (stripInitSumC w.eta w.ux w.uy) 1 0 ≠ 0 := by
    rw [w.stripFourier_stripInitSumC, (hinit 0).1, (hinit 0).2.2, add_comm]; exact hne0.2.2.2
  have hi1 := integrable_stripInitEtaC w.eta_smooth w.eta_env
  have hi2 := integrable_stripInitDivC w.ux_smooth w.uy_smooth w.ux_env w.uy_env
  have hi3 := integrable_stripInitOmegaC w.ux_smooth w.uy_smooth w.ux_env w.uy_env
  have hi4 := integrable_stripInitSumC w.eta_smooth w.ux_smooth w.uy_smooth
    w.eta_env w.ux_env w.uy_env
  have hfn := w.helmholtz_normSq_formulas t₀
  have hvw := vanishing_helmholtz_witness hvan_t0 ⟨hfn.2.2.1, hfn.2.2.2.2.2.1, hfn.2.2.2.2.2.2⟩
    (fun ξ ↦ by
      dsimp only [w, ionWavepacket]
      simpa only [IonLinearizedSolution.fourierLagEta_apply,
        IonLinearizedSolution.fourierLagPsi_apply, IonLinearizedSolution.fourierLagOmega_apply]
        using hb.2.2.2.2.2.2.2.2.1 t₀ ξ)
    (fun ξ ↦ by
      dsimp only [w, ionWavepacket]
      simpa only [IonLinearizedSolution.fourierLagEta_apply,
        IonLinearizedSolution.fourierLagPsi_apply, IonLinearizedSolution.fourierLagOmega_apply]
        using hb.2.2.2.2.2.2.2.2.2.2.1 t₀ ξ)
    (fun {k} hk1' hk2' ξ ↦ by
      dsimp only [w, ionWavepacket]
      simpa only [IonLinearizedSolution.fourierLagEta_apply,
        IonLinearizedSolution.fourierLagPsi_apply, IonLinearizedSolution.fourierLagOmega_apply]
        using hb.2.2.2.2.2.2.2.2.2.1 t₀ hk1' hk2' ξ)
  refine ⟨w, t₀, ht₀, hzm.1, hzm.2.1, hzm.2.2.1, hmem.1, hmem.2,
    fun r r' hη' hψ' hω' hf' ↦
      ⟨pos_norm_ofFun_aniso_of_fourier_one_ne_zero r r' hi1 hη' hf_c1 hf_ne1,
       pos_norm_ofFun_aniso_of_fourier_one_ne_zero r r' hi2 hψ' hf_c2 hf_ne2,
       pos_norm_ofFun_aniso_of_fourier_one_ne_zero r r' hi3 hω' hf_c3 hf_ne3,
       pos_norm_ofFun_aniso_of_fourier_one_ne_zero r r' hi4 hf' hf_c4 hf_ne4⟩,
    fun r' hη' hψ' hω' hf' ↦
      ⟨pos_norm_ofFun_iso_of_fourier_one_ne_zero r' hi1 hη' hf_c1 hf_ne1,
       pos_norm_ofFun_iso_of_fourier_one_ne_zero r' hi2 hψ' hf_c2 hf_ne2,
       pos_norm_ofFun_iso_of_fourier_one_ne_zero r' hi3 hω' hf_c3 hf_ne3,
       pos_norm_ofFun_iso_of_fourier_one_ne_zero r' hi4 hf' hf_c4 hf_ne4⟩,
    hvw⟩

end IonWavepackets

/-! ### Electron Wavepacket Solutions and Positive-Time Vanishing -/

section ElectronWavepackets

private def electronPhiCoeff (p : ElectronParams) (r : ℝ × ℝ) : ℝ :=
  -(4 * Real.pi * p.e / stripAlpha r.1 1 r.2)

private lemma contDiff_two_electronPhiCoeff (p : ElectronParams) :
    ContDiff ℝ 2 (electronPhiCoeff p) :=
  (contDiff_const.div (contDiff_stripAlpha_prod 1)
    fun r ↦ (stripAlpha_pos r.1 (by decide : (1 : ℤ) ≠ 0) r.2).ne').neg

private lemma continuous_electronM_wp (p : ElectronParams) {k : ℤ} (_hk : k ≠ 0) (ξ : ℝ) :
    Continuous (electronM p k ξ) := by
  have heq : electronM p k ξ = fun t ↦ Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) :=
    funext fun t ↦ electronM_apply p k ξ t
  rw [heq]; exact continuous_const.mul (continuous_stripAlpha k ξ).sqrt

private lemma continuous_electronP_wp (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) :
    Continuous (electronP p k ξ) := by
  have heq : electronP p k ξ = fun t ↦
      (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ)) +
        (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) /
          (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) +
        Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) :=
    funext fun t ↦ electronP_apply p k ξ t
  rw [heq]
  have hα := continuous_stripAlpha k ξ
  have hsq : Continuous (fun t ↦ Real.sqrt (stripAlpha t k ξ)) := hα.sqrt
  have h1 : Continuous (fun t ↦ (4 * Real.pi * p.e ^ 2) /
      (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ))) :=
    continuous_const.div (continuous_const.mul hsq) fun t ↦
      mul_ne_zero (Real.sqrt_pos.2 p.hm_neg).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne'
  have h2 : Continuous (fun t ↦ (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) /
      (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) :=
    continuous_const.div (hα.mul hsq) fun t ↦
      mul_ne_zero (stripAlpha_pos t hk ξ).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne'
  exact (h1.add h2).add (continuous_const.mul hsq)

private lemma electronPropagator_eq_ionH (p : ElectronParams) (k : ℤ) (ξ t s : ℝ) :
    electronPropagator p k ξ t s =
      symmPropagator (ionH k ξ) (electronM p k ξ) (electronP p k ξ) t s := by
  rw [electronPropagator_def, show electronH k ξ = ionH k ξ from funext (electronH_def k ξ)]

private lemma electron_wp_hp_eq (p : ElectronParams) (ξ τ : ℝ) (v : ℂ × ℂ) :
    (electronP p 1 ξ τ : ℂ) * v.1 =
      ((stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) *
        ((2 / stripAlpha τ 1 ξ + (1 / p.m_neg) * stripAlpha τ 1 ξ : ℝ) *
            ((Real.sqrt (1 / p.m_neg)⁻¹ : ℂ) *
              ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * v.1) +
          ((-(p.e / p.m_neg)) * stripAlpha τ 1 ξ : ℝ) *
            ((electronPhiCoeff p (τ, ξ) : ℂ) *
              ((Real.sqrt (1 / p.m_neg)⁻¹ : ℂ) *
                ((stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * v.1))) := by
  have hk1 : (1 : ℤ) ≠ 0 := by decide
  have hc_pos : 0 < 1 / p.m_neg := one_div_pos.2 p.hm_neg
  have hα := stripAlpha_pos τ hk1 ξ
  have hsq_id : Real.sqrt (1 / p.m_neg) * Real.sqrt (1 / p.m_neg)⁻¹ = 1 := by
    rw [← Real.sqrt_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', Real.sqrt_one]
  have hsq_m : Real.sqrt p.m_neg = Real.sqrt (1 / p.m_neg)⁻¹ := by rw [one_div, inv_inv]
  have hsq_t : Real.sqrt (1 / p.m_neg) = (1 / p.m_neg) * Real.sqrt (1 / p.m_neg)⁻¹ := by
    have hs1 : Real.sqrt (1 / p.m_neg) * Real.sqrt (1 / p.m_neg) = 1 / p.m_neg :=
      Real.mul_self_sqrt hc_pos.le
    calc Real.sqrt (1 / p.m_neg)
        = Real.sqrt (1 / p.m_neg) * (Real.sqrt (1 / p.m_neg) * Real.sqrt (1 / p.m_neg)⁻¹) := by
            rw [hsq_id, mul_one]
      _ = (Real.sqrt (1 / p.m_neg) * Real.sqrt (1 / p.m_neg)) * Real.sqrt (1 / p.m_neg)⁻¹ := by
            ring
      _ = (1 / p.m_neg) * Real.sqrt (1 / p.m_neg)⁻¹ := by rw [hs1]
  have hs : Real.sqrt (1 / p.m_neg)⁻¹ = Real.sqrt p.m_neg := by rw [one_div, inv_inv]
  have hsq_inv : (Real.sqrt p.m_neg)⁻¹ = p.m_neg⁻¹ * Real.sqrt p.m_neg := by
    have hsq_pos : 0 < Real.sqrt p.m_neg := Real.sqrt_pos.2 p.hm_neg
    field_simp [hsq_pos.ne', p.hm_neg.ne']
    rw [Real.sq_sqrt p.hm_neg.le]
  have h_div : 4 * Real.pi * p.e ^ 2 / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha τ 1 ξ)) =
      4 * Real.pi * p.e ^ 2 * ((p.m_neg)⁻¹ * Real.sqrt (1 / p.m_neg)⁻¹) *
        (Real.sqrt (stripAlpha τ 1 ξ))⁻¹ := by
    rw [hs, div_eq_mul_inv, mul_inv, hsq_inv]; ring
  have hr_eq : electronP p 1 ξ τ =
      stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) *
        ((2 / stripAlpha τ 1 ξ + 1 / p.m_neg * stripAlpha τ 1 ξ) *
            (Real.sqrt (1 / p.m_neg)⁻¹ * stripAlpha τ 1 ξ ^ (1 / 4 : ℝ)) +
          ((-(p.e / p.m_neg)) * stripAlpha τ 1 ξ) *
            (electronPhiCoeff p (τ, ξ) *
              (Real.sqrt (1 / p.m_neg)⁻¹ * stripAlpha τ 1 ξ ^ (1 / 4 : ℝ)))) := by
    rw [electronP_apply, electronPhiCoeff, Int.cast_one, one_pow, mul_one]
    calc (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha τ 1 ξ)) +
          (2 * Real.sqrt p.m_neg) /
            (stripAlpha τ 1 ξ * Real.sqrt (stripAlpha τ 1 ξ)) +
          Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha τ 1 ξ)
        = (4 * Real.pi * p.e ^ 2 * ((p.m_neg)⁻¹ * Real.sqrt (1 / p.m_neg)⁻¹)) *
            (stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) * stripAlpha τ 1 ξ ^ (1 / 4 : ℝ)) +
          Real.sqrt (1 / p.m_neg)⁻¹ *
            (2 * (stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) *
              (stripAlpha τ 1 ξ ^ (1 / 4 : ℝ) / stripAlpha τ 1 ξ))) +
          ((1 / p.m_neg) * Real.sqrt (1 / p.m_neg)⁻¹) *
            (stripAlpha τ 1 ξ ^ (-(3 / 4 : ℝ)) *
              (stripAlpha τ 1 ξ * stripAlpha τ 1 ξ ^ (1 / 4 : ℝ))) := by
            rw [h_div, rpow_neg_three_fourths_mul_quarter hα,
              rpow_neg_three_fourths_mul_quarter_div hα,
              rpow_neg_three_fourths_mul_mul_quarter hα, ← hsq_t, ← hsq_m]
            simp only [div_eq_mul_inv]; ring
      _ = _ := by field_simp [hα.ne', p.hm_neg.ne']; ring
  have hcC := congrArg (fun r : ℝ ↦ (r : ℂ) * v.1) hr_eq
  push_cast at hcC ⊢
  linear_combination hcC

private lemma electron_wp_bundle (p : ElectronParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) :
    Mode1BundleProp (1 / p.m_neg) (1 / p.m_neg) (-(p.e / p.m_neg))
      (fun ξ t s ↦ electronPropagator p 1 ξ t s) (electronPhiCoeff p) η₀ ψ₀ ω₀ :=
  mode1_wavepacket_bundle (1 / p.m_neg) (1 / p.m_neg) (-(p.e / p.m_neg))
    (one_div_pos.2 p.hm_neg) (fun ξ t ↦ electronM p 1 ξ t) (fun ξ t ↦ electronP p 1 ξ t)
    (fun ξ ↦ continuous_electronM_wp p (by decide) ξ)
    (fun ξ ↦ continuous_electronP_wp p (by decide) ξ)
    (fun ξ t ↦ electronM_apply p 1 ξ t) (electronPhiCoeff p) (contDiff_two_electronPhiCoeff p)
    (electron_wp_hp_eq p) (fun ξ t s ↦ electronPropagator p 1 ξ t s)
    (fun ξ t s ↦ electronPropagator_eq_ionH p 1 ξ t s) η₀ ψ₀ ω₀ hη hψ hω
    hsupp_η hsupp_ψ hsupp_ω fun ha hf ↦ by
      simpa only [electronForcingVec_def] using
        contDiff_two_electronDuhamel p (k := 1) (by decide) ha hf

/-- Smooth mode-`±1` linearized electron Euler–Poisson wavepacket solution synthesized from $C^2$
compactly-supported initial Fourier profiles `(η₀, ψ₀, ω₀)` vanishing for `2 ≤ |ξ|`. -/
def electronWavepacket (p : ElectronParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) : ElectronLinearizedSolution p :=
  let b := electron_wp_bundle p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
  let prop := fun ξ t s ↦ electronPropagator p 1 ξ t s
  let c := 1 / p.m_neg
  { eta := synthMode1 (mode1Gη prop c η₀ ψ₀ ω₀)
    ux := synthMode1 (mode1Gux prop c η₀ ψ₀ ω₀)
    uy := synthMode1 (mode1Guy prop c η₀ ψ₀ ω₀)
    phi := synthMode1 (mode1Gφ prop c (electronPhiCoeff p) η₀ ψ₀ ω₀)
    eta_smooth := b.1.1
    ux_smooth := b.1.2.1
    uy_smooth := b.1.2.2.1
    phi_smooth := b.1.2.2.2
    eta_env := b.2.1.1
    ux_env := b.2.1.2.1
    uy_env := b.2.1.2.2.1
    phi_env := b.2.1.2.2.2
    eq_eta := b.2.2.1
    eq_ux := fun t q ↦ by
      have h := b.2.2.2.1 t q
      simpa only [neg_neg] using h
    eq_uy := fun t q ↦ by
      have h := b.2.2.2.2.1 t q
      simpa only [neg_neg] using h
    eq_phi := fun t q ↦ by
      have hprof := buildMode1WavepacketProfiles c c (-(p.e / p.m_neg))
        (one_div_pos.2 p.hm_neg) (fun ξ t ↦ electronM p 1 ξ t) (fun ξ t ↦ electronP p 1 ξ t)
        (fun ξ ↦ continuous_electronM_wp p (by decide) ξ)
        (fun ξ ↦ continuous_electronP_wp p (by decide) ξ)
        (fun ξ t ↦ electronM_apply p 1 ξ t) (electronPhiCoeff p)
        (contDiff_two_electronPhiCoeff p) (electron_wp_hp_eq p) prop
        (fun ξ t s ↦ electronPropagator_eq_ionH p 1 ξ t s) η₀ ψ₀ ω₀ hη hψ hω
        hsupp_η hsupp_ψ hsupp_ω fun ha hf ↦ by
          simpa only [electronForcingVec_def] using
            contDiff_two_electronDuhamel p (k := 1) (by decide) ha hf
      have hGη_c : Continuous (mode1Gη prop c η₀ ψ₀ ω₀) := hprof.1.1.continuous
      have hGφ_cd : ContDiff ℝ 2 (mode1Gφ prop c (electronPhiCoeff p) η₀ ψ₀ ω₀) :=
        hprof.1.2.2.2.1
      have hlin := wp_eq_phi_linear hGη_c hGφ_cd 0 (4 * Real.pi * p.e)
        (fun r ↦ by
          have hα : (stripAlpha r.1 1 r.2 : ℂ) ≠ 0 := by
            exact_mod_cast (stripAlpha_pos r.1 (by decide : (1 : ℤ) ≠ 0) r.2).ne'
          dsimp only [mode1Gφ, electronPhiCoeff]
          push_cast; field_simp [hα]; ring) t q
      rw [hlin, zero_mul, zero_add] }

/-- Vanishing initial `x`-averages for `electronWavepacket`. -/
theorem electronWavepacket_zero_x_mean (p : ElectronParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) :
    let w := electronWavepacket p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
    (∀ y, stripXAvg (fun q ↦ (w.eta 0 q : ℂ)) y = 0) ∧
    (∀ y, stripXAvg (fun q ↦ (stripDiv (w.ux 0) (w.uy 0) q : ℂ)) y = 0) ∧
    (∀ y, stripXAvg (fun q ↦ (stripCurl (w.ux 0) (w.uy 0) q : ℂ)) y = 0) ∧
    (∀ y, stripXAvg (fun q ↦ (w.ux 0 q : ℂ)) y = 0) ∧
    (∀ y, stripXAvg (fun q ↦ (w.uy 0 q : ℂ)) y = 0) :=
  let b := electron_wp_bundle p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
  ⟨fun y ↦ (b.2.2.2.2.2.2.2.1 y).1, fun y ↦ (b.2.2.2.2.2.2.2.1 y).2.1,
    fun y ↦ (b.2.2.2.2.2.2.2.1 y).2.2, fun y ↦ stripXAvg_synthMode1 _ 0 y,
    fun y ↦ stripXAvg_synthMode1 _ 0 y⟩

/-- Initial data of `electronWavepacket` lie in every `StripAnisoSobolev` and `StripSobolev`
space. -/
theorem electronWavepacket_mem_sobolev (p : ElectronParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) :
    let w := electronWavepacket p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
    (∀ r s, MemStripAnisoSobolev r s (stripInitEtaC w.eta) ∧
      MemStripAnisoSobolev r s (stripInitDivC w.ux w.uy) ∧
      MemStripAnisoSobolev r s (stripInitOmegaC w.ux w.uy) ∧
      MemStripAnisoSobolev r s (stripInitSumC w.eta w.ux w.uy)) ∧
    (∀ s, MemStripSobolev s (stripInitEtaC w.eta) ∧
      MemStripSobolev s (stripInitDivC w.ux w.uy) ∧
      MemStripSobolev s (stripInitOmegaC w.ux w.uy) ∧
      MemStripSobolev s (stripInitSumC w.eta w.ux w.uy)) :=
  let b := electron_wp_bundle p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
  ⟨b.2.2.2.2.2.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Initial (`t = 0`, `k = 1`) Fourier evaluation for `electronWavepacket`. -/
theorem electronWavepacket_init_fourier (p : ElectronParams) (η₀ ψ₀ ω₀ : ℝ → ℂ)
    (hη : ContDiff ℝ 2 η₀) (hψ : ContDiff ℝ 2 ψ₀) (hω : ContDiff ℝ 2 ω₀)
    (hsupp_η : ∀ ξ, 2 ≤ |ξ| → η₀ ξ = 0) (hsupp_ψ : ∀ ξ, 2 ≤ |ξ| → ψ₀ ξ = 0)
    (hsupp_ω : ∀ ξ, 2 ≤ |ξ| → ω₀ ξ = 0) (ξ : ℝ) :
    let w := electronWavepacket p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
    w.fourierLagEta 0 1 ξ = η₀ ξ ∧ w.fourierLagPsi 0 1 ξ = ψ₀ ξ ∧
      w.fourierLagOmega 0 1 ξ = ω₀ ξ := by
  have b := electron_wp_bundle p η₀ ψ₀ ω₀ hη hψ hω hsupp_η hsupp_ψ hsupp_ω
  have h1 := b.2.2.2.2.2.2.2.2.1 0 ξ
  have h0 := b.2.2.2.2.2.2.2.2.2.2.2.1 ξ
  dsimp only [electronWavepacket]
  simpa only [ElectronLinearizedSolution.fourierLagEta_apply,
    ElectronLinearizedSolution.fourierLagPsi_apply,
    ElectronLinearizedSolution.fourierLagOmega_apply] using
    ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.trans h0.2.2⟩

/-- Positive-time acoustic/irrotational vanishing witness for the linearized electron
Euler–Poisson system (`Q[u](t₀) = 0`, `η(t₀) = 0`, `P[u](t₀) ≠ 0`) with positive initial norms. -/
theorem electronVanishingWavepacket (p : ElectronParams) :
    ∃ (s : ElectronLinearizedSolution p) (t₀ : ℝ), 0 < t₀ ∧
      (∀ y, stripXAvg (fun q ↦ (s.eta 0 q : ℂ)) y = 0) ∧
      (∀ y, stripXAvg (fun q ↦ (stripDiv (s.ux 0) (s.uy 0) q : ℂ)) y = 0) ∧
      (∀ y, stripXAvg (fun q ↦ (stripCurl (s.ux 0) (s.uy 0) q : ℂ)) y = 0) ∧
      (∀ r r' : ℝ, MemStripAnisoSobolev r r' (stripInitEtaC s.eta) ∧
        MemStripAnisoSobolev r r' (stripInitDivC s.ux s.uy) ∧
        MemStripAnisoSobolev r r' (stripInitOmegaC s.ux s.uy) ∧
        MemStripAnisoSobolev r r' (stripInitSumC s.eta s.ux s.uy)) ∧
      (∀ r' : ℝ, MemStripSobolev r' (stripInitEtaC s.eta) ∧
        MemStripSobolev r' (stripInitDivC s.ux s.uy) ∧
        MemStripSobolev r' (stripInitOmegaC s.ux s.uy) ∧
        MemStripSobolev r' (stripInitSumC s.eta s.ux s.uy)) ∧
      (∀ (r r' : ℝ) (hη : MemStripAnisoSobolev r r' (stripInitEtaC s.eta))
          (hψ : MemStripAnisoSobolev r r' (stripInitDivC s.ux s.uy))
          (hω : MemStripAnisoSobolev r r' (stripInitOmegaC s.ux s.uy))
          (hf : MemStripAnisoSobolev r r' (stripInitSumC s.eta s.ux s.uy)),
        0 < ‖StripAnisoSobolev.ofFun (stripInitEtaC s.eta) hη‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ ∧
        0 < ‖StripAnisoSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf‖) ∧
      (∀ (r' : ℝ) (hη : MemStripSobolev r' (stripInitEtaC s.eta))
          (hψ : MemStripSobolev r' (stripInitDivC s.ux s.uy))
          (hω : MemStripSobolev r' (stripInitOmegaC s.ux s.uy))
          (hf : MemStripSobolev r' (stripInitSumC s.eta s.ux s.uy)),
        0 < ‖StripSobolev.ofFun (stripInitEtaC s.eta) hη‖ ∧
        0 < ‖StripSobolev.ofFun (stripInitDivC s.ux s.uy) hψ‖ ∧
        0 < ‖StripSobolev.ofFun (stripInitOmegaC s.ux s.uy) hω‖ ∧
        0 < ‖StripSobolev.ofFun (stripInitSumC s.eta s.ux s.uy) hf‖) ∧
      s.helmholtzQ t₀ = 0 ∧ s.etaLp t₀ = 0 ∧ s.helmholtzP t₀ ≠ 0 := by
  have hk1 : (1 : ℤ) ≠ 0 := by decide
  have hc_pos : 0 < 1 / p.m_neg := one_div_pos.2 p.hm_neg
  obtain ⟨t₀, ht₀, hI⟩ := exists_small_time_electron_forcing_integral_bound p hk1 0
    (half_pos (Real.sqrt_pos.2 hc_pos))
  have hI' : let I := ∫ s in (0 : ℝ)..t₀, electronPropagator p 1 0 0 s (ionForcingVec 1 0 s)
      0 < -I.1.re ∧ |I.1.re| < Real.sqrt (1 / p.m_neg) / 2 ∧ I.2.re < 0 := by
    simpa only [← electronForcingVec_def] using hI
  have hDuh_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      electronPropagator p 1 q.2 q.1 0 0 +
        ∫ s in (0 : ℝ)..q.1,
          electronPropagator p 1 q.2 q.1 s ((stdFreqBump q.2 : ℂ) • ionForcingVec 1 q.2 s)) := by
    have hDuh0 := contDiff_two_electronDuhamel p hk1 (aIn := fun _ : ℝ ↦ (0 : ℂ × ℂ))
      contDiff_const (contDiff_ofReal_wp' contDiff_two_stdFreqBump)
    simpa only [electronForcingVec_def] using hDuh0
  have hvan := symm_vanishing_init_construct (1 / p.m_neg) hc_pos
    (fun ξ t ↦ electronM p 1 ξ t) (fun ξ t ↦ electronP p 1 ξ t)
    (fun ξ ↦ continuous_electronM_wp p hk1 ξ) (fun ξ ↦ continuous_electronP_wp p hk1 ξ)
    (fun ξ t s ↦ electronPropagator p 1 ξ t s)
    (fun ξ t s ↦ electronPropagator_eq_ionH p 1 ξ t s)
    t₀ hI' (contDiff_two_electronPropagator_right p hk1 t₀) hDuh_cd
  rcases hvan with ⟨⟨hη_cd, hψ_cd, hω_cd⟩, ⟨hsη, hsψ, hsω⟩, hvan_t0, hne0⟩
  set f₀ : ℝ → ℂ := fun ξ ↦ (stdFreqBump ξ : ℂ)
  set B : ℝ → ℂ × ℂ := fun ξ ↦
    ∫ s in (0 : ℝ)..t₀, electronPropagator p 1 ξ t₀ s (f₀ ξ • ionForcingVec 1 ξ s)
  set a₀ : ℝ → ℂ × ℂ := fun ξ ↦ -(electronPropagator p 1 ξ 0 t₀ (B ξ))
  set η₀ : ℝ → ℂ := fun ξ ↦
    (Real.sqrt (1 / p.m_neg)⁻¹ : ℂ) * ((stripAlpha 0 1 ξ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (a₀ ξ).1
  set ψ₀ : ℝ → ℂ := fun ξ ↦ ((stripAlpha 0 1 ξ ^ (3 / 4 : ℝ) : ℝ) : ℂ) * (a₀ ξ).2
  set ω₀ : ℝ → ℂ := fun ξ ↦ f₀ ξ - η₀ ξ
  let w := electronWavepacket p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω
  have hzm := electronWavepacket_zero_x_mean p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω
  have hmem := electronWavepacket_mem_sobolev p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω
  have hinit := fun ξ ↦
    electronWavepacket_init_fourier p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω ξ
  have hb := electron_wp_bundle p η₀ ψ₀ ω₀ hη_cd hψ_cd hω_cd hsη hsψ hsω
  have hf_c1 : Continuous (fun ξ : ℝ ↦ stripFourier (stripInitEtaC w.eta) 1 ξ) := by
    simp_rw [w.stripFourier_stripInitEtaC]; exact w.continuous_fourierLagEta 0 1
  have hf_c2 : Continuous (fun ξ : ℝ ↦ stripFourier (stripInitDivC w.ux w.uy) 1 ξ) := by
    simp_rw [w.stripFourier_stripInitDivC]; exact w.continuous_fourierLagPsi 0 1
  have hf_c3 : Continuous (fun ξ : ℝ ↦ stripFourier (stripInitOmegaC w.ux w.uy) 1 ξ) := by
    simp_rw [w.stripFourier_stripInitOmegaC]; exact w.continuous_fourierLagOmega 0 1
  have hf_c4 : Continuous (fun ξ : ℝ ↦ stripFourier (stripInitSumC w.eta w.ux w.uy) 1 ξ) := by
    simp_rw [w.stripFourier_stripInitSumC]
    exact (w.continuous_fourierLagOmega 0 1).add (w.continuous_fourierLagEta 0 1)
  have hf_ne1 : stripFourier (stripInitEtaC w.eta) 1 0 ≠ 0 := by
    rw [w.stripFourier_stripInitEtaC, (hinit 0).1]; exact hne0.1
  have hf_ne2 : stripFourier (stripInitDivC w.ux w.uy) 1 0 ≠ 0 := by
    rw [w.stripFourier_stripInitDivC, (hinit 0).2.1]; exact hne0.2.1
  have hf_ne3 : stripFourier (stripInitOmegaC w.ux w.uy) 1 0 ≠ 0 := by
    rw [w.stripFourier_stripInitOmegaC, (hinit 0).2.2]; exact hne0.2.2.1
  have hf_ne4 : stripFourier (stripInitSumC w.eta w.ux w.uy) 1 0 ≠ 0 := by
    rw [w.stripFourier_stripInitSumC, (hinit 0).1, (hinit 0).2.2, add_comm]; exact hne0.2.2.2
  have hi1 := integrable_stripInitEtaC w.eta_smooth w.eta_env
  have hi2 := integrable_stripInitDivC w.ux_smooth w.uy_smooth w.ux_env w.uy_env
  have hi3 := integrable_stripInitOmegaC w.ux_smooth w.uy_smooth w.ux_env w.uy_env
  have hi4 := integrable_stripInitSumC w.eta_smooth w.ux_smooth w.uy_smooth
    w.eta_env w.ux_env w.uy_env
  have hfn := w.helmholtz_normSq_formulas t₀
  have hvw := vanishing_helmholtz_witness hvan_t0 ⟨hfn.2.2.1, hfn.2.2.2.2.2.1, hfn.2.2.2.2.2.2⟩
    (fun ξ ↦ by
      dsimp only [w, electronWavepacket]
      simpa only [ElectronLinearizedSolution.fourierLagEta_apply,
        ElectronLinearizedSolution.fourierLagPsi_apply,
        ElectronLinearizedSolution.fourierLagOmega_apply]
        using hb.2.2.2.2.2.2.2.2.1 t₀ ξ)
    (fun ξ ↦ by
      dsimp only [w, electronWavepacket]
      simpa only [ElectronLinearizedSolution.fourierLagEta_apply,
        ElectronLinearizedSolution.fourierLagPsi_apply,
        ElectronLinearizedSolution.fourierLagOmega_apply]
        using hb.2.2.2.2.2.2.2.2.2.2.1 t₀ ξ)
    (fun {k} hk1' hk2' ξ ↦ by
      dsimp only [w, electronWavepacket]
      simpa only [ElectronLinearizedSolution.fourierLagEta_apply,
        ElectronLinearizedSolution.fourierLagPsi_apply,
        ElectronLinearizedSolution.fourierLagOmega_apply]
        using hb.2.2.2.2.2.2.2.2.2.1 t₀ hk1' hk2' ξ)
  refine ⟨w, t₀, ht₀, hzm.1, hzm.2.1, hzm.2.2.1, hmem.1, hmem.2,
    fun r r' hη' hψ' hω' hf' ↦
      ⟨pos_norm_ofFun_aniso_of_fourier_one_ne_zero r r' hi1 hη' hf_c1 hf_ne1,
       pos_norm_ofFun_aniso_of_fourier_one_ne_zero r r' hi2 hψ' hf_c2 hf_ne2,
       pos_norm_ofFun_aniso_of_fourier_one_ne_zero r r' hi3 hω' hf_c3 hf_ne3,
       pos_norm_ofFun_aniso_of_fourier_one_ne_zero r r' hi4 hf' hf_c4 hf_ne4⟩,
    fun r' hη' hψ' hω' hf' ↦
      ⟨pos_norm_ofFun_iso_of_fourier_one_ne_zero r' hi1 hη' hf_c1 hf_ne1,
       pos_norm_ofFun_iso_of_fourier_one_ne_zero r' hi2 hψ' hf_c2 hf_ne2,
       pos_norm_ofFun_iso_of_fourier_one_ne_zero r' hi3 hω' hf_c3 hf_ne3,
       pos_norm_ofFun_iso_of_fourier_one_ne_zero r' hi4 hf' hf_c4 hf_ne4⟩,
    hvw⟩

end ElectronWavepackets

end Papers.arxiv_2401_17102

end
