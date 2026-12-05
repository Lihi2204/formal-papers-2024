module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sepideh Javadi, Sajad Faramarzi, Farshad
   Zeinali, Hosein Zarini, Mohammad Robat Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck,
   George K. Karagiannidis, "SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting
   Multiple Access", arXiv:2402.16629 (v1), https://arxiv.org/abs/2402.16629v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Signal, Optical Channel, and Joint Dimming Models for Multi-LED OWC

This module formalizes the physical-layer system model (Sections II-A, II-B, and II-C) of
Sepideh Javadi, Sajad Faramarzi, Farshad Zeinali, Hosein Zarini, Mohammad Robat Mili,
Panagiotis D. Diamantoulakis, Eduard Jorswieck, and George K. Karagiannidis, *"SLIPT in Joint
Dimming Multi-LED OWC Systems with Rate Splitting Multiple Access"* (`arXiv:2402.16629v1`).

## Main declarations

### Signal Model (Section II-A)
- `rsmaTransmitSignal`: superimposed RSMA transmit current vector across `N` LEDs from a common
  stream, `K` private streams, linear precoders, and uniform DC bias.
- `dynamicRangeMargin`: clipping margin `min (iDC - iLow) (iHigh - iDC)`.
- `SatisfiesDynamicRange`: per-LED `L¹` beamforming amplitude constraint preventing clipping.
- `rsmaTransmitSignal_mem_Icc`: bounded message amplitudes and dynamic-range satisfaction keep
  every LED transmit current inside `[iLow, iHigh]`.

### Channel Model (Section II-B)
- `lambertianOrder`: Lambertian emission order `m = -log 2 / log (cos phiHalf)`.
- `concentratorGain`: optical concentrator gain inside the receiver field of view.
- `losChannelGain`: line-of-sight optical channel DC gain between an LED and a single-PD user.
- `linkDistance`: Euclidean distance between 3D LED and user positions.

### Joint Dimming Control (Section II-C)
- `ledSelectionMatrix`: diagonal binary LED selection matrix `A = diag(a)`.
- `activeLedCount`: number of active LEDs `∑ n, a n`.
- `jdActiveLedTarget`: rounded target number of active LEDs `⌊eta * N + 1 / 2⌋`.
- `jdReferenceBias`: midpoint DC bias `(iLow + iHigh) / 2` at full illumination.
- `jdBiasCurrent`: joint-dimming uniform DC bias current `iDC`.
- `jdBiasCurrent_dimming_eq`, `jdBiasCurrent_mem_Icc`, `dynamicRangeMargin_jdBiasCurrent_pos`:
  verification that `jdBiasCurrent` achieves the target dimming level `eta`, stays within
  `[iLow, iHigh]`, and preserves a strictly positive dynamic range margin.

## Source correspondence

- Section II-A (`Signal Model`, Eqs. 1–2): `rsmaTransmitSignal`, `dynamicRangeMargin`,
  `SatisfiesDynamicRange`, `rsmaTransmitSignal_sub_iDC_abs_le`, `rsmaTransmitSignal_mem_Icc`,
  `satisfiesDynamicRange_zero`.
- Section II-B (`Channel Model`, Eqs. 3–4): `lambertianOrder`, `concentratorGain`,
  `losChannelGain`, `linkDistance`, and their positivity, nonnegativity, and boundary lemmas.
- Section II-C (`JD Control`, Eqs. 5–7): `ledSelectionMatrix`, `activeLedCount`,
  `jdActiveLedTarget`, `jdReferenceBias`, `jdBiasCurrent`, and their dimming and feasibility
  theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_16629

/-! ### Section II-A: Signal Model -/

/-- Superimposed RSMA transmit current vector across `N` LEDs for one common stream `sCommon`,
`K` private streams `sPrivate`, common precoder `wCommon`, private precoders `wPrivate`, and
uniform DC bias `iDC`. -/
def rsmaTransmitSignal {N K : ℕ} (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (sCommon : ℝ) (sPrivate : Fin K → ℝ)
    (iDC : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm
    fun n ↦ wCommon n * sCommon + ∑ k : Fin K, wPrivate k n * sPrivate k + iDC

/-- Definitional unfolding of `rsmaTransmitSignal`. -/
theorem rsmaTransmitSignal_def {N K : ℕ} (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (sCommon : ℝ) (sPrivate : Fin K → ℝ)
    (iDC : ℝ) :
    rsmaTransmitSignal wCommon wPrivate sCommon sPrivate iDC =
      (WithLp.equiv 2 (Fin N → ℝ)).symm
        fun n ↦ wCommon n * sCommon + ∑ k : Fin K, wPrivate k n * sPrivate k + iDC :=
  rfl

/-- Coordinatewise evaluation of `rsmaTransmitSignal` at LED index `n`. -/
@[simp, grind =]
theorem rsmaTransmitSignal_apply {N K : ℕ} (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (sCommon : ℝ) (sPrivate : Fin K → ℝ)
    (iDC : ℝ) (n : Fin N) :
    rsmaTransmitSignal wCommon wPrivate sCommon sPrivate iDC n =
      wCommon n * sCommon + ∑ k : Fin K, wPrivate k n * sPrivate k + iDC :=
  rfl

/-- Dynamic-range clipping margin `min (iDC - iLow) (iHigh - iDC)` for uniform DC bias `iDC` and
permissible LED current bounds `[iLow, iHigh]`. -/
def dynamicRangeMargin (iDC iLow iHigh : ℝ) : ℝ := min (iDC - iLow) (iHigh - iDC)

/-- Definitional unfolding of `dynamicRangeMargin`. -/
theorem dynamicRangeMargin_def (iDC iLow iHigh : ℝ) :
    dynamicRangeMargin iDC iLow iHigh = min (iDC - iLow) (iHigh - iDC) :=
  rfl

/-- The dynamic-range margin is nonnegative if and only if `iLow ≤ iDC` and `iDC ≤ iHigh`. -/
theorem dynamicRangeMargin_nonneg_iff (iDC iLow iHigh : ℝ) :
    0 ≤ dynamicRangeMargin iDC iLow iHigh ↔ iLow ≤ iDC ∧ iDC ≤ iHigh := by
  rw [dynamicRangeMargin_def, le_min_iff, sub_nonneg, sub_nonneg]

/-- Per-LED dynamic-range constraint requiring the sum of precoder magnitudes at each LED to be
bounded by `dynamicRangeMargin iDC iLow iHigh`. -/
def SatisfiesDynamicRange {N K : ℕ} (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (iDC iLow iHigh : ℝ) : Prop :=
  ∀ n : Fin N, |wCommon n| + ∑ k : Fin K, |wPrivate k n| ≤ dynamicRangeMargin iDC iLow iHigh

/-- Definitional unfolding of `SatisfiesDynamicRange`. -/
theorem satisfiesDynamicRange_def {N K : ℕ} (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (iDC iLow iHigh : ℝ) :
    SatisfiesDynamicRange wCommon wPrivate iDC iLow iHigh ↔
      ∀ n : Fin N,
        |wCommon n| + ∑ k : Fin K, |wPrivate k n| ≤ dynamicRangeMargin iDC iLow iHigh :=
  Iff.rfl

/-- Simp and grind characterization of `SatisfiesDynamicRange`. -/
@[simp, grind =]
theorem satisfiesDynamicRange_iff {N K : ℕ} (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (iDC iLow iHigh : ℝ) :
    SatisfiesDynamicRange wCommon wPrivate iDC iLow iHigh ↔
      ∀ n : Fin N,
        |wCommon n| + ∑ k : Fin K, |wPrivate k n| ≤ dynamicRangeMargin iDC iLow iHigh :=
  Iff.rfl

/-- When the common and private information symbols have magnitude at most `1`, the AC deviation
from `iDC` at each LED is bounded by the sum of precoder magnitudes at that LED. -/
theorem rsmaTransmitSignal_sub_iDC_abs_le {N K : ℕ} (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (sCommon : ℝ) (sPrivate : Fin K → ℝ)
    (iDC : ℝ) (hsCommon : |sCommon| ≤ 1) (hsPrivate : ∀ k : Fin K, |sPrivate k| ≤ 1)
    (n : Fin N) :
    |rsmaTransmitSignal wCommon wPrivate sCommon sPrivate iDC n - iDC| ≤
      |wCommon n| + ∑ k : Fin K, |wPrivate k n| := by
  rw [rsmaTransmitSignal_apply, add_sub_cancel_right]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hsCommon
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hsPrivate k)

/-- Under `SatisfiesDynamicRange` and unit-bounded message symbols (`|sCommon| ≤ 1` and
`∀ k, |sPrivate k| ≤ 1`), every LED transmit current lies in `[iLow, iHigh]`. -/
theorem rsmaTransmitSignal_mem_Icc {N K : ℕ} (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (sCommon : ℝ) (sPrivate : Fin K → ℝ)
    (iDC iLow iHigh : ℝ) (hDR : SatisfiesDynamicRange wCommon wPrivate iDC iLow iHigh)
    (hsCommon : |sCommon| ≤ 1) (hsPrivate : ∀ k : Fin K, |sPrivate k| ≤ 1) (n : Fin N) :
    iLow ≤ rsmaTransmitSignal wCommon wPrivate sCommon sPrivate iDC n ∧
      rsmaTransmitSignal wCommon wPrivate sCommon sPrivate iDC n ≤ iHigh := by
  have habs := (rsmaTransmitSignal_sub_iDC_abs_le
    wCommon wPrivate sCommon sPrivate iDC hsCommon hsPrivate n).trans (hDR n)
  rw [dynamicRangeMargin_def, le_min_iff, abs_sub_le_iff, abs_sub_le_iff] at habs
  exact ⟨by linarith, by linarith⟩

/-- Zero common and private precoders satisfy the dynamic-range constraint whenever
`iLow ≤ iDC` and `iDC ≤ iHigh`. -/
theorem satisfiesDynamicRange_zero {N K : ℕ} (iDC iLow iHigh : ℝ)
    (hLow : iLow ≤ iDC) (hHigh : iDC ≤ iHigh) :
    SatisfiesDynamicRange (0 : EuclideanSpace ℝ (Fin N))
      (fun _ : Fin K ↦ (0 : EuclideanSpace ℝ (Fin N))) iDC iLow iHigh := by
  rw [satisfiesDynamicRange_iff]
  intro n
  simp only [PiLp.zero_apply, abs_zero, Finset.sum_const_zero, add_zero]
  exact (dynamicRangeMargin_nonneg_iff iDC iLow iHigh).2 ⟨hLow, hHigh⟩

/-! ### Section II-B: Channel Model -/

/-- Lambertian emission order `-Real.log 2 / Real.log (Real.cos phiHalf)` determined by the
semi-angle at half-power `phiHalf` of an LED. -/
noncomputable def lambertianOrder (phiHalf : ℝ) : ℝ :=
  -Real.log 2 / Real.log (Real.cos phiHalf)

/-- Definitional unfolding of `lambertianOrder`. -/
theorem lambertianOrder_def (phiHalf : ℝ) :
    lambertianOrder phiHalf = -Real.log 2 / Real.log (Real.cos phiHalf) :=
  rfl

private lemma cos_pos_and_lt_one_of_Ioo {theta : ℝ} (h0 : 0 < theta) (hpi : theta < Real.pi / 2) :
    0 < Real.cos theta ∧ Real.cos theta < 1 := by
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩, ?_⟩
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h0

/-- The Lambertian emission order is strictly positive for `0 < phiHalf < Real.pi / 2`. -/
theorem lambertianOrder_pos {phiHalf : ℝ} (h0 : 0 < phiHalf) (hpi : phiHalf < Real.pi / 2) :
    0 < lambertianOrder phiHalf := by
  obtain ⟨hcosPos, hcosLt⟩ := cos_pos_and_lt_one_of_Ioo h0 hpi
  have hlogNeg : Real.log (Real.cos phiHalf) < 0 := Real.log_neg hcosPos hcosLt
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lambertianOrder_def]
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hlogTwo) hlogNeg

/-- At semi-angle `Real.pi / 3` (60 degrees), the Lambertian emission order equals `1`. -/
theorem lambertianOrder_pi_div_three : lambertianOrder (Real.pi / 3) = 1 := by
  rw [lambertianOrder_def, Real.cos_pi_div_three, one_div, Real.log_inv]
  have hne : -Real.log 2 ≠ 0 := neg_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  exact div_self hne

/-- By definition of the Lambertian order, `(Real.cos phiHalf) ^ lambertianOrder phiHalf = 1 / 2`
for `0 < phiHalf < Real.pi / 2`. -/
theorem cos_rpow_lambertianOrder {phiHalf : ℝ} (h0 : 0 < phiHalf)
    (hpi : phiHalf < Real.pi / 2) :
    (Real.cos phiHalf) ^ lambertianOrder phiHalf = 1 / 2 := by
  obtain ⟨hcosPos, hcosLt⟩ := cos_pos_and_lt_one_of_Ioo h0 hpi
  have hlogNe : Real.log (Real.cos phiHalf) ≠ 0 := (Real.log_neg hcosPos hcosLt).ne
  rw [lambertianOrder_def, Real.rpow_def_of_pos hcosPos, mul_div_cancel₀ _ hlogNe, Real.exp_neg,
    Real.exp_log (by norm_num), one_div]

/-- Optical concentrator gain `nR ^ 2 / (Real.sin psiC) ^ 2` when `0 ≤ psi ≤ psiC`, and `0`
outside the field of view (`psi > psiC`). -/
noncomputable def concentratorGain (nR psiC psi : ℝ) : ℝ :=
  if 0 ≤ psi ∧ psi ≤ psiC then nR ^ 2 / (Real.sin psiC) ^ 2 else 0

/-- Definitional unfolding of `concentratorGain`. -/
theorem concentratorGain_def (nR psiC psi : ℝ) :
    concentratorGain nR psiC psi =
      if 0 ≤ psi ∧ psi ≤ psiC then nR ^ 2 / (Real.sin psiC) ^ 2 else 0 :=
  rfl

/-- Evaluation of `concentratorGain` within the receiver field of view `0 ≤ psi ≤ psiC`. -/
theorem concentratorGain_of_mem {nR psiC psi : ℝ} (h0 : 0 ≤ psi) (hC : psi ≤ psiC) :
    concentratorGain nR psiC psi = nR ^ 2 / (Real.sin psiC) ^ 2 := by
  rw [concentratorGain_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨h0, hC⟩ h

/-- Outside the receiver field of view (`psiC < psi`), `concentratorGain` vanishes. -/
theorem concentratorGain_of_gt {nR psiC psi : ℝ} (hgt : psiC < psi) :
    concentratorGain nR psiC psi = 0 := by
  rw [concentratorGain_def]
  split_ifs with h
  · exact absurd h.2 (not_le_of_gt hgt)
  · rfl

/-- The optical concentrator gain is always nonnegative. -/
theorem concentratorGain_nonneg (nR psiC psi : ℝ) : 0 ≤ concentratorGain nR psiC psi := by
  rw [concentratorGain_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- The optical concentrator gain is strictly positive for `0 < nR`, `0 < psiC < Real.pi`, and
`0 ≤ psi ≤ psiC`. -/
theorem concentratorGain_pos {nR psiC psi : ℝ} (hnR : 0 < nR) (hpsiC0 : 0 < psiC)
    (hpsiCPi : psiC < Real.pi) (h0 : 0 ≤ psi) (hC : psi ≤ psiC) :
    0 < concentratorGain nR psiC psi := by
  rw [concentratorGain_of_mem h0 hC]
  have hsin : 0 < Real.sin psiC := Real.sin_pos_of_pos_of_lt_pi hpsiC0 hpsiCPi
  positivity

/-- When `1 ≤ nR`, `0 < psiC ≤ Real.pi / 2`, and `0 ≤ psi ≤ psiC`, the optical concentrator
gain is at least `1`. -/
theorem concentratorGain_ge_one {nR psiC psi : ℝ} (hnR : 1 ≤ nR) (hpsiC0 : 0 < psiC)
    (hpsiCPi : psiC ≤ Real.pi / 2) (h0 : 0 ≤ psi) (hC : psi ≤ psiC) :
    1 ≤ concentratorGain nR psiC psi := by
  rw [concentratorGain_of_mem h0 hC]
  have hsinPos : 0 < Real.sin psiC :=
    Real.sin_pos_of_pos_of_lt_pi hpsiC0 (lt_of_le_of_lt hpsiCPi (half_lt_self Real.pi_pos))
  have hsinSqLe : (Real.sin psiC) ^ 2 ≤ 1 := by
    have hle : Real.sin psiC ≤ 1 := Real.sin_le_one psiC
    nlinarith
  have hnRSq : 1 ≤ nR ^ 2 := by nlinarith
  exact (one_le_div (sq_pos_of_pos hsinPos)).2 (le_trans hsinSqLe hnRSq)

/-- Line-of-sight optical channel DC gain between an LED and a single-PD receiver. -/
noncomputable def losChannelGain (aOWC phiHalf nR psiC dist phi psi : ℝ) : ℝ :=
  if 0 ≤ psi ∧ psi ≤ psiC then
    ((lambertianOrder phiHalf + 1) * aOWC / (2 * Real.pi * dist ^ 2)) *
      concentratorGain nR psiC psi * (Real.cos phi) ^ lambertianOrder phiHalf * Real.cos psi
  else 0

/-- Definitional unfolding of `losChannelGain`. -/
theorem losChannelGain_def (aOWC phiHalf nR psiC dist phi psi : ℝ) :
    losChannelGain aOWC phiHalf nR psiC dist phi psi =
      if 0 ≤ psi ∧ psi ≤ psiC then
        ((lambertianOrder phiHalf + 1) * aOWC / (2 * Real.pi * dist ^ 2)) *
          concentratorGain nR psiC psi * (Real.cos phi) ^ lambertianOrder phiHalf * Real.cos psi
      else 0 :=
  rfl

/-- Evaluation of `losChannelGain` within the receiver field of view `0 ≤ psi ≤ psiC`. -/
theorem losChannelGain_of_mem {aOWC phiHalf nR psiC dist phi psi : ℝ}
    (h0 : 0 ≤ psi) (hC : psi ≤ psiC) :
    losChannelGain aOWC phiHalf nR psiC dist phi psi =
      ((lambertianOrder phiHalf + 1) * aOWC / (2 * Real.pi * dist ^ 2)) *
        concentratorGain nR psiC psi * (Real.cos phi) ^ lambertianOrder phiHalf * Real.cos psi := by
  rw [losChannelGain_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨h0, hC⟩ h

/-- Outside the receiver field of view (`psiC < psi`), `losChannelGain` vanishes. -/
theorem losChannelGain_of_gt {aOWC phiHalf nR psiC dist phi psi : ℝ} (hgt : psiC < psi) :
    losChannelGain aOWC phiHalf nR psiC dist phi psi = 0 := by
  rw [losChannelGain_def]
  split_ifs with h
  · exact absurd h.2 (not_le_of_gt hgt)
  · rfl

/-- The line-of-sight optical channel gain is nonnegative for `0 ≤ aOWC`,
`0 < phiHalf < Real.pi / 2`, `0 ≤ phi ≤ Real.pi / 2`, and `0 < psiC ≤ Real.pi / 2`. -/
theorem losChannelGain_nonneg {aOWC phiHalf nR psiC dist phi psi : ℝ}
    (ha : 0 ≤ aOWC) (hphiHalf0 : 0 < phiHalf) (hphiHalfPi : phiHalf < Real.pi / 2)
    (hphi0 : 0 ≤ phi) (hphiPi : phi ≤ Real.pi / 2)
    (hpsiC0 : 0 < psiC) (hpsiCPi : psiC ≤ Real.pi / 2) :
    0 ≤ losChannelGain aOWC phiHalf nR psiC dist phi psi := by
  rw [losChannelGain_def]
  split_ifs with h
  · have hm : 0 < lambertianOrder phiHalf := lambertianOrder_pos hphiHalf0 hphiHalfPi
    have hcosPhi : 0 ≤ Real.cos phi :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hphiPi⟩
    have hcosPsi : 0 ≤ Real.cos psi :=
      Real.cos_nonneg_of_mem_Icc
        ⟨le_trans (neg_le_neg hpsiCPi) (le_trans (neg_lt_zero.mpr hpsiC0).le h.1),
          le_trans h.2 hpsiCPi⟩
    have hconc : 0 ≤ concentratorGain nR psiC psi := concentratorGain_nonneg nR psiC psi
    have hrpow : 0 ≤ (Real.cos phi) ^ lambertianOrder phiHalf := Real.rpow_nonneg hcosPhi _
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · exact le_rfl

/-- The line-of-sight optical channel gain is strictly positive for `0 < aOWC`,
`0 < phiHalf < Real.pi / 2`, `0 < dist`, `0 < nR`, `0 < psiC < Real.pi / 2`,
`0 ≤ phi < Real.pi / 2`, and `0 ≤ psi ≤ psiC`. -/
theorem losChannelGain_pos {aOWC phiHalf nR psiC dist phi psi : ℝ}
    (ha : 0 < aOWC) (hphiHalf0 : 0 < phiHalf) (hphiHalfPi : phiHalf < Real.pi / 2)
    (hdist : 0 < dist) (hnR : 0 < nR) (hpsiC0 : 0 < psiC) (hpsiCPi : psiC < Real.pi / 2)
    (hphi0 : 0 ≤ phi) (hphiPi : phi < Real.pi / 2) (hpsi0 : 0 ≤ psi) (hpsiC : psi ≤ psiC) :
    0 < losChannelGain aOWC phiHalf nR psiC dist phi psi := by
  rw [losChannelGain_of_mem hpsi0 hpsiC]
  have hm : 0 < lambertianOrder phiHalf := lambertianOrder_pos hphiHalf0 hphiHalfPi
  have hconc : 0 < concentratorGain nR psiC psi :=
    concentratorGain_pos hnR hpsiC0 (lt_trans hpsiCPi (half_lt_self Real.pi_pos)) hpsi0 hpsiC
  have hcosPhi : 0 < Real.cos phi :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hphiPi⟩
  have hrpow : 0 < (Real.cos phi) ^ lambertianOrder phiHalf := Real.rpow_pos_of_pos hcosPhi _
  have hcosPsi : 0 < Real.cos psi :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hpsiC hpsiCPi⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Euclidean distance in `ℝ³` between an LED position `ledPos` and a user position `userPos`. -/
noncomputable def linkDistance (ledPos userPos : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dist ledPos userPos

/-- Definitional unfolding of `linkDistance`. -/
theorem linkDistance_def (ledPos userPos : EuclideanSpace ℝ (Fin 3)) :
    linkDistance ledPos userPos = dist ledPos userPos :=
  rfl

/-- The link distance between any two 3D positions is nonnegative. -/
theorem linkDistance_nonneg (ledPos userPos : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ linkDistance ledPos userPos :=
  dist_nonneg

/-- The link distance is strictly positive if and only if `ledPos ≠ userPos`. -/
theorem linkDistance_pos_iff (ledPos userPos : EuclideanSpace ℝ (Fin 3)) :
    0 < linkDistance ledPos userPos ↔ ledPos ≠ userPos :=
  dist_pos

/-- Coordinate formula for `linkDistance` in terms of the three Cartesian coordinates. -/
theorem linkDistance_eq_sqrt (p q : EuclideanSpace ℝ (Fin 3)) :
    linkDistance p q =
      Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
  rw [linkDistance_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-! ### Section II-C: Joint Dimming Control -/

/-- Diagonal binary LED selection matrix `A = diag(a)` with `1` on active LEDs and `0` on
inactive LEDs. -/
def ledSelectionMatrix {N : ℕ} (a : Fin N → Bool) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun n ↦ if a n then 1 else 0

/-- Definitional unfolding of `ledSelectionMatrix`. -/
theorem ledSelectionMatrix_def {N : ℕ} (a : Fin N → Bool) :
    ledSelectionMatrix a = Matrix.diagonal fun n ↦ if a n then 1 else 0 :=
  rfl

/-- Diagonal entries of `ledSelectionMatrix`. -/
@[simp, grind =]
theorem ledSelectionMatrix_apply_same {N : ℕ} (a : Fin N → Bool) (n : Fin N) :
    ledSelectionMatrix a n n = if a n then 1 else 0 := by
  rw [ledSelectionMatrix_def, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `ledSelectionMatrix` vanish. -/
@[simp, grind =]
theorem ledSelectionMatrix_apply_ne {N : ℕ} (a : Fin N → Bool) {m n : Fin N} (h : m ≠ n) :
    ledSelectionMatrix a m n = 0 := by
  rw [ledSelectionMatrix_def, Matrix.diagonal_apply_ne _ h]

/-- Action of `ledSelectionMatrix` on a vector `x : Fin N → ℝ` by coordinatewise gating. -/
@[simp, grind =]
theorem ledSelectionMatrix_mulVec_apply {N : ℕ} (a : Fin N → Bool) (x : Fin N → ℝ) (n : Fin N) :
    Matrix.mulVec (ledSelectionMatrix a) x n = if a n then x n else 0 := by
  rw [ledSelectionMatrix_def, Matrix.mulVec_diagonal]
  cases a n <;> simp

/-- Number of active LEDs `∑ n, a n` selected by the binary indicator `a : Fin N → Bool`. -/
def activeLedCount {N : ℕ} (a : Fin N → Bool) : ℕ :=
  ∑ n : Fin N, if a n then 1 else 0

/-- Definitional unfolding of `activeLedCount`. -/
theorem activeLedCount_def {N : ℕ} (a : Fin N → Bool) :
    activeLedCount a = ∑ n : Fin N, if a n then 1 else 0 :=
  rfl

/-- `activeLedCount a` equals the cardinality of the filtered subset of active LED indices. -/
theorem activeLedCount_eq_card {N : ℕ} (a : Fin N → Bool) :
    activeLedCount a = (Finset.univ.filter fun n ↦ a n).card := by
  rw [activeLedCount_def, Finset.card_filter]

/-- The number of active LEDs never exceeds the total number of LEDs `N`. -/
theorem activeLedCount_le {N : ℕ} (a : Fin N → Bool) : activeLedCount a ≤ N := by
  rw [activeLedCount_eq_card]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)

/-- When all `N` LEDs are active, `activeLedCount` equals `N`. -/
@[simp]
theorem activeLedCount_true {N : ℕ} : activeLedCount (fun _ : Fin N ↦ true) = N := by
  simp [activeLedCount_def]

/-- When all `N` LEDs are inactive, `activeLedCount` equals `0`. -/
@[simp]
theorem activeLedCount_false {N : ℕ} : activeLedCount (fun _ : Fin N ↦ false) = 0 := by
  simp [activeLedCount_def]

/-- Rounded target number of active LEDs `⌊eta * N + 1 / 2⌋` for target dimming level `eta` and
`N` LEDs. -/
noncomputable def jdActiveLedTarget (eta : ℝ) (N : ℕ) : ℤ :=
  ⌊eta * N + 1 / 2⌋

/-- Definitional unfolding of `jdActiveLedTarget`. -/
theorem jdActiveLedTarget_def (eta : ℝ) (N : ℕ) :
    jdActiveLedTarget eta N = ⌊eta * N + 1 / 2⌋ :=
  rfl

/-- At zero dimming level `eta = 0`, the rounded active LED target is `0`. -/
@[simp]
theorem jdActiveLedTarget_zero (N : ℕ) : jdActiveLedTarget 0 N = 0 := by
  rw [jdActiveLedTarget_def, zero_mul, zero_add]
  norm_num

/-- At full dimming level `eta = 1`, the rounded active LED target equals `N`. -/
theorem jdActiveLedTarget_one (N : ℕ) : jdActiveLedTarget 1 N = N := by
  rw [jdActiveLedTarget_def, one_mul, ← Int.cast_natCast, Int.floor_intCast_add]
  norm_num

/-- When `1 ≤ N` and `1 / (2 * (N : ℝ)) ≤ eta`, at least one LED is targeted as active. -/
theorem jdActiveLedTarget_pos {eta : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (heta : 1 / (2 * (N : ℝ)) ≤ eta) :
    0 < jdActiveLedTarget eta N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmul : (1 : ℝ) / 2 ≤ eta * (N : ℝ) := by
    calc
      (1 : ℝ) / 2 = (1 / (2 * (N : ℝ))) * (N : ℝ) := by field_simp
      _ ≤ eta * (N : ℝ) := mul_le_mul_of_nonneg_right heta hNpos.le
  have hle : ((1 : ℤ) : ℝ) ≤ eta * (N : ℝ) + 1 / 2 := by
    norm_num
    linarith
  exact lt_of_lt_of_le Int.zero_lt_one (Int.le_floor.mpr hle)

/-- For any dimming level `eta ≤ 1`, the rounded active LED target is at most `N`. -/
theorem jdActiveLedTarget_le {eta : ℝ} {N : ℕ} (heta : eta ≤ 1) :
    jdActiveLedTarget eta N ≤ N := by
  have hmul : eta * (N : ℝ) ≤ (N : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right heta (Nat.cast_nonneg N)
  have hlt : eta * (N : ℝ) + 1 / 2 < (((N : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr hlt)

/-- Midpoint reference DC bias `(iLow + iHigh) / 2` corresponding to analog dimming with all
LEDs active at `100%` dimming. -/
noncomputable def jdReferenceBias (iLow iHigh : ℝ) : ℝ := (iLow + iHigh) / 2

/-- Definitional unfolding of `jdReferenceBias`. -/
theorem jdReferenceBias_def (iLow iHigh : ℝ) :
    jdReferenceBias iLow iHigh = (iLow + iHigh) / 2 :=
  rfl

/-- Joint-dimming uniform DC bias current `eta * N * (jdReferenceBias iLow iHigh - iLow) /
jdActiveLedTarget eta N + iLow`. -/
noncomputable def jdBiasCurrent (eta : ℝ) (N : ℕ) (iLow iHigh : ℝ) : ℝ :=
  eta * N * (jdReferenceBias iLow iHigh - iLow) / (jdActiveLedTarget eta N : ℝ) + iLow

/-- Definitional unfolding of `jdBiasCurrent`. -/
theorem jdBiasCurrent_def (eta : ℝ) (N : ℕ) (iLow iHigh : ℝ) :
    jdBiasCurrent eta N iLow iHigh =
      eta * N * (jdReferenceBias iLow iHigh - iLow) / (jdActiveLedTarget eta N : ℝ) + iLow :=
  rfl

/-- At full dimming `eta = 1` with `1 ≤ N`, `jdBiasCurrent` reduces to `jdReferenceBias`. -/
theorem jdBiasCurrent_one {N : ℕ} (hN : 1 ≤ N) (iLow iHigh : ℝ) :
    jdBiasCurrent 1 N iLow iHigh = jdReferenceBias iLow iHigh := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [jdBiasCurrent_def, jdActiveLedTarget_one, Int.cast_natCast]
  field_simp
  ring

/-- The joint-dimming DC bias `jdBiasCurrent` satisfies the target dimming ratio identity
`(jdActiveLedTarget eta N * (iDC - iLow)) / (N * (jdReferenceBias iLow iHigh - iLow)) = eta`
whenever `1 ≤ N`, `1 / (2 * (N : ℝ)) ≤ eta`, and `iLow < iHigh`. -/
theorem jdBiasCurrent_dimming_eq {eta : ℝ} {N : ℕ} {iLow iHigh : ℝ}
    (hN : 1 ≤ N) (heta : 1 / (2 * (N : ℝ)) ≤ eta) (hLH : iLow < iHigh) :
    (jdActiveLedTarget eta N : ℝ) * (jdBiasCurrent eta N iLow iHigh - iLow) /
      (N * (jdReferenceBias iLow iHigh - iLow)) = eta := by
  have hNaPos : (0 : ℝ) < (jdActiveLedTarget eta N : ℝ) :=
    Int.cast_pos.mpr (jdActiveLedTarget_pos hN heta)
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hRefPos : 0 < jdReferenceBias iLow iHigh - iLow := by
    rw [jdReferenceBias_def]
    linarith
  rw [jdBiasCurrent_def]
  field_simp
  ring

private lemma jdBiasCurrent_strict_bounds {eta : ℝ} {N : ℕ} {iLow iHigh : ℝ}
    (hN : 1 ≤ N) (heta0 : 1 / (2 * (N : ℝ)) ≤ eta) (heta1 : eta ≤ 1)
    (hLH : iLow < iHigh) :
    iLow < jdBiasCurrent eta N iLow iHigh ∧ jdBiasCurrent eta N iLow iHigh < iHigh := by
  have hNaInt : 1 ≤ jdActiveLedTarget eta N := jdActiveLedTarget_pos hN heta0
  have hNaPos : (0 : ℝ) < (jdActiveLedTarget eta N : ℝ) := Int.cast_pos.mpr hNaInt
  have hNaGeOne : (1 : ℝ) ≤ (jdActiveLedTarget eta N : ℝ) := by exact_mod_cast hNaInt
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hetaPos : 0 < eta := lt_of_lt_of_le (by positivity) heta0
  have hRefPos : 0 < jdReferenceBias iLow iHigh - iLow := by
    rw [jdReferenceBias_def]
    linarith
  have hLow : iLow < jdBiasCurrent eta N iLow iHigh := by
    rw [jdBiasCurrent_def, lt_add_iff_pos_left]
    positivity
  have hHigh : jdBiasCurrent eta N iLow iHigh < iHigh := by
    rw [jdBiasCurrent_def, ← sub_pos]
    rcases (jdActiveLedTarget_le heta1).lt_or_eq with _ | hEq
    · have hFloorLt : eta * (N : ℝ) + 1 / 2 < (jdActiveLedTarget eta N : ℝ) + 1 := by
        rw [jdActiveLedTarget_def]
        exact Int.lt_floor_add_one _
      have hEtaNLt : eta * (N : ℝ) < 2 * (jdActiveLedTarget eta N : ℝ) := by linarith
      have hDiff :
          iHigh - (eta * (N : ℝ) * (jdReferenceBias iLow iHigh - iLow) /
            (jdActiveLedTarget eta N : ℝ) + iLow) =
          (2 * (jdActiveLedTarget eta N : ℝ) - eta * (N : ℝ)) *
            (jdReferenceBias iLow iHigh - iLow) / (jdActiveLedTarget eta N : ℝ) := by
        rw [jdReferenceBias_def]
        field_simp
        ring
      rw [hDiff]
      have hRemPos : 0 < 2 * (jdActiveLedTarget eta N : ℝ) - eta * (N : ℝ) := by linarith
      positivity
    · have hEqR : (jdActiveLedTarget eta N : ℝ) = (N : ℝ) := by exact_mod_cast hEq
      have hDiff :
          iHigh - (eta * (N : ℝ) * (jdReferenceBias iLow iHigh - iLow) /
            (jdActiveLedTarget eta N : ℝ) + iLow) =
          (2 - eta) * (jdReferenceBias iLow iHigh - iLow) := by
        rw [hEqR, jdReferenceBias_def]
        field_simp
        ring
      rw [hDiff]
      have hTwoSubPos : 0 < 2 - eta := by linarith
      positivity
  exact ⟨hLow, hHigh⟩

/-- For `1 ≤ N`, `1 / (2 * (N : ℝ)) ≤ eta ≤ 1`, and `iLow ≤ iHigh`, the joint-dimming DC bias
current lies within `[iLow, iHigh]`. -/
theorem jdBiasCurrent_mem_Icc {eta : ℝ} {N : ℕ} {iLow iHigh : ℝ}
    (hN : 1 ≤ N) (heta0 : 1 / (2 * (N : ℝ)) ≤ eta) (heta1 : eta ≤ 1)
    (hLH : iLow ≤ iHigh) :
    iLow ≤ jdBiasCurrent eta N iLow iHigh ∧ jdBiasCurrent eta N iLow iHigh ≤ iHigh := by
  rcases eq_or_lt_of_le hLH with rfl | hlt
  · have hEq : jdBiasCurrent eta N iLow iLow = iLow := by
      simp [jdBiasCurrent_def, jdReferenceBias_def]
    rw [hEq]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hLow, hHigh⟩ := jdBiasCurrent_strict_bounds hN heta0 heta1 hlt
    exact ⟨hLow.le, hHigh.le⟩

/-- For `1 ≤ N`, `1 / (2 * (N : ℝ)) ≤ eta ≤ 1`, and `iLow < iHigh`, the joint-dimming DC bias
provides a strictly positive dynamic-range margin. -/
theorem dynamicRangeMargin_jdBiasCurrent_pos {eta : ℝ} {N : ℕ} {iLow iHigh : ℝ}
    (hN : 1 ≤ N) (heta0 : 1 / (2 * (N : ℝ)) ≤ eta) (heta1 : eta ≤ 1)
    (hLH : iLow < iHigh) :
    0 < dynamicRangeMargin (jdBiasCurrent eta N iLow iHigh) iLow iHigh := by
  obtain ⟨hLow, hHigh⟩ := jdBiasCurrent_strict_bounds hN heta0 heta1 hLH
  rw [dynamicRangeMargin_def, lt_min_iff, sub_pos, sub_pos]
  exact ⟨hLow, hHigh⟩

end Papers.arxiv_2402_16629
