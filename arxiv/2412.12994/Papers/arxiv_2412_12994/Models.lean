/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Carbajal, José Luis Romero, "Model
   agnostic signal encoding by leaky integrate and fire, performance and uncertainty",
   arXiv:2412.12994, https://arxiv.org/abs/2412.12994, DOI:
   https://doi.org/10.1016/j.acha.2026.101856. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12994.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Signal Model Approximate Bandwidth Estimates (`propo:example-SIS`, End Note 2)

This module formalizes Section 4 (`propo:example-SIS`) and End Note 2 of Carbajal–Romero
(`arXiv:2412.12994`), establishing quantitative approximate bandwidth estimates for shift-invariant
signal spaces in Lean with standard Lean axioms:

1. **End Note 2 (`tsum_add_one_rpow_le`)**: for `0 < s` and `1 ≤ M`,
   `∑' ℓ : ℕ, (1 + (M + ℓ : ℝ)) ^ (-s - 1) ≤ (1 / s) * (M : ℝ) ^ (-s)`, together with
   `not_tsum_add_one_rpow_le_zero` and `not_integrableOn_rpow_Ioi_zero` showing that `M = 0`
   fails the literal `M ∈ ℕ_0` statement in End Note 2.
2. **Shift-invariant spaces (`ShiftInvariantClass`, `hasApproxBandwidth_shiftInvariant`)**:
   Riesz shift systems `IsRieszShiftSystem` in `L²(ℝ)`, full `ℓ²` synthesis over
   `shiftInvariantSpace`, and the approximate bandwidth estimate matching `propo:example-SIS`.

## Main declarations

- `Papers.«arxiv-2412.12994».tsum_add_one_rpow_le`,
  `Papers.«arxiv-2412.12994».not_tsum_add_one_rpow_le_zero`
- `Papers.«arxiv-2412.12994».shiftLp`, `Papers.«arxiv-2412.12994».fourier_shiftLp`,
  `Papers.«arxiv-2412.12994».hasFourierTransformL1_of_memLp_two`,
  `Papers.«arxiv-2412.12994».lp_two_norm_sq_eq_integral`,
  `Papers.«arxiv-2412.12994».integral_norm_Ioc_le_sqrt`,
  `Papers.«arxiv-2412.12994».setIntegral_abs_gt_eq_Ioi`,
  `Papers.«arxiv-2412.12994».setIntegral_Ioi_eq_tsum_Ioc`,
  `Papers.«arxiv-2412.12994».unitIdx`
- `Papers.«arxiv-2412.12994».shiftInvariantSpace`,
  `Papers.«arxiv-2412.12994».IsRieszShiftSystem`,
  `Papers.«arxiv-2412.12994».ShiftInvariantClass`,
  `Papers.«arxiv-2412.12994».hasApproxBandwidth_shiftInvariant`
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped BigOperators FourierTransform ComplexConjugate ENNReal SchwartzMap Pointwise

namespace Papers.arxiv_2412_12994

/-! ### Section 1: End Note 2 — Polynomial Decay Tail Sums -/

private lemma add_one_rpow_le_intervalIntegral {s : ℝ} (hs : 0 < s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (1 + (ℓ : ℝ)) ^ (-s - 1) ≤ ∫ x in (ℓ : ℝ)..((ℓ : ℝ) + 1), x ^ (-s - 1) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (1 + (ℓ : ℝ)) ^ (-s - 1)) volume
      (ℓ : ℝ) ((ℓ : ℝ) + 1) := intervalIntegrable_const
  have hint_rpow :
      IntervalIntegrable (fun x : ℝ ↦ x ^ (-s - 1)) volume (ℓ : ℝ) ((ℓ : ℝ) + 1) := by
    refine intervalIntegral.intervalIntegrable_rpow (Or.inr fun hmem ↦ ?_)
    rw [Set.uIcc_of_le (by linarith)] at hmem
    linarith [hmem.1]
  have hmono : ∫ _ in (ℓ : ℝ)..((ℓ : ℝ) + 1), (1 + (ℓ : ℝ)) ^ (-s - 1) ≤
      ∫ x in (ℓ : ℝ)..((ℓ : ℝ) + 1), x ^ (-s - 1) := by
    refine intervalIntegral.integral_mono_on (by linarith) hint_const hint_rpow fun x hx ↦ ?_
    refine Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)
  simpa using hmono

private lemma sum_range_add_one_rpow_le {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) ≤ (1 / s) * (M : ℝ) ^ (-s) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hstep : ∀ k ∈ Finset.range K,
      (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) ≤
        ∫ x in ((M + k : ℕ) : ℝ)..((M + (k + 1) : ℕ) : ℝ), x ^ (-s - 1) := by
    intro k _
    have hk : 1 ≤ M + k := by omega
    simpa [Nat.cast_add, add_assoc] using add_one_rpow_le_intervalIntegral hs hk
  have hsum_le : ∑ k ∈ Finset.range K, (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) ≤
      ∑ k ∈ Finset.range K,
        ∫ x in ((M + k : ℕ) : ℝ)..((M + (k + 1) : ℕ) : ℝ), x ^ (-s - 1) :=
    Finset.sum_le_sum hstep
  have hint_adj : ∀ k < K,
      IntervalIntegrable (fun x : ℝ ↦ x ^ (-s - 1)) volume
        ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ) := by
    intro k _
    refine intervalIntegral.intervalIntegrable_rpow (Or.inr fun hmem ↦ ?_)
    have hk_pos : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + k)
    have hle : ((M + k : ℕ) : ℝ) ≤ ((M + (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M + k ≤ M + (k + 1))
    rw [Set.uIcc_of_le hle] at hmem
    linarith [hmem.1]
  have htele : (∑ k ∈ Finset.range K,
      ∫ x in ((M + k : ℕ) : ℝ)..((M + (k + 1) : ℕ) : ℝ), x ^ (-s - 1)) =
      ∫ x in (M : ℝ)..((M + K : ℕ) : ℝ), x ^ (-s - 1) := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals hint_adj
  have hMK_pos : (0 : ℝ) < ((M + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + K)
  have hrpow_eval : ∫ x in (M : ℝ)..((M + K : ℕ) : ℝ), x ^ (-s - 1) =
      (((M + K : ℕ) : ℝ) ^ (-s) - (M : ℝ) ^ (-s)) / (-s) := by
    have hne : (-s - 1 : ℝ) ≠ -1 := by linarith
    have hnot : (0 : ℝ) ∉ Set.uIcc (M : ℝ) ((M + K : ℕ) : ℝ) := by
      have hle : (M : ℝ) ≤ ((M + K : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ M + K)
      rw [Set.uIcc_of_le hle]
      intro hmem
      linarith [hmem.1]
    have hev := _root_.integral_rpow (a := (M : ℝ)) (b := ((M + K : ℕ) : ℝ))
      (r := -s - 1) (Or.inr ⟨hne, hnot⟩)
    simpa [show (-s - 1 : ℝ) + 1 = -s by ring] using hev
  have hbound : (((M + K : ℕ) : ℝ) ^ (-s) - (M : ℝ) ^ (-s)) / (-s) ≤
      (1 / s) * (M : ℝ) ^ (-s) := by
    have hneg_pos : 0 ≤ ((M + K : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg hMK_pos.le _
    calc
      (((M + K : ℕ) : ℝ) ^ (-s) - (M : ℝ) ^ (-s)) / (-s)
        = (1 / s) * ((M : ℝ) ^ (-s) - ((M + K : ℕ) : ℝ) ^ (-s)) := by
            field_simp [hs.ne']
            ring
      _ ≤ (1 / s) * (M : ℝ) ^ (-s) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
  exact hsum_le.trans (htele ▸ hrpow_eval ▸ hbound)

/-- End Note 2 summability: for `0 < s` and any `M : ℕ`, `ℓ ↦ (1 + (M + ℓ : ℝ)) ^ (-s - 1)`
is summable. -/
theorem summable_add_one_rpow_neg_sub_one {s : ℝ} (hs : 0 < s) (M : ℕ) :
    Summable (fun ℓ : ℕ ↦ (1 + ((M + ℓ : ℕ) : ℝ)) ^ (-s - 1)) := by
  by_cases hM : 1 ≤ M
  · exact summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (sum_range_add_one_rpow_le hs hM)
  · have hM0 : M = 0 := by omega
    subst hM0
    have hshift : Summable (fun ℓ : ℕ ↦ (1 + ((1 + ℓ : ℕ) : ℝ)) ^ (-s - 1)) :=
      summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (by positivity) _)
        (sum_range_add_one_rpow_le hs le_rfl)
    rw [← summable_nat_add_iff 1]
    refine hshift.congr fun ℓ ↦ ?_
    simp [Nat.add_comm]

/-- End Note 2 bound: for `0 < s` and `1 ≤ M`,
`∑' ℓ : ℕ, (1 + (M + ℓ : ℝ)) ^ (-s - 1) ≤ (1 / s) * (M : ℝ) ^ (-s)`. -/
theorem tsum_add_one_rpow_le {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) :
    (∑' ℓ : ℕ, (1 + ((M + ℓ : ℕ) : ℝ)) ^ (-s - 1)) ≤ (1 / s) * (M : ℝ) ^ (-s) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (by positivity) _)
    (sum_range_add_one_rpow_le hs hM)

/-- Variant of End Note 2 with a tail indicator `if M ≤ ℓ then ... else 0`. -/
theorem tsum_ite_ge_add_one_rpow_le {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) :
    (∑' ℓ : ℕ, if M ≤ ℓ then (1 + (ℓ : ℝ)) ^ (-s - 1) else 0) ≤ (1 / s) * (M : ℝ) ^ (-s) := by
  have hs0 : Summable (fun ℓ : ℕ ↦ (1 + (ℓ : ℝ)) ^ (-s - 1)) := by
    simpa using summable_add_one_rpow_neg_sub_one hs 0
  have hg : Summable (fun ℓ : ℕ ↦ if M ≤ ℓ then (1 + (ℓ : ℝ)) ^ (-s - 1) else 0) :=
    hs0.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have heq : (∑' ℓ : ℕ, if M ≤ ℓ then (1 + (ℓ : ℝ)) ^ (-s - 1) else 0) =
      ∑' k : ℕ, (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) := by
    rw [← hg.sum_add_tsum_nat_add M]
    have hzero : ∑ k ∈ Finset.range M, (if M ≤ k then (1 + (k : ℝ)) ^ (-s - 1) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [not_le.mpr (Finset.mem_range.mp hk)]
    rw [hzero, zero_add]
    exact tsum_congr fun k ↦ by simp [add_comm]
  rw [heq]
  exact tsum_add_one_rpow_le hs hM

/-- Counterexample showing `M = 0` fails the literal End Note 2 inequality `≤ (1 / s) * M ^ (-s)`:
for `0 < s`, `1 ≤ ∑' ℓ : ℕ, (1 + (ℓ : ℝ)) ^ (-s - 1)` while `(1 / s) * (0 : ℝ) ^ (-s) = 0`. -/
theorem not_tsum_add_one_rpow_le_zero {s : ℝ} (hs : 0 < s) :
    ¬ ((∑' ℓ : ℕ, (1 + (ℓ : ℝ)) ^ (-s - 1)) ≤ (1 / s) * (0 : ℝ) ^ (-s)) := by
  have hs0 : Summable (fun ℓ : ℕ ↦ (1 + (ℓ : ℝ)) ^ (-s - 1)) := by
    simpa using summable_add_one_rpow_neg_sub_one hs 0
  have h1 : (1 : ℝ) ≤ ∑' ℓ : ℕ, (1 + (ℓ : ℝ)) ^ (-s - 1) := by
    simpa using hs0.le_tsum 0 (fun ℓ _ ↦ Real.rpow_nonneg (by positivity) _)
  have h0 : (1 / s) * (0 : ℝ) ^ (-s) = 0 := by rw [Real.zero_rpow (by linarith), mul_zero]
  linarith

/-- For `0 < s`, `x ↦ x ^ (-s - 1)` is not integrable on `(0, ∞)`, so the improper integral in
End Note 2 diverges at `M = 0`. -/
theorem not_integrableOn_rpow_Ioi_zero {s : ℝ} (hs : 0 < s) :
    ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-s - 1)) (Set.Ioi 0) volume := by
  intro hint
  have h01 : IntegrableOn (fun x : ℝ ↦ x ^ (-s - 1)) (Set.Ioo (0 : ℝ) 1) volume :=
    hint.mono Set.Ioo_subset_Ioi_self le_rfl
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h01
  linarith

/-! ### Section 2: `L²` Translations, Fourier Modulation, and Periodic-Multiplier Estimates -/

/-- Translation operator `f ↦ f (· - t₀)` on `L²(ℝ, ℂ)` as a linear isometry. -/
noncomputable def shiftLp (t₀ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - t₀)
    (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) t₀)

theorem shiftLp_def (t₀ : ℝ) :
    shiftLp t₀ = Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - t₀)
      (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) t₀) := rfl

theorem coeFn_shiftLp (t₀ : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (shiftLp t₀ g : ℝ → ℂ) =ᵐ[volume] fun x ↦ g (x - t₀) :=
  Lp.coeFn_compMeasurePreserving g
    (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) t₀)

/-- Unitary frequency modulation factor `ξ ↦ exp (-2π i t₀ ξ)`. -/
noncomputable def modulateFun (t₀ ξ : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((t₀ * ξ : ℝ) : ℂ))

theorem norm_modulateFun (t₀ ξ : ℝ) : ‖modulateFun t₀ ξ‖ = 1 := by
  have harg : -2 * Real.pi * Complex.I * ((t₀ * ξ : ℝ) : ℂ) =
      ((-2 * Real.pi * (t₀ * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [modulateFun, harg, Complex.norm_exp_ofReal_mul_I]

theorem memLp_top_modulateFun (t₀ : ℝ) : MemLp (modulateFun t₀) ∞ (volume : Measure ℝ) := by
  refine memLp_top_of_bound ?_ 1 (ae_of_all _ fun ξ ↦ (norm_modulateFun t₀ ξ).le)
  unfold modulateFun
  fun_prop

/-- Frequency modulation symbol `ξ ↦ exp (-2π i t₀ ξ)` in `L^∞(ℝ, ℂ)`. -/
noncomputable def modulateLp (t₀ : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_modulateFun t₀).toLp (modulateFun t₀)

theorem coeFn_modulateLp (t₀ : ℝ) :
    (modulateLp t₀ : ℝ → ℂ) =ᵐ[volume] modulateFun t₀ :=
  (memLp_top_modulateFun t₀).coeFn_toLp

/-- On `L²(ℝ, ℂ)`, translation by `t₀` corresponds under the Fourier transform to modulation by
`ξ ↦ exp (-2π i t₀ ξ)`. -/
theorem fourier_shiftLp (t₀ : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (shiftLp t₀ g) = (modulateLp t₀ • 𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) := by
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top) g ?_ fun ψ ↦ ?_
  · refine isClosed_eq ?_ ?_
    · exact (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (shiftLp t₀).continuous
    · exact ((ContinuousLinearMap.lsmul ℂ ℂ).holderL (volume : Measure ℝ) ∞ 2 2 (modulateLp t₀)
        |>.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous).congr fun u ↦ by
        apply Lp.ext
        filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
          (r := 2) (modulateLp t₀) (𝓕 u), Lp.coeFn_lpSMul (r := 2) (modulateLp t₀) (𝓕 u)]
          with ξ h₁ h₂
        rw [h₂, Pi.smul_apply', smul_eq_mul]
        exact h₁
  · have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) t₀
    have hmem2 : MemLp (fun x : ℝ ↦ ψ (x - t₀)) 2 (volume : Measure ℝ) :=
      (ψ.memLp 2 volume).comp_measurePreserving hmp
    have hint : Integrable (fun x : ℝ ↦ ψ (x - t₀)) (volume : Measure ℝ) := by
      have hi : Integrable (fun x : ℝ ↦ ψ (x + (-t₀))) (volume : Measure ℝ) :=
        (ψ.integrable (μ := volume)).comp_add_right (-t₀)
      simpa only [sub_eq_add_neg] using hi
    have hsch : shiftLp t₀ (ψ.toLp 2) = hmem2.toLp (fun x : ℝ ↦ ψ (x - t₀)) :=
      Lp.toLp_compMeasurePreserving (ψ.memLp 2 volume) hmp
    have hfour_int : 𝓕 (fun x : ℝ ↦ ψ (x - t₀)) =
        fun ξ : ℝ ↦ modulateFun t₀ ξ * 𝓕 ψ ξ := by
      have hcov := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (innerₗ ℝ) (⇑ψ) (-t₀)
      ext ξ
      have h1 : 𝓕 (fun x : ℝ ↦ ψ (x - t₀)) ξ =
          VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
            (⇑ψ ∘ fun x ↦ x + (-t₀)) ξ := rfl
      rw [h1, hcov]
      simp only [innerₗ_apply_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        smul_eq_mul, Circle.smul_def, Real.fourierChar_apply, modulateFun]
      congr 2
      push_cast
      ring
    apply Lp.ext
    have hL := hint.coeFn_fourier_toLp hmem2
    rw [← hsch] at hL
    simp only [SchwartzMap.toLpCLM_apply]
    filter_upwards [hL, Lp.coeFn_lpSMul (r := 2) (modulateLp t₀) (𝓕 (ψ.toLp 2)),
      coeFn_modulateLp t₀, (𝓕 ψ).coeFn_toLp 2] with ξ h1 h2 h3 h4
    rw [h1, hfour_int, h2, Pi.smul_apply', SchwartzMap.toLp_fourier_eq, h3, h4, smul_eq_mul]

theorem coeFn_fourier_shiftLp (t₀ : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ((𝓕 (shiftLp t₀ g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ modulateFun t₀ ξ * ((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  have h := Lp.coeFn_lpSMul (r := 2) (modulateLp t₀) (𝓕 g)
  filter_upwards [h, coeFn_modulateLp t₀] with ξ h1 h2
  rw [fourier_shiftLp t₀ g, h1, Pi.smul_apply', h2, smul_eq_mul]

/-- Any `f ∈ L²(ℝ)` whose `L²` Fourier transform agrees a.e. with an `L¹` function `fHat`
belongs to `L^∞(ℝ)` and satisfies `HasFourierTransformL1 f fHat`. -/
theorem hasFourierTransformL1_of_memLp_two {f fHat : ℝ → ℂ} (hf2 : MemLp f 2 volume)
    (hfHat : Integrable fHat)
    (hF : (𝓕 (hf2.toLp f) : Lp ℂ 2 volume) =ᵐ[volume] fHat) :
    HasFourierTransformL1 f fHat := by
  have hfHat1 := memLp_one_iff_integrable.mpr hfHat
  have hS : 𝓕 ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) =
      ((hfHat1.toLp fHat : Lp ℂ 1 volume) : 𝓢'(ℝ, ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hF, hfHat1.coeFn_toLp] with ξ h1 h2
    rw [h1, h2]
  have hae_lp : hf2.toLp f =ᵐ[volume] 𝓕⁻ ((hfHat1.toLp fHat : Lp ℂ 1 volume) : ℝ → ℂ) :=
    Lp.ae_eq_fourierInv_of_fourier_eq hS
  have hv : 𝓕⁻ ((hfHat1.toLp fHat : Lp ℂ 1 volume) : ℝ → ℂ) = 𝓕⁻ fHat := by
    ext x
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    refine integral_congr_ae ?_
    filter_upwards [hfHat1.coeFn_toLp] with ξ hξ
    rw [hξ]
  have hae : f =ᵐ[volume] 𝓕⁻ fHat := by
    filter_upwards [hf2.coeFn_toLp, hae_lp] with x hx1 hx2
    rw [← hx1, hx2, hv]
  exact HasFourierTransformL1.of_ae_eq_fourierInv hfHat hf2.aestronglyMeasurable hae

/-- For `f ∈ L²(ℝ)` satisfying `HasFourierTransformL1 f fHat`, the `L²` Fourier transform of `f`
agrees a.e. with `fHat`. -/
theorem HasFourierTransformL1.ae_eq_fourier_toLp {f fHat : ℝ → ℂ}
    (hL1 : HasFourierTransformL1 f fHat) (hf2 : MemLp f 2 volume) :
    (𝓕 (hf2.toLp f) : Lp ℂ 2 volume) =ᵐ[volume] fHat := by
  have hf_top := hL1.1
  have hfHat := hL1.2.1
  have hfHat1 := memLp_one_iff_integrable.mpr hfHat
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hfHat.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq]
  have hu : (hf2.toLp f : 𝓢'(ℝ, ℂ)) = (hf_top.toLp f : 𝓢'(ℝ, ℂ)) := by
    ext ψ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp, hf_top.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [hu, hL1.2.2 hf_top hfHat, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hfHat1.coeFn_toLp] with ξ hξ
  rw [hξ]

/-- Cauchy–Schwarz on a unit interval `(h, h + 1]`: `(∫_{(h, h+1]} ‖g‖) ≤ √(∫_{(h, h+1]} ‖g‖²)`. -/
theorem integral_norm_Ioc_le_sqrt {g : ℝ → ℂ} {h : ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioc h (h + 1)))) :
    (∫ x in Set.Ioc h (h + 1), ‖g x‖) ≤
      Real.sqrt (∫ x in Set.Ioc h (h + 1), ‖g x‖ ^ 2) := by
  have hg1 : IntegrableOn (fun x ↦ ‖g x‖) (Set.Ioc h (h + 1)) volume :=
    (memLp_one_iff_integrable.mp (hg.mono_exponent one_le_two)).norm
  have hg2 : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (Set.Ioc h (h + 1)) volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  set I : ℝ := ∫ x in Set.Ioc h (h + 1), ‖g x‖
  have hconst : IntegrableOn (fun _ : ℝ ↦ I ^ 2) (Set.Ioc h (h + 1)) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hnonneg : 0 ≤ ∫ x in Set.Ioc h (h + 1), (‖g x‖ - I) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun x _ ↦ sq_nonneg _
  have hexp : ∫ x in Set.Ioc h (h + 1), (‖g x‖ - I) ^ 2 =
      (∫ x in Set.Ioc h (h + 1), ‖g x‖ ^ 2) - I ^ 2 := by
    have heq : (fun x : ℝ ↦ (‖g x‖ - I) ^ 2) =
        fun x : ℝ ↦ ‖g x‖ ^ 2 - (2 * I * ‖g x‖ - I ^ 2) := by ext x; ring
    have hsub1 : ∫ x in Set.Ioc h (h + 1), (2 * I * ‖g x‖ - I ^ 2) = I ^ 2 := by
      rw [integral_sub (hg1.const_mul (2 * I)) hconst, integral_const_mul, setIntegral_const,
        smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
      simp only [I]; ring
    have hsub2 := integral_sub hg2 ((hg1.const_mul (2 * I)).sub hconst)
    simp only [Pi.sub_apply] at hsub2
    rw [heq, hsub2, hsub1]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Squared `L²` norm expressed as `∫ x, ‖g x‖ ^ 2 ∂μ`. -/
theorem lp_two_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hin : (‖g‖ ^ 2 : ℝ) = RCLike.re (inner ℂ g g) := norm_sq_eq_re_inner g
  rw [hin, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun b ↦ ?_)
  simp [← Complex.ofReal_pow]

private lemma setIntegral_Ioc_unitAddCircle_norm_sq
    (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) (t : ℝ) :
    (∫ ξ in Set.Ioc t (t + 1), ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) = ‖g‖ ^ 2 := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) =
      AddCircle.haarAddCircle (T := (1 : ℝ)) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [UnitAddCircle.integral_preimage t (fun b : AddCircle (1 : ℝ) ↦ ‖g b‖ ^ 2), hvol]
  exact (lp_two_norm_sq_eq_integral g).symm

private lemma memLp_Ioc_unitAddCircle
    (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) (t : ℝ) :
    MemLp (fun ξ : ℝ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ))) 2
      (volume.restrict (Set.Ioc t (t + 1))) := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) =
      AddCircle.haarAddCircle (T := (1 : ℝ)) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hg_mem : MemLp (⇑g) 2 (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [hvol]; exact Lp.memLp g
  exact hg_mem.comp_measurePreserving (UnitAddCircle.measurePreserving_mk t)

private lemma unitAddCircle_norm_integral_Ioc
    (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) (a : ℝ) :
    IntegrableOn (fun ξ : ℝ ↦ ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖) (Set.Ioc a (a + 1)) volume ∧
      ∫ ξ in Set.Ioc a (a + 1), ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖g‖ := by
  have hm2 := memLp_Ioc_unitAddCircle g a
  have hint1 : IntegrableOn (fun ξ : ℝ ↦ ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖)
      (Set.Ioc a (a + 1)) volume :=
    (memLp_one_iff_integrable.mp (hm2.mono_exponent one_le_two)).norm
  have hcs := integral_norm_Ioc_le_sqrt hm2
  rw [setIntegral_Ioc_unitAddCircle_norm_sq g a, Real.sqrt_sq (norm_nonneg _)] at hcs
  exact ⟨hint1, hcs⟩

private lemma unitAddCircle_neg_norm_integral_Ioc
    (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) (a : ℝ) :
    IntegrableOn (fun ξ : ℝ ↦ ‖g ((-ξ : ℝ) : AddCircle (1 : ℝ))‖)
      (Set.Ioc a (a + 1)) volume ∧
      ∫ ξ in Set.Ioc a (a + 1), ‖g ((-ξ : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖g‖ := by
  let t0 : ℝ := -(a + 1)
  have hset : -Set.Ioc a (a + 1) = Set.Ico t0 (t0 + 1) := by
    ext y; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico, t0]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hset_cc : -Set.Icc t0 (t0 + 1) = Set.Icc a (a + 1) := by
    ext y; simp only [Set.mem_neg, Set.mem_Icc, t0]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hIcc_neg := ((integrableOn_Icc_iff_integrableOn_Ioc).mpr
    (unitAddCircle_norm_integral_Ioc g t0).1).comp_neg
  rw [hset_cc] at hIcc_neg
  have hint1 := hIcc_neg.mono Set.Ioc_subset_Icc_self le_rfl
  have heq : ∫ ξ in Set.Ioc a (a + 1), ‖g ((-ξ : ℝ) : AddCircle (1 : ℝ))‖ =
      ∫ y in Set.Ioc t0 (t0 + 1), ‖g ((y : ℝ) : AddCircle (1 : ℝ))‖ := by
    have h1' : (Set.Ioc a (a + 1)).indicator
        (fun ξ ↦ ‖g ((-ξ : ℝ) : AddCircle (1 : ℝ))‖) =
        fun ξ ↦ (-Set.Ioc a (a + 1)).indicator
          (fun y ↦ ‖g ((y : ℝ) : AddCircle (1 : ℝ))‖) (-ξ) := by
      ext ξ; by_cases hξ : ξ ∈ Set.Ioc a (a + 1)
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem (Set.neg_mem_neg.mpr hξ)]
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem (mt Set.neg_mem_neg.mp hξ)]
    rw [← integral_indicator measurableSet_Ioc, h1', integral_neg_eq_self,
      integral_indicator measurableSet_Ioc.neg, hset, integral_Ico_eq_integral_Ioc]
  exact ⟨hint1, heq.symm ▸ (unitAddCircle_norm_integral_Ioc g t0).2⟩

private lemma iUnion_Ioc_intCast_eq_univ :
    (⋃ ℓ : ℤ, Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
  exact ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
    by push_cast; linarith [Int.le_ceil x]⟩

private lemma pairwiseDisjoint_Ioc_intCast :
    Pairwise fun i j : ℤ ↦
      Disjoint (Set.Ioc (i : ℝ) ((i : ℝ) + 1)) (Set.Ioc (j : ℝ) ((j : ℝ) + 1)) := by
  intro i j hij; wlog hlt : i < j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_iff]; intro ξ ⟨h1, h2⟩
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
  linarith [h1.2, h2.1]

private lemma ae_real_of_ae_unitAddCircle {f g : AddCircle (1 : ℝ) → ℂ}
    (h : f =ᵐ[AddCircle.haarAddCircle (T := (1 : ℝ))] g) :
    (fun ξ : ℝ ↦ f ((ξ : ℝ) : AddCircle (1 : ℝ))) =ᵐ[volume]
      fun ξ : ℝ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ)) := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) =
      AddCircle.haarAddCircle (T := (1 : ℝ)) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hvol] at h
  have h_loc : ∀ ℓ : ℤ,
      ∀ᵐ (ξ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))),
        f ((ξ : ℝ) : AddCircle (1 : ℝ)) = g ((ξ : ℝ) : AddCircle (1 : ℝ)) := fun ℓ ↦
    (UnitAddCircle.measurePreserving_mk (ℓ : ℝ)).quasiMeasurePreserving.ae h
  rw [Filter.EventuallyEq, ae_iff]
  set E : Set ℝ := {ξ : ℝ | ¬ f ((ξ : ℝ) : AddCircle (1 : ℝ)) = g ((ξ : ℝ) : AddCircle (1 : ℝ))}
  have hzero : (volume : Measure ℝ) E ≤
      ∑' ℓ : ℤ, (volume : Measure ℝ) (E ∩ Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) := by
    have hsub : E ⊆ ⋃ ℓ : ℤ, (E ∩ Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) := fun ξ hξ ↦ by
      rcases Set.mem_iUnion.mp (iUnion_Ioc_intCast_eq_univ.symm ▸ Set.mem_univ ξ) with ⟨ℓ, hℓ⟩
      exact Set.mem_iUnion.mpr ⟨ℓ, hξ, hℓ⟩
    exact (measure_mono hsub).trans (measure_iUnion_le _)
  have hterm : ∀ ℓ : ℤ, (volume : Measure ℝ) (E ∩ Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) = 0 :=
    fun ℓ ↦ by rw [← Measure.restrict_apply' measurableSet_Ioc]; exact ae_iff.mp (h_loc ℓ)
  exact le_antisymm (hzero.trans (by simp [hterm])) bot_le

/-- Folds `{ξ : ℝ | M < |ξ|}` onto `Set.Ioi M` by reflecting negative frequencies. -/
theorem setIntegral_abs_gt_eq_Ioi {h : ℝ → ℝ} (hh : Integrable h) (M : ℕ) :
    (∫ ξ in {ξ : ℝ | (M : ℝ) < |ξ|}, h ξ) =
      ∫ ξ in Set.Ioi (M : ℝ), (h ξ + h (-ξ)) := by
  have hsplit : {ξ : ℝ | (M : ℝ) < |ξ|} = Set.Ioi (M : ℝ) ∪ Set.Iio (-(M : ℝ)) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    exact ⟨fun h1 ↦ h1.elim Or.inl fun h2 ↦ Or.inr (by linarith),
      fun h1 ↦ h1.elim Or.inl fun h2 ↦ Or.inr (by linarith)⟩
  have hdisj : Disjoint (Set.Ioi (M : ℝ)) (Set.Iio (-(M : ℝ))) := by
    rw [Set.disjoint_iff]; intro ξ ⟨h1, h2⟩
    simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith [Nat.cast_nonneg (α := ℝ) M]
  rw [hsplit, setIntegral_union hdisj measurableSet_Iio hh.integrableOn hh.integrableOn]
  have hneg : (∫ ξ in Set.Iio (-(M : ℝ)), h ξ) = ∫ ξ in Set.Ioi (M : ℝ), h (-ξ) := by
    have heq : (Set.Iio (-(M : ℝ))).indicator h =
        fun ξ ↦ (Set.Ioi (M : ℝ)).indicator (fun y ↦ h (-y)) (-ξ) := by
      ext ξ; by_cases hξ : ξ ∈ Set.Iio (-(M : ℝ))
      · have hξ' : -ξ ∈ Set.Ioi (M : ℝ) := by simp only [Set.mem_Iio, Set.mem_Ioi] at hξ ⊢; linarith
        simp only [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ', neg_neg]
      · have hξ' : -ξ ∉ Set.Ioi (M : ℝ) := by simp only [Set.mem_Iio, Set.mem_Ioi] at hξ ⊢; linarith
        simp only [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ']
    rw [← integral_indicator measurableSet_Iio, heq, integral_neg_eq_self,
      integral_indicator measurableSet_Ioi]
  rw [hneg, ← integral_add hh.integrableOn (hh.comp_neg).integrableOn]

private lemma iUnion_Ioc_nat_add_eq_Ioi (M : ℕ) :
    (⋃ k : ℕ, Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ)) = Set.Ioi (M : ℝ) := by
  ext ξ; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]; constructor
  · rintro ⟨k, h1, _⟩
    linarith [show (M : ℝ) ≤ ((M + k : ℕ) : ℝ) from by exact_mod_cast Nat.le_add_right M k]
  · intro hξ
    set c : ℕ := Nat.ceil (ξ - (M : ℝ))
    have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr (sub_pos.mpr hξ)
    refine ⟨c - 1, ?_, ?_⟩
    · have hlt : ((c - 1 : ℕ) : ℝ) < ξ - (M : ℝ) := by
        by_contra hle; push Not at hle; exact absurd (Nat.ceil_le.mpr hle) (by omega)
      push_cast; linarith
    · have hle : ξ - (M : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
      rw [← Nat.sub_add_cancel hc_pos] at hle; push_cast at hle ⊢; linarith

private lemma pairwiseDisjoint_Ioc_nat_add (M : ℕ) :
    Pairwise fun i j : ℕ ↦
      Disjoint (Set.Ioc ((M + i : ℕ) : ℝ) ((M + (i + 1) : ℕ) : ℝ))
        (Set.Ioc ((M + j : ℕ) : ℝ) ((M + (j + 1) : ℕ) : ℝ)) := by
  intro i j hij; wlog hlt : i < j
  · exact (this M hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_iff]; intro ξ ⟨h1, h2⟩
  have hle : ((M + (i + 1) : ℕ) : ℝ) ≤ ((M + j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : M + (i + 1) ≤ M + j)
  linarith [h1.2, h2.1]

/-- Decomposes an integral over `Set.Ioi (M : ℝ)` as a `HasSum` over unit intervals
`Set.Ioc (M + k) (M + k + 1)`. -/
theorem setIntegral_Ioi_eq_tsum_Ioc {h : ℝ → ℝ} {M : ℕ}
    (hh : IntegrableOn h (Set.Ioi (M : ℝ)) volume) :
    HasSum (fun k : ℕ ↦ ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ), h ξ)
      (∫ ξ in Set.Ioi (M : ℝ), h ξ) := by
  have hsu := hasSum_integral_iUnion (fun _ : ℕ ↦ measurableSet_Ioc)
    (pairwiseDisjoint_Ioc_nat_add M) (by rwa [iUnion_Ioc_nat_add_eq_Ioi M])
  rwa [iUnion_Ioc_nat_add_eq_Ioi M] at hsu

/-- Distance index of the unit interval `(ℓ, ℓ + 1]` from `0` (`ℓ` for `ℓ ≥ 0`, `-ℓ - 1` for
`ℓ < 0`). -/
def unitIdx (ℓ : ℤ) : ℕ :=
  if 0 ≤ ℓ then ℓ.toNat else (-ℓ - 1).toNat

theorem unitIdx_def (ℓ : ℤ) : unitIdx ℓ = if 0 ≤ ℓ then ℓ.toNat else (-ℓ - 1).toNat := rfl

/-- On `(ℓ, ℓ + 1]`, the distance index `unitIdx ℓ` lower-bounds `|ξ|`. -/
theorem unitIdx_le_abs_of_mem_Ioc {ℓ : ℤ} {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) : (unitIdx ℓ : ℝ) ≤ |ξ| := by
  by_cases h0 : 0 ≤ ℓ
  · have hcast : (unitIdx ℓ : ℝ) = (ℓ : ℝ) := by
      simp only [unitIdx, h0, ↓reduceIte]; exact_mod_cast Int.toNat_of_nonneg h0
    rw [hcast]; exact (le_of_lt hξ.1).trans (le_abs_self ξ)
  · have hneg : 0 ≤ -ℓ - 1 := by omega
    have hcast : (unitIdx ℓ : ℝ) = -(ℓ : ℝ) - 1 := by
      simp only [unitIdx, h0, ↓reduceIte]
      simpa using (by exact_mod_cast Int.toNat_of_nonneg hneg : (((-ℓ - 1).toNat : ℤ) : ℝ) = _)
    rw [hcast]
    have hξ0 : ξ ≤ 0 := by
      have hℓ1 : (ℓ : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : ℓ + 1 ≤ 0)
      linarith [hξ.2]
    rw [abs_of_nonpos hξ0]; linarith [hξ.2]

/-- On `(ℓ, ℓ + 1]`, `(1 + |ξ|) ^ (-s - 1) ≤ (1 + unitIdx ℓ) ^ (-s - 1)` for `s > 0`. -/
theorem unitIdx_rpow_le_on_Ioc {s : ℝ} (hs : 0 < s) {ℓ : ℤ} {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) :
    (1 + |ξ|) ^ (-s - 1) ≤ (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [unitIdx_le_abs_of_mem_Ioc hξ])
    (by linarith)

private lemma unitIdx_nat_add_one (n : ℕ) : unitIdx ((n : ℤ) + 1) = n + 1 := by
  have h0 : 0 ≤ (n : ℤ) + 1 := by omega
  simp only [unitIdx, h0, ↓reduceIte]; omega

private lemma unitIdx_neg_nat_add_one (n : ℕ) : unitIdx (-((n : ℤ) + 1)) = n := by
  have h0 : ¬ 0 ≤ -((n : ℤ) + 1) := by omega
  simp only [unitIdx, h0, ↓reduceIte]; omega

private lemma summable_unitIdx_pos {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ ↦ (1 + (unitIdx ((n : ℤ) + 1) : ℝ)) ^ (-s - 1)) :=
  (summable_add_one_rpow_neg_sub_one hs 1).congr fun n ↦ by
    congr 2; rw [unitIdx_nat_add_one]; push_cast; ring

private lemma summable_unitIdx_neg {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ ↦ (1 + (unitIdx (-((n : ℤ) + 1)) : ℝ)) ^ (-s - 1)) :=
  (summable_add_one_rpow_neg_sub_one hs 0).congr fun n ↦ by rw [unitIdx_neg_nat_add_one]; simp

/-- Summability of `(1 + unitIdx ℓ) ^ (-s - 1)` over `ℓ : ℤ` for `s > 0`. -/
theorem summable_unitIdx_rpow {s : ℝ} (hs : 0 < s) :
    Summable (fun ℓ : ℤ ↦ (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) :=
  Summable.of_add_one_of_neg_add_one (summable_unitIdx_pos hs) (summable_unitIdx_neg hs)

/-- Quantitative bound `∑' ℓ : ℤ, (1 + unitIdx ℓ) ^ (-s - 1) ≤ 2 * (1 + 1 / s)` for `s > 0`. -/
theorem tsum_unitIdx_rpow_le {s : ℝ} (hs : 0 < s) :
    (∑' ℓ : ℤ, (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ≤ 2 * (1 + 1 / s) := by
  let f : ℤ → ℝ := fun ℓ ↦ (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)
  have hhas : HasSum f ((∑' n : ℕ, f (n + 1)) + f 0 + ∑' n : ℕ, f (-(n + 1))) :=
    HasSum.of_add_one_of_neg_add_one (f := f) (summable_unitIdx_pos hs).hasSum
      (summable_unitIdx_neg hs).hasSum
  have h0 : f 0 = 1 := by simp [f, unitIdx]
  have hb1 : (∑' n : ℕ, f ((n : ℤ) + 1)) ≤ 1 / s := by
    have heq : (fun n : ℕ ↦ f ((n : ℤ) + 1)) = fun n : ℕ ↦ (1 + ((1 + n : ℕ) : ℝ)) ^ (-s - 1) :=
      funext fun n ↦ by dsimp [f]; rw [unitIdx_nat_add_one, Nat.add_comm]
    rw [heq]; simpa using tsum_add_one_rpow_le hs le_rfl
  have hb2 : (∑' n : ℕ, f (-((n : ℤ) + 1))) ≤ 1 + 1 / s := by
    have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-s - 1)) := by
      simpa using summable_add_one_rpow_neg_sub_one hs 0
    have heq : (fun n : ℕ ↦ f (-((n : ℤ) + 1))) = fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-s - 1) :=
      funext fun n ↦ by dsimp [f]; rw [unitIdx_neg_nat_add_one]
    rw [heq, hnat.tsum_eq_zero_add]
    simp only [Nat.cast_zero, add_zero, Real.one_rpow]
    have htail : (∑' k : ℕ, (1 + ((k + 1 : ℕ) : ℝ)) ^ (-s - 1)) =
        ∑' k : ℕ, (1 + ((1 + k : ℕ) : ℝ)) ^ (-s - 1) := tsum_congr fun k ↦ by simp [Nat.add_comm]
    rw [htail]
    linarith [show (∑' k : ℕ, (1 + ((1 + k : ℕ) : ℝ)) ^ (-s - 1)) ≤ 1 / s by
      simpa using tsum_add_one_rpow_le hs le_rfl]
  change ∑' ℓ : ℤ, f ℓ ≤ 2 * (1 + 1 / s)
  rw [hhas.tsum_eq]; linarith

/-- Summability of `((1 + unitIdx ℓ) ^ (-s - 1)) ^ 2` over `ℓ : ℤ` for `s > 0`. -/
theorem summable_unitIdx_rpow_sq {s : ℝ} (hs : 0 < s) :
    Summable (fun ℓ : ℤ ↦ ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2) := by
  refine (summable_unitIdx_rpow hs).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun ℓ ↦ ?_
  have h1 : 1 ≤ 1 + (unitIdx ℓ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (unitIdx ℓ)]
  have hle1 : (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + (unitIdx ℓ : ℝ)) (-s - 1)]

private lemma integrable_and_memLp_two_of_unitIoc_bounds {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h (volume : Measure ℝ)) {a : ℤ → ℝ}
    (ha_nn : ∀ ℓ : ℤ, 0 ≤ a ℓ) (ha_sum1 : Summable a)
    (ha_sum2 : Summable (fun ℓ : ℤ ↦ (a ℓ) ^ 2))
    (hbd1 : ∀ ℓ : ℤ, ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ≤ a ℓ)
    (hbd2 : ∀ ℓ : ℤ, ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2 ≤ (a ℓ) ^ 2)
    (hint1_loc : ∀ ℓ : ℤ, IntegrableOn h (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) volume)
    (hint2_loc : ∀ ℓ : ℤ, MemLp h 2 (volume.restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)))) :
    Integrable h volume ∧ MemLp h 2 (volume : Measure ℝ) ∧
      (∫ ξ : ℝ, ‖h ξ‖) ≤ ∑' ℓ : ℤ, a ℓ ∧
      (∫ ξ : ℝ, ‖h ξ‖ ^ 2) ≤ ∑' ℓ : ℤ, (a ℓ) ^ 2 := by
  have hlin1 : ∫⁻ ξ : ℝ, ‖h ξ‖ₑ ∂(volume : Measure ℝ) =
      ∑' ℓ : ℤ, ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ₑ := by
    have hcov := lintegral_iUnion (μ := (volume : Measure ℝ)) (fun _ : ℤ ↦ measurableSet_Ioc)
      pairwiseDisjoint_Ioc_intCast (fun ξ : ℝ ↦ ‖h ξ‖ₑ)
    rwa [iUnion_Ioc_intCast_eq_univ, Measure.restrict_univ] at hcov
  have hle1_enn : ∀ ℓ : ℤ,
      ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ₑ ≤ ENNReal.ofReal (a ℓ) := fun ℓ ↦ by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint1_loc ℓ)]
    exact ENNReal.ofReal_le_ofReal (hbd1 ℓ)
  have hfin1 : ∫⁻ ξ : ℝ, ‖h ξ‖ₑ ∂(volume : Measure ℝ) < ⊤ := by
    rw [hlin1]
    refine (tsum_le_tsum hle1_enn).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum1]
    exact ENNReal.ofReal_lt_top
  have hint1 : Integrable h volume := ⟨hm, hfin1⟩
  have hlin2 : ∫⁻ ξ : ℝ, ENNReal.ofReal (‖h ξ‖ ^ 2) ∂(volume : Measure ℝ) =
      ∑' ℓ : ℤ, ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ENNReal.ofReal (‖h ξ‖ ^ 2) := by
    have hcov := lintegral_iUnion (μ := (volume : Measure ℝ)) (fun _ : ℤ ↦ measurableSet_Ioc)
      pairwiseDisjoint_Ioc_intCast (fun ξ : ℝ ↦ ENNReal.ofReal (‖h ξ‖ ^ 2))
    rwa [iUnion_Ioc_intCast_eq_univ, Measure.restrict_univ] at hcov
  have hle2_enn : ∀ ℓ : ℤ,
      ∫⁻ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ENNReal.ofReal (‖h ξ‖ ^ 2) ≤
        ENNReal.ofReal ((a ℓ) ^ 2) := fun ℓ ↦ by
    have hloc := (memLp_two_iff_integrable_sq_norm (hint2_loc ℓ).aestronglyMeasurable).mp
      (hint2_loc ℓ)
    have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))]
        fun ξ ↦ ‖h ξ‖ ^ 2 := .of_forall fun _ ↦ sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hloc hnonneg]
    exact ENNReal.ofReal_le_ofReal (hbd2 ℓ)
  have hfin2 : ∫⁻ ξ : ℝ, ENNReal.ofReal (‖h ξ‖ ^ 2) ∂(volume : Measure ℝ) < ⊤ := by
    rw [hlin2]
    refine (tsum_le_tsum hle2_enn).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ha_sum2]
    exact ENNReal.ofReal_lt_top
  have hint2_sq : Integrable (fun ξ : ℝ ↦ ‖h ξ‖ ^ 2) volume := by
    refine ⟨hm.norm.pow 2, ?_⟩
    have heq_enorm : (fun ξ : ℝ ↦ ‖‖h ξ‖ ^ 2‖ₑ) = fun ξ ↦ ENNReal.ofReal (‖h ξ‖ ^ 2) :=
      funext fun ξ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [HasFiniteIntegral, heq_enorm] using hfin2
  have hmem2 : MemLp h 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm hm).mpr hint2_sq
  have hsum_int1 : (∫ ξ : ℝ, ‖h ξ‖) ≤ ∑' ℓ : ℤ, a ℓ := by
    have hhas := hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ioc)
      pairwiseDisjoint_Ioc_intCast
      (by rw [iUnion_Ioc_intCast_eq_univ]; exact hint1.norm.integrableOn)
    rw [iUnion_Ioc_intCast_eq_univ, setIntegral_univ] at hhas
    exact hhas.tsum_eq ▸ Summable.tsum_le_tsum hbd1 hhas.summable ha_sum1
  have hsum_int2 : (∫ ξ : ℝ, ‖h ξ‖ ^ 2) ≤ ∑' ℓ : ℤ, (a ℓ) ^ 2 := by
    have hhas := hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ioc)
      pairwiseDisjoint_Ioc_intCast
      (by rw [iUnion_Ioc_intCast_eq_univ]; exact hint2_sq.integrableOn)
    rw [iUnion_Ioc_intCast_eq_univ, setIntegral_univ] at hhas
    exact hhas.tsum_eq ▸ Summable.tsum_le_tsum hbd2 hhas.summable ha_sum2
  exact ⟨hint1, hmem2, hsum_int1, hsum_int2⟩

/-! ### Section 3: Shift-Invariant Spaces (`propo:example-SIS`) -/

/-- Closed shift-invariant space `V_ℤ(φ₁, …, φ_N) ⊆ L²(ℝ)` generated by integer shifts of
`φ₁, …, φ_N`. -/
noncomputable def shiftInvariantSpace {N : ℕ} (φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  Submodule.topologicalClosure
    (Submodule.span ℂ (Set.range fun p : Fin N × ℤ ↦ shiftLp (p.2 : ℝ) (φ p.1)))

theorem shiftInvariantSpace_def {N : ℕ} (φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)) :
    shiftInvariantSpace φ = Submodule.topologicalClosure
      (Submodule.span ℂ (Set.range fun p : Fin N × ℤ ↦ shiftLp (p.2 : ℝ) (φ p.1))) := rfl

/-- Riesz shift basis condition (`\eqref{eq_Q1}`): there exist `A, B > 0` such that
`A ‖c‖_{ℓ²}^2 ≤ ‖∑ i, ∑ k ∈ S, c i k φ_i(· - k)‖₂^2 ≤ B ‖c‖_{ℓ²}^2` for all finite
coefficient arrays `c`. -/
def IsRieszShiftSystem {N : ℕ} (φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧
    ∀ (S : Finset ℤ) (c : Fin N → ℤ → ℂ),
      A * (∑ i : Fin N, ∑ k ∈ S, ‖c i k‖ ^ 2) ≤
        ‖∑ i : Fin N, ∑ k ∈ S, c i k • shiftLp (k : ℝ) (φ i)‖ ^ 2 ∧
      ‖∑ i : Fin N, ∑ k ∈ S, c i k • shiftLp (k : ℝ) (φ i)‖ ^ 2 ≤
        B * (∑ i : Fin N, ∑ k ∈ S, ‖c i k‖ ^ 2)

theorem isRieszShiftSystem_def {N : ℕ} (φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)) (A B : ℝ) :
    IsRieszShiftSystem φ A B =
      (0 < A ∧ 0 < B ∧
        ∀ (S : Finset ℤ) (c : Fin N → ℤ → ℂ),
          A * (∑ i : Fin N, ∑ k ∈ S, ‖c i k‖ ^ 2) ≤
            ‖∑ i : Fin N, ∑ k ∈ S, c i k • shiftLp (k : ℝ) (φ i)‖ ^ 2 ∧
          ‖∑ i : Fin N, ∑ k ∈ S, c i k • shiftLp (k : ℝ) (φ i)‖ ^ 2 ≤
            B * (∑ i : Fin N, ∑ k ∈ S, ‖c i k‖ ^ 2)) := rfl

@[simp, grind =]
theorem isRieszShiftSystem_iff {N : ℕ} {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A B : ℝ} :
    IsRieszShiftSystem φ A B ↔
      0 < A ∧ 0 < B ∧
        ∀ (S : Finset ℤ) (c : Fin N → ℤ → ℂ),
          A * (∑ i : Fin N, ∑ k ∈ S, ‖c i k‖ ^ 2) ≤
            ‖∑ i : Fin N, ∑ k ∈ S, c i k • shiftLp (k : ℝ) (φ i)‖ ^ 2 ∧
          ‖∑ i : Fin N, ∑ k ∈ S, c i k • shiftLp (k : ℝ) (φ i)‖ ^ 2 ≤
            B * (∑ i : Fin N, ∑ k ∈ S, ‖c i k‖ ^ 2) := Iff.rfl

private lemma IsRieszShiftSystem.riesz_bounds_finset {N : ℕ}
    {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A B : ℝ} (hR : IsRieszShiftSystem φ A B)
    (T : Finset (Fin N × ℤ)) (c : Fin N × ℤ → ℂ) :
    A * (∑ p ∈ T, ‖c p‖ ^ 2) ≤ ‖∑ p ∈ T, c p • shiftLp (p.2 : ℝ) (φ p.1)‖ ^ 2 ∧
      ‖∑ p ∈ T, c p • shiftLp (p.2 : ℝ) (φ p.1)‖ ^ 2 ≤ B * (∑ p ∈ T, ‖c p‖ ^ 2) := by
  classical
  let S : Finset ℤ := T.image Prod.snd
  let d : Fin N → ℤ → ℂ := fun i k ↦ if (i, k) ∈ T then c (i, k) else 0
  have hsub : T ⊆ (Finset.univ : Finset (Fin N)) ×ˢ S := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
  have hsum_vec : ∑ p ∈ T, c p • shiftLp (p.2 : ℝ) (φ p.1) =
      ∑ i : Fin N, ∑ k ∈ S, d i k • shiftLp (k : ℝ) (φ i) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
      (Finset.sum_subset hsub fun p _ hp ↦ ?_)
    · simp [d, hp]
    · simp [d, hp]
  have hsum_sq : ∑ p ∈ T, ‖c p‖ ^ 2 = ∑ i : Fin N, ∑ k ∈ S, ‖d i k‖ ^ 2 := by
    rw [← Finset.sum_product']
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
      (Finset.sum_subset hsub fun p _ hp ↦ ?_)
    · simp [d, hp]
    · simp [d, hp]
  rw [hsum_vec, hsum_sq]
  exact hR.2.2 S d

theorem IsRieszShiftSystem.summable_of_summable_sq {N : ℕ}
    {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A B : ℝ} (hR : IsRieszShiftSystem φ A B)
    {c : Fin N → ℤ → ℂ} (hc : Summable fun p : Fin N × ℤ ↦ ‖c p.1 p.2‖ ^ 2) :
    Summable fun p : Fin N × ℤ ↦ c p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hB : 0 < B := hR.2.1
  rcases summable_iff_vanishing_norm.mp hc (ε ^ 2 / B) (div_pos (sq_pos_of_pos hε) hB) with
    ⟨s, hs⟩
  refine ⟨s, fun t ht ↦ ?_⟩
  have hup := (hR.riesz_bounds_finset t (fun p ↦ c p.1 p.2)).2
  have hlt : ∑ p ∈ t, ‖c p.1 p.2‖ ^ 2 < ε ^ 2 / B := by
    have h1 := hs t ht
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  have hsq : ‖∑ p ∈ t, c p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1)‖ ^ 2 < ε ^ 2 := by
    calc ‖∑ p ∈ t, c p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1)‖ ^ 2
        ≤ B * ∑ p ∈ t, ‖c p.1 p.2‖ ^ 2 := hup
      _ < B * (ε ^ 2 / B) := mul_lt_mul_of_pos_left hlt hB
      _ = ε ^ 2 := mul_div_cancel₀ _ hB.ne'
  nlinarith [norm_nonneg (∑ p ∈ t, c p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1))]

theorem IsRieszShiftSystem.hasSum_bounds {N : ℕ}
    {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A B : ℝ} (hR : IsRieszShiftSystem φ A B)
    {c : Fin N → ℤ → ℂ} {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hc : Summable fun p : Fin N × ℤ ↦ ‖c p.1 p.2‖ ^ 2)
    (hf : HasSum (fun p : Fin N × ℤ ↦ c p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1)) f) :
    A * (∑' p : Fin N × ℤ, ‖c p.1 p.2‖ ^ 2) ≤ ‖f‖ ^ 2 ∧
      ‖f‖ ^ 2 ≤ B * (∑' p : Fin N × ℤ, ‖c p.1 p.2‖ ^ 2) := by
  have hL : Tendsto (fun T : Finset (Fin N × ℤ) ↦
      ‖∑ p ∈ T, c p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1)‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) :=
    (hf.norm.pow 2)
  have hR_sum : Tendsto (fun T : Finset (Fin N × ℤ) ↦ ∑ p ∈ T, ‖c p.1 p.2‖ ^ 2) atTop
      (𝓝 (∑' p : Fin N × ℤ, ‖c p.1 p.2‖ ^ 2)) := hc.hasSum
  exact ⟨le_of_tendsto_of_tendsto (hR_sum.const_mul A) hL
    (Eventually.of_forall fun T ↦ (hR.riesz_bounds_finset T (fun p ↦ c p.1 p.2)).1),
    le_of_tendsto_of_tendsto hL (hR_sum.const_mul B)
      (Eventually.of_forall fun T ↦ (hR.riesz_bounds_finset T (fun p ↦ c p.1 p.2)).2)⟩

private lemma mem_span_shiftLp_iff {N : ℕ} {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)}
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : u ∈ Submodule.span ℂ (Set.range fun p : Fin N × ℤ ↦ shiftLp (p.2 : ℝ) (φ p.1))) :
    ∃ (T : Finset (Fin N × ℤ)) (d : Fin N × ℤ → ℂ),
      (∀ p ∉ T, d p = 0) ∧ u = ∑ p ∈ T, d p • shiftLp (p.2 : ℝ) (φ p.1) := by
  classical
  refine Submodule.span_induction (p := fun u _ ↦ ∃ (T : Finset (Fin N × ℤ)) (d : Fin N × ℤ → ℂ),
    (∀ p ∉ T, d p = 0) ∧ u = ∑ p ∈ T, d p • shiftLp (p.2 : ℝ) (φ p.1)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨p, rfl⟩
    refine ⟨{p}, fun q ↦ if q = p then 1 else 0, fun q hq ↦ ?_, by simp⟩
    simp only [Finset.mem_singleton] at hq
    simp [hq]
  · exact ⟨∅, fun _ ↦ 0, fun _ _ ↦ rfl, by simp⟩
  · rintro _ _ _ _ ⟨T₁, d₁, hs₁, rfl⟩ ⟨T₂, d₂, hs₂, rfl⟩
    refine ⟨T₁ ∪ T₂, d₁ + d₂, fun p hp ↦ ?_, ?_⟩
    · simp only [Finset.mem_union, not_or] at hp
      simp [hs₁ p hp.1, hs₂ p hp.2]
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      have ha := Finset.sum_subset (f := fun p : Fin N × ℤ ↦ d₁ p • shiftLp (p.2 : ℝ) (φ p.1))
        (Finset.subset_union_left (s₁ := T₁) (s₂ := T₂)) fun p _ hp ↦ by simp [hs₁ p hp]
      have hb := Finset.sum_subset (f := fun p : Fin N × ℤ ↦ d₂ p • shiftLp (p.2 : ℝ) (φ p.1))
        (Finset.subset_union_right (s₁ := T₁) (s₂ := T₂)) fun p _ hp ↦ by simp [hs₂ p hp]
      rw [ha, hb]
  · rintro a _ _ ⟨T, d, hs, rfl⟩
    refine ⟨T, fun p ↦ a * d p, fun p hp ↦ by simp [hs p hp], ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul]

private lemma norm_sub_le_sqrt_mul_of_hasSum {N : ℕ}
    {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A B : ℝ} (hR : IsRieszShiftSystem φ A B)
    {T : Finset (Fin N × ℤ)} {d₀ : Fin N × ℤ → ℂ} {c₀ : Fin N → ℤ → ℂ}
    {g_n f₀ : Lp ℂ 2 (volume : Measure ℝ)}
    (hd_supp : ∀ p ∉ T, d₀ p = 0)
    (hg_eq : g_n = ∑ p ∈ T, d₀ p • shiftLp (p.2 : ℝ) (φ p.1))
    (hc_sum : Summable fun p : Fin N × ℤ ↦ ‖c₀ p.1 p.2‖ ^ 2)
    (hS_has : HasSum (fun p : Fin N × ℤ ↦ c₀ p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1)) f₀) :
    ‖g_n - f₀‖ ^ 2 ≤ B * ∑' p : Fin N × ℤ, ‖d₀ p - c₀ p.1 p.2‖ ^ 2 := by
  let diff : Fin N → ℤ → ℂ := fun i k ↦ d₀ (i, k) - c₀ i k
  have hu_has : HasSum (fun p : Fin N × ℤ ↦ d₀ p • shiftLp (p.2 : ℝ) (φ p.1)) g_n := by
    rw [hg_eq]
    exact hasSum_sum_of_ne_finset_zero fun p hp ↦ by rw [hd_supp p hp, zero_smul]
  have hhas : HasSum (fun p : Fin N × ℤ ↦ diff p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1))
      (g_n - f₀) :=
    (hu_has.sub hS_has).congr_fun fun ⟨i, k⟩ ↦ sub_smul (d₀ (i, k)) (c₀ i k) _
  have hd_sum : Summable fun p : Fin N × ℤ ↦ ‖d₀ p‖ ^ 2 :=
    summable_of_ne_finset_zero (s := T) fun p hp ↦ by rw [hd_supp p hp, norm_zero, sq, zero_mul]
  have hc_diff : Summable fun p : Fin N × ℤ ↦ ‖diff p.1 p.2‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun ⟨i, k⟩ ↦ ?_)
      ((hd_sum.add hc_sum).mul_left 2)
    have htri : ‖diff i k‖ ^ 2 ≤ (‖d₀ (i, k)‖ + ‖c₀ i k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    nlinarith [sq_nonneg (‖d₀ (i, k)‖ - ‖c₀ i k‖)]
  refine (hR.hasSum_bounds (c := diff) (f := g_n - f₀) hc_diff hhas).2.trans_eq ?_
  congr 2

private lemma shiftInvariant_limit_coeffs {N : ℕ}
    {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A B : ℝ} (hR : IsRieszShiftSystem φ A B)
    {f : Lp ℂ 2 (volume : Measure ℝ)} {g : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    {T : ℕ → Finset (Fin N × ℤ)} {d : ℕ → Fin N × ℤ → ℂ}
    (hd_supp : ∀ n : ℕ, ∀ p ∉ T n, d n p = 0)
    (hg_eq : ∀ n : ℕ, g n = ∑ p ∈ T n, d n p • shiftLp (p.2 : ℝ) (φ p.1))
    (hg_tendsto : Tendsto g atTop (𝓝 f)) :
    ∃ c : Fin N → ℤ → ℂ,
      (Summable fun p : Fin N × ℤ ↦ ‖c p.1 p.2‖ ^ 2) ∧
      HasSum (fun p : Fin N × ℤ ↦ c p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1)) f ∧
      A * (∑' p : Fin N × ℤ, ‖c p.1 p.2‖ ^ 2) ≤ ‖f‖ ^ 2 ∧
      ‖f‖ ^ 2 ≤ B * (∑' p : Fin N × ℤ, ‖c p.1 p.2‖ ^ 2) := by
  classical
  have hu_ex : ∀ n : ℕ, ∃ u : lp (fun _ : Fin N × ℤ ↦ ℂ) 2, ∀ p, u p = d n p := fun n ↦
    ⟨⟨d n, (memℓp_zero ((T n).finite_toSet.subset fun p hp ↦ by
      simpa using mt (hd_supp n p) hp)).of_exponent_ge zero_le⟩, fun _ ↦ rfl⟩
  choose u hu_eq using hu_ex
  have hA : 0 < A := hR.1
  have hu_bound : ∀ n m : ℕ, A * ‖u n - u m‖ ^ 2 ≤ ‖g n - g m‖ ^ 2 := fun n m ↦ by
    have h1 := Finset.sum_subset (f := fun p : Fin N × ℤ ↦ d n p • shiftLp (p.2 : ℝ) (φ p.1))
      (Finset.subset_union_left (s₁ := T n) (s₂ := T m))
      fun p _ hp ↦ by rw [hd_supp n p hp, zero_smul]
    have h2 := Finset.sum_subset (f := fun p : Fin N × ℤ ↦ d m p • shiftLp (p.2 : ℝ) (φ p.1))
      (Finset.subset_union_right (s₁ := T n) (s₂ := T m))
      fun p _ hp ↦ by rw [hd_supp m p hp, zero_smul]
    have hdiff_g : g n - g m =
        ∑ p ∈ T n ∪ T m, (d n p - d m p) • shiftLp (p.2 : ℝ) (φ p.1) := by
      rw [hg_eq n, hg_eq m, h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ (sub_smul _ _ _).symm
    have hdiff_u : ‖u n - u m‖ ^ 2 = ∑ p ∈ T n ∪ T m, ‖d n p - d m p‖ ^ 2 := by
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsq := lp.norm_rpow_eq_tsum hp2 (u n - u m)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] at hsq
      rw [hsq]
      refine (tsum_eq_sum fun p hp ↦ ?_).trans (Finset.sum_congr rfl fun p _ ↦ by
        rw [hu_eq n p, hu_eq m p])
      simp only [Finset.mem_union, not_or] at hp
      rw [hu_eq n p, hu_eq m p, hd_supp n p hp.1, hd_supp m p hp.2, sub_self, norm_zero, sq,
        zero_mul]
    rw [hdiff_g, hdiff_u]
    exact (hR.riesz_bounds_finset (T n ∪ T m) (fun p ↦ d n p - d m p)).1
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hg_tendsto.cauchySeq (Real.sqrt A * ε)
      (mul_pos (Real.sqrt_pos.mpr hA) hε) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn m hm ↦ ?_⟩
    have hdist_g : ‖g n - g m‖ < Real.sqrt A * ε := by
      simpa only [dist_eq_norm] using hN₀ n hn m hm
    have hsq_u : A * ‖u n - u m‖ ^ 2 < A * ε ^ 2 :=
      (hu_bound n m).trans_lt (by
        calc ‖g n - g m‖ ^ 2 < (Real.sqrt A * ε) ^ 2 := by gcongr
          _ = A * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hA.le])
    have hsq_lt : ‖u n - u m‖ ^ 2 < ε ^ 2 := (mul_lt_mul_iff_right₀ hA).mp hsq_u
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u n - u m)]
  obtain ⟨u₀, hu_tendsto⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hB : 0 < B := hR.2.1
  let c : Fin N → ℤ → ℂ := fun i k ↦ u₀ (i, k)
  have hc_sum : Summable fun p : Fin N × ℤ ↦ ‖c p.1 p.2‖ ^ 2 := by
    have hm := (lp.memℓp u₀).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa only [c, ENNReal.toReal_ofNat, Real.rpow_two] using hm
  have hS_ex : Summable fun p : Fin N × ℤ ↦ c p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1) :=
    hR.summable_of_summable_sq (c := c) hc_sum
  obtain ⟨f₀, hS_has⟩ := hS_ex
  have hgn_f0 : ∀ n : ℕ, ‖g n - f₀‖ ≤ Real.sqrt B * ‖u n - u₀‖ := fun n ↦ by
    have hbd := norm_sub_le_sqrt_mul_of_hasSum hR (hd_supp n) (hg_eq n) hc_sum hS_has
    have hnorm_eq : ‖u n - u₀‖ ^ 2 = ∑' p : Fin N × ℤ, ‖d n p - c p.1 p.2‖ ^ 2 := by
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsq := lp.norm_rpow_eq_tsum hp2 (u n - u₀)
      simpa only [c, ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply, hu_eq]
        using hsq
    have hbd' : ‖g n - f₀‖ ^ 2 ≤ B * ‖u n - u₀‖ ^ 2 := hnorm_eq.symm ▸ hbd
    have hsq := Real.sqrt_le_sqrt hbd'
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hB.le, Real.sqrt_sq (norm_nonneg _)] at hsq
  have hg_f0 : Tendsto g atTop (𝓝 f₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hgn_f0 ?_
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hu_tendsto).const_mul (Real.sqrt B)
    rwa [mul_zero] at ht
  have hfeq : f = f₀ := tendsto_nhds_unique hg_tendsto hg_f0
  rw [← hfeq] at hS_has
  exact ⟨c, hc_sum, hS_has, hR.hasSum_bounds (c := c) (f := f) hc_sum hS_has⟩

theorem IsRieszShiftSystem.exists_hasSum_of_mem_shiftInvariantSpace {N : ℕ}
    {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A B : ℝ} (hR : IsRieszShiftSystem φ A B)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ shiftInvariantSpace φ) :
    ∃ c : Fin N → ℤ → ℂ,
      (Summable fun p : Fin N × ℤ ↦ ‖c p.1 p.2‖ ^ 2) ∧
      HasSum (fun p : Fin N × ℤ ↦ c p.1 p.2 • shiftLp (p.2 : ℝ) (φ p.1)) f ∧
      A * (∑' p : Fin N × ℤ, ‖c p.1 p.2‖ ^ 2) ≤ ‖f‖ ^ 2 ∧
      ‖f‖ ^ 2 ≤ B * (∑' p : Fin N × ℤ, ‖c p.1 p.2‖ ^ 2) := by
  classical
  have hmem_clos : f ∈ closure (Submodule.span ℂ
      (Set.range fun p : Fin N × ℤ ↦ shiftLp (p.2 : ℝ) (φ p.1)) :
      Set (Lp ℂ 2 (volume : Measure ℝ))) := hf
  have hseq : ∀ n : ℕ, ∃ g ∈ Submodule.span ℂ
      (Set.range fun p : Fin N × ℤ ↦ shiftLp (p.2 : ℝ) (φ p.1)),
      dist f g < 1 / ((n : ℝ) + 1) := fun n ↦
    Metric.mem_closure_iff.mp hmem_clos (1 / ((n : ℝ) + 1)) (by positivity)
  choose g hg_mem hg_dist using hseq
  choose T d hd_supp hg_eq using fun n ↦ mem_span_shiftLp_iff (hg_mem n)
  have hg_tendsto : Tendsto g atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun n hn ↦ (hg_dist n).trans_le' (by rw [dist_comm]) |>.trans_le ?_⟩
    have hle : (M : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hM.le
  exact shiftInvariant_limit_coeffs hR hd_supp hg_eq hg_tendsto

private lemma unitMultiplier_bounds {φHat : ℝ → ℂ} (hmeas : AEStronglyMeasurable φHat volume)
    {D s : ℝ} (hD : 0 < D) (hs : 0 < s)
    (hbd : ∀ᵐ ξ ∂(volume : Measure ℝ), ‖φHat ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1))
    (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    Integrable (fun ξ : ℝ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ) volume ∧
      MemLp (fun ξ : ℝ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ) 2 (volume : Measure ℝ) ∧
      (∫ ξ : ℝ, ‖g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ‖) ≤
        2 * D * (1 + 1 / s) * ‖g‖ ∧
      (∫ ξ : ℝ, ‖g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ‖ ^ 2) ≤
        2 * D ^ 2 * (1 + 1 / s) * ‖g‖ ^ 2 := by
  let h : ℝ → ℂ := fun ξ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ
  let a : ℤ → ℝ := fun ℓ ↦ D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖g‖
  have hm_g : StronglyMeasurable (fun ξ : ℝ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ))) :=
    (Lp.stronglyMeasurable g).comp_measurable AddCircle.measurable_mk'
  have hm : AEStronglyMeasurable h (volume : Measure ℝ) := hm_g.aestronglyMeasurable.mul hmeas
  have hloc_bd : ∀ ℓ : ℤ, ∀ᵐ ξ ∂((volume : Measure ℝ).restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))),
      ‖h ξ‖ ≤ D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ := by
    intro ℓ
    filter_upwards [ae_restrict_of_ae hbd, ae_restrict_mem measurableSet_Ioc] with ξ hξ1 hξ2
    calc ‖h ξ‖ = ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ * ‖φHat ξ‖ := norm_mul _ _
      _ ≤ ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ * (D * (1 + |ξ|) ^ (-s - 1)) :=
          mul_le_mul_of_nonneg_left hξ1 (norm_nonneg _)
      _ ≤ ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ * (D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (unitIdx_rpow_le_on_Ioc hs hξ2) hD.le) (norm_nonneg _)
      _ = D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ := by ring
  have hint2_loc : ∀ ℓ : ℤ, MemLp h 2 (volume.restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))) := by
    intro ℓ
    refine (memLp_Ioc_unitAddCircle g (ℓ : ℝ)).of_le_mul hm.restrict
      (c := D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ?_
    filter_upwards [hloc_bd ℓ] with ξ hξ
    simpa [mul_comm] using hξ
  have hint1_loc : ∀ ℓ : ℤ, IntegrableOn h (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1)) volume := fun ℓ ↦
    memLp_one_iff_integrable.mp ((hint2_loc ℓ).mono_exponent one_le_two)
  have hbd2 : ∀ ℓ : ℤ, ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2 ≤ (a ℓ) ^ 2 := by
    intro ℓ
    have hg2 := (memLp_two_iff_integrable_sq_norm
      (memLp_Ioc_unitAddCircle g (ℓ : ℝ)).aestronglyMeasurable).mp
      (memLp_Ioc_unitAddCircle g (ℓ : ℝ))
    have hh2 := (memLp_two_iff_integrable_sq_norm (hint2_loc ℓ).aestronglyMeasurable).mp
      (hint2_loc ℓ)
    have hpt : ∀ᵐ ξ ∂((volume : Measure ℝ).restrict (Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1))),
        ‖h ξ‖ ^ 2 ≤ (D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 *
          ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
      filter_upwards [hloc_bd ℓ] with ξ hξ
      have hsq : ‖h ξ‖ ^ 2 ≤
          (D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) * ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hξ 2
      simpa only [mul_pow] using hsq
    calc ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2
        ≤ ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1),
            (D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 *
              ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 :=
          integral_mono_ae hh2 (hg2.const_mul _) hpt
      _ = (D * (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 *
            ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖g ((ξ : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 :=
          integral_const_mul _ _
      _ = (a ℓ) ^ 2 := by
          rw [setIntegral_Ioc_unitAddCircle_norm_sq g (ℓ : ℝ)]
          simp only [a, mul_pow]
  have hbd1 : ∀ ℓ : ℤ, ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ≤ a ℓ := fun ℓ ↦ by
    calc ∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖
        ≤ Real.sqrt (∫ ξ in Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1), ‖h ξ‖ ^ 2) :=
          integral_norm_Ioc_le_sqrt (hint2_loc ℓ)
      _ ≤ Real.sqrt ((a ℓ) ^ 2) := Real.sqrt_le_sqrt (hbd2 ℓ)
      _ = a ℓ := Real.sqrt_sq (by positivity)
  have ha_sum1 : Summable a := by
    simpa [a, mul_assoc] using ((summable_unitIdx_rpow hs).mul_left D).mul_right ‖g‖
  have ha_sum2 : Summable (fun ℓ : ℤ ↦ (a ℓ) ^ 2) := by
    have heq : (fun ℓ : ℤ ↦ (a ℓ) ^ 2) =
        fun ℓ : ℤ ↦ (D ^ 2 * ‖g‖ ^ 2) * ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 := by
      ext ℓ; simp only [a]; ring
    rw [heq]
    exact (summable_unitIdx_rpow_sq hs).mul_left _
  obtain ⟨hint, hmem, hts1, hts2⟩ := integrable_and_memLp_two_of_unitIoc_bounds hm
    (fun ℓ ↦ by positivity) ha_sum1 ha_sum2 hbd1 hbd2 hint1_loc hint2_loc
  have hts1_bd : ∑' ℓ : ℤ, a ℓ ≤ 2 * D * (1 + 1 / s) * ‖g‖ := by
    have heq : ∑' ℓ : ℤ, a ℓ = D * (∑' ℓ : ℤ, (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) * ‖g‖ := by
      simp only [a, tsum_mul_right, tsum_mul_left]
    rw [heq]
    calc D * (∑' ℓ : ℤ, (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) * ‖g‖
        ≤ D * (2 * (1 + 1 / s)) * ‖g‖ := by gcongr; exact tsum_unitIdx_rpow_le hs
      _ = 2 * D * (1 + 1 / s) * ‖g‖ := by ring
  have hts2_bd : ∑' ℓ : ℤ, (a ℓ) ^ 2 ≤ 2 * D ^ 2 * (1 + 1 / s) * ‖g‖ ^ 2 := by
    have heq : ∑' ℓ : ℤ, (a ℓ) ^ 2 =
        (D ^ 2 * ‖g‖ ^ 2) * ∑' ℓ : ℤ, ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 := by
      have hfun : (fun ℓ : ℤ ↦ (a ℓ) ^ 2) =
          fun ℓ : ℤ ↦ (D ^ 2 * ‖g‖ ^ 2) * ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 := by
        ext ℓ; simp only [a]; ring
      rw [hfun, tsum_mul_left]
    have hle_sq : ∑' ℓ : ℤ, ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2 ≤
        ∑' ℓ : ℤ, (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) := by
      refine Summable.tsum_le_tsum (fun ℓ ↦ ?_) (summable_unitIdx_rpow_sq hs)
        (summable_unitIdx_rpow hs)
      have h1 : 1 ≤ 1 + (unitIdx ℓ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (unitIdx ℓ)]
      have hle1 : (1 + (unitIdx ℓ : ℝ)) ^ (-s - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + (unitIdx ℓ : ℝ)) (-s - 1)]
    rw [heq]
    calc (D ^ 2 * ‖g‖ ^ 2) * ∑' ℓ : ℤ, ((1 + (unitIdx ℓ : ℝ)) ^ (-s - 1)) ^ 2
        ≤ (D ^ 2 * ‖g‖ ^ 2) * (2 * (1 + 1 / s)) := by
          gcongr; exact hle_sq.trans (tsum_unitIdx_rpow_le hs)
      _ = 2 * D ^ 2 * (1 + 1 / s) * ‖g‖ ^ 2 := by ring
  exact ⟨hint, hmem, hts1.trans hts1_bd, hts2.trans hts2_bd⟩

private noncomputable def unitMultiplierCLM {φHat : ℝ → ℂ}
    (hmeas : AEStronglyMeasurable φHat volume) {D s : ℝ} (hD : 0 < D) (hs : 0 < s)
    (hbd : ∀ᵐ ξ ∂(volume : Measure ℝ), ‖φHat ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1)) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun g := (unitMultiplier_bounds hmeas hD hs hbd g).2.1.toLp
        (fun ξ : ℝ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ)
      map_add' g₁ g₂ := by
        apply Lp.ext
        have h1 := (unitMultiplier_bounds hmeas hD hs hbd g₁).2.1.coeFn_toLp
        have h2 := (unitMultiplier_bounds hmeas hD hs hbd g₂).2.1.coeFn_toLp
        have h12 := (unitMultiplier_bounds hmeas hD hs hbd (g₁ + g₂)).2.1.coeFn_toLp
        have hadd_c : (⇑(g₁ + g₂) : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ g₁ t + g₂ t := Lp.coeFn_add g₁ g₂
        have hadd_R := Lp.coeFn_add
          ((unitMultiplier_bounds hmeas hD hs hbd g₁).2.1.toLp _)
          ((unitMultiplier_bounds hmeas hD hs hbd g₂).2.1.toLp _)
        filter_upwards [h1, h2, h12, hadd_R, ae_real_of_ae_unitAddCircle hadd_c]
          with ξ hξ1 hξ2 hξ12 hξa hξc
        rw [hξ12, hξa, Pi.add_apply, hξ1, hξ2, hξc, add_mul]
      map_smul' c g := by
        apply Lp.ext
        have h1 := (unitMultiplier_bounds hmeas hD hs hbd g).2.1.coeFn_toLp
        have hc := (unitMultiplier_bounds hmeas hD hs hbd (c • g)).2.1.coeFn_toLp
        have hsm_c : (⇑(c • g) : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ c * g t := by
          filter_upwards [Lp.coeFn_smul c g] with t ht
          simpa [smul_eq_mul] using ht
        have hsm_R := Lp.coeFn_smul c ((unitMultiplier_bounds hmeas hD hs hbd g).2.1.toLp _)
        filter_upwards [h1, hc, hsm_R, ae_real_of_ae_unitAddCircle hsm_c]
          with ξ hξ1 hξc hξs hξcs
        simp only [RingHom.id_apply]
        rw [hξc, hξs, Pi.smul_apply, hξ1, hξcs, smul_eq_mul, mul_assoc] }
    (Real.sqrt (2 * D ^ 2 * (1 + 1 / s))) fun g ↦ by
      have hmem := (unitMultiplier_bounds hmeas hD hs hbd g).2.1
      have hsq := (unitMultiplier_bounds hmeas hD hs hbd g).2.2.2
      have hnorm : ‖hmem.toLp (fun ξ : ℝ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ)‖ ^ 2 ≤
          (Real.sqrt (2 * D ^ 2 * (1 + 1 / s)) * ‖g‖) ^ 2 := by
        rw [lp_two_norm_sq_eq_integral]
        have heq : ∫ ξ : ℝ, ‖hmem.toLp
            (fun ξ : ℝ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ) ξ‖ ^ 2 =
            ∫ ξ : ℝ, ‖g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ‖ ^ 2 :=
          integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
        rw [heq, mul_pow, Real.sq_sqrt (by positivity)]
        exact hsq
      have hle := Real.sqrt_le_sqrt hnorm
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hle

private lemma unitMultiplierCLM_coeFn {φHat : ℝ → ℂ} (hmeas : AEStronglyMeasurable φHat volume)
    {D s : ℝ} (hD : 0 < D) (hs : 0 < s)
    (hbd : ∀ᵐ ξ ∂(volume : Measure ℝ), ‖φHat ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1))
    (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    ((unitMultiplierCLM hmeas hD hs hbd g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ g ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat ξ :=
  (unitMultiplier_bounds hmeas hD hs hbd g).2.1.coeFn_toLp

/-- The shift-invariant signal class `\mathcal{C}_{\mathbb{Z}}(A, B, D, s)` (`\eqref{eq:SIS}`,
`\eqref{eq_Q1}`, `\eqref{eq_Q2}`): signals `f ∈ L²(ℝ)` with `‖f‖₂ ≤ 1` lying in
`shiftInvariantSpace φ` for some `N`-tuple of `L²` generators satisfying the Riesz shift bounds
with constants `A, B > 0` and Fourier decay envelope `‖\hat{φ}_i(ξ)‖ ≤ D (1 + |ξ|)^{-s-1}`. -/
def ShiftInvariantClass (N : ℕ) (A B D s : ℝ) : Set (ℝ → ℂ) :=
  {f | 0 < A ∧ 0 < B ∧ 0 < D ∧ 0 < s ∧
    ∃ (φ : Fin N → ℝ → ℂ) (hφ : ∀ i : Fin N, MemLp (φ i) 2 (volume : Measure ℝ)),
      IsRieszShiftSystem (fun i ↦ (hφ i).toLp (φ i)) A B ∧
      (∀ i : Fin N, ∀ᵐ ξ ∂(volume : Measure ℝ),
        ‖((𝓕 ((hφ i).toLp (φ i)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤
          D * (1 + |ξ|) ^ (-s - 1)) ∧
      ∃ hf2 : MemLp f 2 (volume : Measure ℝ),
        hf2.toLp f ∈ shiftInvariantSpace (fun i ↦ (hφ i).toLp (φ i)) ∧ ‖hf2.toLp f‖ ≤ 1}

theorem mem_shiftInvariantClass_iff {N : ℕ} {A B D s : ℝ} {f : ℝ → ℂ} :
    f ∈ ShiftInvariantClass N A B D s ↔
      0 < A ∧ 0 < B ∧ 0 < D ∧ 0 < s ∧
        ∃ (φ : Fin N → ℝ → ℂ) (hφ : ∀ i : Fin N, MemLp (φ i) 2 (volume : Measure ℝ)),
          IsRieszShiftSystem (fun i ↦ (hφ i).toLp (φ i)) A B ∧
          (∀ i : Fin N, ∀ᵐ ξ ∂(volume : Measure ℝ),
            ‖((𝓕 ((hφ i).toLp (φ i)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤
              D * (1 + |ξ|) ^ (-s - 1)) ∧
          ∃ hf2 : MemLp f 2 (volume : Measure ℝ),
            hf2.toLp f ∈ shiftInvariantSpace (fun i ↦ (hφ i).toLp (φ i)) ∧
            ‖hf2.toLp f‖ ≤ 1 := Iff.rfl

private lemma exists_addCircle_fourier_of_summable_sq {c : ℤ → ℂ}
    (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    ∃ g : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))),
      ‖g‖ ^ 2 = ∑' k : ℤ, ‖c k‖ ^ 2 ∧
      HasSum (fun k : ℤ ↦ c k • fourierLp (T := (1 : ℝ)) 2 (-k)) g := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hneg : Memℓp (fun n : ℤ ↦ c (-n)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hcomp : Summable (fun n : ℤ ↦ ‖c (-n)‖ ^ 2) := hc.comp_injective neg_injective
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hcomp
  let coeff : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨fun n : ℤ ↦ c (-n), hneg⟩
  let g : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    (fourierBasis (T := (1 : ℝ))).repr.symm coeff
  refine ⟨g, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsq := lp.norm_rpow_eq_tsum hp2 coeff
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
    rw [hsq]
    exact (Equiv.neg ℤ).tsum_eq (fun k ↦ ‖c k‖ ^ 2)
  · have hrep := (fourierBasis (T := (1 : ℝ))).hasSum_repr g
    have hcoeff : ∀ n : ℤ, ((fourierBasis (T := (1 : ℝ))).repr g) n = c (-n) := fun n ↦ by
      simp only [g, LinearIsometryEquiv.apply_symm_apply]; rfl
    have hrep' : HasSum (fun n : ℤ ↦ c (-n) • fourierLp (T := (1 : ℝ)) 2 n) g :=
      hrep.congr_fun fun n ↦ by rw [← hcoeff n, ← coe_fourierBasis]
    let F : ℤ → Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
      fun k ↦ c k • fourierLp (T := (1 : ℝ)) 2 (-k)
    have hrep'' : HasSum (F ∘ ⇑(Equiv.neg ℤ)) g :=
      hrep'.congr_fun fun n ↦ by simp [F]
    exact ((Equiv.neg ℤ).hasSum_iff (f := F) (a := g)).mp hrep''

private lemma shiftInvariant_fiber_fourier {D s : ℝ} (hD : 0 < D) (hs : 0 < s)
    (φi : Lp ℂ 2 (volume : Measure ℝ))
    (hbdi : ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 φi : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1))
    (ci : ℤ → ℂ) (cHat_i : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))))
    (hcHat_has : HasSum (fun k : ℤ ↦ ci k • fourierLp (T := (1 : ℝ)) 2 (-k)) cHat_i)
    (hf_fib : Summable fun k : ℤ ↦ ci k • shiftLp (k : ℝ) φi) :
    unitMultiplierCLM (Lp.aestronglyMeasurable (𝓕 φi)) hD hs hbdi cHat_i =
      𝓕 (∑' k : ℤ, ci k • shiftLp (k : ℝ) φi) := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let T_i := unitMultiplierCLM (Lp.aestronglyMeasurable (𝓕 φi)) hD hs hbdi
  have hT_has : HasSum
      (fun k : ℤ ↦ ci k • T_i (fourierLp (T := (1 : ℝ)) 2 (-k))) (T_i cHat_i) :=
    (hcHat_has.map T_i T_i.continuous).congr_fun fun k ↦ (T_i.map_smul _ _).symm
  have hF_has : HasSum (fun k : ℤ ↦ ci k • 𝓕 (shiftLp (k : ℝ) φi))
      (𝓕 (∑' k : ℤ, ci k • shiftLp (k : ℝ) φi)) :=
    (hf_fib.hasSum.map (Lp.fourierTransformₗᵢ ℝ ℂ)
      (Lp.fourierTransformₗᵢ ℝ ℂ).continuous).congr_fun fun k ↦
      ((Lp.fourierTransformₗᵢ ℝ ℂ).map_smul _ _).symm
  have hterm_eq : ∀ k : ℤ,
      T_i (fourierLp (T := (1 : ℝ)) 2 (-k)) = 𝓕 (shiftLp (k : ℝ) φi) := fun k ↦ by
    apply Lp.ext
    have h1' := unitMultiplierCLM_coeFn (Lp.aestronglyMeasurable (𝓕 φi)) hD hs hbdi
      (fourierLp (T := (1 : ℝ)) 2 (-k))
    have hfour_R := ae_real_of_ae_unitAddCircle (coeFn_fourierLp (T := (1 : ℝ)) 2 (-k))
    filter_upwards [h1', hfour_R, coeFn_fourier_shiftLp (k : ℝ) φi] with ξ ha hb hc
    have hmod : fourier (T := (1 : ℝ)) (-k) ((ξ : ℝ) : AddCircle (1 : ℝ)) =
        modulateFun (k : ℝ) ξ := by
      rw [fourier_coe_apply, modulateFun]; congr 1; push_cast; ring
    change (T_i (fourierLp (T := (1 : ℝ)) 2 (-k)) : ℝ → ℂ) ξ = _
    rw [ha, hb, hmod, hc]
  exact (hT_has.congr_fun fun k ↦ by rw [hterm_eq k]).unique hF_has

private lemma shiftInvariant_fourier_coeffs {N : ℕ} {D s : ℝ}
    (hD : 0 < D) (hs : 0 < s) {φLp : Fin N → Lp ℂ 2 (volume : Measure ℝ)}
    (hbd : ∀ i : Fin N, ∀ᵐ ξ ∂(volume : Measure ℝ),
      ‖((𝓕 (φLp i) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ D * (1 + |ξ|) ^ (-s - 1))
    {c : Fin N → ℤ → ℂ} (hc_sum : Summable fun p : Fin N × ℤ ↦ ‖c p.1 p.2‖ ^ 2)
    {fLp : Lp ℂ 2 (volume : Measure ℝ)}
    (hf_hasSum : HasSum (fun p : Fin N × ℤ ↦ c p.1 p.2 • shiftLp (p.2 : ℝ) (φLp p.1)) fLp) :
    ∃ cHat : Fin N → Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))),
      (∑ i : Fin N, ‖cHat i‖ ^ 2 = ∑' p : Fin N × ℤ, ‖c p.1 p.2‖ ^ 2) ∧
      Integrable (fun ξ : ℝ ↦ ∑ i : Fin N, (cHat i : AddCircle (1 : ℝ) → ℂ)
        ((ξ : ℝ) : AddCircle (1 : ℝ)) *
        ((𝓕 (φLp i) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) volume ∧
      ((𝓕 fLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ : ℝ ↦ ∑ i : Fin N, (cHat i : AddCircle (1 : ℝ) → ℂ)
          ((ξ : ℝ) : AddCircle (1 : ℝ)) *
          ((𝓕 (φLp i) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hc_i_sum : ∀ i : Fin N, Summable (fun k : ℤ ↦ ‖c i k‖ ^ 2) := fun i ↦
    have hcomp : Summable ((fun p : Fin N × ℤ ↦ ‖c p.1 p.2‖ ^ 2) ∘ fun k : ℤ ↦ (i, k)) :=
      hc_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
    hcomp
  choose cHat hcHat_norm_sq hcHat_hasSum using
    fun i : Fin N ↦ exists_addCircle_fourier_of_summable_sq (hc_i_sum i)
  have hf_fiber : ∀ i : Fin N,
      Summable (fun k : ℤ ↦ c i k • shiftLp (k : ℝ) (φLp i)) := fun i ↦
    have hcomp : Summable
        ((fun p : Fin N × ℤ ↦ c p.1 p.2 • shiftLp (p.2 : ℝ) (φLp p.1)) ∘ fun k : ℤ ↦ (i, k)) :=
      hf_hasSum.summable.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
    hcomp
  have hf_sum_i : ∑ i : Fin N, ∑' k : ℤ, c i k • shiftLp (k : ℝ) (φLp i) = fLp := by
    have hhas := HasSum.prod_fiberwise
      (f := fun p : Fin N × ℤ ↦ c p.1 p.2 • shiftLp (p.2 : ℝ) (φLp p.1))
      hf_hasSum fun i : Fin N ↦ (hf_fiber i).hasSum
    exact (hasSum_fintype _).unique hhas
  have hM_map : ∀ i : Fin N,
      unitMultiplierCLM (Lp.aestronglyMeasurable (𝓕 (φLp i))) hD hs (hbd i) (cHat i) =
        𝓕 (∑' k : ℤ, c i k • shiftLp (k : ℝ) (φLp i)) := fun i ↦
    shiftInvariant_fiber_fourier hD hs (φLp i) (hbd i) (c i) (cHat i) (hcHat_hasSum i)
      (hf_fiber i)
  refine ⟨cHat, ?_, ?_, ?_⟩
  · have hsum_tot := HasSum.prod_fiberwise (f := fun p : Fin N × ℤ ↦ ‖c p.1 p.2‖ ^ 2)
      hc_sum.hasSum fun i : Fin N ↦ (hc_i_sum i).hasSum
    calc ∑ i : Fin N, ‖cHat i‖ ^ 2 = ∑ i : Fin N, ∑' k : ℤ, ‖c i k‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ hcHat_norm_sq i
      _ = ∑' p : Fin N × ℤ, ‖c p.1 p.2‖ ^ 2 := (hasSum_fintype _).unique hsum_tot
  · exact integrable_finsetSum Finset.univ fun i _ ↦
      (unitMultiplier_bounds (Lp.aestronglyMeasurable (𝓕 (φLp i))) hD hs (hbd i) (cHat i)).1
  · let T_i : Fin N → Lp ℂ 2 (volume : Measure ℝ) := fun i ↦
      unitMultiplierCLM (Lp.aestronglyMeasurable (𝓕 (φLp i))) hD hs (hbd i) (cHat i)
    have hsum_F : (𝓕 fLp : Lp ℂ 2 (volume : Measure ℝ)) = ∑ i : Fin N, T_i i := by
      rw [← hf_sum_i]
      change (Lp.fourierTransformₗᵢ ℝ ℂ)
        (∑ i : Fin N, ∑' k : ℤ, c i k • shiftLp (k : ℝ) (φLp i)) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hM_map i).symm
    rw [hsum_F]
    have hae_i : ∀ i : Fin N, ((T_i i : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ (cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ)) *
          ((𝓕 (φLp i) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ :=
      fun i ↦ unitMultiplierCLM_coeFn (Lp.aestronglyMeasurable (𝓕 (φLp i))) hD hs (hbd i) (cHat i)
    have hfin_sum : ∀ S : Finset (Fin N),
        ((∑ i ∈ S, T_i i : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun ξ ↦ ∑ i ∈ S, ((T_i i : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
      intro S
      induction S using Finset.induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ
        rw [Finset.sum_empty, Finset.sum_empty]
        exact hξ
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (T_i a) (∑ i ∈ s, T_i i), ih] with ξ h1' h2'
        rw [h1', Pi.add_apply, h2', Finset.sum_insert ha]
    filter_upwards [hfin_sum Finset.univ, ae_all_iff.mpr hae_i] with ξ h1' h2'
    exact h1'.trans (Finset.sum_congr rfl fun i _ ↦ h2' i)

/-- **Proposition `propo:example-SIS`**: Every signal `f ∈ ShiftInvariantClass N A B D s` has
`L¹` Fourier transform `fHat` satisfying `HasFourierTransformL1 f fHat` and approximate bandwidth
`HasApproxBandwidth fHat Ω θ` whenever
`(Real.sqrt (N / A) * (2 * D / (s * θ))) ^ (1 / s) ≤ (⌊Ω⌋ : ℝ)`. -/
theorem hasApproxBandwidth_shiftInvariant {N : ℕ} {A B D s θ Ω : ℝ} {f : ℝ → ℂ}
    (hf : f ∈ ShiftInvariantClass N A B D s) (hθ : 0 < θ)
    (hΩ : (Real.sqrt ((N : ℝ) / A) * (2 * D / (s * θ))) ^ (1 / s) ≤ (⌊Ω⌋ : ℝ)) :
    ∃ fHat : ℝ → ℂ, HasFourierTransformL1 f fHat ∧ HasApproxBandwidth fHat Ω θ := by
  rcases hf with ⟨hA, hB, hD, hs, φ, hφ, hR, hbd, hf2, hf_mem, hf_norm⟩
  by_cases hN0 : N = 0
  · subst hN0
    have hV_bot : shiftInvariantSpace (fun i : Fin 0 ↦ (hφ i).toLp (φ i)) = ⊥ := by
      rw [shiftInvariantSpace_def]
      have hemp : (Set.range fun p : Fin 0 × ℤ ↦
          shiftLp (p.2 : ℝ) ((hφ p.1).toLp (φ p.1))) = ∅ := by
        ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun p ↦ Fin.elim0 p.1
      rw [hemp, Submodule.span_empty]; ext x
      change x ∈ closure ((⊥ : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))) : Set _) ↔ x = 0
      rw [Submodule.bot_coe, isClosed_singleton.closure_eq, Set.mem_singleton_iff]
    rw [hV_bot, Submodule.mem_bot] at hf_mem
    have hf_ae : f =ᵐ[volume] 0 := by
      filter_upwards [hf2.coeFn_toLp, show (hf2.toLp f : ℝ → ℂ) =ᵐ[volume] 0 by
        rw [hf_mem]; exact Lp.coeFn_zero _ _ _] with x hx1 hx2
      rw [← hx1, hx2]
    have hf0_inv : (𝓕⁻ (0 : ℝ → ℂ) : ℝ → ℂ) = 0 := by ext x; simp [Real.fourierInv_eq]
    refine ⟨0, HasFourierTransformL1.of_ae_eq_fourierInv (integrable_zero _ _ _)
      hf2.aestronglyMeasurable ?_, ⟨integrable_zero _ _ _, by simp [hθ.le]⟩⟩
    simpa only [hf0_inv] using hf_ae
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hsqrt_pos : (0 : ℝ) < Real.sqrt ((N : ℝ) / A) :=
      Real.sqrt_pos.mpr (div_pos hN_rpos hA)
    have hrhs_pos : 0 < (Real.sqrt ((N : ℝ) / A) * (2 * D / (s * θ))) ^ (1 / s) :=
      Real.rpow_pos_of_pos (mul_pos hsqrt_pos (div_pos (mul_pos two_pos hD) (mul_pos hs hθ))) _
    have hfloor_int : (1 : ℤ) ≤ ⌊Ω⌋ := Int.cast_pos.mp (hrhs_pos.trans_le hΩ)
    let M : ℕ := ⌊Ω⌋.toNat
    have hM : 1 ≤ M := by omega
    have hM_cast : (M : ℝ) = (⌊Ω⌋ : ℝ) := by
      simp only [M]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊Ω⌋)
    have hM_le_Ω : (M : ℝ) ≤ Ω := hM_cast.symm ▸ Int.floor_le Ω
    obtain ⟨c, hc_sum, hf_hasSum, hR_low, _⟩ :=
      hR.exists_hasSum_of_mem_shiftInvariantSpace hf_mem
    let φLp : Fin N → Lp ℂ 2 (volume : Measure ℝ) := fun i ↦ (hφ i).toLp (φ i)
    let φHat : Fin N → ℝ → ℂ := fun i ↦ ((𝓕 (φLp i) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
    obtain ⟨cHat, hcHat_tot, hfHat_int, hfHat_lp⟩ :=
      shiftInvariant_fourier_coeffs hD hs hbd hc_sum hf_hasSum
    let fHat : ℝ → ℂ := fun ξ ↦
      ∑ i : Fin N, (cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat i ξ
    refine ⟨fHat, hasFourierTransformL1_of_memLp_two hf2 hfHat_int hfHat_lp, hfHat_int, ?_⟩
    let maj : ℝ → ℝ := fun ξ ↦
      ∑ i : Fin N, ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ))‖ *
        (D * (1 + |ξ|) ^ (-s - 1))
    have hmaj_int : Integrable maj volume := by
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hmeas_env : AEStronglyMeasurable
          (fun ξ : ℝ ↦ ((D * (1 + |ξ|) ^ (-s - 1) : ℝ) : ℂ)) volume :=
        (Complex.continuous_ofReal.comp (continuous_const.mul
          ((continuous_const.add continuous_abs).rpow_const fun ξ ↦
            Or.inl (by dsimp; linarith [abs_nonneg ξ])))).aestronglyMeasurable
      have h_int_real : Integrable
          (fun ξ : ℝ ↦ (cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ)) *
            ((D * (1 + |ξ|) ^ (-s - 1) : ℝ) : ℂ)) volume :=
        (unitMultiplier_bounds (φHat := fun ξ : ℝ ↦ ((D * (1 + |ξ|) ^ (-s - 1) : ℝ) : ℂ))
          hmeas_env hD hs (.of_forall fun ξ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hD.le
              (Real.rpow_nonneg (by positivity) _))]) (cHat i)).1
      refine h_int_real.norm.congr (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hD.le (Real.rpow_nonneg (by positivity) _))]
    have hbd_all : ∀ᵐ ξ ∂(volume : Measure ℝ), ‖fHat ξ‖ ≤ maj ξ := by
      filter_upwards [ae_all_iff.mpr hbd] with ξ hξ
      calc ‖fHat ξ‖
          ≤ ∑ i : Fin N,
              ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ)) * φHat i ξ‖ :=
            norm_sum_le _ _
        _ = ∑ i : Fin N,
              ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ))‖ * ‖φHat i ξ‖ :=
            Finset.sum_congr rfl fun i _ ↦ norm_mul _ _
        _ ≤ maj ξ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hξ i) (norm_nonneg _)
    have hmono12 : ∫ ξ in {ξ : ℝ | Ω < |ξ|}, ‖fHat ξ‖ ≤
        ∫ ξ in Set.Ioi (M : ℝ), (maj ξ + maj (-ξ)) := by
      calc ∫ ξ in {ξ : ℝ | Ω < |ξ|}, ‖fHat ξ‖
          ≤ ∫ ξ in {ξ : ℝ | (M : ℝ) < |ξ|}, ‖fHat ξ‖ :=
            setIntegral_mono_set hfHat_int.norm.integrableOn
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ hξ ↦ lt_of_le_of_lt hM_le_Ω hξ)
        _ ≤ ∫ ξ in {ξ : ℝ | (M : ℝ) < |ξ|}, maj ξ :=
            setIntegral_mono_ae hfHat_int.norm.integrableOn hmaj_int.integrableOn hbd_all
        _ = ∫ ξ in Set.Ioi (M : ℝ), (maj ξ + maj (-ξ)) := setIntegral_abs_gt_eq_Ioi hmaj_int M
    have hhas_tail := setIntegral_Ioi_eq_tsum_Ioc (M := M)
      (hmaj_int.add hmaj_int.comp_neg).integrableOn
    have hk_bd : ∀ k : ℕ,
        ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ), (maj ξ + maj (-ξ)) ≤
          2 * D * (∑ i : Fin N, ‖cHat i‖) * (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) := fun k ↦ by
      let a0 : ℝ := ((M + k : ℕ) : ℝ)
      let sIoc : Set ℝ := Set.Ioc a0 (a0 + 1)
      let gsum : ℝ → ℝ := fun ξ ↦ ∑ i : Fin N,
        (‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ))‖ +
         ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((-ξ : ℝ) : AddCircle (1 : ℝ))‖)
      rw [show Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ) = sIoc by
        simp [sIoc, a0, Nat.cast_add, add_assoc]]
      have hpt : ∀ ξ ∈ sIoc, maj ξ + maj (-ξ) ≤ (D * (1 + a0) ^ (-s - 1)) * gsum ξ := by
        intro ξ hξ
        have hrpow_le : (1 + |ξ|) ^ (-s - 1) ≤ (1 + a0) ^ (-s - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by
            rw [abs_of_nonneg (by linarith [hξ.1, show (0 : ℝ) ≤ a0 by positivity])]
            linarith [hξ.1]) (by linarith)
        change (∑ i : Fin N, ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ))‖ *
            (D * (1 + |ξ|) ^ (-s - 1))) +
          (∑ i : Fin N, ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((-ξ : ℝ) : AddCircle (1 : ℝ))‖ *
            (D * (1 + |-ξ|) ^ (-s - 1))) ≤ _
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hD.le)
          (norm_nonneg ((cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ))))
        have h2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hD.le)
          (norm_nonneg ((cHat i : AddCircle (1 : ℝ) → ℂ) ((-ξ : ℝ) : AddCircle (1 : ℝ))))
        rw [abs_neg] at *; linarith
      have hterm_int : ∀ i : Fin N, IntegrableOn (fun ξ : ℝ ↦
            ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ))‖ +
            ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((-ξ : ℝ) : AddCircle (1 : ℝ))‖) sIoc volume :=
        fun i ↦ (unitAddCircle_norm_integral_Ioc (cHat i) a0).1.add
          (unitAddCircle_neg_norm_integral_Ioc (cHat i) a0).1
      have hg_int : IntegrableOn gsum sIoc volume :=
        integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
      calc ∫ ξ in sIoc, (maj ξ + maj (-ξ))
          ≤ ∫ ξ in sIoc, (D * (1 + a0) ^ (-s - 1)) * gsum ξ :=
            integral_mono_ae ((hmaj_int.add hmaj_int.comp_neg).integrableOn) (hg_int.const_mul _)
              (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
        _ = (D * (1 + a0) ^ (-s - 1)) * ∑ i : Fin N,
              ((∫ ξ in sIoc, ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((ξ : ℝ) : AddCircle (1 : ℝ))‖) +
               ∫ ξ in sIoc, ‖(cHat i : AddCircle (1 : ℝ) → ℂ) ((-ξ : ℝ) : AddCircle (1 : ℝ))‖) := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ integral_add
              (unitAddCircle_norm_integral_Ioc (cHat i) a0).1
              (unitAddCircle_neg_norm_integral_Ioc (cHat i) a0).1
        _ ≤ (D * (1 + a0) ^ (-s - 1)) * ∑ i : Fin N, (‖cHat i‖ + ‖cHat i‖) := by
            gcongr with i
            · exact (unitAddCircle_norm_integral_Ioc (cHat i) a0).2
            · exact (unitAddCircle_neg_norm_integral_Ioc (cHat i) a0).2
        _ = 2 * D * (∑ i : Fin N, ‖cHat i‖) * (1 + a0) ^ (-s - 1) := by
            simp_rw [← two_mul, ← Finset.mul_sum]; ring
    have htsum_tail : ∫ ξ in Set.Ioi (M : ℝ), (maj ξ + maj (-ξ)) ≤
        2 * D * (∑ i : Fin N, ‖cHat i‖) * ((1 / s) * (M : ℝ) ^ (-s)) := by
      calc ∫ ξ in Set.Ioi (M : ℝ), (maj ξ + maj (-ξ))
          = ∑' k : ℕ, ∫ ξ in Set.Ioc ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ),
              (maj ξ + maj (-ξ)) := hhas_tail.tsum_eq.symm
        _ ≤ ∑' k : ℕ, 2 * D * (∑ i : Fin N, ‖cHat i‖) * (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) :=
            Summable.tsum_le_tsum hk_bd hhas_tail.summable
              ((summable_add_one_rpow_neg_sub_one hs M).mul_left _)
        _ = 2 * D * (∑ i : Fin N, ‖cHat i‖) * ∑' k : ℕ, (1 + ((M + k : ℕ) : ℝ)) ^ (-s - 1) :=
            tsum_mul_left
        _ ≤ 2 * D * (∑ i : Fin N, ‖cHat i‖) * ((1 / s) * (M : ℝ) ^ (-s)) := by
            gcongr; exact tsum_add_one_rpow_le hs hM
    have hcs_bd : ∑ i : Fin N, ‖cHat i‖ ≤ Real.sqrt ((N : ℝ) / A) := by
      have hcs_fin := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin N))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖cHat i‖)
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, one_mul] at hcs_fin
      have hc_tot : ∑ i : Fin N, ‖cHat i‖ ^ 2 ≤ 1 / A :=
        hcHat_tot ▸ (le_div_iff₀' hA).mpr (hR_low.trans (by nlinarith [norm_nonneg (hf2.toLp f)]))
      calc ∑ i : Fin N, ‖cHat i‖ ≤ Real.sqrt N * Real.sqrt (∑ i : Fin N, ‖cHat i‖ ^ 2) := hcs_fin
        _ ≤ Real.sqrt N * Real.sqrt (1 / A) := by gcongr
        _ = Real.sqrt ((N : ℝ) / A) := by rw [← Real.sqrt_mul (Nat.cast_nonneg N), mul_one_div]
    have hM_pow_bd : (M : ℝ) ^ (-s) ≤ θ / (Real.sqrt ((N : ℝ) / A) * (2 * D / s)) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hB_pos : 0 < Real.sqrt ((N : ℝ) / A) * (2 * D / (s * θ)) :=
        mul_pos hsqrt_pos (div_pos (mul_pos two_pos hD) (mul_pos hs hθ))
      have hrpow := Real.rpow_le_rpow hrhs_pos.le (hM_cast ▸ hΩ) hs.le
      rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hs.ne', Real.rpow_one] at hrpow
      rw [Real.rpow_neg hM_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hM_pos s)
        (div_pos hθ (mul_pos hsqrt_pos (div_pos (mul_pos two_pos hD) hs)))]
      calc (θ / (Real.sqrt ((N : ℝ) / A) * (2 * D / s)))⁻¹
          = Real.sqrt ((N : ℝ) / A) * (2 * D / (s * θ)) := by
            field_simp [hθ.ne', hs.ne', hD.ne', hsqrt_pos.ne']
        _ ≤ (M : ℝ) ^ s := hrpow
    calc ∫ ξ in {ξ : ℝ | Ω < |ξ|}, ‖fHat ξ‖ ≤ ∫ ξ in Set.Ioi (M : ℝ), (maj ξ + maj (-ξ)) := hmono12
      _ ≤ 2 * D * (∑ i : Fin N, ‖cHat i‖) * ((1 / s) * (M : ℝ) ^ (-s)) := htsum_tail
      _ ≤ 2 * D * Real.sqrt ((N : ℝ) / A) *
            ((1 / s) * (θ / (Real.sqrt ((N : ℝ) / A) * (2 * D / s)))) := by gcongr
      _ = θ := by field_simp [hsqrt_pos.ne', hs.ne', hD.ne']

end Papers.arxiv_2412_12994
