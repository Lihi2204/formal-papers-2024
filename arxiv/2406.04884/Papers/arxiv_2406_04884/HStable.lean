module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Stability of stationary states for mean field models with
   multichromatic interaction potentials", arXiv:2406.04884 (v1),
   https://arxiv.org/abs/2406.04884v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04884.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Papers.arxiv_2406_04884.TrigIntegrals

/-!
# H-Stable Interaction Potentials

Formalization of the `H`-stable potential result from Section 2.1 of Bertoli–Goddard–Pavliotis
(`arXiv:2406.04884v1`, line 210): for cosine-polynomial interaction potentials
`W(x) = ∑_{k=1}^n a_k cos(k x)` with non-negative Fourier coefficients (`a_k ≥ 0`) and zero
confining potential (`V = 0`), the McKean–Vlasov free energy functional is convex, the uniform
distribution `ρ₀ = 1 / (2π)` is its global minimizer, and `ρ₀` is the unique stationary state of
the Kirkwood–Monroe equation.

## Main declarations

- `freeEnergy_uniformDensity_cosPoly`
- `freeEnergy_convex_of_hStable`
- `uniformDensity_minimizes_freeEnergy_of_hStable`
- `eq_uniformDensity_of_isKirkwoodMonroe_hStable`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v1`): Section 2.1 (line 210).
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory Set

private lemma interaction_cosPoly_eq_sum_moments (a : ℕ → ℝ) (n : ℕ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) :
    (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
        cosPoly a n (x - y) * ρ x * ρ y) =
      ∑ k ∈ Finset.Icc 1 n, a k * (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2) := by
  have hinner : ∀ x,
      (∫ y in (0 : ℝ)..(2 * π), cosPoly a n (x - y) * ρ x * ρ y) =
        ρ x * periodicConv (cosPoly a n) ρ x := fun x ↦ by
    rw [periodicConv_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  simp_rw [hinner, periodicConv_cosPoly hρ, Finset.mul_sum]
  rw [intervalIntegral_finset_sum_real]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit : (fun x ↦ ρ x * (a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
          sineMoment ρ k * Real.sin ((k : ℝ) * x)))) =
        fun x ↦ (a k * cosineMoment ρ k) * (Real.cos ((k : ℝ) * x) * ρ x) +
          (a k * sineMoment ρ k) * (Real.sin ((k : ℝ) * x) * ρ x) := by ext x; ring
    have hc : IntervalIntegrable (fun x ↦ Real.cos ((k : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop)
    have hs : IntervalIntegrable (fun x ↦ Real.sin ((k : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop)
    rw [hsplit, intervalIntegral.integral_add (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← cosineMoment_def, ← sineMoment_def]
    ring
  · intro k _
    have hcont : Continuous (fun x ↦ a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
        sineMoment ρ k * Real.sin ((k : ℝ) * x))) := by fun_prop
    exact hρ.mul_continuousOn hcont.continuousOn

/-- Free energy of the uniform density for any cosine-polynomial interaction `W = cosPoly a n`
with zero confining potential equals `-log(2π) / β`. -/
theorem freeEnergy_uniformDensity_cosPoly (β κ : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    freeEnergy β κ 0 (cosPoly a n) uniformDensity = -Real.log (2 * π) / β := by
  have hu : IntervalIntegrable uniformDensity volume 0 (2 * π) := by
    have hEq : uniformDensity = fun _ ↦ (2 * π)⁻¹ := funext uniformDensity_apply
    rw [hEq]
    exact intervalIntegrable_const
  rw [freeEnergy_def, interaction_cosPoly_eq_sum_moments a n hu]
  have hcos : ∀ k ∈ Finset.Icc 1 n, cosineMoment uniformDensity k = 0 := fun k hk ↦ by
    rw [cosineMoment_def]
    have hEq : (fun x ↦ Real.cos ((k : ℝ) * x) * uniformDensity x) =
        fun x ↦ (2 * π)⁻¹ * Real.cos ((k : ℝ) * x) := by
      ext x; simp only [uniformDensity_apply]; ring
    rw [hEq, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul (by have := (Finset.mem_Icc.mp hk).1; omega), mul_zero]
  have hsin : ∀ k ∈ Finset.Icc 1 n, sineMoment uniformDensity k = 0 := fun k hk ↦ by
    rw [sineMoment_def]
    have hEq : (fun x ↦ Real.sin ((k : ℝ) * x) * uniformDensity x) =
        fun x ↦ (2 * π)⁻¹ * Real.sin ((k : ℝ) * x) := by
      ext x; simp only [uniformDensity_apply]; ring
    rw [hEq, intervalIntegral.integral_const_mul, integral_sin_nat_mul k, mul_zero]
  have hsum0 : ∑ k ∈ Finset.Icc 1 n,
      a k * (cosineMoment uniformDensity k ^ 2 + sineMoment uniformDensity k ^ 2) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hcos k hk, hsin k hk]; ring
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  simp only [hsum0, mul_zero, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, add_zero,
    uniformDensity_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.log_inv]
  field_simp [hpi]

/-- For an `H`-stable interaction potential (`a k ≥ 0` for all `1 ≤ k ≤ n`) with `β > 0`, `κ ≥ 0`,
and `V = 0`, the free energy functional is convex on nonnegative densities. -/
theorem freeEnergy_convex_of_hStable {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k)
    {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁ : IntervalIntegrable ρ₁ volume 0 (2 * π))
    (hρ₂ : IntervalIntegrable ρ₂ volume 0 (2 * π))
    (hρ₁_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ ρ₁ x)
    (hρ₂_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ ρ₂ x)
    (hlog₁ : IntervalIntegrable (fun x ↦ ρ₁ x * Real.log (ρ₁ x)) volume 0 (2 * π))
    (hlog₂ : IntervalIntegrable (fun x ↦ ρ₂ x * Real.log (ρ₂ x)) volume 0 (2 * π))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    freeEnergy β κ 0 (cosPoly a n) (fun x ↦ (1 - t) * ρ₁ x + t * ρ₂ x) ≤
      (1 - t) * freeEnergy β κ 0 (cosPoly a n) ρ₁ +
        t * freeEnergy β κ 0 (cosPoly a n) ρ₂ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hcomb : IntervalIntegrable (fun x ↦ (1 - t) * ρ₁ x + t * ρ₂ x) volume 0 (2 * π) :=
    (hρ₁.const_mul (1 - t)).add (hρ₂.const_mul t)
  have hlogc : IntervalIntegrable
      (fun x ↦ ((1 - t) * ρ₁ x + t * ρ₂ x) * Real.log ((1 - t) * ρ₁ x + t * ρ₂ x))
      volume 0 (2 * π) := by
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi]
    have hcomb_int : IntegrableOn (fun x ↦ (1 - t) * ρ₁ x + t * ρ₂ x)
        (Set.Ioc 0 (2 * π)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi).mp hcomb
    have hup_int : IntegrableOn
        (fun x ↦ (1 - t) * (ρ₁ x * Real.log (ρ₁ x)) + t * (ρ₂ x * Real.log (ρ₂ x)))
        (Set.Ioc 0 (2 * π)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi).mp
        ((hlog₁.const_mul (1 - t)).add (hlog₂.const_mul t))
    have hdom : IntegrableOn
        (fun x ↦ (1 : ℝ) +
          ‖(1 - t) * (ρ₁ x * Real.log (ρ₁ x)) + t * (ρ₂ x * Real.log (ρ₂ x))‖)
        (Set.Ioc 0 (2 * π)) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi).mp
        (continuous_const.intervalIntegrable 0 (2 * π))).add hup_int.norm
    refine hdom.mono' (Real.continuous_mul_log.comp_aestronglyMeasurable hcomb_int.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) (2 * π) := Set.Ioc_subset_Icc_self hx
    set u := (1 - t) * ρ₁ x + t * ρ₂ x
    have hu_nn : 0 ≤ u :=
      add_nonneg (mul_nonneg h1t (hρ₁_nn x hx')) (mul_nonneg ht0 (hρ₂_nn x hx'))
    have hlow : -1 ≤ u * Real.log u := by
      have hkl := InformationTheory.klFun_nonneg hu_nn
      rw [InformationTheory.klFun_apply] at hkl
      linarith
    have hhigh : u * Real.log u ≤
        (1 - t) * (ρ₁ x * Real.log (ρ₁ x)) + t * (ρ₂ x * Real.log (ρ₂ x)) := by
      simpa [u, smul_eq_mul] using
        Real.convexOn_mul_log.2 (hρ₁_nn x hx') (hρ₂_nn x hx') h1t ht0 (by ring)
    have hnorm : (1 - t) * (ρ₁ x * Real.log (ρ₁ x)) + t * (ρ₂ x * Real.log (ρ₂ x)) ≤
        ‖(1 - t) * (ρ₁ x * Real.log (ρ₁ x)) + t * (ρ₂ x * Real.log (ρ₂ x))‖ :=
      le_abs_self _
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [norm_nonneg ((1 - t) * (ρ₁ x * Real.log (ρ₁ x)) + t * (ρ₂ x * Real.log (ρ₂ x)))]
    · linarith
  rw [freeEnergy_def, freeEnergy_def, freeEnergy_def,
    interaction_cosPoly_eq_sum_moments a n hcomb,
    interaction_cosPoly_eq_sum_moments a n hρ₁,
    interaction_cosPoly_eq_sum_moments a n hρ₂]
  simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, add_zero]
  have hent :
      (∫ x in (0 : ℝ)..(2 * π),
          ((1 - t) * ρ₁ x + t * ρ₂ x) * Real.log ((1 - t) * ρ₁ x + t * ρ₂ x)) ≤
        (1 - t) * (∫ x in (0 : ℝ)..(2 * π), ρ₁ x * Real.log (ρ₁ x)) +
          t * (∫ x in (0 : ℝ)..(2 * π), ρ₂ x * Real.log (ρ₂ x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hlog₁.const_mul (1 - t)) (hlog₂.const_mul t)]
    refine intervalIntegral.integral_mono_on (by positivity) hlogc
      ((hlog₁.const_mul (1 - t)).add (hlog₂.const_mul t)) fun x hx ↦ ?_
    simpa [smul_eq_mul] using
      Real.convexOn_mul_log.2 (hρ₁_nn x hx) (hρ₂_nn x hx) h1t ht0 (by ring)
  have hquad :
      (∑ k ∈ Finset.Icc 1 n,
          a k * (cosineMoment (fun x ↦ (1 - t) * ρ₁ x + t * ρ₂ x) k ^ 2 +
            sineMoment (fun x ↦ (1 - t) * ρ₁ x + t * ρ₂ x) k ^ 2)) ≤
        (1 - t) * (∑ k ∈ Finset.Icc 1 n, a k * (cosineMoment ρ₁ k ^ 2 + sineMoment ρ₁ k ^ 2)) +
          t * (∑ k ∈ Finset.Icc 1 n, a k * (cosineMoment ρ₂ k ^ 2 + sineMoment ρ₂ k ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hcm : cosineMoment (fun x ↦ (1 - t) * ρ₁ x + t * ρ₂ x) k =
        (1 - t) * cosineMoment ρ₁ k + t * cosineMoment ρ₂ k := by
      simp only [cosineMoment_def]
      have hEq : (fun x ↦ Real.cos ((k : ℝ) * x) * ((1 - t) * ρ₁ x + t * ρ₂ x)) =
          fun x ↦ (1 - t) * (Real.cos ((k : ℝ) * x) * ρ₁ x) +
            t * (Real.cos ((k : ℝ) * x) * ρ₂ x) := by ext x; ring
      have hc1 : IntervalIntegrable (fun x ↦ Real.cos ((k : ℝ) * x) * ρ₁ x) volume 0 (2 * π) :=
        hρ₁.continuousOn_mul (by fun_prop)
      have hc2 : IntervalIntegrable (fun x ↦ Real.cos ((k : ℝ) * x) * ρ₂ x) volume 0 (2 * π) :=
        hρ₂.continuousOn_mul (by fun_prop)
      rw [hEq, intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hsm : sineMoment (fun x ↦ (1 - t) * ρ₁ x + t * ρ₂ x) k =
        (1 - t) * sineMoment ρ₁ k + t * sineMoment ρ₂ k := by
      simp only [sineMoment_def]
      have hEq : (fun x ↦ Real.sin ((k : ℝ) * x) * ((1 - t) * ρ₁ x + t * ρ₂ x)) =
          fun x ↦ (1 - t) * (Real.sin ((k : ℝ) * x) * ρ₁ x) +
            t * (Real.sin ((k : ℝ) * x) * ρ₂ x) := by ext x; ring
      have hs1 : IntervalIntegrable (fun x ↦ Real.sin ((k : ℝ) * x) * ρ₁ x) volume 0 (2 * π) :=
        hρ₁.continuousOn_mul (by fun_prop)
      have hs2 : IntervalIntegrable (fun x ↦ Real.sin ((k : ℝ) * x) * ρ₂ x) volume 0 (2 * π) :=
        hρ₂.continuousOn_mul (by fun_prop)
      rw [hEq, intervalIntegral.integral_add (hs1.const_mul _) (hs2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hcm, hsm]
    have hsq1 : ((1 - t) * cosineMoment ρ₁ k + t * cosineMoment ρ₂ k) ^ 2 ≤
        (1 - t) * cosineMoment ρ₁ k ^ 2 + t * cosineMoment ρ₂ k ^ 2 := by
      nlinarith [sq_nonneg (cosineMoment ρ₁ k - cosineMoment ρ₂ k), mul_nonneg h1t ht0]
    have hsq2 : ((1 - t) * sineMoment ρ₁ k + t * sineMoment ρ₂ k) ^ 2 ≤
        (1 - t) * sineMoment ρ₁ k ^ 2 + t * sineMoment ρ₂ k ^ 2 := by
      nlinarith [sq_nonneg (sineMoment ρ₁ k - sineMoment ρ₂ k), mul_nonneg h1t ht0]
    have hak := ha k hk
    nlinarith
  have hβinv : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ.le
  have hκ2 : 0 ≤ κ / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hent hβinv, mul_le_mul_of_nonneg_left hquad hκ2]

/-- For an `H`-stable interaction potential (`a k ≥ 0` for all `1 ≤ k ≤ n`) with `β > 0`, `κ ≥ 0`,
and `V = 0`, the uniform density globally minimizes the free energy over all probability densities
with finite entropy. -/
theorem uniformDensity_minimizes_freeEnergy_of_hStable {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hρ_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ ρ x)
    (hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1)
    (hρ_log : IntervalIntegrable (fun x ↦ ρ x * Real.log (ρ x)) volume 0 (2 * π)) :
    freeEnergy β κ 0 (cosPoly a n) uniformDensity ≤ freeEnergy β κ 0 (cosPoly a n) ρ := by
  rw [freeEnergy_uniformDensity_cosPoly, freeEnergy_def,
    interaction_cosPoly_eq_sum_moments a n hρ]
  simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, add_zero]
  have hkl_nn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π),
      (2 * π)⁻¹ * InformationTheory.klFun (2 * π * ρ x) :=
    intervalIntegral.integral_nonneg (by positivity) fun x hx ↦
      mul_nonneg (by positivity)
        (InformationTheory.klFun_nonneg (mul_nonneg (by positivity) (hρ_nn x hx)))
  have hkl_eq :
      (∫ x in (0 : ℝ)..(2 * π), (2 * π)⁻¹ * InformationTheory.klFun (2 * π * ρ x)) =
        (∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (ρ x)) + Real.log (2 * π) := by
    have hpt : ∀ x, (2 * π)⁻¹ * InformationTheory.klFun (2 * π * ρ x) =
        ρ x * Real.log (ρ x) + (Real.log (2 * π) - 1) * ρ x + (2 * π)⁻¹ := fun x ↦ by
      rw [InformationTheory.klFun_apply]
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      by_cases h0 : ρ x = 0
      · simp [h0]
      · rw [Real.log_mul h2pi h0]
        field_simp [h2pi]; ring
    have h1 : IntervalIntegrable (fun x ↦ (Real.log (2 * π) - 1) * ρ x) volume 0 (2 * π) :=
      hρ.const_mul _
    rw [intervalIntegral.integral_congr (fun x _ ↦ hpt x),
      intervalIntegral.integral_add (hρ_log.add h1) intervalIntegrable_const,
      intervalIntegral.integral_add hρ_log h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hρ_int]
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    simp only [sub_zero, smul_eq_mul, mul_one, mul_inv_cancel₀ h2pi]
    ring
  have hent_ge : -Real.log (2 * π) / β ≤ β⁻¹ * ∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (ρ x) := by
    have h := mul_nonneg (inv_nonneg.mpr hβ.le) (hkl_eq ▸ hkl_nn)
    rw [neg_div, div_eq_inv_mul]
    linarith
  have hinter_nn :
      0 ≤ (κ / 2) * ∑ k ∈ Finset.Icc 1 n, a k * (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k hk ↦ mul_nonneg (ha k hk) (by positivity))
  linarith

/-- For an `H`-stable interaction potential (`a k ≥ 0` for all `1 ≤ k ≤ n`) with `β > 0`, `κ ≥ 0`,
and `V = 0`, `uniformDensity` is the unique interval-integrable Kirkwood–Monroe stationary state
(Section 2.1, line 210). -/
theorem eq_uniformDensity_of_isKirkwoodMonroe_hStable {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hKM : IsKirkwoodMonroe β κ 0 (cosPoly a n) ρ) :
    ∀ x, ρ x = uniformDensity x := by
  have hconv_cont : Continuous (periodicConv (cosPoly a n) ρ) := by
    rw [show periodicConv (cosPoly a n) ρ = fun x ↦ ∑ k ∈ Finset.Icc 1 n,
        a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
          sineMoment ρ k * Real.sin ((k : ℝ) * x)) from
      funext (periodicConv_cosPoly hρ)]
    fun_prop
  have hZpos : 0 < kirkwoodMonroeZ β κ 0 (cosPoly a n) ρ := by
    have hexp_cont : Continuous (fun y ↦ Real.exp (-β * ((0 : ℝ → ℝ) y +
        κ * periodicConv (cosPoly a n) ρ y))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_const.mul hconv_cont)))
    rw [kirkwoodMonroeZ_def]
    exact intervalIntegral.integral_pos (by positivity) hexp_cont.continuousOn
      (fun y _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by positivity⟩, Real.exp_pos _⟩
  have hρ_eq : ∀ x, ρ x = Real.exp (-β * (κ * periodicConv (cosPoly a n) ρ x)) /
      kirkwoodMonroeZ β κ 0 (cosPoly a n) ρ := fun x ↦ by
    simpa only [kirkwoodMonroeMap_apply, Pi.zero_apply, zero_add] using hKM x
  have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ by
    rw [hρ_eq x]; exact div_pos (Real.exp_pos _) hZpos
  have hρ_cont : Continuous ρ := by
    rw [show ρ = fun x ↦ Real.exp (-β * (κ * periodicConv (cosPoly a n) ρ x)) /
        kirkwoodMonroeZ β κ 0 (cosPoly a n) ρ from funext hρ_eq]
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul hconv_cont))).div_const _
  have hρ_per : Function.Periodic ρ (2 * π) := fun x ↦ by
    rw [hρ_eq (x + 2 * π), hρ_eq x, periodicConv_periodic (cosPoly_periodic a n) x]
  have hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1 := by
    have hZeq : kirkwoodMonroeZ β κ 0 (cosPoly a n) ρ =
        ∫ y in (0 : ℝ)..(2 * π), Real.exp (-β * (κ * periodicConv (cosPoly a n) ρ y)) := by
      rw [kirkwoodMonroeZ_def]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp only [Pi.zero_apply, zero_add]
    rw [intervalIntegral.integral_congr fun x _ ↦ hρ_eq x, intervalIntegral.integral_div, ← hZeq,
      div_self hZpos.ne']
  have hlog : ∀ x, Real.log (2 * π * ρ x) =
      -β * κ * periodicConv (cosPoly a n) ρ x +
        Real.log (2 * π / kirkwoodMonroeZ β κ 0 (cosPoly a n) ρ) := fun x ↦ by
    have hnum : (2 * π * Real.exp (-β * (κ * periodicConv (cosPoly a n) ρ x))) ≠ 0 :=
      (mul_pos (by positivity) (Real.exp_pos _)).ne'
    rw [hρ_eq x, mul_div_assoc', Real.log_div hnum hZpos.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (by positivity) hZpos.ne']
    ring
  have hdiff_int : ∫ x in (0 : ℝ)..(2 * π), (ρ x - (2 * π)⁻¹) = 0 := by
    rw [intervalIntegral.integral_sub (hρ_cont.intervalIntegrable _ _) intervalIntegrable_const,
      hρ_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_inv_cancel₀ (by positivity), sub_self]
  have hconv_int0 : ∫ x in (0 : ℝ)..(2 * π), periodicConv (cosPoly a n) ρ x = 0 := by
    simp_rw [periodicConv_cosPoly hρ]
    rw [intervalIntegral_finset_sum_real]
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      have hEq : (fun x ↦ a k * (cosineMoment ρ k * Real.cos ((k : ℝ) * x) +
            sineMoment ρ k * Real.sin ((k : ℝ) * x))) =
          fun x ↦ (a k * cosineMoment ρ k) * Real.cos ((k : ℝ) * x) +
            (a k * sineMoment ρ k) * Real.sin ((k : ℝ) * x) := by ext x; ring
      rw [hEq, intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_nat_mul hk0, integral_sin_nat_mul k]
      ring
    · intro k _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hprod_int :
      ∫ x in (0 : ℝ)..(2 * π), ρ x * periodicConv (cosPoly a n) ρ x =
        ∑ k ∈ Finset.Icc 1 n, a k * (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2) := by
    rw [← interaction_cosPoly_eq_sum_moments a n hρ]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [periodicConv_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hlhs_le :
      ∫ x in (0 : ℝ)..(2 * π), (ρ x - (2 * π)⁻¹) * Real.log (2 * π * ρ x) ≤ 0 := by
    set C := Real.log (2 * π / kirkwoodMonroeZ β κ 0 (cosPoly a n) ρ)
    have hsplit : (fun x ↦ (ρ x - (2 * π)⁻¹) * Real.log (2 * π * ρ x)) =
        fun x ↦ (-β * κ) * (ρ x * periodicConv (cosPoly a n) ρ x) +
          (β * κ * (2 * π)⁻¹) * periodicConv (cosPoly a n) ρ x +
          C * (ρ x - (2 * π)⁻¹) := by
      ext x; rw [hlog x]; ring
    have hi1 : IntervalIntegrable (fun x ↦ (-β * κ) * (ρ x * periodicConv (cosPoly a n) ρ x))
        volume 0 (2 * π) :=
      ((hρ_cont.mul hconv_cont).const_mul _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ (β * κ * (2 * π)⁻¹) * periodicConv (cosPoly a n) ρ x)
        volume 0 (2 * π) :=
      (hconv_cont.const_mul _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun x ↦ C * (ρ x - (2 * π)⁻¹)) volume 0 (2 * π) :=
      ((hρ_cont.sub continuous_const).const_mul _).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hprod_int, hconv_int0, hdiff_int, mul_zero, mul_zero, add_zero, add_zero]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, a k * (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2) :=
      Finset.sum_nonneg fun k hk ↦ mul_nonneg (ha k hk) (by positivity)
    nlinarith [mul_nonneg hβ.le hκ]
  have hpt_nn : ∀ x, 0 ≤ (ρ x - (2 * π)⁻¹) * Real.log (2 * π * ρ x) := fun x ↦ by
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    rcases le_or_gt (2 * π)⁻¹ (ρ x) with hge | hlt
    · have h1 : 1 ≤ 2 * π * ρ x := by
        have := mul_le_mul_of_nonneg_left hge h2pi.le
        rwa [mul_inv_cancel₀ h2pi.ne'] at this
      exact mul_nonneg (sub_nonneg.mpr hge) (Real.log_nonneg h1)
    · have h1 : 2 * π * ρ x < 1 := by
        have := mul_lt_mul_of_pos_left hlt h2pi
        rwa [mul_inv_cancel₀ h2pi.ne'] at this
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
        (Real.log_nonpos (mul_pos h2pi (hρ_pos x)).le h1.le)
  have hcont_f : Continuous (fun x ↦ (ρ x - (2 * π)⁻¹) * Real.log (2 * π * ρ x)) :=
    (hρ_cont.sub continuous_const).mul
      ((continuous_const.mul hρ_cont).log fun x ↦ (mul_pos (by positivity) (hρ_pos x)).ne')
  have hzero_on : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), ρ x = (2 * π)⁻¹ := by
    intro x hx
    by_contra hne
    have hstrict : 0 < (ρ x - (2 * π)⁻¹) * Real.log (2 * π * ρ x) := by
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 * π * ρ x < 1 := by
          have := mul_lt_mul_of_pos_left hlt h2pi
          rwa [mul_inv_cancel₀ h2pi.ne'] at this
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (Real.log_neg (mul_pos h2pi (hρ_pos x)) h1)
      · have h1 : 1 < 2 * π * ρ x := by
          have := mul_lt_mul_of_pos_left hgt h2pi
          rwa [mul_inv_cancel₀ h2pi.ne'] at this
        exact mul_pos (sub_pos.mpr hgt) (Real.log_pos h1)
    have hpos := intervalIntegral.integral_pos (by positivity) hcont_f.continuousOn
      (fun y _ ↦ hpt_nn y) ⟨x, hx, hstrict⟩
    linarith
  intro x
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set m : ℤ := ⌊x / (2 * π)⌋
  set x₀ : ℝ := x - (m : ℝ) * (2 * π)
  have hx₀ : x₀ ∈ Set.Icc (0 : ℝ) (2 * π) :=
    ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * π)))],
      by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))]⟩
  have hshift : ρ (x₀ + (m : ℝ) * (2 * π)) = ρ x₀ := by
    simpa [zsmul_eq_mul] using hρ_per.int_mul m x₀
  rw [show x = x₀ + (m : ℝ) * (2 * π) by simp only [x₀]; ring, hshift, hzero_on x₀ hx₀,
    uniformDensity_apply]

end Papers.arxiv_2406_04884
