module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smitha S., Sudheesh K. Kattumannil,
   Sreedevi E. P, "Weighted cumulative residual Entropy Generating Function and its properties",
   arXiv:2402.06571, https://arxiv.org/abs/2402.06571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.06571/README.md.
-/

public import Papers.arxiv_2402_06571.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Comparisons, Hazard Relation, Uniqueness, and Rayleigh Characterizations of DWCREGF

Ordering comparisons between `wcregf` / `dwcregf` and `weightedMRL`, differentiation of `dwcregf`
and its relation to the hazard rate, survival reconstruction and distribution uniqueness via
`dwcregf`, and characterizations of the Rayleigh distribution `rayleighMeasure` by constant
`dwcregf` or proportionality `s * dwcregf μ s t = weightedMRL μ t` for `s ≠ 1`.

## Main declarations

- `wcregf_lt_weightedMRL_zero`, `weightedMRL_zero_lt_wcregf`: strict comparison between
  `wcregf μ s` and `weightedMRL μ 0` for `1 < s` and sharp reverse for `0 < s < 1`.
- `dwcregf_le_weightedMRL`, `weightedMRL_le_dwcregf`: dynamic ordering between `dwcregf μ s t` and
  `weightedMRL μ t` for `1 ≤ s` and `0 < s ≤ 1`.
- `hasDerivAt_integral_mul_survivalFun_rpow_Ioi`, `hasDerivAt_dwcregf`,
  `hazard_eq_add_deriv_dwcregf_div`: derivative of the `s`-weighted tail survival integral and
  the hazard-rate relation for `dwcregf`.
- `survivalFun_rpow_eq_dwcregf_zero_div_mul_exp`, `survivalFun_eq_exp_neg_integral_dwcregf`,
  `eq_of_dwcregf_eq`: survival reconstruction and uniqueness from `dwcregf`.
- `integrableOn_mul_survivalFun_rpow_rayleighMeasure`, `dwcregf_rayleighMeasure`,
  `weightedMRL_rayleighMeasure`: exact evaluation of `dwcregf` and `weightedMRL` on
  `rayleighMeasure`.
- `dwcregf_const_on_pos_iff_rayleighMeasure`, `dwcregf_const_iff_rayleighMeasure`:
  constant-DWCREGF characterizations of the Rayleigh family.
- `mul_dwcregf_eq_weightedMRL_iff_rayleighMeasure`, `weightedMRL_const_iff_rayleighMeasure`:
  proportionality (`s ≠ 1`) and constant-WMRL characterizations of the Rayleigh family.

## Source correspondence

Cited from `main.tex` (`arXiv:2402.06571`, Section 3):
- Theorem 2 (repaired for `1 < s`, plus `0 < s < 1` converse): `wcregf_lt_weightedMRL_zero`,
  `weightedMRL_zero_lt_wcregf`.
- Theorem 3 (repaired for `1 ≤ s`, plus `0 < s ≤ 1` converse): `dwcregf_le_weightedMRL`,
  `weightedMRL_le_dwcregf`.
- Hazard-rate relation (`\label{rent}`): `hasDerivAt_integral_mul_survivalFun_rpow_Ioi`,
  `hasDerivAt_dwcregf`, `hazard_eq_add_deriv_dwcregf_div`.
- Theorem 4 and `\label{eq5}` (generalized to arbitrary atomless probability laws on `[0, ∞)`
  with integrable `s`-weighted survival tail without density assumptions):
  `survivalFun_rpow_eq_dwcregf_zero_div_mul_exp`, `survivalFun_eq_exp_neg_integral_dwcregf`,
  `eq_of_dwcregf_eq`.
- Theorem 5 and Table 2 (Rayleigh row): `dwcregf_rayleighMeasure`,
  `dwcregf_const_on_pos_iff_rayleighMeasure`, `dwcregf_const_iff_rayleighMeasure`.
- Theorem 6 (`\label{rent5}`, `\label{rent6}`, repaired for `s ≠ 1`):
  `mul_dwcregf_eq_weightedMRL_iff_rayleighMeasure`, `weightedMRL_const_iff_rayleighMeasure`,
  `weightedMRL_rayleighMeasure`.

## Formalization notes

In `main.tex` (`arXiv:2402.06571`):
- Theorem 2 states `C_s(W, F) < m_F(W; 0)` for all `s > 0`; strict inequality requires `1 < s`
  (equality holds at `s = 1`, and the strict inequality reverses for `0 < s < 1`).
- Theorem 3 states `C_s(W, X; t) ≤ m_F(W; t)` for all `s > 0`; this holds for `1 ≤ s`, while the
  reverse inequality `m_F(W; t) ≤ C_s(W, X; t)` holds for `0 < s ≤ 1`.
- Theorem 6 states `s * C_s(W, X; t) = m_F(W; t)` characterizes the Rayleigh family for all
  `s > 0`; at `s = 1` the relation holds identically for every law (`dwcregf_one_eq_weightedMRL`),
  so the Rayleigh characterization requires `s ≠ 1`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_06571

/-! ### Ordering comparisons with weighted mean residual lifetime -/

section Orderings

private lemma exists_Ioc_survivalFun_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ x ∈ Set.Ioc a b, survivalFun μ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hcont : Continuous (survivalFun μ) := continuous_survivalFun_of_noAtoms μ
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_survivalFun_atTop μ) (1 / 4 : ℝ) (by norm_num)
  let N : ℝ := max M 0
  have hN0 : 0 ≤ N := le_max_right M 0
  have hSN : survivalFun μ N < 1 / 4 := by
    have hdist := hM N (le_max_left M 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (survivalFun_nonneg μ N)] at hdist
    exact hdist
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (survivalFun μ N) (survivalFun μ 0) :=
    ⟨by linarith, by rw [hS0]; norm_num⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ := intermediate_value_Icc' hN0 hcont.continuousOn hmem
  have hx₀_pos : 0 < x₀ := hx₀_Icc.1.lt_of_ne' fun h ↦ by
    rw [h, hS0] at hx₀_eq
    norm_num at hx₀_eq
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀))
    (1 / 4 : ℝ) (by norm_num)
  let r : ℝ := min (δ / 2) (x₀ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hx₀_pos)
  refine ⟨x₀ - r, x₀ + r, by linarith [min_le_right (δ / 2) (x₀ / 2)], by linarith, fun x hx ↦ ?_⟩
  have hdist : dist x x₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, ?_⟩ <;> linarith [hx.1, hx.2, min_le_left (δ / 2) (x₀ / 2)]
  have hball := hδ_ball hdist
  rw [Real.dist_eq, hx₀_eq, abs_lt] at hball
  exact ⟨by linarith, by linarith⟩

private lemma setIntegral_Ioi_zero_lt_of_gap {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hg_int : IntegrableOn g (Set.Ioi 0))
    (hle : ∀ x ∈ Set.Ioi 0, f x ≤ g x) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hgap : ∀ x ∈ Set.Ioc a b, c ≤ g x - f x) :
    ∫ x in Set.Ioi 0, f x < ∫ x in Set.Ioi 0, g x := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun _ hx ↦ ha.trans hx.1
  have hsub_int : IntegrableOn (fun x ↦ g x - f x) (Set.Ioi 0) := hg_int.sub hf_int
  have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hsub_int.mono_set hsub) measurableSet_Ioc hgap
  have h2 := setIntegral_mono_set hsub_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ sub_nonneg.mpr (hle x hx))
    (Eventually.of_forall fun _ hx ↦ hsub hx)
  have hconst : (∫ _ in Set.Ioc a b, c) = (b - a) * c := by
    simp [Real.volume_real_Ioc_of_le hab.le]
  have hpos : 0 < (b - a) * c := mul_pos (sub_pos.mpr hab) hc
  rw [← sub_pos, ← integral_sub hg_int hf_int]
  linarith

private lemma integrableOn_dwcregf_integrand {μ : Measure ℝ} {s t : ℝ} (hSt : 0 < survivalFun μ t)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi t)) :
    IntegrableOn (fun x ↦ x * (survivalFun μ x / survivalFun μ t) ^ s) (Set.Ioi t) := by
  have heq : (fun x ↦ x * (survivalFun μ x / survivalFun μ t) ^ s) =
      fun x ↦ (x * (survivalFun μ x) ^ s) / (survivalFun μ t) ^ s := by
    ext x
    rw [Real.div_rpow (survivalFun_nonneg μ x) hSt.le, mul_div_assoc']
  rw [heq]
  exact hint.div_const _

private lemma integrableOn_weightedMRL_integrand {μ : Measure ℝ} {t : ℝ}
    (hint : IntegrableOn (fun x ↦ x * survivalFun μ x) (Set.Ioi t)) :
    IntegrableOn (fun x ↦ x * (survivalFun μ x / survivalFun μ t)) (Set.Ioi t) := by
  have h_div : IntegrableOn (fun x ↦ (x * survivalFun μ x) / survivalFun μ t) (Set.Ioi t) :=
    hint.div_const (survivalFun μ t)
  exact h_div.congr_fun (fun x _ ↦ (mul_div_assoc' _ _ _).symm) measurableSet_Ioi

/-- For `1 < s`, a square-integrable atomless probability law on `[0, ∞)` satisfies
`wcregf μ s < weightedMRL μ 0`. -/
theorem wcregf_lt_weightedMRL_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ x ^ 2) μ) {s : ℝ} (hs : 1 < s) :
    wcregf μ s < weightedMRL μ 0 := by
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hint1 : IntegrableOn (fun x ↦ x * survivalFun μ x) (Set.Ioi 0) :=
    integrableOn_mul_survivalFun_Ioi_zero hint
  have hints : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0) :=
    integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le le_rfl one_pos hs.le
      (by simpa only [Real.rpow_one] using hint1)
  have hle : ∀ x ∈ Set.Ioi (0 : ℝ), x * (survivalFun μ x) ^ s ≤ x * survivalFun μ x :=
    fun x hx ↦ by
      refine mul_le_mul_of_nonneg_left ?_ hx.le
      rcases (survivalFun_nonneg μ x).eq_or_lt with hSx0 | hSx
      · rw [← hSx0, Real.zero_rpow (by linarith)]
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hSx (survivalFun_le_one μ x) hs.le
  obtain ⟨a, b, ha, hab, hmem⟩ := exists_Ioc_survivalFun_mem_Icc h0
  let c : ℝ := a * (1 / 4) * (1 - (3 / 4 : ℝ) ^ (s - 1))
  have hc_lt : (3 / 4 : ℝ) ^ (s - 1) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hs)
  have hc : 0 < c := mul_pos (mul_pos ha (by norm_num)) (sub_pos.mpr hc_lt)
  have hgap : ∀ x ∈ Set.Ioc a b, c ≤ x * survivalFun μ x - x * (survivalFun μ x) ^ s :=
    fun x hx ↦ by
      have hSx_mem := hmem x hx
      have hSx_pos : 0 < survivalFun μ x := by linarith [hSx_mem.1]
      have hx_ge : a ≤ x := hx.1.le
      have hpow_eq : (survivalFun μ x) ^ s = survivalFun μ x * (survivalFun μ x) ^ (s - 1) := by
        rw [← Real.rpow_one_add' hSx_pos.le (by linarith : 1 + (s - 1) ≠ 0), add_sub_cancel]
      have hpow_le : (survivalFun μ x) ^ (s - 1) ≤ (3 / 4 : ℝ) ^ (s - 1) :=
        Real.rpow_le_rpow hSx_pos.le hSx_mem.2 (sub_nonneg.mpr hs.le)
      have hsub_eq : x * survivalFun μ x - x * (survivalFun μ x) ^ s =
          x * survivalFun μ x * (1 - (survivalFun μ x) ^ (s - 1)) := by
        rw [hpow_eq]
        ring
      rw [hsub_eq]
      exact mul_le_mul (mul_le_mul hx_ge hSx_mem.1 (by norm_num) (ha.le.trans hx_ge))
        (sub_le_sub_left hpow_le 1) (sub_nonneg.mpr hc_lt.le)
        (mul_nonneg (ha.le.trans hx_ge) hSx_pos.le)
  rw [wcregf_def, weightedMRL_def, hS0]
  simp_rw [div_one]
  exact setIntegral_Ioi_zero_lt_of_gap hints hint1 hle ha hab hc hgap

/-- Sharp reverse strict comparison for `0 < s < 1`: an atomless probability law on `[0, ∞)`
with integrable `s`-weighted survival tail satisfies `weightedMRL μ 0 < wcregf μ s`. -/
theorem weightedMRL_zero_lt_wcregf {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    weightedMRL μ 0 < wcregf μ s := by
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hint1 : IntegrableOn (fun x ↦ x * survivalFun μ x) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le le_rfl hs0 hs1.le hint
  have hle : ∀ x ∈ Set.Ioi (0 : ℝ), x * survivalFun μ x ≤ x * (survivalFun μ x) ^ s :=
    fun x hx ↦ by
      refine mul_le_mul_of_nonneg_left ?_ hx.le
      rcases (survivalFun_nonneg μ x).eq_or_lt with hSx0 | hSx
      · rw [← hSx0, Real.zero_rpow hs0.ne']
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hSx (survivalFun_le_one μ x) hs1.le
  obtain ⟨a, b, ha, hab, hmem⟩ := exists_Ioc_survivalFun_mem_Icc h0
  let c : ℝ := a * (1 / 4 : ℝ) ^ s * (1 - (3 / 4 : ℝ) ^ (1 - s))
  have hc_lt : (3 / 4 : ℝ) ^ (1 - s) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hs1)
  have hc : 0 < c := by positivity
  have hgap : ∀ x ∈ Set.Ioc a b, c ≤ x * (survivalFun μ x) ^ s - x * survivalFun μ x :=
    fun x hx ↦ by
      have hSx_mem := hmem x hx
      have hSx_pos : 0 < survivalFun μ x := by linarith [hSx_mem.1]
      have hx_ge : a ≤ x := hx.1.le
      have hpow_eq : survivalFun μ x = (survivalFun μ x) ^ s * (survivalFun μ x) ^ (1 - s) := by
        rw [← Real.rpow_add hSx_pos, add_sub_cancel, Real.rpow_one]
      have hpow_s_ge : (1 / 4 : ℝ) ^ s ≤ (survivalFun μ x) ^ s :=
        Real.rpow_le_rpow (by norm_num) hSx_mem.1 hs0.le
      have hpow_le : (survivalFun μ x) ^ (1 - s) ≤ (3 / 4 : ℝ) ^ (1 - s) :=
        Real.rpow_le_rpow hSx_pos.le hSx_mem.2 (sub_nonneg.mpr hs1.le)
      have hsub_eq : x * (survivalFun μ x) ^ s - x * survivalFun μ x =
          x * (survivalFun μ x) ^ s * (1 - (survivalFun μ x) ^ (1 - s)) := by
        calc
          x * (survivalFun μ x) ^ s - x * survivalFun μ x
              = x * (survivalFun μ x) ^ s -
                  x * ((survivalFun μ x) ^ s * (survivalFun μ x) ^ (1 - s)) := by
                rw [← hpow_eq]
          _ = x * (survivalFun μ x) ^ s * (1 - (survivalFun μ x) ^ (1 - s)) := by ring
      rw [hsub_eq]
      exact mul_le_mul (mul_le_mul hx_ge hpow_s_ge (by positivity) (ha.le.trans hx_ge))
        (sub_le_sub_left hpow_le 1) (sub_nonneg.mpr hc_lt.le)
        (mul_nonneg (ha.le.trans hx_ge) (Real.rpow_nonneg hSx_pos.le s))
  rw [wcregf_def, weightedMRL_def, hS0]
  simp_rw [div_one]
  exact setIntegral_Ioi_zero_lt_of_gap hint1 hint hle ha hab hc hgap

/-- Dynamic ordering for `1 ≤ s` and `0 ≤ t`: `dwcregf μ s t ≤ weightedMRL μ t` whenever
`x ↦ x * survivalFun μ x` is integrable on `(t, ∞)`. -/
theorem dwcregf_le_weightedMRL {μ : Measure ℝ} {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t)
    (hint : IntegrableOn (fun x ↦ x * survivalFun μ x) (Set.Ioi t)) :
    dwcregf μ s t ≤ weightedMRL μ t := by
  rcases (survivalFun_nonneg μ t).eq_or_lt with hSt0 | hSt
  · rw [dwcregf_of_survivalFun_eq_zero hSt0.symm, weightedMRL_of_survivalFun_eq_zero hSt0.symm]
  · have h_int_w := integrableOn_weightedMRL_integrand hint
    have h_int_s := integrableOn_dwcregf_integrand hSt
      (integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le ht zero_lt_one hs
        (by simpa only [Real.rpow_one] using hint))
    rw [dwcregf_def, weightedMRL_def]
    refine setIntegral_mono_on h_int_s h_int_w measurableSet_Ioi fun x (hx : t < x) ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (ht.trans hx.le)
    rcases (survivalFun_nonneg μ x).eq_or_lt with hSx0 | hSx
    · rw [← hSx0, zero_div, Real.zero_rpow (by linarith)]
    · have hle1 : survivalFun μ x / survivalFun μ t ≤ 1 :=
        (div_le_one hSt).mpr (antitone_survivalFun μ hx.le)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (div_pos hSx hSt) hle1 hs

/-- Sharp reverse dynamic ordering for `0 < s ≤ 1` and `0 ≤ t`: `weightedMRL μ t ≤ dwcregf μ s t`
whenever `x ↦ x * (survivalFun μ x) ^ s` is integrable on `(t, ∞)`. -/
theorem weightedMRL_le_dwcregf {μ : Measure ℝ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi t)) :
    weightedMRL μ t ≤ dwcregf μ s t := by
  rcases (survivalFun_nonneg μ t).eq_or_lt with hSt0 | hSt
  · rw [weightedMRL_of_survivalFun_eq_zero hSt0.symm, dwcregf_of_survivalFun_eq_zero hSt0.symm]
  · have h_sub : IntegrableOn (fun x ↦ x * survivalFun μ x) (Set.Ioi t) := by
      simpa only [Real.rpow_one] using
        integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le ht hs0 hs1 hint
    have h_int_w := integrableOn_weightedMRL_integrand h_sub
    have h_int_s := integrableOn_dwcregf_integrand hSt hint
    rw [weightedMRL_def, dwcregf_def]
    refine setIntegral_mono_on h_int_w h_int_s measurableSet_Ioi fun x (hx : t < x) ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (ht.trans hx.le)
    rcases (survivalFun_nonneg μ x).eq_or_lt with hSx0 | hSx
    · rw [← hSx0, zero_div, Real.zero_rpow hs0.ne']
    · have hle1 : survivalFun μ x / survivalFun μ t ≤ 1 :=
        (div_le_one hSt).mpr (antitone_survivalFun μ hx.le)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (div_pos hSx hSt) hle1 hs1

end Orderings

/-! ### Derivative of DWCREGF and hazard-rate relation -/

section HazardRelation

private lemma continuous_mul_survivalFun_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {s : ℝ} (hs : 0 < s) :
    Continuous fun x ↦ x * (survivalFun μ x) ^ s :=
  continuous_id.mul ((continuous_survivalFun_of_noAtoms μ).rpow_const fun _ ↦ Or.inr hs.le)

private lemma integrableOn_mul_survivalFun_rpow_Ioi_any {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {s : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) (u : ℝ) :
    IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi u) := by
  rcases le_or_gt 0 u with hu | hu
  · exact integrableOn_mul_survivalFun_rpow_Ioi_of_le hu hint
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hu.le]
    exact (continuous_mul_survivalFun_rpow hs).integrableOn_Ioc.union hint

/-- Derivative of the `s`-weighted tail survival integral: for an atomless probability measure `μ`,
`0 < s`, and `x ↦ x * (survivalFun μ x) ^ s` integrable on `(0, ∞)`,
`u ↦ ∫ x in Ioi u, x * (survivalFun μ x) ^ s` has derivative `-t * (survivalFun μ t) ^ s` at every
`t : ℝ`. -/
theorem hasDerivAt_integral_mul_survivalFun_rpow_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {s : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ x in Set.Ioi u, x * (survivalFun μ x) ^ s)
      (-t * (survivalFun μ t) ^ s) t := by
  have hcont := continuous_mul_survivalFun_rpow (μ := μ) hs
  have hrel : ∀ u : ℝ, (∫ x in Set.Ioi u, x * (survivalFun μ x) ^ s) =
      (∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s) -
        ∫ x in t..u, x * (survivalFun μ x) ^ s := fun u ↦ by
    rcases le_total t u with htu | hut
    · have hadd := setIntegral_union (s := Set.Ioc t u) Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi hcont.integrableOn_Ioc
        (integrableOn_mul_survivalFun_rpow_Ioi_any hs hint u)
      rw [Set.Ioc_union_Ioi_eq_Ioi htu, ← intervalIntegral.integral_of_le htu] at hadd
      linarith
    · have hadd := setIntegral_union (s := Set.Ioc u t) Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi hcont.integrableOn_Ioc
        (integrableOn_mul_survivalFun_rpow_Ioi_any hs hint t)
      rw [Set.Ioc_union_Ioi_eq_Ioi hut, ← intervalIntegral.integral_of_le hut,
        intervalIntegral.integral_symm t u] at hadd
      linarith
  have hd_sub := (hasDerivAt_const t (∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s)).sub
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt)
  rw [zero_sub, ← neg_mul] at hd_sub
  exact hd_sub.congr_of_eventuallyEq (Eventually.of_forall hrel)

/-- Derivative of `dwcregf μ s` where `cdf μ` is differentiable and survival is strictly positive:
`HasDerivAt (dwcregf μ s) (s * (d / survivalFun μ t) * dwcregf μ s t - t) t`. -/
theorem hasDerivAt_dwcregf {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {s t d : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0))
    (hd : HasDerivAt (cdf μ) d t) (hSt : 0 < survivalFun μ t) :
    HasDerivAt (dwcregf μ s) (s * (d / survivalFun μ t) * dwcregf μ s t - t) t := by
  let I : ℝ → ℝ := fun u ↦ ∫ x in Set.Ioi u, x * (survivalFun μ x) ^ s
  have hI : HasDerivAt I (-t * (survivalFun μ t) ^ s) t :=
    hasDerivAt_integral_mul_survivalFun_rpow_Ioi hs hint t
  have hS : HasDerivAt (survivalFun μ) (-d) t := by
    have hfun : survivalFun μ = fun u ↦ 1 - cdf μ u := funext (survivalFun_def μ)
    rw [hfun]
    exact hd.const_sub 1
  have hSpow : HasDerivAt (fun u ↦ (survivalFun μ u) ^ s)
      ((-d) * s * (survivalFun μ t) ^ (s - 1)) t :=
    hS.rpow_const (Or.inl hSt.ne')
  have hSpow_ne : (survivalFun μ t) ^ s ≠ 0 := (Real.rpow_pos_of_pos hSt s).ne'
  have hdiv := hI.div hSpow hSpow_ne
  have hfun_eq : (I / fun u ↦ (survivalFun μ u) ^ s) = dwcregf μ s := by
    ext u
    exact (dwcregf_eq_div_rpow μ hs).symm
  rw [hfun_eq] at hdiv
  refine hdiv.congr_deriv ?_
  have hIt : I t = dwcregf μ s t * (survivalFun μ t) ^ s := by
    rw [dwcregf_eq_div_rpow μ hs, div_mul_cancel₀ _ hSpow_ne]
  have hpow_sub : (survivalFun μ t) ^ (s - 1) * survivalFun μ t = (survivalFun μ t) ^ s := by
    rw [Real.rpow_sub_one hSt.ne', div_mul_cancel₀ _ hSt.ne']
  have hSt_ne : survivalFun μ t ≠ 0 := hSt.ne'
  rw [hIt]
  calc
    ((-t * (survivalFun μ t) ^ s) * (survivalFun μ t) ^ s -
        dwcregf μ s t * (survivalFun μ t) ^ s * ((-d) * s * (survivalFun μ t) ^ (s - 1))) /
        ((survivalFun μ t) ^ s) ^ 2
        = ((survivalFun μ t) ^ s * (dwcregf μ s t * d * s * (survivalFun μ t) ^ (s - 1) -
            t * (survivalFun μ t) ^ s)) / ((survivalFun μ t) ^ s * (survivalFun μ t) ^ s) := by
          ring
    _ = (dwcregf μ s t * d * s * (survivalFun μ t) ^ (s - 1) - t * (survivalFun μ t) ^ s) /
          (survivalFun μ t) ^ s := by rw [mul_div_mul_left _ _ hSpow_ne]
    _ = ((dwcregf μ s t * d * s * (survivalFun μ t) ^ (s - 1) - t * (survivalFun μ t) ^ s) *
          survivalFun μ t) / ((survivalFun μ t) ^ s * survivalFun μ t) := by
          rw [mul_div_mul_right _ _ hSt_ne]
    _ = (dwcregf μ s t * d * s * ((survivalFun μ t) ^ (s - 1) * survivalFun μ t) -
          t * (survivalFun μ t) ^ s * survivalFun μ t) /
          ((survivalFun μ t) ^ s * survivalFun μ t) := by ring
    _ = (dwcregf μ s t * d * s * (survivalFun μ t) ^ s -
          t * (survivalFun μ t) ^ s * survivalFun μ t) /
          ((survivalFun μ t) ^ s * survivalFun μ t) := by rw [hpow_sub]
    _ = s * (d / survivalFun μ t) * dwcregf μ s t - t := by
          field_simp

/-- Hazard-rate formula in terms of `dwcregf μ s` and its derivative at `t ≥ 0` where survival is
strictly positive. -/
theorem hazard_eq_add_deriv_dwcregf_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {s t d : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0))
    (hd : HasDerivAt (cdf μ) d t) (hSt : 0 < survivalFun μ t) :
    d / survivalFun μ t = (t + deriv (dwcregf μ s) t) / (s * dwcregf μ s t) := by
  have hCpos : 0 < dwcregf μ s t :=
    dwcregf_pos_of_survivalFun_pos ht hSt hs (integrableOn_mul_survivalFun_rpow_Ioi_of_le ht hint)
  have hderiv : deriv (dwcregf μ s) t = s * (d / survivalFun μ t) * dwcregf μ s t - t :=
    (hasDerivAt_dwcregf hs hint hd hSt).deriv
  rw [hderiv]
  have hs_ne : s ≠ 0 := hs.ne'
  have hC_ne : dwcregf μ s t ≠ 0 := hCpos.ne'
  field_simp
  ring

end HazardRelation

/-! ### Survival reconstruction and uniqueness via DWCREGF -/

section Uniqueness

private lemma survivalFun_pos_iff_dwcregf_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    0 < survivalFun μ t ↔ 0 < dwcregf μ s t := by
  constructor
  · intro hSt
    exact dwcregf_pos_of_survivalFun_pos ht hSt hs
      (integrableOn_mul_survivalFun_rpow_Ioi_of_le ht hint)
  · intro hCt
    exact (survivalFun_nonneg μ t).lt_of_ne' fun h ↦
      hCt.ne' (dwcregf_of_survivalFun_eq_zero h)

/-- Density-free survival reconstruction formula from `dwcregf`: for an atomless probability law on
`[0, ∞)` with `0 < s`, integrable `s`-weighted tail, `0 ≤ x`, and `0 < survivalFun μ x`,
`(survivalFun μ x) ^ s = (dwcregf μ s 0 / dwcregf μ s x) * exp (-∫ t in 0..x, t / dwcregf μ s t)`.
-/
theorem survivalFun_rpow_eq_dwcregf_zero_div_mul_exp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s x : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun u ↦ u * (survivalFun μ u) ^ s) (Set.Ioi 0))
    (hx : 0 ≤ x) (hSx : 0 < survivalFun μ x) :
    (survivalFun μ x) ^ s =
      (dwcregf μ s 0 / dwcregf μ s x) * Real.exp (-∫ t in (0 : ℝ)..x, t / dwcregf μ s t) := by
  set I : ℝ → ℝ := fun t ↦ ∫ u in Set.Ioi t, u * (survivalFun μ u) ^ s
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hS_pos : ∀ t ∈ Set.Icc 0 x, 0 < survivalFun μ t := fun t ht ↦
    hSx.trans_le (antitone_survivalFun μ ht.2)
  have hC_pos : ∀ t ∈ Set.Icc 0 x, 0 < dwcregf μ s t := fun t ht ↦
    dwcregf_pos_of_survivalFun_pos ht.1 (hS_pos t ht) hs
      (integrableOn_mul_survivalFun_rpow_Ioi_of_le ht.1 hint)
  have hI_eq : ∀ t ∈ Set.Icc 0 x, I t = dwcregf μ s t * (survivalFun μ t) ^ s := fun t ht ↦ by
    rw [dwcregf_eq_div_rpow μ hs, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hS_pos t ht) s).ne']
  have hI_pos : ∀ t ∈ Set.Icc 0 x, 0 < I t := fun t ht ↦ by
    rw [hI_eq t ht]
    exact mul_pos (hC_pos t ht) (Real.rpow_pos_of_pos (hS_pos t ht) s)
  have hratio : ∀ t ∈ Set.Icc 0 x, (-t * (survivalFun μ t) ^ s) / I t = -(t / dwcregf μ s t) :=
    fun t ht ↦ by
      have hSp_ne : (survivalFun μ t) ^ s ≠ 0 := (Real.rpow_pos_of_pos (hS_pos t ht) s).ne'
      have hCt_ne : dwcregf μ s t ≠ 0 := (hC_pos t ht).ne'
      rw [hI_eq t ht]
      field_simp
  have hI_deriv : ∀ t : ℝ, HasDerivAt I (-t * (survivalFun μ t) ^ s) t :=
    hasDerivAt_integral_mul_survivalFun_rpow_Ioi hs hint
  have hlog_deriv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun u ↦ Real.log (I u)) (-(t / dwcregf μ s t)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hx] at ht
    simpa only [hratio t ht] using (hI_deriv t).log (hI_pos t ht).ne'
  have hcont_I : Continuous I := continuous_iff_continuousAt.mpr fun t ↦ (hI_deriv t).continuousAt
  have hcont_num : Continuous fun t : ℝ ↦ -t * (survivalFun μ t) ^ s :=
    continuous_neg.mul ((continuous_survivalFun_of_noAtoms μ).rpow_const fun _ ↦ Or.inr hs.le)
  have hint_inv : IntervalIntegrable (fun t ↦ -(t / dwcregf μ s t)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx]
    exact (hcont_num.continuousOn.div hcont_I.continuousOn fun t ht ↦ (hI_pos t ht).ne').congr
      fun t ht ↦ (hratio t ht).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint_inv
  rw [intervalIntegral.integral_neg] at hftc
  have hexp : Real.exp (-∫ t in (0 : ℝ)..x, t / dwcregf μ s t) = I x / I 0 := by
    rw [hftc, Real.exp_sub, Real.exp_log (hI_pos x ⟨hx, le_rfl⟩),
      Real.exp_log (hI_pos 0 ⟨le_rfl, hx⟩)]
  have hI0 : I 0 = dwcregf μ s 0 := by
    rw [hI_eq 0 ⟨le_rfl, hx⟩, hS0, Real.one_rpow, mul_one]
  have hIx : I x = dwcregf μ s x * (survivalFun μ x) ^ s := hI_eq x ⟨hx, le_rfl⟩
  have hC0_ne : dwcregf μ s 0 ≠ 0 := (hC_pos 0 ⟨le_rfl, hx⟩).ne'
  have hCx_ne : dwcregf μ s x ≠ 0 := (hC_pos x ⟨hx, le_rfl⟩).ne'
  rw [hexp, hI0, hIx]
  field_simp

/-- Explicit survival reconstruction in terms of `dwcregf` and its derivative when `cdf μ` is
absolutely continuous and differentiable on `[0, x]`. -/
theorem survivalFun_eq_exp_neg_integral_dwcregf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s x : ℝ} {f : ℝ → ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun u ↦ u * (survivalFun μ u) ^ s) (Set.Ioi 0))
    (hx : 0 ≤ x) (hSx : 0 < survivalFun μ x)
    (hac : AbsolutelyContinuousOnInterval (cdf μ) 0 x)
    (hf : ∀ t ∈ Set.Icc 0 x, HasDerivAt (cdf μ) (f t) t) :
    survivalFun μ x =
      Real.exp (-∫ t in (0 : ℝ)..x, (t + deriv (dwcregf μ s) t) / (s * dwcregf μ s t)) := by
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hS : ∀ t ∈ Set.uIcc 0 x, 0 < survivalFun μ t := fun t ht ↦ by
    rw [Set.uIcc_of_le hx] at ht
    exact hSx.trans_le (antitone_survivalFun μ ht.2)
  have hf_ae : ∀ᵐ t, t ∈ Set.uIoc 0 x → HasDerivAt (cdf μ) (f t) t := by
    refine ae_of_all _ fun t ht ↦ hf t ?_
    rw [← Set.uIcc_of_le hx]
    exact Set.uIoc_subset_uIcc ht
  have hrec := survivalFun_eq_mul_exp_neg_integral hac hS hf_ae
  rw [hS0, one_mul] at hrec
  have hcongr : Set.EqOn (fun t ↦ f t / survivalFun μ t)
      (fun t ↦ (t + deriv (dwcregf μ s) t) / (s * dwcregf μ s t)) (Set.uIcc 0 x) := by
    intro t ht
    have ht' : t ∈ Set.Icc 0 x := by rwa [Set.uIcc_of_le hx] at ht
    exact hazard_eq_add_deriv_dwcregf_div hs ht'.1 hint (hf t ht') (hS t ht)
  rw [hrec, intervalIntegral.integral_congr hcongr]

/-- Uniqueness of atomless probability laws on `[0, ∞)` determined by `dwcregf · s` for any
`0 < s`. -/
theorem eq_of_dwcregf_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s)
    (hμint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0))
    (hνint : IntegrableOn (fun x ↦ x * (survivalFun ν x) ^ s) (Set.Ioi 0))
    (hC : ∀ t ≥ 0, dwcregf μ s t = dwcregf ν s t) : μ = ν := by
  refine (survivalFun_eq_iff μ ν).mp fun t ↦ ?_
  rcases lt_or_ge t 0 with ht | ht
  · rw [survivalFun_eq_one_of_measure_Iic_eq_zero
        (measure_mono_null (Set.Iic_subset_Iio.mpr ht) hμ0),
      survivalFun_eq_one_of_measure_Iic_eq_zero
        (measure_mono_null (Set.Iic_subset_Iio.mpr ht) hν0)]
  · by_cases hμt : 0 < survivalFun μ t
    · have hCμ : 0 < dwcregf μ s t := (survivalFun_pos_iff_dwcregf_pos hs ht hμint).mp hμt
      have hCν : 0 < dwcregf ν s t := by rwa [← hC t ht]
      have hνt : 0 < survivalFun ν t := (survivalFun_pos_iff_dwcregf_pos hs ht hνint).mpr hCν
      have hint_eq :
          ∫ u in (0 : ℝ)..t, u / dwcregf μ s u = ∫ u in (0 : ℝ)..t, u / dwcregf ν s u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le ht] at hu
        rw [hC u hu.1]
      have hpow : (survivalFun μ t) ^ s = (survivalFun ν t) ^ s := by
        rw [survivalFun_rpow_eq_dwcregf_zero_div_mul_exp hμ0 hs hμint ht hμt,
          survivalFun_rpow_eq_dwcregf_zero_div_mul_exp hν0 hs hνint ht hνt,
          hC 0 le_rfl, hC t ht, hint_eq]
      rw [← Real.rpow_rpow_inv hμt.le hs.ne', hpow, Real.rpow_rpow_inv hνt.le hs.ne']
    · have hμ0t : survivalFun μ t = 0 := le_antisymm (not_lt.mp hμt) (survivalFun_nonneg μ t)
      have hCν0 : dwcregf ν s t = 0 := by
        rw [← hC t ht, dwcregf_of_survivalFun_eq_zero hμ0t]
      have hν0t : survivalFun ν t = 0 := le_antisymm
        (not_lt.mp fun hp ↦ ((survivalFun_pos_iff_dwcregf_pos hs ht hνint).mp hp).ne' hCν0)
        (survivalFun_nonneg ν t)
      rw [hμ0t, hν0t]

end Uniqueness

/-! ### Rayleigh evaluations and characterizations -/

section RayleighCharacterizations

/-- Integrability of `x ↦ x * (survivalFun (rayleighMeasure σ) x) ^ s` on `(0, ∞)` for `0 < σ`
and `0 < s`. -/
theorem integrableOn_mul_survivalFun_rpow_rayleighMeasure {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    IntegrableOn (fun x ↦ x * (survivalFun (rayleighMeasure σ) x) ^ s) (Set.Ioi 0) := by
  have h_exp :
      IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(s / (2 * σ ^ 2)) * x ^ 2)) (Set.Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq (b := s / (2 * σ ^ 2)) (by positivity)).integrableOn
  refine h_exp.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [survivalFun_rayleighMeasure_of_nonneg hσ hx.le,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  exact congrArg (fun u ↦ x * Real.exp u) (by ring)

/-- Closed-form DWCREGF of a Rayleigh law: `dwcregf (rayleighMeasure σ) s t = σ ^ 2 / s` for
`0 < σ`, `0 < s`, and `0 ≤ t`. -/
theorem dwcregf_rayleighMeasure {σ s t : ℝ} (hσ : 0 < σ) (hs : 0 < s) (ht : 0 ≤ t) :
    dwcregf (rayleighMeasure σ) s t = σ ^ 2 / s := by
  rw [dwcregf_eq_div_rpow (rayleighMeasure σ) hs]
  have hint : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(s / (2 * σ ^ 2)) * x ^ 2))
      (Set.Ioi t) :=
    (integrable_mul_exp_neg_mul_sq (b := s / (2 * σ ^ 2)) (by positivity)).integrableOn
  have hcongr : ∫ x in Set.Ioi t, x * (survivalFun (rayleighMeasure σ) x) ^ s =
      ∫ x in Set.Ioi t, x * Real.exp (-(s / (2 * σ ^ 2)) * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : t < x) ↦ ?_
    rw [survivalFun_rayleighMeasure_of_nonneg hσ (ht.trans hx.le),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    exact congrArg (fun u ↦ x * Real.exp u) (by ring)
  have hderiv : ∀ x ∈ Set.Ici t,
      HasDerivAt (fun z ↦ -(σ ^ 2 / s) * Real.exp (-(s / (2 * σ ^ 2)) * z ^ 2))
        (x * Real.exp (-(s / (2 * σ ^ 2)) * x ^ 2)) x := fun x _ ↦ by
    have hpow : HasDerivAt (fun z : ℝ ↦ -(s / (2 * σ ^ 2)) * z ^ 2)
        (-(s / (2 * σ ^ 2)) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-(s / (2 * σ ^ 2)))
    refine ((hpow.exp).const_mul (-(σ ^ 2 / s))).congr_deriv ?_
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp
  have hlim : Tendsto (fun z ↦ -(σ ^ 2 / s) * Real.exp (-(s / (2 * σ ^ 2)) * z ^ 2))
      atTop (𝓝 0) := by
    have hquad : Tendsto (fun z : ℝ ↦ (s / (2 * σ ^ 2)) * z ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by norm_num))
    have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-(s / (2 * σ ^ 2)) * z ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hquad
    simpa only [mul_zero] using hexp.const_mul (-(σ ^ 2 / s))
  have hint_val := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [hcongr, hint_val, zero_sub, neg_mul, neg_neg,
    survivalFun_rayleighMeasure_of_nonneg hσ ht, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  have hexp_eq : (-t ^ 2 / (2 * σ ^ 2)) * s = -(s / (2 * σ ^ 2)) * t ^ 2 := by ring
  rw [hexp_eq, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

/-- Closed-form weighted mean residual lifetime of a Rayleigh law:
`weightedMRL (rayleighMeasure σ) t = σ ^ 2` for `0 < σ` and `0 ≤ t`. -/
theorem weightedMRL_rayleighMeasure {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    weightedMRL (rayleighMeasure σ) t = σ ^ 2 := by
  rw [← dwcregf_one_eq_weightedMRL, dwcregf_rayleighMeasure hσ one_pos ht, div_one]

/-- Characterization of Rayleigh distributions by constancy of `dwcregf μ s` on the positive
survival region `{t ≥ 0 | 0 < survivalFun μ t}` for any `0 < s`. -/
theorem dwcregf_const_on_pos_iff_rayleighMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    (∃ k : ℝ, ∀ t ≥ 0, 0 < survivalFun μ t → dwcregf μ s t = k) ↔
      ∃ σ > 0, μ = rayleighMeasure σ := by
  constructor
  · rintro ⟨k, hk⟩
    have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
    have hk0 : dwcregf μ s 0 = k := hk 0 le_rfl (by linarith)
    have hk_pos : 0 < k := by
      rw [← hk0]
      exact dwcregf_pos_of_survivalFun_pos le_rfl (by linarith) hs hint
    have hS_formula : ∀ x ≥ 0, 0 < survivalFun μ x →
        survivalFun μ x = Real.exp (-x ^ 2 / (2 * (s * k))) := fun x hx hSx ↦ by
      have hrec := survivalFun_rpow_eq_dwcregf_zero_div_mul_exp h0 hs hint hx hSx
      have hCx : dwcregf μ s x = k := hk x hx hSx
      have hint_const : ∫ t in (0 : ℝ)..x, t / dwcregf μ s t = x ^ 2 / (2 * k) := by
        have hcongr : Set.EqOn (fun t ↦ t / dwcregf μ s t) (fun t ↦ t / k) (Set.uIcc 0 x) := by
          intro t ht
          rw [Set.uIcc_of_le hx] at ht
          have hSt : 0 < survivalFun μ t := hSx.trans_le (antitone_survivalFun μ ht.2)
          dsimp only
          rw [hk t ht.1 hSt]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div, integral_id]
        ring
      rw [hk0, hCx, div_self hk_pos.ne', one_mul, hint_const] at hrec
      rw [← Real.rpow_rpow_inv hSx.le hs.ne', hrec, Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp]
      congr 1
      have hs_ne : s ≠ 0 := hs.ne'
      have hk_ne : k ≠ 0 := hk_pos.ne'
      field_simp
    have hpos_all : ∀ x ≥ 0, 0 < survivalFun μ x := by
      by_contra hnot
      push Not at hnot
      obtain ⟨x₀, hx₀_nonneg, hx₀_le⟩ := hnot
      have hx₀_zero : survivalFun μ x₀ = 0 := le_antisymm hx₀_le (survivalFun_nonneg μ x₀)
      let Z : Set ℝ := {x : ℝ | 0 ≤ x ∧ survivalFun μ x = 0}
      have hZ_ne : Z.Nonempty := ⟨x₀, hx₀_nonneg, hx₀_zero⟩
      have hZ_bdd : BddBelow Z := ⟨0, fun _ h ↦ h.1⟩
      have hZ_closed : IsClosed Z :=
        isClosed_Ici.inter ((isClosed_singleton (x := (0 : ℝ))).preimage
          (continuous_survivalFun_of_noAtoms μ))
      have hb_mem : sInf Z ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
      have hb_pos : 0 < sInf Z := hb_mem.1.lt_of_ne' fun h ↦ by
        have h0' := hb_mem.2
        rw [h, hS0] at h0'
        norm_num at h0'
      have hev : (survivalFun μ) =ᶠ[𝓝[<] (sInf Z)]
          fun x ↦ Real.exp (-x ^ 2 / (2 * (s * k))) := by
        filter_upwards [Ioo_mem_nhdsLT hb_pos] with x hx
        have hx_not : x ∉ Z := fun hmem ↦ hx.2.not_ge (csInf_le hZ_bdd hmem)
        have hSx_ne : survivalFun μ x ≠ 0 := fun hzero ↦ hx_not ⟨hx.1.le, hzero⟩
        exact hS_formula x hx.1.le ((survivalFun_nonneg μ x).lt_of_ne' hSx_ne)
      have hlim_exp : Tendsto (survivalFun μ) (𝓝[<] (sInf Z))
          (𝓝 (Real.exp (-(sInf Z) ^ 2 / (2 * (s * k))))) := by
        have hcont_exp : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * (s * k))) := by
          fun_prop
        exact (hcont_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
      have hlim_zero : Tendsto (survivalFun μ) (𝓝[<] (sInf Z)) (𝓝 0) := by
        rw [← hb_mem.2]
        exact (continuous_survivalFun_of_noAtoms μ).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      exact (Real.exp_pos _).ne' (tendsto_nhds_unique hlim_exp hlim_zero)
    let σ : ℝ := Real.sqrt (s * k)
    have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hs hk_pos)
    have hσ_sq : σ ^ 2 = s * k := Real.sq_sqrt (mul_pos hs hk_pos).le
    let _ : IsProbabilityMeasure (rayleighMeasure σ) := isProbabilityMeasure_rayleighMeasure hσ
    refine ⟨σ, hσ, (survivalFun_eq_iff μ (rayleighMeasure σ)).mp fun t ↦ ?_⟩
    rcases lt_or_ge t 0 with ht | ht
    · rw [survivalFun_eq_one_of_measure_Iic_eq_zero
          (measure_mono_null (Set.Iic_subset_Iio.mpr ht) h0),
        survivalFun_eq_one_of_measure_Iic_eq_zero
          (measure_mono_null (Set.Iic_subset_Iio.mpr ht) (rayleighMeasure_Iio_zero σ))]
    · rw [hS_formula t ht (hpos_all t ht), survivalFun_rayleighMeasure_of_nonneg hσ ht, hσ_sq]
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ ^ 2 / s, fun t ht _ ↦ dwcregf_rayleighMeasure hσ hs ht⟩

/-- Characterization of Rayleigh distributions by constancy of `dwcregf μ s` on `[0, ∞)` for any
`0 < s`. -/
theorem dwcregf_const_iff_rayleighMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    (∃ k : ℝ, ∀ t ≥ 0, dwcregf μ s t = k) ↔ ∃ σ > 0, μ = rayleighMeasure σ := by
  constructor
  · rintro ⟨k, hk⟩
    exact (dwcregf_const_on_pos_iff_rayleighMeasure h0 hs hint).mp ⟨k, fun t ht _ ↦ hk t ht⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ ^ 2 / s, fun t ht ↦ dwcregf_rayleighMeasure hσ hs ht⟩

private lemma weightedMRL_eq_zero_of_mul_dwcregf_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {s t₀ : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hints : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0))
    (hprop : ∀ t ≥ 0, s * dwcregf μ s t = weightedMRL μ t)
    (ht₀ : 0 ≤ t₀) (hSt₀ : 0 < survivalFun μ t₀) :
    weightedMRL μ t₀ = weightedMRL μ 0 := by
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · rfl
  · have hint1 : IntegrableOn (fun x ↦ x * survivalFun μ x) (Set.Ioi 0) :=
      integrableOn_mul_survivalFun_Ioi_zero hint2
    have hint1' : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ (1 : ℝ)) (Set.Ioi 0) := by
      simpa only [Real.rpow_one] using hint1
    let I₁ : ℝ → ℝ := fun u ↦ ∫ x in Set.Ioi u, x * survivalFun μ x
    let I_s : ℝ → ℝ := fun u ↦ ∫ x in Set.Ioi u, x * (survivalFun μ x) ^ s
    have hI₁_deriv : ∀ u : ℝ, HasDerivAt I₁ (-u * survivalFun μ u) u := fun u ↦ by
      simpa only [I₁, Real.rpow_one] using
        hasDerivAt_integral_mul_survivalFun_rpow_Ioi one_pos hint1' u
    have hIs_deriv : ∀ u : ℝ, HasDerivAt I_s (-u * (survivalFun μ u) ^ s) u :=
      hasDerivAt_integral_mul_survivalFun_rpow_Ioi hs hints
    have hS_pos : ∀ u ∈ Set.Icc 0 t₀, 0 < survivalFun μ u := fun u hu ↦
      hSt₀.trans_le (antitone_survivalFun μ hu.2)
    have hI₁_eq : ∀ u ∈ Set.Icc 0 t₀, I₁ u = weightedMRL μ u * survivalFun μ u := fun u hu ↦ by
      have hSu_ne : survivalFun μ u ≠ 0 := (hS_pos u hu).ne'
      rw [← dwcregf_one_eq_weightedMRL, dwcregf_eq_div_rpow μ one_pos]
      simpa only [I₁, Real.rpow_one] using (div_mul_cancel₀ _ hSu_ne).symm
    have hR_pos : ∀ u ∈ Set.Icc 0 t₀, 0 < weightedMRL μ u := fun u hu ↦ by
      rw [← dwcregf_one_eq_weightedMRL]
      exact dwcregf_pos_of_survivalFun_pos hu.1 (hS_pos u hu) one_pos
        (integrableOn_mul_survivalFun_rpow_Ioi_of_le hu.1 hint1')
    have hI₁_pos : ∀ u ∈ Set.Icc 0 t₀, 0 < I₁ u := fun u hu ↦ by
      rw [hI₁_eq u hu]
      exact mul_pos (hR_pos u hu) (hS_pos u hu)
    have hIs_eq : ∀ u ∈ Set.Icc 0 t₀, I_s u = dwcregf μ s u * (survivalFun μ u) ^ s :=
      fun u hu ↦ by
        rw [dwcregf_eq_div_rpow μ hs,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hS_pos u hu) s).ne']
    have hS_pow : ∀ u ∈ Set.Icc 0 t₀, (survivalFun μ u) ^ (s - 1) = (s * I_s u) / I₁ u :=
      fun u hu ↦ by
        have hSu := hS_pos u hu
        have hI₁u := hI₁_pos u hu
        have hpow_mul :
            survivalFun μ u * (survivalFun μ u) ^ (s - 1) = (survivalFun μ u) ^ s := by
          rw [Real.rpow_sub_one hSu.ne', mul_div_cancel₀ _ hSu.ne']
        rw [hIs_eq u hu, hI₁_eq u hu, ← mul_assoc, hprop u hu.1]
        symm
        rw [div_eq_iff (mul_ne_zero (hR_pos u hu).ne' hSu.ne')]
        calc
          weightedMRL μ u * (survivalFun μ u) ^ s
              = weightedMRL μ u * (survivalFun μ u * (survivalFun μ u) ^ (s - 1)) := by
                rw [hpow_mul]
          _ = (survivalFun μ u) ^ (s - 1) * (weightedMRL μ u * survivalFun μ u) := by ring
    have hR_cont : ContinuousOn (weightedMRL μ) (Set.Icc 0 t₀) := by
      have hcont_I₁ : Continuous I₁ :=
        continuous_iff_continuousAt.mpr fun u ↦ (hI₁_deriv u).continuousAt
      have hcont_div : ContinuousOn (fun u ↦ I₁ u / survivalFun μ u) (Set.Icc 0 t₀) :=
        hcont_I₁.continuousOn.div (continuous_survivalFun_of_noAtoms μ).continuousOn
          fun u hu ↦ (hS_pos u hu).ne'
      refine hcont_div.congr fun u hu ↦ ?_
      dsimp only
      rw [hI₁_eq u hu, mul_div_cancel_right₀ _ (hS_pos u hu).ne']
    have hR_zero : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt (weightedMRL μ) 0 t := fun t ht ↦ by
      have hIoo_mem : Set.Ioo 0 t₀ ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
      have ht_Icc : t ∈ Set.Icc 0 t₀ := Set.Ioo_subset_Icc_self ht
      have hSt : 0 < survivalFun μ t := hS_pos t ht_Icc
      have hI₁t : 0 < I₁ t := hI₁_pos t ht_Icc
      let Q : ℝ → ℝ := fun u ↦ (s * I_s u) / I₁ u
      have hQ_deriv : ∃ q' : ℝ, HasDerivAt Q q' t :=
        ⟨_, ((hIs_deriv t).const_mul s).div (hI₁_deriv t) hI₁t.ne'⟩
      obtain ⟨q', hQ⟩ := hQ_deriv
      have hQt_pos : 0 < Q t := by
        dsimp [Q]
        rw [← hS_pow t ht_Icc]
        exact Real.rpow_pos_of_pos hSt (s - 1)
      have hS_deriv_aux := hQ.rpow_const (p := (s - 1)⁻¹) (Or.inl hQt_pos.ne')
      have hS_eq_nhds : (fun u ↦ (Q u) ^ (s - 1)⁻¹) =ᶠ[𝓝 t] survivalFun μ := by
        filter_upwards [hIoo_mem] with u hu
        have hu_Icc : u ∈ Set.Icc 0 t₀ := Set.Ioo_subset_Icc_self hu
        dsimp only [Q]
        rw [← hS_pow u hu_Icc, Real.rpow_rpow_inv (hS_pos u hu_Icc).le (sub_ne_zero.mpr hs1)]
      have hS_deriv : HasDerivAt (survivalFun μ)
          (q' * (s - 1)⁻¹ * (Q t) ^ ((s - 1)⁻¹ - 1)) t :=
        hS_deriv_aux.congr_of_eventuallyEq hS_eq_nhds.symm
      set S' : ℝ := q' * (s - 1)⁻¹ * (Q t) ^ ((s - 1)⁻¹ - 1)
      have hR_eq_nhds : (fun u ↦ I₁ u / survivalFun μ u) =ᶠ[𝓝 t] weightedMRL μ := by
        filter_upwards [hIoo_mem] with u hu
        have hu_Icc : u ∈ Set.Icc 0 t₀ := Set.Ioo_subset_Icc_self hu
        rw [hI₁_eq u hu_Icc, mul_div_cancel_right₀ _ (hS_pos u hu_Icc).ne']
      have hR_deriv_aux := (hI₁_deriv t).div hS_deriv hSt.ne'
      set R' : ℝ := ((-t * survivalFun μ t) * survivalFun μ t - I₁ t * S') /
        (survivalFun μ t) ^ 2
      have hR_deriv : HasDerivAt (weightedMRL μ) R' t :=
        hR_deriv_aux.congr_of_eventuallyEq hR_eq_nhds.symm
      have hprod1_eq : (fun u ↦ weightedMRL μ u * survivalFun μ u) =ᶠ[𝓝 t] I₁ := by
        filter_upwards [hIoo_mem] with u hu
        exact (hI₁_eq u (Set.Ioo_subset_Icc_self hu)).symm
      have heq1 : R' * survivalFun μ t + weightedMRL μ t * S' = -t * survivalFun μ t :=
        ((hR_deriv.mul hS_deriv).congr_of_eventuallyEq hprod1_eq.symm).unique (hI₁_deriv t)
      have hprod2_eq : (fun u ↦ weightedMRL μ u * (survivalFun μ u) ^ s) =ᶠ[𝓝 t]
          fun u ↦ s * I_s u := by
        filter_upwards [hIoo_mem] with u hu
        have hu_Icc : u ∈ Set.Icc 0 t₀ := Set.Ioo_subset_Icc_self hu
        rw [hIs_eq u hu_Icc, ← mul_assoc, hprop u hu_Icc.1]
      have hSpow_deriv : HasDerivAt (fun u ↦ (survivalFun μ u) ^ s)
          (S' * s * (survivalFun μ t) ^ (s - 1)) t :=
        hS_deriv.rpow_const (Or.inl hSt.ne')
      have heq2 : R' * (survivalFun μ t) ^ s +
          weightedMRL μ t * (S' * s * (survivalFun μ t) ^ (s - 1)) =
          s * (-t * (survivalFun μ t) ^ s) :=
        ((hR_deriv.mul hSpow_deriv).congr_of_eventuallyEq hprod2_eq.symm).unique
          ((hIs_deriv t).const_mul s)
      have hSt_ne : survivalFun μ t ≠ 0 := hSt.ne'
      have hSpow_ne : (survivalFun μ t) ^ s ≠ 0 := (Real.rpow_pos_of_pos hSt s).ne'
      have hpow_sub : (survivalFun μ t) ^ (s - 1) = (survivalFun μ t) ^ s / survivalFun μ t :=
        Real.rpow_sub_one hSt_ne s
      rw [hpow_sub] at heq2
      have hline1 : R' + weightedMRL μ t * S' / survivalFun μ t = -t := by
        field_simp
        rw [heq1]
        ring
      have hline2 : R' + s * (weightedMRL μ t * S' / survivalFun μ t) = -s * t := by
        refine mul_right_cancel₀ hSpow_ne ?_
        refine mul_right_cancel₀ hSt_ne ?_
        calc
          (R' + s * (weightedMRL μ t * S' / survivalFun μ t)) *
              (survivalFun μ t) ^ s * survivalFun μ t
              = (R' * (survivalFun μ t) ^ s +
                  weightedMRL μ t * (S' * s * ((survivalFun μ t) ^ s / survivalFun μ t))) *
                  survivalFun μ t := by field_simp
          _ = (s * (-t * (survivalFun μ t) ^ s)) * survivalFun μ t := by rw [heq2]
          _ = (-s * t) * (survivalFun μ t) ^ s * survivalFun μ t := by ring
      have hdiff : (s - 1) * (weightedMRL μ t * S' / survivalFun μ t) = (s - 1) * (-t) := by
        linarith
      have hterm : weightedMRL μ t * S' / survivalFun μ t = -t :=
        mul_left_cancel₀ (sub_ne_zero.mpr hs1) hdiff
      have hR'_zero : R' = 0 := by linarith
      rwa [hR'_zero] at hR_deriv
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (weightedMRL μ) (fun _ ↦ (0 : ℝ)) ht₀_pos
      hR_cont hR_zero
    have hsub0 : t₀ - 0 ≠ 0 := by linarith
    have hdiff0 := (div_eq_zero_iff.mp hc.symm).resolve_right hsub0
    linarith

/-- Characterization of Rayleigh distributions by proportionality
`s * dwcregf μ s t = weightedMRL μ t` on `[0, ∞)` for `0 < s` with `s ≠ 1`. -/
theorem mul_dwcregf_eq_weightedMRL_iff_rayleighMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hints : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    (∀ t ≥ 0, s * dwcregf μ s t = weightedMRL μ t) ↔ ∃ σ > 0, μ = rayleighMeasure σ := by
  constructor
  · intro hprop
    refine (dwcregf_const_on_pos_iff_rayleighMeasure h0 hs hints).mp
      ⟨weightedMRL μ 0 / s, fun t₀ ht₀ hSt₀ ↦ ?_⟩
    have hRt₀ := weightedMRL_eq_zero_of_mul_dwcregf_eq hs hs1 hint2 hints hprop ht₀ hSt₀
    have hmul : s * dwcregf μ s t₀ = weightedMRL μ 0 := by
      rw [hprop t₀ ht₀, hRt₀]
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp at hmul ⊢
    exact hmul
  · rintro ⟨σ, hσ, rfl⟩ t ht
    rw [dwcregf_rayleighMeasure hσ hs ht, weightedMRL_rayleighMeasure hσ ht]
    field_simp [hs.ne']

/-- Characterization of Rayleigh distributions by constancy of `weightedMRL μ` on `[0, ∞)`. -/
theorem weightedMRL_const_iff_rayleighMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : IntegrableOn (fun x ↦ x * survivalFun μ x) (Set.Ioi 0)) :
    (∃ k : ℝ, ∀ t ≥ 0, weightedMRL μ t = k) ↔ ∃ σ > 0, μ = rayleighMeasure σ := by
  have hint1 : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ (1 : ℝ)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using hint
  simpa only [dwcregf_one_eq_weightedMRL] using
    dwcregf_const_iff_rayleighMeasure h0 one_pos hint1

end RayleighCharacterizations

end Papers.arxiv_2402_06571
