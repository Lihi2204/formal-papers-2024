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

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2402_06571.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Properties, Closed Forms, and Shannon Entropy Lower Bound for WCREGF

Formalization of Section 2, Table 1, and Table 2 of Smitha S., Sudheesh K. Kattumannil, and
Sreedevi E. P (`arXiv:2402.06571`), covering Example 1, closed-form evaluations and integrability
witnesses for `cregf`, `wcregf`, `dwcregf`, and `weightedMRL` across standard lifetime
distributions, affine/proportional-hazards/series-system properties, and the Shannon differential
entropy lower bound (Theorem 1).

## Main declarations

- Example 1: `cregf_uniformMeasure_zero_two`, `wcregf_uniformMeasure_zero_two`,
  `cregf_uniformMeasure_two_four`, `wcregf_uniformMeasure_two_four`,
  `wcregf_uniformMeasure_zero_two_lt_two_four`.
- Table 1 & Table 2 closed forms and integrability witnesses:
  - Uniform: `integrableOn_survivalFun_rpow_uniformMeasure`,
    `integrableOn_mul_survivalFun_rpow_uniformMeasure`, `cregf_uniformMeasure`,
    `wcregf_uniformMeasure`, `wcregf_uniformMeasure_zero_left`, `dwcregf_uniformMeasure`.
  - Exponential: `integrableOn_survivalFun_rpow_expMeasure`,
    `integrableOn_mul_survivalFun_rpow_expMeasure`, `cregf_expMeasure`, `wcregf_expMeasure`,
    `dwcregf_expMeasure`.
  - Pareto: `integrableOn_mul_survivalFun_rpow_paretoMeasure`, `wcregf_paretoMeasure`,
    `dwcregf_paretoMeasure`.
  - Lomax: `integrableOn_mul_survivalFun_rpow_lomaxMeasure`, `wcregf_lomaxMeasure`,
    `wcregf_lomaxMeasure_eq_div_sub`, `dwcregf_lomaxMeasure`.
  - Rayleigh: `wcregf_rayleighMeasure` (Table 2 Rayleigh formulas `dwcregf_rayleighMeasure` and
    `weightedMRL_rayleighMeasure` live in `Characterizations`).
- Structural properties: `wcregf_map_affine`, `wcregf_map_mul`, `wcregf_of_survivalFun_rpow`,
  `wcregf_min_iid`.
- Shannon entropy lower bound: `integral_density_mul_log_survivalFun_eq_neg_one`,
  `exp_diffEntropy_add_integral_log_sub_le_wcregf`.

## Source correspondence

Cited from `main.tex` (`arXiv:2402.06571`):
- Section 2, Example 1: `cregf_uniformMeasure_zero_two`, `wcregf_uniformMeasure_zero_two`,
  `cregf_uniformMeasure_two_four`, `wcregf_uniformMeasure_two_four`,
  `wcregf_uniformMeasure_zero_two_lt_two_four`.
- Section 2, Table 1 and Section 3, Table 2: Uniform, Exponential, Pareto, Lomax, and Rayleigh
  closed-form evaluations (`cregf_*`, `wcregf_*`, `dwcregf_*`; Rayleigh Table 2 in
  `Characterizations`).
- Section 2 affine transformation, proportional hazards, and series system properties:
  `wcregf_map_affine`, `wcregf_map_mul`, `wcregf_of_survivalFun_rpow`, `wcregf_min_iid`.
- Section 2, Theorem 1 (Shannon entropy lower bound):
  `integral_density_mul_log_survivalFun_eq_neg_one`,
  `exp_diffEntropy_add_integral_log_sub_le_wcregf`.

## Formalization notes

- Example 1: the formulas for `Y ~ Uniform(2, 4)` omit the `[0, 2]` contribution `2` on both
  `C_s(Y)` and `C_s(W, G)` (and the second display label `C_s(W, F)` is a misprint for
  `C_s(W, G)`), so `C_s(F) = C_s(G)` does not hold.
- Table 1 (Uniform & Pareto): the `C_s(W, F)` entries omit the `[0, a]` contribution `a ^ 2 / 2`
  for Uniform on `[a, b]` (`0 ≤ a`) and the `[0, 1]` contribution `1 / 2` for Pareto on `[1, ∞)`.
- Affine property: `C_s(W, aX + b)` omits the `[0, b]` contribution `b ^ 2 / 2`.
- Table 2 (Lomax): the first denominator `(n * s - 2)` in `C_s(W, F, t)` is a misprint for
  `(n * s - 1)`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_06571

/-! ### Private integration helpers -/

section Helpers

private lemma setIntegral_Ioi_shift_add (g : ℝ → ℝ) (b : ℝ) :
    ∫ y in Set.Ioi b, g y = ∫ x in Set.Ioi 0, g (x + b) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self
      (fun x ↦ (Set.Ioi (0 : ℝ)).indicator (fun x ↦ g (x + b)) x) (-b)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Set.Ioi b
  · have hy0 : y + -b ∈ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi] at hy ⊢; linarith
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy0, neg_add_cancel_right]
  · have hy0 : y + -b ∉ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hy ⊢; linarith
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy0]

private lemma integrableOn_Ioi_shift_add_iff (g : ℝ → ℝ) (b : ℝ) :
    IntegrableOn g (Set.Ioi b) ↔ IntegrableOn (fun x ↦ g (x + b)) (Set.Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi]
  refine ⟨fun h ↦ (h.comp_add_right b).congr (ae_of_all _ fun x ↦ ?_),
    fun h ↦ (h.comp_add_right (-b)).congr (ae_of_all _ fun y ↦ ?_)⟩
  · by_cases hx : 0 < x
    · have hxb : b < x + b := by linarith
      simp [hx, hxb]
    · have hxb : ¬ b < x + b := by linarith
      simp [hx, hxb]
  · by_cases hy : b < y
    · have hy0 : 0 < y + -b := by linarith
      simp [hy, hy0]
    · have hy0 : ¬ 0 < y + -b := by linarith
      simp [hy, hy0]

private lemma survivalFun_uniformMeasure {a b : ℝ} (hab : a < b) (x : ℝ) :
    survivalFun (TauCeti.Probability.uniformMeasure a b) x =
      if x ≤ a then 1 else if b ≤ x then 0 else (b - x) / (b - a) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure hab]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp
    ring

private lemma uniform_survivalFun_rpow_eq {a b s x : ℝ} (hab : a < b) (hxa : a < x) (hxb : x ≤ b)
    (hs : 0 < s) :
    (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s =
      (b - a) ^ (-s) * (b - x) ^ s := by
  rw [survivalFun_uniformMeasure hab x, ite_eq_right (not_le.mpr hxa)]
  split_ifs with hbx
  · rw [le_antisymm hxb hbx, sub_self, Real.zero_rpow hs.ne', mul_zero]
  · rw [div_eq_mul_inv, Real.mul_rpow (sub_nonneg.mpr hxb)
      (inv_nonneg.mpr (sub_pos.mpr hab).le), Real.inv_rpow (sub_pos.mpr hab).le,
      ← Real.rpow_neg (sub_pos.mpr hab).le, mul_comm]

private lemma integral_Ioc_rpow_sub {b s t : ℝ} (htb : t ≤ b) (hs : 0 < s) :
    ∫ x in Set.Ioc t b, (b - x) ^ s = (b - t) ^ (s + 1) / (s + 1) := by
  rw [← intervalIntegral.integral_of_le htb,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ s) b,
    sub_self, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]

private lemma integral_Ioc_mul_rpow_sub {b s t : ℝ} (htb : t ≤ b) (hs : 0 < s) :
    ∫ x in Set.Ioc t b, x * (b - x) ^ s =
      (b - t) ^ (s + 1) * (t * (s + 2) + (b - t)) / ((s + 1) * (s + 2)) := by
  rw [← intervalIntegral.integral_of_le htb]
  have hsub : ∫ x in t..b, x * (b - x) ^ s = ∫ x in t..b, (b - (b - x)) * (b - x) ^ s :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [sub_sub_cancel]
  rw [hsub, intervalIntegral.integral_comp_sub_left (fun u ↦ (b - u) * u ^ s) b, sub_self]
  have hfun : (fun u : ℝ ↦ (b - u) * u ^ s) = fun u ↦ b * u ^ s - u ^ (s + 1) := by
    ext u
    by_cases hu : u = 0
    · subst hu
      rw [sub_mul, Real.zero_rpow hs.ne', Real.zero_rpow (by linarith), mul_zero, mul_zero,
        sub_self]
    · rw [sub_mul, Real.rpow_add_one hu, mul_comm (u ^ s) u]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ b * u ^ s) volume 0 (b - t) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul b
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (s + 1)) volume 0 (b - t) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [hfun, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
  rcases htb.eq_or_lt with rfl | htb_lt
  · simp [Real.zero_rpow (by linarith : s + 1 ≠ 0), Real.zero_rpow (by linarith : s + 1 + 1 ≠ 0)]
  · have hbt : 0 < b - t := sub_pos.mpr htb_lt
    rw [show s + 1 + 1 = s + 2 by ring, Real.rpow_add hbt, Real.rpow_add hbt,
      Real.rpow_two, Real.rpow_one]
    have hs1 : s + 1 ≠ 0 := by linarith
    have hs2 : s + 2 ≠ 0 := by linarith
    field_simp [hs1, hs2]
    ring

private lemma integral_Ioi_add_rpow_of_lt {a c m : ℝ} (ha : a < -1) (hc : -m < c) :
    ∫ x in Set.Ioi c, (x + m) ^ a = -(c + m) ^ (a + 1) / (a + 1) := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Ici c,
      HasDerivAt (fun t ↦ (t + m) ^ (a + 1) / (a + 1)) ((x + m) ^ a) x := fun x hx ↦ by
    have hxm : 0 < x + m := by linarith [Set.mem_Ici.mp hx]
    have hd := (((hasDerivAt_id x).add_const m).rpow_const (p := a + 1)
      (Or.inl hxm.ne')).div_const (a + 1)
    refine hd.congr_deriv ?_
    simp only [id_eq, add_sub_cancel_right]
    field_simp [ha1]
  have hbase : Tendsto (fun t ↦ (t + m) ^ (a + 1)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (by linarith : 0 < -(a + 1))).comp
      (tendsto_atTop_add_const_right _ m tendsto_id)
    simpa only [Function.comp_def, id_eq, neg_neg] using hpow
  have hlim : Tendsto (fun t ↦ (t + m) ^ (a + 1) / (a + 1)) atTop (𝓝 0) := by
    simpa using hbase.div_const (a + 1)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_add_rpow_Ioi_of_lt ha hc) hlim,
    zero_sub, neg_div]

private lemma integral_Ioi_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∫ x in Set.Ioi t, x * Real.exp (-b * x ^ 2) = (2 * b)⁻¹ * Real.exp (-b * t ^ 2) := by
  have hderiv : ∀ x ∈ Set.Ici t,
      HasDerivAt (fun z ↦ -(2 * b)⁻¹ * Real.exp (-b * z ^ 2))
        (x * Real.exp (-b * x ^ 2)) x := fun x _ ↦ by
    have hd := (((hasDerivAt_pow 2 x).const_mul (-b)).exp).const_mul (-(2 * b)⁻¹)
    convert hd using 1
    have hb2 : 2 * b ≠ 0 := (mul_pos two_pos hb).ne'
    field_simp [hb2]
    ring
  have hlim : Tendsto (fun z ↦ -(2 * b)⁻¹ * Real.exp (-b * z ^ 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun z : ℝ ↦ -b * z ^ 2) atTop atBot :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb)
    simpa using (Real.tendsto_exp_atBot.comp hpow).const_mul (-(2 * b)⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_mul_exp_neg_mul_sq hb).integrableOn hlim, zero_sub, neg_mul, neg_neg]

end Helpers

/-! ### Uniform distribution, Example 1, and Table 1/2 Uniform entries -/

section Uniform

/-- On `(0, ∞)`, `x ↦ (survivalFun (uniformMeasure a b) x) ^ s` is Lebesgue integrable for
`a < b` and `0 < s`. -/
theorem integrableOn_survivalFun_rpow_uniformMeasure {a b s : ℝ} (hab : a < b) (hs : 0 < s) :
    IntegrableOn (fun x ↦ (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s)
      (Set.Ioi 0) := by
  by_cases hb0 : b ≤ 0
  · refine (integrableOn_zero (μ := volume) (s := Set.Ioi 0)).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    have hxa : ¬ x ≤ a := not_le.mpr ((hab.trans_le hb0).trans hx)
    have hxb : b ≤ x := hb0.trans hx.le
    simp [survivalFun_uniformMeasure hab x, hxa, hxb, Real.zero_rpow hs.ne']
  · have hb_pos : 0 < b := lt_of_not_ge hb0
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb_pos.le]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
        ((measurable_survivalFun _).pow_const s).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (survivalFun_nonneg _ x) s)]
      exact Real.rpow_le_one (survivalFun_nonneg _ x) (survivalFun_le_one _ x) hs.le
    · refine (integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun (fun x hx ↦ ?_)
        measurableSet_Ioi
      have hxa : ¬ x ≤ a := not_le.mpr (hab.trans hx)
      have hxb : b ≤ x := hx.le
      simp [survivalFun_uniformMeasure hab x, hxa, hxb, Real.zero_rpow hs.ne']

/-- On `(0, ∞)`, `x ↦ x * (survivalFun (uniformMeasure a b) x) ^ s` is Lebesgue integrable for
`a < b` and `0 < s`. -/
theorem integrableOn_mul_survivalFun_rpow_uniformMeasure {a b s : ℝ} (hab : a < b) (hs : 0 < s) :
    IntegrableOn (fun x ↦ x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s)
      (Set.Ioi 0) := by
  by_cases hb0 : b ≤ 0
  · refine (integrableOn_zero (μ := volume) (s := Set.Ioi 0)).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    have hxa : ¬ x ≤ a := not_le.mpr ((hab.trans_le hb0).trans hx)
    have hxb : b ≤ x := hb0.trans hx.le
    simp [survivalFun_uniformMeasure hab x, hxa, hxb, Real.zero_rpow hs.ne']
  · have hb_pos : 0 < b := lt_of_not_ge hb0
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb_pos.le]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := b)).mono'
        (measurable_id.mul ((measurable_survivalFun _).pow_const s)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hs_le : (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s ≤ 1 :=
        Real.rpow_le_one (survivalFun_nonneg _ x) (survivalFun_le_one _ x) hs.le
      rw [Real.norm_of_nonneg (mul_nonneg hx.1.le (Real.rpow_nonneg (survivalFun_nonneg _ x) s))]
      exact (mul_le_mul hx.2 hs_le (Real.rpow_nonneg (survivalFun_nonneg _ x) s)
        hb_pos.le).trans_eq (mul_one b)
    · refine (integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun (fun x hx ↦ ?_)
        measurableSet_Ioi
      have hxa : ¬ x ≤ a := not_le.mpr (hab.trans hx)
      have hxb : b ≤ x := hx.le
      simp [survivalFun_uniformMeasure hab x, hxa, hxb, Real.zero_rpow hs.ne']

/-- Closed-form `cregf` of `TauCeti.Probability.uniformMeasure a b` for `0 ≤ a`, `a < b`, `0 < s`:
`cregf (uniformMeasure a b) s = a + (b - a) / (s + 1)`. -/
theorem cregf_uniformMeasure {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hs : 0 < s) :
    cregf (TauCeti.Probability.uniformMeasure a b) s = a + (b - a) / (s + 1) := by
  have hint := integrableOn_survivalFun_rpow_uniformMeasure hab hs
  have hint_a : IntegrableOn
      (fun x ↦ (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s) (Set.Ioc 0 a) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint_b : IntegrableOn
      (fun x ↦ (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s) (Set.Ioc a b) :=
    hint.mono_set (fun _ hx ↦ ha.trans_lt hx.1)
  have hint_top : IntegrableOn
      (fun x ↦ (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s) (Set.Ioi b) :=
    hint.mono_set (Set.Ioi_subset_Ioi (ha.trans hab.le))
  rw [cregf_def, ← Set.Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_a
      (hint.mono_set (Set.Ioi_subset_Ioi ha)),
    ← Set.Ioc_union_Ioi_eq_Ioi hab.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_b hint_top]
  have h1 : ∫ x in Set.Ioc 0 a,
      (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s = a := by
    have hc : ∫ x in Set.Ioc 0 a,
        (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s =
        ∫ _ in Set.Ioc 0 a, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [survivalFun_uniformMeasure hab x, ite_eq_left hx.2, Real.one_rpow]
    rw [hc]
    simp [Real.volume_real_Ioc_of_le ha]
  have h2 : ∫ x in Set.Ioc a b,
      (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s = (b - a) / (s + 1) := by
    have hcongr : ∫ x in Set.Ioc a b,
        (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s =
        ∫ x in Set.Ioc a b, (b - a) ^ (-s) * (b - x) ^ s :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        uniform_survivalFun_rpow_eq hab hx.1 hx.2 hs
    rw [hcongr, integral_const_mul, integral_Ioc_rpow_sub hab.le hs, mul_div_assoc',
      ← Real.rpow_add (sub_pos.mpr hab), show -s + (s + 1) = 1 by ring, Real.rpow_one]
  have h3 : ∫ x in Set.Ioi b,
      (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [survivalFun_uniformMeasure hab x, ite_eq_right (not_le.mpr (hab.trans hx)),
        ite_eq_left (Set.mem_Ioi.mp hx).le, Real.zero_rpow hs.ne']
  rw [h1, h2, h3, add_zero]

/-- Closed-form `wcregf` of `TauCeti.Probability.uniformMeasure a b` for `0 ≤ a`, `a < b`, `0 < s`:
`wcregf (uniformMeasure a b) s = a ^ 2 / 2 + (b - a) * (a * s + a + b) / ((s + 1) * (s + 2))`. -/
theorem wcregf_uniformMeasure {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hs : 0 < s) :
    wcregf (TauCeti.Probability.uniformMeasure a b) s =
      a ^ 2 / 2 + (b - a) * (a * s + a + b) / ((s + 1) * (s + 2)) := by
  have hint := integrableOn_mul_survivalFun_rpow_uniformMeasure hab hs
  have hint_a : IntegrableOn
      (fun x ↦ x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s) (Set.Ioc 0 a) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint_b : IntegrableOn
      (fun x ↦ x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s) (Set.Ioc a b) :=
    hint.mono_set (fun _ hx ↦ ha.trans_lt hx.1)
  have hint_top : IntegrableOn
      (fun x ↦ x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s) (Set.Ioi b) :=
    hint.mono_set (Set.Ioi_subset_Ioi (ha.trans hab.le))
  rw [wcregf_def, ← Set.Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_a
      (hint.mono_set (Set.Ioi_subset_Ioi ha)),
    ← Set.Ioc_union_Ioi_eq_Ioi hab.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_b hint_top]
  have h1 : ∫ x in Set.Ioc 0 a,
      x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s = a ^ 2 / 2 := by
    have hc : ∫ x in Set.Ioc 0 a,
        x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s =
        ∫ x in Set.Ioc 0 a, x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [survivalFun_uniformMeasure hab x, ite_eq_left hx.2, Real.one_rpow, mul_one]
    rw [hc, ← intervalIntegral.integral_of_le ha, integral_id]
    ring
  have h2 : ∫ x in Set.Ioc a b,
      x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s =
        (b - a) * (a * s + a + b) / ((s + 1) * (s + 2)) := by
    have hcongr : ∫ x in Set.Ioc a b,
        x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s =
        ∫ x in Set.Ioc a b, (b - a) ^ (-s) * (x * (b - x) ^ s) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [uniform_survivalFun_rpow_eq hab hx.1 hx.2 hs]
        ring
    rw [hcongr, integral_const_mul, integral_Ioc_mul_rpow_sub hab.le hs,
      mul_div_assoc', ← mul_assoc, ← Real.rpow_add (sub_pos.mpr hab),
      show -s + (s + 1) = 1 by ring, Real.rpow_one]
    congr 1
    ring
  have h3 : ∫ x in Set.Ioi b,
      x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [survivalFun_uniformMeasure hab x, ite_eq_right (not_le.mpr (hab.trans hx)),
        ite_eq_left (Set.mem_Ioi.mp hx).le, Real.zero_rpow hs.ne', mul_zero]
  rw [h1, h2, h3, add_zero]

/-- At left endpoint `a = 0`, `wcregf (uniformMeasure 0 b) s = b ^ 2 / ((s + 1) * (s + 2))` for
`0 < b` and `0 < s`. -/
theorem wcregf_uniformMeasure_zero_left {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    wcregf (TauCeti.Probability.uniformMeasure 0 b) s = b ^ 2 / ((s + 1) * (s + 2)) := by
  rw [wcregf_uniformMeasure le_rfl hb hs]
  ring

/-- Closed-form `dwcregf` of `TauCeti.Probability.uniformMeasure a b` for `0 ≤ a`, `a ≤ t`,
`t < b`, `0 < s`:
`dwcregf (uniformMeasure a b) s t = (b - t) * (t * (s + 2) + (b - t)) / ((s + 1) * (s + 2))`. -/
theorem dwcregf_uniformMeasure {a b s t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t < b)
    (hs : 0 < s) :
    dwcregf (TauCeti.Probability.uniformMeasure a b) s t =
      (b - t) * (t * (s + 2) + (b - t)) / ((s + 1) * (s + 2)) := by
  have hab : a < b := hat.trans_lt htb
  have hSt : survivalFun (TauCeti.Probability.uniformMeasure a b) t = (b - t) / (b - a) := by
    rw [survivalFun_uniformMeasure hab t]
    rcases hat.eq_or_lt with rfl | hat_lt
    · rw [ite_eq_left le_rfl, div_self (sub_pos.mpr hab).ne']
    · rw [ite_eq_right (not_le.mpr hat_lt), ite_eq_right (not_le.mpr htb)]
  have hint := (integrableOn_mul_survivalFun_rpow_uniformMeasure hab hs).mono_set
    (Set.Ioi_subset_Ioi (ha.trans hat))
  have hint_tb : IntegrableOn
      (fun x ↦ x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s) (Set.Ioc t b) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint_top : IntegrableOn
      (fun x ↦ x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s) (Set.Ioi b) :=
    hint.mono_set (Set.Ioi_subset_Ioi htb.le)
  rw [dwcregf_eq_div_rpow _ hs, ← Set.Ioc_union_Ioi_eq_Ioi htb.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_tb hint_top]
  have h1 : ∫ x in Set.Ioc t b,
      x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s =
        (b - a) ^ (-s) * ((b - t) ^ (s + 1) * (t * (s + 2) + (b - t)) / ((s + 1) * (s + 2))) := by
    have hcongr : ∫ x in Set.Ioc t b,
        x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s =
        ∫ x in Set.Ioc t b, (b - a) ^ (-s) * (x * (b - x) ^ s) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [uniform_survivalFun_rpow_eq hab (hat.trans_lt hx.1) hx.2 hs]
        ring
    rw [hcongr, integral_const_mul, integral_Ioc_mul_rpow_sub htb.le hs]
  have h2 : ∫ x in Set.Ioi b,
      x * (survivalFun (TauCeti.Probability.uniformMeasure a b) x) ^ s = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [survivalFun_uniformMeasure hab x, ite_eq_right (not_le.mpr (hab.trans hx)),
        ite_eq_left (Set.mem_Ioi.mp hx).le, Real.zero_rpow hs.ne', mul_zero]
  rw [h1, h2, add_zero, hSt, Real.div_rpow (sub_pos.mpr htb).le (sub_pos.mpr hab).le,
    Real.rpow_neg (sub_pos.mpr hab).le, Real.rpow_add_one (sub_pos.mpr htb).ne']
  have hba_ne : (b - a) ^ s ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hab) s).ne'
  have hbt_ne : (b - t) ^ s ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr htb) s).ne'
  have hs1 : s + 1 ≠ 0 := by linarith
  have hs2 : s + 2 ≠ 0 := by linarith
  field_simp [hba_ne, hbt_ne, hs1, hs2]

/-- Example 1 (`X ~ Uniform(0, 2)`): `cregf (uniformMeasure 0 2) s = 2 / (s + 1)` for `0 < s`. -/
theorem cregf_uniformMeasure_zero_two {s : ℝ} (hs : 0 < s) :
    cregf (TauCeti.Probability.uniformMeasure 0 2) s = 2 / (s + 1) := by
  simpa using cregf_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 2) hs

/-- Example 1 (`X ~ Uniform(0, 2)`):
`wcregf (uniformMeasure 0 2) s = 4 / ((s + 1) * (s + 2))` for `0 < s`. -/
theorem wcregf_uniformMeasure_zero_two {s : ℝ} (hs : 0 < s) :
    wcregf (TauCeti.Probability.uniformMeasure 0 2) s = 4 / ((s + 1) * (s + 2)) := by
  rw [wcregf_uniformMeasure_zero_left (by norm_num : (0 : ℝ) < 2) hs]
  norm_num

/-- Example 1 (`Y ~ Uniform(2, 4)`): `cregf (uniformMeasure 2 4) s = 2 + 2 / (s + 1)` for
`0 < s`. -/
theorem cregf_uniformMeasure_two_four {s : ℝ} (hs : 0 < s) :
    cregf (TauCeti.Probability.uniformMeasure 2 4) s = 2 + 2 / (s + 1) := by
  rw [cregf_uniformMeasure (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 4) hs]
  norm_num

/-- Example 1 (`Y ~ Uniform(2, 4)`):
`wcregf (uniformMeasure 2 4) s = 2 + 4 * (s + 3) / ((s + 1) * (s + 2))` for `0 < s`. -/
theorem wcregf_uniformMeasure_two_four {s : ℝ} (hs : 0 < s) :
    wcregf (TauCeti.Probability.uniformMeasure 2 4) s =
      2 + 4 * (s + 3) / ((s + 1) * (s + 2)) := by
  rw [wcregf_uniformMeasure (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 4) hs]
  ring

/-- Example 1 comparison: for all `0 < s`,
`wcregf (uniformMeasure 0 2) s < wcregf (uniformMeasure 2 4) s`. -/
theorem wcregf_uniformMeasure_zero_two_lt_two_four {s : ℝ} (hs : 0 < s) :
    wcregf (TauCeti.Probability.uniformMeasure 0 2) s <
      wcregf (TauCeti.Probability.uniformMeasure 2 4) s := by
  rw [wcregf_uniformMeasure_zero_two hs, wcregf_uniformMeasure_two_four hs]
  have hden : 0 < (s + 1) * (s + 2) := by positivity
  have hnum : (4 : ℝ) < 4 * (s + 3) := by linarith
  have hdiv : 4 / ((s + 1) * (s + 2)) < 4 * (s + 3) / ((s + 1) * (s + 2)) :=
    div_lt_div_of_pos_right hnum hden
  linarith

end Uniform

/-! ### Exponential, Pareto, Lomax, and Rayleigh tables -/

section Tables

/-- On `(0, ∞)`, `x ↦ (survivalFun (expMeasure lam) x) ^ s` is Lebesgue integrable for
`0 < lam` and `0 < s`. -/
theorem integrableOn_survivalFun_rpow_expMeasure {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn (fun x ↦ (survivalFun (expMeasure lam) x) ^ s) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (a := -(s * lam)) (by nlinarith) 0).congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  rw [survivalFun_expMeasure_of_nonneg hlam hx.le, ← Real.exp_mul]
  exact congrArg Real.exp (by ring)

/-- On `(0, ∞)`, `x ↦ x * (survivalFun (expMeasure lam) x) ^ s` is Lebesgue integrable for
`0 < lam` and `0 < s`. -/
theorem integrableOn_mul_survivalFun_rpow_expMeasure {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn (fun x ↦ x * (survivalFun (expMeasure lam) x) ^ s) (Set.Ioi 0) := by
  have hsl : 0 < s * lam := mul_pos hs hlam
  have h1 : IntegrableOn (fun x ↦ (s * lam * Real.exp (-(s * lam * x))) * x) (Set.Ioi 0) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hsl (fun x : ℝ ↦ x)).mp
        ((TauCeti.Probability.integrable_pow_expMeasure hsl 1).congr
          (ae_of_all _ fun x ↦ pow_one x))
  refine IntegrableOn.congr_fun (h1.const_mul (s * lam)⁻¹) (fun x hx ↦ ?_) measurableSet_Ioi
  rw [survivalFun_expMeasure_of_nonneg hlam hx.le, ← Real.exp_mul,
    show -lam * x * s = -(s * lam * x) by ring]
  have hsl_ne : s * lam ≠ 0 := hsl.ne'
  field_simp [hsl_ne]

/-- Closed-form `cregf` of `expMeasure lam` for `0 < lam` and `0 < s`: `1 / (s * lam)`. -/
theorem cregf_expMeasure {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    cregf (expMeasure lam) s = 1 / (s * lam) := by
  rw [cregf_def]
  have hcongr : ∫ x in Set.Ioi 0, (survivalFun (expMeasure lam) x) ^ s =
      ∫ x in Set.Ioi 0, Real.exp (-(s * lam) * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [survivalFun_expMeasure_of_nonneg hlam hx.le, ← Real.exp_mul]
      exact congrArg Real.exp (by ring)
  rw [hcongr, integral_exp_mul_Ioi (a := -(s * lam)) (by nlinarith) 0]
  simp only [mul_zero, Real.exp_zero, div_neg]
  ring

/-- Closed-form `wcregf` of `expMeasure lam` for `0 < lam` and `0 < s`: `1 / (s ^ 2 * lam ^ 2)`. -/
theorem wcregf_expMeasure {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    wcregf (expMeasure lam) s = 1 / (s ^ 2 * lam ^ 2) := by
  have hsl : 0 < s * lam := mul_pos hs hlam
  have hid := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hsl (fun x : ℝ ↦ x)
  rw [TauCeti.Probability.integral_id_expMeasure hsl] at hid
  have hcongr : ∫ x in Set.Ioi 0, x * (survivalFun (expMeasure lam) x) ^ s =
      (s * lam)⁻¹ * ∫ x in Set.Ioi 0, (s * lam * Real.exp (-(s * lam * x))) • x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [survivalFun_expMeasure_of_nonneg hlam hx.le, ← Real.exp_mul,
      show -lam * x * s = -(s * lam * x) by ring, smul_eq_mul]
    have hsl_ne : s * lam ≠ 0 := hsl.ne'
    field_simp [hsl_ne]
  rw [wcregf_def, hcongr, ← hid]
  ring

/-- Closed-form `dwcregf` of `expMeasure lam` for `0 < lam`, `0 < s`, and `0 ≤ t`:
`(1 + lam * s * t) / (s * lam) ^ 2`. -/
theorem dwcregf_expMeasure {lam s t : ℝ} (hlam : 0 < lam) (hs : 0 < s) (ht : 0 ≤ t) :
    dwcregf (expMeasure lam) s t = (1 + lam * s * t) / (s * lam) ^ 2 := by
  rw [dwcregf_def]
  have hcongr :
      ∫ x in Set.Ioi t, x * (survivalFun (expMeasure lam) x / survivalFun (expMeasure lam) t) ^ s =
        ∫ x in Set.Ioi t, x * Real.exp (-(s * lam) * (x - t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [survivalFun_expMeasure_of_nonneg hlam (ht.trans hx.le),
        survivalFun_expMeasure_of_nonneg hlam ht, ← Real.exp_sub, ← Real.exp_mul]
      exact congrArg (x * Real.exp ·) (by ring)
  rw [hcongr, setIntegral_Ioi_shift_add]
  have hcongr2 :
      ∫ v in Set.Ioi 0, (v + t) * Real.exp (-(s * lam) * (v + t - t)) =
        ∫ v in Set.Ioi 0, (v * (survivalFun (expMeasure lam) v) ^ s +
          t * (survivalFun (expMeasure lam) v) ^ s) :=
    setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
      rw [survivalFun_expMeasure_of_nonneg hlam hv.le, ← Real.exp_mul,
        show -lam * v * s = -(s * lam) * v by ring, add_sub_cancel_right, add_mul]
  have hint1 := integrableOn_mul_survivalFun_rpow_expMeasure hlam hs
  have hint2 := (integrableOn_survivalFun_rpow_expMeasure hlam hs).const_mul t
  rw [hcongr2, integral_add hint1 hint2, integral_const_mul, ← wcregf_def, ← cregf_def,
    wcregf_expMeasure hlam hs, cregf_expMeasure hlam hs]
  have hsl_ne : s * lam ≠ 0 := (mul_pos hs hlam).ne'
  field_simp [hsl_ne]

private lemma survivalFun_paretoMeasure_one {lam x : ℝ} (hlam : 0 < lam) :
    survivalFun (paretoMeasure 1 lam) x = if x < 1 then 1 else x ^ (-lam) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_paretoMeasure_eq one_pos hlam x]
  split_ifs with hx
  · norm_num
  · have hx1 : 1 ≤ x := not_lt.mp hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    rw [sub_sub_cancel, one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]

private lemma pareto_mul_survivalFun_rpow_eq {lam s x : ℝ} (hlam : 0 < lam) (h2 : 2 < lam * s)
    (hx : 1 < x) :
    x * (survivalFun (paretoMeasure 1 lam) x) ^ s = x ^ (1 - lam * s) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [survivalFun_paretoMeasure_one hlam, ite_eq_right (not_lt.mpr hx.le),
    ← Real.rpow_mul hx0.le, ← Real.rpow_one_add' hx0.le (by linarith : 1 + -lam * s ≠ 0)]
  exact congrArg (x ^ ·) (by ring)

/-- On `(0, ∞)`, `x ↦ x * (survivalFun (paretoMeasure 1 lam) x) ^ s` is Lebesgue integrable for
`0 < lam` and `2 < lam * s`. -/
theorem integrableOn_mul_survivalFun_rpow_paretoMeasure {lam s : ℝ} (hlam : 0 < lam)
    (h2 : 2 < lam * s) :
    IntegrableOn (fun x ↦ x * (survivalFun (paretoMeasure 1 lam) x) ^ s) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioc
    dsimp only [id_eq]
    rcases hx.2.eq_or_lt with rfl | hx1
    · rw [survivalFun_paretoMeasure_one hlam, ite_eq_right (lt_irrefl 1), Real.one_rpow,
        Real.one_rpow, mul_one]
    · rw [survivalFun_paretoMeasure_one hlam, ite_eq_left hx1, Real.one_rpow, mul_one]
  · exact (integrableOn_Ioi_rpow_of_lt (a := 1 - lam * s) (by linarith) zero_lt_one).congr_fun
      (fun x hx ↦ (pareto_mul_survivalFun_rpow_eq hlam h2 hx).symm) measurableSet_Ioi

/-- Closed-form `wcregf` of `paretoMeasure 1 lam` for `0 < lam` and `2 < lam * s`:
`1 / 2 + 1 / (lam * s - 2)`. -/
theorem wcregf_paretoMeasure {lam s : ℝ} (hlam : 0 < lam) (h2 : 2 < lam * s) :
    wcregf (paretoMeasure 1 lam) s = 1 / 2 + 1 / (lam * s - 2) := by
  have hint := integrableOn_mul_survivalFun_rpow_paretoMeasure hlam h2
  have hint1 : IntegrableOn (fun x ↦ x * (survivalFun (paretoMeasure 1 lam) x) ^ s) (Set.Ioc 0 1) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun x ↦ x * (survivalFun (paretoMeasure 1 lam) x) ^ s) (Set.Ioi 1) :=
    hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [wcregf_def, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
  have h1 : ∫ x in Set.Ioc 0 1, x * (survivalFun (paretoMeasure 1 lam) x) ^ s = 1 / 2 := by
    have hc : ∫ x in Set.Ioc 0 1, x * (survivalFun (paretoMeasure 1 lam) x) ^ s =
        ∫ x in Set.Ioc 0 1, x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rcases hx.2.eq_or_lt with rfl | hx1
        · rw [survivalFun_paretoMeasure_one hlam, ite_eq_right (lt_irrefl 1), Real.one_rpow,
            Real.one_rpow, mul_one]
        · rw [survivalFun_paretoMeasure_one hlam, ite_eq_left hx1, Real.one_rpow, mul_one]
    rw [hc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have h2_int : ∫ x in Set.Ioi 1, x * (survivalFun (paretoMeasure 1 lam) x) ^ s =
      1 / (lam * s - 2) := by
    have hc : ∫ x in Set.Ioi 1, x * (survivalFun (paretoMeasure 1 lam) x) ^ s =
        ∫ x in Set.Ioi 1, x ^ (1 - lam * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ pareto_mul_survivalFun_rpow_eq hlam h2 hx
    rw [hc, integral_Ioi_rpow_of_lt (a := 1 - lam * s) (by linarith) zero_lt_one, Real.one_rpow]
    have hden : lam * s - 2 ≠ 0 := by linarith
    have hden' : 2 - lam * s ≠ 0 := by linarith
    rw [show 1 - lam * s + 1 = 2 - lam * s by ring, div_eq_div_iff hden' hden]
    ring
  rw [h1, h2_int]

/-- Closed-form `dwcregf` of `paretoMeasure 1 lam` for `0 < lam`, `2 < lam * s`, and `1 ≤ t`:
`t ^ 2 / (lam * s - 2)`. -/
theorem dwcregf_paretoMeasure {lam s t : ℝ} (hlam : 0 < lam) (h2 : 2 < lam * s) (ht : 1 ≤ t) :
    dwcregf (paretoMeasure 1 lam) s t = t ^ 2 / (lam * s - 2) := by
  have hs : 0 < s := by nlinarith
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [dwcregf_eq_div_rpow _ hs]
  have hnum : ∫ x in Set.Ioi t, x * (survivalFun (paretoMeasure 1 lam) x) ^ s =
      t ^ (2 - lam * s) / (lam * s - 2) := by
    have hc : ∫ x in Set.Ioi t, x * (survivalFun (paretoMeasure 1 lam) x) ^ s =
        ∫ x in Set.Ioi t, x ^ (1 - lam * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : t < x) ↦
        pareto_mul_survivalFun_rpow_eq hlam h2 (ht.trans_lt hx)
    rw [hc, integral_Ioi_rpow_of_lt (a := 1 - lam * s) (by linarith) ht0,
      show 1 - lam * s + 1 = 2 - lam * s by ring]
    have hden : lam * s - 2 ≠ 0 := by linarith
    have hden' : 2 - lam * s ≠ 0 := by linarith
    rw [div_eq_div_iff hden' hden]
    ring
  have hden : (survivalFun (paretoMeasure 1 lam) t) ^ s = t ^ (-lam * s) := by
    rw [survivalFun_paretoMeasure_one hlam, ite_eq_right (not_lt.mpr ht), ← Real.rpow_mul ht0.le]
  rw [hnum, hden, div_div, mul_comm (lam * s - 2), ← div_div, ← Real.rpow_sub ht0,
    show 2 - lam * s - -lam * s = (2 : ℝ) by ring, Real.rpow_two]

private lemma lomax_mul_survivalFun_rpow_eq {m n s x : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h2 : 2 < n * s) (hx : 0 ≤ x) :
    x * (survivalFun (lomaxMeasure m n) x) ^ s =
      m ^ (n * s) * ((x + m) ^ (1 - n * s) - m * (x + m) ^ (-n * s)) := by
  have hxm : 0 < x + m := by linarith
  rw [survivalFun_lomaxMeasure_of_nonneg hm hn hx, ← Real.rpow_mul (by positivity),
    Real.div_rpow hm.le (by linarith : 0 ≤ m + x), add_comm m x,
    show x * (m ^ (n * s) / (x + m) ^ (n * s)) = m ^ (n * s) * (x * (x + m) ^ (-n * s)) by
      rw [show -n * s = -(n * s) by ring, Real.rpow_neg hxm.le]; ring,
    show x * (x + m) ^ (-n * s) = ((x + m) - m) * (x + m) ^ (-n * s) by ring, sub_mul,
    ← Real.rpow_one_add' hxm.le (by linarith : 1 + -n * s ≠ 0),
    show 1 + -n * s = 1 - n * s by ring]

private lemma integrableOn_mul_survivalFun_rpow_lomaxMeasure_Ioi {m n s t : ℝ} (hm : 0 < m)
    (hn : 0 < n) (h2 : 2 < n * s) (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ x * (survivalFun (lomaxMeasure m n) x) ^ s) (Set.Ioi t) := by
  have hi1 : IntegrableOn (fun x ↦ (x + m) ^ (1 - n * s)) (Set.Ioi t) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)
  have hi2 : IntegrableOn (fun x ↦ m * (x + m) ^ (-n * s)) (Set.Ioi t) :=
    (integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)).const_mul m
  exact IntegrableOn.congr_fun ((hi1.sub hi2).const_mul (m ^ (n * s)))
    (fun x hx ↦ (lomax_mul_survivalFun_rpow_eq hm hn h2 (ht.trans (Set.mem_Ioi.mp hx).le)).symm)
    measurableSet_Ioi

/-- On `(0, ∞)`, `x ↦ x * (survivalFun (lomaxMeasure m n) x) ^ s` is Lebesgue integrable for
`0 < m`, `0 < n`, and `2 < n * s`. -/
theorem integrableOn_mul_survivalFun_rpow_lomaxMeasure {m n s : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h2 : 2 < n * s) :
    IntegrableOn (fun x ↦ x * (survivalFun (lomaxMeasure m n) x) ^ s) (Set.Ioi 0) :=
  integrableOn_mul_survivalFun_rpow_lomaxMeasure_Ioi hm hn h2 le_rfl

private lemma setIntegral_Ioi_mul_survivalFun_rpow_lomaxMeasure {m n s t : ℝ} (hm : 0 < m)
    (hn : 0 < n) (h2 : 2 < n * s) (ht : 0 ≤ t) :
    ∫ x in Set.Ioi t, x * (survivalFun (lomaxMeasure m n) x) ^ s =
      m ^ (n * s) * ((t + m) ^ (2 - n * s) / (n * s - 2) -
        m * (t + m) ^ (1 - n * s) / (n * s - 1)) := by
  have hi1 : IntegrableOn (fun x ↦ (x + m) ^ (1 - n * s)) (Set.Ioi t) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)
  have hi2 : IntegrableOn (fun x ↦ m * (x + m) ^ (-n * s)) (Set.Ioi t) :=
    (integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)).const_mul m
  have hcongr : ∫ x in Set.Ioi t, x * (survivalFun (lomaxMeasure m n) x) ^ s =
      ∫ x in Set.Ioi t, m ^ (n * s) * ((x + m) ^ (1 - n * s) - m * (x + m) ^ (-n * s)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      lomax_mul_survivalFun_rpow_eq hm hn h2 (ht.trans (Set.mem_Ioi.mp hx).le)
  rw [hcongr, integral_const_mul, integral_sub hi1 hi2, integral_const_mul,
    integral_Ioi_add_rpow_of_lt (by linarith) (by linarith),
    integral_Ioi_add_rpow_of_lt (by linarith) (by linarith),
    show 1 - n * s + 1 = 2 - n * s by ring, show -n * s + 1 = 1 - n * s by ring]
  have hd1 : n * s - 1 ≠ 0 := by linarith
  have hd2 : n * s - 2 ≠ 0 := by linarith
  have hd1' : 1 - n * s ≠ 0 := by linarith
  have hd2' : 2 - n * s ≠ 0 := by linarith
  congr 1
  field_simp [hd1, hd2, hd1', hd2']
  ring

/-- Closed-form `wcregf` of `lomaxMeasure m n` for `0 < m`, `0 < n`, and `2 < n * s`:
`m ^ 2 / ((2 - n * s) * (1 - n * s))`. -/
theorem wcregf_lomaxMeasure {m n s : ℝ} (hm : 0 < m) (hn : 0 < n) (h2 : 2 < n * s) :
    wcregf (lomaxMeasure m n) s = m ^ 2 / ((2 - n * s) * (1 - n * s)) := by
  rw [wcregf_def, setIntegral_Ioi_mul_survivalFun_rpow_lomaxMeasure hm hn h2 le_rfl, zero_add]
  have hd1 : n * s - 1 ≠ 0 := by linarith
  have hd2 : n * s - 2 ≠ 0 := by linarith
  have hd1' : 1 - n * s ≠ 0 := by linarith
  have hd2' : 2 - n * s ≠ 0 := by linarith
  rw [mul_sub, mul_div_assoc', ← Real.rpow_add hm, show n * s + (2 - n * s) = 2 by ring,
    Real.rpow_two, show m ^ (n * s) * (m * m ^ (1 - n * s) / (n * s - 1)) =
      (m * (m ^ (n * s) * m ^ (1 - n * s))) / (n * s - 1) by ring,
    ← Real.rpow_add hm, show n * s + (1 - n * s) = 1 by ring, Real.rpow_one]
  field_simp [hd1, hd2, hd1', hd2']
  ring

/-- Positive-denominator form of `wcregf` for `lomaxMeasure m n` (`0 < m`, `0 < n`, `2 < n * s`):
`m ^ 2 / ((n * s - 2) * (n * s - 1))`. -/
theorem wcregf_lomaxMeasure_eq_div_sub {m n s : ℝ} (hm : 0 < m) (hn : 0 < n) (h2 : 2 < n * s) :
    wcregf (lomaxMeasure m n) s = m ^ 2 / ((n * s - 2) * (n * s - 1)) := by
  rw [wcregf_lomaxMeasure hm hn h2]
  ring

/-- Closed-form `dwcregf` of `lomaxMeasure m n` for `0 < m`, `0 < n`, `2 < n * s`, and `0 ≤ t`:
`(m + t) / (n * s - 1) * (t + (m + t) / (n * s - 2))`. -/
theorem dwcregf_lomaxMeasure {m n s t : ℝ} (hm : 0 < m) (hn : 0 < n) (h2 : 2 < n * s)
    (ht : 0 ≤ t) :
    dwcregf (lomaxMeasure m n) s t = (m + t) / (n * s - 1) * (t + (m + t) / (n * s - 2)) := by
  have hs : 0 < s := by nlinarith
  have hmt : 0 < m + t := by linarith
  rw [dwcregf_eq_div_rpow _ hs,
    setIntegral_Ioi_mul_survivalFun_rpow_lomaxMeasure hm hn h2 ht,
    survivalFun_lomaxMeasure_of_nonneg hm hn ht,
    ← Real.rpow_mul (by positivity), Real.div_rpow hm.le hmt.le]
  have hm_ne : m ^ (n * s) ≠ 0 := (Real.rpow_pos_of_pos hm (n * s)).ne'
  rw [add_comm t m, div_eq_mul_inv, inv_div,
    show m ^ (n * s) * ((m + t) ^ (2 - n * s) / (n * s - 2) -
        m * (m + t) ^ (1 - n * s) / (n * s - 1)) *
      ((m + t) ^ (n * s) / m ^ (n * s)) =
      (m ^ (n * s) * (m ^ (n * s))⁻¹) *
        (((m + t) ^ (2 - n * s) * (m + t) ^ (n * s)) / (n * s - 2) -
          m * ((m + t) ^ (1 - n * s) * (m + t) ^ (n * s)) / (n * s - 1)) by ring,
    mul_inv_cancel₀ hm_ne, one_mul, ← Real.rpow_add hmt, ← Real.rpow_add hmt,
    show 2 - n * s + n * s = 2 by ring, show 1 - n * s + n * s = 1 by ring,
    Real.rpow_two, Real.rpow_one]
  have hd1 : n * s - 1 ≠ 0 := by linarith
  have hd2 : n * s - 2 ≠ 0 := by linarith
  field_simp [hd1, hd2]
  ring

/-- Closed-form `wcregf` of `rayleighMeasure σ` for `0 < σ` and `0 < s`: `σ ^ 2 / s`. -/
theorem wcregf_rayleighMeasure {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    wcregf (rayleighMeasure σ) s = σ ^ 2 / s := by
  have hb : 0 < s / (2 * σ ^ 2) := by positivity
  rw [wcregf_def]
  have hcongr : ∫ x in Set.Ioi 0, x * (survivalFun (rayleighMeasure σ) x) ^ s =
      ∫ x in Set.Ioi 0, x * Real.exp (-(s / (2 * σ ^ 2)) * x ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [survivalFun_rayleighMeasure_of_nonneg hσ hx.le, ← Real.exp_mul]
      exact congrArg (x * Real.exp ·) (by ring)
  rw [hcongr, integral_Ioi_mul_exp_neg_mul_sq hb 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one]
  field_simp [hs.ne', hσ.ne']

end Tables

/-! ### Affine transformation, proportional hazards, and series systems -/

section StructuralProperties

/-- Scaling `wcregf` by a positive factor `a > 0`:
`wcregf (μ.map fun x ↦ a * x) s = a ^ 2 * wcregf μ s`. -/
theorem wcregf_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) (s : ℝ) :
    wcregf (μ.map fun x ↦ a * x) s = a ^ 2 * wcregf μ s := by
  let ν : Measure ℝ := μ.map fun x ↦ a * x
  have hS : ∀ y : ℝ, survivalFun ν y = survivalFun μ (y / a) := fun y ↦ by
    rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
      map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ioi, div_lt_iff₀' ha]
  rw [wcregf_def, wcregf_def]
  have hcongr : ∫ y in Set.Ioi 0, y * (survivalFun ν y) ^ s =
      ∫ y in Set.Ioi 0, y * (survivalFun μ (y / a)) ^ s :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [hS y]
  rw [hcongr]
  have hcomp := integral_comp_mul_left_Ioi' (fun y ↦ y * (survivalFun μ (y / a)) ^ s) 0 ha
  rw [mul_zero, smul_eq_mul] at hcomp
  rw [← hcomp]
  have hcongr2 : ∫ x in Set.Ioi 0, (a * x) * (survivalFun μ ((a * x) / a)) ^ s =
      ∫ x in Set.Ioi 0, a * (x * (survivalFun μ x) ^ s) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [mul_div_cancel_left₀ _ ha.ne', mul_assoc]
  rw [hcongr2, integral_const_mul]
  ring

/-- Affine transformation of `wcregf` for a nonnegative probability law:
`wcregf (μ.map fun x ↦ a * x + b) s = a ^ 2 * wcregf μ s + a * b * cregf μ s + b ^ 2 / 2`
for `0 < a`, `0 ≤ b`, `0 < s`. -/
theorem wcregf_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {a b s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hs : 0 < s)
    (hC : IntegrableOn (fun x ↦ (survivalFun μ x) ^ s) (Set.Ioi 0))
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    wcregf (μ.map fun x ↦ a * x + b) s =
      a ^ 2 * wcregf μ s + a * b * cregf μ s + b ^ 2 / 2 := by
  let ν : Measure ℝ := μ.map fun x ↦ a * x + b
  have hS : ∀ y : ℝ, survivalFun ν y = survivalFun μ ((y - b) / a) := fun y ↦ by
    rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
      map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ioi, div_lt_iff₀' ha]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hS_lt_b : ∀ {y : ℝ}, y < b → survivalFun ν y = 1 := fun {y} hy ↦ by
    rw [hS y]
    have hdiv : (y - b) / a < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hy) ha
    exact survivalFun_eq_one_of_measure_Iic_eq_zero
      (measure_mono_null (Set.Iic_subset_Iio.mpr hdiv) h0)
  have hint_left : IntegrableOn (fun y ↦ y * (survivalFun ν y) ^ s) (Set.Ioc 0 b) := by
    refine (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono'
      (measurable_id.mul ((measurable_survivalFun ν).pow_const s)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg hy.1.le (Real.rpow_nonneg (survivalFun_nonneg ν y) s))]
    exact mul_le_of_le_one_right hy.1.le
      (Real.rpow_le_one (survivalFun_nonneg ν y) (survivalFun_le_one ν y) hs.le)
  have hint_right : IntegrableOn (fun y ↦ y * (survivalFun ν y) ^ s) (Set.Ioi b) := by
    rw [integrableOn_Ioi_shift_add_iff]
    have hcomp :
        IntegrableOn (fun x ↦ (a * x + b) * (survivalFun ν (a * x + b)) ^ s) (Set.Ioi 0) := by
      have hlin : (fun x ↦ (a * x + b) * (survivalFun μ x) ^ s) =
          fun x ↦ a * (x * (survivalFun μ x) ^ s) + b * (survivalFun μ x) ^ s := by
        ext x
        ring
      have hlin_int : IntegrableOn (fun x ↦ (a * x + b) * (survivalFun μ x) ^ s) (Set.Ioi 0) := by
        rw [hlin]
        exact (hW.const_mul a).add (hC.const_mul b)
      refine hlin_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      rw [hS (a * x + b), add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
    have hiff := integrableOn_Ioi_comp_mul_left_iff
      (fun u ↦ (u + b) * (survivalFun ν (u + b)) ^ s) 0 ha
    rw [mul_zero] at hiff
    refine hiff.mp ?_
    simpa only [add_comm] using hcomp
  rw [wcregf_def, ← Set.Ioc_union_Ioi_eq_Ioi hb,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_left hint_right]
  have h1 : ∫ y in Set.Ioc 0 b, y * (survivalFun ν y) ^ s = b ^ 2 / 2 := by
    have hc : ∫ y in Set.Ioc 0 b, y * (survivalFun ν y) ^ s = ∫ y in Set.Ioc 0 b, y := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
        rw [hS_lt_b hy.2, Real.one_rpow, mul_one]
    rw [hc, ← intervalIntegral.integral_of_le hb, integral_id]
    ring
  have h2 : ∫ y in Set.Ioi b, y * (survivalFun ν y) ^ s =
      a ^ 2 * wcregf μ s + a * b * cregf μ s := by
    rw [setIntegral_Ioi_shift_add]
    have hcomp := integral_comp_mul_left_Ioi'
      (fun u ↦ (u + b) * (survivalFun ν (u + b)) ^ s) 0 ha
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [← hcomp]
    have hcongr : ∫ x in Set.Ioi 0, (a * x + b) * (survivalFun ν (a * x + b)) ^ s =
        ∫ x in Set.Ioi 0,
          (a * (x * (survivalFun μ x) ^ s) + b * (survivalFun μ x) ^ s) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [hS (a * x + b), add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
        ring
    rw [hcongr, integral_add (hW.const_mul a) (hC.const_mul b), integral_const_mul,
      integral_const_mul, ← wcregf_def, ← cregf_def]
    ring
  rw [h1, h2]
  ring

/-- Proportional hazards property: if `∀ x > 0, survivalFun ν x = (survivalFun μ x) ^ θ` with
`0 < θ` and `0 < s`, then `wcregf ν s = wcregf μ (s * θ)`. -/
theorem wcregf_of_survivalFun_rpow {μ ν : Measure ℝ} {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s)
    (hS : ∀ x > 0, survivalFun ν x = (survivalFun μ x) ^ θ) :
    wcregf ν s = wcregf μ (s * θ) := by
  rw [wcregf_def, wcregf_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [hS x hx]
  rcases (survivalFun_nonneg μ x).eq_or_lt with hzero | hpos
  · rw [← hzero, Real.zero_rpow hθ.ne', Real.zero_rpow hs.ne', Real.zero_rpow (mul_pos hs hθ).ne']
  · rw [← Real.rpow_mul hpos.le, mul_comm θ s]

/-- Series system property: for `n` i.i.d. components with common law `μ`, the WCREGF of the
minimum equals `wcregf μ (n * s)`. -/
theorem wcregf_min_iid {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : Measure ℝ} {X : ι → Ω → ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {s : ℝ} (hs : 0 < s) :
    wcregf (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) s =
      wcregf μ ((Fintype.card ι : ℝ) * s) := by
  have hθ : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hS : ∀ x > 0,
      survivalFun (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) x =
        (survivalFun μ x) ^ (Fintype.card ι : ℝ) := fun x _ ↦ by
    rw [survivalFun_min_indep hindep hlaw x, Finset.prod_const, Finset.card_univ,
      Real.rpow_natCast]
  rw [wcregf_of_survivalFun_rpow hθ hs hS, mul_comm s]

end StructuralProperties

/-! ### Theorem 1: Shannon entropy lower bound -/

section EntropyBound

private lemma nullSingletonClass_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) : NullSingletonClass μ :=
  ⟨fun x ↦ (hμ ▸ withDensity_absolutelyContinuous _ _) (measure_singleton x)⟩

private lemma measure_survivalFun_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : μ {x : ℝ | survivalFun μ x = 0} = 0 := by
  have hlt1 : {x : ℝ | cdf μ x < 1} = ⋃ n : ℕ, {x : ℝ | cdf μ x ≤ 1 - 1 / ((n : ℝ) + 2)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨n, ?_⟩
      have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by gcongr; linarith
      linarith
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ ↦ {x : ℝ | cdf μ x ≤ 1 - 1 / ((n : ℝ) + 2)} := by
    intro a b hab x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hle : (1 : ℝ) / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) := by gcongr
    exact hx.trans (by linarith)
  have hmeas_lt1 : μ {x : ℝ | cdf μ x < 1} = 1 := by
    rw [hlt1, hmono.measure_iUnion]
    have hval : ∀ n : ℕ, μ {x : ℝ | cdf μ x ≤ 1 - 1 / ((n : ℝ) + 2)} =
        ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) := fun n ↦
      Measure.cdf_sublevel_measure μ (1 - 1 / ((n : ℝ) + 2)) (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith)
    simp_rw [hval]
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.continuous_ofReal.tendsto 1 |>.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp; ring
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab ↦
      ENNReal.ofReal_le_ofReal (by
        have hle : (1 : ℝ) / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) := by gcongr
        linarith)) htend
  have hset : {x : ℝ | survivalFun μ x = 0} = {x : ℝ | cdf μ x < 1}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, survivalFun_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (sub_nonpos.mpr h)
      (sub_nonneg.mpr (cdf_le_one μ x))⟩
  have hm_lt1 : MeasurableSet {x : ℝ | cdf μ x < 1} :=
    measurableSet_lt (monotone_cdf μ).measurable measurable_const
  rw [hset, measure_compl hm_lt1 (measure_ne_top μ _), measure_univ, hmeas_lt1, tsub_self]

private lemma ae_eq_zero_of_density_on_null {f : ℝ → ℝ}
    (hfm : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) {s : Set ℝ} (hs : MeasurableSet s)
    (hμs : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) s = 0) :
    ∀ᵐ x ∂volume.restrict s, f x = 0 := by
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict] at hμs
  filter_upwards [hμs, ae_restrict_of_ae hnn] with x h0 hx
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) hx

/-- For a probability measure `μ` on `[0, ∞)` with Lebesgue density `f`, `x ↦ f x * log S_μ(x)`
is integrable on `(0, ∞)` with integral `-1`. -/
theorem integral_density_mul_log_survivalFun_eq_neg_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) :
    IntegrableOn (fun x ↦ f x * Real.log (survivalFun μ x)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi 0, f x * Real.log (survivalFun μ x) = -1 := by
  let _ : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  let g : ℝ → ℝ := fun x ↦ max (hfm.mk f x) 0
  have hgm : Measurable g := hfm.measurable_mk.max measurable_const
  have hgnn : ∀ x, 0 ≤ g x := fun x ↦ le_max_right _ _
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [hfm.ae_eq_mk, hnn] with x hmk hx
    change (0 : ℝ) ≤ f x at hx
    dsimp only [g]
    rw [← hmk, max_eq_left hx]
  have hμg : μ = volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
    rw [hμ]
    exact withDensity_congr_ae (hfg.mono fun x h ↦ by dsimp only; rw [h])
  have hμIic : μ (Set.Iic 0) = 0 := by
    rw [← Set.Iio_union_right]
    exact measure_union_null h0 (measure_singleton 0)
  let K : ℝ → ℝ → ℝ≥0∞ := fun x u ↦
    if survivalFun μ x < u then ENNReal.ofReal (g x / u) else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite
      (measurableSet_lt ((measurable_survivalFun μ).comp measurable_fst) measurable_snd)
      ((hgm.comp measurable_fst).div measurable_snd).ennreal_ofReal
      measurable_const
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume.restrict (Set.Ioo (0 : ℝ) 1)) hK_meas.aemeasurable
  have hrhs_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ x in Set.Ioi (0 : ℝ), K x u = 1 := fun u hu ↦ by
    have hset : MeasurableSet {x : ℝ | survivalFun μ x < u} :=
      measurableSet_lt (measurable_survivalFun μ) measurable_const
    have hcongr : ∫⁻ x in Set.Ioi (0 : ℝ), K x u =
        ∫⁻ x in Set.Ioi (0 : ℝ) ∩ {x : ℝ | survivalFun μ x < u},
          ENNReal.ofReal u⁻¹ * ENNReal.ofReal (g x) := by
      rw [← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator (measurableSet_Ioi.inter hset)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [K]
      simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · by_cases hxu : survivalFun μ x < u
        · rw [ite_eq_left hx, ite_eq_left hxu, ite_eq_left ⟨hx, hxu⟩, div_eq_inv_mul,
            ENNReal.ofReal_mul (inv_nonneg.mpr hu.1.le)]
        · rw [ite_eq_left hx, ite_eq_right hxu, ite_eq_right fun h ↦ hxu h.2]
      · rw [ite_eq_right hx, ite_eq_right fun h ↦ hx h.1]
    rw [hcongr, lintegral_const_mul _ hgm.ennreal_ofReal, ← withDensity_apply _
      (measurableSet_Ioi.inter hset), ← hμg]
    have hμ_inter : μ (Set.Ioi 0 ∩ {x : ℝ | survivalFun μ x < u}) =
        μ {x : ℝ | survivalFun μ x < u} := by
      have hsplit : {x : ℝ | survivalFun μ x < u} =
          (Set.Ioi 0 ∩ {x : ℝ | survivalFun μ x < u}) ∪
            (Set.Iic 0 ∩ {x : ℝ | survivalFun μ x < u}) := by
        ext x
        simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iic, mem_ofPred_eq]
        constructor
        · intro hx
          rcases le_or_gt x 0 with hx0 | hx0
          · exact Or.inr ⟨hx0, hx⟩
          · exact Or.inl ⟨hx0, hx⟩
        · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
      have hdisj : Disjoint (Set.Ioi 0 ∩ {x : ℝ | survivalFun μ x < u})
          (Set.Iic 0 ∩ {x : ℝ | survivalFun μ x < u}) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx2.1 hx1.1
      have hnull : μ (Set.Iic 0 ∩ {x : ℝ | survivalFun μ x < u}) = 0 :=
        measure_mono_null Set.inter_subset_left hμIic
      have hmeas_union := measure_union₀ (μ := μ)
        (measurableSet_Iic.inter hset).nullMeasurableSet hdisj.aedisjoint
      rw [← hsplit, hnull, add_zero] at hmeas_union
      exact hmeas_union.symm
    have hsub_u : μ {x : ℝ | survivalFun μ x < u} = ENNReal.ofReal u := by
      have hcompl : {x : ℝ | survivalFun μ x < u} = {x : ℝ | cdf μ x ≤ 1 - u}ᶜ := by
        ext x
        simp only [mem_ofPred_eq, mem_compl_iff, not_le, survivalFun_def]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hm_le : MeasurableSet {x : ℝ | cdf μ x ≤ 1 - u} :=
        measurableSet_le (monotone_cdf μ).measurable measurable_const
      rw [hcompl, measure_compl hm_le (measure_ne_top μ _), measure_univ,
        Measure.cdf_sublevel_measure μ (1 - u) (by linarith [hu.1]),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hu.2.le)]
      congr 1
      ring
    rw [hμ_inter, hsub_u, ← ENNReal.ofReal_mul (inv_nonneg.mpr hu.1.le),
      inv_mul_cancel₀ hu.1.ne', ENNReal.ofReal_one]
  have hrhs_tot :
      (∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ x in Set.Ioi (0 : ℝ), K x u) = 1 := by
    have hcongr : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ x in Set.Ioi (0 : ℝ), K x u) =
        ∫⁻ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) :=
      setLIntegral_congr_fun measurableSet_Ioo hrhs_u
    rw [hcongr]
    simp [Real.volume_Ioo]
  have hS_pos_ae : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)),
      survivalFun μ x = 0 → g x = 0 := by
    have hnull_S0 : (volume.withDensity fun x ↦ ENNReal.ofReal (g x))
        {x : ℝ | survivalFun μ x = 0} = 0 := hμg ▸ measure_survivalFun_eq_zero
    have hm_S0 : MeasurableSet {x : ℝ | survivalFun μ x = 0} :=
      measurableSet_eq_fun (measurable_survivalFun μ) measurable_const
    have hzero := ae_eq_zero_of_density_on_null hgm.aemeasurable (ae_of_all _ hgnn) hm_S0 hnull_S0
    rw [ae_restrict_iff' hm_S0] at hzero
    exact ae_restrict_of_ae (hzero.mono fun x hx hS0 ↦ hx hS0)
  have hlhs_ae : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, K x u =
        ENNReal.ofReal (g x * (-Real.log (survivalFun μ x))) := by
    filter_upwards [hS_pos_ae] with x hx0
    rcases (survivalFun_nonneg μ x).eq_or_lt with hzero | hSpos
    · have hgx : g x = 0 := hx0 hzero.symm
      simp [K, hgx, hzero.symm]
    · rcases (survivalFun_le_one μ x).eq_or_lt with hS1 | hS1
      · have hzero : ∀ u ∈ Set.Ioo (0 : ℝ) 1, K x u = 0 := fun u hu ↦ by
          dsimp [K]
          rw [ite_eq_right (not_lt.mpr (hS1.symm ▸ hu.2.le))]
        rw [setLIntegral_congr_fun measurableSet_Ioo hzero]
        simp [hS1]
      · have hcongr : ∫⁻ u in Set.Ioo (0 : ℝ) 1, K x u =
            ∫⁻ u in Set.Ioo (survivalFun μ x) 1, ENNReal.ofReal (g x) * ENNReal.ofReal u⁻¹ := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only [K]
          simp only [Set.indicator_apply]
          by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
          · by_cases hSu : survivalFun μ x < u
            · rw [ite_eq_left hu, ite_eq_left hSu, ite_eq_left ⟨hSu, hu.2⟩,
                div_eq_mul_inv, ENNReal.ofReal_mul (hgnn x)]
            · rw [ite_eq_left hu, ite_eq_right hSu, ite_eq_right fun h ↦ hSu h.1]
          · rw [ite_eq_right hu, ite_eq_right fun h ↦ hu ⟨hSpos.trans h.1, h.2⟩]
        have hint_inv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo (survivalFun μ x) 1) :=
          (continuousOn_inv₀.mono fun u hu h0_mem ↦ by
            have hu0 : u = 0 := Set.mem_singleton_iff.mp h0_mem
            linarith [hSpos, hu.1, hu0]).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hnn_inv : 0 ≤ᵐ[volume.restrict (Set.Ioo (survivalFun μ x) 1)] fun u : ℝ ↦ u⁻¹ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact inv_nonneg.mpr (hSpos.trans hu.1).le
        have hlog_eq : ∫⁻ u in Set.Ioo (survivalFun μ x) 1, ENNReal.ofReal u⁻¹ =
            ENNReal.ofReal (-Real.log (survivalFun μ x)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS1.le,
            integral_inv (fun h_mem ↦ by
              rw [Set.uIcc_of_le hS1.le] at h_mem
              linarith [hSpos, h_mem.1]),
            one_div, Real.log_inv]
        have hmeas_inv : Measurable fun u : ℝ ↦ ENNReal.ofReal u⁻¹ :=
          ENNReal.measurable_ofReal.comp measurable_inv
        rw [hcongr, lintegral_const_mul _ hmeas_inv, hlog_eq, ← ENNReal.ofReal_mul (hgnn x)]
  have hlint_eq :
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (g x * (-Real.log (survivalFun μ x))) = 1 := by
    rw [← lintegral_congr_ae hlhs_ae, hswap, hrhs_tot]
  have hneg_nn : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)),
      0 ≤ g x * (-Real.log (survivalFun μ x)) :=
    ae_of_all _ fun x ↦ mul_nonneg (hgnn x)
      (neg_nonneg.mpr (Real.log_nonpos (survivalFun_nonneg μ x) (survivalFun_le_one μ x)))
  have hmeas_prod :
      AEStronglyMeasurable (fun x ↦ g x * (-Real.log (survivalFun μ x)))
        (volume.restrict (Set.Ioi 0)) :=
    (hgm.mul (measurable_survivalFun μ).log.neg).aestronglyMeasurable
  have hint_g : IntegrableOn (fun x ↦ g x * (-Real.log (survivalFun μ x))) (Set.Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_prod hneg_nn).mp (hlint_eq ▸ ENNReal.one_ne_top)
  have hint_f : IntegrableOn (fun x ↦ f x * Real.log (survivalFun μ x)) (Set.Ioi 0) := by
    refine hint_g.neg.congr ?_
    filter_upwards [ae_restrict_of_ae hfg] with x hx
    dsimp only [Pi.neg_apply]
    rw [hx]
    ring
  have heq_g : ∫ x in Set.Ioi 0, g x * (-Real.log (survivalFun μ x)) = 1 := by
    have hof : ENNReal.ofReal (∫ x in Set.Ioi 0, g x * (-Real.log (survivalFun μ x))) =
        ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_g hneg_nn, hlint_eq, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hneg_nn) zero_le_one).mp hof
  constructor
  · exact hint_f
  · have hneg_int : ∫ x in Set.Ioi 0, f x * Real.log (survivalFun μ x) =
        -∫ x in Set.Ioi 0, g x * (-Real.log (survivalFun μ x)) := by
      rw [← integral_neg]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [hfg] with x hx _
      rw [hx]
      ring
    rw [hneg_int, heq_g]

/-- **Shannon entropy lower bound (Theorem 1)**: for a probability measure `μ` on `[0, ∞)` with
density `f`, finite differential entropy integrand `f * log f`, finite logarithmic moment
`E[log X]`, and finite `wcregf μ s` (`0 < s`),
`exp (h(μ) + E[log X] - s) ≤ wcregf μ s`. -/
theorem exp_diffEntropy_add_integral_log_sub_le_wcregf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f volume) (hnn : ∀ x, 0 ≤ f x) (h0 : μ (Set.Iio 0) = 0)
    {s : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0))
    (hH : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hlogX : Integrable (fun x : ℝ ↦ Real.log x) μ) :
    Real.exp ((InformationTheory.diffEntropy μ).toReal + (∫ x, Real.log x ∂μ) - s) ≤
      wcregf μ s := by
  let _ : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  have hnn_ae : 0 ≤ᵐ[volume] f := ae_of_all _ hnn
  have hμ_ac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
  have hW_pos : 0 < wcregf μ s := wcregf_pos_of_noAtoms h0 hs hW
  set W : ℝ := wcregf μ s
  have hμIic : μ (Set.Iic 0) = 0 := by
    rw [← Set.Iio_union_right]
    exact measure_union_null h0 (measure_singleton 0)
  have hf_Iic : ∀ᵐ x ∂volume.restrict (Set.Iic (0 : ℝ)), f x = 0 :=
    ae_eq_zero_of_density_on_null hfm hnn_ae measurableSet_Iic (hμ ▸ hμIic)
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) := by
    have hwd : μ = volume.withDensity fun x ↦ ENNReal.ofReal (hfm.mk f x) := by
      rw [hμ]
      exact withDensity_congr_ae (hfm.ae_eq_mk.mono fun _ hx ↦ by dsimp only; rw [hx])
    have hr := hwd ▸ Measure.rnDeriv_withDensity volume hfm.measurable_mk.ennreal_ofReal
    filter_upwards [hr, hfm.ae_eq_mk] with x hrx hmk
    rw [hrx, hmk]
  have hdiff_ae :
      (fun x ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal) =ᵐ[volume]
        fun x ↦ f x * Real.log (f x) := by
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (hnn x)]
  have hdiff_eq : (InformationTheory.diffEntropy μ).toReal = -∫ x, f x * Real.log (f x) := by
    rw [InformationTheory.diffEntropy_def,
      InformationTheory.relDiffEntropy_of_integrable hμ_ac (hH.congr hdiff_ae.symm),
      EReal.toReal_coe, integral_congr_ae hdiff_ae]
  have hf_int : Integrable f volume := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const 1
    rw [hμ, TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hnn_ae] at h1
    simpa only [smul_eq_mul, mul_one] using h1
  have hf_tot : ∫ x in Set.Ioi 0, f x = 1 := by
    have htot : ∫ x, f x = 1 := by
      have h1 : ∫ _ : ℝ, (1 : ℝ) ∂μ = 1 := by simp
      rw [hμ, TauCeti.Probability.integral_withDensity_ofReal hfm hnn_ae] at h1
      simpa only [smul_eq_mul, mul_one] using h1
    have h0_iic : ∫ x in Set.Iic 0, f x = 0 :=
      integral_eq_zero_of_ae (hf_Iic.mono fun _ hx ↦ hx)
    rw [← htot, ← integral_add_compl measurableSet_Ioi hf_int, Set.compl_Ioi, h0_iic, add_zero]
  have hlogX_int : Integrable (fun x ↦ f x * Real.log x) volume := by
    rw [hμ, TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hnn_ae] at hlogX
    simpa only [smul_eq_mul] using hlogX
  have hlogX_Ioi : ∫ x in Set.Ioi 0, f x * Real.log x = ∫ x, Real.log x ∂μ := by
    have heq : ∫ x, Real.log x ∂μ = ∫ x, f x * Real.log x := by
      rw [hμ, TauCeti.Probability.integral_withDensity_ofReal hfm hnn_ae]
      simp only [smul_eq_mul]
    have h0_iic : ∫ x in Set.Iic 0, f x * Real.log x = 0 :=
      integral_eq_zero_of_ae (hf_Iic.mono fun x hx ↦ by simp [hx])
    rw [heq, ← integral_add_compl measurableSet_Ioi hlogX_int, Set.compl_Ioi, h0_iic, add_zero]
  have hH_Ioi : ∫ x in Set.Ioi 0, f x * Real.log (f x) = ∫ x, f x * Real.log (f x) := by
    have h0_iic : ∫ x in Set.Iic 0, f x * Real.log (f x) = 0 :=
      integral_eq_zero_of_ae (hf_Iic.mono fun x hx ↦ by simp [hx])
    rw [← integral_add_compl measurableSet_Ioi hH, Set.compl_Ioi, h0_iic, add_zero]
  obtain ⟨hS_int, hS_eq⟩ := integral_density_mul_log_survivalFun_eq_neg_one hμ hfm hnn_ae h0
  have hnull_S0 : μ {x : ℝ | survivalFun μ x = 0} = 0 := measure_survivalFun_eq_zero
  have hm_S0 : MeasurableSet {x : ℝ | survivalFun μ x = 0} :=
    measurableSet_eq_fun (measurable_survivalFun μ) measurable_const
  have hf_S0 : ∀ᵐ x ∂volume.restrict {x : ℝ | survivalFun μ x = 0}, f x = 0 :=
    ae_eq_zero_of_density_on_null hfm hnn_ae hm_S0 (hμ ▸ hnull_S0)
  have hf_S0_global : ∀ᵐ x ∂volume, survivalFun μ x = 0 → f x = 0 := by
    rw [ae_restrict_iff' hm_S0] at hf_S0
    exact hf_S0
  have hpt : ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)),
      f x * Real.log x + s * (f x * Real.log (survivalFun μ x)) -
          f x * Real.log W - f x * Real.log (f x) ≤
        x * (survivalFun μ x) ^ s / W - f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hf_S0_global] with
      x (hx : 0 < x) hS0
    rcases (hnn x).eq_or_lt with hfx0 | hfx_pos
    · rw [← hfx0]
      simp only [zero_mul, mul_zero, add_zero, sub_zero]
      exact div_nonneg (mul_nonneg hx.le (Real.rpow_nonneg (survivalFun_nonneg μ x) s)) hW_pos.le
    · have hSx_pos : 0 < survivalFun μ x :=
        (survivalFun_nonneg μ x).lt_of_ne' fun h ↦ hfx_pos.ne' (hS0 h)
      have hg_pos : 0 < x * (survivalFun μ x) ^ s :=
        mul_pos hx (Real.rpow_pos_of_pos hSx_pos s)
      have hlog_bound := Real.log_le_sub_one_of_pos
        (div_pos hg_pos (mul_pos hW_pos hfx_pos))
      have hmul := mul_le_mul_of_nonneg_left hlog_bound hfx_pos.le
      rw [Real.log_div hg_pos.ne' (mul_pos hW_pos hfx_pos).ne',
        Real.log_mul hx.ne' (Real.rpow_pos_of_pos hSx_pos s).ne',
        Real.log_rpow hSx_pos, Real.log_mul hW_pos.ne' hfx_pos.ne'] at hmul
      have hrhs_eq : f x * (x * (survivalFun μ x) ^ s / (W * f x) - 1) =
          x * (survivalFun μ x) ^ s / W - f x := by
        field_simp [hfx_pos.ne', hW_pos.ne']
      linarith
  have h1_int : IntegrableOn (fun x ↦ f x * Real.log x) (Set.Ioi 0) := hlogX_int.integrableOn
  have h2_int : IntegrableOn (fun x ↦ s * (f x * Real.log (survivalFun μ x))) (Set.Ioi 0) :=
    hS_int.const_mul s
  have h3_int : IntegrableOn (fun x ↦ f x * Real.log W) (Set.Ioi 0) :=
    hf_int.integrableOn.mul_const (Real.log W)
  have h4_int : IntegrableOn (fun x ↦ f x * Real.log (f x)) (Set.Ioi 0) := hH.integrableOn
  have h12_int : IntegrableOn (fun x ↦ f x * Real.log x +
      s * (f x * Real.log (survivalFun μ x))) (Set.Ioi 0) := h1_int.add h2_int
  have h123_int : IntegrableOn (fun x ↦ f x * Real.log x +
      s * (f x * Real.log (survivalFun μ x)) - f x * Real.log W) (Set.Ioi 0) :=
    h12_int.sub h3_int
  have hLHS_int : IntegrableOn (fun x ↦ f x * Real.log x +
      s * (f x * Real.log (survivalFun μ x)) - f x * Real.log W - f x * Real.log (f x))
      (Set.Ioi 0) := h123_int.sub h4_int
  have hRHS_int : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s / W - f x) (Set.Ioi 0) :=
    (hW.div_const W).sub hf_int.integrableOn
  have hint_le := integral_mono_ae hLHS_int hRHS_int hpt
  have hLHS_eq : ∫ x in Set.Ioi 0, (f x * Real.log x +
      s * (f x * Real.log (survivalFun μ x)) - f x * Real.log W - f x * Real.log (f x)) =
      (∫ x in Set.Ioi 0, f x * Real.log x) +
        s * (∫ x in Set.Ioi 0, f x * Real.log (survivalFun μ x)) -
        (∫ x in Set.Ioi 0, f x) * Real.log W - ∫ x in Set.Ioi 0, f x * Real.log (f x) := by
    have h12_eq : ∫ x in Set.Ioi 0, (f x * Real.log x + s * (f x * Real.log (survivalFun μ x))) =
        (∫ x in Set.Ioi 0, f x * Real.log x) +
          s * (∫ x in Set.Ioi 0, f x * Real.log (survivalFun μ x)) := by
      rw [integral_add h1_int h2_int, integral_const_mul]
    have h123_eq : ∫ x in Set.Ioi 0, (f x * Real.log x + s * (f x * Real.log (survivalFun μ x)) -
        f x * Real.log W) =
        (∫ x in Set.Ioi 0, f x * Real.log x) +
          s * (∫ x in Set.Ioi 0, f x * Real.log (survivalFun μ x)) -
          (∫ x in Set.Ioi 0, f x) * Real.log W := by
      rw [integral_sub h12_int h3_int, h12_eq, integral_mul_const]
    rw [integral_sub h123_int h4_int, h123_eq]
  have hRHS_eq : ∫ x in Set.Ioi 0, (x * (survivalFun μ x) ^ s / W - f x) = 0 := by
    rw [integral_sub (hW.div_const W) hf_int.integrableOn, integral_div, ← wcregf_def, hf_tot,
      div_self hW_pos.ne', sub_self]
  rw [hLHS_eq, hRHS_eq, hlogX_Ioi, hS_eq, hf_tot, hH_Ioi] at hint_le
  have hlog_le : (InformationTheory.diffEntropy μ).toReal + (∫ x, Real.log x ∂μ) - s ≤
      Real.log W := by
    rw [hdiff_eq]
    linarith
  exact (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log hW_pos)

end EntropyBound

end Papers.arxiv_2402_06571
