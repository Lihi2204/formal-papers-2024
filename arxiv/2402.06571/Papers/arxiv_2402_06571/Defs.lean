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

public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf

/-!
# Entropy Generating Functionals and Canonical Rayleigh and Lomax Laws

Core cumulative residual entropy generating functionals (`cregf`, `wcregf`, `weightedCRE`,
`dwcregf`, `weightedMRL`, `deltaDeparture`) on real measures via `ProbabilityTheory.survivalFun`,
together with nonnegativity, boundary, integrability, strict positivity, and derivative identities,
plus canonical Rayleigh and Lomax probability laws built on `TauCeti.Probability`.

## Main declarations

- `cregf`, `wcregf`: cumulative and weighted cumulative residual entropy generating functions.
- `weightedCRE`: weighted cumulative residual entropy.
- `dwcregf`, `weightedMRL`: dynamic weighted cumulative residual entropy generating function and
  weighted mean residual lifetime.
- `deltaDeparture`: departure functional `(s + 1) * wcregf μ (s + 1) - s * wcregf μ s` for the
  Rayleigh goodness-of-fit test.
- `wcregf_eq_weightedMRL_zero`, `weightedMRL_zero_eq_half_integral_sq`: identification of `wcregf`
  at `s = 1` with `weightedMRL μ 0` and the layer-cake second-moment identity.
- `hasDerivAt_wcregf_one_neg_eq_weightedCRE`, `deriv_wcregf_one_eq_neg_weightedCRE`,
  `neg_deriv_wcregf_one_eq_weightedCRE`: differentiation of `wcregf` at `s = 1`.
- `rayleighMeasure`, `rayleighPDFReal`: canonical Rayleigh probability measure and real density
  built from `TauCeti.Probability.weibullMeasure`.
- `lomaxMeasure`: canonical Lomax probability measure built from
  `TauCeti.Probability.generalizedParetoMeasure`.

## Source correspondence

Cited from `main.tex` (`arXiv:2402.06571`):
- `\label{cresg}`: `cregf`.
- Weighted cumulative residual entropy generating function, its derivative at `1`, weighted
  cumulative residual entropy, dynamic weighted cumulative residual entropy generating function,
  and weighted mean residual lifetime: `wcregf`, `hasDerivAt_wcregf_one_neg_eq_weightedCRE`,
  `weightedCRE`, `dwcregf`, `weightedMRL`, `weightedMRL_zero_eq_half_integral_sq`.
- Rayleigh and Lomax survival distributions: `rayleighMeasure`, `rayleighPDFReal`,
  `survivalFun_rayleighMeasure_of_nonneg`, `lomaxMeasure`, `survivalFun_lomaxMeasure_of_nonneg`.
- Rayleigh departure functional (`\label{deltam}`, `\label{delta1}`): `deltaDeparture`.

## Formalization notes

In the source display equation expressing weighted cumulative residual entropy as the derivative of
the generating function at `s = 1`, the minus sign described in the preceding text is omitted on
the derivative side; `deriv_wcregf_one_eq_neg_weightedCRE` and
`neg_deriv_wcregf_one_eq_weightedCRE` record the exact sign.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_06571

/-! ### Core entropy generating functionals -/

section CoreFunctionals

/-- Cumulative residual entropy generating function
$\int_{(0, \infty)} S_\mu(x)^s\,\mathrm{d}x$. -/
noncomputable def cregf (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, (survivalFun μ x) ^ s

/-- Definitional expansion of `cregf`. -/
theorem cregf_def (μ : Measure ℝ) (s : ℝ) :
    cregf μ s = ∫ x in Set.Ioi 0, (survivalFun μ x) ^ s := by rfl

/-- Weighted cumulative residual entropy generating function
$\int_{(0, \infty)} x\, S_\mu(x)^s\,\mathrm{d}x$. -/
noncomputable def wcregf (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, x * (survivalFun μ x) ^ s

/-- Definitional expansion of `wcregf`. -/
theorem wcregf_def (μ : Measure ℝ) (s : ℝ) :
    wcregf μ s = ∫ x in Set.Ioi 0, x * (survivalFun μ x) ^ s := by rfl

/-- Weighted cumulative residual entropy
$-\int_{(0, \infty)} x\, S_\mu(x) \log S_\mu(x)\,\mathrm{d}x$. -/
noncomputable def weightedCRE (μ : Measure ℝ) : ℝ :=
  -∫ x in Set.Ioi 0, x * survivalFun μ x * Real.log (survivalFun μ x)

/-- Definitional expansion of `weightedCRE`. -/
theorem weightedCRE_def (μ : Measure ℝ) :
    weightedCRE μ = -∫ x in Set.Ioi 0, x * survivalFun μ x * Real.log (survivalFun μ x) := by rfl

/-- Dynamic weighted cumulative residual entropy generating function
$\int_{(t, \infty)} x\, (S_\mu(x) / S_\mu(t))^s\,\mathrm{d}x$. -/
noncomputable def dwcregf (μ : Measure ℝ) (s t : ℝ) : ℝ :=
  ∫ x in Set.Ioi t, x * (survivalFun μ x / survivalFun μ t) ^ s

/-- Definitional expansion of `dwcregf`. -/
theorem dwcregf_def (μ : Measure ℝ) (s t : ℝ) :
    dwcregf μ s t = ∫ x in Set.Ioi t, x * (survivalFun μ x / survivalFun μ t) ^ s := by rfl

/-- Weighted mean residual lifetime
$\int_{(t, \infty)} x\, (S_\mu(x) / S_\mu(t))\,\mathrm{d}x$. -/
noncomputable def weightedMRL (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x in Set.Ioi t, x * (survivalFun μ x / survivalFun μ t)

/-- Definitional expansion of `weightedMRL`. -/
theorem weightedMRL_def (μ : Measure ℝ) (t : ℝ) :
    weightedMRL μ t = ∫ x in Set.Ioi t, x * (survivalFun μ x / survivalFun μ t) := by rfl

/-- Departure functional for the Rayleigh goodness-of-fit test:
`(s + 1) * wcregf μ (s + 1) - s * wcregf μ s`. -/
noncomputable def deltaDeparture (μ : Measure ℝ) (s : ℝ) : ℝ :=
  (s + 1) * wcregf μ (s + 1) - s * wcregf μ s

/-- Definitional expansion of `deltaDeparture`. -/
theorem deltaDeparture_def (μ : Measure ℝ) (s : ℝ) :
    deltaDeparture μ s = (s + 1) * wcregf μ (s + 1) - s * wcregf μ s := by rfl

/-- Nonnegativity of `cregf μ s` for any measure and exponent. -/
theorem cregf_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ cregf μ s := by
  rw [cregf_def]
  exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    Real.rpow_nonneg (survivalFun_nonneg μ x) s

/-- Nonnegativity of `wcregf μ s` for any measure and exponent. -/
theorem wcregf_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ wcregf μ s := by
  rw [wcregf_def]
  exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg hx.le (Real.rpow_nonneg (survivalFun_nonneg μ x) s)

/-- Nonnegativity of `weightedCRE μ` for any measure. -/
theorem weightedCRE_nonneg (μ : Measure ℝ) : 0 ≤ weightedCRE μ := by
  rw [weightedCRE_def, ← integral_neg]
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ neg_nonneg.mpr ?_
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hx.le (survivalFun_nonneg μ x))
    (Real.log_nonpos (survivalFun_nonneg μ x) (survivalFun_le_one μ x))

/-- Nonnegativity of `dwcregf μ s t` whenever `0 ≤ t`. -/
theorem dwcregf_nonneg (μ : Measure ℝ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ dwcregf μ s t := by
  rw [dwcregf_def]
  exact setIntegral_nonneg measurableSet_Ioi fun x (hx : t < x) ↦
    mul_nonneg (ht.trans hx.le)
      (Real.rpow_nonneg (div_nonneg (survivalFun_nonneg μ x) (survivalFun_nonneg μ t)) s)

/-- Nonnegativity of `weightedMRL μ t` whenever `0 ≤ t`. -/
theorem weightedMRL_nonneg (μ : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ weightedMRL μ t := by
  rw [weightedMRL_def]
  exact setIntegral_nonneg measurableSet_Ioi fun x (hx : t < x) ↦
    mul_nonneg (ht.trans hx.le) (div_nonneg (survivalFun_nonneg μ x) (survivalFun_nonneg μ t))

/-- Where survival vanishes at `t`, `dwcregf μ s t` evaluates to `0`. -/
theorem dwcregf_of_survivalFun_eq_zero {μ : Measure ℝ} {s t : ℝ} (ht : survivalFun μ t = 0) :
    dwcregf μ s t = 0 := by
  rw [dwcregf_def]
  by_cases hs : s = 0
  · subst hs
    simp only [Real.rpow_zero, mul_one]
    refine integral_undef fun (hint : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioi t) volume) ↦ ?_
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (max t 1)) := by
      refine (hint.mono_set (Set.Ioi_subset_Ioi (le_max_left t 1))).mono'
        aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : (1 : ℝ) ≤ x := (le_max_right t 1).trans (Set.mem_Ioi.mp hx).le
      rw [Real.norm_of_nonneg zero_le_one]
      exact hx1
    rw [integrableOn_const_iff] at h1
    simp at h1
  · simp [ht, Real.zero_rpow hs]

/-- Where survival vanishes at `t`, `weightedMRL μ t` evaluates to `0`. -/
theorem weightedMRL_of_survivalFun_eq_zero {μ : Measure ℝ} {t : ℝ} (ht : survivalFun μ t = 0) :
    weightedMRL μ t = 0 := by
  simp [weightedMRL_def, ht]

/-- When `survivalFun μ 0 = 1`, `dwcregf μ s 0` equals `wcregf μ s`. -/
theorem dwcregf_zero {μ : Measure ℝ} {s : ℝ} (h0 : survivalFun μ 0 = 1) :
    dwcregf μ s 0 = wcregf μ s := by
  simp [dwcregf_def, wcregf_def, h0]

/-- At exponent `1`, `dwcregf μ 1 t` equals `weightedMRL μ t`. -/
theorem dwcregf_one_eq_weightedMRL (μ : Measure ℝ) (t : ℝ) :
    dwcregf μ 1 t = weightedMRL μ t := by
  simp [dwcregf_def, weightedMRL_def]

/-- When `survivalFun μ 0 = 1`, `wcregf μ 1` equals `weightedMRL μ 0`. -/
theorem wcregf_eq_weightedMRL_zero {μ : Measure ℝ} (h0 : survivalFun μ 0 = 1) :
    wcregf μ 1 = weightedMRL μ 0 := by
  rw [← dwcregf_zero h0, dwcregf_one_eq_weightedMRL]

/-- Factorization of `dwcregf μ s t` as the tail integral divided by `(survivalFun μ t) ^ s`
for `0 < s`. -/
theorem dwcregf_eq_div_rpow (μ : Measure ℝ) {s t : ℝ} (hs : 0 < s) :
    dwcregf μ s t = (∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s) / (survivalFun μ t) ^ s := by
  rcases (survivalFun_nonneg μ t).eq_or_lt with hSt0 | hSt_pos
  · rw [dwcregf_of_survivalFun_eq_zero hSt0.symm, ← hSt0, Real.zero_rpow hs.ne', div_zero]
  · rw [dwcregf_def, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.div_rpow (survivalFun_nonneg μ x) (survivalFun_nonneg μ t), mul_div_assoc']

/-- Restriction of integrability of `x ↦ x * (survivalFun μ x) ^ s` from `(0, ∞)` to `(t, ∞)`
for `0 ≤ t`. -/
theorem integrableOn_mul_survivalFun_rpow_Ioi_of_le {μ : Measure ℝ} {s t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi t) :=
  hint.mono_set (Set.Ioi_subset_Ioi ht)

/-- Monotonicity in the exponent for integrability of `x ↦ x * (survivalFun μ x) ^ s` on
`(t, ∞)` when `0 ≤ t` and `0 < s₁ ≤ s₂`. -/
theorem integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le {μ : Measure ℝ} {s₁ s₂ t : ℝ}
    (ht : 0 ≤ t) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s₁) (Set.Ioi t)) :
    IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s₂) (Set.Ioi t) := by
  refine hint.mono'
    ((measurable_id.mul ((measurable_survivalFun μ).pow_const s₂)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : t < x)
  have hx0 : 0 ≤ x := ht.trans hx.le
  have hS0 : 0 ≤ survivalFun μ x := survivalFun_nonneg μ x
  have hS1 : survivalFun μ x ≤ 1 := survivalFun_le_one μ x
  rw [Real.norm_of_nonneg (mul_nonneg hx0 (Real.rpow_nonneg hS0 s₂))]
  refine mul_le_mul_of_nonneg_left ?_ hx0
  rcases hS0.eq_or_lt with hzero | hpos
  · rw [← hzero, Real.zero_rpow hs₁.ne', Real.zero_rpow (hs₁.trans_le hs).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos hS1 hs

/-- For a real probability law with finite second moment, `x ↦ x * survivalFun μ x` is
Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_mul_survivalFun_Ioi_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    IntegrableOn (fun x ↦ x * survivalFun μ x) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ max x 0
  have hf_meas : AEMeasurable f μ := (measurable_id.max measurable_const).aemeasurable
  have hf_nn : 0 ≤ᵐ[μ] f := ae_of_all _ fun x ↦ le_max_right x 0
  have hf_int : Integrable (fun x ↦ f x ^ (2 : ℝ)) μ := by
    refine hint.mono' (hf_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hfx : 0 ≤ f x := le_max_right x 0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hfx 2), Real.rpow_two]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hfx]; exact max_le (le_abs_self x) (abs_nonneg x))
  have htail := (TauCeti.integrable_rpow_iff_integrableOn_weighted_tail
    hf_meas hf_nn two_pos).mp hf_int
  refine htail.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have hset : {x : ℝ | t < f x} = Set.Ioi t := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, f, lt_max_iff, ht.not_gt, or_false]
  dsimp only
  rw [hset, ← survivalFun_eq_measureReal_Ioi μ t, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, mul_comm]

/-- Layer-cake second-moment identity at `t = 0`: for a square-integrable atomless probability
law on `[0, ∞)`, `weightedMRL μ 0 = (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ`. -/
theorem weightedMRL_zero_eq_half_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    weightedMRL μ 0 = (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ := by
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have h_mrl : weightedMRL μ 0 = ∫ t in Set.Ioi 0, t * survivalFun μ t := by
    simp [weightedMRL_def, hS0]
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[μ] id := by
    change ∀ᵐ x ∂μ, (0 : ℝ) ≤ x
    rw [ae_iff]
    convert h0 using 2
    ext x
    simp
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul μ hnn measurable_id.aemeasurable two_pos
  have hlhs : ∫⁻ x, ENNReal.ofReal (id x ^ (2 : ℝ)) ∂μ = ENNReal.ofReal (∫ x, x ^ 2 ∂μ) := by
    simp_rw [id_eq, Real.rpow_two]
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ sq_nonneg x)).symm
  have hrhs_congr :
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {x : ℝ | t < id x} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * survivalFun μ t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hset : {x : ℝ | t < id x} = Set.Ioi t := rfl
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ioi t)), ← measureReal_def,
      ← survivalFun_eq_measureReal_Ioi μ t, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      ← ENNReal.ofReal_mul (survivalFun_nonneg μ t), mul_comm]
  have hrhs_int :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * survivalFun μ t) =
        ENNReal.ofReal (∫ t in Set.Ioi 0, t * survivalFun μ t) := by
    refine (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_mul_survivalFun_Ioi_zero hint) ?_).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg ht.le (survivalFun_nonneg μ t)
  rw [hlhs, hrhs_congr, hrhs_int, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hlayer
  have h_eq : ∫ x, x ^ 2 ∂μ = 2 * ∫ t in Set.Ioi 0, t * survivalFun μ t := by
    refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ sq_nonneg x) ?_).mp hlayer
    exact mul_nonneg (by norm_num)
      (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg ht.le (survivalFun_nonneg μ t))
  rw [h_mrl]
  linarith

/-- Strict positivity of `cregf μ s` for an integrable atomless probability law carried on
`[0, ∞)` with `0 < s`. -/
theorem cregf_pos_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun x ↦ (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    0 < cregf μ s := by
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_survivalFun_of_noAtoms μ).continuousAt (x := 0)) (1 / 2 : ℝ) (by norm_num)
  have hge : ∀ x ∈ Set.Ioc 0 (δ / 2), (1 / 2 : ℝ) ^ s ≤ (survivalFun μ x) ^ s := fun x hx ↦ by
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      linarith [hx.2]
    have hball := hδ_ball hdist
    rw [Real.dist_eq, hS0, abs_lt] at hball
    exact Real.rpow_le_rpow (by norm_num) (by linarith) hs.le
  have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hge
  have h2 := setIntegral_mono_set (s := Set.Ioc (0 : ℝ) (δ / 2)) hint
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (survivalFun_nonneg μ x) s)
    (Eventually.of_forall fun _ hx ↦ (Set.mem_Ioc.mp hx).1)
  have hc : (∫ _ in Set.Ioc (0 : ℝ) (δ / 2), (1 / 2 : ℝ) ^ s) =
      (δ / 2) * (1 / 2 : ℝ) ^ s := by
    simp [Real.volume_real_Ioc_of_le (by linarith : (0 : ℝ) ≤ δ / 2)]
  have hpos : 0 < (δ / 2) * (1 / 2 : ℝ) ^ s := by positivity
  rw [cregf_def]
  linarith

/-- Strict positivity of `dwcregf μ s t` for an atomless probability law when `0 ≤ t`,
`0 < survivalFun μ t`, `0 < s`, and `x ↦ x * (survivalFun μ x) ^ s` is integrable on `(t, ∞)`. -/
theorem dwcregf_pos_of_survivalFun_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {s t : ℝ} (ht : 0 ≤ t) (hSt : 0 < survivalFun μ t) (hs : 0 < s)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi t)) :
    0 < dwcregf μ s t := by
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_survivalFun_of_noAtoms μ).continuousAt (x := t))
    (survivalFun μ t / 2) (half_pos hSt)
  let a : ℝ := t + δ / 4
  let b : ℝ := t + δ / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hsub : Set.Ioc a b ⊆ Set.Ioi t := fun x hx ↦ by
    have hx' := Set.mem_Ioc.mp hx
    dsimp [a] at hx'
    rw [Set.mem_Ioi]
    linarith [hx'.1]
  have hint_dw :
      IntegrableOn (fun x ↦ x * (survivalFun μ x / survivalFun μ t) ^ s) (Set.Ioi t) := by
    have hcongr :
        (fun x ↦ x * (survivalFun μ x / survivalFun μ t) ^ s) =
          fun x ↦ (x * (survivalFun μ x) ^ s) / (survivalFun μ t) ^ s := by
      ext x
      rw [Real.div_rpow (survivalFun_nonneg μ x) hSt.le, mul_div_assoc']
    rw [hcongr]
    exact hint.div_const _
  have hge : ∀ x ∈ Set.Ioc a b,
      (δ / 4) * (1 / 2 : ℝ) ^ s ≤ x * (survivalFun μ x / survivalFun μ t) ^ s := by
    intro x hx
    have hx' := Set.mem_Ioc.mp hx
    have hdist : dist x t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (Set.mem_Ioi.mp (hsub hx)))]
      dsimp [b] at hx'
      linarith [hx'.2]
    have hball := hδ_ball hdist
    rw [Real.dist_eq, abs_lt] at hball
    have hS_ratio : (1 / 2 : ℝ) ≤ survivalFun μ x / survivalFun μ t :=
      (le_div_iff₀ hSt).mpr (by linarith)
    have hx_ge : δ / 4 ≤ x := by
      dsimp [a] at hx'
      linarith [hx'.1]
    exact mul_le_mul hx_ge (Real.rpow_le_rpow (by norm_num) hS_ratio hs.le)
      (by positivity) (ht.trans (Set.mem_Ioi.mp (hsub hx)).le)
  have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hint_dw.mono_set hsub) measurableSet_Ioc hge
  have h2 := setIntegral_mono_set hint_dw
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : t < x) ↦
      mul_nonneg (ht.trans hx.le)
        (Real.rpow_nonneg (div_nonneg (survivalFun_nonneg μ x) hSt.le) s))
    (Eventually.of_forall fun _ hx ↦ hsub hx)
  have hc : (∫ _ in Set.Ioc a b, (δ / 4) * (1 / 2 : ℝ) ^ s) =
      (b - a) * ((δ / 4) * (1 / 2 : ℝ) ^ s) := by
    simp [Real.volume_real_Ioc_of_le hab]
  have hba : b - a = δ / 4 := by dsimp [a, b]; ring
  have hpos : 0 < (b - a) * ((δ / 4) * (1 / 2 : ℝ) ^ s) := by
    rw [hba]; positivity
  rw [dwcregf_def]
  linarith

/-- Strict positivity of `wcregf μ s` for an integrable atomless probability law carried on
`[0, ∞)` with `0 < s`. -/
theorem wcregf_pos_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    0 < wcregf μ s := by
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  rw [← dwcregf_zero hS0]
  exact dwcregf_pos_of_survivalFun_pos le_rfl (by linarith) hs hint

/-- Differentiation under the integral sign at `s = 1`: if `0 < r < 1` and
`x ↦ x * (survivalFun μ x) ^ r` is integrable on `(0, ∞)`, then `wcregf μ` has derivative
`-weightedCRE μ` at `1`. -/
theorem hasDerivAt_wcregf_one_neg_eq_weightedCRE {μ : Measure ℝ} {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ r) (Set.Ioi 0)) :
    HasDerivAt (wcregf μ) (-weightedCRE μ) 1 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℝ → ℝ → ℝ := fun s x ↦ x * (survivalFun μ x) ^ s
  let F' : ℝ → ℝ → ℝ := fun s x ↦ x * (survivalFun μ x) ^ s * Real.log (survivalFun μ x)
  let r₀ : ℝ := (r + 1) / 2
  let α : ℝ := r₀ - r
  let bound : ℝ → ℝ := fun x ↦ (1 / α) * (x * (survivalFun μ x) ^ r)
  have hα : 0 < α := by dsimp [α, r₀]; linarith
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hs_nhds : Set.Ioo r₀ 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by dsimp [r₀]; linarith) (by norm_num)
  have hF_meas : ∀ᶠ s in 𝓝 (1 : ℝ), AEStronglyMeasurable (F s) ν :=
    Eventually.of_forall fun s ↦
      (measurable_id.mul ((measurable_survivalFun μ).pow_const s)).aestronglyMeasurable
  have hF_int : Integrable (F 1) ν :=
    integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le le_rfl hr0 hr1.le hint
  have hF'_meas : AEStronglyMeasurable (F' 1) ν :=
    ((measurable_id.mul ((measurable_survivalFun μ).pow_const 1)).mul
      (measurable_survivalFun μ).log).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂ν, ∀ s ∈ Set.Ioo r₀ 2, ‖F' s x‖ ≤ bound x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) s hs ↦ ?_
    have hS0 : 0 ≤ survivalFun μ x := survivalFun_nonneg μ x
    have hS1 : survivalFun μ x ≤ 1 := survivalFun_le_one μ x
    rcases hS0.eq_or_lt with hzero | hSpos
    · have hs0 : s ≠ 0 := (hr₀_pos.trans hs.1).ne'
      simp only [F', bound, ← hzero, Real.zero_rpow hs0, Real.zero_rpow hr0.ne',
        mul_zero, zero_mul, norm_zero, le_refl]
    · have hlog_le : α * (-Real.log (survivalFun μ x)) ≤ ((survivalFun μ x) ^ α)⁻¹ := by
        have hinv_pos : 0 < ((survivalFun μ x) ^ α)⁻¹ :=
          inv_pos.mpr (Real.rpow_pos_of_pos hSpos α)
        have hstep := Real.log_le_sub_one_of_pos hinv_pos
        rw [Real.log_inv, Real.log_rpow hSpos] at hstep
        linarith
      have hpow_log : (survivalFun μ x) ^ α * (-Real.log (survivalFun μ x)) ≤ 1 / α := by
        have hupos : 0 < (survivalFun μ x) ^ α := Real.rpow_pos_of_pos hSpos α
        have h1 : α * ((survivalFun μ x) ^ α * (-Real.log (survivalFun μ x))) ≤
            (survivalFun μ x) ^ α * ((survivalFun μ x) ^ α)⁻¹ := by
          calc
            α * ((survivalFun μ x) ^ α * (-Real.log (survivalFun μ x))) =
                (survivalFun μ x) ^ α * (α * (-Real.log (survivalFun μ x))) := by ring
            _ ≤ (survivalFun μ x) ^ α * ((survivalFun μ x) ^ α)⁻¹ :=
                mul_le_mul_of_nonneg_left hlog_le hupos.le
        rw [mul_inv_cancel₀ hupos.ne'] at h1
        exact (le_div_iff₀' hα).mpr h1
      have hs_ge : r + α ≤ s := by
        have : r + α = r₀ := by dsimp [α]; ring
        linarith [hs.1]
      have hpow_le : (survivalFun μ x) ^ s ≤ (survivalFun μ x) ^ r * (survivalFun μ x) ^ α := by
        rw [← Real.rpow_add hSpos]
        exact Real.rpow_le_rpow_of_exponent_ge hSpos hS1 hs_ge
      have hneg_log : 0 ≤ -Real.log (survivalFun μ x) :=
        neg_nonneg.mpr (Real.log_nonpos hS0 hS1)
      have hnorm : ‖F' s x‖ = x * (survivalFun μ x) ^ s * (-Real.log (survivalFun μ x)) := by
        dsimp [F']
        rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_nonneg (Real.rpow_nonneg hS0 s),
          abs_of_nonpos (Real.log_nonpos hS0 hS1)]
      rw [hnorm]
      calc
        x * (survivalFun μ x) ^ s * (-Real.log (survivalFun μ x))
            ≤ x * ((survivalFun μ x) ^ r * (survivalFun μ x) ^ α) *
                (-Real.log (survivalFun μ x)) := by gcongr
        _ = x * (survivalFun μ x) ^ r *
              ((survivalFun μ x) ^ α * (-Real.log (survivalFun μ x))) := by ring
        _ ≤ x * (survivalFun μ x) ^ r * (1 / α) := by gcongr
        _ = bound x := by dsimp [bound]; ring
  have bound_integrable : Integrable bound ν := hint.const_mul (1 / α)
  have h_diff : ∀ᵐ x ∂ν, ∀ s ∈ Set.Ioo r₀ 2, HasDerivAt (F · x) (F' s x) s := by
    refine ae_of_all _ fun x s hs ↦ ?_
    rcases (survivalFun_nonneg μ x).eq_or_lt with hzero | hSpos
    · have hs_pos : 0 < s := hr₀_pos.trans hs.1
      have hev : (fun t ↦ F t x) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs_pos] with t (ht : 0 < t)
        simp [F, ← hzero, Real.zero_rpow ht.ne']
      have hF'0 : F' s x = 0 := by simp [F', ← hzero, Real.zero_rpow hs_pos.ne']
      rw [hF'0]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · have hd := ((Real.hasStrictDerivAt_const_rpow hSpos s).hasDerivAt).const_mul x
      simpa only [F, F', mul_assoc] using hd
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound bound_integrable h_diff).2
  have hweq : (fun s ↦ ∫ x, F s x ∂ν) = wcregf μ := by
    ext s
    rw [wcregf_def]
  have hcre : ∫ x, F' 1 x ∂ν = -weightedCRE μ := by
    rw [weightedCRE_def, neg_neg]
    simp [F', ν]
  rwa [hweq, hcre] at hmain

/-- The derivative of `wcregf μ` at `s = 1` equals `-weightedCRE μ` under sub-unit power
integrability. -/
theorem deriv_wcregf_one_eq_neg_weightedCRE {μ : Measure ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ r) (Set.Ioi 0)) :
    deriv (wcregf μ) 1 = -weightedCRE μ :=
  (hasDerivAt_wcregf_one_neg_eq_weightedCRE hr0 hr1 hint).deriv

/-- Negating the derivative of `wcregf μ` at `s = 1` recovers `weightedCRE μ`. -/
theorem neg_deriv_wcregf_one_eq_weightedCRE {μ : Measure ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hint : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ r) (Set.Ioi 0)) :
    -deriv (wcregf μ) 1 = weightedCRE μ := by
  rw [deriv_wcregf_one_eq_neg_weightedCRE hr0 hr1 hint, neg_neg]

end CoreFunctionals

/-! ### Canonical Rayleigh distribution -/

section Rayleigh

/-- Rayleigh distribution with scale `σ`, realized as the shape-`2` Weibull measure with Weibull
scale `√2 * σ`. Nonpositive `σ` gives the zero measure. -/
noncomputable def rayleighMeasure (σ : ℝ) : Measure ℝ :=
  TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ)

/-- Definitional expansion of `rayleighMeasure`. -/
theorem rayleighMeasure_def (σ : ℝ) :
    rayleighMeasure σ = TauCeti.Probability.weibullMeasure 2 (Real.sqrt 2 * σ) := by rfl

/-- Real-valued Rayleigh probability density with scale `σ`. -/
noncomputable def rayleighPDFReal (σ x : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ) x

/-- Definitional expansion of `rayleighPDFReal`. -/
theorem rayleighPDFReal_def (σ x : ℝ) :
    rayleighPDFReal σ x = TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ) x := by rfl

/-- Closed-form Rayleigh density `(x / σ ^ 2) * exp (-x ^ 2 / (2 * σ ^ 2))` for `0 < σ` and
`0 < x`. -/
@[simp]
theorem rayleighPDFReal_of_pos {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    rayleighPDFReal σ x = (x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  have hlam : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) hσ
  rw [rayleighPDFReal_def, TauCeti.Probability.weibullPDFReal_of_pos two_pos hlam hx]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  have h2 : (x / (Real.sqrt 2 * σ)) ^ (2 : ℝ) = x ^ 2 / (2 * σ ^ 2) := by
    rw [Real.rpow_two, div_pow, mul_pow, hsq2]
  rw [h1, Real.rpow_one, h2]
  have hcoef : (2 / (Real.sqrt 2 * σ)) * (x / (Real.sqrt 2 * σ)) = x / σ ^ 2 := by
    calc
      (2 / (Real.sqrt 2 * σ)) * (x / (Real.sqrt 2 * σ)) =
          2 * x / (Real.sqrt 2 ^ 2 * σ ^ 2) := by ring
      _ = 2 * x / (2 * σ ^ 2) := by rw [hsq2]
      _ = x / σ ^ 2 := by field_simp
  rw [hcoef]
  congr 2
  ring

/-- The Rayleigh density vanishes on `(-∞, 0]`. -/
@[simp]
theorem rayleighPDFReal_of_nonpos {σ x : ℝ} (hx : x ≤ 0) :
    rayleighPDFReal σ x = 0 := by
  rw [rayleighPDFReal_def, TauCeti.Probability.weibullPDFReal_of_nonpos hx]

/-- The Rayleigh density is nonnegative everywhere. -/
theorem rayleighPDFReal_nonneg (σ x : ℝ) : 0 ≤ rayleighPDFReal σ x := by
  rw [rayleighPDFReal_def]
  exact TauCeti.Probability.weibullPDFReal_nonneg 2 (Real.sqrt 2 * σ) x

/-- Measurability of `rayleighPDFReal σ`. -/
@[fun_prop]
theorem measurable_rayleighPDFReal (σ : ℝ) : Measurable (rayleighPDFReal σ) := by
  rw [show rayleighPDFReal σ = TauCeti.Probability.weibullPDFReal 2 (Real.sqrt 2 * σ) from
    funext (rayleighPDFReal_def σ)]
  exact TauCeti.Probability.measurable_weibullPDFReal 2 (Real.sqrt 2 * σ)

/-- For `0 < σ`, `rayleighMeasure σ` is a probability measure. -/
theorem isProbabilityMeasure_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (rayleighMeasure σ) := by
  rw [rayleighMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos
    (mul_pos (Real.sqrt_pos.mpr two_pos) hσ)

/-- Every singleton has zero `rayleighMeasure σ` mass. -/
instance nullSingletonClass_rayleighMeasure (σ : ℝ) :
    NullSingletonClass (rayleighMeasure σ) := by
  rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_def]
  infer_instance

/-- Every Rayleigh measure assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem rayleighMeasure_Iic_zero (σ : ℝ) : rayleighMeasure σ (Set.Iic 0) = 0 := by
  rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_Iic_zero]

/-- Every Rayleigh measure assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem rayleighMeasure_Iio_zero (σ : ℝ) : rayleighMeasure σ (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self (rayleighMeasure_Iic_zero σ)

/-- Closed-form CDF of `rayleighMeasure σ` for `0 < σ`. -/
theorem cdf_rayleighMeasure_eq {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (rayleighMeasure σ) x = if x ≤ 0 then 0 else 1 - Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  have hlam : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) hσ
  rw [rayleighMeasure_def, TauCeti.Probability.cdf_weibullMeasure_eq two_pos hlam x]
  split_ifs with hx
  · rfl
  · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [Real.rpow_two, div_pow, mul_pow, hsq2]
    congr 2
    ring

/-- For `0 < σ`, `rayleighMeasure σ` equals the degree-`2` chi distribution with scale `σ`. -/
theorem rayleighMeasure_eq_chiMeasure {σ : ℝ} (hσ : 0 < σ) :
    rayleighMeasure σ = TauCeti.Probability.chiMeasure 2 σ := by
  let _ := isProbabilityMeasure_rayleighMeasure hσ
  let _ := TauCeti.Probability.isProbabilityMeasure_chiMeasure (k := 2) (by norm_num) hσ
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_rayleighMeasure_eq hσ x, TauCeti.Probability.cdf_chiMeasure_eq two_pos hσ x]
  split_ifs with hx1 hx2
  · rfl
  · simp [le_antisymm hx1 (not_lt.mp hx2)]
  · linarith
  · rw [show (2 : ℝ) / 2 = 1 by norm_num, TauCeti.regularizedGamma_one (by positivity)]
    congr 2
    ring

/-- On `[0, ∞)`, `survivalFun (rayleighMeasure σ) x = Real.exp (-x ^ 2 / (2 * σ ^ 2))`
for `0 < σ`. -/
theorem survivalFun_rayleighMeasure_of_nonneg {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    survivalFun (rayleighMeasure σ) x = Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rw [survivalFun_def, cdf_rayleighMeasure_eq hσ x]
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [ite_eq_right hpos.not_ge, sub_sub_cancel]

/-- For `0 < σ`, `survivalFun (rayleighMeasure σ) x` is strictly positive everywhere. -/
theorem survivalFun_rayleighMeasure_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 < survivalFun (rayleighMeasure σ) x := by
  have hlam : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) hσ
  rw [rayleighMeasure_def]
  exact survivalFun_pos_iff_cdf_lt_one.mpr
    (TauCeti.Probability.cdf_weibullMeasure_lt_one two_pos hlam x)

/-- Every natural power is integrable under `rayleighMeasure σ`. -/
theorem integrable_pow_rayleighMeasure (σ : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (rayleighMeasure σ) := by
  rw [rayleighMeasure_def]
  exact TauCeti.Probability.integrable_pow_weibullMeasure 2 (Real.sqrt 2 * σ) n

/-- Second moment of `rayleighMeasure σ` for `0 < σ`: `∫ x, x ^ 2 ∂rayleighMeasure σ = 2 * σ ^ 2`.
-/
theorem integral_sq_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, x ^ 2 ∂rayleighMeasure σ = 2 * σ ^ 2 := by
  have hlam : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) hσ
  rw [rayleighMeasure_def, TauCeti.Probability.integral_pow_weibullMeasure two_pos hlam 2]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [Nat.cast_ofNat, show (1 : ℝ) + 2 / 2 = 2 by norm_num, Real.Gamma_two, mul_one, mul_pow,
    hsq2]

/-- Density presentation
`rayleighMeasure σ = volume.withDensity (ENNReal.ofReal ∘ rayleighPDFReal σ)`. -/
theorem rayleighMeasure_eq_withDensity (σ : ℝ) :
    rayleighMeasure σ = volume.withDensity fun x ↦ ENNReal.ofReal (rayleighPDFReal σ x) := by
  rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1
  ext x
  rw [TauCeti.Probability.weibullPDF_eq_ofReal, rayleighPDFReal_def]

end Rayleigh

/-! ### Canonical Lomax distribution -/

section Lomax

/-- Lomax (Pareto Type II) distribution with scale `m` and shape `n`, realized as the
generalized Pareto measure with scale `m / n` and shape `1 / n`. -/
noncomputable def lomaxMeasure (m n : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedParetoMeasure (m / n) (1 / n)

/-- Definitional expansion of `lomaxMeasure`. -/
theorem lomaxMeasure_def (m n : ℝ) :
    lomaxMeasure m n = TauCeti.Probability.generalizedParetoMeasure (m / n) (1 / n) := by rfl

/-- For `0 < m` and `0 < n`, `lomaxMeasure m n` is a probability measure. -/
theorem isProbabilityMeasure_lomaxMeasure {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    IsProbabilityMeasure (lomaxMeasure m n) := by
  rw [lomaxMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (div_pos hm hn) (1 / n)

/-- Every singleton has zero `lomaxMeasure m n` mass. -/
instance nullSingletonClass_lomaxMeasure (m n : ℝ) :
    NullSingletonClass (lomaxMeasure m n) := by
  rw [lomaxMeasure_def]
  infer_instance

/-- Every Lomax measure assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem lomaxMeasure_Iio_zero (m n : ℝ) : lomaxMeasure m n (Set.Iio 0) = 0 := by
  rw [lomaxMeasure_def]
  exact measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure
      (m / n) (1 / n)).mono fun _ hx hlt ↦ hx.1.not_gt hlt)

/-- Closed-form Lomax CDF on `[0, ∞)` for `0 < m` and `0 < n`. -/
theorem cdf_lomaxMeasure_of_nonneg {m n x : ℝ} (hm : 0 < m) (hn : 0 < n) (hx : 0 ≤ x) :
    cdf (lomaxMeasure m n) x = 1 - (m / (m + x)) ^ n := by
  rw [lomaxMeasure_def]
  have hs : 0 < m / n := div_pos hm hn
  have hξ : 1 / n ≠ 0 := one_div_ne_zero hn.ne'
  have hw : 0 < 1 + (1 / n) * x / (m / n) := by
    have hrewrite : 1 + (1 / n) * x / (m / n) = (m + x) / m := by field_simp
    rw [hrewrite]
    positivity
  rw [TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs hξ hx hw]
  have hrewrite : 1 + (1 / n) * x / (m / n) = (m + x) / m := by field_simp
  have hexp : -1 / (1 / n) = -n := by field_simp
  rw [hrewrite, hexp, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

/-- On `[0, ∞)`, `survivalFun (lomaxMeasure m n) x = (m / (m + x)) ^ n` for `0 < m` and `0 < n`.
-/
theorem survivalFun_lomaxMeasure_of_nonneg {m n x : ℝ} (hm : 0 < m) (hn : 0 < n) (hx : 0 ≤ x) :
    survivalFun (lomaxMeasure m n) x = (m / (m + x)) ^ n := by
  rw [survivalFun_def, cdf_lomaxMeasure_of_nonneg hm hn hx, sub_sub_cancel]

/-- For `0 < m` and `0 < n`, `survivalFun (lomaxMeasure m n) x` is strictly positive everywhere. -/
theorem survivalFun_lomaxMeasure_pos {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (x : ℝ) :
    0 < survivalFun (lomaxMeasure m n) x := by
  by_cases hx : 0 ≤ x
  · rw [survivalFun_lomaxMeasure_of_nonneg hm hn hx]
    positivity
  · rw [survivalFun_def, lomaxMeasure_def,
      TauCeti.Probability.cdf_generalizedParetoMeasure_of_nonpos
        (div_pos hm hn) (1 / n) (le_of_not_ge hx), sub_zero]
    exact one_pos

end Lomax

end Papers.arxiv_2402_06571
