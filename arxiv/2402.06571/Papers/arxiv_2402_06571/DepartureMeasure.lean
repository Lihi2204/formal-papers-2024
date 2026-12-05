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

public import Papers.arxiv_2402_06571.Characterizations
public import Papers.arxiv_2402_06571.Properties

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Cdf.Density

/-!
# Departure Measure for the Rayleigh Goodness-of-Fit Test

Formalization of the population departure measure `deltaDeparture` in Section 4 of Smitha S.,
Sudheesh K. Kattumannil, and Sreedevi E. P (`arXiv:2402.06571`), establishing its i.i.d.
minimum-squared expectation representation (`\label{delta1}`), its density integral representation
(`\label{deltam}`) and connection to the derivative of `dwcregf`, null vanishing for Rayleigh
laws, strict positivity under decreasing `dwcregf` alternatives, and a concrete `H_1` witness via
`TauCeti.Probability.weibullMeasure 4 1`.

## Main declarations

- `integral_min_sq_pi_eq_two_mul_wcregf`, `deltaDeparture_eq_half_integral_min_sq`:
  minimum-squared expectation identities for `wcregf` and `deltaDeparture` (`\label{delta1}`).
- `deltaDeparture_eq_integral_density`, `integrand_deltaDeparture_eq_neg_mul_deriv_dwcregf`:
  density integral formula (`\label{deltam}`) and identification with `-(S(t))^(s+1) * C'_s(t)`.
- `deltaDeparture_rayleighMeasure`: vanishing of `deltaDeparture` under `H_0`.
- `integral_survivalFun_rpow_eq_inv_add_one`, `deltaDeparture_eq_integral_dwcregf_sub`,
  `deltaDeparture_nonneg_of_antitoneOn_dwcregf`, `deltaDeparture_pos_of_antitoneOn_dwcregf`:
  nonnegativity and strict positivity under `H_1` (antitone `dwcregf` and non-Rayleigh).
- `integrableOn_mul_survivalFun_rpow_weibull_four`, `antitoneOn_dwcregf_weibull_four`,
  `weibull_four_ne_rayleighMeasure`, `deltaDeparture_weibull_four_pos`: concrete `H_1` witness
  `weibullMeasure 4 1`.

## Source correspondence

Cited from `main.tex` (`arXiv:2402.06571`, Section 4, lines
312-338):
- `\label{delta1}`: `integral_min_sq_pi_eq_two_mul_wcregf`,
  `deltaDeparture_eq_half_integral_min_sq`.
- `\label{deltam}` and `\label{delta}`: `deltaDeparture_eq_integral_density`,
  `integrand_deltaDeparture_eq_neg_mul_deriv_dwcregf`.
- Null vanishing under `H_0` and positivity under `H_1`: `deltaDeparture_rayleighMeasure`,
  `integral_survivalFun_rpow_eq_inv_add_one`, `deltaDeparture_eq_integral_dwcregf_sub`,
  `deltaDeparture_nonneg_of_antitoneOn_dwcregf`, `deltaDeparture_pos_of_antitoneOn_dwcregf`,
  `antitoneOn_dwcregf_weibull_four`, `weibull_four_ne_rayleighMeasure`,
  `deltaDeparture_weibull_four_pos`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_06571

/-! ### Minimum-squared expectation identity -/

section MinimumExpectation

private lemma measurable_min_pi {m : ℕ} [NeZero m] :
    Measurable fun z : Fin m → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty z := by
  have heq : (fun z : Fin m → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty z) =
      fun z ↦ ⨅ i : Fin m, z i := by
    ext z
    exact Finset.inf'_univ_eq_ciInf z
  rw [heq]
  exact Measurable.iInf fun i ↦ measurable_pi_apply i

/-- For an atomless square-integrable probability law `μ` on `[0, ∞)` and `m ≥ 1`, the second
moment of the minimum of `m` i.i.d. coordinates equals `2 * wcregf μ m`. -/
theorem integral_min_sq_pi_eq_two_mul_wcregf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (m : ℕ) [NeZero m] :
    ∫ z : Fin m → ℝ, (Finset.univ.inf' Finset.univ_nonempty z) ^ 2
        ∂(Measure.pi fun _ : Fin m ↦ μ) =
      2 * wcregf μ (m : ℝ) := by
  let minZ : (Fin m → ℝ) → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty z
  let π : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ
  let ν : Measure ℝ := π.map minZ
  have hmin_meas : Measurable minZ := measurable_min_pi
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmin_meas.aemeasurable).mpr inferInstance
  have hν_ns : NullSingletonClass ν := by
    refine ⟨fun c ↦ ?_⟩
    rw [Measure.map_apply hmin_meas (measurableSet_singleton c)]
    have hsub : minZ ⁻¹' {c} ⊆ ⋃ i : Fin m, (Function.eval i) ⁻¹' {c} := by
      intro z hz
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z
      exact Set.mem_iUnion.mpr ⟨i, by change z i = c; exact hi.symm.trans hz⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) i
    rw [hmp.measure_preimage (measurableSet_singleton c).nullMeasurableSet]
    exact measure_singleton c
  have hν_Iio : ν (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmin_meas measurableSet_Iio]
    have hsub : minZ ⁻¹' Set.Iio 0 ⊆ ⋃ i : Fin m, (Function.eval i) ⁻¹' Set.Iio 0 := by
      intro z hz
      rw [Set.mem_preimage, Set.mem_Iio] at hz
      obtain ⟨i, _, hi⟩ := (Finset.inf'_lt_iff Finset.univ_nonempty).mp hz
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) i
    rw [hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact h0
  have hcoord_nn : ∀ᵐ z ∂π, 0 ≤ z 0 := by
    rw [ae_iff]
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) (0 : Fin m)
    have hpre : {z : Fin m → ℝ | ¬ 0 ≤ z 0} = (Function.eval (0 : Fin m)) ⁻¹' Set.Iio 0 := by
      ext z
      simp [not_le]
    rw [hpre, hmp.measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact h0
  have hmin_nn : ∀ᵐ z ∂π, 0 ≤ minZ z := by
    rw [ae_iff]
    have hpre : {z : Fin m → ℝ | ¬ 0 ≤ minZ z} = minZ ⁻¹' Set.Iio 0 := by
      ext z
      simp [not_le]
    rw [hpre, ← Measure.map_apply hmin_meas measurableSet_Iio]
    exact hν_Iio
  have hcoord_int : Integrable (fun z : Fin m → ℝ ↦ (z 0) ^ 2) π :=
    ((measurePreserving_eval (fun _ : Fin m ↦ μ) (0 : Fin m)).integrable_comp_of_integrable
      hint2).congr (ae_of_all _ fun _ ↦ rfl)
  have hmin_sq_int : Integrable (fun z : Fin m → ℝ ↦ (minZ z) ^ 2) π := by
    refine hcoord_int.mono' (hmin_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hcoord_nn, hmin_nn] with z hz0 hzm
    have hle : minZ z ≤ z 0 := Finset.inf'_le z (Finset.mem_univ (0 : Fin m))
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hzm, abs_of_nonneg hz0]; exact hle)
  have hν_int : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
    (integrable_map_measure (g := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable hmin_meas.aemeasurable).mpr hmin_sq_int
  have hmap_eq : ∫ z : Fin m → ℝ, (minZ z) ^ 2 ∂π = ∫ x : ℝ, x ^ 2 ∂ν :=
    (integral_map hmin_meas.aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable).symm
  have hmrl := weightedMRL_zero_eq_half_integral_sq (μ := ν) hν_Iio hν_int
  have hS0 : survivalFun ν 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero hν_Iio
  have hwcregf_ν : wcregf ν 1 = wcregf μ (m : ℝ) := by
    have hmin := wcregf_min_iid
      (iIndepFun_pi (μ := fun _ : Fin m ↦ μ) fun _ ↦ measurable_id.aemeasurable)
      (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq⟩)
      one_pos
    simpa [Fintype.card_fin, mul_one, ν, minZ, π] using hmin
  rw [hmap_eq]
  have hhalf : ∫ x : ℝ, x ^ 2 ∂ν = 2 * weightedMRL ν 0 := by linarith
  rw [hhalf, ← wcregf_eq_weightedMRL_zero hS0, hwcregf_ν]

/-- Representation of `deltaDeparture μ s` for natural `s ≥ 1` as a difference of expected
squared i.i.d. minima (`\label{delta1}`). -/
theorem deltaDeparture_eq_half_integral_min_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (s : ℕ) [NeZero s] :
    deltaDeparture μ (s : ℝ) =
      ((s + 1 : ℝ) / 2) *
          (∫ z : Fin (s + 1) → ℝ, (Finset.univ.inf' Finset.univ_nonempty z) ^ 2
            ∂(Measure.pi fun _ : Fin (s + 1) ↦ μ)) -
        ((s : ℝ) / 2) *
          (∫ z : Fin s → ℝ, (Finset.univ.inf' Finset.univ_nonempty z) ^ 2
            ∂(Measure.pi fun _ : Fin s ↦ μ)) := by
  rw [deltaDeparture_def,
    integral_min_sq_pi_eq_two_mul_wcregf h0 hint2 (s + 1),
    integral_min_sq_pi_eq_two_mul_wcregf h0 hint2 s]
  push_cast
  ring

end MinimumExpectation

/-! ### Shared Tonelli, layer-cake, and null-set helpers -/

section Helpers

private lemma nullSingletonClass_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) : NullSingletonClass μ :=
  ⟨fun x ↦ (hμ ▸ withDensity_absolutelyContinuous _ _) (measure_singleton x)⟩

private lemma measure_Ioo_zero_eq_one_sub_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {x : ℝ} (hx : 0 < x) :
    μ (Set.Ioo 0 x) = ENNReal.ofReal (1 - survivalFun μ x) := by
  have hμIic : μ (Set.Iic 0) = 0 := by
    rw [← Set.Iio_union_right]
    exact measure_union_null h0 (measure_singleton 0)
  have hIoo_ae : Set.Ioo 0 x =ᵐ[μ] Set.Ioc 0 x := Ioo_ae_eq_Ioc
  have hIoc_eq : Set.Ioc 0 x = Set.Iic x \ Set.Iic 0 := (Set.Iic_sdiff_Iic).symm
  have hsub : Set.Iic 0 ⊆ Set.Iic x := Set.Iic_subset_Iic.mpr hx.le
  rw [measure_congr hIoo_ae, hIoc_eq, measure_sdiff hsub measurableSet_Iic.nullMeasurableSet
    (measure_ne_top μ _), hμIic, tsub_zero,
    ← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic x)), ← measureReal_def, ← cdf_eq_real,
    survivalFun_def, sub_sub_cancel]

private lemma survivalFun_rpow_sub_nonneg {μ : Measure ℝ} {s : ℝ} (hs : 0 < s) (x : ℝ)
    (hx : 0 < x) :
    0 ≤ x * (survivalFun μ x) ^ s - x * (survivalFun μ x) ^ (s + 1) := by
  have hS0 : 0 ≤ survivalFun μ x := survivalFun_nonneg μ x
  have hS1 : survivalFun μ x ≤ 1 := survivalFun_le_one μ x
  have hle : (survivalFun μ x) ^ (s + 1) ≤ (survivalFun μ x) ^ s := by
    rcases hS0.eq_or_lt with hzero | hpos
    · rw [← hzero, Real.zero_rpow (by linarith), Real.zero_rpow hs.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hS1 (by linarith)
  nlinarith

private lemma lintegral_Ioi_survivalFun_sub_rpow {μ : Measure ℝ} {s : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - survivalFun μ x) * (x * (survivalFun μ x) ^ s)) =
      ENNReal.ofReal (wcregf μ s - wcregf μ (s + 1)) := by
  have hW1 : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ (s + 1)) (Set.Ioi 0) :=
    integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le le_rfl hs (by linarith) hW
  have hdiff_int :
      IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s - x * (survivalFun μ x) ^ (s + 1))
        (Set.Ioi 0) :=
    show IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s - x * (survivalFun μ x) ^ (s + 1))
      (Set.Ioi 0) from hW.sub hW1
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((1 - survivalFun μ x) * (x * (survivalFun μ x) ^ s)) =
        ENNReal.ofReal (x * (survivalFun μ x) ^ s - x * (survivalFun μ x) ^ (s + 1)) :=
    fun x _ ↦ by
      congr 1
      rcases (survivalFun_nonneg μ x).eq_or_lt with hzero | hpos
      · simp [← hzero, Real.zero_rpow hs.ne', Real.zero_rpow (by linarith : s + 1 ≠ 0)]
      · rw [Real.rpow_add_one hpos.ne']
        ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hdiff_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦
        survivalFun_rpow_sub_nonneg hs x hx)),
    integral_sub hW hW1, wcregf_def, wcregf_def]

private lemma wcregf_sub_rpow_nonneg {μ : Measure ℝ} {s : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    0 ≤ wcregf μ s - wcregf μ (s + 1) := by
  have hW1 : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ (s + 1)) (Set.Ioi 0) :=
    integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le le_rfl hs (by linarith) hW
  rw [wcregf_def, wcregf_def, ← integral_sub hW hW1]
  exact setIntegral_nonneg measurableSet_Ioi fun x hx ↦ survivalFun_rpow_sub_nonneg hs x hx

private lemma integrableOn_tail_integral_mu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {s : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s) (Set.Ioi 0) μ := by
  let I : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_integral_mul_survivalFun_rpow_Ioi hs hW t).continuousAt
  refine (integrable_const (wcregf μ s)).integrableOn.mono'
    hI_cont.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := Set.mem_Ioi.mp ht
  have hI_nn : 0 ≤ I t := setIntegral_nonneg measurableSet_Ioi fun x (hx : t < x) ↦
    mul_nonneg (ht0.le.trans hx.le) (Real.rpow_nonneg (survivalFun_nonneg μ x) s)
  have hI_le : I t ≤ wcregf μ s := by
    rw [wcregf_def]
    exact setIntegral_mono_set hW
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦
        mul_nonneg hx.le (Real.rpow_nonneg (survivalFun_nonneg μ x) s))
      (Eventually.of_forall fun _ (hx : t < _) ↦ ht0.trans hx)
  rw [Real.norm_of_nonneg hI_nn]
  exact hI_le

private lemma integral_tail_integral_mu_eq_wcregf_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    ∫ t in Set.Ioi 0, (∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s) ∂μ =
      wcregf μ s - wcregf μ (s + 1) := by
  let I : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s
  have hI_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ I t := fun {t} ht ↦
    setIntegral_nonneg measurableSet_Ioi fun x (hx : t < x) ↦
      mul_nonneg (ht.trans hx.le) (Real.rpow_nonneg (survivalFun_nonneg μ x) s)
  have hint_I : IntegrableOn I (Set.Ioi 0) μ := integrableOn_tail_integral_mu hs hW
  let K : ℝ → ℝ → ℝ≥0∞ := fun t x ↦
    if t < x then ENNReal.ofReal (x * (survivalFun μ x) ^ s) else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (measurable_snd.mul
        ((measurable_survivalFun μ).comp measurable_snd |>.pow_const s)).ennreal_ofReal
      measurable_const
  have hswap := lintegral_lintegral_swap (μ := μ.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume.restrict (Set.Ioi (0 : ℝ))) hK_meas.aemeasurable
  have hlhs : (∫⁻ t in Set.Ioi 0, ∫⁻ x in Set.Ioi (0 : ℝ), K t x ∂volume ∂μ) =
      ENNReal.ofReal (∫ t in Set.Ioi 0, I t ∂μ) := by
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∫⁻ x in Set.Ioi (0 : ℝ), K t x) = ENNReal.ofReal (I t) := fun t (ht : 0 < t) ↦ by
      have hcongr_x : ∫⁻ x in Set.Ioi (0 : ℝ), K t x =
          ∫⁻ x in Set.Ioi t, ENNReal.ofReal (x * (survivalFun μ x) ^ s) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx0 : 0 < x <;> by_cases htx : t < x <;>
          simp only [K, Set.indicator_apply, Set.mem_Ioi, hx0, htx, ↓reduceIte]
        exact absurd (ht.trans htx) hx0
      have hWt : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi t) :=
        integrableOn_mul_survivalFun_rpow_Ioi_of_le ht.le hW
      have hWt_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi t)] fun x ↦ x * (survivalFun μ x) ^ s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : t < x)
        exact mul_nonneg (ht.le.trans hx.le) (Real.rpow_nonneg (survivalFun_nonneg μ x) s)
      rw [hcongr_x, ← ofReal_integral_eq_lintegral_ofReal hWt hWt_nn]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_I
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ hI_nn ht.le))]
  have hrhs : (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi 0, K t x ∂μ) =
      ENNReal.ofReal (wcregf μ s - wcregf μ (s + 1)) := by
    have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ), (∫⁻ t in Set.Ioi 0, K t x ∂μ) =
        ENNReal.ofReal ((1 - survivalFun μ x) * (x * (survivalFun μ x) ^ s)) :=
      fun x (hx : 0 < x) ↦ by
        have hcongr_t : ∫⁻ t in Set.Ioi 0, K t x ∂μ =
            ∫⁻ t in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (x * (survivalFun μ x) ^ s) ∂μ := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr_ae (ae_of_all _ fun t ↦ ?_)
          by_cases ht0 : 0 < t <;> by_cases htx : t < x <;> simp [K, ht0, htx]
        rw [hcongr_t, setLIntegral_const, mul_comm,
          measure_Ioo_zero_eq_one_sub_survivalFun h0 hx,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr (survivalFun_le_one μ x))]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_Ioi_survivalFun_sub_rpow hs hW]
  have hI_int_nn : 0 ≤ ∫ t in Set.Ioi 0, I t ∂μ :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hI_nn ht.le
  exact (ENNReal.ofReal_eq_ofReal_iff hI_int_nn (wcregf_sub_rpow_nonneg hs hW)).mp
    (hlhs ▸ hswap ▸ hrhs)

private lemma integrableOn_survivalFun_rpow_mul_const_mu {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    IntegrableOn (fun t ↦ (survivalFun μ t) ^ s * c) (Set.Ioi 0) μ := by
  refine (integrable_const |c|).integrableOn.mono'
    (((measurable_survivalFun μ).pow_const s).mul_const _).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (survivalFun_nonneg μ t) s)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one (survivalFun_nonneg μ t) (survivalFun_le_one μ t) hs)

end Helpers

/-! ### Density integral formula -/

section DensityFormula

/-- Density integral representation of `deltaDeparture μ s` (`\label{deltam}`, `main.tex:326`):
for an absolutely continuous probability law on `[0, ∞)` with density `f`, `0 < s`, and
integrable `x ↦ x * (survivalFun μ x) ^ s` on `(0, ∞)`, the departure integrand is integrable on
`(0, ∞)` and integrates to `deltaDeparture μ s`. -/
theorem deltaDeparture_eq_integral_density {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f volume) (hnn : ∀ x, 0 ≤ f x) (h0 : μ (Set.Iio 0) = 0)
    {s : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    IntegrableOn
        (fun t ↦ t * (survivalFun μ t) ^ (s + 1) -
          s * f t * ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0,
        (t * (survivalFun μ t) ^ (s + 1) -
          s * f t * ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s) =
      deltaDeparture μ s := by
  let _ : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  let I : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s
  let J : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator I
  have hint_I_μ : IntegrableOn I (Set.Ioi 0) μ := integrableOn_tail_integral_mu hs hW
  have hint_J_μ : Integrable J μ := (integrable_indicator_iff measurableSet_Ioi).mpr hint_I_μ
  have hnn_ae : 0 ≤ᵐ[volume] f := ae_of_all _ hnn
  have hint_fJ : Integrable (fun t ↦ f t * J t) volume := by
    rw [hμ, TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hnn_ae] at hint_J_μ
    simpa only [smul_eq_mul] using hint_J_μ
  have hind_eq : (fun t ↦ f t * J t) = (Set.Ioi (0 : ℝ)).indicator (fun t ↦ f t * I t) := by
    ext t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ) <;> simp [J, ht]
  have hint_fI : IntegrableOn (fun t ↦ f t * I t) (Set.Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp (hind_eq ▸ hint_fJ)
  have hint_sfI : IntegrableOn (fun t ↦ s * f t * I t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_fI.const_mul s) (fun t _ ↦ by ring) measurableSet_Ioi
  have hW1 : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ (s + 1)) (Set.Ioi 0) :=
    integrableOn_mul_survivalFun_rpow_Ioi_of_exponent_le le_rfl hs (by linarith) hW
  have heq_fI : ∫ t in Set.Ioi 0, f t * I t = wcregf μ s - wcregf μ (s + 1) := by
    have hμ_int : ∫ t in Set.Ioi 0, I t ∂μ = ∫ t in Set.Ioi 0, f t * I t := by
      rw [← integral_indicator measurableSet_Ioi]
      change ∫ t, J t ∂μ = _
      rw [hμ, TauCeti.Probability.integral_withDensity_ofReal hfm hnn_ae]
      simp only [smul_eq_mul, hind_eq, integral_indicator measurableSet_Ioi]
    rw [← hμ_int]
    exact integral_tail_integral_mu_eq_wcregf_sub h0 hs hW
  refine ⟨hW1.sub hint_sfI, ?_⟩
  have hcongr_sfI : ∫ t in Set.Ioi 0, s * f t * I t = s * ∫ t in Set.Ioi 0, f t * I t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [integral_sub hW1 hint_sfI, ← wcregf_def, hcongr_sfI, heq_fI, deltaDeparture_def]
  ring

/-- Identification of the integrand of `deltaDeparture` with `-(survivalFun μ t) ^ (s + 1) *
deriv (dwcregf μ s) t` at points where `cdf μ` has derivative `f t` and survival is positive. -/
theorem integrand_deltaDeparture_eq_neg_mul_deriv_dwcregf {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {f : ℝ → ℝ} {s t : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0))
    (hd : HasDerivAt (cdf μ) (f t) t) (hSt : 0 < survivalFun μ t) :
    t * (survivalFun μ t) ^ (s + 1) -
        s * f t * ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s =
      -(survivalFun μ t) ^ (s + 1) * deriv (dwcregf μ s) t := by
  have hderiv : deriv (dwcregf μ s) t = s * (f t / survivalFun μ t) * dwcregf μ s t - t :=
    (hasDerivAt_dwcregf hs hW hd hSt).deriv
  have hI : ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s =
      dwcregf μ s t * (survivalFun μ t) ^ s := by
    rw [dwcregf_eq_div_rpow μ hs, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hSt s).ne']
  have hpow : (survivalFun μ t) ^ (s + 1) = (survivalFun μ t) ^ s * survivalFun μ t :=
    Real.rpow_add_one hSt.ne' s
  have hSt_ne : survivalFun μ t ≠ 0 := hSt.ne'
  rw [hderiv, hI, hpow]
  field_simp [hSt_ne]
  ring

end DensityFormula

/-! ### Null vanishing and alternative positivity -/

section NullAndAlternative

/-- Null vanishing (`H_0`): `deltaDeparture (rayleighMeasure σ) s = 0` for `0 < σ` and `0 < s`.
-/
theorem deltaDeparture_rayleighMeasure {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    deltaDeparture (rayleighMeasure σ) s = 0 := by
  rw [deltaDeparture_def, wcregf_rayleighMeasure hσ (by linarith), wcregf_rayleighMeasure hσ hs]
  have hs_ne : s ≠ 0 := hs.ne'
  have hs1_ne : s + 1 ≠ 0 := by linarith
  field_simp [hs_ne, hs1_ne]
  ring

private lemma measure_cdf_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {y : ℝ} (hy : 0 < y) :
    μ {t : ℝ | cdf μ t = y} = 0 := by
  let S : Set ℝ := {t : ℝ | cdf μ t = y}
  by_cases hSne : S.Nonempty
  · have hS_cl : IsClosed S := isClosed_singleton.preimage (Measure.continuous_cdf_of_noAtoms μ)
    obtain ⟨L, hL⟩ := eventually_atBot.mp
      ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds hy))
    have hS_bdd : BddBelow S := ⟨L, fun t ht ↦ le_of_not_gt fun htL ↦ (hL t htL.le).ne ht⟩
    let a : ℝ := sInf S
    have ha : cdf μ a = y := hS_cl.csInf_mem hSne hS_bdd
    have hsub : S ⊆ {a} ∪ {t : ℝ | a < t ∧ cdf μ a = cdf μ t} := fun t ht ↦ by
      rcases (csInf_le hS_bdd ht).eq_or_lt with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, ha.trans ht.symm⟩
    refine measure_mono_null hsub (measure_union_null (measure_singleton a) ?_)
    exact Measure.measure_plateau_eq_zero (ν := μ) (y := a)
  · change μ S = 0
    rw [Set.not_nonempty_iff_eq_empty.mp hSne, measure_empty]

private lemma measure_survivalFun_eq_zero' {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : μ {t : ℝ | survivalFun μ t = 0} = 0 := by
  let Z : Set ℝ := {t : ℝ | survivalFun μ t = 0}
  by_cases hZne : Z.Nonempty
  · have hZ_cl : IsClosed Z :=
      isClosed_singleton.preimage (continuous_survivalFun_of_noAtoms μ)
    obtain ⟨L, hL⟩ := eventually_atBot.mp
      ((tendsto_survivalFun_atBot μ).eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)))
    have hZ_bdd : BddBelow Z := ⟨L, fun t ht ↦ le_of_not_gt fun htL ↦ (hL t htL.le).ne' ht⟩
    let z₀ : ℝ := sInf Z
    have hz₀ : survivalFun μ z₀ = 0 := hZ_cl.csInf_mem hZne hZ_bdd
    have hsub : Z ⊆ Set.Ici z₀ := fun t ht ↦ csInf_le hZ_bdd ht
    have hIoi : μ (Set.Ioi z₀) = 0 := by
      have hreal : μ.real (Set.Ioi z₀) = 0 := by
        rw [← survivalFun_eq_measureReal_Ioi, hz₀]
      rwa [← measureReal_eq_zero_iff]
    have hIci : μ (Set.Ici z₀) = 0 := by
      rw [← Set.Ioi_union_left]
      exact measure_union_null hIoi (measure_singleton z₀)
    exact measure_mono_null hsub hIci
  · change μ Z = 0
    rw [Set.not_nonempty_iff_eq_empty.mp hZne, measure_empty]

/-- For any atomless probability law `μ` on `[0, ∞)` and `0 < s`,
`∫ t in Set.Ioi 0, (survivalFun μ t) ^ s ∂μ = (s + 1)⁻¹`. -/
theorem integral_survivalFun_rpow_eq_inv_add_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioi 0, (survivalFun μ t) ^ s ∂μ = (s + 1)⁻¹ := by
  have hμIic : μ (Set.Iic 0) = 0 := by
    rw [← Set.Iio_union_right]
    exact measure_union_null h0 (measure_singleton 0)
  let g : ℝ → ℝ := fun t ↦ (survivalFun μ t) ^ s
  have hg_nn : 0 ≤ᵐ[μ] g := ae_of_all _ fun t ↦ Real.rpow_nonneg (survivalFun_nonneg μ t) s
  have hg_meas : AEMeasurable g μ := ((measurable_survivalFun μ).pow_const s).aemeasurable
  have hg_int : Integrable g μ :=
    (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (survivalFun_nonneg μ t) s)]
      exact Real.rpow_le_one (survivalFun_nonneg μ t) (survivalFun_le_one μ t) hs.le)
  have hsplit : ∫ t in Set.Ioi 0, g t ∂μ = ∫ t, g t ∂μ := by
    symm
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [← setIntegral_univ, ← Set.union_compl_self (Set.Ioi (0 : ℝ)),
      setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
        hg_int.integrableOn hg_int.integrableOn,
      hcompl, Measure.restrict_eq_zero.mpr hμIic, integral_zero_measure, add_zero]
  have hlayer := lintegral_eq_lintegral_meas_lt μ hg_nn hg_meas
  have hmeas_u : ∀ u ∈ Set.Ioi (0 : ℝ), μ {t : ℝ | u < g t} =
      if u < 1 then ENNReal.ofReal (1 - u ^ (1 / s)) else 0 := fun u (hu : 0 < u) ↦ by
    by_cases hu1 : u < 1
    · rw [ite_eq_left hu1]
      have hset : {t : ℝ | u < g t} = {t : ℝ | cdf μ t < 1 - u ^ (1 / s)} := by
        ext t
        simp only [Set.mem_ofPred_eq, g, survivalFun_def]
        have hS0 : 0 ≤ 1 - cdf μ t := sub_nonneg.mpr (cdf_le_one μ t)
        have hiff : u < (1 - cdf μ t) ^ s ↔ u ^ (1 / s) < 1 - cdf μ t := by
          rw [one_div]
          constructor
          · intro h
            have h1 := Real.rpow_lt_rpow hu.le h (inv_pos.mpr hs)
            rwa [Real.rpow_rpow_inv hS0 hs.ne'] at h1
          · intro h
            have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hu.le s⁻¹) h hs
            rwa [Real.rpow_inv_rpow hu.le hs.ne'] at h1
        rw [hiff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hv_lt : 1 - u ^ (1 / s) < 1 := by
        have : 0 < u ^ (1 / s) := Real.rpow_pos_of_pos hu (1 / s)
        linarith
      have hv_pos : 0 < 1 - u ^ (1 / s) := by
        have : u ^ (1 / s) < 1 := Real.rpow_lt_one hu.le hu1 (by positivity)
        linarith
      have hsub_eq : μ {t : ℝ | cdf μ t < 1 - u ^ (1 / s)} =
          μ {t : ℝ | cdf μ t ≤ 1 - u ^ (1 / s)} := by
        have hunion : {t : ℝ | cdf μ t ≤ 1 - u ^ (1 / s)} =
            {t : ℝ | cdf μ t < 1 - u ^ (1 / s)} ∪ {t : ℝ | cdf μ t = 1 - u ^ (1 / s)} := by
          ext t
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          exact le_iff_lt_or_eq
        rw [hunion]
        refine le_antisymm (measure_mono Set.subset_union_left) ?_
        exact (measure_union_le _ _).trans (by rw [measure_cdf_eq_zero hv_pos, add_zero])
      rw [hset, hsub_eq, Measure.cdf_sublevel_measure μ (1 - u ^ (1 / s)) hv_lt]
    · rw [ite_eq_right hu1]
      have hemp : {t : ℝ | u < g t} = ∅ := eq_empty_of_forall_notMem fun t (ht : u < g t) ↦ by
        have h1 : g t ≤ 1 :=
          Real.rpow_le_one (survivalFun_nonneg μ t) (survivalFun_le_one μ t) hs.le
        linarith [not_lt.mp hu1]
      rw [hemp, measure_empty]
  have hrhs_restrict :
      ∫⁻ u in Set.Ioi (0 : ℝ), μ {t : ℝ | u < g t} =
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - u ^ (1 / s)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hmeas_u, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu0 : 0 < u <;> by_cases hu1 : u < 1 <;> simp [hu0, hu1]
  have h1s_gt : (-1 : ℝ) < 1 / s := by
    have : 0 < 1 / s := by positivity
    linarith
  have hint_u : IntegrableOn (fun u : ℝ ↦ 1 - u ^ (1 / s)) (Set.Ioc 0 1) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub
      (intervalIntegral.intervalIntegrable_rpow' h1s_gt).1
  have hnn_u : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun u : ℝ ↦ 1 - u ^ (1 / s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hle1 : u ^ (1 / s) ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (by positivity)
    simp only [Pi.zero_apply]
    linarith
  have heval_u : ∫ u in Set.Ioc (0 : ℝ) 1, (1 - u ^ (1 / s)) = (s + 1)⁻¹ := by
    have h1s_pos : 0 < 1 / s + 1 := by positivity
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_rpow' h1s_gt),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      integral_rpow (Or.inl h1s_gt), Real.one_rpow,
      Real.zero_rpow h1s_pos.ne', sub_zero]
    have hs_ne : s ≠ 0 := hs.ne'
    have hs1_ne : s + 1 ≠ 0 := by linarith
    field_simp [hs_ne, hs1_ne]
    ring
  have hof : ENNReal.ofReal (∫ t, g t ∂μ) = ENNReal.ofReal ((s + 1)⁻¹) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hlayer, hrhs_restrict,
      setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, heval_u]
  rw [hsplit]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg_nn) (by positivity)).mp hof

private lemma survivalFun_rpow_mul_dwcregf_eq_integral {μ : Measure ℝ}
    {s t : ℝ} (hs : 0 < s) :
    (survivalFun μ t) ^ s * dwcregf μ s t =
      ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s := by
  rcases (survivalFun_nonneg μ t).eq_or_lt with hzero | hpos
  · rw [← hzero, Real.zero_rpow hs.ne', zero_mul]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun x (hx : t < x) ↦ ?_
    have hSx : survivalFun μ x = 0 := le_antisymm
      ((antitone_survivalFun μ hx.le).trans hzero.symm.le) (survivalFun_nonneg μ x)
    rw [hSx, Real.zero_rpow hs.ne', mul_zero]
  · rw [dwcregf_eq_div_rpow μ hs, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos s).ne']

/-- Representation of `deltaDeparture μ s` as a `μ`-expectation of `(survivalFun μ t) ^ s *
(dwcregf μ s 0 - dwcregf μ s t)` for any atomless probability law on `[0, ∞)`. -/
theorem deltaDeparture_eq_integral_dwcregf_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0)) :
    deltaDeparture μ s =
      (s + 1) * ∫ t in Set.Ioi 0, (survivalFun μ t) ^ s * (dwcregf μ s 0 - dwcregf μ s t) ∂μ := by
  let I : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hint_const :
      IntegrableOn (fun t ↦ (survivalFun μ t) ^ s * dwcregf μ s 0) (Set.Ioi 0) μ :=
    integrableOn_survivalFun_rpow_mul_const_mu hs.le (dwcregf μ s 0)
  have hint_I : IntegrableOn I (Set.Ioi 0) μ := integrableOn_tail_integral_mu hs hW
  have hcongr_sub :
      ∫ t in Set.Ioi 0, (survivalFun μ t) ^ s * (dwcregf μ s 0 - dwcregf μ s t) ∂μ =
        ∫ t in Set.Ioi 0, ((survivalFun μ t) ^ s * dwcregf μ s 0 - I t) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_sub, survivalFun_rpow_mul_dwcregf_eq_integral hs]
  rw [hcongr_sub, integral_sub hint_const hint_I, integral_mul_const,
    integral_survivalFun_rpow_eq_inv_add_one h0 hs, dwcregf_zero hS0,
    integral_tail_integral_mu_eq_wcregf_sub h0 hs hW]
  have hs1_ne : s + 1 ≠ 0 := by linarith
  rw [deltaDeparture_def]
  field_simp [hs1_ne]
  ring

/-- Nonnegativity of `deltaDeparture μ s` whenever `dwcregf μ s` is antitone on
`{t ≥ 0 | 0 < survivalFun μ t}`. -/
theorem deltaDeparture_nonneg_of_antitoneOn_dwcregf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0))
    (hant : AntitoneOn (dwcregf μ s) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}) :
    0 ≤ deltaDeparture μ s := by
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} := ⟨le_rfl, by linarith⟩
  rw [deltaDeparture_eq_integral_dwcregf_sub h0 hs hW]
  refine mul_nonneg (by linarith) (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
  rcases (survivalFun_nonneg μ t).eq_or_lt with hzero | hpos
  · rw [← hzero, Real.zero_rpow hs.ne', zero_mul]
  · have hle : dwcregf μ s t ≤ dwcregf μ s 0 := hant h0_mem ⟨ht.le, hpos⟩ ht.le
    exact mul_nonneg (Real.rpow_nonneg hpos.le s) (sub_nonneg.mpr hle)

/-- Strict positivity (`H_1`) of `deltaDeparture μ s`: if `dwcregf μ s` is antitone on
`{t ≥ 0 | 0 < survivalFun μ t}` and `μ` is not a Rayleigh law, then `0 < deltaDeparture μ s`. -/
theorem deltaDeparture_pos_of_antitoneOn_dwcregf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 < s)
    (hW : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi 0))
    (hant : AntitoneOn (dwcregf μ s) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t})
    (hnot : ¬ ∃ σ > 0, μ = rayleighMeasure σ) :
    0 < deltaDeparture μ s := by
  refine lt_of_le_of_ne (deltaDeparture_nonneg_of_antitoneOn_dwcregf h0 hs hW hant) ?_
  intro hzero
  have hS0 : survivalFun μ 0 = 1 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  let D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  have h0_mem : (0 : ℝ) ∈ D := ⟨le_rfl, by linarith⟩
  let I : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s
  let φ : ℝ → ℝ := fun t ↦ (survivalFun μ t) ^ s * (dwcregf μ s 0 - dwcregf μ s t)
  have hφ_eq : φ = fun t ↦ (survivalFun μ t) ^ s * dwcregf μ s 0 - I t := by
    ext t
    dsimp only [φ, I]
    rw [mul_sub, survivalFun_rpow_mul_dwcregf_eq_integral hs]
  have hint_φ : IntegrableOn φ (Set.Ioi 0) μ := by
    rw [hφ_eq]
    exact (integrableOn_survivalFun_rpow_mul_const_mu hs.le (dwcregf μ s 0)).sub
      (integrableOn_tail_integral_mu hs hW)
  have hint_eq_zero : ∫ t in Set.Ioi 0, φ t ∂μ = 0 := by
    have hrep := deltaDeparture_eq_integral_dwcregf_sub h0 hs hW
    rw [← hzero] at hrep
    exact (mul_eq_zero.mp hrep.symm).resolve_left (by linarith)
  have hφ_nn : 0 ≤ᵐ[μ.restrict (Set.Ioi 0)] φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rcases (survivalFun_nonneg μ t).eq_or_lt with hSzero | hSpos
    · simp [φ, ← hSzero, Real.zero_rpow hs.ne']
    · exact mul_nonneg (Real.rpow_nonneg hSpos.le s)
        (sub_nonneg.mpr (hant h0_mem ⟨ht.le, hSpos⟩ ht.le))
  have hφ_ae : φ =ᵐ[μ.restrict (Set.Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hφ_nn hint_φ).mp hint_eq_zero
  have hconst : ∀ t ≥ 0, 0 < survivalFun μ t → dwcregf μ s t = dwcregf μ s 0 := by
    intro t₀ ht₀ hSt₀
    rcases ht₀.eq_or_lt with rfl | ht₀_pos
    · rfl
    · refine le_antisymm (hant h0_mem ⟨ht₀, hSt₀⟩ ht₀) ?_
      by_contra hlt
      push Not at hlt
      let E : Set ℝ := Set.Ioi t₀ ∩ {t : ℝ | 0 < survivalFun μ t}
      have hE_meas : MeasurableSet E :=
        measurableSet_Ioi.inter (measurableSet_lt measurable_const (measurable_survivalFun μ))
      have hE_sub : E ⊆ {t : ℝ | φ t ≠ 0} := fun t ht ↦ by
        have ht_pos : 0 < t := ht₀_pos.trans ht.1
        have ht_mem : t ∈ D := ⟨ht_pos.le, ht.2⟩
        have hle : dwcregf μ s t ≤ dwcregf μ s t₀ := hant ⟨ht₀, hSt₀⟩ ht_mem ht.1.le
        have hpos_diff : 0 < dwcregf μ s 0 - dwcregf μ s t := by linarith
        have hpos_pow : 0 < (survivalFun μ t) ^ s := Real.rpow_pos_of_pos ht.2 s
        exact (mul_pos hpos_pow hpos_diff).ne'
      have hE_sub_Ioi : E ⊆ Set.Ioi 0 := fun _ ht ↦ ht₀_pos.trans ht.1
      have hE_null : μ E = 0 := by
        have hnull_Ioi : (μ.restrict (Set.Ioi 0)) {t : ℝ | φ t ≠ 0} = 0 := ae_iff.mp hφ_ae
        have hle1 : (μ.restrict (Set.Ioi 0)) E ≤ (μ.restrict (Set.Ioi 0)) {t : ℝ | φ t ≠ 0} :=
          measure_mono hE_sub
        rw [Measure.restrict_apply hE_meas, Set.inter_eq_left.mpr hE_sub_Ioi] at hle1
        exact le_zero_iff.mp (hle1.trans hnull_Ioi.le)
      have hIoi_sub : Set.Ioi t₀ ⊆ E ∪ {t : ℝ | survivalFun μ t = 0} := fun t ht ↦ by
        rcases (survivalFun_nonneg μ t).eq_or_lt with hzero | hpos
        · exact Or.inr hzero.symm
        · exact Or.inl ⟨ht, hpos⟩
      have hIoi_null : μ (Set.Ioi t₀) = 0 :=
        measure_mono_null hIoi_sub (measure_union_null hE_null measure_survivalFun_eq_zero')
      have hSt₀_zero : survivalFun μ t₀ = 0 := by
        rw [survivalFun_eq_measureReal_Ioi, measureReal_def, hIoi_null, ENNReal.toReal_zero]
      linarith
  exact hnot ((dwcregf_const_on_pos_iff_rayleighMeasure h0 hs hW).mp ⟨dwcregf μ s 0, hconst⟩)

end NullAndAlternative

/-! ### Concrete `H_1` witness: Weibull(4, 1) -/

section Witness

private lemma survivalFun_weibull_four_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    survivalFun (TauCeti.Probability.weibullMeasure 4 1) x = Real.exp (-x ^ 4) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_weibullMeasure_eq (by norm_num) one_pos x]
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [ite_eq_right (not_le.mpr hx_pos), div_one, sub_sub_cancel]
    congr 2
    exact Real.rpow_natCast x 4

private lemma survivalFun_weibull_four_pos (x : ℝ) :
    0 < survivalFun (TauCeti.Probability.weibullMeasure 4 1) x :=
  survivalFun_pos_iff_cdf_lt_one.mpr
    (TauCeti.Probability.cdf_weibullMeasure_lt_one (by norm_num) one_pos x)

private lemma rpow_four_scaled_inv {s : ℝ} (hs : 0 < s) :
    (s ^ (-(1 / 4 : ℝ))) ^ (4 : ℝ) = s⁻¹ := by
  rw [← Real.rpow_mul hs.le]
  norm_num
  exact Real.rpow_neg_one s

private lemma weibullPDFReal_four_scaled {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    TauCeti.Probability.weibullPDFReal 4 (s ^ (-(1 / 4 : ℝ))) x =
      4 * s * x ^ 3 * Real.exp (-s * x ^ 4) := by
  let lam : ℝ := s ^ (-(1 / 4 : ℝ))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hs _
  have hlam4 : lam ^ (4 : ℕ) = s⁻¹ :=
    (Real.rpow_ofNat lam 4).symm.trans (rpow_four_scaled_inv hs)
  have hlam_pow : lam * lam ^ (3 : ℕ) = s⁻¹ := by
    rw [← pow_succ', hlam4]
  rw [TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) hlam hx,
    show (4 : ℝ) - 1 = (3 : ℝ) by norm_num, Real.div_rpow hx.le hlam.le,
    Real.div_rpow hx.le hlam.le]
  simp only [Real.rpow_ofNat]
  rw [hlam4]
  have hs_ne : s ≠ 0 := hs.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hcoef : (4 / lam) * (x ^ 3 / lam ^ 3) = 4 * s * x ^ 3 := by
    calc
      (4 / lam) * (x ^ 3 / lam ^ 3) = 4 * x ^ 3 * (lam * lam ^ 3)⁻¹ := by
        field_simp [hlam_ne]
      _ = 4 * s * x ^ 3 := by rw [hlam_pow, inv_inv]; ring
  rw [hcoef]
  congr 2
  field_simp [hs_ne]

/-- Integrability of `x ↦ x * (survivalFun (weibullMeasure 4 1) x) ^ s` on `(0, ∞)` for `0 < s`.
-/
theorem integrableOn_mul_survivalFun_rpow_weibull_four {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x ↦ x * (survivalFun (TauCeti.Probability.weibullMeasure 4 1) x) ^ s)
      (Set.Ioi 0) := by
  let lam : ℝ := s ^ (-(1 / 4 : ℝ))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hs _
  have h_int : Integrable (fun x : ℝ ↦
      TauCeti.Probability.weibullPDFReal 4 lam x * x ^ (-2 : ℝ)) := by
    have h1 := (TauCeti.Probability.integrable_rpow_weibullMeasure_iff
      (by norm_num : (0 : ℝ) < 4) hlam (-2)).mpr (by norm_num)
    rw [TauCeti.Probability.integrable_weibullMeasure_iff] at h1
    simpa only [smul_eq_mul] using h1
  refine IntegrableOn.congr_fun (h_int.integrableOn (s := Set.Ioi 0) |>.const_mul (4 * s)⁻¹)
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [weibullPDFReal_four_scaled hs hx, survivalFun_weibull_four_of_nonneg hx.le,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.rpow_neg hx.le, Real.rpow_two]
  have hs_ne : s ≠ 0 := hs.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  rw [show -x ^ 4 * s = -s * x ^ 4 by ring]
  field_simp [hs_ne, hx_ne]

/-- For `0 < s`, the DWCREGF of `TauCeti.Probability.weibullMeasure 4 1` is antitone on `[0, ∞)`.
-/
theorem antitoneOn_dwcregf_weibull_four {s : ℝ} (hs : 0 < s) :
    AntitoneOn (dwcregf (TauCeti.Probability.weibullMeasure 4 1) s) (Set.Ici 0) := by
  let μ : Measure ℝ := TauCeti.Probability.weibullMeasure 4 1
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  let _ : NullSingletonClass μ := by
    rw [show μ = TauCeti.Probability.weibullMeasure 4 1 from rfl,
      TauCeti.Probability.weibullMeasure_def]
    infer_instance
  have hW := integrableOn_mul_survivalFun_rpow_weibull_four hs
  have hcont : ContinuousOn (dwcregf μ s) (Set.Ici 0) := by
    have hI : Continuous fun t ↦ ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_integral_mul_survivalFun_rpow_Ioi hs hW t).continuousAt
    have hden : Continuous fun t ↦ (survivalFun μ t) ^ s :=
      (continuous_survivalFun_of_noAtoms μ).rpow_const fun _ ↦ Or.inr hs.le
    have hcongr : dwcregf μ s =
        fun t ↦ (∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s) / (survivalFun μ t) ^ s :=
      funext fun t ↦ dwcregf_eq_div_rpow μ hs
    rw [hcongr]
    exact (hI.div hden fun t ↦
      (Real.rpow_pos_of_pos (survivalFun_weibull_four_pos t) s).ne').continuousOn
  have hderiv_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (dwcregf μ s)
        (s * (TauCeti.Probability.weibullPDFReal 4 1 t / survivalFun μ t) * dwcregf μ s t - t)
        t := by
    intro t (ht : 0 < t)
    have hμ_wd : μ = volume.withDensity
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.weibullPDFReal 4 1 x) := by
      rw [show μ = TauCeti.Probability.weibullMeasure 4 1 from rfl,
        TauCeti.Probability.weibullMeasure_def]
      congr 1
      ext x
      exact TauCeti.Probability.weibullPDF_eq_ofReal 4 1 x
    have hc_at : ContinuousAt (TauCeti.Probability.weibullPDFReal 4 1) t := by
      have hev : TauCeti.Probability.weibullPDFReal 4 1 =ᶠ[𝓝 t]
          fun x ↦ 4 * x ^ 3 * Real.exp (-x ^ 4) := by
        filter_upwards [Ioi_mem_nhds ht] with x hx
        rw [TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) one_pos hx,
          show (4 : ℝ) - 1 = (3 : ℝ) by norm_num, div_one, div_one]
        simp only [Real.rpow_ofNat]
      have hcont_f : ContinuousAt (fun x : ℝ ↦ 4 * x ^ 3 * Real.exp (-x ^ 4)) t :=
        ((continuousAt_const.mul (continuousAt_id.pow 3)).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_id.pow 4).neg))
      exact hcont_f.congr hev.symm
    have hd_cdf : HasDerivAt (cdf μ) (TauCeti.Probability.weibullPDFReal 4 1 t) t :=
      TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ_wd
        (TauCeti.Probability.measurable_weibullPDFReal 4 1).aemeasurable
        (ae_of_all _ (TauCeti.Probability.weibullPDFReal_nonneg 4 1)) hc_at
    exact hasDerivAt_dwcregf hs hW hd_cdf (survivalFun_weibull_four_pos t)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
  · rw [interior_Ici]
    exact fun t ht ↦ (hderiv_pt t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t (ht : 0 < t)
    rw [(hderiv_pt t ht).deriv]
    let lam : ℝ := s ^ (-(1 / 4 : ℝ))
    have hlam : 0 < lam := Real.rpow_pos_of_pos hs _
    have hlam4 : lam ^ (4 : ℕ) = s⁻¹ :=
      (Real.rpow_ofNat lam 4).symm.trans (rpow_four_scaled_inv hs)
    have htail_le : ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s ≤
        (4 * s * t ^ 2)⁻¹ * (survivalFun μ t) ^ s := by
      have h1 : IntegrableOn (fun x ↦ x * (survivalFun μ x) ^ s) (Set.Ioi t) :=
        integrableOn_mul_survivalFun_rpow_Ioi_of_le ht.le hW
      have h2 : IntegrableOn (fun x ↦ (4 * s * t ^ 2)⁻¹ *
          TauCeti.Probability.weibullPDFReal 4 lam x) (Set.Ioi t) :=
        (TauCeti.Probability.integrable_weibullPDFReal 4 lam).integrableOn.const_mul _
      have hmono : ∫ x in Set.Ioi t, x * (survivalFun μ x) ^ s ≤
          ∫ x in Set.Ioi t, (4 * s * t ^ 2)⁻¹ * TauCeti.Probability.weibullPDFReal 4 lam x := by
        refine setIntegral_mono_on h1 h2 measurableSet_Ioi fun x (hx : t < x) ↦ ?_
        have hx0 : 0 < x := ht.trans hx
        rw [weibullPDFReal_four_scaled hs hx0, survivalFun_weibull_four_of_nonneg hx0.le,
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
          show -x ^ 4 * s = -s * x ^ 4 by ring]
        have hs_ne : s ≠ 0 := hs.ne'
        have ht_ne : t ≠ 0 := ht.ne'
        have hcoef : (4 * s * t ^ 2)⁻¹ * (4 * s * x ^ 3 * Real.exp (-s * x ^ 4)) =
            (x ^ 3 / t ^ 2) * Real.exp (-s * x ^ 4) := by
          field_simp [hs_ne, ht_ne]
        rw [hcoef]
        have hx_le : x ≤ x ^ 3 / t ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos ht)]
          have hsq : t ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx.le
          calc
            x * t ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hsq hx0.le
            _ = x ^ 3 := by ring
        exact mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
      have hint_val : ∫ x in Set.Ioi t,
          (4 * s * t ^ 2)⁻¹ * TauCeti.Probability.weibullPDFReal 4 lam x =
          (4 * s * t ^ 2)⁻¹ * (survivalFun μ t) ^ s := by
        rw [integral_const_mul, TauCeti.Probability.integral_weibullPDFReal_Ioi
            (by norm_num) hlam ht,
          survivalFun_weibull_four_of_nonneg ht.le, Real.rpow_def_of_pos (Real.exp_pos _),
          Real.log_exp, Real.div_rpow ht.le hlam.le]
        simp only [Real.rpow_ofNat]
        rw [hlam4]
        congr 2
        have hs_ne : s ≠ 0 := hs.ne'
        field_simp [hs_ne]
      exact hmono.trans_eq hint_val
    have hdw_le : dwcregf μ s t ≤ (4 * s * t ^ 2)⁻¹ := by
      rw [dwcregf_eq_div_rpow μ hs,
        div_le_iff₀ (Real.rpow_pos_of_pos (survivalFun_weibull_four_pos t) s)]
      exact htail_le
    have hhaz : TauCeti.Probability.weibullPDFReal 4 1 t / survivalFun μ t = 4 * t ^ 3 := by
      rw [TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) one_pos ht,
        survivalFun_weibull_four_of_nonneg ht.le, div_one, div_one,
        show (4 : ℝ) - 1 = (3 : ℝ) by norm_num]
      simp only [Real.rpow_ofNat]
      exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)
    rw [hhaz]
    have hnonneg : 0 ≤ s * (4 * t ^ 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdw_le hnonneg
    have hs_ne : s ≠ 0 := hs.ne'
    have ht_ne : t ≠ 0 := ht.ne'
    have hsim : s * (4 * t ^ 3) * (4 * s * t ^ 2)⁻¹ = t := by
      field_simp [hs_ne, ht_ne]
    linarith

/-- `TauCeti.Probability.weibullMeasure 4 1` is not a Rayleigh law. -/
theorem weibull_four_ne_rayleighMeasure :
    ∀ σ > 0, TauCeti.Probability.weibullMeasure 4 1 ≠ rayleighMeasure σ := by
  intro σ hσ heq
  have h1 : survivalFun (TauCeti.Probability.weibullMeasure 4 1) 1 =
      survivalFun (rayleighMeasure σ) 1 := by rw [heq]
  have h2 : survivalFun (TauCeti.Probability.weibullMeasure 4 1) 2 =
      survivalFun (rayleighMeasure σ) 2 := by rw [heq]
  rw [survivalFun_weibull_four_of_nonneg zero_le_one,
    survivalFun_rayleighMeasure_of_nonneg hσ zero_le_one] at h1
  rw [survivalFun_weibull_four_of_nonneg (by norm_num),
    survivalFun_rayleighMeasure_of_nonneg hσ (by norm_num)] at h2
  have he1 := Real.exp_injective h1
  have he2 := Real.exp_injective h2
  have h1' : (2 * σ ^ 2)⁻¹ = 1 := by
    have : -(1 : ℝ) ^ 4 = -(1 : ℝ) ^ 2 / (2 * σ ^ 2) := he1
    linarith [show -(1 : ℝ) ^ 4 = -1 by norm_num,
      show -(1 : ℝ) ^ 2 / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ by ring]
  have h2' : 16 = 4 * (2 * σ ^ 2)⁻¹ := by
    have : -(2 : ℝ) ^ 4 = -(2 : ℝ) ^ 2 / (2 * σ ^ 2) := he2
    linarith [show -(2 : ℝ) ^ 4 = -16 by norm_num,
      show -(2 : ℝ) ^ 2 / (2 * σ ^ 2) = -(4 * (2 * σ ^ 2)⁻¹) by ring]
  linarith

/-- Strict positivity of `deltaDeparture` at `weibullMeasure 4 1` for every `0 < s`. -/
theorem deltaDeparture_weibull_four_pos {s : ℝ} (hs : 0 < s) :
    0 < deltaDeparture (TauCeti.Probability.weibullMeasure 4 1) s := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 4 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  let _ : NullSingletonClass (TauCeti.Probability.weibullMeasure 4 1) := by
    rw [TauCeti.Probability.weibullMeasure_def]
    infer_instance
  have h0 : TauCeti.Probability.weibullMeasure 4 1 (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (TauCeti.Probability.weibullMeasure_Iic_zero 4 1)
  exact deltaDeparture_pos_of_antitoneOn_dwcregf h0 hs
    (integrableOn_mul_survivalFun_rpow_weibull_four hs)
    ((antitoneOn_dwcregf_weibull_four hs).mono fun _ h ↦ h.1)
    (by push Not; exact weibull_four_ne_rayleighMeasure)

end Witness

end Papers.arxiv_2402_06571
