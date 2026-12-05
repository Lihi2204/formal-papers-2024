module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2410_20093.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.HausdorffYoung

/-!
# Hilbert-Multiplier Fourier Bridge for Weakly Singular Rapidly Decaying Profiles

Theory under standard Lean axioms for Section 1 (`\label{hilbert-check}`) of
Maxim N. Demchenko, *Existence of a solution to the scattering problem for the ultrahyperbolic
equation*, `arXiv:2410.20093v1`, establishing the principal-value Hilbert transform and integer
Hilbert iterates on `fourierLine W` via the uniform Dirichlet bound and improper Dirichlet
integral, Hausdorff--Young `L^q` regularity, and distributional inverse Fourier characterization.

## Main declarations

* `Papers.«arxiv-2410.20093».integrable_pow_mul_of_rpow_decay`,
  `contDiff_fourierLine_of_rpow_decay`, `memLp_of_rpow_decay`, `memLp_fourierLine_of_rpow_decay`
* `Papers.«arxiv-2410.20093».hilbertTransformPV_fourierLine`,
  `hilbertTransformIter_fourierLine`, `isRegularInvFourier_hilbertTransformPV_fourierLine`,
  `invFourierLine_hilbertTransformPV_fourierLine_ae_eq`, `invFourierLine_hilbertTransformPV_ae_eq`

## Source correspondence

Section 1 (`\label{hilbert-check}`) of `main.tex`
(`arXiv:2410.20093v1`):
* `hilbertTransformPV_fourierLine`, `hilbertTransformIter_fourierLine`,
  `isRegularInvFourier_hilbertTransformPV_fourierLine`,
  `invFourierLine_hilbertTransformPV_fourierLine_ae_eq`, `invFourierLine_hilbertTransformPV_ae_eq`.

## Formalization notes

None in Section 1.
-/

public section

open Asymptotics Filter InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Set Topology
open scoped FourierTransform NNReal Real RealInnerProductSpace SchwartzMap

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "ℝ≥0∞" => ENNReal
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

/-! ### Radial Power Integrability and Dirichlet Integral Helpers -/

private lemma integrableOn_rpow_mul_one_add_rpow_Ioi {a : ℝ} {ℓ : ℕ}
    (ha : -1 < a) (hℓ : a + 1 < (ℓ : ℝ)) :
    IntegrableOn (fun r : ℝ ↦ r ^ a * (1 + r) ^ (-(ℓ : ℝ))) (Set.Ioi 0) volume := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ a * (1 + r) ^ (-(ℓ : ℝ))) (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    refine ((Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')).mul ?_).continuousWithinAt
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).comp_of_eq
      (continuousAt_const.add continuousAt_id) rfl
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  refine ⟨?_, ?_⟩
  · refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ha).mono'
      ((hcont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r ⟨hr0, _⟩
    have h1 : (1 + r) ^ (-(ℓ : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r)
        (by linarith [Nat.cast_nonneg (α := ℝ) ℓ] : -(ℓ : ℝ) ≤ 0)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr0.le _) h1
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : a - (ℓ : ℝ) < -1) zero_lt_one).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have h1 : (1 + r) ^ (-(ℓ : ℝ)) ≤ r ^ (-(ℓ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (by linarith) _)), sub_eq_add_neg, Real.rpow_add hr0]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)

private lemma ae_ne_zero_volume : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  have h : {r : ℝ | ¬r ≠ 0} = ({0} : Set ℝ) := by ext r; simp
  rw [h]
  exact Real.volume_singleton

private lemma integrable_abs_rpow_mul_one_add_abs_rpow {a : ℝ} {ℓ : ℕ}
    (ha : -1 < a) (hℓ : a + 1 < (ℓ : ℝ)) :
    Integrable (fun r : ℝ ↦ |r| ^ a * (1 + |r|) ^ (-(ℓ : ℝ))) volume := by
  let F : ℝ → ℝ := fun r ↦ |r| ^ a * (1 + |r|) ^ (-(ℓ : ℝ))
  have hpos : IntegrableOn F (Set.Ioi 0) volume := by
    refine (integrableOn_rpow_mul_one_add_rpow_Ioi ha hℓ).congr_fun (fun r (hr : 0 < r) ↦ ?_)
      measurableSet_Ioi
    simp [F, abs_of_pos hr]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Iic_iff_integrableOn_Iio]
  refine ⟨?_, hpos⟩
  rw [← integrable_indicator_iff measurableSet_Iio]
  have hind := (integrable_indicator_iff measurableSet_Ioi).mpr hpos
  refine hind.comp_neg.congr (.of_forall fun r ↦ ?_)
  dsimp only [F]
  by_cases hr : r < 0
  · rw [indicator_of_mem (neg_pos.mpr hr), indicator_of_mem hr, abs_neg]
  · rw [indicator_of_notMem (by simp [not_lt.mp hr]), indicator_of_notMem hr]

private lemma measurable_real_sign : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r; rfl
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma abs_intervalIntegral_sinc_le_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |∫ u in a..b, Real.sinc u| ≤ 3 := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -Real.cos x / x)
        (Real.sinc u + Real.cos u / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := (ha0.trans_le hu.1).ne'
    rw [Real.sinc_of_ne_zero hu0]
    have hnum : HasDerivAt (fun x : ℝ ↦ -Real.cos x) (Real.sin u) u :=
      (Real.hasDerivAt_cos u).fun_neg.congr_deriv (by ring)
    refine (hnum.fun_div (hasDerivAt_id u) hu0).congr_deriv ?_
    dsimp only [id]
    field_simp [hu0]; ring
  have hcos_cont : ContinuousOn (fun u : ℝ ↦ Real.cos u / u ^ 2) (Set.Icc a b) :=
    Real.continuous_cos.continuousOn.div (continuous_pow 2).continuousOn
      fun u hu ↦ pow_ne_zero 2 (ha0.trans_le hu.1).ne'
  have hint_cos : IntervalIntegrable (fun u : ℝ ↦ Real.cos u / u ^ 2) volume a b :=
    hcos_cont.intervalIntegrable_of_Icc hab
  have hint_sinc : IntervalIntegrable Real.sinc volume a b :=
    Real.continuous_sinc.intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_sinc.add hint_cos)
  rw [intervalIntegral.integral_add hint_sinc hint_cos] at hftc
  have hId : ∫ u in a..b, Real.sinc u =
      (-Real.cos b / b) - (-Real.cos a / a) - ∫ u in a..b, Real.cos u / u ^ 2 := by linarith
  have hinv_cont : ContinuousOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Icc a b) :=
    (continuousOn_id.pow 2).inv₀ fun u hu ↦ pow_ne_zero 2 (ha0.trans_le hu.1).ne'
  have hinv_int : IntervalIntegrable (fun u : ℝ ↦ (u ^ 2)⁻¹) volume a b :=
    hinv_cont.intervalIntegrable_of_Icc hab
  have hinv_ftc : ∫ u in a..b, (u ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
    have hd : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((u ^ 2)⁻¹) u := by
      intro u hu; rw [Set.uIcc_of_le hab] at hu
      exact ((hasDerivAt_inv (ha0.trans_le hu.1).ne').fun_neg).congr_deriv (by ring)
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hinv_int]
  have hrem : |∫ u in a..b, Real.cos u / u ^ 2| ≤ 1 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hab
      (f := fun u : ℝ ↦ Real.cos u / u ^ 2)
      (g := fun u : ℝ ↦ (u ^ 2)⁻¹)
      (Filter.Eventually.of_forall fun u hu ↦ by
        have hu0 : 0 < u := LT.lt.trans ha0 hu.1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < u ^ 2), div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one u))
      hinv_int
    rw [Real.norm_eq_abs, hinv_ftc] at hle
    have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    have hb_nonneg : 0 ≤ b⁻¹ := inv_nonneg.mpr (ha0.le.trans hab)
    linarith
  have hca : |-Real.cos a / a| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos ha0]
    exact (div_le_one ha0).mpr ((Real.abs_cos_le_one a).trans ha)
  have hcb : |-Real.cos b / b| ≤ 1 := by
    have hb0 : 0 < b := ha0.trans_le hab
    rw [abs_div, abs_neg, abs_of_pos hb0]
    exact (div_le_one hb0).mpr ((Real.abs_cos_le_one b).trans (ha.trans hab))
  rw [hId]
  linarith [abs_sub (-Real.cos b / b - -Real.cos a / a) (∫ u in a..b, Real.cos u / u ^ 2),
    abs_sub (-Real.cos b / b) (-Real.cos a / a)]

/-- Uniform bound `|∫_a^b \mathrm{sinc}(u) du| ≤ 4` for all `0 ≤ a ≤ b`. -/
theorem abs_intervalIntegral_sinc_le_four {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ u in a..b, Real.sinc u| ≤ 4 := by
  by_cases hb1 : b ≤ 1
  · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := a) (b := b)
      (f := Real.sinc) fun u _ ↦ Real.abs_sinc_le_one u
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    linarith
  · push Not at hb1
    by_cases ha1 : 1 ≤ a
    · linarith [abs_intervalIntegral_sinc_le_of_one_le ha1 hab]
    · push Not at ha1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable a 1)
        (Real.continuous_sinc.intervalIntegrable 1 b)]
      have h1 : |∫ u in a..1, Real.sinc u| ≤ 1 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := a) (b := 1)
          (f := Real.sinc) fun u _ ↦ Real.abs_sinc_le_one u
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - a)] at hle
        linarith
      have h2 := abs_intervalIntegral_sinc_le_of_one_le le_rfl hb1.le
      linarith [abs_add_le (∫ u in a..1, Real.sinc u) (∫ u in 1..b, Real.sinc u)]

/-- Uniform bound `|∫_a^b \sin(u) / u du| ≤ 4` for all `0 ≤ a ≤ b`. -/
theorem abs_intervalIntegral_sin_div_le_four {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |∫ u in a..b, Real.sin u / u| ≤ 4 := by
  have heq : ∫ u in a..b, Real.sin u / u = ∫ u in a..b, Real.sinc u := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_ne_zero_volume] with u hu _
    exact (Real.sinc_of_ne_zero hu).symm
  rw [heq]
  exact abs_intervalIntegral_sinc_le_four ha hab

private lemma intervalIntegral_exp_neg_mul_sin (s R : ℝ) :
    ∫ u in (0 : ℝ)..R, Real.exp (-s * u) * Real.sin u =
      (1 + s ^ 2)⁻¹ - Real.exp (-R * s) * (s * Real.sin R + Real.cos R) / (1 + s ^ 2) := by
  have hs2 : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  let Φ : ℝ → ℝ := fun u ↦ (-Real.exp (-s * u)) * (s * Real.sin u + Real.cos u) / (1 + s ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt Φ (Real.exp (-s * u) * Real.sin u) u := by
    intro u _
    have hd1 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-s * x)) (s * Real.exp (-s * u)) u :=
      ((((hasDerivAt_id u).const_mul (-s)).exp).fun_neg).congr_deriv (by simp; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ s * Real.sin x + Real.cos x)
        (s * Real.cos u - Real.sin u) u := by
      simpa [sub_eq_add_neg] using
        ((Real.hasDerivAt_sin u).const_mul s).fun_add (Real.hasDerivAt_cos u)
    refine ((hd1.fun_mul hd2).div_const (1 + s ^ 2)).congr_deriv ?_
    field_simp [hs2]; ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-s * u) * Real.sin u) volume 0 R :=
    (Continuous.intervalIntegrable (by fun_prop) 0 R)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Φ, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, neg_one_mul]
  rw [show -s * R = -R * s by ring]
  field_simp [hs2]; ring

/-- Improper Dirichlet integral `lim_{R → +∞} ∫_0^R \mathrm{sinc}(u) du = π / 2`. -/
theorem tendsto_intervalIntegral_sinc_atTop :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.sinc u) Filter.atTop (𝓝 (Real.pi / 2)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_
    (show Tendsto (fun R : ℝ ↦ 2 * R⁻¹) Filter.atTop (𝓝 0) by
      simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R)
  let μu : Measure ℝ := volume.restrict (Set.Ioo 0 R)
  let μs : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℝ → ℝ → ℝ := fun u s ↦ Real.exp (-s * u) * Real.sin u
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μu.prod μs) :=
    (show Continuous (Function.uncurry F) by
      change Continuous (fun us : ℝ × ℝ ↦ Real.exp (-us.2 * us.1) * Real.sin us.1)
      fun_prop).aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (μu.prod μs) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, _⟩
      have hexp : Integrable (fun s : ℝ ↦ Real.exp (-u * s) * Real.sin u) μs :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu0) 0).mul_const (Real.sin u)
      exact hexp.congr (.of_forall fun s ↦ by dsimp [F]; ring_nf)
    · have hfin : IsFiniteMeasure μu := ⟨by simp [μu]⟩
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · exact (AEStronglyMeasurable.integral_prod_right' hF_meas.norm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, _⟩
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hval : ∫ s, ‖Function.uncurry F (u, s)‖ ∂μs = |Real.sinc u| := by
          have hcongr : ∫ s, ‖Function.uncurry F (u, s)‖ ∂μs =
              (∫ s in Set.Ioi (0 : ℝ), Real.exp (-u * s)) * |Real.sin u| := by
            rw [← integral_mul_const]
            refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
            dsimp only [Function.uncurry, F]
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
              show -s * u = -u * s by ring]
          rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr hu0) 0, Real.sinc_of_ne_zero hu0.ne']
          simp [abs_div, abs_of_pos hu0]; ring
        rw [hval]
        exact Real.abs_sinc_le_one u
  have hLHS : ∫ u, (∫ s, F u s ∂μs) ∂μu = ∫ u in (0 : ℝ)..R, Real.sinc u := by
    rw [intervalIntegral.integral_of_le hR.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, _⟩ ↦ ?_
    have hcongr : (∫ s, F u s ∂μs) =
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-u * s)) * Real.sin u := by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        dsimp only [F]; rw [show -s * u = -u * s by ring]
    rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr hu0) 0, Real.sinc_of_ne_zero hu0.ne']
    simp; ring
  let rem : ℝ → ℝ := fun s ↦ Real.exp (-R * s) * (s * Real.sin R + Real.cos R) / (1 + s ^ 2)
  have hrem_le : ∀ s : ℝ, 0 < s → |rem s| ≤ 2 * Real.exp (-R * s) := by
    intro s hs0
    dsimp only [rem]
    have hs2 : 0 < 1 + s ^ 2 := by positivity
    have hnum : |s * Real.sin R + Real.cos R| ≤ 2 * (1 + s ^ 2) := by
      have h1 : |s * Real.sin R + Real.cos R| ≤ s + 1 := by
        calc |s * Real.sin R + Real.cos R|
            ≤ |s * Real.sin R| + |Real.cos R| := abs_add_le _ _
          _ = s * |Real.sin R| + |Real.cos R| := by rw [abs_mul, abs_of_pos hs0]
          _ ≤ s * 1 + 1 := by
              gcongr
              · exact Real.abs_sin_le_one R
              · exact Real.abs_cos_le_one R
          _ = s + 1 := by ring
      nlinarith [sq_nonneg (s - 1)]
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hs2]
    refine (div_le_iff₀ hs2).mpr ?_
    calc Real.exp (-R * s) * |s * Real.sin R + Real.cos R|
        ≤ Real.exp (-R * s) * (2 * (1 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le
      _ = 2 * Real.exp (-R * s) * (1 + s ^ 2) := by ring
  have hrem_int : IntegrableOn rem (Set.Ioi 0) volume := by
    have hcont : Continuous rem := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun s ↦ by positivity
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR) 0).const_mul 2).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa [Real.norm_eq_abs] using hrem_le s hs
  have hRHS : ∫ s, (∫ u, F u s ∂μu) ∂μs = Real.pi / 2 - ∫ s in Set.Ioi (0 : ℝ), rem s := by
    have hstep : ∫ s, (∫ u, F u s ∂μu) ∂μs =
        ∫ s in Set.Ioi (0 : ℝ), ((1 + s ^ 2)⁻¹ - rem s) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      change ∫ u in Set.Ioo 0 R, Real.exp (-s * u) * Real.sin u = _
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
      exact intervalIntegral_exp_neg_mul_sin s R
    rw [hstep, integral_sub integrable_inv_one_add_sq.integrableOn hrem_int,
      integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  have hswap := integral_integral_swap hF_int
  rw [hLHS, hRHS] at hswap
  have hdiff : (∫ u in (0 : ℝ)..R, Real.sinc u) - Real.pi / 2 =
      -∫ s in Set.Ioi (0 : ℝ), rem s := by linarith
  rw [hdiff, norm_neg, Real.norm_eq_abs]
  calc |∫ s in Set.Ioi (0 : ℝ), rem s|
      ≤ ∫ s in Set.Ioi (0 : ℝ), |rem s| := abs_integral_le_integral_abs
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), 2 * Real.exp (-R * s) := by
        refine setIntegral_mono_on hrem_int.abs
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR) 0).const_mul 2) measurableSet_Ioi
          fun s hs ↦ hrem_le s hs
    _ = 2 * R⁻¹ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hR) 0]
        simp

/-- Improper Dirichlet integral `lim_{R → +∞} ∫_0^R \sin(u) / u du = π / 2`. -/
theorem tendsto_intervalIntegral_sin_div_atTop :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.sin u / u) Filter.atTop (𝓝 (Real.pi / 2)) := by
  refine tendsto_intervalIntegral_sinc_atTop.congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_ne_zero_volume] with u hu _
  exact Real.sinc_of_ne_zero hu

/-! ### Principal-Value Hilbert Transform and Fourier Multiplier Bridge -/

/-- Polynomial-moment `L¹` integrability of rapidly decaying weakly singular profiles `W`. -/
theorem integrable_pow_mul_of_rpow_decay {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {W : ℝ → ℂ} (hW_meas : AEStronglyMeasurable W volume)
    (hW : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)))
    (k : ℕ) : Integrable (fun r : ℝ ↦ ((r : ℂ) ^ k) * W r) volume := by
  obtain ⟨C, hC⟩ := hW (k + 2)
  have hdom : Integrable (fun r : ℝ ↦ max C 0 *
      (|r| ^ ((k : ℝ) - 1 + ε) * (1 + |r|) ^ (-((k + 2 : ℕ) : ℝ)))) volume :=
    (integrable_abs_rpow_mul_one_add_abs_rpow (by linarith) (by push_cast; linarith)).const_mul _
  refine hdom.mono' (((Complex.continuous_ofReal.pow k).aestronglyMeasurable).mul hW_meas) ?_
  filter_upwards [ae_ne_zero_volume] with r (hr : r ≠ 0)
  have hrpos : 0 < |r| := abs_pos.mpr hr
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |r| ^ k * ‖W r‖
      ≤ |r| ^ k * (max C 0 * |r| ^ (-1 + ε) * (1 + |r|) ^ (-((k + 2 : ℕ) : ℝ))) := by
        gcongr
        exact (hC r hr).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hrpos.le _))
          (Real.rpow_nonneg (by positivity) _))
    _ = max C 0 * ((|r| ^ (k : ℝ) * |r| ^ (-1 + ε)) * (1 + |r|) ^ (-((k + 2 : ℕ) : ℝ))) := by
        rw [Real.rpow_natCast]; ring
    _ = max C 0 * (|r| ^ ((k : ℝ) - 1 + ε) * (1 + |r|) ^ (-((k + 2 : ℕ) : ℝ))) := by
        rw [← Real.rpow_add hrpos]; congr 3; ring

/-- Smoothness `C^∞(ℝ)` of `fourierLine W` under rapid decay at infinity and `|r|^{-1 + ε}`
singularity at the origin. -/
theorem contDiff_fourierLine_of_rpow_decay {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {W : ℝ → ℂ} (hW_meas : AEStronglyMeasurable W volume)
    (hW : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ))) :
    ContDiff ℝ ∞ (fourierLine W) := by
  have hFW : ContDiff ℝ ∞ (𝓕 W) :=
    Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun k _ ↦ by
      refine (integrable_pow_mul_of_rpow_decay hε hε2 hW_meas hW k).norm.congr
        (.of_forall fun r ↦ ?_)
      simp [Real.norm_eq_abs]
  rw [funext (fourierLine_eq_fourier W)]
  exact hFW.comp (contDiff_id.div_const (2 * Real.pi))

/-- `L^{p'}` inclusion of `W` for `1 ≤ p' < (1 - ε)⁻¹`. -/
theorem memLp_of_rpow_decay {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {W : ℝ → ℂ} (hW_meas : AEStronglyMeasurable W volume)
    (hW : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)))
    {p' : ℝ≥0∞} (hp1 : 1 ≤ p') (hplt : p' < ENNReal.ofReal (1 / (1 - ε))) :
    MemLp W p' volume := by
  have hp0 : p' ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hptop : p' ≠ ⊤ := (hplt.trans_le le_top).ne
  rw [← integrable_norm_rpow_iff hW_meas hp0 hptop]
  set p : ℝ := p'.toReal
  have hp_ge1 : 1 ≤ p := by simpa [p] using ENNReal.toReal_mono hptop hp1
  have hp_lt : p < 1 / (1 - ε) := by
    have hpos : 0 < 1 / (1 - ε) := div_pos zero_lt_one (by linarith)
    have hlt := (ENNReal.toReal_lt_toReal hptop ENNReal.ofReal_ne_top).mpr hplt
    rwa [ENNReal.toReal_ofReal hpos.le] at hlt
  have hexp : -1 < (-1 + ε) * p := by
    have h1 : p * (1 - ε) < 1 := (lt_div_iff₀ (by linarith : 0 < 1 - ε)).mp hp_lt
    linarith
  obtain ⟨C, hC⟩ := hW 2
  have hdom : Integrable (fun r : ℝ ↦ (max C 0) ^ p *
      (|r| ^ ((-1 + ε) * p) * (1 + |r|) ^ (-((2 : ℕ) : ℝ)))) volume :=
    (integrable_abs_rpow_mul_one_add_abs_rpow hexp
      (by push_cast; nlinarith)).const_mul _
  refine hdom.mono' ((hW_meas.norm.aemeasurable.pow_const p).aestronglyMeasurable) ?_
  filter_upwards [ae_ne_zero_volume] with r (hr : r ≠ 0)
  have hrpos : 0 < |r| := abs_pos.mpr hr
  have hp_nonneg : 0 ≤ p := zero_le_one.trans hp_ge1
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hbase : ‖W r‖ ≤ max C 0 * (|r| ^ (-1 + ε) * (1 + |r|) ^ (-(2 : ℝ))) := by
    calc ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-((2 : ℕ) : ℝ)) := hC r hr
      _ ≤ max C 0 * (|r| ^ (-1 + ε) * (1 + |r|) ^ (-(2 : ℝ))) := by
          push_cast; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  calc ‖W r‖ ^ p
      ≤ (max C 0 * (|r| ^ (-1 + ε) * (1 + |r|) ^ (-(2 : ℝ)))) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hbase hp_nonneg
    _ = (max C 0) ^ p * ((|r| ^ (-1 + ε)) ^ p * ((1 + |r|) ^ (-(2 : ℝ))) ^ p) := by
        rw [Real.mul_rpow hC0 (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hrpos.le _) (Real.rpow_nonneg (by positivity) _)]
    _ = (max C 0) ^ p * (|r| ^ ((-1 + ε) * p) * (1 + |r|) ^ (-(2 : ℝ) * p)) := by
        rw [← Real.rpow_mul hrpos.le, ← Real.rpow_mul (by positivity)]
    _ ≤ (max C 0) ^ p * (|r| ^ ((-1 + ε) * p) * (1 + |r|) ^ (-((2 : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
          (Real.rpow_nonneg hrpos.le _)) (Real.rpow_nonneg hC0 _)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg r])
          (by push_cast; linarith)

/-- Hausdorff--Young `L^q` inclusion of `fourierLine W` for all `1 / ε < q ≤ ∞`. -/
theorem memLp_fourierLine_of_rpow_decay {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {W : ℝ → ℂ} (hW_meas : AEStronglyMeasurable W volume)
    (hW : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)))
    {q : ℝ≥0∞} (hq : ENNReal.ofReal (1 / ε) < q) :
    MemLp (fourierLine W) q volume := by
  have hW_int : Integrable W volume := by
    simpa using integrable_pow_mul_of_rpow_decay hε hε2 hW_meas hW 0
  have hcont : Continuous (fourierLine W) :=
    (contDiff_fourierLine_of_rpow_decay hε hε2 hW_meas hW).continuous
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · refine memLp_top_of_bound hcont.aestronglyMeasurable (∫ r : ℝ, ‖W r‖)
      (.of_forall fun ξ ↦ ?_)
    rw [fourierLine_def]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only
    have hexp : -Complex.I * (r : ℂ) * (ξ : ℂ) = (-(r * ξ) : ℝ) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  · have h1ε_ge2 : 2 ≤ 1 / ε := by
      rw [le_div_iff₀ hε]; linarith
    set qr : ℝ := q.toReal
    have hqr_gt : 1 / ε < qr := by
      have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hqtop).mpr hq
      rwa [ENNReal.toReal_ofReal (by positivity)] at hlt
    have hqr_gt2 : 2 < qr := h1ε_ge2.trans_lt hqr_gt
    have hqr_gt1 : 1 < qr := by linarith
    have hq_eq : ENNReal.ofReal qr = q :=
      ENNReal.ofReal_toReal hqtop
    set pr : ℝ := qr / (qr - 1)
    have hpr_ge1 : 1 ≤ pr := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hpr_le2 : pr ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hpr_lt : pr < 1 / (1 - ε) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      have hεq : 1 < qr * ε := (div_lt_iff₀ hε).mp hqr_gt
      nlinarith
    have hconj_real : Real.HolderConjugate pr qr :=
      (Real.HolderConjugate.conjExponent hqr_gt1).symm
    have hconj_enn : ENNReal.HolderConjugate (ENNReal.ofReal pr) q := by
      rw [← hq_eq]; exact hconj_real.ennrealOfReal
    have hp_conj_eq : (ENNReal.ofReal pr).conjExponent = q :=
      ENNReal.HolderConjugate.conjExponent_eq (h := hconj_enn)
    have h1ε_pos : 0 < 1 / (1 - ε) := div_pos zero_lt_one (by linarith)
    have hW_p : MemLp W (ENNReal.ofReal pr) volume :=
      memLp_of_rpow_decay hε hε2 hW_meas hW
        (by simpa using ENNReal.ofReal_le_ofReal hpr_ge1)
        ((ENNReal.ofReal_lt_ofReal_iff h1ε_pos).mpr hpr_lt)
    have hFW_q : MemLp (𝓕 W) q volume := by
      rw [← hp_conj_eq]
      exact hW_int.memLp_fourier hW_p
        (by simpa using ENNReal.ofReal_le_ofReal hpr_ge1)
        (by simpa using ENNReal.ofReal_le_ofReal hpr_le2)
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0] at hq; exact not_lt_bot hq
    rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable hq0 hqtop]
    have hFW_int : Integrable (fun w : ℝ ↦ ‖𝓕 W w‖ ^ qr) volume :=
      (integrable_norm_rpow_iff hFW_q.aestronglyMeasurable hq0 hqtop).mpr hFW_q
    refine (hFW_int.comp_mul_left' (inv_ne_zero Real.two_pi_pos.ne')).congr
      (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourierLine_eq_fourier, div_eq_inv_mul]

private lemma integrableOn_cauchy_of_memLp {g : ℝ → ℂ} {q : ℝ} (hq : 2 < q)
    (hg : MemLp g (ENNReal.ofReal q) volume) (hg_cont : Continuous g)
    (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun s' : ℝ ↦ g s' / ((p - s' : ℝ) : ℂ)) {s' : ℝ | δ ≤ |p - s'|} volume ∧
      IntegrableOn (fun t : ℝ ↦ g (p - t) / (t : ℂ)) (Set.Ici δ) volume ∧
      IntegrableOn (fun t : ℝ ↦ g (p + t) / (t : ℂ)) (Set.Ici δ) volume := by
  set qr : ℝ := q / (q - 1)
  have hqr1 : 1 < qr := (one_lt_div (by linarith)).mpr (by linarith)
  have hconj : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal qr) :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < q)).ennrealOfReal
  have hk_ici : MemLp ((Set.Ici δ).indicator fun t : ℝ ↦ (t : ℂ)⁻¹)
      (ENNReal.ofReal qr) volume := by
    have hmeas : AEStronglyMeasurable ((Set.Ici δ).indicator fun t : ℝ ↦ (t : ℂ)⁻¹) volume :=
      ((Complex.continuous_ofReal.measurable.inv).indicator measurableSet_Ici).aestronglyMeasurable
    have h0 : ENNReal.ofReal qr ≠ 0 := by positivity
    rw [← integrable_norm_rpow_iff hmeas h0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-qr)) (Set.Ici δ) volume := by
      have hsub : IntegrableOn (fun t : ℝ ↦ t ^ (-qr)) (Set.Ioi δ) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith : -qr < -1) hδ
      exact (integrableOn_Ici_iff_integrableOn_Ioi' (f := fun t : ℝ ↦ t ^ (-qr))
        (b := δ) (μ := volume) (by simp) (by simp)).mpr hsub
    have hind : Integrable ((Set.Ici δ).indicator fun t : ℝ ↦ t ^ (-qr)) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr hrpow
    refine hind.congr (.of_forall fun t ↦ ?_)
    dsimp only
    by_cases ht : t ∈ Set.Ici δ
    · have ht0 : 0 < t := hδ.trans_le ht
      rw [indicator_of_mem ht, indicator_of_mem ht, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, Real.rpow_neg ht0.le, Real.inv_rpow ht0.le]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, norm_zero,
        Real.zero_rpow (by linarith)]
  have hg_sub : MemLp (fun t : ℝ ↦ g (p - t)) (ENNReal.ofReal q) volume := by
    have h0 : ENNReal.ofReal q ≠ 0 := by positivity
    rw [← integrable_norm_rpow_iff (by fun_prop) h0 ENNReal.ofReal_ne_top]
    have hi := (integrable_norm_rpow_iff hg.aestronglyMeasurable h0 ENNReal.ofReal_ne_top).mpr hg
    exact hi.comp_sub_left p
  have hg_add : MemLp (fun t : ℝ ↦ g (p + t)) (ENNReal.ofReal q) volume := by
    have h0 : ENNReal.ofReal q ≠ 0 := by positivity
    rw [← integrable_norm_rpow_iff (by fun_prop) h0 ENNReal.ofReal_ne_top]
    have hi := (integrable_norm_rpow_iff hg.aestronglyMeasurable h0 ENNReal.ofReal_ne_top).mpr hg
    exact hi.comp_add_left p
  have hint_sub : IntegrableOn (fun t : ℝ ↦ g (p - t) / (t : ℂ)) (Set.Ici δ) volume := by
    rw [← integrable_indicator_iff measurableSet_Ici]
    refine (memLp_one_iff_integrable.mp (hg_sub.smul hk_ici)).congr (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ici δ <;> simp [ht, div_eq_mul_inv]
  have hint_add : IntegrableOn (fun t : ℝ ↦ g (p + t) / (t : ℂ)) (Set.Ici δ) volume := by
    rw [← integrable_indicator_iff measurableSet_Ici]
    refine (memLp_one_iff_integrable.mp (hg_add.smul hk_ici)).congr (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ici δ <;> simp [ht, div_eq_mul_inv]
  have hset : {s' : ℝ | δ ≤ |p - s'|} = Set.Iic (p - δ) ∪ Set.Ici (p + δ) := by
    ext s'; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  refine ⟨?_, hint_sub, hint_add⟩
  rw [hset, integrableOn_union]
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_Iic]
    have hi := ((integrable_indicator_iff measurableSet_Ici).mpr hint_sub).comp_sub_left p
    refine hi.congr (.of_forall fun s' ↦ ?_)
    dsimp only
    have hmem : p - s' ∈ Set.Ici δ ↔ s' ∈ Set.Iic (p - δ) := by
      simp only [mem_Ici, mem_Iic]; constructor <;> intro <;> linarith
    by_cases hs : s' ∈ Set.Iic (p - δ)
    · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs, sub_sub_cancel]
    · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs]
  · rw [← integrable_indicator_iff measurableSet_Ici]
    have hi := (((integrable_indicator_iff measurableSet_Ici).mpr hint_add).neg).comp_sub_right p
    refine hi.congr (.of_forall fun s' ↦ ?_)
    dsimp only [Pi.neg_apply]
    have hmem : s' - p ∈ Set.Ici δ ↔ s' ∈ Set.Ici (p + δ) := by
      simp only [mem_Ici]; constructor <;> intro <;> linarith
    by_cases hs : s' ∈ Set.Ici (p + δ)
    · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs]
      have hps : ((p - s' : ℝ) : ℂ) = -((s' - p : ℝ) : ℂ) := by push_cast; ring
      rw [add_sub_cancel, hps, div_neg]
    · rw [indicator_of_notMem (mt hmem.mp hs), indicator_of_notMem hs, neg_zero]

private lemma setIntegral_cauchy_eq_folded_Ioi {g : ℝ → ℂ} {q : ℝ} (hq : 2 < q)
    (hg : MemLp g (ENNReal.ofReal q) volume) (hg_cont : Continuous g)
    (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ s' in {s' : ℝ | δ ≤ |p - s'|}, g s' / ((p - s' : ℝ) : ℂ)) =
      ∫ t in Set.Ioi δ, (g (p - t) - g (p + t)) / (t : ℂ) := by
  obtain ⟨hint_set, hint_sub, hint_add⟩ := integrableOn_cauchy_of_memLp hq hg hg_cont p hδ
  have hset : {s' : ℝ | δ ≤ |p - s'|} = Set.Iic (p - δ) ∪ Set.Ici (p + δ) := by
    ext s'; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hdisj : Disjoint (Set.Iic (p - δ)) (Set.Ici (p + δ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]
  rw [hset, setIntegral_union hdisj measurableSet_Ici
    (hint_set.mono (fun _ hx ↦ hset ▸ Or.inl hx) le_rfl)
    (hint_set.mono (fun _ hx ↦ hset ▸ Or.inr hx) le_rfl)]
  have hL : (∫ s' in Set.Iic (p - δ), g s' / ((p - s' : ℝ) : ℂ)) =
      ∫ t in Set.Ici δ, g (p - t) / (t : ℂ) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ p]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : p - t ∈ Set.Iic (p - δ) ↔ t ∈ Set.Ici δ := by
      simp only [mem_Iic, mem_Ici]; constructor <;> intro <;> linarith
    dsimp only; by_cases ht : t ∈ Set.Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_sub_cancel]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hR : (∫ s' in Set.Ici (p + δ), g s' / ((p - s' : ℝ) : ℂ)) =
      -∫ t in Set.Ici δ, g (p + t) / (t : ℂ) := by
    rw [← integral_neg, ← integral_indicator measurableSet_Ici,
      ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_add_left_eq_self (μ := volume) _ p]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : p + t ∈ Set.Ici (p + δ) ↔ t ∈ Set.Ici δ := by
      simp only [mem_Ici]; constructor <;> intro <;> linarith
    dsimp only; by_cases ht : t ∈ Set.Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_add_cancel_left,
        Complex.ofReal_neg, div_neg]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  rw [hL, hR, ← sub_eq_add_neg, ← integral_sub hint_sub hint_add,
    ← setIntegral_congr_set Ioi_ae_eq_Ici]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

private lemma intervalIntegral_fourierLine_folded_eq {W : ℝ → ℂ} (hW : Integrable W volume)
    (p : ℝ) {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∫ t in δ..R, (fourierLine W (p - t) - fourierLine W (p + t)) / (t : ℂ) =
      ∫ r : ℝ, Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r *
        (2 * Complex.I * ((Real.sign r * ∫ u in (|r| * δ)..(|r| * R), Real.sinc u : ℝ) : ℂ)) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc δ R)
  let H : ℝ → ℝ → ℂ := fun r t ↦
    Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r *
      (2 * Complex.I * ((r * Real.sinc (r * t) : ℝ) : ℂ))
  have hfin : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have hH_int : Integrable (Function.uncurry H) (volume.prod μt) := by
    have hdom : Integrable (fun rt : ℝ × ℝ ↦ ‖W rt.1‖ * (2 * δ⁻¹)) (volume.prod μt) :=
      hW.norm.mul_prod (integrable_const (2 * δ⁻¹ : ℝ) (μ := μt))
    have hc1 : Continuous (fun rt : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (rt.1 : ℂ) * (p : ℂ))) := by fun_prop
    have hc2 : Continuous (fun rt : ℝ × ℝ ↦
        (2 * Complex.I * ((rt.1 * Real.sinc (rt.1 * rt.2) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.mul (Real.continuous_sinc.comp (continuous_fst.mul continuous_snd))))
    have hH_meas : AEStronglyMeasurable (Function.uncurry H) (volume.prod μt) :=
      (hc1.aestronglyMeasurable.mul hW.1.comp_fst).mul hc2.aestronglyMeasurable
    have h_ae : ∀ᵐ rt : ℝ × ℝ ∂(volume.prod μt), rt.2 ∈ Set.Ioc δ R := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
      exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc
    refine hdom.mono' hH_meas ?_
    filter_upwards [h_ae] with ⟨r, t⟩ ⟨htδ, _⟩
    dsimp only [Function.uncurry, H]
    have hexp : -Complex.I * (r : ℂ) * (p : ℂ) = (-(r * p) : ℝ) * Complex.I := by
      push_cast; ring
    have ht0 : 0 < t := hδ.trans htδ
    have hsinc_le : |r * Real.sinc (r * t)| ≤ δ⁻¹ := by
      rcases eq_or_ne r 0 with rfl | hr
      · simp [hδ.le]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hr ht0.ne'),
          show r * (Real.sin (r * t) / (r * t)) = Real.sin (r * t) / t by field_simp [hr],
          abs_div, abs_of_pos ht0]
        exact ((div_le_div_iff_of_pos_right ht0).mpr (Real.abs_sin_le_one _)).trans
          (by simpa using inv_anti₀ hδ htδ.le)
    rw [norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsinc_le zero_le_two)
      (norm_nonneg _)
  have hLHS : ∫ t, (∫ r : ℝ, H r t) ∂μt =
      ∫ t in δ..R, (fourierLine W (p - t) - fourierLine W (p + t)) / (t : ℂ) := by
    rw [intervalIntegral.integral_of_le hδR]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ⟨htδ, _⟩ ↦ ?_
    have ht0 : 0 < t := hδ.trans htδ
    have hsub : fourierLine W (p - t) - fourierLine W (p + t) =
        ∫ r : ℝ, (Complex.exp (-Complex.I * (r : ℂ) * ((p - t : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * (r : ℂ) * ((p + t : ℝ) : ℂ))) * W r := by
      rw [fourierLine_def, fourierLine_def,
        ← integral_sub
          (by
            refine hW.norm.mono' ?_ (.of_forall fun r ↦ ?_)
            · exact (by fun_prop : Continuous _).aestronglyMeasurable.mul hW.1
            · have he : -Complex.I * (r : ℂ) * ((p - t : ℝ) : ℂ) =
                  (-(r * (p - t)) : ℝ) * Complex.I := by push_cast; ring
              rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul])
          (by
            refine hW.norm.mono' ?_ (.of_forall fun r ↦ ?_)
            · exact (by fun_prop : Continuous _).aestronglyMeasurable.mul hW.1
            · have he : -Complex.I * (r : ℂ) * ((p + t : ℝ) : ℂ) =
                  (-(r * (p + t)) : ℝ) * Complex.I := by push_cast; ring
              rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul])]
      exact integral_congr_ae (.of_forall fun r ↦ by dsimp only; ring)
    rw [hsub, ← integral_div]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only [H]
    have htrig : Complex.exp (-Complex.I * (r : ℂ) * ((p - t : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * (r : ℂ) * ((p + t : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) *
          (2 * Complex.I * (Real.sin (r * t) : ℂ)) := by
      have h1 : -Complex.I * (r : ℂ) * ((p - t : ℝ) : ℂ) =
          (-Complex.I * (r : ℂ) * (p : ℂ)) + (((r * t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      have h2 : -Complex.I * (r : ℂ) * ((p + t : ℝ) : ℂ) =
          (-Complex.I * (r : ℂ) * (p : ℂ)) + (-(((r * t : ℝ) : ℂ) * Complex.I)) := by
        push_cast; ring
      have hinv_exp : Complex.exp (-(((r * t : ℝ) : ℂ) * Complex.I)) =
          Complex.cos ↑(r * t) - Complex.sin ↑(r * t) * Complex.I := by
        rw [show -(((r * t : ℝ) : ℂ) * Complex.I) = ((-(r * t : ℝ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub, hinv_exp, Complex.exp_mul_I,
        ← Complex.ofReal_sin]
      ring
    have hsinc : ((r * Real.sinc (r * t) : ℝ) : ℂ) = (Real.sin (r * t) : ℂ) / (t : ℂ) := by
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hr ht0.ne'),
          show r * (Real.sin (r * t) / (r * t)) = Real.sin (r * t) / t by field_simp [hr],
          Complex.ofReal_div]
    rw [hsinc, htrig]
    field_simp [Complex.ofReal_ne_zero.mpr ht0.ne']
  rw [← hLHS, ← integral_integral_swap hH_int]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only [H]
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal]
  congr 3
  change (∫ t in Set.Ioc δ R, r * Real.sinc (r * t)) =
    Real.sign r * ∫ u in (|r| * δ)..(|r| * R), Real.sinc u
  rw [← intervalIntegral.integral_of_le hδR]
  rcases lt_trichotomy r 0 with hrneg | rfl | hrpos
  · have habs : |r| = -r := abs_of_neg hrneg
    have hsign : Real.sign r = -1 := Real.sign_of_neg hrneg
    have heven : (fun t : ℝ ↦ r * Real.sinc (r * t)) =
        fun t : ℝ ↦ -((-r) * Real.sinc ((-r) * t)) := by
      funext t; rw [neg_mul, ← Real.sinc_neg, neg_neg, neg_mul]
    rw [heven, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left _ (neg_pos.mpr hrneg).ne', smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (neg_pos.mpr hrneg).ne', one_mul, habs, hsign, neg_one_mul]
  · simp
  · have habs : |r| = r := abs_of_pos hrpos
    have hsign : Real.sign r = 1 := Real.sign_of_pos hrpos
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left _ hrpos.ne', smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul, habs, hsign, one_mul]

/-- Truncated Cauchy principal-value convergence for `fourierLine W`. -/
theorem tendsto_hilbertTransformPV_fourierLine {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {W : ℝ → ℂ} (hW_meas : AEStronglyMeasurable W volume)
    (hW : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)))
    (p : ℝ) :
    Tendsto
      (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ s' in {s' : ℝ | δ ≤ |p - s'|}, fourierLine W s' / ((p - s' : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (fourierLine (fun r : ℝ ↦ Complex.I * (Real.sign r : ℂ) * W r) p)) := by
  let g : ℝ → ℂ := fourierLine W
  have hW_int : Integrable W volume := by
    simpa using integrable_pow_mul_of_rpow_decay hε hε2 hW_meas hW 0
  have hg_cont : Continuous g :=
    (contDiff_fourierLine_of_rpow_decay hε hε2 hW_meas hW).continuous
  have hq_gt2 : 2 < 2 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hq_gt : ENNReal.ofReal (1 / ε) < ENNReal.ofReal (2 / ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by rw [div_lt_div_iff_of_pos_right hε]; norm_num)
  have hg_lp : MemLp g (ENNReal.ofReal (2 / ε)) volume :=
    memLp_fourierLine_of_rpow_decay hε hε2 hW_meas hW hq_gt
  have htrunc_eq : ∀ {δ : ℝ}, 0 < δ →
      (∫ s' in {s' : ℝ | δ ≤ |p - s'|}, g s' / ((p - s' : ℝ) : ℂ)) =
        ∫ r : ℝ, Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r *
          (2 * Complex.I * ((Real.sign r *
            (Real.pi / 2 - ∫ u in (0 : ℝ)..(|r| * δ), Real.sinc u) : ℝ) : ℂ)) := by
    intro δ hδ
    obtain ⟨_, hint_sub, hint_add⟩ := integrableOn_cauchy_of_memLp hq_gt2 hg_lp hg_cont p hδ
    have hfold_int : IntegrableOn (fun t : ℝ ↦ (g (p - t) - g (p + t)) / (t : ℂ))
        (Set.Ioi δ) volume :=
      ((hint_sub.sub hint_add).mono_set Ioi_subset_Ici_self).congr_fun
        (fun t _ ↦ (sub_div (g (p - t)) (g (p + t)) (t : ℂ)).symm) measurableSet_Ioi
    have hL_lim : Tendsto (fun R : ℝ ↦ ∫ t in δ..R, (g (p - t) - g (p + t)) / (t : ℂ))
        Filter.atTop (𝓝 (∫ s' in {s' : ℝ | δ ≤ |p - s'|}, g s' / ((p - s' : ℝ) : ℂ))) := by
      rw [setIntegral_cauchy_eq_folded_Ioi hq_gt2 hg_lp hg_cont p hδ]
      exact intervalIntegral_tendsto_integral_Ioi δ hfold_int tendsto_id
    let G_R : ℝ → ℝ → ℂ := fun R r ↦
      Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r *
        (2 * Complex.I * ((Real.sign r *
          ∫ u in (|r| * δ)..(|r| * max δ R), Real.sinc u : ℝ) : ℂ))
    have hR_lim : Tendsto (fun R : ℝ ↦ ∫ r : ℝ, G_R R r) Filter.atTop
        (𝓝 (∫ r : ℝ, Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r *
          (2 * Complex.I * ((Real.sign r *
            (Real.pi / 2 - ∫ u in (0 : ℝ)..(|r| * δ), Real.sinc u) : ℝ) : ℂ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ 8 * ‖W r‖) ?_ ?_
        (hW_int.norm.const_mul 8) ?_
      · refine Filter.Eventually.of_forall fun R ↦ ?_
        have hc_int : Continuous (fun r : ℝ ↦ ∫ u in (|r| * δ)..(|r| * max δ R), Real.sinc u) := by
          have hc0 : Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, Real.sinc u) :=
            intervalIntegral.continuous_primitive
              (fun _ _ ↦ Real.continuous_sinc.intervalIntegrable _ _ (μ := volume)) 0
          have heq : (fun r : ℝ ↦ ∫ u in (|r| * δ)..(|r| * max δ R), Real.sinc u) =
              fun r ↦ (∫ u in (0 : ℝ)..(|r| * max δ R), Real.sinc u) -
                (∫ u in (0 : ℝ)..(|r| * δ), Real.sinc u) := by
            funext r
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (Real.continuous_sinc.intervalIntegrable 0 (|r| * δ) (μ := volume))
              (Real.continuous_sinc.intervalIntegrable (|r| * δ) (|r| * max δ R) (μ := volume))
            linarith
          rw [heq]
          exact (hc0.comp (continuous_abs.mul continuous_const)).sub
            (hc0.comp (continuous_abs.mul continuous_const))
        exact (((by fun_prop : Continuous _).aestronglyMeasurable.mul hW_meas).mul
          (AEStronglyMeasurable.const_mul
            (Complex.continuous_ofReal.measurable.comp
              (measurable_real_sign.mul hc_int.measurable)).aestronglyMeasurable _))
      · refine Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun r ↦ ?_
        dsimp only [G_R]
        have hexp : -Complex.I * (r : ℂ) * (p : ℂ) = (-(r * p) : ℝ) * Complex.I := by
          push_cast; ring
        have hbd : |Real.sign r * ∫ u in (|r| * δ)..(|r| * max δ R), Real.sinc u| ≤ 4 := by
          rw [abs_mul]
          have hsgn : |Real.sign r| ≤ 1 := by
            rcases lt_trichotomy r 0 with h | rfl | h
            · simp [Real.sign_of_neg h]
            · simp
            · simp [Real.sign_of_pos h]
          exact (mul_le_of_le_one_left (abs_nonneg _) hsgn).trans
            (abs_intervalIntegral_sinc_le_four (by positivity)
              (mul_le_mul_of_nonneg_left (le_max_left δ R) (abs_nonneg r)))
        rw [norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        calc ‖W r‖ * (2 * |Real.sign r * ∫ u in (|r| * δ)..(|r| * max δ R), Real.sinc u|)
            ≤ ‖W r‖ * (2 * 4) := by gcongr
          _ = 8 * ‖W r‖ := by ring
      · refine Filter.Eventually.of_forall fun r ↦ ?_
        dsimp only [G_R]
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · refine Tendsto.const_mul _ (Tendsto.const_mul _
            (Complex.continuous_ofReal.continuousAt.tendsto.comp (Tendsto.const_mul _ ?_)))
          have heq : (fun R : ℝ ↦ ∫ u in (|r| * δ)..(|r| * max δ R), Real.sinc u) =
              fun R ↦ (∫ u in (0 : ℝ)..(|r| * max δ R), Real.sinc u) -
                ∫ u in (0 : ℝ)..(|r| * δ), Real.sinc u := by
            funext R
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (Real.continuous_sinc.intervalIntegrable 0 (|r| * δ) (μ := volume))
              (Real.continuous_sinc.intervalIntegrable (|r| * δ) (|r| * max δ R) (μ := volume))
            linarith
          rw [heq]
          refine Tendsto.sub ?_ tendsto_const_nhds
          have htop : Tendsto (fun R : ℝ ↦ |r| * max δ R) Filter.atTop Filter.atTop := by
            refine (tendsto_id.const_mul_atTop (abs_pos.mpr hr)).congr' ?_
            filter_upwards [Ici_mem_atTop δ] with R hR
            simp [max_eq_right hR]
          exact tendsto_intervalIntegral_sinc_atTop.comp htop
    have hR_congr : Tendsto (fun R : ℝ ↦ ∫ t in δ..R, (g (p - t) - g (p + t)) / (t : ℂ))
        Filter.atTop
        (𝓝 (∫ r : ℝ, Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r *
          (2 * Complex.I * ((Real.sign r *
            (Real.pi / 2 - ∫ u in (0 : ℝ)..(|r| * δ), Real.sinc u) : ℝ) : ℂ)))) := by
      refine hR_lim.congr' ?_
      filter_upwards [Ici_mem_atTop δ] with R hR
      dsimp only [G_R]
      simp only [max_eq_right hR]
      exact (intervalIntegral_fourierLine_folded_eq hW_int p hδ hR).symm
    exact tendsto_nhds_unique hL_lim hR_congr
  let K_δ : ℝ → ℝ → ℂ := fun δ r ↦
    (Real.pi : ℂ)⁻¹ * (Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r *
      (2 * Complex.I * ((Real.sign r *
        (Real.pi / 2 - ∫ u in (0 : ℝ)..(|r| * max 0 δ), Real.sinc u) : ℝ) : ℂ)))
  have hδ_lim : Tendsto (fun δ : ℝ ↦ ∫ r : ℝ, K_δ δ r) (𝓝[>] (0 : ℝ))
      (𝓝 (fourierLine (fun r : ℝ ↦ Complex.I * (Real.sign r : ℂ) * W r) p)) := by
    rw [fourierLine_def]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ Real.pi⁻¹ * (2 * (Real.pi / 2 + 4)) * ‖W r‖) ?_ ?_
      (hW_int.norm.const_mul _) ?_
    · refine Filter.Eventually.of_forall fun δ ↦ ?_
      have hc0 : Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, Real.sinc u) :=
        intervalIntegral.continuous_primitive
          (fun _ _ ↦ Real.continuous_sinc.intervalIntegrable _ _ (μ := volume)) 0
      have hc_int : Continuous (fun r : ℝ ↦ ∫ u in (0 : ℝ)..(|r| * max 0 δ), Real.sinc u) :=
        hc0.comp (continuous_abs.mul continuous_const)
      exact AEStronglyMeasurable.const_mul
        (((by fun_prop : Continuous _).aestronglyMeasurable.mul hW_meas).mul
          (AEStronglyMeasurable.const_mul
            (Complex.continuous_ofReal.measurable.comp
              (measurable_real_sign.mul
                (measurable_const.sub hc_int.measurable))).aestronglyMeasurable _)) _
    · refine Filter.Eventually.of_forall fun δ ↦ Filter.Eventually.of_forall fun r ↦ ?_
      dsimp only [K_δ]
      have hexp : -Complex.I * (r : ℂ) * (p : ℂ) = (-(r * p) : ℝ) * Complex.I := by
        push_cast; ring
      have hsgn : |Real.sign r| ≤ 1 := by
        rcases lt_trichotomy r 0 with h | rfl | h
        · simp [Real.sign_of_neg h]
        · simp
        · simp [Real.sign_of_pos h]
      have hbd : |Real.sign r * (Real.pi / 2 - ∫ u in (0 : ℝ)..(|r| * max 0 δ), Real.sinc u)| ≤
          Real.pi / 2 + 4 := by
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) hsgn).trans ?_
        have h4 := abs_intervalIntegral_sinc_le_four le_rfl
          (mul_nonneg (abs_nonneg r) (le_max_left 0 δ))
        linarith [abs_sub (Real.pi / 2) (∫ u in (0 : ℝ)..(|r| * max 0 δ), Real.sinc u),
          abs_of_pos (half_pos hpi_pos)]
      have hnorm_pi : ‖(Real.pi : ℂ)⁻¹‖ = Real.pi⁻¹ := by
        rw [norm_inv, Complex.norm_of_nonneg hpi_pos.le]
      rw [norm_mul, hnorm_pi, norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      calc Real.pi⁻¹ * (‖W r‖ * (2 * |Real.sign r *
              (Real.pi / 2 - ∫ u in (0 : ℝ)..(|r| * max 0 δ), Real.sinc u)|))
          ≤ Real.pi⁻¹ * (‖W r‖ * (2 * (Real.pi / 2 + 4))) := by gcongr
        _ = Real.pi⁻¹ * (2 * (Real.pi / 2 + 4)) * ‖W r‖ := by ring
    · refine Filter.Eventually.of_forall fun r ↦ ?_
      dsimp only [K_δ]
      have hc0 : Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, Real.sinc u) :=
        intervalIntegral.continuous_primitive
          (fun _ _ ↦ Real.continuous_sinc.intervalIntegrable _ _ (μ := volume)) 0
      have hlim0 : Tendsto (fun δ : ℝ ↦ ∫ u in (0 : ℝ)..(|r| * max 0 δ), Real.sinc u)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hmul0 : Tendsto (fun δ : ℝ ↦ |r| * max (0 : ℝ) δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h0 : Tendsto (fun δ : ℝ ↦ max (0 : ℝ) δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc : Continuous (fun δ : ℝ ↦ max (0 : ℝ) δ) :=
              continuous_const.max continuous_id
            have hct := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            simpa using hct
          simpa using h0.const_mul |r|
        simpa [Function.comp_def] using (hc0.tendsto 0).comp hmul0
      have hlim_sub :
          Tendsto (fun δ : ℝ ↦ Real.pi / 2 - ∫ u in (0 : ℝ)..(|r| * max 0 δ), Real.sinc u)
            (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2 - 0)) := tendsto_const_nhds.sub hlim0
      have hlim1 : Tendsto (fun δ : ℝ ↦ K_δ δ r) (𝓝[>] (0 : ℝ))
          (𝓝 ((Real.pi : ℂ)⁻¹ * (Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r *
            (2 * Complex.I * ((Real.sign r * (Real.pi / 2 - 0) : ℝ) : ℂ))))) :=
        (((hlim_sub.const_mul (Real.sign r)).ofReal.const_mul (2 * Complex.I)).const_mul
          (Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r)).const_mul (Real.pi : ℂ)⁻¹
      have heq_lim :
          (Real.pi : ℂ)⁻¹ * (Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * W r *
            (2 * Complex.I * ((Real.sign r * (Real.pi / 2 - 0) : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) *
            (Complex.I * (Real.sign r : ℂ) * W r) := by
        have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
        push_cast; field_simp [hpiC]; ring
      rwa [heq_lim] at hlim1
  refine hδ_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  dsimp only [K_δ]
  simp only [max_eq_right hδ.le, integral_const_mul]
  rw [htrunc_eq hδ]

/-- Pointwise principal-value Hilbert transform of `fourierLine W` equals the Fourier transform of
`r ↦ i \mathrm{sgn}(r) W(r)`. -/
theorem hilbertTransformPV_fourierLine {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {W : ℝ → ℂ} (hW_meas : AEStronglyMeasurable W volume)
    (hW : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)))
    (p : ℝ) :
    Complex.hilbertTransformPV (fourierLine W) p =
      fourierLine (fun r : ℝ ↦ Complex.I * (Real.sign r : ℂ) * W r) p := by
  rw [Complex.hilbertTransformPV_def]
  exact (tendsto_hilbertTransformPV_fourierLine hε hε2 hW_meas hW p).limUnder_eq

private lemma norm_I_mul_sign_zpow {r : ℝ} (hr : r ≠ 0) (m : ℤ) :
    ‖(Complex.I * (Real.sign r : ℂ)) ^ m‖ = 1 := by
  rw [norm_zpow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hr with h | h
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_of_pos h]

private lemma neg_I_mul_sign_eq_inv {r : ℝ} (hr : r ≠ 0) :
    -(Complex.I * (Real.sign r : ℂ)) = (Complex.I * (Real.sign r : ℂ))⁻¹ := by
  rcases lt_or_gt_of_ne hr with h | h
  · simp [Real.sign_of_neg h, Complex.inv_I]
  · simp [Real.sign_of_pos h, Complex.inv_I]

/-- Integer iterate `H^m (fourierLine W)` equals the Fourier transform of
`(i \mathrm{sgn}(r))^m W`. -/
theorem hilbertTransformIter_fourierLine {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {W : ℝ → ℂ} (hW_meas : AEStronglyMeasurable W volume)
    (hW : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)))
    (m : ℤ) (p : ℝ) :
    hilbertTransformIter m (fourierLine W) p =
      fourierLine (fun r : ℝ ↦
        if r = 0 then 0 else (Complex.I * (Real.sign r : ℂ)) ^ m * W r) p := by
  let W_m : ℤ → ℝ → ℂ := fun z r ↦
    if r = 0 then 0 else (Complex.I * (Real.sign r : ℂ)) ^ z * W r
  have hWm_meas : ∀ z : ℤ, AEStronglyMeasurable (W_m z) volume := fun z ↦ by
    have hbase : Measurable fun r : ℝ ↦ Complex.I * (Real.sign r : ℂ) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_real_sign)
    have hmul : AEStronglyMeasurable
        (fun r : ℝ ↦ (Complex.I * (Real.sign r : ℂ)) ^ z * W r) volume :=
      ((hbase.pow_const z).aestronglyMeasurable).mul hW_meas
    refine hmul.congr ?_
    filter_upwards [ae_ne_zero_volume] with r (hr : r ≠ 0)
    simp [W_m, hr]
  have hWm_decay : ∀ z : ℤ, ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W_m z r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)) := fun z ℓ ↦ by
    obtain ⟨C, hC⟩ := hW ℓ
    refine ⟨C, fun r hr ↦ ?_⟩
    dsimp only [W_m]
    simp only [hr, ↓reduceIte, norm_mul, norm_I_mul_sign_zpow hr z, one_mul]
    exact hC r hr
  have hpos_iter : ∀ k : ℕ,
      (Complex.hilbertTransformPV)^[k] (fourierLine W) = fourierLine (W_m (k : ℤ)) := by
    intro k; induction k with
    | zero =>
      funext q
      rw [Function.iterate_zero_apply, fourierLine_def, fourierLine_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_volume] with r (hr : r ≠ 0)
      simp [W_m, hr]
    | succ k ih =>
      funext q
      rw [Function.iterate_succ_apply', ih,
        hilbertTransformPV_fourierLine hε hε2 (hWm_meas k) (hWm_decay k) q,
        fourierLine_def, fourierLine_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_volume] with r (hr : r ≠ 0)
      dsimp only [W_m]
      simp only [hr, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [zpow_add_one₀]
      · ring
      · rw [← norm_ne_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hr with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hneg_iter : ∀ k : ℕ,
      (fun h q ↦ -Complex.hilbertTransformPV h q)^[k] (fourierLine W) =
        fourierLine (W_m (-(k : ℤ))) := by
    intro k; induction k with
    | zero =>
      funext q
      rw [Function.iterate_zero_apply, fourierLine_def, fourierLine_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_volume] with r (hr : r ≠ 0)
      simp [W_m, hr]
    | succ k ih =>
      funext q
      rw [Function.iterate_succ_apply', ih,
        hilbertTransformPV_fourierLine hε hε2 (hWm_meas (-(k : ℤ))) (hWm_decay (-(k : ℤ))) q,
        fourierLine_def, fourierLine_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_volume] with r (hr : r ≠ 0)
      dsimp only [W_m]
      have hne : Complex.I * (Real.sign r : ℂ) ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hr with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
      have hexp_zpow : -(Complex.I * (Real.sign r : ℂ)) *
          (Complex.I * (Real.sign r : ℂ)) ^ (-(k : ℤ)) =
          (Complex.I * (Real.sign r : ℂ)) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [neg_I_mul_sign_eq_inv hr, ← zpow_neg_one, ← zpow_add₀ hne]
        congr 1; push_cast; omega
      simp only [hr, ↓reduceIte]
      calc -(Complex.exp (-Complex.I * (r : ℂ) * (q : ℂ)) *
              (Complex.I * (Real.sign r : ℂ) *
                ((Complex.I * (Real.sign r : ℂ)) ^ (-(k : ℤ)) * W r)))
          = Complex.exp (-Complex.I * (r : ℂ) * (q : ℂ)) *
              ((-(Complex.I * (Real.sign r : ℂ)) *
                (Complex.I * (Real.sign r : ℂ)) ^ (-(k : ℤ))) * W r) := by ring
        _ = _ := by rw [hexp_zpow]
  rw [hilbertTransformIter_def]
  cases m with
  | ofNat k => exact congrFun (hpos_iter k) p
  | negSucc k =>
    have := congrFun (hneg_iter (k + 1)) p
    simpa [Int.negSucc_eq] using this

/-- Every `V ∈ L¹(ℝ)` is the regular distributional inverse Fourier transform of `fourierLine V`. -/
theorem isRegularInvFourier_fourierLine_of_integrable {V : ℝ → ℂ} (hV : Integrable V volume) :
    IsRegularInvFourier (fourierLine V) V := by
  rw [isRegularInvFourier_iff]
  refine ⟨hV.locallyIntegrable, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · refine (hV.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
      (hV.1.mul φ.continuous.aestronglyMeasurable) ?_
    filter_upwards with r; rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ r) (norm_nonneg _)
  · let ψ : 𝓢(ℝ, ℂ) := invFourierLineSchwartz φ
    let K : ℝ → ℝ → ℂ := fun r p ↦
      Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * V r * ψ p
    have hint : Integrable (Function.uncurry K) (volume.prod volume) := by
      refine (hV.norm.mul_prod ψ.integrable.norm).mono' ?_ ?_
      · exact ((by fun_prop : Continuous _).aestronglyMeasurable.mul hV.1.comp_fst).mul
          ψ.integrable.1.comp_snd
      · filter_upwards with ⟨r, p⟩
        dsimp only [K, Function.uncurry]
        have hexp : -Complex.I * (r : ℂ) * (p : ℂ) = (-(r * p) : ℝ) * Complex.I := by
          push_cast; ring
        rw [norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc (∫ r : ℝ, V r * φ r)
        = ∫ r : ℝ, V r * fourierLine ψ r := by
          refine integral_congr_ae (.of_forall fun r ↦ ?_)
          dsimp only [ψ]; rw [coe_invFourierLineSchwartz, fourierLine_invFourierLine_schwartz]
      _ = ∫ r : ℝ, ∫ p : ℝ, K r p := by
          refine integral_congr_ae (.of_forall fun r ↦ ?_)
          dsimp only [K]; rw [fourierLine_def, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only
          rw [show -Complex.I * (p : ℂ) * (r : ℂ) = -Complex.I * (r : ℂ) * (p : ℂ) by ring]
          ring
      _ = ∫ p : ℝ, ∫ r : ℝ, K r p :=
          integral_integral_swap hint
      _ = ∫ p : ℝ, fourierLine V p * invFourierLine φ p := by
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only [K, ψ]
          rw [invFourierLineSchwartz_apply, fourierLine_def, ← integral_mul_const]

/-- Distributional inverse Fourier multiplier relation for `Complex.hilbertTransformPV`. -/
theorem isRegularInvFourier_hilbertTransformPV_fourierLine {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {W : ℝ → ℂ} (hW_meas : AEStronglyMeasurable W volume)
    (hW : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ))) :
    IsRegularInvFourier (Complex.hilbertTransformPV (fourierLine W))
      (fun r : ℝ ↦ Complex.I * (Real.sign r : ℂ) * W r) := by
  let W₁ : ℝ → ℂ := fun r ↦ Complex.I * (Real.sign r : ℂ) * W r
  have hW₁_meas : AEStronglyMeasurable W₁ volume :=
    (AEStronglyMeasurable.const_mul
      (Complex.continuous_ofReal.measurable.comp measurable_real_sign).aestronglyMeasurable
      Complex.I).mul hW_meas
  have hW₁_decay : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W₁ r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)) := fun ℓ ↦ by
    obtain ⟨C, hC⟩ := hW ℓ
    refine ⟨C, fun r hr ↦ ?_⟩
    dsimp only [W₁]
    have hs : ‖Complex.I * (Real.sign r : ℂ)‖ = 1 := by
      simpa using norm_I_mul_sign_zpow hr 1
    rw [norm_mul, hs, one_mul]
    exact hC r hr
  have hW₁_int : Integrable W₁ volume := by
    simpa using integrable_pow_mul_of_rpow_decay hε hε2 hW₁_meas hW₁_decay 0
  have heq : Complex.hilbertTransformPV (fourierLine W) = fourierLine W₁ :=
    funext (hilbertTransformPV_fourierLine hε hε2 hW_meas hW)
  rw [heq]
  exact isRegularInvFourier_fourierLine_of_integrable hW₁_int

/-- Almost-everywhere `L¹` inverse Fourier multiplier formula `(H g)̌(r) = i \mathrm{sgn}(r) ǧ(r)`
for `g = fourierLine W`. -/
theorem invFourierLine_hilbertTransformPV_fourierLine_ae_eq {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {W : ℝ → ℂ} (hW_meas : AEStronglyMeasurable W volume)
    (hW : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖W r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ)))
    (hg : Integrable (fourierLine W) volume)
    (hHg : Integrable (Complex.hilbertTransformPV (fourierLine W)) volume) :
    invFourierLine (Complex.hilbertTransformPV (fourierLine W)) =ᵐ[volume]
      fun r : ℝ ↦ Complex.I * (Real.sign r : ℂ) * invFourierLine (fourierLine W) r := by
  have hW_int : Integrable W volume := by
    simpa using integrable_pow_mul_of_rpow_decay hε hε2 hW_meas hW 0
  have h1 := (isRegularInvFourier_invFourierLine_of_integrable hHg).ae_eq
    (isRegularInvFourier_hilbertTransformPV_fourierLine hε hε2 hW_meas hW)
  have h2 := invFourierLine_fourierLine_ae_eq hW_int hg
  filter_upwards [h1, h2] with r hr1 hr2
  rw [hr1, hr2]

/-- Almost-everywhere `L¹` inverse Fourier multiplier formula `(H g)̌(r) = i \mathrm{sgn}(r) ǧ(r)`
for continuous integrable `g` whose `invFourierLine g` has rapid decay and `|r|^{-1 + ε}` origin
singularity. -/
theorem invFourierLine_hilbertTransformPV_ae_eq {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg : Integrable g volume)
    (hHg : Integrable (Complex.hilbertTransformPV g) volume)
    (hV : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ r : ℝ, r ≠ 0 →
      ‖invFourierLine g r‖ ≤ C * |r| ^ (-1 + ε) * (1 + |r|) ^ (-(ℓ : ℝ))) :
    invFourierLine (Complex.hilbertTransformPV g) =ᵐ[volume]
      fun r : ℝ ↦ Complex.I * (Real.sign r : ℂ) * invFourierLine g r := by
  let W : ℝ → ℂ := invFourierLine g
  have hW_cont : Continuous W := Continuous.invFourierLine_of_integrable hg
  have hW_int : Integrable W volume := by
    simpa using integrable_pow_mul_of_rpow_decay hε hε2 hW_cont.aestronglyMeasurable hV 0
  have hF_int : Integrable (𝓕 g) volume := by
    have hcomp : (fun w : ℝ ↦ (2 * Real.pi : ℂ) * W (-(2 * Real.pi) * w)) = 𝓕 g := by
      funext w
      dsimp only [W]
      rw [invFourierLine_def, Real.fourier_real_eq_integral_exp_smul]
      have h2piC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      rw [mul_inv_cancel_left₀ h2piC]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; rw [smul_eq_mul]; congr 2; push_cast; ring
    rw [← hcomp]
    exact (hW_int.comp_mul_left' (neg_ne_zero.mpr Real.two_pi_pos.ne')).const_mul (2 * Real.pi : ℂ)
  have hinv_eq : fourierLine W = g := by
    funext ξ
    dsimp only [W]
    rw [fourierLine_invFourierLine_eq_fourier_fourierInv]
    exact congrFun (hg_cont.fourier_fourierInv_eq hg hF_int) ξ
  have hmain := invFourierLine_hilbertTransformPV_fourierLine_ae_eq hε hε2
    hW_cont.aestronglyMeasurable hV (hinv_eq.symm ▸ hg) (hinv_eq.symm ▸ hHg)
  rwa [hinv_eq] at hmain

end Papers.arxiv_2410_20093
