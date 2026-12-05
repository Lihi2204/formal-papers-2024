module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Benson, Justin T. Webster, "Resonance
   and Periodic Solutions for Harmonic Oscillators with General Forcing", arXiv:2407.17144 (v1),
   https://arxiv.org/abs/2407.17144v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Papers.arxiv_2407_17144.PeriodicCalculus
public import Papers.arxiv_2407_17144.VariationOfParameters

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Laplace Transform Approach for Periodic Forcing and Duhamel Solutions

Formalizes the unilateral real Laplace transform identities for exponentially bounded and
periodic forcing functions and for the forced undamped harmonic oscillator `x'' + ω₀^2 x = f(t)`
with zero initial data, proved under standard Lean axioms:
1. **Exponential-bound integrability on `(0, ∞)`**: measurability from local integrability on
   `[0, ∞)`, existence of `LaplaceTransform.realLaplaceTransform f s` for exponentially bounded
   functions when `s > a`, and the `a = 0` specialization for bounded locally integrable forcing.
2. **Laplace transform of periodic forcing**: exact geometric-series reduction of
   `LaplaceTransform.realLaplaceTransform f s` for bounded, locally integrable, `T`-periodic
   forcing (`T > 0`, `s > 0`) to `(∫ t in 0..T, exp (-s * t) * f t) / (1 - exp (-s * T))`.
3. **Laplace transform of the Duhamel solution**: linear growth bounds on `duhamelParticular` and
   `duhamelParticularVelocity`, integrability of `t ↦ exp (-s * t) * duhamelParticular ω₀ f t`
   for `s > 0`, the closed-form transform of `t ↦ sin (ω₀ * t)`, the algebraic relation
   `L[duhamelParticular ω₀ f](s) = L[f](s) / (s^2 + ω₀^2)`, and the combined periodic-forcing
   formula together with the boundedness equivalence for non-resonance.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17144`:

* `aestronglyMeasurable_Ioi_of_intervalIntegrable`,
  `integrableOn_exp_neg_mul_of_exp_bound`, `integrableOn_exp_neg_mul_of_bdd`
* `realLaplaceTransform_of_isPeriodicOnIci`
* `abs_duhamelParticular_le_linear`, `abs_duhamelParticularVelocity_le_linear`,
  `integrableOn_exp_neg_mul_duhamelParticular`, `realLaplaceTransform_sin_mul`,
  `realLaplaceTransform_duhamelParticular`,
  `realLaplaceTransform_duhamelParticular_of_isPeriodicOnIci`,
  `not_isResonantOnIci_duhamelOscillator_iff_bdd`

## Source correspondence

Correspondence with Isaac Benson and Justin T. Webster, *Resonance and Periodic Solutions for
Harmonic Oscillators with General Forcing*, `arXiv:2407.17144 (v1)`, Section 6 (Appendix: Laplace
Transform Approach, lines 1065–1103):

* Classical Laplace transform domain for exponentially bounded locally integrable functions:
  `aestronglyMeasurable_Ioi_of_intervalIntegrable`, `integrableOn_exp_neg_mul_of_exp_bound`,
  `integrableOn_exp_neg_mul_of_bdd`.
* Periodic forcing Laplace transform identity: `realLaplaceTransform_of_isPeriodicOnIci`.
* Forced oscillator transform `X(s) = F(s) / (s^2 + ω₀^2)`, periodic specialization, and
  non-resonance as `L^∞([0, ∞))` membership: `abs_duhamelParticular_le_linear`,
  `integrableOn_exp_neg_mul_duhamelParticular`, `realLaplaceTransform_sin_mul`,
  `realLaplaceTransform_duhamelParticular`,
  `realLaplaceTransform_duhamelParticular_of_isPeriodicOnIci`,
  `not_isResonantOnIci_duhamelOscillator_iff_bdd`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_17144
public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1: Exponential-bound integrability on `(0, ∞)` -/

/-- A function that is interval-integrable on `[0, b]` for every `b ≥ 0` is almost everywhere
strongly measurable on `(0, ∞)`. -/
theorem aestronglyMeasurable_Ioi_of_intervalIntegrable {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have hU : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦
      let ⟨n, hn⟩ := exists_nat_gt t
      ⟨n, ht, by linarith⟩⟩
  rw [← hU, aestronglyMeasurable_iUnion_iff]
  intro n
  have h := (hloc ((n : ℝ) + 1) (by positivity)).1
  exact h.aestronglyMeasurable

/-- If `f : ℝ → ℝ` is almost everywhere strongly measurable on `(0, ∞)` and satisfies the
exponential bound `|f t| ≤ C * exp (a * t)` for all `t ≥ 0`, then `t ↦ exp (-s * t) * f t` is
integrable on `(0, ∞)` for every `s > a`. -/
theorem integrableOn_exp_neg_mul_of_exp_bound {f : ℝ → ℝ} {C a s : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hbd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * Real.exp (a * t)) (has : a < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) := by
  have hdom : IntegrableOn (fun t ↦ C * Real.exp ((a - s) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : a - s < 0) 0).const_mul C
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-s * t) * f t) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun t ↦ Real.exp (-s * t)).aestronglyMeasurable).mul hf
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * t) * |f t|
      ≤ Real.exp (-s * t) * (C * Real.exp (a * t)) :=
        mul_le_mul_of_nonneg_left (hbd t ht.le) (Real.exp_pos _).le
    _ = C * Real.exp ((a - s) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

/-- Every bounded, locally integrable function `f : ℝ → ℝ` on `[0, ∞)` satisfies
`IntegrableOn (fun t ↦ exp (-s * t) * f t) (Ioi 0)` for every `s > 0`. -/
theorem integrableOn_exp_neg_mul_of_bdd {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b)
    (hbd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |f t| ≤ M) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) := by
  obtain ⟨M, hM⟩ := hbd
  refine integrableOn_exp_neg_mul_of_exp_bound
    (aestronglyMeasurable_Ioi_of_intervalIntegrable hloc) (C := M) (a := 0) (fun t ht ↦ ?_) hs
  simpa using hM t ht

/-! ### Section 2: Laplace transform of periodic forcing -/

/-- For a bounded, locally integrable, `T`-periodic function `f : ℝ → ℝ` on `[0, ∞)` with `T > 0`
and `s > 0`, the unilateral real Laplace transform reduces to the single-period integral
`(∫ t in 0..T, exp (-s * t) * f t) / (1 - exp (-s * T))`. -/
theorem realLaplaceTransform_of_isPeriodicOnIci {f : ℝ → ℝ} {T s : ℝ} (hT : 0 < T)
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b)
    (hbd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    (hper : IsPeriodicOnIci f T) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform f s =
      (∫ t in (0 : ℝ)..T, Real.exp (-s * t) * f t) / (1 - Real.exp (-s * T)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * f t
  let r : ℝ := Real.exp (-s * T)
  let I : ℝ := ∫ t in (0 : ℝ)..T, g t
  have hg_int : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable g volume 0 b := fun b hb ↦
    (hloc b hb).continuousOn_mul (by fun_prop : Continuous fun t ↦ Real.exp (-s * t)).continuousOn
  have hsum : ∀ N : ℕ, (∫ t in (0 : ℝ)..((N : ℝ) * T), g t) =
      (∑ k ∈ Finset.range N, r ^ k) * I := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hNT : 0 ≤ (N : ℝ) * T := mul_nonneg (Nat.cast_nonneg N) hT.le
      have hnext : (((N + 1 : ℕ) : ℝ) * T) = (N : ℝ) * T + T := by push_cast; ring
      have hseg : IntervalIntegrable g volume ((N : ℝ) * T) ((N : ℝ) * T + T) :=
        (hg_int ((N : ℝ) * T) hNT).symm.trans (hg_int ((N : ℝ) * T + T) (add_nonneg hNT hT.le))
      have hshift : (∫ t in ((N : ℝ) * T)..((N : ℝ) * T + T), g t) = r ^ N * I := by
        have hcomp :=
          intervalIntegral.integral_comp_add_right g ((N : ℝ) * T) (a := (0 : ℝ)) (b := T)
        rw [zero_add, add_comm T ((N : ℝ) * T)] at hcomp
        rw [← hcomp, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
        rw [uIoc_of_le hT.le] at hu
        have hperN : f (u + (N : ℝ) * T) = f u :=
          isPeriodicOnIci_iff.mp (hper.nat_mul hT.le N) u hu.1.le
        have hexp : Real.exp (-s * (u + (N : ℝ) * T)) = r ^ N * Real.exp (-s * u) := by
          dsimp only [r]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        dsimp only [g]
        rw [hperN, hexp, mul_assoc]
      rw [hnext, ← intervalIntegral.integral_add_adjacent_intervals (hg_int _ hNT) hseg, ih, hshift,
        Finset.sum_range_succ, add_mul]
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hr_ne : r ≠ 1 := hr_lt.ne
  have hgeom : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, r ^ k) * I) atTop
      (𝓝 (I / (1 - r))) := by
    have hpow : Tendsto (fun N : ℕ ↦ r ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr_lt
    have hlim : Tendsto (fun N : ℕ ↦ ((1 - r ^ N) / (1 - r)) * I) atTop
        (𝓝 (((1 - 0) / (1 - r)) * I)) :=
      (((tendsto_const_nhds.sub hpow).div_const (1 - r)).mul_const I)
    rw [sub_zero, one_div, inv_mul_eq_div] at hlim
    refine hlim.congr fun N ↦ ?_
    rw [geom_sum_eq hr_ne N]
    field_simp [sub_ne_zero.mpr hr_ne, sub_ne_zero.mpr hr_ne.symm]
    ring
  have hlt : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..((N : ℝ) * T), g t) atTop
      (𝓝 (LaplaceTransform.realLaplaceTransform f s)) := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_exp_neg_mul_of_bdd hloc hbd hs)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  exact tendsto_nhds_unique hlt (hgeom.congr fun N ↦ (hsum N).symm)

/-! ### Section 3: Laplace transform of the Duhamel solution -/

private lemma abs_integral_mul_trig_le {f g : ℝ → ℝ} {M t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg_cont : Continuous g)
    (hbd : ∀ τ : ℝ, 0 ≤ τ → |f τ| ≤ M) (hg : ∀ x : ℝ, |g x| ≤ 1) :
    |∫ τ in (0 : ℝ)..t, f τ * g τ| ≤ M * t := by
  have hint : IntervalIntegrable (fun τ ↦ f τ * g τ) volume 0 t :=
    hf.mul_continuousOn hg_cont.continuousOn
  have habs_int : (∫ τ in (0 : ℝ)..t, |f τ * g τ|) ≤ ∫ τ in (0 : ℝ)..t, M := by
    refine intervalIntegral.integral_mono_on ht hint.abs intervalIntegrable_const fun τ hτ ↦ ?_
    rw [abs_mul]
    calc |f τ| * |g τ| ≤ |f τ| * 1 := mul_le_mul_of_nonneg_left (hg τ) (abs_nonneg _)
      _ = |f τ| := mul_one _
      _ ≤ M := hbd τ hτ.1
  calc |∫ τ in (0 : ℝ)..t, f τ * g τ|
      ≤ ∫ τ in (0 : ℝ)..t, |f τ * g τ| := intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ τ in (0 : ℝ)..t, M := habs_int
    _ = M * t := by simp [sub_zero, mul_comm]

/-- Linear growth bound `|duhamelParticular ω₀ f t| ≤ (M / ω₀) * t` (`t ≥ 0`) for bounded,
locally integrable forcing `f` and `ω₀ > 0`. -/
theorem abs_duhamelParticular_le_linear {ω₀ M : ℝ} (hω₀ : 0 < ω₀) {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b)
    (hbd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    |duhamelParticular ω₀ f t| ≤ (M / ω₀) * t := by
  rw [duhamelParticular_eq_convolution ω₀ (hloc t ht), abs_mul,
    abs_of_pos (one_div_pos.mpr hω₀)]
  have hle := abs_integral_mul_trig_le ht (hloc t ht)
    (by fun_prop : Continuous fun τ ↦ Real.sin (ω₀ * (t - τ))) hbd
    fun τ ↦ Real.abs_sin_le_one _
  calc (1 / ω₀) * |∫ τ in (0 : ℝ)..t, f τ * Real.sin (ω₀ * (t - τ))|
      ≤ (1 / ω₀) * (M * t) := mul_le_mul_of_nonneg_left hle (one_div_pos.mpr hω₀).le
    _ = (M / ω₀) * t := by ring

/-- Linear growth bound `|duhamelParticularVelocity ω₀ f t| ≤ M * t` (`t ≥ 0`) for bounded,
locally integrable forcing `f`. -/
theorem abs_duhamelParticularVelocity_le_linear (ω₀ : ℝ) {M : ℝ} {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b)
    (hbd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    |duhamelParticularVelocity ω₀ f t| ≤ M * t := by
  rw [duhamelParticularVelocity_eq_convolution ω₀ (hloc t ht)]
  exact abs_integral_mul_trig_le ht (hloc t ht)
    (by fun_prop : Continuous fun τ ↦ Real.cos (ω₀ * (t - τ))) hbd
    fun τ ↦ Real.abs_cos_le_one _

/-- For bounded, locally integrable forcing `f` on `[0, ∞)` and `ω₀ > 0`, the Duhamel solution
`duhamelParticular ω₀ f` satisfies `IntegrableOn (fun t ↦ exp (-s * t) * duhamelParticular ω₀ f t)
(Ioi 0)` for every `s > 0`. -/
theorem integrableOn_exp_neg_mul_duhamelParticular {ω₀ : ℝ} (hω₀ : 0 < ω₀) {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b)
    (hbd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |f t| ≤ M) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * duhamelParticular ω₀ f t) (Ioi 0) := by
  obtain ⟨M, hM⟩ := hbd
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0 le_rfl)
  have hx_cont : ContinuousOn (duhamelParticular ω₀ f) (Ioi 0) :=
    (contDiffOn_one_duhamelParticular_Ici hω₀.ne' hloc).continuousOn.mono Ioi_subset_Ici_self
  have ha : 0 < s / 2 := half_pos hs
  refine integrableOn_exp_neg_mul_of_exp_bound
    (hx_cont.aestronglyMeasurable measurableSet_Ioi) (C := (M / ω₀) / (s / 2)) (a := s / 2)
    (fun t ht ↦ ?_) (half_lt_self hs)
  have ht_exp : t ≤ (1 / (s / 2)) * Real.exp ((s / 2) * t) := by
    have hexp : (s / 2) * t ≤ Real.exp ((s / 2) * t) := by
      linarith [Real.add_one_le_exp ((s / 2) * t)]
    calc t = (1 / (s / 2)) * ((s / 2) * t) := by field_simp [ha.ne']
      _ ≤ (1 / (s / 2)) * Real.exp ((s / 2) * t) :=
        mul_le_mul_of_nonneg_left hexp (one_div_pos.mpr ha).le
  calc |duhamelParticular ω₀ f t|
      ≤ (M / ω₀) * t := abs_duhamelParticular_le_linear hω₀ hloc hM ht
    _ ≤ (M / ω₀) * ((1 / (s / 2)) * Real.exp ((s / 2) * t)) :=
        mul_le_mul_of_nonneg_left ht_exp (div_nonneg hM0 hω₀.le)
    _ = ((M / ω₀) / (s / 2)) * Real.exp ((s / 2) * t) := by ring

/-- Laplace transform of `t ↦ sin (ω₀ * t)` for `s > 0`:
`LaplaceTransform.realLaplaceTransform (fun t ↦ Real.sin (ω₀ * t)) s = ω₀ / (s^2 + ω₀^2)`. -/
theorem realLaplaceTransform_sin_mul (ω₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ Real.sin (ω₀ * t)) s =
      ω₀ / (s ^ 2 + ω₀ ^ 2) := by
  let z : ℂ := -(s : ℂ) + (ω₀ : ℂ) * Complex.I
  have hz_re : z.re < 0 := by simp [z, hs]
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hz_re 0
  have hpt : ∀ t : ℝ, (Complex.exp (z * (t : ℂ))).im = Real.exp (-s * t) * Real.sin (ω₀ * t) := by
    intro t
    have harg : z * (t : ℂ) = ((-s * t : ℝ) : ℂ) + ((ω₀ * t : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.mul_im, Complex.add_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    ring
  rw [LaplaceTransform.realLaplaceTransform_def]
  simp_rw [← hpt, ← RCLike.im_eq_complex_im]
  rw [integral_im hint, RCLike.im_eq_complex_im, integral_exp_mul_complex_Ioi hz_re 0,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div, Complex.neg_im,
    Complex.inv_im, neg_div, neg_neg]
  have hz_im : z.im = ω₀ := by simp [z]
  have hz_ns : Complex.normSq z = s ^ 2 + ω₀ ^ 2 := by
    simp [z, Complex.normSq_apply]; ring
  rw [hz_im, hz_ns]

/-- **Laplace transform of the Duhamel solution**: for bounded, locally integrable forcing `f` on
`[0, ∞)` and `ω₀ > 0`, `s > 0`,
`LaplaceTransform.realLaplaceTransform (duhamelParticular ω₀ f) s =
  LaplaceTransform.realLaplaceTransform f s / (s^2 + ω₀^2)`. -/
theorem realLaplaceTransform_duhamelParticular {ω₀ : ℝ} (hω₀ : 0 < ω₀) {f : ℝ → ℝ}
    (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b)
    (hbd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |f t| ≤ M) {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (duhamelParticular ω₀ f) s =
      LaplaceTransform.realLaplaceTransform f s / (s ^ 2 + ω₀ ^ 2) := by
  let x : ℝ → ℝ := duhamelParticular ω₀ f
  let v : ℝ → ℝ := duhamelParticularVelocity ω₀ f
  let g : ℝ → ℝ := fun τ ↦ f τ - ω₀ ^ 2 * x τ
  let u : ℝ → ℝ := fun t ↦ -Real.exp (-s * t) / s
  have hu_diff : ContDiff ℝ 1 u := by dsimp only [u]; fun_prop
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (Real.exp (-s * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ ↦ -s * τ) (-s) t := by
      simpa using (hasDerivAt_id t).const_mul (-s)
    convert ((h1.exp).neg).div_const s using 1
    field_simp [hs.ne']
  have hx_c1 : ContDiffOn ℝ 1 x (Ici 0) := contDiffOn_one_duhamelParticular_Ici hω₀.ne' hloc
  have hv_cont : ContinuousOn v (Ici 0) :=
    (hx_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).congr fun t ht ↦
      (derivWithin_duhamelParticular_Ici hω₀.ne' hloc ht).symm
  have hv_prim : ∀ t : ℝ, 0 ≤ t → v t = ∫ τ in (0 : ℝ)..t, g τ := fun t ht ↦ by
    have hm := duhamelOscillator_mild_ode hω₀.ne' 0 0 hloc ht
    have hosc_eq : duhamelOscillator ω₀ 0 0 f = x := funext (duhamelOscillator_zero_ic ω₀ f)
    rw [hosc_eq, derivWithin_duhamelParticular_Ici hω₀.ne' hloc ht, zero_add] at hm
    exact hm
  have hR_id : ∀ R : ℝ, 0 ≤ R →
      (s ^ 2 + ω₀ ^ 2) * (∫ t in (0 : ℝ)..R, Real.exp (-s * t) * x t) =
        (∫ t in (0 : ℝ)..R, Real.exp (-s * t) * f t) -
          Real.exp (-s * R) * (s * x R + v R) := fun R hR ↦ by
    have hsub_Ici : uIcc 0 R ⊆ Ici 0 := by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self
    have hexp_cont : Continuous fun t ↦ Real.exp (-s * t) := by fun_prop
    have hv_intR : IntervalIntegrable v volume 0 R := (hv_cont.mono hsub_Ici).intervalIntegrable
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_diff.continuous.continuousOn (hx_c1.continuousOn.mono hsub_Ici)
      (fun t _ ↦ hu_deriv t)
      (fun t ht ↦ hasDerivAt_duhamelParticular_of_pos hω₀.ne' hloc
        (by rw [min_eq_left hR] at ht; exact ht.1))
      (hexp_cont.intervalIntegrable 0 R) hv_intR
    have hg_intR : IntervalIntegrable g volume 0 R :=
      (hloc R hR).sub (((continuousOn_const (c := ω₀ ^ 2)).mul
        (hx_c1.continuousOn.mono hsub_Ici)).intervalIntegrable)
    have hu_ac : AbsolutelyContinuousOnInterval u 0 R :=
      hu_diff.contDiffOn.absolutelyContinuousOnInterval
    have hv_ac : AbsolutelyContinuousOnInterval v 0 R :=
      (hg_intR.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr fun t ht ↦
        (hv_prim t (hsub_Ici ht)).symm
    have hv_ae : ∀ᵐ t, t ∈ uIoc 0 R → HasDerivAt v (g t) t := by
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg_intR] with t hdt hmem
      have ht_pos : 0 < t := by rw [uIoc_of_le hR] at hmem; exact hmem.1
      refine (hdt (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).congr_of_eventuallyEq ?_
      filter_upwards [Ici_mem_nhds ht_pos] with τ hτ using hv_prim τ hτ
    have hibp2 := hu_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv_ac
      (Eventually.of_forall fun t _ ↦ hu_deriv t) hv_ae
    have hsplit_g : (∫ t in (0 : ℝ)..R, Real.exp (-s * t) * g t) =
        (∫ t in (0 : ℝ)..R, Real.exp (-s * t) * f t) -
          ω₀ ^ 2 * ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * x t := by
      have hf_intR : IntervalIntegrable (fun t ↦ Real.exp (-s * t) * f t) volume 0 R :=
        (hloc R hR).continuousOn_mul hexp_cont.continuousOn
      have hx_intR : IntervalIntegrable (fun t ↦ Real.exp (-s * t) * (ω₀ ^ 2 * x t)) volume 0 R :=
        (hexp_cont.continuousOn.mul ((continuousOn_const (c := ω₀ ^ 2)).mul
          (hx_c1.continuousOn.mono hsub_Ici))).intervalIntegrable
      have hcongr : (∫ t in (0 : ℝ)..R, Real.exp (-s * t) * g t) =
          ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * f t - Real.exp (-s * t) * (ω₀ ^ 2 * x t) :=
        intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; ring
      rw [hcongr, intervalIntegral.integral_sub hf_intR hx_intR,
        ← intervalIntegral.integral_const_mul]
      exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ by ring)
    have hscale (h : ℝ → ℝ) : (∫ t in (0 : ℝ)..R, u t * h t) =
        (-1 / s) * ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * h t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [u]; ring
    have hx0 : x 0 = 0 := duhamelParticular_zero ω₀ f
    have hv0 : v 0 = 0 := duhamelParticularVelocity_zero ω₀ f
    rw [hscale v, hx0] at hibp1
    rw [hscale g, hv0] at hibp2
    have hibp1' : s * ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * x t =
        -Real.exp (-s * R) * x R + ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * v t := by
      have hmul := congrArg (fun z ↦ -s * z) hibp1
      dsimp only [u] at hmul; field_simp [hs.ne'] at hmul ⊢; linarith
    have hibp2' : s * ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * v t =
        -Real.exp (-s * R) * v R + ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * g t := by
      have hmul := congrArg (fun z ↦ -s * z) hibp2
      dsimp only [u] at hmul; field_simp [hs.ne'] at hmul ⊢; linarith
    rw [hsplit_g] at hibp2'
    linear_combination s * hibp1' + hibp2'
  obtain ⟨M, hM⟩ := hbd
  have hbd_rem : ∀ᶠ R in atTop,
      ‖Real.exp (-s * R) * (s * x R + v R)‖ ≤ (s * (M / ω₀) + M) * (R * Real.exp (-s * R)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hxR := abs_duhamelParticular_le_linear hω₀ hloc hM hR
    have hvR := abs_duhamelParticularVelocity_le_linear ω₀ hloc hM hR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : |s * x R + v R| ≤ (s * (M / ω₀) + M) * R :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos hs]
        linarith [mul_le_mul_of_nonneg_left hxR hs.le])
    calc Real.exp (-s * R) * |s * x R + v R|
        ≤ Real.exp (-s * R) * ((s * (M / ω₀) + M) * R) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = (s * (M / ω₀) + M) * (R * Real.exp (-s * R)) := by ring
  have hR_exp : Tendsto (fun R : ℝ ↦ R * Real.exp (-s * R)) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hs)).const_mul (1 / s)
    rw [mul_zero] at h1
    exact h1.congr fun R ↦ by
      simp only [Function.comp_apply, id_eq, pow_one]
      field_simp [hs.ne']
  have hrem_lim : Tendsto (fun R : ℝ ↦ Real.exp (-s * R) * (s * x R + v R)) atTop (𝓝 0) :=
    squeeze_zero_norm' hbd_rem (by
      simpa only [mul_zero] using hR_exp.const_mul (s * (M / ω₀) + M))
  have hlhs : Tendsto (fun R : ℝ ↦ (s ^ 2 + ω₀ ^ 2) * ∫ t in (0 : ℝ)..R, Real.exp (-s * t) * x t)
      atTop (𝓝 ((s ^ 2 + ω₀ ^ 2) * LaplaceTransform.realLaplaceTransform x s)) := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    exact (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_exp_neg_mul_duhamelParticular hω₀ hloc ⟨M, hM⟩ hs) tendsto_id).const_mul
      (s ^ 2 + ω₀ ^ 2)
  have hrhs : Tendsto (fun R : ℝ ↦
      (∫ t in (0 : ℝ)..R, Real.exp (-s * t) * f t) - Real.exp (-s * R) * (s * x R + v R))
      atTop (𝓝 (LaplaceTransform.realLaplaceTransform f s)) := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    simpa only [id_eq, sub_zero] using (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_exp_neg_mul_of_bdd hloc ⟨M, hM⟩ hs) tendsto_id).sub hrem_lim
  have heq_lim : (s ^ 2 + ω₀ ^ 2) * LaplaceTransform.realLaplaceTransform x s =
      LaplaceTransform.realLaplaceTransform f s :=
    tendsto_nhds_unique (hlhs.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using hR_id R hR)) hrhs
  have hden : 0 < s ^ 2 + ω₀ ^ 2 := by positivity
  exact (eq_div_iff hden.ne').mpr (by rw [mul_comm]; exact heq_lim)

/-- Combined periodic-forcing Laplace transform formula for `duhamelParticular ω₀ f`:
for bounded, locally integrable `T`-periodic `f` (`T > 0`), `ω₀ > 0`, and `s > 0`,
`LaplaceTransform.realLaplaceTransform (duhamelParticular ω₀ f) s =
  (∫ t in 0..T, exp (-s * t) * f t) / ((1 - exp (-s * T)) * (s^2 + ω₀^2))`. -/
theorem realLaplaceTransform_duhamelParticular_of_isPeriodicOnIci {ω₀ T : ℝ} (hω₀ : 0 < ω₀)
    (hT : 0 < T) {f : ℝ → ℝ} (hloc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b)
    (hbd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    (hper : IsPeriodicOnIci f T) {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (duhamelParticular ω₀ f) s =
      (∫ t in (0 : ℝ)..T, Real.exp (-s * t) * f t) /
        ((1 - Real.exp (-s * T)) * (s ^ 2 + ω₀ ^ 2)) := by
  rw [realLaplaceTransform_duhamelParticular hω₀ hloc hbd hs,
    realLaplaceTransform_of_isPeriodicOnIci hT hloc hbd hper hs, div_div]

/-- A Duhamel oscillator solution (`ω₀ ≠ 0`) is non-resonant on `[0, ∞)` if and only if
`duhamelParticular ω₀ f` is uniformly bounded on `[0, ∞)`. -/
theorem not_isResonantOnIci_duhamelOscillator_iff_bdd {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x₀ x₁ : ℝ)
    (f : ℝ → ℝ) :
    ¬ IsResonantOnIci (duhamelOscillator ω₀ x₀ x₁ f) ↔
      ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |duhamelParticular ω₀ f t| ≤ M := by
  rw [isResonantOnIci_duhamelOscillator_iff hω₀ x₀ x₁ f, isResonantOnIci_iff_not_bdd, not_not]

end
end Papers.arxiv_2407_17144
