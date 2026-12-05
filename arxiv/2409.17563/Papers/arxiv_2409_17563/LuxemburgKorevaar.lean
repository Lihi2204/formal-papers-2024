module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Translation-based
   completeness on compact intervals", arXiv:2409.17563, https://arxiv.org/abs/2409.17563v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Luxemburg–Korevaar Theorem on Compact-Interval Fourier–Laplace Zeros

This module formalizes the compact-interval Fourier–Laplace transform and the Luxemburg–Korevaar
existence theorem for smooth functions supported on a compact interval whose Fourier–Laplace
transform vanishes to prescribed multiplicities along a sequence satisfying the reciprocal
summability condition $\sum_{\gamma_n \neq 0} |\gamma_n|^{-1} < \infty$.

## Main declarations

- `TranslateCompleteness.intervalFourierLaplace`: the Fourier–Laplace transform
  $z \mapsto \int_{\alpha}^{\beta} e^{-i z t} g(t)\,dt$ on `[α, β]`.
- `TranslateCompleteness.intervalFourierLaplace_def` and
  `TranslateCompleteness.intervalFourierLaplace_apply`: evaluation lemmas for
  `intervalFourierLaplace`.
- `TranslateCompleteness.differentiable_intervalFourierLaplace`: entireness of
  `intervalFourierLaplace α β g` for continuous `g`.
- `TranslateCompleteness.iteratedDeriv_intervalFourierLaplace`: differentiation under the integral
  sign for all iterated complex derivatives of `intervalFourierLaplace α β g`.
- `TranslateCompleteness.exists_contDiff_tsupport_subset_Icc_fourierLaplace_zeros`: existence of a
  nonzero smooth function supported in `[α, β]` whose Fourier–Laplace transform is a nonzero entire
  function vanishing at every `w : ℂ` to order at least `{n : ℕ | γ n = w}.encard`.
- `TranslateCompleteness.exists_contDiff_tsupport_subset_Icc_iteratedDeriv_eq_zero`: corollary
  giving vanishing of all iterated derivatives of order `< m` whenever
  `m ≤ {n : ℕ | γ n = w}.encard`.

## Source correspondence

- `main.tex`, Section 2, lines 148–160 (`\label{thm:lux_korevaar}`,
  Theorem 2.2, citing Luxemburg–Korevaar Theorem 5.2): formalized as
  `TranslateCompleteness.exists_contDiff_tsupport_subset_Icc_fourierLaplace_zeros`, together with
  `TranslateCompleteness.intervalFourierLaplace`,
  `TranslateCompleteness.differentiable_intervalFourierLaplace`,
  `TranslateCompleteness.iteratedDeriv_intervalFourierLaplace`, and
  `TranslateCompleteness.exists_contDiff_tsupport_subset_Icc_iteratedDeriv_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution FourierTransform Topology

namespace TranslateCompleteness

/-! ### Compact-interval Fourier–Laplace transform and complex derivatives -/

/-- The Fourier–Laplace transform of `g : ℝ → ℂ` over the compact interval `[α, β]`, defined by
`z ↦ ∫ t in Set.Icc α β, exp (-I * z * t) * g t`. -/
noncomputable def intervalFourierLaplace (α β : ℝ) (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Set.Icc α β, Complex.exp (-Complex.I * z * (t : ℂ)) * g t

/-- Definitional expansion of `intervalFourierLaplace` as a function of `z : ℂ`. -/
theorem intervalFourierLaplace_def (α β : ℝ) (g : ℝ → ℂ) :
    intervalFourierLaplace α β g =
      fun z ↦ ∫ t in Set.Icc α β, Complex.exp (-Complex.I * z * (t : ℂ)) * g t := by
  rfl

/-- Pointwise evaluation of `intervalFourierLaplace`. -/
@[simp, grind =]
theorem intervalFourierLaplace_apply (α β : ℝ) (g : ℝ → ℂ) (z : ℂ) :
    intervalFourierLaplace α β g z =
      ∫ t in Set.Icc α β, Complex.exp (-Complex.I * z * (t : ℂ)) * g t := by
  rfl

private lemma hasDerivAt_intervalFourierLaplace_aux (α β : ℝ) {u : ℝ → ℂ} (hu : Continuous u)
    (z₀ : ℂ) :
    HasDerivAt (intervalFourierLaplace α β u)
      (∫ t in Set.Icc α β,
        (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * z₀ * (t : ℂ)) * u t) z₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc α β)
  let F : ℂ → ℝ → ℂ := fun z t ↦ Complex.exp (-Complex.I * z * (t : ℂ)) * u t
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * z * (t : ℂ)) * u t
  let bound : ℝ → ℝ := fun t ↦ |t| * Real.exp ((‖z₀‖ + 1) * |t|) * ‖u t‖
  have hF_cont : ∀ z : ℂ, Continuous (F z) := fun z ↦ by fun_prop
  have hF'_cont : Continuous (F' z₀) := by fun_prop
  have hbound_cont : Continuous bound := by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := Metric.ball z₀ 1)
    (bound := bound) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (hF_cont z).aestronglyMeasurable)
    (hF_cont z₀).integrableOn_Icc hF'_cont.aestronglyMeasurable ?_
    hbound_cont.integrableOn_Icc ?_).2
  · refine Eventually.of_forall fun t z hz ↦ ?_
    have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      linarith [norm_sub_norm_le z z₀]
    have hexp : ‖Complex.exp (-Complex.I * z * (t : ℂ))‖ ≤ Real.exp ((‖z₀‖ + 1) * |t|) := by
      calc
        ‖Complex.exp (-Complex.I * z * (t : ℂ))‖
          ≤ Real.exp ‖-Complex.I * z * (t : ℂ)‖ := Complex.norm_exp_le_exp_norm _
        _ = Real.exp (‖z‖ * |t|) := by simp [Complex.norm_real]
        _ ≤ Real.exp ((‖z₀‖ + 1) * |t|) := by gcongr
    calc
      ‖F' z t‖ = |t| * ‖Complex.exp (-Complex.I * z * (t : ℂ))‖ * ‖u t‖ := by
        simp [F', Complex.norm_real]
      _ ≤ |t| * Real.exp ((‖z₀‖ + 1) * |t|) * ‖u t‖ := by gcongr
  · refine Eventually.of_forall fun t z _ ↦ ?_
    have hd : HasDerivAt (fun w : ℂ ↦ -Complex.I * w * (t : ℂ)) (-Complex.I * (t : ℂ)) z := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (t : ℂ)
    simpa [F, F', mul_assoc, mul_comm, mul_left_comm] using hd.cexp.mul_const (u t)

/-- If `g : ℝ → ℂ` is continuous, then its compact-interval Fourier–Laplace transform
`intervalFourierLaplace α β g` is complex-differentiable on all of `ℂ`. -/
theorem differentiable_intervalFourierLaplace {α β : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    Differentiable ℂ (intervalFourierLaplace α β g) :=
  fun z ↦ (hasDerivAt_intervalFourierLaplace_aux α β hg z).differentiableAt

/-- Iterated complex derivatives of `intervalFourierLaplace α β g` are obtained by differentiating
under the integral sign for every continuous `g : ℝ → ℂ`. -/
theorem iteratedDeriv_intervalFourierLaplace {α β : ℝ} {g : ℝ → ℂ} (hg : Continuous g)
    (j : ℕ) (z : ℂ) :
    iteratedDeriv j (intervalFourierLaplace α β g) z =
      ∫ t in Set.Icc α β,
        (-Complex.I * (t : ℂ)) ^ j * Complex.exp (-Complex.I * z * (t : ℂ)) * g t := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have hfun : iteratedDeriv j (intervalFourierLaplace α β g) =
        intervalFourierLaplace α β (fun t ↦ (-Complex.I * (t : ℂ)) ^ j * g t) := by
      ext w
      rw [ih w, intervalFourierLaplace_apply]
      congr 1 with t
      ring
    rw [iteratedDeriv_succ, hfun]
    have hu : Continuous (fun t : ℝ ↦ (-Complex.I * (t : ℂ)) ^ j * g t) := by fun_prop
    rw [(hasDerivAt_intervalFourierLaplace_aux α β hu z).deriv]
    congr 1 with t
    rw [pow_succ']
    ring

private lemma intervalFourierLaplace_shift {α β : ℝ} (hαβ : α < β) (g₀ : ℝ → ℂ) (z : ℂ) :
    intervalFourierLaplace α β (fun t ↦ g₀ (t - (α + β) / 2)) z =
      Complex.exp (-Complex.I * z * (((α + β) / 2 : ℝ) : ℂ)) *
        intervalFourierLaplace (-((β - α) / 2)) ((β - α) / 2) g₀ z := by
  set m : ℝ := (α + β) / 2
  set L : ℝ := (β - α) / 2
  have hL : -L ≤ L := by dsimp [L]; linarith
  rw [intervalFourierLaplace_apply, intervalFourierLaplace_apply,
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hαβ.le, ← intervalIntegral.integral_of_le hL]
  let φ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * z * (((u + m : ℝ) : ℂ))) * g₀ u
  have hcongr : (∫ t in α..β, Complex.exp (-Complex.I * z * (t : ℂ)) * g₀ (t - m)) =
      ∫ t in α..β, φ (t - m) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [φ]
    rw [sub_add_cancel]
  rw [hcongr, intervalIntegral.integral_comp_sub_right φ m]
  have ha : α - m = -L := by dsimp [m, L]; ring
  have hb : β - m = L := by dsimp [m, L]; ring
  rw [ha, hb, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp [φ]
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-! ### Complex sinc function and elementary frequency factor -/

private noncomputable def sincC : ℂ → ℂ := dslope Complex.sin 0

private lemma sincC_zero : sincC 0 = 1 := by
  rw [sincC, dslope_same, Complex.deriv_sin, Complex.cos_zero]

private lemma sincC_of_ne_zero {w : ℂ} (hw : w ≠ 0) : sincC w = Complex.sin w / w := by
  rw [sincC, dslope_of_ne _ hw, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]

private lemma mul_sincC (w : ℂ) : w * sincC w = Complex.sin w := by
  simpa [sincC] using sub_smul_dslope Complex.sin 0 w

private lemma differentiable_sincC : Differentiable ℂ sincC :=
  fun z ↦ ((Complex.differentiable_sin.analyticAt z).dslope 0).differentiableAt

private lemma sincC_ofReal (x : ℝ) : sincC (x : ℂ) = (Real.sinc x : ℂ) := by
  by_cases hx : x = 0
  · simp [hx, sincC_zero]
  · rw [sincC_of_ne_zero (Complex.ofReal_ne_zero.mpr hx), Real.sinc_of_ne_zero hx,
      Complex.ofReal_div, Complex.ofReal_sin]

private lemma norm_sincC_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖sincC w - 1‖ ≤ ‖w‖ ^ 2 := by
  by_cases hw0 : w = 0
  · simp [hw0, sincC_zero]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hdiv : sincC w - 1 = (Complex.sin w - w) / w := by
      rw [sincC_of_ne_zero hw0, div_sub_one hw0]
    have hsin : ‖Complex.sin w - (w - w ^ 3 / 6)‖ ≤ ‖w‖ ^ 5 / 100 := Complex.sin_bound hw
    have hsplit : Complex.sin w - w = (Complex.sin w - (w - w ^ 3 / 6)) - w ^ 3 / 6 := by ring
    have hw3_nonneg : 0 ≤ ‖w‖ ^ 3 := by positivity
    have hw5 : ‖w‖ ^ 5 ≤ ‖w‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg w) hw (by norm_num)
    have hnum : ‖Complex.sin w - w‖ ≤ ‖w‖ ^ 3 := by
      calc
        ‖Complex.sin w - w‖ ≤ ‖Complex.sin w - (w - w ^ 3 / 6)‖ + ‖w ^ 3 / 6‖ := by
          rw [hsplit]; exact norm_sub_le _ _
        _ ≤ ‖w‖ ^ 5 / 100 + ‖w‖ ^ 3 / 6 := by gcongr; simp
        _ ≤ ‖w‖ ^ 3 := by linarith
    rw [hdiv, norm_div, div_le_iff₀ hpos]
    exact hnum.trans_eq (by ring)

private noncomputable def hFactor (c z : ℂ) : ℂ :=
  (1 - z ^ 2 / c ^ 2) * sincC (((2 / ‖c‖ : ℝ) : ℂ) * z) ^ 3

private lemma differentiable_hFactor (c : ℂ) : Differentiable ℂ (hFactor c) := by
  intro z
  unfold hFactor
  have hs : DifferentiableAt ℂ (fun w : ℂ ↦ sincC (((2 / ‖c‖ : ℝ) : ℂ) * w)) z :=
    (differentiable_sincC _).comp z (differentiableAt_id.const_mul _)
  fun_prop

private lemma hFactor_zero_right (c : ℂ) : hFactor c 0 = 1 := by simp [hFactor, sincC_zero]

private lemma sinc_two_mul_le_of_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.sinc (2 * u)| ≤ 1 - u ^ 2 / 2 := by
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · simp
  · have hu_abs : |u| ≤ 1 := by rwa [abs_of_pos hupos]
    have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_le_one hupos hu1
    have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_le_one hu_abs
    have hsinc_eq : Real.sinc (2 * u) = (Real.sin u / u) * Real.cos u := by
      rw [Real.sinc_of_ne_zero (by positivity), Real.sin_two_mul]; field_simp [hupos.ne']
    rw [abs_of_pos (hsinc_eq ▸ mul_pos (div_pos hsin_pos hupos) hcos_pos), hsinc_eq]
    have hsb := (abs_sub_le_iff.mp (Real.sin_bound hu_abs)).1
    have hcb := (abs_sub_le_iff.mp (Real.cos_bound hu_abs)).1
    rw [abs_of_pos hupos] at hsb hcb
    have hu4 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
    have hsin_div : Real.sin u / u ≤ 1 - (23 / 150) * u ^ 2 := by
      rw [div_le_iff₀ hupos]
      have hu5 : u ^ 5 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
      have hu3_nonneg : 0 ≤ u ^ 3 := by positivity
      have hrhs : (1 - (23 / 150) * u ^ 2) * u = u - (23 / 150) * u ^ 3 := by ring
      rw [hrhs]; linarith
    have hcos_le : Real.cos u ≤ 1 - (43 / 96) * u ^ 2 := by linarith
    have hu_sq_le : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
    have h1_nonneg : 0 ≤ 1 - (23 / 150) * u ^ 2 := by linarith
    refine (mul_le_mul hsin_div hcos_le hcos_pos.le h1_nonneg).trans ?_
    have hdiff : (1 - u ^ 2 / 2) - (1 - (23 / 150) * u ^ 2) * (1 - (43 / 96) * u ^ 2) =
        u ^ 2 * (1458 - 989 * u ^ 2) / 14400 := by ring
    have hpos_diff : 0 ≤ u ^ 2 * (1458 - 989 * u ^ 2) / 14400 :=
      div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (by norm_num)
    linarith

private lemma norm_hFactor_ofReal_le_one {c : ℂ} (hc : c ≠ 0) (x : ℝ) :
    ‖hFactor c (x : ℂ)‖ ≤ 1 := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set u : ℝ := |x| / ‖c‖
  have hu0 : 0 ≤ u := by positivity
  have h1 : ‖1 - (x : ℂ) ^ 2 / c ^ 2‖ ≤ 1 + u ^ 2 := by
    calc
      ‖1 - (x : ℂ) ^ 2 / c ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ) ^ 2 / c ^ 2‖ := norm_sub_le _ _
      _ = 1 + |x| ^ 2 / ‖c‖ ^ 2 := by simp [Complex.norm_real]
      _ = 1 + u ^ 2 := by dsimp [u]; ring
  have hsinc_norm : ‖sincC (((2 / ‖c‖ : ℝ) : ℂ) * (x : ℂ))‖ = |Real.sinc (2 * u)| := by
    rw [← Complex.ofReal_mul, sincC_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have habs : |2 / ‖c‖ * x| = 2 * u := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / ‖c‖)]; dsimp [u]; ring
    rcases le_total 0 (2 / ‖c‖ * x) with hnn | hnp
    · rw [← habs, abs_of_nonneg hnn]
    · rw [← habs, abs_of_nonpos hnp, Real.sinc_neg]
  have hpow3 : |Real.sinc (2 * u)| ^ 3 ≤ |Real.sinc (2 * u)| ^ 2 :=
    pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sinc_le_one _) (by norm_num)
  have hmain : ‖hFactor c (x : ℂ)‖ ≤ (1 + u ^ 2) * |Real.sinc (2 * u)| ^ 2 := by
    rw [hFactor, norm_mul, norm_pow, hsinc_norm]
    exact mul_le_mul h1 hpow3 (by positivity) (by positivity)
  refine hmain.trans ?_
  rcases le_or_gt 1 u with hu_ge | hu_lt
  · have h2u_pos : 0 < 2 * u := by positivity
    have hinv : |Real.sinc (2 * u)| ≤ 1 / (2 * u) := by
      rw [Real.sinc_of_ne_zero h2u_pos.ne', abs_div, abs_of_pos h2u_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) h2u_pos.le
    have hsq : |Real.sinc (2 * u)| ^ 2 ≤ 1 / (4 * u ^ 2) :=
      (pow_le_pow_left₀ (abs_nonneg _) hinv 2).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]; nlinarith
  · have hsmall := sinc_two_mul_le_of_le_one hu0 hu_lt.le
    have hsq : |Real.sinc (2 * u)| ^ 2 ≤ (1 - u ^ 2 / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsmall 2
    have hu_sq_le : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu_lt.le
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans ?_
    have hident : 1 - (1 + u ^ 2) * (1 - u ^ 2 / 2) ^ 2 = u ^ 4 * (3 - u ^ 2) / 4 := by ring
    have hpos_rem : 0 ≤ u ^ 4 * (3 - u ^ 2) / 4 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
    linarith

private lemma norm_prod_hFactor_ofReal_le_one {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (K : ℕ) (x : ℝ) :
    ‖∏ k ∈ Finset.range K, hFactor (γ (N₀ + k)) (x : ℂ)‖ ≤ 1 := by
  calc
    ‖∏ k ∈ Finset.range K, hFactor (γ (N₀ + k)) (x : ℂ)‖
      ≤ ∏ k ∈ Finset.range K, ‖hFactor (γ (N₀ + k)) (x : ℂ)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ _k ∈ Finset.range K, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦
          norm_hFactor_ofReal_le_one (hγ_ne _ (Nat.le_add_right N₀ k)) x
    _ = 1 := Finset.prod_const_one

private lemma norm_hFactor_sub_one_le {c z : ℂ} {R : ℝ} (hc : c ≠ 0) (hR : 0 < R)
    (hz : ‖z‖ ≤ R) (hcR : 2 * R ≤ ‖c‖) :
    ‖hFactor c z - 1‖ ≤ 36 * R ^ 2 * (1 / ‖c‖) ^ 2 := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set w : ℂ := ((2 / ‖c‖ : ℝ) : ℂ) * z
  have hw_norm : ‖w‖ = 2 * ‖z‖ / ‖c‖ := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 / ‖c‖)]
    ring
  have hw1 : ‖w‖ ≤ 1 := by rw [hw_norm, div_le_one hc_pos]; linarith
  have hs1 : ‖sincC w - 1‖ ≤ ‖w‖ ^ 2 := norm_sincC_sub_one_le hw1
  have hs_norm : ‖sincC w‖ ≤ 2 := by
    have htri : ‖sincC w‖ ≤ ‖(1 : ℂ)‖ + ‖sincC w - 1‖ := norm_le_insert' (sincC w) 1
    have hw_sq : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1
    rw [norm_one] at htri; linarith
  have hcube : ‖sincC w ^ 3 - 1‖ ≤ 7 * ‖w‖ ^ 2 := by
    have hfac : sincC w ^ 3 - 1 = (sincC w - 1) * (sincC w ^ 2 + sincC w + 1) := by ring
    have hquad : ‖sincC w ^ 2 + sincC w + 1‖ ≤ 7 := by
      calc
        ‖sincC w ^ 2 + sincC w + 1‖ ≤ ‖sincC w ^ 2 + sincC w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖sincC w‖ ^ 2 + ‖sincC w‖ + 1 := by
          rw [norm_one, ← norm_pow]; gcongr; exact norm_add_le _ _
        _ ≤ 2 ^ 2 + 2 + 1 := by nlinarith [norm_nonneg (sincC w)]
        _ = 7 := by norm_num
    rw [hfac, norm_mul]
    exact (mul_le_mul hs1 hquad (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsplit : hFactor c z - 1 = (sincC w ^ 3 - 1) - (z ^ 2 / c ^ 2) * sincC w ^ 3 := by
    dsimp [hFactor, w]; ring
  have hz_sq : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hw_sq_le : ‖w‖ ^ 2 ≤ 4 * R ^ 2 * (1 / ‖c‖) ^ 2 := by
    rw [hw_norm]
    calc
      (2 * ‖z‖ / ‖c‖) ^ 2 = 4 * ‖z‖ ^ 2 * (1 / ‖c‖) ^ 2 := by ring
      _ ≤ 4 * R ^ 2 * (1 / ‖c‖) ^ 2 := by gcongr
  have hzc_le : ‖(z ^ 2 / c ^ 2) * sincC w ^ 3‖ ≤ 8 * R ^ 2 * (1 / ‖c‖) ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, norm_pow, norm_pow]
    have hs3 : ‖sincC w‖ ^ 3 ≤ 8 :=
      (pow_le_pow_left₀ (norm_nonneg _) hs_norm 3).trans_eq (by norm_num)
    calc
      ‖z‖ ^ 2 / ‖c‖ ^ 2 * ‖sincC w‖ ^ 3 = ‖z‖ ^ 2 * (1 / ‖c‖) ^ 2 * ‖sincC w‖ ^ 3 := by ring
      _ ≤ R ^ 2 * (1 / ‖c‖) ^ 2 * 8 := by gcongr
      _ = 8 * R ^ 2 * (1 / ‖c‖) ^ 2 := by ring
  have hpos_term := mul_pos (sq_pos_of_pos hR) (sq_pos_of_pos (one_div_pos.mpr hc_pos))
  calc
    ‖hFactor c z - 1‖ ≤ ‖sincC w ^ 3 - 1‖ + ‖(z ^ 2 / c ^ 2) * sincC w ^ 3‖ := by
      rw [hsplit]; exact norm_sub_le _ _
    _ ≤ 7 * (4 * R ^ 2 * (1 / ‖c‖) ^ 2) + 8 * R ^ 2 * (1 / ‖c‖) ^ 2 := by
      linarith [hcube, hw_sq_le, hzc_le, hpos_term]
    _ = 36 * R ^ 2 * (1 / ‖c‖) ^ 2 := by ring

/-! ### Time-domain elementary factor `etaFactor` and convolution algebra -/

private noncomputable def fullFourierLaplace (u : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-Complex.I * z * (t : ℂ)) * u t

private lemma fourier_eq_fullFourierLaplace (u : ℝ → ℂ) (ξ : ℝ) :
    𝓕 u ξ = fullFourierLaplace u (2 * Real.pi * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, fullFourierLaplace]
  congr 1 with t; rw [smul_eq_mul]; congr 1; push_cast; ring_nf

private lemma intervalFourierLaplace_eq_fullFourierLaplace {L A : ℝ} {u : ℝ → ℂ}
    (hsupp : support u ⊆ Set.Icc (-A) A) (hAL : A ≤ L) (z : ℂ) :
    intervalFourierLaplace (-L) L u z = fullFourierLaplace u z := by
  rw [intervalFourierLaplace_apply, fullFourierLaplace]
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  have htA : t ∉ Set.Icc (-A) A := fun hmem ↦ ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  simp [Function.notMem_support.mp (fun hs ↦ htA (hsupp hs))]

private lemma integrable_cexp_mul_of_support_subset_Icc {A : ℝ} {u : ℝ → ℂ}
    (hu : Integrable u volume) (hsupp : support u ⊆ Set.Icc (-A) A) (z : ℂ) :
    Integrable (fun t : ℝ ↦ Complex.exp (-Complex.I * z * (t : ℂ)) * u t) volume := by
  refine (hu.norm.const_mul (Real.exp (‖z‖ * A))).mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hu.aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    by_cases ht : u t = 0
    · simp [ht]
    · have habs : |t| ≤ A := abs_le.mpr (hsupp (Function.mem_support.mpr ht))
      rw [norm_mul]; gcongr
      calc
        ‖Complex.exp (-Complex.I * z * (t : ℂ))‖
          ≤ Real.exp ‖-Complex.I * z * (t : ℂ)‖ := Complex.norm_exp_le_exp_norm _
        _ = Real.exp (‖z‖ * |t|) := by simp [Complex.norm_real]
        _ ≤ Real.exp (‖z‖ * A) := by gcongr

private lemma fullFourierLaplace_const_mul (c : ℂ) (u : ℝ → ℂ) (z : ℂ) :
    fullFourierLaplace (fun t ↦ c * u t) z = c * fullFourierLaplace u z := by
  dsimp [fullFourierLaplace]
  simp_rw [← mul_assoc, mul_comm (Complex.exp _) c, mul_assoc]
  exact MeasureTheory.integral_const_mul c _

private lemma fullFourierLaplace_add {A B : ℝ} {u v : ℝ → ℂ}
    (hu : Integrable u volume) (hsu : support u ⊆ Set.Icc (-A) A)
    (hv : Integrable v volume) (hsv : support v ⊆ Set.Icc (-B) B) (z : ℂ) :
    fullFourierLaplace (fun t ↦ u t + v t) z =
      fullFourierLaplace u z + fullFourierLaplace v z := by
  dsimp [fullFourierLaplace]; simp_rw [mul_add]
  exact MeasureTheory.integral_add
    (integrable_cexp_mul_of_support_subset_Icc hu hsu z)
    (integrable_cexp_mul_of_support_subset_Icc hv hsv z)

private lemma fullFourierLaplace_sub_right (u : ℝ → ℂ) (a : ℝ) (z : ℂ) :
    fullFourierLaplace (fun t ↦ u (t - a)) z =
      Complex.exp (-Complex.I * z * (a : ℂ)) * fullFourierLaplace u z := by
  dsimp [fullFourierLaplace]
  have hshift := MeasureTheory.integral_sub_right_eq_self
    (fun s : ℝ ↦ Complex.exp (-Complex.I * z * (((s + a : ℝ) : ℂ))) * u s) a (μ := volume)
  simp only [sub_add_cancel] at hshift
  rw [hshift, ← MeasureTheory.integral_const_mul]
  congr 1 with s; rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring

private lemma support_convolution_subset_Icc {A B : ℝ} {u v : ℝ → ℂ}
    (hu : support u ⊆ Set.Icc (-A) A) (hv : support v ⊆ Set.Icc (-B) B) :
    support (u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] v) ⊆ Set.Icc (-(A + B)) (A + B) := by
  refine (support_convolution_subset _).trans ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨by linarith [(hu hx).1, (hv hy).1], by linarith [(hu hx).2, (hv hy).2]⟩

private lemma fullFourierLaplace_convolution {A B : ℝ} {u v : ℝ → ℂ}
    (hu : Integrable u volume) (hsu : support u ⊆ Set.Icc (-A) A)
    (hv : Integrable v volume) (hsv : support v ⊆ Set.Icc (-B) B) (z : ℂ) :
    fullFourierLaplace (u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] v) z =
      fullFourierLaplace u z * fullFourierLaplace v z := by
  let uz : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * z * (t : ℂ)) * u t
  let vz : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * z * (t : ℂ)) * v t
  have huz : Integrable uz volume := integrable_cexp_mul_of_support_subset_Icc hu hsu z
  have hvz : Integrable vz volume := integrable_cexp_mul_of_support_subset_Icc hv hsv z
  have hconv_eq : (uz ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] vz) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * z * (t : ℂ)) *
        (u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] v) t := by
    ext (t : ℝ)
    simp only [convolution_def, ContinuousLinearMap.mul_apply', uz, vz,
      ← MeasureTheory.integral_const_mul]
    congr 1 with s
    have hts : (t : ℂ) = (s : ℂ) + ((t - s : ℝ) : ℂ) := by push_cast; ring
    conv_rhs => rw [hts, mul_add, Complex.exp_add]
    ring
  have hf0 := Real.fourier_mul_convolution_eq huz hvz (0 : ℝ)
  have hzero : ∀ w : ℝ → ℂ, 𝓕 w (0 : ℝ) = ∫ t : ℝ, w t := fun w ↦ by simp [Real.fourier_real_eq]
  rw [hzero, hzero, hzero, hconv_eq] at hf0
  exact hf0

private noncomputable def box1 (δ : ℝ) : ℝ → ℂ := Set.indicator (Set.Icc (-δ) δ) (fun _ ↦ 1)

private lemma integrable_box1 (δ : ℝ) : Integrable (box1 δ) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))

private lemma support_box1_subset (δ : ℝ) : support (box1 δ) ⊆ Set.Icc (-δ) δ :=
  support_indicator_subset

private lemma fullFourierLaplace_box1 {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    fullFourierLaplace (box1 δ) z = 2 * (δ : ℂ) * sincC ((δ : ℂ) * z) := by
  have hind : (fun t : ℝ ↦ Complex.exp (-Complex.I * z * (t : ℂ)) * box1 δ t) =
      Set.indicator (Set.Icc (-δ) δ) (fun t : ℝ ↦ Complex.exp (-Complex.I * z * (t : ℂ))) := by
    ext t; by_cases ht : t ∈ Set.Icc (-δ) δ <;> simp [box1, ht]
  rw [fullFourierLaplace, hind, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  by_cases hz : z = 0
  · subst hz; simp [sincC_zero]; ring
  · set a : ℂ := -Complex.I * z
    have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
    have hderiv : ∀ t ∈ Set.uIcc (-δ) δ,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (a * (s : ℂ)) / a)
          (Complex.exp (-Complex.I * z * (t : ℂ))) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ a * (s : ℂ)) a t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
      have hd2 := hd1.cexp.div_const a
      rw [mul_div_cancel_right₀ _ ha] at hd2
      simpa [a] using hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hw : (δ : ℂ) * z ≠ 0 := mul_ne_zero hδc hz
    rw [sincC_of_ne_zero hw, Complex.sin]
    have hexp1 : a * (δ : ℂ) = -((δ : ℂ) * z) * Complex.I := by dsimp [a]; ring
    have hexp2 : a * ((-δ : ℝ) : ℂ) = ((δ : ℂ) * z) * Complex.I := by dsimp [a]; push_cast; ring
    rw [hexp1, hexp2]; dsimp [a]
    field_simp [hz, Complex.I_ne_zero, hδc]
    rw [Complex.I_sq]; ring

private noncomputable def boxFn (δ : ℝ) : ℝ → ℂ := fun t ↦ ((2 * (δ : ℂ))⁻¹) * box1 δ t

private noncomputable def bSpline3 (δ : ℝ) : ℝ → ℂ :=
  (boxFn δ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] boxFn δ)
    ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] boxFn δ

private noncomputable def secondDiffBox (δ : ℝ) : ℝ → ℂ :=
  fun t ↦ ((8 * (δ : ℂ) ^ 3)⁻¹) *
    ((box1 δ (t - (-2 * δ)) + (-2 : ℂ) * box1 δ t) + box1 δ (t - 2 * δ))

private noncomputable def etaFactor (c : ℂ) : ℝ → ℂ :=
  let δ : ℝ := 2 / ‖c‖
  fun t ↦ bSpline3 δ t + (c ^ 2)⁻¹ * secondDiffBox δ t

private lemma integrable_secondDiffBox (δ : ℝ) : Integrable (secondDiffBox δ) volume := by
  unfold secondDiffBox
  exact (((((integrable_box1 δ).comp_sub_right (-2 * δ)).add
    ((integrable_box1 δ).const_mul (-2))).add
    ((integrable_box1 δ).comp_sub_right (2 * δ))).const_mul _)

private lemma support_secondDiffBox_subset {δ : ℝ} (hδ : 0 < δ) :
    support (secondDiffBox δ) ⊆ Set.Icc (-(3 * δ)) (3 * δ) := by
  intro t ht
  by_contra hnot
  have h1 : box1 δ (t - (-2 * δ)) = 0 :=
    indicator_of_notMem (fun hm ↦ hnot ⟨by linarith [hm.1], by linarith [hm.2]⟩) _
  have h2 : box1 δ t = 0 :=
    indicator_of_notMem (fun hm ↦ hnot ⟨by linarith [hm.1, hδ], by linarith [hm.2, hδ]⟩) _
  have h3 : box1 δ (t - 2 * δ) = 0 :=
    indicator_of_notMem (fun hm ↦ hnot ⟨by linarith [hm.1], by linarith [hm.2]⟩) _
  apply ht
  dsimp [secondDiffBox]
  rw [h1, h2, h3]
  ring

private lemma integrable_etaFactor (c : ℂ) : Integrable (etaFactor c) volume := by
  dsimp [etaFactor]
  set δ : ℝ := 2 / ‖c‖
  have hbox : Integrable (boxFn δ) volume := (integrable_box1 δ).const_mul _
  have hb3 : Integrable (bSpline3 δ) volume :=
    (hbox.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hbox).integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) hbox
  exact hb3.add ((integrable_secondDiffBox δ).const_mul _)

private lemma support_etaFactor_subset {c : ℂ} (hc : c ≠ 0) :
    support (etaFactor c) ⊆ Set.Icc (-(6 / ‖c‖)) (6 / ‖c‖) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set δ : ℝ := 2 / ‖c‖
  have hδ : 0 < δ := by positivity
  have h3δ : 3 * δ = 6 / ‖c‖ := by dsimp [δ]; ring
  have hsupp_boxFn : support (boxFn δ) ⊆ Set.Icc (-δ) δ :=
    (support_mul_subset_right _ _).trans (support_box1_subset δ)
  have hsupp_b2 := support_convolution_subset_Icc hsupp_boxFn hsupp_boxFn
  have hsupp_b3 : support (bSpline3 δ) ⊆ Set.Icc (-(3 * δ)) (3 * δ) :=
    (support_convolution_subset_Icc hsupp_b2 hsupp_boxFn).trans fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsupp_sd := support_secondDiffBox_subset hδ
  intro t ht
  rw [← h3δ]
  by_contra hnot
  have hb0 : bSpline3 δ t = 0 := notMem_support.mp (fun hm ↦ hnot (hsupp_b3 hm))
  have hd0 : secondDiffBox δ t = 0 := notMem_support.mp (fun hm ↦ hnot (hsupp_sd hm))
  exact ht (by simp [etaFactor, δ, hb0, hd0])

private lemma fullFourierLaplace_etaFactor {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    fullFourierLaplace (etaFactor c) z = hFactor c z := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set δ : ℝ := 2 / ‖c‖
  have hδ : 0 < δ := by positivity
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hbox_int : Integrable (boxFn δ) volume := (integrable_box1 δ).const_mul _
  have hbox_supp : support (boxFn δ) ⊆ Set.Icc (-δ) δ :=
    (support_mul_subset_right _ _).trans (support_box1_subset δ)
  have hbox_fl : fullFourierLaplace (boxFn δ) z = sincC ((δ : ℂ) * z) := by
    unfold boxFn; rw [fullFourierLaplace_const_mul, fullFourierLaplace_box1 hδ]; field_simp [hδc]
  have hb2_int := hbox_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hbox_int
  have hb2_supp := support_convolution_subset_Icc hbox_supp hbox_supp
  have hb3_int : Integrable (bSpline3 δ) volume :=
    hb2_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hbox_int
  have hb3_supp : support (bSpline3 δ) ⊆ Set.Icc (-(3 * δ)) (3 * δ) :=
    (support_convolution_subset_Icc hb2_supp hbox_supp).trans fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb3_fl : fullFourierLaplace (bSpline3 δ) z = sincC ((δ : ℂ) * z) ^ 3 := by
    unfold bSpline3
    rw [fullFourierLaplace_convolution hb2_int hb2_supp hbox_int hbox_supp,
      fullFourierLaplace_convolution hbox_int hbox_supp hbox_int hbox_supp, hbox_fl]; ring
  let up : ℝ → ℂ := fun t ↦ box1 δ (t - (-2 * δ))
  let umid : ℝ → ℂ := fun t ↦ (-2 : ℂ) * box1 δ t
  let um : ℝ → ℂ := fun t ↦ box1 δ (t - 2 * δ)
  have hup_int : Integrable up volume := (integrable_box1 δ).comp_sub_right (-2 * δ)
  have humid_int : Integrable umid volume := (integrable_box1 δ).const_mul (-2)
  have hum_int : Integrable um volume := (integrable_box1 δ).comp_sub_right (2 * δ)
  have hupm_int : Integrable (fun s ↦ up s + umid s) volume := hup_int.add humid_int
  have hsupp_p : support up ⊆ Set.Icc (-(3 * δ)) (3 * δ) := fun t ht ↦
    ⟨by linarith [(support_box1_subset δ ht).1], by linarith [(support_box1_subset δ ht).2]⟩
  have hsupp_m : support um ⊆ Set.Icc (-(3 * δ)) (3 * δ) := fun t ht ↦
    ⟨by linarith [(support_box1_subset δ ht).1], by linarith [(support_box1_subset δ ht).2]⟩
  have hsupp_mid : support umid ⊆ Set.Icc (-δ) δ :=
    (support_mul_subset_right _ _).trans (support_box1_subset δ)
  have hsupp_pm : support (fun t ↦ up t + umid t) ⊆ Set.Icc (-(3 * δ)) (3 * δ) := by
    intro t ht
    by_contra hnot
    have h1 : up t = 0 := notMem_support.mp (fun hm ↦ hnot (hsupp_p hm))
    have h2 : umid t = 0 := notMem_support.mp fun hm ↦
      hnot ⟨by linarith [(hsupp_mid hm).1, hδ], by linarith [(hsupp_mid hm).2, hδ]⟩
    change up t + umid t ≠ 0 at ht
    rw [h1, h2, add_zero] at ht
    exact ht rfl
  have hsd_fl : fullFourierLaplace (secondDiffBox δ) z = -(z ^ 2) * sincC ((δ : ℂ) * z) ^ 3 := by
    have hsd_def : secondDiffBox δ =
        fun t ↦ ((8 * (δ : ℂ) ^ 3)⁻¹) * ((fun s ↦ up s + umid s) t + um t) := rfl
    rw [hsd_def, fullFourierLaplace_const_mul,
      fullFourierLaplace_add hupm_int hsupp_pm hum_int hsupp_m,
      fullFourierLaplace_add hup_int hsupp_p humid_int hsupp_mid]
    dsimp [up, umid, um]
    rw [fullFourierLaplace_const_mul, fullFourierLaplace_sub_right, fullFourierLaplace_sub_right,
      fullFourierLaplace_box1 hδ]
    set w : ℂ := (δ : ℂ) * z
    have htrig : Complex.exp (-Complex.I * z * ((-2 * δ : ℝ) : ℂ)) + (-2 : ℂ) +
        Complex.exp (-Complex.I * z * ((2 * δ : ℝ) : ℂ)) = -4 * Complex.sin w ^ 2 := by
      have he1 : -Complex.I * z * ((-2 * δ : ℝ) : ℂ) = w * Complex.I + w * Complex.I := by
        dsimp [w]; push_cast; ring
      have he2 : -Complex.I * z * ((2 * δ : ℝ) : ℂ) = (-w * Complex.I) + (-w * Complex.I) := by
        dsimp [w]; push_cast; ring
      have hprod : Complex.exp (w * Complex.I) * Complex.exp (-w * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      have hsq : -4 * Complex.sin w ^ 2 =
          (Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) ^ 2 := by
        rw [Complex.sin, div_pow, mul_pow, Complex.I_sq]; ring
      rw [he1, he2, Complex.exp_add, Complex.exp_add, hsq, ← mul_one (-2 : ℂ), ← hprod]; ring
    have hcomb : (Complex.exp (-Complex.I * z * ((-2 * δ : ℝ) : ℂ)) * (2 * (δ : ℂ) * sincC w) +
        (-2 : ℂ) * (2 * (δ : ℂ) * sincC w)) +
        Complex.exp (-Complex.I * z * ((2 * δ : ℝ) : ℂ)) * (2 * (δ : ℂ) * sincC w) =
        (Complex.exp (-Complex.I * z * ((-2 * δ : ℝ) : ℂ)) + (-2 : ℂ) +
          Complex.exp (-Complex.I * z * ((2 * δ : ℝ) : ℂ))) * (2 * (δ : ℂ) * sincC w) := by ring
    rw [hcomb, htrig, ← mul_sincC w]; dsimp [w]; field_simp [hδc]; ring
  change fullFourierLaplace (fun t ↦ bSpline3 δ t + (c ^ 2)⁻¹ * secondDiffBox δ t) z = hFactor c z
  have hsupp_csd : support (fun t ↦ (c ^ 2)⁻¹ * secondDiffBox δ t) ⊆ Set.Icc (-(3 * δ)) (3 * δ) :=
    (support_mul_subset_right _ _).trans (support_secondDiffBox_subset hδ)
  rw [fullFourierLaplace_add hb3_int hb3_supp ((integrable_secondDiffBox δ).const_mul _) hsupp_csd,
    fullFourierLaplace_const_mul, hb3_fl, hsd_fl, hFactor]
  dsimp [δ]; field_simp [hc]; ring

/-! ### Helper for finite products of entire functions and infinite tail product `tailProd` -/

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, Differentiable ℂ (F i)) :
    Differentiable ℂ (fun z ↦ ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a s, F i z) =
        fun z ↦ F a z * ∏ i ∈ s, F i z := funext fun _ ↦ Finset.prod_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private noncomputable def tailProd (γ : ℕ → ℂ) (N₀ m : ℕ) (z : ℂ) : ℂ :=
  ∏' k : ℕ, hFactor (γ (N₀ + m + k)) z

private lemma summable_inv_norm_sq_shift {γ : ℕ → ℂ} (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    (N : ℕ) : Summable (fun k : ℕ ↦ (1 / ‖γ (N + k)‖) ^ 2) := by
  have hshift : Summable (fun k : ℕ ↦ 1 / ‖γ (N + k)‖) := by
    simpa [add_comm] using (summable_nat_add_iff N).mpr hsum
  have hle : ∀ᶠ k in atTop, ‖(1 / ‖γ (N + k)‖) ^ 2‖ ≤ 1 / ‖γ (N + k)‖ := by
    filter_upwards [hshift.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)] with k hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ 1 / ‖γ (N + k)‖ := by positivity
    nlinarith
  exact hshift.of_norm_bounded_eventually (Nat.cofinite_eq_atTop ▸ hle)

private lemma eventually_two_mul_le_norm_shift {γ : ℕ → ℂ} {N : ℕ}
    (hγ_ne : ∀ n ≥ N, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ k in atTop, 2 * R ≤ ‖γ (N + k)‖ := by
  have hshift : Summable (fun k : ℕ ↦ 1 / ‖γ (N + k)‖) := by
    simpa [add_comm] using (summable_nat_add_iff N).mpr hsum
  have hpos : 0 < 1 / (2 * R) := by positivity
  filter_upwards [hshift.tendsto_atTop_zero.eventually (gt_mem_nhds hpos)] with k hk
  have hc_pos : 0 < ‖γ (N + k)‖ := norm_pos_iff.mpr (hγ_ne (N + k) (Nat.le_add_right N k))
  rw [one_div_lt hc_pos (by positivity), one_div_one_div] at hk
  exact hk.le

private lemma multipliable_hFactor_shift {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    (m : ℕ) (z : ℂ) :
    Multipliable (fun k : ℕ ↦ hFactor (γ (N₀ + m + k)) z) := by
  set R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hN : ∀ n ≥ N₀ + m, γ n ≠ 0 := fun n hn ↦ hγ_ne n (by omega)
  have hu : Summable (fun k : ℕ ↦ 36 * R ^ 2 * (1 / ‖γ (N₀ + m + k)‖) ^ 2) :=
    (summable_inv_norm_sq_shift hsum (N₀ + m)).mul_left (36 * R ^ 2)
  have hbd : ∀ᶠ k in atTop,
      ‖hFactor (γ (N₀ + m + k)) z - 1‖ ≤ 36 * R ^ 2 * (1 / ‖γ (N₀ + m + k)‖) ^ 2 := by
    filter_upwards [eventually_two_mul_le_norm_shift hN hsum hR] with k hk
    exact norm_hFactor_sub_one_le (hN _ (Nat.le_add_right _ _)) hR (by dsimp [R]; linarith) hk
  have hsum_z : Summable (fun k : ℕ ↦ hFactor (γ (N₀ + m + k)) z - 1) :=
    hu.of_norm_bounded_eventually (Nat.cofinite_eq_atTop ▸ hbd)
  simpa using Complex.multipliable_one_add_of_summable hsum_z

private lemma differentiable_tailProd {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖)) (m : ℕ) :
    Differentiable ℂ (tailProd γ N₀ m) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  have hN : ∀ n ≥ N₀ + m, γ n ≠ 0 := fun n hn ↦ hγ_ne n (by omega)
  have hu : Summable (fun k : ℕ ↦ 36 * R ^ 2 * (1 / ‖γ (N₀ + m + k)‖) ^ 2) :=
    (summable_inv_norm_sq_shift hsum (N₀ + m)).mul_left (36 * R ^ 2)
  have hbd : ∀ᶠ k in atTop, ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖hFactor (γ (N₀ + m + k)) z - 1‖ ≤ 36 * R ^ 2 * (1 / ‖γ (N₀ + m + k)‖) ^ 2 := by
    filter_upwards [eventually_two_mul_le_norm_shift hN hsum hR] with k hk z hz
    exact norm_hFactor_sub_one_le (hN _ (Nat.le_add_right _ _)) hR (mem_ball_zero_iff.mp hz).le hk
  have hcts : ∀ k : ℕ, ContinuousOn (fun z ↦ hFactor (γ (N₀ + m + k)) z - 1)
      (Metric.ball (0 : ℂ) R) :=
    fun k ↦ ((differentiable_hFactor _).continuous.sub continuous_const).continuousOn
  have hp := (Summable.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball hu hbd
    hcts).tendstoLocallyUniformlyOn_finsetRange
  have hp' : TendstoLocallyUniformlyOn
      (fun K z ↦ ∏ k ∈ Finset.range K, hFactor (γ (N₀ + m + k)) z)
      (tailProd γ N₀ m) atTop (Metric.ball (0 : ℂ) R) := by
    have hcongr_l : TendstoLocallyUniformlyOn
        (fun K z ↦ ∏ k ∈ Finset.range K, hFactor (γ (N₀ + m + k)) z)
        (fun z ↦ ∏' k : ℕ, (1 + (hFactor (γ (N₀ + m + k)) z - 1)))
        atTop (Metric.ball (0 : ℂ) R) :=
      TendstoLocallyUniformlyOn.congr hp fun K z _ ↦
        Finset.prod_congr rfl fun _ _ ↦ by ring
    refine TendstoLocallyUniformlyOn.congr_right hcongr_l fun z hz ↦ ?_
    exact tendsto_nhds_unique (hcongr_l.tendsto_at hz)
      (multipliable_hFactor_shift hγ_ne hsum m z).hasProd.tendsto_prod_nat
  have hdiff_on : DifferentiableOn ℂ (tailProd γ N₀ m) (Metric.ball (0 : ℂ) R) := by
    refine hp'.differentiableOn (Eventually.of_forall fun K ↦ ?_) Metric.isOpen_ball
    exact (differentiable_finset_prod (Finset.range K)
      (fun k z ↦ hFactor (γ (N₀ + m + k)) z) (fun k _ ↦ differentiable_hFactor _)).differentiableOn
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  exact hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)

private lemma tailProd_zero {γ : ℕ → ℂ} (N₀ m : ℕ) : tailProd γ N₀ m 0 = 1 := by
  simp [tailProd, hFactor_zero_right]

private lemma norm_tailProd_ofReal_le_one {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖)) (x : ℝ) :
    ‖tailProd γ N₀ 0 (x : ℂ)‖ ≤ 1 := by
  have hm := multipliable_hFactor_shift hγ_ne hsum 0 (x : ℂ)
  refine le_of_tendsto' hm.hasProd.tendsto_prod_nat.norm fun K ↦ ?_
  have hidx : (∏ k ∈ Finset.range K, hFactor (γ (N₀ + 0 + k)) (x : ℂ)) =
      ∏ k ∈ Finset.range K, hFactor (γ (N₀ + k)) (x : ℂ) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [Nat.add_zero]
  rw [hidx]
  exact norm_prod_hFactor_ofReal_le_one hγ_ne K x

private lemma tailProd_zero_eq_prod_mul {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    (M₁ : ℕ) (z : ℂ) :
    tailProd γ N₀ 0 z =
      (∏ k ∈ Finset.range M₁, hFactor (γ (N₀ + k)) z) * tailProd γ N₀ M₁ z := by
  have hm : Multipliable (fun n : ℕ ↦ hFactor (γ (N₀ + (n + M₁))) z) :=
    (multipliable_hFactor_shift hγ_ne hsum M₁ z).congr fun n ↦ by congr 2; omega
  have hsplit := (Multipliable.prod_mul_tprod_nat_mul'
    (f := fun k : ℕ ↦ hFactor (γ (N₀ + k)) z) (k := M₁) hm).symm
  have hlhs : tailProd γ N₀ 0 z = ∏' k : ℕ, hFactor (γ (N₀ + k)) z :=
    tprod_congr fun k ↦ by rw [Nat.add_zero]
  have hrhs : (∏' i : ℕ, hFactor (γ (N₀ + (i + M₁))) z) = tailProd γ N₀ M₁ z :=
    tprod_congr fun i ↦ by congr 2; omega
  rw [hlhs, hsplit, hrhs]

/-! ### Schwartz bump, iterated convolutions, and Fourier inversion limit -/

private noncomputable def bumpOfHalfWidth (L : ℝ) (hL : 0 < L) : ContDiffBump (0 : ℝ) :=
  ⟨L / 8, L / 4, by positivity, by linarith⟩

private noncomputable def psiSchwartz (L : ℝ) (hL : 0 < L) : SchwartzMap ℝ ℂ :=
  ((bumpOfHalfWidth L hL).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bumpOfHalfWidth L hL).contDiff)

private lemma support_psiSchwartz_subset {L : ℝ} (hL : 0 < L) :
    support (psiSchwartz L hL : ℝ → ℂ) ⊆ Set.Icc (-(L / 4)) (L / 4) := by
  intro t ht
  have hbt : bumpOfHalfWidth L hL t ≠ 0 := fun h0 ↦
    ht (by change ((bumpOfHalfWidth L hL t : ℝ) : ℂ) = 0; simp [h0])
  have hmem : t ∈ support (bumpOfHalfWidth L hL) := mem_support.mpr hbt
  rw [(bumpOfHalfWidth L hL).support_eq, Metric.mem_ball, dist_zero_right,
    Real.norm_eq_abs] at hmem
  change |t| < L / 4 at hmem
  exact abs_le.mp hmem.le

private lemma fullFourierLaplace_psiSchwartz_zero_ne_zero {L : ℝ} (hL : 0 < L) :
    fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) 0 ≠ 0 := by
  have heq : fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) 0 =
      ((∫ t : ℝ, bumpOfHalfWidth L hL t : ℝ) : ℂ) := by
    dsimp [fullFourierLaplace]
    simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul]
    exact integral_ofReal
  rw [heq]
  exact Complex.ofReal_ne_zero.mpr (bumpOfHalfWidth L hL).integral_pos.ne'

private noncomputable def suppRad (γ : ℕ → ℂ) (N₀ : ℕ) (L : ℝ) (K : ℕ) : ℝ :=
  L / 4 + ∑ k ∈ Finset.range K, (6 / ‖γ (N₀ + k)‖)

private noncomputable def hSeq (γ : ℕ → ℂ) (N₀ : ℕ) (L : ℝ) (hL : 0 < L) : ℕ → ℝ → ℂ
  | 0 => psiSchwartz L hL
  | K + 1 => hSeq γ N₀ L hL K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] etaFactor (γ (N₀ + K))

private lemma suppRad_le_half {γ : ℕ → ℂ} {N₀ : ℕ} {L : ℝ}
    (hsum6 : Summable (fun k : ℕ ↦ 6 / ‖γ (N₀ + k)‖))
    (htail : (∑' k : ℕ, (6 / ‖γ (N₀ + k)‖)) ≤ L / 4) (K : ℕ) :
    suppRad γ N₀ L K ≤ L / 2 := by
  have hpart : (∑ k ∈ Finset.range K, (6 / ‖γ (N₀ + k)‖)) ≤ ∑' k : ℕ, (6 / ‖γ (N₀ + k)‖) :=
    hsum6.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
  dsimp [suppRad]; linarith

private lemma hSeq_props {γ : ℕ → ℂ} {N₀ : ℕ} (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0)
    {L : ℝ} (hL : 0 < L) (K : ℕ) :
    Continuous (hSeq γ N₀ L hL K) ∧
      Integrable (hSeq γ N₀ L hL K) volume ∧
      support (hSeq γ N₀ L hL K) ⊆ Set.Icc (-suppRad γ N₀ L K) (suppRad γ N₀ L K) ∧
      ∀ z : ℂ, fullFourierLaplace (hSeq γ N₀ L hL K) z =
        fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z *
          ∏ k ∈ Finset.range K, hFactor (γ (N₀ + k)) z := by
  induction K with
  | zero =>
    refine ⟨(psiSchwartz L hL).continuous, (psiSchwartz L hL).integrable, ?_,
      fun z ↦ by simp [hSeq]⟩
    simpa [hSeq, suppRad] using support_psiSchwartz_subset hL
  | succ K ih =>
    rcases ih with ⟨hcont, hint, hsupp, hfl⟩
    have hc_ne : γ (N₀ + K) ≠ 0 := hγ_ne (N₀ + K) (Nat.le_add_right N₀ K)
    have heta_int := integrable_etaFactor (γ (N₀ + K))
    have heta_supp := support_etaFactor_subset hc_ne
    have hcs : HasCompactSupport (hSeq γ N₀ L hL K) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
    refine ⟨hcs.continuous_convolution_left (ContinuousLinearMap.mul ℂ ℂ) hcont
        heta_int.locallyIntegrable,
      hint.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) heta_int, ?_, ?_⟩
    · refine (support_convolution_subset_Icc hsupp heta_supp).trans fun t ht ↦ ?_
      have hrad : suppRad γ N₀ L (K + 1) = suppRad γ N₀ L K + 6 / ‖γ (N₀ + K)‖ := by
        simp [suppRad, Finset.sum_range_succ, add_assoc]
      rw [hrad]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro z
      dsimp [hSeq]
      rw [fullFourierLaplace_convolution hint hsupp heta_int heta_supp z, hfl z,
        fullFourierLaplace_etaFactor hc_ne z, Finset.prod_range_succ, mul_assoc]

private lemma fourier_hSeq_eq {γ : ℕ → ℂ} {N₀ : ℕ} (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0)
    {L : ℝ} (hL : 0 < L) (K : ℕ) (ξ : ℝ) :
    𝓕 (hSeq γ N₀ L hL K) ξ =
      𝓕 (psiSchwartz L hL : ℝ → ℂ) ξ *
        ∏ k ∈ Finset.range K, hFactor (γ (N₀ + k)) (((2 * Real.pi * ξ : ℝ) : ℂ)) := by
  rw [fourier_eq_fullFourierLaplace, fourier_eq_fullFourierLaplace]
  have hcast : (2 * (Real.pi : ℂ) * (ξ : ℂ)) = (((2 * Real.pi * ξ : ℝ) : ℂ)) := by push_cast; ring
  rw [hcast]
  exact (hSeq_props hγ_ne hL K).2.2.2 (((2 * Real.pi * ξ : ℝ) : ℂ))

private lemma integrable_fourier_hSeq {γ : ℕ → ℂ} {N₀ : ℕ} (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0)
    {L : ℝ} (hL : 0 < L) (K : ℕ) :
    Integrable (𝓕 (hSeq γ N₀ L hL K)) volume := by
  have hpsi : Integrable (𝓕 (psiSchwartz L hL : ℝ → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 (psiSchwartz L hL)).integrable
  have hcont : Continuous (𝓕 (hSeq γ N₀ L hL K)) := by
    have heq : 𝓕 (hSeq γ N₀ L hL K) = fun ξ : ℝ ↦
        (𝓕 (psiSchwartz L hL)) ξ *
          ∏ k ∈ Finset.range K, hFactor (γ (N₀ + k)) (((2 * Real.pi * ξ : ℝ) : ℂ)) :=
      funext fun ξ ↦ by rw [SchwartzMap.fourier_coe]; exact fourier_hSeq_eq hγ_ne hL K ξ
    rw [heq]
    have hprod_diff := differentiable_finset_prod (Finset.range K)
      (fun k z ↦ hFactor (γ (N₀ + k)) z) (fun k _ ↦ differentiable_hFactor _)
    exact (𝓕 (psiSchwartz L hL)).continuous.mul (hprod_diff.continuous.comp (by fun_prop))
  refine hpsi.norm.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [fourier_hSeq_eq hγ_ne hL K ξ, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_prod_hFactor_ofReal_le_one hγ_ne K (2 * Real.pi * ξ))

private lemma fourierInv_fourier_hSeq {γ : ℕ → ℂ} {N₀ : ℕ} (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0)
    {L : ℝ} (hL : 0 < L) (K : ℕ) :
    𝓕⁻ (𝓕 (hSeq γ N₀ L hL K)) = hSeq γ N₀ L hL K := by
  have hp := hSeq_props hγ_ne hL K
  exact hp.1.fourierInv_fourier_eq hp.2.1 (integrable_fourier_hSeq hγ_ne hL K)

private noncomputable def freqLim (γ : ℕ → ℂ) (N₀ : ℕ) (L : ℝ) (hL : 0 < L) (ξ : ℝ) : ℂ :=
  𝓕 (psiSchwartz L hL : ℝ → ℂ) ξ * tailProd γ N₀ 0 (((2 * Real.pi * ξ : ℝ) : ℂ))

private noncomputable def hLim (γ : ℕ → ℂ) (N₀ : ℕ) (L : ℝ) (hL : 0 < L) : ℝ → ℂ :=
  𝓕⁻ (freqLim γ N₀ L hL)

private lemma continuous_freqLim {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    {L : ℝ} (hL : 0 < L) :
    Continuous (freqLim γ N₀ L hL) := by
  have heq : freqLim γ N₀ L hL = fun ξ : ℝ ↦
      (𝓕 (psiSchwartz L hL)) ξ * tailProd γ N₀ 0 (((2 * Real.pi * ξ : ℝ) : ℂ)) :=
    funext fun ξ ↦ by rw [freqLim, SchwartzMap.fourier_coe]
  rw [heq]
  exact (𝓕 (psiSchwartz L hL)).continuous.mul
    ((differentiable_tailProd hγ_ne hsum 0).continuous.comp (by fun_prop))

private lemma integrable_pow_mul_freqLim {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    {L : ℝ} (hL : 0 < L) (n : ℕ) :
    Integrable (fun ξ : ℝ ↦ ‖ξ‖ ^ n * ‖freqLim γ N₀ L hL ξ‖) volume := by
  have hpsi := (𝓕 (psiSchwartz L hL)).integrable_pow_mul volume n
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ ‖ξ‖ ^ n * ‖freqLim γ N₀ L hL ξ‖) volume :=
    ((continuous_norm.pow n).mul (continuous_freqLim hγ_ne hsum hL).norm).aestronglyMeasurable
  refine hpsi.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  have hnn : 0 ≤ ‖ξ‖ ^ n * ‖freqLim γ N₀ L hL ξ‖ := by positivity
  rw [Real.norm_of_nonneg hnn, freqLim, norm_mul, ← mul_assoc, ← SchwartzMap.fourier_coe]
  exact mul_le_of_le_one_right (by positivity)
    (norm_tailProd_ofReal_le_one hγ_ne hsum (2 * Real.pi * ξ))

private lemma integrable_freqLim {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    {L : ℝ} (hL : 0 < L) :
    Integrable (freqLim γ N₀ L hL) volume :=
  (integrable_pow_mul_freqLim hγ_ne hsum hL 0).mono'
    (continuous_freqLim hγ_ne hsum hL).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by simp)

private lemma contDiff_hLim {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ ∞ (hLim γ N₀ L hL) := by
  have hf : ContDiff ℝ ∞ (𝓕 (freqLim γ N₀ L hL)) :=
    Real.contDiff_fourier (N := ⊤) fun n _ ↦ integrable_pow_mul_freqLim hγ_ne hsum hL n
  have heq : hLim γ N₀ L hL = fun t : ℝ ↦ 𝓕 (freqLim γ N₀ L hL) (-t) :=
    funext fun t ↦ Real.fourierInv_eq_fourier_neg _ t
  rw [heq]
  exact hf.comp contDiff_neg

private lemma norm_hSeq_sub_hLim_le {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    {L : ℝ} (hL : 0 < L) (K : ℕ) (t : ℝ) :
    ‖hSeq γ N₀ L hL K t - hLim γ N₀ L hL t‖ ≤
      ∫ ξ : ℝ, ‖𝓕 (hSeq γ N₀ L hL K) ξ - freqLim γ N₀ L hL ξ‖ := by
  conv_lhs => rw [← fourierInv_fourier_hSeq hγ_ne hL K]
  dsimp [hLim]
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq,
    Real.fourier_real_eq]
  have hint1 : Integrable (fun ξ : ℝ ↦ 𝐞 (-(ξ * -t)) • 𝓕 (hSeq γ N₀ L hL K) ξ) volume :=
    (integrable_fourier_hSeq hγ_ne hL K).norm.mono'
      ((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul
        (integrable_fourier_hSeq hγ_ne hL K).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp)
  have hint2 : Integrable (fun ξ : ℝ ↦ 𝐞 (-(ξ * -t)) • freqLim γ N₀ L hL ξ) volume :=
    (integrable_freqLim hγ_ne hsum hL).norm.mono'
      ((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul
        (continuous_freqLim hγ_ne hsum hL).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp)
  rw [← MeasureTheory.integral_sub hint1 hint2]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1 with ξ
  rw [← smul_sub, Circle.norm_smul]

private lemma tendsto_errSeq_zero {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    {L : ℝ} (hL : 0 < L) :
    Tendsto (fun K : ℕ ↦ ∫ ξ : ℝ, ‖𝓕 (hSeq γ N₀ L hL K) ξ - freqLim γ N₀ L hL ξ‖)
      atTop (𝓝 0) := by
  have hpsi_int : Integrable (fun ξ : ℝ ↦ 2 * ‖(𝓕 (psiSchwartz L hL)) ξ‖) volume :=
    (𝓕 (psiSchwartz L hL)).integrable.norm.const_mul 2
  have hzero : (0 : ℝ) = ∫ _ξ : ℝ, (0 : ℝ) := by simp
  rw [hzero]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun ξ ↦ 2 * ‖(𝓕 (psiSchwartz L hL)) ξ‖) ?_ hpsi_int ?_ ?_
  · exact fun K ↦ ((integrable_fourier_hSeq hγ_ne hL K).sub
      (integrable_freqLim hγ_ne hsum hL)).norm.aestronglyMeasurable
  · refine fun K ↦ Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 : ‖𝓕 (hSeq γ N₀ L hL K) ξ‖ ≤ ‖(𝓕 (psiSchwartz L hL)) ξ‖ := by
      rw [fourier_hSeq_eq hγ_ne hL K ξ, norm_mul, ← SchwartzMap.fourier_coe]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (norm_prod_hFactor_ofReal_le_one hγ_ne K (2 * Real.pi * ξ))
    have h2 : ‖freqLim γ N₀ L hL ξ‖ ≤ ‖(𝓕 (psiSchwartz L hL)) ξ‖ := by
      dsimp [freqLim]; rw [norm_mul, ← SchwartzMap.fourier_coe]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (norm_tailProd_ofReal_le_one hγ_ne hsum (2 * Real.pi * ξ))
    exact (norm_sub_le _ _).trans (by linarith)
  · refine Eventually.of_forall fun ξ ↦ ?_
    have hm := (multipliable_hFactor_shift hγ_ne hsum 0
      (((2 * Real.pi * ξ : ℝ) : ℂ))).hasProd.tendsto_prod_nat
    have hm' : Tendsto
        (fun K : ℕ ↦ 𝓕 (psiSchwartz L hL : ℝ → ℂ) ξ *
          ∏ k ∈ Finset.range K, hFactor (γ (N₀ + k)) (((2 * Real.pi * ξ : ℝ) : ℂ)))
        atTop (𝓝 (freqLim γ N₀ L hL ξ)) := by
      simpa [freqLim, tailProd, Nat.add_zero] using hm.const_mul (𝓕 (psiSchwartz L hL : ℝ → ℂ) ξ)
    have h0 : ‖freqLim γ N₀ L hL ξ - freqLim γ N₀ L hL ξ‖ = 0 := by simp
    have hlim := (hm'.sub_const (freqLim γ N₀ L hL ξ)).norm
    rw [h0] at hlim
    exact hlim.congr fun K ↦ by rw [fourier_hSeq_eq hγ_ne hL K ξ]

private lemma tsupport_hLim_subset {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    {L : ℝ} (hL : 0 < L)
    (htail : (∑' k : ℕ, (6 / ‖γ (N₀ + k)‖)) ≤ L / 4) :
    tsupport (hLim γ N₀ L hL) ⊆ Set.Icc (-(L / 2)) (L / 2) := by
  have hsum6 : Summable (fun k : ℕ ↦ 6 / ‖γ (N₀ + k)‖) := by
    have hs : Summable (fun k : ℕ ↦ 1 / ‖γ (N₀ + k)‖) := by
      simpa [add_comm] using (summable_nat_add_iff N₀).mpr hsum
    simpa [div_eq_mul_inv] using hs.mul_left 6
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  by_contra hnot
  have hle : ∀ K : ℕ, ‖hLim γ N₀ L hL t‖ ≤
      ∫ ξ : ℝ, ‖𝓕 (hSeq γ N₀ L hL K) ξ - freqLim γ N₀ L hL ξ‖ := by
    intro K
    have hrad := suppRad_le_half hsum6 htail K
    have hnotK : t ∉ Set.Icc (-suppRad γ N₀ L K) (suppRad γ N₀ L K) := fun hm ↦
      hnot ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hzK : hSeq γ N₀ L hL K t = 0 :=
      notMem_support.mp fun hs ↦ hnotK ((hSeq_props hγ_ne hL K).2.2.1 hs)
    have hb := norm_hSeq_sub_hLim_le hγ_ne hsum hL K t
    rwa [hzK, zero_sub, norm_neg] at hb
  exact ht (norm_le_zero_iff.mp (ge_of_tendsto' (tendsto_errSeq_zero hγ_ne hsum hL) hle))

private lemma intervalFourierLaplace_hLim {γ : ℕ → ℂ} {N₀ : ℕ}
    (hγ_ne : ∀ n ≥ N₀, γ n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖))
    {L : ℝ} (hL : 0 < L)
    (htail : (∑' k : ℕ, (6 / ‖γ (N₀ + k)‖)) ≤ L / 4) (z : ℂ) :
    intervalFourierLaplace (-L) L (hLim γ N₀ L hL) z =
      fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z * tailProd γ N₀ 0 z := by
  have hsum6 : Summable (fun k : ℕ ↦ 6 / ‖γ (N₀ + k)‖) := by
    have hs : Summable (fun k : ℕ ↦ 1 / ‖γ (N₀ + k)‖) := by
      simpa [add_comm] using (summable_nat_add_iff N₀).mpr hsum
    simpa [div_eq_mul_inv] using hs.mul_left 6
  have htend1 : Tendsto (fun K : ℕ ↦ intervalFourierLaplace (-L) L (hSeq γ N₀ L hL K) z)
      atTop (𝓝 (intervalFourierLaplace (-L) L (hLim γ N₀ L hL) z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_)
      (((tendsto_errSeq_zero hγ_ne hsum hL).const_mul (Real.exp (‖z‖ * L))).mul_const
        (volume.real (Set.Icc (-L) L)) |>.trans (by simp))
    have hK_cont := (hSeq_props hγ_ne hL K).1
    have hLim_cont := (contDiff_hLim hγ_ne hsum hL).continuous
    have hi1 : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-Complex.I * z * (t : ℂ)) * hSeq γ N₀ L hL K t)
        (Set.Icc (-L) L) volume := Continuous.integrableOn_Icc (by fun_prop)
    have hi2 : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-Complex.I * z * (t : ℂ)) * hLim γ N₀ L hL t)
        (Set.Icc (-L) L) volume := Continuous.integrableOn_Icc (by fun_prop)
    rw [intervalFourierLaplace_apply, intervalFourierLaplace_apply,
      ← MeasureTheory.integral_sub hi1 hi2]
    refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun t ht ↦ ?_
    rw [← mul_sub, norm_mul]
    have habs : |t| ≤ L := abs_le.mpr ht
    have hexp : ‖Complex.exp (-Complex.I * z * (t : ℂ))‖ ≤ Real.exp (‖z‖ * L) := by
      calc
        ‖Complex.exp (-Complex.I * z * (t : ℂ))‖
          ≤ Real.exp ‖-Complex.I * z * (t : ℂ)‖ := Complex.norm_exp_le_exp_norm _
        _ = Real.exp (‖z‖ * |t|) := by simp [Complex.norm_real]
        _ ≤ Real.exp (‖z‖ * L) := by gcongr
    exact mul_le_mul hexp (norm_hSeq_sub_hLim_le hγ_ne hsum hL K t) (norm_nonneg _) (by positivity)
  have htend2 : Tendsto (fun K : ℕ ↦ intervalFourierLaplace (-L) L (hSeq γ N₀ L hL K) z)
      atTop (𝓝 (fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z * tailProd γ N₀ 0 z)) := by
    have hm := (multipliable_hFactor_shift hγ_ne hsum 0 z).hasProd.tendsto_prod_nat
    have hm' : Tendsto
        (fun K : ℕ ↦ fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z *
          ∏ k ∈ Finset.range K, hFactor (γ (N₀ + k)) z)
        atTop (𝓝 (fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z * tailProd γ N₀ 0 z)) := by
      simpa [tailProd, Nat.add_zero] using
        hm.const_mul (fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z)
    refine hm'.congr fun K ↦ ?_
    have hp := hSeq_props hγ_ne hL K
    have hrad : suppRad γ N₀ L K ≤ L := (suppRad_le_half hsum6 htail K).trans (by linarith)
    rw [intervalFourierLaplace_eq_fullFourierLaplace hp.2.2.1 hrad z, hp.2.2.2 z]
  exact tendsto_nhds_unique htend1 htend2

/-! ### Finite differential operator and multiplicity accounting -/

private noncomputable def diffOp (c : ℂ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  -Complex.I * deriv u t - c * u t

private noncomputable def applyDiffOps (γ : ℕ → ℂ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, u => u
  | n + 1, u => diffOp (γ n) (applyDiffOps γ n u)

private lemma contDiff_diffOp (c : ℂ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (diffOp c u) :=
  (contDiff_const.mul (contDiff_infty_iff_deriv.mp hu).2).sub (contDiff_const.mul hu)

private lemma tsupport_diffOp_subset (c : ℂ) (u : ℝ → ℂ) :
    tsupport (diffOp c u) ⊆ tsupport u := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_closure
  by_contra hnot
  exact ht (by simp [diffOp, image_eq_zero_of_notMem_tsupport hnot, deriv_of_notMem_tsupport hnot])

private lemma intervalFourierLaplace_diffOp {L : ℝ} (hL : 0 < L) (c : ℂ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Set.Icc (-(L / 2)) (L / 2)) (z : ℂ) :
    intervalFourierLaplace (-L) L (diffOp c u) z =
      (z - c) * intervalFourierLaplace (-L) L u z := by
  have hLe : -L ≤ L := by linarith
  have hu_cont : Continuous u := hu.continuous
  have hd_cont : Continuous (deriv u) := (contDiff_infty_iff_deriv.mp hu).2.continuous
  have hu_diff : Differentiable ℝ u := (contDiff_infty_iff_deriv.mp hu).1
  have hu_negL : u (-L) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hsupp hm).1]
  have hu_posL : u L = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hsupp hm).2]
  let e : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * z * (t : ℂ))
  let e' : ℝ → ℂ := fun t ↦ (-Complex.I * z) * e t
  have he_deriv : ∀ t ∈ Set.uIcc (-L) L, HasDerivAt e (e' t) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ (-Complex.I * z) * (s : ℂ)) (-Complex.I * z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * z)
    simpa [e, e', mul_comm, mul_left_comm, mul_assoc] using hd1.cexp
  have hu_deriv : ∀ t ∈ Set.uIcc (-L) L, HasDerivAt u (deriv u t) t :=
    fun t _ ↦ (hu_diff t).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul he_deriv hu_deriv
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hd_cont.intervalIntegrable _ _)
  rw [hu_posL, hu_negL, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hibp' : (∫ t in (-L)..L, e t * deriv u t) = (Complex.I * z) * ∫ t in (-L)..L, e t * u t := by
    rw [hibp]
    have he'_mul : (fun x : ℝ ↦ e' x * u x) = fun x : ℝ ↦ (-Complex.I * z) * (e x * u x) :=
      funext fun x ↦ mul_assoc (-Complex.I * z) (e x) (u x)
    rw [he'_mul, intervalIntegral.integral_const_mul]
    ring
  rw [intervalFourierLaplace_apply, intervalFourierLaplace_apply,
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hLe, ← intervalIntegral.integral_of_le hLe]
  have hlin : (fun t : ℝ ↦ e t * diffOp c u t) =
      fun t : ℝ ↦ (-Complex.I) * (e t * deriv u t) - c * (e t * u t) :=
    funext fun t ↦ by dsimp [diffOp]; ring
  change (∫ t in (-L)..L, e t * diffOp c u t) = (z - c) * ∫ t in (-L)..L, e t * u t
  rw [hlin, intervalIntegral.integral_sub
      (((Continuous.intervalIntegrable (by fun_prop) _ _).mul_continuousOn
        hd_cont.continuousOn).const_mul (-Complex.I))
      (((Continuous.intervalIntegrable (by fun_prop) _ _).mul_continuousOn
        hu_cont.continuousOn).const_mul c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp']
  linear_combination -(z * ∫ t in (-L)..L, e t * u t) * Complex.I_sq

private lemma applyDiffOps_props (γ : ℕ → ℂ) {L : ℝ} (hL : 0 < L) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Set.Icc (-(L / 2)) (L / 2)) (N₀ : ℕ) :
    ContDiff ℝ ∞ (applyDiffOps γ N₀ u) ∧
      tsupport (applyDiffOps γ N₀ u) ⊆ Set.Icc (-(L / 2)) (L / 2) ∧
      ∀ z : ℂ, intervalFourierLaplace (-L) L (applyDiffOps γ N₀ u) z =
        (∏ n ∈ Finset.range N₀, (z - γ n)) * intervalFourierLaplace (-L) L u z := by
  induction N₀ with
  | zero => exact ⟨hu, hsupp, fun z ↦ by simp [applyDiffOps]⟩
  | succ n ih =>
    rcases ih with ⟨hcn, hsn, hfln⟩
    refine ⟨contDiff_diffOp (γ n) hcn, (tsupport_diffOp_subset (γ n) _).trans hsn, fun z ↦ ?_⟩
    dsimp [applyDiffOps]
    rw [intervalFourierLaplace_diffOp hL (γ n) hcn hsn z, hfln z, Finset.prod_range_succ]; ring

private lemma analyticOrderAt_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (w : ℂ)
    (hF : ∀ i ∈ s, Differentiable ℂ (F i)) :
    analyticOrderAt (fun z ↦ ∏ i ∈ s, F i z) w = ∑ i ∈ s, analyticOrderAt (F i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | @insert a s ha ih =>
    have ha_diff : Differentiable ℂ (F a) := hF a (Finset.mem_insert_self a s)
    have hs_diff : ∀ i ∈ s, Differentiable ℂ (F i) :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hprod_diff : Differentiable ℂ (fun z ↦ ∏ i ∈ s, F i z) :=
      differentiable_finset_prod s F hs_diff
    have heq : (fun z ↦ ∏ i ∈ insert a s, F i z) = (F a) * (fun z ↦ ∏ i ∈ s, F i z) :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [heq, analyticOrderAt_mul (ha_diff.analyticAt w) (hprod_diff.analyticAt w),
      Finset.sum_insert ha, ih hs_diff]

private lemma one_le_analyticOrderAt_hFactor_self {w : ℂ} (hw : w ≠ 0) :
    (1 : ℕ∞) ≤ analyticOrderAt (hFactor w) w := by
  let Q : ℂ → ℂ := fun z ↦ (-(z + w) / w ^ 2) * sincC (((2 / ‖w‖ : ℝ) : ℂ) * z) ^ 3
  have hQ_diff : Differentiable ℂ Q := by
    intro z; unfold Q
    have hs : DifferentiableAt ℂ (fun u : ℂ ↦ sincC (((2 / ‖w‖ : ℝ) : ℂ) * u)) z :=
      (differentiable_sincC _).comp z (differentiableAt_id.const_mul _)
    fun_prop
  rw [← Nat.cast_one, natCast_le_analyticOrderAt ((differentiable_hFactor w).analyticAt w)]
  refine ⟨Q, hQ_diff.analyticAt w, Eventually.of_forall fun z ↦ ?_⟩
  simp only [pow_one, smul_eq_mul, hFactor, Q]; field_simp [hw]; ring

private noncomputable def combinedFactor (γ : ℕ → ℂ) (N₀ n : ℕ) (z : ℂ) : ℂ :=
  if n < N₀ then z - γ n else hFactor (γ n) z

private lemma differentiable_combinedFactor (γ : ℕ → ℂ) (N₀ n : ℕ) :
    Differentiable ℂ (combinedFactor γ N₀ n) := by
  by_cases hn : n < N₀
  · have heq : combinedFactor γ N₀ n = fun z ↦ z - γ n := funext fun _ ↦ ite_eq_left hn
    rw [heq]; exact differentiable_id.sub_const (γ n)
  · have heq : combinedFactor γ N₀ n = hFactor (γ n) := funext fun _ ↦ ite_eq_right hn
    rw [heq]; exact differentiable_hFactor (γ n)

private lemma one_le_analyticOrderAt_combinedFactor {γ : ℕ → ℂ} {N₀ n : ℕ} {w : ℂ}
    (hγ_ne : ∀ k ≥ N₀, γ k ≠ 0) (hnw : γ n = w) :
    (1 : ℕ∞) ≤ analyticOrderAt (combinedFactor γ N₀ n) w := by
  subst hnw
  by_cases hn : n < N₀
  · have heq : combinedFactor γ N₀ n = fun z ↦ z - γ n := funext fun _ ↦ ite_eq_left hn
    rw [heq, analyticOrderAt_id_sub_const_self]
  · have heq : combinedFactor γ N₀ n = hFactor (γ n) := funext fun _ ↦ ite_eq_right hn
    rw [heq]
    exact one_le_analyticOrderAt_combinedFactor_aux (hγ_ne n (Nat.le_of_not_lt hn))
where
  one_le_analyticOrderAt_combinedFactor_aux {c : ℂ} (hc : c ≠ 0) :
      (1 : ℕ∞) ≤ analyticOrderAt (hFactor c) c :=
    one_le_analyticOrderAt_hFactor_self hc

private lemma summable_inv_norm_all {γ : ℕ → ℂ}
    (hγ_sum : Summable (fun n : {n : ℕ // γ n ≠ 0} ↦ 1 / ‖γ n.1‖)) :
    Summable (fun n : ℕ ↦ 1 / ‖γ n‖) := by
  refine (Subtype.val_injective.summable_iff ?_).mp hγ_sum
  intro n hn
  have hz : γ n = 0 := by by_contra hne; exact hn ⟨⟨n, hne⟩, rfl⟩
  simp [hz]

private lemma finite_fiber_of_summable {γ : ℕ → ℂ} (hγ_zero : {n : ℕ | γ n = 0}.Finite)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖γ n‖)) (w : ℂ) :
    {n : ℕ | γ n = w}.Finite := by
  by_cases hw : w = 0
  · simpa [hw] using hγ_zero
  · have hw_pos : 0 < 1 / ‖w‖ := one_div_pos.mpr (norm_pos_iff.mpr hw)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hw_pos))
    refine (Set.finite_Iio M).subset fun n hn ↦ ?_
    rw [mem_Iio]; by_contra hge
    have hlt : 1 / ‖γ n‖ < 1 / ‖w‖ := hM n (Nat.le_of_not_lt hge)
    rw [mem_ofPred_eq] at hn; rw [hn] at hlt; exact lt_irrefl _ hlt

private lemma exists_cutoff_N₀ {γ : ℕ → ℂ} (hγ_zero : {n : ℕ | γ n = 0}.Finite)
    {L : ℝ} (hL : 0 < L) :
    ∃ N₀ : ℕ, (∀ n ≥ N₀, γ n ≠ 0) ∧ (∑' k : ℕ, (6 / ‖γ (N₀ + k)‖)) ≤ L / 4 := by
  obtain ⟨M₀, hM₀⟩ := hγ_zero.bddAbove
  have htend := _root_.tendsto_sum_nat_add (fun n : ℕ ↦ 6 / ‖γ n‖)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by positivity : 0 < L / 4)))
  refine ⟨max (M₀ + 1) M₁, fun n hn h0 ↦ ?_, ?_⟩
  · have hle : n ≤ M₀ := hM₀ h0
    omega
  · have hlt := hM₁ (max (M₀ + 1) M₁) (le_max_right _ _)
    have heq : (∑' k : ℕ, (6 / ‖γ (max (M₀ + 1) M₁ + k)‖)) =
        ∑' k : ℕ, (6 / ‖γ (k + max (M₀ + 1) M₁)‖) := tsum_congr fun k ↦ by rw [add_comm]
    rw [heq]; exact hlt.le

private lemma exists_centered_fourierLaplace_zeros
    (γ : ℕ → ℂ) (hγ_zero : {n : ℕ | γ n = 0}.Finite) {L : ℝ} (hL : 0 < L)
    (hγ_sum : Summable (fun n : {n : ℕ // γ n ≠ 0} ↦ 1 / ‖γ n.1‖)) :
    ∃ g₀ : ℝ → ℂ, ContDiff ℝ ∞ g₀ ∧ g₀ ≠ 0 ∧ tsupport g₀ ⊆ Set.Icc (-L) L ∧
      intervalFourierLaplace (-L) L g₀ ≠ 0 ∧
      ∀ w : ℂ, ({n : ℕ | γ n = w}.encard : ENat) ≤
        analyticOrderAt (intervalFourierLaplace (-L) L g₀) w := by
  have hsum := summable_inv_norm_all hγ_sum
  obtain ⟨N₀, hγ_ne, htail⟩ := exists_cutoff_N₀ hγ_zero hL
  let u₀ : ℝ → ℂ := hLim γ N₀ L hL
  have hu₀_cd : ContDiff ℝ ∞ u₀ := contDiff_hLim hγ_ne hsum hL
  have hu₀_supp : tsupport u₀ ⊆ Set.Icc (-(L / 2)) (L / 2) :=
    tsupport_hLim_subset hγ_ne hsum hL htail
  let g₀ : ℝ → ℂ := applyDiffOps γ N₀ u₀
  obtain ⟨hg₀_cd, hg₀_supp_half, hg₀_fl⟩ := applyDiffOps_props γ hL hu₀_cd hu₀_supp N₀
  have hg₀_supp : tsupport g₀ ⊆ Set.Icc (-L) L :=
    hg₀_supp_half.trans fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpsi_fl_eq : fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) =
      intervalFourierLaplace (-L) L (psiSchwartz L hL : ℝ → ℂ) :=
    funext fun z ↦ (intervalFourierLaplace_eq_fullFourierLaplace
      (support_psiSchwartz_subset hL) (by linarith) z).symm
  have hpsi_diff : Differentiable ℂ (fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ)) := by
    rw [hpsi_fl_eq]; exact differentiable_intervalFourierLaplace (psiSchwartz L hL).continuous
  have hG₀_eq : ∀ z : ℂ, intervalFourierLaplace (-L) L g₀ z =
      (∏ n ∈ Finset.range N₀, (z - γ n)) *
        (fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z * tailProd γ N₀ 0 z) :=
    fun z ↦ by rw [hg₀_fl z, intervalFourierLaplace_hLim hγ_ne hsum hL htail z]
  have hG₀_ne : intervalFourierLaplace (-L) L g₀ ≠ 0 := by
    intro hzero
    have htop : analyticOrderAt (intervalFourierLaplace (-L) L g₀) 0 = ⊤ := by
      rw [hzero, analyticOrderAt_zero]
    have hpoly_diff := differentiable_finset_prod (Finset.range N₀)
      (fun n z ↦ z - γ n) (fun n _ ↦ differentiable_id.sub_const (γ n))
    have hbase_diff : Differentiable ℂ
        (fun z : ℂ ↦ fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z * tailProd γ N₀ 0 z) :=
      hpsi_diff.mul (differentiable_tailProd hγ_ne hsum 0)
    have hbase_zero : analyticOrderAt
        (fun z : ℂ ↦ fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z *
          tailProd γ N₀ 0 z) 0 = 0 := by
      refine (hbase_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr ?_
      rw [tailProd_zero, mul_one]
      exact fullFourierLaplace_psiSchwartz_zero_ne_zero hL
    have hfun_eq : intervalFourierLaplace (-L) L g₀ =
        (fun z : ℂ ↦ ∏ n ∈ Finset.range N₀, (z - γ n)) *
          (fun z : ℂ ↦ fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z * tailProd γ N₀ 0 z) :=
      funext hG₀_eq
    rw [hfun_eq, analyticOrderAt_mul (hpoly_diff.analyticAt 0) (hbase_diff.analyticAt 0),
      hbase_zero, add_zero,
      analyticOrderAt_finset_prod (Finset.range N₀) (fun n z ↦ z - γ n) 0
        (fun n _ ↦ differentiable_id.sub_const (γ n))] at htop
    have hle : (∑ i ∈ Finset.range N₀, analyticOrderAt (fun z : ℂ ↦ z - γ i) 0) ≤
        ∑ _i ∈ Finset.range N₀, (1 : ℕ∞) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : (0 : ℂ) = γ i
      · rw [← hi, analyticOrderAt_id_sub_const_self]
      · simp [analyticOrderAt_id_sub_const_of_ne hi]
    rw [htop] at hle
    exact (not_lt_of_ge hle (by simp : (∑ _i ∈ Finset.range N₀, (1 : ℕ∞)) < ⊤)).elim
  have hg₀_ne : g₀ ≠ 0 := fun hg0 ↦ hG₀_ne (funext fun z ↦ by simp [hg0])
  refine ⟨g₀, hg₀_cd, hg₀_ne, hg₀_supp, hG₀_ne, fun w ↦ ?_⟩
  have hfin_w := finite_fiber_of_summable hγ_zero hsum w
  let Fw : Finset ℕ := hfin_w.toFinset
  obtain ⟨M₁, hFw_sub⟩ : ∃ M₁ : ℕ, Fw ⊆ Finset.range (N₀ + M₁) := by
    refine ⟨Fw.sup id + 1, fun n hn ↦ ?_⟩
    rw [Finset.mem_range]
    have hsup : n ≤ Fw.sup id := Finset.le_sup (f := id) hn
    omega
  have hfactor_G₀ : intervalFourierLaplace (-L) L g₀ =
      (fun z ↦ ∏ n ∈ Finset.range (N₀ + M₁), combinedFactor γ N₀ n z) *
        (fun z ↦ fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z * tailProd γ N₀ M₁ z) := by
    ext z
    rw [Pi.mul_apply, hG₀_eq z, tailProd_zero_eq_prod_mul hγ_ne hsum M₁ z, Finset.prod_range_add]
    have hp1 : (∏ x ∈ Finset.range N₀, combinedFactor γ N₀ x z) =
        ∏ x ∈ Finset.range N₀, (z - γ x) :=
      Finset.prod_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_range.mp hx)
    have hp2 : (∏ x ∈ Finset.range M₁, combinedFactor γ N₀ (N₀ + x) z) =
        ∏ x ∈ Finset.range M₁, hFactor (γ (N₀ + x)) z :=
      Finset.prod_congr rfl fun x _ ↦ ite_eq_right (by omega)
    rw [hp1, hp2]; ring
  have hcomb_diff := differentiable_finset_prod (Finset.range (N₀ + M₁))
    (combinedFactor γ N₀) (fun n _ ↦ differentiable_combinedFactor γ N₀ n)
  have hrem_diff : Differentiable ℂ
      (fun z ↦ fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z * tailProd γ N₀ M₁ z) :=
    hpsi_diff.mul (differentiable_tailProd hγ_ne hsum M₁)
  rw [hfactor_G₀, analyticOrderAt_mul (hcomb_diff.analyticAt w) (hrem_diff.analyticAt w),
    analyticOrderAt_finset_prod (Finset.range (N₀ + M₁)) (combinedFactor γ N₀) w
      (fun n _ ↦ differentiable_combinedFactor γ N₀ n)]
  calc
    ({n : ℕ | γ n = w}.encard : ENat) = (Fw.card : ℕ∞) := hfin_w.encard_eq_coe_toFinset_card
    _ = ∑ _n ∈ Fw, (1 : ℕ∞) := by simp
    _ ≤ ∑ n ∈ Fw, analyticOrderAt (combinedFactor γ N₀ n) w :=
        Finset.sum_le_sum fun n hn ↦
          one_le_analyticOrderAt_combinedFactor hγ_ne (hfin_w.mem_toFinset.mp hn)
    _ ≤ ∑ n ∈ Finset.range (N₀ + M₁), analyticOrderAt (combinedFactor γ N₀ n) w :=
        Finset.sum_le_sum_of_subset hFw_sub
    _ ≤ (∑ n ∈ Finset.range (N₀ + M₁), analyticOrderAt (combinedFactor γ N₀ n) w) +
          analyticOrderAt
            (fun z ↦ fullFourierLaplace (psiSchwartz L hL : ℝ → ℂ) z * tailProd γ N₀ M₁ z) w :=
        le_self_add

/-! ### Main theorems -/

/-- If a complex sequence `γ : ℕ → ℂ` contains only finitely many zeros and satisfies
`∑' (n : {n // γ n ≠ 0}), 1 / ‖γ n‖ < ∞`, then for every non-degenerate compact interval
`[α, β]` (`α < β`) there exists a nonzero smooth function `g : ℝ → ℂ` with topological support
contained in `[α, β]` whose Fourier–Laplace transform on `[α, β]` is a nonzero entire function
vanishing at every `w : ℂ` to analytic order at least `{n : ℕ | γ n = w}.encard`. -/
theorem exists_contDiff_tsupport_subset_Icc_fourierLaplace_zeros
    (γ : ℕ → ℂ) (hγ_zero : {n : ℕ | γ n = 0}.Finite)
    {α β : ℝ} (hαβ : α < β)
    (hγ_sum : Summable (fun n : {n : ℕ // γ n ≠ 0} ↦ 1 / ‖γ n.1‖)) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ g ≠ 0 ∧ tsupport g ⊆ Set.Icc α β ∧
      Differentiable ℂ (intervalFourierLaplace α β g) ∧
      intervalFourierLaplace α β g ≠ 0 ∧
      ∀ w : ℂ, ({n : ℕ | γ n = w}.encard : ENat) ≤
        analyticOrderAt (intervalFourierLaplace α β g) w := by
  set m : ℝ := (α + β) / 2
  set L : ℝ := (β - α) / 2
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨g₀, hg₀_cd, hg₀_ne, hg₀_supp, hG₀_ne, hG₀_ord⟩ :=
    exists_centered_fourierLaplace_zeros γ hγ_zero hL hγ_sum
  let g : ℝ → ℂ := fun t ↦ g₀ (t - m)
  have hg_cd : ContDiff ℝ ∞ g := hg₀_cd.comp (contDiff_id.sub contDiff_const)
  have hg_ne : g ≠ 0 := fun hg0 ↦
    hg₀_ne (funext fun s ↦ by simpa [g] using congr_fun hg0 (s + m))
  have hg_supp : tsupport g ⊆ Set.Icc α β := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    by_contra hnot
    have hnot0 : t - m ∉ Set.Icc (-L) L := fun hm ↦
      hnot ⟨by dsimp [m, L] at hm; linarith [hm.1], by dsimp [m, L] at hm; linarith [hm.2]⟩
    have hz0 : g₀ (t - m) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hts ↦ hnot0 (hg₀_supp hts)
    exact ht hz0
  have hG_diff : Differentiable ℂ (intervalFourierLaplace α β g) :=
    differentiable_intervalFourierLaplace hg_cd.continuous
  have hG_eq : intervalFourierLaplace α β g =
      (fun z ↦ Complex.exp (-Complex.I * z * (m : ℂ))) * intervalFourierLaplace (-L) L g₀ :=
    funext fun z ↦ intervalFourierLaplace_shift hαβ g₀ z
  have hG_ne : intervalFourierLaplace α β g ≠ 0 := by
    intro h0
    apply hG₀_ne
    ext z
    have hz := congr_fun h0 z
    rw [hG_eq, Pi.mul_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
  refine ⟨g, hg_cd, hg_ne, hg_supp, hG_diff, hG_ne, fun w ↦ ?_⟩
  have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-Complex.I * z * (m : ℂ))) :=
    fun _ ↦ ((differentiableAt_id.const_mul (-Complex.I)).mul_const (m : ℂ)).cexp
  have hG₀_diff : Differentiable ℂ (intervalFourierLaplace (-L) L g₀) :=
    differentiable_intervalFourierLaplace hg₀_cd.continuous
  have hexp_ord :
      analyticOrderAt (fun z : ℂ ↦ Complex.exp (-Complex.I * z * (m : ℂ))) w = 0 :=
    (hexp_diff.analyticAt w).analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _)
  rw [hG_eq, analyticOrderAt_mul (hexp_diff.analyticAt w) (hG₀_diff.analyticAt w),
    hexp_ord, zero_add]
  exact hG₀_ord w

/-- If a complex sequence `γ : ℕ → ℂ` contains only finitely many zeros and satisfies
`∑' (n : {n // γ n ≠ 0}), 1 / ‖γ n‖ < ∞`, then for every `α < β` there exists a nonzero smooth
function `g : ℝ → ℂ` with `tsupport g ⊆ Set.Icc α β` whose Fourier–Laplace transform on `[α, β]`
has vanishing iterated complex derivatives of all orders `< m` at every `w : ℂ` with
`(m : ENat) ≤ {n : ℕ | γ n = w}.encard`. -/
theorem exists_contDiff_tsupport_subset_Icc_iteratedDeriv_eq_zero
    (γ : ℕ → ℂ) (hγ_zero : {n : ℕ | γ n = 0}.Finite)
    {α β : ℝ} (hαβ : α < β)
    (hγ_sum : Summable (fun n : {n : ℕ // γ n ≠ 0} ↦ 1 / ‖γ n.1‖)) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ g ≠ 0 ∧ tsupport g ⊆ Set.Icc α β ∧
      ∀ w : ℂ, ∀ m : ℕ, (m : ENat) ≤ {n : ℕ | γ n = w}.encard →
        ∀ j < m, iteratedDeriv j (intervalFourierLaplace α β g) w = 0 := by
  obtain ⟨g, hg_cd, hg_ne, hg_supp, hG_diff, _, hG_ord⟩ :=
    exists_contDiff_tsupport_subset_Icc_fourierLaplace_zeros γ hγ_zero hαβ hγ_sum
  refine ⟨g, hg_cd, hg_ne, hg_supp, fun w m hm ↦ ?_⟩
  have hm_le : (m : ℕ∞) ≤ analyticOrderAt (intervalFourierLaplace α β g) w :=
    hm.trans (hG_ord w)
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hG_diff.analyticAt w)).mp hm_le

end TranslateCompleteness
