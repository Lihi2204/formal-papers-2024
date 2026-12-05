module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander G. Ramm, "On the Laplace
   transform", arXiv:2411.12932v1, https://arxiv.org/abs/2411.12932v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12932.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Analysis.Fourier.HausdorffYoungLp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Boundary Transforms, Contour-Shift Inversion, and Hausdorff–Young Bounds (`arXiv:2411.12932`)

Formalizes shared right-half-plane contour-shift and Fourier-inversion properties (including the
repaired Theorem 1 and Lemma 1 under uniform vertical `L¹` domination or half-plane continuity,
and the `O(|p|^(-5/4))` specialization), unilateral Laplace decay as `σ → ∞`, and the
Hausdorff–Young boundary estimates and tempered-distribution representations from Section 2(b)
(`main.tex:201-210`, `\eqref{e16}`–`\eqref{e17}`).

## Main declarations

- `Papers.«arxiv-2411.12932».cocompact_inf_halfplane_neBot`,
  `Papers.«arxiv-2411.12932».integrableOn_cexp_neg_mul_of_integrableOn`,
  `Papers.«arxiv-2411.12932».complexLaplace_tendsto_zero_atTop_of_integrableOn_exp`,
  `Papers.«arxiv-2411.12932».bromwich_props_of_five_fourths`,
  `Papers.«arxiv-2411.12932».theorem1_repaired`,
  `Papers.«arxiv-2411.12932».lemma1_repaired`,
  `Papers.«arxiv-2411.12932».lemma1_zero_of_continuousOn`: shared half-plane contour-shift,
  repaired Theorem 1 and Lemma 1 inversion theorems, boundedness, nonpositive-time vanishing, and
  unilateral Laplace representation theorems.
- `Papers.«arxiv-2411.12932».hausdorffYoung_unscaled_le`,
  `Papers.«arxiv-2411.12932».hausdorffYoung_rescaled_le`,
  `Papers.«arxiv-2411.12932».hausdorffYoung_rescaled_memLp`,
  `Papers.«arxiv-2411.12932».conjExponent_ofReal_div_sub_one`,
  `Papers.«arxiv-2411.12932».eLpNorm_boundary_measure_eq`,
  `Papers.«arxiv-2411.12932».hausdorffYoung_of_memLp`,
  `Papers.«arxiv-2411.12932».boundary_temperedDistribution_of_memLp`: Section 2(b) Hausdorff–Young
  estimates (both on `L¹ ∩ L^ℓ` via `fourierBoundaryInv` and on general `L^ℓ(ℝ)` for `1 ≤ ℓ ≤ 2`)
  and tempered-distribution boundary representation for all `ℓ ≥ 1` (including `ℓ > 2`).

## Source correspondence

In `main.tex`:
- Section 1 (`\label{S:1}`, Theorem 1, `\label{e1}`–`\label{e15}`): `theorem1_repaired`.
- Section 2(b) (`main.tex:201-210`, `\eqref{e16}`–`\eqref{e17}`):
  `hausdorffYoung_unscaled_le`, `hausdorffYoung_rescaled_le`, `hausdorffYoung_rescaled_memLp`,
  `conjExponent_ofReal_div_sub_one`, `eLpNorm_boundary_measure_eq`, `hausdorffYoung_of_memLp`,
  `boundary_temperedDistribution_of_memLp`.
- Section 2(c) (`main.tex:220-255`, Lemma 1): `lemma1_repaired`, `lemma1_zero_of_continuousOn`.

## Formalization notes

See `README.md#formalization-notes` for the Theorem 1 and Lemma 1 repairs (`theorem1_repaired`,
`lemma1_repaired`, `lemma1_zero_of_continuousOn`). (For the sharp `L^ℓ` normalization under
eq. (2.1), `(2π)^(-(1/ℓ))` and `1` improve the literal constant `(2π)^((ℓ-1)/ℓ)` in
eq. (2.2); both the sharp and literal bounds are proved in `hausdorffYoung_of_memLp`.)
-/

public section

namespace Papers.arxiv_2411_12932

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform SchwartzMap

/-! ### Shared right-half-plane and five-fourths contour-shift results -/

/-- The filter `cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}` of points tending to infinity inside the
open right half-plane is nontrivial (`NeBot`). -/
lemma cocompact_inf_halfplane_neBot :
    (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}).NeBot := by
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp
    (Filter.mem_inf_principal.mp (hbot ▸ Filter.empty_mem_iff_bot.mpr rfl))
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  let p : ℂ := ((n : ℝ) + 1 : ℝ)
  have hp_re : 0 < p.re := by dsimp [p]; positivity
  refine hsub (fun hpK ↦ ?_) hp_re
  have hnorm_p : ‖p‖ = (n : ℝ) + 1 := by
    dsimp [p]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [hC p hpK, le_max_left C 0]

/-- If `f` is integrable on `(0, ∞)` and `0 ≤ Re(p)`, then `t ↦ exp (-p * t) * f t` is
integrable on `(0, ∞)`. -/
lemma integrableOn_cexp_neg_mul_of_integrableOn {f : ℝ → ℂ} {p : ℂ}
    (hp : 0 ≤ p.re) (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * t) * f t) (Ioi 0) volume := by
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) := by fun_prop
  refine hf.norm.mono' (hcont.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (-p * (t : ℂ)).re = -p.re * t by simp]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) ht.le))

/-- If `t ↦ exp (-σ₀ * t) * ‖f t‖` is integrable on `(0, ∞)` for some `σ₀ : ℝ`, then
`LaplaceTransform.complexLaplace f σ → 0` as `σ → ∞`. -/
theorem complexLaplace_tendsto_zero_atTop_of_integrableOn_exp {σ₀ : ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ₀ * t) * ‖f t‖) (Ioi 0) volume) :
    Tendsto (fun σ : ℝ ↦ LaplaceTransform.complexLaplace f (σ : ℂ)) atTop (𝓝 0) := by
  by_cases hm : AEStronglyMeasurable f (volume.restrict (Ioi 0))
  · simp_rw [LaplaceTransform.complexLaplace_def]
    rw [show (0 : ℂ) = ∫ t in Ioi (0 : ℝ), (0 : ℂ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp (-σ₀ * t) * ‖f t‖)
      (eventually_ge_atTop σ₀ |>.mono fun _ _ ↦
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hm)
      (eventually_ge_atTop σ₀ |>.mono fun σ hσ ↦ ?_) hf ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.le]))
        (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have harg : Tendsto (fun σ : ℝ ↦ Real.exp (-σ * t) * ‖f t‖) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
          (tendsto_id.atTop_mul_const ht)).congr fun σ ↦ by simp)).mul_const ‖f t‖
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (harg.congr fun σ ↦ ?_)
      simp [Complex.norm_exp]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun σ ↦ ?_)
    dsimp only; rw [LaplaceTransform.complexLaplace_def]
    refine (integral_undef fun hint ↦ hm ?_).symm
    have heq : f = fun t : ℝ ↦ Complex.exp ((σ : ℂ) * (t : ℂ)) *
        (Complex.exp (-(σ : ℂ) * (t : ℂ)) * f t) := by
      ext t
      rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
    exact heq ▸ (Continuous.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable

private lemma integrable_cexp_mul_of_dom {σ₀ : ℝ} {F : ℂ → ℂ} {dom : ℝ → ℝ}
    (hdom : Integrable dom volume)
    (hdom_bd : ∀ {x y : ℝ}, σ₀ ≤ x → y ≠ 0 → ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y)
    {x : ℝ} (hx : σ₀ ≤ x) (t : ℝ)
    (hmeas : AEStronglyMeasurable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) volume) :
    Integrable (fun y : ℝ ↦ Complex.exp (((x : ℂ) + (y : ℂ) * I) * t) *
      F ((x : ℂ) + (y : ℂ) * I)) volume := by
  have hce : Continuous fun y : ℝ ↦ Complex.exp (((x : ℂ) + (y : ℂ) * I) * t) := by fun_prop
  refine (hdom.norm.const_mul (Real.exp (x * t))).mono' (hce.aestronglyMeasurable.mul hmeas) ?_
  filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜᶜ) = 0)] with y hy
  have hy0 : y ≠ 0 := by simpa using hy
  have hexp : ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) * t)‖ = Real.exp (x * t) := by
    rw [Complex.norm_exp]; simp
  rw [norm_mul, hexp]
  exact mul_le_mul_of_nonneg_left ((hdom_bd hx hy0).trans (le_abs_self _)) (Real.exp_pos _).le

private lemma halfPlane_rect_identity {σ₀ : ℝ} {F : ℂ → ℂ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | σ₀ < p.re})
    {σ₁ σ₂ R : ℝ} (hσ₁ : σ₀ < σ₁) (hle : σ₁ ≤ σ₂) (t : ℝ) :
    let g : ℂ → ℂ := fun q ↦ Complex.exp (q * t) * F q
    I * ((∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * I)) -
          ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I)) =
      (∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * I)) -
        ∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
  intro g
  have hg_diff : DifferentiableOn ℂ g {q : ℂ | σ₀ < q.re} :=
    ((differentiable_id.mul_const (t : ℂ)).cexp.differentiableOn).mul hF_anal.differentiableOn
  let z : ℂ := (σ₁ : ℂ) + ((-R : ℝ) : ℂ) * I
  let w : ℂ := (σ₂ : ℂ) + (R : ℂ) * I
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w
    (hg_diff.mono fun ζ hζ ↦ by
      have hmem : ζ.re ∈ uIcc σ₁ σ₂ := by simpa [z, w] using hζ.1
      rw [uIcc_of_le hle] at hmem; exact hσ₁.trans_le hmem.1)
  have hre_im : z.re = σ₁ ∧ z.im = -R ∧ w.re = σ₂ ∧ w.im = R := by simp [z, w]
  rw [hre_im.1, hre_im.2.1, hre_im.2.2.1, hre_im.2.2.2] at hrect
  simp only [smul_eq_mul] at hrect
  linear_combination hrect

private lemma eventually_norm_lt_of_tendsto_halfPlane {σ₀ : ℝ} {φ : ℂ → ℝ}
    (hφ_nonneg : ∀ p : ℂ, 0 ≤ φ p)
    (hφ_decay : Tendsto φ (cocompact ℂ ⊓ 𝓟 {p : ℂ | σ₀ < p.re}) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ p : ℂ, σ₀ < p.re → R₀ < ‖p‖ → φ p < ε := by
  have hmem : {p : ℂ | φ p < ε} ∈ cocompact ℂ ⊓ 𝓟 {p : ℂ | σ₀ < p.re} := by
    have hball := Metric.tendsto_nhds.mp hφ_decay ε hε
    refine hball.mono fun p hp ↦ ?_
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nonneg p)] at hp
  obtain ⟨K, hK, hK_sub⟩ := Filter.mem_cocompact.mp (Filter.mem_inf_principal.mp hmem)
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right C 0, fun p hp_re hp_norm ↦ ?_⟩
  have hpK : p ∉ K := fun hmemK ↦ by linarith [hC p hmemK, le_max_left C 0]
  exact hK_sub hpK hp_re

private lemma verticalIntegrable_of_boundaryLimitsAE {σ₀ : ℝ} {F : ℂ → ℂ} {dom : ℝ → ℝ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | σ₀ < p.re})
    (hF_lim : HasBoundaryLimitsAE σ₀ F)
    (hdom : Integrable dom volume)
    (hdom_bd : ∀ {x y : ℝ}, σ₀ ≤ x → y ≠ 0 → ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y) :
    Complex.VerticalIntegrable F σ₀ := by
  let u : ℕ → ℝ → ℂ := fun n s ↦ F (((σ₀ + 1 / (n + 1 : ℝ) : ℝ) : ℂ) + (s : ℂ) * I)
  have hu_meas (n : ℕ) : AEStronglyMeasurable (u n) volume :=
    (hF_anal.continuousOn.comp_continuous (by fun_prop) fun s ↦ by
      change σ₀ < (((σ₀ + 1 / (n + 1 : ℝ) : ℝ) : ℂ) + (s : ℂ) * I).re
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]).aestronglyMeasurable
  have hseq_tend : Tendsto (fun n : ℕ ↦ σ₀ + 1 / (n + 1 : ℝ)) atTop (𝓝[>] σ₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ by
      change σ₀ < σ₀ + 1 / (n + 1 : ℝ)
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]⟩
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat)
  have hae_lim : ∀ᵐ s : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ u n s) atTop (𝓝 (F ((σ₀ : ℂ) + (s : ℂ) * I))) := by
    rw [hasBoundaryLimitsAE_iff] at hF_lim
    filter_upwards [hF_lim] with s hs
    exact hs.comp hseq_tend
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ F ((σ₀ : ℂ) + (s : ℂ) * I)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hu_meas hae_lim
  refine hdom.norm.mono' hmeas ?_
  filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜᶜ) = 0)] with s hs
  exact (hdom_bd le_rfl (by simpa using hs)).trans (le_abs_self _)

private lemma continuous_bromwichHalfPlane_of_verticalIntegrable {σ₀ : ℝ} {F : ℂ → ℂ}
    (hF_vert : Complex.VerticalIntegrable F σ₀) :
    Continuous (bromwichHalfPlane σ₀ F) := by
  have heq : bromwichHalfPlane σ₀ F = fun t : ℝ ↦
      ((2 * (Real.pi : ℂ))⁻¹ * ((Real.exp (σ₀ * t) : ℝ) : ℂ)) *
        ∫ s : ℝ, Complex.exp (((s * t : ℝ) : ℂ) * I) * F ((σ₀ : ℂ) + (s : ℂ) * I) := by
    ext t
    rw [bromwichHalfPlane_def, verticalLineIntegral_def, one_div, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [heq]
  have hint_cont : Continuous fun t : ℝ ↦
      ∫ s : ℝ, Complex.exp (((s * t : ℝ) : ℂ) * I) * F ((σ₀ : ℂ) + (s : ℂ) * I) := by
    refine continuous_of_dominated (fun t ↦
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hF_vert.aestronglyMeasurable)
      (fun t ↦ Eventually.of_forall fun s ↦ ?_) hF_vert.norm
      (Eventually.of_forall fun s ↦ by fun_prop)
    rw [norm_mul, Complex.norm_exp, show (((s * t : ℝ) : ℂ) * I).re = 0 by simp,
      Real.exp_zero, one_mul]
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul hint_cont)

private lemma bromwichHalfPlane_pos_eq_of_decay {σ₀ : ℝ} {F : ℂ → ℂ} {dom : ℝ → ℝ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | σ₀ < p.re})
    (hF_decay : Tendsto F (cocompact ℂ ⊓ 𝓟 {p : ℂ | σ₀ < p.re}) (𝓝 0))
    (hdom : Integrable dom volume)
    (hdom_bd : ∀ {x y : ℝ}, σ₀ ≤ x → y ≠ 0 → ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₀ < σ₁) (hle : σ₁ ≤ σ₂) (t : ℝ) :
    bromwichHalfPlane σ₁ F t = bromwichHalfPlane σ₂ F t := by
  rcases hle.eq_or_lt with rfl | hlt; · rfl
  let g : ℂ → ℂ := fun q ↦ Complex.exp (q * t) * F q
  have hmeas_x (x : ℝ) (hx : σ₀ < x) :
      AEStronglyMeasurable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) volume :=
    (hF_anal.continuousOn.comp_continuous (by fun_prop)
      fun y ↦ by simpa using hx).aestronglyMeasurable
  have ht1 := intervalIntegral_tendsto_integral
    (integrable_cexp_mul_of_dom hdom hdom_bd hσ₁.le t (hmeas_x σ₁ hσ₁))
    tendsto_neg_atTop_atBot tendsto_id
  have ht2 := intervalIntegral_tendsto_integral
    (integrable_cexp_mul_of_dom hdom hdom_bd (hσ₁.trans hlt).le t
      (hmeas_x σ₂ (hσ₁.trans hlt))) tendsto_neg_atTop_atBot tendsto_id
  let M : ℝ := max (Real.exp (σ₁ * t)) (Real.exp (σ₂ * t))
  have hM0 : 0 ≤ M := le_trans (Real.exp_pos _).le (le_max_left _ _)
  have hdiff_tend : Tendsto (fun R : ℝ ↦
      (∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * I)) -
        ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (2 * M * (σ₂ - σ₁) + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨R₀, hR₀, hR_bd⟩ := eventually_norm_lt_of_tendsto_halfPlane
      (fun p ↦ norm_nonneg (F p)) (by simpa using hF_decay.norm) hη
    refine ⟨R₀ + 1, fun R hR ↦ ?_⟩
    have hR_pos : 0 < R := by linarith
    have hR₀_lt : R₀ < R := by linarith
    have hM_on : ∀ x ∈ Ioc σ₁ σ₂, Real.exp (x * t) ≤ M := fun x hx ↦ by
      rcases le_or_gt 0 t with ht | ht
      · exact (Real.exp_le_exp.mpr (by nlinarith [hx.2])).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.mpr (by nlinarith [hx.1])).trans (le_max_left _ _)
    have hhoriz (s : ℝ) (hs : |s| = R) :
        ‖∫ x in σ₁..σ₂, g ((x : ℂ) + (s : ℂ) * I)‖ ≤ M * η * (σ₂ - σ₁) := by
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := σ₂)
        (f := fun x : ℝ ↦ g ((x : ℂ) + (s : ℂ) * I)) (C := M * η) fun x hx ↦ by
        rw [uIoc_of_le hle] at hx
        set ζ : ℂ := (x : ℂ) + (s : ℂ) * I
        have hexp_eq : ‖Complex.exp (ζ * t)‖ = Real.exp (x * t) := by
          rw [Complex.norm_exp, Complex.re_mul_ofReal]; simp [ζ]
        have hζ_re : σ₀ < ζ.re := by simpa [ζ] using hσ₁.trans hx.1
        have hζ_norm : R₀ < ‖ζ‖ :=
          lt_of_lt_of_le hR₀_lt (by rw [← hs]; simpa [ζ] using Complex.abs_im_le_norm ζ)
        dsimp only [g]
        rw [norm_mul, hexp_eq]
        exact mul_le_mul (hM_on x hx) (hR_bd ζ hζ_re hζ_norm).le (norm_nonneg _) hM0
      simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using hconst
    have hnorm_eq :
        ‖(∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * I)) -
          ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I)‖ =
        ‖(∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * I)) -
          ∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ := by
      rw [← halfPlane_rect_identity hF_anal hσ₁ hle t, norm_mul, norm_I, one_mul]
    rw [dist_zero_right, hnorm_eq]
    have hsub_le :
        ‖(∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * I)) -
          ∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤
          2 * M * (σ₂ - σ₁) * η := by
      calc ‖(∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * I)) -
              ∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖
          ≤ ‖∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * I)‖ +
              ‖∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
        _ ≤ M * η * (σ₂ - σ₁) + M * η * (σ₂ - σ₁) := add_le_add
              (hhoriz R (abs_of_pos hR_pos)) (hhoriz (-R) (by rw [abs_neg, abs_of_pos hR_pos]))
        _ = 2 * M * (σ₂ - σ₁) * η := by ring
    refine hsub_le.trans_lt ?_
    have hpos_den : 0 < 2 * M * (σ₂ - σ₁) + 1 := by positivity
    dsimp only [η]
    rw [mul_div_assoc', div_lt_iff₀ hpos_den]
    nlinarith
  simp only [bromwichHalfPlane_def, verticalLineIntegral_def,
    sub_eq_zero.mp (tendsto_nhds_unique (ht2.sub ht1) hdiff_tend)]

private lemma bromwichHalfPlane_zero_eq_pos_of_decay {σ₀ : ℝ} {F : ℂ → ℂ} {dom : ℝ → ℝ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | σ₀ < p.re})
    (hF_decay : Tendsto F (cocompact ℂ ⊓ 𝓟 {p : ℂ | σ₀ < p.re}) (𝓝 0))
    (hdom : Integrable dom volume)
    (hdom_bd : ∀ {x y : ℝ}, σ₀ ≤ x → y ≠ 0 → ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y)
    (hF_lim : HasBoundaryLimitsAE σ₀ F)
    {σ : ℝ} (hσ : σ₀ < σ) (t : ℝ) :
    bromwichHalfPlane σ₀ F t = bromwichHalfPlane σ F t := by
  have hconst : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      bromwichHalfPlane (σ₀ + ε) F t = bromwichHalfPlane σ F t := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hσ)] with ε hε
    exact bromwichHalfPlane_pos_eq_of_decay hF_anal hF_decay hdom hdom_bd
      (by linarith [hε.1]) (by linarith [hε.2]) t
  have htend : Tendsto (fun ε : ℝ ↦ bromwichHalfPlane (σ₀ + ε) F t)
      (𝓝[>] 0) (𝓝 (bromwichHalfPlane σ₀ F t)) := by
    simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
    refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ max (Real.exp (σ₀ * t)) (Real.exp ((σ₀ + 1) * t)) * ‖dom y‖)
      ?_ ?_ (hdom.norm.const_mul _) ?_)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
          F (((σ₀ + ε : ℝ) : ℂ) + (y : ℂ) * I)) volume :=
        (hF_anal.continuousOn.comp_continuous (by fun_prop)
          fun y ↦ by simp; linarith [hε.1]).aestronglyMeasurable
      exact (integrable_cexp_mul_of_dom hdom hdom_bd (by linarith [hε.1])
        t hmeas).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜᶜ) = 0)] with y hy
      have hy0 : y ≠ 0 := by simpa using hy
      have hexp : ‖Complex.exp ((((σ₀ + ε : ℝ) : ℂ) + (y : ℂ) * I) * t)‖ ≤
          max (Real.exp (σ₀ * t)) (Real.exp ((σ₀ + 1) * t)) := by
        rw [Complex.norm_exp, Complex.re_mul_ofReal]; simp only [Complex.add_re,
          Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero,
          sub_zero, Complex.I_im, mul_one, add_zero]
        rcases le_or_gt 0 t with ht | ht
        · exact (Real.exp_le_exp.mpr (by nlinarith [hε.2])).trans (le_max_right _ _)
        · exact (Real.exp_le_exp.mpr (by nlinarith [hε.1])).trans (le_max_left _ _)
      rw [norm_mul]
      exact mul_le_mul hexp ((hdom_bd (by linarith [hε.1]) hy0).trans (le_abs_self _))
        (norm_nonneg _) (by positivity)
    · rw [hasBoundaryLimitsAE_iff] at hF_lim
      filter_upwards [hF_lim] with y hy
      have hshift : Tendsto (fun ε : ℝ ↦ σ₀ + ε) (𝓝[>] 0) (𝓝[>] σ₀) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)).trans_eq (by simp),
            eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by simpa using hε⟩
      have harg : Tendsto (fun ε : ℝ ↦ ((σ₀ + ε : ℝ) : ℂ) + (y : ℂ) * I) (𝓝[>] 0)
          (𝓝 ((σ₀ : ℂ) + (y : ℂ) * I)) := by
        have hc : ContinuousAt (fun ε : ℝ ↦ ((σ₀ + ε : ℝ) : ℂ) + (y : ℂ) * I) 0 := by fun_prop
        have ht : Tendsto (fun ε : ℝ ↦ ((σ₀ + ε : ℝ) : ℂ) + (y : ℂ) * I) (𝓝[>] 0)
            (𝓝 (((σ₀ + 0 : ℝ) : ℂ) + (y : ℂ) * I)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      have hF_y := hy.comp hshift
      have hce_y := (by fun_prop : ContinuousAt (fun q : ℂ ↦ Complex.exp (q * t))
        ((σ₀ : ℂ) + (y : ℂ) * I)).tendsto.comp harg
      exact (hce_y.mul hF_y).congr fun _ ↦ rfl
  exact tendsto_nhds_unique (htend.congr' hconst) tendsto_const_nhds

private lemma bromwich_props_of_halfPlaneDecay {σ₀ : ℝ} {F : ℂ → ℂ} {dom : ℝ → ℝ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | σ₀ < p.re})
    (hF_lim : HasBoundaryLimitsAE σ₀ F)
    (hF_decay : Tendsto F (cocompact ℂ ⊓ 𝓟 {p : ℂ | σ₀ < p.re}) (𝓝 0))
    (hdom : Integrable dom volume)
    (hdom_bd : ∀ {x y : ℝ}, σ₀ ≤ x → y ≠ 0 → ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y) :
    (∀ t : ℝ, ‖bromwichHalfPlane σ₀ F t‖ ≤
      ((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖dom y‖) * Real.exp (σ₀ * t)) ∧
    Theorem1Conclusions σ₀ F (bromwichHalfPlane σ₀ F) ∧
    (∀ {t : ℝ}, t ≤ 0 → bromwichHalfPlane σ₀ F t = 0) ∧
    HasBromwichLimit σ₀ F (bromwichHalfPlane σ₀ F) := by
  have hF_vert : Complex.VerticalIntegrable F σ₀ :=
    verticalIntegrable_of_boundaryLimitsAE hF_anal hF_lim hdom hdom_bd
  have hlim : HasBromwichLimit σ₀ F (bromwichHalfPlane σ₀ F) :=
    hasBromwichLimit_bromwichHalfPlane_of_verticalIntegrable hF_vert
  let M : ℝ := (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖dom y‖
  have hM : 0 ≤ M := mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hbd : ∀ t : ℝ, ‖bromwichHalfPlane σ₀ F t‖ ≤ M * Real.exp (σ₀ * t) := fun t ↦ by
    rw [bromwichHalfPlane_def, verticalLineIntegral_def, norm_mul, one_div, norm_inv,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le]
    dsimp only [M]
    rw [mul_assoc (2 * Real.pi)⁻¹ (∫ y : ℝ, ‖dom y‖) (Real.exp (σ₀ * t))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint : Integrable (fun y : ℝ ↦
        Complex.exp (((σ₀ : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
          F ((σ₀ : ℂ) + (y : ℂ) * I)) volume := by
      have hcont : Continuous fun y : ℝ ↦
          Complex.exp (((σ₀ : ℂ) + (y : ℂ) * I) * (t : ℂ)) := by fun_prop
      refine (hF_vert.norm.const_mul (Real.exp (σ₀ * t))).mono'
        (hcont.aestronglyMeasurable.mul hF_vert.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, Complex.norm_exp,
        show (((σ₀ : ℂ) + (y : ℂ) * I) * (t : ℂ)).re = σ₀ * t by simp]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint.norm (hdom.norm.mul_const (Real.exp (σ₀ * t))) ?_).trans_eq
        (integral_mul_const _ _))
    filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜᶜ) = 0)] with y hy
    rw [norm_mul, Complex.norm_exp,
      show (((σ₀ : ℂ) + (y : ℂ) * I) * (t : ℂ)).re = σ₀ * t by simp, mul_comm (Real.exp (σ₀ * t))]
    exact mul_le_mul_of_nonneg_right ((hdom_bd le_rfl (by simpa using hy)).trans (le_abs_self _))
      (Real.exp_pos _).le
  have hneg : ∀ {t : ℝ}, t < 0 → bromwichHalfPlane σ₀ F t = 0 := fun {t} ht ↦ by
    let σ₁ : ℝ := σ₀ + 1
    have hσ₁ : σ₀ < σ₁ := by dsimp [σ₁]; linarith
    rw [bromwichHalfPlane_zero_eq_pos_of_decay hF_anal hF_decay hdom hdom_bd hF_lim hσ₁ t]
    let g : ℂ → ℂ := fun q ↦ Complex.exp (q * t) * F q
    have hmeas1 : AEStronglyMeasurable (fun y : ℝ ↦ F ((σ₁ : ℂ) + (y : ℂ) * I)) volume :=
      (hF_anal.continuousOn.comp_continuous (by fun_prop)
        fun _ ↦ by simpa using hσ₁).aestronglyMeasurable
    have ht1 := intervalIntegral_tendsto_integral
      (integrable_cexp_mul_of_dom hdom hdom_bd hσ₁.le t hmeas1)
      tendsto_neg_atTop_atBot tendsto_id
    have hzero_int : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C₀ : ℝ := -Real.exp (t * σ₁) / t
      have hC₀ : 0 < C₀ := div_pos_of_neg_of_neg (neg_neg_iff_pos.mpr (Real.exp_pos _)) ht
      let η : ℝ := ε / (3 * C₀)
      have hη : 0 < η := div_pos hε (by positivity)
      obtain ⟨R₀, _, hR_bd⟩ := eventually_norm_lt_of_tendsto_halfPlane
        (fun p ↦ norm_nonneg (F p)) (by simpa using hF_decay.norm) hη
      have hexp_vert :
          Tendsto (fun R : ℝ ↦ Real.exp (R * t) * ∫ y : ℝ, ‖dom y‖) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
          (tendsto_id.atTop_mul_const (neg_pos.mpr ht))).congr fun R ↦ by dsimp; ring)).mul_const
            (∫ y : ℝ, ‖dom y‖)
      obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hexp_vert) (ε / 3) (by positivity)
      refine ⟨max (max R₀ σ₁ + 1) (max R₁ 1), fun R hR ↦ ?_⟩
      have hR₀_lt : R₀ < R := by
        linarith [le_max_left (max R₀ σ₁ + 1) (max R₁ 1), le_max_left R₀ σ₁]
      have hσ₁_lt : σ₁ < R := by
        linarith [le_max_left (max R₀ σ₁ + 1) (max R₁ 1), le_max_right R₀ σ₁]
      have hR₁_le : R₁ ≤ R :=
        (le_max_left R₁ 1).trans ((le_max_right (max R₀ σ₁ + 1) (max R₁ 1)).trans hR)
      have hR_pos : 0 < R := by
        linarith [le_max_right R₁ 1, le_max_right (max R₀ σ₁ + 1) (max R₁ 1)]
      have hσ₀_lt_R : σ₀ < R := hσ₁.trans hσ₁_lt
      have hrect := halfPlane_rect_identity hF_anal hσ₁ hσ₁_lt.le t (R := R)
      have hid_eq : I * ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I) =
          (∫ x in σ₁..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
            (∫ x in σ₁..R, g ((x : ℂ) + (R : ℂ) * I)) +
            I * ∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I) := by
        change I * ((∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I)) -
          ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I)) = _ at hrect
        linear_combination -hrect
      have hvert : ‖∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I)‖ < ε / 3 := by
        have hcont_v : Continuous fun y : ℝ ↦ g ((R : ℂ) + (y : ℂ) * I) :=
          (Continuous.cexp (by fun_prop)).mul
            (hF_anal.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
              simpa using hσ₀_lt_R)
        have hbound_v : Real.exp (R * t) * ∫ y : ℝ, ‖dom y‖ < ε / 3 := by
          have h1 := hR₁ R hR₁_le
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (integral_nonneg fun _ ↦ norm_nonneg _))] at h1
        have hle_v : ‖∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I)‖ ≤
            Real.exp (R * t) * ∫ y : ℝ, ‖dom y‖ := by
          refine (intervalIntegral.norm_integral_le_integral_norm
            (by linarith : -R ≤ R)).trans ?_
          rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
          have hint_g : IntegrableOn (fun y : ℝ ↦ ‖g ((R : ℂ) + (y : ℂ) * I)‖)
              (Ioc (-R) R) volume :=
            hcont_v.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          have hint_d : IntegrableOn (fun y : ℝ ↦ Real.exp (R * t) * ‖dom y‖)
              (Ioc (-R) R) volume :=
            (hdom.norm.const_mul (Real.exp (R * t))).integrableOn
          refine (integral_mono_ae hint_g hint_d ?_).trans
            ((setIntegral_le_integral (hdom.norm.const_mul (Real.exp (R * t)))
              (Eventually.of_forall fun _ ↦ by positivity)).trans_eq (integral_const_mul _ _))
          refine ae_restrict_of_ae ?_
          filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜᶜ) = 0)] with y hy
          have hy0 : y ≠ 0 := by simpa using hy
          dsimp only [g]
          rw [norm_mul, Complex.norm_exp,
            show (((R : ℂ) + (y : ℂ) * I) * (t : ℂ)).re = R * t by simp]
          exact mul_le_mul_of_nonneg_left
            ((hdom_bd hσ₀_lt_R.le hy0).trans (le_abs_self _)) (Real.exp_pos _).le
        exact hle_v.trans_lt hbound_v
      have hhoriz (s : ℝ) (hs : |s| = R) :
          ‖∫ x in σ₁..R, g ((x : ℂ) + (s : ℂ) * I)‖ ≤ ε / 3 := by
        have hcont_h : ContinuousOn (fun x : ℝ ↦ g ((x : ℂ) + (s : ℂ) * I)) (Icc σ₁ R) :=
          ((Continuous.cexp (by fun_prop)).continuousOn).mul
            (hF_anal.continuousOn.comp (by fun_prop) fun x hx ↦ by
              simpa using hσ₁.trans_le hx.1)
        have hint_exp : IntervalIntegrable (fun x : ℝ ↦ η * Real.exp (t * x)) volume σ₁ R :=
          ((Continuous.const_mul (by fun_prop) η).intervalIntegrable σ₁ R)
        have hpt : ∀ x ∈ Icc σ₁ R,
            ‖g ((x : ℂ) + (s : ℂ) * I)‖ ≤ η * Real.exp (t * x) := by
          intro x hx
          set ζ : ℂ := (x : ℂ) + (s : ℂ) * I
          have hζ_re : σ₀ < ζ.re := by simpa [ζ] using hσ₁.trans_le hx.1
          have hζ_norm : R₀ < ‖ζ‖ :=
            lt_of_lt_of_le hR₀_lt (by rw [← hs]; simpa [ζ] using Complex.abs_im_le_norm ζ)
          have hF_lt : ‖F ζ‖ < η := hR_bd ζ hζ_re hζ_norm
          have hexp_eq : ‖Complex.exp (ζ * (t : ℂ))‖ = Real.exp (t * x) := by
            rw [Complex.norm_exp, Complex.re_mul_ofReal]; simp [ζ, mul_comm]
          dsimp only [g]
          rw [norm_mul, hexp_eq, mul_comm (Real.exp (t * x))]
          exact mul_le_mul_of_nonneg_right hF_lt.le (Real.exp_pos _).le
        have hftc : ∫ x in σ₁..R, Real.exp (t * x) =
            t⁻¹ * Real.exp (t * R) - t⁻¹ * Real.exp (t * σ₁) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun x : ℝ ↦ t⁻¹ * Real.exp (t * x)) (fun x _ ↦ ?_)
            ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * x)).intervalIntegrable σ₁ R)
          have hd := ((hasDerivAt_id x).const_mul t).exp.const_mul t⁻¹
          refine hd.congr_deriv ?_
          rw [id_eq, mul_one, mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ ht.ne, one_mul]
        have hint_bd : ∫ x in σ₁..R, Real.exp (t * x) ≤ C₀ := by
          rw [hftc]
          have hpos_exp : 0 < Real.exp (t * R) := Real.exp_pos _
          have ht_neg : 0 < -t := neg_pos.mpr ht
          have hrew : t⁻¹ * Real.exp (t * R) - t⁻¹ * Real.exp (t * σ₁) =
              (-t)⁻¹ * (Real.exp (t * σ₁) - Real.exp (t * R)) := by ring
          rw [hrew]
          have hle_exp : Real.exp (t * σ₁) - Real.exp (t * R) ≤ Real.exp (t * σ₁) := by linarith
          calc (-t)⁻¹ * (Real.exp (t * σ₁) - Real.exp (t * R))
              ≤ (-t)⁻¹ * Real.exp (t * σ₁) :=
                mul_le_mul_of_nonneg_left hle_exp (inv_pos.mpr ht_neg).le
            _ = C₀ := by dsimp [C₀]; ring
        calc ‖∫ x in σ₁..R, g ((x : ℂ) + (s : ℂ) * I)‖
            ≤ ∫ x in σ₁..R, ‖g ((x : ℂ) + (s : ℂ) * I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hσ₁_lt.le
          _ ≤ ∫ x in σ₁..R, η * Real.exp (t * x) :=
              intervalIntegral.integral_mono_on hσ₁_lt.le
                (hcont_h.norm.intervalIntegrable_of_Icc hσ₁_lt.le) hint_exp hpt
          _ = η * ∫ x in σ₁..R, Real.exp (t * x) := intervalIntegral.integral_const_mul _ _
          _ ≤ η * C₀ := mul_le_mul_of_nonneg_left hint_bd hη.le
          _ = ε / 3 := by dsimp [η]; field_simp [hC₀.ne']
      rw [dist_zero_right]
      calc ‖∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I)‖
          = ‖I * ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * I)‖ := by rw [norm_mul, norm_I, one_mul]
        _ ≤ ‖∫ x in σ₁..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
              ‖∫ x in σ₁..R, g ((x : ℂ) + (R : ℂ) * I)‖ +
              ‖∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I)‖ := by
            rw [hid_eq]
            refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
            rw [norm_mul, norm_I, one_mul]
        _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add_of_le_of_lt
            (add_le_add (hhoriz (-R) (by rw [abs_neg, abs_of_pos hR_pos]))
              (hhoriz R (abs_of_pos hR_pos))) hvert
        _ = ε := by ring
    have heq0 : ∫ y : ℝ, g ((σ₁ : ℂ) + (y : ℂ) * I) = 0 := tendsto_nhds_unique ht1 hzero_int
    simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
    rw [heq0, mul_zero]
  have hcont_b : Continuous (bromwichHalfPlane σ₀ F) :=
    continuous_bromwichHalfPlane_of_verticalIntegrable hF_vert
  have hb0 : bromwichHalfPlane σ₀ F 0 = 0 := by
    let seq : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
    have hseq_neg : ∀ n : ℕ, seq n < 0 := fun n ↦ neg_lt_zero.mpr (by positivity)
    have hseq_tend : Tendsto seq atTop (𝓝 0) := by
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
      simpa [seq] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat).neg
    have h1 : Tendsto (fun n : ℕ ↦ bromwichHalfPlane σ₀ F (seq n)) atTop
        (𝓝 (bromwichHalfPlane σ₀ F 0)) := hcont_b.continuousAt.tendsto.comp hseq_tend
    have h2 : Tendsto (fun n : ℕ ↦ bromwichHalfPlane σ₀ F (seq n)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hneg (hseq_neg n)).symm)
    exact tendsto_nhds_unique h1 h2
  have hnonpos : ∀ {t : ℝ}, t ≤ 0 → bromwichHalfPlane σ₀ F t = 0 := fun {t} ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · exact hb0
    · exact hneg hlt
  have hlap : ∀ p : ℂ, σ₀ < p.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) * bromwichHalfPlane σ₀ F t)
        (Ioi 0) volume ∧
      F p = LaplaceTransform.complexLaplace (bromwichHalfPlane σ₀ F) p := by
    intro p hp
    have hint_p : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) * bromwichHalfPlane σ₀ F t) (Ioi 0) volume := by
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) * bromwichHalfPlane σ₀ F t)
          (volume.restrict (Ioi 0)) :=
        ((Continuous.cexp (by fun_prop)).mul hcont_b).aestronglyMeasurable.restrict
      refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr hp) 0).const_mul M).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
      calc Real.exp (-p.re * t) * ‖bromwichHalfPlane σ₀ F t‖
          ≤ Real.exp (-p.re * t) * (M * Real.exp (σ₀ * t)) :=
            mul_le_mul_of_nonneg_left (hbd t) (Real.exp_pos _).le
        _ = M * Real.exp ((σ₀ - p.re) * t) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    refine ⟨hint_p, ?_⟩
    let r : ℝ := p.re
    let y₀ : ℝ := p.im
    let Ψ : ℝ → ℂ := fun ξ ↦ F ((r : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I)
    have hΨ_cont : Continuous Ψ :=
      hF_anal.continuousOn.comp_continuous (by fun_prop) fun ξ ↦ by simpa using hp
    have hΨ_int : Integrable Ψ volume := by
      refine ((hdom.comp_mul_left' Real.two_pi_pos.ne').norm).mono'
        hΨ_cont.aestronglyMeasurable ?_
      filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜᶜ) = 0)] with ξ hξ
      have hξ0 : ξ ≠ 0 := by simpa using hξ
      exact (hdom_bd hp.le (mul_ne_zero Real.two_pi_pos.ne' hξ0)).trans (le_abs_self _)
    have hinv_eq : ∀ t : ℝ, (𝓕⁻ Ψ) t =
        (Real.exp (-r * t) : ℂ) * bromwichHalfPlane σ₀ F t := fun t ↦ by
      rw [Real.fourierInv_eq']
      have h1 : (∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ t) * I) • Ψ ξ) =
          ∫ ξ : ℝ, Complex.exp (↑((2 * Real.pi * ξ) * t) * I) *
            F ((r : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) :=
        integral_congr_ae (Eventually.of_forall fun ξ ↦ by
          dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
          congr 2; push_cast; ring)
      rw [h1, Measure.integral_comp_mul_left (fun w : ℝ ↦
          Complex.exp (↑(w * t) * I) * F ((r : ℂ) + (w : ℂ) * I)) (2 * Real.pi),
        Complex.real_smul, abs_inv, abs_of_pos Real.two_pi_pos,
        bromwichHalfPlane_zero_eq_pos_of_decay hF_anal hF_decay hdom hdom_bd hF_lim hp t,
        bromwichHalfPlane_def, verticalLineIntegral_def,
        show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) by push_cast; ring,
        mul_left_comm (Real.exp (-r * t) : ℂ)]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hinv_cont : Continuous (𝓕⁻ Ψ) :=
      ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hΨ_int).comp continuous_neg).congr
        fun t ↦ (Real.fourierInv_eq_fourier_neg Ψ t).symm
    have hinv_int : Integrable (𝓕⁻ Ψ) volume := by
      refine ((integrable_indicator_iff measurableSet_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (sub_neg.mpr hp) 0).const_mul M)).mono'
        hinv_cont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
      rw [hinv_eq t]
      by_cases ht : 0 < t
      · rw [indicator_of_mem ht, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-r * t) * ‖bromwichHalfPlane σ₀ F t‖
            ≤ Real.exp (-r * t) * (M * Real.exp (σ₀ * t)) :=
              mul_le_mul_of_nonneg_left (hbd t) (Real.exp_pos _).le
          _ = M * Real.exp ((σ₀ - r) * t) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      · rw [indicator_of_notMem ht, hnonpos (not_lt.mp ht), mul_zero, norm_zero]
    have hf_int : Integrable (𝓕 Ψ) volume := by
      simpa [Real.fourierInv_eq_fourier_neg] using hinv_int.comp_neg
    have hrec := congrFun (hΨ_cont.fourier_fourierInv_eq hΨ_int hf_int) (y₀ / (2 * Real.pi))
    have hrhs : Ψ (y₀ / (2 * Real.pi)) = F p := by
      dsimp [Ψ]; rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.re_add_im]
    have hlhs : (𝓕 (𝓕⁻ Ψ)) (y₀ / (2 * Real.pi)) =
        LaplaceTransform.complexLaplace (bromwichHalfPlane σ₀ F) p := by
      rw [Real.fourier_real_eq_integral_exp_smul, LaplaceTransform.complexLaplace_def,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)]
      · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [hinv_eq t, smul_eq_mul, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2
        rw [show -2 * Real.pi * t * (y₀ / (2 * Real.pi)) = -(y₀ * t) by
          field_simp [Real.pi_ne_zero]]
        conv_rhs => rw [← Complex.re_add_im p]
        push_cast; ring
      · intro t ht
        rw [hinv_eq t, hnonpos (not_lt.mp ht), mul_zero, smul_zero]
    exact hrhs.symm.trans (hrec.symm.trans hlhs)
  exact ⟨hbd, theorem1Conclusions_iff.mpr ⟨hlap, hlim.hasBromwichSeqLimit⟩, hnonpos, hlim⟩

/-- Repaired Theorem 1 under uniform half-plane decay and uniform vertical `L¹` domination:
for any `σ₀ ≥ 0`, if `F` satisfies `Theorem1Hypotheses σ₀ F` and is uniformly dominated on all
vertical lines `Re(p) ≥ σ₀` (away from `Im(p) = 0`) by an integrable function `dom : ℝ → ℝ`,
then `f := bromwichHalfPlane σ₀ F` satisfies `Theorem1Conclusions σ₀ F f`, continuous-parameter
Bromwich convergence `HasBromwichLimit σ₀ F f`, causal vanishing `f(t) = 0` for all `t ≤ 0`, and
the exponential growth estimate `‖f(t)‖ ≤ M * exp(σ₀ * t)`. -/
theorem theorem1_repaired {σ₀ : ℝ} {F : ℂ → ℂ}
    (hT1 : Theorem1Hypotheses σ₀ F)
    (hdom : ∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ {x y : ℝ}, σ₀ ≤ x → y ≠ 0 → ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y) :
    Theorem1Conclusions σ₀ F (bromwichHalfPlane σ₀ F) ∧
    HasBromwichLimit σ₀ F (bromwichHalfPlane σ₀ F) ∧
    (∀ t : ℝ, t ≤ 0 → bromwichHalfPlane σ₀ F t = 0) ∧
    (∃ M : ℝ, ∀ t : ℝ, ‖bromwichHalfPlane σ₀ F t‖ ≤ M * Real.exp (σ₀ * t)) := by
  rw [theorem1Hypotheses_iff, hasUniformHalfPlaneDecay_iff] at hT1
  obtain ⟨_, hF_anal, hF_lim, hF_decay⟩ := hT1
  obtain ⟨dom, hdom_int, hdom_bd⟩ := hdom
  have hF_decay_open : Tendsto F (cocompact ℂ ⊓ 𝓟 {p : ℂ | σ₀ < p.re}) (𝓝 0) :=
    hF_decay.mono_left (inf_le_inf_left (cocompact ℂ)
      (principal_mono.mpr fun (p : ℂ) (hp : σ₀ < p.re) ↦ (le_of_lt hp : σ₀ ≤ p.re)))
  obtain ⟨hbd, hconc, hnonpos, hlim⟩ :=
    bromwich_props_of_halfPlaneDecay hF_anal hF_lim hF_decay_open hdom_int hdom_bd
  exact ⟨hconc, hlim, fun t ht ↦ hnonpos ht, ⟨_, hbd⟩⟩

/-- Repaired Lemma 1 under uniform vertical `L¹` domination: for any decay exponent `b > 1`,
if `F` satisfies `Lemma1Hypotheses b F` and is uniformly dominated on vertical lines `Re(p) ≥ 0`
(away from `Im(p) = 0`) by an integrable function `dom : ℝ → ℝ`, then
`f := bromwichHalfPlane 0 F` satisfies `Theorem1Conclusions 0 F f`, `HasBromwichLimit 0 F f`,
`f(t) = 0` for all `t ≤ 0` (in particular `f(0) = 0`), and uniform boundedness `‖f(t)‖ ≤ M`. -/
theorem lemma1_repaired {b : ℝ} {F : ℂ → ℂ}
    (hL1 : Lemma1Hypotheses b F)
    (hdom : ∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ {x y : ℝ}, 0 ≤ x → y ≠ 0 → ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y) :
    Theorem1Conclusions 0 F (bromwichHalfPlane 0 F) ∧
    HasBromwichLimit 0 F (bromwichHalfPlane 0 F) ∧
    (∀ t : ℝ, t ≤ 0 → bromwichHalfPlane 0 F t = 0) ∧
    bromwichHalfPlane 0 F 0 = 0 ∧
    (∃ M : ℝ, ∀ t : ℝ, ‖bromwichHalfPlane 0 F t‖ ≤ M) := by
  rw [lemma1Hypotheses_iff] at hL1
  obtain ⟨hconc, hlim, hnonpos, M, hM⟩ := theorem1_repaired hL1.2.1 hdom
  exact ⟨hconc, hlim, hnonpos, hnonpos 0 le_rfl,
    ⟨M, fun t ↦ by simpa only [zero_mul, Real.exp_zero, mul_one] using hM t⟩⟩

/-- Repaired second proof of Lemma 1 under closed-half-plane continuity (without any
off-boundary integrable majorant): for any `b > 1`, if `F` satisfies `Lemma1Hypotheses b F` and
is continuous on the closed right half-plane `{p : ℂ | 0 ≤ Re(p)}`, then the Bromwich
inversion `f := bromwichHalfPlane 0 F` exists both continuously and sequentially and satisfies
`f(0) = 0`. -/
theorem lemma1_zero_of_continuousOn {b : ℝ} {F : ℂ → ℂ}
    (hL1 : Lemma1Hypotheses b F)
    (hcont : ContinuousOn F {p : ℂ | 0 ≤ p.re}) :
    HasBromwichLimit 0 F (bromwichHalfPlane 0 F) ∧
    HasBromwichSeqLimit 0 F (bromwichHalfPlane 0 F) ∧
    bromwichHalfPlane 0 F 0 = 0 := by
  rw [lemma1Hypotheses_iff, theorem1Hypotheses_iff] at hL1
  obtain ⟨hb, ⟨_, hF_anal, _, _⟩, hF_int, hF_decay⟩ := hL1
  have hF_vert : Complex.VerticalIntegrable F 0 :=
    hF_int.congr (Eventually.of_forall fun s ↦ by simp)
  have hlim : HasBromwichLimit 0 F (bromwichHalfPlane 0 F) :=
    hasBromwichLimit_bromwichHalfPlane_of_verticalIntegrable hF_vert
  refine ⟨hlim, hlim.hasBromwichSeqLimit, ?_⟩
  have hrect_zero : ∀ R : ℝ, 0 < R →
      I * ((∫ y in (-R)..R, F ((R : ℂ) + (y : ℂ) * I)) -
            ∫ y in (-R)..R, F ((y : ℂ) * I)) =
        (∫ x in (0 : ℝ)..R, F ((x : ℂ) + (R : ℂ) * I)) -
          ∫ x in (0 : ℝ)..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
    intro R hR
    let boxMap : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * I
    let K : Set ℂ := boxMap '' (Icc (0 : ℝ) R ×ˢ Icc (-R) R)
    have hK_cpct : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    have hK_sub : K ⊆ {p : ℂ | 0 ≤ p.re} := by
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      simpa [boxMap] using hxy.1.1
    obtain ⟨M_R, hM_R⟩ := hK_cpct.exists_bound_of_continuousOn (hcont.mono hK_sub)
    have hmem_K : ∀ ε ∈ Icc (0 : ℝ) R, ∀ y ∈ Icc (-R) R,
        (ε : ℂ) + (y : ℂ) * I ∈ K := fun ε hε y hy ↦ ⟨(ε, y), ⟨hε, hy⟩, rfl⟩
    have hLHS_vert : Tendsto (fun ε : ℝ ↦ ∫ y in (-R)..R, F ((ε : ℂ) + (y : ℂ) * I))
        (𝓝[>] 0) (𝓝 (∫ y in (-R)..R, F ((y : ℂ) * I))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_R)
        ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        have hcont_y : Continuous fun y : ℝ ↦ F ((ε : ℂ) + (y : ℂ) * I) :=
          hF_anal.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simpa using hε.1
        exact hcont_y.aestronglyMeasurable.restrict
      · filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        refine Eventually.of_forall fun y hy ↦ ?_
        rw [uIoc_of_le (by linarith : -R ≤ R)] at hy
        exact hM_R _ (hmem_K ε ⟨hε.1.le, hε.2.le⟩ y ⟨hy.1.le, hy.2⟩)
      · refine Eventually.of_forall fun y hy ↦ ?_
        rw [uIoc_of_le (by linarith : -R ≤ R)] at hy
        have harg : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + (y : ℂ) * I) (𝓝[>] 0)
            (𝓝[{p : ℂ | 0 ≤ p.re}] ((y : ℂ) * I)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨((Complex.continuous_ofReal.continuousAt.tendsto.add
                tendsto_const_nhds).mono_left nhdsWithin_le_nhds).trans_eq (by simp),
              eventually_nhdsWithin_of_forall fun ε hε ↦ by simpa using hε.le⟩
        exact (hcont ((y : ℂ) * I) (by simp)).tendsto.comp harg
    have hhoriz_eps (s : ℝ) (hs : s ∈ Icc (-R) R) :
        Tendsto (fun ε : ℝ ↦ ∫ x in ε..R, F ((x : ℂ) + (s : ℂ) * I))
          (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, F ((x : ℂ) + (s : ℂ) * I))) := by
      have hcont_h : ContinuousOn (fun x : ℝ ↦ F ((x : ℂ) + (s : ℂ) * I)) (Icc 0 R) :=
        hcont.comp (by fun_prop) fun x hx ↦ by simpa using hx.1
      have htail : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..ε, F ((x : ℂ) + (s : ℂ) * I))
          (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hzero_m : Tendsto (fun ε : ℝ ↦ ε * M_R) (𝓝[>] 0) (𝓝 0) := by
          simpa using
            ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul_const
              M_R
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero_m
        filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ε)
          (f := fun x : ℝ ↦ F ((x : ℂ) + (s : ℂ) * I)) (C := M_R) fun x hx ↦ by
          rw [uIoc_of_le hε.1.le] at hx
          exact hM_R _ (hmem_K x ⟨hx.1.le, hx.2.trans hε.2.le⟩ s hs)
        simpa only [sub_zero, abs_of_pos hε.1, mul_comm M_R] using hconst
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ∫ x in ε..R, F ((x : ℂ) + (s : ℂ) * I) =
            (∫ x in (0 : ℝ)..R, F ((x : ℂ) + (s : ℂ) * I)) -
              ∫ x in (0 : ℝ)..ε, F ((x : ℂ) + (s : ℂ) * I) := by
        filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        have h0ε : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (s : ℂ) * I)) volume 0 ε :=
          (hcont_h.mono (Icc_subset_Icc_right hε.2.le)).intervalIntegrable_of_Icc hε.1.le
        have hεR : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (s : ℂ) * I)) volume ε R :=
          (hcont_h.mono (Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc hε.2.le
        exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h0ε hεR)
      have hsub : Tendsto (fun ε : ℝ ↦
          (∫ x in (0 : ℝ)..R, F ((x : ℂ) + (s : ℂ) * I)) -
            ∫ x in (0 : ℝ)..ε, F ((x : ℂ) + (s : ℂ) * I))
          (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, F ((x : ℂ) + (s : ℂ) * I))) := by
        simpa using (tendsto_const_nhds.sub htail)
      exact hsub.congr' (hev.mono fun _ h ↦ h.symm)
    have hRHS_lim : Tendsto (fun ε : ℝ ↦
        (∫ x in ε..R, F ((x : ℂ) + (R : ℂ) * I)) -
          ∫ x in ε..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
        (𝓝[>] 0) (𝓝 ((∫ x in (0 : ℝ)..R, F ((x : ℂ) + (R : ℂ) * I)) -
          ∫ x in (0 : ℝ)..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I))) :=
      (hhoriz_eps R ⟨by linarith, le_rfl⟩).sub (hhoriz_eps (-R) ⟨le_rfl, by linarith⟩)
    have hLHS_lim : Tendsto (fun ε : ℝ ↦
        I * ((∫ y in (-R)..R, F ((R : ℂ) + (y : ℂ) * I)) -
          ∫ y in (-R)..R, F ((ε : ℂ) + (y : ℂ) * I)))
        (𝓝[>] 0) (𝓝 (I * ((∫ y in (-R)..R, F ((R : ℂ) + (y : ℂ) * I)) -
          ∫ y in (-R)..R, F ((y : ℂ) * I)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hLHS_vert)
    have hrect_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        I * ((∫ y in (-R)..R, F ((R : ℂ) + (y : ℂ) * I)) -
          ∫ y in (-R)..R, F ((ε : ℂ) + (y : ℂ) * I)) =
        (∫ x in ε..R, F ((x : ℂ) + (R : ℂ) * I)) -
          ∫ x in ε..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
      filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
        ((ε : ℂ) + ((-R : ℝ) : ℂ) * I) ((R : ℂ) + (R : ℂ) * I)
        (hF_anal.differentiableOn.mono fun ζ hζ ↦ by
          have hmem : ζ.re ∈ uIcc ε R := by simpa using hζ.1
          rw [uIcc_of_le hε.2.le] at hmem
          exact hε.1.trans_le hmem.1)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add, smul_eq_mul] at hrect
      linear_combination hrect
    exact tendsto_nhds_unique (hLHS_lim.congr' hrect_eps) hRHS_lim
  obtain ⟨R₀, _, hR_bd⟩ := eventually_norm_lt_of_tendsto_halfPlane
    (fun p ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg p) b) (norm_nonneg (F p))) hF_decay
    zero_lt_one
  have hzero_int : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, F ((y : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htend0 : Tendsto (fun R : ℝ ↦ 4 * R ^ (1 - b)) atTop (𝓝 0) := by
      simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).const_mul 4
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
    filter_upwards [eventually_gt_atTop (max R₀ 1)] with R hR
    have hR₀_lt : R₀ < R := (le_max_left R₀ 1).trans_lt hR
    have h1_lt : 1 < R := (le_max_right R₀ 1).trans_lt hR
    have hR0 : 0 < R := zero_lt_one.trans h1_lt
    have hb0 : 0 < b := zero_lt_one.trans hb
    have hbd_pt : ∀ {ζ : ℂ}, 0 < ζ.re → R ≤ ‖ζ‖ → ‖F ζ‖ ≤ R ^ (-b) := fun {ζ} hζ_re hζ_R ↦ by
      have hR₀_ζ : R₀ < ‖ζ‖ := hR₀_lt.trans_le hζ_R
      have hζ_norm_pos : 0 < ‖ζ‖ := hR0.trans_le hζ_R
      have hlt1 := hR_bd ζ hζ_re hR₀_ζ
      have hpow_le : ‖ζ‖ ^ (-b) ≤ R ^ (-b) := by
        rw [Real.rpow_neg hζ_norm_pos.le, Real.rpow_neg hR0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hR0 b) (Real.rpow_le_rpow hR0.le hζ_R hb0.le)
      have hF_le : ‖F ζ‖ ≤ ‖ζ‖ ^ (-b) := by
        have hb_pos : 0 < ‖ζ‖ ^ b := Real.rpow_pos_of_pos hζ_norm_pos b
        calc ‖F ζ‖ = (‖ζ‖ ^ b)⁻¹ * (‖ζ‖ ^ b * ‖F ζ‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
          _ ≤ (‖ζ‖ ^ b)⁻¹ * 1 := mul_le_mul_of_nonneg_left hlt1.le (inv_nonneg.mpr hb_pos.le)
          _ = ‖ζ‖ ^ (-b) := by rw [mul_one, Real.rpow_neg hζ_norm_pos.le]
      exact hF_le.trans hpow_le
    have hpow_simp : R * R ^ (-b) = R ^ (1 - b) := by
      rw [show R * R ^ (-b) = R ^ (1 : ℝ) * R ^ (-b) by rw [Real.rpow_one],
        ← Real.rpow_add hR0, sub_eq_add_neg]
    have hvert : ‖∫ y in (-R)..R, F ((R : ℂ) + (y : ℂ) * I)‖ ≤ 2 * R ^ (1 - b) := by
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (f := fun y : ℝ ↦ F ((R : ℂ) + (y : ℂ) * I)) (C := R ^ (-b)) fun y _ ↦ by
        refine hbd_pt (by simpa using hR0) ?_
        have hre := Complex.abs_re_le_norm ((R : ℂ) + (y : ℂ) * I)
        simpa [abs_of_pos hR0] using hre
      refine hconst.trans_eq ?_
      rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]
      calc R ^ (-b) * (2 * R) = 2 * (R * R ^ (-b)) := by ring
        _ = 2 * R ^ (1 - b) := by rw [hpow_simp]
    have hhoriz (s : ℝ) (hs : |s| = R) :
        ‖∫ x in (0 : ℝ)..R, F ((x : ℂ) + (s : ℂ) * I)‖ ≤ R ^ (1 - b) := by
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R)
        (f := fun x : ℝ ↦ F ((x : ℂ) + (s : ℂ) * I)) (C := R ^ (-b)) fun x hx ↦ by
        rw [uIoc_of_le hR0.le] at hx
        refine hbd_pt (by simpa using hx.1) ?_
        have him := Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * I)
        simpa [hs] using him
      refine hconst.trans_eq ?_
      rw [sub_zero, abs_of_pos hR0, mul_comm, hpow_simp]
    have hid := hrect_zero R hR0
    have heq_vert : I * ∫ y in (-R)..R, F ((y : ℂ) * I) =
        (I * ∫ y in (-R)..R, F ((R : ℂ) + (y : ℂ) * I)) -
          ((∫ x in (0 : ℝ)..R, F ((x : ℂ) + (R : ℂ) * I)) -
            ∫ x in (0 : ℝ)..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
      linear_combination -hid
    calc ‖∫ y in (-R)..R, F ((y : ℂ) * I)‖
        = ‖I * ∫ y in (-R)..R, F ((y : ℂ) * I)‖ := by rw [norm_mul, norm_I, one_mul]
      _ ≤ ‖I * ∫ y in (-R)..R, F ((R : ℂ) + (y : ℂ) * I)‖ +
            (‖∫ x in (0 : ℝ)..R, F ((x : ℂ) + (R : ℂ) * I)‖ +
              ‖∫ x in (0 : ℝ)..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖) := by
          rw [heq_vert]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ 2 * R ^ (1 - b) + (R ^ (1 - b) + R ^ (1 - b)) := by
          rw [norm_mul, norm_I, one_mul]
          exact add_le_add hvert (add_le_add (hhoriz R (abs_of_pos hR0))
            (hhoriz (-R) (by rw [abs_neg, abs_of_pos hR0])))
      _ = 4 * R ^ (1 - b) := by ring
  have htend_full := intervalIntegral_tendsto_integral hF_int tendsto_neg_atTop_atBot tendsto_id
  have hint_zero : ∫ y : ℝ, F ((y : ℂ) * I) = 0 := tendsto_nhds_unique htend_full hzero_int
  simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
  rw [show (∫ s : ℝ, _) = ∫ y : ℝ, F ((y : ℂ) * I) from
      integral_congr_ae (Eventually.of_forall fun s ↦ by simp),
    hint_zero, mul_zero]

/-- For a function `F` analytic on `0 < Re(p)` with `O(‖p‖^(-5/4))` decay, vertical domination
by an integrable majorant `dom`, and a.e. boundary limits on `Re(p) = 0`, the boundary Bromwich
integral `bromwichHalfPlane 0 F` is uniformly bounded on `ℝ`, vanishes for all `t ≤ 0`, and
represents `F p = LaplaceTransform.complexLaplace (bromwichHalfPlane 0 F) p` on `0 < Re(p)`. -/
theorem bromwich_props_of_five_fourths {F : ℂ → ℂ} {C : ℝ} {dom : ℝ → ℝ}
    (hC : 0 ≤ C) (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | 0 < p.re})
    (hF_bd : ∀ {ζ : ℂ}, 0 < ζ.re → ‖F ζ‖ ≤ C * ‖ζ‖ ^ (-(5 / 4 : ℝ)))
    (hdom : Integrable dom volume)
    (hdom_bd : ∀ {x y : ℝ}, 0 ≤ x → y ≠ 0 → ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y)
    (hF_lim : HasBoundaryLimitsAE 0 F) :
    (∀ t : ℝ, ‖bromwichHalfPlane 0 F t‖ ≤ (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖dom y‖) ∧
    (∀ {t : ℝ}, t ≤ 0 → bromwichHalfPlane 0 F t = 0) ∧
    (∀ {p : ℂ}, 0 < p.re → F p = LaplaceTransform.complexLaplace (bromwichHalfPlane 0 F) p) := by
  have hF_decay : Tendsto F (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_atTop : Tendsto (fun p : ℂ ↦ ‖p‖)
        (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) atTop :=
      (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
    have hlim : Tendsto (fun p : ℂ ↦ C * ‖p‖ ^ (-(5 / 4 : ℝ)))
        (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
      rw [← abs_of_nonneg hC]
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp
        hnorm_atTop).const_mul |C|
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)] with p hp
    exact hF_bd hp
  obtain ⟨hbd, hconc, hnonpos, _⟩ :=
    bromwich_props_of_halfPlaneDecay hF_anal hF_lim hF_decay hdom hdom_bd
  exact ⟨fun t ↦ by simpa only [zero_mul, Real.exp_zero, mul_one] using hbd t,
    fun {t} ht ↦ hnonpos ht, fun {p} hp ↦ ((theorem1Conclusions_iff.mp hconc).1 p hp).2⟩

/-! ### Section 2(b) Hausdorff–Young estimates and tempered distributions -/

private lemma fourierBoundaryInv_eq_fourier_smul (F : ℂ → ℂ) (t : ℝ) :
    fourierBoundaryInv F t =
      (2 * (Real.pi : ℂ))⁻¹ * 𝓕 (fun s : ℝ ↦ F ((s : ℂ) * I)) ((2 * Real.pi)⁻¹ • t) := by
  rw [fourierBoundaryInv_def, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (F ((s : ℂ) * I)), show -2 * Real.pi * s * ((2 * Real.pi)⁻¹ • t) =
    -(s * t) by rw [smul_eq_mul]; field_simp [Real.pi_ne_zero]]
  congr 2; push_cast; ring

private lemma eLpNorm_scaled_eq {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ) (w : ℝ → ℂ) :
    eLpNorm (fun t : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * w (t / (2 * Real.pi)))
      (ENNReal.ofReal ℓ).conjExponent volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(1 / ℓ))) *
        eLpNorm w (ENNReal.ofReal ℓ).conjExponent volume := by
  let q : ℝ≥0∞ := (ENNReal.ofReal ℓ).conjExponent
  have hfun : (fun t : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * w (t / (2 * Real.pi))) =
      (2 * (Real.pi : ℂ))⁻¹ • fun t : ℝ ↦ w ((2 * Real.pi)⁻¹ • t) :=
    funext fun t ↦ by simp [div_eq_inv_mul, smul_eq_mul]
  rw [hfun, eLpNorm_const_smul,
    Measure.eLpNorm_comp_inv_smul volume w Real.two_pi_pos.ne' q]
  have hnorm_pi : ‖(2 * (Real.pi : ℂ))⁻¹‖ₑ = ENNReal.ofReal (2 * Real.pi)⁻¹ := by
    rw [← ofReal_norm, norm_inv, ← ofReal_ofNat, ← ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le]
  rw [show (Module.finrank ℝ ℝ : ℝ) = 1 by simp, abs_of_pos Real.two_pi_pos, hnorm_pi,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
  congr 2
  rcases hℓ1.eq_or_lt with rfl | hℓ_lt
  · simp [q, ENNReal.ofReal_one, ENNReal.HolderConjugate.one_top.conjExponent_eq,
      Real.rpow_neg_one]
  · let ℓ' : ℝ := Real.conjExponent ℓ
    have hconj : ℓ.HolderConjugate ℓ' := Real.HolderConjugate.conjExponent hℓ_lt
    have hexp : -(1 : ℝ) + 1 / ℓ' = -(1 / ℓ) := by
      have := hconj.inv_add_inv_eq_one; simp only [one_div] at this ⊢; linarith
    dsimp only [q]
    rw [@ENNReal.HolderConjugate.conjExponent_eq (ENNReal.ofReal ℓ) (ENNReal.ofReal ℓ')
        hconj.ennrealOfReal, ENNReal.toReal_ofReal hconj.symm.nonneg,
      ← Real.rpow_neg_one (2 * Real.pi), ← Real.rpow_add Real.two_pi_pos, hexp]

private lemma eLpNorm_fourierBoundaryInv_eq {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ) (F : ℂ → ℂ) :
    eLpNorm (fourierBoundaryInv F) (ENNReal.ofReal ℓ).conjExponent volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(1 / ℓ))) *
        eLpNorm (𝓕 (fun s : ℝ ↦ F ((s : ℂ) * I))) (ENNReal.ofReal ℓ).conjExponent volume := by
  have hfun : fourierBoundaryInv F =
      fun t : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        𝓕 (fun s : ℝ ↦ F ((s : ℂ) * I)) (t / (2 * Real.pi)) :=
    funext fun t ↦ (fourierBoundaryInv_eq_fourier_smul F t).trans (by
      simp [smul_eq_mul, div_eq_inv_mul])
  rw [hfun]
  exact eLpNorm_scaled_eq hℓ1 _

/-- Conjugate exponent identity `(ENNReal.ofReal ℓ).conjExponent = ENNReal.ofReal (ℓ / (ℓ - 1))`
for `1 < ℓ`. -/
lemma conjExponent_ofReal_div_sub_one {ℓ : ℝ} (hℓ : 1 < ℓ) :
    (ENNReal.ofReal ℓ).conjExponent = ENNReal.ofReal (ℓ / (ℓ - 1)) := by
  have hconj : ℓ.HolderConjugate (ℓ / (ℓ - 1)) := Real.HolderConjugate.conjExponent hℓ
  exact @ENNReal.HolderConjugate.conjExponent_eq (ENNReal.ofReal ℓ) (ENNReal.ofReal (ℓ / (ℓ - 1)))
    hconj.ennrealOfReal

/-- Relation between the rescaled vertical measure `(2π)⁻¹ • volume` and `volume` in `L^ℓ`:
`‖s ↦ F(is)‖_{L^ℓ((2π)⁻¹ ds)} = (2π)^(-1/ℓ) ‖s ↦ F(is)‖_{L^ℓ(ds)}`. -/
lemma eLpNorm_boundary_measure_eq {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ) (F : ℂ → ℂ) :
    eLpNorm (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ)
        ((ENNReal.ofReal (2 * Real.pi)⁻¹) • volume) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(1 / ℓ))) *
        eLpNorm (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ) volume := by
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr Real.two_pi_pos)).ne', smul_eq_mul, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith),
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr Real.two_pi_pos),
    Real.inv_rpow Real.two_pi_pos.le, ← Real.rpow_neg Real.two_pi_pos.le, one_div]

/-- Unrescaled Hausdorff–Young inequality for `fourierBoundaryInv` with `1 ≤ ℓ ≤ 2`:
`‖fourierBoundaryInv F‖_{ℓ'} ≤ (2π)^(-1/ℓ) ‖s ↦ F(is)‖_ℓ`. -/
theorem hausdorffYoung_unscaled_le {ℓ : ℝ} {F : ℂ → ℂ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2)
    (hF1 : Integrable (fun s : ℝ ↦ F ((s : ℂ) * I)) volume) :
    eLpNorm (fourierBoundaryInv F) (ENNReal.ofReal ℓ).conjExponent volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(1 / ℓ))) *
        eLpNorm (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ) volume := by
  rw [eLpNorm_fourierBoundaryInv_eq hℓ1 F]
  gcongr
  exact hF1.eLpNorm_fourier_le (by simpa using ENNReal.ofReal_le_ofReal hℓ1)
    (by simpa using ENNReal.ofReal_le_ofReal hℓ2)

/-- Rescaled Hausdorff–Young inequality for `fourierBoundaryInv` with `1 ≤ ℓ ≤ 2`:
`‖fourierBoundaryInv F‖_{ℓ'} ≤ (2π)^((ℓ-1)/ℓ) ((2π)⁻¹^(1/ℓ) ‖s ↦ F(is)‖_ℓ)`. -/
theorem hausdorffYoung_rescaled_le {ℓ : ℝ} {F : ℂ → ℂ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2)
    (hF1 : Integrable (fun s : ℝ ↦ F ((s : ℂ) * I)) volume) :
    eLpNorm (fourierBoundaryInv F) (ENNReal.ofReal ℓ).conjExponent volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ ((ℓ - 1) / ℓ)) *
        (ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ (1 / ℓ)) *
          eLpNorm (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ) volume) := by
  refine (hausdorffYoung_unscaled_le hℓ1 hℓ2 hF1).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ ((ℓ - 1) / ℓ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi])
      (div_nonneg (sub_nonneg.mpr hℓ1) (by linarith))
  rw [Real.inv_rpow Real.two_pi_pos.le, ← Real.rpow_neg Real.two_pi_pos.le]
  exact le_mul_of_one_le_left (by positivity) h1

/-- For `1 ≤ ℓ ≤ 2`, if `s ↦ F(is)` lies in `L¹ ∩ L^ℓ(ℝ)`, then `fourierBoundaryInv F`
belongs to `L^{ℓ'}(ℝ)` for the conjugate exponent `ℓ'`. -/
theorem hausdorffYoung_rescaled_memLp {ℓ : ℝ} {F : ℂ → ℂ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2)
    (hF1 : Integrable (fun s : ℝ ↦ F ((s : ℂ) * I)) volume)
    (hFℓ : MemLp (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ) volume) :
    MemLp (fourierBoundaryInv F) (ENNReal.ofReal ℓ).conjExponent volume := by
  rw [memLp_iff]
  exact (hausdorffYoung_unscaled_le hℓ1 hℓ2 hF1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFℓ.eLpNorm_lt_top)

private lemma quasiMeasurePreserving_mul_left_real {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ ↦ c * x) volume volume := by
  have hmap : Measure.map (fun x : ℝ ↦ c • x) (volume : Measure ℝ) =
      ENNReal.ofReal |(c ^ Module.finrank ℝ ℝ)⁻¹| • volume :=
    Measure.map_addHaar_smul volume hc
  refine ⟨(continuous_const.mul continuous_id :
    Continuous fun x : ℝ ↦ c * x).measurable.aemeasurable, ?_⟩
  simp_rw [← smul_eq_mul]; rw [hmap]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

private noncomputable def twoPiScaleEquiv : ℝ ≃L[ℝ] ℝ :=
  { LinearEquiv.smulOfNeZero ℝ ℝ (2 * Real.pi) Real.two_pi_pos.ne' with
    continuous_toFun := continuous_const_smul _
    continuous_invFun := continuous_const_smul _ }

private lemma twoPiScaleEquiv_apply (u : ℝ) : twoPiScaleEquiv u = 2 * Real.pi * u := rfl

private lemma fourier_schwartz_comp_two_pi (φ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ twoPiScaleEquiv φ)) s =
      (2 * (Real.pi : ℂ))⁻¹ * (𝓕 φ) (s / (2 * Real.pi)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    SchwartzMap.fourier_coe φ, Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun u : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * u * s) * I) •
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ twoPiScaleEquiv φ : ℝ → ℂ) u) =
      fun u : ℝ ↦ (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * t * (s / (2 * Real.pi))) * I) • φ t)
          (2 * Real.pi * u) := by
    ext u
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      twoPiScaleEquiv_apply]
    congr 2
    rw [show -2 * Real.pi * (2 * Real.pi * u) * (s / (2 * Real.pi)) = -2 * Real.pi * u * s by
      field_simp [Real.pi_ne_zero]]
  rw [heq, Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * (s / (2 * Real.pi))) * I) • φ t)
    (2 * Real.pi), Complex.real_smul, abs_inv, abs_of_pos Real.two_pi_pos]
  push_cast
  rfl

/-- General Hausdorff–Young boundary theorem without any `L¹` assumption: for `1 ≤ ℓ ≤ 2` and
`s ↦ F(is) ∈ L^ℓ(ℝ)`, there exists `f ∈ L^{ℓ'}(ℝ)` (`1/ℓ + 1/ℓ' = 1`) satisfying the sharp
unweighted bound `‖f‖_{ℓ'} ≤ (2π)^(-1/ℓ) ‖F(i·)‖_ℓ`, the sharp rescaled bound
`‖f‖_{ℓ'} ≤ ‖F(i·)‖_{L^ℓ((2π)⁻¹ ds)}`, the bound with `(2π)^((ℓ-1)/ℓ)`, the exact distributional
Fourier pairing against Schwartz test functions `φ : 𝓢(ℝ, ℂ)`, and almost-everywhere agreement with
`fourierBoundaryInv F` whenever `F(i·) ∈ L¹(ℝ)`. -/
theorem hausdorffYoung_of_memLp {ℓ : ℝ} {F : ℂ → ℂ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2)
    (hFℓ : MemLp (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ) volume) :
    ∃ f : ℝ → ℂ,
      MemLp f (ENNReal.ofReal ℓ).conjExponent volume ∧
      eLpNorm f (ENNReal.ofReal ℓ).conjExponent volume ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (-(1 / ℓ))) *
          eLpNorm (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ) volume ∧
      eLpNorm f (ENNReal.ofReal ℓ).conjExponent volume ≤
        eLpNorm (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ)
          ((ENNReal.ofReal (2 * Real.pi)⁻¹) • volume) ∧
      eLpNorm f (ENNReal.ofReal ℓ).conjExponent volume ≤
        ENNReal.ofReal ((2 * Real.pi) ^ ((ℓ - 1) / ℓ)) *
          eLpNorm (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ)
            ((ENNReal.ofReal (2 * Real.pi)⁻¹) • volume) ∧
      (∀ φ : 𝓢(ℝ, ℂ),
        ∫ t : ℝ, φ t * f t =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ s : ℝ, (𝓕 φ) (s / (2 * Real.pi)) * F ((s : ℂ) * I)) ∧
      (Integrable (fun s : ℝ ↦ F ((s : ℂ) * I)) volume →
        f =ᵐ[volume] fourierBoundaryInv F) := by
  let g : ℝ → ℂ := fun s ↦ F ((s : ℂ) * I)
  let p : ℝ≥0∞ := ENNReal.ofReal ℓ
  have hp1 : Fact (1 ≤ p) := ⟨by simpa [p] using ENNReal.ofReal_le_ofReal hℓ1⟩
  have hp2 : p ≤ 2 := by simpa [p] using ENNReal.ofReal_le_ofReal hℓ2
  let v : Lp ℂ p.conjExponent volume := MeasureTheory.fourierTransformLp ℝ p hp2 (hFℓ.toLp g)
  let f : ℝ → ℂ := fun t ↦ (2 * (Real.pi : ℂ))⁻¹ * (v : ℝ → ℂ) (t / (2 * Real.pi))
  have hv_le : eLpNorm (v : ℝ → ℂ) p.conjExponent volume ≤ eLpNorm g p volume := by
    calc eLpNorm (v : ℝ → ℂ) p.conjExponent volume
        = eLpNorm v p.conjExponent volume := rfl
      _ ≤ eLpNorm (hFℓ.toLp g) p volume :=
          MeasureTheory.eLpNorm_fourierTransformLp_le hp2 (hFℓ.toLp g)
      _ = eLpNorm g p volume := eLpNorm_congr_ae hFℓ.coeFn_toLp
  have hf_le_unscaled : eLpNorm f p.conjExponent volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(1 / ℓ))) * eLpNorm g p volume := by
    rw [show p = ENNReal.ofReal ℓ from rfl, eLpNorm_scaled_eq hℓ1 (v : ℝ → ℂ)]
    exact mul_le_mul_right hv_le _
  have hf_mem : MemLp f p.conjExponent volume := by
    rw [memLp_iff]
    exact hf_le_unscaled.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFℓ.eLpNorm_lt_top)
  have hf_le_weighted : eLpNorm f p.conjExponent volume ≤
      eLpNorm g p ((ENNReal.ofReal (2 * Real.pi)⁻¹) • volume) := by
    dsimp only [g, p]
    rwa [eLpNorm_boundary_measure_eq hℓ1 F]
  have hpi_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * Real.pi) ^ ((ℓ - 1) / ℓ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi])
        (div_nonneg (sub_nonneg.mpr hℓ1) (by linarith)))
  have hf_le_e17 : eLpNorm f p.conjExponent volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ ((ℓ - 1) / ℓ)) *
        eLpNorm g p ((ENNReal.ofReal (2 * Real.pi)⁻¹) • volume) :=
    hf_le_weighted.trans (le_mul_of_one_le_left (by positivity) hpi_ge_one)
  have hf_pair : ∀ φ : 𝓢(ℝ, ℂ), ∫ t : ℝ, φ t * f t =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, (𝓕 φ) (s / (2 * Real.pi)) * g s := by
    intro φ
    let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ twoPiScaleEquiv φ
    have hlhs : ∫ t : ℝ, φ t * f t = ∫ u : ℝ, ψ u • (v : ℝ → ℂ) u := by
      have hpull : ∀ t : ℝ, φ t * f t =
          (2 * (Real.pi : ℂ))⁻¹ *
            ((fun u : ℝ ↦ ψ u • (v : ℝ → ℂ) u) ((2 * Real.pi)⁻¹ * t)) := fun t ↦ by
        dsimp only [f, ψ]
        rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
          twoPiScaleEquiv_apply, smul_eq_mul,
          show 2 * Real.pi * ((2 * Real.pi)⁻¹ * t) = t by field_simp [Real.pi_ne_zero],
          div_eq_inv_mul]
        ring
      simp_rw [hpull]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ ↦ ψ u • (v : ℝ → ℂ) u)
          (2 * Real.pi)⁻¹, inv_inv, Complex.real_smul, abs_of_pos Real.two_pi_pos]
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
        Real.pi_ne_zero)), one_mul]
    have hdist : ∫ u : ℝ, ψ u • (v : ℝ → ℂ) u = ∫ s : ℝ, (𝓕 ψ) s • (hFℓ.toLp g : ℝ → ℂ) s := by
      rw [← Lp.toTemperedDistribution_apply v ψ,
        show v = MeasureTheory.fourierTransformLp ℝ p hp2 (hFℓ.toLp g) from rfl,
        MeasureTheory.fourierTransformLp_toTemperedDistribution_eq hp2 (hFℓ.toLp g),
        TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    have hrhs : ∫ s : ℝ, (𝓕 ψ) s • (hFℓ.toLp g : ℝ → ℂ) s =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, (𝓕 φ) (s / (2 * Real.pi)) * g s := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hFℓ.coeFn_toLp.mono fun s hs ↦ ?_)
      dsimp only [g] at hs ⊢
      rw [hs, smul_eq_mul, fourier_schwartz_comp_two_pi φ s, mul_assoc]
    exact hlhs.trans (hdist.trans hrhs)
  refine ⟨f, hf_mem, hf_le_unscaled, hf_le_weighted, hf_le_e17, hf_pair, fun hg1 ↦ ?_⟩
  have hqmp := quasiMeasurePreserving_mul_left_real (inv_ne_zero Real.two_pi_pos.ne')
  have hv_ae : (v : ℝ → ℂ) =ᵐ[volume] 𝓕 g :=
    MeasureTheory.fourierTransformLp_eq_fourier_ae hp2 hg1 hFℓ
  filter_upwards [hqmp.ae hv_ae] with t ht
  rw [fourierBoundaryInv_eq_fourier_smul F t, show (2 * Real.pi)⁻¹ • t = (2 * Real.pi)⁻¹ * t from
    smul_eq_mul _ _]
  dsimp only [f] at ht ⊢
  rw [show t / (2 * Real.pi) = (2 * Real.pi)⁻¹ * t by ring, ht]

/-- Tempered-distribution inverse Fourier transform: for every `ℓ ≥ 1` (in particular `ℓ > 2`) and
`s ↦ F(is) ∈ L^ℓ(ℝ)`, the boundary inverse Fourier transform exists as a tempered distribution
`T : 𝓢'(ℝ, ℂ)` pairing with every Schwartz function `φ : 𝓢(ℝ, ℂ)` via
`T φ = (2π)⁻¹ ∫ (𝓕 φ)(s / (2π)) F(is) ds`. -/
theorem boundary_temperedDistribution_of_memLp {ℓ : ℝ} {F : ℂ → ℂ} (hℓ1 : 1 ≤ ℓ)
    (hFℓ : MemLp (fun s : ℝ ↦ F ((s : ℂ) * I)) (ENNReal.ofReal ℓ) volume) :
    ∃ T : 𝓢'(ℝ, ℂ), ∀ φ : 𝓢(ℝ, ℂ),
      T φ = (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s : ℝ, (𝓕 φ) (s / (2 * Real.pi)) * F ((s : ℂ) * I) := by
  let g : ℝ → ℂ := fun s ↦ F ((s : ℂ) * I)
  let p : ℝ≥0∞ := ENNReal.ofReal ℓ
  have hp1 : Fact (1 ≤ p) := ⟨by simpa [p] using ENNReal.ofReal_le_ofReal hℓ1⟩
  let L : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ twoPiScaleEquiv)
  let T : 𝓢'(ℝ, ℂ) := PointwiseConvergenceCLM.precomp ℂ L (hFℓ.toLp g : 𝓢'(ℝ, ℂ))
  refine ⟨T, fun φ ↦ ?_⟩
  rw [show T φ = (hFℓ.toLp g : 𝓢'(ℝ, ℂ)) (L φ) from rfl, Lp.toTemperedDistribution_apply,
    ← integral_const_mul]
  refine integral_congr_ae (hFℓ.coeFn_toLp.mono fun s hs ↦ ?_)
  have hL : (L φ) s = (2 * (Real.pi : ℂ))⁻¹ * (𝓕 φ) (s / (2 * Real.pi)) := by
    dsimp only [L]
    rw [ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply]
    exact fourier_schwartz_comp_two_pi φ s
  dsimp only [g] at hs ⊢
  rw [hs, smul_eq_mul, hL, mul_assoc]

end

end Papers.arxiv_2411_12932
