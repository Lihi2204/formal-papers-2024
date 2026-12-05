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
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Papers.arxiv_2411_12932.BoundaryTransforms
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Concrete Example and Non-Representability (`arXiv:2411.12932`, Sections 2(c) and 2(e))

Formalizes the concrete analytic example $F(p) = ((1 + p) p^{1/4})^{-1}$ from Section 2(c)
(including its analyticity, vertical boundary integrability, Bromwich boundedness, vanishing for
`t ≤ 0`, Laplace representation, `O(|p|^(-5/4))` limit disproof, and `b < 5/4` decay repair) and
the Section 2(e) non-representability theorems for $e^{1/p^2}$.

## Main declarations

- Section 2(c): `Papers.«arxiv-2411.12932».exampleFunc_analyticOn`,
  `Papers.«arxiv-2411.12932».exampleFunc_tendsto_boundary`,
  `Papers.«arxiv-2411.12932».exampleFunc_boundary_integrable`,
  `Papers.«arxiv-2411.12932».exampleFunc_bromwich_bounded`,
  `Papers.«arxiv-2411.12932».exampleFunc_five_fourths_tendsto_one`,
  `Papers.«arxiv-2411.12932».exampleFunc_five_fourths_limit_disproof`,
  `Papers.«arxiv-2411.12932».exampleFunc_decay_of_lt_five_fourths`,
  `Papers.«arxiv-2411.12932».exampleFunc_uniformHalfPlaneDecay`,
  `Papers.«arxiv-2411.12932».exampleFunc_theorem1Hypotheses`,
  `Papers.«arxiv-2411.12932».exampleFunc_lemma1Hypotheses`,
  `Papers.«arxiv-2411.12932».exampleFunc_bromwich_eq_zero_of_nonpos`,
  `Papers.«arxiv-2411.12932».exampleFunc_bromwich_zero_eq_zero`,
  `Papers.«arxiv-2411.12932».exampleFunc_laplace_eq`.
- Section 2(e): `Papers.«arxiv-2411.12932».complexLaplace_norm_le_of_memLp`,
  `Papers.«arxiv-2411.12932».exp_inv_sq_not_laplace_of_memLp`,
  `Papers.«arxiv-2411.12932».exp_inv_sq_not_laplace_of_integrableOn_exp`.

## Source correspondence

In `main.tex`:
- Section 2(c) (`main.tex:212-218`): `exampleFunc_analyticOn` through `exampleFunc_laplace_eq`.
- Section 2(e) (`main.tex:286-294`, `\eqref{e27}`): `complexLaplace_norm_le_of_memLp`,
  `exp_inv_sq_not_laplace_of_memLp`, `exp_inv_sq_not_laplace_of_integrableOn_exp`.

## Formalization notes

- On `main.tex:215`, the paper asserts `\lim_{|p| \to \infty} |p|^{5/4} F(p) = 0` for
  `F(p) = ((1 + p) * p^(1/4))⁻¹`. In fact `‖p‖^(5/4) * ‖F(p)‖ → 1`, disproved in
  `exampleFunc_five_fourths_limit_disproof` and repaired for every `b < 5/4` in
  `exampleFunc_decay_of_lt_five_fourths`.
- On `main.tex:286`, `\int_0^\ell |f(t)|^\ell dt < c` is a typographical error for
  `\int_0^\infty |f(t)|^\ell dt < c` (used in eq. (2.12)).
-/

public section

namespace Papers.arxiv_2411_12932

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

/-! ### Section 2(c): Concrete analytic example `((1 + p) * p^(1/4))⁻¹` -/

private lemma norm_one_add_ge_one {p : ℂ} (hp : 0 ≤ p.re) : 1 ≤ ‖1 + p‖ :=
  (show (1 : ℝ) ≤ (1 + p).re by simp [hp]).trans (Complex.re_le_norm _)

private lemma norm_le_norm_one_add {p : ℂ} (hp : 0 ≤ p.re) : ‖p‖ ≤ ‖1 + p‖ := by
  rw [← sq_le_sq₀ (norm_nonneg p) (norm_nonneg (1 + p))]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, one_re, add_im, one_im]
  nlinarith

private lemma norm_exampleFunc_eq (p : ℂ) :
    ‖exampleFunc p‖ = (‖1 + p‖ * ‖p‖ ^ (1 / 4 : ℝ))⁻¹ := by
  rw [exampleFunc_def, norm_inv, norm_mul, show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_real]

private lemma norm_exampleFunc_le_rpow_neg_quarter {p : ℂ} (hp : 0 ≤ p.re) (hp0 : p ≠ 0) :
    ‖exampleFunc p‖ ≤ ‖p‖ ^ (-(1 / 4 : ℝ)) := by
  rw [norm_exampleFunc_eq, Real.rpow_neg (norm_nonneg p)]
  refine inv_anti₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp0) _) ?_
  simpa using mul_le_mul_of_nonneg_right (norm_one_add_ge_one hp)
    (Real.rpow_nonneg (norm_nonneg p) _)

private lemma norm_exampleFunc_le_rpow_neg_five_fourths {p : ℂ} (hp : 0 ≤ p.re) (hp0 : p ≠ 0) :
    ‖exampleFunc p‖ ≤ ‖p‖ ^ (-(5 / 4 : ℝ)) := by
  rw [norm_exampleFunc_eq, Real.rpow_neg (norm_nonneg p),
    show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add (norm_pos_iff.mpr hp0), Real.rpow_one]
  exact inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_right (norm_le_norm_one_add hp) (Real.rpow_nonneg (norm_nonneg p) _))

private lemma norm_exampleFunc_add_le_boundary {x y : ℝ} (hx : 0 ≤ x) (hy : y ≠ 0) :
    ‖exampleFunc ((x : ℂ) + (y : ℂ) * I)‖ ≤ ‖exampleFunc ((y : ℂ) * I)‖ := by
  have hy0 : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero
  rw [norm_exampleFunc_eq, norm_exampleFunc_eq]
  have hpos1 : 0 < ‖1 + (y : ℂ) * I‖ := lt_of_lt_of_le zero_lt_one (norm_one_add_ge_one (by simp))
  refine inv_anti₀ (mul_pos hpos1 (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) _))
    (mul_le_mul ?_ ?_ (by positivity) (norm_nonneg _))
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, one_re, ofReal_re,
      mul_re, ofReal_im, I_re, mul_zero, sub_zero, I_im, mul_one, add_im, one_im, zero_add]
    nlinarith
  · refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, ofReal_re, mul_re,
      ofReal_im, I_re, mul_zero, sub_zero, I_im, mul_one, add_im, zero_add]
    nlinarith

private lemma one_add_ne_zero_of_re_nonneg {p : ℂ} (hp : 0 ≤ p.re) : 1 + p ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp at hre
  linarith

private lemma ae_ne_zero_volume : ∀ᵐ s : ℝ ∂volume, s ≠ 0 :=
  mem_ae_iff.mpr (by simp)

/-- `exampleFunc` is complex analytic on the open right half-plane `0 < Re(p)`. -/
theorem exampleFunc_analyticOn : AnalyticOnNhd ℂ exampleFunc {p : ℂ | 0 < p.re} := by
  refine DifferentiableOn.analyticOnNhd (fun p hp ↦ ?_) (isOpen_lt continuous_const continuous_re)
  have hmem : p ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hp)
  have hmul : (1 + p) * p ^ ((1 : ℂ) / 4) ≠ 0 :=
    mul_ne_zero (one_add_ne_zero_of_re_nonneg (le_of_lt hp))
      ((cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr (slitPlane_ne_zero hmem))
  have hdiff : DifferentiableAt ℂ (fun q : ℂ ↦ ((1 + q) * q ^ ((1 : ℂ) / 4))⁻¹) p :=
    (((differentiableAt_const 1).add differentiableAt_id).mul
      (differentiableAt_id.cpow_const hmem)).inv hmul
  exact (show exampleFunc = fun q : ℂ ↦ ((1 + q) * q ^ ((1 : ℂ) / 4))⁻¹ from
    funext exampleFunc_def) ▸ hdiff.differentiableWithinAt

private lemma continuousAt_exampleFunc_of_mem_slitPlane {p : ℂ} (hp : p ∈ slitPlane)
    (hp1 : 1 + p ≠ 0) : ContinuousAt exampleFunc p := by
  have hmul : (1 + p) * p ^ ((1 : ℂ) / 4) ≠ 0 := mul_ne_zero hp1
    ((cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr (slitPlane_ne_zero hp))
  exact (show exampleFunc = fun q : ℂ ↦ ((1 + q) * q ^ ((1 : ℂ) / 4))⁻¹ from
    funext exampleFunc_def) ▸
    (((continuousAt_const.add continuousAt_id).mul (continuousAt_cpow_const hp)).inv₀ hmul)

/-- `exampleFunc` has right-hand vertical boundary limits along `Re(p) = 0` for almost
every `s : ℝ` (in fact for every `s ≠ 0`). -/
theorem exampleFunc_tendsto_boundary : HasBoundaryLimitsAE 0 exampleFunc := by
  rw [hasBoundaryLimitsAE_iff]
  filter_upwards [ae_ne_zero_volume] with s hs
  have hmem : (0 : ℂ) + (s : ℂ) * I ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp [hs]))
  have hcont := continuousAt_exampleFunc_of_mem_slitPlane hmem
    (one_add_ne_zero_of_re_nonneg (by simp))
  have htend : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + (s : ℂ) * I) (𝓝[>] (0 : ℝ))
      (𝓝 ((0 : ℂ) + (s : ℂ) * I)) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.add tendsto_const_nhds).congr
      fun σ ↦ by simp).mono_left nhdsWithin_le_nhds
  exact hcont.tendsto.comp htend

private lemma aestronglyMeasurable_exampleFunc_vertical (x : ℝ) (hx : 0 ≤ x) (t : ℝ) :
    AEStronglyMeasurable (fun y : ℝ ↦
      Complex.exp (((x : ℂ) + (y : ℂ) * I) * t) * exampleFunc ((x : ℂ) + (y : ℂ) * I))
      volume := by
  have hcont : ContinuousOn (fun y : ℝ ↦
      Complex.exp (((x : ℂ) + (y : ℂ) * I) * t) * exampleFunc ((x : ℂ) + (y : ℂ) * I))
      ({0}ᶜ) := fun y hy ↦ by
    have hy0 : y ≠ 0 := by simpa using hy
    have hmem : (x : ℂ) + (y : ℂ) * I ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inr (by simp [hy0]))
    have hf := continuousAt_exampleFunc_of_mem_slitPlane hmem
      (one_add_ne_zero_of_re_nonneg (by simp [hx]))
    have hce : ContinuousAt (fun u : ℝ ↦ Complex.exp (((x : ℂ) + (u : ℂ) * I) * t)) y := by
      fun_prop
    exact (hce.mul (hf.tendsto.comp (by fun_prop : ContinuousAt
      (fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I) y).tendsto)).continuousWithinAt
  have hres : volume.restrict ({(0 : ℝ)}ᶜ) = volume :=
    Measure.restrict_eq_self_of_ae_mem ae_ne_zero_volume
  exact hres ▸ hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet

private lemma norm_exampleFunc_neg_im (s : ℝ) :
    ‖exampleFunc (((-s : ℝ) : ℂ) * I)‖ = ‖exampleFunc ((s : ℂ) * I)‖ := by
  have h1 : ‖1 + ((-s : ℝ) : ℂ) * I‖ = ‖1 + (s : ℂ) * I‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, one_re, ofReal_re,
      mul_re, mul_im, ofReal_im, I_re, mul_zero, sub_zero, I_im, mul_one, add_im, one_im,
      zero_add]
    ring
  rw [norm_exampleFunc_eq, norm_exampleFunc_eq, h1]
  simp

/-- The boundary trace `s ↦ exampleFunc (i * s)` is integrable on `ℝ`. -/
theorem exampleFunc_boundary_integrable :
    Integrable (fun s : ℝ ↦ exampleFunc ((s : ℂ) * I)) volume := by
  have hm : AEStronglyMeasurable (fun s : ℝ ↦ exampleFunc ((s : ℂ) * I)) volume := by
    simpa using aestronglyMeasurable_exampleFunc_vertical 0 le_rfl 0
  have h01 : IntegrableOn (fun s : ℝ ↦ exampleFunc ((s : ℂ) * I)) (Ioo 0 1) volume := by
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by norm_num : (-1 : ℝ) < -(1 / 4))).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa [abs_of_pos hs.1] using norm_exampleFunc_le_rpow_neg_quarter (by simp)
      (mul_ne_zero (ofReal_ne_zero.mpr hs.1.ne') I_ne_zero)
  have h1 : IntegrableOn (fun s : ℝ ↦ exampleFunc ((s : ℂ) * I)) (Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) zero_lt_one).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa [abs_of_pos (zero_lt_one.trans hs)] using norm_exampleFunc_le_rpow_neg_five_fourths
      (by simp) (mul_ne_zero (ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne') I_ne_zero)
  let P : Set ℝ := Ioo 0 1 ∪ Ioi 1
  have hP : IntegrableOn (fun s : ℝ ↦ exampleFunc ((s : ℂ) * I)) P volume := h01.union h1
  have hN : IntegrableOn (fun s : ℝ ↦ exampleFunc ((s : ℂ) * I)) (-P) volume :=
    hP.comp_neg.norm.mono' hm.restrict
      (Eventually.of_forall fun s ↦ (norm_exampleFunc_neg_im s).symm.le)
  have hS_null : volume ((-P ∪ P)ᶜ) = 0 := by
    refine measure_mono_null (fun s hs ↦ ?_)
      ((by simp : ({-1, 0, 1} : Set ℝ).Finite).measure_zero volume)
    simp only [P, mem_compl_iff, mem_union, Set.mem_neg, mem_Ioo, mem_Ioi, not_or, not_and,
      not_lt, mem_insert_iff, mem_singleton_iff] at hs ⊢
    rcases hs with ⟨⟨hn1, hn2⟩, hp1, hp2⟩
    rcases lt_trichotomy s 0 with hs0 | rfl | hpos
    · exact Or.inl (by linarith [hn1 (by linarith), hn2])
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (le_antisymm hp2 (hp1 hpos)))
  rw [← integrableOn_univ]
  exact (hN.union hP).congr_set_ae (ae_eq_univ.mpr hS_null).symm

/-- The Bromwich inversion integral along `Re(q) = 0` for `exampleFunc` is uniformly
bounded on `ℝ`. -/
theorem exampleFunc_bromwich_bounded :
    ∃ M : ℝ, ∀ t : ℝ, ‖bromwichHalfPlane 0 exampleFunc t‖ ≤ M := by
  refine ⟨(2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖exampleFunc ((y : ℂ) * I)‖, fun t ↦ ?_⟩
  rw [bromwichHalfPlane_def, verticalLineIntegral_def, norm_mul, one_div, norm_inv,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.two_pi_pos.le]
  refine mul_le_mul_of_nonneg_left
    ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)
  congr 1 with y
  simp [Complex.norm_exp]

/-- As `|p| → ∞` with `0 < Re(p)`, `‖p‖^(5/4) * ‖exampleFunc p‖ → 1`. -/
theorem exampleFunc_five_fourths_tendsto_one :
    Tendsto (fun p : ℂ ↦ ‖p‖ ^ (5 / 4 : ℝ) * ‖exampleFunc p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 1) := by
  have hnorm_atTop : Tendsto (fun p : ℂ ↦ ‖p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (Tendsto.inv_tendsto_atTop (tendsto_atTop_add_const_right _ (-1) hnorm_atTop))
  filter_upwards [hnorm_atTop.eventually_gt_atTop 1] with p hp
  have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp
  have hpow : ‖p‖ ^ (5 / 4 : ℝ) = ‖p‖ * ‖p‖ ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hp_pos, Real.rpow_one]
  have hden : ‖p‖ - 1 ≤ ‖1 + p‖ := by
    have := norm_sub_norm_le p (1 + p); have hdiff : ‖p - (1 + p)‖ = 1 := by simp
    linarith
  have h1p_pos : 0 < ‖1 + p‖ := lt_of_lt_of_le (sub_pos.mpr hp) hden
  have heq : ‖p‖ ^ (5 / 4 : ℝ) * ‖exampleFunc p‖ = ‖p‖ / ‖1 + p‖ := by
    rw [norm_exampleFunc_eq, hpow]
    field_simp [(Real.rpow_pos_of_pos hp_pos _).ne', h1p_pos.ne']
  rw [heq, Real.norm_eq_abs, div_sub_one h1p_pos.ne', abs_div, abs_of_pos h1p_pos, ← one_div]
  exact div_le_div₀ zero_le_one (by simpa using abs_norm_sub_norm_le p (1 + p))
    (sub_pos.mpr hp) hden

/-- Disproof of the paper's claim that `|p|^(5/4) F(p) → 0` for `exampleFunc`:
since `‖p‖^(5/4) * ‖exampleFunc p‖ → 1`, it cannot tend to `0`. -/
theorem exampleFunc_five_fourths_limit_disproof :
    ¬ Tendsto (fun p : ℂ ↦ ‖p‖ ^ (5 / 4 : ℝ) * ‖exampleFunc p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := fun h0 ↦ by
  have : (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}).NeBot := cocompact_inf_halfplane_neBot
  exact one_ne_zero (tendsto_nhds_unique exampleFunc_five_fourths_tendsto_one h0)

/-- Repair of the asymptotic decay rate for `exampleFunc`: for every `b < 5/4`,
`‖p‖^b * ‖exampleFunc p‖ → 0` as `|p| → ∞` with `0 < Re(p)`. -/
theorem exampleFunc_decay_of_lt_five_fourths {b : ℝ} (hb : b < 5 / 4) :
    Tendsto (fun p : ℂ ↦ ‖p‖ ^ b * ‖exampleFunc p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
  have hnorm_atTop : Tendsto (fun p : ℂ ↦ ‖p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  have hneg : Tendsto (fun p : ℂ ↦ ‖p‖ ^ (b - 5 / 4 : ℝ))
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp hnorm_atTop).congr fun p ↦ by simp [neg_sub]
  have hprod := hneg.mul exampleFunc_five_fourths_tendsto_one
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hnorm_atTop.eventually_gt_atTop 0] with p hp
  rw [← mul_assoc, ← Real.rpow_add hp, sub_add_cancel]

/-- `exampleFunc` satisfies uniform decay to `0` at infinity on the closed right
half-plane `0 ≤ Re(p)`. -/
theorem exampleFunc_uniformHalfPlaneDecay : HasUniformHalfPlaneDecay 0 exampleFunc := by
  rw [hasUniformHalfPlaneDecay_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hnorm_atTop : Tendsto (fun p : ℂ ↦ ‖p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 ≤ p.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp hnorm_atTop)
  filter_upwards [hnorm_atTop.eventually_gt_atTop 0,
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hp ↦ hp)] with p hp hre
  exact norm_exampleFunc_le_rpow_neg_five_fourths hre (norm_pos_iff.mp hp)

/-- `exampleFunc` satisfies `Theorem1Hypotheses 0 exampleFunc`. -/
theorem exampleFunc_theorem1Hypotheses : Theorem1Hypotheses 0 exampleFunc :=
  theorem1Hypotheses_iff.mpr ⟨le_rfl, exampleFunc_analyticOn,
    exampleFunc_tendsto_boundary, exampleFunc_uniformHalfPlaneDecay⟩

/-- `exampleFunc` satisfies `Lemma1Hypotheses b exampleFunc` for every `1 < b < 5/4`. -/
theorem exampleFunc_lemma1Hypotheses {b : ℝ} (hb1 : 1 < b) (hb2 : b < 5 / 4) :
    Lemma1Hypotheses b exampleFunc :=
  lemma1Hypotheses_iff.mpr ⟨hb1, exampleFunc_theorem1Hypotheses,
    exampleFunc_boundary_integrable, exampleFunc_decay_of_lt_five_fourths hb2⟩

private lemma exampleFunc_bromwich_props :
    (∀ t : ℝ, ‖bromwichHalfPlane 0 exampleFunc t‖ ≤
      (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖‖exampleFunc ((y : ℂ) * I)‖‖) ∧
    (∀ {t : ℝ}, t ≤ 0 → bromwichHalfPlane 0 exampleFunc t = 0) ∧
    (∀ {p : ℂ}, 0 < p.re →
      exampleFunc p = LaplaceTransform.complexLaplace (bromwichHalfPlane 0 exampleFunc) p) :=
  bromwich_props_of_five_fourths zero_le_one exampleFunc_analyticOn
    (fun {ζ} hp ↦ by
      simpa using norm_exampleFunc_le_rpow_neg_five_fourths hp.le (fun h ↦ by simp [h] at hp))
    exampleFunc_boundary_integrable.norm norm_exampleFunc_add_le_boundary
    exampleFunc_tendsto_boundary

/-- For all `t ≤ 0`, the Bromwich inversion integral of `exampleFunc` along `Re(q) = 0`
vanishes (`bromwichHalfPlane 0 exampleFunc t = 0`). -/
theorem exampleFunc_bromwich_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    bromwichHalfPlane 0 exampleFunc t = 0 :=
  exampleFunc_bromwich_props.2.1 ht

/-- At `t = 0`, the Bromwich inversion integral of `exampleFunc` along `Re(q) = 0` vanishes:
`bromwichHalfPlane 0 exampleFunc 0 = 0`. -/
theorem exampleFunc_bromwich_zero_eq_zero : bromwichHalfPlane 0 exampleFunc 0 = 0 :=
  exampleFunc_bromwich_eq_zero_of_nonpos le_rfl

/-- For every `p : ℂ` with `0 < Re(p)`, `exampleFunc p` equals the unilateral Laplace
integral of its boundary Bromwich inversion `bromwichHalfPlane 0 exampleFunc`. -/
theorem exampleFunc_laplace_eq {p : ℂ} (hp : 0 < p.re) :
    exampleFunc p = LaplaceTransform.complexLaplace (bromwichHalfPlane 0 exampleFunc) p :=
  exampleFunc_bromwich_props.2.2 hp

/-- `exampleFunc` satisfies `Theorem1Conclusions 0 exampleFunc (bromwichHalfPlane 0 exampleFunc)`
(both the unilateral Laplace representation for `0 < Re(p)` and the sequential Bromwich limit
along `Re(q) = 0`), deduced from `lemma1_repaired` at exponent `b = 9 / 8`. -/
theorem exampleFunc_theorem1Conclusions :
    Theorem1Conclusions 0 exampleFunc (bromwichHalfPlane 0 exampleFunc) :=
  (lemma1_repaired
    (exampleFunc_lemma1Hypotheses (by norm_num : (1 : ℝ) < 9 / 8)
      (by norm_num : (9 / 8 : ℝ) < 5 / 4))
    ⟨fun s ↦ ‖exampleFunc ((s : ℂ) * I)‖, exampleFunc_boundary_integrable.norm,
      norm_exampleFunc_add_le_boundary⟩).1

/-! ### Section 2(e): Hölder bound and non-representability of `exp (p⁻²)` -/

private lemma eLpNorm_toReal_eq_integral_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℂ}
    {μ : Measure ℝ} (hf : MemLp f (ENNReal.ofReal ℓ) μ) :
    (eLpNorm f (ENNReal.ofReal ℓ) μ).toReal = (∫ t, ‖f t‖ ^ ℓ ∂μ) ^ (1 / ℓ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hℓ]) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hℓ.le, ← ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
    (hf.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
  refine congrArg ENNReal.toReal (lintegral_congr fun t ↦ ?_)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hℓ.le]

private lemma memLp_exp_neg_Ioi {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    MemLp (fun t : ℝ ↦ Real.exp (-σ * t)) (ENNReal.ofReal q) (volume.restrict (Ioi 0)) := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp [hq])
    ENNReal.ofReal_ne_top (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-σ * t)).aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  have hcongr : (fun t : ℝ ↦ ‖Real.exp (-σ * t)‖ₑ ^ q) =
      fun t : ℝ ↦ ‖Real.exp (-(q * σ) * t)‖ₑ := by
    ext t
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul,
      show -σ * t * q = -(q * σ) * t by ring]
  rw [hcongr]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hq hσ)) 0).hasFiniteIntegral

/-- Hölder bound on the unilateral Laplace integral for `f ∈ L^ℓ(0, ∞)` with conjugate
exponents `1/ℓ + 1/ℓ' = 1` and `σ > 0`:
`‖LaplaceTransform.complexLaplace f σ‖ ≤ ‖f‖_{L^ℓ(0,∞)} * (ℓ' * σ)^(-(1/ℓ'))`. -/
theorem complexLaplace_norm_le_of_memLp {ℓ ℓ' σ : ℝ} {f : ℝ → ℂ}
    (hℓℓ' : ℓ.HolderConjugate ℓ') (hσ : 0 < σ)
    (hf : MemLp f (ENNReal.ofReal ℓ) (volume.restrict (Ioi 0))) :
    ‖LaplaceTransform.complexLaplace f (σ : ℂ)‖ ≤
      (eLpNorm f (ENNReal.ofReal ℓ) (volume.restrict (Ioi 0))).toReal *
        (ℓ' * σ) ^ (-(1 / ℓ')) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-σ * t)
  have hle_int : ‖LaplaceTransform.complexLaplace f (σ : ℂ)‖ ≤
      ∫ t in Ioi 0, ‖f t‖ * g t ∂volume := by
    rw [LaplaceTransform.complexLaplace_def]
    refine (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re,
      mul_comm]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hℓℓ'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun t ↦ (Real.exp_pos _).le) hf.norm
    (memLp_exp_neg_Ioi hσ hℓℓ'.symm.pos)
  have hg_norm : (∫ t in Ioi 0, g t ^ ℓ' ∂volume) ^ (1 / ℓ') = (ℓ' * σ) ^ (-(1 / ℓ')) := by
    have hcongr : ∫ t in Ioi 0, g t ^ ℓ' ∂volume = ∫ t in Ioi 0, Real.exp (-(ℓ' * σ) * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp only [g]; rw [← Real.exp_mul]; congr 1; ring
    rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hℓℓ'.symm.pos hσ)) 0]
    simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, one_div]
    rw [Real.inv_rpow (mul_pos hℓℓ'.symm.pos hσ).le,
      ← Real.rpow_neg (mul_pos hℓℓ'.symm.pos hσ).le]
  rw [← eLpNorm_toReal_eq_integral_rpow hℓℓ'.pos hf, hg_norm] at hholder
  exact hle_int.trans hholder

/-- For any `ℓ ≥ 1` and any `f ∈ L^ℓ(0, ∞)`, `exp (p⁻²)` is not equal to
`LaplaceTransform.complexLaplace f p` for all `p = σ > 0`. -/
theorem exp_inv_sq_not_laplace_of_memLp {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (f : ℝ → ℂ)
    (hf : MemLp f (ENNReal.ofReal ℓ) (volume.restrict (Ioi 0))) :
    ¬ ∀ σ : ℝ, 0 < σ →
      Complex.exp (((σ : ℂ) ^ 2)⁻¹) = LaplaceTransform.complexLaplace f (σ : ℂ) := by
  intro heq
  have hnorm_exp : ∀ σ : ℝ, ‖Complex.exp (((σ : ℂ) ^ 2)⁻¹)‖ = Real.exp ((σ ^ 2)⁻¹) := fun σ ↦ by
    rw [show ((σ : ℂ) ^ 2)⁻¹ = (((σ ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp,
      Complex.ofReal_re]
  rcases hℓ.eq_or_lt with rfl | hℓ_lt
  · rw [ENNReal.ofReal_one] at hf
    have hf1 : IntegrableOn f (Ioi 0) volume := memLp_one_iff_integrable.mp hf
    let C : ℝ := ∫ t in Ioi 0, ‖f t‖
    have hbd : ∀ σ : ℝ, 0 < σ → Real.exp ((σ ^ 2)⁻¹) ≤ C := fun σ hσ ↦ by
      rw [← hnorm_exp σ, heq σ hσ, LaplaceTransform.complexLaplace_def]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hf1.norm ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) ht.le))
    obtain ⟨n, hn⟩ := exists_nat_gt C
    let x : ℝ := max (n : ℝ) 1
    have hlt := hbd x⁻¹ (inv_pos.mpr (zero_lt_one.trans_le (le_max_right _ _)))
    rw [inv_pow, inv_inv] at hlt
    have hx2 : C < x ^ 2 := lt_of_lt_of_le (hn.trans_le (le_max_left _ _))
      (by nlinarith [le_max_right (n : ℝ) 1])
    linarith [Real.add_one_lt_exp (by positivity : x ^ 2 ≠ 0)]
  · let ℓ' : ℝ := Real.conjExponent ℓ
    have hℓℓ' : ℓ.HolderConjugate ℓ' := Real.HolderConjugate.conjExponent hℓ_lt
    let C : ℝ := (eLpNorm f (ENNReal.ofReal ℓ) (volume.restrict (Ioi 0))).toReal
    let k : ℕ := Nat.ceil (1 / ℓ') + 1
    have hk : 1 / ℓ' ≤ (k : ℝ) := by have := Nat.le_ceil (1 / ℓ'); push_cast [k]; linarith
    let A : ℝ := C * ℓ' ^ (-(1 / ℓ'))
    have hA : 0 ≤ A := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hℓℓ'.symm.nonneg _)
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (A * (k.factorial : ℝ)))
    let x : ℝ := max (n : ℝ) 1
    have hx1 : 1 ≤ x := le_max_right _ _
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have h1 : Real.exp (x ^ 2) ≤ C * (ℓ' * x⁻¹) ^ (-(1 / ℓ')) := by
      have hle := (hnorm_exp x⁻¹ ▸ congrArg norm (heq x⁻¹ (inv_pos.mpr hx0))).trans_le
        (complexLaplace_norm_le_of_memLp hℓℓ' (inv_pos.mpr hx0) hf)
      rwa [inv_pow, inv_inv] at hle
    rw [Real.mul_rpow hℓℓ'.symm.nonneg (inv_nonneg.mpr hx0.le), ← Real.rpow_neg_one x,
      ← Real.rpow_mul hx0.le, neg_one_mul, neg_neg, ← mul_assoc] at h1
    have hk_le : x ^ (1 / ℓ') ≤ x ^ (2 * k) / x := by
      have hp1 : x ^ (1 / ℓ') ≤ x ^ k := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 hk
      rw [le_div_iff₀ hx0]
      exact (mul_le_mul_of_nonneg_right hp1 hx0.le).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hx1 (by omega))
    have hcoef : A / x < (k.factorial : ℝ)⁻¹ := by
      have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [← one_div, div_lt_div_iff₀ hx0 hk_pos, one_mul]
      exact (lt_of_le_of_lt (le_max_right _ _) hn).trans_le (le_max_left _ _)
    have hpow_exp : x ^ (2 * k) / (k.factorial : ℝ) ≤ Real.exp (x ^ 2) := by
      have hterm := Real.pow_div_factorial_le_exp (x ^ 2) (by positivity) k
      rwa [← pow_mul] at hterm
    have hcontra : Real.exp (x ^ 2) < Real.exp (x ^ 2) := calc
      Real.exp (x ^ 2) ≤ A * x ^ (1 / ℓ') := h1
      _ ≤ (A / x) * x ^ (2 * k) := by
        simpa [div_mul_eq_mul_div, mul_div_assoc] using mul_le_mul_of_nonneg_left hk_le hA
      _ < (k.factorial : ℝ)⁻¹ * x ^ (2 * k) := mul_lt_mul_of_pos_right hcoef (pow_pos hx0 _)
      _ ≤ Real.exp (x ^ 2) := by simpa [div_eq_inv_mul] using hpow_exp
    exact lt_irrefl _ hcontra

/-- Even without global `L^ℓ` membership, if `t ↦ exp (-σ₀ * t) * ‖f t‖` is integrable on
`(0, ∞)` for some `σ₀ > 0`, then `exp (p⁻²)` is not equal to
`LaplaceTransform.complexLaplace f p` for all `p = σ > 0`. -/
theorem exp_inv_sq_not_laplace_of_integrableOn_exp {f : ℝ → ℂ}
    (hf : ∃ σ₀ > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-σ₀ * t) * ‖f t‖) (Ioi 0) volume) :
    ¬ ∀ σ : ℝ, 0 < σ →
      Complex.exp (((σ : ℂ) ^ 2)⁻¹) = LaplaceTransform.complexLaplace f (σ : ℂ) := by
  intro heq
  obtain ⟨_, _, hf₀⟩ := hf
  have h0 : Tendsto (fun σ : ℝ ↦ (((σ : ℂ) ^ 2)⁻¹)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop).congr'
        (Eventually.of_forall fun σ ↦ by simp))
  have hE : Tendsto (fun σ : ℝ ↦ Complex.exp (((σ : ℂ) ^ 2)⁻¹)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp h0
  exact one_ne_zero (tendsto_nhds_unique
    (hE.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun σ hσ ↦ heq σ hσ))
    (complexLaplace_tendsto_zero_atTop_of_integrableOn_exp hf₀))

end

end Papers.arxiv_2411_12932
