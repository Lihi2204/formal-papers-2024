module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Dashdondog Tsedenbayar,
   "On the real and imaginary parts of powers of the Volterra operator", arXiv:2402.09287,
   https://arxiv.org/abs/2402.09287. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09287.VolterraPowers

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Accretivity of Quadratic Polynomials in the Volterra Operator

This module formalizes Section 4 (`\label{S:numranges}`, Theorem `\ref{T:accretive}` and its
Corollary) of Ransford and Tsedenbayar (`arXiv:2402.09287v1`): quadratic identities for
$\mathrm{Re}\langle Vf, f\rangle$, $\mathrm{Re}\langle V^2 f, f\rangle$, and
$\mathrm{Re}\langle (aV + bV^2)f, f\rangle$, the exact characterization of when $aV + bV^2$ is
accretive ($b \le 0$ and $2a + b \ge 0$), global invertibility of $I + aV + bV^2$, and the
resolvent contraction bound $\|(I + aV + bV^2)^{-1}\| \le 1$ for $a \ge -b/2 \ge 0$.

## Main declarations

- `Papers.«arxiv-2402.09287».re_inner_volterra_eq_two_mul_norm_realPart_sq`,
  `Papers.«arxiv-2402.09287».re_inner_volterraSq_eq_norm_realPart_sq_sub_norm_imaginaryPart_sq`,
  `Papers.«arxiv-2402.09287».re_inner_linear_comb_volterra_eq`:
  quadratic-form identities expressing $\mathrm{Re}\langle (aV + bV^2)f, f\rangle$ in terms of
  $\|(\mathrm{Re}\,V)f\|_2^2$ and $\|(\mathrm{Im}\,V)f\|_2^2$.
- `Papers.«arxiv-2402.09287».isAccretive_linear_comb_volterra_iff`:
  characterization of accretivity of $aV + bV^2$ for $a, b \in \mathbb{R}$ (Theorem
  `\ref{T:accretive}`).
- `Papers.«arxiv-2402.09287».isUnit_one_add_linear_comb_volterra`,
  `Papers.«arxiv-2402.09287».norm_one_add_linear_comb_volterra_inv_le_one`:
  invertibility of $I + aV + bV^2$ and resolvent contraction bound $\|(I + aV + bV^2)^{-1}\| \le 1$
  for $a \ge -b/2 \ge 0$ (Corollary to Theorem `\ref{T:accretive}`).

## Source correspondence

- `paper_v4.tex` (`arXiv:2402.09287v1`), Section 4
  (`\label{S:numranges}`):
  - Theorem `\ref{T:accretive}` and `\eqref{E:accretive}` (lines 692–748):
    `re_inner_volterra_eq_two_mul_norm_realPart_sq`,
    `re_inner_volterraSq_eq_norm_realPart_sq_sub_norm_imaginaryPart_sq`,
    `re_inner_linear_comb_volterra_eq`, `isAccretive_linear_comb_volterra_iff`
  - Corollary (lines 756–758):
    `isUnit_one_add_linear_comb_volterra`, `norm_one_add_linear_comb_volterra_inv_le_one`
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09287

open ComplexStarModule ContinuousLinearMap Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

section QuadraticIdentities

private lemma unitIccMeasure_eq : unitIccMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

private lemma ae_mem_unitIcc : ∀ᵐ x ∂unitIccMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma integral_unitIccMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ x, g x ∂unitIccMeasure = ∫ x in (0 : ℝ)..1, g x := by
  rw [unitIccMeasure_eq, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma norm_sq_lp_eq_intervalIntegral (f : Lp ℂ 2 unitIccMeasure) :
    ‖f‖ ^ 2 = ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  have h : ∀ x, ⟪f x, f x⟫_ℂ = RCLike.ofReal (‖f x‖ ^ 2) := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_pow]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
    integral_congr_ae (.of_forall h), _root_.integral_ofReal, RCLike.ofReal_re,
    integral_unitIccMeasure]

private lemma re_inner_realPart_coe (T : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
    (f : Lp ℂ 2 unitIccMeasure) :
    (⟪f, (ℜ T : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f⟫_ℂ).re =
      (⟪f, T f⟫_ℂ).re := by
  rw [realPart_coe_eq, smul_apply, add_apply, inner_smul_right, inner_add_right,
    adjoint_inner_right, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.add_re, ← inner_conj_symm (T f) f, Complex.conj_re]
  ring

private lemma coeFn_realPart_volterraL2CLM (f : Lp ℂ 2 unitIccMeasure) :
    ((ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f : ℝ → ℂ)
      =ᵐ[unitIccMeasure] fun _ ↦ (2⁻¹ : ℂ) * ∫ t in (0 : ℝ)..1, f t := by
  have heq : (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f =
      (2⁻¹ : ℂ) • (volterraL2CLM ℂ + (volterraL2CLM ℂ).adjoint) f := by
    rw [realPart_coe_eq, smul_apply]
  rw [heq]
  filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ) ((volterraL2CLM ℂ + (volterraL2CLM ℂ).adjoint) f),
    coeFn_volterraL2CLM_add_adjoint f] with x hsmul hadd
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hadd]

private lemma norm_realPart_volterraL2CLM_sq (f : Lp ℂ 2 unitIccMeasure) :
    ‖(ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 =
      (1 / 4 : ℝ) * ‖∫ t in (0 : ℝ)..1, f t‖ ^ 2 := by
  rw [norm_sq_lp_eq_intervalIntegral]
  have hae : ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 →
      ‖((ℜ (volterraL2CLM ℂ) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f : ℝ → ℂ) x‖ ^ 2 =
        (1 / 4 : ℝ) * ‖∫ t in (0 : ℝ)..1, f t‖ ^ 2 :=
    (ae_restrict_iff' measurableSet_Icc).mp
      ((coeFn_realPart_volterraL2CLM f).mono fun x hx ↦ by
        rw [hx, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
        ring)
  have hcongr : ∫ x in (0 : ℝ)..1,
      ‖((ℜ (volterraL2CLM ℂ) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f : ℝ → ℂ) x‖ ^ 2 =
      ∫ _ in (0 : ℝ)..1, ((1 / 4 : ℝ) * ‖∫ t in (0 : ℝ)..1, f t‖ ^ 2) :=
    intervalIntegral.integral_congr_ae (hae.mono fun x hx hmem ↦
      hx ((uIoc_subset_uIcc.trans (by simp)) hmem))
  rw [hcongr]
  simp

/-- Quadratic identity $\mathrm{Re}\langle Vf, f\rangle = 2 \|(\mathrm{Re}\,V)f\|_2^2$ on
$L^2([0, 1]; \mathbb{C})$. -/
theorem re_inner_volterra_eq_two_mul_norm_realPart_sq (f : Lp ℂ 2 unitIccMeasure) :
    (⟪f, volterraL2CLM ℂ f⟫_ℂ).re =
      2 * ‖(ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 := by
  rw [← re_inner_realPart_coe, L2.inner_def]
  set z : ℂ := ∫ t in (0 : ℝ)..1, f t
  have hae : (fun x ↦ ⟪f x,
      ((ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f : ℝ → ℂ) x⟫_ℂ)
      =ᵐ[unitIccMeasure] fun x ↦ starRingEnd ℂ (f x) * ((2⁻¹ : ℂ) * z) := by
    filter_upwards [coeFn_realPart_volterraL2CLM f] with x hx
    rw [hx, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, integral_unitIccMeasure, intervalIntegral.integral_mul_const]
  have hconj_int : (∫ x in (0 : ℝ)..1, starRingEnd ℂ (f x)) = starRingEnd ℂ z := by
    dsimp only [z]
    rw [← integral_unitIccMeasure, ← integral_unitIccMeasure, integral_conj]
  rw [hconj_int, mul_comm (starRingEnd ℂ z) ((2⁻¹ : ℂ) * z),
    mul_assoc (2⁻¹ : ℂ) z (starRingEnd ℂ z),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re, norm_realPart_volterraL2CLM_sq]
  ring

/-- Quadratic identity
$\mathrm{Re}\langle V^2 f, f\rangle = \|(\mathrm{Re}\,V)f\|_2^2 - \|(\mathrm{Im}\,V)f\|_2^2$ on
$L^2([0, 1]; \mathbb{C})$. -/
theorem re_inner_volterraSq_eq_norm_realPart_sq_sub_norm_imaginaryPart_sq
    (f : Lp ℂ 2 unitIccMeasure) :
    (⟪f, (volterraL2CLM ℂ ^ 2) f⟫_ℂ).re =
      ‖(ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 -
        ‖(ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 := by
  set V : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := volterraL2CLM ℂ
  have hre_sq : ‖(ℜ V : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 =
      (1 / 4 : ℝ) * ‖V f + adjoint V f‖ ^ 2 := by
    rw [realPart_coe_eq, smul_apply, add_apply, norm_smul, norm_inv, Complex.norm_ofNat, mul_pow]
    ring
  have him_sq : ‖(ℑ V : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 =
      (1 / 4 : ℝ) * ‖V f - adjoint V f‖ ^ 2 := by
    rw [imaginaryPart_coe_eq, smul_apply, sub_apply, norm_smul, norm_inv, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, mul_pow]
    ring
  have hpar : ‖V f + adjoint V f‖ ^ 2 - ‖V f - adjoint V f‖ ^ 2 =
      4 * (⟪V f, adjoint V f⟫_ℂ).re := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
    ring
  have hsq_inner : (⟪f, (V ^ 2) f⟫_ℂ).re = (⟪V f, adjoint V f⟫_ℂ).re := by
    change (⟪f, V (V f)⟫_ℂ).re = (⟪V f, adjoint V f⟫_ℂ).re
    rw [← adjoint_inner_left, ← inner_conj_symm (V f) (adjoint V f), Complex.conj_re]
  rw [hre_sq, him_sq, hsq_inner, ← mul_sub, hpar]
  ring

/-- Quadratic-form expansion for $aV + bV^2$ ($a, b \in \mathbb{R}$):
$\mathrm{Re}\langle (aV + bV^2)f, f\rangle =
(2a + b)\|(\mathrm{Re}\,V)f\|_2^2 - b\|(\mathrm{Im}\,V)f\|_2^2$. -/
theorem re_inner_linear_comb_volterra_eq (a b : ℝ) (f : Lp ℂ 2 unitIccMeasure) :
    (⟪f, ((a : ℂ) • volterraL2CLM ℂ + (b : ℂ) • (volterraL2CLM ℂ ^ 2)) f⟫_ℂ).re =
      (2 * a + b) *
        ‖(ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 -
      b * ‖(ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 := by
  rw [add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    re_inner_volterra_eq_two_mul_norm_realPart_sq,
    re_inner_volterraSq_eq_norm_realPart_sq_sub_norm_imaginaryPart_sq]
  ring

end QuadraticIdentities

section AccretivityTheorem

private lemma measurable_sign_sub (x : ℝ) : Measurable (fun t : ℝ ↦ Real.sign (x - t)) := by
  change Measurable (fun t : ℝ ↦ if x - t < 0 then (-1 : ℝ) else if 0 < x - t then 1 else 0)
  refine Measurable.ite (measurableSet_lt (measurable_const.sub measurable_id) measurable_const)
    measurable_const
    (Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      measurable_const measurable_const)

private lemma intervalIntegrable_sign_mul {a b x : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ Real.sign (x - t) * g t) volume a b := by
  have hbnd : ∀ t : ℝ, ‖Real.sign (x - t)‖ ≤ 1 := fun t ↦ by
    rw [Real.norm_eq_abs]
    rcases Real.sign_apply_eq (x - t) with h | h | h <;> rw [h] <;> norm_num
  exact ⟨hg.1.bdd_mul (measurable_sign_sub x).aestronglyMeasurable (.of_forall hbnd),
    hg.2.bdd_mul (measurable_sign_sub x).aestronglyMeasurable (.of_forall hbnd)⟩

private lemma integral_sub_half (a b : ℝ) :
    ∫ t in a..b, (t - 1 / 2 : ℝ) = (b ^ 2 - a ^ 2) / 2 - (b - a) / 2 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable a b
  have hpow1 : (fun t : ℝ ↦ t) = fun t : ℝ ↦ t ^ 1 := funext fun t ↦ (pow_one t).symm
  rw [intervalIntegral.integral_sub h1 intervalIntegrable_const, hpow1, integral_pow,
    intervalIntegral.integral_const]
  simp only [Nat.reduceAdd, smul_eq_mul]
  ring

private def centeredLinearFn : ℝ → ℂ := fun x ↦ ((x - 1 / 2 : ℝ) : ℂ)

private lemma memLp_centeredLinearFn : MemLp centeredLinearFn 2 unitIccMeasure := by
  have hm : Measurable centeredLinearFn := by unfold centeredLinearFn; fun_prop
  refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_unitIcc] with x hx
  simp only [centeredLinearFn, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private def centeredLinearLp : Lp ℂ 2 unitIccMeasure :=
  memLp_centeredLinearFn.toLp centeredLinearFn

private lemma integral_centeredLinearLp :
    ∫ t in (0 : ℝ)..1, centeredLinearLp t = 0 := by
  have hae : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → centeredLinearLp t = centeredLinearFn t :=
    (ae_restrict_iff' measurableSet_Icc).mp memLp_centeredLinearFn.coeFn_toLp
  have hcongr : ∫ t in (0 : ℝ)..1, centeredLinearLp t =
      ∫ t in (0 : ℝ)..1, centeredLinearFn t :=
    intervalIntegral.integral_congr_ae (hae.mono fun t ht hmem ↦
      ht ((uIoc_subset_uIcc.trans (by simp)) hmem))
  rw [hcongr]
  change ∫ t in (0 : ℝ)..1, ((t - 1 / 2 : ℝ) : ℂ) = 0
  rw [intervalIntegral.integral_ofReal, integral_sub_half, Complex.ofReal_eq_zero]
  norm_num

private lemma coeFn_imaginaryPart_centeredLinearLp :
    ((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
      centeredLinearLp : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x ↦ ((2 * Complex.I)⁻¹ : ℂ) * ((x ^ 2 - x : ℝ) : ℂ) := by
  have hae_f : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → centeredLinearLp t = centeredLinearFn t :=
    (ae_restrict_iff' measurableSet_Icc).mp memLp_centeredLinearFn.coeFn_toLp
  have hpow1 : (ℑ (volterraL2CLM ℂ ^ 1) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
      (ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
    rw [pow_one]
  filter_upwards [hpow1 ▸ coeFn_imaginaryPart_volterraL2CLM_pow (n := 1) le_rfl centeredLinearLp,
    ae_mem_unitIcc] with x hx hxIcc
  rw [hx]
  congr 1
  have hcongr : ∫ t in (0 : ℝ)..1,
      (((|x - t| ^ (1 - 1) * Real.sign (x - t) / ((1 - 1).factorial : ℝ) : ℝ) : ℂ)) *
        centeredLinearLp t =
      ∫ t in (0 : ℝ)..1, ((Real.sign (x - t) * (t - 1 / 2) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae (hae_f.mono fun t ht hmem ↦ ?_)
    have htIcc : t ∈ Icc (0 : ℝ) 1 := (uIoc_subset_uIcc.trans (by simp)) hmem
    rw [ht htIcc]
    simp [centeredLinearFn]
  rw [hcongr, intervalIntegral.integral_ofReal]
  congr 1
  have hcont : Continuous (fun t : ℝ ↦ t - 1 / 2) := by fun_prop
  have hint_split :
      ∫ t in (0 : ℝ)..1, Real.sign (x - t) * (t - 1 / 2) =
        (∫ t in (0 : ℝ)..x, Real.sign (x - t) * (t - 1 / 2)) +
          (∫ t in x..(1 : ℝ), Real.sign (x - t) * (t - 1 / 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sign_mul (hcont.intervalIntegrable 0 x))
      (intervalIntegrable_sign_mul (hcont.intervalIntegrable x 1))).symm
  have h_left : ∫ t in (0 : ℝ)..x, Real.sign (x - t) * (t - 1 / 2) = (x ^ 2 - x) / 2 := by
    have h1 : ∫ t in (0 : ℝ)..x, Real.sign (x - t) * (t - 1 / 2) =
        ∫ t in (0 : ℝ)..x, (t - 1 / 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ x := by
        rw [eventually_iff, mem_ae_iff, show {t : ℝ | t ≠ x}ᶜ = {x} by ext t; simp]
        exact Real.volume_singleton
      refine hne.mono fun t htx htmem ↦ ?_
      rw [uIoc_of_le hxIcc.1] at htmem
      have hlt : t < x := lt_of_le_of_ne htmem.2 htx
      rw [Real.sign_of_pos (sub_pos.mpr hlt), one_mul]
    rw [h1, integral_sub_half]
    ring
  have h_right : ∫ t in x..(1 : ℝ), Real.sign (x - t) * (t - 1 / 2) = (x ^ 2 - x) / 2 := by
    have h1 : ∫ t in x..(1 : ℝ), Real.sign (x - t) * (t - 1 / 2) =
        ∫ t in x..(1 : ℝ), -(t - 1 / 2) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun t htmem ↦ ?_)
      rw [uIoc_of_le hxIcc.2] at htmem
      rw [Real.sign_of_neg (sub_neg.mpr htmem.1), neg_one_mul]
    rw [h1, intervalIntegral.integral_neg, integral_sub_half]
    ring
  rw [hint_split, h_left, h_right]
  ring

private lemma norm_imaginaryPart_centeredLinearLp_sq_pos :
    0 < ‖(ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
      centeredLinearLp‖ ^ 2 := by
  rw [norm_sq_lp_eq_intervalIntegral]
  have hae : ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 →
      ‖((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
        centeredLinearLp : ℝ → ℂ) x‖ ^ 2 = (1 / 4 : ℝ) * (x ^ 2 - x) ^ 2 :=
    (ae_restrict_iff' measurableSet_Icc).mp
      (coeFn_imaginaryPart_centeredLinearLp.mono fun x hx ↦ by
        rw [hx, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring)
  have hcongr : ∫ x in (0 : ℝ)..1,
      ‖((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
        centeredLinearLp : ℝ → ℂ) x‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, (1 / 4 : ℝ) * (x ^ 2 - x) ^ 2 :=
    intervalIntegral.integral_congr_ae (hae.mono fun x hx hmem ↦
      hx ((uIoc_subset_uIcc.trans (by simp)) hmem))
  have hpoly : ∀ x : ℝ, (1 / 4 : ℝ) * (x ^ 2 - x) ^ 2 =
      (1 / 4 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x ^ 3 + (1 / 4 : ℝ) * x ^ 2 := fun x ↦ by ring
  rw [hcongr]
  simp_rw [hpoly]
  have hi4 : IntervalIntegrable (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 4) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 4).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 3).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi4.sub hi3) hi2, intervalIntegral.integral_sub hi4 hi3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

private def endpointSpikeReal (m : ℕ) : ℝ → ℝ :=
  fun x ↦ (m : ℝ) * ((Icc (0 : ℝ) (m : ℝ)⁻¹).indicator (1 : ℝ → ℝ) x +
    (Icc (1 - (m : ℝ)⁻¹) 1).indicator (1 : ℝ → ℝ) x)

private def endpointSpikeFn (m : ℕ) : ℝ → ℂ :=
  fun x ↦ (endpointSpikeReal m x : ℂ)

private lemma measurable_endpointSpikeReal (m : ℕ) : Measurable (endpointSpikeReal m) := by
  unfold endpointSpikeReal
  exact measurable_const.mul
    ((measurable_const.indicator measurableSet_Icc).add
      (measurable_const.indicator measurableSet_Icc))

private lemma endpointSpikeReal_nonneg (m : ℕ) (x : ℝ) : 0 ≤ endpointSpikeReal m x := by
  unfold endpointSpikeReal
  refine mul_nonneg (Nat.cast_nonneg m) (add_nonneg ?_ ?_)
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma endpointSpikeReal_le (m : ℕ) (x : ℝ) : endpointSpikeReal m x ≤ 2 * (m : ℝ) := by
  unfold endpointSpikeReal
  have h1 : (Icc (0 : ℝ) (m : ℝ)⁻¹).indicator (1 : ℝ → ℝ) x ≤ 1 :=
    Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
  have h2 : (Icc (1 - (m : ℝ)⁻¹) 1).indicator (1 : ℝ → ℝ) x ≤ 1 :=
    Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma memLp_endpointSpikeFn (m : ℕ) : MemLp (endpointSpikeFn m) 2 unitIccMeasure := by
  have hm : Measurable (endpointSpikeFn m) :=
    Complex.continuous_ofReal.measurable.comp (measurable_endpointSpikeReal m)
  refine MemLp.of_bound hm.aestronglyMeasurable (2 * (m : ℝ)) (.of_forall fun x ↦ ?_)
  simp only [endpointSpikeFn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (endpointSpikeReal_nonneg m x)]
  exact endpointSpikeReal_le m x

private def endpointSpikeLp (m : ℕ) : Lp ℂ 2 unitIccMeasure :=
  (memLp_endpointSpikeFn m).toLp (endpointSpikeFn m)

private lemma intervalIntegrable_endpointSpikeReal (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (endpointSpikeReal m) volume a b := by
  refine (IntegrableOn.of_bound measure_Icc_lt_top
    (measurable_endpointSpikeReal m).aestronglyMeasurable (2 * (m : ℝ))
    (.of_forall fun x ↦ ?_)).intervalIntegrable
  rw [Real.norm_eq_abs, abs_of_nonneg (endpointSpikeReal_nonneg m x)]
  exact endpointSpikeReal_le m x

private lemma integral_indicator_Icc_zero_left {r b : ℝ} (hr0 : 0 ≤ r) (hrb : r ≤ b) :
    ∫ t in (0 : ℝ)..b, (Icc (0 : ℝ) r).indicator (1 : ℝ → ℝ) t = r := by
  rw [intervalIntegral.integral_of_le (hr0.trans hrb), setIntegral_indicator measurableSet_Icc]
  have hset : Ioc (0 : ℝ) b ∩ Icc 0 r = Ioc 0 r := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Icc]
    exact ⟨fun ⟨⟨h0, _⟩, _, htr⟩ ↦ ⟨h0, htr⟩,
      fun ⟨h0, htr⟩ ↦ ⟨⟨h0, htr.trans hrb⟩, h0.le, htr⟩⟩
  rw [hset]
  simp [Measure.real, Real.volume_Ioc, hr0]

private lemma integral_indicator_Icc_one_right {r a : ℝ} (hr0 : 0 ≤ r) (har : a ≤ 1 - r) :
    ∫ t in a..(1 : ℝ), (Icc (1 - r) 1).indicator (1 : ℝ → ℝ) t = r := by
  have ha1 : a ≤ 1 := by linarith
  rw [intervalIntegral.integral_of_le ha1, setIntegral_indicator measurableSet_Icc]
  rcases lt_or_eq_of_le har with hlt | rfl
  · have hset : Ioc a 1 ∩ Icc (1 - r) 1 = Icc (1 - r) 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ⟨h1r, ht1⟩ ↦ ⟨⟨lt_of_lt_of_le hlt h1r, ht1⟩, h1r, ht1⟩⟩
    rw [hset]
    simp [Measure.real, Real.volume_Icc, hr0]
  · have hset : Ioc (1 - r) 1 ∩ Icc (1 - r) 1 = Ioc (1 - r) 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨ht, _⟩ ↦ ht, fun ⟨h1r, ht1⟩ ↦ ⟨⟨h1r, ht1⟩, h1r.le, ht1⟩⟩
    rw [hset]
    simp [Measure.real, Real.volume_Ioc, hr0]

private lemma integral_endpointSpikeReal_unit {m : ℕ} (hm : 2 ≤ m) :
    ∫ t in (0 : ℝ)..1, endpointSpikeReal m t = 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  have hr_le : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m))
  have hr_le_one_sub : (m : ℝ)⁻¹ ≤ 1 - (m : ℝ)⁻¹ := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hinv : (m : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hm_pos (by norm_num)]
      linarith
    linarith
  have hi1 : IntervalIntegrable ((Icc (0 : ℝ) (m : ℝ)⁻¹).indicator (1 : ℝ → ℝ)) volume 0 1 :=
    (IntegrableOn.of_bound measure_Icc_lt_top
      (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable 1
      (.of_forall fun _ ↦ by
        simp only [Real.norm_eq_abs, Set.indicator]
        split_ifs
        · exact (abs_one (α := ℝ)).le
        · rw [abs_zero]; exact zero_le_one)).intervalIntegrable
  have hi2 : IntervalIntegrable ((Icc (1 - (m : ℝ)⁻¹) 1).indicator (1 : ℝ → ℝ)) volume 0 1 :=
    (IntegrableOn.of_bound measure_Icc_lt_top
      (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable 1
      (.of_forall fun _ ↦ by
        simp only [Real.norm_eq_abs, Set.indicator]
        split_ifs
        · exact (abs_one (α := ℝ)).le
        · rw [abs_zero]; exact zero_le_one)).intervalIntegrable
  unfold endpointSpikeReal
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
    integral_indicator_Icc_zero_left hr_pos.le hr_le,
    integral_indicator_Icc_one_right hr_pos.le (le_trans hr_pos.le hr_le_one_sub)]
  have hmul : (m : ℝ) * ((m : ℝ)⁻¹ + (m : ℝ)⁻¹) = 2 * ((m : ℝ) * (m : ℝ)⁻¹) := by ring
  rw [hmul, mul_inv_cancel₀ hm_pos.ne', mul_one]

private lemma norm_realPart_endpointSpikeLp_sq {m : ℕ} (hm : 2 ≤ m) :
    ‖(ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
      (endpointSpikeLp m)‖ ^ 2 = 1 := by
  rw [norm_realPart_volterraL2CLM_sq]
  have hae : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → endpointSpikeLp m t = endpointSpikeFn m t :=
    (ae_restrict_iff' measurableSet_Icc).mp (memLp_endpointSpikeFn m).coeFn_toLp
  have hcongr : ∫ t in (0 : ℝ)..1, endpointSpikeLp m t =
      ∫ t in (0 : ℝ)..1, endpointSpikeFn m t :=
    intervalIntegral.integral_congr_ae (hae.mono fun t ht hmem ↦
      ht ((uIoc_subset_uIcc.trans (by simp)) hmem))
  rw [hcongr]
  change (1 / 4 : ℝ) * ‖∫ t in (0 : ℝ)..1, (endpointSpikeReal m t : ℂ)‖ ^ 2 = 1
  rw [intervalIntegral.integral_ofReal, integral_endpointSpikeReal_unit hm]
  norm_num

private lemma abs_integral_sign_endpointSpikeReal_le {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    |∫ t in (0 : ℝ)..1, Real.sign (x - t) * endpointSpikeReal m t| ≤ 2 := by
  have hbnd : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 →
      ‖Real.sign (x - t) * endpointSpikeReal m t‖ ≤ endpointSpikeReal m t :=
    .of_forall fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (endpointSpikeReal_nonneg m t)]
      have hs1 : |Real.sign (x - t)| ≤ 1 := by
        rcases Real.sign_apply_eq (x - t) with h | h | h <;> rw [h] <;> norm_num
      exact mul_le_of_le_one_left (endpointSpikeReal_nonneg m t) hs1
  calc |∫ t in (0 : ℝ)..1, Real.sign (x - t) * endpointSpikeReal m t|
      = ‖∫ t in (0 : ℝ)..1, Real.sign (x - t) * endpointSpikeReal m t‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in (0 : ℝ)..1, endpointSpikeReal m t :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbnd
            (intervalIntegrable_endpointSpikeReal m 0 1)
    _ = 2 := integral_endpointSpikeReal_unit hm

private lemma integral_sign_endpointSpikeReal_eq_zero {m : ℕ} (hm : 2 ≤ m) {x : ℝ}
    (hx : x ∈ Icc (m : ℝ)⁻¹ (1 - (m : ℝ)⁻¹)) :
    ∫ t in (0 : ℝ)..1, Real.sign (x - t) * endpointSpikeReal m t = 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  have hx0 : 0 ≤ x := hr_pos.le.trans hx.1
  have hx1 : x ≤ 1 := hx.2.trans (by linarith)
  have hint_split :
      ∫ t in (0 : ℝ)..1, Real.sign (x - t) * endpointSpikeReal m t =
        (∫ t in (0 : ℝ)..x, Real.sign (x - t) * endpointSpikeReal m t) +
          (∫ t in x..(1 : ℝ), Real.sign (x - t) * endpointSpikeReal m t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sign_mul (intervalIntegrable_endpointSpikeReal m 0 x))
      (intervalIntegrable_sign_mul (intervalIntegrable_endpointSpikeReal m x 1))).symm
  have hne : ∀ᵐ t ∂volume, t ≠ x := by
    rw [eventually_iff, mem_ae_iff, show {t : ℝ | t ≠ x}ᶜ = {x} by ext t; simp]
    exact Real.volume_singleton
  have h_left :
      ∫ t in (0 : ℝ)..x, Real.sign (x - t) * endpointSpikeReal m t = 1 := by
    have hcongr : ∫ t in (0 : ℝ)..x, Real.sign (x - t) * endpointSpikeReal m t =
        ∫ t in (0 : ℝ)..x, (m : ℝ) * (Icc (0 : ℝ) (m : ℝ)⁻¹).indicator (1 : ℝ → ℝ) t := by
      refine intervalIntegral.integral_congr_ae (hne.mono fun t htx htmem ↦ ?_)
      rw [uIoc_of_le hx0] at htmem
      have hlt : t < x := lt_of_le_of_ne htmem.2 htx
      have hnot2 : t ∉ Icc (1 - (m : ℝ)⁻¹) 1 := fun hmem2 ↦ by linarith [hx.2, hmem2.1]
      simp [endpointSpikeReal, Real.sign_of_pos (sub_pos.mpr hlt),
        Set.indicator_of_notMem hnot2]
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_indicator_Icc_zero_left hr_pos.le hx.1, mul_inv_cancel₀ hm_pos.ne']
  have h_right :
      ∫ t in x..(1 : ℝ), Real.sign (x - t) * endpointSpikeReal m t = -1 := by
    have hcongr : ∫ t in x..(1 : ℝ), Real.sign (x - t) * endpointSpikeReal m t =
        ∫ t in x..(1 : ℝ), -((m : ℝ) * (Icc (1 - (m : ℝ)⁻¹) 1).indicator (1 : ℝ → ℝ) t) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun t htmem ↦ ?_)
      rw [uIoc_of_le hx1] at htmem
      have hnot1 : t ∉ Icc (0 : ℝ) (m : ℝ)⁻¹ := fun hmem1 ↦ by linarith [hx.1, htmem.1, hmem1.2]
      simp [endpointSpikeReal, Real.sign_of_neg (sub_neg.mpr htmem.1),
        Set.indicator_of_notMem hnot1]
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      integral_indicator_Icc_one_right hr_pos.le hx.2, mul_inv_cancel₀ hm_pos.ne']
  rw [hint_split, h_left, h_right]
  ring

private lemma norm_imaginaryPart_endpointSpikeLp_sq_le {m : ℕ} (hm : 2 ≤ m) :
    ‖(ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
      (endpointSpikeLp m)‖ ^ 2 ≤ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  have hr_le_one_sub : (m : ℝ)⁻¹ ≤ 1 - (m : ℝ)⁻¹ := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hinv : (m : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hm_pos (by norm_num)]
      linarith
    linarith
  have hr_le : (m : ℝ)⁻¹ ≤ 1 := hr_le_one_sub.trans (by linarith)
  rw [norm_sq_lp_eq_intervalIntegral]
  have hae_f : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 → endpointSpikeLp m t = endpointSpikeFn m t :=
    (ae_restrict_iff' measurableSet_Icc).mp (memLp_endpointSpikeFn m).coeFn_toLp
  have hpow1 : (ℑ (volterraL2CLM ℂ ^ 1) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
      (ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
    rw [pow_one]
  have hae_im : ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 →
      ‖((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
        (endpointSpikeLp m) : ℝ → ℂ) x‖ ^ 2 =
        (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..1, Real.sign (x - t) * endpointSpikeReal m t) ^ 2 := by
    refine (ae_restrict_iff' measurableSet_Icc).mp ?_
    filter_upwards [hpow1 ▸ coeFn_imaginaryPart_volterraL2CLM_pow (n := 1) le_rfl
      (endpointSpikeLp m)] with x hx
    rw [hx]
    have hcongr : ∫ t in (0 : ℝ)..1,
        (((|x - t| ^ (1 - 1) * Real.sign (x - t) / ((1 - 1).factorial : ℝ) : ℝ) : ℂ)) *
          endpointSpikeLp m t =
        ∫ t in (0 : ℝ)..1, ((Real.sign (x - t) * endpointSpikeReal m t : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae (hae_f.mono fun t ht hmem ↦ ?_)
      have htIcc : t ∈ Icc (0 : ℝ) 1 := (uIoc_subset_uIcc.trans (by simp)) hmem
      rw [ht htIcc]
      simp [endpointSpikeFn]
    rw [hcongr, intervalIntegral.integral_ofReal, norm_mul, norm_inv, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  set B : ℝ → ℝ := fun x ↦ if x ∈ Icc (m : ℝ)⁻¹ (1 - (m : ℝ)⁻¹) then 0 else 1
  have hB_meas : Measurable B :=
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hB_int : ∀ a b : ℝ, IntervalIntegrable B volume a b := fun a b ↦
    (IntegrableOn.of_bound measure_Icc_lt_top hB_meas.aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        dsimp only [B]; split_ifs <;> simp)).intervalIntegrable
  have hnorm_int : IntervalIntegrable (fun x ↦
      ‖((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
        (endpointSpikeLp m) : ℝ → ℂ) x‖ ^ 2) volume 0 1 := by
    have hLp : Integrable (fun x ↦
        ‖((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
          (endpointSpikeLp m) : ℝ → ℂ) x‖ ^ 2) unitIccMeasure := by
      simpa using (Lp.memLp _).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hOn : IntegrableOn (fun x ↦
        ‖((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
          (endpointSpikeLp m) : ℝ → ℂ) x‖ ^ 2) (uIcc (0 : ℝ) 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact hLp
    exact hOn.intervalIntegrable
  have hmono : ∫ x in (0 : ℝ)..1,
      ‖((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
        (endpointSpikeLp m) : ℝ → ℂ) x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, B x := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hnorm_int (hB_int 0 1) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (hae_im.mono fun x hx hxIcc ↦ ?_)
    dsimp only
    rw [hx hxIcc]
    dsimp only [B]
    split_ifs with hmid
    · rw [integral_sign_endpointSpikeReal_eq_zero hm hmid]
      norm_num
    · have habs := abs_integral_sign_endpointSpikeReal_le hm x
      have hsq : (∫ t in (0 : ℝ)..1, Real.sign (x - t) * endpointSpikeReal m t) ^ 2 ≤ 4 := by
        nlinarith [abs_nonneg (∫ t in (0 : ℝ)..1, Real.sign (x - t) * endpointSpikeReal m t),
          sq_abs (∫ t in (0 : ℝ)..1, Real.sign (x - t) * endpointSpikeReal m t)]
      linarith
  have hB_split : ∫ x in (0 : ℝ)..1, B x =
      (∫ x in (0 : ℝ)..(m : ℝ)⁻¹, B x) +
        ((∫ x in (m : ℝ)⁻¹..(1 - (m : ℝ)⁻¹), B x) + (∫ x in (1 - (m : ℝ)⁻¹)..1, B x)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hB_int 0 (m : ℝ)⁻¹)
        ((hB_int (m : ℝ)⁻¹ (1 - (m : ℝ)⁻¹)).trans (hB_int (1 - (m : ℝ)⁻¹) 1)),
      ← intervalIntegral.integral_add_adjacent_intervals (hB_int (m : ℝ)⁻¹ (1 - (m : ℝ)⁻¹))
        (hB_int (1 - (m : ℝ)⁻¹) 1)]
  have hB_left : ∫ x in (0 : ℝ)..(m : ℝ)⁻¹, B x ≤ (m : ℝ)⁻¹ := by
    calc ∫ x in (0 : ℝ)..(m : ℝ)⁻¹, B x
        ≤ ∫ _ in (0 : ℝ)..(m : ℝ)⁻¹, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hr_pos.le (hB_int _ _)
            intervalIntegrable_const fun x _ ↦ by dsimp only [B]; split_ifs <;> norm_num
      _ = (m : ℝ)⁻¹ := by simp
  have hB_mid : ∫ x in (m : ℝ)⁻¹..(1 - (m : ℝ)⁻¹), B x = 0 := by
    have hcongr : ∫ x in (m : ℝ)⁻¹..(1 - (m : ℝ)⁻¹), B x =
        ∫ _ in (m : ℝ)⁻¹..(1 - (m : ℝ)⁻¹), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun x hxmem ↦ ?_)
      rw [uIoc_of_le hr_le_one_sub] at hxmem
      have hx_in : x ∈ Icc (m : ℝ)⁻¹ (1 - (m : ℝ)⁻¹) := Ioc_subset_Icc_self hxmem
      simp only [B, hx_in, ↓reduceIte]
    rw [hcongr]
    simp
  have hB_right : ∫ x in (1 - (m : ℝ)⁻¹)..1, B x ≤ (m : ℝ)⁻¹ := by
    calc ∫ x in (1 - (m : ℝ)⁻¹)..1, B x
        ≤ ∫ _ in (1 - (m : ℝ)⁻¹)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hB_int _ _)
            intervalIntegrable_const fun x _ ↦ by dsimp only [B]; split_ifs <;> norm_num
      _ = (m : ℝ)⁻¹ := by simp [sub_sub_cancel]
  calc ∫ x in (0 : ℝ)..1,
        ‖((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
          (endpointSpikeLp m) : ℝ → ℂ) x‖ ^ 2
      ≤ ∫ x in (0 : ℝ)..1, B x := hmono
    _ ≤ (m : ℝ)⁻¹ + (0 + (m : ℝ)⁻¹) := by linarith [hB_split, hB_left, hB_mid, hB_right]
    _ = 2 / (m : ℝ) := by ring

/-- **Theorem `\ref{T:accretive}`**: for $a, b \in \mathbb{R}$, the operator $aV + bV^2$ on
$L^2([0, 1]; \mathbb{C})$ is accretive if and only if $b \le 0$ and $2a + b \ge 0$. -/
theorem isAccretive_linear_comb_volterra_iff (a b : ℝ) :
    isAccretive ((a : ℂ) • volterraL2CLM ℂ + (b : ℂ) • (volterraL2CLM ℂ ^ 2)) ↔
      b ≤ 0 ∧ 0 ≤ 2 * a + b := by
  rw [isAccretive_iff_forall_re_inner_nonneg]
  simp_rw [re_inner_linear_comb_volterra_eq]
  refine ⟨fun hquad ↦ ?_, fun ⟨hb, hab⟩ f ↦ ?_⟩
  · have hb : b ≤ 0 := by
      have h1 := hquad centeredLinearLp
      have hre0 : ‖(ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
          centeredLinearLp‖ ^ 2 = 0 := by
        rw [norm_realPart_volterraL2CLM_sq, integral_centeredLinearLp]
        norm_num
      rw [hre0, mul_zero, zero_sub] at h1
      have hpos := norm_imaginaryPart_centeredLinearLp_sq_pos
      nlinarith
    refine ⟨hb, ?_⟩
    have hev : ∀ᶠ m : ℕ in atTop, 0 ≤ (2 * a + b) - b * (2 / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with m hm
      have h2 := hquad (endpointSpikeLp m)
      rw [norm_realPart_endpointSpikeLp_sq hm, mul_one] at h2
      have hbd := norm_imaginaryPart_endpointSpikeLp_sq_le hm
      have hnegb : 0 ≤ -b := neg_nonneg.mpr hb
      nlinarith
    have htend : Tendsto (fun m : ℕ ↦ (2 * a + b) - b * (2 / (m : ℝ))) atTop
        (𝓝 ((2 * a + b) - b * 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim : 0 ≤ (2 * a + b) - b * 0 := ge_of_tendsto htend hev
    linarith
  · have hnegb : 0 ≤ -b := neg_nonneg.mpr hb
    have h1 : 0 ≤ (2 * a + b) *
        ‖(ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 :=
      mul_nonneg hab (sq_nonneg _)
    have h2 : 0 ≤ (-b) *
        ‖(ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f‖ ^ 2 :=
      mul_nonneg hnegb (sq_nonneg _)
    linarith

end AccretivityTheorem

section Corollary

/-- For all $a, b \in \mathbb{C}$, the operator $I + aV + bV^2$ is invertible in
$\mathcal{L}(L^2([0, 1]; \mathbb{C}))$. -/
theorem isUnit_one_add_linear_comb_volterra (a b : ℂ) :
    IsUnit (1 + a • volterraL2CLM ℂ + b • (volterraL2CLM ℂ ^ 2)) := by
  set V : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := volterraL2CLM ℂ
  have hfactor : a • V + b • (V ^ 2) = V * (a • 1 + b • V) := by
    rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, sq]
  have hcomm : Commute V (a • 1 + b • V) :=
    ((Commute.one_right V).smul_right a).add_right ((Commute.refl V).smul_right b)
  have hqn : IsQuasinilpotent (a • V + b • (V ^ 2)) := by
    rw [hfactor]
    exact hcomm.isQuasinilpotent_mul_left (isQuasinilpotent_volterraL2CLM ℂ)
  have hunit : IsUnit (1 - (-1 : ℂ) • (a • V + b • (V ^ 2))) :=
    (hqn.smul (-1 : ℂ)).isUnit_one_sub
  have heq : 1 - (-1 : ℂ) • (a • V + b • (V ^ 2)) = 1 + a • V + b • (V ^ 2) := by
    rw [neg_one_smul, sub_neg_eq_add, add_assoc]
  rwa [heq] at hunit

/-- **Corollary to Theorem `\ref{T:accretive}`**: if $a, b \in \mathbb{R}$ satisfy
$a \ge -b / 2 \ge 0$, then $\|(I + aV + bV^2)^{-1}\| \le 1$. -/
theorem norm_one_add_linear_comb_volterra_inv_le_one {a b : ℝ} (ha : -b / 2 ≤ a)
    (hb : 0 ≤ -b / 2) :
    ‖(((isUnit_one_add_linear_comb_volterra (a : ℂ) (b : ℂ)).unit⁻¹ :
        (Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)ˣ) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ≤ 1 := by
  have hacc : isAccretive ((a : ℂ) • volterraL2CLM ℂ + (b : ℂ) • (volterraL2CLM ℂ ^ 2)) :=
    (isAccretive_linear_comb_volterra_iff a b).mpr ⟨by linarith, by linarith⟩
  exact norm_one_add_inv_le_one_of_isAccretive hacc (by rw [IsUnit.unit_spec, add_assoc])

end Corollary

end Papers.arxiv_2402_09287
