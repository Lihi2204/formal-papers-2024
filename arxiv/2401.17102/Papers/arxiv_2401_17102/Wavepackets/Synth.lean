module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.PDE
public import Papers.arxiv_2401_17102.ParametricDyson

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.Continuous

/-!
# First-Harmonic Compact-Frequency Wavepacket Synthesis Engine

This module constructs the first-harmonic (`k = ±1`) compact-frequency sheared Fourier synthesis
operator `synthMode1 G t q` for profiles `G : ℝ × ℝ → ℂ` supported in `|ξ| < 2`, and proves its
joint $C^2$ regularity (`IsStripSmooth2`), order-2 vertical `L¹ ∩ L²` envelopes
(`HasOrder2VerticalEnvelopes`), sheared material/spatial derivatives, zero horizontal mean,
Plancherel Fourier inversion on `k = ±1` and vanishing on `k ∉ {1, -1}`, and initial-time
membership in every `StripAnisoSobolev r s` and `StripSobolev s`.

## Main declarations

* `Papers.«arxiv-2401.17102».synthMode1`,
  `Papers.«arxiv-2401.17102».isStripSmooth2_synthMode1`,
  `Papers.«arxiv-2401.17102».hasLocalVerticalEnvelope_synthMode1`,
  `Papers.«arxiv-2401.17102».hasOrder2VerticalEnvelopes_synthMode1`:
  first-harmonic sheared Fourier synthesis and regularity/envelope theorems.
* `Papers.«arxiv-2401.17102».stripDerivX_synthMode1`,
  `Papers.«arxiv-2401.17102».stripDerivY_synthMode1`,
  `Papers.«arxiv-2401.17102».stripLaplacian_synthMode1`,
  `Papers.«arxiv-2401.17102».stripMaterialDeriv_synthMode1`:
  exact spatial, Laplacian, and sheared material derivative formulas.
* `Papers.«arxiv-2401.17102».stripXAvg_synthMode1`,
  `Papers.«arxiv-2401.17102».stripFourier_synthMode1_shear_one`,
  `Papers.«arxiv-2401.17102».stripFourier_synthMode1_shear_neg_one`,
  `Papers.«arxiv-2401.17102».stripFourier_synthMode1_shear_other`,
  `Papers.«arxiv-2401.17102».memStripAnisoSobolev_synthMode1_zero`,
  `Papers.«arxiv-2401.17102».memStripSobolev_synthMode1_zero`:
  zero $x$-mean, sheared Fourier inversion, and initial-time Sobolev regularity.

## Source correspondence

* Section 1 (`\label{se:1}`) and Section 2 (`\label{se:2}`) ↔ first-harmonic sheared Fourier
  synthesis and Plancherel/Sobolev inversion on `PeriodicStrip`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology ContDiff Interval InnerProductSpace FourierTransform

/-! ### First-Harmonic Compact-`ξ` Synthesis Engine -/

section SynthMode1

/-- Real-valued first-harmonic (`k = ±1`) synthesis on `PeriodicStrip` of a sheared Lagrangian
Fourier profile `G : ℝ × ℝ → ℂ` supported in `(-3, 3)`. -/
def synthMode1 (G : ℝ × ℝ → ℂ) (t : ℝ) (q : PeriodicStrip) : ℝ :=
  Real.pi⁻¹ * (_root_.fourier 1 q.1 *
    ∫ ξ in (-3 : ℝ)..3, Complex.exp (((q.2 * (ξ - t) : ℝ) : ℂ) * Complex.I) * G (t, ξ)).re

/-- Definitional unfolding of `synthMode1`. -/
theorem synthMode1_def (G : ℝ × ℝ → ℂ) :
    synthMode1 G = fun t q ↦ Real.pi⁻¹ * (_root_.fourier 1 q.1 *
      ∫ ξ in (-3 : ℝ)..3,
        Complex.exp (((q.2 * (ξ - t) : ℝ) : ℂ) * Complex.I) * G (t, ξ)).re := by rfl

/-- Pointwise evaluation of `synthMode1`. -/
@[simp, grind =]
theorem synthMode1_apply (G : ℝ × ℝ → ℂ) (t : ℝ) (q : PeriodicStrip) :
    synthMode1 G t q = Real.pi⁻¹ * (_root_.fourier 1 q.1 *
      ∫ ξ in (-3 : ℝ)..3,
        Complex.exp (((q.2 * (ξ - t) : ℝ) : ℂ) * Complex.I) * G (t, ξ)).re := by rfl

private def synthKernel (t y ξ : ℝ) : ℂ :=
  Complex.exp (((y * (ξ - t) : ℝ) : ℂ) * Complex.I)

private def synthInt (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∫ ξ in (-3 : ℝ)..3, synthKernel p.1 p.2 ξ * G (p.1, ξ)

private lemma norm_synthKernel (t y ξ : ℝ) : ‖synthKernel t y ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (y * (ξ - t))

private lemma contDiff_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private lemma contDiff_synthKernel_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {ft fy fξ : E → ℝ}
    (ht : ContDiff ℝ n ft) (hy : ContDiff ℝ n fy) (hξ : ContDiff ℝ n fξ) :
    ContDiff ℝ n (fun x ↦ synthKernel (ft x) (fy x) (fξ x)) :=
  ((contDiff_ofReal (hy.mul (hξ.sub ht))).mul contDiff_const).cexp

private lemma continuous_synthKernel_xi (t y : ℝ) : Continuous (fun ξ ↦ synthKernel t y ξ) :=
  (contDiff_synthKernel_all (n := 0) contDiff_const contDiff_const contDiff_id).continuous

private lemma hasDerivAt_synthKernel_xi (t y ξ : ℝ) :
    HasDerivAt (fun η ↦ synthKernel t y η) ((Complex.I * (y : ℂ)) * synthKernel t y ξ) ξ := by
  have hlin : HasDerivAt (fun η : ℝ ↦ y * (η - t)) y ξ := by
    simpa using ((hasDerivAt_id ξ).sub_const t).const_mul y
  have hc : HasDerivAt (fun η : ℝ ↦ ((y * (η - t) : ℝ) : ℂ) * Complex.I)
      ((y : ℂ) * Complex.I) ξ := hlin.ofReal_comp.mul_const Complex.I
  refine hc.cexp.congr_deriv ?_; dsimp [synthKernel]; ring

private lemma hasDerivAt_synthKernel_y (t y ξ : ℝ) :
    HasDerivAt (fun η ↦ synthKernel t η ξ)
      (Complex.I * ((ξ - t : ℝ) : ℂ) * synthKernel t y ξ) y := by
  have hlin : HasDerivAt (fun η : ℝ ↦ η * (ξ - t)) (ξ - t) y := by
    simpa using (hasDerivAt_id y).mul_const (ξ - t)
  have hc : HasDerivAt (fun η : ℝ ↦ ((η * (ξ - t) : ℝ) : ℂ) * Complex.I)
      (((ξ - t : ℝ) : ℂ) * Complex.I) y := hlin.ofReal_comp.mul_const Complex.I
  refine hc.cexp.congr_deriv ?_; dsimp [synthKernel]; ring

private lemma hasDerivAt_synthKernel_t (t y ξ : ℝ) :
    HasDerivAt (fun τ ↦ synthKernel τ y ξ) ((-Complex.I * (y : ℂ)) * synthKernel t y ξ) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ y * (ξ - τ)) (-y) t := by
    simpa using ((hasDerivAt_const t ξ).sub (hasDerivAt_id t)).const_mul y
  have hc : HasDerivAt (fun τ : ℝ ↦ ((y * (ξ - τ) : ℝ) : ℂ) * Complex.I)
      (((-y : ℝ) : ℂ) * Complex.I) t := hlin.ofReal_comp.mul_const Complex.I
  refine hc.cexp.congr_deriv ?_; dsimp [synthKernel]; push_cast; ring

/-- Linearity: `synthMode1` vanishes on the zero profile. -/
theorem synthMode1_zero_apply (t : ℝ) (q : PeriodicStrip) :
    synthMode1 0 t q = 0 := by simp [synthMode1_apply]

/-- Real scalar homogeneity of `synthMode1`. -/
theorem synthMode1_real_mul (c : ℝ) (G : ℝ × ℝ → ℂ) (t : ℝ) (q : PeriodicStrip) :
    synthMode1 (fun r ↦ (c : ℂ) * G r) t q = c * synthMode1 G t q := by
  simp only [synthMode1_apply]
  have heq : (∫ ξ in (-3 : ℝ)..3,
        Complex.exp (((q.2 * (ξ - t) : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * G (t, ξ))) =
      (c : ℂ) * ∫ ξ in (-3 : ℝ)..3,
        Complex.exp (((q.2 * (ξ - t) : ℝ) : ℂ) * Complex.I) * G (t, ξ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
  rw [heq, mul_left_comm (_root_.fourier 1 q.1 : ℂ) (c : ℂ), Complex.re_ofReal_mul]
  ring

/-- Additivity of `synthMode1` for continuous profiles. -/
theorem synthMode1_add {G₁ G₂ : ℝ × ℝ → ℂ}
    (h₁ : Continuous G₁) (h₂ : Continuous G₂) (t : ℝ) (q : PeriodicStrip) :
    synthMode1 (fun r ↦ G₁ r + G₂ r) t q = synthMode1 G₁ t q + synthMode1 G₂ t q := by
  simp only [synthMode1_apply]
  have hi₁ : IntervalIntegrable (fun ξ ↦ synthKernel t q.2 ξ * G₁ (t, ξ)) volume (-3) 3 :=
    ((continuous_synthKernel_xi t q.2).mul
      (h₁.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-3) 3
  have hi₂ : IntervalIntegrable (fun ξ ↦ synthKernel t q.2 ξ * G₂ (t, ξ)) volume (-3) 3 :=
    ((continuous_synthKernel_xi t q.2).mul
      (h₂.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-3) 3
  have heq : (∫ ξ in (-3 : ℝ)..3,
        synthKernel t q.2 ξ * (G₁ (t, ξ) + G₂ (t, ξ))) =
      (∫ ξ in (-3 : ℝ)..3, synthKernel t q.2 ξ * G₁ (t, ξ)) +
        ∫ ξ in (-3 : ℝ)..3, synthKernel t q.2 ξ * G₂ (t, ξ) := by
    simp_rw [mul_add]
    exact intervalIntegral.integral_add hi₁ hi₂
  change Real.pi⁻¹ * (_root_.fourier 1 q.1 *
    ∫ ξ in (-3 : ℝ)..3, synthKernel t q.2 ξ * (G₁ (t, ξ) + G₂ (t, ξ))).re = _
  rw [heq, mul_add, Complex.add_re, mul_add]
  rfl

/-- Subtraction linearity of `synthMode1` for continuous profiles. -/
theorem synthMode1_sub {G₁ G₂ : ℝ × ℝ → ℂ}
    (h₁ : Continuous G₁) (h₂ : Continuous G₂) (t : ℝ) (q : PeriodicStrip) :
    synthMode1 (fun r ↦ G₁ r - G₂ r) t q = synthMode1 G₁ t q - synthMode1 G₂ t q := by
  have hsub : (fun r ↦ G₁ r - G₂ r) = fun r ↦ G₁ r + ((-1 : ℝ) : ℂ) * G₂ r := by
    ext r; simp [sub_eq_add_neg]
  rw [hsub, synthMode1_add h₁ (continuous_const.mul h₂) (G₂ := fun r ↦ ((-1 : ℝ) : ℂ) * G₂ r)
      t q, synthMode1_real_mul]
  ring

private lemma hasDerivAt_fst_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : ContDiff ℝ 1 F) (a b : ℝ) :
    HasDerivAt (fun s ↦ F (s, b)) (fderiv ℝ F (a, b) (1, 0)) a := by
  have hγ : HasDerivAt (fun s : ℝ ↦ (s, b)) (1, 0) a :=
    ((hasDerivAt_id a).hasFDerivAt.prodMk
      (hasDerivAt_const a b).hasFDerivAt).hasDerivAt.congr_deriv (by ext <;> simp)
  exact (hF.differentiable_one (a, b)).hasFDerivAt.comp_hasDerivAt a hγ

private lemma hasDerivAt_synthInt_t {G Gt : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 1 G)
    (hGt : ∀ t ξ, HasDerivAt (fun τ ↦ G (τ, ξ)) (Gt (t, ξ)) t) (t y : ℝ) :
    HasDerivAt (fun τ ↦ synthInt G (τ, y))
      (-Complex.I * (y : ℂ) * synthInt G (t, y) + synthInt Gt (t, y)) t := by
  let F : ℝ × ℝ → ℂ := fun p ↦ synthKernel p.1 y p.2 * G p
  have hF : ContDiff ℝ 1 F :=
    (contDiff_synthKernel_all contDiff_fst contDiff_const contDiff_snd).mul hG
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hF.contDiffOn
    (Set.subset_univ _ : {t} ×ˢ Set.uIcc (-3 : ℝ) 3 ⊆ Set.univ)).2
  have hpoint : ∀ ξ : ℝ, fderiv ℝ F (t, ξ) (1, 0) =
      (-Complex.I * (y : ℂ)) * (synthKernel t y ξ * G (t, ξ)) +
        synthKernel t y ξ * Gt (t, ξ) := fun ξ ↦ by
    have hd1 := hasDerivAt_fst_line hF t ξ
    have hd2 : HasDerivAt (fun τ ↦ F (τ, ξ))
        ((-Complex.I * (y : ℂ) * synthKernel t y ξ) * G (t, ξ) +
          synthKernel t y ξ * Gt (t, ξ)) t :=
      (hasDerivAt_synthKernel_t t y ξ).mul (hGt t ξ)
    exact (hd1.unique hd2).trans (by ring)
  have hGt_eq : ∀ p : ℝ × ℝ, Gt p = fderiv ℝ G p (1, 0) := fun p ↦
    (hGt p.1 p.2).unique (hasDerivAt_fst_line hG p.1 p.2)
  have hGt_c : Continuous Gt := by
    rw [funext hGt_eq]
    exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi1 : IntervalIntegrable (fun ξ ↦ synthKernel t y ξ * G (t, ξ)) volume (-3) 3 :=
    ((continuous_synthKernel_xi t y).mul
      (hG.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-3) 3
  have hi2 : IntervalIntegrable (fun ξ ↦ synthKernel t y ξ * Gt (t, ξ)) volume (-3) 3 :=
    ((continuous_synthKernel_xi t y).mul
      (hGt_c.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-3) 3
  refine hd.congr_deriv ?_
  rw [intervalIntegral.integral_congr fun ξ _ ↦ hpoint ξ,
    intervalIntegral.integral_add (hi1.const_mul _) hi2, intervalIntegral.integral_const_mul]
  rfl

private lemma hasDerivAt_synthInt_y {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 1 G) (t y : ℝ) :
    HasDerivAt (fun η ↦ synthInt G (t, η))
      (synthInt (fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r) (t, y)) y := by
  let F : ℝ × ℝ → ℂ := fun p ↦ synthKernel t p.1 p.2 * G (t, p.2)
  have hF : ContDiff ℝ 1 F :=
    (contDiff_synthKernel_all contDiff_const contDiff_fst contDiff_snd).mul
      (hG.comp (contDiff_const.prodMk contDiff_snd))
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hF.contDiffOn
    (Set.subset_univ _ : {y} ×ˢ Set.uIcc (-3 : ℝ) 3 ⊆ Set.univ)).2
  refine hd.congr_deriv (intervalIntegral.integral_congr fun ξ _ ↦ ?_)
  have hd1 := hasDerivAt_fst_line hF y ξ
  have hd2 : HasDerivAt (fun η ↦ F (η, ξ))
      ((Complex.I * ((ξ - t : ℝ) : ℂ) * synthKernel t y ξ) * G (t, ξ)) y :=
    (hasDerivAt_synthKernel_y t y ξ).mul_const (G (t, ξ))
  exact (hd1.unique hd2).trans (by ring)

private lemma contDiff_nat_synthInt :
    ∀ (n : ℕ) {G : ℝ × ℝ → ℂ}, ContDiff ℝ n G → ContDiff ℝ n (synthInt G)
  | 0, G, hG => by
    refine contDiff_zero.2 ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p : ℝ × ℝ ↦ fun ξ ↦ synthKernel p.1 p.2 ξ * G (p.1, ξ)) ?_ continuous_const
    have hk : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ synthKernel q.1.1 q.1.2 q.2) :=
      (contDiff_synthKernel_all (n := 0) (contDiff_fst.comp contDiff_fst)
        (contDiff_snd.comp contDiff_fst) contDiff_snd).continuous
    exact hk.mul (hG.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  | n + 1, G, hG => by
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast Nat.succ_pos n)
    have hGn : ContDiff ℝ n G := hG.of_le (by exact_mod_cast Nat.le_succ n)
    let Gt : ℝ × ℝ → ℂ := fun r ↦ fderiv ℝ G r (1, 0)
    let Gy : ℝ × ℝ → ℂ := fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r
    have hGt_n : ContDiff ℝ n Gt :=
      (hG.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiff_const
    have hGy_n : ContDiff ℝ n Gy :=
      (contDiff_const.mul (contDiff_ofReal (contDiff_snd.sub contDiff_fst))).mul hGn
    have hIG : ContDiff ℝ n (synthInt G) := contDiff_nat_synthInt n hGn
    have hIGt : ContDiff ℝ n (synthInt Gt) := contDiff_nat_synthInt n hGt_n
    have hIGy : ContDiff ℝ n (synthInt Gy) := contDiff_nat_synthInt n hGy_n
    have hft : ContDiff ℝ n (fun p : ℝ × ℝ ↦
        -Complex.I * (p.2 : ℂ) * synthInt G p + synthInt Gt p) :=
      ((contDiff_const.mul (contDiff_ofReal contDiff_snd)).mul hIG).add hIGt
    refine contDiff_succ_of_partials hft hIGy (fun t y ↦ ?_)
      (fun t y ↦ hasDerivAt_synthInt_y hG1 t y)
    exact hasDerivAt_synthInt_t hG1 (fun τ ξ ↦ hasDerivAt_fst_line hG1 τ ξ) t y

private lemma fourier_one_add (x y : AddCircle (2 * Real.pi)) :
    _root_.fourier 1 (x + y) = _root_.fourier 1 x * _root_.fourier 1 y := by
  simp [_root_.fourier_apply, AddCircle.toCircle_add]

private lemma hasDerivAt_fourier_one_coe (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ _root_.fourier 1 (s : AddCircle (2 * Real.pi)))
      (Complex.I * _root_.fourier 1 (x : AddCircle (2 * Real.pi))) x := by
  have hd := _root_.hasDerivAt_fourier (2 * Real.pi) 1 x
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine hd.congr_deriv ?_
  push_cast; field_simp [hpi]

/-- Joint `C²` smoothness on `PeriodicStrip` (`IsStripSmooth2`) of `synthMode1 G` for any
`C²` profile `G : ℝ × ℝ → ℂ`. -/
theorem isStripSmooth2_synthMode1 {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G) :
    IsStripSmooth2 (synthMode1 G) := by
  rw [IsStripSmooth2_def]
  have hfour : ContDiff ℝ 2
      (fun q : ℝ × ℝ × ℝ ↦ _root_.fourier 1 (q.2.1 : AddCircle (2 * Real.pi))) := by
    have heq : (fun q : ℝ × ℝ × ℝ ↦ _root_.fourier 1 (q.2.1 : AddCircle (2 * Real.pi))) =
        fun q ↦ Complex.exp ((2 * Real.pi * Complex.I * (1 : ℤ) / ((2 * Real.pi : ℝ) : ℂ)) *
          (q.2.1 : ℂ)) := by
      ext q; rw [_root_.fourier_coe_apply]; ring_nf
    rw [heq]
    exact (contDiff_const.mul (contDiff_ofReal (contDiff_fst.comp contDiff_snd))).cexp
  have hint : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ synthInt G (q.1, q.2.2)) :=
    (contDiff_nat_synthInt 2 hG).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hfour.mul hint))

/-- Horizontal derivative formula `∂_x (synthMode1 G t) = synthMode1 (i G) t`. -/
theorem stripDerivX_synthMode1 (G : ℝ × ℝ → ℂ) (t : ℝ) (q : PeriodicStrip) :
    stripDerivX (synthMode1 G t) q = synthMode1 (fun r ↦ Complex.I * G r) t q := by
  rw [stripDerivX_apply]
  have hfun : (fun s : ℝ ↦ synthMode1 G t (q.1 + (s : AddCircle (2 * Real.pi)), q.2)) =
      fun s : ℝ ↦ Real.pi⁻¹ * (_root_.fourier 1 (s : AddCircle (2 * Real.pi)) *
        (_root_.fourier 1 q.1 * synthInt G (t, q.2))).re := by
    ext s
    rw [synthMode1_apply]
    change Real.pi⁻¹ * (_root_.fourier 1 (q.1 + (s : AddCircle (2 * Real.pi))) *
      synthInt G (t, q.2)).re = _
    rw [fourier_one_add]
    congr 2; ring
  have hd0 := hasDerivAt_fourier_one_coe 0
  rw [QuotientAddGroup.mk_zero, _root_.fourier_eval_zero, mul_one] at hd0
  have hd_re : HasDerivAt
      (fun s : ℝ ↦ Real.pi⁻¹ * (_root_.fourier 1 (s : AddCircle (2 * Real.pi)) *
        (_root_.fourier 1 q.1 * synthInt G (t, q.2))).re)
      (Real.pi⁻¹ * (Complex.I * (_root_.fourier 1 q.1 * synthInt G (t, q.2))).re) 0 := by
    have hmul := hd0.mul_const (_root_.fourier 1 q.1 * synthInt G (t, q.2))
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hmul).const_mul Real.pi⁻¹
  rw [hfun, hd_re.deriv, synthMode1_apply]
  have hint_eq : Complex.I * synthInt G (t, q.2) =
      ∫ ξ in (-3 : ℝ)..3,
        Complex.exp (((q.2 * (ξ - t) : ℝ) : ℂ) * Complex.I) * (Complex.I * G (t, ξ)) := by
    dsimp [synthInt, synthKernel]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
  rw [← hint_eq]
  congr 2; ring

/-- Vertical derivative formula `∂_y (synthMode1 G t) = synthMode1 (i (ξ - t) G) t` for `C¹`
profiles. -/
theorem stripDerivY_synthMode1 {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 1 G)
    (t : ℝ) (q : PeriodicStrip) :
    stripDerivY (synthMode1 G t) q =
      synthMode1 (fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r) t q := by
  rw [stripDerivY_apply]
  have hd := (hasDerivAt_synthInt_y hG t q.2).const_mul (_root_.fourier 1 q.1)
  have hd_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt q.2 hd).const_mul Real.pi⁻¹
  exact hd_re.deriv

/-- Spatial Laplacian formula `Δ (synthMode1 G t) = synthMode1 (-α G) t` for `C²` profiles. -/
theorem stripLaplacian_synthMode1 {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (t : ℝ) (q : PeriodicStrip) :
    stripLaplacian (synthMode1 G t) q =
      synthMode1 (fun r ↦ -(stripAlpha r.1 1 r.2 : ℂ) * G r) t q := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hGx1 : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ Complex.I * G r) := contDiff_const.mul hG1
  have hGy1 : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r) :=
    (contDiff_const.mul (contDiff_ofReal (contDiff_snd.sub contDiff_fst))).mul hG1
  rw [stripLaplacian_apply,
    show stripDerivX (synthMode1 G t) = synthMode1 (fun r ↦ Complex.I * G r) t from
      funext (stripDerivX_synthMode1 G t),
    stripDerivX_synthMode1 _ t q,
    show stripDerivY (synthMode1 G t) =
      synthMode1 (fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r) t from
      funext (stripDerivY_synthMode1 hG1 t),
    stripDerivY_synthMode1 hGy1 t q]
  have hadd := synthMode1_add
    (G₁ := fun r : ℝ × ℝ ↦ Complex.I * (Complex.I * G r))
    (G₂ := fun r : ℝ × ℝ ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) *
      (Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r))
    (continuous_const.mul hGx1.continuous)
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_snd.sub continuous_fst))).mul hGy1.continuous) t q
  rw [← hadd]
  have hfun : (fun r : ℝ × ℝ ↦ Complex.I * (Complex.I * G r) +
        Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * (Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r)) =
      fun r ↦ -(stripAlpha r.1 1 r.2 : ℂ) * G r := by
    ext r
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [stripAlpha_apply]
    calc Complex.I * (Complex.I * G r) +
          Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * (Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r)
        = (Complex.I * Complex.I) * (1 + ((r.2 - r.1 : ℝ) : ℂ) ^ 2) * G r := by ring
      _ = -((1 : ℂ) + ((r.2 - r.1 : ℝ) : ℂ) ^ 2) * G r := by rw [hI2]; ring
      _ = _ := by push_cast; ring
  rw [hfun]

/-- Sheared material derivative formula `(∂_t + y ∂_x) (synthMode1 G) = synthMode1 Gt` for a `C¹`
profile `G` with `t`-partial `Gt`. -/
theorem stripMaterialDeriv_synthMode1 {G Gt : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 1 G)
    (hGt : ∀ t ξ, HasDerivAt (fun τ ↦ G (τ, ξ)) (Gt (t, ξ)) t)
    (t : ℝ) (q : PeriodicStrip) :
    stripDerivT (synthMode1 G) t q + q.2 * stripDerivX (synthMode1 G t) q =
      synthMode1 Gt t q := by
  rw [stripDerivT_apply, stripDerivX_synthMode1 G t q]
  have hd := (hasDerivAt_synthInt_t hG hGt t q.2).const_mul (_root_.fourier 1 q.1)
  have hd_re : HasDerivAt (fun τ ↦ synthMode1 G τ q)
      (Real.pi⁻¹ * (_root_.fourier 1 q.1 *
        (-Complex.I * (q.2 : ℂ) * synthInt G (t, q.2) + synthInt Gt (t, q.2))).re) t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).const_mul Real.pi⁻¹
  rw [hd_re.deriv]
  have hint_i : Complex.I * synthInt G (t, q.2) =
      synthInt (fun r ↦ Complex.I * G r) (t, q.2) := by
    dsimp [synthInt, synthKernel]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
  change Real.pi⁻¹ * (_root_.fourier 1 q.1 *
      (-Complex.I * (q.2 : ℂ) * synthInt G (t, q.2) + synthInt Gt (t, q.2))).re +
    q.2 * (Real.pi⁻¹ * (_root_.fourier 1 q.1 * synthInt (fun r ↦ Complex.I * G r) (t, q.2)).re) =
    Real.pi⁻¹ * (_root_.fourier 1 q.1 * synthInt Gt (t, q.2)).re
  rw [← hint_i, mul_add, Complex.add_re]
  have hre : (_root_.fourier 1 q.1 * (-Complex.I * (q.2 : ℂ) * synthInt G (t, q.2))).re =
      -q.2 * (_root_.fourier 1 q.1 * (Complex.I * synthInt G (t, q.2))).re := by
    have hmul : _root_.fourier 1 q.1 * (-Complex.I * (q.2 : ℂ) * synthInt G (t, q.2)) =
        ((-q.2 : ℝ) : ℂ) * (_root_.fourier 1 q.1 * (Complex.I * synthInt G (t, q.2))) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hre]; ring

private lemma hasDerivAt_snd_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : ContDiff ℝ 1 F) (a b : ℝ) :
    HasDerivAt (fun s ↦ F (a, s)) (fderiv ℝ F (a, b) (0, 1)) b := by
  have hγ : HasDerivAt (fun s : ℝ ↦ (a, s)) (0, 1) b :=
    ((hasDerivAt_const b a).hasFDerivAt.prodMk
      (hasDerivAt_id b).hasFDerivAt).hasDerivAt.congr_deriv (by ext <;> simp)
  exact (hF.differentiable_one (a, b)).hasFDerivAt.comp_hasDerivAt b hγ

private lemma snd_fderiv_eq_zero_of_lt_abs {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 1 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) {t ξ : ℝ} (hξ : 2 < |ξ|) :
    fderiv ℝ G (t, ξ) (0, 1) = 0 := by
  have hev : (fun η : ℝ ↦ G (t, η)) =ᶠ[𝓝 ξ] 0 := by
    filter_upwards [Metric.ball_mem_nhds ξ (sub_pos.2 hξ)] with η hη
    rw [Metric.mem_ball, Real.dist_eq] at hη
    have hsub : |ξ| - |η| ≤ |η - ξ| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub ξ η
    exact hsupp t η (by linarith)
  exact (hasDerivAt_snd_line hG t ξ).unique
    ((hasDerivAt_const ξ (0 : ℂ)).congr_of_eventuallyEq hev)

private lemma continuous_inv_one_add_sq : Continuous (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) :=
  (by fun_prop : Continuous fun y : ℝ ↦ 1 + y ^ 2).inv₀ (fun _ ↦ by positivity)

private lemma memLp_inv_one_add_sq : MemLp (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm continuous_inv_one_add_sq.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.mono'
    (continuous_inv_one_add_sq.norm.pow 2).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hpos : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
  have hle1 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg y])
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hpos, sq]
  exact mul_le_of_le_one_left hpos hle1

private lemma norm_synthInt_le_of_bound {G : ℝ × ℝ → ℂ} (hG : Continuous G) {t M : ℝ}
    (_hM : 0 ≤ M) (hle : ∀ ξ ∈ Set.Icc (-3 : ℝ) 3, ‖G (t, ξ)‖ ≤ M) (y : ℝ) :
    ‖synthInt G (t, y)‖ ≤ 6 * M := by
  have hle3 : (-3 : ℝ) ≤ 3 := by norm_num
  have hint_norm : Continuous (fun ξ : ℝ ↦ ‖synthKernel t y ξ * G (t, ξ)‖) :=
    ((continuous_synthKernel_xi t y).mul
      (hG.comp (continuous_const.prodMk continuous_id))).norm
  calc ‖synthInt G (t, y)‖
      ≤ ∫ ξ in (-3 : ℝ)..3, ‖synthKernel t y ξ * G (t, ξ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle3
    _ ≤ ∫ _ in (-3 : ℝ)..3, M := by
          refine intervalIntegral.integral_mono_on hle3 (hint_norm.intervalIntegrable (-3) 3)
            (continuous_const.intervalIntegrable (-3) 3) fun ξ hξ ↦ ?_
          rw [norm_mul, norm_synthKernel, one_mul]
          exact hle ξ hξ
    _ = 6 * M := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma exists_synthInt_decay_bound {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) (a b : ℝ) (_hab : a ≤ b) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ y : ℝ, ‖synthInt G (t, y)‖ ≤ C * (1 + y ^ 2)⁻¹ := by
  have hG1_cd : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  let G₁ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ G p (0, 1)
  let G₂ : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ G₁ p (0, 1)
  have hG1 : ContDiff ℝ 1 G₁ :=
    (hG.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiff_const
  have hG2_c : Continuous G₂ := (hG1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc (-3 : ℝ) 3) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hG2_c.continuousOn
  set M₀' : ℝ := max M₀ 0
  set M₂' : ℝ := max M₂ 0
  set C : ℝ := 12 * max M₀' M₂'
  refine ⟨C, by positivity, fun t ht y ↦ ?_⟩
  have hbd0 : ‖synthInt G (t, y)‖ ≤ 6 * M₀' :=
    norm_synthInt_le_of_bound hG.continuous (le_max_right _ _)
      (fun ξ hξ ↦ (hM₀ (t, ξ) ⟨ht, hξ⟩).trans (le_max_left _ _)) y
  have hbd2 : ‖synthInt G₂ (t, y)‖ ≤ 6 * M₂' :=
    norm_synthInt_le_of_bound hG2_c (le_max_right _ _)
      (fun ξ hξ ↦ (hM₂ (t, ξ) ⟨ht, hξ⟩).trans (le_max_left _ _)) y
  by_cases hy : |y| ≤ 1
  · have hy2 : y ^ 2 ≤ 1 := by
      have hsq : |y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg y]
      simpa [sq_abs] using hsq
    have hinv : (2 : ℝ)⁻¹ ≤ (1 + y ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have hle : M₀' ≤ max M₀' M₂' := le_max_left _ _
    calc ‖synthInt G (t, y)‖ ≤ 6 * M₀' := hbd0
      _ = 12 * M₀' * 2⁻¹ := by ring
      _ ≤ (12 * max M₀' M₂') * (1 + y ^ 2)⁻¹ := by gcongr
  · push Not at hy
    have hy_ne : y ≠ 0 := by rintro rfl; simp at hy; linarith
    have hyC : Complex.I * (y : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hy_ne)
    let c : ℂ := (Complex.I * (y : ℂ))⁻¹
    have hu_d : ∀ ξ : ℝ, HasDerivAt (fun η ↦ c * synthKernel t y η) (synthKernel t y ξ) ξ :=
      fun ξ ↦ ((hasDerivAt_synthKernel_xi t y ξ).const_mul c).congr_deriv (by
        dsimp only [c]; rw [← mul_assoc, inv_mul_cancel₀ hyC, one_mul])
    have hu'_i : IntervalIntegrable (fun ξ ↦ synthKernel t y ξ) volume (-3) 3 :=
      (continuous_synthKernel_xi t y).intervalIntegrable (-3) 3
    have hG1_i : IntervalIntegrable (fun ξ ↦ G₁ (t, ξ)) volume (-3) 3 :=
      (hG1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-3) 3
    have hG2_i : IntervalIntegrable (fun ξ ↦ G₂ (t, ξ)) volume (-3) 3 :=
      (hG2_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-3) 3
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (-3 : ℝ)) (b := 3) (fun ξ _ ↦ hu_d ξ)
      (fun ξ _ ↦ hasDerivAt_snd_line hG1_cd t ξ) hu'_i hG1_i
    have hG_3 : G (t, 3) = 0 := hsupp t 3 (by norm_num)
    have hG_m3 : G (t, -3) = 0 := hsupp t (-3) (by norm_num)
    rw [hG_3, hG_m3, mul_zero, mul_zero, sub_zero, zero_sub] at hibp1
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (-3 : ℝ)) (b := 3) (fun ξ _ ↦ hu_d ξ)
      (fun ξ _ ↦ hasDerivAt_snd_line hG1 t ξ) hu'_i hG2_i
    have hG1_3 : G₁ (t, 3) = 0 := snd_fderiv_eq_zero_of_lt_abs hG1_cd hsupp (by norm_num)
    have hG1_m3 : G₁ (t, -3) = 0 := snd_fderiv_eq_zero_of_lt_abs hG1_cd hsupp (by norm_num)
    rw [hG1_3, hG1_m3, mul_zero, mul_zero, sub_zero, zero_sub] at hibp2
    have heq1 : synthInt G (t, y) = -(c * synthInt G₁ (t, y)) := by
      have hsub : (∫ x in (-3 : ℝ)..3, c * synthKernel t y x * G₁ (t, x)) =
          c * synthInt G₁ (t, y) := by
        rw [synthInt, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
      rw [← hsub, hibp1, neg_neg]; rfl
    have heq2 : synthInt G₁ (t, y) = -(c * synthInt G₂ (t, y)) := by
      have hsub : (∫ x in (-3 : ℝ)..3, c * synthKernel t y x * G₂ (t, x)) =
          c * synthInt G₂ (t, y) := by
        rw [synthInt, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
      rw [← hsub, hibp2, neg_neg]; rfl
    have heq : synthInt G (t, y) = c ^ 2 * synthInt G₂ (t, y) := by
      rw [heq1, heq2]; ring
    have hcnorm : ‖c ^ 2‖ = (y ^ 2)⁻¹ := by
      rw [norm_pow]; dsimp only [c]
      rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        inv_pow, sq_abs]
    have h1y : 1 + y ^ 2 ≤ 2 * y ^ 2 := by
      have hsq : 1 < y ^ 2 := by
        have : 1 < |y| ^ 2 := by nlinarith [abs_nonneg y]
        simpa [sq_abs] using this
      linarith
    have hinv : (y ^ 2)⁻¹ ≤ 2 * (1 + y ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div (1 + y ^ 2), mul_one_div,
        div_le_div_iff₀ (sq_pos_of_ne_zero hy_ne) (by positivity)]
      linarith
    have hle : M₂' ≤ max M₀' M₂' := le_max_right _ _
    calc ‖synthInt G (t, y)‖
        = ‖c ^ 2‖ * ‖synthInt G₂ (t, y)‖ := by rw [heq, norm_mul]
      _ ≤ (y ^ 2)⁻¹ * (6 * M₂') := by rw [hcnorm]; gcongr
      _ ≤ (2 * (1 + y ^ 2)⁻¹) * (6 * M₂') := by gcongr
      _ = (12 * M₂') * (1 + y ^ 2)⁻¹ := by ring
      _ ≤ (12 * max M₀' M₂') * (1 + y ^ 2)⁻¹ := by gcongr

/-- Local-in-time vertical `L¹ ∩ L²` envelope for `synthMode1 G` when `G` is `C²` and supported
in `|ξ| ≤ 2`. -/
theorem hasLocalVerticalEnvelope_synthMode1 {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) :
    HasLocalVerticalEnvelope (synthMode1 G) := by
  rw [HasLocalVerticalEnvelope_def]
  intro a b hab
  obtain ⟨C, _, hC_bd⟩ := exists_synthInt_decay_bound hG hsupp a b hab
  refine ⟨fun y ↦ Real.pi⁻¹ * C * (1 + y ^ 2)⁻¹,
    integrable_inv_one_add_sq.const_mul _, memLp_inv_one_add_sq.const_mul _, fun t ht q ↦ ?_⟩
  rw [synthMode1_apply, abs_mul, abs_of_nonneg (inv_nonneg.2 Real.pi_pos.le)]
  have hre : |(_root_.fourier 1 q.1 * synthInt G (t, q.2)).re| ≤ ‖synthInt G (t, q.2)‖ := by
    calc |(_root_.fourier 1 q.1 * synthInt G (t, q.2)).re|
        ≤ ‖_root_.fourier 1 q.1 * synthInt G (t, q.2)‖ := Complex.abs_re_le_norm _
      _ = ‖synthInt G (t, q.2)‖ := by
          rw [norm_mul, _root_.fourier_apply, Circle.norm_coe, one_mul]
  calc Real.pi⁻¹ * |(_root_.fourier 1 q.1 * synthInt G (t, q.2)).re|
      ≤ Real.pi⁻¹ * ‖synthInt G (t, q.2)‖ := by gcongr
    _ ≤ Real.pi⁻¹ * (C * (1 + q.2 ^ 2)⁻¹) := by gcongr; exact hC_bd t ht q.2
    _ = Real.pi⁻¹ * C * (1 + q.2 ^ 2)⁻¹ := by ring

/-- Order-2 vertical `L¹ ∩ L²` envelopes for `synthMode1 G` when `G` is `C²` and supported
in `|ξ| ≤ 2`. -/
theorem hasOrder2VerticalEnvelopes_synthMode1 {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) :
    HasOrder2VerticalEnvelopes (synthMode1 G) := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hGx : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ Complex.I * G r) := contDiff_const.mul hG
  have hGy : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r) :=
    (contDiff_const.mul (contDiff_ofReal (contDiff_snd.sub contDiff_fst))).mul hG
  have hGxx : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ Complex.I * (Complex.I * G r)) :=
    contDiff_const.mul hGx
  have hGyy : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) *
      (Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r)) :=
    (contDiff_const.mul (contDiff_ofReal (contDiff_snd.sub contDiff_fst))).mul hGy
  have hx_eq : (fun t ↦ stripDerivX (synthMode1 G t)) =
      synthMode1 (fun r ↦ Complex.I * G r) :=
    funext fun t ↦ funext (stripDerivX_synthMode1 G t)
  have hy_eq : (fun t ↦ stripDerivY (synthMode1 G t)) =
      synthMode1 (fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r) :=
    funext fun t ↦ funext (stripDerivY_synthMode1 hG1 t)
  have hxx_eq : (fun t ↦ stripDerivX (stripDerivX (synthMode1 G t))) =
      synthMode1 (fun r ↦ Complex.I * (Complex.I * G r)) := by
    funext t q
    rw [show stripDerivX (synthMode1 G t) = synthMode1 (fun r ↦ Complex.I * G r) t from
        funext (stripDerivX_synthMode1 G t),
      stripDerivX_synthMode1]
  have hyy_eq : (fun t ↦ stripDerivY (stripDerivY (synthMode1 G t))) =
      synthMode1 (fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) *
        (Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r)) := by
    funext t q
    rw [show stripDerivY (synthMode1 G t) =
        synthMode1 (fun r ↦ Complex.I * ((r.2 - r.1 : ℝ) : ℂ) * G r) t from
        funext (stripDerivY_synthMode1 hG1 t),
      stripDerivY_synthMode1 (hGy.of_le (by norm_num))]
  rw [HasOrder2VerticalEnvelopes_iff, hx_eq, hy_eq, hxx_eq, hyy_eq]
  exact ⟨hasLocalVerticalEnvelope_synthMode1 hG hsupp,
    hasLocalVerticalEnvelope_synthMode1 hGx (fun t ξ h ↦ by simp [hsupp t ξ h]),
    hasLocalVerticalEnvelope_synthMode1 hGy (fun t ξ h ↦ by simp [hsupp t ξ h]),
    hasLocalVerticalEnvelope_synthMode1 hGxx (fun t ξ h ↦ by simp [hsupp t ξ h]),
    hasLocalVerticalEnvelope_synthMode1 hGyy (fun t ξ h ↦ by simp [hsupp t ξ h])⟩

private lemma ofReal_synthMode1_eq (G : ℝ × ℝ → ℂ) (t : ℝ) (q : PeriodicStrip) :
    ((synthMode1 G t q : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (_root_.fourier 1 q.1 * synthInt G (t, q.2) +
        _root_.fourier (-1) q.1 * starRingEnd ℂ (synthInt G (t, q.2))) := by
  rw [synthMode1_apply, Complex.ofReal_mul, Complex.ofReal_inv]
  have hre : ((_root_.fourier 1 q.1 * synthInt G (t, q.2)).re : ℂ) =
      (2 : ℂ)⁻¹ * (_root_.fourier 1 q.1 * synthInt G (t, q.2) +
        starRingEnd ℂ (_root_.fourier 1 q.1 * synthInt G (t, q.2))) := by
    rw [Complex.add_conj]; push_cast; ring
  dsimp only [synthInt, synthKernel] at hre ⊢
  rw [hre, map_mul, ← _root_.fourier_neg]
  push_cast; ring

private lemma stripCircleCoeff_mode1_linear (a b : ℂ) (k : ℤ) :
    stripCircleCoeff (fun x ↦ a * _root_.fourier 1 x + b * _root_.fourier (-1) x) k =
      (if k = 1 then a else 0) + (if k = -1 then b else 0) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      _root_.fourier (-k) x * (a * _root_.fourier 1 x))
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
    (((_root_.fourier (-k)).continuous.mul
      (continuous_const.mul (_root_.fourier 1).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  have h2 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      _root_.fourier (-k) x * (b * _root_.fourier (-1) x))
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
    (((_root_.fourier (-k)).continuous.mul
      (continuous_const.mul (_root_.fourier (-1)).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  rw [stripCircleCoeff_def]
  simp_rw [mul_add]
  rw [integral_add h1 h2]
  have ha : (∫ x : AddCircle (2 * Real.pi), _root_.fourier (-k) x * (a * _root_.fourier 1 x)
      ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) =
      a * stripCircleCoeff (_root_.fourier 1) k := by
    rw [stripCircleCoeff_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  have hb : (∫ x : AddCircle (2 * Real.pi), _root_.fourier (-k) x * (b * _root_.fourier (-1) x)
      ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) =
      b * stripCircleCoeff (_root_.fourier (-1)) k := by
    rw [stripCircleCoeff_def, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  rw [ha, hb, stripCircleCoeff_fourier, stripCircleCoeff_fourier]
  simp

/-- Every synthesized first-harmonic mode `synthMode1 G t` has zero horizontal average. -/
theorem stripXAvg_synthMode1 (G : ℝ × ℝ → ℂ) (t y : ℝ) :
    stripXAvg (fun q ↦ (synthMode1 G t q : ℂ)) y = 0 := by
  rw [stripXAvg_apply]
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ (synthMode1 G t (x, y) : ℂ)) =
      fun x ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (synthInt G (t, y) * _root_.fourier 1 x +
          starRingEnd ℂ (synthInt G (t, y)) * _root_.fourier (-1) x) := by
    ext x; rw [ofReal_synthMode1_eq]; ring
  rw [hfun, stripCircleCoeff_const_mul, stripCircleCoeff_mode1_linear]
  simp

private def synthShearInt (G : ℝ × ℝ → ℂ) (t y : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (((y * ξ : ℝ) : ℂ) * Complex.I) * G (t, ξ)

private lemma two_le_abs_of_not_Ioc {ξ : ℝ} (h : ξ ∉ Set.Ioc (-3 : ℝ) 3) : 2 ≤ |ξ| := by
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
  rcases h with h | h
  · linarith [neg_le_abs ξ]
  · linarith [le_abs_self ξ]

private lemma two_le_abs_of_not_Icc {ξ : ℝ} (h : ξ ∉ Set.Icc (-2 : ℝ) 2) : 2 ≤ |ξ| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · linarith [neg_le_abs ξ]
  · linarith [le_abs_self ξ]

private lemma cexp_shear_mul_synthInt {G : ℝ × ℝ → ℂ}
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) (t y : ℝ) :
    Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) * synthInt G (t, y) = synthShearInt G t y := by
  rw [synthInt, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num)]
  have h1 : (∫ ξ in Set.Ioc (-3 : ℝ) 3,
        Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) * (synthKernel t y ξ * G (t, ξ))) =
      ∫ ξ in Set.Ioc (-3 : ℝ) 3, Complex.exp (((y * ξ : ℝ) : ℂ) * Complex.I) * G (t, ξ) :=
    setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ by
      dsimp only [synthKernel]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
    simp [hsupp t ξ (two_le_abs_of_not_Ioc hξ)]

private lemma integrable_synthMode1_shear {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) (t : ℝ) :
    Integrable (fun q : PeriodicStrip ↦ (synthMode1 G t (stripShear t q) : ℂ)) stripVolume :=
  integrable_stripShearPullback t
    (integrable_of_envelope (continuous_of_isStripSmooth2 (isStripSmooth2_synthMode1 hG))
      (hasLocalVerticalEnvelope_synthMode1 hG hsupp) t)

private lemma bochnerFourier_bochnerFourierInv_eq {g : ℝ → ℂ} (hg_c : Continuous g)
    (hg_i : Integrable g volume) (hFg_i : Integrable (𝓕 g) volume) (ξ : ℝ) :
    bochnerFourier (bochnerFourierInv g) ξ = g ξ := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hsub : bochnerFourierInv g = fun y : ℝ ↦
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ) : ℝ) • 𝓕⁻ g ((2 * Real.pi)⁻¹ • y) := by
    ext y; rw [bochnerFourierInv_eq_smul_fourierInv, Module.finrank_self ℝ, Nat.cast_one]
  rw [hsub, bochnerFourier_def, Module.finrank_self ℝ, Nat.cast_one]
  have hpull : (∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) •
        (((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ) : ℝ) • 𝓕⁻ g ((2 * Real.pi)⁻¹ • y))) =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ) : ℝ) •
        ∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) • 𝓕⁻ g ((2 * Real.pi)⁻¹ • y) := by
    rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [smul_comm])
  rw [hpull, smul_smul]
  have hchg := Measure.integral_comp_smul (volume : Measure ℝ)
    (fun y : ℝ ↦ Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) • 𝓕⁻ g ((2 * Real.pi)⁻¹ • y))
    (2 * Real.pi)
  have hchg' : (∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) • 𝓕⁻ g ((2 * Real.pi)⁻¹ • y)) =
      (2 * Real.pi) •
        ∫ u : ℝ, Complex.exp (-(⟪(2 * Real.pi) • u, ξ⟫_ℝ : ℂ) * Complex.I) • 𝓕⁻ g u := by
    have hsimp : (fun u : ℝ ↦ Complex.exp (-(⟪(2 * Real.pi) • u, ξ⟫_ℝ : ℂ) * Complex.I) •
          𝓕⁻ g ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • u))) =
        fun u ↦ Complex.exp (-(⟪(2 * Real.pi) • u, ξ⟫_ℝ : ℂ) * Complex.I) • 𝓕⁻ g u := by
      ext u; rw [smul_smul, inv_mul_cancel₀ hpi_ne, one_smul]
    rw [hsimp, Module.finrank_self ℝ, pow_one, abs_of_pos (inv_pos.2 hpi_pos)] at hchg
    have hmul := congrArg ((2 * Real.pi) • ·) hchg
    rw [smul_smul, mul_inv_cancel₀ hpi_ne, one_smul] at hmul
    exact hmul.symm
  rw [hchg', smul_smul]
  have hcoeff : ((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ)) *
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ)) * (2 * Real.pi) = 1 := by
    rw [← Real.rpow_add hpi_pos]
    nth_rw 2 [← Real.rpow_one (2 * Real.pi)]
    rw [← Real.rpow_add hpi_pos]; norm_num
  rw [hcoeff, one_smul]
  have hf_eq : (∫ u : ℝ, Complex.exp (-(⟪(2 * Real.pi) • u, ξ⟫_ℝ : ℂ) * Complex.I) • 𝓕⁻ g u) =
      𝓕 (𝓕⁻ g) ξ := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only; congr 2; rw [real_inner_smul_left]; push_cast; ring
  rw [hf_eq, hg_c.fourier_fourierInv_eq hg_i hFg_i]

private lemma synthMode1_shear_sliceCoeff {G : ℝ × ℝ → ℂ}
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) (t : ℝ) (k : ℤ) (y : ℝ) :
    stripCircleCoeff (fun x ↦ (synthMode1 G t (stripShear t (x, y)) : ℂ)) k =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ((if k = 1 then synthShearInt G t y else 0) +
          (if k = -1 then starRingEnd ℂ (synthShearInt G t y) else 0)) := by
  have hfour_t : _root_.fourier 1 ((t * y : ℝ) : AddCircle (2 * Real.pi)) =
      Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) := by
    rw [_root_.fourier_coe_apply]; congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp [hpi]
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ (synthMode1 G t (stripShear t (x, y)) : ℂ)) =
      fun x ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (synthShearInt G t y * _root_.fourier 1 x +
          starRingEnd ℂ (synthShearInt G t y) * _root_.fourier (-1) x) := by
    ext x
    rw [stripShear_apply, ofReal_synthMode1_eq]
    change ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (_root_.fourier 1 (x + ((t * y : ℝ) : AddCircle (2 * Real.pi))) * synthInt G (t, y) +
          _root_.fourier (-1) (x + ((t * y : ℝ) : AddCircle (2 * Real.pi))) *
            starRingEnd ℂ (synthInt G (t, y))) = _
    have hneg_add : _root_.fourier (-1) (x + ((t * y : ℝ) : AddCircle (2 * Real.pi))) =
        _root_.fourier (-1) x * starRingEnd ℂ (Complex.exp (((t * y : ℝ) : ℂ) * Complex.I)) := by
      rw [_root_.fourier_neg, fourier_one_add, hfour_t, map_mul, ← _root_.fourier_neg]
    rw [fourier_one_add, hfour_t, hneg_add,
      mul_assoc _ (Complex.exp _) (synthInt G (t, y)), cexp_shear_mul_synthInt hsupp,
      mul_assoc _ (starRingEnd ℂ (Complex.exp _)) (starRingEnd ℂ (synthInt G (t, y))),
      ← map_mul, cexp_shear_mul_synthInt hsupp]
    ring
  rw [hfun, stripCircleCoeff_const_mul, stripCircleCoeff_mode1_linear]

/-- Sheared first-harmonic Fourier evaluation (`k = 1`):
`stripFourier (fun q ↦ (synthMode1 G t (stripShear t q) : ℂ)) 1 ξ = G (t, ξ)`. -/
theorem stripFourier_synthMode1_shear_one {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) (t ξ : ℝ) :
    stripFourier (fun q ↦ (synthMode1 G t (stripShear t q) : ℂ)) 1 ξ = G (t, ξ) := by
  have hint := integrable_synthMode1_shear hG hsupp t
  rw [stripFourier_eq_bochnerFourier_stripCircleCoeff hint 1 ξ]
  have hslice : (fun y : ℝ ↦
        stripCircleCoeff (fun x ↦ (synthMode1 G t (stripShear t (x, y)) : ℂ)) 1) =
      fun y ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * bochnerFourierInv (fun η ↦ G (t, η)) y := by
    ext y
    rw [synthMode1_shear_sliceCoeff hsupp t 1 y, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ by cases h), add_zero,
      bochnerFourierInv_def, Module.finrank_self ℝ, Nat.cast_one]
    have hcoeff : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ) : ℝ) : ℂ) = ((2 * Real.pi : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Real.sqrt_eq_rpow,
        ← Real.rpow_neg Real.two_pi_pos.le, ← Real.rpow_add Real.two_pi_pos,
        show -(1 / 2 : ℝ) + -(1 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Complex.ofReal_inv]
    have hint_eq : (∫ η : ℝ, Complex.exp ((⟪η, y⟫_ℝ : ℂ) * Complex.I) • G (t, η)) =
        synthShearInt G t y := by
      rw [synthShearInt]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [Algebra.smul_def, Complex.coe_algebraMap, hint_eq, ← mul_assoc, hcoeff]
  rw [hslice]
  have hpull : bochnerFourier
        (fun y ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * bochnerFourierInv (fun η ↦ G (t, η)) y) ξ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        bochnerFourier (bochnerFourierInv (fun η ↦ G (t, η))) ξ := by
    rw [bochnerFourier_def, bochnerFourier_def, Algebra.smul_def, Algebra.smul_def,
      Complex.coe_algebraMap]
    have heq : (∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) •
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * bochnerFourierInv (fun η ↦ G (t, η)) y)) =
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          ∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) •
            bochnerFourierInv (fun η ↦ G (t, η)) y := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp only [smul_eq_mul]; ring)
    rw [heq]; ring
  rw [hpull, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne'), one_mul]
  have hg_c : Continuous (fun η ↦ G (t, η)) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hg_i : Integrable (fun η ↦ G (t, η)) volume :=
    hg_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
        fun η hη ↦ by
          rw [Function.mem_support] at hη
          by_contra hnot; exact hη (hsupp t η (two_le_abs_of_not_Icc hnot)))
  have hFg_i : Integrable (𝓕 (fun η ↦ G (t, η))) volume := by
    obtain ⟨C, _, hC⟩ := exists_synthInt_decay_bound hG hsupp t t le_rfl
    have hF_eq : 𝓕 (fun η ↦ G (t, η)) = fun w ↦ synthShearInt G t (-2 * Real.pi * w) := by
      ext w; rw [Real.fourier_eq', synthShearInt]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
    have hF_expr : (fun w : ℝ ↦ synthShearInt G t (-2 * Real.pi * w)) =
        fun w ↦ ∫ ξ in (-3 : ℝ)..3,
          Complex.exp ((((-2 * Real.pi * w) * ξ : ℝ) : ℂ) * Complex.I) * G (t, ξ) := by
      ext w
      rw [synthShearInt, intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ ?_
      simp [hsupp t η (two_le_abs_of_not_Ioc hη)]
    have hF_c : Continuous (fun w : ℝ ↦ synthShearInt G t (-2 * Real.pi * w)) := by
      rw [hF_expr]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun w η ↦
        Complex.exp ((((-2 * Real.pi * w) * η : ℝ) : ℂ) * Complex.I) * G (t, η)) ?_
        continuous_const
      exact (((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).mul continuous_snd)).mul
        continuous_const).cexp).mul (hG.continuous.comp (continuous_const.prodMk continuous_snd))
    rw [hF_eq]
    refine ((integrable_inv_one_add_sq.comp_mul_left'
        (by positivity : (-2 * Real.pi : ℝ) ≠ 0)).const_mul C).mono'
      hF_c.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [← cexp_shear_mul_synthInt hsupp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hC t (Set.left_mem_Icc.2 le_rfl) (-2 * Real.pi * w)
  exact bochnerFourier_bochnerFourierInv_eq hg_c hg_i hFg_i ξ

/-- Sheared first-harmonic Fourier evaluation (`k = -1`):
`stripFourier (fun q ↦ (synthMode1 G t (stripShear t q) : ℂ)) (-1) ξ =`
`starRingEnd ℂ (G (t, -ξ))`. -/
theorem stripFourier_synthMode1_shear_neg_one {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) (t ξ : ℝ) :
    stripFourier (fun q ↦ (synthMode1 G t (stripShear t q) : ℂ)) (-1) ξ =
      starRingEnd ℂ (G (t, -ξ)) := by
  have hconj := stripFourier_conj (fun q ↦ (synthMode1 G t (stripShear t q) : ℂ)) 1 (-ξ)
  have hreal : (fun p : PeriodicStrip ↦
        (starRingEnd ℂ) (synthMode1 G t (stripShear t p) : ℂ)) =
      fun p ↦ (synthMode1 G t (stripShear t p) : ℂ) := by
    ext p; exact Complex.conj_ofReal _
  rw [hreal, neg_neg, stripFourier_synthMode1_shear_one hG hsupp t (-ξ)] at hconj
  exact hconj.symm

/-- Sheared first-harmonic Fourier vanishing for all modes `k ∉ {1, -1}`. -/
theorem stripFourier_synthMode1_shear_other {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) (t : ℝ) {k : ℤ} (hk1 : k ≠ 1) (hk2 : k ≠ -1)
    (ξ : ℝ) :
    stripFourier (fun q ↦ (synthMode1 G t (stripShear t q) : ℂ)) k ξ = 0 := by
  have hint := integrable_synthMode1_shear hG hsupp t
  rw [stripFourier_eq_bochnerFourier_stripCircleCoeff hint k ξ]
  have hslice : (fun y : ℝ ↦
        stripCircleCoeff (fun x ↦ (synthMode1 G t (stripShear t (x, y)) : ℂ)) k) = 0 := by
    ext y
    rw [synthMode1_shear_sliceCoeff hsupp t k y, ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk2)]
    simp
  rw [hslice, bochnerFourier_zero, mul_zero]

private lemma memLp_weight_mul_stripFourier_synthMode1_zero {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) {w : PeriodicStripFreq → ℝ}
    (hw : ∀ k : ℤ, Continuous (fun ξ : ℝ ↦ w (k, ξ))) :
    MemLp (fun q : PeriodicStripFreq ↦
      (w q : ℂ) * stripFourier (fun q' ↦ (synthMode1 G 0 q' : ℂ)) q.1 q.2)
      2 stripFreqMeasure := by
  have hf1 : Integrable (fun q ↦ (synthMode1 G 0 q : ℂ)) stripVolume :=
    integrable_of_envelope (continuous_of_isStripSmooth2 (isStripSmooth2_synthMode1 hG))
      (hasLocalVerticalEnvelope_synthMode1 hG hsupp) 0
  have hf_eq : ∀ k ξ, stripFourier (fun q ↦ (synthMode1 G 0 q : ℂ)) k ξ =
      stripFourier (fun q ↦ (synthMode1 G 0 (stripShear 0 q) : ℂ)) k ξ := by
    intro k ξ; simp_rw [stripShear_zero]
  rw [memLp_stripFreqMeasure_two_iff]
  have hmem_k : ∀ k : ℤ, MemLp (fun ξ : ℝ ↦
      (w (k, ξ) : ℂ) * stripFourier (fun q ↦ (synthMode1 G 0 q : ℂ)) k ξ) 2 volume := by
    intro k
    by_cases hk1 : k = 1
    · subst hk1
      have hc : Continuous (fun ξ : ℝ ↦
          (w (1, ξ) : ℂ) * stripFourier (fun q ↦ (synthMode1 G 0 q : ℂ)) 1 ξ) :=
        (Complex.continuous_ofReal.comp (hw 1)).mul (continuous_stripFourier_snd hf1 1)
      refine hc.memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
          fun ξ hξ ↦ ?_)
      rw [Function.mem_support] at hξ
      by_contra hnot
      rw [hf_eq, stripFourier_synthMode1_shear_one hG hsupp,
        hsupp 0 ξ (two_le_abs_of_not_Icc hnot), mul_zero] at hξ
      exact hξ rfl
    · by_cases hk2 : k = -1
      · subst hk2
        have hc : Continuous (fun ξ : ℝ ↦
            (w (-1, ξ) : ℂ) * stripFourier (fun q ↦ (synthMode1 G 0 q : ℂ)) (-1) ξ) :=
          (Complex.continuous_ofReal.comp (hw (-1))).mul (continuous_stripFourier_snd hf1 (-1))
        refine hc.memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
            fun ξ hξ ↦ ?_)
        rw [Function.mem_support] at hξ
        by_contra hnot
        have h2neg : 2 ≤ |-ξ| := by simpa [abs_neg] using two_le_abs_of_not_Icc hnot
        rw [hf_eq, stripFourier_synthMode1_shear_neg_one hG hsupp, hsupp 0 (-ξ) h2neg, map_zero,
          mul_zero] at hξ
        exact hξ rfl
      · have h0 : (fun ξ : ℝ ↦
            (w (k, ξ) : ℂ) * stripFourier (fun q ↦ (synthMode1 G 0 q : ℂ)) k ξ) = 0 := by
          ext ξ; rw [hf_eq, stripFourier_synthMode1_shear_other hG hsupp 0 hk1 hk2, mul_zero]; rfl
        rw [h0]; exact MemLp.zero
  refine ⟨hmem_k, summable_of_ne_finset_zero (s := ({1, -1} : Finset ℤ)) fun k hk ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have h0 : (fun ξ : ℝ ↦
      ‖(w (k, ξ) : ℂ) * stripFourier (fun q ↦ (synthMode1 G 0 q : ℂ)) k ξ‖ ^ 2) = 0 := by
    ext ξ; rw [hf_eq, stripFourier_synthMode1_shear_other hG hsupp 0 hk.1 hk.2]; simp
  rw [h0]; simp

/-- At `t = 0`, any `synthMode1 G 0` (`G` of class `C²` with `|ξ| ≥ 2` support cutoff) lies in
every anisotropic Sobolev space `StripAnisoSobolev r s`. -/
theorem memStripAnisoSobolev_synthMode1_zero {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) (r s : ℝ) :
    MemStripAnisoSobolev r s (fun q ↦ (synthMode1 G 0 q : ℂ)) := by
  rw [memStripAnisoSobolev_iff_of_integrable
    (integrable_of_envelope (continuous_of_isStripSmooth2 (isStripSmooth2_synthMode1 hG))
      (hasLocalVerticalEnvelope_synthMode1 hG hsupp) 0)
    (memLp_of_envelope (continuous_of_isStripSmooth2 (isStripSmooth2_synthMode1 hG))
      (hasLocalVerticalEnvelope_synthMode1 hG hsupp) 0)]
  refine memLp_weight_mul_stripFourier_synthMode1_zero hG hsupp fun k ↦ ?_
  change Continuous (fun ξ : ℝ ↦ stripBracket (k : ℝ) ^ r * Real.sqrt (1 + ξ ^ 2) ^ s)
  exact continuous_const.mul ((Real.continuous_sqrt.comp (by fun_prop)).rpow_const
    fun ξ ↦ Or.inl (Real.sqrt_pos.2 (by positivity)).ne')

/-- At `t = 0`, any `synthMode1 G 0` (`G` of class `C²` with `|ξ| ≥ 2` support cutoff) lies in
every isotropic Sobolev space `StripSobolev s`. -/
theorem memStripSobolev_synthMode1_zero {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hsupp : ∀ t ξ, 2 ≤ |ξ| → G (t, ξ) = 0) (s : ℝ) :
    MemStripSobolev s (fun q ↦ (synthMode1 G 0 q : ℂ)) := by
  rw [memStripSobolev_iff_of_integrable
    (integrable_of_envelope (continuous_of_isStripSmooth2 (isStripSmooth2_synthMode1 hG))
      (hasLocalVerticalEnvelope_synthMode1 hG hsupp) 0)
    (memLp_of_envelope (continuous_of_isStripSmooth2 (isStripSmooth2_synthMode1 hG))
      (hasLocalVerticalEnvelope_synthMode1 hG hsupp) 0)]
  refine memLp_weight_mul_stripFourier_synthMode1_zero hG hsupp fun k ↦ ?_
  change Continuous (fun ξ : ℝ ↦ Real.sqrt (1 + (k : ℝ) ^ 2 + ξ ^ 2) ^ s)
  exact (Real.continuous_sqrt.comp (by fun_prop)).rpow_const
    fun ξ ↦ Or.inl (Real.sqrt_pos.2 (by positivity)).ne'

end SynthMode1
end Papers.arxiv_2401_17102
end
