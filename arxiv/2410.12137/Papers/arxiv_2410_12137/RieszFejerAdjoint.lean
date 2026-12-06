module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.Preliminaries
public import Papers.arxiv_2410_12137.KernelProperties
public import Papers.arxiv_2410_12137.RieszFejer

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Trigonometric Beta Integral and Adjoint Schur Bound

This module formalizes the trigonometric Beta integral identity, convexity of the kernel majorant
$G(t)$ on $[0, \pi]$, the hyperbolic change of variables $r = \sin(x - t/2)/\sin(x + t/2)$, and
the adjoint Schur test bound from Section 3 (`Proof of Theorem 1.5`) of Bo-Yong
Long's paper *Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér inequalities*
(`arXiv:2410.12137`).

## Main declarations

* `Papers.arxiv_2410_12137.sin_cos_rpow_integral_eq_beta`: trigonometric Beta integral identity.
* `Papers.arxiv_2410_12137.rieszFejerAdjointIntegral_le`: adjoint Schur bound `\label{3.14}`.

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 3 (`Proof of Theorem 1.5`, equation `\label{3.14}`): `sin_cos_rpow_integral_eq_beta`,
  `rieszFejerAdjointIntegral_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped ENNReal Nat Real Topology

/-! ### Trigonometric Beta integral and convexity of $G(t)$ -/

/-- Trigonometric Beta integral identity: for $a > 0$ and $b > 0$,
$$\int_0^{\pi/2} (\sin x)^{2b - 1} (\cos x)^{2a - 1} \, dx =
  \frac{1}{2} \mathrm{Re}\, B(a, b).$$ -/
theorem sin_cos_rpow_integral_eq_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..π / 2, (Real.sin x) ^ (2 * b - 1) * (Real.cos x) ^ (2 * a - 1) =
      (1 / 2 : ℝ) * (Complex.betaIntegral (a : ℂ) (b : ℂ)).re := by
  let u : ℝ → ℝ := fun x ↦ (Real.sin x) ^ 2
  let u' : ℝ → ℝ := fun x ↦ 2 * Real.sin x * Real.cos x
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
    intro x
    have h := (Real.hasDerivAt_sin x).pow 2
    convert h using 1
    dsimp only [u']; ring
  have hu_mono : MonotoneOn u (Ioo (0 : ℝ) (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (π / 2)) (by fun_prop)
      (fun x _ ↦ (hu_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hu_deriv x).deriv]
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hcos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    dsimp only [u']; positivity
  have hu_img : u '' Ioo (0 : ℝ) (π / 2) = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hxπ2⟩, rfl⟩
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [hxπ2, Real.pi_pos])
      have hcos_pos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx0, Real.pi_pos], hxπ2⟩
      refine ⟨sq_pos_of_pos hsin_pos, ?_⟩
      have hsq : (Real.sin x) ^ 2 + (Real.cos x) ^ 2 = 1 := Real.sin_sq_add_cos_sq x
      nlinarith [sq_pos_of_pos hcos_pos]
    · rintro ⟨ht0, ht1⟩
      have hsub := intermediate_value_Ioo (a := (0 : ℝ)) (b := π / 2) (half_pos Real.pi_pos).le
        (by fun_prop : ContinuousOn u (Icc 0 (π / 2)))
      have hu0 : u 0 = 0 := by simp [u]
      have huπ2 : u (π / 2) = 1 := by simp [u]
      rw [hu0, huπ2] at hsub
      obtain ⟨x, hx, hux⟩ := hsub ⟨ht0, ht1⟩
      exact ⟨x, hx, hux⟩
  let g : ℝ → ℝ := fun t ↦ t ^ (b - 1) * (1 - t) ^ (a - 1)
  have hchg := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioo (fun x _ ↦ (hu_deriv x).hasDerivWithinAt) hu_mono g
  rw [hu_img] at hchg
  have hcongr_x : Set.EqOn (fun x : ℝ ↦ u' x • g (u x))
      (fun x : ℝ ↦ 2 * ((Real.sin x) ^ (2 * b - 1) * (Real.cos x) ^ (2 * a - 1)))
      (Ioo (0 : ℝ) (π / 2)) := by
    intro x hx
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hcos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have h1sin : 1 - (Real.sin x) ^ 2 = (Real.cos x) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    dsimp only [u', u, g, smul_eq_mul]
    rw [h1sin, ← Real.rpow_natCast (Real.sin x) 2, ← Real.rpow_mul hsin.le,
      ← Real.rpow_natCast (Real.cos x) 2, ← Real.rpow_mul hcos.le]
    have hsin_comb : Real.sin x * (Real.sin x) ^ ((2 : ℕ) * (b - 1)) =
        (Real.sin x) ^ (2 * b - 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Real.sin x)]
      rw [← Real.rpow_add hsin]; congr 1; push_cast; ring
    have hcos_comb : Real.cos x * (Real.cos x) ^ ((2 : ℕ) * (a - 1)) =
        (Real.cos x) ^ (2 * a - 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Real.cos x)]
      rw [← Real.rpow_add hcos]; congr 1; push_cast; ring
    calc 2 * Real.sin x * Real.cos x *
          ((Real.sin x) ^ ((2 : ℕ) * (b - 1)) * (Real.cos x) ^ ((2 : ℕ) * (a - 1)))
        = 2 * ((Real.sin x * (Real.sin x) ^ ((2 : ℕ) * (b - 1))) *
            (Real.cos x * (Real.cos x) ^ ((2 : ℕ) * (a - 1)))) := by ring
      _ = 2 * ((Real.sin x) ^ (2 * b - 1) * (Real.cos x) ^ (2 * a - 1)) := by
            rw [hsin_comb, hcos_comb]
  have hint_left : ∫ x in (0 : ℝ)..π / 2, (Real.sin x) ^ (2 * b - 1) * (Real.cos x) ^ (2 * a - 1) =
      ∫ x in Ioo (0 : ℝ) (π / 2), (Real.sin x) ^ (2 * b - 1) * (Real.cos x) ^ (2 * a - 1) := by
    rw [intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hint_beta : ∫ t in Ioo (0 : ℝ) 1, g t = (Complex.betaIntegral (a : ℂ) (b : ℂ)).re := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      Complex.betaIntegral_symm, Complex.betaIntegral, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm
        (Complex.betaIntegral_convergent (by simpa using hb) (by simpa using ha))]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [Complex.reCLM_apply]
    dsimp only [g]
    have h1 : (t : ℂ) ^ ((b : ℂ) - 1) = ((t ^ (b - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.1]
    have h2 : (1 - (t : ℂ)) ^ ((a : ℂ) - 1) = (((1 - t) ^ (a - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hint_left]
  have h1 : 2 * ∫ x in Ioo (0 : ℝ) (π / 2),
      (Real.sin x) ^ (2 * b - 1) * (Real.cos x) ^ (2 * a - 1) =
      (Complex.betaIntegral (a : ℂ) (b : ℂ)).re := by
    calc 2 * ∫ x in Ioo (0 : ℝ) (π / 2),
          (Real.sin x) ^ (2 * b - 1) * (Real.cos x) ^ (2 * a - 1)
        = ∫ x in Ioo (0 : ℝ) (π / 2),
            2 * ((Real.sin x) ^ (2 * b - 1) * (Real.cos x) ^ (2 * a - 1)) := by
          rw [← MeasureTheory.integral_const_mul]
      _ = ∫ x in Ioo (0 : ℝ) (π / 2), u' x • g (u x) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr_x.symm
      _ = ∫ t in Ioo (0 : ℝ) 1, g t := hchg.symm
      _ = (Complex.betaIntegral (a : ℂ) (b : ℂ)).re := hint_beta
  linarith

private lemma convexOn_sin_rpow_neg {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ (Ioo (0 : ℝ) π) (fun u : ℝ ↦ (Real.sin u) ^ (-γ)) := by
  let f : ℝ → ℝ := fun u ↦ (Real.sin u) ^ (-γ)
  let f1 : ℝ → ℝ := fun u ↦ -γ * (Real.sin u) ^ (-γ - 1) * Real.cos u
  have hf1 : ∀ u ∈ Ioo (0 : ℝ) π, HasDerivAt f (f1 u) u := by
    intro u hu
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have h : HasDerivAt (fun x : ℝ ↦ (Real.sin x) ^ (-γ))
        (Real.cos u * (-γ) * (Real.sin u) ^ (-γ - 1)) u :=
      (Real.hasDerivAt_sin u).rpow_const (Or.inl hsin.ne')
    convert h using 1
    dsimp only [f1]; ring
  have hf2 : ∀ u ∈ Ioo (0 : ℝ) π, HasDerivAt f1
      (γ * (γ + 1) * (Real.sin u) ^ (-γ - 2) * (Real.cos u) ^ 2 +
        γ * (Real.sin u) ^ (-γ - 1) * Real.sin u) u := by
    intro u hu
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hd0 : HasDerivAt (fun x : ℝ ↦ (Real.sin x) ^ (-γ - 1))
        (Real.cos u * (-γ - 1) * (Real.sin u) ^ (-γ - 1 - 1)) u :=
      (Real.hasDerivAt_sin u).rpow_const (Or.inl hsin.ne')
    have hd1 : HasDerivAt (fun x : ℝ ↦ -γ * (Real.sin x) ^ (-γ - 1))
        (-γ * (Real.cos u * (-γ - 1) * (Real.sin u) ^ (-γ - 1 - 1))) u :=
      hd0.const_mul (-γ)
    have hd2 := hd1.mul (Real.hasDerivAt_cos u)
    convert hd2 using 1
    have hexp : -γ - 1 - 1 = -γ - 2 := by ring
    rw [hexp]; ring
  refine convexOn_of_deriv2_nonneg (convex_Ioo 0 π) ?_ ?_ ?_ ?_
  · intro u hu
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    exact ((Real.continuous_sin.continuousAt.rpow_const
      (Or.inl hsin.ne'))).continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    exact (hf1 u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    have hcongr : EqOn (deriv f) f1 (Ioo (0 : ℝ) π) := fun x hx ↦ (hf1 x hx).deriv
    exact ((hf2 u hu).differentiableAt.differentiableWithinAt).congr_of_eventuallyEq
      (nhdsWithin_le_nhds (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hcongr))
      (hf1 u hu).deriv
  · intro u hu
    rw [interior_Ioo] at hu
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hcongr : EqOn (deriv f) f1 (Ioo (0 : ℝ) π) := fun x hx ↦ (hf1 x hx).deriv
    have hderiv2 : deriv^[2] f u =
        γ * (γ + 1) * (Real.sin u) ^ (-γ - 2) * (Real.cos u) ^ 2 +
          γ * (Real.sin u) ^ (-γ - 1) * Real.sin u := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply]
      rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hcongr).deriv_eq, (hf2 u hu).deriv]
    rw [hderiv2]
    positivity

private lemma G_integral_le_beta {α p t : ℝ}
    (hα0 : -1 < α) (hp : 1 < p) (hαp : 0 < α + 2 / p) (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    ∫ x in (0 : ℝ)..π / 2,
        (Real.sin x) ^ (α + 1 / p) * (Real.cos x) ^ (α + 1 / p) *
          (Real.sin (x + t / 2)) ^ (-(α + 2 / p)) ≤
      (1 / 2 : ℝ) *
        (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
          (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p_pos : 0 < 1 / p := by positivity
  have h1p_lt : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have ha_pos : 0 < (1 / 2 : ℝ) * (1 + α + 1 / p) := by linarith
  have hb_pos : 0 < (1 / 2 : ℝ) * (1 - 1 / p) := by linarith
  let w : ℝ → ℝ := fun x ↦ (Real.sin x) ^ (α + 1 / p) * (Real.cos x) ^ (α + 1 / p)
  have hw_nn : ∀ x ∈ Ioo (0 : ℝ) (π / 2), 0 ≤ w x := by
    intro x hx
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hcos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    dsimp only [w]; positivity
  have hint_0 :
      ∫ x in (0 : ℝ)..π / 2, w x * (Real.sin x) ^ (-(α + 2 / p)) =
        (1 / 2 : ℝ) *
          (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
            (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re := by
    rw [intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : EqOn (fun x : ℝ ↦ w x * (Real.sin x) ^ (-(α + 2 / p)))
        (fun x : ℝ ↦ (Real.sin x) ^ (2 * ((1 / 2 : ℝ) * (1 - 1 / p)) - 1) *
          (Real.cos x) ^ (2 * ((1 / 2 : ℝ) * (1 + α + 1 / p)) - 1))
        (Ioo (0 : ℝ) (π / 2)) := by
      intro x hx
      have hsin : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
      dsimp only [w]
      calc (Real.sin x) ^ (α + 1 / p) * (Real.cos x) ^ (α + 1 / p) *
            (Real.sin x) ^ (-(α + 2 / p))
          = ((Real.sin x) ^ (α + 1 / p) * (Real.sin x) ^ (-(α + 2 / p))) *
              (Real.cos x) ^ (α + 1 / p) := by ring
        _ = (Real.sin x) ^ (2 * ((1 / 2 : ℝ) * (1 - 1 / p)) - 1) *
              (Real.cos x) ^ (2 * ((1 / 2 : ℝ) * (1 + α + 1 / p)) - 1) := by
            rw [← Real.rpow_add hsin]
            congr 1 <;> · congr 1; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (half_pos Real.pi_pos).le]
    exact sin_cos_rpow_integral_eq_beta ha_pos hb_pos
  have hint_pi :
      ∫ x in (0 : ℝ)..π / 2, w x * (Real.sin (x + π / 2)) ^ (-(α + 2 / p)) =
        ∫ x in (0 : ℝ)..π / 2, w x * (Real.sin x) ^ (-(α + 2 / p)) := by
    have hcongr1 : EqOn (fun x : ℝ ↦ w x * (Real.sin (x + π / 2)) ^ (-(α + 2 / p)))
        (fun x : ℝ ↦ w (π / 2 - x) * (Real.sin (π / 2 - x)) ^ (-(α + 2 / p)))
        (Ioo (0 : ℝ) (π / 2)) := by
      intro x _
      dsimp only [w]
      rw [Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      ring
    rw [intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr1,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (half_pos Real.pi_pos).le]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ w y * (Real.sin y) ^ (-(α + 2 / p))) (π / 2) (a := 0) (b := π / 2)
    simpa using hsub
  have hint_i0 : IntervalIntegrable (fun x : ℝ ↦ w x * (Real.sin x) ^ (-(α + 2 / p)))
      volume 0 (π / 2) := by
    have hcongr : ∀ x ∈ Ioc (0 : ℝ) (π / 2),
        w x * (Real.sin x) ^ (-(α + 2 / p)) =
          (Real.sin x) ^ (-(1 / p)) * (Real.cos x) ^ (α + 1 / p) := by
      intro x hx
      have hsin : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
      dsimp only [w]
      calc (Real.sin x) ^ (α + 1 / p) * (Real.cos x) ^ (α + 1 / p) *
            (Real.sin x) ^ (-(α + 2 / p))
          = ((Real.sin x) ^ (α + 1 / p) * (Real.sin x) ^ (-(α + 2 / p))) *
              (Real.cos x) ^ (α + 1 / p) := by ring
        _ = (Real.sin x) ^ (-(1 / p)) * (Real.cos x) ^ (α + 1 / p) := by
            rw [← Real.rpow_add hsin]; congr 1; congr 1; ring
    have hexp_sin : -1 < -(1 / p) := by linarith
    have hexp_cos : -1 < α + 1 / p := by linarith
    have h2pi_nn : 0 ≤ 2 / π := div_nonneg zero_le_two Real.pi_pos.le
    have hint_sin :
        IntervalIntegrable (fun x : ℝ ↦ (Real.sin x) ^ (-(1 / p))) volume 0 (π / 2) := by
      have hr : IntervalIntegrable (fun x : ℝ ↦ (2 / π) ^ (-(1 / p)) * x ^ (-(1 / p)))
          volume 0 (π / 2) := (intervalIntegral.intervalIntegrable_rpow' hexp_sin).const_mul _
      refine hr.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le (half_pos Real.pi_pos).le] at hx
      have hsin : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
      dsimp only
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hsin.le _), ← Real.mul_rpow h2pi_nn hx.1.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos two_pos Real.pi_pos) hx.1)
        (Real.mul_le_sin hx.1.le hx.2) (by linarith)
    have hint_cos :
        IntervalIntegrable (fun x : ℝ ↦ (Real.cos x) ^ (α + 1 / p)) volume 0 (π / 2) := by
      rcases le_or_gt 0 (α + 1 / p) with hge | hlt
      · refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
          (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun x hx ↦ ?_)
        rw [uIoc_of_le (half_pos Real.pi_pos).le] at hx
        have hcos_nn : 0 ≤ Real.cos x :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
        dsimp only
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hcos_nn _)]
        exact Real.rpow_le_one hcos_nn (Real.cos_le_one x) hge
      · have hr0 : IntervalIntegrable
            (fun x : ℝ ↦ (2 / π) ^ (α + 1 / p) * (π / 2 - x) ^ (α + 1 / p))
            volume (π / 2) 0 := by
          simpa using
            ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π / 2) hexp_cos).const_mul
              ((2 / π) ^ (α + 1 / p))).comp_sub_left (π / 2)
        refine hr0.symm.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
        have hne_pi2 : ∀ᵐ x : ℝ, x ≠ π / 2 := compl_mem_ae_iff.mpr (measure_singleton _)
        filter_upwards [hne_pi2] with x hx_ne hx
        rw [uIoc_of_le (half_pos Real.pi_pos).le] at hx
        have hx_lt : x < π / 2 := lt_of_le_of_ne hx.2 hx_ne
        have hcos : 0 < Real.cos x :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx_lt⟩
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hcos.le _),
          ← Real.mul_rpow h2pi_nn (sub_nonneg.mpr hx.2)]
        refine Real.rpow_le_rpow_of_nonpos
          (mul_pos (div_pos two_pos Real.pi_pos) (sub_pos.mpr hx_lt)) ?_ hlt.le
        rw [← Real.sin_pi_div_two_sub]
        exact Real.mul_le_sin (sub_nonneg.mpr hx.2) (by linarith [hx.1])
    have hprod :
        IntervalIntegrable (fun x : ℝ ↦ (Real.sin x) ^ (-(1 / p)) * (Real.cos x) ^ (α + 1 / p))
          volume 0 (π / 2) := by
      have hsub_left : uIcc 0 (π / 4) ⊆ uIcc 0 (π / 2) :=
        uIcc_subset_uIcc left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩))
      have hsub_right : uIcc (π / 4) (π / 2) ⊆ uIcc 0 (π / 2) :=
        uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩))
          right_mem_uIcc
      have hsplit1 :
          IntervalIntegrable (fun x : ℝ ↦ (Real.sin x) ^ (-(1 / p)) * (Real.cos x) ^ (α + 1 / p))
            volume 0 (π / 4) := by
        refine (hint_sin.mono_set hsub_left).mul_continuousOn
          (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl ?_)
        rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 4)] at hx
        exact (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩).ne'
      have hsplit2 :
          IntervalIntegrable (fun x : ℝ ↦ (Real.sin x) ^ (-(1 / p)) * (Real.cos x) ^ (α + 1 / p))
            volume (π / 4) (π / 2) := by
        refine (hint_cos.mono_set hsub_right).continuousOn_mul
          (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl ?_)
        rw [uIcc_of_le (by linarith [Real.pi_pos] : π / 4 ≤ π / 2)] at hx
        exact (Real.sin_pos_of_pos_of_lt_pi
          (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])).ne'
      exact hsplit1.trans hsplit2
    exact ⟨hprod.1.congr_fun (fun x hx ↦ (hcongr x hx).symm) measurableSet_Ioc,
      hprod.2.congr_fun (fun x hx ↦ by
        exfalso; linarith [hx.1, hx.2, Real.pi_pos]) measurableSet_Ioc⟩
  have hint_ipi : IntervalIntegrable (fun x : ℝ ↦ w x * (Real.sin (x + π / 2)) ^ (-(α + 2 / p)))
      volume 0 (π / 2) := by
    have hsub := hint_i0.comp_sub_left (π / 2)
    have hcongr : ∀ x ∈ Ioc (0 : ℝ) (π / 2),
        w (π / 2 - x) * (Real.sin (π / 2 - x)) ^ (-(α + 2 / p)) =
          w x * (Real.sin (x + π / 2)) ^ (-(α + 2 / p)) := by
      intro x _
      dsimp only [w]
      rw [Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      ring
    have hsub' :
        IntervalIntegrable (fun x : ℝ ↦ w (π / 2 - x) * (Real.sin (π / 2 - x)) ^ (-(α + 2 / p)))
          volume 0 (π / 2) := by
      have h1 : IntervalIntegrable
          (fun x : ℝ ↦ w (π / 2 - x) * (Real.sin (π / 2 - x)) ^ (-(α + 2 / p)))
          volume (π / 2) 0 := by simpa using hsub
      exact h1.symm
    exact ⟨hsub'.1.congr_fun hcongr measurableSet_Ioc,
      hsub'.2.congr_fun (fun x hx ↦ by
        exfalso; linarith [hx.1, hx.2, Real.pi_pos]) measurableSet_Ioc⟩
  let a : ℝ := 1 - t / π
  let b : ℝ := t / π
  have ha_nn : 0 ≤ a := sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr htπ)
  have hb_nn : 0 ≤ b := div_nonneg ht0 Real.pi_pos.le
  have hab : a + b = 1 := sub_add_cancel 1 (t / π)
  have hconv := convexOn_sin_rpow_neg hαp
  have hpt : ∀ x ∈ Ioo (0 : ℝ) (π / 2),
      w x * (Real.sin (x + t / 2)) ^ (-(α + 2 / p)) ≤
        a * (w x * (Real.sin x) ^ (-(α + 2 / p))) +
          b * (w x * (Real.sin (x + π / 2)) ^ (-(α + 2 / p))) := by
    intro x hx
    have hx1 : x ∈ Ioo (0 : ℝ) π := ⟨hx.1, lt_trans hx.2 (half_lt_self Real.pi_pos)⟩
    have hx2 : x + π / 2 ∈ Ioo (0 : ℝ) π := ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
    have hcomb : a • x + b • (x + π / 2) = x + t / 2 := by
      dsimp only [a, b, smul_eq_mul]
      field_simp [Real.pi_ne_zero]; ring
    have hc := hconv.2 hx1 hx2 ha_nn hb_nn hab
    rw [hcomb] at hc
    dsimp only [smul_eq_mul] at hc
    calc w x * (Real.sin (x + t / 2)) ^ (-(α + 2 / p))
        ≤ w x * (a * (Real.sin x) ^ (-(α + 2 / p)) +
            b * (Real.sin (x + π / 2)) ^ (-(α + 2 / p))) :=
          mul_le_mul_of_nonneg_left hc (hw_nn x hx)
      _ = a * (w x * (Real.sin x) ^ (-(α + 2 / p))) +
            b * (w x * (Real.sin (x + π / 2)) ^ (-(α + 2 / p))) := by ring
  have hint_t : IntervalIntegrable (fun x : ℝ ↦ w x * (Real.sin (x + t / 2)) ^ (-(α + 2 / p)))
      volume 0 (π / 2) := by
    refine ((hint_i0.const_mul a).add (hint_ipi.const_mul b)).mono_fun'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    have hae_ne : ∀ᵐ x : ℝ, x ≠ π / 2 := compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [hae_ne] with x hx_ne hx
    rw [uIoc_of_le (half_pos Real.pi_pos).le] at hx
    have hx_ioo : x ∈ Ioo (0 : ℝ) (π / 2) := ⟨hx.1, lt_of_le_of_ne hx.2 hx_ne⟩
    have hsin_xt : 0 < Real.sin (x + t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx_ioo.1]) (by linarith [hx_ioo.2])
    have hlhs_nn : 0 ≤ w x * (Real.sin (x + t / 2)) ^ (-(α + 2 / p)) :=
      mul_nonneg (hw_nn x hx_ioo) (Real.rpow_nonneg hsin_xt.le _)
    rw [Real.norm_of_nonneg hlhs_nn]
    exact hpt x hx_ioo
  have hmono_int :
      ∫ x in (0 : ℝ)..π / 2, w x * (Real.sin (x + t / 2)) ^ (-(α + 2 / p)) ≤
        ∫ x in (0 : ℝ)..π / 2,
          (a * (w x * (Real.sin x) ^ (-(α + 2 / p))) +
            b * (w x * (Real.sin (x + π / 2)) ^ (-(α + 2 / p)))) := by
    rw [intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
      intervalIntegral.integral_of_le (half_pos Real.pi_pos).le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_mono_on (hint_t.1.mono_set Ioo_subset_Ioc_self)
      (((hint_i0.const_mul a).add (hint_ipi.const_mul b)).1.mono_set Ioo_subset_Ioc_self)
      measurableSet_Ioo hpt
  rw [intervalIntegral.integral_add (hint_i0.const_mul a) (hint_ipi.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hint_pi, hint_0] at hmono_int
  calc ∫ x in (0 : ℝ)..π / 2, w x * (Real.sin (x + t / 2)) ^ (-(α + 2 / p))
      ≤ (a + b) * ((1 / 2 : ℝ) *
          (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
            (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re) := by
          linarith [hmono_int]
    _ = (1 / 2 : ℝ) *
          (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
            (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re := by
          rw [hab, one_mul]

/-! ### Change of variables for the radial adjoint integral -/

private lemma radial_rpow_integral_eq_G {α p t : ℝ}
    (hα0 : -1 < α) (hp : 1 < p) (ht0 : 0 < t) (htπ : t < π) :
    ∫ r in (-1 : ℝ)..1,
        alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
          ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2)) =
      (2 : ℝ) ^ (α + 1 / p) * alphaNormConst α * (Real.sin t) ^ (1 / p - 1) *
        ∫ x in (0 : ℝ)..π / 2,
          (Real.sin x) ^ (α + 1 / p) * (Real.cos x) ^ (α + 1 / p) *
            (Real.sin (x + t / 2)) ^ (-(α + 2 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p_pos : 0 < 1 / p := by positivity
  have h1p_lt : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hα2_pos : 0 < (α + 2) / 2 := by linarith
  have hsint_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  let psi : ℝ → ℝ := fun x ↦ Real.sin (x - t / 2) / Real.sin (x + t / 2)
  let psi' : ℝ → ℝ := fun x ↦ Real.sin t / (Real.sin (x + t / 2)) ^ 2
  have hsin_xt_pos : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 < Real.sin (x + t / 2) := by
    intro x hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hφ_deriv : ∀ x ∈ Icc (0 : ℝ) (π / 2), HasDerivAt psi (psi' x) x := by
    intro x hx
    have hnum : HasDerivAt (fun y : ℝ ↦ Real.sin (y - t / 2)) (Real.cos (x - t / 2)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (x - t / 2)).comp x ((hasDerivAt_id x).sub_const (t / 2))
    have hden : HasDerivAt (fun y : ℝ ↦ Real.sin (y + t / 2)) (Real.cos (x + t / 2)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (x + t / 2)).comp x ((hasDerivAt_id x).add_const (t / 2))
    have hq := hnum.div hden (hsin_xt_pos x hx).ne'
    convert hq using 1
    dsimp only [psi']
    congr 1
    have hsub : Real.sin ((x + t / 2) - (x - t / 2)) = Real.sin t := by congr 1; ring
    rw [← hsub, Real.sin_sub]
    ring
  have hφ_mono : MonotoneOn psi (Ioo (0 : ℝ) (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (π / 2))
      (fun x hx ↦ (hφ_deriv x ⟨hx.1.le, hx.2.le⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioo] at hx
        exact (hφ_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hφ_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
    dsimp only [psi']; positivity
  have h1plus_phi : ∀ x : ℝ, Real.sin (x + t / 2) ≠ 0 → 1 + psi x =
      (2 * Real.sin x * Real.cos (t / 2)) / Real.sin (x + t / 2) := by
    intro x h0
    dsimp only [psi]
    rw [one_add_div h0, Real.sin_add, Real.sin_sub]
    ring
  have h1minus_phi : ∀ x : ℝ, Real.sin (x + t / 2) ≠ 0 → 1 - psi x =
      (2 * Real.cos x * Real.sin (t / 2)) / Real.sin (x + t / 2) := by
    intro x h0
    dsimp only [psi]
    rw [one_sub_div h0, Real.sin_add, Real.sin_sub]
    ring
  have hφ_img : psi '' Ioo (0 : ℝ) (π / 2) = Ioo (-1 : ℝ) 1 := by
    ext r
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hxπ2⟩, rfl⟩
      have hsinx : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [hxπ2, Real.pi_pos])
      have hcosx : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx0, Real.pi_pos], hxπ2⟩
      have hsint2 : 0 < Real.sin (t / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcost2 : 0 < Real.cos (t / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hden : 0 < Real.sin (x + t / 2) := hsin_xt_pos x ⟨hx0.le, hxπ2.le⟩
      have hp1 : 0 < 1 + psi x := by rw [h1plus_phi x hden.ne']; positivity
      have hm1 : 0 < 1 - psi x := by rw [h1minus_phi x hden.ne']; positivity
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hr_neg1, hr_1⟩
      have hcont : ContinuousOn psi (Icc (0 : ℝ) (π / 2)) :=
        fun x hx ↦ (hφ_deriv x hx).continuousAt.continuousWithinAt
      have hsub :=
        intermediate_value_Ioo (a := (0 : ℝ)) (b := π / 2) (half_pos Real.pi_pos).le hcont
      have hφ0 : psi 0 = -1 := by
        have hden0 : Real.sin (t / 2) ≠ 0 := by
          simpa using (hsin_xt_pos 0 ⟨le_rfl, (half_pos Real.pi_pos).le⟩).ne'
        dsimp only [psi]
        rw [zero_sub, zero_add, Real.sin_neg, neg_div, div_self hden0]
      have hφπ2 : psi (π / 2) = 1 := by
        have hden1 : Real.sin (π / 2 + t / 2) ≠ 0 :=
          (hsin_xt_pos (π / 2) ⟨(half_pos Real.pi_pos).le, le_rfl⟩).ne'
        dsimp only [psi]
        have h2 : π / 2 + t / 2 = π / 2 - (-t / 2) := by ring
        rw [Real.sin_pi_div_two_sub, h2, Real.sin_pi_div_two_sub, neg_div, Real.cos_neg]
        exact div_self (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
      rw [hφ0, hφπ2] at hsub
      exact hsub ⟨hr_neg1, hr_1⟩
  let g : ℝ → ℝ := fun r ↦
    alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
      ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2))
  have hchg := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioo (fun x hx ↦ (hφ_deriv x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt) hφ_mono g
  rw [hφ_img] at hchg
  have hcongr_x : EqOn (fun x : ℝ ↦ psi' x • g (psi x))
      (fun x : ℝ ↦ (2 : ℝ) ^ (α + 1 / p) * alphaNormConst α * (Real.sin t) ^ (1 / p - 1) *
        ((Real.sin x) ^ (α + 1 / p) * (Real.cos x) ^ (α + 1 / p) *
          (Real.sin (x + t / 2)) ^ (-(α + 2 / p))))
      (Ioo (0 : ℝ) (π / 2)) := by
    intro x hx
    have hsinx : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hcosx : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hden : 0 < Real.sin (x + t / 2) := hsin_xt_pos x ⟨hx.1.le, hx.2.le⟩
    have hsint_two : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      convert Real.sin_two_mul (t / 2) using 2; ring
    have h1m_phi2 : 1 - (psi x) ^ 2 =
        (2 * Real.sin x * Real.cos x * Real.sin t) / (Real.sin (x + t / 2)) ^ 2 := by
      have hfac : 1 - (psi x) ^ 2 = (1 + psi x) * (1 - psi x) := by ring
      rw [hfac, h1plus_phi x hden.ne', h1minus_phi x hden.ne', hsint_two]
      field_simp [hden.ne']
    have hquad_phi : 1 - 2 * psi x * Real.cos t + (psi x) ^ 2 =
        (Real.sin t) ^ 2 / (Real.sin (x + t / 2)) ^ 2 := by
      have hcost : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
        have h : Real.cos t = Real.cos (2 * (t / 2)) := by ring_nf
        rw [h, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      have hnum_eq : (2 * Real.cos x * Real.sin (t / 2)) ^ 2 +
          4 * (Real.sin x * Real.cos (t / 2) - Real.cos x * Real.sin (t / 2)) *
            (Real.sin x * Real.cos (t / 2) + Real.cos x * Real.sin (t / 2)) *
            (Real.sin (t / 2)) ^ 2 = (Real.sin t) ^ 2 := by
        rw [hsint_two]
        linear_combination (2 * Real.sin (t / 2) * Real.cos (t / 2)) ^ 2 *
          Real.sin_sq_add_cos_sq x -
          4 * (Real.cos x) ^ 2 * (Real.sin (t / 2)) ^ 2 * Real.sin_sq_add_cos_sq (t / 2)
      calc 1 - 2 * psi x * Real.cos t + (psi x) ^ 2
          = (1 - psi x) ^ 2 + 4 * psi x * (Real.sin (t / 2)) ^ 2 := by rw [hcost]; ring
        _ = ((2 * Real.cos x * Real.sin (t / 2)) ^ 2 +
              4 * Real.sin (x - t / 2) * Real.sin (x + t / 2) * (Real.sin (t / 2)) ^ 2) /
              (Real.sin (x + t / 2)) ^ 2 := by
            rw [h1minus_phi x hden.ne']; dsimp only [psi]; field_simp [hden.ne']
        _ = ((2 * Real.cos x * Real.sin (t / 2)) ^ 2 +
              4 * (Real.sin x * Real.cos (t / 2) - Real.cos x * Real.sin (t / 2)) *
                (Real.sin x * Real.cos (t / 2) + Real.cos x * Real.sin (t / 2)) *
                (Real.sin (t / 2)) ^ 2) / (Real.sin (x + t / 2)) ^ 2 := by
            rw [Real.sin_sub, Real.sin_add]
        _ = (Real.sin t) ^ 2 / (Real.sin (x + t / 2)) ^ 2 := by rw [hnum_eq]
    dsimp only [psi', g, smul_eq_mul]
    rw [h1m_phi2, hquad_phi,
      Real.div_rpow (by positivity) (sq_nonneg _),
      Real.div_rpow (sq_nonneg _) (sq_nonneg _),
      ← Real.rpow_natCast (Real.sin (x + t / 2)) 2,
      ← Real.rpow_mul hden.le,
      ← Real.rpow_natCast (Real.sin t) 2,
      ← Real.rpow_mul hsint_pos.le,
      Real.mul_rpow (by positivity) hsint_pos.le,
      Real.mul_rpow (by positivity) hcosx.le,
      Real.mul_rpow two_pos.le hsinx.le]
    have htwo_nat : (2 : ℕ) * ((α + 2) / 2) = α + 2 := by push_cast; ring
    rw [htwo_nat]
    have hden_ne : (Real.sin (x + t / 2)) ^ ((2 : ℕ) * (α + 1 / p)) ≠ 0 :=
      (Real.rpow_pos_of_pos hden _).ne'
    have hden_ne2 : (Real.sin (x + t / 2)) ^ (α + 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hden _).ne'
    have hsin_sq_ne : (Real.sin (x + t / 2)) ^ ((2 : ℕ) : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hden _).ne'
    have hsint_ne : (Real.sin t) ^ (α + 2) ≠ 0 := (Real.rpow_pos_of_pos hsint_pos _).ne'
    have hden_pow :
        ((Real.sin (x + t / 2)) ^ ((2 : ℕ) * (α + 1 / p)))⁻¹ *
          (Real.sin (x + t / 2)) ^ (α + 2) * ((Real.sin (x + t / 2)) ^ ((2 : ℕ) : ℝ))⁻¹ =
        (Real.sin (x + t / 2)) ^ (-(α + 2 / p)) := by
      rw [← Real.rpow_neg hden.le, ← Real.rpow_neg hden.le,
        ← Real.rpow_add hden, ← Real.rpow_add hden]
      congr 1; push_cast; ring
    have hsint_pow :
        Real.sin t * (Real.sin t) ^ (α + 1 / p) * ((Real.sin t) ^ (α + 2))⁻¹ =
        (Real.sin t) ^ (1 / p - 1) := by
      conv_lhs => lhs; lhs; rw [← Real.rpow_one (Real.sin t)]
      rw [← Real.rpow_neg hsint_pos.le, ← Real.rpow_add hsint_pos, ← Real.rpow_add hsint_pos]
      congr 1; ring
    calc Real.sin t / (Real.sin (x + t / 2)) ^ ((2 : ℕ) : ℝ) *
          (alphaNormConst α *
            ((2 : ℝ) ^ (α + 1 / p) * (Real.sin x) ^ (α + 1 / p) * (Real.cos x) ^ (α + 1 / p) *
              (Real.sin t) ^ (α + 1 / p) /
              (Real.sin (x + t / 2)) ^ ((2 : ℕ) * (α + 1 / p))) /
            ((Real.sin t) ^ (α + 2) /
              ((Real.sin (x + t / 2)) ^ ((2 : ℕ) : ℝ)) ^ ((α + 2) / 2)))
        = (2 : ℝ) ^ (α + 1 / p) * alphaNormConst α *
            (Real.sin t * (Real.sin t) ^ (α + 1 / p) * ((Real.sin t) ^ (α + 2))⁻¹) *
            ((Real.sin x) ^ (α + 1 / p) * (Real.cos x) ^ (α + 1 / p) *
              (((Real.sin (x + t / 2)) ^ ((2 : ℕ) * (α + 1 / p)))⁻¹ *
                (Real.sin (x + t / 2)) ^ (α + 2) *
                ((Real.sin (x + t / 2)) ^ ((2 : ℕ) : ℝ))⁻¹)) := by
          field_simp [hden_ne, hden_ne2, hsin_sq_ne, hsint_ne]
          have hden2 : 0 ≤ Real.sin ((x * 2 + t) / 2) := by
            have : (x * 2 + t) / 2 = x + t / 2 := by ring
            rw [this]; exact hden.le
          rw [← Real.rpow_mul hden2, htwo_nat]
      _ = (2 : ℝ) ^ (α + 1 / p) * alphaNormConst α * (Real.sin t) ^ (1 / p - 1) *
            ((Real.sin x) ^ (α + 1 / p) * (Real.cos x) ^ (α + 1 / p) *
              (Real.sin (x + t / 2)) ^ (-(α + 2 / p))) := by
          rw [hsint_pow, hden_pow]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  change ∫ r in Ioo (-1 : ℝ) 1, g r = _
  rw [hchg, MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr_x,
    MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (half_pos Real.pi_pos).le]

/-- **Adjoint Schur test inequality**: for $-1 < \alpha \le 0$, $p > 1$ with
$\alpha + 2/p > 0$, and $t \in (0, 2\pi) \setminus \{\pi\}$,
$$T^*((Th)^{p-1})(e^{it}) =
  \int_{-1}^1 K_\alpha(r e^{-it}) (P_\alpha^{\mathbb{R}}[h](r))^{p-1} \, dr
  \le 2\pi C(\alpha, p) h(e^{it})^{p-1}.$$ -/
theorem rieszFejerAdjointIntegral_le {α p t : ℝ}
    (hα0 : -1 < α) (hα1 : α ≤ 0) (hp : 1 < p) (hαp : 0 < α + 2 / p)
    (ht0 : 0 < t) (ht2pi : t < 2 * π) (ht_pi : t ≠ π) :
    ∫ r in (-1 : ℝ)..1,
        alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) *
          (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1) ≤
      (2 * π * rieszFejerAlphaConst α p) * (rieszFejerTestFn p t) ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p_pos : 0 < 1 / p := by positivity
  have h1p_lt : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hc_pos : 0 < alphaNormConst α := alphaNormConst_pos hα0
  have hbase_Ioo : ∀ {θ : ℝ}, 0 < θ → θ < π →
      ∫ r in (-1 : ℝ)..1,
          alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
            ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2)) ≤
        (2 * π * rieszFejerAlphaConst α p) * (rieszFejerTestFn p θ) ^ (p - 1) := by
    intro θ hθ0 hθπ
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hcos_pos : 0 < Real.cos (π / (2 * p)) := by
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨?_, ?_⟩
      · have : 0 < π / (2 * p) := div_pos Real.pi_pos (mul_pos two_pos hp0)
        have : 0 < π / 2 := half_pos Real.pi_pos
        linarith
      · rw [div_lt_div_iff₀ (mul_pos two_pos hp0) two_pos]
        nlinarith [Real.pi_pos]
    have hpref_nn : 0 ≤ (2 : ℝ) ^ (α + 1 / p) * alphaNormConst α * (Real.sin θ) ^ (1 / p - 1) := by
      positivity
    have hG := mul_le_mul_of_nonneg_left
      (G_integral_le_beta hα0 hp hαp hθ0.le hθπ.le) hpref_nn
    rw [← radial_rpow_integral_eq_G hα0 hp hθ0 hθπ] at hG
    have hh_low := rieszFejerTestFn_ge_of_mem_Ioo hp hθ0 hθπ
    have hh_rpow :
        ((2 : ℝ) ^ (-(1 / p)) * (Real.sin θ) ^ (-(1 / p)) * Real.cos (π / (2 * p))) ^ (p - 1) ≤
          (rieszFejerTestFn p θ) ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) hh_low (by linarith)
    rw [Real.mul_rpow (by positivity) hcos_pos.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hsinθ.le _),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hsinθ.le] at hh_rpow
    have hconst_pos : 0 ≤ 2 * π * rieszFejerAlphaConst α p := by
      rw [rieszFejerAlphaConst_def]
      have hbeta_pos : 0 <
          (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
            (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re := by
        have ha1 : 0 < (1 / 2 : ℝ) * (1 + α + 1 / p) := by linarith
        have hb1 : 0 < (1 / 2 : ℝ) * (1 - 1 / p) := by linarith
        rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha1) (by simpa using hb1),
          ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
          ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
        exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha1) (Real.Gamma_pos_of_pos hb1))
          (Real.Gamma_pos_of_pos (by linarith))
      positivity
    refine hG.trans ?_
    calc (2 : ℝ) ^ (α + 1 / p) * alphaNormConst α * (Real.sin θ) ^ (1 / p - 1) *
          ((1 / 2 : ℝ) *
            (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
              (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re)
        = (2 * π * rieszFejerAlphaConst α p) *
            ((2 : ℝ) ^ (-(1 / p) * (p - 1)) * (Real.sin θ) ^ (-(1 / p) * (p - 1)) *
              (Real.cos (π / (2 * p))) ^ (p - 1)) := by
            rw [rieszFejerAlphaConst_def]
            have h2pow : (2 : ℝ) ^ (α + 1 / p) * (1 / 2 : ℝ) =
                2 * (2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (-(1 / p) * (p - 1)) := by
              have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
              have htwo1 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              rw [hhalf, ← Real.rpow_add two_pos]
              conv_rhs => lhs; lhs; rw [htwo1]
              rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
              congr 1; field_simp [hp0.ne']; ring
            have hsin_exp : (1 / p - 1 : ℝ) = -(1 / p) * (p - 1) := by
              field_simp [hp0.ne']; ring
            have hcos_inv : (Real.cos (π / (2 * p))) ^ (-(p - 1)) *
                (Real.cos (π / (2 * p))) ^ (p - 1) = 1 := by
              rw [← Real.rpow_add hcos_pos]; simp
            have hpi_ne : π ≠ 0 := Real.pi_ne_zero
            calc (2 : ℝ) ^ (α + 1 / p) * alphaNormConst α * (Real.sin θ) ^ (1 / p - 1) *
                  ((1 / 2 : ℝ) *
                    (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
                      (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re)
                = ((2 : ℝ) ^ (α + 1 / p) * (1 / 2 : ℝ)) * alphaNormConst α *
                    (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
                      (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re *
                    (Real.sin θ) ^ (1 / p - 1) := by ring
              _ = (2 * (2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (-(1 / p) * (p - 1))) * alphaNormConst α *
                    (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
                      (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re *
                    (Real.sin θ) ^ (-(1 / p) * (p - 1)) *
                    ((Real.cos (π / (2 * p))) ^ (-(p - 1)) *
                      (Real.cos (π / (2 * p))) ^ (p - 1)) := by
                  rw [h2pow, hsin_exp, hcos_inv, mul_one]
              _ = (2 * π * ((2 : ℝ) ^ (α - 1) * alphaNormConst α / π *
                    (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + α + 1 / p) : ℝ) : ℂ)
                      (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re *
                    (Real.cos (π / (2 * p))) ^ (-(p - 1)))) *
                    ((2 : ℝ) ^ (-(1 / p) * (p - 1)) * (Real.sin θ) ^ (-(1 / p) * (p - 1)) *
                      (Real.cos (π / (2 * p))) ^ (p - 1)) := by
                  field_simp [hpi_ne]
      _ ≤ (2 * π * rieszFejerAlphaConst α p) * (rieszFejerTestFn p θ) ^ (p - 1) :=
          mul_le_mul_of_nonneg_left hh_rpow hconst_pos
  have hker_dom : ∀ {θ : ℝ}, Real.sin θ ≠ 0 →
      ∫ r in (-1 : ℝ)..1,
          alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 θ)) *
            (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1) ≤
        ∫ r in (-1 : ℝ)..1,
          alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
            ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2)) := by
    intro θ hsinθ_ne
    have hcongr_ioo : ∀ r ∈ Ioo (-1 : ℝ) 1,
        alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 θ)) *
          (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1) ≤
        alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
          ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2)) := by
      intro r hr
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hquad_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
        have h1 : (r - Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
          linear_combination Real.sin_sq_add_cos_sq θ
        have h2 : 0 < (r - Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 := by positivity
        linarith
      have hker_eq : alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 θ)) =
          alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
            ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2)) := by
        have hnorm_sq : ‖(r : ℂ) * star (circleMap 0 1 θ)‖ ^ 2 = r ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_circleMap_zero,
            abs_one, mul_one, sq_abs]
        have hden_sq : ‖1 - (r : ℂ) * star (circleMap 0 1 θ)‖ ^ 2 =
            1 - 2 * r * Real.cos θ + r ^ 2 := by
          have hre_im : 1 - (r : ℂ) * star (circleMap 0 1 θ) =
              ((1 - r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
            have hstar_cmap : star (circleMap 0 1 θ) =
                (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
              simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
                ← Complex.ofReal_cos, ← Complex.ofReal_sin, star_add, star_mul, Complex.star_def,
                Complex.conj_ofReal, Complex.conj_I]
              ring
            rw [hstar_cmap]; apply Complex.ext <;> simp
          rw [hre_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
            Complex.add_im, Complex.mul_im, zero_add]
          linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
        have hpow_den : ‖1 - (r : ℂ) * star (circleMap 0 1 θ)‖ ^ (α + 2) =
            (1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2) := by
          rw [← hden_sq, ← Real.rpow_natCast ‖1 - (r : ℂ) * star (circleMap 0 1 θ)‖ 2,
            ← Real.rpow_mul (norm_nonneg _)]
          congr 1; push_cast; ring
        rw [alphaPoissonKernel_def, hnorm_sq, hpow_den]
      have hTh := alphaPoissonIntegralReal_rieszFejerTestFn_le hα0 hα1 hp hr.1 hr.2
      have hTh_rpow :
          (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1) ≤
            (1 - r ^ 2) ^ (-(1 / p) * (p - 1)) := by
        rw [Real.rpow_mul h1r2.le]
        exact Real.rpow_le_rpow hTh.1 hTh.2 (by linarith)
      rw [hker_eq]
      have hker_nn : 0 ≤ alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
          ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2)) := by positivity
      calc alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
            ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2)) *
            (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1)
          ≤ alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
              ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2)) *
              (1 - r ^ 2) ^ (-(1 / p) * (p - 1)) :=
            mul_le_mul_of_nonneg_left hTh_rpow hker_nn
        _ = alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
              ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2)) := by
            rw [div_mul_eq_mul_div, mul_assoc (alphaNormConst α), ← Real.rpow_add h1r2]
            congr 3; field_simp [hp0.ne']; ring
    have h_ae : ∀ᵐ r : ℝ ∂volume.restrict (Ioc (-1 : ℝ) 1),
        alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 θ)) *
          (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1) ≤
        alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
          ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2)) := by
      have hne1 : ∀ᵐ r : ℝ, r ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton _)
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [hne1] with r hr_ne hr
      exact hcongr_ioo r ⟨hr.1, lt_of_le_of_ne hr.2 hr_ne⟩
    have h_ae_nn : ∀ᵐ r : ℝ ∂volume.restrict (Ioc (-1 : ℝ) 1),
        0 ≤ alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 θ)) *
          (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1) := by
      have hne1 : ∀ᵐ r : ℝ, r ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton _)
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [hne1] with r hr_ne hr
      have hr_ioo : r ∈ Ioo (-1 : ℝ) 1 := ⟨hr.1, lt_of_le_of_ne hr.2 hr_ne⟩
      have hK_nn : 0 ≤ alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 θ)) :=
        alphaPoissonKernel_nonneg hα0 (mem_unitDisk_iff.mpr (by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_circleMap_zero,
            abs_one, mul_one, abs_lt]
          exact hr_ioo))
      have hTh := alphaPoissonIntegralReal_rieszFejerTestFn_le hα0 hα1 hp hr_ioo.1 hr_ioo.2
      exact mul_nonneg hK_nn (Real.rpow_nonneg hTh.1 _)
    have hexp : -1 < α + 1 / p := by linarith
    have hr_pow : IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1 / p))
        volume (-1) 1 := by
      have hleft : IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1 / p))
          volume (-1) 0 := by
        have hr1 : IntervalIntegrable (fun r : ℝ ↦ (1 + r) ^ (α + 1 / p))
            volume (-1) 0 := by
          have h0 :=
            (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hexp).comp_sub_right
              (-1 : ℝ)
          convert h0 using 1
          · ext r; congr 1; ring
          · norm_num
          · norm_num
        rcases le_or_gt 0 (α + 1 / p) with hge | hlt
        · refine (hr1.const_mul ((2 : ℝ) ^ (α + 1 / p))).mono_fun'
            (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun r hr ↦ ?_)
          rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hr
          have h1r : 0 < 1 + r := by linarith [hr.1]
          have h2r : 0 < 1 - r := by linarith [hr.2]
          have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
          dsimp only
          rw [Real.norm_of_nonneg (Real.rpow_nonneg h1r2_nn _), hfac,
            Real.mul_rpow h2r.le h1r.le]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow h2r.le (by linarith [hr.1]) hge) (Real.rpow_nonneg h1r.le _)
        · refine hr1.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun r hr ↦ ?_)
          rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hr
          have h1r : 0 < 1 + r := by linarith [hr.1]
          have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          dsimp only
          rw [Real.norm_of_nonneg (Real.rpow_nonneg h1r2_nn _)]
          exact Real.rpow_le_rpow_of_nonpos h1r (by nlinarith [hr.1, hr.2]) hlt.le
      have hright : IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1 / p))
          volume 0 1 := by
        have hr1 : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (α + 1 / p))
            volume 0 1 := by
          have h0 :=
            (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hexp).comp_sub_left
              (1 : ℝ)
          convert h0.symm using 1 <;> norm_num
        have hne1 : ∀ᵐ r : ℝ, r ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton _)
        rcases le_or_gt 0 (α + 1 / p) with hge | hlt
        · refine (hr1.const_mul ((2 : ℝ) ^ (α + 1 / p))).mono_fun'
            (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
          filter_upwards [hne1] with r hr_ne hr
          rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
          have hr_lt : r < 1 := lt_of_le_of_ne hr.2 hr_ne
          have h1r : 0 < 1 + r := by linarith [hr.1]
          have h2r : 0 < 1 - r := by linarith
          have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr_lt]
          have hfac : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
          rw [Real.norm_of_nonneg (Real.rpow_nonneg h1r2_nn _), hfac,
            Real.mul_rpow h1r.le h2r.le]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow h1r.le (by linarith) hge) (Real.rpow_nonneg h2r.le _)
        · refine hr1.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
          filter_upwards [hne1] with r hr_ne hr
          rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hr
          have hr_lt : r < 1 := lt_of_le_of_ne hr.2 hr_ne
          have h2r : 0 < 1 - r := by linarith
          have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr_lt]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg h1r2_nn _)]
          exact Real.rpow_le_rpow_of_nonpos h2r (by nlinarith [hr.1, hr_lt]) hlt.le
      exact hleft.trans hright
    have hden_cont : Continuous (fun r : ℝ ↦
        alphaNormConst α / ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2))) := by
      refine Continuous.div continuous_const ?_ ?_
      · refine Continuous.rpow_const (by fun_prop) fun r ↦ Or.inl ?_
        have h1 : (r - Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
          linear_combination Real.sin_sq_add_cos_sq θ
        have h2 : 0 < (r - Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 := by positivity
        linarith
      · intro r
        apply ne_of_gt
        refine Real.rpow_pos_of_pos ?_ _
        have h1 : (r - Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
          linear_combination Real.sin_sq_add_cos_sq θ
        have h2 : 0 < (r - Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 := by positivity
        linarith
    have hθ_int : IntervalIntegrable (fun r : ℝ ↦
        alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
          ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2))) volume (-1) 1 := by
      have heq : (fun r : ℝ ↦
          alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
            ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2))) =
          fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1 / p) *
            (alphaNormConst α / ((1 - 2 * r * Real.cos θ + r ^ 2) ^ ((α + 2) / 2))) := by
        ext r; ring
      rw [heq]
      exact hr_pow.mul_continuousOn hden_cont.continuousOn
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hae_Th : AEStronglyMeasurable (fun r : ℝ ↦
        alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ))
        (volume.restrict (Ioc (-1 : ℝ) 1)) := by
      have hci : CircleIntegrable (rieszFejerTestFnComplex p) 0 1 :=
        ⟨by simpa [IntegrableOn] using
            Complex.reCLM.integrable_comp (circleIntegrable_rieszFejerTestFnComplex hp).1,
          by simpa [IntegrableOn] using
            Complex.reCLM.integrable_comp (circleIntegrable_rieszFejerTestFnComplex hp).2⟩
      have hcont_ioo : ContinuousOn (fun r : ℝ ↦
          alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) (Ioo (-1 : ℝ) 1) := by
        have hsmooth := (isAlphaHarmonicReal_alphaPoissonIntegral α hci).1.continuousOn
        refine hsmooth.comp Complex.continuous_ofReal.continuousOn fun r hr ↦ ?_
        exact mem_unitDisk_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact hr)
      have hae_ioo : AEStronglyMeasurable (fun r : ℝ ↦
          alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ))
          (volume.restrict (Ioo (-1 : ℝ) 1)) :=
        hcont_ioo.aestronglyMeasurable measurableSet_Ioo
      rwa [← MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hae_K : AEStronglyMeasurable (fun r : ℝ ↦
        alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 θ)))
        (volume.restrict (Ioc (-1 : ℝ) 1)) := by
      refine Measurable.aestronglyMeasurable ?_
      simp only [alphaPoissonKernel_def]
      fun_prop
    have hlhs_int : IntegrableOn (fun r : ℝ ↦
        alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 θ)) *
          (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1))
        (Ioc (-1 : ℝ) 1) volume := by
      refine hθ_int.1.mono' ?_ ?_
      · exact hae_K.mul
          ((Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).comp_aestronglyMeasurable
            hae_Th)
      · filter_upwards [h_ae, h_ae_nn] with r hle hnn
        rw [Real.norm_of_nonneg hnn]
        exact hle
    exact MeasureTheory.integral_mono_ae hlhs_int hθ_int.1 h_ae
  have hsint_ne : Real.sin t ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    have hn_pos : (0 : ℝ) < n := by
      by_contra hle; push Not at hle
      have : (n : ℝ) * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
      linarith [ht0]
    have hn_lt2 : (n : ℝ) < 2 := by
      by_contra hge; push Not at hge
      have : 2 * π ≤ (n : ℝ) * π := mul_le_mul_of_nonneg_right hge Real.pi_pos.le
      linarith [ht2pi]
    have hn1 : n = 1 := by
      have : 0 < n := Int.cast_pos.mp hn_pos
      have : n < 2 := Int.cast_lt.mp hn_lt2
      omega
    subst hn1
    simp at hn
    exact ht_pi hn.symm
  rcases lt_or_gt_of_ne ht_pi with ht_lt_pi | ht_gt_pi
  · exact (hker_dom hsint_ne).trans (hbase_Ioo ht0 ht_lt_pi)
  · let θ : ℝ := t - π
    have hθ0 : 0 < θ := sub_pos.mpr ht_gt_pi
    have hθπ : θ < π := by dsimp only [θ]; linarith
    have ht_eq : t = θ + π := (sub_add_cancel t π).symm
    have hper : rieszFejerTestFn p t = rieszFejerTestFn p θ := by
      rw [ht_eq, rieszFejerTestFn_add_pi]
    rw [hper]
    refine (hker_dom hsint_ne).trans ?_
    have hneg_sub : ∫ r in (-1 : ℝ)..1,
        alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
          ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2)) =
        ∫ s in (-1 : ℝ)..1,
          alphaNormConst α * (1 - s ^ 2) ^ (α + 1 / p) /
            ((1 - 2 * s * Real.cos θ + s ^ 2) ^ ((α + 2) / 2)) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (fun s : ℝ ↦ alphaNormConst α * (1 - s ^ 2) ^ (α + 1 / p) /
          ((1 - 2 * s * Real.cos θ + s ^ 2) ^ ((α + 2) / 2)))
      simp only [neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hcos_t : Real.cos t = -Real.cos θ := by
        rw [ht_eq, Real.cos_add_pi]
      have h1 : 1 - (-r) ^ 2 = 1 - r ^ 2 := by ring
      have h2 : 1 - 2 * (-r) * Real.cos θ + (-r) ^ 2 = 1 - 2 * r * Real.cos t + r ^ 2 := by
        rw [hcos_t]; ring
      rw [h1, h2]
    rw [hneg_sub]
    exact hbase_Ioo hθ0 hθπ

end Papers.arxiv_2410_12137
