module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.LevyFreeEnergy

import PaperLib.Probability.GenericChaining.DualSudakov
import PaperLib.Probability.LogSobolev.Hypercontractivity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Mehler
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Hypercontractive Free-Energy Interpolation for the Lévy Spin Glass

This module proves Lemma `\label{add:lem2}` (`levyCoupledFreeEnergy_sub_inf_le`) from
Chen, Kim, and Sen (`arXiv:2404.09409`, Section 5) under standard Lean axioms, bounding
$F_N(t, \lambda) - F_N(\infty, \lambda)$ via differentiation along the symmetric
Ornstein–Uhlenbeck semigroup, coordinatewise Gaussian integration by parts, Nelson's Gaussian
hypercontractivity, and smooth compactly supported $L^q(\gamma)$ approximation.

## Main declarations

- `levyCoupledFreeEnergy_sub_inf_le`

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08):
- Section 5 (`\label{sec: proof of levy model}`, `\label{add:lem2}`):
  `levyCoupledFreeEnergy_sub_inf_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_09409

open Asymptotics Finset Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Convolution ENNReal NNReal Topology

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Gaussian Hypercontractive Free-Energy Interpolation (`\label{add:lem2}`) -/

section HypercontractiveInterpolation

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hint : Integrable g ν) : Integrable (fun x ↦ g (f x)) μ :=
  (integrable_map_measure (hmp.map_eq.symm ▸ hint.aestronglyMeasurable) hmp.aemeasurable).mp
    (hmp.map_eq.symm ▸ hint)

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hmp : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hg), hmp.map_eq]

private lemma integrable_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {M : ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

private lemma integral_coord_mul_eq_integral_update_deriv_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (e : ι)
    (hdiff : ∀ x : ι → ℝ, Differentiable ℝ (fun z : ℝ ↦ F (Function.update x e z)))
    (hint_xf : Integrable (fun x : ι → ℝ ↦ x e * F x) γ[ι])
    (hint_df : Integrable (fun x : ι → ℝ ↦ deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e))
      γ[ι]) :
    ∫ x : ι → ℝ, x e * F x ∂γ[ι] =
      ∫ x : ι → ℝ, deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e) ∂γ[ι] := by
  have hmp := TauCeti.measurePreserving_update_prod_pi
    (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) e
  have hpx := integrable_comp_mp (g := fun x : ι → ℝ ↦ x e * F x) hmp hint_xf
  have hpd := integrable_comp_mp
    (g := fun x : ι → ℝ ↦ deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e)) hmp hint_df
  have hL : (∫ x : ι → ℝ, x e * F x ∂γ[ι]) =
      ∫ x : ι → ℝ, ∫ z : ℝ, z * F (Function.update x e z) ∂gaussianReal 0 1 ∂γ[ι] := by
    rw [← integral_comp_mp (g := fun x : ι → ℝ ↦ x e * F x) hmp hint_xf.aestronglyMeasurable]
    have hpx' : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * F (Function.update q.1 e q.2))
        (γ[ι].prod (gaussianReal 0 1)) := by simpa only [Function.update_self] using hpx
    simpa only [Function.update_self] using integral_prod _ hpx'
  have hR : (∫ x : ι → ℝ, deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e) ∂γ[ι]) =
      ∫ x : ι → ℝ, ∫ z : ℝ, deriv (fun z' : ℝ ↦ F (Function.update x e z')) z
        ∂gaussianReal 0 1 ∂γ[ι] := by
    rw [← integral_comp_mp
      (g := fun x : ι → ℝ ↦ deriv (fun z : ℝ ↦ F (Function.update x e z)) (x e))
      hmp hint_df.aestronglyMeasurable]
    have hpd' : Integrable (fun q : (ι → ℝ) × ℝ ↦
        deriv (fun z' ↦ F (Function.update q.1 e z')) q.2) (γ[ι].prod (gaussianReal 0 1)) := by
      simpa only [Function.update_self, Function.update_idem] using hpd
    simpa only [Function.update_self, Function.update_idem] using integral_prod _ hpd'
  rw [hL, hR]; refine integral_congr_ae ?_
  filter_upwards [hpx.prod_right_ae, hpd.prod_right_ae] with x hx1 hx2
  simp only [Function.update_self, Function.update_idem] at hx1 hx2
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun z ↦ F (Function.update x e z)) (hdiff x) hx1 hx2

private lemma memLp_abs_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hm : Measurable f)
    (hint : Integrable (fun x ↦ |f x| ^ p) μ) : MemLp (fun x ↦ |f x|) (ENNReal.ofReal p) μ :=
  (integrable_norm_rpow_iff hm.norm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp
    (by simpa [Real.norm_eq_abs, abs_abs, ENNReal.toReal_ofReal hp.le] using hint)

private lemma rpow_integral_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℝ) (p q : ℝ) : 0 ≤ (∫ x, |f x| ^ p ∂μ) ^ q :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

private lemma integral_deriv_symmPerturb_le_hypercontractive {t s b A B : ℝ}
    (ht : 0 < t) (hts : t ≤ s) (hb : 1 < b) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hA : ∀ x : ℝ, |h x| ≤ A) (hB : ∀ x : ℝ, |deriv h x| ≤ B) :
    Real.exp (-s) *
        |∫ q : ℝ × (ℝ × ℝ),
            deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.1) ()) *
              deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.2) ())
            ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))| ≤
      (Real.exp (-s) / (1 - Real.exp (-t))) *
        (∫ y : ℝ, |y| ^ (b / (b - 1)) ∂gaussianReal 0 1) ^ (2 * (b - 1) / b) *
        (∫ x : ℝ, |h x| ^ (b * (1 + Real.exp (-t))) ∂gaussianReal 0 1) ^
          (2 / (b * (1 + Real.exp (-t)))) := by
  let γ1 : Measure ℝ := gaussianReal 0 1
  let γ3 : Measure (ℝ × (ℝ × ℝ)) := γ1.prod (γ1.prod γ1)
  have hA_nn : 0 ≤ A := (abs_nonneg (h 0)).trans (hA 0)
  have hB_nn : 0 ≤ B := (abs_nonneg (deriv h 0)).trans (hB 0)
  have hb_pos : 0 < b := by linarith
  have hbm1_pos : 0 < b - 1 := by linarith
  let a : ℝ := b / (b - 1)
  have hab : Real.HolderConjugate a b := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hbm1_pos).mpr (by linarith),
      by dsimp [a]; field_simp [hb_pos.ne', hbm1_pos.ne']; ring⟩
  have ha_pos : 0 < a := hab.pos
  have hexpt_lt_one : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_t_pos : 0 < 1 - Real.exp (-t) := by linarith
  have hden_s_ge : 1 - Real.exp (-t) ≤ 1 - Real.exp (-s) := by
    linarith [Real.exp_le_exp.mpr (show -s ≤ -t by linarith)]
  have hden_s_pos : 0 < 1 - Real.exp (-s) := hden_t_pos.trans_le hden_s_ge
  let σs : ℝ := Real.sqrt (1 - Real.exp (-s))
  have hσs_sq : σs ^ 2 = 1 - Real.exp (-s) := Real.sq_sqrt hden_s_pos.le
  have hdh_meas : Measurable (deriv h) := (hh.continuous_deriv le_rfl).measurable
  have hh_m : Measurable h := hh.continuous.measurable
  let Y₁ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ Real.exp (-s / 2) * q.1 + σs * q.2.1
  let Y₂ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ Real.exp (-s / 2) * q.1 + σs * q.2.2
  rw [show (∫ q : ℝ × (ℝ × ℝ),
        deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.1) ()) *
          deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.2) ()) ∂γ3) =
      ∫ q : ℝ × (ℝ × ℝ), deriv h (Y₁ q) * deriv h (Y₂ q) ∂γ3 by
    simp only [symmPerturb_def, Y₁, Y₂, σs]]
  have hint_dh : Integrable (fun q ↦ deriv h (Y₁ q) * deriv h (Y₂ q)) γ3 :=
    integrable_bdd (by fun_prop) fun q ↦ by
      rw [abs_mul]; exact mul_le_mul (hB _) (hB _) (abs_nonneg _) hB_nn
  have hp12 : Integrable (fun p : ℝ × ℝ ↦ |p.1| * |p.2|) (γ1.prod γ1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mul_prod
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hint_ibp :
      Integrable (fun q : ℝ × (ℝ × ℝ) ↦ (q.2.1 * q.2.2) * (h (Y₁ q) * h (Y₂ q))) γ3 :=
    ((integrable_comp_mp (g := fun p : ℝ × ℝ ↦ |p.1| * |p.2|)
      (measurePreserving_snd (μ := γ1) (ν := γ1.prod γ1)) hp12).const_mul (A * A)).mono'
      (by fun_prop) (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hA _) (hA _) (abs_nonneg _) hA_nn)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring))
  have hibp_id :
      (1 - Real.exp (-s)) * (∫ q : ℝ × (ℝ × ℝ), deriv h (Y₁ q) * deriv h (Y₂ q) ∂γ3) =
        ∫ q : ℝ × (ℝ × ℝ), (q.2.1 * q.2.2) * (h (Y₁ q) * h (Y₂ q)) ∂γ3 := by
    rw [← hσs_sq, ← integral_const_mul, integral_prod _ hint_ibp,
      integral_prod _ (hint_dh.const_mul (σs ^ 2))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Y₁, Y₂]
    have hinner1 : Integrable (fun p : ℝ × ℝ ↦
        σs ^ 2 * (deriv h (Real.exp (-s / 2) * x + σs * p.1) *
          deriv h (Real.exp (-s / 2) * x + σs * p.2))) (γ1.prod γ1) :=
      integrable_bdd (by fun_prop) fun p ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hB _) (hB _) (abs_nonneg _) hB_nn) (sq_nonneg _)
    have hinner2 : Integrable (fun p : ℝ × ℝ ↦ (p.1 * p.2) *
        (h (Real.exp (-s / 2) * x + σs * p.1) * h (Real.exp (-s / 2) * x + σs * p.2)))
        (γ1.prod γ1) :=
      (hp12.const_mul (A * A)).mono' (by fun_prop) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hA _) (hA _) (abs_nonneg _) hA_nn)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring))
    rw [integral_prod _ hinner1, integral_prod _ hinner2]
    simp_rw [show ∀ y₁ y₂ : ℝ, σs ^ 2 * (deriv h (Real.exp (-s / 2) * x + σs * y₁) *
          deriv h (Real.exp (-s / 2) * x + σs * y₂)) =
        (σs * deriv h (Real.exp (-s / 2) * x + σs * y₁)) *
          (σs * deriv h (Real.exp (-s / 2) * x + σs * y₂)) by intros; ring,
      show ∀ y₁ y₂ : ℝ, (y₁ * y₂) * (h (Real.exp (-s / 2) * x + σs * y₁) *
          h (Real.exp (-s / 2) * x + σs * y₂)) =
        (y₁ * h (Real.exp (-s / 2) * x + σs * y₁)) *
          (y₂ * h (Real.exp (-s / 2) * x + σs * y₂)) by intros; ring,
      integral_const_mul, integral_mul_const, integral_const_mul]
    rw [TauCeti.Probability.integral_mul_comp_affine_gaussianReal hh hA hB
      (Real.exp (-s / 2) * x) σs]
  have hy_pow_int : Integrable (fun y : ℝ ↦ |y| ^ a) γ1 := by
    have hgauss := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      (ENNReal.ofReal a) ENNReal.ofReal_ne_top).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr ha_pos).ne' ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal ha_pos.le] using hgauss
  have hint_fa : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ |q.2.1 * q.2.2| ^ a) γ3 := by
    rw [show (fun q : ℝ × (ℝ × ℝ) ↦ |q.2.1 * q.2.2| ^ a) =
        fun q ↦ (fun p : ℝ × ℝ ↦ |p.1| ^ a * |p.2| ^ a) q.2 by
      ext q; simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]]
    exact integrable_comp_mp (g := fun p : ℝ × ℝ ↦ |p.1| ^ a * |p.2| ^ a)
      (measurePreserving_snd (μ := γ1) (ν := γ1.prod γ1)) (hy_pow_int.mul_prod hy_pow_int)
  have hint_gb : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ |h (Y₁ q) * h (Y₂ q)| ^ b) γ3 :=
    integrable_bdd (by fun_prop) fun q ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul]
      exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (hA _) (hA _) (abs_nonneg _) hA_nn) hb_pos.le
  have hholder : (∫ q : ℝ × (ℝ × ℝ), |q.2.1 * q.2.2| * |h (Y₁ q) * h (Y₂ q)| ∂γ3) ≤
      (∫ q : ℝ × (ℝ × ℝ), |q.2.1 * q.2.2| ^ a ∂γ3) ^ (1 / a) *
        (∫ q : ℝ × (ℝ × ℝ), |h (Y₁ q) * h (Y₂ q)| ^ b ∂γ3) ^ (1 / b) := by
    simpa [Real.norm_eq_abs, abs_abs] using integral_mul_le_Lp_mul_Lq_of_nonneg hab
      (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ fun _ ↦ abs_nonneg _)
      (memLp_abs_of_integrable ha_pos (by fun_prop) hint_fa)
      (memLp_abs_of_integrable hb_pos (by fun_prop) hint_gb)
  have hy_fac : (∫ q : ℝ × (ℝ × ℝ), |q.2.1 * q.2.2| ^ a ∂γ3) ^ (1 / a) =
      (∫ y : ℝ, |y| ^ (b / (b - 1)) ∂γ1) ^ (2 * (b - 1) / b) := by
    have hprod := hy_pow_int.mul_prod hy_pow_int
    rw [show (fun q : ℝ × (ℝ × ℝ) ↦ |q.2.1 * q.2.2| ^ a) =
        fun q ↦ (fun p : ℝ × ℝ ↦ |p.1| ^ a * |p.2| ^ a) q.2 by
      ext q; simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)],
      integral_comp_mp (g := fun p : ℝ × ℝ ↦ |p.1| ^ a * |p.2| ^ a)
        (measurePreserving_snd (μ := γ1) (ν := γ1.prod γ1)) hprod.aestronglyMeasurable,
      integral_prod _ hprod]
    simp_rw [integral_const_mul, integral_mul_const]
    rw [← sq, ← Real.rpow_natCast (∫ y : ℝ, |y| ^ a ∂γ1) 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), Nat.cast_ofNat,
      show (2 : ℝ) * (1 / a) = 2 * (b - 1) / b by dsimp [a]; field_simp [hb_pos.ne', hbm1_pos.ne']]
  let pt : ℝ := 1 + Real.exp (-t)
  have hpt_pos : 0 < pt := by positivity
  have hnel := ProbabilityTheory.hypercontractivity_mehler_gaussianReal_zero_one
    (p := pt) (q := 2) (t := s / 2)
    (by dsimp [pt]; linarith [Real.exp_pos (-t)])
    (by dsimp [pt]; linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])
    (by linarith : (0 : ℝ) ≤ s / 2) (by
      rw [show (pt - 1) / ((2 : ℝ) - 1) = Real.exp (-t / 2) ^ 2 by
        dsimp [pt]; rw [← Real.exp_nat_mul]; ring_nf, Real.sqrt_sq (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by linarith))
    (f := fun z : ℝ ↦ |h z| ^ b)
    (Continuous.rpow_const (continuous_abs.comp hh.continuous) fun _ ↦ Or.inr hb_pos.le)
    (integrable_bdd (by fun_prop) fun x ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_le_rpow (abs_nonneg _) (hA x) hb_pos.le) hpt_pos.le)
  have hh_fac :
      (∫ q : ℝ × (ℝ × ℝ), |h (Y₁ q) * h (Y₂ q)| ^ b ∂γ3) ^ (1 / b) ≤
        (∫ x : ℝ, |h x| ^ (b * (1 + Real.exp (-t))) ∂γ1) ^
          (2 / (b * (1 + Real.exp (-t)))) := by
    have hbdd_b : ∀ x₁ x₂ : ℝ, |(|h x₁| ^ b * |h x₂| ^ b)| ≤ A ^ b * A ^ b := fun x₁ x₂ ↦ by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hA _) hb_pos.le)
        (Real.rpow_le_rpow (abs_nonneg _) (hA _) hb_pos.le)
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hA_nn _)
    have hrew_b : (∫ q : ℝ × (ℝ × ℝ), |h (Y₁ q) * h (Y₂ q)| ^ b ∂γ3) =
        ∫ x : ℝ, |TauCeti.Probability.mehler (s / 2) (fun z : ℝ ↦ |h z| ^ b) x| ^ (2 : ℝ) ∂γ1 := by
      simp_rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      rw [integral_prod _ (integrable_bdd (by fun_prop) fun q ↦ hbdd_b _ _)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Y₁, Y₂]
      rw [integral_prod _ (integrable_bdd (by fun_prop) fun p ↦ hbdd_b _ _)]
      simp_rw [integral_const_mul, integral_mul_const]
      have hmehler_x : TauCeti.Probability.mehler (s / 2) (fun z : ℝ ↦ |h z| ^ b) x =
          ∫ y : ℝ, |h (Real.exp (-s / 2) * x + σs * y)| ^ b ∂γ1 := by
        rw [TauCeti.Probability.mehler_def,
          show -(s / 2) = -s / 2 by ring, show -2 * (s / 2) = -s by ring]
      rw [← hmehler_x, ← sq, Real.rpow_two, sq_abs]
    have hpow2 := Real.rpow_le_rpow (rpow_integral_nonneg _ _ _) hnel (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hpow2
    have hsq_nel :
        (∫ x : ℝ, |TauCeti.Probability.mehler (s / 2) (fun z : ℝ ↦ |h z| ^ b) x| ^ (2 : ℝ) ∂γ1) ≤
          (∫ x : ℝ, |(|h x| ^ b)| ^ pt ∂γ1) ^ (2 / pt) := by
      simpa [one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), div_eq_inv_mul] using hpow2
    have hpow_b := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hrew_b ▸ hsq_nel) (one_div_nonneg.mpr hb_pos.le)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      show (fun x : ℝ ↦ |(|h x| ^ b)| ^ pt) = fun x : ℝ ↦ |h x| ^ (b * (1 + Real.exp (-t))) by
        ext x; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _)],
      show (2 / pt) * (1 / b) = 2 / (b * (1 + Real.exp (-t))) by
        dsimp [pt]; field_simp [hb_pos.ne', hpt_pos.ne']] at hpow_b
    exact hpow_b
  have habs_main :
      (1 - Real.exp (-s)) * |∫ q : ℝ × (ℝ × ℝ), deriv h (Y₁ q) * deriv h (Y₂ q) ∂γ3| ≤
        (∫ y : ℝ, |y| ^ (b / (b - 1)) ∂γ1) ^ (2 * (b - 1) / b) *
          (∫ x : ℝ, |h x| ^ (b * (1 + Real.exp (-t))) ∂γ1) ^
            (2 / (b * (1 + Real.exp (-t)))) :=
    calc (1 - Real.exp (-s)) * |∫ q : ℝ × (ℝ × ℝ), deriv h (Y₁ q) * deriv h (Y₂ q) ∂γ3|
        = |∫ q : ℝ × (ℝ × ℝ), (q.2.1 * q.2.2) * (h (Y₁ q) * h (Y₂ q)) ∂γ3| := by
            rw [← abs_of_nonneg hden_s_pos.le, ← abs_mul, hibp_id]
      _ ≤ ∫ q : ℝ × (ℝ × ℝ), |q.2.1 * q.2.2| * |h (Y₁ q) * h (Y₂ q)| ∂γ3 := by
            simpa only [← abs_mul] using abs_integral_le_integral_abs
      _ ≤ _ :=
          hholder.trans (hy_fac ▸ mul_le_mul_of_nonneg_left hh_fac (rpow_integral_nonneg _ _ _))
  have hdiv : |∫ q : ℝ × (ℝ × ℝ), deriv h (Y₁ q) * deriv h (Y₂ q) ∂γ3| ≤
      (1 - Real.exp (-t))⁻¹ * ((∫ y : ℝ, |y| ^ (b / (b - 1)) ∂γ1) ^ (2 * (b - 1) / b) *
        (∫ x : ℝ, |h x| ^ (b * (1 + Real.exp (-t))) ∂γ1) ^ (2 / (b * (1 + Real.exp (-t))))) :=
    ((le_div_iff₀' hden_s_pos).mpr habs_main).trans (by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hden_t_pos hden_s_ge)
        (mul_nonneg (rpow_integral_nonneg _ _ _) (rpow_integral_nonneg _ _ _)))
  exact (mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _)).trans_eq (by rw [div_eq_mul_inv]; ring)

private abbrev Disorder3 (N : ℕ) :=
  ((Fin N × Fin N) → ℝ) × (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ))

private lemma hasDerivAt_symmPerturb_coord {ι : Type*} (x y : ι → ℝ) (e : ι) {s₀ : ℝ}
    (hs₀ : 0 < s₀) :
    HasDerivAt (fun s : ℝ ↦ symmPerturb s x y e)
      (-(1 / 2 : ℝ) * Real.exp (-s₀ / 2) * x e +
        (1 / 2 : ℝ) * Real.exp (-s₀) * (Real.sqrt (1 - Real.exp (-s₀)))⁻¹ * y e) s₀ := by
  have hden : 0 < 1 - Real.exp (-s₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2) * x e)
      (-(1 / 2 : ℝ) * Real.exp (-s₀ / 2) * x e) s₀ := by
    convert (((show HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2 : ℝ)) s₀ by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s₀).neg.mul_const ((2 : ℝ)⁻¹))).exp).mul_const
      (x e)) using 1; ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - Real.exp (-s)) * y e)
      ((1 / 2 : ℝ) * Real.exp (-s₀) * (Real.sqrt (1 - Real.exp (-s₀)))⁻¹ * y e) s₀ := by
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-s₀)) s₀ := by
      simpa using ((hasDerivAt_id s₀).neg.exp).const_sub 1
    convert (hexp.sqrt hden.ne').mul_const (y e) using 1; field_simp [(Real.sqrt_pos.mpr hden).ne']
  rw [show (fun s : ℝ ↦ symmPerturb s x y e) =
    fun s : ℝ ↦ Real.exp (-s / 2) * x e + Real.sqrt (1 - Real.exp (-s)) * y e by
    ext s; rw [symmPerturb_def]]
  exact hd1.add hd2

private lemma measurable_symmPerturb_fst {ι : Type*} (s : ℝ) :
    Measurable (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦ symmPerturb s q.1 q.2.1) :=
  measurable_pi_iff.mpr fun e ↦
    ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
      ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd) |>.const_mul _)

private lemma measurable_symmPerturb_snd {ι : Type*} (s : ℝ) :
    Measurable (fun q : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) ↦ symmPerturb s q.1 q.2.2) :=
  measurable_pi_iff.mpr fun e ↦
    ((measurable_pi_apply e).comp measurable_fst |>.const_mul _).add
      ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd) |>.const_mul _)

private lemma measurable_levyCoupledGibbsExpect (N : ℕ) (a beta lam : ℝ) {h : ℝ → ℝ}
    (hh : Measurable h) (s : ℝ) (O : (Fin N → Bool) × (Fin N → Bool) → ℝ) :
    Measurable (fun q : Disorder3 N ↦ levyCoupledGibbsExpect N a beta lam h
      (symmPerturb s q.1 q.2.1) (symmPerturb s q.1 q.2.2) O) := by
  have hm1 := measurable_symmPerturb_fst (ι := Fin N × Fin N) s
  have hm2 := measurable_symmPerturb_snd (ι := Fin N × Fin N) s
  have hw : ∀ p : (Fin N → Bool) × (Fin N → Bool), Measurable (fun q : Disorder3 N ↦
      levyCoupledWeight N a beta lam h (symmPerturb s q.1 q.2.1) (symmPerturb s q.1 q.2.2) p) :=
    fun p ↦ Real.measurable_exp.comp
      (((measurable_const.mul ((measurable_levyHamiltonian N a hh p.1).comp hm1)).add
        (measurable_const.mul ((measurable_levyHamiltonian N a hh p.2).comp hm2))).add
        measurable_const)
  simp_rw [levyCoupledGibbsExpect_def]
  exact (Measurable.inv (Finset.measurable_sum Finset.univ fun p _ ↦ hw p)).mul
    (Finset.measurable_sum Finset.univ fun p _ ↦ measurable_const.mul (hw p))

private noncomputable def levyEdgeCov (N : ℕ) (a beta s lam : ℝ) (h : ℝ → ℝ)
    (e : Fin N × Fin N) (q : Disorder3 N) : ℝ :=
  levyCoupledGibbsExpect N a beta lam h (symmPerturb s q.1 q.2.1) (symmPerturb s q.1 q.2.2)
      (fun p ↦ (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) *
        (isingSpin (p.2 e.1) * isingSpin (p.2 e.2))) -
    levyCoupledGibbsExpect N a beta lam h (symmPerturb s q.1 q.2.1) (symmPerturb s q.1 q.2.2)
      (fun p ↦ isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) *
    levyCoupledGibbsExpect N a beta lam h (symmPerturb s q.1 q.2.1) (symmPerturb s q.1 q.2.2)
      (fun p ↦ isingSpin (p.2 e.1) * isingSpin (p.2 e.2))

private lemma measurable_levyEdgeCov (N : ℕ) (a beta s lam : ℝ) {h : ℝ → ℝ}
    (hh : Measurable h) (e : Fin N × Fin N) : Measurable (levyEdgeCov N a beta s lam h e) :=
  (measurable_levyCoupledGibbsExpect N a beta lam hh s _).sub
    ((measurable_levyCoupledGibbsExpect N a beta lam hh s _).mul
      (measurable_levyCoupledGibbsExpect N a beta lam hh s _))

private lemma abs_levyEdgeCov_le_two (N : ℕ) (a beta s lam : ℝ) (h : ℝ → ℝ)
    (e : Fin N × Fin N) (q : Disorder3 N) : |levyEdgeCov N a beta s lam h e q| ≤ 2 := by
  have b1 := abs_levyCoupledGibbsExpect_le_one N a beta lam h (symmPerturb s q.1 q.2.1)
    (symmPerturb s q.1 q.2.2) (O := fun p ↦ (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) *
      (isingSpin (p.2 e.1) * isingSpin (p.2 e.2))) fun p ↦ by simp [abs_mul, abs_isingSpin]
  have b2 := abs_levyCoupledGibbsExpect_le_one N a beta lam h (symmPerturb s q.1 q.2.1)
    (symmPerturb s q.1 q.2.2) (O := fun p ↦ isingSpin (p.1 e.1) * isingSpin (p.1 e.2))
    fun p ↦ by simp [abs_mul, abs_isingSpin]
  have b3 := abs_levyCoupledGibbsExpect_le_one N a beta lam h (symmPerturb s q.1 q.2.1)
    (symmPerturb s q.1 q.2.2) (O := fun p ↦ isingSpin (p.2 e.1) * isingSpin (p.2 e.2))
    fun p ↦ by simp [abs_mul, abs_isingSpin]
  have b23 : |levyCoupledGibbsExpect N a beta lam h (symmPerturb s q.1 q.2.1)
        (symmPerturb s q.1 q.2.2) (fun p ↦ isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) *
      levyCoupledGibbsExpect N a beta lam h (symmPerturb s q.1 q.2.1)
        (symmPerturb s q.1 q.2.2) (fun p ↦ isingSpin (p.2 e.1) * isingSpin (p.2 e.2))| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul b2 b3 (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  exact (abs_sub _ _).trans (by linarith)

private noncomputable def derivLevyCoupledFreeEnergy (N : ℕ) (a beta s lam : ℝ)
    (h : ℝ → ℝ) : ℝ :=
  -beta ^ 2 * (a⁻¹) ^ 2 * (N : ℝ)⁻¹ * Real.exp (-s) * ∑ e : Fin N × Fin N,
    ∫ q : Disorder3 N, deriv h (symmPerturb s q.1 q.2.1 e) *
        deriv h (symmPerturb s q.1 q.2.2 e) * levyEdgeCov N a beta s lam h e q
      ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N]))

private lemma integrable_abs_disorder3 (N : ℕ) (e : Fin N × Fin N)
    {proj : Disorder3 N → (Fin N × Fin N) → ℝ}
    (hproj : MeasurePreserving proj
      (γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])) γ[Fin N × Fin N]) :
    Integrable (fun q : Disorder3 N ↦ |proj q e|)
      (γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])) :=
  integrable_comp_mp (g := fun z : ℝ ↦ |z|)
    ((measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) e).comp hproj)
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_mul_bdd_disorder3 {N : ℕ} {f g : Disorder3 N → ℝ} {M : ℝ}
    (hf : Integrable (fun q ↦ |f q|)
      (γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])))
    (hfm : Measurable f) (hgm : Measurable g) (hg : ∀ q, |g q| ≤ M) :
    Integrable (fun q ↦ f q * g q)
      (γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])) :=
  (hf.const_mul M).mono' (hfm.mul hgm).aestronglyMeasurable (ae_of_all _ fun q ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hg q) (abs_nonneg _)).trans_eq (mul_comm _ _))

private lemma integral_fst_mul_disorder3_eq (N : ℕ) (e : Fin N × Fin N) {G dG : Disorder3 N → ℝ}
    {M : ℝ} (hGm : Measurable G) (hdGm : Measurable dG)
    (hG_bd : ∀ q, |G q| ≤ M) (hdG_bd : ∀ q, |dG q| ≤ M)
    (hpt : ∀ x y₁ y₂, HasDerivAt (fun z : ℝ ↦ G (Function.update x e z, y₁, y₂))
      (dG (x, y₁, y₂)) (x e)) :
    (∫ q : Disorder3 N, q.1 e * G q
        ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N]))) =
      ∫ q : Disorder3 N, dG q
        ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])) := by
  let γE := γ[Fin N × Fin N]; let γ3E := γE.prod (γE.prod γE)
  have hmp : MeasurePreserving (fun q : Disorder3 N ↦ ((q.2.1, q.2.2), q.1))
      γ3E ((γE.prod γE).prod γE) := Measure.measurePreserving_swap (μ := γE) (ν := γE.prod γE)
  have hmp_inv : MeasurePreserving
      (fun p : (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)) × ((Fin N × Fin N) → ℝ) ↦
        (p.2, (p.1.1, p.1.2))) ((γE.prod γE).prod γE) γ3E :=
    Measure.measurePreserving_swap (μ := γE.prod γE) (ν := γE)
  have h1 : Integrable (fun p : (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)) ×
      ((Fin N × Fin N) → ℝ) ↦ p.2 e * G (p.2, p.1.1, p.1.2)) ((γE.prod γE).prod γE) :=
    integrable_comp_mp (g := fun q : Disorder3 N ↦ q.1 e * G q) hmp_inv
      (integrable_mul_bdd_disorder3 (integrable_abs_disorder3 N e measurePreserving_fst)
        ((measurable_pi_apply e).comp measurable_fst) hGm hG_bd)
  have h2 : Integrable (fun p : (((Fin N × Fin N) → ℝ) × ((Fin N × Fin N) → ℝ)) ×
      ((Fin N × Fin N) → ℝ) ↦ dG (p.2, p.1.1, p.1.2)) ((γE.prod γE).prod γE) :=
    integrable_bdd (hdGm.comp (measurable_snd.prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))))
      fun _ ↦ hdG_bd _
  change (∫ q, (fun p ↦ p.2 e * G (p.2, p.1.1, p.1.2)) ((q.2.1, q.2.2), q.1) ∂γ3E) =
    ∫ q, (fun p ↦ dG (p.2, p.1.1, p.1.2)) ((q.2.1, q.2.2), q.1) ∂γ3E
  rw [integral_comp_mp (g := fun p ↦ p.2 e * G (p.2, p.1.1, p.1.2)) hmp h1.aestronglyMeasurable,
    integral_comp_mp (g := fun p ↦ dG (p.2, p.1.1, p.1.2)) hmp h2.aestronglyMeasurable,
    integral_prod _ h1, integral_prod _ h2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hx_e : Integrable (fun x : (Fin N × Fin N) → ℝ ↦ |x e|) γE :=
    integrable_comp_mp (g := fun z : ℝ ↦ |z|)
      (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) e)
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hstein := integral_coord_mul_eq_integral_update_deriv_pi (fun x ↦ G (x, y.1, y.2)) e
    (fun x z ↦ by
      simpa only [Function.update_self, Function.update_idem] using
        (hpt (Function.update x e z) y.1 y.2).differentiableAt)
    ((hx_e.const_mul M).mono' ((measurable_pi_apply e).mul
      (hGm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hG_bd _) (abs_nonneg _)).trans_eq (mul_comm _ _)))
    (by
      rw [show (fun x ↦ deriv (fun z ↦ G (Function.update x e z, y.1, y.2)) (x e)) =
          fun x ↦ dG (x, y.1, y.2) from funext fun x ↦ (hpt x y.1 y.2).deriv]
      exact integrable_bdd (hdGm.comp (measurable_id.prodMk measurable_const)) fun _ ↦ hdG_bd _)
  dsimp only; rw [hstein]; exact integral_congr_ae (ae_of_all _ fun x ↦ (hpt x y.1 y.2).deriv)

private lemma integral_snd_fst_mul_disorder3_eq (N : ℕ) (e : Fin N × Fin N)
    {G dG : Disorder3 N → ℝ} {M : ℝ} (hGm : Measurable G) (hdGm : Measurable dG)
    (hG_bd : ∀ q, |G q| ≤ M) (hdG_bd : ∀ q, |dG q| ≤ M)
    (hpt : ∀ x y₁ y₂, HasDerivAt (fun z : ℝ ↦ G (x, Function.update y₁ e z, y₂))
      (dG (x, y₁, y₂)) (y₁ e)) :
    (∫ q : Disorder3 N, q.2.1 e * G q
        ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N]))) =
      ∫ q : Disorder3 N, dG q
        ∂(γ[Fin N × Fin N].prod (γ[Fin N × Fin N].prod γ[Fin N × Fin N])) := by
  let γE := γ[Fin N × Fin N]; let γ3E := γE.prod (γE.prod γE)
  let rot : Disorder3 N → Disorder3 N := fun r ↦ (r.2.1, (r.1, r.2.2))
  have hrot_meas : Measurable rot := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hrot_mp : MeasurePreserving rot γ3E γ3E := (measurePreserving_prodAssoc γE γE γE).comp
    (((Measure.measurePreserving_swap (μ := γE) (ν := γE)).prod (MeasurePreserving.id γE)).comp
      (measurePreserving_prodAssoc γE γE γE).symm)
  have h1 : Integrable (fun q : Disorder3 N ↦ q.2.1 e * G q) γ3E :=
    integrable_mul_bdd_disorder3
      (integrable_abs_disorder3 N e (measurePreserving_fst.comp measurePreserving_snd))
      ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)) hGm hG_bd
  rw [← integral_comp_mp hrot_mp h1.aestronglyMeasurable,
    ← integral_comp_mp hrot_mp (integrable_bdd hdGm hdG_bd).aestronglyMeasurable]
  exact integral_fst_mul_disorder3_eq N e (hGm.comp hrot_meas) (hdGm.comp hrot_meas)
    (fun r ↦ hG_bd (rot r)) (fun r ↦ hdG_bd (rot r)) (fun y₁ x y₂ ↦ hpt x y₁ y₂)

private lemma hasDerivAt_symmPerturb_update {ι : Type*} [DecidableEq ι] (c1 c2 : ℝ)
    (a b : ι → ℝ) (e : ι) (z0 : ℝ) (e' : ι) :
    HasDerivAt (fun z : ℝ ↦ c1 * Function.update a e z e' + c2 * b e')
      (if e' = e then c1 else 0) z0 := by
  by_cases he : e' = e
  · subst he; simp only [Function.update_self, ↓reduceIte]
    simpa using ((hasDerivAt_id z0).const_mul c1).add_const (c2 * b e')
  · simp only [Function.update_of_ne he, ite_eq_right_iff.mpr fun h' ↦ absurd h' he]
    exact hasDerivAt_const z0 _

private lemma hasDerivAt_symmPerturb_update_snd {ι : Type*} [DecidableEq ι] (c1 c2 : ℝ)
    (a b : ι → ℝ) (e : ι) (z0 : ℝ) (e' : ι) :
    HasDerivAt (fun z : ℝ ↦ c1 * a e' + c2 * Function.update b e z e')
      (if e' = e then c2 else 0) z0 := by
  by_cases he : e' = e
  · subst he; simp only [Function.update_self, ↓reduceIte]
    simpa using ((hasDerivAt_id z0).const_mul c2).const_add (c1 * a e')
  · simp only [Function.update_of_ne he, ite_eq_right_iff.mpr fun h' ↦ absurd h' he]
    exact hasDerivAt_const z0 _

private lemma hasDerivAt_levyCoupledFreeEnergy_of_contDiff_bdd (N : ℕ) (a beta lam A B : ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hA : ∀ x : ℝ, |h x| ≤ A)
    (hB1 : ∀ x : ℝ, |deriv h x| ≤ B) (hB2 : ∀ x : ℝ, |deriv (deriv h) x| ≤ B)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s : ℝ ↦ levyCoupledFreeEnergy N a beta s lam h)
      (derivLevyCoupledFreeEnergy N a beta s₀ lam h) s₀ := by
  let γE := γ[Fin N × Fin N]; let γ3E := γE.prod (γE.prod γE)
  have hh1 : Differentiable ℝ h := hh.differentiable (by decide)
  have hdh_cd : ContDiff ℝ 1 (deriv h) := by
    rw [show deriv h = fun t ↦ fderiv ℝ h t 1 from funext fun _ ↦ rfl]
    exact (hh.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hdh_diff : Differentiable ℝ (deriv h) := hdh_cd.differentiable one_ne_zero
  have hdh_m : Measurable (deriv h) := hdh_diff.continuous.measurable
  have hddh_m : Measurable (deriv (deriv h)) := (hdh_cd.continuous_deriv le_rfl).measurable
  have hh_m : Measurable h := hh.continuous.measurable
  have hB1_nn : 0 ≤ B := (abs_nonneg (deriv h 0)).trans (hB1 0)
  have hB2_nn : 0 ≤ B := (abs_nonneg (deriv (deriv h) 0)).trans (hB2 0)
  let δ : ℝ := s₀ / 2; have hδ : 0 < δ := half_pos hs₀
  let σ_lo : ℝ := Real.sqrt (1 - Real.exp (-(s₀ / 2)))
  have hσ_lo : 0 < σ_lo := Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  let edge1 (e : Fin N × Fin N) (p : (Fin N → Bool) × (Fin N → Bool)) : ℝ :=
    isingSpin (p.1 e.1) * isingSpin (p.1 e.2)
  let edge2 (e : Fin N × Fin N) (p : (Fin N → Bool) × (Fin N → Bool)) : ℝ :=
    isingSpin (p.2 e.1) * isingSpin (p.2 e.2)
  have hedge_bd : ∀ e (f : (Fin N → Bool) × (Fin N → Bool) → ℝ),
      (f = edge1 e ∨ f = edge2 e) → ∀ p, |f p| ≤ 1 := by
    rintro e f (rfl | rfl) p <;> simp [edge1, edge2, abs_mul, abs_isingSpin]
  let sp1 s (q : Disorder3 N) := symmPerturb s q.1 q.2.1
  let sp2 s (q : Disorder3 N) := symmPerturb s q.1 q.2.2
  let GE s q O := levyCoupledGibbsExpect N a beta lam h (sp1 s q) (sp2 s q) O
  let F : ℝ → Disorder3 N → ℝ :=
    fun s q ↦ Real.log (levyCoupledPartition N a beta lam h (sp1 s q) (sp2 s q))
  let cF (s w x : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.exp (-s / 2) * x +
    (1 / 2 : ℝ) * Real.exp (-s) * (Real.sqrt (1 - Real.exp (-s)))⁻¹ * w
  let F' : ℝ → Disorder3 N → ℝ := fun s q ↦ beta * a⁻¹ * ∑ e : Fin N × Fin N,
    (cF s (q.2.1 e) (q.1 e) * deriv h (sp1 s q e) * GE s q (edge1 e) +
      cF s (q.2.2 e) (q.1 e) * deriv h (sp2 s q e) * GE s q (edge2 e))
  let bound : Disorder3 N → ℝ := fun q ↦ |beta| * |a⁻¹| * ∑ e : Fin N × Fin N,
    (((1 / 2 : ℝ) * |q.1 e| + (1 / 2 : ℝ) * σ_lo⁻¹ * |q.2.1 e|) * B +
      ((1 / 2 : ℝ) * |q.1 e| + (1 / 2 : ℝ) * σ_lo⁻¹ * |q.2.2 e|) * B)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) γ3E :=
    Filter.Eventually.of_forall fun s ↦ (Real.measurable_log.comp
      (Finset.measurable_sum Finset.univ fun p _ ↦ Real.measurable_exp.comp
        (((measurable_const.mul ((measurable_levyHamiltonian N a hh_m p.1).comp
              (measurable_symmPerturb_fst s))).add
          (measurable_const.mul ((measurable_levyHamiltonian N a hh_m p.2).comp
              (measurable_symmPerturb_snd s)))).add measurable_const))).aestronglyMeasurable
  have hF_int : Integrable (F s₀) γ3E :=
    integrable_log_levyCoupledPartition_of_mp N a beta lam hh_m
      (integrable_bdd (continuous_abs.comp hh.continuous).measurable fun _ ↦ by
        rw [abs_abs]; exact hA _)
      (measurePreserving_symmPerturb_fst hs₀.le) (measurePreserving_symmPerturb_snd hs₀.le)
  have hF'_meas : AEStronglyMeasurable (F' s₀) γ3E := by
    refine ((Finset.measurable_sum Finset.univ fun e _ ↦ ?_).const_mul _).aestronglyMeasurable
    have := measurable_levyCoupledGibbsExpect N a beta lam hh_m s₀ (edge1 e)
    have := measurable_levyCoupledGibbsExpect N a beta lam hh_m s₀ (edge2 e)
    have := (measurable_pi_apply e).comp (measurable_symmPerturb_fst (ι := Fin N × Fin N) s₀)
    have := (measurable_pi_apply e).comp (measurable_symmPerturb_snd (ι := Fin N × Fin N) s₀)
    fun_prop
  have hbound_int : Integrable bound γ3E :=
    (integrable_finsetSum Finset.univ fun e _ ↦
      ((((integrable_abs_disorder3 N e measurePreserving_fst).const_mul _).add
          ((integrable_abs_disorder3 N e
            (measurePreserving_fst.comp measurePreserving_snd)).const_mul _)).mul_const B).add
        ((((integrable_abs_disorder3 N e measurePreserving_fst).const_mul _).add
          ((integrable_abs_disorder3 N e
            (measurePreserving_snd.comp measurePreserving_snd)).const_mul _)).mul_const B))
      |>.const_mul _
  have hdom : ∀ᵐ q ∂γ3E, ∀ s ∈ Metric.ball s₀ δ, ‖F' s q‖ ≤ bound q := ae_of_all _ fun q s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; dsimp [δ] at hs
    have hexp_le1 : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_s_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hσ_le : (Real.sqrt (1 - Real.exp (-s)))⁻¹ ≤ σ_lo⁻¹ := inv_anti₀ hσ_lo
      (Real.sqrt_le_sqrt (by linarith [Real.exp_le_exp.mpr (show -s ≤ -(s₀ / 2) by linarith)]))
    rw [Real.norm_eq_abs]; dsimp only [F', bound]; rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hterm : ∀ (w y : ℝ) (O : (Fin N → Bool) × (Fin N → Bool) → ℝ), (∀ p, |O p| ≤ 1) →
        |cF s w (q.1 e) * deriv h y * GE s q O| ≤
          ((1 / 2 : ℝ) * |q.1 e| + (1 / 2 : ℝ) * σ_lo⁻¹ * |w|) * B := fun w y O hO ↦ by
      have hc : |cF s w (q.1 e)| ≤ (1 / 2 : ℝ) * |q.1 e| + (1 / 2 : ℝ) * σ_lo⁻¹ * |w| := by
        dsimp only [cF]; refine (abs_add_le _ _).trans ?_
        simp only [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1
          (by positivity)) (abs_nonneg _)) (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hexp_s_le1 (by positivity)) hσ_le
          (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)) (abs_nonneg _))).trans_eq (by ring)
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hc (hB1 y) (abs_nonneg _) (by positivity))
        (abs_levyCoupledGibbsExpect_le_one N a beta lam h _ _ hO)
        (abs_nonneg _) (mul_nonneg (by positivity) hB1_nn)).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans (add_le_add
      (hterm _ _ _ (hedge_bd e _ (Or.inl rfl))) (hterm _ _ _ (hedge_bd e _ (Or.inr rfl))))
  have hF_deriv : ∀ᵐ q ∂γ3E, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · q) (F' s q) s :=
    ae_of_all _ fun q s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; dsimp [δ] at hs
      exact hasDerivAt_log_levyCoupledPartition_comp N a beta lam hh1
        (fun e ↦ hasDerivAt_symmPerturb_coord q.1 q.2.1 e (by linarith))
        (fun e ↦ hasDerivAt_symmPerturb_coord q.1 q.2.2 e (by linarith))
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hδ) hF_meas hF_int hF'_meas hdom hbound_int hF_deriv).2
  have hfe_deriv : HasDerivAt (fun s : ℝ ↦ levyCoupledFreeEnergy N a beta s lam h)
      ((N : ℝ)⁻¹ * ∫ q, F' s₀ q ∂γ3E) s₀ := by
    rw [show (fun s : ℝ ↦ levyCoupledFreeEnergy N a beta s lam h) =
      fun s : ℝ ↦ (N : ℝ)⁻¹ * ∫ q, F s q ∂γ3E by ext s; rw [levyCoupledFreeEnergy_def]]
    exact hparam.const_mul _
  suffices hstein : (N : ℝ)⁻¹ * ∫ q, F' s₀ q ∂γ3E =
      derivLevyCoupledFreeEnergy N a beta s₀ lam h by rwa [hstein] at hfe_deriv
  let σ₀ : ℝ := Real.sqrt (1 - Real.exp (-s₀))
  have hden₀ : 0 < 1 - Real.exp (-s₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr hden₀
  let G1 (e : Fin N × Fin N) (q : Disorder3 N) : ℝ := deriv h (sp1 s₀ q e) * GE s₀ q (edge1 e)
  let G2 (e : Fin N × Fin N) (q : Disorder3 N) : ℝ := deriv h (sp2 s₀ q e) * GE s₀ q (edge2 e)
  let Cov (e : Fin N × Fin N) (q : Disorder3 N) : ℝ :=
    deriv h (sp1 s₀ q e) * deriv h (sp2 s₀ q e) * levyEdgeCov N a beta s₀ lam h e q
  have hG_bd : ∀ e f, (f = G1 e ∨ f = G2 e) → ∀ q, |f q| ≤ B := by
    rintro e f (rfl | rfl) q <;>
    · rw [abs_mul]; exact (mul_le_mul (hB1 _) (abs_levyCoupledGibbsExpect_le_one N a beta lam h _ _
        (hedge_bd e _ (by first | exact Or.inl rfl | exact Or.inr rfl)))
        (abs_nonneg _) hB1_nn).trans_eq (mul_one _)
  have hCov_bd : ∀ e q, |Cov e q| ≤ B * B * 2 := fun e q ↦ by
    dsimp only [Cov]; rw [abs_mul]
    exact mul_le_mul (by rw [abs_mul]; exact mul_le_mul (hB1 _) (hB1 _) (abs_nonneg _) hB1_nn)
      (abs_levyEdgeCov_le_two N a beta s₀ lam h e q) (abs_nonneg _) (mul_nonneg hB1_nn hB1_nn)
  have hG1_m : ∀ e, Measurable (G1 e) := fun e ↦
    (hdh_m.comp ((measurable_pi_apply e).comp (measurable_symmPerturb_fst s₀))).mul
      (measurable_levyCoupledGibbsExpect N a beta lam hh_m s₀ _)
  have hG2_m : ∀ e, Measurable (G2 e) := fun e ↦
    (hdh_m.comp ((measurable_pi_apply e).comp (measurable_symmPerturb_snd s₀))).mul
      (measurable_levyCoupledGibbsExpect N a beta lam hh_m s₀ _)
  have hCov_m : ∀ e, Measurable (Cov e) := fun e ↦
    ((hdh_m.comp ((measurable_pi_apply e).comp (measurable_symmPerturb_fst s₀))).mul
      (hdh_m.comp ((measurable_pi_apply e).comp (measurable_symmPerturb_snd s₀)))).mul
      (measurable_levyEdgeCov N a beta s₀ lam hh_m e)
  have hc_int_aux : ∀ (e : Fin N × Fin N) (w G : Disorder3 N → ℝ),
      Integrable (fun q ↦ |w q|) γ3E → Measurable w → Measurable G → (∀ q, |G q| ≤ B) →
      Integrable (fun q : Disorder3 N ↦ cF s₀ (w q) (q.1 e) * G q) γ3E :=
    fun e w G hw_int hw_m hG_m hG_b ↦ integrable_mul_bdd_disorder3
      ((((integrable_abs_disorder3 N e measurePreserving_fst).const_mul
          ((1 / 2 : ℝ) * Real.exp (-s₀ / 2))).add
        (hw_int.const_mul ((1 / 2 : ℝ) * Real.exp (-s₀) * σ₀⁻¹))).mono'
        ((((measurable_pi_apply e).comp measurable_fst).const_mul _).add
          (hw_m.const_mul _)).norm.aestronglyMeasurable (ae_of_all _ fun q ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_add_le _ _).trans_eq (by
            simp only [Pi.add_apply, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
              abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hσ₀_pos), σ₀])))
      ((((measurable_pi_apply e).comp measurable_fst).const_mul _).add (hw_m.const_mul _))
      hG_m hG_b
  have hc1_int : ∀ e, Integrable (fun q : Disorder3 N ↦ cF s₀ (q.2.1 e) (q.1 e) * G1 e q) γ3E :=
    fun e ↦ hc_int_aux e (fun q ↦ q.2.1 e) (G1 e)
      (integrable_abs_disorder3 N e (measurePreserving_fst.comp measurePreserving_snd))
      ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd))
      (hG1_m e) (hG_bd e _ (Or.inl rfl))
  have hc2_int : ∀ e, Integrable (fun q : Disorder3 N ↦ cF s₀ (q.2.2 e) (q.1 e) * G2 e q) γ3E :=
    fun e ↦ hc_int_aux e (fun q ↦ q.2.2 e) (G2 e)
      (integrable_abs_disorder3 N e (measurePreserving_snd.comp measurePreserving_snd))
      ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd))
      (hG2_m e) (hG_bd e _ (Or.inr rfl))
  have hstein_edge : ∀ e : Fin N × Fin N,
      (∫ q, cF s₀ (q.2.1 e) (q.1 e) * G1 e q ∂γ3E) +
        (∫ q, cF s₀ (q.2.2 e) (q.1 e) * G2 e q ∂γ3E) =
      -beta * a⁻¹ * Real.exp (-s₀) * ∫ q, Cov e q ∂γ3E := fun e ↦ by
    have hO1_sq :
        (fun p : (Fin N → Bool) × (Fin N → Bool) ↦ edge1 e p * edge1 e p) = fun _ ↦ 1 := by
      ext p; dsimp only [edge1]
      rw [show (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) *
          (isingSpin (p.1 e.1) * isingSpin (p.1 e.2)) =
        isingSpin (p.1 e.1) ^ 2 * isingSpin (p.1 e.2) ^ 2 by ring,
        isingSpin_sq, isingSpin_sq, mul_one]
    have hge_one : ∀ J₁ J₂ : (Fin N × Fin N) → ℝ,
        levyCoupledGibbsExpect N a beta lam h J₁ J₂ (fun _ ↦ 1) = 1 := fun J₁ J₂ ↦ by
      rw [levyCoupledGibbsExpect_def]; simp_rw [one_mul]
      rw [← levyCoupledPartition_def,
        inv_mul_cancel₀ (levyCoupledPartition_pos N a beta lam h J₁ J₂).ne']
    let Diag : Disorder3 N → ℝ := fun q ↦ deriv (deriv h) (sp1 s₀ q e) * GE s₀ q (edge1 e) +
      beta * a⁻¹ * deriv h (sp1 s₀ q e) ^ 2 * (1 - GE s₀ q (edge1 e) ^ 2)
    let MDiag : ℝ := B + |beta| * |a⁻¹| * (B * B) * 2
    have hDiag_bd : ∀ q, |Diag q| ≤ MDiag := fun q ↦ by
      have hO1_le1 := abs_levyCoupledGibbsExpect_le_one N a beta lam h (sp1 s₀ q) (sp2 s₀ q)
        (hedge_bd e _ (Or.inl rfl))
      have h1m_le2 : |1 - GE s₀ q (edge1 e) ^ 2| ≤ 2 := (abs_sub _ _).trans (by
        have := pow_le_one₀ (abs_nonneg _) hO1_le1 (n := 2); rw [abs_one, abs_pow]; linarith)
      have hterm1 : |deriv (deriv h) (sp1 s₀ q e) * GE s₀ q (edge1 e)| ≤ B := by
        rw [abs_mul]
        exact (mul_le_mul (hB2 _) hO1_le1 (abs_nonneg _) hB2_nn).trans_eq (mul_one _)
      have hterm2 : |beta * a⁻¹ * deriv h (sp1 s₀ q e) ^ 2 * (1 - GE s₀ q (edge1 e) ^ 2)| ≤
          |beta| * |a⁻¹| * (B * B) * 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, sq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul (hB1 _) (hB1 _) (abs_nonneg _) hB1_nn)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
          h1m_le2 (abs_nonneg _)
          (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hB1_nn hB1_nn))
      dsimp only [MDiag]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hDiag_m : Measurable Diag :=
      ((hddh_m.comp ((measurable_pi_apply e).comp (measurable_symmPerturb_fst s₀))).mul
        (measurable_levyCoupledGibbsExpect N a beta lam hh_m s₀ _)).add
        ((measurable_const.mul ((hdh_m.comp
          ((measurable_pi_apply e).comp (measurable_symmPerturb_fst s₀))).pow_const 2)).mul
          (measurable_const.sub ((measurable_levyCoupledGibbsExpect N a beta lam hh_m s₀
            _).pow_const 2)))
    have hdx_pt : ∀ x y₁ y₂ : (Fin N × Fin N) → ℝ,
        HasDerivAt (fun z : ℝ ↦ G1 e (Function.update x e z, y₁, y₂))
          (Real.exp (-s₀ / 2) * Diag (x, y₁, y₂) +
            beta * a⁻¹ * Real.exp (-s₀ / 2) * Cov e (x, y₁, y₂)) (x e) := fun x y₁ y₂ ↦ by
      have hupd : ∀ w : (Fin N × Fin N) → ℝ, ∀ e' : Fin N × Fin N,
          HasDerivAt (fun z : ℝ ↦ symmPerturb s₀ (Function.update x e z) w e')
            (if e' = e then Real.exp (-s₀ / 2) else 0) (x e) := fun w e' ↦ by
        simpa only [symmPerturb_def] using
          hasDerivAt_symmPerturb_update (Real.exp (-s₀ / 2)) σ₀ x w e (x e) e'
      have hd_dh := (hdh_diff (symmPerturb s₀ (Function.update x e (x e)) y₁ e)).hasDerivAt.comp
        (x e) (hupd y₁ e)
      have hd_ge := hasDerivAt_levyCoupledGibbsExpect_comp N a beta lam hh1
        (hupd y₁) (hupd y₂) (edge1 e)
      simp only [Function.update_eq_self, ↓reduceIte, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ] at hd_dh hd_ge
      convert hd_dh.mul hd_ge using 1
      · ext z; dsimp [G1, sp1, sp2, GE]
      · rw [show (fun p ↦ edge1 e p * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2))) = fun _ ↦ 1
          from hO1_sq, hge_one]
        dsimp only [Diag, Cov, levyEdgeCov, edge1, edge2, sp1, sp2, GE]
        simp only [Function.comp_apply, Function.update_eq_self]; ring
    have hdy1_pt : ∀ x y₁ y₂ : (Fin N × Fin N) → ℝ,
        HasDerivAt (fun z : ℝ ↦ G1 e (x, Function.update y₁ e z, y₂))
          (σ₀ * Diag (x, y₁, y₂)) (y₁ e) := fun x y₁ y₂ ↦ by
      have hupd1 : ∀ e' : Fin N × Fin N,
          HasDerivAt (fun z : ℝ ↦ symmPerturb s₀ x (Function.update y₁ e z) e')
            (if e' = e then σ₀ else 0) (y₁ e) := fun e' ↦ by
        simpa only [symmPerturb_def] using
          hasDerivAt_symmPerturb_update_snd (Real.exp (-s₀ / 2)) σ₀ x y₁ e (y₁ e) e'
      have hd_dh := (hdh_diff (symmPerturb s₀ x (Function.update y₁ e (y₁ e)) e)).hasDerivAt.comp
        (y₁ e) (hupd1 e)
      have hd_ge := hasDerivAt_levyCoupledGibbsExpect_comp N a beta lam hh1
        (J₂ := fun _ ↦ symmPerturb s₀ x y₂) hupd1
        (fun e' ↦ hasDerivAt_const (y₁ e) (symmPerturb s₀ x y₂ e')) (edge1 e)
      simp only [Function.update_eq_self, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, add_zero] at hd_dh hd_ge
      convert hd_dh.mul hd_ge using 1
      · ext z; dsimp [G1, sp1, sp2, GE]
      · rw [show (fun p ↦ edge1 e p * (isingSpin (p.1 e.1) * isingSpin (p.1 e.2))) = fun _ ↦ 1
          from hO1_sq, hge_one]
        dsimp only [Diag, edge1, sp1, sp2, GE]
        simp only [Function.comp_apply, Function.update_eq_self]; ring
    have hDiag_int : Integrable Diag γ3E := integrable_bdd hDiag_m hDiag_bd
    have hCov_int : Integrable (Cov e) γ3E := integrable_bdd (hCov_m e) (hCov_bd e)
    have hstein_x : (∫ q, q.1 e * G1 e q ∂γ3E) =
        Real.exp (-s₀ / 2) * (∫ q, Diag q ∂γ3E) +
          beta * a⁻¹ * Real.exp (-s₀ / 2) * (∫ q, Cov e q ∂γ3E) := by
      let Mx := max B (Real.exp (-s₀ / 2) * MDiag +
        |beta| * |a⁻¹| * Real.exp (-s₀ / 2) * (B * B * 2))
      have hx := integral_fst_mul_disorder3_eq N e (M := Mx) (hG1_m e)
        ((hDiag_m.const_mul _).add ((hCov_m e).const_mul _))
        (fun q ↦ (hG_bd e _ (Or.inl rfl) q).trans (le_max_left _ _))
        (fun q ↦ ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left (hDiag_bd q) (Real.exp_nonneg _))
          (by rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left (hCov_bd e q)
                (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_nonneg _))))).trans
          (le_max_right _ _)) hdx_pt
      rw [hx]; change (∫ q, Real.exp (-s₀ / 2) * Diag q +
        beta * a⁻¹ * Real.exp (-s₀ / 2) * Cov e q ∂γ3E) = _
      rw [integral_add (hDiag_int.const_mul _) (hCov_int.const_mul _),
        integral_const_mul, integral_const_mul]
    have hstein_y1 : (∫ q, q.2.1 e * G1 e q ∂γ3E) = σ₀ * (∫ q, Diag q ∂γ3E) := by
      have hy1 := integral_snd_fst_mul_disorder3_eq N e (M := max B (σ₀ * MDiag)) (hG1_m e)
        (hDiag_m.const_mul _) (fun q ↦ (hG_bd e _ (Or.inl rfl) q).trans (le_max_left _ _))
        (fun q ↦ ((by rw [abs_mul, abs_of_pos hσ₀_pos]
                      exact mul_le_mul_of_nonneg_left (hDiag_bd q) hσ₀_pos.le) :
          |σ₀ * Diag q| ≤ σ₀ * MDiag).trans (le_max_right _ _)) hdy1_pt
      rw [hy1]; change (∫ q, σ₀ * Diag q ∂γ3E) = _; rw [integral_const_mul]
    have hswap_G2 : (∫ q, cF s₀ (q.2.2 e) (q.1 e) * G2 e q ∂γ3E) =
        ∫ q, cF s₀ (q.2.1 e) (q.1 e) * G1 e q ∂γ3E := by
      have hmp_sw : MeasurePreserving (fun q : Disorder3 N ↦ (q.1, (q.2.2, q.2.1))) γ3E γ3E :=
        (MeasurePreserving.id γE).prod (Measure.measurePreserving_swap (μ := γE) (ν := γE))
      have hG2_eq : ∀ q : Disorder3 N, G2 e q = G1 e (q.1, (q.2.2, q.2.1)) := fun q ↦ by
        dsimp only [G1, G2, sp1, sp2, GE]; simp_rw [levyCoupledGibbsExpect_def]
        have hsw_sum : ∀ f : (Fin N → Bool) × (Fin N → Bool) → ℝ,
            (∑ p, f p.swap * levyCoupledWeight N a beta lam h
              (symmPerturb s₀ q.1 q.2.1) (symmPerturb s₀ q.1 q.2.2) p) =
            ∑ p, f p * levyCoupledWeight N a beta lam h
              (symmPerturb s₀ q.1 q.2.2) (symmPerturb s₀ q.1 q.2.1) p := fun f ↦
          (Equiv.sum_comp (Equiv.prodComm _ _) _).symm.trans (Finset.sum_congr rfl fun p _ ↦ by
            simp only [Equiv.prodComm_apply, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap,
              levyCoupledWeight_def, spinOverlap_comm]; ring_nf)
        have hZ_sw := hsw_sum (fun _ ↦ 1); simp only [one_mul, ← levyCoupledPartition_def] at hZ_sw
        have hN_sw := hsw_sum (edge1 e); simp only [edge1, Prod.fst_swap] at hN_sw
        rw [hZ_sw, hN_sw]
      rw [show (fun q : Disorder3 N ↦ cF s₀ (q.2.2 e) (q.1 e) * G2 e q) =
          fun q ↦ (fun r : Disorder3 N ↦ cF s₀ (r.2.1 e) (r.1 e) * G1 e r)
            (q.1, (q.2.2, q.2.1)) by ext q; rw [hG2_eq q]]
      exact integral_comp_mp hmp_sw (hc1_int e).aestronglyMeasurable
    have hxG1_int := integrable_mul_bdd_disorder3
      (integrable_abs_disorder3 N e measurePreserving_fst)
      ((measurable_pi_apply e).comp measurable_fst) (hG1_m e) (hG_bd e _ (Or.inl rfl))
    have hy1G1_int : Integrable (fun q : Disorder3 N ↦ q.2.1 e * G1 e q) γ3E :=
      integrable_mul_bdd_disorder3
        (integrable_abs_disorder3 N e (measurePreserving_fst.comp measurePreserving_snd))
        ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd))
        (hG1_m e) (hG_bd e _ (Or.inl rfl))
    rw [hswap_G2, ← two_mul, show (fun q : Disorder3 N ↦ cF s₀ (q.2.1 e) (q.1 e) * G1 e q) =
        fun q ↦ (-(1 / 2 : ℝ) * Real.exp (-s₀ / 2)) * (q.1 e * G1 e q) +
          ((1 / 2 : ℝ) * Real.exp (-s₀) * σ₀⁻¹) * (q.2.1 e * G1 e q) by
        ext q; dsimp only [cF, σ₀]; ring,
      integral_add (hxG1_int.const_mul _) (hy1G1_int.const_mul _),
      integral_const_mul, integral_const_mul, hstein_x, hstein_y1]
    have hexp_sq : Real.exp (-s₀ / 2) * Real.exp (-s₀ / 2) = Real.exp (-s₀) := by
      rw [← Real.exp_add]; ring_nf
    calc 2 * ((-(1 / 2 : ℝ) * Real.exp (-s₀ / 2)) *
            (Real.exp (-s₀ / 2) * (∫ q, Diag q ∂γ3E) +
              beta * a⁻¹ * Real.exp (-s₀ / 2) * (∫ q, Cov e q ∂γ3E)) +
          ((1 / 2 : ℝ) * Real.exp (-s₀) * σ₀⁻¹) * (σ₀ * (∫ q, Diag q ∂γ3E)))
        = 2 * (-(1 / 2 : ℝ) * (Real.exp (-s₀ / 2) * Real.exp (-s₀ / 2)) * (∫ q, Diag q ∂γ3E) +
            (1 / 2 : ℝ) * Real.exp (-s₀) * (σ₀⁻¹ * σ₀) * (∫ q, Diag q ∂γ3E) -
            (1 / 2 : ℝ) * beta * a⁻¹ * (Real.exp (-s₀ / 2) * Real.exp (-s₀ / 2)) *
              (∫ q, Cov e q ∂γ3E)) := by ring
      _ = -beta * a⁻¹ * Real.exp (-s₀) * ∫ q, Cov e q ∂γ3E := by
          rw [hexp_sq, inv_mul_cancel₀ hσ₀_pos.ne']; ring
  have hF'_sum : (∫ q, F' s₀ q ∂γ3E) =
      beta * a⁻¹ * ∑ e : Fin N × Fin N, (-beta * a⁻¹ * Real.exp (-s₀) * ∫ q, Cov e q ∂γ3E) := by
    rw [show F' s₀ = fun q ↦ beta * a⁻¹ * ∑ e : Fin N × Fin N,
        (cF s₀ (q.2.1 e) (q.1 e) * G1 e q + cF s₀ (q.2.2 e) (q.1 e) * G2 e q) by
        ext q; dsimp only [F', G1, G2]; simp only [mul_assoc],
      integral_const_mul, integral_finsetSum Finset.univ
        (f := fun e q ↦ cF s₀ (q.2.1 e) (q.1 e) * G1 e q + cF s₀ (q.2.2 e) (q.1 e) * G2 e q)
        fun e _ ↦ (hc1_int e).add (hc2_int e)]
    congr 1; exact Finset.sum_congr rfl fun e _ ↦ by
      rw [integral_add (hc1_int e) (hc2_int e), hstein_edge e]
  rw [hF'_sum]; dsimp only [derivLevyCoupledFreeEnergy, Cov, sp1, sp2]; simp_rw [← Finset.mul_sum]
  ring

private lemma levyCoupledFreeEnergy_sub_inf_le_of_contDiff_bdd {N : ℕ} (hN : 1 ≤ N)
    (a beta lam t pExp A B : ℝ) (ht : 0 < t) (hp1 : 1 < pExp) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hmono : Monotone h) (hA : ∀ x, |h x| ≤ A)
    (hB1 : ∀ x, |deriv h x| ≤ B) (hB2 : ∀ x, |deriv (deriv h) x| ≤ B) :
    levyCoupledFreeEnergy N a beta t lam h - levyInfCoupledFreeEnergy N a beta lam h ≤
      (2 * (N : ℝ) * beta ^ 2 / a ^ 2) * (1 - Real.exp (-t))⁻¹ *
        (∫ x, |x| ^ (pExp / (pExp - 1)) ∂gaussianReal 0 1) ^ (2 * (pExp - 1) / pExp) *
        (∫ x, |h x| ^ (pExp * (1 + Real.exp (-t))) ∂gaussianReal 0 1) ^
          (2 / ((1 + Real.exp (-t)) * pExp)) := by
  let γ1 := gaussianReal 0 1; let γE := γ[Fin N × Fin N]; let γ3E := γE.prod (γE.prod γE)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hB_nn : 0 ≤ B := (abs_nonneg (deriv h 0)).trans (hB1 0)
  have hdh_c : Continuous (deriv h) := (hh.of_le one_le_two).continuous_deriv le_rfl
  let M : ℝ := (2 * (N : ℝ) * beta ^ 2 / a ^ 2) * (1 - Real.exp (-t))⁻¹ *
    (∫ x, |x| ^ (pExp / (pExp - 1)) ∂γ1) ^ (2 * (pExp - 1) / pExp) *
    (∫ x, |h x| ^ (pExp * (1 + Real.exp (-t))) ∂γ1) ^ (2 / ((1 + Real.exp (-t)) * pExp))
  have hderiv_bd : ∀ s : ℝ, t ≤ s → |derivLevyCoupledFreeEnergy N a beta s lam h| ≤
      Real.exp (-s) * M := fun s hts ↦ by
    have hedge : ∀ e : Fin N × Fin N,
        |∫ q : Disorder3 N, deriv h (symmPerturb s q.1 q.2.1 e) *
            deriv h (symmPerturb s q.1 q.2.2 e) * levyEdgeCov N a beta s lam h e q ∂γ3E| ≤
        2 * ∫ q : ℝ × (ℝ × ℝ),
          deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.1) ()) *
            deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.2) ())
          ∂(γ1.prod (γ1.prod γ1)) := fun e ↦ by
      have hmp_e : MeasurePreserving (fun q : Disorder3 N ↦ (q.1 e, (q.2.1 e, q.2.2 e)))
          γ3E (γ1.prod (γ1.prod γ1)) :=
        (measurePreserving_eval (fun _ : Fin N × Fin N ↦ γ1) e).prod
          ((measurePreserving_eval (fun _ : Fin N × Fin N ↦ γ1) e).prod
            (measurePreserving_eval (fun _ : Fin N × Fin N ↦ γ1) e))
      have hg_int : Integrable (fun q : ℝ × (ℝ × ℝ) ↦
          deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.1) ()) *
            deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.2) ()))
          (γ1.prod (γ1.prod γ1)) :=
        integrable_bdd (by simp only [symmPerturb_def]; fun_prop) fun _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hB1 _) (hB1 _) (abs_nonneg _) hB_nn
      have hfull_int : Integrable (fun q : Disorder3 N ↦
          |deriv h (symmPerturb s q.1 q.2.1 e) * deriv h (symmPerturb s q.1 q.2.2 e) *
            levyEdgeCov N a beta s lam h e q|) γ3E :=
        integrable_bdd (((hdh_c.measurable.comp ((measurable_pi_apply e).comp
            (measurable_symmPerturb_fst s))).mul (hdh_c.measurable.comp
            ((measurable_pi_apply e).comp (measurable_symmPerturb_snd s)))).mul
          (measurable_levyEdgeCov N a beta s lam hh.continuous.measurable e)).norm fun q ↦ by
            rw [abs_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hB1 _) (hB1 _) (abs_nonneg _) hB_nn)
              (abs_levyEdgeCov_le_two N a beta s lam h e q) (abs_nonneg _) (mul_nonneg hB_nn hB_nn)
      calc _ ≤ ∫ q : Disorder3 N, |deriv h (symmPerturb s q.1 q.2.1 e) *
              deriv h (symmPerturb s q.1 q.2.2 e) * levyEdgeCov N a beta s lam h e q| ∂γ3E :=
            abs_integral_le_integral_abs
        _ ≤ ∫ q : Disorder3 N, 2 * ((fun r : ℝ × (ℝ × ℝ) ↦
              deriv h (symmPerturb s (fun _ : Unit ↦ r.1) (fun _ : Unit ↦ r.2.1) ()) *
                deriv h (symmPerturb s (fun _ : Unit ↦ r.1) (fun _ : Unit ↦ r.2.2) ()))
              (q.1 e, (q.2.1 e, q.2.2 e))) ∂γ3E :=
            integral_mono hfull_int ((integrable_comp_mp hmp_e hg_int).const_mul 2) fun q ↦ by
              have hnn := mul_nonneg (hmono.deriv_nonneg (x := symmPerturb s q.1 q.2.1 e))
                (hmono.deriv_nonneg (x := symmPerturb s q.1 q.2.2 e))
              rw [abs_mul, abs_of_nonneg hnn]
              exact (mul_le_mul_of_nonneg_left (abs_levyEdgeCov_le_two N a beta s lam h e q)
                hnn).trans_eq (by simp only [symmPerturb_def]; ring)
        _ = _ := by rw [integral_const_mul, integral_comp_mp hmp_e hg_int.aestronglyMeasurable]
    have hhyp :=
      integral_deriv_symmPerturb_le_hypercontractive ht hts hp1 (hh.of_le one_le_two) hA hB1
    rw [abs_of_nonneg (integral_nonneg fun _ ↦
      mul_nonneg hmono.deriv_nonneg hmono.deriv_nonneg)] at hhyp
    change |-beta ^ 2 * (a⁻¹) ^ 2 * (N : ℝ)⁻¹ * Real.exp (-s) * ∑ e : Fin N × Fin N,
      ∫ q : Disorder3 N, deriv h (symmPerturb s q.1 q.2.1 e) *
        deriv h (symmPerturb s q.1 q.2.2 e) * levyEdgeCov N a beta s lam h e q ∂γ3E| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg beta),
      abs_of_nonneg (sq_nonneg a⁻¹), abs_of_nonneg (inv_nonneg.mpr hNpos.le),
      abs_of_pos (Real.exp_pos (-s))]
    calc _ ≤ beta ^ 2 * (a⁻¹) ^ 2 * (N : ℝ)⁻¹ * Real.exp (-s) *
            ∑ _e : Fin N × Fin N, 2 * ∫ q : ℝ × (ℝ × ℝ),
              deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.1) ()) *
                deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.2) ())
              ∂(γ1.prod (γ1.prod γ1)) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun e _ ↦ hedge e)) (by positivity)
      _ = (2 * (N : ℝ) * beta ^ 2 / a ^ 2) * (Real.exp (-s) * ∫ q : ℝ × (ℝ × ℝ),
            deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.1) ()) *
              deriv h (symmPerturb s (fun _ : Unit ↦ q.1) (fun _ : Unit ↦ q.2.2) ())
            ∂(γ1.prod (γ1.prod γ1))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Nat.cast_mul, nsmul_eq_mul, inv_pow, div_eq_mul_inv]; field_simp [hNpos.ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left hhyp (by positivity)).trans_eq (by
          dsimp only [M]; rw [mul_comm (1 + Real.exp (-t)) pExp, div_eq_mul_inv (Real.exp (-s))]
          ring)
  have hftc_le : ∀ n : ℕ, levyCoupledFreeEnergy N a beta t lam h -
      levyCoupledFreeEnergy N a beta (t + (n : ℝ)) lam h ≤ M := fun n ↦ by
    let T : ℝ := t + (n : ℝ); have htT : t ≤ T := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hcont : Continuous (fun s ↦ derivLevyCoupledFreeEnergy N a beta s lam h) := by
      have hterm_c : ∀ e : Fin N × Fin N, Continuous (fun s : ℝ ↦
          ∫ q : Disorder3 N, deriv h (symmPerturb s q.1 q.2.1 e) *
            deriv h (symmPerturb s q.1 q.2.2 e) * levyEdgeCov N a beta s lam h e q ∂γ3E) :=
        fun e ↦ continuous_of_dominated (bound := fun _ ↦ B * B * 2) (fun s ↦
            ((((hdh_c.measurable.comp ((measurable_pi_apply e).comp
                (measurable_symmPerturb_fst s))).mul
              (hdh_c.measurable.comp ((measurable_pi_apply e).comp
                (measurable_symmPerturb_snd s)))).mul
              (measurable_levyEdgeCov N a beta s lam hh.continuous.measurable e))
              |>.aestronglyMeasurable))
          (fun s ↦ ae_of_all _ fun q ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hB1 _) (hB1 _) (abs_nonneg _) hB_nn)
              (abs_levyEdgeCov_le_two N a beta s lam h e q) (abs_nonneg _)
              (mul_nonneg hB_nn hB_nn))
          (integrable_const _) (ae_of_all _ fun q ↦ by
            have hsp_c : ∀ (y : (Fin N × Fin N) → ℝ) (e' : Fin N × Fin N),
                Continuous (fun s : ℝ ↦ symmPerturb s q.1 y e') := fun y e' ↦ by
              simp only [symmPerturb_def]; fun_prop
            have hH_c : ∀ (y : (Fin N × Fin N) → ℝ) (σ : Fin N → Bool),
                Continuous (fun s : ℝ ↦ levyHamiltonian N a h (symmPerturb s q.1 y) σ) :=
              fun y σ ↦ by simp only [levyHamiltonian_def]; have := hh.continuous; fun_prop
            have hw_c : ∀ p : (Fin N → Bool) × (Fin N → Bool), Continuous (fun s : ℝ ↦
                levyCoupledWeight N a beta lam h (symmPerturb s q.1 q.2.1)
                  (symmPerturb s q.1 q.2.2) p) := fun p ↦ by
              simp only [levyCoupledWeight_def]; fun_prop
            have hge_c : ∀ O, Continuous (fun s : ℝ ↦ levyCoupledGibbsExpect N a beta lam h
                (symmPerturb s q.1 q.2.1) (symmPerturb s q.1 q.2.2) O) := fun O ↦ by
              simp_rw [levyCoupledGibbsExpect_def]
              exact ((by simp only [levyCoupledPartition_def]; fun_prop :
                Continuous (fun s : ℝ ↦ levyCoupledPartition N a beta lam h
                  (symmPerturb s q.1 q.2.1) (symmPerturb s q.1 q.2.2))).inv₀ fun s ↦
                (levyCoupledPartition_pos N a beta lam h _ _).ne').mul (by fun_prop)
            exact (((hdh_c.comp (hsp_c q.2.1 e)).mul (hdh_c.comp (hsp_c q.2.2 e))).mul
              ((hge_c _).sub ((hge_c _).mul (hge_c _)))))
      dsimp only [derivLevyCoupledFreeEnergy]; fun_prop
    have hint_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
      rw [uIcc_of_le htT] at hs
      exact hasDerivAt_levyCoupledFreeEnergy_of_contDiff_bdd N a beta lam A B hh hA hB1 hB2
        (ht.trans_le hs.1)) (hcont.intervalIntegrable t T)
    have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))))
      (rpow_integral_nonneg _ _ _)) (rpow_integral_nonneg _ _ _)
    have hexp_int : ∫ s in t..T, Real.exp (-s) = Real.exp (-t) - Real.exp (-T) := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := T)
        (f := fun u : ℝ ↦ -Real.exp (-u)) (f' := fun s : ℝ ↦ Real.exp (-s))
        (fun s _ ↦ (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).neg).congr_deriv
          (by ring)) ((Real.continuous_exp.comp continuous_neg).intervalIntegrable t T)
      linarith
    calc levyCoupledFreeEnergy N a beta t lam h - levyCoupledFreeEnergy N a beta T lam h
        ≤ ∫ s in t..T, |derivLevyCoupledFreeEnergy N a beta s lam h| := by
          rw [show levyCoupledFreeEnergy N a beta t lam h - levyCoupledFreeEnergy N a beta T lam h =
            -(∫ s in t..T, derivLevyCoupledFreeEnergy N a beta s lam h) by linarith]
          exact (neg_le_abs _).trans (intervalIntegral.abs_integral_le_integral_abs htT)
      _ ≤ ∫ s in t..T, Real.exp (-s) * M :=
          intervalIntegral.integral_mono_on htT (hcont.norm.intervalIntegrable _ _)
            (((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable _
              _) fun s hs ↦ hderiv_bd s hs.1
      _ ≤ M := by
          rw [intervalIntegral.integral_mul_const, hexp_int]
          exact (mul_le_mul_of_nonneg_right
            (by linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith), Real.exp_pos (-T)])
            hM_nn).trans_eq (one_mul M)
  have htend_inf : Tendsto (fun n : ℕ ↦ levyCoupledFreeEnergy N a beta (t + (n : ℝ)) lam h)
      atTop (𝓝 (levyInfCoupledFreeEnergy N a beta lam h)) := by
    let Fseq : ℕ → Disorder3 N → ℝ := fun n q ↦ Real.log (levyCoupledPartition N a beta lam h
      (symmPerturb (t + (n : ℝ)) q.1 q.2.1) (symmPerturb (t + (n : ℝ)) q.1 q.2.2))
    let Flim : Disorder3 N → ℝ := fun q ↦
      Real.log (levyCoupledPartition N a beta lam h q.2.1 q.2.2)
    let Clog : ℝ := (Fintype.card ((Fin N → Bool) × (Fin N → Bool)) : ℝ) +
      2 * |beta| * |a⁻¹| * (Fintype.card (Fin N × Fin N) : ℝ) * A + |lam| * (N : ℝ)
    have hlog_bd : ∀ J₁ J₂ : (Fin N × Fin N) → ℝ,
        |Real.log (levyCoupledPartition N a beta lam h J₁ J₂)| ≤ Clog := fun J₁ J₂ ↦ by
      let B0 : ℝ := 2 * |beta| * |a⁻¹| * (Fintype.card (Fin N × Fin N) : ℝ) * A + |lam| * (N : ℝ)
      have hexp_bd : ∀ p : (Fin N → Bool) × (Fin N → Bool),
          |beta * levyHamiltonian N a h J₁ p.1 + beta * levyHamiltonian N a h J₂ p.2 +
            lam * (N : ℝ) * spinOverlap p.1 p.2 ^ 2| ≤ B0 := fun p ↦ by
        have hH : ∀ (J : (Fin N × Fin N) → ℝ) (σ : Fin N → Bool),
            |levyHamiltonian N a h J σ| ≤ |a⁻¹| * ((Fintype.card (Fin N × Fin N) : ℝ) * A) :=
          fun J σ ↦ by
            rw [levyHamiltonian_def, abs_mul]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum (g := fun _ ↦ A) fun e _ ↦ by
                rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
                exact hA _).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))) (abs_nonneg _)
        have hov : |lam * (N : ℝ) * spinOverlap p.1 p.2 ^ 2| ≤ |lam| * (N : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),
            abs_of_nonneg (sq_nonneg (spinOverlap p.1 p.2))]
          exact (mul_le_mul_of_nonneg_left (spinOverlap_sq_le_one _ _)
            (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (mul_one _)
        have h12 : |beta * levyHamiltonian N a h J₁ p.1 + beta * levyHamiltonian N a h J₂ p.2| ≤
            2 * |beta| * |a⁻¹| * (Fintype.card (Fin N × Fin N) : ℝ) * A := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
          linarith [mul_le_mul_of_nonneg_left (hH J₁ p.1) (abs_nonneg beta),
            mul_le_mul_of_nonneg_left (hH J₂ p.2) (abs_nonneg beta)]
        exact (abs_add_le _ _).trans (add_le_add h12 hov)
      have hlo : Real.exp (-B0) ≤ levyCoupledPartition N a beta lam h J₁ J₂ :=
        (Real.exp_le_exp.mpr ((neg_le_neg (hexp_bd ((fun _ ↦ true), (fun _ ↦ true)))).trans
          (neg_abs_le _))).trans (Finset.single_le_sum
            (fun p _ ↦ (levyCoupledWeight_pos N a beta lam h J₁ J₂ p).le) (Finset.mem_univ _))
      have hhi : levyCoupledPartition N a beta lam h J₁ J₂ ≤
          (Fintype.card ((Fin N → Bool) × (Fin N → Bool)) : ℝ) * Real.exp B0 :=
        (Finset.sum_le_sum (g := fun _ ↦ Real.exp B0) fun p _ ↦
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hexp_bd p))).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      have hcard_pos : (0 : ℝ) < Fintype.card ((Fin N → Bool) × (Fin N → Bool)) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [abs_le]; refine ⟨by
        have h1 := (Real.log_exp (-B0)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlo)
        dsimp only [Clog]; linarith [hcard_pos.le], ?_⟩
      exact (Real.log_le_log (levyCoupledPartition_pos N a beta lam h J₁ J₂) hhi).trans
        (by rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
            dsimp only [Clog]; linarith [Real.log_le_self hcard_pos.le])
    have hFseq_m : ∀ n, AEStronglyMeasurable (Fseq n) γ3E := fun n ↦
      (Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun p _ ↦
        Real.measurable_exp.comp
          (((measurable_const.mul ((measurable_levyHamiltonian N a
              hh.continuous.measurable p.1).comp (measurable_symmPerturb_fst _))).add
            (measurable_const.mul ((measurable_levyHamiltonian N a
              hh.continuous.measurable p.2).comp (measurable_symmPerturb_snd _)))).add
            measurable_const))).aestronglyMeasurable
    have hexp0 : ∀ c : ℝ, c < 0 →
        Tendsto (fun n : ℕ ↦ Real.exp (c * (t + (n : ℝ)))) atTop (𝓝 0) := fun c hc ↦
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg hc)
    have hpt : ∀ q : Disorder3 N, Tendsto (fun n : ℕ ↦ Fseq n q) atTop (𝓝 (Flim q)) := fun q ↦ by
      have hsp_e : ∀ (y : (Fin N × Fin N) → ℝ) (e : Fin N × Fin N),
          Tendsto (fun n : ℕ ↦ symmPerturb (t + (n : ℝ)) q.1 y e) atTop (𝓝 (y e)) := fun y e ↦ by
        simp only [symmPerturb_def]
        have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(t + (n : ℝ)) / 2) * q.1 e) atTop (𝓝 0) := by
          rw [show (fun n : ℕ ↦ Real.exp (-(t + (n : ℝ)) / 2) * q.1 e) =
              fun n : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * (t + (n : ℝ))) * q.1 e by
            ext n; congr 2; ring]
          simpa using (hexp0 (-(1 / 2 : ℝ)) (by norm_num)).mul_const (q.1 e)
        have hexp1 : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(t + (n : ℝ)))) atTop (𝓝 1) := by
          rw [show (fun n : ℕ ↦ 1 - Real.exp (-(t + (n : ℝ)))) =
              fun n : ℕ ↦ 1 - Real.exp ((-1 : ℝ) * (t + (n : ℝ))) by
            ext n; congr 2; ring]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp0 (-1) (by norm_num))
        simpa using h1.add ((Real.continuous_sqrt.continuousAt.tendsto.comp hexp1).mul_const (y e))
      have hH_lim : ∀ (y : (Fin N × Fin N) → ℝ) (σ : Fin N → Bool),
          Tendsto (fun n : ℕ ↦ levyHamiltonian N a h (symmPerturb (t + (n : ℝ)) q.1 y) σ)
            atTop (𝓝 (levyHamiltonian N a h y σ)) := fun y σ ↦ by
        simp only [levyHamiltonian_def]
        exact (tendsto_finsetSum Finset.univ fun e _ ↦
          (((hh.continuous.tendsto _).comp (hsp_e y e)).mul_const _).mul_const _).const_mul _
      have hZ_lim : Tendsto (fun n : ℕ ↦ levyCoupledPartition N a beta lam h
            (symmPerturb (t + (n : ℝ)) q.1 q.2.1) (symmPerturb (t + (n : ℝ)) q.1 q.2.2))
          atTop (𝓝 (levyCoupledPartition N a beta lam h q.2.1 q.2.2)) := by
        simp only [levyCoupledPartition_def, levyCoupledWeight_def]
        exact tendsto_finsetSum Finset.univ fun (p : (Fin N → Bool) × (Fin N → Bool)) _ ↦
          Real.continuous_exp.tendsto _ |>.comp
            ((((hH_lim q.2.1 p.1).const_mul beta).add
              ((hH_lim q.2.2 p.2).const_mul beta)).add tendsto_const_nhds)
      exact (Real.continuousAt_log (levyCoupledPartition_pos N a beta lam h q.2.1 q.2.2).ne'
        |>.tendsto).comp hZ_lim
    have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ Clog) hFseq_m
      (integrable_const Clog) (fun n ↦ ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs]; exact hlog_bd _ _) (ae_of_all _ hpt)
    have hinf_eq : (N : ℝ)⁻¹ * ∫ q, Flim q ∂γ3E = levyInfCoupledFreeEnergy N a beta lam h := by
      rw [levyInfCoupledFreeEnergy_def]; congr 1
      exact integral_comp_mp (measurePreserving_snd (μ := γE) (ν := γE.prod γE))
        (Real.measurable_log.comp (Finset.measurable_sum Finset.univ
          fun (p : (Fin N → Bool) × (Fin N → Bool)) _ ↦ Real.measurable_exp.comp
            (((measurable_const.mul ((measurable_levyHamiltonian N a
                  hh.continuous.measurable p.1).comp measurable_fst)).add
              (measurable_const.mul ((measurable_levyHamiltonian N a
                  hh.continuous.measurable p.2).comp measurable_snd))).add measurable_const))
          |>.aestronglyMeasurable)
    rw [← hinf_eq]; simpa only [levyCoupledFreeEnergy_def] using hdct.const_mul (N : ℝ)⁻¹
  exact le_of_tendsto (tendsto_const_nhds.sub htend_inf) (Eventually.of_forall hftc_le)

private lemma tendsto_freeEnergy_diff_of_L1_Lq {N : ℕ} {a beta t lam pExp q : ℝ}
    (ht : 0 ≤ t) (hp : 0 < pExp) (hq : 0 ≤ q) {seq : ℕ → ℝ → ℝ} {lim : ℝ → ℝ}
    (hseq_m : ∀ n, Measurable (seq n)) (hlim_m : Measurable lim)
    (hseq_i1 : ∀ n, Integrable (fun z ↦ |seq n z|) (gaussianReal 0 1))
    (hlim_i1 : Integrable (fun z ↦ |lim z|) (gaussianReal 0 1))
    (hL1 : Tendsto (fun n ↦ ∫ z : ℝ, |seq n z - lim z| ∂gaussianReal 0 1) atTop (𝓝 0))
    (hLq : Tendsto (fun n ↦ ∫ x, |seq n x| ^ q ∂gaussianReal 0 1)
      atTop (𝓝 (∫ x, |lim x| ^ q ∂gaussianReal 0 1)))
    (hineq : ∀ n : ℕ, levyCoupledFreeEnergy N a beta t lam (seq n) -
        levyInfCoupledFreeEnergy N a beta lam (seq n) ≤
      (2 * (N : ℝ) * beta ^ 2 / a ^ 2) * (1 - Real.exp (-t))⁻¹ *
        (∫ x, |x| ^ (pExp / (pExp - 1)) ∂gaussianReal 0 1) ^ (2 * (pExp - 1) / pExp) *
        (∫ x, |seq n x| ^ q ∂gaussianReal 0 1) ^ (2 / ((1 + Real.exp (-t)) * pExp))) :
    levyCoupledFreeEnergy N a beta t lam lim - levyInfCoupledFreeEnergy N a beta lam lim ≤
      (2 * (N : ℝ) * beta ^ 2 / a ^ 2) * (1 - Real.exp (-t))⁻¹ *
        (∫ x, |x| ^ (pExp / (pExp - 1)) ∂gaussianReal 0 1) ^ (2 * (pExp - 1) / pExp) *
        (∫ x, |lim x| ^ q ∂gaussianReal 0 1) ^ (2 / ((1 + Real.exp (-t)) * pExp)) := by
  have _ := hq
  have hF : Tendsto (fun n ↦ levyCoupledFreeEnergy N a beta t lam (seq n))
      atTop (𝓝 (levyCoupledFreeEnergy N a beta t lam lim)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ abs_levyCoupledFreeEnergy_sub_le N a beta t lam (hseq_m n) hlim_m
        (hseq_i1 n) hlim_i1 ht)
      (by simpa [mul_zero] using hL1.const_mul (2 * |beta| * |a⁻¹| * (N : ℝ))))
  have hFi : Tendsto (fun n ↦ levyInfCoupledFreeEnergy N a beta lam (seq n))
      atTop (𝓝 (levyInfCoupledFreeEnergy N a beta lam lim)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ abs_levyInfCoupledFreeEnergy_sub_le N a beta lam (hseq_m n) hlim_m
        (hseq_i1 n) hlim_i1)
      (by simpa [mul_zero] using hL1.const_mul (2 * |beta| * |a⁻¹| * (N : ℝ))))
  exact le_of_tendsto_of_tendsto' (hF.sub hFi)
    (tendsto_const_nhds.mul (hLq.rpow_const (Or.inr (by positivity)))) hineq

/-- Hypercontractive free-energy interpolation bound (`output.tex`, Lemma `\label{add:lem2}`):
for `N ≥ 1`, `1 < α < 2`, a heavy-tailed law `μX` of index `α`, monotone `ρ` pushing
`gaussianReal 0 1` to `μX`, `0 ≤ beta`, `0 < lam`, `t > -Real.log (α - 1)`, and
`1 < pExp < α / (1 + Real.exp (-t))`, the coupled-vs-decoupled free-energy difference satisfies
$F_N(t,\lambda) - F_N(\infty,\lambda) \le \frac{2 N \beta^2}{a_N^2 (1 - e^{-t})}
  (\mathbb{E}|J|^{p/(p-1)})^{2(p-1)/p} (\mathbb{E}|\rho(J)|^{p(1+e^{-t})})^{2/((1+e^{-t})p)}$. -/
theorem levyCoupledFreeEnergy_sub_inf_le {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα₁ : 1 < α)
    (hα₂ : α < 2) {μX : Measure ℝ} {L : ℝ → ℝ} (hTail : HasHeavyTailLaw μX α L)
    {ρ : ℝ → ℝ} (hρ_mono : Monotone ρ) (hρ_law : HasLaw ρ μX (gaussianReal 0 1))
    {beta : ℝ} (_hbeta : 0 ≤ beta) {lam : ℝ} (_hlam : 0 < lam) {t : ℝ}
    (ht : -Real.log (α - 1) < t) {pExp : ℝ} (hp₁ : 1 < pExp)
    (hp₂ : pExp < α / (1 + Real.exp (-t))) :
    levyCoupledFreeEnergy N (levyScale μX N) beta t lam ρ -
        levyInfCoupledFreeEnergy N (levyScale μX N) beta lam ρ ≤
      (2 * (N : ℝ) * beta ^ 2 / (levyScale μX N) ^ 2) * (1 - Real.exp (-t))⁻¹ *
        (∫ x, |x| ^ (pExp / (pExp - 1)) ∂gaussianReal 0 1) ^ (2 * (pExp - 1) / pExp) *
        (∫ x, |ρ x| ^ (pExp * (1 + Real.exp (-t))) ∂gaussianReal 0 1) ^
          (2 / ((1 + Real.exp (-t)) * pExp)) := by
  let γ1 : Measure ℝ := gaussianReal 0 1
  let a : ℝ := levyScale μX N
  have hρ_meas : Measurable ρ := hρ_mono.measurable
  have hlog_neg : Real.log (α - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have ht_pos : 0 < t := by linarith
  have hpt_pos : 0 < 1 + Real.exp (-t) := by positivity
  let q : ℝ := pExp * (1 + Real.exp (-t))
  have hq_pos : 0 < q := mul_pos (by linarith) hpt_pos
  have hq_lt_alpha : q < α := (lt_div_iff₀ hpt_pos).mp hp₂
  have hρ_int1 : Integrable (fun z : ℝ ↦ |ρ z|) γ1 := by
    simpa only [Real.rpow_one] using
      integrable_abs_rpow_comp_of_hasLaw_heavyTail hTail hρ_law one_pos hα₁
  have hρ_intq : Integrable (fun z : ℝ ↦ |ρ z| ^ q) γ1 :=
    integrable_abs_rpow_comp_of_hasLaw_heavyTail hTail hρ_law hq_pos hq_lt_alpha
  let clamp : ℕ → ℝ → ℝ := fun k x ↦ max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) (ρ x))
  have hclamp_mono : ∀ k, Monotone (clamp k) := fun k _ _ hxy ↦
    max_le_max_left _ (min_le_min_left _ (hρ_mono hxy))
  have hclamp_meas : ∀ k, Measurable (clamp k) := fun k ↦ (hclamp_mono k).measurable
  have hclamp_bd : ∀ k x, |clamp k x| ≤ (k : ℝ) + 1 := fun k x ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_le_abs : ∀ k x, |clamp k x| ≤ |ρ x| := fun k x ↦ by
    dsimp only [clamp]
    rcases le_total (ρ x) (-((k : ℝ) + 1)) with hlo | hlo
    · rw [min_eq_right (by linarith), max_eq_left hlo, abs_of_neg (by linarith),
        abs_of_neg (by linarith)]; linarith
    · rw [max_eq_right (le_min (by linarith) hlo)]
      rcases le_total (ρ x) ((k : ℝ) + 1) with hhi | hhi
      · rw [min_eq_right hhi]
      · rw [min_eq_left hhi, abs_of_pos (by positivity), abs_of_pos (by linarith)]; exact hhi
  have hclamp_int1 : ∀ k, Integrable (fun z : ℝ ↦ |clamp k z|) γ1 := fun k ↦
    integrable_bdd (hclamp_meas k).norm fun z ↦ by rw [abs_abs]; exact hclamp_bd k z
  have hstep_clamp : ∀ k : ℕ,
      levyCoupledFreeEnergy N a beta t lam (clamp k) -
          levyInfCoupledFreeEnergy N a beta lam (clamp k) ≤
        (2 * (N : ℝ) * beta ^ 2 / a ^ 2) * (1 - Real.exp (-t))⁻¹ *
          (∫ x, |x| ^ (pExp / (pExp - 1)) ∂γ1) ^ (2 * (pExp - 1) / pExp) *
          (∫ x, |clamp k x| ^ q ∂γ1) ^ (2 / ((1 + Real.exp (-t)) * pExp)) := fun k ↦ by
    let Rk : ℝ := (k : ℝ) + 1
    have hRk_pos : 0 < Rk := by positivity
    let φ : ℕ → ContDiffBump (0 : ℝ) := fun n ↦ ContDiffBump.shrinking one_pos n
    let moll : ℕ → ℝ → ℝ := fun n ↦
      ((φ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (clamp k)
    have hloc_c : LocallyIntegrable (clamp k) volume :=
      (MeasureTheory.locallyIntegrable_const Rk).mono
        (hclamp_meas k).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hRk_pos.le]; exact hclamp_bd k x)
    have hmoll_cd : ∀ n, ContDiff ℝ 2 (moll n) := fun n ↦
      (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ((φ n).contDiff_normed (n := 2)) hloc_c
    have hmoll_mono : ∀ n, Monotone (moll n) := fun n x y hxy ↦ by
      have hcx := (((φ n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).continuous_normed (μ := volume))
        hloc_c x).integrable
      have hcy := (((φ n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).continuous_normed (μ := volume))
        hloc_c y).integrable
      simp only [moll, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hcx hcy ⊢
      exact integral_mono hcx hcy fun z ↦
        mul_le_mul_of_nonneg_left (hclamp_mono k (sub_le_sub_right hxy z)) ((φ n).nonneg_normed z)
    have hmoll_bd : ∀ n x, |moll n x| ≤ Rk := fun n x ↦
      (φ n).norm_normed_convolution_le (g := clamp k) (fun z ↦ by
        rw [Real.norm_eq_abs]; exact hclamp_bd k z) x
    have hmoll_meas : ∀ n, Measurable (moll n) := fun n ↦ (hmoll_cd n).continuous.measurable
    have hmoll_int1 : ∀ n, Integrable (fun z : ℝ ↦ |moll n z|) γ1 := fun n ↦
      integrable_bdd (hmoll_meas n).norm fun z ↦ by rw [abs_abs]; exact hmoll_bd n z
    have hconv_bound : ∀ {f : ℝ → ℝ}, HasCompactSupport f → Continuous f →
        ∃ M : ℝ, ∀ x : ℝ, |(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (clamp k)) x| ≤ M :=
      fun {f} hcf hfc ↦ ⟨(∫ t : ℝ, |f t|) * Rk, fun x ↦ by
        have hconv_at :=
          (hcf.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hfc hloc_c x).integrable
        rw [convolution_def]
        exact (norm_integral_le_integral_norm _).trans ((integral_mono hconv_at.norm
          ((hfc.integrable_of_hasCompactSupport hcf).norm.mul_const Rk) fun t ↦ by
            simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hclamp_bd k (x - t)) (abs_nonneg _)).trans_eq
          (integral_mul_const _ _))⟩
    have hmoll_ineq : ∀ n : ℕ,
        levyCoupledFreeEnergy N a beta t lam (moll n) -
            levyInfCoupledFreeEnergy N a beta lam (moll n) ≤
          (2 * (N : ℝ) * beta ^ 2 / a ^ 2) * (1 - Real.exp (-t))⁻¹ *
            (∫ x, |x| ^ (pExp / (pExp - 1)) ∂γ1) ^ (2 * (pExp - 1) / pExp) *
            (∫ x, |moll n x| ^ q ∂γ1) ^ (2 / ((1 + Real.exp (-t)) * pExp)) := fun n ↦ by
      have hcd1 : ContDiff ℝ 1 ((φ n).normed volume) := (φ n).contDiff_normed (n := 1)
      have hcd2 : ContDiff ℝ 2 ((φ n).normed volume) := (φ n).contDiff_normed (n := 2)
      have hsupp1 : HasCompactSupport ((φ n).normed volume) := (φ n).hasCompactSupport_normed
      have hcd_d : ContDiff ℝ 1 (deriv ((φ n).normed volume)) := by
        rw [show deriv ((φ n).normed volume) = fun t ↦ fderiv ℝ ((φ n).normed volume) t 1
          from funext fun _ ↦ rfl]
        exact (hcd2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
      have hd1_eq : deriv (moll n) =
          (deriv ((φ n).normed volume)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (clamp k) :=
        funext fun x ↦ (hsupp1.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
          hcd1 hloc_c x).deriv
      have hd2_eq : deriv (deriv (moll n)) =
          (deriv (deriv ((φ n).normed volume))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (clamp k) := by
        rw [hd1_eq]
        exact funext fun x ↦ (hsupp1.deriv.hasDerivAt_convolution_left
          (ContinuousLinearMap.lsmul ℝ ℝ) hcd_d hloc_c x).deriv
      obtain ⟨M₁, hM₁⟩ := hconv_bound hsupp1.deriv (hcd1.continuous_deriv le_rfl)
      obtain ⟨M₂, hM₂⟩ := hconv_bound hsupp1.deriv.deriv (hcd_d.continuous_deriv le_rfl)
      exact levyCoupledFreeEnergy_sub_inf_le_of_contDiff_bdd hN a beta lam t pExp Rk (max M₁ M₂)
        ht_pos hp₁ (hmoll_cd n) (hmoll_mono n) (hmoll_bd n)
        (fun x ↦ by rw [hd1_eq]; exact (hM₁ x).trans (le_max_left _ _))
        (fun x ↦ by rw [hd2_eq]; exact (hM₂ x).trans (le_max_right _ _))
    have hae_γ : ∀ᵐ x₀ ∂γ1, Tendsto (fun n ↦ moll n x₀) atTop (𝓝 (clamp k x₀)) :=
      (gaussianReal_absolutelyContinuous 0 one_ne_zero)
        (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
          (ContDiffBump.tendsto_rOut_shrinking one_pos)
          (Filter.Eventually.of_forall fun n ↦
            (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le) hloc_c)
    refine tendsto_freeEnergy_diff_of_L1_Lq ht_pos.le (zero_lt_one.trans hp₁) hq_pos.le
      hmoll_meas (hclamp_meas k) hmoll_int1 (hclamp_int1 k) ?_ ?_ hmoll_ineq
    · have htend : Tendsto (fun n ↦ ∫ z : ℝ, |moll n z - clamp k z| ∂γ1) atTop
          (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂γ1)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * Rk)
          (fun n ↦ (continuous_abs.measurable.comp
            ((hmoll_meas n).sub (hclamp_meas k))).aestronglyMeasurable)
          (integrable_const _) (fun n ↦ ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact (abs_sub _ _).trans (by linarith [hmoll_bd n z, hclamp_bd k z]))
          (hae_γ.mono fun z hz ↦ by
            simpa only [Function.comp_def, sub_self, abs_zero] using
              (continuous_abs.tendsto (clamp k z - clamp k z)).comp (hz.sub tendsto_const_nhds))
      simpa only [integral_zero] using htend
    · exact tendsto_integral_of_dominated_convergence (fun _ ↦ Rk ^ q)
        (fun n ↦ ((hmoll_meas n).norm.pow_const q).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hmoll_bd n x) hq_pos.le)
        (hae_γ.mono fun x hx ↦ ((continuous_abs.tendsto _).comp hx).rpow_const (Or.inr hq_pos.le))
  have hclamp_pt : ∀ x : ℝ, Tendsto (fun k : ℕ ↦ clamp k x) atTop (𝓝 (ρ x)) := fun x ↦ by
    obtain ⟨K, hK⟩ := exists_nat_ge |ρ x|
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hk_le : |ρ x| ≤ (k : ℝ) + 1 := hK.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
    obtain ⟨hlo, hhi⟩ := abs_le.mp hk_le
    dsimp only [clamp]; rw [min_eq_right hhi, max_eq_right hlo]
  refine tendsto_freeEnergy_diff_of_L1_Lq ht_pos.le (zero_lt_one.trans hp₁) hq_pos.le
    hclamp_meas hρ_meas hclamp_int1 hρ_int1 ?_ ?_ hstep_clamp
  · have htend : Tendsto (fun k ↦ ∫ z : ℝ, |clamp k z - ρ z| ∂γ1) atTop
        (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂γ1)) :=
      tendsto_integral_of_dominated_convergence (fun z ↦ 2 * |ρ z|)
        (fun k ↦ (continuous_abs.measurable.comp
          ((hclamp_meas k).sub hρ_meas)).aestronglyMeasurable)
        (hρ_int1.const_mul 2) (fun k ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by linarith [hclamp_le_abs k z]))
        (ae_of_all _ fun z ↦ by
          simpa only [Function.comp_def, sub_self, abs_zero] using
            (continuous_abs.tendsto (ρ z - ρ z)).comp ((hclamp_pt z).sub tendsto_const_nhds))
    simpa only [integral_zero] using htend
  · exact tendsto_integral_of_dominated_convergence (fun x ↦ |ρ x| ^ q)
      (fun k ↦ ((hclamp_meas k).norm.pow_const q).aestronglyMeasurable)
      hρ_intq (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hclamp_le_abs k x) hq_pos.le)
      (ae_of_all _ fun x ↦ ((continuous_abs.tendsto _).comp (hclamp_pt x)).rpow_const
        (Or.inr hq_pos.le))

end HypercontractiveInterpolation

end Papers.arxiv_2404_09409
