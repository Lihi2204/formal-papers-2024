/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis,
   Miroslav Krstic, James B. Rawlings, "Moving-Horizon Estimators for Hyperbolic and Parabolic
   PDEs in 1-D", arXiv:2401.02516 (v1), https://arxiv.org/abs/2401.02516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02516.Defs
public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular

import PaperLib.Analysis.IntegralEquation.Volterra.Regularity
import PaperLib.Analysis.IntegralEquation.Volterra.TriangularInversion
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Hyperbolic Backstepping Kernel and Inverse Kernel for arXiv:2401.02516

Existence, uniqueness, $C^1(\mathcal{T})$ regularity, and sharp exponential bounds for the 1D
hyperbolic backstepping Goursat kernel $k(x, y)$ and its Volterra resolvent inverse kernel
$l(x, y)$, together with $C^1([0, 1])$ regularity of the observer gain $p_1(x)$, MHE filter
kernel $\theta(x)$, and backstepping Volterra operators on $C([0, 1])$ and $C^1([0, 1])$,
for `arXiv:2401.02516v2` Section 2.

## Main declarations

* `Papers.arxiv_2401_02516.hyperbolicKernel`,
  `Papers.arxiv_2401_02516.continuousOn_hyperbolicKernel`,
  `Papers.arxiv_2401_02516.contDiffOn_one_hyperbolicKernel`,
  `Papers.arxiv_2401_02516.hyperbolicKernel_pde`,
  `Papers.arxiv_2401_02516.hyperbolicKernel_bc`,
  `Papers.arxiv_2401_02516.hyperbolicKernel_spec`,
  `Papers.arxiv_2401_02516.hyperbolicKernel_eq`,
  `Papers.arxiv_2401_02516.eq_hyperbolicKernel_of_pde`,
  `Papers.arxiv_2401_02516.existsUnique_hyperbolicKernel`,
  `Papers.arxiv_2401_02516.hyperbolicKernel_abs_le`,
  `Papers.arxiv_2401_02516.hyperbolicKernel_abs_le_exp`.
* `Papers.arxiv_2401_02516.hyperbolicInvKernel`,
  `Papers.arxiv_2401_02516.hyperbolicInvKernel_def`,
  `Papers.arxiv_2401_02516.hyperbolicInvKernel_apply`,
  `Papers.arxiv_2401_02516.continuousOn_hyperbolicInvKernel`,
  `Papers.arxiv_2401_02516.contDiffOn_one_hyperbolicInvKernel`,
  `Papers.arxiv_2401_02516.hyperbolicInvKernel_eq`,
  `Papers.arxiv_2401_02516.hyperbolicInvKernel_eq_left`,
  `Papers.arxiv_2401_02516.hyperbolicInvKernel_abs_le_of_bound`,
  `Papers.arxiv_2401_02516.hyperbolicInvKernel_abs_le`,
  `Papers.arxiv_2401_02516.hyperbolicInvKernel_bc`,
  `Papers.arxiv_2401_02516.hyperbolicInvKernel_pde`,
  `Papers.arxiv_2401_02516.hyperbolicInvKernel_fderivWithin_fst_at_one`.
* `Papers.arxiv_2401_02516.continuousOn_hyperbolicObsGain`,
  `Papers.arxiv_2401_02516.contDiffOn_one_hyperbolicObsGain`,
  `Papers.arxiv_2401_02516.continuousOn_hyperbolicTheta`,
  `Papers.arxiv_2401_02516.contDiffOn_one_hyperbolicTheta`,
  `Papers.arxiv_2401_02516.hyperbolic_volterra_eq_sub_of_eq_add`,
  `Papers.arxiv_2401_02516.hyperbolic_volterra_eq_add_of_eq_sub`,
  `Papers.arxiv_2401_02516.contDiffOn_one_sub_volterra_k`,
  `Papers.arxiv_2401_02516.contDiffOn_one_add_volterra_l`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`):
  * Theorem 1 (`\label{thm:kernelBound}`, L183-188): `existsUnique_hyperbolicKernel`,
    `hyperbolicKernel_abs_le`, `hyperbolicKernel_abs_le_exp`.
  * Inverse kernel & properties (`\label{eq:hyperbolicKernelProp}` L203,
    `\label{eq:hyperbolicInvBound}` L208, `\label{eq:hyperbolicInvBound1}` L212):
    `hyperbolicInvKernel`, `contDiffOn_one_hyperbolicInvKernel`, `hyperbolicInvKernel_eq`,
    `hyperbolicInvKernel_abs_le_of_bound`, `hyperbolicInvKernel_abs_le`,
    `hyperbolicInvKernel_pde`.
  * Observer gain and filter kernel (`\label{eq:hyperbolicObsGain}` L178,
    `\label{eq:hyperbolicExplicit2}` L281): `contDiffOn_one_hyperbolicObsGain`,
    `contDiffOn_one_hyperbolicTheta`.

## Formalization Notes

* Theorem 1 (`\label{eq:hyperbolicKernelBound}`, L186) writes $|k(x, y)| \le
  M_f (1 - x) \exp(M_f (x - y)(1 - x))$; the sharp valid exponent from Picard iteration along
  characteristics is $(x - y)(1 - y)$ (`hyperbolicKernel_abs_le`), with the same uniform
  corollary $|k(x, y)| \le M_f e^{M_f}$ (`hyperbolicKernel_abs_le_exp`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Real Topology

/-! ### 1. Characteristic-Coordinate Picard Fixed Point for `hyperbolicKernel` -/

section KernelConstruction

private lemma mem_triangleIcc_sub_iff {x d : ℝ} :
    (x, x - d) ∈ triangleIcc 0 1 ↔ (x, d) ∈ triangleIcc 0 1 := by
  simp only [mem_triangleIcc]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, h3⟩

private def clampTri (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := max 0 (min 1 p.1); (x, max 0 (min x p.2))

private lemma continuous_clampTri : Continuous clampTri := by unfold clampTri; fun_prop

private lemma clampTri_mem (p : ℝ × ℝ) : clampTri p ∈ triangleIcc 0 1 := mem_triangleIcc.2
  ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_left _ _),
    max_le zero_le_one (min_le_left _ _)⟩

private lemma clampTri_eq_self {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) : clampTri p = p := by
  rw [mem_triangleIcc] at hp
  simp only [clampTri, min_eq_right hp.2.2, max_eq_right (hp.1.trans hp.2.1),
    min_eq_right hp.2.1, max_eq_right hp.1]

private def extTri (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F (clampTri p)

private lemma continuous_extTri {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (triangleIcc 0 1)) :
    Continuous (extTri F) :=
  hF.comp_continuous continuous_clampTri clampTri_mem

private lemma extTri_eq {F : ℝ × ℝ → ℝ} {x y : ℝ} (hxy : (x, y) ∈ triangleIcc 0 1) :
    extTri F (x, y) = F (x, y) := by simp [extTri, clampTri_eq_self hxy]

private def charF (f : ℝ → ℝ → ℝ) (x d : ℝ) : ℝ := f x (x - d)

private lemma continuousOn_charF {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) :
    ContinuousOn (charF f).uncurry (triangleIcc 0 1) :=
  hf.comp (continuous_fst.prodMk (continuous_fst.sub continuous_snd)).continuousOn
    fun _ hp ↦ mem_triangleIcc_sub_iff.2 hp

private lemma continuousOn_charOuter {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (triangleIcc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in p.1..1, H (ξ, p.2)) (triangleIcc 0 1) := by
  let He := extTri H
  have hcont : Continuous fun p : ℝ × ℝ ↦ ∫ ξ in (1 : ℝ)..p.1, -He (ξ, p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      ((continuous_extTri hH).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
      continuous_fst
  refine hcont.continuousOn.congr fun ⟨x, d⟩ hp ↦ ?_
  have hp' := mem_triangleIcc.1 hp; dsimp only at hp' ⊢
  rw [intervalIntegral.integral_symm x 1, intervalIntegral.integral_neg, neg_neg]
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_; rw [uIcc_of_le hp'.2.2] at hξ
  exact (extTri_eq (mem_triangleIcc.2 ⟨hp'.1, hp'.2.1.trans hξ.1, hξ.2⟩)).symm

private def charG0 (f : ℝ → ℝ → ℝ) (x d : ℝ) : ℝ := -∫ ξ in x..1, charF f ξ d

private lemma continuousOn_charG0 {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) :
    ContinuousOn (charG0 f).uncurry (triangleIcc 0 1) :=
  (continuousOn_charOuter (continuousOn_charF hf)).neg

private def charStepInner (f Φ : ℝ → ℝ → ℝ) (x d : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..d, charF f x σ * Φ (x - σ) (d - σ)

private lemma continuousOn_charStepInner_tri {f Φ : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hΦ : ContinuousOn Φ.uncurry (triangleIcc 0 1)) :
    ContinuousOn (charStepInner f Φ).uncurry (triangleIcc 0 1) := by
  let F := extTri (charF f).uncurry; let P := extTri Φ.uncurry
  have hI : Continuous fun p : ℝ × ℝ ↦ ∫ σ in (0 : ℝ)..p.2, F (p.1, σ) * P (p.1 - σ, p.2 - σ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((continuous_extTri (continuousOn_charF hf)).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        ((continuous_extTri hΦ).comp
          (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
            ((continuous_snd.comp continuous_fst).sub continuous_snd)))) continuous_snd
  refine hI.continuousOn.congr fun ⟨x, d⟩ hp ↦ ?_
  have hp' := mem_triangleIcc.1 hp; dsimp only [Function.uncurry, charStepInner] at hp' ⊢
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_; rw [uIcc_of_le hp'.1] at hσ
  exact congrArg₂ (· * ·)
    (extTri_eq (F := (charF f).uncurry) (mem_triangleIcc.2
      ⟨hσ.1, hσ.2.trans hp'.2.1, hp'.2.2⟩)).symm
    (extTri_eq (F := Φ.uncurry) (mem_triangleIcc.2
      ⟨sub_nonneg.2 hσ.2, sub_le_sub_right hp'.2.1 σ, (sub_le_self x hσ.1).trans hp'.2.2⟩)).symm

private lemma intervalIntegrable_charStepInner {f Φ : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hΦ : ContinuousOn Φ.uncurry (triangleIcc 0 1)) {ξ d : ℝ}
    (hξd : (ξ, d) ∈ triangleIcc 0 1) :
    IntervalIntegrable (fun σ ↦ charF f ξ σ * Φ (ξ - σ) (d - σ)) volume 0 d := by
  have h' := mem_triangleIcc.1 hξd
  exact ContinuousOn.intervalIntegrable_of_Icc (μ := volume) h'.1
    (((continuousOn_charF hf).comp (continuous_const.prodMk continuous_id).continuousOn
      fun (σ : ℝ) (hσ : σ ∈ Icc 0 d) ↦ mem_triangleIcc.2 ⟨hσ.1, hσ.2.trans h'.2.1, h'.2.2⟩).mul
      (hΦ.comp ((continuous_const.sub continuous_id).prodMk
        (continuous_const.sub continuous_id)).continuousOn fun (σ : ℝ) (hσ : σ ∈ Icc 0 d) ↦
        mem_triangleIcc.2 ⟨sub_nonneg.2 hσ.2, sub_le_sub_right h'.2.1 σ,
          (sub_le_self ξ hσ.1).trans h'.2.2⟩))

private lemma intervalIntegrable_charStepInner_outer {f Φ : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hΦ : ContinuousOn Φ.uncurry (triangleIcc 0 1)) {x d : ℝ}
    (hxd : (x, d) ∈ triangleIcc 0 1) :
    IntervalIntegrable (fun ξ ↦ charStepInner f Φ ξ d) volume x 1 :=
  have h' := mem_triangleIcc.1 hxd
  ContinuousOn.intervalIntegrable_of_Icc (μ := volume) h'.2.2
    ((continuousOn_charStepInner_tri hf hΦ).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun (ξ : ℝ) (hξ : ξ ∈ Icc x 1) ↦ mem_triangleIcc.2 ⟨h'.1, h'.2.1.trans hξ.1, hξ.2⟩)

private def charVolterraStep (f Φ : ℝ → ℝ → ℝ) (x d : ℝ) : ℝ :=
  ∫ ξ in x..1, charStepInner f Φ ξ d

private lemma continuousOn_charVolterraStep {f Φ : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hΦ : ContinuousOn Φ.uncurry (triangleIcc 0 1)) :
    ContinuousOn (charVolterraStep f Φ).uncurry (triangleIcc 0 1) :=
  continuousOn_charOuter (continuousOn_charStepInner_tri hf hΦ)

private lemma charVolterraStep_sub {f A B : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hA : ContinuousOn A.uncurry (triangleIcc 0 1))
    (hB : ContinuousOn B.uncurry (triangleIcc 0 1)) {x d : ℝ} (hxd : (x, d) ∈ triangleIcc 0 1) :
    charVolterraStep f A x d - charVolterraStep f B x d =
      charVolterraStep f (fun u v ↦ A u v - B u v) x d := by
  have hxd' := mem_triangleIcc.1 hxd
  rw [charVolterraStep, charVolterraStep,
    ← intervalIntegral.integral_sub (intervalIntegrable_charStepInner_outer hf hA hxd)
      (intervalIntegrable_charStepInner_outer hf hB hxd)]
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_; rw [uIcc_of_le hxd'.2.2] at hξ
  have hξd : (ξ, d) ∈ triangleIcc 0 1 := mem_triangleIcc.2 ⟨hxd'.1, hxd'.2.1.trans hξ.1, hξ.2⟩
  dsimp only [charStepInner]
  rw [← intervalIntegral.integral_sub (intervalIntegrable_charStepInner hf hA hξd)
    (intervalIntegrable_charStepInner hf hB hξd)]
  exact intervalIntegral.integral_congr fun σ _ ↦ by ring

private def charIter (f G : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, d => G x d
  | n + 1, x, d => charVolterraStep f (charIter f G n) x d

private lemma continuousOn_charIter {f G : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hG : ContinuousOn G.uncurry (triangleIcc 0 1)) (n : ℕ) :
    ContinuousOn (charIter f G n).uncurry (triangleIcc 0 1) := by
  induction n with | zero => exact hG | succ _ ih => exact continuousOn_charVolterraStep hf ih

private lemma continuousOn_finset_range_sum {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → ℝ} {S : Set X} (hF : ∀ n, ContinuousOn (F n) S) (N : ℕ) :
    ContinuousOn (fun p ↦ ∑ n ∈ Finset.range N, F n p) S := by
  induction N with
  | zero => simpa using continuousOn_const
  | succ N ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hF N)

private lemma integral_sub_pow {d : ℝ} (n : ℕ) :
    ∫ σ in (0 : ℝ)..d, (d - σ) ^ n = d ^ (n + 1) / (n + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) d, sub_zero, sub_self,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma abs_charStepInner_pow_le {f Φ : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {ξ d A : ℝ}
    (hξd : (ξ, d) ∈ triangleIcc 0 1) (n : ℕ)
    (hΦ : ∀ σ ∈ Icc 0 d, |Φ (ξ - σ) (d - σ)| ≤ A * (d - σ) ^ n) :
    |charStepInner f Φ ξ d| ≤ M_f f * A * d ^ (n + 1) / (n + 1 : ℝ) := by
  have h' := mem_triangleIcc.1 hξd; have hM0 : 0 ≤ M_f f := M_f_nonneg hf
  have h_le : ∀ᵐ σ ∂volume, σ ∈ Ioc 0 d →
      ‖charF f ξ σ * Φ (ξ - σ) (d - σ)‖ ≤ M_f f * A * (d - σ) ^ n :=
    ae_of_all _ fun σ hσ ↦ by
      have hσ' := Ioc_subset_Icc_self hσ
      have h1 : (ξ, ξ - σ) ∈ triangleIcc 0 1 :=
        mem_triangleIcc.2 ⟨by linarith [hσ'.2, h'.2.1], by linarith [hσ'.1], h'.2.2⟩
      rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul (abs_le_M_f hf h1) (hΦ σ hσ') (abs_nonneg _) hM0
  have hbc : IntervalIntegrable (fun σ ↦ M_f f * A * (d - σ) ^ n) volume 0 d :=
    (continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.pow
      n)).intervalIntegrable_of_Icc h'.1
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le h'.1 h_le hbc
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_sub_pow] at hnorm
  exact hnorm.trans_eq (by ring)

private lemma abs_charIter_le {f G : ℝ → ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hC : ∀ p ∈ triangleIcc 0 1, |G p.1 p.2| ≤ C) (n : ℕ) :
    ∀ p ∈ triangleIcc 0 1,
      |charIter f G n p.1 p.2| ≤ C * (M_f f * p.2) ^ n / (n.factorial : ℝ) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0) (mem_triangleIcc.2 (by norm_num)))
  have hM0 : 0 ≤ M_f f := M_f_nonneg hf
  induction n with
  | zero => intro p hp; simpa [charIter] using hC p hp
  | succ n ih =>
    intro ⟨x, d⟩ hxd; rw [mem_triangleIcc] at hxd; dsimp only at hxd ⊢
    have hd0 : 0 ≤ d := hxd.1
    have h_inner : ∀ ξ ∈ Icc x 1, |charStepInner f (charIter f G n) ξ d| ≤
        C * (M_f f * d) ^ (n + 1) / ((n + 1).factorial : ℝ) := fun ξ hξ ↦ by
      have hξd : (ξ, d) ∈ triangleIcc 0 1 := mem_triangleIcc.2 ⟨hd0, hxd.2.1.trans hξ.1, hξ.2⟩
      have hst := abs_charStepInner_pow_le hf hξd n (A := C * M_f f ^ n / (n.factorial : ℝ))
        fun σ hσ ↦ by
          have h2 : (ξ - σ, d - σ) ∈ triangleIcc 0 1 := mem_triangleIcc.2
            ⟨by linarith [hσ.2], by linarith [hxd.2.1, hξ.1], by linarith [hξ.2, hσ.1]⟩
          exact (ih (ξ - σ, d - σ) h2).trans_eq (by dsimp only; rw [mul_pow]; ring)
      refine hst.trans_eq ?_; rw [Nat.factorial_succ]; push_cast; simp only [mul_pow, pow_succ]
      field_simp
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 1)
      (f := fun ξ ↦ charStepInner f (charIter f G n) ξ d)
      (C := C * (M_f f * d) ^ (n + 1) / ((n + 1).factorial : ℝ)) fun ξ hξ ↦ by
        rw [Real.norm_eq_abs]
        exact h_inner ξ (uIoc_subset_uIcc.trans (by rw [uIcc_of_le hxd.2.2]) hξ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxd.2.2)] at houter
    exact houter.trans ((mul_le_mul_of_nonneg_left (by linarith [hd0, hxd.2.1])
      (by positivity)).trans_eq (mul_one _))

private lemma abs_charIter_charG0_le {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) (n : ℕ) :
    ∀ p ∈ triangleIcc 0 1, |charIter f (charG0 f) n p.1 p.2| ≤
      M_f f * (1 - p.1) * (M_f f * p.2 * (1 - p.1 + p.2)) ^ n / (n.factorial : ℝ) := by
  have hM0 : 0 ≤ M_f f := M_f_nonneg hf
  induction n with
  | zero =>
    intro ⟨x, d⟩ hxd; rw [mem_triangleIcc] at hxd; dsimp only at hxd ⊢
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 1)
      (f := fun ξ ↦ charF f ξ d) (C := M_f f) fun ξ hξ ↦ by
        rw [Real.norm_eq_abs]
        have hξ' := uIoc_subset_uIcc.trans (by rw [uIcc_of_le hxd.2.2]) hξ
        exact abs_le_M_f hf (mem_triangleIcc_sub_iff.2
          (mem_triangleIcc.2 ⟨hxd.1, hxd.2.1.trans hξ'.1, hξ'.2⟩))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxd.2.2)] at hnorm
    simpa [charIter, charG0, abs_neg] using hnorm
  | succ n ih =>
    intro ⟨x, d⟩ hxd; rw [mem_triangleIcc] at hxd; dsimp only at hxd ⊢
    let K : ℝ := 1 - x + d; have hK0 : 0 ≤ K := by dsimp [K]; linarith [hxd.1, hxd.2.2]
    have h_inner : ∀ ξ ∈ Icc x 1, |charStepInner f (charIter f (charG0 f) n) ξ d| ≤
        M_f f * (M_f f * d * K) ^ (n + 1) / ((n + 1).factorial : ℝ) := fun ξ hξ ↦ by
      have hξd : (ξ, d) ∈ triangleIcc 0 1 := mem_triangleIcc.2 ⟨hxd.1, hxd.2.1.trans hξ.1, hξ.2⟩
      have hst := abs_charStepInner_pow_le hf hξd n
        (A := M_f f * (M_f f * K) ^ n * K / (n.factorial : ℝ)) fun σ hσ ↦ by
          have h2 : (ξ - σ, d - σ) ∈ triangleIcc 0 1 := mem_triangleIcc.2
            ⟨by linarith [hσ.2], by linarith [hxd.2.1, hξ.1], by linarith [hξ.2, hσ.1]⟩
          have hpow : (M_f f * (d - σ) * (1 - (ξ - σ) + (d - σ))) ^ n ≤
              (M_f f * (d - σ) * K) ^ n :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg hM0 (by linarith [hσ.2]))
              (by linarith [hξ.2, hσ.1, hσ.2])) (mul_le_mul_of_nonneg_left
                (by dsimp [K]; linarith [hξ.1]) (mul_nonneg hM0 (by linarith [hσ.2]))) n
          refine (ih (ξ - σ, d - σ) h2).trans ((div_le_div_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_left (by dsimp [K]; linarith [hξ.1, hσ.2]) hM0) hpow
            (pow_nonneg (mul_nonneg (mul_nonneg hM0 (by linarith [hσ.2]))
              (by linarith [hξ.2, hσ.1, hσ.2])) _) (mul_nonneg hM0 hK0))
            (Nat.cast_nonneg _)).trans_eq ?_)
          rw [mul_pow, mul_pow]; ring
      refine hst.trans_eq ?_; rw [Nat.factorial_succ]; push_cast; simp only [mul_pow, pow_succ]
      field_simp
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 1)
      (f := fun ξ ↦ charStepInner f (charIter f (charG0 f) n) ξ d)
      (C := M_f f * (M_f f * d * K) ^ (n + 1) / ((n + 1).factorial : ℝ)) fun ξ hξ ↦ by
        rw [Real.norm_eq_abs]
        exact h_inner ξ (uIoc_subset_uIcc.trans (by rw [uIcc_of_le hxd.2.2]) hξ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxd.2.2)] at houter
    exact houter.trans_eq (by ring)

private def charSeries (f G : ℝ → ℝ → ℝ) (x d : ℝ) : ℝ := ∑' n : ℕ, charIter f G n x d

private lemma abs_charIter_unif {f G : ℝ → ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hC : ∀ p ∈ triangleIcc 0 1, |G p.1 p.2| ≤ C) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) (n : ℕ) :
    |charIter f G n p.1 p.2| ≤ C * (M_f f) ^ n / (n.factorial : ℝ) := by
  have hp' := mem_triangleIcc.1 hp; have hM0 : 0 ≤ M_f f := M_f_nonneg hf
  refine (abs_charIter_le hf hC n p hp).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hM0 hp'.1)
    (mul_le_of_le_one_right hM0 (hp'.2.1.trans hp'.2.2)) n) ((abs_nonneg _).trans (hC p hp))

private lemma summable_exp_majorant (M C : ℝ) :
    Summable fun n : ℕ ↦ C * M ^ n / (n.factorial : ℝ) :=
  ((Real.summable_pow_div_factorial M).mul_left C).congr fun _ ↦ by ring

private lemma summable_charIter {f G : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hG : ContinuousOn G.uncurry (triangleIcc 0 1)) {x d : ℝ}
    (hxd : (x, d) ∈ triangleIcc 0 1) : Summable fun n ↦ charIter f G n x d := by
  obtain ⟨C, hC⟩ := (isCompact_triangleIcc 0 1).exists_bound_of_continuousOn hG
  exact Summable.of_norm_bounded (summable_exp_majorant (M_f f) C) fun n ↦ by
    rw [Real.norm_eq_abs]; exact abs_charIter_unif hf hC hxd n

private lemma tendstoUniformlyOn_charIter {f G : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hG : ContinuousOn G.uncurry (triangleIcc 0 1)) :
    TendstoUniformlyOn (fun N (p : ℝ × ℝ) ↦ ∑ n ∈ Finset.range N, charIter f G n p.1 p.2)
      (charSeries f G).uncurry atTop (triangleIcc 0 1) := by
  obtain ⟨C, hC⟩ := (isCompact_triangleIcc 0 1).exists_bound_of_continuousOn hG
  exact tendstoUniformlyOn_tsum_nat (summable_exp_majorant (M_f f) C) fun n p hp ↦ by
    rw [Real.norm_eq_abs]; exact abs_charIter_unif hf hC hp n

private lemma continuousOn_charSeries {f G : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hG : ContinuousOn G.uncurry (triangleIcc 0 1)) :
    ContinuousOn (charSeries f G).uncurry (triangleIcc 0 1) :=
  (tendstoUniformlyOn_charIter hf hG).continuousOn
    (Eventually.of_forall (continuousOn_finset_range_sum fun n ↦
      continuousOn_charIter hf hG n)).frequently

private lemma intervalIntegral_tsum_of_uniform_bound {s t : ℝ} {g : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (hg : ∀ n, ContinuousOn (g n) (uIcc s t)) (hu : Summable u)
    (hbound : ∀ n τ, τ ∈ uIcc s t → |g n τ| ≤ u n) :
    (∫ τ in s..t, ∑' n, g n τ) = ∑' n, ∫ τ in s..t, g n τ :=
  (intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ u n)
    (fun n ↦ ((hg n).aestronglyMeasurable measurableSet_Icc).mono_set uIoc_subset_uIcc)
    (fun n ↦ ae_of_all _ fun τ hτ ↦ by
      simpa [Real.norm_eq_abs] using hbound n τ (uIoc_subset_uIcc hτ))
    (ae_of_all _ fun _ _ ↦ hu) intervalIntegrable_const
    (ae_of_all _ fun τ hτ ↦ (Summable.of_norm_bounded hu fun n ↦ by
      simpa [Real.norm_eq_abs] using hbound n τ (uIoc_subset_uIcc hτ)).hasSum)).tsum_eq.symm

private lemma charSeries_eq_add_step {f G : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hG : ContinuousOn G.uncurry (triangleIcc 0 1)) {x d : ℝ}
    (hxd : (x, d) ∈ triangleIcc 0 1) :
    charSeries f G x d = G x d + charVolterraStep f (charSeries f G) x d := by
  have hsum := summable_charIter hf hG hxd
  rw [show charSeries f G x d = G x d + ∑' n : ℕ, charIter f G (n + 1) x d by
    rw [charSeries, hsum.tsum_eq_zero_add]; rfl]
  congr 1; obtain ⟨C, hC⟩ := (isCompact_triangleIcc 0 1).exists_bound_of_continuousOn hG
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0) (mem_triangleIcc.2 (by norm_num)))
  have hM0 : 0 ≤ M_f f := M_f_nonneg hf; have hxd' := mem_triangleIcc.1 hxd
  have hu : Summable fun n : ℕ ↦ (M_f f * C) * ((M_f f) ^ n / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (M_f f)).mul_left (M_f f * C)
  have hterm : ∀ n ξ, ξ ∈ Icc x 1 → ∀ σ ∈ Icc 0 d,
      |charF f ξ σ * charIter f G n (ξ - σ) (d - σ)| ≤
        M_f f * C * ((M_f f) ^ n / (n.factorial : ℝ)) := fun n ξ hξ σ hσ ↦ by
    have h1 : (ξ, ξ - σ) ∈ triangleIcc 0 1 :=
      mem_triangleIcc.2 ⟨by linarith [hσ.2, hxd'.2.1, hξ.1], by linarith [hσ.1], hξ.2⟩
    have h2 : (ξ - σ, d - σ) ∈ triangleIcc 0 1 := mem_triangleIcc.2
      ⟨by linarith [hσ.2], by linarith [hxd'.2.1, hξ.1], by linarith [hξ.2, hσ.1]⟩
    rw [abs_mul]
    exact (mul_le_mul (abs_le_M_f hf h1) (abs_charIter_unif hf hC h2 n)
      (abs_nonneg _) hM0).trans_eq (by ring)
  have hinner : ∀ ξ ∈ uIcc x 1,
      charStepInner f (charSeries f G) ξ d = ∑' n : ℕ, charStepInner f (charIter f G n) ξ d := by
    intro ξ hξ; rw [uIcc_of_le hxd'.2.2] at hξ
    have hcongr : charStepInner f (charSeries f G) ξ d =
        ∫ σ in (0 : ℝ)..d, ∑' n : ℕ, charF f ξ σ * charIter f G n (ξ - σ) (d - σ) :=
      intervalIntegral.integral_congr fun σ hσ ↦ by
        rw [uIcc_of_le hxd'.1] at hσ
        exact ((summable_charIter hf hG (mem_triangleIcc.2 ⟨by linarith [hσ.2],
          by linarith [hxd'.2.1, hξ.1], by linarith [hξ.2, hσ.1]⟩)).hasSum.mul_left _).tsum_eq.symm
    rw [hcongr]
    refine intervalIntegral_tsum_of_uniform_bound (fun n ↦ ?_) hu fun n σ hσ ↦
      hterm n ξ hξ σ (uIcc_of_le hxd'.1 ▸ hσ)
    rw [uIcc_of_le hxd'.1]
    exact ((continuousOn_charF hf).comp (continuous_const.prodMk continuous_id).continuousOn
      fun (σ : ℝ) (hσ : σ ∈ Icc 0 d) ↦
        mem_triangleIcc.2 ⟨hσ.1, hσ.2.trans (hxd'.2.1.trans hξ.1), hξ.2⟩).mul
      ((continuousOn_charIter hf hG n).comp ((continuous_const.sub continuous_id).prodMk
        (continuous_const.sub continuous_id)).continuousOn fun (σ : ℝ) (hσ : σ ∈ Icc 0 d) ↦
          mem_triangleIcc.2 ⟨sub_nonneg.2 hσ.2, sub_le_sub_right (hxd'.2.1.trans hξ.1) σ,
            (sub_le_self ξ hσ.1).trans hξ.2⟩)
  rw [show charVolterraStep f (charSeries f G) x d =
      ∫ ξ in x..1, ∑' n : ℕ, charStepInner f (charIter f G n) ξ d from
    intervalIntegral.integral_congr hinner]
  refine (intervalIntegral_tsum_of_uniform_bound (fun n ↦ ?_) hu fun n ξ hξ ↦ ?_).symm
  · rw [uIcc_of_le hxd'.2.2]
    exact (continuousOn_charStepInner_tri hf (continuousOn_charIter hf hG n)).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun (ξ : ℝ) (hξ : ξ ∈ Icc x 1) ↦ mem_triangleIcc.2 ⟨hxd'.1, hxd'.2.1.trans hξ.1, hξ.2⟩
  · rw [uIcc_of_le hxd'.2.2] at hξ
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := d)
      (f := fun σ ↦ charF f ξ σ * charIter f G n (ξ - σ) (d - σ))
      (C := M_f f * C * ((M_f f) ^ n / (n.factorial : ℝ))) fun σ hσ ↦ by
        rw [Real.norm_eq_abs]
        exact hterm n ξ hξ σ (uIoc_subset_uIcc.trans (by rw [uIcc_of_le hxd'.1]) hσ)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hxd'.1] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right (by positivity) (hxd'.2.1.trans hxd'.2.2))

private lemma eq_zero_of_charVolterraStep_eq {f Φ : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1))
    (hΦ : ContinuousOn Φ.uncurry (triangleIcc 0 1))
    (hfix : ∀ p ∈ triangleIcc 0 1, Φ p.1 p.2 = charVolterraStep f Φ p.1 p.2) :
    ∀ p ∈ triangleIcc 0 1, Φ p.1 p.2 = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_triangleIcc 0 1).exists_bound_of_continuousOn hΦ
  have hiter : ∀ n : ℕ, ∀ p ∈ triangleIcc 0 1, Φ p.1 p.2 = charIter f Φ n p.1 p.2 := fun n ↦ by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro ⟨x, d⟩ hxd; rw [hfix (x, d) hxd]
      refine intervalIntegral.integral_congr fun ξ hξ ↦
        intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [mem_triangleIcc] at hxd; rw [uIcc_of_le hxd.2.2] at hξ; rw [uIcc_of_le hxd.1] at hσ
      rw [ih (ξ - σ, d - σ) (mem_triangleIcc.2
        ⟨by linarith [hσ.2], by linarith [hxd.2.1, hξ.1], by linarith [hξ.2, hσ.1]⟩)]
  intro p hp
  have htend : Tendsto (fun n : ℕ ↦ C * (M_f f) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    simpa [mul_zero, mul_div_assoc] using
      (Real.summable_pow_div_factorial (M_f f)).tendsto_atTop_zero.const_mul C
  exact abs_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall fun n ↦ by rw [hiter n p hp]; exact abs_charIter_unif hf hC hp n))
    (abs_nonneg _))

end KernelConstruction

/-! ### 2. $C^1$ Regularity of the Characteristic Solution -/

section CharacteristicC1

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun x hx ↦ (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) hint

private def charFd (f : ℝ → ℝ → ℝ) (x d : ℝ) : ℝ :=
  -fderivWithin ℝ f.uncurry (triangleIcc 0 1) (x, x - d) (0, 1)

private lemma continuousOn_charFd {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) :
    ContinuousOn (charFd f).uncurry (triangleIcc 0 1) :=
  (((hf.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply
    continuousOn_const).comp
      (continuous_fst.prodMk (continuous_fst.sub continuous_snd)).continuousOn
      fun _ hp ↦ mem_triangleIcc_sub_iff.2 hp).neg

private lemma hasDerivWithinAt_charF_snd {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1))
    {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) ξ) :
    HasDerivWithinAt (fun σ ↦ charF f ξ σ) (charFd f ξ δ) (Icc 0 ξ) δ := by
  have hmem : ∀ σ ∈ Icc (0 : ℝ) ξ, (ξ, ξ - σ) ∈ triangleIcc 0 1 := fun σ hσ ↦
    mem_triangleIcc.2 ⟨by linarith [hσ.2], by linarith [hσ.1], hξ.2⟩
  have h2 : HasDerivWithinAt (fun σ : ℝ ↦ ξ - σ) (-1 : ℝ) (Icc 0 ξ) δ :=
    ((hasDerivWithinAt_const δ (Icc 0 ξ) ξ).sub (hasDerivWithinAt_id δ (Icc 0 ξ))).congr_deriv
      (by ring)
  have hline : HasDerivWithinAt (fun σ : ℝ ↦ (ξ, ξ - σ)) (-((0 : ℝ), (1 : ℝ))) (Icc 0 ξ) δ := by
    simpa using (hasDerivWithinAt_const δ (Icc 0 ξ) ξ).prodMk h2
  have hcomp :=
    (hf.differentiableOn one_ne_zero _ (hmem δ hδ)).hasFDerivWithinAt.comp_hasDerivWithinAt
      δ hline hmem
  refine hcomp.congr_deriv ?_
  change fderivWithin ℝ f.uncurry (triangleIcc 0 1) (ξ, ξ - δ) (-((0 : ℝ), (1 : ℝ))) = charFd f ξ δ
  rw [ContinuousLinearMap.map_neg]; rfl

private lemma continuousOn_charG1_rhs {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ charF f p.1 p.2 * charG0 f (p.1 - p.2) 0)
      (triangleIcc 0 1) :=
  (continuousOn_charF hf).mul ((continuousOn_charG0 hf).comp
    ((continuous_fst.sub continuous_snd).prodMk continuous_const).continuousOn
    fun p hp ↦ mem_triangleIcc.2 ⟨le_rfl, sub_nonneg.2 (mem_triangleIcc.1 hp).2.1,
      (sub_le_self p.1 (mem_triangleIcc.1 hp).1).trans (mem_triangleIcc.1 hp).2.2⟩)

private def charG1 (f : ℝ → ℝ → ℝ) (x d : ℝ) : ℝ :=
  (-∫ ξ in x..1, charFd f ξ d) + ∫ ξ in x..1, charF f ξ d * charG0 f (ξ - d) 0

private lemma continuousOn_charG1 {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) :
    ContinuousOn (charG1 f).uncurry (triangleIcc 0 1) :=
  (continuousOn_charOuter (continuousOn_charFd hf)).neg.add
    (continuousOn_charOuter (continuousOn_charG1_rhs hf.continuousOn))

private def Ktilde (f : ℝ → ℝ → ℝ) (x d : ℝ) : ℝ :=
  charG0 f x 0 + ∫ δ in (0 : ℝ)..d, charSeries f (charG1 f) x δ

private lemma continuousOn_Ktilde {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) :
    ContinuousOn (Ktilde f).uncurry (triangleIcc 0 1) := by
  let D := extTri (charSeries f (charG1 f)).uncurry
  have hD : Continuous D :=
    continuous_extTri (continuousOn_charSeries hf.continuousOn (continuousOn_charG1 hf))
  have hG0 : ContinuousOn (fun p : ℝ × ℝ ↦ charG0 f p.1 0) (triangleIcc 0 1) :=
    (continuousOn_charG0 hf.continuousOn).comp (continuous_fst.prodMk continuous_const).continuousOn
      fun p hp ↦ mem_triangleIcc.2
        ⟨le_rfl, (mem_triangleIcc.1 hp).1.trans (mem_triangleIcc.1 hp).2.1,
          (mem_triangleIcc.1 hp).2.2⟩
  have hI : Continuous fun p : ℝ × ℝ ↦ ∫ δ in (0 : ℝ)..p.2, D (p.1, δ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p δ ↦ D (p.1, δ))
      (hD.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
  refine (hG0.add hI.continuousOn).congr fun ⟨x, d⟩ hp ↦ ?_
  have hp' := mem_triangleIcc.1 hp; dsimp only [Function.uncurry, Ktilde] at hp' ⊢; congr 1
  refine intervalIntegral.integral_congr fun δ hδ ↦ ?_; rw [uIcc_of_le hp'.1] at hδ
  exact (extTri_eq (F := (charSeries f (charG1 f)).uncurry)
    (mem_triangleIcc.2 ⟨hδ.1, hδ.2.trans hp'.2.1, hp'.2.2⟩)).symm

private lemma integrableOn_of_continuousOn_Icc_prod {H : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hH : ContinuousOn H.uncurry (Icc a b ×ˢ Icc c d)) :
    IntegrableOn H.uncurry (uIoc a b ×ˢ uIoc c d) volume := by
  rw [uIoc_of_le hab, uIoc_of_le hcd]
  exact (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma Ktilde_eq_add_step {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {x d : ℝ}
    (hxd : (x, d) ∈ triangleIcc 0 1) :
    Ktilde f x d = charG0 f x d + charVolterraStep f (Ktilde f) x d := by
  have hf_cont := hf.continuousOn; have hG1_cont := continuousOn_charG1 hf
  let D := charSeries f (charG1 f); have hD_cont := continuousOn_charSeries hf_cont hG1_cont
  have hxd' := mem_triangleIcc.1 hxd; have hd0 : 0 ≤ d := hxd'.1; have hx1 : x ≤ 1 := hxd'.2.2
  have htri : ∀ δ ∈ Icc 0 d, ∀ ξ ∈ Icc x 1, (ξ, δ) ∈ triangleIcc 0 1 := fun δ hδ ξ hξ ↦
    mem_triangleIcc.2 ⟨hδ.1, hδ.2.trans (hxd'.2.1.trans hξ.1), hξ.2⟩
  let G2 : ℝ → ℝ → ℝ := fun δ ξ ↦ charF f ξ δ * charG0 f (ξ - δ) 0 + charStepInner f D ξ δ
  have hGA := continuousOn_charG1_rhs hf_cont
  have hG2_tri : ContinuousOn (fun p : ℝ × ℝ ↦ G2 p.2 p.1) (triangleIcc 0 1) :=
    hGA.add (continuousOn_charStepInner_tri hf_cont hD_cont)
  have hFd_cont : ContinuousOn (Function.uncurry fun δ ξ ↦ charFd f ξ δ) (Icc 0 d ×ˢ Icc x 1) :=
    (continuousOn_charFd hf).comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun p h ↦ htri p.1 h.1 p.2 h.2
  have hG2_cont : ContinuousOn G2.uncurry (Icc 0 d ×ˢ Icc x 1) :=
    hG2_tri.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p h ↦ htri p.1 h.1 p.2 h.2
  have int_0d : ∀ {u : ℝ → ℝ}, ContinuousOn u (Icc 0 d) → IntervalIntegrable u volume 0 d :=
    fun hu ↦ ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hd0 hu
  have int_x1 : ∀ {u : ℝ → ℝ}, ContinuousOn u (Icc x 1) → IntervalIntegrable u volume x 1 :=
    fun hu ↦ ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx1 hu
  have hterm1_int : IntervalIntegrable (fun δ ↦ -∫ ξ in x..1, charFd f ξ δ) volume 0 d :=
    int_0d ((continuousOn_charOuter (continuousOn_charFd hf)).neg.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun δ hδ ↦ htri δ hδ x (left_mem_Icc.2 hx1))
  have hterm2_int : IntervalIntegrable (fun δ ↦ ∫ ξ in x..1, G2 δ ξ) volume 0 d :=
    int_0d ((continuousOn_charOuter hG2_tri).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun δ hδ ↦ htri δ hδ x (left_mem_Icc.2 hx1))
  have hsplit_D : (∫ δ in (0 : ℝ)..d, D x δ) =
      (∫ δ in (0 : ℝ)..d, -∫ ξ in x..1, charFd f ξ δ) +
        ∫ δ in (0 : ℝ)..d, ∫ ξ in x..1, G2 δ ξ := by
    rw [← intervalIntegral.integral_add hterm1_int hterm2_int]
    refine intervalIntegral.integral_congr fun δ hδ ↦ ?_
    rw [uIcc_of_le hd0] at hδ; dsimp only [D, G2]
    have hxt := htri δ hδ x (left_mem_Icc.2 hx1)
    have hiA : IntervalIntegrable (fun ξ ↦ charF f ξ δ * charG0 f (ξ - δ) 0) volume x 1 :=
      int_x1 (hGA.comp (continuous_id.prodMk continuous_const).continuousOn
        fun ξ hξ ↦ htri δ hδ ξ hξ)
    rw [charSeries_eq_add_step hf_cont hG1_cont hxt, charG1, charVolterraStep, add_assoc,
      intervalIntegral.integral_add hiA
        (intervalIntegrable_charStepInner_outer hf_cont hD_cont hxt)]
  have hF_sl : ∀ δ ∈ Icc 0 d, ContinuousOn (fun ξ ↦ charF f ξ δ) (Icc x 1) := fun δ hδ ↦
    (continuousOn_charF hf_cont).comp (continuous_id.prodMk continuous_const).continuousOn
      fun ξ hξ ↦ htri δ hδ ξ hξ
  have hterm1_val : (∫ δ in (0 : ℝ)..d, -∫ ξ in x..1, charFd f ξ δ) =
      charG0 f x d - charG0 f x 0 := by
    rw [intervalIntegral.integral_neg, intervalIntegral_intervalIntegral_swap
      (integrableOn_of_continuousOn_Icc_prod hd0 hx1 hFd_cont)]
    have hftc : (∫ ξ in x..1, ∫ δ in (0 : ℝ)..d, charFd f ξ δ) =
        ∫ ξ in x..1, (charF f ξ d - charF f ξ 0) :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [uIcc_of_le hx1] at hξ
        have hd_sub : Icc (0 : ℝ) d ⊆ Icc 0 ξ := Icc_subset_Icc_right (hxd'.2.1.trans hξ.1)
        exact integral_eq_sub_of_hasDerivWithinAt_Icc hd0 ((continuousOn_charF hf_cont).comp
            (continuous_const.prodMk continuous_id).continuousOn fun σ hσ ↦ htri σ hσ ξ hξ)
          (fun δ hδ ↦ (hasDerivWithinAt_charF_snd hf ⟨hd0.trans (hxd'.2.1.trans hξ.1), hξ.2⟩
            (hd_sub hδ)).mono hd_sub)
          (int_0d (hFd_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hσ ↦ ⟨hσ, hξ⟩))
    rw [hftc, intervalIntegral.integral_sub (int_x1 (hF_sl d (right_mem_Icc.2 hd0)))
      (int_x1 (hF_sl 0 (left_mem_Icc.2 hd0)))]; simp only [charG0]; ring
  have hterm2_val : (∫ δ in (0 : ℝ)..d, ∫ ξ in x..1, G2 δ ξ) =
      charVolterraStep f (Ktilde f) x d := by
    rw [intervalIntegral_intervalIntegral_swap
      (integrableOn_of_continuousOn_Icc_prod hd0 hx1 hG2_cont)]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_; rw [uIcc_of_le hx1] at hξ
    have hiA : IntervalIntegrable (fun δ ↦ charF f ξ δ * charG0 f (ξ - δ) 0) volume 0 d :=
      int_0d (hGA.comp (continuous_const.prodMk continuous_id).continuousOn
        fun δ hδ ↦ htri δ hδ ξ hξ)
    have hiB : IntervalIntegrable (fun δ ↦ charStepInner f D ξ δ) volume 0 d := int_0d
      ((continuousOn_charStepInner_tri hf_cont hD_cont).comp
        (continuous_const.prodMk continuous_id).continuousOn fun δ hδ ↦ htri δ hδ ξ hξ)
    rw [intervalIntegral.integral_add hiA hiB]
    have htri_cont : ContinuousOn (Function.uncurry fun δ σ ↦ charF f ξ σ * D (ξ - σ) (δ - σ))
        (triangleIcc 0 d) :=
      ((continuousOn_charF hf_cont).comp (continuous_const.prodMk continuous_snd).continuousOn
        fun p hp ↦ mem_triangleIcc.2 ⟨(mem_triangleIcc.1 hp).1,
          (mem_triangleIcc.1 hp).2.1.trans ((mem_triangleIcc.1 hp).2.2.trans (hxd'.2.1.trans hξ.1)),
          hξ.2⟩).mul (hD_cont.comp ((continuous_const.sub continuous_snd).prodMk
            (continuous_fst.sub continuous_snd)).continuousOn fun p hp ↦ by
            have hp' := mem_triangleIcc.1 hp
            exact mem_triangleIcc.2 ⟨sub_nonneg.2 hp'.2.1,
              sub_le_sub_right (hp'.2.2.trans (hxd'.2.1.trans hξ.1)) p.2,
              (sub_le_self ξ hp'.1).trans hξ.2⟩)
    dsimp only [Function.uncurry, charStepInner]
    rw [intervalIntegral_triangular_swap hd0 htri_cont]
    have hshift : (∫ σ in (0 : ℝ)..d, ∫ δ in σ..d, charF f ξ σ * D (ξ - σ) (δ - σ)) =
        ∫ σ in (0 : ℝ)..d, charF f ξ σ * ∫ u in (0 : ℝ)..(d - σ), D (ξ - σ) u :=
      intervalIntegral.integral_congr fun σ _ ↦ by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u ↦ D (ξ - σ) u) σ, sub_self]
    have hiB' : IntervalIntegrable
        (fun σ ↦ charF f ξ σ * ∫ u in (0 : ℝ)..(d - σ), D (ξ - σ) u) volume 0 d := by
      have hI : Continuous fun σ : ℝ ↦ ∫ u in (0 : ℝ)..(d - σ), extTri D.uncurry (ξ - σ, u) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun σ u ↦ extTri D.uncurry (ξ - σ, u))
          ((continuous_extTri hD_cont).comp
            ((continuous_const.sub continuous_fst).prodMk continuous_snd))
          (continuous_const.sub continuous_id)
      refine int_0d ((((continuousOn_charF hf_cont).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun σ hσ ↦ htri σ hσ ξ hξ).mul hI.continuousOn).congr fun σ hσ ↦ ?_)
      congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (sub_nonneg.2 hσ.2)] at hu
      exact (extTri_eq (F := D.uncurry) (mem_triangleIcc.2
        ⟨hu.1, by linarith [hu.2, hxd'.2.1, hξ.1], by linarith [hξ.2, hσ.1]⟩)).symm
    rw [hshift, ← intervalIntegral.integral_add hiA hiB']
    exact intervalIntegral.integral_congr fun σ _ ↦ by dsimp only [Ktilde]; ring
  rw [Ktilde, hsplit_D, hterm1_val, hterm2_val]; ring

private lemma charSeries_eq_Ktilde {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) :
    ∀ p ∈ triangleIcc 0 1, charSeries f (charG0 f) p.1 p.2 = Ktilde f p.1 p.2 := by
  let K := charSeries f (charG0 f); let Φ : ℝ → ℝ → ℝ := fun x d ↦ K x d - Ktilde f x d
  have hf_cont := hf.continuousOn
  have hK_cont := continuousOn_charSeries hf_cont (continuousOn_charG0 hf_cont)
  have hKt_cont := continuousOn_Ktilde hf
  have hΦ_cont : ContinuousOn Φ.uncurry (triangleIcc 0 1) := hK_cont.sub hKt_cont
  have hfix : ∀ p ∈ triangleIcc 0 1, Φ p.1 p.2 = charVolterraStep f Φ p.1 p.2 := fun ⟨x, d⟩ hxd ↦ by
    have h1 := charSeries_eq_add_step hf_cont (continuousOn_charG0 hf_cont) hxd
    have h2 := Ktilde_eq_add_step hf hxd
    have hsub := charVolterraStep_sub hf_cont hK_cont hKt_cont hxd
    dsimp only [Φ] at hsub ⊢; linarith
  intro p hp
  exact sub_eq_zero.1 (eq_zero_of_charVolterraStep_eq hf_cont hΦ_cont hfix p hp)

private def charKx (f : ℝ → ℝ → ℝ) (x d : ℝ) : ℝ :=
  charF f x d - charStepInner f (charSeries f (charG0 f)) x d

private lemma continuousOn_charKx {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) :
    ContinuousOn (charKx f).uncurry (triangleIcc 0 1) :=
  (continuousOn_charF hf).sub
    (continuousOn_charStepInner_tri hf (continuousOn_charSeries hf (continuousOn_charG0 hf)))

private lemma hasDerivWithinAt_charSeries_fst {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    HasDerivWithinAt (fun t ↦ charSeries f (charG0 f) t p.2) (charKx f p.1 p.2)
      (Icc p.2 1) p.1 := by
  rcases p with ⟨x, d⟩; have hp' := mem_triangleIcc.1 hp; have hf_cont := hf.continuousOn
  let K := charSeries f (charG0 f)
  have hK_cont := continuousOn_charSeries hf_cont (continuousOn_charG0 hf_cont)
  let G : ℝ → ℝ := fun ξ ↦ charStepInner f K ξ d - charF f ξ d
  have hG_cont : ContinuousOn G (Icc d 1) :=
    ((continuousOn_charStepInner_tri hf_cont hK_cont).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun (ξ : ℝ) (hξ : ξ ∈ Icc d 1) ↦ mem_triangleIcc.2 ⟨hp'.1, hξ.1, hξ.2⟩).sub
      ((continuousOn_charF hf_cont).comp (continuous_id.prodMk continuous_const).continuousOn
        fun (ξ : ℝ) (hξ : ξ ∈ Icc d 1) ↦ mem_triangleIcc.2 ⟨hp'.1, hξ.1, hξ.2⟩)
  have hderiv := intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn
    (F := fun ξ _ ↦ G ξ) (Ft := fun _ _ ↦ 0) (hG_cont.comp continuousOn_fst fun _ h ↦ h.1)
    continuousOn_const (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _)
    (right_mem_Icc.2 (hp'.2.1.trans hp'.2.2)) ⟨hp'.2.1, hp'.2.2⟩
    eventually_mem_nhdsWithin (hasDerivWithinAt_id x (Icc d 1))
  have heq : ∀ t ∈ Icc d 1, K t d = ∫ ξ in t..1, G ξ := fun t ht ↦ by
    have htd : (t, d) ∈ triangleIcc 0 1 := mem_triangleIcc.2 ⟨hp'.1, ht.1, ht.2⟩
    have hi1 := intervalIntegrable_charStepInner_outer hf_cont hK_cont htd
    have hi2 : IntervalIntegrable (fun ξ ↦ charF f ξ d) volume t 1 :=
      ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht.2
        ((continuousOn_charF hf_cont).comp (continuous_id.prodMk continuous_const).continuousOn
          fun (ξ : ℝ) (hξ : ξ ∈ Icc t 1) ↦ mem_triangleIcc.2 ⟨hp'.1, ht.1.trans hξ.1, hξ.2⟩)
    rw [intervalIntegral.integral_sub hi1 hi2]
    dsimp only [K]; rw [charSeries_eq_add_step hf_cont (continuousOn_charG0 hf_cont) htd]
    simp only [charG0, charVolterraStep]; ring
  rw [show -G x * 1 + ∫ _ in x..1, (0 : ℝ) = charKx f x d by
    simp only [intervalIntegral.integral_zero, add_zero, mul_one, neg_sub, G]; rfl] at hderiv
  exact hderiv.congr (fun t ht ↦ heq t ht) (heq x ⟨hp'.2.1, hp'.2.2⟩)

private lemma hasDerivWithinAt_charSeries_snd {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    HasDerivWithinAt (fun s ↦ charSeries f (charG0 f) p.1 s)
      (charSeries f (charG1 f) p.1 p.2) (Icc 0 p.1) p.2 := by
  rcases p with ⟨x, d⟩; have hp' := mem_triangleIcc.1 hp
  let D := charSeries f (charG1 f)
  have hD_slice : ContinuousOn (fun σ ↦ D x σ) (Icc 0 x) :=
    (continuousOn_charSeries hf.continuousOn (continuousOn_charG1 hf)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun (σ : ℝ) (hσ : σ ∈ Icc 0 x) ↦ mem_triangleIcc.2 ⟨hσ.1, hσ.2, hp'.2.2⟩
  have hderiv : HasDerivWithinAt (fun s ↦ charG0 f x 0 + ∫ σ in (0 : ℝ)..s, D x σ)
      (D x d) (Icc 0 x) d :=
    ((intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      (F := fun σ _ ↦ D x σ) (Ft := fun _ _ ↦ 0)
      (hD_slice.comp continuousOn_fst fun _ h ↦ h.1) continuousOn_const
      (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _) (left_mem_Icc.2 (hp'.1.trans hp'.2.1))
      ⟨hp'.1, hp'.2.1⟩ eventually_mem_nhdsWithin (hasDerivWithinAt_id d (Icc 0 x))).const_add
      (charG0 f x 0)).congr_deriv (by simp)
  exact hderiv.congr
    (fun s hs ↦ charSeries_eq_Ktilde hf (x, s) (mem_triangleIcc.2 ⟨hs.1, hs.2, hp'.2.2⟩))
    (charSeries_eq_Ktilde hf (x, d) hp)

private lemma mvt_seg_bound {φ φ' : ℝ → ℝ} {a b x₀ x c η : ℝ}
    (hsub : uIcc x₀ x ⊆ Icc a b) (hd : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hb : ∀ t ∈ uIcc x₀ x, |φ' t - c| ≤ η) : |φ x - φ x₀ - c * (x - x₀)| ≤ η * |x - x₀| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ φ t - c * t) (f' := fun t ↦ φ' t - c) (s := uIcc x₀ x) (C := η)
    (fun t ht ↦ ((hd t (hsub ht)).mono hsub).sub
      (((hasDerivAt_id' t).hasDerivWithinAt.const_mul c).congr_deriv (mul_one _)))
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hb t ht)
    (convex_uIcc x₀ x) left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs, show (φ x - c * x) - (φ x₀ - c * x₀) =
    φ x - φ x₀ - c * (x - x₀) by ring] using hmvt

private lemma hasFDerivWithinAt_triangleIcc_of_partials' {F Fx Fy : ℝ × ℝ → ℝ}
    (hFx : ContinuousOn Fx (triangleIcc 0 1)) (hFy : ContinuousOn Fy (triangleIcc 0 1))
    (hd1 : ∀ p ∈ triangleIcc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ F (t, p.2)) (Fx p) (Icc p.2 1) p.1)
    (hd2 : ∀ p ∈ triangleIcc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ F (p.1, s)) (Fy p) (Icc 0 p.1) p.2)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ triangleIcc 0 1) :
    HasFDerivWithinAt F
      (Fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Fy p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (triangleIcc 0 1) p₀ := by
  rcases p₀ with ⟨x₀, y₀⟩; have hp₀_tri := hp₀; rw [mem_triangleIcc] at hp₀
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hFx_d⟩ := Metric.continuousOn_iff.1 hFx (x₀, y₀) hp₀_tri (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hFy_d⟩ := Metric.continuousOn_iff.1 hFy (x₀, y₀) hp₀_tri (ε / 2) (half_pos hε)
  refine Metric.mem_nhdsWithin_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨x, y⟩ ⟨hp_dist, hxy⟩
  change ‖F (x, y) - F (x₀, y₀) - (Fx (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Fy (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((x, y) - (x₀, y₀))‖ ≤ ε * ‖(x, y) - (x₀, y₀)‖
  rw [mem_triangleIcc] at hxy; rw [Metric.mem_ball] at hp_dist
  have hnorm_p : max |x - x₀| |y - y₀| < min δ₁ δ₂ := by
    simpa [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] using hp_dist
  rw [Real.norm_eq_abs, show (Fx (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Fy (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((x, y) - (x₀, y₀)) =
      Fx (x₀, y₀) * (x - x₀) + Fy (x₀, y₀) * (y - y₀) from by simp [smul_eq_mul] ]
  have hmvt_x : ∀ y' ∈ Icc (0 : ℝ) 1, y' ≤ x₀ → y' ≤ x → |y' - y₀| ≤ |y - y₀| →
      |F (x, y') - F (x₀, y') - Fx (x₀, y₀) * (x - x₀)| ≤ (ε / 2) * |x - x₀| :=
    fun y' hy' hy'x₀ hy'x hy'₀ ↦
      let hsub : uIcc x₀ x ⊆ Icc y' 1 := uIcc_subset_Icc ⟨hy'x₀, hp₀.2.2⟩ ⟨hy'x, hxy.2.2⟩
      mvt_seg_bound (φ := fun t ↦ F (t, y')) (φ' := fun t ↦ Fx (t, y')) hsub
        (fun t ht ↦ hd1 (t, y') (mem_triangleIcc.2 ⟨hy'.1, ht.1, ht.2⟩)) fun t ht ↦
        (hFx_d (t, y') (mem_triangleIcc.2 ⟨hy'.1, (hsub ht).1, (hsub ht).2⟩) (by
          simpa [Prod.dist_eq, Real.dist_eq] using max_lt
            ((abs_sub_left_of_mem_uIcc ht).trans_lt
              ((le_max_left _ _).trans_lt (hnorm_p.trans_le (min_le_left _ _))))
            (hy'₀.trans_lt ((le_max_right _ _).trans_lt (hnorm_p.trans_le (min_le_left _ _)))))).le
  have hmvt_y : ∀ x' ∈ Icc (0 : ℝ) 1, y₀ ≤ x' → y ≤ x' → |x' - x₀| ≤ |x - x₀| →
      |F (x', y) - F (x', y₀) - Fy (x₀, y₀) * (y - y₀)| ≤ (ε / 2) * |y - y₀| :=
    fun x' hx' hy₀x' hyx' hx'₀ ↦
      let hsub : uIcc y₀ y ⊆ Icc 0 x' := uIcc_subset_Icc ⟨hp₀.1, hy₀x'⟩ ⟨hxy.1, hyx'⟩
      mvt_seg_bound (φ := fun s ↦ F (x', s)) (φ' := fun s ↦ Fy (x', s)) hsub
        (fun s hs ↦ hd2 (x', s) (mem_triangleIcc.2 ⟨hs.1, hs.2, hx'.2⟩)) fun s hs ↦
        (hFy_d (x', s) (mem_triangleIcc.2 ⟨(hsub hs).1, (hsub hs).2, hx'.2⟩) (by
          simpa [Prod.dist_eq, Real.dist_eq] using max_lt
            (hx'₀.trans_lt ((le_max_left _ _).trans_lt (hnorm_p.trans_le (min_le_right _ _))))
            ((abs_sub_left_of_mem_uIcc hs).trans_lt
              ((le_max_right _ _).trans_lt (hnorm_p.trans_le (min_le_right _ _)))))).le
  have htri : ∀ a b : ℝ, |a| ≤ (ε / 2) * |x - x₀| → |b| ≤ (ε / 2) * |y - y₀| →
      |a + b| ≤ ε * ‖(x, y) - (x₀, y₀)‖ := fun a b ha hb ↦ by
    have hxn : |x - x₀| ≤ ‖(x, y) - (x₀, y₀)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hyn : |y - y₀| ≤ ‖(x, y) - (x₀, y₀)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    linarith [(abs_add_le a b).trans (add_le_add ha hb),
      mul_le_mul_of_nonneg_left hxn (half_pos hε).le,
      mul_le_mul_of_nonneg_left hyn (half_pos hε).le]
  by_cases hy₀x : y₀ ≤ x
  · rw [show F (x, y) - F (x₀, y₀) - (Fx (x₀, y₀) * (x - x₀) + Fy (x₀, y₀) * (y - y₀)) =
      (F (x, y₀) - F (x₀, y₀) - Fx (x₀, y₀) * (x - x₀)) +
        (F (x, y) - F (x, y₀) - Fy (x₀, y₀) * (y - y₀)) by ring]
    exact htri _ _ (hmvt_x y₀ ⟨hp₀.1, hp₀.2.1.trans hp₀.2.2⟩ hp₀.2.1 hy₀x (by simp))
      (hmvt_y x ⟨hxy.1.trans hxy.2.1, hxy.2.2⟩ hy₀x hxy.2.1 le_rfl)
  · have hyx₀ : y ≤ x₀ := by linarith [hxy.2.1]
    rw [show F (x, y) - F (x₀, y₀) - (Fx (x₀, y₀) * (x - x₀) + Fy (x₀, y₀) * (y - y₀)) =
      (F (x, y) - F (x₀, y) - Fx (x₀, y₀) * (x - x₀)) +
        (F (x₀, y) - F (x₀, y₀) - Fy (x₀, y₀) * (y - y₀)) by ring]
    exact htri _ _ (hmvt_x y ⟨hxy.1, hxy.2.1.trans hxy.2.2⟩ hyx₀ hxy.2.1 le_rfl)
      (hmvt_y x₀ ⟨hp₀.1.trans hp₀.2.1, hp₀.2.2⟩ hp₀.2.1 hyx₀ (by simp))

private lemma hasFDerivWithinAt_charSeries_charG0 {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    HasFDerivWithinAt (charSeries f (charG0 f)).uncurry
      (charKx f p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        charSeries f (charG1 f) p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (triangleIcc 0 1) p :=
  hasFDerivWithinAt_triangleIcc_of_partials' (continuousOn_charKx hf.continuousOn)
    (continuousOn_charSeries hf.continuousOn (continuousOn_charG1 hf))
    (fun _ hq ↦ hasDerivWithinAt_charSeries_fst hf hq)
    (fun _ hq ↦ hasDerivWithinAt_charSeries_snd hf hq) hp

private lemma contDiffOn_one_charSeries_charG0 {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) :
    ContDiffOn ℝ 1 (charSeries f (charG0 f)).uncurry (triangleIcc 0 1) := by
  have hKx := continuousOn_charKx hf.continuousOn
  have hKd := continuousOn_charSeries hf.continuousOn (continuousOn_charG1 hf)
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num]
  refine contDiffOn_succ_of_fderivWithin
    (fun p hp ↦ (hasFDerivWithinAt_charSeries_charG0 hf hp).differentiableWithinAt)
    (fun h ↦ by simp at h) ?_
  rw [contDiffOn_zero]
  refine ((hKx.smul (continuousOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
    (hKd.smul (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr fun p hp ↦ ?_
  rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply']
  exact (hasFDerivWithinAt_charSeries_charG0 hf hp).fderivWithin
    (uniqueDiffOn_triangleIcc zero_lt_one p hp)

end CharacteristicC1

/-! ### 3. Hyperbolic Backstepping Kernel $k(x, y)$ and Theorem 1 -/

section HyperbolicKernelSection

/-- The hyperbolic backstepping kernel $k(x, y)$ solving the Goursat PDE
(`eq:hyperbolicKernelCond1`, `eq:hyperbolicKernelCond2`) on $\mathcal{T}$, constructed in
characteristic coordinates $(x, x - y)$. -/
def hyperbolicKernel (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  charSeries f (charG0 f) x (x - y)

private def charMap : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma charMap_apply (p : ℝ × ℝ) : charMap p = (p.1, p.1 - p.2) := by simp [charMap]

/-- Joint continuity of `hyperbolicKernel f` on $\mathcal{T}$ assuming only $f \in C(\mathcal{T})$.
-/
theorem continuousOn_hyperbolicKernel {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) :
    ContinuousOn (hyperbolicKernel f).uncurry (triangleIcc 0 1) :=
  (continuousOn_charSeries hf (continuousOn_charG0 hf)).comp
    (continuous_fst.prodMk (continuous_fst.sub continuous_snd)).continuousOn
    fun _ hp ↦ mem_triangleIcc_sub_iff.2 hp

/-- $C^1(\mathcal{T})$ regularity of `hyperbolicKernel f` when $f \in C^1(\mathcal{T})$. -/
theorem contDiffOn_one_hyperbolicKernel {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) :
    ContDiffOn ℝ 1 (hyperbolicKernel f).uncurry (triangleIcc 0 1) :=
  ((contDiffOn_one_charSeries_charG0 hf).comp charMap.contDiff.contDiffOn
    fun _ hp ↦ by rw [charMap_apply]; exact mem_triangleIcc_sub_iff.2 hp).congr fun _ _ ↦ rfl

/-- Characteristic Volterra integral equation satisfied by `hyperbolicKernel f` on $\mathcal{T}$. -/
theorem hyperbolicKernel_eq {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    hyperbolicKernel f p.1 p.2 =
      (-∫ ξ in p.1..1, f ξ (ξ - (p.1 - p.2))) +
        ∫ ξ in p.1..1, ∫ σ in (0 : ℝ)..(p.1 - p.2),
          f ξ (ξ - σ) * hyperbolicKernel f (ξ - σ) (ξ - p.1 + p.2) := by
  rcases p with ⟨x, y⟩
  rw [hyperbolicKernel, charSeries_eq_add_step hf (continuousOn_charG0 hf)
    (mem_triangleIcc_sub_iff.2 hp), charG0, charVolterraStep]
  congr 1
  refine intervalIntegral.integral_congr fun ξ _ ↦ intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp only [charF, hyperbolicKernel]; congr 2; ring

/-- Boundary condition $k(1, y) = 0$ for `hyperbolicKernel f` on $[0, 1]$. -/
theorem hyperbolicKernel_bc {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    hyperbolicKernel f 1 y = 0 := by
  have hmem : (1, y) ∈ triangleIcc 0 1 := mem_triangleIcc.2 ⟨hy.1, hy.2, le_rfl⟩
  simp [hyperbolicKernel_eq hf hmem]

/-- Goursat PDE satisfied by `hyperbolicKernel f` on $\mathcal{T}$. -/
theorem hyperbolicKernel_pde {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    fderivWithin ℝ (hyperbolicKernel f).uncurry (triangleIcc 0 1) p (1, 0) +
      fderivWithin ℝ (hyperbolicKernel f).uncurry (triangleIcc 0 1) p (0, 1) =
      f p.1 p.2 - ∫ η in p.2..p.1, f p.1 η * hyperbolicKernel f η p.2 := by
  rcases p with ⟨x, y⟩
  have hfd_K := hasFDerivWithinAt_charSeries_charG0 hf (mem_triangleIcc_sub_iff.2 hp)
  have hfd_k : HasFDerivWithinAt (hyperbolicKernel f).uncurry
      ((charKx f x (x - y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        charSeries f (charG1 f) x (x - y) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L charMap)
      (triangleIcc 0 1) (x, y) :=
    (hfd_K.comp (x, y) charMap.hasFDerivWithinAt fun _ hq ↦ by
      rw [charMap_apply]; exact mem_triangleIcc_sub_iff.2 hq).congr (fun _ _ ↦ rfl) rfl
  rw [hfd_k.fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one (x, y) hp)]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, charMap_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_zero, zero_sub, mul_one,
    mul_zero, mul_neg, zero_add, add_neg_cancel_right]
  rw [charKx, charF, sub_sub_cancel, charStepInner]; congr 1
  have hc := intervalIntegral.integral_comp_sub_left
    (fun η ↦ f x η * hyperbolicKernel f η y) x (a := (0 : ℝ)) (b := x - y)
  simp only [sub_zero, sub_sub_cancel] at hc; rw [← hc]
  exact intervalIntegral.integral_congr fun σ _ ↦ by
    simp only [charF, hyperbolicKernel]; congr 2; ring

/-- Existence part of Theorem 1 (`thm:kernelBound`, L183-188): for $f \in C^1(\mathcal{T})$,
`hyperbolicKernel f` satisfies `IsHyperbolicKernelPDE f (hyperbolicKernel f)`. -/
theorem hyperbolicKernel_spec {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) :
    IsHyperbolicKernelPDE f (hyperbolicKernel f) :=
  ⟨contDiffOn_one_hyperbolicKernel hf, fun _ hp ↦ hyperbolicKernel_pde hf hp,
    fun _ hy ↦ hyperbolicKernel_bc hf.continuousOn hy⟩

/-- Uniqueness of solutions to `IsHyperbolicKernelPDE f k` on $\mathcal{T}$. -/
theorem eq_hyperbolicKernel_of_pde {f k : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) (hk : IsHyperbolicKernelPDE f k) :
    ∀ p ∈ triangleIcc 0 1, k p.1 p.2 = hyperbolicKernel f p.1 p.2 := by
  let K' : ℝ → ℝ → ℝ := fun x d ↦ k x (x - d)
  have hK'_cont : ContinuousOn K'.uncurry (triangleIcc 0 1) :=
    hk.c1.continuousOn.comp (continuous_fst.prodMk (continuous_fst.sub continuous_snd)).continuousOn
      fun _ hp ↦ mem_triangleIcc_sub_iff.2 hp
  have hK'_eq : ∀ p ∈ triangleIcc 0 1,
      K' p.1 p.2 = charG0 f p.1 p.2 + charVolterraStep f K' p.1 p.2 := fun ⟨x, d⟩ hxd ↦ by
    have hxd' := mem_triangleIcc.1 hxd
    have hmem : ∀ ξ ∈ Icc x 1, (ξ, ξ - d) ∈ triangleIcc 0 1 := fun ξ hξ ↦
      mem_triangleIcc.2 ⟨by linarith [hxd'.2.1, hξ.1], by linarith [hxd'.1], hξ.2⟩
    have h_sl : MapsTo (fun ξ ↦ (ξ, d)) (Icc x 1) (triangleIcc 0 1) := fun ξ hξ ↦
      mem_triangleIcc.2 ⟨hxd'.1, hxd'.2.1.trans hξ.1, hξ.2⟩
    have hd_slice : ∀ ξ ∈ Icc x 1, HasDerivWithinAt (fun t ↦ K' t d)
        (charF f ξ d - charStepInner f K' ξ d) (Icc x 1) ξ := fun ξ hξ ↦ by
      have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, t - d)) ((1 : ℝ), (1 : ℝ)) (Icc x 1) ξ :=
        (hasDerivWithinAt_id ξ (Icc x 1)).prodMk ((hasDerivWithinAt_id ξ (Icc x 1)).sub_const d)
      refine ((hk.c1.differentiableOn one_ne_zero _ (hmem ξ hξ)).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt ξ hline hmem).congr_deriv ?_
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add,
        hk.pde (ξ, ξ - d) (hmem ξ hξ)]
      simp only [charF, charStepInner]; congr 1
      have hc := intervalIntegral.integral_comp_sub_left (fun η ↦ f ξ η * k η (ξ - d)) ξ
        (a := (0 : ℝ)) (b := d)
      simp only [sub_zero] at hc; rw [← hc]
      exact intervalIntegral.integral_congr fun σ _ ↦ by
        simp [K', show ξ - σ - (d - σ) = ξ - d by ring]
    have hF_sl : ContinuousOn (fun ξ ↦ charF f ξ d) (Icc x 1) :=
      (continuousOn_charF hf.continuousOn).comp (continuous_id.prodMk continuous_const).continuousOn
        h_sl
    have hS_sl : ContinuousOn (fun ξ ↦ charStepInner f K' ξ d) (Icc x 1) :=
      (continuousOn_charStepInner_tri hf.continuousOn hK'_cont).comp
        (continuous_id.prodMk continuous_const).continuousOn h_sl
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hxd'.2.2
      (hK'_cont.comp (continuous_id.prodMk continuous_const).continuousOn h_sl)
      hd_slice ((hF_sl.sub hS_sl).intervalIntegrable_of_Icc hxd'.2.2)
    have hbc : K' 1 d = 0 := hk.bc (1 - d) ⟨by linarith [hxd'.2.1, hxd'.2.2], by linarith [hxd'.1]⟩
    dsimp only [Function.comp_apply, Function.uncurry, id] at hftc
    rw [hbc, zero_sub, intervalIntegral.integral_sub
      (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hxd'.2.2 hF_sl)
      (intervalIntegrable_charStepInner_outer hf.continuousOn hK'_cont hxd)] at hftc
    change K' x d = charG0 f x d + charVolterraStep f K' x d
    simp only [charG0, charVolterraStep]; linarith [hftc]
  let K := charSeries f (charG0 f)
  have hK_cont := continuousOn_charSeries hf.continuousOn (continuousOn_charG0 hf.continuousOn)
  let Φ : ℝ → ℝ → ℝ := fun x d ↦ K' x d - K x d
  have hfix : ∀ p ∈ triangleIcc 0 1, Φ p.1 p.2 = charVolterraStep f Φ p.1 p.2 := fun ⟨x, d⟩ hxd ↦ by
    have h1 := hK'_eq (x, d) hxd
    have h2 := charSeries_eq_add_step hf.continuousOn (continuousOn_charG0 hf.continuousOn) hxd
    have hsub := charVolterraStep_sub hf.continuousOn hK'_cont hK_cont hxd
    dsimp only [Φ] at hsub ⊢; linarith
  have hΦ_cont : ContinuousOn Φ.uncurry (triangleIcc 0 1) := hK'_cont.sub hK_cont
  intro ⟨x, y⟩ hxy
  rw [show k x y = K' x (x - y) by simp [K'], hyperbolicKernel]
  exact sub_eq_zero.1 (eq_zero_of_charVolterraStep_eq hf.continuousOn hΦ_cont hfix
    (x, x - y) (mem_triangleIcc_sub_iff.2 hxy))

/-- **Theorem 1 (existence & uniqueness)** (`thm:kernelBound`, L183-188): for
$f \in C^1(\mathcal{T})$, there exists a unique $C^1(\mathcal{T})$ solution to
`IsHyperbolicKernelPDE f k` on $\mathcal{T}$, given canonically by `hyperbolicKernel f`. -/
theorem existsUnique_hyperbolicKernel {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) :
    IsHyperbolicKernelPDE f (hyperbolicKernel f) ∧
      ∀ k : ℝ → ℝ → ℝ, IsHyperbolicKernelPDE f k →
        ∀ p ∈ triangleIcc 0 1, k p.1 p.2 = hyperbolicKernel f p.1 p.2 :=
  ⟨hyperbolicKernel_spec hf, fun _ hk ↦ eq_hyperbolicKernel_of_pde hf hk⟩

/-- **Theorem 1 (sharp bound, erratum repaired)** (`eq:hyperbolicKernelBound`, L186):
$|k(x, y)| \le M_f (1 - x) \exp(M_f (x - y)(1 - y))$ for all $(x, y) \in \mathcal{T}$. -/
theorem hyperbolicKernel_abs_le {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    |hyperbolicKernel f p.1 p.2| ≤
      M_f f * (1 - p.1) * Real.exp (M_f f * (p.1 - p.2) * (1 - p.2)) := by
  rcases p with ⟨x, y⟩; have hxd := mem_triangleIcc_sub_iff.2 hp
  have hsum := summable_charIter hf (continuousOn_charG0 hf) hxd
  calc |∑' n : ℕ, charIter f (charG0 f) n x (x - y)|
      ≤ ∑' n : ℕ, |charIter f (charG0 f) n x (x - y)| := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, M_f f * (1 - x) * ((M_f f * (x - y) * (1 - y)) ^ n / (n.factorial : ℝ)) := by
        refine hsum.norm.tsum_le_tsum (fun n ↦ ?_)
          ((Real.summable_pow_div_factorial _).mul_left (M_f f * (1 - x)))
        have hle := abs_charIter_charG0_le hf n (x, x - y) hxd
        dsimp only at hle; rw [show 1 - x + (x - y) = 1 - y by ring] at hle
        simpa [Real.norm_eq_abs, mul_div_assoc] using hle
    _ = M_f f * (1 - x) * Real.exp (M_f f * (x - y) * (1 - y)) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Uniform exponential bound from Theorem 1: $|k(x, y)| \le M_f \exp(M_f)$ on $\mathcal{T}$. -/
theorem hyperbolicKernel_abs_le_exp {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    |hyperbolicKernel f p.1 p.2| ≤ M_f f * Real.exp (M_f f) := by
  have hp' := mem_triangleIcc.1 hp; have hM0 : 0 ≤ M_f f := M_f_nonneg hf
  have h1 : (p.1 - p.2) * (1 - p.2) ≤ 1 := by nlinarith [hp'.1, hp'.2.1, hp'.2.2]
  exact (hyperbolicKernel_abs_le hf hp).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (by linarith [hp'.1, hp'.2.1]) hM0)
    (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (mul_nonneg hM0 zero_le_one)).trans_eq
    (by ring))

end HyperbolicKernelSection

/-! ### 4. Inverse Backstepping Kernel $l(x, y)$ and Properties -/

section HyperbolicInvKernelSection

/-- The hyperbolic inverse backstepping kernel $l(x, y)$ defined as the Volterra resolvent of
`hyperbolicKernel f` on $\mathcal{T}$. -/
def hyperbolicInvKernel (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  scalarVolterraResolvent (hyperbolicKernel f) x y

/-- Function-level definitional formula for `hyperbolicInvKernel`. -/
theorem hyperbolicInvKernel_def (f : ℝ → ℝ → ℝ) :
    hyperbolicInvKernel f = scalarVolterraResolvent (hyperbolicKernel f) := by rfl

/-- Pointwise definitional formula for `hyperbolicInvKernel`. -/
@[simp, grind =]
theorem hyperbolicInvKernel_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    hyperbolicInvKernel f x y = scalarVolterraResolvent (hyperbolicKernel f) x y := by rfl

/-- Joint continuity of `hyperbolicInvKernel f` on $\mathcal{T}$. -/
theorem continuousOn_hyperbolicInvKernel {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) :
    ContinuousOn (hyperbolicInvKernel f).uncurry (triangleIcc 0 1) :=
  continuousOn_scalarVolterraResolvent (continuousOn_hyperbolicKernel hf)

/-- $C^1(\mathcal{T})$ regularity of `hyperbolicInvKernel f` when $f \in C^1(\mathcal{T})$. -/
theorem contDiffOn_one_hyperbolicInvKernel {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) :
    ContDiffOn ℝ 1 (hyperbolicInvKernel f).uncurry (triangleIcc 0 1) :=
  contDiffOn_one_scalarVolterraResolvent zero_lt_one (contDiffOn_one_hyperbolicKernel hf)

/-- Right Volterra resolvent identity (`eq:hyperbolicKernelProp`, L203):
$l(x, y) = k(x, y) + \int_y^x k(x, \eta)\,l(\eta, y)\,d\eta$ on $\mathcal{T}$. -/
theorem hyperbolicInvKernel_eq {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    hyperbolicInvKernel f p.1 p.2 = hyperbolicKernel f p.1 p.2 +
      ∫ η in p.2..p.1, hyperbolicKernel f p.1 η * hyperbolicInvKernel f η p.2 :=
  eq_add_of_sub_eq' (scalarVolterraResolvent_sub_eq_right (continuousOn_hyperbolicKernel hf) hp)

/-- Left Volterra resolvent identity (`eq:hyperbolicKernelProp`, L203):
$l(x, y) = k(x, y) + \int_y^x l(x, \eta)\,k(\eta, y)\,d\eta$ on $\mathcal{T}$. -/
theorem hyperbolicInvKernel_eq_left {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    hyperbolicInvKernel f p.1 p.2 = hyperbolicKernel f p.1 p.2 +
      ∫ η in p.2..p.1, hyperbolicInvKernel f p.1 η * hyperbolicKernel f η p.2 :=
  eq_add_of_sub_eq' (scalarVolterraResolvent_sub_eq_left (continuousOn_hyperbolicKernel hf) hp)

/-- Exponential bound (`eq:hyperbolicInvBound`, L208):
$|l(x, y)| \le M_f e^{M_f} \exp(M_f e^{M_f}(x - y))$ on $\mathcal{T}$. -/
theorem hyperbolicInvKernel_abs_le_of_bound {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    |hyperbolicInvKernel f p.1 p.2| ≤
      M_f f * Real.exp (M_f f) * Real.exp (M_f f * Real.exp (M_f f) * (p.1 - p.2)) :=
  abs_scalarVolterraResolvent_le (continuousOn_hyperbolicKernel hf)
    (fun _ hq ↦ hyperbolicKernel_abs_le_exp hf hq) hp

/-- Uniform bound (`eq:hyperbolicInvBound1`, L212):
$|l(x, y)| \le M_f e^{M_f} \exp(M_f e^{M_f})$ on $\mathcal{T}$. -/
theorem hyperbolicInvKernel_abs_le {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    |hyperbolicInvKernel f p.1 p.2| ≤
      M_f f * Real.exp (M_f f) * Real.exp (M_f f * Real.exp (M_f f)) := by
  have hp' := mem_triangleIcc.1 hp
  have hM0 : 0 ≤ M_f f * Real.exp (M_f f) := mul_nonneg (M_f_nonneg hf) (Real.exp_pos _).le
  exact (hyperbolicInvKernel_abs_le_of_bound hf hp).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_of_le_one_right hM0 (by linarith [hp'.1, hp'.2.2]))) hM0)

/-- Boundary condition $l(1, y) = 0$ for `hyperbolicInvKernel f` on $[0, 1]$. -/
theorem hyperbolicInvKernel_bc {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    hyperbolicInvKernel f 1 y = 0 := by
  have h1 := hyperbolicInvKernel_eq hf (p := (1, y)) (mem_triangleIcc.2 ⟨hy.1, hy.2, le_rfl⟩)
  have hzero : ∫ η in y..1, hyperbolicKernel f 1 η * hyperbolicInvKernel f η y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun η hη ↦ by
      rw [uIcc_of_le hy.2] at hη
      rw [hyperbolicKernel_bc hf ⟨hy.1.trans hη.1, hη.2⟩, zero_mul], intervalIntegral.integral_zero]
  dsimp only at h1; rw [h1, hyperbolicKernel_bc hf hy, zero_add, hzero]

private lemma continuousOn_tri_mul_integral {A B : ℝ → ℝ → ℝ}
    (hA : ContinuousOn A.uncurry (triangleIcc 0 1))
    (hB : ContinuousOn B.uncurry (triangleIcc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ η in p.2..p.1, A p.1 η * B η p.2) (triangleIcc 0 1) := by
  let Ae := extTri A.uncurry; let Be := extTri B.uncurry
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p η ↦ Ae (p.1, η) * Be (η, p.2)
  have hF : Continuous F.uncurry :=
    ((continuous_extTri hA).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      ((continuous_extTri hB).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have h1 : Continuous fun p : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..p.1, F p η :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..p.2, F p η :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF continuous_snd
  refine (h1.sub h2).continuousOn.congr fun ⟨x, y⟩ hxy ↦ ?_
  have hxy' := mem_triangleIcc.1 hxy; dsimp only [F] at hxy' ⊢
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun η ↦ Ae (x, η) * Be (η, y)) volume a b :=
    fun _ _ ↦ ((continuous_extTri hA).comp (continuous_const.prodMk continuous_id) |>.mul
      ((continuous_extTri hB).comp (continuous_id.prodMk continuous_const)))
      |>.continuousOn.intervalIntegrable
  change ∫ η in y..x, A x η * B η y =
    (∫ η in (0 : ℝ)..x, Ae (x, η) * Be (η, y)) - ∫ η in (0 : ℝ)..y, Ae (x, η) * Be (η, y)
  rw [intervalIntegral.integral_interval_sub_left (hint 0 x) (hint 0 y)]
  refine intervalIntegral.integral_congr fun η hη ↦ ?_; rw [uIcc_of_le hxy'.2.1] at hη
  exact congrArg₂ (· * ·)
    (extTri_eq (F := A.uncurry) (mem_triangleIcc.2 ⟨hxy'.1.trans hη.1, hη.2, hxy'.2.2⟩)).symm
    (extTri_eq (F := B.uncurry) (mem_triangleIcc.2 ⟨hxy'.1, hη.1, hη.2.trans hxy'.2.2⟩)).symm

private def triDirSum (K : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ K.uncurry (triangleIcc 0 1) p (1, 0) +
    fderivWithin ℝ K.uncurry (triangleIcc 0 1) p (0, 1)

private lemma continuousOn_triDirSum {K : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K.uncurry (triangleIcc 0 1)) :
    ContinuousOn (triDirSum K) (triangleIcc 0 1) :=
  have hfd := hK.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl
  (hfd.clm_apply continuousOn_const).add (hfd.clm_apply continuousOn_const)

private lemma hasDerivWithinAt_tri_shift {K : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K.uncurry (triangleIcc 0 1)) {x y T s : ℝ}
    (hxy : (x, y) ∈ triangleIcc 0 1) (hxT : x + T ≤ 1) (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun σ ↦ K (x + σ) (y + σ)) (triDirSum K (x + s, y + s)) (Icc 0 T) s := by
  have hxy' := mem_triangleIcc.1 hxy
  have hmem : ∀ σ ∈ Icc (0 : ℝ) T, (x + σ, y + σ) ∈ triangleIcc 0 1 := fun σ hσ ↦
    mem_triangleIcc.2 ⟨by linarith [hxy'.1, hσ.1], by linarith [hxy'.2.1], by linarith [hσ.2, hxT]⟩
  have hline : HasDerivWithinAt (fun σ : ℝ ↦ (x + σ, y + σ)) ((1 : ℝ), (1 : ℝ)) (Icc 0 T) s :=
    ((hasDerivWithinAt_id s (Icc 0 T)).const_add x).prodMk
      ((hasDerivWithinAt_id s (Icc 0 T)).const_add y)
  refine ((hK.differentiableOn one_ne_zero _ (hmem s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt
    s hline hmem).congr_deriv ?_
  change fderivWithin ℝ K.uncurry (triangleIcc 0 1) (x + s, y + s) ((1 : ℝ), (1 : ℝ)) =
    triDirSum K (x + s, y + s)
  rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add]; rfl

private lemma triDirSum_inv_sub_eq {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {x y : ℝ}
    (hxy : (x, y) ∈ triangleIcc 0 1) (hx1 : x < 1) :
    triDirSum (hyperbolicInvKernel f) (x, y) =
      f x y + ∫ η in y..x, hyperbolicInvKernel f x η * f η y := by
  let k := hyperbolicKernel f; let l := hyperbolicInvKernel f
  have hk_c1 := contDiffOn_one_hyperbolicKernel hf
  have hl_c1 := contDiffOn_one_hyperbolicInvKernel hf
  have hk_cont := hk_c1.continuousOn; have hl_cont := hl_c1.continuousOn
  have hDk_cont := continuousOn_triDirSum hk_c1; have hDl_cont := continuousOn_triDirSum hl_c1
  have hxy' := mem_triangleIcc.1 hxy
  have hvol_eq : ∀ ξ ∈ Icc y x,
      triDirSum l (ξ, y) - volterraLowerIntegral k y (fun τ ↦ triDirSum l (τ, y)) ξ =
        f ξ y := by
    intro ξ hξ; let T : ℝ := 1 - ξ; have hT : 0 < T := by linarith [hξ.2]
    have hξ_tri : (ξ, y) ∈ triangleIcc 0 1 := mem_triangleIcc.2 ⟨hxy'.1, hξ.1, hξ.2.trans hxy'.2.2⟩
    have hmem_k : MapsTo (fun τ ↦ (ξ, τ)) (Icc y ξ) (triangleIcc 0 1) := fun τ hτ ↦
      mem_triangleIcc.2 ⟨hxy'.1.trans hτ.1, hτ.2, by linarith [hξ.2]⟩
    have hmem_l : MapsTo (fun τ ↦ (τ, y)) (Icc y ξ) (triangleIcc 0 1) := fun τ hτ ↦
      mem_triangleIcc.2 ⟨hxy'.1, hτ.1, hτ.2.trans (by linarith [hξ.2])⟩
    have hk_map : MapsTo (fun q : ℝ × ℝ ↦ (ξ + q.2, q.1 + q.2)) (Icc y ξ ×ˢ Icc 0 T)
        (triangleIcc 0 1) := fun q hq ↦ mem_triangleIcc.2
      ⟨by linarith [hxy'.1, hq.1.1, hq.2.1], by linarith [hq.1.2], by linarith [hq.2.2]⟩
    have hl_map : MapsTo (fun q : ℝ × ℝ ↦ (q.1 + q.2, y + q.2)) (Icc y ξ ×ˢ Icc 0 T)
        (triangleIcc 0 1) := fun q hq ↦ mem_triangleIcc.2
      ⟨by linarith [hxy'.1, hq.2.1], by linarith [hq.1.1], by linarith [hq.1.2, hq.2.2]⟩
    have hk_s : Continuous fun q : ℝ × ℝ ↦ (ξ + q.2, q.1 + q.2) := by fun_prop
    have hl_s : Continuous fun q : ℝ × ℝ ↦ (q.1 + q.2, y + q.2) := by fun_prop
    let F : ℝ → ℝ → ℝ := fun τ s ↦ k (ξ + s) (τ + s) * l (τ + s) (y + s)
    let Ft : ℝ → ℝ → ℝ := fun τ s ↦ triDirSum k (ξ + s, τ + s) * l (τ + s) (y + s) +
      k (ξ + s) (τ + s) * triDirSum l (τ + s, y + s)
    have hInt_d := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn (F := F) (Ft := Ft)
      ((hk_cont.comp hk_s.continuousOn hk_map).mul (hl_cont.comp hl_s.continuousOn hl_map))
      (((hDk_cont.comp hk_s.continuousOn hk_map).mul (hl_cont.comp hl_s.continuousOn hl_map)).add
        ((hk_cont.comp hk_s.continuousOn hk_map).mul (hDl_cont.comp hl_s.continuousOn hl_map)))
      (fun τ hτ s hs ↦ ((hasDerivWithinAt_tri_shift hk_c1 (hmem_k hτ)
          (le_of_eq (add_sub_cancel ξ 1)) hs).mul
        (hasDerivWithinAt_tri_shift hl_c1 (hmem_l hτ) (by linarith [hτ.2, hξ.2]) hs)).congr_deriv
        (by ring))
      (left_mem_Icc.2 hT.le) (eventually_nhdsWithin_of_forall fun _ _ ↦ left_mem_Icc.2 hξ.1)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ right_mem_Icc.2 hξ.1)
      (hasDerivWithinAt_const 0 (Icc 0 T) y) (hasDerivWithinAt_const 0 (Icc 0 T) ξ)
    have heq_on : EqOn (fun s ↦ k (ξ + s) (y + s) + ∫ τ in y..ξ, F τ s)
        (fun s ↦ hyperbolicInvKernel f (ξ + s) (y + s)) (Icc 0 T) := fun s hs ↦ by
      have hid := hyperbolicInvKernel_eq hf.continuousOn (p := (ξ + s, y + s))
        (mem_triangleIcc.2 ⟨by linarith [hxy'.1, hs.1], by linarith [hξ.1], by linarith [hs.2]⟩)
      dsimp only at hid
      change k (ξ + s) (y + s) + ∫ τ in y..ξ, F τ s = hyperbolicInvKernel f (ξ + s) (y + s)
      rw [hid, intervalIntegral.integral_comp_add_right
        (fun η ↦ k (ξ + s) η * l η (y + s)) s (a := y) (b := ξ)]
    have hdl_eq := (uniqueDiffOn_Icc hT 0 (left_mem_Icc.2 hT.le)).eq_deriv _
      ((hasDerivWithinAt_tri_shift hl_c1 hξ_tri (le_of_eq (add_sub_cancel ξ 1))
        (left_mem_Icc.2 hT.le)).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq_on)
        (heq_on (left_mem_Icc.2 hT.le)))
      ((hasDerivWithinAt_tri_shift hk_c1 hξ_tri (le_of_eq (add_sub_cancel ξ 1))
        (left_mem_Icc.2 hT.le)).add hInt_d)
    simp only [add_zero, mul_zero, sub_zero, Ft] at hdl_eq
    have hf_sl : ContinuousOn (fun τ ↦ f ξ τ) (Icc y ξ) :=
      hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmem_k
    have hk_sl : ContinuousOn (fun τ ↦ k τ y) (Icc y ξ) :=
      hk_cont.comp (continuous_id.prodMk continuous_const).continuousOn hmem_l
    have hl_sl : ContinuousOn (fun τ ↦ l τ y) (Icc y ξ) :=
      hl_cont.comp (continuous_id.prodMk continuous_const).continuousOn hmem_l
    have int_yx : ∀ {u : ℝ → ℝ}, ContinuousOn u (Icc y ξ) → IntervalIntegrable u volume y ξ :=
      fun hu ↦ ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hξ.1 hu
    have hi1 : IntervalIntegrable (fun τ ↦ triDirSum k (ξ, τ) * l τ y) volume y ξ :=
      int_yx ((hDk_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmem_k).mul hl_sl)
    have hi2 : IntervalIntegrable (fun τ ↦ k ξ τ * triDirSum l (τ, y)) volume y ξ := int_yx
      ((hk_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmem_k).mul
        (hDl_cont.comp (continuous_id.prodMk continuous_const).continuousOn hmem_l))
    rw [intervalIntegral.integral_add hi1 hi2] at hdl_eq
    have hi_fl : IntervalIntegrable (fun τ ↦ f ξ τ * l τ y) volume y ξ := int_yx (hf_sl.mul hl_sl)
    have hi_tl : IntervalIntegrable (fun τ ↦ (∫ η in τ..ξ, f ξ η * k η τ) * l τ y) volume y ξ :=
      int_yx (((continuousOn_tri_mul_integral hf.continuousOn hk_cont).comp
        (continuous_const.prodMk continuous_id).continuousOn hmem_k).mul hl_sl)
    have hDk_int : (∫ τ in y..ξ, triDirSum k (ξ, τ) * l τ y) =
        (∫ τ in y..ξ, f ξ τ * l τ y) - ∫ τ in y..ξ, (∫ η in τ..ξ, f ξ η * k η τ) * l τ y := by
      rw [← intervalIntegral.integral_sub hi_fl hi_tl]
      exact intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hξ.1] at hτ
        have hpde : triDirSum k (ξ, τ) = f ξ τ - ∫ η in τ..ξ, f ξ η * k η τ :=
          hyperbolicKernel_pde hf (hmem_k hτ)
        rw [hpde]; ring
    have hg_tri : ContinuousOn (Function.uncurry fun η τ ↦ f ξ η * k η τ * l τ y)
        (triangleIcc y ξ) :=
      ((hf.continuousOn.comp (continuous_const.prodMk continuous_fst).continuousOn
        fun q hq ↦ mem_triangleIcc.2 ⟨hxy'.1.trans ((mem_triangleIcc.1 hq).1.trans
          (mem_triangleIcc.1 hq).2.1), (mem_triangleIcc.1 hq).2.2, by linarith [hξ.2]⟩).mul
        (hk_cont.mono fun q hq ↦ mem_triangleIcc.2 ⟨hxy'.1.trans (mem_triangleIcc.1 hq).1,
          (mem_triangleIcc.1 hq).2.1, (mem_triangleIcc.1 hq).2.2.trans (by linarith [hξ.2])⟩)).mul
        (hl_cont.comp (continuous_snd.prodMk continuous_const).continuousOn
          fun q hq ↦ mem_triangleIcc.2 ⟨hxy'.1, (mem_triangleIcc.1 hq).1,
            ((mem_triangleIcc.1 hq).2.1.trans (mem_triangleIcc.1 hq).2.2).trans
              (by linarith [hξ.2])⟩)
    have hswap : (∫ τ in y..ξ, (∫ η in τ..ξ, f ξ η * k η τ) * l τ y) =
        ∫ η in y..ξ, f ξ η * ∫ τ in y..η, k η τ * l τ y := by
      rw [show (∫ τ in y..ξ, (∫ η in τ..ξ, f ξ η * k η τ) * l τ y) =
          ∫ τ in y..ξ, ∫ η in τ..ξ, f ξ η * k η τ * l τ y from
        intervalIntegral.integral_congr fun τ _ ↦ (intervalIntegral.integral_mul_const _ _).symm,
        ← intervalIntegral_triangular_swap hξ.1 hg_tri]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    have hiB : IntervalIntegrable (fun η ↦ f ξ η * ∫ τ in y..η, k η τ * l τ y) volume y ξ :=
      int_yx (hf_sl.mul ((continuousOn_tri_mul_integral hk_cont hl_cont).comp
        (continuous_id.prodMk continuous_const).continuousOn hmem_l))
    have hi_fk : IntervalIntegrable (fun η ↦ f ξ η * k η y) volume y ξ :=
      int_yx (hf_sl.mul hk_sl)
    have hcancel : (∫ τ in y..ξ, f ξ τ * l τ y) -
        (∫ η in y..ξ, f ξ η * ∫ τ in y..η, k η τ * l τ y) - ∫ η in y..ξ, f ξ η * k η y = 0 := by
      rw [← intervalIntegral.integral_sub hi_fl hiB,
        ← intervalIntegral.integral_sub (hi_fl.sub hiB) hi_fk,
        intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun η hη ↦ by
          rw [uIcc_of_le hξ.1] at hη
          have h_id := hyperbolicInvKernel_eq hf.continuousOn (hmem_l hη); dsimp only at h_id
          rw [show f ξ η * l η y - f ξ η * (∫ τ in y..η, k η τ * l τ y) - f ξ η * k η y =
              f ξ η * (l η y - k η y - ∫ τ in y..η, k η τ * l τ y) by ring,
            show l η y - k η y - ∫ τ in y..η, k η τ * l τ y = 0 by linarith [h_id], mul_zero],
        intervalIntegral.integral_zero]
    have hpde_k : triDirSum k (ξ, y) = f ξ y - ∫ η in y..ξ, f ξ η * k η y :=
      hyperbolicKernel_pde hf hξ_tri
    rw [hdl_eq, hpde_k, hDk_int, hswap, volterraLowerIntegral_apply]; linarith [hcancel]
  have hsol := eq_add_volterraLowerIntegral_of_eq_sub (u := fun ξ ↦ triDirSum l (ξ, y))
    (w := fun ξ ↦ f ξ y)
    (hk_cont.mono fun _ hq ↦ mem_triangleIcc.2 ⟨hxy'.1.trans (mem_triangleIcc.1 hq).1,
      (mem_triangleIcc.1 hq).2.1, (mem_triangleIcc.1 hq).2.2.trans hxy'.2.2⟩)
    (hDl_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun ξ hξ ↦ mem_triangleIcc.2 ⟨hxy'.1, hξ.1, hξ.2.trans hxy'.2.2⟩)
    (fun ξ hξ ↦ (hvol_eq ξ hξ).symm) (x := x) ⟨hxy'.2.1, le_rfl⟩
  rw [hsol, volterraLowerIntegral_apply]; rfl

/-- Goursat-resolvent PDE satisfied by `hyperbolicInvKernel f` on $\mathcal{T}$:
$l_x(x, y) + l_y(x, y) = f(x, y) + \int_y^x l(x, \eta)\,f(\eta, y)\,d\eta$. -/
theorem hyperbolicInvKernel_pde {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) :
    fderivWithin ℝ (hyperbolicInvKernel f).uncurry (triangleIcc 0 1) p (1, 0) +
      fderivWithin ℝ (hyperbolicInvKernel f).uncurry (triangleIcc 0 1) p (0, 1) =
      f p.1 p.2 + ∫ η in p.2..p.1, hyperbolicInvKernel f p.1 η * f η p.2 := by
  let l := hyperbolicInvKernel f; have hl_c1 := contDiffOn_one_hyperbolicInvKernel hf
  rcases mem_triangleIcc.1 hp with ⟨y0, hyx, hx1⟩
  rcases lt_or_eq_of_le hx1 with hx_lt | hx_eq
  · exact triDirSum_inv_sub_eq hf hp hx_lt
  · let rhs : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 + ∫ η in q.2..q.1, l q.1 η * f η q.2
    have hrhs_cont : ContinuousOn rhs (triangleIcc 0 1) :=
      hf.continuousOn.add (continuousOn_tri_mul_integral hl_c1.continuousOn hf.continuousOn)
    let seq : ℕ → ℝ × ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2), min p.2 (1 - 1 / ((n : ℝ) + 2)))
    have hseq_mem : ∀ n : ℕ, seq n ∈ triangleIcc 0 1 ∧ (seq n).1 < 1 := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hn.le
      exact ⟨mem_triangleIcc.2 ⟨le_min y0 (sub_nonneg.2 hle), min_le_right _ _,
        by dsimp [seq]; linarith [one_div_pos.2 hn]⟩, sub_lt_self 1 (one_div_pos.2 hn)⟩
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [Nat.cast_add]; ring
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h0
    have htn : Tendsto seq atTop (𝓝[triangleIcc 0 1] p) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq (by
        rw [show p = (1, p.2) from Prod.ext hx_eq rfl]
        exact h1.prodMk_nhds (by simpa [min_eq_left (hyx.trans hx_eq.le)] using
          (tendsto_const_nhds (x := p.2)).min h1)) (Eventually.of_forall fun n ↦ (hseq_mem n).1)
    exact tendsto_nhds_unique (((continuousOn_triDirSum hl_c1) p hp).tendsto.comp htn)
      (((hrhs_cont p hp).tendsto.comp htn).congr fun n ↦
        (triDirSum_inv_sub_eq hf (hseq_mem n).1 (hseq_mem n).2).symm)

/-- First spatial partial derivative of `hyperbolicInvKernel f` along the boundary $x = 1$:
$l_x(1, y) = f(1, y)$ for all $y \in [0, 1]$. -/
theorem hyperbolicInvKernel_fderivWithin_fst_at_one {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    fderivWithin ℝ (hyperbolicInvKernel f).uncurry (triangleIcc 0 1) (1, y) (1, 0) = f 1 y := by
  have h1y : (1, y) ∈ triangleIcc 0 1 := mem_triangleIcc.2 ⟨hy.1, hy.2, le_rfl⟩
  have hpde := hyperbolicInvKernel_pde hf h1y
  have hsnd_d := ((contDiffOn_one_hyperbolicInvKernel hf).differentiableOn one_ne_zero _
    h1y).hasFDerivWithinAt.comp_hasDerivWithinAt y
    ((hasDerivWithinAt_const y (Icc 0 1) (1 : ℝ)).prodMk (hasDerivWithinAt_id y (Icc 0 1)))
    fun η hη ↦ mem_triangleIcc.2 ⟨hη.1, hη.2, le_rfl⟩
  have hsnd_zero : fderivWithin ℝ (hyperbolicInvKernel f).uncurry (triangleIcc 0 1) (1, y) (0, 1) =
      0 := (uniqueDiffOn_Icc zero_lt_one y hy).eq_deriv _
    (hsnd_d.congr (fun η hη ↦ (hyperbolicInvKernel_bc hf.continuousOn hη).symm)
      (hyperbolicInvKernel_bc hf.continuousOn hy).symm)
    (hasDerivWithinAt_const y (Icc 0 1) (0 : ℝ))
  have hint_zero : ∫ η in y..1, hyperbolicInvKernel f 1 η * f η y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun η hη ↦ by
      rw [uIcc_of_le hy.2] at hη
      rw [hyperbolicInvKernel_bc hf.continuousOn ⟨hy.1.trans hη.1, hη.2⟩, zero_mul],
      intervalIntegral.integral_zero]
  rw [hsnd_zero, hint_zero, add_zero, add_zero] at hpde; exact hpde

end HyperbolicInvKernelSection

/-! ### 5. Observer Gain, MHE Filter Kernel $\theta$, and Backstepping Operators -/

section GainThetaAndOperators

/-- Continuity of `hyperbolicObsGain g (hyperbolicKernel f)` on $[0, 1]$. -/
theorem continuousOn_hyperbolicObsGain {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ContinuousOn (hyperbolicObsGain g (hyperbolicKernel f)) (Icc (0 : ℝ) 1) :=
  (hg.sub ((continuousOn_hyperbolicKernel hf).comp
    (continuous_id.prodMk continuous_const).continuousOn
    fun x hx ↦ mem_triangleIcc.2 ⟨le_rfl, hx.1, hx.2⟩)).congr fun _ _ ↦ by
    simp [Function.comp_apply, hyperbolicObsGain_apply]

/-- $C^1([0, 1])$ regularity of `hyperbolicObsGain g (hyperbolicKernel f)`
(`eq:hyperbolicObsGain`). -/
theorem contDiffOn_one_hyperbolicObsGain {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (hyperbolicObsGain g (hyperbolicKernel f)) (Icc (0 : ℝ) 1) :=
  (hg.sub ((contDiffOn_one_hyperbolicKernel hf).comp (contDiffOn_id.prodMk contDiffOn_const)
    fun x hx ↦ mem_triangleIcc.2 ⟨le_rfl, hx.1, hx.2⟩)).congr fun _ _ ↦ by
    simp [Function.comp_apply, hyperbolicObsGain_apply]

/-- Continuity of the MHE filter kernel `hyperbolicTheta` on $[0, 1]$. -/
theorem continuousOn_hyperbolicTheta {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ContinuousOn
      (hyperbolicTheta (hyperbolicObsGain g (hyperbolicKernel f)) (hyperbolicInvKernel f))
      (Icc (0 : ℝ) 1) :=
  have hp1 := continuousOn_hyperbolicObsGain hf hg
  (hp1.add (continuousOn_volterraLowerIntegral (continuousOn_hyperbolicInvKernel hf) hp1)).congr
    fun _ _ ↦ by simp only [Pi.add_apply, hyperbolicTheta_apply]

/-- $C^1([0, 1])$ regularity of `hyperbolicTheta` (`eq:hyperbolicExplicit2`, L281). -/
theorem contDiffOn_one_hyperbolicTheta {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1
      (hyperbolicTheta (hyperbolicObsGain g (hyperbolicKernel f)) (hyperbolicInvKernel f))
      (Icc (0 : ℝ) 1) :=
  have hp1 := contDiffOn_one_hyperbolicObsGain hf hg
  (hp1.add (contDiffOn_one_volterraLowerIntegral zero_lt_one
    (contDiffOn_one_hyperbolicInvKernel hf) hp1.continuousOn)).congr
    fun _ _ ↦ by simp only [hyperbolicTheta_apply]

/-- Forward-to-inverse Volterra relation on $C([0, 1])$:
if $w = u + V_l u$, then $u = w - V_k w$. -/
theorem hyperbolic_volterra_eq_sub_of_eq_add {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1))
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, w x = u x + volterraLowerIntegral (hyperbolicInvKernel f) 0 u x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    u x = w x - volterraLowerIntegral (hyperbolicKernel f) 0 w x :=
  eq_sub_volterraLowerIntegral_of_eq_add (continuousOn_hyperbolicKernel hf) hu heq hx

/-- Inverse-to-forward Volterra relation on $C([0, 1])$:
if $u = w - V_k w$, then $w = u + V_l u$. -/
theorem hyperbolic_volterra_eq_add_of_eq_sub {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {u w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    (heq : ∀ x ∈ Icc (0 : ℝ) 1, u x = w x - volterraLowerIntegral (hyperbolicKernel f) 0 w x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    w x = u x + volterraLowerIntegral (hyperbolicInvKernel f) 0 u x :=
  eq_add_volterraLowerIntegral_of_eq_sub (continuousOn_hyperbolicKernel hf) hw heq hx

/-- $C^1([0, 1])$ regularity preservation for the inverse backstepping operator
$w \mapsto w - V_k w$. -/
theorem contDiffOn_one_sub_volterra_k {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (fun x ↦ w x - volterraLowerIntegral (hyperbolicKernel f) 0 w x)
      (Icc (0 : ℝ) 1) :=
  hw.sub (contDiffOn_one_volterraLowerIntegral zero_lt_one (contDiffOn_one_hyperbolicKernel hf)
    hw.continuousOn)

/-- $C^1([0, 1])$ regularity preservation for the forward backstepping operator
$u \mapsto u + V_l u$. -/
theorem contDiffOn_one_add_volterra_l {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (fun x ↦ u x + volterraLowerIntegral (hyperbolicInvKernel f) 0 u x)
      (Icc (0 : ℝ) 1) :=
  hu.add (contDiffOn_one_volterraLowerIntegral zero_lt_one (contDiffOn_one_hyperbolicInvKernel hf)
    hu.continuousOn)

end GainThetaAndOperators

end Papers.arxiv_2401_02516

end
