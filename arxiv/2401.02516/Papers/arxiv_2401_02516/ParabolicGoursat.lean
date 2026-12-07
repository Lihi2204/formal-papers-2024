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

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_02516.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2401_02516.ParabolicGoursatHelpers
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Parabolic Goursat PDE Solver on Characteristic Coordinates (`arXiv:2401.02516`)

Generalized $C^2((-1/4, 5/4)^2)$ Goursat solver via Picard iteration in characteristic coordinates
$(\xi, \eta) = (x + y, x - y)$ for $K_{xx} - K_{yy} = (\mu_1(x) + \mu_2(y)) K$, together with
the sharp Picard a priori bound $|k(x, y)| \le \bar{\lambda} \mathrm{e}^{2\bar{\lambda} x}$ on
$\mathcal{T} = \{(x, y) : 0 \le y \le x \le 1\}$, supporting Theorem 4 and the dual inverse kernel
PDE in `Papers.arxiv_2401_02516.ParabolicKernel`.

## Main declarations

* `Papers.arxiv_2401_02516.goursatSquare`, `Papers.arxiv_2401_02516.isOpen_goursatSquare`,
  `Papers.arxiv_2401_02516.triangleIcc_subset_goursatSquare`,
  `Papers.arxiv_2401_02516.goursatSquarePullback`,
  `Papers.arxiv_2401_02516.goursatSquarePullback_props`,
  `Papers.arxiv_2401_02516.fderivWithin_second_triangleIcc_eq_partial`,
  `Papers.arxiv_2401_02516.goursatKernel_sharp_bound`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`, Section III):
  * Characteristic Picard iteration, $C^2(\mathcal{T})$ regularity, and sharp bound
    `\label{eq:parabolicKernelBound}` (L389-395).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ContDiff ENNReal Interval Real

/-! ### 1. Characteristic Picard Goursat Solver on `(-3, 3)^2` -/

section GoursatSolver

private def goursatBox : Set (ℝ × ℝ) := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3

private def goursatOpenBox : Set (ℝ × ℝ) := Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3

private lemma isOpen_goursatOpenBox : IsOpen goursatOpenBox := isOpen_Ioo.prod isOpen_Ioo

private lemma goursatOpenBox_subset_box : goursatOpenBox ⊆ goursatBox :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

private abbrev p3 (r : ℝ) : ℝ := (projIcc (-3 : ℝ) 3 (by norm_num) r : ℝ)

private lemma p3_mem (r : ℝ) : p3 r ∈ Icc (-3 : ℝ) 3 := (projIcc (-3 : ℝ) 3 (by norm_num) r).2

private lemma p3_of_mem {r : ℝ} (hr : r ∈ Icc (-3 : ℝ) 3) : p3 r = r := by
  simp [p3, projIcc_of_mem (by norm_num : (-3 : ℝ) ≤ 3) hr]

private lemma continuous_p3_prod : Continuous fun p : ℝ × ℝ ↦ (p3 p.1, p3 p.2) :=
  (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))

private def goursatKernelWeight (μ₁ μ₂ : ℝ → ℝ) (α β : ℝ) : ℝ :=
  μ₁ ((α + β) / 2) + μ₂ ((α - β) / 2)

private lemma contDiff_goursatKernelWeight {μ₁ μ₂ : ℝ → ℝ}
    (hμ₁ : ContDiff ℝ 1 μ₁) (hμ₂ : ContDiff ℝ 1 μ₂) :
    ContDiff ℝ 1 (goursatKernelWeight μ₁ μ₂).uncurry :=
  (hμ₁.comp ((contDiff_fst.add contDiff_snd).div_const 2)).add
    (hμ₂.comp ((contDiff_fst.sub contDiff_snd).div_const 2))

private def goursatBase (lamExt : ℝ → ℝ) (ξ η : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * ∫ α in η..ξ, lamExt (α / 2)

private def goursatStep (μ₁ μ₂ : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (ξ η : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ α in η..ξ, ∫ β in (0 : ℝ)..η, goursatKernelWeight μ₁ μ₂ α β * G α β

private def goursatIter (μ₁ μ₂ lamExt : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => goursatBase lamExt
  | n + 1 => goursatStep μ₁ μ₂ (goursatIter μ₁ μ₂ lamExt n)

private lemma continuous_goursatBase {lamExt : ℝ → ℝ} (hlam : Continuous lamExt) :
    Continuous (goursatBase lamExt).uncurry := by
  have hcomp : Continuous fun α : ℝ ↦ lamExt (α / 2) := hlam.comp (continuous_id.div_const 2)
  have hg : Continuous (fun ξ : ℝ ↦ ∫ α in (0 : ℝ)..ξ, lamExt (α / 2)) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hcomp.intervalIntegrable a b) 0
  have heq : (goursatBase lamExt).uncurry =
      fun p : ℝ × ℝ ↦ -(1 / 4 : ℝ) *
        ((∫ α in (0 : ℝ)..p.1, lamExt (α / 2)) - ∫ α in (0 : ℝ)..p.2, lamExt (α / 2)) := by
    ext ⟨ξ, η⟩
    dsimp only [goursatBase, Function.uncurry]
    rw [intervalIntegral.integral_interval_sub_left
      (hcomp.intervalIntegrable 0 ξ) (hcomp.intervalIntegrable 0 η)]
  rw [heq]
  exact continuous_const.mul ((hg.comp continuous_fst).sub (hg.comp continuous_snd))

private lemma continuousOn_goursatInner {K G : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry goursatBox) (hG : ContinuousOn G.uncurry goursatBox) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ β in (0 : ℝ)..p.2, K p.1 β * G p.1 β) goursatBox :=
  continuousOn_intervalIntegral_box (by norm_num : (-3 : ℝ) ≤ 3) (by norm_num) (by norm_num)
    continuousOn_const continuousOn_snd
    ((hK.mul hG).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hq ↦ ⟨hq.1.1, hq.2⟩)
    (fun _ _ ↦ by norm_num) (fun _ hp ↦ hp.2)

private lemma continuousOn_goursatStep {μ₁ μ₂ : ℝ → ℝ}
    (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G.uncurry goursatBox) :
    ContinuousOn (goursatStep μ₁ μ₂ G).uncurry goursatBox := by
  have hK : ContinuousOn (goursatKernelWeight μ₁ μ₂).uncurry goursatBox :=
    ((hμ₁.comp ((continuous_fst.add continuous_snd).div_const 2)).add
      (hμ₂.comp ((continuous_fst.sub continuous_snd).div_const 2))).continuousOn
  have hJ : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ β in (0 : ℝ)..p.2, goursatKernelWeight μ₁ μ₂ p.1 β * G p.1 β) goursatBox :=
    continuousOn_goursatInner hK hG
  have hmap : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2))
      (goursatBox ×ˢ Icc (-3 : ℝ) 3) :=
    (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
  exact continuousOn_const.mul (continuousOn_intervalIntegral_box
    (by norm_num : (-3 : ℝ) ≤ 3) (by norm_num) (by norm_num)
    continuousOn_snd continuousOn_fst
    (hJ.comp hmap fun _ hq ↦ ⟨hq.2, hq.1.2⟩)
    (fun _ hp ↦ hp.2) (fun _ hp ↦ hp.1))

private lemma abs_integral_zero_abs_pow (η : ℝ) (n : ℕ) :
    ∫ β in uIoc (0 : ℝ) η, |β| ^ n = |η| ^ (n + 1) / (n + 1 : ℝ) := by
  rcases le_total 0 η with hη | hη
  · rw [uIoc_of_le hη, ← intervalIntegral.integral_of_le hη, abs_of_nonneg hη]
    have heq : ∫ β in (0 : ℝ)..η, |β| ^ n = ∫ β in (0 : ℝ)..η, β ^ n :=
      intervalIntegral.integral_congr fun β hβ ↦ by
        rw [uIcc_of_le hη] at hβ; rw [abs_of_nonneg hβ.1]
    rw [heq, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  · rw [uIoc_of_ge hη, ← intervalIntegral.integral_of_le hη, abs_of_nonpos hη]
    have heq : ∫ β in η..0, |β| ^ n = ∫ β in η..0, (-β) ^ n :=
      intervalIntegral.integral_congr fun β hβ ↦ by
        rw [uIcc_of_le hη] at hβ; rw [abs_of_nonpos hβ.2]
    rw [heq, intervalIntegral.integral_comp_neg (a := η) (b := 0) (f := fun s : ℝ ↦ s ^ n),
      neg_zero, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma goursatPicard_iter_bound {μ₁ μ₂ lamExt : ℝ → ℝ}
    (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hH0 : ContinuousOn (goursatIter μ₁ μ₂ lamExt 0).uncurry goursatBox) {C0 M0 : ℝ}
    (hC0 : 0 ≤ C0) (hM0 : 0 ≤ M0)
    (hH0_le : ∀ p ∈ goursatBox, |goursatIter μ₁ μ₂ lamExt 0 p.1 p.2| ≤ C0)
    (hK_le : ∀ p ∈ goursatBox, |goursatKernelWeight μ₁ μ₂ p.1 p.2| ≤ M0) :
    (∀ n, ContinuousOn (goursatIter μ₁ μ₂ lamExt n).uncurry goursatBox) ∧
    (∀ n, ∀ p ∈ goursatBox,
      |goursatIter μ₁ μ₂ lamExt n p.1 p.2| ≤
        C0 * ((3 / 2 : ℝ) * M0 * |p.2|) ^ n / (n.factorial : ℝ)) := by
  let H := goursatIter μ₁ μ₂ lamExt
  have hcont : ∀ n, ContinuousOn (H n).uncurry goursatBox := fun n ↦ by
    induction n with
    | zero => exact hH0
    | succ n ih => exact continuousOn_goursatStep hμ₁ hμ₂ ih
  refine ⟨hcont, fun n ↦ ?_⟩
  induction n with
  | zero => intro p hp; simpa [H] using hH0_le p hp
  | succ n ih =>
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    have hInner_bnd : ∀ α ∈ Icc (-3 : ℝ) 3,
        |∫ β in (0 : ℝ)..η, goursatKernelWeight μ₁ μ₂ α β * H n α β| ≤
          C0 * M0 ^ (n + 1) * (3 / 2 : ℝ) ^ n * |η| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      intro α hα
      have h_norm := intervalIntegral.norm_integral_le_abs_integral_norm
        (μ := volume) (a := 0) (b := η) (f := fun β ↦ goursatKernelWeight μ₁ μ₂ α β * H n α β)
      rw [Real.norm_eq_abs] at h_norm
      have h_abs_eq : |∫ β in (0 : ℝ)..η, ‖goursatKernelWeight μ₁ μ₂ α β * H n α β‖| =
          ∫ β in uIoc (0 : ℝ) η, |goursatKernelWeight μ₁ μ₂ α β * H n α β| := by
        rcases le_total 0 η with h0 | h0
        · rw [intervalIntegral.integral_of_le h0, uIoc_of_le h0,
            abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
          simp only [Real.norm_eq_abs]
        · rw [intervalIntegral.integral_of_ge h0, uIoc_of_ge h0, abs_neg,
            abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
          simp only [Real.norm_eq_abs]
      let g : ℝ → ℝ :=
        fun β ↦ (C0 * M0 ^ (n + 1) * (3 / 2 : ℝ) ^ n / (n.factorial : ℝ)) * |β| ^ n
      have hg_int : IntegrableOn g (uIoc (0 : ℝ) η) volume :=
        ((continuous_const.mul (continuous_abs.pow n)).continuousOn.integrableOn_compact
          isCompact_uIcc).mono_set uIoc_subset_uIcc
      have h_mono : ∫ β in uIoc (0 : ℝ) η, |goursatKernelWeight μ₁ μ₂ α β * H n α β| ≤
          ∫ β in uIoc (0 : ℝ) η, g β := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hg_int ?_
        refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun β hβ ↦ ?_)
        have hβI : β ∈ Icc (-3 : ℝ) 3 :=
          uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) hη) hβ
        dsimp only
        rw [abs_mul]
        calc |goursatKernelWeight μ₁ μ₂ α β| * |H n α β|
            ≤ M0 * (C0 * ((3 / 2 : ℝ) * M0 * |β|) ^ n / (n.factorial : ℝ)) :=
              mul_le_mul (hK_le (α, β) ⟨hα, hβI⟩) (ih (α, β) ⟨hα, hβI⟩) (abs_nonneg _) hM0
          _ = g β := by dsimp only [g]; ring
      have hg_val : ∫ β in uIoc (0 : ℝ) η, g β =
          C0 * M0 ^ (n + 1) * (3 / 2 : ℝ) ^ n * |η| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        dsimp only [g]
        rw [MeasureTheory.integral_const_mul, abs_integral_zero_abs_pow η n,
          Nat.factorial_succ, Nat.cast_mul]
        push_cast
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
        field_simp [hn1, hnf]
      exact h_norm.trans (h_abs_eq ▸ h_mono.trans_eq hg_val)
    let B0 : ℝ :=
      C0 * M0 ^ (n + 1) * (3 / 2 : ℝ) ^ n * |η| ^ (n + 1) / ((n + 1).factorial : ℝ)
    have h_outer := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := ξ)
      (f := fun α ↦ ∫ β in (0 : ℝ)..η, goursatKernelWeight μ₁ μ₂ α β * H n α β) (C := B0)
      fun α hα ↦ by
        rw [Real.norm_eq_abs]
        exact hInner_bnd α (uIoc_subset_uIcc.trans (uIcc_subset_Icc hη hξ) hα)
    rw [Real.norm_eq_abs] at h_outer
    have hB0 : 0 ≤ B0 := by positivity
    have hlen : |ξ - η| ≤ 6 :=
      abs_sub_le_iff.2 ⟨by linarith [hξ.2, hη.1], by linarith [hξ.1, hη.2]⟩
    change |(1 / 4 : ℝ) * ∫ α in η..ξ, ∫ β in (0 : ℝ)..η,
      goursatKernelWeight μ₁ μ₂ α β * H n α β| ≤ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    calc (1 / 4 : ℝ) * |∫ α in η..ξ, ∫ β in (0 : ℝ)..η,
          goursatKernelWeight μ₁ μ₂ α β * H n α β|
        ≤ (1 / 4 : ℝ) * (B0 * |ξ - η|) := by gcongr
      _ ≤ (1 / 4 : ℝ) * (B0 * 6) := by gcongr
      _ = C0 * ((3 / 2 : ℝ) * M0 * |η|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          dsimp only [B0]; ring

private def goursatSol (μ₁ μ₂ lamExt : ℝ → ℝ) (ξ η : ℝ) : ℝ :=
  ∑' n : ℕ, goursatIter μ₁ μ₂ lamExt n (p3 ξ) (p3 η)

private lemma goursatSol_eq {μ₁ μ₂ lamExt : ℝ → ℝ}
    (hμ₁ : ContDiff ℝ 1 μ₁) (hμ₂ : ContDiff ℝ 1 μ₂) (hlam : ContDiff ℝ 1 lamExt) :
    Continuous (goursatSol μ₁ μ₂ lamExt).uncurry ∧
    ∀ p ∈ goursatBox, goursatSol μ₁ μ₂ lamExt p.1 p.2 =
      goursatBase lamExt p.1 p.2 + goursatStep μ₁ μ₂ (goursatSol μ₁ μ₂ lamExt) p.1 p.2 := by
  let H := goursatIter μ₁ μ₂ lamExt
  have hH0 : ContinuousOn (H 0).uncurry goursatBox :=
    (continuous_goursatBase hlam.continuous).continuousOn
  have hK_cont : Continuous (goursatKernelWeight μ₁ μ₂).uncurry :=
    (contDiff_goursatKernelWeight hμ₁ hμ₂).continuous
  have hBoxC : IsCompact goursatBox := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C0_raw, hC0_raw⟩ := hBoxC.exists_bound_of_continuousOn hH0
  obtain ⟨M0_raw, hM0_raw⟩ := hBoxC.exists_bound_of_continuousOn hK_cont.continuousOn
  let C0 : ℝ := max C0_raw 0
  let M0 : ℝ := max M0_raw 0
  obtain ⟨hH_cont, hH_bnd⟩ := goursatPicard_iter_bound hμ₁.continuous hμ₂.continuous hH0
    (le_max_right _ 0) (le_max_right _ 0)
    (fun p hp ↦ (hC0_raw p hp).trans (le_max_left _ 0))
    (fun p hp ↦ (hM0_raw p hp).trans (le_max_left _ 0))
  let R : ℝ := (9 / 2 : ℝ) * M0
  have hTerm_bnd : ∀ n : ℕ, ∀ p : ℝ × ℝ,
      ‖H n (p3 p.1) (p3 p.2)‖ ≤ C0 * R ^ n / (n.factorial : ℝ) := by
    intro n ⟨ξ, η⟩
    have hp' : (p3 ξ, p3 η) ∈ goursatBox := ⟨p3_mem ξ, p3_mem η⟩
    have hη3 : |p3 η| ≤ 3 := abs_le.2 hp'.2
    rw [Real.norm_eq_abs]
    refine (hH_bnd n _ hp').trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by
        calc (3 / 2 : ℝ) * M0 * |p3 η| ≤ (3 / 2 : ℝ) * M0 * 3 := by gcongr
          _ = R := by dsimp only [R]; ring) n) (le_max_right _ 0)) (Nat.cast_nonneg _))
  have hSum : Summable fun n : ℕ ↦ C0 * R ^ n / (n.factorial : ℝ) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial R).mul_left C0
  have hUnif : TendstoUniformly
      (fun N (p : ℝ × ℝ) ↦ ∑ n ∈ Finset.range N, H n (p3 p.1) (p3 p.2))
      (goursatSol μ₁ μ₂ lamExt).uncurry atTop :=
    tendstoUniformly_tsum_nat hSum hTerm_bnd
  let S : ℕ → ℝ × ℝ → ℝ := fun N p ↦ ∑ n ∈ Finset.range N, H n (p3 p.1) (p3 p.2)
  let S_cur : ℕ → ℝ → ℝ → ℝ := fun N ξ η ↦ S N (ξ, η)
  have hS_cont : ∀ N, Continuous (S N) := fun N ↦ continuous_finsetSum _ fun n _ ↦
    (hH_cont n).comp_continuous continuous_p3_prod fun p ↦ ⟨p3_mem p.1, p3_mem p.2⟩
  have hS_cur_cont : ∀ N, Continuous (S_cur N).uncurry := fun N ↦
    (hS_cont N).comp (continuous_fst.prodMk continuous_snd)
  have hG_cont : Continuous (goursatSol μ₁ μ₂ lamExt).uncurry :=
    hUnif.continuous (Eventually.of_forall hS_cont).frequently
  refine ⟨hG_cont, fun p hp ↦ ?_⟩
  have hS_step : ∀ N : ℕ, ∀ q ∈ goursatBox,
      S (N + 1) q = goursatBase lamExt q.1 q.2 +
        goursatStep μ₁ μ₂ (S_cur N) q.1 q.2 := by
    intro N q hq
    induction N generalizing q with
    | zero =>
      rw [show (0 + 1 : ℕ) = 1 from rfl]
      simp only [S, Finset.sum_range_one, goursatStep, p3_of_mem hq.1, p3_of_mem hq.2]
      simp [S_cur, S, H, goursatIter, goursatBase]
    | succ N ih =>
      have hInner : ∀ α ∈ uIcc q.2 q.1,
          (∫ β in (0 : ℝ)..q.2, goursatKernelWeight μ₁ μ₂ α β * S_cur (N + 1) α β) =
            (∫ β in (0 : ℝ)..q.2, goursatKernelWeight μ₁ μ₂ α β * S_cur N α β) +
            (∫ β in (0 : ℝ)..q.2, goursatKernelWeight μ₁ μ₂ α β * H N α β) := by
        intro α hα
        have hαI : α ∈ Icc (-3 : ℝ) 3 := uIcc_subset_Icc hq.2 hq.1 hα
        have hI1 : IntervalIntegrable
            (fun β ↦ goursatKernelWeight μ₁ μ₂ α β * S_cur N α β) volume 0 q.2 :=
          ((hK_cont.mul (hS_cur_cont N)).comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable 0 q.2
        have hI2 : IntervalIntegrable
            (fun β ↦ goursatKernelWeight μ₁ μ₂ α β * H N α β) volume 0 q.2 :=
          ((hK_cont.continuousOn.mul (hH_cont N)).comp
            (continuous_const.prodMk continuous_id).continuousOn fun _ hβ ↦
              ⟨hαI, uIcc_subset_Icc (by norm_num) hq.2 hβ⟩).intervalIntegrable
        rw [← intervalIntegral.integral_add hI1 hI2]
        refine intervalIntegral.integral_congr fun β hβ ↦ ?_
        have hβI : β ∈ Icc (-3 : ℝ) 3 := uIcc_subset_Icc (by norm_num) hq.2 hβ
        simp only [S_cur, S, Finset.sum_range_succ, p3_of_mem hαI, p3_of_mem hβI, mul_add]
      have hOuter1 : IntervalIntegrable (fun α ↦
          ∫ β in (0 : ℝ)..q.2, goursatKernelWeight μ₁ μ₂ α β * S_cur N α β) volume q.2 q.1 :=
        (continuousOn_goursatInner hK_cont.continuousOn (hS_cur_cont N).continuousOn).comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hα ↦ ⟨uIcc_subset_Icc hq.2 hq.1 hα, hq.2⟩) |>.intervalIntegrable
      have hOuter2 : IntervalIntegrable (fun α ↦
          ∫ β in (0 : ℝ)..q.2, goursatKernelWeight μ₁ μ₂ α β * H N α β) volume q.2 q.1 :=
        (continuousOn_goursatInner hK_cont.continuousOn (hH_cont N)).comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hα ↦ ⟨uIcc_subset_Icc hq.2 hq.1 hα, hq.2⟩) |>.intervalIntegrable
      have h_lin : goursatStep μ₁ μ₂ (S_cur (N + 1)) q.1 q.2 =
          goursatStep μ₁ μ₂ (S_cur N) q.1 q.2 + H (N + 1) q.1 q.2 := by
        dsimp only [goursatStep]
        rw [intervalIntegral.integral_congr hInner, intervalIntegral.integral_add hOuter1 hOuter2,
          mul_add]
        rfl
      have hS_succ : S (N + 2) q = S (N + 1) q + H (N + 1) q.1 q.2 := by
        simp only [S, Finset.sum_range_succ, p3_of_mem hq.1, p3_of_mem hq.2]
      rw [hS_succ, ih q hq, h_lin]
      ring
  have hLHS : Tendsto (fun N ↦ S (N + 1) p) atTop (𝓝 (goursatSol μ₁ μ₂ lamExt p.1 p.2)) :=
    (hUnif.tendsto_at p).comp (tendsto_add_atTop_nat 1)
  have hRHS : Tendsto (fun N ↦ goursatBase lamExt p.1 p.2 +
      goursatStep μ₁ μ₂ (S_cur N) p.1 p.2) atTop
      (𝓝 (goursatBase lamExt p.1 p.2 + goursatStep μ₁ μ₂ (goursatSol μ₁ μ₂ lamExt) p.1 p.2)) := by
    refine tendsto_const_nhds.add (Tendsto.const_mul (1 / 4 : ℝ) ?_)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M_K, hM_K⟩ := hBoxC.exists_bound_of_continuousOn hK_cont.continuousOn
    let MK : ℝ := max M_K 1
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((Metric.tendstoUniformly_iff.1 hUnif) (ε / (18 * MK + 1)) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hMK_pos : 0 < MK := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    have hI_S : IntervalIntegrable (fun α ↦
        ∫ β in (0 : ℝ)..p.2, goursatKernelWeight μ₁ μ₂ α β * S_cur n α β) volume p.2 p.1 :=
      ((continuousOn_goursatInner hK_cont.continuousOn (hS_cur_cont n).continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ hα ↦ ⟨uIcc_subset_Icc hp.2 hp.1 hα, hp.2⟩).intervalIntegrable
    have hI_G : IntervalIntegrable (fun α ↦
        ∫ β in (0 : ℝ)..p.2, goursatKernelWeight μ₁ μ₂ α β *
          goursatSol μ₁ μ₂ lamExt α β) volume p.2 p.1 :=
      ((continuousOn_goursatInner hK_cont.continuousOn hG_cont.continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ hα ↦ ⟨uIcc_subset_Icc hp.2 hp.1 hα, hp.2⟩).intervalIntegrable
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hI_S hI_G]
    have hpt : ∀ α ∈ uIoc p.2 p.1, ‖(∫ β in (0 : ℝ)..p.2,
        goursatKernelWeight μ₁ μ₂ α β * S_cur n α β) -
        (∫ β in (0 : ℝ)..p.2, goursatKernelWeight μ₁ μ₂ α β *
          goursatSol μ₁ μ₂ lamExt α β)‖ ≤ MK * (ε / (18 * MK + 1)) * 3 := by
      intro α hα
      have hαI : α ∈ Icc (-3 : ℝ) 3 := uIoc_subset_uIcc.trans (uIcc_subset_Icc hp.2 hp.1) hα
      have hIs : IntervalIntegrable (fun β ↦ goursatKernelWeight μ₁ μ₂ α β * S_cur n α β)
          volume 0 p.2 :=
        ((hK_cont.mul (hS_cur_cont n)).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable 0 p.2
      have hIg : IntervalIntegrable (fun β ↦ goursatKernelWeight μ₁ μ₂ α β *
          goursatSol μ₁ μ₂ lamExt α β) volume 0 p.2 :=
        ((hK_cont.mul hG_cont).comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          0 p.2
      rw [← intervalIntegral.integral_sub hIs hIg]
      have hpt2 : ∀ β ∈ uIoc (0 : ℝ) p.2, ‖goursatKernelWeight μ₁ μ₂ α β * S_cur n α β -
          goursatKernelWeight μ₁ μ₂ α β * goursatSol μ₁ μ₂ lamExt α β‖ ≤
          MK * (ε / (18 * MK + 1)) := fun β hβ ↦ by
        have hβI : β ∈ Icc (-3 : ℝ) 3 :=
          uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) hp.2) hβ
        dsimp only [S_cur, S]
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        simp only [p3_of_mem hαI, p3_of_mem hβI]
        have hd := (hN n hn (α, β)).le
        rw [Real.dist_eq, abs_sub_comm] at hd
        simp only [p3_of_mem hαI, p3_of_mem hβI] at hd
        have hk : |goursatKernelWeight μ₁ μ₂ α β| ≤ MK := by
          have hk0 := (hM_K (α, β) ⟨hαI, hβI⟩).trans (le_max_left _ 1)
          rwa [Real.norm_eq_abs] at hk0
        exact mul_le_mul hk hd (abs_nonneg _) hMK_pos.le
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt2).trans
        (mul_le_mul_of_nonneg_left (by rw [sub_zero]; exact abs_le.2 ⟨hp.2.1, hp.2.2⟩)
          (by positivity))
    have hn1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hp12_le : |p.1 - p.2| ≤ 6 :=
      abs_sub_le_iff.2 ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2]⟩
    rw [Real.norm_eq_abs] at hn1
    calc |∫ α in p.2..p.1, (∫ β in (0 : ℝ)..p.2, goursatKernelWeight μ₁ μ₂ α β * S_cur n α β) -
          ∫ β in (0 : ℝ)..p.2, goursatKernelWeight μ₁ μ₂ α β * goursatSol μ₁ μ₂ lamExt α β|
        ≤ MK * (ε / (18 * MK + 1)) * 3 * |p.1 - p.2| := hn1
      _ ≤ MK * (ε / (18 * MK + 1)) * 3 * 6 := by gcongr
      _ = (18 * MK / (18 * MK + 1)) * ε := by ring
      _ < 1 * ε := by gcongr; rw [div_lt_one (by positivity)]; linarith
      _ = ε := one_mul ε
  exact tendsto_nhds_unique hLHS (hRHS.congr (fun N ↦ (hS_step N p hp).symm))

private lemma goursatSol_contDiffOn_two {μ₁ μ₂ lamExt : ℝ → ℝ}
    (hμ₁ : ContDiff ℝ 1 μ₁) (hμ₂ : ContDiff ℝ 1 μ₂) (hlam : ContDiff ℝ 1 lamExt) :
    ContDiffOn ℝ 2 (goursatSol μ₁ μ₂ lamExt).uncurry goursatOpenBox ∧
    ∀ p ∈ goursatOpenBox,
      4 * partialSnd (partialFst (goursatSol μ₁ μ₂ lamExt).uncurry) p =
        goursatKernelWeight μ₁ μ₂ p.1 p.2 * goursatSol μ₁ μ₂ lamExt p.1 p.2 := by
  obtain ⟨hG_cont, hG_eq⟩ := goursatSol_eq hμ₁ hμ₂ hlam
  let G : ℝ → ℝ → ℝ := goursatSol μ₁ μ₂ lamExt
  let K : ℝ → ℝ → ℝ := goursatKernelWeight μ₁ μ₂
  have hK_cd : ContDiff ℝ 1 K.uncurry := contDiff_goursatKernelWeight hμ₁ hμ₂
  let J : ℝ → ℝ → ℝ := fun α η ↦ ∫ β in (0 : ℝ)..η, K α β * G α β
  have hJ_cont : ContinuousOn J.uncurry goursatBox :=
    continuousOn_goursatInner hK_cd.continuous.continuousOn hG_cont.continuousOn
  let P : ℝ × ℝ → ℝ := fun p ↦ -(1 / 4 : ℝ) * lamExt (p.1 / 2) + (1 / 4 : ℝ) * J p.1 p.2
  let Q : ℝ × ℝ → ℝ := fun p ↦ (1 / 4 : ℝ) * lamExt (p.2 / 2) - (1 / 4 : ℝ) * J p.2 p.2 +
    (1 / 4 : ℝ) * ∫ α in p.2..p.1, K α p.2 * G α p.2
  have hP_cont : ContinuousOn P goursatBox :=
    (continuousOn_const.mul (hlam.continuous.comp (continuous_fst.div_const 2)).continuousOn).add
      (continuousOn_const.mul hJ_cont)
  have hQ_cont : ContinuousOn Q goursatBox := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 4 : ℝ) * lamExt (p.2 / 2)) goursatBox :=
      continuousOn_const.mul (hlam.continuous.comp (continuous_snd.div_const 2)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 4 : ℝ) * J p.2 p.2) goursatBox :=
      continuousOn_const.mul (hJ_cont.comp (continuous_snd.prodMk continuous_snd).continuousOn
        fun _ hp ↦ ⟨hp.2, hp.2⟩)
    have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 4 : ℝ) * ∫ α in p.2..p.1, K α p.2 * G α p.2)
        goursatBox :=
      continuousOn_const.mul (continuousOn_intervalIntegral_box
        (by norm_num : (-3 : ℝ) ≤ 3) (by norm_num) (by norm_num)
        continuousOn_snd continuousOn_fst
        (((hK_cd.continuous.mul hG_cont).comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).continuousOn)
        (fun _ hp ↦ hp.2) (fun _ hp ↦ hp.1))
    exact (h1.sub h2).add h3
  have hlam_half : Continuous fun α : ℝ ↦ lamExt (α / 2) :=
    hlam.continuous.comp (continuous_id.div_const 2)
  have hdG_fst : ∀ p ∈ goursatOpenBox, HasDerivAt (fun x ↦ G x p.2) (P p) p.1 := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    have h_eq : EqOn (fun x ↦ G x η) (fun x ↦ goursatBase lamExt x η +
        (1 / 4 : ℝ) * ∫ α in η..x, J α η) (Ioo (-3 : ℝ) 3) := fun x hx ↦
      hG_eq (x, η) ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hη⟩
    have h1 : HasDerivAt (fun x ↦ -(1 / 4 : ℝ) * ∫ α in η..x, lamExt (α / 2))
        (-(1 / 4 : ℝ) * lamExt (ξ / 2)) ξ :=
      (intervalIntegral.integral_hasDerivAt_right (hlam_half.intervalIntegrable η ξ)
        (hlam_half.stronglyMeasurableAtFilter _ _) hlam_half.continuousAt).const_mul _
    have h2 : HasDerivAt (fun x ↦ (1 / 4 : ℝ) * ∫ α in η..x, J α η)
        ((1 / 4 : ℝ) * J ξ η) ξ := by
      have hJc : ContinuousOn (fun α ↦ J α η) (Icc (-3 : ℝ) 3) :=
        hJ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hα ↦ ⟨hα, Ioo_subset_Icc_self hη⟩
      exact (intervalIntegral.integral_hasDerivAt_right
        ((hJc.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hη)
          (Ioo_subset_Icc_self hξ))).intervalIntegrable)
        ((hJc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo ξ hξ)
        (hJc.continuousAt (Icc_mem_nhds hξ.1 hξ.2))).const_mul _
    exact (h1.add h2).congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hξ) h_eq)
  have hdG_snd : ∀ p ∈ goursatOpenBox, HasDerivAt (fun y ↦ G p.1 y) (Q p) p.2 := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    have h_eq : EqOn (fun y ↦ G ξ y) (fun y ↦ goursatBase lamExt ξ y +
        (1 / 4 : ℝ) * ∫ α in y..ξ, J α y) (Ioo (-3 : ℝ) 3) := fun y hy ↦
      hG_eq (ξ, y) ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self hy⟩
    have h1 : HasDerivAt (fun y ↦ -(1 / 4 : ℝ) * ∫ α in y..ξ, lamExt (α / 2))
        ((1 / 4 : ℝ) * lamExt (η / 2)) η := by
      have hi := intervalIntegral.integral_hasDerivAt_left
        (hlam_half.intervalIntegrable η ξ) (hlam_half.stronglyMeasurableAtFilter _ _)
        hlam_half.continuousAt
      simpa [neg_mul, mul_neg] using (hi.const_mul (-(1 / 4 : ℝ))).congr_deriv (by ring)
    let δ : ℝ := min (η - (-3)) (3 - η) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact div_pos (lt_min (by linarith [hη.1]) (by linarith [hη.2])) two_pos
    have hδ_sub : Icc (η - δ) (η + δ) ⊆ Ioo (-3 : ℝ) 3 := fun y hy ↦ by
      have h1 : δ ≤ (η - (-3)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
      have h2 : δ ≤ (3 - η) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
      exact ⟨by linarith [hy.1, hη.1], by linarith [hy.2, hη.2]⟩
    have h2 : HasDerivAt (fun y ↦ (1 / 4 : ℝ) * ∫ α in y..ξ, J α y)
        (-(1 / 4 : ℝ) * J η η + (1 / 4 : ℝ) * ∫ α in η..ξ, K α η * G α η) η := by
      have hJ_d : ∀ α ∈ Icc (-3 : ℝ) 3, ∀ τ ∈ Icc (η - δ) (η + δ),
          HasDerivAt (fun s ↦ J α s) (K α τ * G α τ) τ := fun α _ τ _ ↦ by
        have hc : Continuous fun β ↦ K α β * G α β :=
          (hK_cd.continuous.mul hG_cont).comp (continuous_const.prodMk continuous_id)
        exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
          (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
      have h_leib := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn hδ_pos
        (F := J) (Ft := fun α τ ↦ K α τ * G α τ)
        (hJ_cont.mono (prod_mono Subset.rfl (hδ_sub.trans Ioo_subset_Icc_self)))
        (((hK_cd.continuous.mul hG_cont).comp
          (continuous_fst.prodMk continuous_snd)).continuousOn.mono
          (prod_mono Subset.rfl (hδ_sub.trans Ioo_subset_Icc_self)))
        hJ_d (Ioo_subset_Icc_self hξ) (Icc_mem_nhds hη.1 hη.2) (hasDerivAt_id η)
      exact (h_leib.const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    exact ((h1.add h2).congr_deriv (by dsimp only [Q]; ring)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds hη) h_eq)
  have hG_c1 : ContDiffOn ℝ 1 G.uncurry goursatOpenBox :=
    contDiffOn_one_of_partials_open isOpen_goursatOpenBox
      (contDiffOn_zero.2 (hP_cont.mono goursatOpenBox_subset_box))
      (contDiffOn_zero.2 (hQ_cont.mono goursatOpenBox_subset_box)) hdG_fst hdG_snd
  let KG : ℝ × ℝ → ℝ := fun p ↦ K p.1 p.2 * G p.1 p.2
  have hKG_c1 : ContDiffOn ℝ 1 KG goursatOpenBox := hK_cd.contDiffOn.mul hG_c1
  have hKG_c01 : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) KG goursatOpenBox := by
    simpa only [zero_add] using hKG_c1
  have hKG_x : ContinuousOn (partialFst KG) goursatOpenBox :=
    (hKG_c01.partialFst isOpen_goursatOpenBox).continuousOn
  have hKG_y : ContinuousOn (partialSnd KG) goursatOpenBox :=
    (hKG_c01.partialSnd isOpen_goursatOpenBox).continuousOn
  let J1 : ℝ × ℝ → ℝ := fun p ↦ J p.1 p.2
  let Jx : ℝ × ℝ → ℝ := fun p ↦ ∫ β in (0 : ℝ)..p.2, partialFst KG (p.1, β)
  have hJx_cont : ContinuousOn Jx goursatOpenBox :=
    continuousOn_intervalIntegral_Ioo_prod continuousOn_const continuousOn_snd
      (hKG_x.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun _ hq ↦ ⟨hq.1.1, hq.2⟩)
      (fun _ _ ↦ by norm_num) (fun _ hp ↦ hp.2)
  have hJ1_fst : ∀ p ∈ goursatOpenBox, HasDerivAt (fun x ↦ J1 (x, p.2)) (Jx p) p.1 := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    have hsub : ({ξ} : Set ℝ) ×ˢ uIcc (0 : ℝ) η ⊆ goursatOpenBox := by
      rintro ⟨x, β⟩ ⟨hx, hβ⟩; rw [mem_singleton_iff] at hx
      exact ⟨hx ▸ hξ, ordConnected_Ioo.uIcc_subset (by norm_num) hη hβ⟩
    refine (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_goursatOpenBox
      hKG_c1 hsub).2.congr_deriv (intervalIntegral.integral_congr fun β hβ ↦ ?_)
    have h0_mem : (0 : ℝ) ∈ Ioo (-3 : ℝ) 3 := by norm_num
    exact (hKG_c1.partialFst_eq_fderiv isOpen_goursatOpenBox le_rfl (p := (ξ, β))
      ⟨hξ, ordConnected_Ioo.uIcc_subset h0_mem hη hβ⟩).symm
  have hJ1_snd : ∀ p ∈ goursatOpenBox, HasDerivAt (fun y ↦ J1 (p.1, y)) (KG p) p.2 := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    have hc : ContinuousOn (fun β ↦ KG (ξ, β)) (Ioo (-3 : ℝ) 3) :=
      hKG_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hβ ↦ ⟨hξ, hβ⟩
    exact intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (ordConnected_Ioo.uIcc_subset (by norm_num) hη)).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter isOpen_Ioo η hη) (hc.continuousAt (isOpen_Ioo.mem_nhds hη))
  have hJ1_c1 : ContDiffOn ℝ 1 J1 goursatOpenBox :=
    contDiffOn_one_of_partials_open isOpen_goursatOpenBox
      (contDiffOn_zero.2 hJx_cont) (contDiffOn_zero.2 hKG_c1.continuousOn) hJ1_fst hJ1_snd
  let I2 : ℝ × ℝ → ℝ := fun p ↦ ∫ α in p.2..p.1, KG (α, p.2)
  let I2y : ℝ × ℝ → ℝ := fun p ↦ -KG (p.2, p.2) + ∫ α in p.2..p.1, partialSnd KG (α, p.2)
  have hI2y_cont : ContinuousOn I2y goursatOpenBox := by
    have hdiag_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.2)) goursatOpenBox :=
      (continuous_snd.prodMk continuous_snd).continuousOn
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ -KG (p.2, p.2)) goursatOpenBox :=
      (hKG_c1.continuousOn.comp hdiag_cont fun (p : ℝ × ℝ) (hp : p ∈ goursatOpenBox) ↦
        ⟨hp.2, hp.2⟩).neg
    have hmap : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2))
        (goursatOpenBox ×ˢ Ioo (-3 : ℝ) 3) :=
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ α in p.2..p.1, partialSnd KG (α, p.2))
        goursatOpenBox :=
      continuousOn_intervalIntegral_Ioo_prod continuousOn_snd continuousOn_fst
        (hKG_y.comp hmap fun _ hq ↦ ⟨hq.2, hq.1.2⟩)
        (fun _ hp ↦ hp.2) (fun _ hp ↦ hp.1)
    exact h1.add h2
  have hI2_fst : ∀ p ∈ goursatOpenBox, HasDerivAt (fun x ↦ I2 (x, p.2)) (KG p) p.1 := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    have hc : ContinuousOn (fun α ↦ KG (α, η)) (Ioo (-3 : ℝ) 3) :=
      hKG_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hα ↦ ⟨hα, hη⟩
    exact intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (ordConnected_Ioo.uIcc_subset hη hξ)).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter isOpen_Ioo ξ hξ) (hc.continuousAt (isOpen_Ioo.mem_nhds hξ))
  have hI2_snd : ∀ p ∈ goursatOpenBox, HasDerivAt (fun y ↦ I2 (p.1, y)) (I2y p) p.2 := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    let R : ℝ := (max |ξ| |η| + 3) / 2
    have hR3 : R < 3 := by dsimp only [R]; linarith [max_lt (abs_lt.2 hξ) (abs_lt.2 hη)]
    have hξ_R : ξ ∈ Icc (-R) R := by
      dsimp only [R]
      exact Ioo_subset_Icc_self (abs_lt.1 (by linarith [le_max_left |ξ| |η|, abs_lt.2 hξ]))
    have hη_Ioo : η ∈ Ioo (-R) R := by
      dsimp only [R]
      exact abs_lt.1 (by linarith [le_max_right |ξ| |η|, abs_lt.2 hη])
    let δ : ℝ := min (η - (-R)) (R - η) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; exact div_pos (lt_min (by linarith [hη_Ioo.1]) (by linarith [hη_Ioo.2]))
        two_pos
    have hδ_sub : Icc (η - δ) (η + δ) ⊆ Ioo (-R) R := fun y hy ↦ by
      have h1 : δ ≤ (η - (-R)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
      have h2 : δ ≤ (R - η) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
      exact ⟨by linarith [hy.1, hη_Ioo.1], by linarith [hy.2, hη_Ioo.2]⟩
    have hbox_sub : Icc (-R) R ×ˢ Icc (η - δ) (η + δ) ⊆ goursatOpenBox :=
      prod_mono (Icc_subset_Ioo (by linarith) hR3)
        (hδ_sub.trans (Ioo_subset_Ioo (by linarith) hR3.le))
    have h_leib := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn hδ_pos
      (F := fun x y ↦ KG (x, y)) (Ft := fun x y ↦ partialSnd KG (x, y))
      (hKG_c1.continuousOn.mono hbox_sub) (hKG_y.mono hbox_sub)
      (fun α hα τ hτ ↦
        (hKG_c1.differentiableAt_snd isOpen_goursatOpenBox le_rfl (p := (α, τ))
          (hbox_sub ⟨hα, hτ⟩)).hasDerivAt)
      hξ_R (Icc_mem_nhds hη_Ioo.1 hη_Ioo.2) (hasDerivAt_id η)
    exact h_leib.congr_deriv (by dsimp only [I2y]; ring)
  have hI2_c1 : ContDiffOn ℝ 1 I2 goursatOpenBox :=
    contDiffOn_one_of_partials_open isOpen_goursatOpenBox
      (contDiffOn_zero.2 hKG_c1.continuousOn) (contDiffOn_zero.2 hI2y_cont) hI2_fst hI2_snd
  have hP_c1 : ContDiffOn ℝ 1 P goursatOpenBox :=
    (contDiffOn_const.mul (hlam.comp (contDiff_fst.div_const 2)).contDiffOn).add
      (contDiffOn_const.mul hJ1_c1)
  have hdiag_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.2, p.2)) goursatOpenBox :=
    contDiffOn_snd.prodMk contDiffOn_snd
  have hQ_c1 : ContDiffOn ℝ 1 Q goursatOpenBox :=
    ((contDiffOn_const.mul (hlam.comp (contDiff_snd.div_const 2)).contDiffOn).sub
      (contDiffOn_const.mul (hJ1_c1.comp hdiag_c1 fun p hp ↦ ⟨hp.2, hp.2⟩))).add
      (contDiffOn_const.mul hI2_c1)
  refine ⟨contDiffOn_two_of_partials_open isOpen_goursatOpenBox hP_c1 hQ_c1 hdG_fst hdG_snd,
    fun p hp ↦ ?_⟩
  have hG_fst_eq : EqOn (partialFst G.uncurry) P goursatOpenBox :=
    fun q hq ↦ (hdG_fst q hq).deriv
  have hP_snd : HasDerivAt (fun y ↦ P (p.1, y)) ((1 / 4 : ℝ) * KG p) p.2 := by
    have hconst := hasDerivAt_const p.2 (-(1 / 4 : ℝ) * lamExt (p.1 / 2))
    have hmul := (hJ1_snd p hp).const_mul (1 / 4 : ℝ)
    simpa only [zero_add] using hconst.fun_add hmul
  rw [partialSnd_congrOn isOpen_goursatOpenBox hp hG_fst_eq]
  change 4 * deriv (fun y ↦ P (p.1, y)) p.2 = _
  rw [hP_snd.deriv]
  dsimp only [KG]; ring

private lemma goursatSol_diag {μ₁ μ₂ lamExt : ℝ → ℝ}
    (hμ₁ : ContDiff ℝ 1 μ₁) (hμ₂ : ContDiff ℝ 1 μ₂) (hlam : ContDiff ℝ 1 lamExt)
    {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    goursatSol μ₁ μ₂ lamExt x x = 0 := by
  have heq := (goursatSol_eq hμ₁ hμ₂ hlam).2 (x, x) ⟨hx, hx⟩
  dsimp only [goursatBase, goursatStep] at heq
  simpa only [intervalIntegral.integral_same, mul_zero, add_zero] using heq

private lemma goursatSol_eta_zero {μ₁ μ₂ lamExt : ℝ → ℝ}
    (hμ₁ : ContDiff ℝ 1 μ₁) (hμ₂ : ContDiff ℝ 1 μ₂) (hlam : ContDiff ℝ 1 lamExt)
    {x : ℝ} (hx : 2 * x ∈ Icc (-3 : ℝ) 3) :
    goursatSol μ₁ μ₂ lamExt (2 * x) 0 = -(1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x, lamExt y := by
  have heq := (goursatSol_eq hμ₁ hμ₂ hlam).2 (2 * x, 0) ⟨hx, by norm_num⟩
  have hst : goursatStep μ₁ μ₂ (goursatSol μ₁ μ₂ lamExt) (2 * x) 0 = 0 := by simp [goursatStep]
  rw [heq, hst, add_zero, goursatBase]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun s ↦ lamExt (s / 2))
    (a := 0) (b := x) (by norm_num : (2 : ℝ) ≠ 0)
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hsimp : (∫ t in (0 : ℝ)..x, lamExt (2 * t / 2)) = ∫ y in (0 : ℝ)..x, lamExt y :=
    intervalIntegral.integral_congr fun t _ ↦ by ring_nf
  rw [hsimp] at hcomp
  linarith

end GoursatSolver

/-! ### 2. Pullback to `(-1/4, 5/4)^2`, Triangle Second Derivatives, and Sharp Bound -/

section PullbackAndBound

/-- Open square `(-1/4, 5/4)^2` containing `triangleIcc 0 1`. -/
def goursatSquare : Set (ℝ × ℝ) :=
  Ioo (-1 / 4 : ℝ) (5 / 4) ×ˢ Ioo (-1 / 4 : ℝ) (5 / 4)

/-- `goursatSquare` is open in `ℝ × ℝ`. -/
theorem isOpen_goursatSquare : IsOpen goursatSquare := isOpen_Ioo.prod isOpen_Ioo

/-- `triangleIcc 0 1` is contained in `goursatSquare`. -/
theorem triangleIcc_subset_goursatSquare : triangleIcc (0 : ℝ) 1 ⊆ goursatSquare := by
  rintro ⟨x, y⟩ hxy
  rw [mem_triangleIcc] at hxy
  exact ⟨⟨by linarith [hxy.1, hxy.2.1], by linarith [hxy.2.2]⟩,
    ⟨by linarith [hxy.1], by linarith [hxy.2.1, hxy.2.2]⟩⟩

private lemma mapsTo_char_goursatSquare :
    MapsTo (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) goursatSquare goursatOpenBox := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩,
    ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩

/-- Solution of the generalized Goursat PDE $K_{xx} - K_{yy} = (\mu_1(x) + \mu_2(y)) K$ on
`goursatSquare` obtained by pulling back `goursatSol` along $(x, y) \mapsto (x + y, x - y)$. -/
def goursatSquarePullback (μ₁ μ₂ lamExt : ℝ → ℝ) (x y : ℝ) : ℝ :=
  goursatSol μ₁ μ₂ lamExt (x + y) (x - y)

/-- Regularity, PDE, and boundary identities for `goursatSquarePullback` on `goursatSquare`. -/
theorem goursatSquarePullback_props {μ₁ μ₂ lamExt : ℝ → ℝ}
    (hμ₁ : ContDiff ℝ 1 μ₁) (hμ₂ : ContDiff ℝ 1 μ₂) (hlam : ContDiff ℝ 1 lamExt) :
    let K := goursatSquarePullback μ₁ μ₂ lamExt
    ContDiffOn ℝ 2 K.uncurry goursatSquare ∧
    (∀ p ∈ goursatSquare,
      partialFst (partialFst K.uncurry) p - partialSnd (partialSnd K.uncurry) p =
        (μ₁ p.1 + μ₂ p.2) * K p.1 p.2) ∧
    (∀ x ∈ Ioo (-1 / 4 : ℝ) (5 / 4), K x 0 = 0) ∧
    (∀ x ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
      K x x = -(1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x, lamExt y) := by
  intro K
  obtain ⟨hG_c2, hG_pde⟩ := goursatSol_contDiffOn_two hμ₁ hμ₂ hlam
  let G := goursatSol μ₁ μ₂ lamExt
  let A : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, p.1 - p.2)
  have hA_cd : ContDiff ℝ 2 A :=
    (contDiff_fst.add contDiff_snd).prodMk (contDiff_fst.sub contDiff_snd)
  have hK_c2 : ContDiffOn ℝ 2 K.uncurry goursatSquare :=
    hG_c2.comp hA_cd.contDiffOn mapsTo_char_goursatSquare
  have hG_c1 : ContDiffOn ℝ 1 G.uncurry goursatOpenBox := hG_c2.of_le one_le_two
  have hKx_eq : EqOn (partialFst K.uncurry)
      (fun p ↦ partialFst G.uncurry (A p) + partialSnd G.uncurry (A p)) goursatSquare := by
    intro p hp
    have hc : HasDerivAt (fun x ↦ K x p.2)
        ((1 : ℝ) • partialFst G.uncurry (A p) + (1 : ℝ) • partialSnd G.uncurry (A p)) p.1 := by
      dsimp only [K, goursatSquarePullback]
      exact hasDerivAt_comp_curve isOpen_goursatOpenBox hG_c1 (mapsTo_char_goursatSquare hp)
        (by simpa using (hasDerivAt_id p.1).add_const p.2)
        (by simpa using (hasDerivAt_id p.1).sub_const p.2)
    change deriv (fun x ↦ K x p.2) p.1 = _
    simpa [smul_eq_mul, one_mul] using hc.deriv
  have hKy_eq : EqOn (partialSnd K.uncurry)
      (fun p ↦ partialFst G.uncurry (A p) - partialSnd G.uncurry (A p)) goursatSquare := by
    intro p hp
    have hc : HasDerivAt (fun y ↦ K p.1 y)
        ((1 : ℝ) • partialFst G.uncurry (A p) + (-1 : ℝ) • partialSnd G.uncurry (A p)) p.2 := by
      dsimp only [K, goursatSquarePullback]
      exact hasDerivAt_comp_curve isOpen_goursatOpenBox hG_c1 (mapsTo_char_goursatSquare hp)
        (by simpa using (hasDerivAt_id p.2).const_add p.1)
        (by simpa using (hasDerivAt_id p.2).const_sub p.1)
    change deriv (fun y ↦ K p.1 y) p.2 = _
    simpa [smul_eq_mul, one_mul, sub_eq_add_neg] using hc.deriv
  have hGξ_c1 : ContDiffOn ℝ 1 (partialFst G.uncurry) goursatOpenBox :=
    hG_c2.partialFst isOpen_goursatOpenBox
  have hGη_c1 : ContDiffOn ℝ 1 (partialSnd G.uncurry) goursatOpenBox :=
    hG_c2.partialSnd isOpen_goursatOpenBox
  refine ⟨hK_c2, fun p hp ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hAp : A p ∈ goursatOpenBox := mapsTo_char_goursatSquare hp
    have hKxx : partialFst (partialFst K.uncurry) p =
        partialFst (partialFst G.uncurry) (A p) + partialSnd (partialFst G.uncurry) (A p) +
        (partialFst (partialSnd G.uncurry) (A p) + partialSnd (partialSnd G.uncurry) (A p)) := by
      rw [partialFst_congrOn isOpen_goursatSquare hp hKx_eq]
      have h1 : HasDerivAt (fun x ↦ partialFst G.uncurry (x + p.2, x - p.2))
          ((1 : ℝ) • partialFst (partialFst G.uncurry) (A p) +
            (1 : ℝ) • partialSnd (partialFst G.uncurry) (A p)) p.1 :=
        hasDerivAt_comp_curve isOpen_goursatOpenBox hGξ_c1 hAp
          (by simpa using (hasDerivAt_id p.1).add_const p.2)
          (by simpa using (hasDerivAt_id p.1).sub_const p.2)
      have h2 : HasDerivAt (fun x ↦ partialSnd G.uncurry (x + p.2, x - p.2))
          ((1 : ℝ) • partialFst (partialSnd G.uncurry) (A p) +
            (1 : ℝ) • partialSnd (partialSnd G.uncurry) (A p)) p.1 :=
        hasDerivAt_comp_curve isOpen_goursatOpenBox hGη_c1 hAp
          (by simpa using (hasDerivAt_id p.1).add_const p.2)
          (by simpa using (hasDerivAt_id p.1).sub_const p.2)
      change deriv (fun x ↦ partialFst G.uncurry (A (x, p.2)) +
        partialSnd G.uncurry (A (x, p.2))) p.1 = _
      simpa [smul_eq_mul, one_mul] using (h1.fun_add h2).deriv
    have hKyy : partialSnd (partialSnd K.uncurry) p =
        partialFst (partialFst G.uncurry) (A p) - partialSnd (partialFst G.uncurry) (A p) -
        (partialFst (partialSnd G.uncurry) (A p) - partialSnd (partialSnd G.uncurry) (A p)) := by
      rw [partialSnd_congrOn isOpen_goursatSquare hp hKy_eq]
      have h1 : HasDerivAt (fun y ↦ partialFst G.uncurry (p.1 + y, p.1 - y))
          ((1 : ℝ) • partialFst (partialFst G.uncurry) (A p) +
            (-1 : ℝ) • partialSnd (partialFst G.uncurry) (A p)) p.2 :=
        hasDerivAt_comp_curve isOpen_goursatOpenBox hGξ_c1 hAp
          (by simpa using (hasDerivAt_id p.2).const_add p.1)
          (by simpa using (hasDerivAt_id p.2).const_sub p.1)
      have h2 : HasDerivAt (fun y ↦ partialSnd G.uncurry (p.1 + y, p.1 - y))
          ((1 : ℝ) • partialFst (partialSnd G.uncurry) (A p) +
            (-1 : ℝ) • partialSnd (partialSnd G.uncurry) (A p)) p.2 :=
        hasDerivAt_comp_curve isOpen_goursatOpenBox hGη_c1 hAp
          (by simpa using (hasDerivAt_id p.2).const_add p.1)
          (by simpa using (hasDerivAt_id p.2).const_sub p.1)
      change deriv (fun y ↦ partialFst G.uncurry (A (p.1, y)) -
        partialSnd G.uncurry (A (p.1, y))) p.2 = _
      have hd := (h1.fun_sub h2).deriv
      simp only [smul_eq_mul, one_mul, neg_one_mul] at hd
      rw [hd]; ring
    have hsymm := partialFst_partialSnd_eq_partialSnd_partialFst isOpen_goursatOpenBox hG_c2 hAp
    have hpde := hG_pde (A p) hAp
    have hKwt : goursatKernelWeight μ₁ μ₂ (A p).1 (A p).2 = μ₁ p.1 + μ₂ p.2 := by
      dsimp only [goursatKernelWeight, A]; ring_nf
    rw [hKwt] at hpde
    dsimp only [K, goursatSquarePullback]
    linarith [hKxx, hKyy, hsymm, hpde]
  · simp only [K, goursatSquarePullback, add_zero, sub_zero]
    exact goursatSol_diag hμ₁ hμ₂ hlam ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simp only [K, goursatSquarePullback, ← two_mul, sub_self]
    exact goursatSol_eta_zero hμ₁ hμ₂ hlam ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Identifies second iterated `fderivWithin` along `(1, 0)` and `(0, 1)` on `triangleIcc 0 1`
with iterated `partialFst` and `partialSnd` for any `C²(goursatSquare)` function. -/
theorem fderivWithin_second_triangleIcc_eq_partial {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F goursatSquare) {p : ℝ × ℝ} (hp : p ∈ triangleIcc (0 : ℝ) 1) :
    fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ F (triangleIcc 0 1) q (1, 0))
        (triangleIcc 0 1) p (1, 0) = partialFst (partialFst F) p ∧
    fderivWithin ℝ (fun q : ℝ × ℝ ↦ fderivWithin ℝ F (triangleIcc 0 1) q (0, 1))
        (triangleIcc 0 1) p (0, 1) = partialSnd (partialSnd F) p := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := one_le_two
  have hu : UniqueDiffOn ℝ (triangleIcc (0 : ℝ) 1) := uniqueDiffOn_triangleIcc zero_lt_one
  have hEq1 : EqOn (fun q ↦ fderivWithin ℝ F (triangleIcc 0 1) q (1, 0)) (partialFst F)
      (triangleIcc 0 1) := fun q hq ↦ by
    have hqS : q ∈ goursatSquare := triangleIcc_subset_goursatSquare hq
    have hfd : HasFDerivAt F (fderiv ℝ F q) q :=
      ((hF.contDiffAt (isOpen_goursatSquare.mem_nhds hqS)).differentiableAt
        (by norm_num)).hasFDerivAt
    dsimp only
    rw [hfd.hasFDerivWithinAt.fderivWithin (hu q hq),
      ← hF.partialFst_eq_fderiv isOpen_goursatSquare h12 hqS]
  have hEq2 : EqOn (fun q ↦ fderivWithin ℝ F (triangleIcc 0 1) q (0, 1)) (partialSnd F)
      (triangleIcc 0 1) := fun q hq ↦ by
    have hqS : q ∈ goursatSquare := triangleIcc_subset_goursatSquare hq
    have hfd : HasFDerivAt F (fderiv ℝ F q) q :=
      ((hF.contDiffAt (isOpen_goursatSquare.mem_nhds hqS)).differentiableAt
        (by norm_num)).hasFDerivAt
    dsimp only
    rw [hfd.hasFDerivWithinAt.fderivWithin (hu q hq),
      ← hF.partialSnd_eq_fderiv isOpen_goursatSquare h12 hqS]
  have hpS : p ∈ goursatSquare := triangleIcc_subset_goursatSquare hp
  have hFx_c1 : ContDiffOn ℝ 1 (partialFst F) goursatSquare := hF.partialFst isOpen_goursatSquare
  have hFy_c1 : ContDiffOn ℝ 1 (partialSnd F) goursatSquare := hF.partialSnd isOpen_goursatSquare
  have hfd_x : HasFDerivAt (partialFst F) (fderiv ℝ (partialFst F) p) p :=
    ((hFx_c1.contDiffAt (isOpen_goursatSquare.mem_nhds hpS)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hfd_y : HasFDerivAt (partialSnd F) (fderiv ℝ (partialSnd F) p) p :=
    ((hFy_c1.contDiffAt (isOpen_goursatSquare.mem_nhds hpS)).differentiableAt
      one_ne_zero).hasFDerivAt
  constructor
  · rw [fderivWithin_congr hEq1 (hEq1 hp), hfd_x.hasFDerivWithinAt.fderivWithin (hu p hp),
      ← hFx_c1.partialFst_eq_fderiv isOpen_goursatSquare le_rfl hpS]
  · rw [fderivWithin_congr hEq2 (hEq2 hp), hfd_y.hasFDerivWithinAt.fderivWithin (hu p hp),
      ← hFy_c1.partialSnd_eq_fderiv isOpen_goursatSquare le_rfl hpS]

private def charTriangle : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ 2}

/-- Sharp Picard bound `eq:parabolicKernelBound` on $\mathcal{T}$:
$|k(x, y)| \le \bar{\lambda} \mathrm{e}^{2\bar{\lambda} x}$. -/
theorem goursatKernel_sharp_bound {lam lamExt : ℝ → ℝ}
    (hlam_cont : ContinuousOn lam (Icc (0 : ℝ) 1)) (hlamExt : ContDiff ℝ 1 lamExt)
    (hext : EqOn lamExt lam (Icc (0 : ℝ) 1)) :
    ∀ p ∈ triangleIcc (0 : ℝ) 1,
      |goursatSquarePullback (fun _ ↦ 0) lamExt lamExt p.1 p.2| ≤
        lamBar lam * Real.exp (2 * lamBar lam * p.1) := by
  let H := goursatIter (fun _ ↦ 0) lamExt lamExt
  let Lbar : ℝ := lamBar lam
  have hL0 : 0 ≤ Lbar := lamBar_nonneg hlam_cont
  have hH_bnd : ∀ n : ℕ, ∀ q ∈ charTriangle,
      |H n q.1 q.2| ≤ (Lbar / 2) * (Lbar * (q.1 + q.2)) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      rintro ⟨ξ, η⟩ ⟨h0, hηξ, hsum⟩
      simp only [H, goursatIter, goursatBase, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := ξ)
        (f := fun α ↦ lamExt (α / 2)) (C := Lbar) fun α hα ↦ by
          rw [uIoc_of_le hηξ] at hα
          have hmem : α / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h0, hα.1], by linarith [hα.2]⟩
          rw [Real.norm_eq_abs, hext hmem]
          exact abs_le_lamBar hlam_cont hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hηξ)] at hn
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      calc (1 / 4 : ℝ) * |∫ α in η..ξ, lamExt (α / 2)|
          ≤ (1 / 4 : ℝ) * (Lbar * (ξ - η)) := by gcongr
        _ ≤ (1 / 4 : ℝ) * (Lbar * 2) := by gcongr; linarith
        _ = Lbar / 2 := by ring
    | succ n ih =>
      rintro ⟨ξ, η⟩ ⟨h0, hηξ, hsum⟩
      have hK_cont : ContinuousOn (goursatKernelWeight (fun _ ↦ (0 : ℝ)) lamExt).uncurry
          goursatBox :=
        (continuous_const.add (hlamExt.continuous.comp
          ((continuous_fst.sub continuous_snd).div_const 2))).continuousOn
      have hH_cont : ∀ m, ContinuousOn (H m).uncurry goursatBox := fun m ↦ by
        induction m with
        | zero => exact (continuous_goursatBase hlamExt.continuous).continuousOn
        | succ m' ihm => exact continuousOn_goursatStep continuous_const hlamExt.continuous ihm
      have hInner : ∀ α ∈ Icc η ξ,
          |∫ β in (0 : ℝ)..η, goursatKernelWeight (fun _ ↦ 0) lamExt α β * H n α β| ≤
            η * (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) * (α + η) ^ n := by
        intro α hα
        have h_bnd : ∀ β ∈ uIoc (0 : ℝ) η,
            ‖goursatKernelWeight (fun _ ↦ 0) lamExt α β * H n α β‖ ≤
              (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) * (α + η) ^ n := fun β hβ ↦ by
          rw [uIoc_of_le h0] at hβ
          have hq : (α, β) ∈ charTriangle :=
            ⟨hβ.1.le, hβ.2.trans hα.1, by linarith [hα.2, hβ.2]⟩
          have hmem : (α - β) / 2 ∈ Icc (0 : ℝ) 1 :=
            ⟨by linarith [hq.2.1], by linarith [hq.1, hq.2.2]⟩
          have hKw : |goursatKernelWeight (fun _ ↦ 0) lamExt α β| ≤ Lbar := by
            simp only [goursatKernelWeight, zero_add, hext hmem]
            exact abs_le_lamBar hlam_cont hmem
          have hpow : (α + β) ^ n ≤ (α + η) ^ n :=
            pow_le_pow_left₀ (by linarith [hq.1, hq.2.1]) (by linarith [hβ.2]) n
          rw [Real.norm_eq_abs, abs_mul]
          calc |goursatKernelWeight (fun _ ↦ 0) lamExt α β| * |H n α β|
              ≤ Lbar * ((Lbar / 2) * (Lbar * (α + β)) ^ n / (n.factorial : ℝ)) :=
                mul_le_mul hKw (ih (α, β) hq) (abs_nonneg _) hL0
            _ ≤ Lbar * ((Lbar / 2) * (Lbar ^ n * (α + η) ^ n) / (n.factorial : ℝ)) := by
                rw [mul_pow]; gcongr
            _ = (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) * (α + η) ^ n := by ring
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const h_bnd
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h0] at hn
        exact hn.trans_eq (by ring)
      have hOuter_int : IntervalIntegrable
          (fun α ↦ η * (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) * (α + η) ^ n) volume η ξ :=
        (continuous_const.mul ((continuous_id.add continuous_const).pow n)).intervalIntegrable _ _
      have hOuter_act : IntervalIntegrable
          (fun α ↦ ∫ β in (0 : ℝ)..η, goursatKernelWeight (fun _ ↦ 0) lamExt α β * H n α β)
          volume η ξ :=
        ((continuousOn_goursatInner hK_cont (hH_cont n)).comp (f := fun α : ℝ ↦ (α, η))
          (by fun_prop : ContinuousOn (fun α : ℝ ↦ (α, η)) (uIcc η ξ))
          fun α hα ↦ by
            rw [uIcc_of_le hηξ] at hα
            exact ⟨⟨by linarith [h0, hα.1], by linarith [hα.2, h0, hsum]⟩,
              ⟨by linarith, by linarith⟩⟩).intervalIntegrable
      have hn1 := intervalIntegral.norm_integral_le_integral_norm hηξ
        (μ := volume)
        (f := fun α ↦ ∫ β in (0 : ℝ)..η, goursatKernelWeight (fun _ ↦ 0) lamExt α β * H n α β)
      rw [Real.norm_eq_abs] at hn1
      have hmono : (∫ α in η..ξ, ‖∫ β in (0 : ℝ)..η,
          goursatKernelWeight (fun _ ↦ 0) lamExt α β * H n α β‖) ≤
          ∫ α in η..ξ, η * (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) * (α + η) ^ n :=
        intervalIntegral.integral_mono_on hηξ hOuter_act.norm hOuter_int fun α hα ↦ by
          simpa [Real.norm_eq_abs] using hInner α hα
      have hint_pow : (∫ α in η..ξ, (α + η) ^ n) =
          ((ξ + η) ^ (n + 1) - (η + η) ^ (n + 1)) / (n + 1 : ℝ) := by
        rw [intervalIntegral.integral_comp_add_right (fun s : ℝ ↦ s ^ n) η (a := η) (b := ξ),
          integral_pow]
      have h_eval : (∫ α in η..ξ, η * (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) * (α + η) ^ n) =
          η * (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) *
            (((ξ + η) ^ (n + 1) - (η + η) ^ (n + 1)) / (n + 1 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, hint_pow]
      have h_pow_pos : 0 ≤ (η + η) ^ (n + 1) := pow_nonneg (by linarith) _
      have h_diff_nn : 0 ≤ ((ξ + η) ^ (n + 1) - (η + η) ^ (n + 1)) / (n + 1 : ℝ) :=
        div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) _)) (by positivity)
      change |(1 / 4 : ℝ) * ∫ α in η..ξ, ∫ β in (0 : ℝ)..η,
        goursatKernelWeight (fun _ ↦ 0) lamExt α β * H n α β| ≤ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      calc (1 / 4 : ℝ) * |∫ α in η..ξ, ∫ β in (0 : ℝ)..η,
            goursatKernelWeight (fun _ ↦ 0) lamExt α β * H n α β|
          ≤ (1 / 4 : ℝ) * (η * (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) *
              (((ξ + η) ^ (n + 1) - (η + η) ^ (n + 1)) / (n + 1 : ℝ))) := by
              gcongr; exact hn1.trans (hmono.trans_eq h_eval)
        _ ≤ (1 / 4 : ℝ) * (1 * (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) *
              ((ξ + η) ^ (n + 1) / (n + 1 : ℝ))) := by
              have h_sub_le : ((ξ + η) ^ (n + 1) - (η + η) ^ (n + 1)) / (n + 1 : ℝ) ≤
                  (ξ + η) ^ (n + 1) / (n + 1 : ℝ) :=
                div_le_div_of_nonneg_right (sub_le_self _ h_pow_pos) (by positivity)
              gcongr
              linarith
        _ ≤ 1 * (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) *
              ((ξ + η) ^ (n + 1) / (n + 1 : ℝ)) := by
              have : 0 ≤ (Lbar ^ (n + 2) / (2 * (n.factorial : ℝ))) *
                  ((ξ + η) ^ (n + 1) / (n + 1 : ℝ)) := by
                have : 0 ≤ ξ + η := by linarith
                positivity
              linarith
        _ = (Lbar / 2) * (Lbar * (ξ + η)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
              rw [mul_pow, Nat.factorial_succ, Nat.cast_mul]; push_cast
              have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
              have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
              field_simp [hn1, hnf]
              ring
  rintro ⟨x, y⟩ hxy
  have hmem := mem_triangleIcc.1 hxy
  have hq : (x + y, x - y) ∈ charTriangle := ⟨by linarith, by linarith, by linarith⟩
  have hbox : (x + y, x - y) ∈ goursatBox :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hG_eq : goursatSquarePullback (fun _ ↦ 0) lamExt lamExt x y =
      ∑' n : ℕ, H n (x + y) (x - y) := by
    simp only [goursatSquarePullback, goursatSol, p3_of_mem hbox.1, p3_of_mem hbox.2]
    rfl
  rw [hG_eq]
  have hSum_bnd : Summable fun n : ℕ ↦
      (Lbar / 2) * (Lbar * (2 * x)) ^ n / (n.factorial : ℝ) := by
    simpa [mul_div_assoc] using
      (Real.summable_pow_div_factorial (Lbar * (2 * x))).mul_left (Lbar / 2)
  have hH_sum : Summable fun n : ℕ ↦ H n (x + y) (x - y) := by
    refine Summable.of_norm_bounded hSum_bnd fun n ↦ ?_
    rw [Real.norm_eq_abs]; exact (hH_bnd n (x + y, x - y) hq).trans_eq (by ring)
  have h_le := norm_tsum_le_tsum_norm hH_sum.norm
  rw [Real.norm_eq_abs] at h_le
  have h_tsum_le : (∑' n : ℕ, ‖H n (x + y) (x - y)‖) ≤
      ∑' n : ℕ, (Lbar / 2) * (Lbar * (2 * x)) ^ n / (n.factorial : ℝ) :=
    Summable.tsum_le_tsum (fun n ↦ by
      rw [Real.norm_eq_abs]; exact (hH_bnd n (x + y, x - y) hq).trans_eq (by ring))
      hH_sum.norm hSum_bnd
  have h_exp : (∑' n : ℕ, (Lbar / 2) * (Lbar * (2 * x)) ^ n / (n.factorial : ℝ)) =
      (Lbar / 2) * Real.exp (2 * Lbar * x) := by
    rw [show (fun n : ℕ ↦ (Lbar / 2) * (Lbar * (2 * x)) ^ n / (n.factorial : ℝ)) =
        fun n ↦ (Lbar / 2) * ((2 * Lbar * x) ^ n / (n.factorial : ℝ)) by ext n; ring,
      tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact h_le.trans (h_tsum_le.trans (h_exp ▸ by
    have : 0 ≤ Lbar * Real.exp (2 * Lbar * x) := mul_nonneg hL0 (Real.exp_pos _).le; linarith))

end PullbackAndBound

end Papers.arxiv_2401_02516

end
