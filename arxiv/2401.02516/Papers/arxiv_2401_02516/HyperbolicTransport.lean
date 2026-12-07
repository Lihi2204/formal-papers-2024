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
public import Papers.arxiv_2401_02516.HyperbolicKernel
public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import Mathlib.Analysis.Calculus.ContDiff.Defs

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
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Driven Transport PDE and Backstepping Correspondence for arXiv:2401.02516

Characteristic solution representation and $C^1([0, 1] \times [0, \infty))$ regularity for the
1D driven transport PDE $w_t - w_x = r(x) q(t)$, Grönwall exponential decay, and the forward and
backward Volterra backstepping PDE correspondence for `arXiv:2401.02516v2` Section 2.

## Main declarations

* `Papers.arxiv_2401_02516.hyperbolic_decay_of_deriv_le`.
* `Papers.arxiv_2401_02516.hyperbolicTransportSol`,
  `Papers.arxiv_2401_02516.hyperbolicTransportSol_c1_and_pde`,
  `Papers.arxiv_2401_02516.eq_characteristic_of_hyperbolicPDE`,
  `Papers.arxiv_2401_02516.eq_hyperbolicTransportSol_of_pde`.
* `Papers.arxiv_2401_02516.hyperbolicVolterraLowerTime`,
  `Papers.arxiv_2401_02516.hyperbolic_backstepping_forward_pde`,
  `Papers.arxiv_2401_02516.hyperbolic_backstepping_backward_pde`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`):
  * Backstepping PDE transformation (`\label{eq:hyperbolicBcskTrnsfm}`, L163-200) and driven
    transport representation (`\label{simple-hyper1}`, L290-302):
    `hyperbolicTransportSol_c1_and_pde`, `eq_characteristic_of_hyperbolicPDE`,
    `hyperbolic_backstepping_forward_pde`, `hyperbolic_backstepping_backward_pde`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Real Topology

/-! ### 1. Differential Inequality for Exponential Decay -/

section DecayHelper

/-- If $V \in C([0, \infty))$ has right-domain derivative $V'(t) \le -\lambda V(t)$ for all
$t \ge 0$, then $V(t) \le V(0) e^{-\lambda t}$ for all $t \ge 0$. -/
theorem hyperbolic_decay_of_deriv_le {V V' : ℝ → ℝ} {lam : ℝ}
    (hV : ContinuousOn V (Ici (0 : ℝ)))
    (hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hle : ∀ t ≥ (0 : ℝ), V' t ≤ -lam * V t) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 * Real.exp (-lam * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let φ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * V s
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul (hV.mono Icc_subset_Ici_self)
  have hφ_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt φ (Real.exp (lam * s) * (lam * V s + V' s)) (Ioo 0 t) s :=
    fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (lam * r))
          (Real.exp (lam * s) * lam) (Ioo 0 t) s :=
        ((Real.hasDerivAt_exp (lam * s)).comp s
          (((hasDerivAt_id s).const_mul lam).congr_deriv (mul_one _))).hasDerivWithinAt
      exact (hexp.mul ((hVd s hs.1.le).mono fun _ h ↦ h.1.le)).congr_deriv (by ring)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hφ_cont
    (by rwa [interior_Icc]) fun s hs ↦ by
      rw [interior_Icc] at hs
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs.1.le])
  have hφ_le := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  dsimp only [φ] at hφ_le
  rw [mul_zero, Real.exp_zero, one_mul] at hφ_le
  calc V t = Real.exp (-lam * t) * (Real.exp (lam * t) * V t) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-lam * t) * V 0 := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos _).le
    _ = V 0 * Real.exp (-lam * t) := mul_comm _ _

end DecayHelper

/-! ### 2. $C^1(\mathbb{R})$ Extensions, Partials-to-FDeriv, and Driven Transport PDE -/

section DrivenTransport

private def extIcc (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then φ 0 + derivWithin φ (Icc 0 1) 0 * x
  else if x ≤ 1 then φ x
  else φ 1 + derivWithin φ (Icc 0 1) 1 * (x - 1)

private def extIccDeriv (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin φ (Icc 0 1) (max 0 (min 1 x))

private lemma extIcc_eq {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : extIcc φ x = φ x := by
  simp [extIcc, not_lt.2 hx.1, hx.2]

private lemma extIccDeriv_eq {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    extIccDeriv φ x = derivWithin φ (Icc 0 1) x := by
  simp [extIccDeriv, min_eq_right hx.2, max_eq_right hx.1]

private lemma hasDerivAt_extIcc {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1)) (x : ℝ) :
    HasDerivAt (extIcc φ) (extIccDeriv φ x) x := by
  let d := derivWithin φ (Icc 0 1)
  have hd : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (d y) (Icc 0 1) y := fun y hy ↦
    (hφ.differentiableOn one_ne_zero y hy).hasDerivWithinAt
  have hcon_left : ∀ y : ℝ, HasDerivAt (fun t ↦ φ 0 + d 0 * t) (d 0) y := fun y ↦
    (((hasDerivAt_id y).const_mul (d 0)).const_add (φ 0)).congr_deriv (by ring)
  have hcon_right : ∀ y : ℝ, HasDerivAt (fun t ↦ φ 1 + d 1 * (t - 1)) (d 1) y := fun y ↦
    ((((hasDerivAt_id y).sub_const 1).const_mul (d 1)).const_add (φ 1)).congr_deriv (by ring)
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine ((hcon_left x).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hx0] with t ht
      simp [extIcc, d, show t < 0 from ht]
    · simp [extIccDeriv, min_eq_right (hx0.le.trans zero_le_one), max_eq_left hx0.le, d]
  · have hL : HasDerivWithinAt (extIcc φ) (d 0) (Iic 0) 0 := by
      refine (hcon_left 0).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [extIcc])
      rcases lt_or_eq_of_le ht with hlt | rfl
      · simp [extIcc, d, hlt]
      · simp [extIcc]
    have hR : HasDerivWithinAt (extIcc φ) (d 0) (Ici 0) 0 := by
      have hsub : Iio 1 ∩ Ici (0 : ℝ) ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.2, ht.1.le⟩
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 :=
        mem_nhdsWithin.2 ⟨Iio 1, isOpen_Iio, by norm_num, hsub⟩
      have hcc := (hd 0 (left_mem_Icc.2 zero_le_one)).congr
        (fun t ht ↦ extIcc_eq ht) (extIcc_eq (left_mem_Icc.2 zero_le_one))
      exact hcc.mono_of_mem_nhdsWithin hmem
    simpa [extIccDeriv, d, Iic_union_Ici] using hL.union hR
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hIoo : Icc (0 : ℝ) 1 ∈ 𝓝 x :=
        mem_of_superset (Ioo_mem_nhds hx0 hx1) Ioo_subset_Icc_self
      have hcc := (hd x ⟨hx0.le, hx1.le⟩).congr
        (fun t ht ↦ extIcc_eq ht) (extIcc_eq ⟨hx0.le, hx1.le⟩)
      simpa [extIccDeriv_eq ⟨hx0.le, hx1.le⟩, d] using hcc.hasDerivAt hIoo
    · have hL : HasDerivWithinAt (extIcc φ) (d 1) (Iic 1) 1 := by
        have hsub : Ioi 0 ∩ Iic (1 : ℝ) ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1.le, ht.2⟩
        have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Iic (1 : ℝ)] 1 :=
          mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, by norm_num, hsub⟩
        have hcc := (hd 1 (right_mem_Icc.2 zero_le_one)).congr
          (fun t ht ↦ extIcc_eq ht) (extIcc_eq (right_mem_Icc.2 zero_le_one))
        exact hcc.mono_of_mem_nhdsWithin hmem
      have hR : HasDerivWithinAt (extIcc φ) (d 1) (Ici 1) 1 := by
        refine (hcon_right 1).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [extIcc])
        rcases lt_or_eq_of_le ht with hgt | rfl
        · simp [extIcc, d, not_lt.2 (zero_le_one.trans hgt.le), not_le.2 hgt]
        · simp [extIcc]
      simpa [extIccDeriv, d, Iic_union_Ici] using hL.union hR
    · refine ((hcon_right x).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds hx1] with t ht
        simp [extIcc, d, not_lt.2 (zero_le_one.trans ht.le), not_le.2 ht]
      · simp [extIccDeriv, min_eq_left hx1.le, d]

private lemma continuous_extIccDeriv {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1)) :
    Continuous (extIccDeriv φ) :=
  (hφ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private def extIci (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then U 0 + derivWithin U (Ici (0 : ℝ)) 0 * t else U t

private def extIciDeriv (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin U (Ici (0 : ℝ)) (max 0 t)

private lemma extIci_eq {U : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) : extIci U t = U t := by
  simp [extIci, not_lt.2 ht]

private lemma extIciDeriv_eq {U : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    extIciDeriv U t = derivWithin U (Ici (0 : ℝ)) t := by
  simp [extIciDeriv, max_eq_right ht]

private lemma hasDerivAt_extIci {U : ℝ → ℝ} (hU : ContDiffOn ℝ 1 U (Ici (0 : ℝ))) (t : ℝ) :
    HasDerivAt (extIci U) (extIciDeriv U t) t := by
  let d := derivWithin U (Ici (0 : ℝ))
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt U (d s) (Ici (0 : ℝ)) s := fun s hs ↦
    (hU.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hcon_left : ∀ s : ℝ, HasDerivAt (fun τ ↦ U 0 + d 0 * τ) (d 0) s := fun s ↦
    (((hasDerivAt_id s).const_mul (d 0)).const_add (U 0)).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · refine ((hcon_left t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds ht0] with s hs; simp [extIci, d, show s < 0 from hs]
    · simp [extIciDeriv, max_eq_left ht0.le, d]
  · have hL : HasDerivWithinAt (extIci U) (d 0) (Iic 0) 0 := by
      refine (hcon_left 0).hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [extIci])
      rcases lt_or_eq_of_le hs with hlt | rfl
      · simp [extIci, d, hlt]
      · simp [extIci]
    have hR : HasDerivWithinAt (extIci U) (d 0) (Ici (0 : ℝ)) 0 :=
      (hd 0 le_rfl).congr (fun s hs ↦ extIci_eq hs) (extIci_eq le_rfl)
    simpa [extIciDeriv, d, Iic_union_Ici] using hL.union hR
  · have hcc := (hd t ht0.le).congr (fun s hs ↦ extIci_eq hs) (extIci_eq ht0.le)
    simpa [extIciDeriv_eq ht0.le, d] using hcc.hasDerivAt
      (mem_of_superset (Ioi_mem_nhds ht0) fun _ hs ↦ hs.le)

private lemma continuous_extIciDeriv {U : ℝ → ℝ} (hU : ContDiffOn ℝ 1 U (Ici (0 : ℝ))) :
    Continuous (extIciDeriv U) :=
  (hU.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp_continuous
    (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _

private def extContIci (q : ℝ → ℝ) (t : ℝ) : ℝ := q (max 0 t)

private lemma continuous_extContIci {q : ℝ → ℝ} (hq : ContinuousOn q (Ici (0 : ℝ))) :
    Continuous (extContIci q) :=
  hq.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _

private lemma extContIci_eq {q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) : extContIci q t = q t := by
  simp [extContIci, max_eq_right ht]

private lemma hasFDerivWithinAt_prod_of_partials {I J : Set ℝ}
    (hI : Convex ℝ I) (hJ : Convex ℝ J) {F Fx Ft : ℝ × ℝ → ℝ}
    (hFx : ContinuousOn Fx (I ×ˢ J)) (hFt : ContinuousOn Ft (I ×ˢ J))
    (hd1 : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun ξ ↦ F (ξ, p.2)) (Fx p) I p.1)
    (hd2 : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun τ ↦ F (p.1, τ)) (Ft p) J p.2)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) :
    HasFDerivWithinAt F
      (Fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (I ×ˢ J) p₀ := by
  rcases p₀ with ⟨x₀, t₀⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hFx_d⟩ := Metric.continuousOn_iff.1 hFx (x₀, t₀) hp₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hFt_d⟩ := Metric.continuousOn_iff.1 hFt (x₀, t₀) hp₀ (ε / 2) (half_pos hε)
  refine Metric.mem_nhdsWithin_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨x, t⟩ ⟨hdist, hxt⟩
  have hnorm : max |x - x₀| |t - t₀| < min δ₁ δ₂ := by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] using hdist
  have hmx : |F (x, t) - F (x₀, t) - Fx (x₀, t₀) * (x - x₀)| ≤ (ε / 2) * |x - x₀| := by
    have hsub : uIcc x₀ x ⊆ I := hI.ordConnected.uIcc_subset hp₀.1 hxt.1
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun ξ ↦ F (ξ, t) - Fx (x₀, t₀) * ξ)
      (f' := fun ξ ↦ Fx (ξ, t) - Fx (x₀, t₀)) (s := uIcc x₀ x) (C := ε / 2)
      (fun ξ hξ ↦ ((hd1 (ξ, t) ⟨hsub hξ, hxt.2⟩).mono hsub).sub
        (((hasDerivAt_id' ξ).hasDerivWithinAt.const_mul (Fx (x₀, t₀))).congr_deriv (mul_one _)))
      (fun ξ hξ ↦ by
        have hhd : dist (ξ, t) (x₀, t₀) < δ₁ := by
          simpa [Prod.dist_eq, Real.dist_eq] using max_lt
            ((abs_sub_left_of_mem_uIcc hξ).trans_lt
              ((le_max_left _ _).trans_lt (hnorm.trans_le (min_le_left _ _))))
            ((le_max_right _ _).trans_lt (hnorm.trans_le (min_le_left _ _)))
        simpa [Real.norm_eq_abs, Real.dist_eq] using (hFx_d (ξ, t) ⟨hsub hξ, hxt.2⟩ hhd).le)
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, show (F (x, t) - Fx (x₀, t₀) * x) -
      (F (x₀, t) - Fx (x₀, t₀) * x₀) = F (x, t) - F (x₀, t) - Fx (x₀, t₀) * (x - x₀) by ring]
      using hmvt
  have hmt : |F (x₀, t) - F (x₀, t₀) - Ft (x₀, t₀) * (t - t₀)| ≤ (ε / 2) * |t - t₀| := by
    have hsub : uIcc t₀ t ⊆ J := hJ.ordConnected.uIcc_subset hp₀.2 hxt.2
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ ↦ F (x₀, τ) - Ft (x₀, t₀) * τ)
      (f' := fun τ ↦ Ft (x₀, τ) - Ft (x₀, t₀)) (s := uIcc t₀ t) (C := ε / 2)
      (fun τ hτ ↦ ((hd2 (x₀, τ) ⟨hp₀.1, hsub hτ⟩).mono hsub).sub
        (((hasDerivAt_id' τ).hasDerivWithinAt.const_mul (Ft (x₀, t₀))).congr_deriv (mul_one _)))
      (fun τ hτ ↦ by
        have hhd : dist (x₀, τ) (x₀, t₀) < δ₂ := by
          simpa [Prod.dist_eq, Real.dist_eq, dist_self] using
            (abs_sub_left_of_mem_uIcc hτ).trans_lt
              ((le_max_right _ _).trans_lt (hnorm.trans_le (min_le_right _ _)))
        simpa [Real.norm_eq_abs, Real.dist_eq] using (hFt_d (x₀, τ) ⟨hp₀.1, hsub hτ⟩ hhd).le)
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, show (F (x₀, t) - Ft (x₀, t₀) * t) -
      (F (x₀, t₀) - Ft (x₀, t₀) * t₀) = F (x₀, t) - F (x₀, t₀) - Ft (x₀, t₀) * (t - t₀) by ring]
      using hmvt
  have hclm : (Fx (x₀, t₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Ft (x₀, t₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((x, t) - (x₀, t₀)) =
      Fx (x₀, t₀) * (x - x₀) + Ft (x₀, t₀) * (t - t₀) := by simp [smul_eq_mul]
  change ‖F (x, t) - F (x₀, t₀) - (Fx (x₀, t₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Ft (x₀, t₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((x, t) - (x₀, t₀))‖ ≤ ε * ‖(x, t) - (x₀, t₀)‖
  rw [Real.norm_eq_abs, hclm]
  have hsplit : F (x, t) - F (x₀, t₀) - (Fx (x₀, t₀) * (x - x₀) + Ft (x₀, t₀) * (t - t₀)) =
      (F (x, t) - F (x₀, t) - Fx (x₀, t₀) * (x - x₀)) +
        (F (x₀, t) - F (x₀, t₀) - Ft (x₀, t₀) * (t - t₀)) := by ring
  have hxn : |x - x₀| ≤ ‖(x, t) - (x₀, t₀)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have htn : |t - t₀| ≤ ‖(x, t) - (x₀, t₀)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hsum : |F (x, t) - F (x₀, t₀) - (Fx (x₀, t₀) * (x - x₀) + Ft (x₀, t₀) * (t - t₀))| ≤
      |F (x, t) - F (x₀, t) - Fx (x₀, t₀) * (x - x₀)| +
        |F (x₀, t) - F (x₀, t₀) - Ft (x₀, t₀) * (t - t₀)| := by
    rw [hsplit]; exact abs_add_le _ _
  linarith [hsum, hmx, hmt, mul_le_mul_of_nonneg_left hxn (half_pos hε).le,
    mul_le_mul_of_nonneg_left htn (half_pos hε).le]

private def tKernelInt (R Q : ℝ → ℝ) (c x t : ℝ) : ℝ :=
  ∫ τ in (c * (t + x - 1))..t, R (t + x - τ) * Q τ

private def tKernelIntDx (R R' Q : ℝ → ℝ) (c x t : ℝ) : ℝ :=
  -(R (t + x - c * (t + x - 1)) * Q (c * (t + x - 1))) * c +
    ∫ τ in (c * (t + x - 1))..t, R' (t + x - τ) * Q τ

private def tKernelIntDt (R R' Q : ℝ → ℝ) (c x t : ℝ) : ℝ :=
  R x * Q t - (R (t + x - c * (t + x - 1)) * Q (c * (t + x - 1))) * c +
    ∫ τ in (c * (t + x - 1))..t, R' (t + x - τ) * Q τ

private lemma continuous_tKernel_base {R' Q : ℝ → ℝ} (hR' : Continuous R') (hQ : Continuous Q)
    (c : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ ∫ τ in (c * (p.2 + p.1 - 1))..p.2, R' (p.2 + p.1 - τ) * Q τ := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦ R' (p.2 + p.1 - τ) * Q τ
  have hF : Continuous F.uncurry :=
    (hR'.comp ((continuous_snd.comp continuous_fst).add (continuous_fst.comp continuous_fst)
      |>.sub continuous_snd)).mul (hQ.comp continuous_snd)
  have h1 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, F p τ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF continuous_snd
  have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..(c * (p.2 + p.1 - 1)), F p τ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF
      (continuous_const.mul ((continuous_snd.add continuous_fst).sub continuous_const))
  refine (h1.sub h2).congr fun p ↦ ?_
  have hint : ∀ a b : ℝ, IntervalIntegrable (F p) volume a b := fun _ _ ↦
    ((hR'.comp (continuous_const.sub continuous_id)).mul hQ).continuousOn.intervalIntegrable
  rw [Pi.sub_apply]
  simpa only [F] using intervalIntegral.integral_interval_sub_left (hint 0 p.2)
    (hint 0 (c * (p.2 + p.1 - 1)))

private lemma continuous_tKernelIntDx {R R' Q : ℝ → ℝ} (hR : Continuous R) (hR' : Continuous R')
    (hQ : Continuous Q) (c : ℝ) : Continuous (tKernelIntDx R R' Q c).uncurry :=
  ((hR.comp ((continuous_snd.add continuous_fst).sub
    (continuous_const.mul ((continuous_snd.add continuous_fst).sub continuous_const)))).mul
    (hQ.comp (continuous_const.mul
      ((continuous_snd.add continuous_fst).sub continuous_const)))).neg.mul continuous_const
    |>.add (continuous_tKernel_base hR' hQ c)

private lemma continuous_tKernelIntDt {R R' Q : ℝ → ℝ} (hR : Continuous R) (hR' : Continuous R')
    (hQ : Continuous Q) (c : ℝ) : Continuous (tKernelIntDt R R' Q c).uncurry :=
  (((hR.comp continuous_fst).mul (hQ.comp continuous_snd)).sub
    (((hR.comp ((continuous_snd.add continuous_fst).sub
      (continuous_const.mul ((continuous_snd.add continuous_fst).sub continuous_const)))).mul
      (hQ.comp (continuous_const.mul
        ((continuous_snd.add continuous_fst).sub continuous_const)))).mul continuous_const)).add
    (continuous_tKernel_base hR' hQ c)

private lemma hasFDerivAt_tKernelInt {R R' Q : ℝ → ℝ}
    (hRd : ∀ z : ℝ, HasDerivAt R (R' z) z) (hR' : Continuous R') (hQ : Continuous Q) (c : ℝ)
    (p₀ : ℝ × ℝ) :
    HasFDerivAt (tKernelInt R Q c).uncurry
      (tKernelIntDx R R' Q c p₀.1 p₀.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        tKernelIntDt R R' Q c p₀.1 p₀.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  have hR : Continuous R := continuous_iff_continuousAt.2 fun z ↦ (hRd z).continuousAt
  rw [← hasFDerivWithinAt_univ, ← univ_prod_univ]
  refine hasFDerivWithinAt_prod_of_partials convex_univ convex_univ
    (continuous_tKernelIntDx hR hR' hQ c).continuousOn
    (continuous_tKernelIntDt hR hR' hQ c).continuousOn
    ?_ ?_ (mk_mem_prod (mem_univ p₀.1) (mem_univ p₀.2))
  · rintro ⟨x, y⟩ _
    let A : ℝ := min 0 (min y (c * (y + x - 1))) - (|c| + 1)
    let B : ℝ := max 0 (max y (c * (y + x - 1))) + (|c| + 1)
    let F : ℝ → ℝ → ℝ := fun τ s ↦ R (y + s - τ) * Q τ
    let Fs : ℝ → ℝ → ℝ := fun τ s ↦ R' (y + s - τ) * Q τ
    have hF_c : ContinuousOn F.uncurry (Icc A B ×ˢ Icc (x - 1) (x + 1)) :=
      ((hR.comp (continuous_const.add continuous_snd |>.sub continuous_fst)).mul
        (hQ.comp continuous_fst)).continuousOn
    have hFs_c : ContinuousOn Fs.uncurry (Icc A B ×ˢ Icc (x - 1) (x + 1)) :=
      ((hR'.comp (continuous_const.add continuous_snd |>.sub continuous_fst)).mul
        (hQ.comp continuous_fst)).continuousOn
    have hdrv : ∀ τ ∈ Icc A B, ∀ s ∈ Icc (x - 1) (x + 1),
        HasDerivAt (fun σ ↦ F τ σ) (Fs τ s) s := fun τ _ s _ ↦
      (((hRd (y + s - τ)).comp s (((hasDerivAt_id s).const_add y).sub_const τ)).mul_const
        (Q τ)).congr_deriv (by ring)
    have hmin_y : min 0 (min y (c * (y + x - 1))) ≤ y := (min_le_right _ _).trans (min_le_left _ _)
    have hmin_c : min 0 (min y (c * (y + x - 1))) ≤ c * (y + x - 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmax_y : y ≤ max 0 (max y (c * (y + x - 1))) := (le_max_left _ _).trans (le_max_right _ _)
    have hmax_c : c * (y + x - 1) ≤ max 0 (max y (c * (y + x - 1))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hbd : ∀ᶠ s in 𝓝 x, c * (y + s - 1) ∈ Icc A B := by
      filter_upwards [Ioo_mem_nhds (sub_one_lt x) (lt_add_one x)] with s hs
      have hsx : |s - x| ≤ 1 := (abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩).le
      have h1 : |c * (s - x)| ≤ |c| := by
        simpa [abs_mul, mul_one] using mul_le_mul_of_nonneg_left hsx (abs_nonneg c)
      have h2 : |c * (y + s - 1) - c * (y + x - 1)| ≤ |c| := by
        simpa [show c * (y + s - 1) - c * (y + x - 1) = c * (s - x) by ring] using h1
      rcases abs_le.1 h2 with ⟨hl, hr⟩
      exact ⟨by dsimp [A]; linarith, by dsimp [B]; linarith⟩
    have hy_mem : y ∈ Icc A B :=
      ⟨by dsimp [A]; linarith [abs_nonneg c], by dsimp [B]; linarith [abs_nonneg c]⟩
    have hr_drv : HasDerivAt (fun s ↦ c * (y + s - 1)) c x :=
      ((((hasDerivAt_id x).const_add y).sub_const 1).const_mul c).congr_deriv (by ring)
    exact ((intervalIntegral.hasDerivAt_integral_lower_of_continuousOn zero_lt_one hF_c hFs_c hdrv
      hy_mem hbd hr_drv).congr_deriv (by simp [tKernelIntDx, F, Fs])).hasDerivWithinAt
  · rintro ⟨x, y⟩ _
    let A : ℝ := min 0 (min y (c * (y + x - 1))) - (|c| + 2)
    let B : ℝ := max 0 (max y (c * (y + x - 1))) + (|c| + 2)
    let F : ℝ → ℝ → ℝ := fun τ s ↦ R (s + x - τ) * Q τ
    let Fs : ℝ → ℝ → ℝ := fun τ s ↦ R' (s + x - τ) * Q τ
    have hF_c : ContinuousOn F.uncurry (Icc A B ×ˢ Icc (y - 1) (y + 1)) :=
      ((hR.comp (continuous_snd.add continuous_const |>.sub continuous_fst)).mul
        (hQ.comp continuous_fst)).continuousOn
    have hFs_c : ContinuousOn Fs.uncurry (Icc A B ×ˢ Icc (y - 1) (y + 1)) :=
      ((hR'.comp (continuous_snd.add continuous_const |>.sub continuous_fst)).mul
        (hQ.comp continuous_fst)).continuousOn
    have hdrv : ∀ τ ∈ Icc A B, ∀ s ∈ Icc (y - 1) (y + 1),
        HasDerivAt (fun σ ↦ F τ σ) (Fs τ s) s := fun τ _ s _ ↦
      (((hRd (s + x - τ)).comp s (((hasDerivAt_id s).add_const x).sub_const τ)).mul_const
        (Q τ)).congr_deriv (by ring)
    have hmin_y : min 0 (min y (c * (y + x - 1))) ≤ y := (min_le_right _ _).trans (min_le_left _ _)
    have hmin_c : min 0 (min y (c * (y + x - 1))) ≤ c * (y + x - 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmax_y : y ≤ max 0 (max y (c * (y + x - 1))) := (le_max_left _ _).trans (le_max_right _ _)
    have hmax_c : c * (y + x - 1) ≤ max 0 (max y (c * (y + x - 1))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hbd_r : ∀ᶠ s in 𝓝 y, c * (s + x - 1) ∈ Icc A B := by
      filter_upwards [Ioo_mem_nhds (sub_one_lt y) (lt_add_one y)] with s hs
      have hsy : |s - y| ≤ 1 := (abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩).le
      have h1 : |c * (s - y)| ≤ |c| := by
        simpa [abs_mul, mul_one] using mul_le_mul_of_nonneg_left hsy (abs_nonneg c)
      have h2 : |c * (s + x - 1) - c * (y + x - 1)| ≤ |c| := by
        simpa [show c * (s + x - 1) - c * (y + x - 1) = c * (s - y) by ring] using h1
      rcases abs_le.1 h2 with ⟨hl, hr⟩
      exact ⟨by dsimp [A]; linarith, by dsimp [B]; linarith⟩
    have hbd_s : ∀ᶠ s in 𝓝 y, s ∈ Icc A B := by
      filter_upwards [Ioo_mem_nhds (sub_one_lt y) (lt_add_one y)] with s hs
      exact ⟨by dsimp [A]; linarith [hs.1, abs_nonneg c],
        by dsimp [B]; linarith [hs.2, abs_nonneg c]⟩
    have hr_drv : HasDerivAt (fun s ↦ c * (s + x - 1)) c y :=
      ((((hasDerivAt_id y).add_const x).sub_const 1).const_mul c).congr_deriv (by ring)
    exact ((intervalIntegral.hasDerivAt_integral_of_continuousOn zero_lt_one hF_c hFs_c hdrv hbd_r
      hbd_s hr_drv (hasDerivAt_id y)).congr_deriv
        (by simp [tKernelIntDt, F, Fs])).hasDerivWithinAt

/-- Explicit characteristic solution to the 1D driven transport PDE $w_t - w_x = r(x) q(t)$,
$w(1, t) = U(t)$, $w(x, 0) = w_0(x)$. -/
def hyperbolicTransportSol (r q U w₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x + t ≤ 1 then w₀ (x + t) + ∫ τ in (0 : ℝ)..t, r (t + x - τ) * q τ
  else U (t + x - 1) + ∫ τ in (t + x - 1)..t, r (t + x - τ) * q τ

/-- Function-level definitional formula for `hyperbolicTransportSol`. -/
theorem hyperbolicTransportSol_def (r q U w₀ : ℝ → ℝ) :
    hyperbolicTransportSol r q U w₀ = fun x t ↦
      if x + t ≤ 1 then w₀ (x + t) + ∫ τ in (0 : ℝ)..t, r (t + x - τ) * q τ
      else U (t + x - 1) + ∫ τ in (t + x - 1)..t, r (t + x - τ) * q τ := by rfl

/-- Pointwise evaluation formula for `hyperbolicTransportSol`. -/
@[simp, grind =]
theorem hyperbolicTransportSol_apply (r q U w₀ : ℝ → ℝ) (x t : ℝ) :
    hyperbolicTransportSol r q U w₀ x t =
      if x + t ≤ 1 then w₀ (x + t) + ∫ τ in (0 : ℝ)..t, r (t + x - τ) * q τ
      else U (t + x - 1) + ∫ τ in (t + x - 1)..t, r (t + x - τ) * q τ := by rfl

/-- Regularity ($C^1([0, 1] \times [0, \infty))$) and PDE/BC/IC verification for
`hyperbolicTransportSol r q U w₀` under compatibility conditions at $(1, 0)$. -/
theorem hyperbolicTransportSol_c1_and_pde {r q U w₀ : ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Ici (0 : ℝ)))
    (hU : ContDiffOn ℝ 1 U (Ici (0 : ℝ))) (hw₀ : ContDiffOn ℝ 1 w₀ (Icc (0 : ℝ) 1))
    (hbc : w₀ 1 = U 0)
    (hdc : derivWithin U (Ici (0 : ℝ)) 0 = derivWithin w₀ (Icc (0 : ℝ) 1) 1 + r 1 * q 0) :
    ContDiffOn ℝ 1 (hyperbolicTransportSol r q U w₀).uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
        derivWithin (fun τ ↦ hyperbolicTransportSol r q U w₀ x τ) (Ici (0 : ℝ)) t -
          derivWithin (fun ξ ↦ hyperbolicTransportSol r q U w₀ ξ t) (Icc (0 : ℝ) 1) x =
          r x * q t) ∧
      (∀ t ≥ (0 : ℝ), hyperbolicTransportSol r q U w₀ 1 t = U t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, hyperbolicTransportSol r q U w₀ x 0 = w₀ x) := by
  let R := extIcc r; let R' := extIccDeriv r
  let W := extIcc w₀; let W' := extIccDeriv w₀
  let Ue := extIci U; let Ue' := extIciDeriv U
  let Q := extContIci q
  have hRd := hasDerivAt_extIcc hr
  have hR_c : Continuous R := continuous_iff_continuousAt.2 fun z ↦ (hRd z).continuousAt
  have hR'_c := continuous_extIccDeriv hr
  have hWd := hasDerivAt_extIcc hw₀
  have hW_c : Continuous W := continuous_iff_continuousAt.2 fun z ↦ (hWd z).continuousAt
  have hW'_c := continuous_extIccDeriv hw₀
  have hUd := hasDerivAt_extIci hU
  have hU_c : Continuous Ue := continuous_iff_continuousAt.2 fun z ↦ (hUd z).continuousAt
  have hU'_c := continuous_extIciDeriv hU
  have hQ_c := continuous_extContIci hq
  let w₁ : ℝ × ℝ → ℝ := fun p ↦ W (p.1 + p.2) + tKernelInt R Q 0 p.1 p.2
  let w₂ : ℝ × ℝ → ℝ := fun p ↦ Ue (p.2 + p.1 - 1) + tKernelInt R Q 1 p.1 p.2
  let L₁ : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
    (W' (p.1 + p.2) + tKernelIntDx R R' Q 0 p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (W' (p.1 + p.2) + tKernelIntDt R R' Q 0 p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L₂ : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
    (Ue' (p.2 + p.1 - 1) + tKernelIntDx R R' Q 1 p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Ue' (p.2 + p.1 - 1) + tKernelIntDt R R' Q 1 p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hw₁_fd : ∀ p, HasFDerivAt w₁ (L₁ p) p := fun p ↦ by
    have hc := (hWd (p.1 + p.2)).hasFDerivAt.comp p (hasFDerivAt_fst.add hasFDerivAt_snd)
    have hW_p : HasFDerivAt (fun q : ℝ × ℝ ↦ W (q.1 + q.2))
        (W' (p.1 + p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          W' (p.1 + p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hc.congr_fderiv (by ext <;> simp [W', smul_eq_mul])
    exact (hW_p.add (hasFDerivAt_tKernelInt hRd hR'_c hQ_c 0 p)).congr_fderiv
      (by ext <;> (simp [L₁, smul_eq_mul]; ring))
  have hw₂_fd : ∀ p, HasFDerivAt w₂ (L₂ p) p := fun p ↦ by
    have hc := (hUd (p.2 + p.1 - 1)).hasFDerivAt.comp p
      ((hasFDerivAt_snd.add hasFDerivAt_fst).sub_const 1)
    have hU_p : HasFDerivAt (fun q : ℝ × ℝ ↦ Ue (q.2 + q.1 - 1))
        (Ue' (p.2 + p.1 - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Ue' (p.2 + p.1 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hc.congr_fderiv (by ext <;> simp [Ue', smul_eq_mul])
    exact (hU_p.add (hasFDerivAt_tKernelInt hRd hR'_c hQ_c 1 p)).congr_fderiv
      (by ext <;> (simp [L₂, smul_eq_mul]; ring))
  have hmatch_val : ∀ p : ℝ × ℝ, p.1 + p.2 = 1 → w₁ p = w₂ p := fun p hp ↦ by
    have hp' : p.2 + p.1 - 1 = 0 := by linarith
    dsimp only [w₁, w₂, W, Ue, tKernelInt]
    rw [hp, hp', zero_mul, one_mul, extIcc_eq (right_mem_Icc.2 zero_le_one), extIci_eq le_rfl,
      hbc]
  have hmatch_L : ∀ p : ℝ × ℝ, p.1 + p.2 = 1 → L₁ p = L₂ p := fun p hp ↦ by
    have hp' : p.2 + p.1 - 1 = 0 := by linarith
    have hR1 : R 1 = r 1 := extIcc_eq (right_mem_Icc.2 zero_le_one)
    have hQ0 : Q 0 = q 0 := extContIci_eq le_rfl
    have hW1 : W' 1 = derivWithin w₀ (Icc 0 1) 1 := extIccDeriv_eq (right_mem_Icc.2 zero_le_one)
    have hU0 : Ue' 0 = derivWithin U (Ici 0) 0 := extIciDeriv_eq le_rfl
    have h11 : R (p.2 + p.1) = r 1 := by rw [show p.2 + p.1 = 1 by linarith]; exact hR1
    have hDx : W' (p.1 + p.2) + tKernelIntDx R R' Q 0 p.1 p.2 =
        Ue' (p.2 + p.1 - 1) + tKernelIntDx R R' Q 1 p.1 p.2 := by
      simp only [tKernelIntDx, hp, hp', mul_zero, sub_zero, zero_add, h11, hQ0, hW1, hU0, hdc]
      ring
    have hDt : W' (p.1 + p.2) + tKernelIntDt R R' Q 0 p.1 p.2 =
        Ue' (p.2 + p.1 - 1) + tKernelIntDt R R' Q 1 p.1 p.2 := by
      simp only [tKernelIntDt, hp, hp', mul_zero, sub_zero, h11, hQ0, hW1, hU0, hdc]
      ring
    ext <;> simp [L₁, L₂, hDx, hDt]
  let wExt : ℝ × ℝ → ℝ := fun p ↦ if p.1 + p.2 ≤ 1 then w₁ p else w₂ p
  let LExt : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦ if p.1 + p.2 ≤ 1 then L₁ p else L₂ p
  have hwExt_fd : ∀ p : ℝ × ℝ, HasFDerivAt wExt (LExt p) p := fun p ↦ by
    rcases lt_trichotomy (p.1 + p.2) 1 with hp | hp | hp
    · have hmem : {q : ℝ × ℝ | q.1 + q.2 < 1} ∈ 𝓝 p :=
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).mem_nhds hp
      refine ((hw₁_fd p).congr_of_eventuallyEq ?_).congr_fderiv (by simp [LExt, hp.le])
      filter_upwards [hmem] with q hq; simp [wExt, hq.le]
    · have hw1 := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 (hw₁_fd p))
      have hw2 := Asymptotics.isLittleO_iff.1
        (hasFDerivAt_iff_isLittleO_nhds_zero.1 ((hw₂_fd p).congr_fderiv (hmatch_L p hp).symm))
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
      filter_upwards [hw1 hε, hw2 hε] with v hv1 hv2
      dsimp only [LExt, wExt]
      simp only [hp, le_rfl, ↓reduceIte]
      split_ifs
      · exact hv1
      · rw [hmatch_val p hp]; exact hv2
    · have hmem : {q : ℝ × ℝ | 1 < q.1 + q.2} ∈ 𝓝 p :=
        (isOpen_lt continuous_const (continuous_fst.add continuous_snd)).mem_nhds hp
      refine ((hw₂_fd p).congr_of_eventuallyEq ?_).congr_fderiv (by simp [LExt, not_le.2 hp])
      filter_upwards [hmem] with q hq; simp [wExt, not_le.2 hq]
  have hL₁_c : Continuous L₁ :=
    (((hW'_c.comp (continuous_fst.add continuous_snd)).add
      (continuous_tKernelIntDx hR_c hR'_c hQ_c 0)).smul continuous_const).add
      (((hW'_c.comp (continuous_fst.add continuous_snd)).add
        (continuous_tKernelIntDt hR_c hR'_c hQ_c 0)).smul continuous_const)
  have hL₂_c : Continuous L₂ :=
    (((hU'_c.comp ((continuous_snd.add continuous_fst).sub continuous_const)).add
      (continuous_tKernelIntDx hR_c hR'_c hQ_c 1)).smul continuous_const).add
      (((hU'_c.comp ((continuous_snd.add continuous_fst).sub continuous_const)).add
        (continuous_tKernelIntDt hR_c hR'_c hQ_c 1)).smul continuous_const)
  have hLExt_c : Continuous LExt :=
    Continuous.if_le hL₁_c hL₂_c (continuous_fst.add continuous_snd) continuous_const
      fun p hp ↦ hmatch_L p hp
  have hwExt_c1 : ContDiff ℝ 1 wExt := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun p ↦ (hwExt_fd p).differentiableAt, ?_⟩
    have hfeq : fderiv ℝ wExt = LExt := funext fun p ↦ (hwExt_fd p).fderiv
    rw [hfeq]; exact hLExt_c
  have heq_on : EqOn (hyperbolicTransportSol r q U w₀).uncurry wExt (Icc (0 : ℝ) 1 ×ˢ Ici 0) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    dsimp only at hx ht
    rw [mem_Icc] at hx; rw [mem_Ici] at ht
    dsimp only [Function.uncurry, hyperbolicTransportSol, wExt, w₁, w₂, W, R, Q, Ue, tKernelInt]
    split_ifs with hxt
    · rw [extIcc_eq ⟨by linarith [hx.1, ht], hxt⟩, zero_mul]; congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht] at hτ
      rw [extIcc_eq ⟨by linarith [hτ.2, hx.1], by linarith [hτ.1, hxt]⟩, extContIci_eq hτ.1]
    · have h1lt : 1 < x + t := lt_of_not_ge hxt
      rw [extIci_eq (by linarith), one_mul]; congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le (by linarith [hx.2])] at hτ
      rw [extIcc_eq ⟨by linarith [hτ.2, hx.1], by linarith [hτ.1]⟩,
        extContIci_eq (by linarith [hτ.1])]
  refine ⟨hwExt_c1.contDiffOn.congr heq_on, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hfd := (hwExt_fd (x, t)).hasFDerivWithinAt.congr
      (fun p hp ↦ heq_on hp) (heq_on ⟨hx, ht⟩)
    have hdx_c := hfd.comp_hasDerivWithinAt x
      ((hasDerivAt_id' x).hasDerivWithinAt.prodMk (hasDerivWithinAt_const x (Icc 0 1) t))
      (t := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) fun _ hξ ↦ mk_mem_prod hξ ht
    have hdx : derivWithin (fun ξ ↦ hyperbolicTransportSol r q U w₀ ξ t) (Icc (0 : ℝ) 1) x =
        LExt (x, t) (1, 0) := by
      simpa [Function.comp_def] using hdx_c.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    have hdt : derivWithin (fun τ ↦ hyperbolicTransportSol r q U w₀ x τ) (Ici (0 : ℝ)) t =
        LExt (x, t) (0, 1) :=
      (hfd.comp_hasDerivWithinAt t
        ((hasDerivWithinAt_const t (Ici 0) x).prodMk (hasDerivAt_id' t).hasDerivWithinAt)
        (t := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))
        fun _ hτ ↦ mk_mem_prod hx hτ).derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hdt, hdx]
    dsimp only [LExt]; split_ifs
    · simp only [L₁, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
        smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      simp [tKernelIntDt, tKernelIntDx, R, Q, extIcc_eq hx, extContIci_eq ht]
    · simp only [L₂, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
        smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      simp [tKernelIntDt, tKernelIntDx, R, Q, extIcc_eq hx, extContIci_eq ht]
  · intro t ht; dsimp only [hyperbolicTransportSol]
    split_ifs with h1t
    · have ht0 : t = 0 := by linarith
      subst ht0; simp [hbc]
    · simp [show t + 1 - 1 = t by ring]
  · intro x hx; dsimp only [hyperbolicTransportSol]
    split_ifs with hx0
    · simp
    · exfalso; exact hx0 (by linarith [hx.2])

/-- Characteristic integration identity for any $C^1([0, 1] \times [0, \infty))$ solution to
$w_t - w_x = r(x) q(t)$. -/
theorem eq_characteristic_of_hyperbolicPDE {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {r q : ℝ → ℝ}
    (hr : ContinuousOn r (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Ici (0 : ℝ)))
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
      derivWithin (fun τ ↦ w x τ) (Ici (0 : ℝ)) t -
        derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) x = r x * q t)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    let L := min (1 - x) t
    w x t = w (x + L) (t - L) + ∫ τ in (t - L)..t, r (t + x - τ) * q τ := by
  intro L
  rcases eq_or_lt_of_le (le_min (sub_nonneg.2 hx.2) ht) with hL0 | hL
  · have hL0' : L = 0 := hL0.symm; simp [hL0']
  · let φ : ℝ → ℝ := fun s ↦ w (x + s) (t - s)
    have hL1 : L ≤ 1 - x := min_le_left _ _
    have hL2 : L ≤ t := min_le_right _ _
    have hmap : MapsTo (fun s : ℝ ↦ (x + s, t - s)) (Icc 0 L) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
      fun s hs ↦ ⟨⟨by linarith [hx.1, hs.1], by linarith [hs.2, hL1]⟩,
        mem_Ici.2 (by linarith [hs.2, hL2])⟩
    have hφ_cont : ContinuousOn φ (Icc 0 L) :=
      hw.continuousOn.comp (continuous_const.add continuous_id |>.prodMk
        (continuous_const.sub continuous_id)).continuousOn hmap
    have hφ_deriv : ∀ s ∈ Ioo 0 L, HasDerivAt φ (-(r (x + s) * q (t - s))) s := fun s hs ↦ by
      have h_open : (x + s, t - s) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) :=
        ⟨⟨by linarith [hx.1, hs.1], by linarith [hs.2, hL1]⟩, mem_Ioi.2 (by linarith [hs.2, hL2])⟩
      have hnhds : Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) ∈ 𝓝 (x + s, t - s) :=
        mem_of_superset ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds h_open)
          (Set.prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self)
      have hmem := hmap (Ioo_subset_Icc_self hs)
      have hfd : HasFDerivAt w.uncurry
          (fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x + s, t - s))
          (x + s, t - s) :=
        (hw.differentiableOn one_ne_zero _ hmem).hasFDerivWithinAt.hasFDerivAt hnhds
      have hdx_c := hfd.comp_hasDerivWithinAt (x + s)
        ((hasDerivAt_id' (x + s)).hasDerivWithinAt.prodMk
          (hasDerivWithinAt_const (x + s) (Icc 0 1) (t - s)))
      have hdx : fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x + s, t - s) (1, 0) =
          derivWithin (fun ξ ↦ w ξ (t - s)) (Icc (0 : ℝ) 1) (x + s) := by
        simpa [Function.comp_def] using
          (hdx_c.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hmem.1)).symm
      have hdt_c := hfd.comp_hasDerivWithinAt (t - s)
        ((hasDerivWithinAt_const (t - s) (Ici 0) (x + s)).prodMk
          (hasDerivAt_id' (t - s)).hasDerivWithinAt)
      have hdt : fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x + s, t - s) (0, 1) =
          derivWithin (fun τ ↦ w (x + s) τ) (Ici (0 : ℝ)) (t - s) := by
        simpa [Function.comp_def] using (hdt_c.derivWithin (uniqueDiffOn_Ici 0 _ hmem.2)).symm
      have hγ : HasDerivAt (fun σ ↦ (x + σ, t - σ)) ((1 : ℝ), (-1 : ℝ)) s :=
        ((hasDerivAt_id' s).const_add x).prodMk ((hasDerivAt_id' s).const_sub t)
      refine (hfd.comp_hasDerivAt s hγ).congr_deriv ?_
      rw [show ((1 : ℝ), (-1 : ℝ)) = (1, 0) - (0, 1) by ext <;> simp, map_sub, hdx, hdt]
      linarith [hpde (x + s) hmem.1 (t - s) hmem.2]
    have hint_neg : IntervalIntegrable (fun s ↦ -(r (x + s) * q (t - s))) volume 0 L :=
      ((hr.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        (hmap hs).1).mul (hq.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
          (hmap hs).2)).neg.intervalIntegrable_of_Icc hL.le
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hφ_cont hφ_deriv hint_neg
    have hch := intervalIntegral.integral_comp_sub_left (fun τ ↦ r (t + x - τ) * q τ) t
      (a := (0 : ℝ)) (b := L)
    simp only [sub_zero] at hch
    have heq_int : (∫ s in (0 : ℝ)..L, r (x + s) * q (t - s)) =
        ∫ τ in (t - L)..t, r (t + x - τ) * q τ := by
      rw [← hch]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [show t + x - (t - s) = x + s by ring]
    rw [intervalIntegral.integral_neg] at hftc
    dsimp only [φ] at hftc
    rw [add_zero, sub_zero] at hftc
    linarith [hftc, heq_int]

/-- Any $C^1([0, 1] \times [0, \infty))$ solution to $w_t - w_x = r(x) q(t)$ with $w(1, t) = U(t)$
and $w(x, 0) = w_0(x)$ equals `hyperbolicTransportSol r q U w₀`. -/
theorem eq_hyperbolicTransportSol_of_pde {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {r q U w₀ : ℝ → ℝ}
    (hr : ContinuousOn r (Icc (0 : ℝ) 1)) (hq : ContinuousOn q (Ici (0 : ℝ)))
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
      derivWithin (fun τ ↦ w x τ) (Ici (0 : ℝ)) t -
        derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) x = r x * q t)
    (hbc : ∀ t ≥ (0 : ℝ), w 1 t = U t) (hic : ∀ x ∈ Icc (0 : ℝ) 1, w x 0 = w₀ x)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    w x t = hyperbolicTransportSol r q U w₀ x t := by
  have hc := eq_characteristic_of_hyperbolicPDE hw hr hq hpde hx ht
  dsimp only [hyperbolicTransportSol] at hc ⊢
  split_ifs with hxt
  · have hmin : min (1 - x) t = t := min_eq_right (by linarith)
    rw [hmin, sub_self, hic (x + t) ⟨by linarith [hx.1, ht], hxt⟩] at hc; exact hc
  · have hmin : min (1 - x) t = 1 - x := min_eq_left (by linarith)
    rw [hmin, show x + (1 - x) = 1 by ring, show t - (1 - x) = t + x - 1 by ring,
      hbc (t + x - 1) (by linarith)] at hc
    exact hc

end DrivenTransport

/-! ### 3. Backstepping $C^1([0, 1] \times [0, \infty))$ Preservation and PDE Equivalence -/

section BacksteppingCorrespondence

/-- Time-dependent lower Volterra integral operator $(V_K w)(x, t) = \int_0^x K(x, y) w(y, t)\,dy$.
-/
def hyperbolicVolterraLowerTime (K w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, K x y * w y t

/-- Function-level definitional formula for `hyperbolicVolterraLowerTime`. -/
theorem hyperbolicVolterraLowerTime_def (K w : ℝ → ℝ → ℝ) :
    hyperbolicVolterraLowerTime K w = fun x t ↦ ∫ y in (0 : ℝ)..x, K x y * w y t := by rfl

/-- Pointwise evaluation formula for `hyperbolicVolterraLowerTime`. -/
@[simp, grind =]
theorem hyperbolicVolterraLowerTime_apply (K w : ℝ → ℝ → ℝ) (x t : ℝ) :
    hyperbolicVolterraLowerTime K w x t = ∫ y in (0 : ℝ)..x, K x y * w y t := by rfl

private def clampTri' (p : ℝ × ℝ) : ℝ × ℝ :=
  let x := max 0 (min 1 p.1); (x, max 0 (min x p.2))

private lemma clampTri'_mem (p : ℝ × ℝ) : clampTri' p ∈ triangleIcc 0 1 := mem_triangleIcc.2
  ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_left _ _),
    max_le zero_le_one (min_le_left _ _)⟩

private lemma clampTri'_eq {p : ℝ × ℝ} (hp : p ∈ triangleIcc 0 1) : clampTri' p = p := by
  rw [mem_triangleIcc] at hp
  simp [clampTri', min_eq_right hp.2.2, max_eq_right (hp.1.trans hp.2.1), min_eq_right hp.2.1,
    max_eq_right hp.1]

private def clampDom (p : ℝ × ℝ) : ℝ × ℝ := (max 0 (min 1 p.1), max 0 p.2)

private lemma clampDom_mem (p : ℝ × ℝ) : clampDom p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, le_max_left _ _⟩

private lemma clampDom_eq {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) : clampDom p = p := by
  simp [clampDom, min_eq_right hp.1.2, max_eq_right hp.1.1, max_eq_right hp.2]

private lemma uniqueDiffOn_halfStrip : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Ici 0)

private lemma contDiffOn_one_volterraLowerTime {K w : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K.uncurry (triangleIcc 0 1))
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) :
    ContDiffOn ℝ 1 (hyperbolicVolterraLowerTime K w).uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
        HasDerivWithinAt (fun ξ ↦ hyperbolicVolterraLowerTime K w ξ t)
          (K x x * w x t + ∫ y in (0 : ℝ)..x,
            fderivWithin ℝ K.uncurry (triangleIcc 0 1) (x, y) (1, 0) * w y t)
          (Icc (0 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ hyperbolicVolterraLowerTime K w x τ)
          (∫ y in (0 : ℝ)..x, K x y *
            fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (y, t) (0, 1))
          (Ici (0 : ℝ)) t) := by
  let Kx : ℝ → ℝ → ℝ := fun x y ↦ fderivWithin ℝ K.uncurry (triangleIcc 0 1) (x, y) (1, 0)
  let wt : ℝ → ℝ → ℝ := fun y t ↦
    fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (y, t) (0, 1)
  have hKx_c : ContinuousOn Kx.uncurry (triangleIcc 0 1) :=
    (hK.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply
      continuousOn_const
  have hwt_c : ContinuousOn wt.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    (hw.continuousOn_fderivWithin uniqueDiffOn_halfStrip le_rfl).clm_apply continuousOn_const
  let Ke := fun p ↦ K.uncurry (clampTri' p)
  let Kxe := fun p ↦ Kx.uncurry (clampTri' p)
  let we := fun p ↦ w.uncurry (clampDom p)
  let wte := fun p ↦ wt.uncurry (clampDom p)
  have hKe : Continuous Ke := hK.continuousOn.comp_continuous (by unfold clampTri'; fun_prop)
    clampTri'_mem
  have hKxe : Continuous Kxe := hKx_c.comp_continuous (by unfold clampTri'; fun_prop) clampTri'_mem
  have hwe : Continuous we := hw.continuousOn.comp_continuous (by unfold clampDom; fun_prop)
    clampDom_mem
  have hwte : Continuous wte := hwt_c.comp_continuous (by unfold clampDom; fun_prop) clampDom_mem
  let Vx : ℝ → ℝ → ℝ := fun x t ↦ K x x * w x t + ∫ y in (0 : ℝ)..x, Kx x y * w y t
  let Vt : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in (0 : ℝ)..x, K x y * wt y t
  have hVx_c : ContinuousOn Vx.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
    have hI : Continuous fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.1, Kxe (p.1, y) * we (y, p.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        ((hKxe.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
          (hwe.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) continuous_fst
    have hD_map : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.1))
        (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (triangleIcc 0 1) :=
      fun p hp ↦ mem_triangleIcc.2 ⟨hp.1.1, le_rfl, hp.1.2⟩
    have hD : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.1 * w p.1 p.2)
        (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
      (hK.continuousOn.comp (continuous_fst.prodMk continuous_fst).continuousOn hD_map).mul
        hw.continuousOn
    refine (hD.add hI.continuousOn).congr ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    dsimp only at hx ht
    simp only [Function.uncurry, Pi.add_apply, Vx]; congr 1
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    simp [Kxe, we, clampTri'_eq (p := (x, y)) (mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩),
      clampDom_eq (p := (y, t)) ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩]
  have hVt_c : ContinuousOn Vt.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
    have hI : Continuous fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.1, Ke (p.1, y) * wte (y, p.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        ((hKe.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
          (hwte.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) continuous_fst
    refine hI.continuousOn.congr ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    dsimp only at hx ht
    simp only [Function.uncurry, Vt]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy
    simp [Ke, wte, clampTri'_eq (p := (x, y)) (mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩),
      clampDom_eq (p := (y, t)) ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩]
  have hd_x : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
      HasDerivWithinAt (fun ξ ↦ hyperbolicVolterraLowerTime K w ξ p.2) (Vx p.1 p.2)
        (Icc (0 : ℝ) 1) p.1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    dsimp only at hx ht
    have hw_sl : ContinuousOn (fun y ↦ w y t) (Icc (0 : ℝ) 1) :=
      hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨hy, ht⟩
    exact (hasDerivWithinAt_volterraLowerIntegral zero_lt_one hK hw_sl hx).congr
      (fun _ _ ↦ by simp [hyperbolicVolterraLowerTime, volterraLowerIntegral_apply])
      (by simp [hyperbolicVolterraLowerTime, volterraLowerIntegral_apply])
  have hd_t : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ hyperbolicVolterraLowerTime K w p.1 τ) (Vt p.1 p.2)
        (Ici (0 : ℝ)) p.2 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    dsimp only at hx ht
    let T : ℝ := t + 1
    have hmap_k : MapsTo (fun q : ℝ × ℝ ↦ (x, q.1))
        (Icc (0 : ℝ) x ×ˢ Icc 0 T) (triangleIcc 0 1) :=
      fun q hq ↦ mem_triangleIcc.2 ⟨hq.1.1, hq.1.2, hx.2⟩
    have hsub_w : Icc (0 : ℝ) x ×ˢ Icc 0 T ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
      fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans hx.2⟩, hq.2.1⟩
    have hF_c : ContinuousOn (Function.uncurry fun y τ ↦ K x y * w y τ)
        (Icc (0 : ℝ) x ×ˢ Icc 0 T) :=
      ((hK.continuousOn.comp (continuous_const.prodMk continuous_fst).continuousOn hmap_k).mul
        (hw.continuousOn.mono hsub_w))
    have hFt_c : ContinuousOn (Function.uncurry fun y τ ↦ K x y * wt y τ)
        (Icc (0 : ℝ) x ×ˢ Icc 0 T) :=
      ((hK.continuousOn.comp (continuous_const.prodMk continuous_fst).continuousOn hmap_k).mul
        (hwt_c.mono hsub_w))
    have hdrv : ∀ y ∈ Icc (0 : ℝ) x, ∀ τ ∈ Icc 0 T,
        HasDerivWithinAt (fun s ↦ K x y * w y s) (K x y * wt y τ) (Icc 0 T) τ :=
      fun y hy τ hτ ↦ by
        have hw_d := ((hw.differentiableOn one_ne_zero (y, τ)
          ⟨⟨hy.1, hy.2.trans hx.2⟩, hτ.1⟩).hasFDerivWithinAt.comp_hasDerivWithinAt τ
          ((hasDerivWithinAt_const τ (Icc 0 T) y).prodMk (hasDerivAt_id' τ).hasDerivWithinAt)
          fun _ hs ↦ ⟨⟨hy.1, hy.2.trans hx.2⟩, hs.1⟩)
        have hwt_eq : fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (y, τ) (0, 1) =
            wt y τ := rfl
        simpa [hwt_eq] using hw_d.const_mul (K x y)
    have hInt := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
      (F := fun y τ ↦ K x y * w y τ) (Ft := fun y τ ↦ K x y * wt y τ) hF_c hFt_c hdrv
      ⟨ht, by dsimp [T]; linarith⟩
      (eventually_nhdsWithin_of_forall fun _ _ ↦ left_mem_Icc.2 hx.1)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ right_mem_Icc.2 hx.1)
      (hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)) (hasDerivWithinAt_const t (Icc 0 T) x)
    have hsub : Iio T ∩ Ici (0 : ℝ) ⊆ Icc 0 T := fun s hs ↦ ⟨hs.2, hs.1.le⟩
    have hmem : Icc 0 T ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, mem_Iio.2 (by dsimp [T]; linarith), hsub⟩
    exact (hInt.mono_of_mem_nhdsWithin hmem).congr_deriv (by dsimp only [Vt]; ring)
  have hfd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
      HasFDerivWithinAt (hyperbolicVolterraLowerTime K w).uncurry
        (Vx p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Vt p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) p :=
    fun p hp ↦ hasFDerivWithinAt_prod_of_partials (convex_Icc 0 1) (convex_Ici 0) hVx_c hVt_c
      hd_x hd_t hp
  have hc1 : ContDiffOn ℝ 1 (hyperbolicVolterraLowerTime K w).uncurry
      (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num]
    refine contDiffOn_succ_of_fderivWithin (fun p hp ↦ (hfd p hp).differentiableWithinAt)
      (fun h ↦ by simp at h) ?_
    rw [contDiffOn_zero]
    refine ((hVx_c.smul (continuousOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      (hVt_c.smul (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr
      fun p hp ↦ ?_
    rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply']
    exact (hfd p hp).fderivWithin (uniqueDiffOn_halfStrip p hp)
  exact ⟨hc1, fun x hx t ht ↦ hd_x (x, t) ⟨hx, ht⟩, fun x hx t ht ↦ hd_t (x, t) ⟨hx, ht⟩⟩

/-- Time slice derivative `derivWithin (fun τ ↦ w x τ) (Ici 0) t` equals the $(0, 1)$-partial
`fderivWithin` of `w.uncurry` on $[0, 1] \times [0, \infty)$. -/
theorem hyperbolic_derivWithin_time_eq_fderivWithin {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    derivWithin (fun τ ↦ w x τ) (Ici (0 : ℝ)) t =
      fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x, t) (0, 1) :=
  ((hw.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_const t (Ici (0 : ℝ)) x).prodMk (hasDerivAt_id' t).hasDerivWithinAt)
    (t := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))
    fun _ hτ ↦ mk_mem_prod hx hτ).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Spatial slice derivative `derivWithin (fun ξ ↦ w ξ t) (Icc 0 1) x` equals the $(1, 0)$-partial
`fderivWithin` of `w.uncurry` on $[0, 1] \times [0, \infty)$. -/
theorem hyperbolic_derivWithin_space_eq_fderivWithin {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) x =
      fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x, t) (1, 0) := by
  have hc :=
    ((hw.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivAt_id' x).hasDerivWithinAt.prodMk (hasDerivWithinAt_const x (Icc 0 1) t))
      (t := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))
      fun _ hξ ↦ mk_mem_prod hξ ht)
  simpa [Function.comp_def] using hc.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma hasDerivWithinAt_time_slice {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ w x τ) (derivWithin (fun τ ↦ w x τ) (Ici (0 : ℝ)) t)
      (Ici (0 : ℝ)) t :=
  ((hw.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_const t (Ici (0 : ℝ)) x).prodMk (hasDerivAt_id' t).hasDerivWithinAt)
    (t := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))
    fun _ hτ ↦ mk_mem_prod hx hτ).differentiableWithinAt.hasDerivWithinAt

private lemma hasDerivWithinAt_space_slice {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun ξ ↦ w ξ t) (derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) x)
      (Icc (0 : ℝ) 1) x := by
  have hc :=
    ((hw.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivAt_id' x).hasDerivWithinAt.prodMk (hasDerivWithinAt_const x (Icc 0 1) t))
      (t := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))
      fun _ hξ ↦ mk_mem_prod hξ ht)
  have hc' : HasDerivWithinAt (fun ξ ↦ w ξ t)
      (fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x, t) (1, 0))
      (Icc (0 : ℝ) 1) x := by
    simpa [Function.comp_def] using hc
  exact hc'.differentiableWithinAt.hasDerivWithinAt

private lemma integral_kernel_mul_deriv_space {K w : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K.uncurry (triangleIcc 0 1))
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ≥ (0 : ℝ)) :
    ∫ y in (0 : ℝ)..x, K x y * derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) y =
      K x x * w x t - K x 0 * w 0 t -
        ∫ y in (0 : ℝ)..x, fderivWithin ℝ K.uncurry (triangleIcc 0 1) (x, y) (0, 1) * w y t := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  let Ky : ℝ → ℝ := fun y ↦ fderivWithin ℝ K.uncurry (triangleIcc 0 1) (x, y) (0, 1)
  let wx : ℝ → ℝ := fun y ↦ derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) y
  have hK_c : ContinuousOn (fun y ↦ K x y) (Icc 0 x) :=
    hK.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩
  have hw_c : ContinuousOn (fun y ↦ w y t) (Icc 0 x) :=
    hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩
  have hKy_c : ContinuousOn Ky (Icc 0 x) :=
    ((hK.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply
      continuousOn_const).comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩
  have hwx_fd_c : ContinuousOn
      (fun y ↦ fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (y, t) (1, 0))
      (Icc 0 x) :=
    ((hw.continuousOn_fderivWithin uniqueDiffOn_halfStrip le_rfl).clm_apply
      continuousOn_const).comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩
  have hwx_c : ContinuousOn wx (Icc 0 x) :=
    hwx_fd_c.congr fun y hy ↦
      hyperbolic_derivWithin_space_eq_fderivWithin hw ⟨hy.1, hy.2.trans hx.2⟩ ht
  have hKd : ∀ y ∈ Ioo 0 x, HasDerivAt (fun s ↦ K x s) (Ky y) y := fun y hy ↦ by
    have hd := (hK.differentiableOn one_ne_zero (x, y)
      (mem_triangleIcc.2 ⟨hy.1.le, hy.2.le, hx.2⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt y
      ((hasDerivWithinAt_const y (Ioo 0 x) x).prodMk (hasDerivAt_id' y).hasDerivWithinAt)
      (t := triangleIcc 0 1)
      fun _ hs ↦ mem_triangleIcc.2 ⟨hs.1.le, hs.2.le, hx.2⟩
    exact hd.hasDerivAt (Ioo_mem_nhds hy.1 hy.2)
  have hwd : ∀ y ∈ Ioo 0 x, HasDerivAt (fun s ↦ w s t) (wx y) y := fun y hy ↦ by
    have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans hx.2⟩
    exact ((hasDerivWithinAt_space_slice hw hy1 ht).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))).hasDerivAt
      (Ioo_mem_nhds hy.1 hy.2)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := x) (uIcc_of_le hx_pos.le ▸ hK_c) (uIcc_of_le hx_pos.le ▸ hw_c)
    (by simpa [min_eq_left hx_pos.le, max_eq_right hx_pos.le] using hKd)
    (by simpa [min_eq_left hx_pos.le, max_eq_right hx_pos.le] using hwd)
    (hKy_c.intervalIntegrable_of_Icc hx_pos.le) (hwx_c.intervalIntegrable_of_Icc hx_pos.le)
  linarith [hibp]

private lemma continuousOn_tri_upper_mul {A B : ℝ → ℝ → ℝ}
    (hA : ContinuousOn A.uncurry (triangleIcc 0 1))
    (hB : ContinuousOn B.uncurry (triangleIcc 0 1)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ y in q.2..q.1, A q.1 y * B y q.2) (triangleIcc 0 1) := by
  let Ae := fun p ↦ A.uncurry (clampTri' p)
  let Be := fun p ↦ B.uncurry (clampTri' p)
  have hAe : Continuous Ae := hA.comp_continuous (by unfold clampTri'; fun_prop) clampTri'_mem
  have hBe : Continuous Be := hB.comp_continuous (by unfold clampTri'; fun_prop) clampTri'_mem
  have h1 : Continuous fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.1, Ae (p.1, y) * Be (y, p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      ((hAe.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        (hBe.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, Ae (p.1, y) * Be (y, p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      ((hAe.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        (hBe.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) continuous_snd
  refine (h1.sub h2).continuousOn.congr ?_
  rintro ⟨a, b⟩ hab
  have hab' := mem_triangleIcc.1 hab
  have hint : ∀ c d : ℝ, IntervalIntegrable (fun y ↦ Ae (a, y) * Be (y, b)) volume c d :=
    fun _ _ ↦ ((hAe.comp (continuous_const.prodMk continuous_id)).mul
      (hBe.comp (continuous_id.prodMk continuous_const))).continuousOn.intervalIntegrable
  dsimp only [Pi.sub_apply]
  rw [intervalIntegral.integral_interval_sub_left (hint 0 a) (hint 0 b)]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hab'.2.1] at hy
  simp [Ae, Be, clampTri'_eq (p := (a, y)) (mem_triangleIcc.2 ⟨hab'.1.trans hy.1, hy.2, hab'.2.2⟩),
    clampTri'_eq (p := (y, b)) (mem_triangleIcc.2 ⟨hab'.1, hy.1, hy.2.trans hab'.2.2⟩)]

private lemma integral_mul_volterraLower_swap {A B : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hA : ContinuousOn A.uncurry (triangleIcc 0 1))
    (hB : ContinuousOn B.uncurry (triangleIcc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hv : ContinuousOn v (Icc 0 x)) :
    (∫ y in (0 : ℝ)..x, A x y * ∫ η in (0 : ℝ)..y, B y η * v η) =
      ∫ η in (0 : ℝ)..x, (∫ y in η..x, A x y * B y η) * v η := by
  have hg_tri : ContinuousOn (Function.uncurry fun y η ↦ A x y * (B y η * v η))
      (triangleIcc 0 x) :=
    ((hA.comp (continuous_const.prodMk continuous_fst).continuousOn
      fun q hq ↦ mem_triangleIcc.2 ⟨(mem_triangleIcc.1 hq).1.trans (mem_triangleIcc.1 hq).2.1,
        (mem_triangleIcc.1 hq).2.2, hx.2⟩).mul
      ((hB.mono fun q hq ↦ mem_triangleIcc.2
        ⟨(mem_triangleIcc.1 hq).1, (mem_triangleIcc.1 hq).2.1,
          (mem_triangleIcc.1 hq).2.2.trans hx.2⟩).mul
        (hv.comp continuous_snd.continuousOn
          fun q hq ↦ ⟨(mem_triangleIcc.1 hq).1,
            (mem_triangleIcc.1 hq).2.1.trans (mem_triangleIcc.1 hq).2.2⟩)))
  rw [show (∫ y in (0 : ℝ)..x, A x y * ∫ η in (0 : ℝ)..y, B y η * v η) =
      ∫ y in (0 : ℝ)..x, ∫ η in (0 : ℝ)..y, A x y * (B y η * v η) from
    intervalIntegral.integral_congr fun y _ ↦ (intervalIntegral.integral_const_mul _ _).symm,
    intervalIntegral_triangular_swap hx.1 hg_tri]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-- Forward backstepping PDE equivalence: if $u$ solves the driven hyperbolic PIDE with source
$p_1(x)(q(t) - u(0, t))$, then $w = u + V_l u$ is $C^1([0, 1] \times [0, \infty))$ and solves
$w_t - w_x = \theta(x) q(t)$ with $w(1, t) = u(1, t)$. -/
theorem hyperbolic_backstepping_forward_pde {f : ℝ → ℝ → ℝ} {g q : ℝ → ℝ}
    (hfg : IsHyperbolicAssmp f g) {u : ℝ → ℝ → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
      derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t =
        derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) x + g x * u 0 t +
          (∫ y in (0 : ℝ)..x, f x y * u y t) +
          hyperbolicObsGain g (hyperbolicKernel f) x * (q t - u 0 t)) :
    let l := hyperbolicInvKernel f
    let θ := hyperbolicTheta (hyperbolicObsGain g (hyperbolicKernel f)) l
    let w : ℝ → ℝ → ℝ := fun x t ↦ u x t + hyperbolicVolterraLowerTime l u x t
    ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
        derivWithin (fun τ ↦ w x τ) (Ici (0 : ℝ)) t -
          derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) x = θ x * q t) ∧
      (∀ t ≥ (0 : ℝ), w 1 t = u 1 t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, w x 0 = u x 0 + volterraLowerIntegral l 0 (fun y ↦ u y 0) x) := by
  let k := hyperbolicKernel f; let l := hyperbolicInvKernel f
  let p₁ := hyperbolicObsGain g k; let θ := hyperbolicTheta p₁ l
  let V := hyperbolicVolterraLowerTime l u
  let w : ℝ → ℝ → ℝ := fun x t ↦ u x t + V x t
  have hl_c1 := contDiffOn_one_hyperbolicInvKernel hfg.f_c1
  obtain ⟨hV_c1, hV_dx, hV_dt⟩ := contDiffOn_one_volterraLowerTime hl_c1 hu_c1
  refine ⟨hu_c1.add hV_c1, ?_, ?_, fun _ _ ↦ by simp [volterraLowerIntegral_apply]⟩
  · intro x hx t ht
    have hu_t := hasDerivWithinAt_time_slice hu_c1 hx ht
    have hu_x := hasDerivWithinAt_space_slice hu_c1 hx ht
    have hwt : derivWithin (fun τ ↦ w x τ) (Ici (0 : ℝ)) t =
        derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t +
          ∫ y in (0 : ℝ)..x, l x y * derivWithin (fun τ ↦ u y τ) (Ici (0 : ℝ)) t := by
      rw [show (fun τ ↦ w x τ) = (fun τ ↦ u x τ) + fun τ ↦ V x τ from rfl,
        (hu_t.add (hV_dt x hx t ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)]
      congr 1; refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.1] at hy
      rw [hyperbolic_derivWithin_time_eq_fderivWithin hu_c1 ⟨hy.1, hy.2.trans hx.2⟩ ht]
    have hwx : derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) x =
        derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) x +
          (l x x * u x t + ∫ y in (0 : ℝ)..x,
            fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (1, 0) * u y t) := by
      rw [show (fun ξ ↦ w ξ t) = (fun ξ ↦ u ξ t) + fun ξ ↦ V ξ t from rfl,
        (hu_x.add (hV_dx x hx t ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
    have h_ut_sub : ∀ y ∈ Icc (0 : ℝ) x, derivWithin (fun τ ↦ u y τ) (Ici (0 : ℝ)) t =
        derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) y + k y 0 * u 0 t +
          (∫ η in (0 : ℝ)..y, f y η * u η t) + p₁ y * q t := fun y hy ↦ by
      have hpy := hpde y ⟨hy.1, hy.2.trans hx.2⟩ t ht
      dsimp only [p₁, k] at hpy ⊢; rw [hyperbolicObsGain_apply] at hpy ⊢; linarith
    have hmap_xy : MapsTo (fun y : ℝ ↦ (x, y)) (Icc (0 : ℝ) x) (triangleIcc 0 1) :=
      fun y hy ↦ mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩
    have hl_sl : ContinuousOn (fun y ↦ l x y) (Icc 0 x) :=
      hl_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmap_xy
    have hu_sl : ContinuousOn (fun y ↦ u y t) (Icc 0 x) :=
      hu_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩
    have hux_fd_sl : ContinuousOn
        (fun y ↦ fderivWithin ℝ u.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (y, t) (1, 0))
        (Icc 0 x) :=
      ((hu_c1.continuousOn_fderivWithin uniqueDiffOn_halfStrip le_rfl).clm_apply
        continuousOn_const).comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩
    have hux_sl : ContinuousOn (fun y ↦ derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) y)
        (Icc 0 x) :=
      hux_fd_sl.congr fun y hy ↦
        hyperbolic_derivWithin_space_eq_fderivWithin hu_c1 ⟨hy.1, hy.2.trans hx.2⟩ ht
    have hmap_y0 : MapsTo (fun y : ℝ ↦ (y, (0 : ℝ))) (Icc (0 : ℝ) x) (triangleIcc 0 1) :=
      fun y hy ↦ mem_triangleIcc.2 ⟨le_rfl, hy.1, hy.2.trans hx.2⟩
    have hk0_sl : ContinuousOn (fun y ↦ k y 0 * u 0 t) (Icc 0 x) :=
      ((continuousOn_hyperbolicKernel hfg.f_c1.continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn hmap_y0).mul continuousOn_const
    have hsub_f : triangleIcc 0 x ⊆ triangleIcc 0 1 := fun q hq ↦ by
      have hq' := mem_triangleIcc.1 hq
      exact mem_triangleIcc.2 ⟨hq'.1, hq'.2.1, hq'.2.2.trans hx.2⟩
    have hf_int_sl : ContinuousOn (fun y ↦ ∫ η in (0 : ℝ)..y, f y η * u η t) (Icc 0 x) :=
      (continuousOn_volterraLowerIntegral (hfg.f_c1.continuousOn.mono hsub_f) hu_sl).congr
        fun y _ ↦ (volterraLowerIntegral_apply f 0 (fun z ↦ u z t) y).symm
    have hp1_sl : ContinuousOn (fun y ↦ p₁ y * q t) (Icc 0 x) :=
      ((continuousOn_hyperbolicObsGain hfg.f_c1.continuousOn hfg.g_c1.continuousOn).mono
        (Icc_subset_Icc_right hx.2)).mul continuousOn_const
    have int0x : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 x) → IntervalIntegrable φ volume 0 x :=
      fun hφ ↦ hφ.intervalIntegrable_of_Icc hx.1
    have hi1 : IntervalIntegrable
        (fun y ↦ l x y * derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) y) volume 0 x :=
      int0x (hl_sl.mul hux_sl)
    have hi2 : IntervalIntegrable (fun y ↦ l x y * (k y 0 * u 0 t)) volume 0 x :=
      int0x (hl_sl.mul hk0_sl)
    have hi3 : IntervalIntegrable
        (fun y ↦ l x y * ∫ η in (0 : ℝ)..y, f y η * u η t) volume 0 x :=
      int0x (hl_sl.mul hf_int_sl)
    have hi4 : IntervalIntegrable (fun y ↦ l x y * (p₁ y * q t)) volume 0 x :=
      int0x (hl_sl.mul hp1_sl)
    have hsplit : (∫ y in (0 : ℝ)..x, l x y * derivWithin (fun τ ↦ u y τ) (Ici (0 : ℝ)) t) =
        (∫ y in (0 : ℝ)..x, l x y * derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) y) +
          (∫ y in (0 : ℝ)..x, l x y * (k y 0 * u 0 t)) +
          (∫ y in (0 : ℝ)..x, l x y * ∫ η in (0 : ℝ)..y, f y η * u η t) +
          ∫ y in (0 : ℝ)..x, l x y * (p₁ y * q t) := by
      have hcon : (∫ y in (0 : ℝ)..x, l x y * derivWithin (fun τ ↦ u y τ) (Ici (0 : ℝ)) t) =
          ∫ y in (0 : ℝ)..x, (l x y * derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) y +
            l x y * (k y 0 * u 0 t) +
            l x y * (∫ η in (0 : ℝ)..y, f y η * u η t) + l x y * (p₁ y * q t)) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le hx.1] at hy; rw [h_ut_sub y hy]; ring
      rw [hcon, intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    have h_fub := integral_mul_volterraLower_swap hl_c1.continuousOn hfg.f_c1.continuousOn hx hu_sl
    have hibp := integral_kernel_mul_deriv_space hl_c1 hu_c1 hx ht
    have h_pde_cancel : (∫ y in (0 : ℝ)..x, f x y * u y t) +
        (∫ η in (0 : ℝ)..x, (∫ y in η..x, l x y * f y η) * u η t) -
        (∫ y in (0 : ℝ)..x, fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (0, 1) * u y t) -
        (∫ y in (0 : ℝ)..x, fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (1, 0) * u y t) =
        0 := by
      have hfx_sl : IntervalIntegrable (fun y ↦ f x y * u y t) volume 0 x :=
        int0x ((hfg.f_c1.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn hmap_xy).mul hu_sl)
      have hlf_sl : ContinuousOn (fun η ↦ (∫ y in η..x, l x y * f y η) * u η t) (Icc 0 x) :=
        ((continuousOn_tri_upper_mul hl_c1.continuousOn hfg.f_c1.continuousOn).comp
          (continuous_const.prodMk continuous_id).continuousOn hmap_xy).mul hu_sl
      have hlx_sl : IntervalIntegrable
          (fun y ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (1, 0) * u y t) volume 0 x :=
        int0x ((((hl_c1.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one)
          le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).comp
          (continuous_const.prodMk continuous_id).continuousOn hmap_xy).mul hu_sl)
      have hly_sl : IntervalIntegrable
          (fun y ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (0, 1) * u y t) volume 0 x :=
        int0x ((((hl_c1.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one)
          le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).comp
          (continuous_const.prodMk continuous_id).continuousOn hmap_xy).mul hu_sl)
      have hlf_i := int0x hlf_sl
      rw [← intervalIntegral.integral_add hfx_sl hlf_i,
        ← intervalIntegral.integral_sub (hfx_sl.add hlf_i) hly_sl,
        ← intervalIntegral.integral_sub ((hfx_sl.add hlf_i).sub hly_sl) hlx_sl,
        intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
          rw [uIcc_of_le hx.1] at hy
          have hpde_l := hyperbolicInvKernel_pde hfg.f_c1 (p := (x, y))
            (mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩)
          dsimp only at hpde_l
          rw [show f x y * u y t + (∫ η in y..x, l x η * f η y) * u y t -
              fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (0, 1) * u y t -
              fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (1, 0) * u y t =
              (f x y + (∫ η in y..x, l x η * f η y) -
                (fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (1, 0) +
                  fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (0, 1))) * u y t by ring,
            show f x y + (∫ η in y..x, l x η * f η y) -
              (fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (1, 0) +
                fderivWithin ℝ l.uncurry (triangleIcc 0 1) (x, y) (0, 1)) = 0 by linarith [hpde_l],
            zero_mul], intervalIntegral.integral_zero]
    have hk_eq_l := hyperbolicInvKernel_eq_left hfg.f_c1.continuousOn
      (p := (x, 0)) (mem_triangleIcc.2 ⟨le_rfl, hx.1, hx.2⟩)
    dsimp only at hk_eq_l
    have h_u0 : k x 0 * u 0 t + (∫ y in (0 : ℝ)..x, l x y * (k y 0 * u 0 t)) - l x 0 * u 0 t =
        0 := by
      have hc : (∫ y in (0 : ℝ)..x, l x y * (k y 0 * u 0 t)) =
          (∫ y in (0 : ℝ)..x, l x y * k y 0) * u 0 t := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hc]; linear_combination -u 0 t * hk_eq_l
    have h_q : p₁ x * q t + (∫ y in (0 : ℝ)..x, l x y * (p₁ y * q t)) = θ x * q t := by
      have hc : (∫ y in (0 : ℝ)..x, l x y * (p₁ y * q t)) =
          (∫ y in (0 : ℝ)..x, l x y * p₁ y) * q t := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hc]; simp [θ, hyperbolicTheta_apply, volterraLowerIntegral_apply]; ring
    have hux_x := hpde x hx t ht
    dsimp only [p₁, k] at hux_x h_q; rw [hyperbolicObsGain_apply] at hux_x h_q
    linarith [hwt, hwx, hsplit, hibp, h_fub, h_pde_cancel, h_u0, h_q, hux_x]
  · intro t _; dsimp only [V, hyperbolicVolterraLowerTime]
    have h0 : ∫ y in (0 : ℝ)..1, l 1 y * u y t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
        rw [uIcc_of_le zero_le_one] at hy
        dsimp only [l]
        rw [hyperbolicInvKernel_bc hfg.f_c1.continuousOn hy, zero_mul],
        intervalIntegral.integral_zero]
    rw [h0, add_zero]

/-- Backward backstepping PDE equivalence: if $w$ solves $w_t - w_x = \theta(x) q(t)$, then
$u = w - V_k w$ is $C^1([0, 1] \times [0, \infty))$ and solves the driven hyperbolic PIDE with
boundary injection gain $p_1(x) = g(x) - k(x, 0)$ and boundary value $u(1, t) = w(1, t)$. -/
theorem hyperbolic_backstepping_backward_pde {f : ℝ → ℝ → ℝ} {g q : ℝ → ℝ}
    (hfg : IsHyperbolicAssmp f g) {w : ℝ → ℝ → ℝ}
    (hw_c1 : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
      derivWithin (fun τ ↦ w x τ) (Ici (0 : ℝ)) t -
        derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) x =
        hyperbolicTheta (hyperbolicObsGain g (hyperbolicKernel f)) (hyperbolicInvKernel f) x *
          q t) :
    let k := hyperbolicKernel f
    let p₁ := hyperbolicObsGain g k
    let u : ℝ → ℝ → ℝ := fun x t ↦ w x t - hyperbolicVolterraLowerTime k w x t
    ContDiffOn ℝ 1 u.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
        derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t =
          derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) x + g x * u 0 t +
            (∫ y in (0 : ℝ)..x, f x y * u y t) + p₁ x * (q t - u 0 t)) ∧
      (∀ t ≥ (0 : ℝ), u 1 t = w 1 t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, u x 0 = w x 0 - volterraLowerIntegral k 0 (fun y ↦ w y 0) x) := by
  let k := hyperbolicKernel f; let l := hyperbolicInvKernel f
  let p₁ := hyperbolicObsGain g k; let θ := hyperbolicTheta p₁ l
  let V := hyperbolicVolterraLowerTime k w
  let u : ℝ → ℝ → ℝ := fun x t ↦ w x t - V x t
  have hk_c1 := contDiffOn_one_hyperbolicKernel hfg.f_c1
  obtain ⟨hV_c1, hV_dx, hV_dt⟩ := contDiffOn_one_volterraLowerTime hk_c1 hw_c1
  refine ⟨hw_c1.sub hV_c1, ?_, ?_, fun _ _ ↦ by simp [volterraLowerIntegral_apply]⟩
  · intro x hx t ht
    have hw_t := hasDerivWithinAt_time_slice hw_c1 hx ht
    have hw_x := hasDerivWithinAt_space_slice hw_c1 hx ht
    have hut : derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t =
        derivWithin (fun τ ↦ w x τ) (Ici (0 : ℝ)) t -
          ∫ y in (0 : ℝ)..x, k x y * derivWithin (fun τ ↦ w y τ) (Ici (0 : ℝ)) t := by
      rw [show (fun τ ↦ u x τ) = (fun τ ↦ w x τ) - fun τ ↦ V x τ from rfl,
        (hw_t.sub (hV_dt x hx t ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)]
      congr 1; refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.1] at hy
      rw [hyperbolic_derivWithin_time_eq_fderivWithin hw_c1 ⟨hy.1, hy.2.trans hx.2⟩ ht]
    have hux : derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) x =
        derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) x -
          (k x x * w x t + ∫ y in (0 : ℝ)..x,
            fderivWithin ℝ k.uncurry (triangleIcc 0 1) (x, y) (1, 0) * w y t) := by
      rw [show (fun ξ ↦ u ξ t) = (fun ξ ↦ w ξ t) - fun ξ ↦ V ξ t from rfl,
        (hw_x.sub (hV_dx x hx t ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
    have hmap_xy : MapsTo (fun y : ℝ ↦ (x, y)) (Icc (0 : ℝ) x) (triangleIcc 0 1) :=
      fun y hy ↦ mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩
    have hk_sl : ContinuousOn (fun y ↦ k x y) (Icc 0 x) :=
      hk_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmap_xy
    have hw_sl : ContinuousOn (fun y ↦ w y t) (Icc 0 x) :=
      hw_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩
    have hwx_fd_sl : ContinuousOn
        (fun y ↦ fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (y, t) (1, 0))
        (Icc 0 x) :=
      ((hw_c1.continuousOn_fderivWithin uniqueDiffOn_halfStrip le_rfl).clm_apply
        continuousOn_const).comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩
    have hwx_sl : ContinuousOn (fun y ↦ derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) y)
        (Icc 0 x) :=
      hwx_fd_sl.congr fun y hy ↦
        hyperbolic_derivWithin_space_eq_fderivWithin hw_c1 ⟨hy.1, hy.2.trans hx.2⟩ ht
    have hth_sl : ContinuousOn (fun y ↦ θ y * q t) (Icc 0 x) :=
      ((continuousOn_hyperbolicTheta hfg.f_c1.continuousOn hfg.g_c1.continuousOn).mono
        (Icc_subset_Icc_right hx.2)).mul continuousOn_const
    have int0x : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 x) → IntervalIntegrable φ volume 0 x :=
      fun hφ ↦ hφ.intervalIntegrable_of_Icc hx.1
    have hsplit : (∫ y in (0 : ℝ)..x, k x y * derivWithin (fun τ ↦ w y τ) (Ici (0 : ℝ)) t) =
        (∫ y in (0 : ℝ)..x, k x y * derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) y) +
          ∫ y in (0 : ℝ)..x, k x y * (θ y * q t) := by
      have hk_wx : IntervalIntegrable
          (fun y ↦ k x y * derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) y) volume 0 x :=
        int0x (hk_sl.mul hwx_sl)
      have hk_th : IntervalIntegrable (fun y ↦ k x y * (θ y * q t)) volume 0 x :=
        int0x (hk_sl.mul hth_sl)
      rw [← intervalIntegral.integral_add hk_wx hk_th]
      exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hx.1] at hy
        have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
        have hwy : derivWithin (fun τ ↦ w y τ) (Ici (0 : ℝ)) t =
            derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) y + θ y * q t := by
          linarith [hpde y hy1 t ht]
        rw [hwy]; ring
    have hibp := integral_kernel_mul_deriv_space hk_c1 hw_c1 hx ht
    have h_fub := integral_mul_volterraLower_swap hfg.f_c1.continuousOn hk_c1.continuousOn hx hw_sl
    have h_u_int : (∫ η in (0 : ℝ)..x, f x η * u η t) =
        (∫ η in (0 : ℝ)..x, f x η * w η t) -
          ∫ η in (0 : ℝ)..x, f x η * ∫ y in (0 : ℝ)..η, k η y * w y t := by
      have hf_sl : ContinuousOn (fun η ↦ f x η) (Icc 0 x) :=
        hfg.f_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmap_xy
      have hsub_k : triangleIcc 0 x ⊆ triangleIcc 0 1 := fun q hq ↦ by
        have hq' := mem_triangleIcc.1 hq
        exact mem_triangleIcc.2 ⟨hq'.1, hq'.2.1, hq'.2.2.trans hx.2⟩
      have hVw_sl : ContinuousOn (fun η ↦ ∫ y in (0 : ℝ)..η, k η y * w y t) (Icc 0 x) :=
        (continuousOn_volterraLowerIntegral (hk_c1.continuousOn.mono hsub_k) hw_sl).congr
          fun η _ ↦ (volterraLowerIntegral_apply k 0 (fun y ↦ w y t) η).symm
      have hf_w : IntervalIntegrable (fun η ↦ f x η * w η t) volume 0 x :=
        int0x (hf_sl.mul hw_sl)
      have hf_Vw : IntervalIntegrable
          (fun η ↦ f x η * ∫ y in (0 : ℝ)..η, k η y * w y t) volume 0 x :=
        int0x (hf_sl.mul hVw_sl)
      rw [← intervalIntegral.integral_sub hf_w hf_Vw]
      exact intervalIntegral.integral_congr fun η _ ↦ by
        dsimp only [u, V]; simp [hyperbolicVolterraLowerTime]; ring
    have h_pde_k : (∫ y in (0 : ℝ)..x,
          fderivWithin ℝ k.uncurry (triangleIcc 0 1) (x, y) (1, 0) * w y t) +
        (∫ y in (0 : ℝ)..x, fderivWithin ℝ k.uncurry (triangleIcc 0 1) (x, y) (0, 1) * w y t) =
        (∫ y in (0 : ℝ)..x, f x y * w y t) -
          ∫ y in (0 : ℝ)..x, (∫ η in y..x, f x η * k η y) * w y t := by
      have hkx_i : IntervalIntegrable
          (fun y ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) (x, y) (1, 0) * w y t) volume 0 x :=
        int0x ((((hk_c1.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one)
          le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).comp
          (continuous_const.prodMk continuous_id).continuousOn hmap_xy).mul hw_sl)
      have hky_i : IntervalIntegrable
          (fun y ↦ fderivWithin ℝ k.uncurry (triangleIcc 0 1) (x, y) (0, 1) * w y t) volume 0 x :=
        int0x ((((hk_c1.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc zero_lt_one)
          le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).comp
          (continuous_const.prodMk continuous_id).continuousOn hmap_xy).mul hw_sl)
      have hfx_i : IntervalIntegrable (fun y ↦ f x y * w y t) volume 0 x :=
        int0x ((hfg.f_c1.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn hmap_xy).mul hw_sl)
      have hfk_c : ContinuousOn (fun y ↦ (∫ η in y..x, f x η * k η y) * w y t) (Icc 0 x) :=
        ((continuousOn_tri_upper_mul hfg.f_c1.continuousOn hk_c1.continuousOn).comp
          (continuous_const.prodMk continuous_id).continuousOn hmap_xy).mul hw_sl
      rw [← intervalIntegral.integral_add hkx_i hky_i,
        ← intervalIntegral.integral_sub hfx_i (int0x hfk_c)]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.1] at hy
      have hpde_k := hyperbolicKernel_pde hfg.f_c1 (p := (x, y))
        (mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩)
      dsimp only at hpde_k
      rw [← add_mul, hpde_k]; ring
    have h_theta : θ x - volterraLowerIntegral k 0 θ x = p₁ x :=
      (hyperbolic_volterra_eq_sub_of_eq_add hfg.f_c1.continuousOn
        (continuousOn_hyperbolicObsGain hfg.f_c1.continuousOn hfg.g_c1.continuousOn)
        (fun y _ ↦ hyperbolicTheta_apply p₁ l y) hx).symm
    have h_q : θ x * q t - ∫ y in (0 : ℝ)..x, k x y * (θ y * q t) = p₁ x * q t := by
      have hc : (∫ y in (0 : ℝ)..x, k x y * (θ y * q t)) =
          (∫ y in (0 : ℝ)..x, k x y * θ y) * q t := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hc]; simp only [volterraLowerIntegral_apply] at h_theta; linear_combination q t * h_theta
    have hu0 : u 0 t = w 0 t := by simp [u, V]
    have hpde_w := hpde x hx t ht
    dsimp only [u, V, k, l, p₁, θ] at hut hux hsplit hibp h_fub h_u_int h_pde_k h_q hu0 hpde_w ⊢
    simp only [hyperbolicObsGain_apply, hu0] at h_q hpde_w ⊢
    have hmul : (g x - hyperbolicKernel f x 0) * (q t - w 0 t) =
        (g x - hyperbolicKernel f x 0) * q t - g x * w 0 t +
          hyperbolicKernel f x 0 * w 0 t := by ring
    linarith [hut, hux, hsplit, hibp, h_fub, h_u_int, h_pde_k, h_q, hu0, hpde_w, hmul]
  · intro t _; dsimp only [V, hyperbolicVolterraLowerTime]
    have h0 : ∫ y in (0 : ℝ)..1, k 1 y * w y t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
        rw [uIcc_of_le zero_le_one] at hy
        dsimp only [k]
        rw [hyperbolicKernel_bc hfg.f_c1.continuousOn hy, zero_mul],
        intervalIntegral.integral_zero]
    rw [h0, sub_zero]

end BacksteppingCorrespondence

end Papers.arxiv_2401_02516

end
