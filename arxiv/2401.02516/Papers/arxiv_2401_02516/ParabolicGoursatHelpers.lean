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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Planar Regularity, Extension, and Moving-Limit Integral Helpers (`arXiv:2401.02516`)

Calculus and continuity helpers supporting the parabolic Goursat solver and dual kernel PDE in
`Papers.arxiv_2401_02516.ParabolicGoursat` and `Papers.arxiv_2401_02516.ParabolicKernel`:
$C^1(\mathbb{R})$ affine extension from $[0, 1]$, `ContDiffOn ℝ 1` / `ContDiffOn ℝ 2` on open
planar domains from coordinate partial derivatives, and continuity of doubly moving-limit
interval integrals on closed boxes and open planar products.

## Main declarations

* `Papers.arxiv_2401_02516.exists_c1_extension_unit`,
  `Papers.arxiv_2401_02516.hasFDerivAt_of_partials_open`,
  `Papers.arxiv_2401_02516.contDiffOn_one_of_partials_open`,
  `Papers.arxiv_2401_02516.contDiffOn_two_of_partials_open`,
  `Papers.arxiv_2401_02516.continuous_intervalIntegral_var`,
  `Papers.arxiv_2401_02516.continuousOn_intervalIntegral_box`,
  `Papers.arxiv_2401_02516.continuousOn_intervalIntegral_Ioo_prod`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`, Section III):
  * Auxiliary regularity and parametric integral continuity for Theorem 4 (L389-395) and the
    inverse parabolic backstepping kernel $l$ (L398-405).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ContDiff Interval

/-- Extends a $C^1([0, 1])$ function affinely outside $[0, 1]$ to a global $C^1(\mathbb{R})$
function. -/
theorem exists_c1_extension_unit {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) :
    ∃ lamExt : ℝ → ℝ, EqOn lamExt lam (Icc (0 : ℝ) 1) ∧ ContDiff ℝ 1 lamExt := by
  classical
  let dlam : ℝ → ℝ := derivWithin lam (Icc (0 : ℝ) 1)
  have hd_cont : ContinuousOn dlam (Icc (0 : ℝ) 1) :=
    hlam.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hd_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt lam (dlam x) (Icc (0 : ℝ) 1) x :=
    fun x hx ↦ ((hlam.contDiffWithinAt hx).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  let f : ℝ → ℝ := fun r ↦
    if r < 0 then lam 0 + r * dlam 0
    else if 1 < r then lam 1 + (r - 1) * dlam 1
    else lam r
  let f' : ℝ → ℝ := fun r ↦ dlam (projIcc 0 1 zero_le_one r)
  have heq : EqOn f lam (Icc (0 : ℝ) 1) := fun r hr ↦ by
    dsimp only [f]; rw [ite_eq_right (not_lt.2 hr.1), ite_eq_right (not_lt.2 hr.2)]
  have hc' : Continuous f' :=
    hd_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ (projIcc 0 1 zero_le_one _).2
  have hderiv : ∀ r : ℝ, HasDerivAt f (f' r) r := fun r ↦ by
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · have hf'r : f' r = dlam 0 := by
        dsimp only [f']; rw [projIcc_of_le_left zero_le_one hr0.le]
      rw [hf'r]
      have hl : HasDerivAt (fun s : ℝ ↦ lam 0 + s * dlam 0) (dlam 0) r := by
        simpa using ((hasDerivAt_id r).mul_const (dlam 0)).const_add (lam 0)
      refine hl.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hr0] with s hs
      dsimp only [f]; rw [ite_eq_left (show s < 0 from hs)]
    · have hL : HasDerivWithinAt f (dlam 0) (Iic 0) 0 := by
        have h0 : HasDerivWithinAt (fun s : ℝ ↦ lam 0 + s * dlam 0) (dlam 0) (Iic 0) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (dlam 0)).const_add
            (lam 0)).hasDerivWithinAt
        refine h0.congr (fun s hs ↦ ?_) ?_
        · rcases lt_or_eq_of_le (show s ≤ 0 from hs) with hs0 | rfl
          · dsimp only [f]; rw [ite_eq_left hs0]
          · dsimp only [f]
            rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_right (by norm_num)]
            simp
        · dsimp only [f]
          rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_right (by norm_num)]
          simp
      have hR : HasDerivWithinAt f (dlam 0) (Ici 0) 0 := by
        have h1 := (hd_deriv 0 (left_mem_Icc.2 zero_le_one)).congr (fun s hs ↦ heq hs)
          (heq (left_mem_Icc.2 zero_le_one))
        exact hasDerivWithinAt_iff_tendsto.2 ((hasDerivWithinAt_iff_tendsto.1 h1).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGE zero_lt_one)))
      have hf'0 : f' 0 = dlam 0 := by simp [f']
      rw [hf'0]; simpa [Iic_union_Ici] using hL.union hR
    · rcases lt_trichotomy r 1 with hr1 | rfl | hr1
      · have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 r := Ioo_mem_nhds hr0 hr1
        have h1 : HasDerivAt lam (dlam r) r :=
          ((hd_deriv r ⟨hr0.le, hr1.le⟩).mono Ioo_subset_Icc_self).hasDerivAt hIoo
        have hf'r : f' r = dlam r := by
          dsimp only [f']; rw [projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩]
        rw [hf'r]
        exact h1.congr_of_eventuallyEq
          (Eventually.mono hIoo fun s hs ↦ heq (Ioo_subset_Icc_self hs))
      · have hL : HasDerivWithinAt f (dlam 1) (Iic 1) 1 := by
          have h1 := (hd_deriv 1 (right_mem_Icc.2 zero_le_one)).congr (fun s hs ↦ heq hs)
            (heq (right_mem_Icc.2 zero_le_one))
          exact hasDerivWithinAt_iff_tendsto.2 ((hasDerivWithinAt_iff_tendsto.1 h1).mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsLE zero_lt_one)))
        have hR : HasDerivWithinAt f (dlam 1) (Ici 1) 1 := by
          have h0 : HasDerivWithinAt (fun s : ℝ ↦ lam 1 + (s - 1) * dlam 1)
              (dlam 1) (Ici 1) 1 := by
            simpa using ((((hasDerivAt_id (1 : ℝ)).sub_const 1).mul_const (dlam 1)).const_add
              (lam 1)).hasDerivWithinAt
          refine h0.congr (fun s hs ↦ ?_) ?_
          · rcases lt_or_eq_of_le (show (1 : ℝ) ≤ s from hs) with hs1 | rfl
            · have hs0 : ¬ s < 0 := not_lt.2 (zero_le_one.trans hs1.le)
              dsimp only [f]; rw [ite_eq_right hs0, ite_eq_left hs1]
            · dsimp only [f]
              rw [ite_eq_right (by norm_num), ite_eq_right (lt_irrefl (1 : ℝ))]
              simp
          · dsimp only [f]
            rw [ite_eq_right (by norm_num), ite_eq_right (lt_irrefl (1 : ℝ))]
            simp
        have hf'1 : f' 1 = dlam 1 := by simp [f']
        rw [hf'1]; simpa [Iic_union_Ici] using hL.union hR
      · have hright : HasDerivAt (fun s : ℝ ↦ lam 1 + (s - 1) * dlam 1) (dlam 1) r := by
          simpa using (((hasDerivAt_id r).sub_const 1).mul_const (dlam 1)).const_add (lam 1)
        have hf'r : f' r = dlam 1 := by
          dsimp only [f']; rw [projIcc_of_right_le zero_le_one hr1.le]
        rw [hf'r]
        refine hright.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hr1] with s hs
        have hs0 : ¬ s < 0 := not_lt.2 (zero_le_one.trans (show 1 < s from hs).le)
        dsimp only [f]; rw [ite_eq_right hs0, ite_eq_left (show 1 < s from hs)]
  refine ⟨f, heq, contDiff_one_iff_deriv.2 ⟨fun r ↦ (hderiv r).differentiableAt, ?_⟩⟩
  have hdeq : deriv f = f' := funext fun r ↦ (hderiv r).deriv
  rwa [hdeq]

/-- Fréchet differentiability on an open planar domain `Ω` from continuous coordinate partial
derivatives. -/
theorem hasFDerivAt_of_partials_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F P Q : ℝ × ℝ → ℝ} (hP : ContinuousOn P Ω) (hQ : ContinuousOn Q Ω)
    (hd1 : ∀ p ∈ Ω, HasDerivAt (fun x ↦ F (x, p.2)) (P p) p.1)
    (hd2 : ∀ p ∈ Ω, HasDerivAt (fun y ↦ F (p.1, y)) (Q p) p.2)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ω) :
    HasFDerivAt F
      (P p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  rcases p₀ with ⟨x₀, y₀⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hΩ (x₀, y₀) hp₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hP_d⟩ := Metric.continuousOn_iff.1 hP (x₀, y₀) hp₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hQ_d⟩ := Metric.continuousOn_iff.1 hQ (x₀, y₀) hp₀ (ε / 2) (half_pos hε)
  set δ := min r (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hr_pos (lt_min hδ₁ hδ₂)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with v hv
  have hv_norm : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hvx : |v.1| < δ := (norm_fst_le v).trans_lt hv_norm
  have hvy : |v.2| < δ := (norm_snd_le v).trans_lt hv_norm
  have h_in_ball : ∀ s ∈ uIcc x₀ (x₀ + v.1), ∀ t ∈ uIcc y₀ (y₀ + v.2), (s, t) ∈ Ω := by
    intro s hs t ht; refine hr_ball ?_
    have hs1 : |s - x₀| ≤ |v.1| := by
      simpa [add_sub_cancel_left] using abs_sub_left_of_mem_uIcc hs
    have ht1 : |t - y₀| ≤ |v.2| := by
      simpa [add_sub_cancel_left] using abs_sub_left_of_mem_uIcc ht
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hs1.trans_lt (hvx.trans_le (min_le_left _ _)))
      (ht1.trans_lt (hvy.trans_le (min_le_left _ _)))
  have hmvt_x : |F (x₀ + v.1, y₀ + v.2) - F (x₀, y₀ + v.2) - P (x₀, y₀) * v.1| ≤
      (ε / 2) * |v.1| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ F (s, y₀ + v.2) - P (x₀, y₀) * s)
      (f' := fun s ↦ P (s, y₀ + v.2) - P (x₀, y₀)) (s := uIcc x₀ (x₀ + v.1)) (C := ε / 2)
      (fun s hs ↦ ((hd1 (s, y₀ + v.2) (h_in_ball s hs (y₀ + v.2) right_mem_uIcc)).sub
        (((hasDerivAt_id s).const_mul (P (x₀, y₀))).congr_deriv (mul_one _))).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs1 : |s - x₀| ≤ |v.1| := by
          simpa [add_sub_cancel_left] using abs_sub_left_of_mem_uIcc hs
        have hdist : dist (s, y₀ + v.2) (x₀, y₀) < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
          exact max_lt (hs1.trans_lt (hvx.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
            (hvy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        simpa [Real.norm_eq_abs, Real.dist_eq] using
          (hP_d (s, y₀ + v.2) (h_in_ball s hs (y₀ + v.2) right_mem_uIcc) hdist).le)
      (convex_uIcc x₀ (x₀ + v.1)) left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, show (F (x₀ + v.1, y₀ + v.2) - P (x₀, y₀) * (x₀ + v.1)) -
        (F (x₀, y₀ + v.2) - P (x₀, y₀) * x₀) =
        F (x₀ + v.1, y₀ + v.2) - F (x₀, y₀ + v.2) - P (x₀, y₀) * v.1 by ring] using hmvt
  have hmvt_y : |F (x₀, y₀ + v.2) - F (x₀, y₀) - Q (x₀, y₀) * v.2| ≤ (ε / 2) * |v.2| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ F (x₀, t) - Q (x₀, y₀) * t)
      (f' := fun t ↦ Q (x₀, t) - Q (x₀, y₀)) (s := uIcc y₀ (y₀ + v.2)) (C := ε / 2)
      (fun t ht ↦ ((hd2 (x₀, t) (h_in_ball x₀ left_mem_uIcc t ht)).sub
        (((hasDerivAt_id t).const_mul (Q (x₀, y₀))).congr_deriv (mul_one _))).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht1 : |t - y₀| ≤ |v.2| := by
          simpa [add_sub_cancel_left] using abs_sub_left_of_mem_uIcc ht
        have hdist : dist (x₀, t) (x₀, y₀) < δ₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact max_lt hδ₂
            (ht1.trans_lt (hvy.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
        simpa [Real.norm_eq_abs, Real.dist_eq] using
          (hQ_d (x₀, t) (h_in_ball x₀ left_mem_uIcc t ht) hdist).le)
      (convex_uIcc y₀ (y₀ + v.2)) left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, show (F (x₀, y₀ + v.2) - Q (x₀, y₀) * (y₀ + v.2)) -
        (F (x₀, y₀) - Q (x₀, y₀) * y₀) =
        F (x₀, y₀ + v.2) - F (x₀, y₀) - Q (x₀, y₀) * v.2 by ring] using hmvt
  have hL : (P (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Q (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) v = P (x₀, y₀) * v.1 + Q (x₀, y₀) * v.2 := by
    simp [smul_eq_mul]
  change ‖F (x₀ + v.1, y₀ + v.2) - F (x₀, y₀) -
    (P (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Q (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) v‖ ≤ ε * ‖v‖
  rw [hL, Real.norm_eq_abs, show F (x₀ + v.1, y₀ + v.2) - F (x₀, y₀) -
      (P (x₀, y₀) * v.1 + Q (x₀, y₀) * v.2) =
      (F (x₀ + v.1, y₀ + v.2) - F (x₀, y₀ + v.2) - P (x₀, y₀) * v.1) +
      (F (x₀, y₀ + v.2) - F (x₀, y₀) - Q (x₀, y₀) * v.2) by ring]
  calc |(_ + _)|
      ≤ (ε / 2) * |v.1| + (ε / 2) * |v.2| := (abs_add_le _ _).trans (add_le_add hmvt_x hmvt_y)
    _ ≤ (ε / 2) * ‖v‖ + (ε / 2) * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity))
          (mul_le_mul_of_nonneg_left (norm_snd_le v) (by positivity))
    _ = ε * ‖v‖ := by ring

/-- `ContDiffOn ℝ 1` on an open planar domain `Ω` from continuous coordinate partial derivatives. -/
theorem contDiffOn_one_of_partials_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 0 P Ω) (hQ : ContDiffOn ℝ 0 Q Ω)
    (hd1 : ∀ p ∈ Ω, HasDerivAt (fun x ↦ F (x, p.2)) (P p) p.1)
    (hd2 : ∀ p ∈ Ω, HasDerivAt (fun y ↦ F (p.1, y)) (Q p) p.2) :
    ContDiffOn ℝ 1 F Ω := by
  rw [contDiffOn_zero] at hP hQ
  have hfd : ∀ p ∈ Ω, HasFDerivAt F
      (P p • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p hp ↦ hasFDerivAt_of_partials_open hΩ hP hQ hd1 hd2 hp
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun p hp ↦ (hfd p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact ((hP.smul continuousOn_const).add (hQ.smul continuousOn_const)).congr
    fun p hp ↦ (hfd p hp).fderiv

/-- `ContDiffOn ℝ 2` on an open planar domain `Ω` from `C¹` coordinate partial derivatives. -/
theorem contDiffOn_two_of_partials_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 1 P Ω) (hQ : ContDiffOn ℝ 1 Q Ω)
    (hd1 : ∀ p ∈ Ω, HasDerivAt (fun x ↦ F (x, p.2)) (P p) p.1)
    (hd2 : ∀ p ∈ Ω, HasDerivAt (fun y ↦ F (p.1, y)) (Q p) p.2) :
    ContDiffOn ℝ 2 F Ω := by
  have hfd : ∀ p ∈ Ω, HasFDerivAt F
      (P p • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p hp ↦ hasFDerivAt_of_partials_open hΩ hP.continuousOn hQ.continuousOn hd1 hd2 hp
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun p hp ↦ (hfd p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  exact ((hP.smul contDiffOn_const).add (hQ.smul contDiffOn_const)).congr
    fun p hp ↦ (hfd p hp).fderiv

private lemma continuous_intervalIntegral_rect {X : Type*} [MetricSpace X] [ProperSpace X]
    {a : ℝ} {g : X → ℝ} {H : X → ℝ → ℝ} (hg : Continuous g) (hH : Continuous H.uncurry) :
    Continuous fun p : X ↦ ∫ σ in a..(g p), H p σ := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ a ∈ Icc (g p₀ - r) (g p₀ + r) :=
    ⟨|a - g p₀| + 1, by positivity,
      ⟨by linarith [neg_abs_le (a - g p₀)], by linarith [le_abs_self (a - g p₀)]⟩⟩
  let B : Set X := Metric.closedBall p₀ 1
  let Kσ : Set ℝ := Icc (g p₀ - r) (g p₀ + r)
  have hBK : IsCompact (B ×ˢ Kσ) := (isCompact_closedBall p₀ 1).prod isCompact_Icc
  obtain ⟨M0, hM0⟩ := hBK.exists_bound_of_continuousOn hH.continuousOn
  obtain ⟨M, hM0_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ p ∈ B, ∀ σ ∈ Kσ, |H p σ| ≤ M :=
    ⟨max M0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1),
      fun p hp σ hσ ↦ (hM0 (p, σ) ⟨hp, hσ⟩).trans (le_max_left _ 1)⟩
  let L : ℝ := 2 * r + 1
  have hL_pos : 0 < L := by positivity
  have hH_uc :=
    Metric.uniformContinuousOn_iff.1 (hBK.uniformContinuousOn_of_continuous hH.continuousOn)
  obtain ⟨δH, hδH, hH_dist⟩ := hH_uc (ε / (2 * L)) (by positivity)
  have hg_cont : ContinuousAt g p₀ := hg.continuousAt
  obtain ⟨δg1, hδg1, hg1⟩ := Metric.continuousAt_iff.1 hg_cont r hr0
  obtain ⟨δg2, hδg2, hg2⟩ := Metric.continuousAt_iff.1 hg_cont (ε / (2 * M)) (by positivity)
  refine ⟨min (min 1 δH) (min δg1 δg2), lt_min (lt_min one_pos hδH) (lt_min hδg1 hδg2), ?_⟩
  intro p hp
  have hp1 : dist p p₀ < 1 := hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hpH : dist p p₀ < δH := hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hpg1 : dist p p₀ < δg1 := hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hpg2 : dist p p₀ < δg2 := hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpB : p ∈ B := Metric.mem_closedBall.2 hp1.le
  have hp₀B : p₀ ∈ B := Metric.mem_closedBall.2 (by simp)
  have hgp_mem : g p ∈ Kσ := by
    have hlt := hg1 hpg1; rw [Real.dist_eq, abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
  have hgp₀_mem : g p₀ ∈ Kσ := ⟨by linarith, by linarith⟩
  have hint : ∀ q : X, ∀ c d : ℝ, IntervalIntegrable (H q) volume c d :=
    fun q c d ↦ (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
  have hsplit : (∫ σ in a..(g p), H p σ) - (∫ σ in a..(g p₀), H p₀ σ) =
      (∫ σ in a..(g p), (H p σ - H p₀ σ)) + ∫ σ in (g p₀)..(g p), H p₀ σ := by
    have h1 := intervalIntegral.integral_sub (hint p a (g p)) (hint p₀ a (g p))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint p₀ a (g p₀)) (hint p₀ (g p₀) (g p))
    linarith
  have ht1 : |∫ σ in a..(g p), (H p σ - H p₀ σ)| ≤ (ε / (2 * L)) * L := by
    have hbd : ∀ σ ∈ uIoc a (g p), ‖H p σ - H p₀ σ‖ ≤ ε / (2 * L) := fun σ hσ ↦ by
      have hσK : σ ∈ Kσ := uIoc_subset_uIcc.trans (uIcc_subset_Icc hr hgp_mem) hσ
      have hd : dist (p, σ) (p₀, σ) < δH := by simpa [Prod.dist_eq, dist_self] using hpH
      exact (hH_dist (p, σ) ⟨hpB, hσK⟩ (p₀, σ) ⟨hp₀B, hσK⟩ hd).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at hnorm
    have hlen : |g p - a| ≤ L := by
      rw [abs_sub_le_iff]; exact ⟨by linarith [hgp_mem.2, hr.1], by linarith [hgp_mem.1, hr.2]⟩
    exact hnorm.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
  have ht1' : |∫ σ in a..(g p), (H p σ - H p₀ σ)| ≤ ε / 2 := by
    refine ht1.trans_eq ?_; field_simp [hL_pos.ne']
  have ht2 : |∫ σ in (g p₀)..(g p), H p₀ σ| < ε / 2 := by
    have hbd : ∀ σ ∈ uIoc (g p₀) (g p), ‖H p₀ σ‖ ≤ M := fun σ hσ ↦ by
      rw [Real.norm_eq_abs]
      exact hM p₀ hp₀B σ (uIoc_subset_uIcc.trans (uIcc_subset_Icc hgp₀_mem hgp_mem) hσ)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at hnorm
    have hlt := hg2 hpg2; rw [Real.dist_eq] at hlt
    exact (hnorm.trans_lt (mul_lt_mul_of_pos_left hlt hM0_pos)).trans_eq
      (by field_simp [hM0_pos.ne'])
  rw [Real.dist_eq, hsplit]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt ht1' ht2).trans_eq (add_halves ε))

/-- Continuity of doubly moving-limit interval integrals for globally continuous integrands. -/
theorem continuous_intervalIntegral_var {X : Type*} [MetricSpace X] [ProperSpace X]
    {f g : X → ℝ} {H : X → ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hH : Continuous H.uncurry) :
    Continuous fun p : X ↦ ∫ σ in (f p)..(g p), H p σ := by
  have hint : ∀ p : X, (∫ σ in (f p)..(g p), H p σ) =
      (∫ σ in (0 : ℝ)..(g p), H p σ) - ∫ σ in (0 : ℝ)..(f p), H p σ := fun p ↦ by
    have hi : ∀ a b, IntervalIntegrable (H p) volume a b :=
      fun a b ↦ (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    exact (intervalIntegral.integral_interval_sub_left (hi 0 (g p)) (hi 0 (f p))).symm
  simp_rw [hint]
  exact (continuous_intervalIntegral_rect hg hH).sub (continuous_intervalIntegral_rect hf hH)

/-- Continuity of `p ↦ ∫ σ in r p..s p, H p σ` on a closed planar box `Icc A B ×ˢ Icc C D`. -/
theorem continuousOn_intervalIntegral_box {A B C D a b : ℝ}
    (hAB : A ≤ B) (hCD : C ≤ D) (hab : a ≤ b) {r s : ℝ × ℝ → ℝ} {H : ℝ × ℝ → ℝ → ℝ}
    (hr : ContinuousOn r (Icc A B ×ˢ Icc C D))
    (hs : ContinuousOn s (Icc A B ×ˢ Icc C D))
    (hH : ContinuousOn H.uncurry ((Icc A B ×ˢ Icc C D) ×ˢ Icc a b))
    (hr_mem : MapsTo r (Icc A B ×ˢ Icc C D) (Icc a b))
    (hs_mem : MapsTo s (Icc A B ×ˢ Icc C D) (Icc a b)) :
    ContinuousOn (fun p ↦ ∫ σ in (r p)..(s p), H p σ) (Icc A B ×ˢ Icc C D) := by
  let projBox : ℝ × ℝ → ℝ × ℝ := fun p ↦ (projIcc A B hAB p.1, projIcc C D hCD p.2)
  have hprojBox_cont : Continuous projBox :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hprojBox_mem : ∀ p, projBox p ∈ Icc A B ×ˢ Icc C D :=
    fun p ↦ ⟨(projIcc A B hAB p.1).2, (projIcc C D hCD p.2).2⟩
  let rExt : ℝ × ℝ → ℝ := fun p ↦ r (projBox p)
  let sExt : ℝ × ℝ → ℝ := fun p ↦ s (projBox p)
  let HExt : (ℝ × ℝ) → ℝ → ℝ := fun p σ ↦ H (projBox p) (projIcc a b hab σ)
  have hrExt : Continuous rExt := hr.comp_continuous hprojBox_cont hprojBox_mem
  have hsExt : Continuous sExt := hs.comp_continuous hprojBox_cont hprojBox_mem
  have hHExt : Continuous HExt.uncurry :=
    hH.comp_continuous ((hprojBox_cont.comp continuous_fst).prodMk
      (continuous_subtype_val.comp ((continuous_projIcc (a := a) (b := b) (h := hab)).comp
        continuous_snd)))
      fun q ↦ ⟨hprojBox_mem q.1, (projIcc a b hab q.2).2⟩
  refine (continuous_intervalIntegral_var hrExt hsExt hHExt).continuousOn.congr fun p hp ↦ ?_
  have hpeq : projBox p = p := by
    ext <;> simp [projBox, projIcc_of_mem hAB hp.1, projIcc_of_mem hCD hp.2]
  dsimp only [rExt, sExt, HExt]
  rw [hpeq]
  exact intervalIntegral.integral_congr fun σ hσ ↦ by
    rw [projIcc_of_mem hab (uIcc_subset_Icc (hr_mem hp) (hs_mem hp) hσ)]

/-- Continuity of `p ↦ ∫ σ in r p..s p, H p σ` on an open planar box `Ioo A B ×ˢ Ioo C D`. -/
theorem continuousOn_intervalIntegral_Ioo_prod {A B C D a b : ℝ}
    {r s : ℝ × ℝ → ℝ} {H : ℝ × ℝ → ℝ → ℝ}
    (hr : ContinuousOn r (Ioo A B ×ˢ Ioo C D))
    (hs : ContinuousOn s (Ioo A B ×ˢ Ioo C D))
    (hH : ContinuousOn H.uncurry ((Ioo A B ×ˢ Ioo C D) ×ˢ Ioo a b))
    (hr_mem : MapsTo r (Ioo A B ×ˢ Ioo C D) (Ioo a b))
    (hs_mem : MapsTo s (Ioo A B ×ˢ Ioo C D) (Ioo a b)) :
    ContinuousOn (fun p ↦ ∫ σ in (r p)..(s p), H p σ) (Ioo A B ×ˢ Ioo C D) := by
  let Ω := Ioo A B ×ˢ Ioo C D
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  intro p₀ hp₀
  have hr0 := hr_mem hp₀
  have hs0 := hs_mem hp₀
  let a' : ℝ := (a + min (r p₀) (s p₀)) / 2
  let b' : ℝ := (max (r p₀) (s p₀) + b) / 2
  have ha' : a < a' := by dsimp only [a']; linarith [lt_min hr0.1 hs0.1]
  have hb' : b' < b := by dsimp only [b']; linarith [max_lt hr0.2 hs0.2]
  have hab' : a' ≤ b' := by
    dsimp only [a', b']
    linarith [min_le_max (a := r p₀) (b := s p₀), hr0.1, hr0.2, hs0.1, hs0.2]
  have hrp0 : r p₀ ∈ Ioo a' b' := by
    dsimp only [a', b']
    exact ⟨by linarith [min_le_left (r p₀) (s p₀), hr0.1],
      by linarith [le_max_left (r p₀) (s p₀), hr0.2]⟩
  have hsp0 : s p₀ ∈ Ioo a' b' := by
    dsimp only [a', b']
    exact ⟨by linarith [min_le_right (r p₀) (s p₀), hs0.1],
      by linarith [le_max_right (r p₀) (s p₀), hs0.2]⟩
  let U : Set (ℝ × ℝ) := Ω ∩ (r ⁻¹' Ioo a' b' ∩ s ⁻¹' Ioo a' b')
  have hU_nhds : U ∈ 𝓝 p₀ := by
    refine inter_mem (hΩ.mem_nhds hp₀) (inter_mem ?_ ?_)
    · exact (hr.continuousAt (hΩ.mem_nhds hp₀)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hrp0)
    · exact (hs.continuousAt (hΩ.mem_nhds hp₀)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hsp0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU_nhds
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let K : Set (ℝ × ℝ) := Icc (p₀.1 - δ) (p₀.1 + δ) ×ˢ Icc (p₀.2 - δ) (p₀.2 + δ)
  have hK_sub : K ⊆ U := fun q hq ↦ hball (by
    dsimp only [K, δ] at hq
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |q.1 - p₀.1| ≤ ε / 2 := abs_sub_le_iff.2 ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
    have h2 : |q.2 - p₀.2| ≤ ε / 2 := abs_sub_le_iff.2 ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
    exact max_lt (h1.trans_lt (half_lt_self hε)) (h2.trans_lt (half_lt_self hε)))
  have hK_nhds : K ∈ 𝓝 p₀ := mem_nhds_iff.2
    ⟨Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ),
      prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self, isOpen_Ioo.prod isOpen_Ioo,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hbox := continuousOn_intervalIntegral_box (by linarith : p₀.1 - δ ≤ p₀.1 + δ)
    (by linarith : p₀.2 - δ ≤ p₀.2 + δ) hab'
    (hr.mono (hK_sub.trans inter_subset_left))
    (hs.mono (hK_sub.trans inter_subset_left))
    (hH.mono (prod_mono (hK_sub.trans inter_subset_left) (Icc_subset_Ioo ha' hb')))
    (fun _ hq ↦ Ioo_subset_Icc_self (hK_sub hq).2.1)
    (fun _ hq ↦ Ioo_subset_Icc_self (hK_sub hq).2.2)
  exact ((hbox p₀ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩).continuousAt
    hK_nhds).continuousWithinAt

end Papers.arxiv_2401_02516

end
