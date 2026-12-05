module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: La Van Thinh, Hoang The Tuan, "A
   Generalized Fractional Halanay Inequality and Its Applications", arXiv:2410.09370,
   https://arxiv.org/abs/2410.09370, DOI: https://doi.org/10.1137/24m1680945. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09370.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Caputo Quadratic Inequality, Volterra Specializations, and Sharpness Counterexamples

Formalizes the scalar and vector Caputo quadratic derivative inequality
${}^C D_{0^+}^\alpha [x^{\mathrm{T}}(t) x(t)] \le 2 x^{\mathrm{T}}(t)\, {}^C D_{0^+}^\alpha x(t)$
for $\alpha \in (0, 1]$ and $t > 0$ under local $\beta$-Hölder regularity ($\beta > \alpha / 2$),
its unconditional specializations to fractional Volterra trajectories and linear fractional delay
system solutions, and explicit one-dimensional counterexamples ($\alpha = 1 / 2$) illustrating
both the $t = 0$ boundary behavior and the necessity of local Hölder regularity at interior points
$t > 0$, from Section 3.2 of La Van Thinh and Hoang The Tuan, *A Generalized Fractional Halanay
Inequality and Its Applications* (`arXiv:2410.09370`, `arXiv:2410.09370v1`).

## Main declarations

- `Papers.arxiv_2410_09370.hasCaputoDerivAt_sq_le_of_holder`,
  `Papers.arxiv_2410_09370.caputoDeriv_sq_le_of_holder`: scalar Caputo square inequality on
  $t > 0$ under local $\beta$-Hölder regularity with $\beta > \alpha / 2$.
- `Papers.arxiv_2410_09370.caputoDeriv_dotProduct_self_le_of_holder`,
  `Papers.arxiv_2410_09370.caputoDeriv_euclidNormSq_le_of_holder`: vector Caputo quadratic
  inequality on $\mathbb{R}^d$ for $t > 0$ under local $\beta$-Hölder regularity
  ($\beta > \alpha / 2$).
- `Papers.arxiv_2410_09370.caputoDeriv_dotProduct_volterra_le`,
  `Papers.arxiv_2410_09370.caputoDeriv_dotProduct_delaySystemSol_le`,
  `Papers.arxiv_2410_09370.caputoDeriv_euclidNormSq_delaySystemSol_le`: unconditional Caputo
  quadratic inequalities on $t > 0$ for fractional Volterra trajectories with continuous integrand
  and canonical solutions of linear fractional delay initial value problems.
- `Papers.arxiv_2410_09370.exCaputoZero`,
  `Papers.arxiv_2410_09370.not_ine_caputo_at_zero`: $d = 1$, $\alpha = 1 / 2$ trajectory
  $x(u) = \max(u, 0)^{1/4}$ continuous on $[0, \infty)$ and Caputo-differentiable on $(0, \infty)$
  for which ${}^C D_{0^+}^{1/2}[x^{\mathrm{T}} x](0) = \sqrt{\pi} / 2 > 0$ while $x(0) = 0$ and
  $x$ is not Caputo-differentiable at $0$.
- `Papers.arxiv_2410_09370.exOsc`, `Papers.arxiv_2410_09370.exCaputoOne`,
  `Papers.arxiv_2410_09370.not_ine_caputo_at_one_without_holder`: $d = 1$, $\alpha = 1 / 2$
  oscillatory trajectory $x(u) = (u - 1)^{1/4} \sin((u - 1)^{-3})$ ($u > 1$) continuous on
  $[0, \infty)$ and Caputo-differentiable at every $t > 0$ with ${}^C D_{0^+}^{1/2} x(1) = 0$,
  for which $x^{\mathrm{T}} x$ fails two-sided Caputo differentiability at $t = 1$ and has
  strictly positive right-hand Caputo derivative $\sqrt{\pi} / 4 > 0$.

## Source correspondence

- `Phuong-trinh-phan-thu-bao-toan-thu-tu-nghiem.tex`, Section 3.2,
  Lemma 3.6 (`\label{Ine-Caputo}`, lines 499–502).

## Formalization Notes

- In `arXiv:2410.09370v1`, Lemma 3.6 states the quadratic inequality
  ${}^C D_{0^+}^\alpha [x^{\mathrm{T}}(t) x(t)] \le 2 x^{\mathrm{T}}(t)\, {}^C D_{0^+}^\alpha x(t)$
  for all $t \ge 0$ assuming only continuity of $x$ on $[0, \infty)$ and existence of
  ${}^C D_{0^+}^\alpha x$ on $(0, \infty)$:
  1. At $t = 0$, `exCaputoZero` ($x(u) = \max(u, 0)^{1/4}$, $d = 1$, $\alpha = 1 / 2$) satisfies
     both hypotheses while ${}^C D_{0^+}^{1/2}[x^2](0) = \sqrt{\pi} / 2 > 0 = 2 x(0) v$ for every
     $v \in \mathbb{R}$ (`not_ine_caputo_at_zero`).
  2. At interior points $t > 0$, `exCaputoOne` ($d = 1$, $\alpha = 1 / 2$, $t = 1$) is continuous
     on $[0, \infty)$ and Caputo-differentiable on $(0, \infty)$ with
     ${}^C D_{0^+}^{1/2} x(1) = 0$, whereas $x^2$ has left-hand Caputo derivative $0$ and
     right-hand Caputo derivative $\sqrt{\pi} / 4 > 0$ at $t = 1$
     (`not_ine_caputo_at_one_without_holder`).
  Restricting to $t > 0$ and assuming local $\beta$-Hölder continuity at $t$ with
  $\beta > \alpha / 2$ yields the sharp repaired inequality
  (`caputoDeriv_dotProduct_self_le_of_holder`). Every continuous-rhs fractional Volterra trajectory
  and linear delay-system solution automatically has local $\alpha$-Hölder regularity with
  $\alpha > \alpha / 2$, so Theorem 3.7 holds on $t > 0$ without additional hypotheses
  (`caputoDeriv_dotProduct_delaySystemSol_le`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2410_09370

/-! ### 1. Scalar and Vector Caputo Quadratic Inequality under Local Hölder Regularity -/

private lemma Ici_sdiff_singleton (a : ℝ) : Ici a \ {a} = Ioi a :=
  Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩

private lemma continuousOn_sub_rpow {s : Set ℝ} {c p : ℝ} (h : ∀ u ∈ s, c - u ≠ 0) :
    ContinuousOn (fun u : ℝ ↦ (c - u) ^ p) s :=
  ContinuousOn.rpow_const ((continuousOn_const (s := s)).sub continuousOn_id)
    fun u hu ↦ Or.inl (h u hu)

private lemma tendsto_sub_rpow_nhdsGT (t : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun s : ℝ ↦ (s - t) ^ γ) (𝓝[>] t) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ s - t) (𝓝[>] t) (𝓝 (t - t)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ s - t).tendsto t).mono_left nhdsWithin_le_nhds
  rw [sub_self] at h1
  simpa [Function.comp_def, Real.zero_rpow hγ.ne'] using
    (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto.comp h1

private lemma tendsto_sub_rpow_nhdsLT (t : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun s : ℝ ↦ (t - s) ^ γ) (𝓝[<] t) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ t - s) (𝓝[<] t) (𝓝 (t - t)) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ t - s).tendsto t).mono_left nhdsWithin_le_nhds
  rw [sub_self] at h1
  simpa [Function.comp_def, Real.zero_rpow hγ.ne'] using
    (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto.comp h1

private lemma abs_rpow_neg_sub_le {α m a b : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hma : m ≤ a) (hmb : m ≤ b) :
    |a ^ (-α) - b ^ (-α)| ≤ α * m ^ (-α - 1) * |a - b| := by
  have hd : ∀ w ∈ Ici m,
      HasDerivWithinAt (fun x : ℝ ↦ x ^ (-α)) ((-α) * w ^ (-α - 1)) (Ici m) w := fun w hw ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hm.trans_le hw).ne')).hasDerivWithinAt
  have hbnd : ∀ w ∈ Ici m, ‖(-α) * w ^ (-α - 1)‖ ≤ α * m ^ (-α - 1) := fun w hw ↦ by
    have hw0 : 0 < w := hm.trans_le hw
    have hrpow : w ^ (-α - 1) ≤ m ^ (-α - 1) := by
      rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg hw0.le, Real.rpow_neg hm.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm _) (Real.rpow_le_rpow hm.le hw (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα, abs_of_pos (Real.rpow_pos_of_pos hw0 _)]
    exact mul_le_mul_of_nonneg_left hrpow hα.le
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbnd (convex_Ici m) hmb hma

private lemma intervalIntegrable_sub_rpow_mul {α s : ℝ} {z : ℝ → ℝ}
    (hα_lt : α < 1) (hs : 0 ≤ s) (hz : ContinuousOn z (Icc 0 s)) :
    IntervalIntegrable (fun u : ℝ ↦ (s - u) ^ (-α) * z u) volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (-α)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (s - u) ^ (-α)) volume 0 s := by
    simpa [sub_self] using (h0.comp_sub_left s).symm
  have hdom : IntegrableOn (fun u : ℝ ↦ M * (s - u) ^ (-α)) (Ioo 0 s) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs).mp h1).const_mul M
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (s - u) ^ (-α) * z u)
      (volume.restrict (Ioo 0 s)) :=
    ((continuousOn_sub_rpow fun _ (hu : _ ∈ Ioo 0 s) ↦ (sub_pos.mpr hu.2).ne').mul
      (hz.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
  have hsu : 0 < s - u := sub_pos.mpr hu.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsu _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using hM u (Ioo_subset_Icc_self hu))
    (Real.rpow_pos_of_pos hsu _).le

private lemma setIntegral_sub_rpow_split {α r s : ℝ} {z : ℝ → ℝ}
    (hα_lt : α < 1) (hr0 : 0 ≤ r) (hrs : r ≤ s) (hz : ContinuousOn z (Icc 0 s)) :
    (∫ u in Ioo 0 s, (s - u) ^ (-α) * z u) =
      (∫ u in Ioo 0 r, (s - u) ^ (-α) * z u) + ∫ u in Ioo r s, (s - u) ^ (-α) * z u := by
  have hs0 : 0 ≤ s := hr0.trans hrs
  have hIs := intervalIntegrable_sub_rpow_mul hα_lt hs0 hz
  have hI1 := hIs.mono_set (by rw [uIcc_of_le hr0, uIcc_of_le hs0]; exact Icc_subset_Icc_right hrs)
  have hI2 := hIs.mono_set (by rw [uIcc_of_le hrs, uIcc_of_le hs0]; exact Icc_subset_Icc_left hr0)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs0,
    ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
    intervalIntegral.integral_of_le hr0, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hrs, integral_Ioc_eq_integral_Ioo]

private lemma integral_sub_rpow_neg_Ioo {α a b : ℝ} (hα_lt : α < 1) (hab : a ≤ b) :
    (∫ u in Ioo a b, (b - u) ^ (-α)) = (b - a) ^ (1 - α) / (1 - α) := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp [Real.zero_rpow (sub_pos.mpr hα_lt).ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_left (fun w ↦ w ^ (-α)) b, sub_self,
      integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
      Real.zero_rpow (sub_pos.mpr hα_lt).ne', sub_zero]

private lemma abs_setIntegral_sub_rpow_mul_le {α a b M : ℝ} {z : ℝ → ℝ}
    (hα_lt : α < 1) (hab : a ≤ b) (hz : ∀ u ∈ Ioo a b, |z u| ≤ M) :
    |∫ u in Ioo a b, (b - u) ^ (-α) * z u| ≤ M * ((b - a) ^ (1 - α) / (1 - α)) := by
  have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (-α)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (b - u) ^ (-α)) volume a b := by
    simpa [sub_self] using (h0.comp_sub_left b).symm
  have hdom : IntegrableOn (fun u : ℝ ↦ M * (b - u) ^ (-α)) (Ioo a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h1).const_mul M
  have hle := norm_integral_le_of_norm_le (f := fun u : ℝ ↦ (b - u) ^ (-α) * z u) hdom
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      have hbu : 0 < b - u := sub_pos.mpr hu.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hbu _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hz u hu) (Real.rpow_pos_of_pos hbu _).le)
  rwa [Real.norm_eq_abs, integral_const_mul, integral_sub_rpow_neg_Ioo hα_lt hab] at hle

private lemma integrableOn_sub_rpow_neg_one_mul_of_holder {α t δ γ K : ℝ} {z : ℝ → ℝ}
    (hδ0 : 0 < δ) (hδt : δ ≤ t / 2) (hγ : 0 < γ)
    (hz_cont : ContinuousOn z (Ici 0))
    (hz_bnd : ∀ u ∈ Ioo (t - δ) (t + δ), |z u| ≤ K * |u - t| ^ (α + γ)) :
    IntegrableOn (fun u ↦ (t - u) ^ (-α - 1) * z u) (Ioo 0 t) := by
  have ht0 : 0 < t := by linarith
  let c : ℝ := t - δ / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hct : c < t := by dsimp only [c]; linarith
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le]
  have hI1 : IntervalIntegrable (fun u ↦ (t - u) ^ (-α - 1) * z u) volume 0 c :=
    ((continuousOn_sub_rpow fun _ hu ↦ by linarith [hu.2]).mul
      (hz_cont.mono (Icc_subset_Ici_self : Icc 0 c ⊆ Ici 0))).intervalIntegrable_of_Icc hc0.le
  have hI2 : IntervalIntegrable (fun u ↦ (t - u) ^ (-α - 1) * z u) volume c t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hct.le]
    have h0 : IntervalIntegrable (fun w : ℝ ↦ w ^ (γ - 1)) volume 0 (t - c) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun u : ℝ ↦ (t - u) ^ (γ - 1)) volume c t := by
      simpa [sub_self] using (h0.comp_sub_left t).symm
    have hdom : IntegrableOn (fun u : ℝ ↦ |K| * (t - u) ^ (γ - 1)) (Ioo c t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hct.le).mp h1).const_mul |K|
    have hmeas : AEStronglyMeasurable (fun u ↦ (t - u) ^ (-α - 1) * z u)
        (volume.restrict (Ioo c t)) :=
      ((continuousOn_sub_rpow fun _ (hu : _ ∈ Ioo c t) ↦ (sub_pos.mpr hu.2).ne').mul
        (hz_cont.mono fun _ hu ↦ (hc0.trans hu.1).le)).aestronglyMeasurable measurableSet_Ioo
    refine hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
    have htu : 0 < t - u := sub_pos.mpr hu.2
    have hb := hz_bnd u ⟨by dsimp only [c] at hu; linarith [hu.1], by linarith [hu.2]⟩
    rw [abs_sub_comm, abs_of_pos htu] at hb
    have hz_u := hb.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg htu.le _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htu _)]
    calc (t - u) ^ (-α - 1) * |z u|
        ≤ (t - u) ^ (-α - 1) * (|K| * (t - u) ^ (α + γ)) :=
          mul_le_mul_of_nonneg_left hz_u (Real.rpow_pos_of_pos htu _).le
      _ = |K| * ((t - u) ^ (-α - 1) * (t - u) ^ (α + γ)) := by ring
      _ = |K| * (t - u) ^ (γ - 1) := by
          rw [← Real.rpow_add htu, show -α - 1 + (α + γ) = γ - 1 by ring]
  exact hI1.trans hI2

private lemma tendsto_slope_right_kernel_integral {α t δ γ K : ℝ} {z : ℝ → ℝ}
    (hα0 : 0 < α) (hα_lt : α < 1) (hδ0 : 0 < δ) (hδt : δ ≤ t / 2) (hγ : 0 < γ) (hK0 : 0 ≤ K)
    (hz_cont : ContinuousOn z (Ici 0))
    (hz_bnd : ∀ u ∈ Ioo (t - δ) (t + δ), |z u| ≤ K * |u - t| ^ (α + γ)) :
    Tendsto (slope (fun s ↦ ∫ u in Ioo 0 s, (s - u) ^ (-α) * z u) t) (𝓝[>] t)
      (𝓝 (-α * ∫ u in Ioo 0 t, (t - u) ^ (-α - 1) * z u)) := by
  have ht0 : 0 < t := by linarith
  let J : ℝ → ℝ := fun s ↦ ∫ u in Ioo 0 s, (s - u) ^ (-α) * z u
  have hint_dom0 := integrableOn_sub_rpow_neg_one_mul_of_holder hδ0 hδt hγ hz_cont hz_bnd
  have hint_dom : IntegrableOn (fun u ↦ α * ((t - u) ^ (-α - 1) * |z u|)) (Ioo 0 t) :=
    (hint_dom0.norm.const_mul α).congr ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      simp [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)])
  let F : ℝ → ℝ → ℝ := fun s u ↦ (((s - u) ^ (-α) - (t - u) ^ (-α)) / (s - t)) * z u
  let R : ℝ → ℝ := fun s ↦ (s - t)⁻¹ * ∫ u in Ioo t s, (s - u) ^ (-α) * z u
  have hsplit : ∀ᶠ s in 𝓝[>] t, slope J t s = (∫ u in Ioo 0 t, F s u) + R s := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ0)] with s hs
    have hs0 : 0 < s := ht0.trans hs.1
    have hIs := intervalIntegrable_sub_rpow_mul hα_lt hs0.le
      (hz_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0))
    have hIt := intervalIntegrable_sub_rpow_mul hα_lt ht0.le
      (hz_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
    have hIs1 := hIs.mono_set
      (by rw [uIcc_of_le ht0.le, uIcc_of_le hs0.le]; exact Icc_subset_Icc_right hs.1.le)
    rw [slope_def_field, show J s = _ from setIntegral_sub_rpow_split hα_lt ht0.le hs.1.le
        (hz_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)),
      add_sub_right_comm,
      ← integral_sub ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp hIs1)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp hIt),
      add_div, ← integral_div]
    congr 1
    · exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by dsimp only [F]; ring
    · dsimp only [R]; ring
  have hF_lim : Tendsto (fun s ↦ ∫ u in Ioo 0 t, F s u) (𝓝[>] t)
      (𝓝 (-α * ∫ u in Ioo 0 t, (t - u) ^ (-α - 1) * z u)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ α * ((t - u) ^ (-α - 1) * |z u|)) ?_ ?_ hint_dom ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ0)] with s hs
      exact ((((continuousOn_sub_rpow fun _ (hu : _ ∈ Ioo 0 t) ↦ by linarith [hu.2, hs.1]).sub
        (continuousOn_sub_rpow fun _ hu ↦ (sub_pos.mpr hu.2).ne')).div_const _).mul
        (hz_cont.mono fun _ hu ↦ hu.1.le)).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ0)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have htu : 0 < t - u := sub_pos.mpr hu.2
      have hst : 0 < s - t := sub_pos.mpr hs.1
      have hmvt := abs_rpow_neg_sub_le hα0 htu (by linarith) le_rfl (a := s - u) (b := t - u)
      have hquot : |((s - u) ^ (-α) - (t - u) ^ (-α)) / (s - t)| ≤ α * (t - u) ^ (-α - 1) := by
        rw [abs_div, abs_of_pos hst, div_le_iff₀ hst]
        simpa [show s - u - (t - u) = s - t by ring, abs_of_pos hst] using hmvt
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right hquot (abs_nonneg _)).trans_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have htu : 0 < t - u := sub_pos.mpr hu.2
      have hder : HasDerivAt (fun s : ℝ ↦ (s - u) ^ (-α)) (-α * (t - u) ^ (-α - 1)) t :=
        (((hasDerivAt_id t).sub_const u).rpow_const (p := -α) (Or.inl htu.ne')).congr_deriv
          (by dsimp only [id_eq]; ring)
      have hmul := ((hasDerivAt_iff_tendsto_slope_left_right.mp hder).2).mul_const (z u)
      rw [mul_assoc] at hmul
      exact hmul.congr fun s ↦ by simp [slope_def_field, F]
  have hR_lim : Tendsto R (𝓝[>] t) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_sub_rpow_nhdsGT t hγ).const_mul (K / (1 - α)))
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ0)] with s hs
    have hst : 0 < s - t := sub_pos.mpr hs.1
    have hint_le := abs_setIntegral_sub_rpow_mul_le hα_lt hs.1.le
      (M := K * (s - t) ^ (α + γ)) fun u hu ↦ by
        have hut : 0 < u - t := sub_pos.mpr hu.1
        have h1 := hz_bnd u ⟨by linarith [hu.1], hu.2.trans hs.2⟩
        rw [abs_of_pos hut] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hut.le (by linarith [hu.2]) (by positivity)) hK0)
    rw [Real.norm_eq_abs, show R s = (s - t)⁻¹ * ∫ u in Ioo t s, (s - u) ^ (-α) * z u from rfl,
      abs_mul, abs_inv, abs_of_pos hst]
    have hr1 : (s - t) ^ (α + γ) * (s - t) ^ (1 - α) = (s - t) * (s - t) ^ γ := by
      rw [← Real.rpow_add hst, show α + γ + (1 - α) = 1 + γ by ring,
        Real.rpow_add hst, Real.rpow_one]
    have h1a : 1 - α ≠ 0 := (sub_pos.mpr hα_lt).ne'
    calc (s - t)⁻¹ * |∫ u in Ioo t s, (s - u) ^ (-α) * z u|
        ≤ (s - t)⁻¹ * ((K * (s - t) ^ (α + γ)) * ((s - t) ^ (1 - α) / (1 - α))) :=
          mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hst).le
      _ = (K / (1 - α)) * ((s - t)⁻¹ * ((s - t) ^ (α + γ) * (s - t) ^ (1 - α))) := by
          field_simp [hst.ne', h1a]
      _ = (K / (1 - α)) * (s - t) ^ γ := by rw [hr1, inv_mul_cancel_left₀ hst.ne']
  simpa using (hF_lim.add hR_lim).congr' (EventuallyEq.symm hsplit)

private lemma tendsto_slope_left_kernel_integral {α t δ γ K : ℝ} {z : ℝ → ℝ}
    (hα0 : 0 < α) (hα_lt : α < 1) (hδ0 : 0 < δ) (hδt : δ ≤ t / 2) (hγ : 0 < γ) (hK0 : 0 ≤ K)
    (hz_cont : ContinuousOn z (Ici 0))
    (hz_bnd : ∀ u ∈ Ioo (t - δ) (t + δ), |z u| ≤ K * |u - t| ^ (α + γ)) :
    Tendsto (slope (fun s ↦ ∫ u in Ioo 0 s, (s - u) ^ (-α) * z u) t) (𝓝[<] t)
      (𝓝 (-α * ∫ u in Ioo 0 t, (t - u) ^ (-α - 1) * z u)) := by
  have ht0 : 0 < t := by linarith
  let J : ℝ → ℝ := fun s ↦ ∫ u in Ioo 0 s, (s - u) ^ (-α) * z u
  have hint_dom0 := integrableOn_sub_rpow_neg_one_mul_of_holder hδ0 hδt hγ hz_cont hz_bnd
  let Cα : ℝ := α * 2 ^ (α + 1)
  have hint_dom : IntegrableOn (fun u ↦ Cα * ((t - u) ^ (-α - 1) * |z u|)) (Ioo 0 t) :=
    (hint_dom0.norm.const_mul Cα).congr ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
      simp [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)])
  let g : ℝ → ℝ → ℝ := fun s u ↦ (((s - u) ^ (-α) - (t - u) ^ (-α)) / (s - t)) * z u
  let F : ℝ → ℝ → ℝ := fun s ↦ (Ioo 0 (2 * s - t)).indicator (g s)
  let R₁ : ℝ → ℝ := fun s ↦ (s - t)⁻¹ * ∫ u in Ioo (2 * s - t) s, (s - u) ^ (-α) * z u
  let R₂ : ℝ → ℝ := fun s ↦ (s - t)⁻¹ * ∫ u in Ioo (2 * s - t) t, (t - u) ^ (-α) * z u
  have hmem_lt : Ioo (t - δ / 3) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
  have hsplit : ∀ᶠ s in 𝓝[<] t, slope J t s = (∫ u in Ioo 0 t, F s u) + R₁ s - R₂ s := by
    filter_upwards [hmem_lt] with s hs
    let r : ℝ := 2 * s - t
    have hr0 : 0 < r := by dsimp only [r]; linarith [hs.1]
    have hrs : r < s := by dsimp only [r]; linarith [hs.2]
    have hrt : r < t := hrs.trans hs.2
    have hs0 : 0 < s := hr0.trans hrs
    have hIs1 := (intervalIntegrable_sub_rpow_mul hα_lt hs0.le
      (hz_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0))).mono_set
      (by rw [uIcc_of_le hr0.le, uIcc_of_le hs0.le]; exact Icc_subset_Icc_right hrs.le)
    have hIt1 := (intervalIntegrable_sub_rpow_mul hα_lt ht0.le
      (hz_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))).mono_set
      (by rw [uIcc_of_le hr0.le, uIcc_of_le ht0.le]; exact Icc_subset_Icc_right hrt.le)
    have hind : (∫ u in Ioo 0 t, F s u) = ∫ u in Ioo 0 r, g s u := by
      dsimp only [F]
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hrt.le)]
    rw [slope_def_field,
      show J s = _ from setIntegral_sub_rpow_split hα_lt hr0.le hrs.le
        (hz_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)),
      show J t = _ from setIntegral_sub_rpow_split hα_lt hr0.le hrt.le
        (hz_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)),
      hind,
      show ((∫ u in Ioo 0 r, (s - u) ^ (-α) * z u) + ∫ u in Ioo r s, (s - u) ^ (-α) * z u) -
          ((∫ u in Ioo 0 r, (t - u) ^ (-α) * z u) + ∫ u in Ioo r t, (t - u) ^ (-α) * z u) =
        ((∫ u in Ioo 0 r, (s - u) ^ (-α) * z u) - ∫ u in Ioo 0 r, (t - u) ^ (-α) * z u) +
          (∫ u in Ioo r s, (s - u) ^ (-α) * z u) - (∫ u in Ioo r t, (t - u) ^ (-α) * z u) by ring,
      ← integral_sub ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr0.le).mp hIs1)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr0.le).mp hIt1),
      sub_div, add_div, ← integral_div]
    congr 1
    · congr 1
      · exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by dsimp only [g]; ring
      · dsimp only [R₁, r]; ring
    · dsimp only [R₂, r]; ring
  have hF_lim : Tendsto (fun s ↦ ∫ u in Ioo 0 t, F s u) (𝓝[<] t)
      (𝓝 (-α * ∫ u in Ioo 0 t, (t - u) ^ (-α - 1) * z u)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ Cα * ((t - u) ^ (-α - 1) * |z u|)) ?_ ?_ hint_dom ?_
    · filter_upwards [hmem_lt] with s hs
      dsimp only [F]
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_right (by linarith [hs.2]))]
      have hc_s : ContinuousOn (fun u ↦ (s - u) ^ (-α)) (Ioo 0 (2 * s - t)) :=
        continuousOn_sub_rpow fun _ hu ↦ by linarith [hu.2, hs.2]
      exact (((hc_s.sub (continuousOn_sub_rpow fun _ hu ↦ by linarith [hu.2, hs.2])).div_const
        _).mul (hz_cont.mono fun _ hu ↦ hu.1.le)).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [hmem_lt] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have htu : 0 < t - u := sub_pos.mpr hu.2
      have hts : 0 < t - s := sub_pos.mpr hs.2
      dsimp only [F]
      by_cases hu_r : u ∈ Ioo 0 (2 * s - t)
      · rw [indicator_of_mem hu_r]
        have hm0 : 0 < (t - u) / 2 := half_pos htu
        have hmvt := abs_rpow_neg_sub_le hα0 hm0 (by linarith [hu_r.2]) (by linarith)
          (a := s - u) (b := t - u)
        have hst_abs : |s - t| = t - s := by rw [abs_sub_comm, abs_of_pos hts]
        have hrpow_half : ((t - u) / 2) ^ (-α - 1) = 2 ^ (α + 1) * (t - u) ^ (-α - 1) := by
          rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg hm0.le,
            Real.div_rpow htu.le zero_le_two, inv_div, div_eq_mul_inv, ← Real.rpow_neg htu.le]
        have hquot : |((s - u) ^ (-α) - (t - u) ^ (-α)) / (s - t)| ≤ Cα * (t - u) ^ (-α - 1) := by
          rw [abs_div, hst_abs, div_le_iff₀ hts]
          rw [show s - u - (t - u) = s - t by ring, hst_abs, hrpow_half] at hmvt
          simpa [Cα, mul_assoc] using hmvt
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right hquot (abs_nonneg _)).trans_eq (by ring)
      · rw [indicator_of_notMem hu_r, norm_zero]
        have hCα : 0 ≤ Cα := by dsimp only [Cα]; positivity
        exact mul_nonneg hCα (mul_nonneg (Real.rpow_nonneg htu.le _) (abs_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have htu : 0 < t - u := sub_pos.mpr hu.2
      have hder : HasDerivAt (fun s : ℝ ↦ (s - u) ^ (-α)) (-α * (t - u) ^ (-α - 1)) t :=
        (((hasDerivAt_id t).sub_const u).rpow_const (p := -α) (Or.inl htu.ne')).congr_deriv
          (by dsimp only [id_eq]; ring)
      have hsl := ((hasDerivAt_iff_tendsto_slope_left_right.mp hder).1).mul_const (z u)
      rw [mul_assoc] at hsl
      refine hsl.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (u + t) / 2 < t by linarith [hu.2])] with s hs
      have hu_mem : u ∈ Ioo 0 (2 * s - t) := ⟨hu.1, by linarith [hs.1]⟩
      simp [F, indicator_of_mem hu_mem, g, slope_def_field]
  have hrpow_zero := tendsto_sub_rpow_nhdsLT t hγ
  have h1a : 1 - α ≠ 0 := (sub_pos.mpr hα_lt).ne'
  have hR₁_lim : Tendsto R₁ (𝓝[<] t) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hrpow_zero.const_mul (K * 2 ^ (α + γ) / (1 - α)))
    filter_upwards [hmem_lt] with s hs
    let r : ℝ := 2 * s - t
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hrs : r < s := by dsimp only [r]; linarith
    have hint_le := abs_setIntegral_sub_rpow_mul_le hα_lt hrs.le
      (M := K * (2 * (t - s)) ^ (α + γ)) fun u hu ↦ by
        have htu : 0 < t - u := by linarith [hu.2, hs.2]
        have hu_mem : u ∈ Ioo (t - δ) (t + δ) :=
          ⟨by dsimp only [r] at hu; linarith [hu.1, hs.1], by linarith [hu.2, hs.2]⟩
        have h1 := hz_bnd u hu_mem
        rw [abs_sub_comm, abs_of_pos htu] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow htu.le (by dsimp only [r] at hu; linarith [hu.1]) (by positivity)) hK0)
    rw [Real.norm_eq_abs, show R₁ s = (s - t)⁻¹ * ∫ u in Ioo r s, (s - u) ^ (-α) * z u from rfl,
      abs_mul, abs_inv, abs_sub_comm, abs_of_pos hts]
    rw [show s - r = t - s by dsimp only [r]; ring, Real.mul_rpow zero_le_two hts.le] at hint_le
    have hr1 : (t - s) ^ (α + γ) * (t - s) ^ (1 - α) = (t - s) * (t - s) ^ γ := by
      rw [← Real.rpow_add hts, show α + γ + (1 - α) = 1 + γ by ring,
        Real.rpow_add hts, Real.rpow_one]
    calc (t - s)⁻¹ * |∫ u in Ioo r s, (s - u) ^ (-α) * z u|
        ≤ (t - s)⁻¹ * (K * (2 ^ (α + γ) * (t - s) ^ (α + γ)) * ((t - s) ^ (1 - α) / (1 - α))) :=
          mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hts).le
      _ = (K * 2 ^ (α + γ) / (1 - α)) * ((t - s)⁻¹ * ((t - s) ^ (α + γ) * (t - s) ^ (1 - α))) := by
          field_simp [hts.ne', h1a]
      _ = (K * 2 ^ (α + γ) / (1 - α)) * (t - s) ^ γ := by rw [hr1, inv_mul_cancel_left₀ hts.ne']
  have hR₂_lim : Tendsto R₂ (𝓝[<] t) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hrpow_zero.const_mul (K * 2 ^ (1 + γ) / (1 - α)))
    filter_upwards [hmem_lt] with s hs
    let r : ℝ := 2 * s - t
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hrt : r < t := by dsimp only [r]; linarith
    have hint_le := abs_setIntegral_sub_rpow_mul_le hα_lt hrt.le
      (M := K * (2 * (t - s)) ^ (α + γ)) fun u hu ↦ by
        have htu : 0 < t - u := sub_pos.mpr hu.2
        have h1 := hz_bnd u ⟨by dsimp only [r] at hu; linarith [hu.1, hs.1], by linarith [hu.2]⟩
        rw [abs_sub_comm, abs_of_pos htu] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow htu.le (by dsimp only [r] at hu; linarith [hu.1]) (by positivity)) hK0)
    rw [Real.norm_eq_abs, show R₂ s = (s - t)⁻¹ * ∫ u in Ioo r t, (t - u) ^ (-α) * z u from rfl,
      abs_mul, abs_inv, abs_sub_comm, abs_of_pos hts]
    rw [show t - r = 2 * (t - s) by dsimp only [r]; ring] at hint_le
    have hrp : (2 * (t - s)) ^ (α + γ) * (2 * (t - s)) ^ (1 - α) =
        2 ^ (1 + γ) * ((t - s) * (t - s) ^ γ) := by
      rw [← Real.rpow_add (mul_pos two_pos hts), show α + γ + (1 - α) = 1 + γ by ring,
        Real.mul_rpow zero_le_two hts.le, Real.rpow_add hts, Real.rpow_one]
    calc (t - s)⁻¹ * |∫ u in Ioo r t, (t - u) ^ (-α) * z u|
        ≤ (t - s)⁻¹ * ((K * (2 * (t - s)) ^ (α + γ)) * ((2 * (t - s)) ^ (1 - α) / (1 - α))) :=
          mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hts).le
      _ = (K / (1 - α)) * ((t - s)⁻¹ * ((2 * (t - s)) ^ (α + γ) * (2 * (t - s)) ^ (1 - α))) := by
          field_simp [hts.ne', h1a]
      _ = (K * 2 ^ (1 + γ) / (1 - α)) * (t - s) ^ γ := by rw [hrp]; field_simp [hts.ne', h1a]
  simpa using ((hF_lim.add hR₁_lim).sub hR₂_lim).congr' (EventuallyEq.symm hsplit)

private lemma hasDerivAt_rlIntegral_of_vanishing_holder {α t δ γ K : ℝ} {z : ℝ → ℝ}
    (hα0 : 0 < α) (hα_lt : α < 1) (hδ0 : 0 < δ) (hδt : δ ≤ t / 2) (hγ : 0 < γ) (hK0 : 0 ≤ K)
    (hz_cont : ContinuousOn z (Ici 0))
    (hz_bnd : ∀ u ∈ Ioo (t - δ) (t + δ), |z u| ≤ K * |u - t| ^ (α + γ)) :
    HasDerivAt (rlIntegral (1 - α) z)
      ((Real.Gamma (1 - α))⁻¹ * (-α * ∫ u in Ioo 0 t, (t - u) ^ (-α - 1) * z u)) t := by
  have ht0 : 0 < t := by linarith
  have hJ : HasDerivAt (fun s ↦ ∫ u in Ioo 0 s, (s - u) ^ (-α) * z u)
      (-α * ∫ u in Ioo 0 t, (t - u) ^ (-α - 1) * z u) t :=
    hasDerivAt_iff_tendsto_slope_left_right.mpr
      ⟨tendsto_slope_left_kernel_integral hα0 hα_lt hδ0 hδt hγ hK0 hz_cont hz_bnd,
       tendsto_slope_right_kernel_integral hα0 hα_lt hδ0 hδt hγ hK0 hz_cont hz_bnd⟩
  have hev : (fun s ↦ (Real.Gamma (1 - α))⁻¹ * ∫ u in Ioo 0 s, (s - u) ^ (-α) * z u) =ᶠ[𝓝 t]
      rlIntegral (1 - α) z := by
    filter_upwards [Ioi_mem_nhds ht0] with s _
    rw [rlIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    simp only [show 1 - α - 1 = -α by ring, smul_eq_mul, div_eq_inv_mul, mul_assoc]
    exact (integral_const_mul (Real.Gamma (1 - α))⁻¹ _).symm
  exact (hJ.const_mul (Real.Gamma (1 - α))⁻¹).congr_of_eventuallyEq hev.symm

/-- **Scalar Caputo square derivative bound** on $t > 0$ under local $\beta$-Hölder regularity
with $\beta > \alpha / 2$: if $y$ is continuous on $[0, \infty)$, has regularized Caputo derivative
$y'$ at $t > 0$, and satisfies $|y(u) - y(t)| \le L |u - t|^\beta$ near $t$ for some
$\beta > \alpha / 2$, then $y^2$ has a regularized Caputo derivative $q \le 2 y(t) y'$ at $t$. -/
theorem hasCaputoDerivAt_sq_le_of_holder {α t y' : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hy : ContinuousOn y (Ici 0)) (ht : 0 < t)
    (hd : HasCaputoDerivAt α y y' t)
    (hhold : ∃ β > α / 2, ∃ δ > 0, ∃ L ≥ 0,
      ∀ u ∈ Ioo (max 0 (t - δ)) (t + δ), |y u - y t| ≤ L * |u - t| ^ β) :
    ∃ q ≤ 2 * y t * y', HasCaputoDerivAt α (fun u ↦ y u ^ 2) q t := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · have hdy : HasDerivAt y y' t := (hasCaputoDerivAt_one_iff.mp hd).hasDerivAt (Ici_mem_nhds ht)
    have hdy2 : HasDerivAt (fun u ↦ y u ^ 2) (2 * y t * y') t :=
      ((hdy.mul hdy).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ sq (y u))).congr_deriv
        (by ring)
    exact ⟨2 * y t * y', le_rfl, hasCaputoDerivAt_one_iff.mpr hdy2.hasDerivWithinAt⟩
  · obtain ⟨β, hβ, δ₀, hδ₀, L, _, hL⟩ := hhold
    let δ : ℝ := min δ₀ (t / 2)
    have hδ0 : 0 < δ := lt_min hδ₀ (half_pos ht)
    have hδt : δ ≤ t / 2 := min_le_right _ _
    have hδ_le : δ ≤ δ₀ := min_le_left _ _
    let z : ℝ → ℝ := fun u ↦ (y u - y t) ^ 2
    have hz_cont : ContinuousOn z (Ici 0) := (hy.sub continuousOn_const).pow 2
    have hγ : 0 < 2 * β - α := by linarith
    have hz_bnd : ∀ u ∈ Ioo (t - δ) (t + δ), |z u| ≤ L ^ 2 * |u - t| ^ (α + (2 * β - α)) :=
      fun u hu ↦ by
        have hy_u := hL u ⟨max_lt (by linarith [hu.1]) (by linarith [hu.1]), by linarith [hu.2]⟩
        rw [abs_of_nonneg (sq_nonneg _), show z u = |y u - y t| ^ 2 from (sq_abs _).symm]
        calc |y u - y t| ^ 2
            ≤ (L * |u - t| ^ β) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy_u 2
          _ = L ^ 2 * |u - t| ^ (α + (2 * β - α)) := by
              rw [mul_pow, ← Real.rpow_natCast (|u - t| ^ β) 2, ← Real.rpow_mul (abs_nonneg _),
                show β * ((2 : ℕ) : ℝ) = α + (2 * β - α) by push_cast; ring]
    have hdQ := hasDerivAt_rlIntegral_of_vanishing_holder hα0 hα_lt hδ0 hδt hγ (sq_nonneg L)
      hz_cont hz_bnd
    have hd_lin : HasDerivAt (fun s ↦ 2 * y t * caputoPrimitive α y s) (2 * y t * y') t :=
      ((hasCaputoDerivAt_iff_hasDerivAt_of_pos ht).mp hd).const_mul (2 * y t)
    let c₀ : ℝ := (y 0 - y t) ^ 2 / Real.Gamma (2 - α)
    have hd_bnd : HasDerivAt (fun s : ℝ ↦ c₀ * s ^ (1 - α))
        (c₀ * ((1 - α) * t ^ (1 - α - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl ht.ne')).const_mul c₀
    have heq_nhds : caputoPrimitive α (fun u ↦ y u ^ 2) =ᶠ[𝓝 t]
        fun s ↦ 2 * y t * caputoPrimitive α y s + rlIntegral (1 - α) z s - c₀ * s ^ (1 - α) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hy_s : ContinuousOn y (Icc 0 s) := hy.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)
      have hc1 : ContinuousOn (fun u ↦ y u ^ 2 - y 0 ^ 2) (Icc 0 s) :=
        (hy_s.pow 2).sub continuousOn_const
      have hc2 : ContinuousOn (fun u ↦ 2 * y t * (y u - y 0)) (Icc 0 s) :=
        continuousOn_const.mul (hy_s.sub continuousOn_const)
      have hc_z : ContinuousOn z (Icc 0 s) := hz_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)
      have h1a : 0 < 1 - α := sub_pos.mpr hα_lt
      have hdiff : rlIntegral (1 - α) (fun u ↦ y u ^ 2 - y 0 ^ 2) s -
          2 * y t * rlIntegral (1 - α) (fun u ↦ y u - y 0) s =
          rlIntegral (1 - α) z s - c₀ * s ^ (1 - α) := by
        rw [← rlIntegral_const_mul, ← rlIntegral_sub_of_continuousOn h1a hc1 hc2,
          show (fun u ↦ (y u ^ 2 - y 0 ^ 2) - 2 * y t * (y u - y 0)) =
            (fun u ↦ z u - (y 0 - y t) ^ 2) by ext u; dsimp only [z]; ring,
          rlIntegral_sub_of_continuousOn h1a hc_z continuousOn_const,
          rlIntegral_const h1a hs.le, show 1 - α + 1 = 2 - α by ring]
        dsimp only [c₀]; ring
      rw [caputoPrimitive_of_ne_one hα_lt.ne, caputoPrimitive_of_ne_one hα_lt.ne]; linarith
    have hd_all := ((hd_lin.add hdQ).sub hd_bnd).congr_of_eventuallyEq heq_nhds
    have hq_nonpos : (Real.Gamma (1 - α))⁻¹ *
        (-α * ∫ u in Ioo 0 t, (t - u) ^ (-α - 1) * z u) ≤ 0 := by
      have hint_nn : 0 ≤ ∫ u in Ioo 0 t, (t - u) ^ (-α - 1) * z u :=
        setIntegral_nonneg measurableSet_Ioo fun u hu ↦
          mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos
        (inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hα_lt))).le
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0.le) hint_nn)
    have hb_nonneg : 0 ≤ c₀ * ((1 - α) * t ^ (1 - α - 1)) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
        (mul_nonneg (sub_pos.mpr hα_lt).le (Real.rpow_nonneg ht.le _))
    exact ⟨_, by linarith, (hasCaputoDerivAt_iff_hasDerivAt_of_pos ht).mpr hd_all⟩

/-- **Scalar Caputo square inequality** on $t > 0$ under local $\beta$-Hölder regularity with
$\beta > \alpha / 2$: ${}^C D_{0^+}^\alpha [y^2](t) \le 2 y(t)\, {}^C D_{0^+}^\alpha y(t)$. -/
theorem caputoDeriv_sq_le_of_holder {α t : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hy : ContinuousOn y (Ici 0)) (ht : 0 < t)
    (hd : CaputoDifferentiableAt α y t)
    (hhold : ∃ β > α / 2, ∃ δ > 0, ∃ L ≥ 0,
      ∀ u ∈ Ioo (max 0 (t - δ)) (t + δ), |y u - y t| ≤ L * |u - t| ^ β) :
    CaputoDifferentiableAt α (fun u ↦ y u ^ 2) t ∧
      caputoDeriv α (fun u ↦ y u ^ 2) t ≤ 2 * y t * caputoDeriv α y t := by
  obtain ⟨q, hq_le, hq⟩ := hasCaputoDerivAt_sq_le_of_holder hα0 hα1 hy ht hd.hasCaputoDerivAt hhold
  exact ⟨hq.caputoDifferentiableAt, (hq.caputoDeriv ht.le).trans_le hq_le⟩

/-- **Vector Caputo quadratic inequality** on $\mathbb{R}^d$ for $t > 0$ under local
$\beta$-Hölder regularity ($\beta > \alpha / 2$):
${}^C D_{0^+}^\alpha [x^{\mathrm{T}} x](t) \le 2 x^{\mathrm{T}}(t)\, {}^C D_{0^+}^\alpha x(t)$. -/
theorem caputoDeriv_dotProduct_self_le_of_holder {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : ContinuousOn x (Ici 0)) (ht : 0 < t)
    (hd : VecCaputoDifferentiableAt α x t)
    (hhold : ∃ β > α / 2, ∃ δ > 0, ∃ L ≥ 0,
      ∀ u ∈ Ioo (max 0 (t - δ)) (t + δ), l1Norm (x u - x t) ≤ L * |u - t| ^ β) :
    CaputoDifferentiableAt α (fun s ↦ dotProduct (x s) (x s)) t ∧
      caputoDeriv α (fun s ↦ dotProduct (x s) (x s)) t ≤
        2 * dotProduct (x t) (vecCaputoDeriv α x t) := by
  obtain ⟨β, hβ, δ, hδ, L, hL0, hL⟩ := hhold
  have hcoord : ∀ i : Fin d,
      CaputoDifferentiableAt α (fun s ↦ x s i ^ 2) t ∧
        caputoDeriv α (fun s ↦ x s i ^ 2) t ≤ 2 * x t i * vecCaputoDeriv α x t i := fun i ↦ by
    rw [vecCaputoDeriv_apply]; rw [vecCaputoDifferentiableAt_iff] at hd
    exact caputoDeriv_sq_le_of_holder hα0 hα1 ((continuous_apply i).comp_continuousOn hx) ht (hd i)
      ⟨β, hβ, δ, hδ, L, hL0, fun u hu ↦ (abs_apply_le_l1Norm (x u - x t) i).trans (hL u hu)⟩
  have hsum_deriv := hasCaputoDerivAt_sum (s := Finset.univ) (f := fun i s ↦ x s i ^ 2) hα1
    (fun i _ ↦ ((continuous_apply i).comp_continuousOn hx).pow 2)
    (fun i _ ↦ (hcoord i).1.hasCaputoDerivAt)
  rw [show (fun s ↦ dotProduct (x s) (x s)) = fun s ↦ ∑ i : Fin d, x s i ^ 2 by
    ext s; simp [dotProduct, sq]]
  refine ⟨hsum_deriv.caputoDifferentiableAt, ?_⟩
  rw [hsum_deriv.caputoDeriv ht.le]
  exact (Finset.sum_le_sum fun i _ ↦ (hcoord i).2).trans_eq
    (by simp [dotProduct, Finset.mul_sum, mul_assoc])

/-- `euclidNormSq` form of the vector Caputo quadratic inequality on $\mathbb{R}^d$ for $t > 0$
under local $\beta$-Hölder regularity ($\beta > \alpha / 2$). -/
theorem caputoDeriv_euclidNormSq_le_of_holder {d : ℕ} {α t : ℝ} {x : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : ContinuousOn x (Ici 0)) (ht : 0 < t)
    (hd : VecCaputoDifferentiableAt α x t)
    (hhold : ∃ β > α / 2, ∃ δ > 0, ∃ L ≥ 0,
      ∀ u ∈ Ioo (max 0 (t - δ)) (t + δ), l1Norm (x u - x t) ≤ L * |u - t| ^ β) :
    CaputoDifferentiableAt α (fun s ↦ euclidNormSq (x s)) t ∧
      caputoDeriv α (fun s ↦ euclidNormSq (x s)) t ≤
        2 * dotProduct (x t) (vecCaputoDeriv α x t) := by
  simp_rw [euclidNormSq_def]
  exact caputoDeriv_dotProduct_self_le_of_holder hα0 hα1 hx ht hd hhold

/-! ### 2. Unconditional Specializations to Volterra and Delay-System Trajectories -/

/-- **Unconditional Caputo quadratic inequality for fractional Volterra trajectories**: any
trajectory $x(u) = x(0) + I_{0^+}^\alpha g(u)$ ($u \ge 0$) with continuous $g : [0, \infty) \to
\mathbb{R}^d$ and $\alpha \in (0, 1]$ is automatically locally $\alpha$-Hölder ($\alpha > \alpha/2$)
and Caputo-differentiable on $(0, \infty)$, so ${}^C D_{0^+}^\alpha [x^{\mathrm{T}} x](t) \le
2 x^{\mathrm{T}}(t)\, {}^C D_{0^+}^\alpha x(t)$ holds at every $t > 0$. -/
theorem caputoDeriv_dotProduct_volterra_le {d : ℕ} {α t : ℝ} {x g : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hg : ContinuousOn g (Ici 0))
    (hvol : ∀ u ≥ 0, x u = x 0 + vecRlIntegral α g u) (ht : 0 < t) :
    CaputoDifferentiableAt α (fun s ↦ dotProduct (x s) (x s)) t ∧
      caputoDeriv α (fun s ↦ dotProduct (x s) (x s)) t ≤
        2 * dotProduct (x t) (vecCaputoDeriv α x t) := by
  have hx : ContinuousOn x (Ici 0) := fun s hs ↦ by
    have hs_pos : 0 ≤ s + 1 := by linarith [(show (0 : ℝ) ≤ s from hs)]
    have hg_s : ContinuousOn g (Icc 0 (s + 1)) := hg.mono Icc_subset_Ici_self
    have h_ic : ContinuousOn (fun u ↦ x 0 + vecRlIntegral α g u) (Icc 0 (s + 1)) :=
      continuousOn_const.add <| continuousOn_pi.mpr fun i ↦
        continuousOn_rlIntegral hα0 hs_pos ((continuous_apply i).comp_continuousOn hg_s)
    have hc := (h_ic.congr fun u hu ↦ hvol u hu.1) s ⟨hs, by linarith⟩
    rwa [show Icc (0 : ℝ) (s + 1) = Ici 0 ∩ Iic (s + 1) from rfl,
      continuousWithinAt_inter (Iic_mem_nhds (by linarith))] at hc
  have hd : VecCaputoDifferentiableAt α x t :=
    ((hasVecCaputoDerivAt_Ioi_iff_volterra hα0 hα1 hx hg).mpr hvol t ht).vecCaputoDifferentiableAt
  have hg_t : ContinuousOn g (Icc 0 (t + 1)) := hg.mono Icc_subset_Ici_self
  have hcoord_hold : ∀ i : Fin d, ∃ C ≥ 0, ∀ u ∈ Icc 0 (t + 1), ∀ v ∈ Icc 0 (t + 1),
      |x u i - x v i| ≤ C * |u - v| ^ α := fun i ↦ by
    obtain ⟨Ci, hCi0, hCi⟩ := abs_rlIntegral_sub_le hα0 hα1
      ((continuous_apply i).comp_continuousOn hg_t)
    refine ⟨Ci, hCi0, fun u hu v hv ↦ ?_⟩
    have hu_eq := congrFun (hvol u hu.1) i
    have hv_eq := congrFun (hvol v hv.1) i
    simp only [Pi.add_apply, vecRlIntegral_apply] at hu_eq hv_eq
    rw [hu_eq, hv_eq, add_sub_add_left_eq_sub]
    exact hCi u hu v hv
  choose C hC0 hC using hcoord_hold
  refine caputoDeriv_dotProduct_self_le_of_holder hα0 hα1 hx ht hd
    ⟨α, by linarith, 1, one_pos, ∑ i : Fin d, C i, Finset.sum_nonneg fun i _ ↦ hC0 i,
      fun u hu ↦ ?_⟩
  rw [l1Norm_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    hC i u ⟨(le_max_left 0 (t - 1)).trans hu.1.le, hu.2.le⟩ t ⟨ht.le, by linarith⟩

/-- **Unconditional Caputo quadratic inequality for `delaySystemSol` trajectories**: for the
canonical solution $x = \Phi(\cdot, \varphi)$ of ${}^C D_{0^+}^\alpha x(t) = A(t) x(t) +
B(t) x(t - q(t))$ ($t > 0$) with continuous coefficients, bounded continuous delay, and continuous
initial history, ${}^C D_{0^+}^\alpha [x^{\mathrm{T}} x](t) \le
2 x^{\mathrm{T}}(t)\,[A(t) x(t) + B(t) x(t - q(t))]$ holds at every $t > 0$. -/
theorem caputoDeriv_dotProduct_delaySystemSol_le {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) {t : ℝ} (ht : 0 < t) :
    CaputoDifferentiableAt α
      (fun s ↦ dotProduct (delaySystemSol α τ A B q φ s) (delaySystemSol α τ A B q φ s)) t ∧
    caputoDeriv α
      (fun s ↦ dotProduct (delaySystemSol α τ A B q φ s) (delaySystemSol α τ A B q φ s)) t ≤
      2 * dotProduct (delaySystemSol α τ A B q φ t)
        ((A t) *ᵥ delaySystemSol α τ A B q φ t +
          (B t) *ᵥ delaySystemSol α τ A B q φ (t - q t)) := by
  let x := delaySystemSol α τ A B q φ
  have hsol := isDelayFDESolution_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ
  rw [isDelayFDESolution_iff, isForcedDelayFDESolution_iff] at hsol
  obtain ⟨hx_cont, hx_init, hx_ode⟩ := hsol
  let g : ℝ → Fin d → ℝ := fun s ↦ (A s) *ᵥ (x s) + (B s) *ᵥ (x (s - q s))
  have hx0_cont : ContinuousOn x (Ici 0) := hx_cont.mono (Ici_subset_Ici.mpr (by linarith))
  have hx_del_cont : ContinuousOn (fun s ↦ x (s - q s)) (Ici 0) :=
    hx_cont.comp (continuousOn_id.sub hq) fun s hs ↦
      by change -τ ≤ s - q s; linarith [(hq_mem s hs).2, (show (0 : ℝ) ≤ s from hs)]
  have hmv : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ p.1 *ᵥ p.2) := by
    refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hg_cont : ContinuousOn g (Ici 0) :=
    (hmv.comp_continuousOn (hA.prodMk hx0_cont)).add (hmv.comp_continuousOn (hB.prodMk hx_del_cont))
  have hvol : ∀ u ≥ 0, x u = x 0 + vecRlIntegral α g u := fun u hu ↦ by
    dsimp only [x]; rw [hx_init 0 ⟨by linarith, le_rfl⟩]
    exact delaySystemSol_eq_volterra hα0 hα1 hτ hA hB hq hq_mem hφ hu
  have hmain := caputoDeriv_dotProduct_volterra_le hα0 hα1 hg_cont hvol ht
  have hderiv_eq : vecCaputoDeriv α x t = (A t) *ᵥ (x t) + (B t) *ᵥ (x (t - q t)) := by
    simpa [add_zero] using (hx_ode t ht).2
  rwa [hderiv_eq] at hmain

/-- `euclidNormSq` form of `caputoDeriv_dotProduct_delaySystemSol_le`. -/
theorem caputoDeriv_euclidNormSq_delaySystemSol_le {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) {t : ℝ} (ht : 0 < t) :
    CaputoDifferentiableAt α (fun s ↦ euclidNormSq (delaySystemSol α τ A B q φ s)) t ∧
    caputoDeriv α (fun s ↦ euclidNormSq (delaySystemSol α τ A B q φ s)) t ≤
      2 * dotProduct (delaySystemSol α τ A B q φ t)
        ((A t) *ᵥ delaySystemSol α τ A B q φ t +
          (B t) *ᵥ delaySystemSol α τ A B q φ (t - q t)) := by
  simp_rw [euclidNormSq_def]
  exact caputoDeriv_dotProduct_delaySystemSol_le hα0 hα1 hτ hA hB hq hq_mem hφ ht

/-! ### 3. Sharpness Counterexamples (`d = 1`, `α = 1 / 2`) -/

/-! #### 3a. Boundary Counterexample at `t = 0` -/

/-- One-dimensional trajectory $x(u) = \max(u, 0)^{1/4}$ illustrating failure of the Caputo
quadratic inequality at the boundary point $t = 0$ for $\alpha = 1 / 2$. -/
noncomputable def exCaputoZero (u : ℝ) : Fin 1 → ℝ := fun _ ↦ (max u 0) ^ ((1 : ℝ) / 4)

lemma exCaputoZero_def (u : ℝ) : exCaputoZero u = fun _ ↦ (max u 0) ^ ((1 : ℝ) / 4) := rfl

@[simp, grind =] theorem exCaputoZero_apply (u : ℝ) (i : Fin 1) :
    exCaputoZero u i = (max u 0) ^ ((1 : ℝ) / 4) := rfl

@[simp] theorem exCaputoZero_zero : exCaputoZero 0 = 0 := by ext i; simp

private lemma caputoPrimitive_exCaputoZero_coord {s : ℝ} (hs : 0 ≤ s) :
    caputoPrimitive (1 / 2) (fun u ↦ (max u 0) ^ ((1 : ℝ) / 4)) s =
      (Real.Gamma (5 / 4) / Real.Gamma (7 / 4)) * s ^ ((3 : ℝ) / 4) := by
  rcases eq_or_lt_of_le hs with rfl | hs0
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)]
  · rw [caputoPrimitive_of_ne_one (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      rlIntegral_congr (y := fun u ↦ u ^ ((1 : ℝ) / 4)) fun u hu ↦ by simp [max_eq_left hu.1.le],
      rlIntegral_rpow (by norm_num) (by norm_num) hs0]
    norm_num

private lemma Gamma_three_halves_div_two :
    Real.Gamma (3 / 2) / Real.Gamma 2 = Real.sqrt Real.pi / 2 := by
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG2, div_one, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- **Boundary sharpness counterexample at $t = 0$** (`d = 1`, `α = 1 / 2`): `exCaputoZero` is
continuous on $[0, \infty)$ and Caputo-differentiable at every $t > 0$, yet is not
Caputo-differentiable at $t = 0$, whereas $u \mapsto x(u)^{\mathrm{T}} x(u)$ is
Caputo-differentiable at $t = 0$ with
${}^C D_{0^+}^{1/2}[x^{\mathrm{T}} x](0) = \sqrt{\pi} / 2 > 2 x(0)^{\mathrm{T}} v = 0$ for every
vector $v \in \mathbb{R}^1$. -/
theorem not_ine_caputo_at_zero :
    ContinuousOn exCaputoZero (Ici 0) ∧
    (∀ t > 0, VecCaputoDifferentiableAt (1 / 2) exCaputoZero t) ∧
    ¬ VecCaputoDifferentiableAt (1 / 2) exCaputoZero 0 ∧
    CaputoDifferentiableAt (1 / 2)
      (fun u ↦ dotProduct (exCaputoZero u) (exCaputoZero u)) 0 ∧
    caputoDeriv (1 / 2)
      (fun u ↦ dotProduct (exCaputoZero u) (exCaputoZero u)) 0 = Real.sqrt Real.pi / 2 ∧
    (∀ (v : Fin 1 → ℝ),
      2 * dotProduct (exCaputoZero 0) v <
        caputoDeriv (1 / 2) (fun u ↦ dotProduct (exCaputoZero u) (exCaputoZero u)) 0) ∧
    ¬ (caputoDeriv (1 / 2) (fun u ↦ dotProduct (exCaputoZero u) (exCaputoZero u)) 0 ≤
      2 * dotProduct (exCaputoZero 0) (vecCaputoDeriv (1 / 2) exCaputoZero 0)) := by
  have hcont : ContinuousOn exCaputoZero (Ici 0) :=
    (continuous_pi fun _ ↦ (continuous_id.max continuous_const).rpow_const
      fun _ ↦ Or.inr (by norm_num)).continuousOn
  have hdiff_pos : ∀ t > 0, VecCaputoDifferentiableAt (1 / 2) exCaputoZero t := fun t ht ↦ by
    rw [vecCaputoDifferentiableAt_iff]; intro i
    rw [caputoDifferentiableAt_iff_differentiableAt_of_pos ht]
    have hd := (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4) (Or.inl ht.ne')).const_mul
      (Real.Gamma (5 / 4) / Real.Gamma (7 / 4))
    have hev : (fun s : ℝ ↦ (Real.Gamma (5 / 4) / Real.Gamma (7 / 4)) * s ^ ((3 : ℝ) / 4)) =ᶠ[𝓝 t]
        caputoPrimitive (1 / 2) (fun u ↦ exCaputoZero u i) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (caputoPrimitive_exCaputoZero_coord (le_of_lt hs)).symm
    exact (hd.congr_of_eventuallyEq hev.symm).differentiableAt
  have hnot_diff0 : ¬ VecCaputoDifferentiableAt (1 / 2) exCaputoZero 0 := fun h0 ↦ by
    rw [vecCaputoDifferentiableAt_iff] at h0
    have hd0 := (h0 0).hasCaputoDerivAt
    rw [hasCaputoDerivAt_iff, hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_singleton] at hd0
    let c : ℝ := Real.Gamma (5 / 4) / Real.Gamma (7 / 4)
    have hc_pos : 0 < c :=
      div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
    have hrpow0 : Tendsto (fun s : ℝ ↦ s ^ ((1 : ℝ) / 4)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_sub_rpow_nhdsGT 0 (γ := 1 / 4) (by norm_num)
    have hprod_zero : Tendsto
        (fun s : ℝ ↦ slope (caputoPrimitive (1 / 2) (fun u ↦ exCaputoZero u 0)) 0 s *
          s ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by simpa using hd0.mul hrpow0
    have hprod_c : Tendsto
        (fun s : ℝ ↦ slope (caputoPrimitive (1 / 2) (fun u ↦ exCaputoZero u 0)) 0 s *
          s ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 c) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 < s := hs
      simp only [slope_def_field, exCaputoZero_apply, caputoPrimitive_zero_right, sub_zero,
        caputoPrimitive_exCaputoZero_coord hs0.le]
      symm
      change c * s ^ ((3 : ℝ) / 4) / s * s ^ ((1 : ℝ) / 4) = c
      have hr1 : s ^ ((3 : ℝ) / 4) * s ^ ((1 : ℝ) / 4) = s := by
        rw [← Real.rpow_add hs0]; norm_num
      calc c * s ^ ((3 : ℝ) / 4) / s * s ^ ((1 : ℝ) / 4)
          = c * (s ^ ((3 : ℝ) / 4) * s ^ ((1 : ℝ) / 4)) / s := by ring
        _ = c := by rw [hr1, mul_div_cancel_right₀ c hs0.ne']
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    exact hc_pos.ne' (tendsto_nhds_unique hprod_c hprod_zero)
  have hsq_deriv : HasCaputoDerivAt (1 / 2)
      (fun u ↦ dotProduct (exCaputoZero u) (exCaputoZero u)) (Real.sqrt Real.pi / 2) 0 := by
    rw [hasCaputoDerivAt_iff]
    have hprim_sq : EqOn (caputoPrimitive (1 / 2)
        (fun u ↦ dotProduct (exCaputoZero u) (exCaputoZero u)))
        (fun s ↦ (Real.sqrt Real.pi / 2) * s) (Ici 0) := fun s hs ↦ by
      rcases eq_or_lt_of_le (show 0 ≤ s from hs) with rfl | hs0
      · simp
      · rw [caputoPrimitive_of_ne_one (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          rlIntegral_congr (y := fun u ↦ u ^ ((1 : ℝ) / 2)) fun u hu ↦ by
            simp only [dotProduct, Fin.sum_univ_one, exCaputoZero_apply, max_eq_left hu.1.le,
              max_self, Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0), mul_zero, sub_zero]
            rw [← sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.1.le]; norm_num,
          rlIntegral_rpow (by norm_num) (by norm_num) hs0,
          show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num,
          show (1 : ℝ) / 2 + 1 / 2 + 1 = 2 by norm_num,
          show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one, Gamma_three_halves_div_two]
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ (Real.sqrt Real.pi / 2) * s)
        (Real.sqrt Real.pi / 2) (Ici 0) 0 := by
      simpa using (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_mul (Real.sqrt Real.pi / 2)
    exact hlin.congr hprim_sq (hprim_sq (le_rfl : (0 : ℝ) ∈ Ici 0))
  have hsq_val := hsq_deriv.caputoDeriv le_rfl
  have hgt_all : ∀ (v : Fin 1 → ℝ),
      2 * dotProduct (exCaputoZero 0) v <
        caputoDeriv (1 / 2) (fun u ↦ dotProduct (exCaputoZero u) (exCaputoZero u)) 0 := fun v ↦ by
    rw [exCaputoZero_zero, zero_dotProduct, mul_zero, hsq_val]
    exact div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos
  exact ⟨hcont, hdiff_pos, hnot_diff0, hsq_deriv.caputoDifferentiableAt, hsq_val, hgt_all,
    not_le.mpr (hgt_all _)⟩

/-! #### 3b. Interior Oscillatory Counterexample at `t = 1` without Local Hölder Regularity -/

/-- Scalar oscillatory trajectory $u \mapsto (u - 1)^{1/4} \sin((u - 1)^{-3})$ ($u > 1$, $0$ for
$u \le 1$) used to witness sharpness of local $(\alpha / 2 + \varepsilon)$-Hölder regularity at
$t = 1$ for $\alpha = 1 / 2$. -/
noncomputable def exOsc (u : ℝ) : ℝ :=
  if u ≤ 1 then 0 else (u - 1) ^ ((1 : ℝ) / 4) * Real.sin ((u - 1) ^ (-(3 : ℝ)))

lemma exOsc_def (u : ℝ) :
    exOsc u = if u ≤ 1 then 0 else (u - 1) ^ ((1 : ℝ) / 4) * Real.sin ((u - 1) ^ (-(3 : ℝ))) := rfl

/-- Vector wrapper of `exOsc` in $\mathbb{R}^1$. -/
noncomputable def exCaputoOne (u : ℝ) : Fin 1 → ℝ := fun _ ↦ exOsc u

lemma exCaputoOne_def (u : ℝ) : exCaputoOne u = fun _ ↦ exOsc u := rfl

@[simp, grind =] theorem exCaputoOne_apply (u : ℝ) (i : Fin 1) : exCaputoOne u i = exOsc u := rfl

private lemma exOsc_of_le {u : ℝ} (hu : u ≤ 1) : exOsc u = 0 := by simp [exOsc_def, hu]

private lemma exOsc_of_gt {u : ℝ} (hu : 1 < u) :
    exOsc u = (u - 1) ^ ((1 : ℝ) / 4) * Real.sin ((u - 1) ^ (-(3 : ℝ))) := by
  simp [exOsc_def, not_le.mpr hu]

private noncomputable def oscModel (p ω φ₀ v : ℝ) : ℝ :=
  if 0 < v then v ^ p * Real.sin (ω * v ^ (-(3 : ℝ)) + φ₀) else 0

private lemma oscModel_of_pos {p ω φ₀ v : ℝ} (hv : 0 < v) :
    oscModel p ω φ₀ v = v ^ p * Real.sin (ω * v ^ (-(3 : ℝ)) + φ₀) := by simp [oscModel, hv]

private lemma oscModel_of_nonpos {p ω φ₀ v : ℝ} (hv : v ≤ 0) : oscModel p ω φ₀ v = 0 := by
  simp [oscModel, not_lt.mpr hv]

private lemma continuous_osc_model {p ω : ℝ} (hp : 0 < p) (φ₀ : ℝ) :
    Continuous (oscModel p ω φ₀) := by
  have hc_le : ContinuousOn (oscModel p ω φ₀) (Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun _ hv ↦ oscModel_of_nonpos hv
  have hc_gt : ContinuousOn (oscModel p ω φ₀) (Ioi 0) := by
    have hexpr : ContinuousOn (fun v : ℝ ↦ v ^ p * Real.sin (ω * v ^ (-(3 : ℝ)) + φ₀)) (Ioi 0) :=
      (ContinuousOn.rpow_const (continuousOn_id' (Ioi 0)) fun _ hv ↦ Or.inl hv.ne').mul
        (Real.continuous_sin.comp_continuousOn
          (((continuousOn_const (s := Ioi 0)).mul
            (ContinuousOn.rpow_const (continuousOn_id' (Ioi 0))
              fun _ hv ↦ Or.inl hv.ne')).add continuousOn_const))
    exact hexpr.congr fun _ hv ↦ oscModel_of_pos hv
  have hc_ge : ContinuousOn (oscModel p ω φ₀) (Ici 0) := fun v hv ↦ by
    rcases eq_or_lt_of_le (show 0 ≤ v from hv) with rfl | hv0
    · rw [ContinuousWithinAt, oscModel_of_nonpos le_rfl,
        show Ici (0 : ℝ) = {0} ∪ Ioi 0 from insert_Ioi.symm, nhdsWithin_union, tendsto_sup]
      refine ⟨by rw [nhdsWithin_singleton]; simpa [oscModel_of_nonpos le_rfl] using
          tendsto_pure_nhds (oscModel p ω φ₀) 0,
        squeeze_zero_norm' ?_ (by simpa using tendsto_sub_rpow_nhdsGT 0 hp)⟩
      filter_upwards [self_mem_nhdsWithin] with w (hw0 : 0 < w)
      rw [oscModel_of_pos hw0, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw0 _)]
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hw0 _).le (Real.abs_sin_le_one _)
    · exact (hc_gt v hv0).continuousAt (Ioi_mem_nhds hv0) |>.continuousWithinAt
  exact continuous_iff_continuousAt.mpr fun v ↦ by
    have hu := (hc_le.union_of_isClosed hc_ge isClosed_Iic isClosed_Ici) v
      (by simp [Iic_union_Ici])
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hu

private lemma continuous_exOsc : Continuous exOsc := by
  refine ((continuous_osc_model (p := 1 / 4) (ω := 1) (by norm_num) 0).comp
    (by fun_prop : Continuous fun u : ℝ ↦ u - 1)).congr fun u ↦ ?_
  dsimp only [Function.comp_def]
  rcases le_or_gt u 1 with hle | hgt
  · rw [exOsc_of_le hle, oscModel_of_nonpos (sub_nonpos.mpr hle)]
  · rw [exOsc_of_gt hgt, oscModel_of_pos (sub_pos.mpr hgt), one_mul, add_zero]

private lemma abs_osc_primitive_le {p ω : ℝ} (hp : 0 < p) (hω : 0 < ω) (φ₀ : ℝ)
    {v : ℝ} (hv : 0 ≤ v) :
    |∫ w in (0 : ℝ)..v, oscModel p ω φ₀ w| ≤ ω⁻¹ * v ^ (p + 4) := by
  have hh_cont : Continuous (oscModel p ω φ₀) := continuous_osc_model hp φ₀
  rcases eq_or_lt_of_le hv with rfl | hv0
  · simp [Real.zero_rpow (by linarith : p + 4 ≠ 0)]
  · have hibp : ∀ a ∈ Ioo 0 v, |∫ w in a..v, oscModel p ω φ₀ w| ≤ ω⁻¹ * v ^ (p + 4) := fun a ha ↦ by
      let u : ℝ → ℝ := fun w ↦ (3 * ω)⁻¹ * w ^ (p + 4)
      let u' : ℝ → ℝ := fun w ↦ ((p + 4) / (3 * ω)) * w ^ (p + 3)
      let g : ℝ → ℝ := fun w ↦ Real.cos (ω * w ^ (-(3 : ℝ)) + φ₀)
      let g' : ℝ → ℝ := fun w ↦ 3 * ω * w ^ (-(4 : ℝ)) * Real.sin (ω * w ^ (-(3 : ℝ)) + φ₀)
      have hu_der : ∀ w ∈ uIcc a v, HasDerivAt u (u' w) w := fun w hw ↦ by
        rw [uIcc_of_le ha.2.le] at hw
        exact ((Real.hasDerivAt_rpow_const (x := w) (p := p + 4)
          (Or.inl (ha.1.trans_le hw.1).ne')).const_mul (3 * ω)⁻¹).congr_deriv
          (by dsimp only [u']; rw [show p + 4 - 1 = p + 3 by ring]; ring)
      have hg_der : ∀ w ∈ uIcc a v, HasDerivAt g (g' w) w := fun w hw ↦ by
        rw [uIcc_of_le ha.2.le] at hw
        have hp3 := ((Real.hasDerivAt_rpow_const (x := w) (p := -3)
          (Or.inl (ha.1.trans_le hw.1).ne')).const_mul ω).add_const φ₀
        exact hp3.cos.congr_deriv (by dsimp only [g']; rw [show (-3 : ℝ) - 1 = -4 by ring]; ring)
      have hne : ∀ w ∈ Icc a v, w ≠ 0 := fun w hw ↦ (ha.1.trans_le hw.1).ne'
      have hu'_int : IntervalIntegrable u' volume a v :=
        (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id' (Icc a v))
          fun w hw ↦ Or.inl (hne w hw))).intervalIntegrable_of_Icc ha.2.le
      have hg'_int : IntervalIntegrable g' volume a v :=
        (((continuousOn_const (s := Icc a v)).mul
          (ContinuousOn.rpow_const (continuousOn_id' (Icc a v)) fun w hw ↦ Or.inl (hne w hw))).mul
          (Real.continuous_sin.comp_continuousOn
            (((continuousOn_const (s := Icc a v)).mul
              (ContinuousOn.rpow_const (continuousOn_id' (Icc a v))
                fun w hw ↦ Or.inl (hne w hw))).add continuousOn_const))).intervalIntegrable_of_Icc
          ha.2.le
      have heq_int : (∫ w in a..v, oscModel p ω φ₀ w) = ∫ w in a..v, u w * g' w := by
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le ha.2.le] at hw
        have hw0 : 0 < w := ha.1.trans_le hw.1
        rw [oscModel_of_pos hw0]; dsimp only [u, g']
        have hr : w ^ (p + 4) * w ^ (-(4 : ℝ)) = w ^ p := by
          rw [← Real.rpow_add hw0, show p + 4 + -(4 : ℝ) = p by ring]
        calc w ^ p * Real.sin (ω * w ^ (-(3 : ℝ)) + φ₀)
            = (3 * ω)⁻¹ * (3 * ω) * (w ^ (p + 4) * w ^ (-(4 : ℝ))) *
                Real.sin (ω * w ^ (-(3 : ℝ)) + φ₀) := by
              rw [hr, inv_mul_cancel₀ (by positivity), one_mul]
          _ = _ := by ring
      rw [heq_int, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_der hg_der hu'_int hg'_int]
      have hb1 : |u v * g v| ≤ (3 * ω)⁻¹ * v ^ (p + 4) := by
        dsimp only [u, g]
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 3 * ω),
          abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      have hb2 : |u a * g a| ≤ (3 * ω)⁻¹ * v ^ (p + 4) := by
        have ha0 : 0 < a := ha.1
        dsimp only [u, g]
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 3 * ω),
          abs_of_pos (Real.rpow_pos_of_pos ha0 _)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha0.le ha.2.le (by linarith))
            (by positivity))
      have hb3 : |∫ w in a..v, u' w * g w| ≤ (3 * ω)⁻¹ * v ^ (p + 4) := by
        have hle_int := intervalIntegral.norm_integral_le_of_norm_le
          (f := fun w ↦ u' w * g w) (g := u') ha.2.le
          (Eventually.of_forall fun w (hw : w ∈ Ioc a v) ↦ by
            have hw0 : 0 < w := ha.1.trans hw.1
            have hu'_pos : 0 < u' w := by dsimp only [u']; positivity
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu'_pos]
            exact mul_le_of_le_one_right hu'_pos.le (Real.abs_cos_le_one _)) hu'_int
        rw [Real.norm_eq_abs] at hle_int
        have hint_eval : (∫ w in a..v, u' w) = (3 * ω)⁻¹ * (v ^ (p + 4) - a ^ (p + 4)) := by
          dsimp only [u']
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
            show p + 3 + 1 = p + 4 by ring]
          have hp4 : p + 4 ≠ 0 := by linarith
          field_simp [hp4, hω.ne']
        exact hle_int.trans (hint_eval.le.trans
          (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg ha.1.le _)) (by positivity)))
      have htri1 := abs_sub (u v * g v - u a * g a) (∫ w in a..v, u' w * g w)
      have htri2 := abs_sub (u v * g v) (u a * g a)
      have hsum3 : (3 * ω)⁻¹ * v ^ (p + 4) + (3 * ω)⁻¹ * v ^ (p + 4) + (3 * ω)⁻¹ * v ^ (p + 4) =
          ω⁻¹ * v ^ (p + 4) := by field_simp [hω.ne']; ring
      linarith
    have hprim : Continuous (fun a : ℝ ↦ ∫ w in (0 : ℝ)..a, oscModel p ω φ₀ w) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hh_cont.intervalIntegrable a b) 0
    have ht0 : Tendsto
        (fun a : ℝ ↦ (∫ w in (0 : ℝ)..v, oscModel p ω φ₀ w) -
          ∫ w in (0 : ℝ)..a, oscModel p ω φ₀ w)
        (𝓝 0) (𝓝 (∫ w in (0 : ℝ)..v, oscModel p ω φ₀ w)) := by
      simpa using tendsto_const_nhds.sub (hprim.tendsto 0)
    have ht1 : Tendsto (fun a : ℝ ↦ ∫ w in a..v, oscModel p ω φ₀ w)
        (𝓝 0) (𝓝 (∫ w in (0 : ℝ)..v, oscModel p ω φ₀ w)) :=
      ht0.congr fun a ↦ (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable 0 a) (hh_cont.intervalIntegrable a v))).symm
    have hlim_a : Tendsto (fun a : ℝ ↦ |∫ w in a..v, oscModel p ω φ₀ w|) (𝓝[>] 0)
        (𝓝 |∫ w in (0 : ℝ)..v, oscModel p ω φ₀ w|) :=
      (continuous_abs.tendsto _).comp (ht1.mono_left nhdsWithin_le_nhds)
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    exact le_of_tendsto hlim_a (Filter.mem_of_superset (Ioo_mem_nhdsGT hv0) hibp)

private lemma tendsto_zero_abel_osc {p ω : ℝ} (hp : 0 < p) (hω : 0 < ω) (φ₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ v in Ioo 0 ε,
      (ε - v) ^ (-(1 / 2 : ℝ)) * (v ^ p * Real.sin (ω * v ^ (-(3 : ℝ)) + φ₀)))
      (𝓝[>] 0) (𝓝 0) := by
  have hh_cont : Continuous (oscModel p ω φ₀) := continuous_osc_model hp φ₀
  let F : ℝ → ℝ := fun v ↦ ∫ w in (0 : ℝ)..v, oscModel p ω φ₀ w
  have hF_der : ∀ v : ℝ, HasDerivAt F (oscModel p ω φ₀ v) v := fun v ↦
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 v)
      hh_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hh_cont.continuousAt
  have hmaj : Tendsto (fun ε : ℝ ↦ (2 * ω⁻¹ + 2) * ε ^ (p + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hrp : Tendsto (fun ε : ℝ ↦ ε ^ (p + 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sub_rpow_nhdsGT 0 (γ := p + 1) (by linarith)
    simpa using hrp.const_mul (2 * ω⁻¹ + 2)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε4_lt : ε ^ 4 < ε := by
    have h1 : ε ^ 3 < 1 := pow_lt_one₀ hε0.le (by linarith [hε.2]) (by norm_num)
    calc ε ^ 4 = ε ^ 3 * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right h1 hε0
      _ = ε := one_mul ε
  let b : ℝ := ε - ε ^ 4
  have hb0 : 0 < b := sub_pos.mpr hε4_lt
  have hbε : b < ε := sub_lt_self ε (pow_pos hε0 4)
  have hsub_b : ε - b = ε ^ 4 := by dsimp only [b]; ring
  have hcongr_h : (∫ v in Ioo 0 ε,
      (ε - v) ^ (-(1 / 2 : ℝ)) * (v ^ p * Real.sin (ω * v ^ (-(3 : ℝ)) + φ₀))) =
      ∫ v in Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v :=
    setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by rw [oscModel_of_pos hv.1]
  have hsplit : (∫ v in Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v) =
      (∫ v in (0 : ℝ)..b, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v) +
        ∫ v in Ioo b ε, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v := by
    rw [setIntegral_sub_rpow_split (α := 1 / 2) (by norm_num) hb0.le hbε.le hh_cont.continuousOn,
      intervalIntegral.integral_of_le hb0.le, integral_Ioc_eq_integral_Ioo]
  have hrpow_e4 : (ε ^ 4) ^ (-(1 / 2 : ℝ)) = ε ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_natCast ε 4, ← Real.rpow_mul hε0.le]; norm_num
  have hmain_bnd : |∫ v in (0 : ℝ)..b, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v| ≤
      2 * ω⁻¹ * ε ^ (p + 2) := by
    let k : ℝ → ℝ := fun v ↦ (ε - v) ^ (-(1 / 2 : ℝ))
    let k' : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * (ε - v) ^ (-(3 / 2 : ℝ))
    have hk_der : ∀ v ∈ uIcc 0 b, HasDerivAt k (k' v) v := fun v hv ↦ by
      rw [uIcc_of_le hb0.le] at hv
      have hεv : 0 < ε - v := by linarith [hv.2, hbε]
      exact (((hasDerivAt_id v).const_sub ε).rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl hεv.ne')).congr_deriv (by
          dsimp only [k', id_eq]; rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring]; ring)
    have hk'_int : IntervalIntegrable k' volume 0 b :=
      (continuousOn_const.mul (continuousOn_sub_rpow fun _ (hv : _ ∈ Icc 0 b) ↦
        by linarith [hv.2, hbε])).intervalIntegrable_of_Icc hb0.le
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hk_der
      (fun v _ ↦ hF_der v) hk'_int (hh_cont.intervalIntegrable 0 b)
    rw [show F 0 = 0 by simp [F], mul_zero, sub_zero] at hibp
    have hFb_le : |F b| ≤ ω⁻¹ * ε ^ (p + 4) :=
      (abs_osc_primitive_le hp hω φ₀ hb0.le).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb0.le hbε.le (by linarith))
          (inv_pos.mpr hω).le)
    have hkb : k b = ε ^ (-(2 : ℝ)) := by dsimp only [k]; rw [hsub_b, hrpow_e4]
    have hprod_p2 : ε ^ (-(2 : ℝ)) * (ω⁻¹ * ε ^ (p + 4)) = ω⁻¹ * ε ^ (p + 2) := by
      calc ε ^ (-(2 : ℝ)) * (ω⁻¹ * ε ^ (p + 4))
          = ω⁻¹ * (ε ^ (-(2 : ℝ)) * ε ^ (p + 4)) := by ring
        _ = ω⁻¹ * ε ^ (p + 2) := by
            rw [← Real.rpow_add hε0, show -(2 : ℝ) + (p + 4) = p + 2 by ring]
    have hterm1 : |k b * F b| ≤ ω⁻¹ * ε ^ (p + 2) := by
      rw [hkb, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε0 _)]
      exact (mul_le_mul_of_nonneg_left hFb_le (Real.rpow_pos_of_pos hε0 _).le).trans_eq hprod_p2
    have hterm2 : |∫ v in (0 : ℝ)..b, k' v * F v| ≤ ω⁻¹ * ε ^ (p + 2) := by
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun v ↦ k' v * F v) (g := fun v ↦ (ω⁻¹ * ε ^ (p + 4)) * k' v) hb0.le
        (Eventually.of_forall fun v (hv : v ∈ Ioc 0 b) ↦ by
          have hεv : 0 < ε - v := by linarith [hv.2, hbε]
          have hk'_pos : 0 < k' v := by dsimp only [k']; positivity
          have hFv : |F v| ≤ ω⁻¹ * ε ^ (p + 4) :=
            (abs_osc_primitive_le hp hω φ₀ hv.1.le).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hv.1.le (hv.2.trans hbε.le) (by linarith))
                (inv_pos.mpr hω).le)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hk'_pos]
          exact (mul_le_mul_of_nonneg_left hFv hk'_pos.le).trans_eq (by ring))
        (hk'_int.const_mul _)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hk_der hk'_int] at hle_int
      have hk0_nn : 0 ≤ k 0 := by dsimp only [k]; rw [sub_zero]; positivity
      refine hle_int.trans ?_
      calc ω⁻¹ * ε ^ (p + 4) * (k b - k 0)
          ≤ ω⁻¹ * ε ^ (p + 4) * k b :=
            mul_le_mul_of_nonneg_left (sub_le_self _ hk0_nn)
              (mul_nonneg (inv_pos.mpr hω).le (Real.rpow_nonneg hε0.le _))
        _ = ω⁻¹ * ε ^ (p + 2) := by rw [hkb, mul_comm, hprod_p2]
    change |∫ v in (0 : ℝ)..b, k v * oscModel p ω φ₀ v| ≤ _
    rw [hibp]
    exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have htail_bnd : |∫ v in Ioo b ε, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v| ≤
      2 * ε ^ (p + 2) := by
    have hle_tail := abs_setIntegral_sub_rpow_mul_le (α := 1 / 2) (z := oscModel p ω φ₀)
      (by norm_num) hbε.le (M := ε ^ p) fun v hv ↦ by
        have hv0 : 0 < v := hb0.trans hv.1
        rw [oscModel_of_pos hv0, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
        exact (mul_le_of_le_one_right (Real.rpow_pos_of_pos hv0 _).le
          (Real.abs_sin_le_one _)).trans (Real.rpow_le_rpow hv0.le hv.2.le hp.le)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsub_b] at hle_tail
    have he4_half : (ε ^ 4) ^ ((1 : ℝ) / 2) = ε ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast ε 4, ← Real.rpow_mul hε0.le]; norm_num
    rw [he4_half] at hle_tail
    refine hle_tail.trans_eq ?_
    calc ε ^ p * (ε ^ (2 : ℝ) / (1 / 2)) = 2 * (ε ^ p * ε ^ (2 : ℝ)) := by ring
      _ = 2 * ε ^ (p + 2) := by rw [← Real.rpow_add hε0]
  rw [Real.norm_eq_abs, hcongr_h, hsplit, abs_mul, abs_inv, abs_of_pos hε0]
  have hsum_le : |(∫ v in (0 : ℝ)..b, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v) +
      ∫ v in Ioo b ε, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v| ≤
      (2 * ω⁻¹ + 2) * ε ^ (p + 2) :=
    (abs_add_le _ _).trans ((add_le_add hmain_bnd htail_bnd).trans_eq (by ring))
  calc ε⁻¹ * |(∫ v in (0 : ℝ)..b, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v) +
        ∫ v in Ioo b ε, (ε - v) ^ (-(1 / 2 : ℝ)) * oscModel p ω φ₀ v|
      ≤ ε⁻¹ * ((2 * ω⁻¹ + 2) * ε ^ (p + 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hε0).le
    _ = (2 * ω⁻¹ + 2) * ε ^ (p + 1) := by
        rw [show p + 2 = 1 + (p + 1) by ring, Real.rpow_add hε0, Real.rpow_one]
        field_simp [hε0.ne']

private lemma caputoPrimitive_of_vanish_Iic_one {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∀ u ≤ 1, f u = 0) :
    (∀ s ≤ 1, caputoPrimitive (1 / 2) f s = 0) ∧
      ∀ s > 1, caputoPrimitive (1 / 2) f s =
        (Real.Gamma (1 / 2))⁻¹ * ∫ v in Ioo 0 (s - 1),
          ((s - 1 - v) ^ (-(1 / 2 : ℝ))) * f (v + 1) := by
  have hf0 : f 0 = 0 := hf 0 zero_le_one
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases le_or_gt s 0 with hs0 | _
    · rw [caputoPrimitive_of_ne_one (by norm_num), rlIntegral_of_nonpos hs0]
    · rw [caputoPrimitive_of_ne_one (by norm_num),
        rlIntegral_congr (y := 0) fun u hu ↦ by simp [hf u (hu.2.le.trans hs), hf0],
        rlIntegral_zero]
  · have hshift := MeasureTheory.riemannLiouvilleIntegral_comp_sub_right
      (1 / 2) 0 1 (fun v ↦ f (v + 1)) (s - 1)
    simp only [zero_add, sub_add_cancel] at hshift
    rw [caputoPrimitive_of_ne_one (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      rlIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    have hsplit_f := setIntegral_sub_rpow_split (α := 1 / 2) (by norm_num) zero_le_one hs.le
      hf_cont.continuousOn
    have hI_split : (∫ u in Ioo 0 s,
        ((s - u) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2)) • (f u - f 0)) =
        ∫ u in Ioo 1 s, ((s - u) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2)) • f u := by
      have hpull0 : (∫ u in Ioo 0 s,
          ((s - u) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2)) • (f u - f 0)) =
          (Real.Gamma (1 / 2))⁻¹ * ∫ u in Ioo 0 s, (s - u) ^ (-(1 / 2 : ℝ)) * f u := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [hf0, sub_zero, show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, smul_eq_mul]; ring
      have hpull1 : (∫ u in Ioo 1 s,
          ((s - u) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2)) • f u) =
          (Real.Gamma (1 / 2))⁻¹ * ∫ u in Ioo 1 s, (s - u) ^ (-(1 / 2 : ℝ)) * f u := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, smul_eq_mul]; ring
      have hz0 : (∫ u in Ioo 0 1, (s - u) ^ (-(1 / 2 : ℝ)) * f u) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioo (g := 0) fun u hu ↦ by simp [hf u hu.2.le]]
        simp
      rw [hpull0, hpull1, hsplit_f, hz0, zero_add]
    rw [hI_split, ← MeasureTheory.riemannLiouvilleIntegral_def, hshift,
      MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, smul_eq_mul]; ring

private lemma tendsto_sub_one_nhdsGT : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h1 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝 ((1 : ℝ) - 1)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ s - 1).tendsto 1).mono_left nhdsWithin_le_nhds
    rwa [sub_self] at h1
  · filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs

private lemma hasDerivAt_caputoPrimitive_exOsc_one :
    HasDerivAt (caputoPrimitive (1 / 2) exOsc) 0 1 := by
  obtain ⟨hle, hgt⟩ := caputoPrimitive_of_vanish_Iic_one continuous_exOsc fun _ ↦ exOsc_of_le
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
    rw [slope_def_field, hle s hs.le, hle 1 le_rfl, sub_self, zero_div]
  · have hosc := ((tendsto_zero_abel_osc (p := 1 / 4) (ω := 1) (by norm_num) (by norm_num) 0).comp
      tendsto_sub_one_nhdsGT).const_mul (Real.Gamma (1 / 2))⁻¹
    rw [mul_zero] at hosc
    refine hosc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    simp only [Function.comp_def, slope_def_field, hgt s hs, hle 1 le_rfl, sub_zero]
    have hcongr_int : (∫ v in Ioo 0 (s - 1),
        (s - 1 - v) ^ (-(1 / 2 : ℝ)) * (v ^ ((1 : ℝ) / 4) * Real.sin (1 * v ^ (-(3 : ℝ)) + 0))) =
        ∫ v in Ioo 0 (s - 1), (s - 1 - v) ^ (-(1 / 2 : ℝ)) * exOsc (v + 1) :=
      setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
        rw [exOsc_of_gt (by linarith [hv.1]), add_sub_cancel_right, one_mul, add_zero]
    rw [hcongr_int]; ring

private lemma caputoDifferentiableAt_exOsc_of_gt_one {t : ℝ} (ht : 1 < t) :
    CaputoDifferentiableAt (1 / 2) exOsc t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [caputoDifferentiableAt_iff_differentiableAt_of_pos ht0]
  let g₁ : ℝ → ℝ := fun w ↦ (1 / 4 : ℝ) * (w - 1) ^ (-(3 / 4 : ℝ)) *
      Real.sin ((w - 1) ^ (-(3 : ℝ))) -
    3 * (w - 1) ^ (-(15 / 4 : ℝ)) * Real.cos ((w - 1) ^ (-(3 : ℝ)))
  have hg₁_der : ∀ w > 1, HasDerivAt exOsc (g₁ w) w := fun w hw ↦ by
    have hw1 : 0 < w - 1 := sub_pos.mpr hw
    have hd1 := ((hasDerivAt_id w).sub_const 1).rpow_const (p := (1 : ℝ) / 4) (Or.inl hw1.ne')
    have hd2 := (((hasDerivAt_id w).sub_const 1).rpow_const (p := -(3 : ℝ)) (Or.inl hw1.ne')).sin
    have hev : (fun u : ℝ ↦ (u - 1) ^ ((1 : ℝ) / 4) * Real.sin ((u - 1) ^ (-(3 : ℝ)))) =ᶠ[𝓝 w]
        exOsc := by
      filter_upwards [Ioi_mem_nhds hw] with u hu; exact (exOsc_of_gt hu).symm
    refine ((hd1.mul hd2).congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hr : (w - 1) ^ ((1 : ℝ) / 4) * (w - 1) ^ (-(4 : ℝ)) = (w - 1) ^ (-(15 / 4 : ℝ)) := by
      rw [← Real.rpow_add hw1]; norm_num
    dsimp only [g₁, id_eq]
    rw [show (1 : ℝ) / 4 - 1 = -(3 / 4 : ℝ) by norm_num,
      show -(3 : ℝ) - 1 = -(4 : ℝ) by norm_num, ← hr]
    ring
  let g₂ : ℝ → ℝ := fun w ↦
    (1 / 4 : ℝ) * (1 * (-(3 / 4 : ℝ) * (w - 1) ^ (-(3 / 4 : ℝ) - 1))) *
      Real.sin ((w - 1) ^ (-(3 : ℝ))) +
    (1 / 4 : ℝ) * (w - 1) ^ (-(3 / 4 : ℝ)) *
      (Real.cos ((w - 1) ^ (-(3 : ℝ))) * (1 * (-(3 : ℝ) * (w - 1) ^ (-(3 : ℝ) - 1)))) -
    (3 * (1 * (-(15 / 4 : ℝ) * (w - 1) ^ (-(15 / 4 : ℝ) - 1))) *
      Real.cos ((w - 1) ^ (-(3 : ℝ))) +
    3 * (w - 1) ^ (-(15 / 4 : ℝ)) *
      (-Real.sin ((w - 1) ^ (-(3 : ℝ))) * (1 * (-(3 : ℝ) * (w - 1) ^ (-(3 : ℝ) - 1)))))
  have hg₂_der : ∀ w > 1, HasDerivAt g₁ (g₂ w) w := fun w hw ↦ by
    have hw1 : 0 < w - 1 := sub_pos.mpr hw
    have h_arg := ((hasDerivAt_id w).sub_const 1).rpow_const (p := -(3 : ℝ)) (Or.inl hw1.ne')
    have h_p1 := (((hasDerivAt_id w).sub_const 1).rpow_const
      (p := -(3 / 4 : ℝ)) (Or.inl hw1.ne')).const_mul (1 / 4 : ℝ)
    have h_p2 := (((hasDerivAt_id w).sub_const 1).rpow_const
      (p := -(15 / 4 : ℝ)) (Or.inl hw1.ne')).const_mul (3 : ℝ)
    exact ((h_p1.mul h_arg.sin).sub (h_p2.mul h_arg.cos)).congr_deriv
      (by dsimp only [g₂, id_eq]; ring)
  let δ : ℝ := (t - 1) / 2
  have hδ0 : 0 < δ := half_pos (sub_pos.mpr ht)
  have hδt : δ ≤ t / 2 := by dsimp only [δ]; linarith
  have hsub_gt1 : ∀ w ∈ Icc (t - δ) (t + δ), 1 < w := fun w hw ↦ by
    dsimp only [δ] at hw; linarith [hw.1]
  have hg₂_cont : ContinuousOn g₂ (Icc (t - δ) (t + δ)) := by
    let S := Icc (t - δ) (t + δ)
    have hrp : ∀ p : ℝ, ContinuousOn (fun w : ℝ ↦ (w - 1) ^ p) S := fun p ↦
      ContinuousOn.rpow_const ((continuousOn_id' S).sub continuousOn_const)
        fun w hw ↦ Or.inl (sub_pos.mpr (hsub_gt1 w hw)).ne'
    have hsin := Real.continuous_sin.comp_continuousOn (hrp (-3))
    have hcos := Real.continuous_cos.comp_continuousOn (hrp (-3))
    exact (((continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_const.mul (hrp _)))).mul hsin).add
      ((continuousOn_const.mul (hrp _)).mul
        (hcos.mul (continuousOn_const.mul (continuousOn_const.mul (hrp _)))))).sub
      (((continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_const.mul (hrp _)))).mul hcos).add
      ((continuousOn_const.mul (hrp _)).mul
        (hsin.neg.mul (continuousOn_const.mul (continuousOn_const.mul (hrp _))))))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂_cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ⟨by linarith, by linarith⟩)
  let rem : ℝ → ℝ := fun u ↦ exOsc u - exOsc t - g₁ t * (u - t)
  have hrem_cont : ContinuousOn rem (Ici 0) :=
    ((continuous_exOsc.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hrem_bnd : ∀ u ∈ Ioo (t - δ) (t + δ),
      |rem u| ≤ M * |u - t| ^ ((1 : ℝ) / 2 + 3 / 2) := fun u hu ↦ by
    have ht_Icc : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    have hg₁_lip : ∀ w ∈ Icc (t - δ) (t + δ), ‖g₁ w - g₁ t‖ ≤ M * ‖w - t‖ := fun w hw ↦
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hg₂_der x (hsub_gt1 x hx)).hasDerivWithinAt) hM (convex_Icc _ _) ht_Icc hw
    have huIcc_sub : uIcc t u ⊆ Icc (t - δ) (t + δ) :=
      uIcc_subset_Icc ht_Icc (Ioo_subset_Icc_self hu)
    have hrem_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := rem) (f' := fun w ↦ g₁ w - g₁ t) (s := uIcc t u) (C := M * |u - t|)
      (fun w hw ↦ (((hg₁_der w (hsub_gt1 w (huIcc_sub hw))).sub_const (exOsc t)).sub
        (((hasDerivAt_id w).sub_const t).const_mul (g₁ t))).congr_deriv (by ring)
        |>.hasDerivWithinAt)
      (fun w hw ↦ (hg₁_lip w (huIcc_sub hw)).trans <| mul_le_mul_of_nonneg_left (by
        rw [Real.norm_eq_abs]
        rcases le_total t u with htu | hut
        · rw [uIcc_of_le htu] at hw
          rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr htu)]
          linarith [hw.2]
        · rw [uIcc_of_ge hut] at hw
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hw.2),
            abs_sub_comm u t, abs_of_nonneg (sub_nonneg.mpr hut)]
          linarith [hw.1]) hM0)
      (convex_uIcc t u) left_mem_uIcc right_mem_uIcc
    rw [show rem t = 0 by simp [rem], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hrem_mvt
    exact hrem_mvt.trans_eq (by rw [mul_assoc, ← sq, ← Real.rpow_natCast |u - t| 2]; norm_num)
  have hd_rem := hasDerivAt_rlIntegral_of_vanishing_holder
    (α := 1 / 2) (γ := 3 / 2) (by norm_num) (by norm_num) hδ0 hδt (by norm_num) hM0
    hrem_cont hrem_bnd
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hd_rem
  let c₀ : ℝ := exOsc t - g₁ t * t
  have hd_c0 : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ ((1 : ℝ) / 2) / Real.Gamma (3 / 2) * c₀) t :=
    (((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl ht0.ne')).div_const _).mul_const
      c₀).differentiableAt
  have hd_c1 : DifferentiableAt ℝ
      (fun s : ℝ ↦ g₁ t * (Real.Gamma 2 / Real.Gamma (5 / 2) * s ^ ((3 : ℝ) / 2))) t :=
    (((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl ht0.ne')).const_mul _).const_mul
      _).differentiableAt
  refine ((hd_c0.add hd_c1).add hd_rem.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht0] with s (hs0 : 0 < s)
  simp only [Pi.add_apply]
  rw [caputoPrimitive_of_ne_one (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hf_eq : (fun u : ℝ ↦ exOsc u - exOsc 0) = fun u ↦ (c₀ + g₁ t * u) + rem u := by
    ext u; simp only [exOsc_of_le zero_le_one, sub_zero, c₀, rem]; ring
  have hc_aff : ContinuousOn (fun u : ℝ ↦ c₀ + g₁ t * u) (Icc 0 s) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_id' (Icc 0 s)))
  rw [hf_eq, rlIntegral_add_of_continuousOn (by norm_num) hc_aff
      (hrem_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)),
    rlIntegral_add_of_continuousOn (x := fun _ ↦ c₀) (y := fun u ↦ g₁ t * u) (by norm_num)
      continuousOn_const (continuousOn_const.mul (continuousOn_id' (Icc 0 s))),
    rlIntegral_const (by norm_num) hs0.le c₀, show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num,
    rlIntegral_const_mul,
    rlIntegral_congr (y := fun u ↦ u ^ (1 : ℝ)) fun u _ ↦ (Real.rpow_one u).symm,
    rlIntegral_rpow (by norm_num) (by norm_num) hs0]
  norm_num

/-- **Interior sharpness counterexample at $t = 1$ without local Hölder regularity**
(`d = 1`, `α = 1 / 2`): `exCaputoOne` is continuous on $[0, \infty)$ and Caputo-differentiable at
every $t > 0$ with ${}^C D_{0^+}^{1/2} x(1) = 0$, yet $u \mapsto x(u)^{\mathrm{T}} x(u)$ fails
two-sided Caputo differentiability at $t = 1$: its left-hand Caputo derivative on $(-\infty, 1]$ is
$0$, while its right-hand Caputo derivative on $[1, \infty)$ is
$\sqrt{\pi} / 4 > 2 x(1)^{\mathrm{T}}\, {}^C D_{0^+}^{1/2} x(1) = 0$. -/
theorem not_ine_caputo_at_one_without_holder :
    ContinuousOn exCaputoOne (Ici 0) ∧
    (∀ t > 0, VecCaputoDifferentiableAt (1 / 2) exCaputoOne t) ∧
    vecCaputoDeriv (1 / 2) exCaputoOne 1 = 0 ∧
    ¬ CaputoDifferentiableAt (1 / 2)
      (fun u ↦ dotProduct (exCaputoOne u) (exCaputoOne u)) 1 ∧
    HasCaputoDerivWithinAt (1 / 2)
      (fun u ↦ dotProduct (exCaputoOne u) (exCaputoOne u)) (Real.sqrt Real.pi / 4) (Ici 1) 1 ∧
    HasCaputoDerivWithinAt (1 / 2)
      (fun u ↦ dotProduct (exCaputoOne u) (exCaputoOne u)) 0 (Iic 1) 1 ∧
    2 * dotProduct (exCaputoOne 1) (vecCaputoDeriv (1 / 2) exCaputoOne 1) <
      Real.sqrt Real.pi / 4 := by
  have hcont : ContinuousOn exCaputoOne (Ici 0) :=
    (continuous_pi fun _ ↦ continuous_exOsc).continuousOn
  have hd_one : HasCaputoDerivAt (1 / 2) exOsc 0 1 :=
    (hasCaputoDerivAt_iff_hasDerivAt_of_pos one_pos).mpr hasDerivAt_caputoPrimitive_exOsc_one
  have hdiff_all : ∀ t > 0, VecCaputoDifferentiableAt (1 / 2) exCaputoOne t := fun t ht ↦ by
    rw [vecCaputoDifferentiableAt_iff]; intro _; simp only [exCaputoOne_apply]
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · rw [caputoDifferentiableAt_iff_differentiableAt_of_pos ht]
      obtain ⟨hle, _⟩ := caputoPrimitive_of_vanish_Iic_one continuous_exOsc fun _ ↦ exOsc_of_le
      have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] caputoPrimitive (1 / 2) exOsc := by
        filter_upwards [Iic_mem_nhds hlt] with s hs; exact (hle s hs).symm
      exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev.symm).differentiableAt
    · exact hd_one.caputoDifferentiableAt
    · exact caputoDifferentiableAt_exOsc_of_gt_one hgt
  have hderiv_one : vecCaputoDeriv (1 / 2) exCaputoOne 1 = 0 := by
    ext i; rw [vecCaputoDeriv_apply]; simpa using hd_one.caputoDeriv zero_le_one
  let W : ℝ → ℝ := fun u ↦ dotProduct (exCaputoOne u) (exCaputoOne u)
  have hW_eq : ∀ u, W u = exOsc u ^ 2 := fun u ↦ by simp [W, dotProduct, sq]
  have hW_cont : Continuous W := by rw [funext hW_eq]; exact continuous_exOsc.pow 2
  obtain ⟨hW_le, hW_gt⟩ := caputoPrimitive_of_vanish_Iic_one hW_cont fun u hu ↦ by
    rw [hW_eq, exOsc_of_le hu, sq, zero_mul]
  have hW_left : HasCaputoDerivWithinAt (1 / 2) W 0 (Iic 1) 1 := by
    rw [hasCaputoDerivWithinAt_iff]
    exact (hasDerivWithinAt_const 1 (Iic 1) (0 : ℝ)).congr hW_le (hW_le 1 le_rfl)
  have hW_right : HasCaputoDerivWithinAt (1 / 2) W (Real.sqrt Real.pi / 4) (Ici 1) 1 := by
    rw [hasCaputoDerivWithinAt_iff, hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_singleton]
    have hosc := ((tendsto_zero_abel_osc (p := 1 / 2) (ω := 2) (by norm_num) (by norm_num)
      (Real.pi / 2)).comp tendsto_sub_one_nhdsGT).const_mul (-(1 / 2 : ℝ) * (Real.Gamma (1 / 2))⁻¹)
    rw [mul_zero] at hosc
    have hlim : Tendsto (fun s : ℝ ↦ (Real.sqrt Real.pi / 4) +
        (-(1 / 2 : ℝ) * (Real.Gamma (1 / 2))⁻¹) *
          ((s - 1)⁻¹ * ∫ v in Ioo 0 (s - 1),
            (s - 1 - v) ^ (-(1 / 2 : ℝ)) *
              (v ^ ((1 : ℝ) / 2) * Real.sin (2 * v ^ (-(3 : ℝ)) + Real.pi / 2))))
        (𝓝[>] 1) (𝓝 (Real.sqrt Real.pi / 4)) := by
      simpa using tendsto_const_nhds.add hosc
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs1 : 1 < s)
    simp only [slope_def_field, hW_le 1 le_rfl, sub_zero, hW_gt s hs1]
    set ε : ℝ := s - 1
    have hε : 0 < ε := sub_pos.mpr hs1
    have hW_shift : ∀ v ∈ Ioo 0 ε, W (v + 1) =
        (1 / 2 : ℝ) * v ^ ((1 : ℝ) / 2) -
          (1 / 2 : ℝ) * (v ^ ((1 : ℝ) / 2) * Real.sin (2 * v ^ (-(3 : ℝ)) + Real.pi / 2)) :=
      fun v hv ↦ by
        rw [hW_eq, exOsc_of_gt (by linarith [hv.1]), add_sub_cancel_right, mul_pow,
          ← Real.rpow_natCast (v ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hv.1.le,
          show (1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num,
          Real.sin_add_pi_div_two, Real.cos_two_mul', Real.cos_sq']
        ring
    have hI1 : IntegrableOn
        (fun v : ℝ ↦ (ε - v) ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) * v ^ ((1 : ℝ) / 2))) (Ioo 0 ε) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).mp <|
        intervalIntegrable_sub_rpow_mul (α := 1 / 2) (by norm_num) hε.le
          (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id' (Icc 0 ε))
            fun _ _ ↦ Or.inr (by norm_num)))
    have hI2 : IntegrableOn
        (fun v : ℝ ↦ (ε - v) ^ (-(1 / 2 : ℝ)) *
          ((1 / 2 : ℝ) * (v ^ ((1 : ℝ) / 2) * Real.sin (2 * v ^ (-(3 : ℝ)) + Real.pi / 2))))
        (Ioo 0 ε) := by
      have hc := continuous_osc_model (p := 1 / 2) (ω := 2) (by norm_num) (Real.pi / 2)
      have hII := intervalIntegrable_sub_rpow_mul (α := 1 / 2) (by norm_num) hε.le
        (z := fun v ↦ (1 / 2 : ℝ) * oscModel (1 / 2) 2 (Real.pi / 2) v)
        (continuousOn_const.mul hc.continuousOn)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).mp hII).congr_fun
        (fun v hv ↦ by dsimp only; rw [oscModel_of_pos hv.1]) measurableSet_Ioo
    have hsub_eq : ∀ v ∈ Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) * W (v + 1) =
        (ε - v) ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) * v ^ ((1 : ℝ) / 2)) -
          (ε - v) ^ (-(1 / 2 : ℝ)) *
            ((1 / 2 : ℝ) * (v ^ ((1 : ℝ) / 2) * Real.sin (2 * v ^ (-(3 : ℝ)) + Real.pi / 2))) :=
      fun v hv ↦ by rw [hW_shift v hv]; ring
    have hint_diff : (∫ v in Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) * W (v + 1)) =
        (∫ v in Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) * v ^ ((1 : ℝ) / 2))) -
          ∫ v in Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) *
            ((1 / 2 : ℝ) * (v ^ ((1 : ℝ) / 2) * Real.sin (2 * v ^ (-(3 : ℝ)) + Real.pi / 2))) :=
      (setIntegral_congr_fun measurableSet_Ioo hsub_eq).trans (integral_sub hI1 hI2)
    have heval1 : (Real.Gamma (1 / 2))⁻¹ *
        (∫ v in Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) * v ^ ((1 : ℝ) / 2))) =
        (Real.sqrt Real.pi / 4) * ε := by
      have hrl := rlIntegral_rpow (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) hε
      rw [rlIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
        show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num,
        show (1 : ℝ) / 2 + 1 / 2 + 1 = 2 by norm_num,
        show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one,
        Gamma_three_halves_div_two] at hrl
      have hpull : (Real.Gamma (1 / 2))⁻¹ *
          (∫ v in Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ) * v ^ ((1 : ℝ) / 2))) =
          (1 / 2 : ℝ) * ∫ v in Ioo 0 ε,
            ((ε - v) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2)) • v ^ ((1 : ℝ) / 2) := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
        rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, smul_eq_mul]; ring
      rw [hpull, hrl]; ring
    have heval2 : (∫ v in Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) *
        ((1 / 2 : ℝ) * (v ^ ((1 : ℝ) / 2) * Real.sin (2 * v ^ (-(3 : ℝ)) + Real.pi / 2)))) =
        (1 / 2 : ℝ) * ∫ v in Ioo 0 ε, (ε - v) ^ (-(1 / 2 : ℝ)) *
          (v ^ ((1 : ℝ) / 2) * Real.sin (2 * v ^ (-(3 : ℝ)) + Real.pi / 2)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by ring
    rw [hint_diff, mul_sub, heval1, heval2]
    field_simp [hε.ne']; ring
  have hW_not_diff : ¬ CaputoDifferentiableAt (1 / 2) W 1 := fun hdW ↦ by
    have hd1 := ((caputoDifferentiableAt_iff_differentiableAt_of_pos one_pos).mp hdW).hasDerivAt
    have hl1 := hd1.hasDerivWithinAt (s := Iic 1)
    have hr1 := hd1.hasDerivWithinAt (s := Ici 1)
    have hl0 : deriv (caputoPrimitive (1 / 2) W) 1 = 0 :=
      (hl1.derivWithin (uniqueDiffOn_Iic 1 1 le_rfl)).symm.trans
        ((hasCaputoDerivWithinAt_iff.mp hW_left).derivWithin (uniqueDiffOn_Iic 1 1 le_rfl))
    have hr0 : deriv (caputoPrimitive (1 / 2) W) 1 = Real.sqrt Real.pi / 4 :=
      (hr1.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl)).symm.trans
        ((hasCaputoDerivWithinAt_iff.mp hW_right).derivWithin (uniqueDiffOn_Ici 1 1 le_rfl))
    have hpos : 0 < Real.sqrt Real.pi / 4 :=
      div_pos (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num)
    linarith
  refine ⟨hcont, hdiff_all, hderiv_one, hW_not_diff, hW_right, hW_left, ?_⟩
  rw [hderiv_one, dotProduct_zero, mul_zero]
  exact div_pos (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num)

end Papers.arxiv_2410_09370
