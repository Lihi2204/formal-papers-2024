module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3HeatDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.Compact

/-!
# Section 3: Parabolic Comparison Principles and Interior Semiconcavity Bounds
Self-contained PDE tools: `robin_comparison_nonneg`, `heat_dirichlet_corner_nonneg`, and
`viscousBurgers_semiconcave_interior`. -/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

/-! ### 1. Calculus helpers and Phragmén–Lindelöf comparison (`robin_comparison_nonneg`) -/

private lemma hasDerivAt_second_nonneg_of_isMinOn {f g : ℝ → ℝ} {a b x₀ g'' : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hmin : IsMinOn f (Icc a b) x₀)
    (hfg : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (hg : HasDerivAt g g'' x₀) :
    g x₀ = 0 ∧ 0 ≤ g'' := by
  have hg0 : g x₀ = 0 := (hmin.isLocalMin (mem_nhds_iff.mpr
    ⟨Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, hx₀⟩)).hasDerivAt_eq_zero (hfg x₀ hx₀)
  refine ⟨hg0, ?_⟩; by_contra hneg; push Not at hneg
  obtain ⟨δ, _, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((((hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono (s := Ioi x₀) x₀ fun _ hz ↦ hz.ne')).eventually (gt_mem_nhds hneg)).and
      (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx₀.2)))
  let z := min (x₀ + δ / 2) ((x₀ + b) / 2)
  have hlt : x₀ < z := lt_min (by linarith) (by linarith [hx₀.2])
  have hsub : Icc x₀ z ⊆ Ioo a b := fun y hy ↦ ⟨hx₀.1.trans_le hy.1,
    hy.2.trans_lt (by linarith [min_le_right (x₀ + δ / 2) ((x₀ + b) / 2), hx₀.2])⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hlt
    (fun y hy ↦ (hfg y (hsub hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hfg y (hsub (Ioo_subset_Icc_self hy)))
  have hc_sl : slope g x₀ c < 0 := (hδ ⟨(by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    linarith [min_le_left (x₀ + δ / 2) ((x₀ + b) / 2), hc.2]), hc.1⟩).1
  rw [slope_def_field, hg0, sub_zero] at hc_sl
  have hgc : g c < 0 :=
    (div_neg_iff.mp hc_sl).elim (fun h ↦ absurd (sub_pos.mpr hc.1) h.2.not_gt) (·.1)
  linarith [div_nonneg (sub_nonneg.mpr (hmin (Ioo_subset_Icc_self
    (hsub (right_mem_Icc.mpr hlt.le))))) (sub_nonneg.mpr hlt.le)]

private lemma hasDerivAt_nonpos_of_isMinOn_Icc_right {g : ℝ → ℝ} {t₁ t₀ t₂ g' : ℝ}
    (ht1 : t₁ < t₀) (ht2 : t₀ ≤ t₂) (hmin : IsMinOn g (Icc t₁ t₂) t₀) (hg : HasDerivAt g g' t₀) :
    g' ≤ 0 := by
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left
    (nhdsWithin_mono (s := Iio t₀) t₀ fun _ hz ↦ hz.ne)) ?_
  filter_upwards [mem_nhdsWithin.mpr ⟨Ioi t₁, isOpen_Ioi, ht1, fun _ h ↦ h⟩] with s hs
  rw [slope_def_field]; exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin ⟨hs.1.le, hs.2.le.trans ht2⟩)) (sub_nonpos.mpr hs.2.le)

private lemma hasDerivWithinAt_nonneg_of_isMinOn_Icc_left {f : ℝ → ℝ} {R f' : ℝ}
    (hR : 0 < R) (hmin : IsMinOn f (Icc 0 R) 0) (hf : HasDerivWithinAt f f' (Ici 0) 0) :
    0 ≤ f' := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
    (nhdsWithin_mono (s := Ioi 0) 0 fun z hz ↦ ⟨hz.le, hz.ne'⟩)) ?_
  have hmem : Ioo 0 R ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  filter_upwards [hmem] with z hz
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin ⟨hz.1.le, hz.2.le⟩)) (sub_nonneg.mpr hz.1.le)

private def barrierPsi (ε T x t : ℝ) : ℝ := Real.exp (t + x ^ 2 / (4 * ε * (2 * T + 1 - t)))

private lemma barrierPsi_continuousOn {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ContinuousOn (Function.uncurry (barrierPsi ε T)) (Ici 0 ×ˢ Icc 0 T) :=
  Real.continuous_exp.comp_continuousOn <| continuousOn_snd.add <| ContinuousOn.div
    (continuousOn_fst.pow 2) (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd))
    fun _ hp ↦ (mul_pos (by positivity) (by linarith [hp.2.2] : 0 < 2 * T + 1 - _)).ne'

private lemma barrierPsi_hasDerivAt_t {ε T x t : ℝ} (hε : 0 < ε) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s ↦ barrierPsi ε T x s)
      ((1 + x ^ 2 / (4 * ε * (2 * T + 1 - t) ^ 2)) * barrierPsi ε T x t) t := by
  have hden : 0 < 2 * T + 1 - t := by linarith [ht.2]
  have hlin : HasDerivAt (fun s ↦ 4 * ε * (2 * T + 1 - s)) (-(4 * ε)) t :=
    (((hasDerivAt_const t (2 * T + 1)).fun_sub (hasDerivAt_id' t)).const_mul
      (4 * ε)).congr_deriv (by ring)
  exact ((hasDerivAt_id' t).fun_add ((hlin.fun_inv (by positivity :
    4 * ε * (2 * T + 1 - t) ≠ 0)).const_mul (x ^ 2))).exp.congr_deriv
    (by dsimp only [barrierPsi]; field_simp [hε.ne', hden.ne'])

private lemma barrierPsi_hasDerivAt_x {ε T x t : ℝ} (hε : 0 < ε) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun z ↦ barrierPsi ε T z t) ((x / (2 * ε * (2 * T + 1 - t))) * barrierPsi ε T x t)
      x := by
  have hden : 0 < 2 * T + 1 - t := by linarith [ht.2]
  exact (((hasDerivAt_pow 2 x).div_const (4 * ε * (2 * T + 1 - t))).const_add t).exp.congr_deriv
    (by dsimp only [barrierPsi]; field_simp [hε.ne', hden.ne']; ring)

private lemma barrierPsi_hasDerivAt_xx {ε T x t : ℝ} (hε : 0 < ε) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ barrierPsi ε T w t) z)
      (((1 / (2 * ε * (2 * T + 1 - t))) + (x / (2 * ε * (2 * T + 1 - t))) ^ 2) *
        barrierPsi ε T x t) x := by
  rw [show (fun z ↦ deriv (fun w ↦ barrierPsi ε T w t) z) = fun z ↦
      (z / (2 * ε * (2 * T + 1 - t))) * barrierPsi ε T z t from
      funext fun z ↦ (barrierPsi_hasDerivAt_x hε hT ht).deriv]
  exact (((hasDerivAt_id' x).div_const (2 * ε * (2 * T + 1 - t))).mul
    (barrierPsi_hasDerivAt_x hε hT ht)).congr_deriv (by simp only [one_div]; ring)

private lemma barrierPsi_pde_pos {ε T x t c : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (ht : t ∈ Icc 0 T) :
    0 < deriv (fun s ↦ barrierPsi ε T x s) t -
      ε * deriv (fun z ↦ deriv (fun w ↦ barrierPsi ε T w t) z) x +
      2 * ε * c * deriv (fun w ↦ barrierPsi ε T w t) x := by
  have hden : 0 < 2 * T + 1 - t := by linarith [ht.2]
  rw [(barrierPsi_hasDerivAt_t hε hT ht).deriv, (barrierPsi_hasDerivAt_xx hε hT ht).deriv,
    (barrierPsi_hasDerivAt_x hε hT ht).deriv]
  suffices 0 < (1 - 1 / (2 * (2 * T + 1 - t)) + c * x / (2 * T + 1 - t)) *
      barrierPsi ε T x t by convert this using 1; field_simp [hε.ne', hden.ne']; ring
  have h_half : 1 / (2 * (2 * T + 1 - t)) < 1 / 2 := (one_div_lt_one_div
    (by positivity : 0 < 2 * (2 * T + 1 - t)) two_pos).mpr (by linarith [ht.2])
  exact mul_pos (by linarith [show 0 ≤ c * x / (2 * T + 1 - t) by positivity]) (Real.exp_pos _)

private lemma parabolic_interior_comparison_nonneg {ε T t₁ t₂ c : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (ht1 : 0 ≤ t₁) (ht2 : t₂ ≤ T) (hc : 0 ≤ c) {E : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry E) (Ici 0 ×ˢ Icc t₁ t₂))
    (hpde : ∀ x > 0, ∀ t ∈ Ioc t₁ t₂,
      HasDerivAt (fun s ↦ E x s) (deriv (fun s ↦ E x s) t) t ∧
      HasDerivAt (fun z ↦ E z t) (deriv (fun z ↦ E z t) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ E w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ E w t) z) x) x ∧
      0 ≤ deriv (fun s ↦ E x s) t - ε * deriv (fun z ↦ deriv (fun w ↦ E w t) z) x +
        2 * ε * c * deriv (fun w ↦ E w t) x)
    (hgrowth : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ x ≥ 0, ∀ t ∈ Icc t₁ t₂, -E x t ≤ C * Real.exp (A * x))
    (hinit : ∀ x ≥ 0, 0 ≤ E x t₁)
    (hbc : ∀ t ∈ Ioc t₁ t₂, ∀ δ R : ℝ, 0 < δ → 0 < R → E 0 t + δ * barrierPsi ε T 0 t ≤ 0 →
      ¬ IsMinOn (fun z ↦ E z t + δ * barrierPsi ε T z t) (Icc 0 R) 0) :
    ∀ x ≥ 0, ∀ t ∈ Icc t₁ t₂, 0 ≤ E x t := by
  intro x₁ hx₁ t₁' ht₁'; by_contra hneg; push Not at hneg
  obtain ⟨C, A, hC, hA, hE_bnd⟩ := hgrowth
  set δ : ℝ := (-E x₁ t₁') / (2 * barrierPsi ε T x₁ t₁')
  have hpsi1 : 0 < barrierPsi ε T x₁ t₁' := Real.exp_pos _
  let α : ℝ := 1 / (4 * ε * (2 * T + 1)); let R := max (x₁ + 1) (max ((A + 1) / α) (C / δ + 1))
  have hδ : 0 < δ := div_pos (neg_pos.mpr hneg) (by positivity); have hα : 0 < α := by positivity
  have hx₁R : x₁ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR : 0 < R := hx₁.trans_lt hx₁R
  have hαR : A + 1 ≤ α * R := (div_le_iff₀' hα).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hCR : C < δ * Real.exp R := by
    have := (div_lt_iff₀' hδ).mp (by
      linarith [(le_max_right _ _).trans (le_max_right (x₁ + 1) _ : _ ≤ R)])
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp R) hδ.le]
  let F : ℝ → ℝ → ℝ := fun x t ↦ E x t + δ * barrierPsi ε T x t
  have hFR_pos : ∀ t ∈ Icc t₁ t₂, 0 < F R t := fun t ht ↦ by
    have hdiv : α * R ^ 2 ≤ R ^ 2 / (4 * ε * (2 * T + 1 - t)) :=
      (by dsimp only [α]; ring : α * R ^ 2 = R ^ 2 / (4 * ε * (2 * T + 1))).trans_le
        (div_le_div_of_nonneg_left (sq_nonneg R) (mul_pos (by positivity)
          (by linarith [ht.2, ht2] : 0 < 2 * T + 1 - t)) (by nlinarith [ht.1]))
    have hexp_sq : Real.exp (A * R + R) ≤ barrierPsi ε T R t :=
      Real.exp_le_exp.mpr (by nlinarith [hR.le, ht.1, ht1])
    have hmul : C * Real.exp (A * R) < δ * Real.exp (A * R + R) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos (A * R)]
    dsimp only [F]; linarith [hE_bnd R hR.le t ht, mul_le_mul_of_nonneg_left hexp_sq hδ.le]
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(x₁, t₁'), ⟨hx₁, hx₁R.le⟩, ht₁'⟩ ((hcont.mono (prod_mono Icc_subset_Ici_self
      Subset.rfl)).add (continuousOn_const.mul ((barrierPsi_continuousOn hε hT).mono
      (prod_mono Icc_subset_Ici_self (Icc_subset_Icc ht1 ht2)))))
  have hmin' : ∀ z s, z ∈ Icc 0 R → s ∈ Icc t₁ t₂ → F x₀ t₀ ≤ F z s := fun z s hz hs ↦
    show Function.uncurry F (x₀, t₀) ≤ Function.uncurry F (z, s) from hmin ⟨hz, hs⟩
  have hF_neg : F x₀ t₀ < 0 := lt_of_le_of_lt (hmin' x₁ t₁' ⟨hx₁, hx₁R.le⟩ ht₁')
    (by dsimp only [F, δ]; field_simp [hpsi1.ne']; linarith)
  have ht₀_gt : t₁ < t₀ := (eq_or_lt_of_le ht₀.1).elim (fun h ↦ by
    subst h; have hpsi0 : 0 < barrierPsi ε T x₀ t₁ := Real.exp_pos _
    dsimp only [F] at hF_neg; linarith [hinit x₀ hx₀.1, mul_pos hδ hpsi0]) id
  have ht₀_IccT : t₀ ∈ Icc 0 T := ⟨ht1.trans ht₀.1, ht₀.2.trans ht2⟩
  have hx₀_lt : x₀ < R := lt_of_le_of_ne hx₀.2 fun h ↦ absurd (h ▸ hFR_pos t₀ ht₀) hF_neg.not_gt
  rcases eq_or_lt_of_le hx₀.1 with rfl | hx₀_gt
  · exact hbc t₀ ⟨ht₀_gt, ht₀.2⟩ δ R hδ hR hF_neg.le fun z hz ↦ hmin' z t₀ hz ht₀
  · obtain ⟨hEt, _, hExx, hEpde⟩ := hpde x₀ hx₀_gt t₀ ⟨ht₀_gt, ht₀.2⟩
    let hpxx := barrierPsi_hasDerivAt_xx (x := x₀) hε hT ht₀_IccT
    let hpt := barrierPsi_hasDerivAt_t (x := x₀) hε hT ht₀_IccT
    have hderiv_x : ∀ z ∈ Ioo 0 R, HasDerivAt (fun w ↦ F w t₀) (deriv (fun w ↦ E w t₀) z +
          δ * deriv (fun w ↦ barrierPsi ε T w t₀) z) z := fun z hz ↦
      let hpx := barrierPsi_hasDerivAt_x (x := z) hε hT ht₀_IccT
      (hpde z hz.1 t₀ ⟨ht₀_gt,
        ht₀.2⟩).2.1.fun_add ((hpx.const_mul δ).congr_deriv (by rw [← hpx.deriv]))
    have hd_xx : HasDerivAt (fun z ↦ deriv (fun w ↦ E w t₀) z +
          δ * deriv (fun w ↦ barrierPsi ε T w t₀) z)
        (deriv (fun z ↦ deriv (fun w ↦ E w t₀) z) x₀ +
          δ * deriv (fun z ↦ deriv (fun w ↦ barrierPsi ε T w t₀) z) x₀) x₀ :=
      hExx.fun_add ((hpxx.const_mul δ).congr_deriv (by rw [← hpxx.deriv]))
    obtain ⟨hFx0, hFxx_nn⟩ := hasDerivAt_second_nonneg_of_isMinOn ⟨hx₀_gt, hx₀_lt⟩
      (fun z hz ↦ hmin' z t₀ hz ht₀) hderiv_x hd_xx
    have hFt_np := hasDerivAt_nonpos_of_isMinOn_Icc_right ht₀_gt ht₀.2 (fun s hs ↦
      hmin' x₀ s hx₀ hs) (hEt.fun_add ((hpt.const_mul δ).congr_deriv (by rw [← hpt.deriv])))
    have h1 : 0 < (deriv (fun s ↦ E x₀ s) t₀ + δ * deriv (fun s ↦ barrierPsi ε T x₀ s) t₀) -
        ε * (deriv (fun z ↦ deriv (fun w ↦ E w t₀) z) x₀ +
          δ * deriv (fun z ↦ deriv (fun w ↦ barrierPsi ε T w t₀) z) x₀) + 2 * ε * c *
        (deriv (fun w ↦ E w t₀) x₀ + δ * deriv (fun w ↦ barrierPsi ε T w t₀) x₀) := by
      linarith [hEpde, mul_pos hδ (barrierPsi_pde_pos (x := x₀) (t := t₀) hε hT hx₀.1 hc ht₀_IccT)]
    rw [hFx0, mul_zero, add_zero] at h1; linarith [mul_nonneg hε.le hFxx_nn]

/-- **Phragmén–Lindelöf comparison for half-line Robin heat**: if `D_t = ε D_{xx}` on
`(0, ∞) × (0, T]`, `D` is continuous on `[0, ∞) × [0, T]`, `-D ≤ C exp(A x)`, `D(x, 0) ≥ 0`,
and `2 ε d0 + β(t) D(0, t) ≤ 0` (`|β| ≤ M_b`), then `D ≥ 0` on `[0, ∞) × [0, T]`. -/
theorem robin_comparison_nonneg {ε T M_b : ℝ} (hε : 0 < ε) (hT : 0 < T) (hMb : 0 ≤ M_b)
    {β : ℝ → ℝ} (hβ : ∀ t ∈ Ioc 0 T, |β t| ≤ M_b) {D : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry D) (Ici 0 ×ˢ Icc 0 T))
    (hpde : ∀ x > 0, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s ↦ D x s) (deriv (fun s ↦ D x s) t) t ∧
      HasDerivAt (fun z ↦ D z t) (deriv (fun z ↦ D z t) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ D w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ D w t) z) x) x ∧
      deriv (fun s ↦ D x s) t = ε * deriv (fun z ↦ deriv (fun w ↦ D w t) z) x)
    (hgrowth : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ x ≥ 0, ∀ t ∈ Icc 0 T, -D x t ≤ C * Real.exp (A * x))
    (hinit : ∀ x ≥ 0, 0 ≤ D x 0)
    (hbc : ∀ t ∈ Ioc 0 T, ∃ d0 : ℝ,
      HasDerivWithinAt (fun z ↦ D z t) d0 (Ici 0) 0 ∧ 2 * ε * d0 + β t * D 0 t ≤ 0) :
    ∀ x ≥ 0, ∀ t ∈ Icc 0 T, 0 ≤ D x t := by
  let c : ℝ := (M_b + 1) / (2 * ε)
  let E : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (c * x - ε * c ^ 2 * t) * D x t
  have hc : 0 ≤ c := by positivity
  have hc_val : 2 * ε * c = M_b + 1 := by dsimp only [c]; field_simp [hε.ne']
  have hE_cont : ContinuousOn (Function.uncurry E) (Ici 0 ×ˢ Icc 0 T) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).sub
      (continuous_const.mul continuous_snd))).continuousOn.mul hcont
  obtain ⟨C, A, hC, hA, hD_bnd⟩ := hgrowth
  intro x hx t ht
  refine nonneg_of_mul_nonneg_right (parabolic_interior_comparison_nonneg hε hT le_rfl le_rfl hc
    hE_cont ?_ ⟨C, c + A, hC, add_nonneg hc hA, fun x hx t ht ↦ ?_⟩
    (fun x hx ↦ mul_nonneg (Real.exp_pos _).le (hinit x hx)) ?_ x hx t ht) (Real.exp_pos _)
  · intro x hx t ht; obtain ⟨hDt, hDx, hDxx, hEq⟩ := hpde x hx t ht
    let g : ℝ → ℝ → ℝ := fun z s ↦ Real.exp (c * z - ε * c ^ 2 * s)
    have hgt : HasDerivAt (fun s ↦ g x s) (-(ε * c ^ 2) * g x t) t :=
      (((hasDerivAt_id' t).const_mul (ε * c ^ 2)).const_sub (c * x)).exp.congr_deriv (by ring)
    have hgx : ∀ z : ℝ, HasDerivAt (fun w ↦ g w t) (c * g z t) z := fun z ↦
      (((hasDerivAt_id' z).const_mul c).sub_const (ε * c ^ 2 * t)).exp.congr_deriv (by ring)
    have hEt := hgt.fun_mul hDt
    have hEx_all : ∀ z > 0, HasDerivAt (fun w ↦ E w t) (c * g z t * D z t +
        g z t * deriv (fun w ↦ D w t) z) z := fun z hz ↦ (hgx z).fun_mul (hpde z hz t ht).2.1
    have hExx := (((hgx x).const_mul c).fun_mul hDx |>.fun_add ((hgx x).fun_mul
      hDxx)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦ (hEx_all z hz).deriv)
    refine ⟨hEt.differentiableAt.hasDerivAt, (hEx_all x hx).differentiableAt.hasDerivAt,
      hExx.differentiableAt.hasDerivAt, ?_⟩
    rw [hEt.deriv, (hEx_all x hx).deriv, hExx.deriv, hEq]; linarith
  · rcases le_or_gt (D x t) 0 with hD_np | hD_pos
    · have hexp : Real.exp (c * x - ε * c ^ 2 * t) ≤ Real.exp (c * x) :=
        Real.exp_le_exp.mpr (by linarith [mul_nonneg hε.le (mul_nonneg (sq_nonneg c) ht.1)])
      have hm : Real.exp (c * x - ε * c ^ 2 * t) * (-D x t) ≤ C * Real.exp ((c + A) * x) :=
        (mul_le_mul hexp (hD_bnd x hx t ht) (neg_nonneg.mpr hD_np)
          (Real.exp_pos _).le).trans_eq (by rw [add_mul, Real.exp_add]; ring)
      dsimp only [E]; linarith
    · linarith [mul_nonneg (Real.exp_pos (c * x - ε * c ^ 2 * t)).le hD_pos.le,
        mul_nonneg hC (Real.exp_pos ((c + A) * x)).le]
  · intro t ht δ R hδ hR hF0_le hmin; obtain ⟨d0, hd0, hrobin⟩ := hbc t ht
    have hgx0 : HasDerivAt (fun z ↦ Real.exp (c * z - ε * c ^ 2 * t))
        (c * Real.exp (-(ε * c ^ 2 * t))) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul c).sub_const (ε * c ^ 2 * t)).exp.congr_deriv
        (by simp; ring)
    have hPx0 : HasDerivWithinAt (fun z ↦ δ * barrierPsi ε T z t) 0 (Ici 0) 0 :=
      (((barrierPsi_hasDerivAt_x (x := 0) hε hT ⟨ht.1.le, ht.2⟩).const_mul δ).congr_deriv
        (by simp)).hasDerivWithinAt
    set dE0 := c * Real.exp (-(ε * c ^ 2 * t)) * D 0 t + Real.exp (-(ε * c ^ 2 * t)) * d0
    have hF0_d : HasDerivWithinAt (fun z ↦ E z t + δ * barrierPsi ε T z t) dE0 (Ici 0) 0 :=
      ((hgx0.hasDerivWithinAt.fun_mul hd0).fun_add hPx0).congr_deriv (by dsimp only [dE0]; simp)
    have h_lhs_nn : 0 ≤ 2 * ε * dE0 + (β t - 2 * ε * c) * (E 0 t + δ * barrierPsi ε T 0 t) :=
      add_nonneg (mul_nonneg (by positivity) (hasDerivWithinAt_nonneg_of_isMinOn_Icc_left
        hR hmin hF0_d)) (mul_nonneg_of_nonpos_of_nonpos
        (by linarith [(abs_le.mp (hβ t ht)).2]) hF0_le)
    have h_E_eq : 2 * ε * dE0 + (β t - 2 * ε * c) * E 0 t =
        Real.exp (-(ε * c ^ 2 * t)) * (2 * ε * d0 + β t * D 0 t) := by
      dsimp only [dE0, E]; simp only [mul_zero, zero_sub]; ring
    have h1 : 2 * ε * dE0 + (β t - 2 * ε * c) * E 0 t ≤ 0 :=
      h_E_eq.symm ▸ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hrobin
    have h2 : (β t - 2 * ε * c) * (δ * barrierPsi ε T 0 t) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [(abs_le.mp (hβ t ht)).2]) (mul_pos hδ (Real.exp_pos _))
    rw [mul_add (β t - 2 * ε * c)] at h_lhs_nn; linarith

/-! ### 2. Half-line Dirichlet corner nonnegativity (`heat_dirichlet_corner_nonneg`) -/

private lemma abs_mul_le_sq_div_add {a d y : ℝ} (hd : 0 < d) :
    a * |y| ≤ y ^ 2 / d + d * a ^ 2 / 4 := by
  have hsq := sq_nonneg (|y| - d * a / 2); rw [sub_sq, sq_abs] at hsq
  rw [show a * |y| = (d * (a * |y|)) / d by field_simp [hd.ne']]
  exact (div_le_div_of_nonneg_right (by linarith : d * (a * |y|) ≤ y ^ 2 + d ^ 2 * a ^ 2 / 4)
    hd.le).trans_eq (by field_simp [hd.ne'])

private lemma abs_le_abs_add_one {x z : ℝ} (hz : z ∈ Ioo (x - 1) (x + 1)) : |z| ≤ |x| + 1 :=
  abs_le.mpr ⟨by linarith [neg_abs_le x, hz.1], by linarith [le_abs_self x, hz.2]⟩

private lemma halfLineHeatKernel_integral_eq_one {ε s : ℝ} (_hε : 0 < ε) (_hs : 0 < s) :
    ∫ z : ℝ, halfLineHeatKernel ε z s = 1 := by
  rw [show (fun z : ℝ ↦ halfLineHeatKernel ε z s) = fun z ↦ (Real.sqrt (4 * Real.pi * ε * s))⁻¹ *
      Real.exp (-(4 * ε * s)⁻¹ * z ^ 2) from funext fun z ↦ by
      rw [halfLineHeatKernel_def]; congr 2; ring,
    integral_const_mul, integral_gaussian, div_inv_eq_mul, show Real.pi * (4 * ε * s) =
      4 * Real.pi * ε * s by ring, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma halfLineHeatKernel_hasDerivAt_x {ε x s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    HasDerivAt (fun z ↦ halfLineHeatKernel ε z s)
      (-(x / (2 * ε * s)) * halfLineHeatKernel ε x s) x := by
  have harg : HasDerivAt (fun z ↦ -z ^ 2 / (4 * ε * s)) (-(x / (2 * ε * s))) x :=
    ((hasDerivAt_pow 2 x).neg.div_const (4 * ε * s)).congr_deriv
      (by field_simp [hε.ne', hs.ne']; ring)
  rw [show (fun z ↦ halfLineHeatKernel ε z s) = fun z ↦ (Real.sqrt (4 * Real.pi * ε * s))⁻¹ *
      Real.exp (-z ^ 2 / (4 * ε * s)) from funext fun z ↦ halfLineHeatKernel_def ε z s]
  exact (harg.exp.const_mul _).congr_deriv (by rw [halfLineHeatKernel_def]; ring)

private lemma halfLineHeatKernel_hasDerivAt_s {ε x s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    HasDerivAt (fun r ↦ halfLineHeatKernel ε x r)
      ((-(1 / (2 * s)) + x ^ 2 / (4 * ε * s ^ 2)) * halfLineHeatKernel ε x s) s := by
  have h4pi : (0 : ℝ) < 4 * Real.pi * ε * s := by positivity
  have hne := (Real.sqrt_pos.mpr h4pi).ne'
  have hinv_sq : HasDerivAt (fun r ↦ (Real.sqrt (4 * Real.pi * ε * r))⁻¹)
      (-(1 / (2 * s)) * (Real.sqrt (4 * Real.pi * ε * s))⁻¹) s := by
    refine (((Real.hasDerivAt_sqrt h4pi.ne').comp s
      (by simpa using (hasDerivAt_id' s).const_mul (4 * Real.pi * ε))).fun_inv hne).congr_deriv ?_
    rw [Function.comp_apply, Real.sq_sqrt h4pi.le]; field_simp [hne, hε.ne', hs.ne',
      Real.pi_pos.ne']
  have hexp_arg : HasDerivAt (fun r ↦ -x ^ 2 / (4 * ε * r)) (x ^ 2 / (4 * ε * s ^ 2)) s :=
    ((((hasDerivAt_id' s).const_mul (4 * ε)).fun_inv (by positivity)).const_mul
      (-x ^ 2)).congr_deriv (by field_simp [hε.ne', hs.ne'])
  rw [show (fun r ↦ halfLineHeatKernel ε x r) = fun r ↦ (Real.sqrt (4 * Real.pi * ε * r))⁻¹ *
      Real.exp (-x ^ 2 / (4 * ε * r)) from funext fun r ↦ halfLineHeatKernel_def ε x r]
  exact (hinv_sq.fun_mul hexp_arg.exp).congr_deriv (by rw [halfLineHeatKernel_def]; ring)

private lemma halfLineHeatKernel_continuous_y {ε x s : ℝ} (_hε : 0 < ε) (_hs : 0 < s) :
    Continuous (fun y : ℝ ↦ halfLineHeatKernel ε (x - y) s) :=
  (continuous_const.mul (Real.continuous_exp.comp
    (((continuous_const.sub continuous_id).pow 2).neg.div_const (4 * ε * s)))).congr
    fun y ↦ (halfLineHeatKernel_def ε (x - y) s).symm

private lemma heatKernel_dom_bound {ε s₁ s₂ R A : ℝ} (hε : 0 < ε) (hs1 : 0 < s₁)
    (hs12 : s₁ ≤ s₂) (hR : 0 ≤ R) :
    ∃ K b : ℝ, 0 ≤ K ∧ 0 < b ∧ ∀ x s y : ℝ, |x| ≤ R → s ∈ Icc s₁ s₂ →
      (1 + |x - y| + (x - y) ^ 2) * halfLineHeatKernel ε (x - y) s * Real.exp (A * |y|) ≤
        K * Real.exp (-b * y ^ 2) := by
  let b : ℝ := 1 / (32 * ε * s₂); have hs2 : 0 < s₂ := hs1.trans_le hs12
  let M : ℝ := Real.exp (R ^ 2 / (4 * ε * s₁) + 4 * ε * s₂ * A ^ 2)
  let K : ℝ := (Real.sqrt (4 * Real.pi * ε * s₁))⁻¹ * M * (2 + 4 * R ^ 2 + 4 * b⁻¹)
  have hb : 0 < b := by positivity
  refine ⟨K, b, by positivity, hb, fun x s y hx hs ↦ ?_⟩
  have hs_pos : 0 < s := hs1.trans_le hs.1
  have hx_sq : x ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR])
  have hxy_sq : y ^ 2 / 2 - R ^ 2 ≤ (x - y) ^ 2 := by nlinarith [sq_nonneg (y - 2 * x)]
  have hAy : A * |y| ≤ y ^ 2 / (16 * ε * s₂) + 4 * ε * s₂ * A ^ 2 :=
    (abs_mul_le_sq_div_add (by positivity : 0 < 16 * ε * s₂)).trans_eq (by ring)
  have hexp_le : Real.exp (-(x - y) ^ 2 / (4 * ε * s)) * Real.exp (A * |y|) ≤
      M * Real.exp (-b * y ^ 2) * Real.exp (-b * y ^ 2) := by
    have ha : -(x - y) ^ 2 / (4 * ε * s) ≤ -((y ^ 2 / 2) / (4 * ε * s)) + R ^ 2 / (4 * ε * s) :=
      (div_le_div_of_nonneg_right (by linarith : -(x - y) ^ 2 ≤ -(y ^ 2 / 2) + R ^ 2)
        (by positivity)).trans_eq (by ring)
    have hb1 : (y ^ 2 / 2) / (4 * ε * s₂) ≤ (y ^ 2 / 2) / (4 * ε * s) := by have := hs.2; gcongr
    have hc1 : R ^ 2 / (4 * ε * s) ≤ R ^ 2 / (4 * ε * s₁) := by have := hs.1; gcongr
    have h_eq : -((y ^ 2 / 2) / (4 * ε * s₂)) + y ^ 2 / (16 * ε * s₂) =
        -b * y ^ 2 + -b * y ^ 2 := by dsimp only [b]; field_simp [hε.ne', hs2.ne']; ring
    have hsum : -(x - y) ^ 2 / (4 * ε * s) + A * |y| ≤
        (R ^ 2 / (4 * ε * s₁) + 4 * ε * s₂ * A ^ 2) + (-b * y ^ 2 + -b * y ^ 2) := by linarith
    rw [← Real.exp_add]; exact (Real.exp_le_exp.mpr hsum).trans_eq
      (by dsimp only [M]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  have hpoly : (1 + |x - y| + (x - y) ^ 2) * Real.exp (-b * y ^ 2) ≤ 2 + 4 * R ^ 2 + 4 * b⁻¹ := by
    have h1 : 1 + |x - y| + (x - y) ^ 2 ≤ 2 + 4 * R ^ 2 + 4 * y ^ 2 := by
      nlinarith [sq_nonneg (|x - y| - 1), sq_abs (x - y), sq_nonneg (x + y), hx_sq]
    have hexp_le1 : Real.exp (-b * y ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
    have hy2 : y ^ 2 * Real.exp (-b * y ^ 2) ≤ b⁻¹ := by
      rw [neg_mul, Real.exp_neg, show y ^ 2 * (Real.exp (b * y ^ 2))⁻¹ =
        (b * y ^ 2 / Real.exp (b * y ^ 2)) * b⁻¹ by field_simp [hb.ne']]
      nlinarith [(div_le_one (Real.exp_pos (b * y ^ 2))).mpr
        (by linarith [Real.add_one_le_exp (b * y ^ 2)] : b * y ^ 2 ≤ Real.exp (b * y ^ 2)),
        inv_pos.mpr hb]
    nlinarith [Real.exp_pos (-b * y ^ 2), sq_nonneg R]
  have hsqrt_le : (Real.sqrt (4 * Real.pi * ε * s))⁻¹ ≤ (Real.sqrt (4 * Real.pi * ε * s₁))⁻¹ :=
    (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))).mpr
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.1 (by positivity)))
  have hm0 : (1 + |x - y| + (x - y) ^ 2) * halfLineHeatKernel ε (x - y) s * Real.exp (A * |y|) =
      (Real.sqrt (4 * Real.pi * ε * s))⁻¹ * (1 + |x - y| + (x - y) ^ 2) *
        (Real.exp (-(x - y) ^ 2 / (4 * ε * s)) * Real.exp (A * |y|)) := by
    rw [halfLineHeatKernel_def]; ring
  have hm1 := mul_le_mul (mul_le_mul_of_nonneg_right hsqrt_le
    (by positivity : 0 ≤ 1 + |x - y| + (x - y) ^ 2)) hexp_le (by positivity) (by positivity)
  have hm2 : (Real.sqrt (4 * Real.pi * ε * s₁))⁻¹ * (1 + |x - y| + (x - y) ^ 2) *
      (M * Real.exp (-b * y ^ 2) * Real.exp (-b * y ^ 2)) = (Real.sqrt (4 * Real.pi * ε * s₁))⁻¹ *
        M * ((1 + |x - y| + (x - y) ^ 2) * Real.exp (-b * y ^ 2)) * Real.exp (-b * y ^ 2) := by ring
  exact (hm0.trans_le (hm1.trans_eq hm2)).trans (by dsimp only [K]; gcongr)

private lemma halfLineHeatKernel_mul_poly_abs_le {ε C A K b x s y c m v : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hc : |c| ≤ m * (1 + |x - y| + (x - y) ^ 2)) (hv : |v| ≤ C * Real.exp (A * |y|))
    (hdom : (1 + |x - y| + (x - y) ^ 2) * halfLineHeatKernel ε (x - y) s * Real.exp (A * |y|) ≤
      K * Real.exp (-b * y ^ 2)) :
    ‖c * halfLineHeatKernel ε (x - y) s * v‖ ≤ m * K * C * Real.exp (-b * y ^ 2) := by
  have hkn := halfLineHeatKernel_nonneg hε.le hs.le (x - y)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hkn]
  have hm1 : |c| * halfLineHeatKernel ε (x - y) s * |v| ≤ m * C * ((1 + |x - y| + (x - y) ^ 2) *
      halfLineHeatKernel ε (x - y) s * Real.exp (A * |y|)) :=
    (mul_le_mul (mul_le_mul_of_nonneg_right hc hkn) hv (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  exact hm1.trans ((mul_le_mul_of_nonneg_left hdom (by positivity)).trans_eq (by ring))

private lemma halfLineHeatKernel_mul_abs_le {ε C A K b x s y v : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hC : 0 ≤ C) (hv : |v| ≤ C * Real.exp (A * |y|))
    (hdom : (1 + |x - y| + (x - y) ^ 2) * halfLineHeatKernel ε (x - y) s * Real.exp (A * |y|) ≤
      K * Real.exp (-b * y ^ 2)) :
    ‖halfLineHeatKernel ε (x - y) s * v‖ ≤ K * C * Real.exp (-b * y ^ 2) := by
  simpa using halfLineHeatKernel_mul_poly_abs_le (c := 1) (m := 1) hε hs hC zero_le_one
    (by rw [abs_one, one_mul]; linarith [abs_nonneg (x - y), sq_nonneg (x - y)]) hv hdom

private def oddHeatSol (ε : ℝ) (φ : ℝ → ℝ) (x s : ℝ) : ℝ :=
  if s ≤ 0 then φ x else ∫ y : ℝ, halfLineHeatKernel ε (x - y) s * φ y

private lemma oddHeatSol_integrable {ε C A : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bnd : ∀ y, |φ y| ≤ C * Real.exp (A * |y|))
    (x : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : ℝ ↦ halfLineHeatKernel ε (x - y) s * φ y) := by
  obtain ⟨K, b, _, hb, hdom⟩ := heatKernel_dom_bound (A := A) hε hs le_rfl (abs_nonneg x)
  exact ((integrable_exp_neg_mul_sq hb).const_mul (K * C)).mono'
    ((halfLineHeatKernel_continuous_y hε hs).mul hφ_cont).aestronglyMeasurable
    (ae_of_all _ fun y ↦ halfLineHeatKernel_mul_abs_le hε hs hC (hφ_bnd y)
      (hdom x s y le_rfl ⟨le_rfl, le_rfl⟩))

private lemma oddHeatSol_zero {ε : ℝ} {φ : ℝ → ℝ} (hodd : ∀ y, φ (-y) = -φ y)
    {s : ℝ} (hs : 0 ≤ s) : oddHeatSol ε φ 0 s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [oddHeatSol, le_refl, ↓reduceIte]; linarith [(by simpa using hodd 0 : φ 0 = -φ 0)]
  · simp only [oddHeatSol, not_le.mpr hs_pos, ↓reduceIte, zero_sub]
    have hsub := integral_sub_left_eq_self (fun y : ℝ ↦ halfLineHeatKernel ε (-y) s * φ y) volume 0
    rw [show (fun y : ℝ ↦ halfLineHeatKernel ε (-(0 - y)) s * φ (0 - y)) =
        fun y ↦ -(halfLineHeatKernel ε (-y) s * φ y) from funext fun y ↦ by simp [hodd y],
      integral_neg] at hsub; linarith

private lemma oddHeatSol_abs_le {ε T C A : ℝ} (hε : 0 < ε) (hT : 0 < T) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bnd : ∀ y, |φ y| ≤ C * Real.exp (A * |y|))
    {x s : ℝ} (hx : 0 ≤ x) (hs : s ∈ Icc 0 T) :
    |oddHeatSol ε φ x s| ≤ Real.sqrt 2 * C * Real.exp (2 * ε * T * A ^ 2) * Real.exp (A * x) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp only [oddHeatSol, le_refl, ↓reduceIte]
    have h2 : 1 ≤ Real.sqrt 2 * Real.exp (2 * ε * T * A ^ 2) := one_le_mul_of_one_le_of_one_le
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      (Real.one_le_exp (by positivity))
    exact ((by simpa [abs_of_nonneg hx] using hφ_bnd x : |φ x| ≤ 1 * (C * Real.exp (A * x))).trans
      (mul_le_mul_of_nonneg_right h2 (mul_nonneg hC (Real.exp_pos _).le))).trans_eq (by ring)
  · simp only [oddHeatSol, not_le.mpr hs_pos, ↓reduceIte]
    rw [show (∫ y : ℝ, halfLineHeatKernel ε (x - y) s * φ y) =
        ∫ z : ℝ, halfLineHeatKernel ε z s * φ (x + z) by
      rw [← integral_add_left_eq_self (fun y : ℝ ↦ halfLineHeatKernel ε (x - y) s * φ y) x]
      congr 1; ext z; rw [show x - (x + z) = -z by ring, halfLineHeatKernel_neg_x]]
    let M₁ := C * Real.exp (A * x) * (Real.sqrt (4 * Real.pi * ε * s))⁻¹ *
      Real.exp (2 * ε * T * A ^ 2)
    have hmaj := (integrable_exp_neg_mul_sq (by positivity : 0 < (8 * ε * s)⁻¹)).const_mul M₁
    have hpt : ∀ z : ℝ, ‖halfLineHeatKernel ε z s * φ (x + z)‖ ≤
        M₁ * Real.exp (-(8 * ε * s)⁻¹ * z ^ 2) := fun z ↦ by
      have hkn := halfLineHeatKernel_nonneg hε.le hs_pos.le z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
      have h_abs : |x + z| ≤ x + |z| := by simpa [abs_of_nonneg hx] using abs_add_le x z
      have hAz : A * |z| ≤ z ^ 2 / (8 * ε * s) + 2 * ε * s * A ^ 2 :=
        (abs_mul_le_sq_div_add (by positivity : 0 < 8 * ε * s) (a := A) (y := z)).trans_eq (by ring)
      have hexp : -z ^ 2 / (4 * ε * s) + A * |z| ≤ -(8 * ε * s)⁻¹ * z ^ 2 + 2 * ε * T * A ^ 2 := by
        have h2 : 2 * ε * s * A ^ 2 ≤ 2 * ε * T * A ^ 2 := by have := hs.2; gcongr
        rw [show -(8 * ε * s)⁻¹ * z ^ 2 = -z ^ 2 / (4 * ε * s) + z ^ 2 / (8 * ε * s) by
          field_simp [hε.ne', hs_pos.ne']; ring]; linarith
      have hmul : halfLineHeatKernel ε z s * |φ (x + z)| ≤ C * Real.exp (A * x) *
          (Real.sqrt (4 * Real.pi * ε * s))⁻¹ * Real.exp (-z ^ 2 / (4 * ε * s) + A * |z|) :=
        (mul_le_mul_of_nonneg_left ((hφ_bnd (x + z)).trans
          (by gcongr : C * Real.exp (A * |x + z|) ≤ C * Real.exp (A * (x + |z|)))) hkn).trans_eq
          (by rw [halfLineHeatKernel_def, mul_add, Real.exp_add, Real.exp_add]; ring)
      exact hmul.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (by positivity)).trans_eq (by dsimp only [M₁]; rw [Real.exp_add]; ring))
    have hint : Integrable (fun z : ℝ ↦ halfLineHeatKernel ε z s * φ (x + z)) :=
      hmaj.mono' (((halfLineHeatKernel_continuous_y (x := 0) hε hs_pos).congr
        fun z ↦ by simp [halfLineHeatKernel_neg_x]).mul
        (hφ_cont.comp (continuous_const.add continuous_id))).aestronglyMeasurable (ae_of_all _ hpt)
    exact ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (integral_mono hint.norm hmaj hpt)).trans_eq (by
        rw [integral_const_mul, integral_gaussian, div_inv_eq_mul,
          show Real.pi * (8 * ε * s) = 2 * (4 * Real.pi * ε * s) by ring, Real.sqrt_mul zero_le_two]
        dsimp only [M₁]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 4 * Real.pi * ε * s)).ne'])

private lemma oddHeatSol_heat {ε C A : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bnd : ∀ y, |φ y| ≤ C * Real.exp (A * |y|)) :
    ∀ x : ℝ, ∀ s > 0,
      HasDerivAt (fun r ↦ oddHeatSol ε φ x r) (deriv (fun r ↦ oddHeatSol ε φ x r) s) s ∧
      HasDerivAt (fun z ↦ oddHeatSol ε φ z s) (deriv (fun z ↦ oddHeatSol ε φ z s) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ oddHeatSol ε φ w s) z)
        (deriv (fun z ↦ deriv (fun w ↦ oddHeatSol ε φ w s) z) x) x ∧
      deriv (fun r ↦ oddHeatSol ε φ x r) s =
        ε * deriv (fun z ↦ deriv (fun w ↦ oddHeatSol ε φ w s) z) x := by
  let K1 := fun z r y ↦ -((z - y) / (2 * ε * r)) * halfLineHeatKernel ε (z - y) r
  let K2 := fun z r y ↦ ((z - y) ^ 2 / (4 * ε ^ 2 * r ^ 2) - 1 / (2 * ε * r)) *
    halfLineHeatKernel ε (z - y) r
  have hint := oddHeatSol_integrable hε hC hφ_cont hφ_bnd
  have hK2_meas : ∀ z r, r > 0 → AEStronglyMeasurable (fun y ↦ K2 z r y * φ y) volume := fun z r
    hr ↦ ((((((continuous_const.sub continuous_id).pow 2).div_const _).sub continuous_const).mul
      (halfLineHeatKernel_continuous_y hε hr)).mul hφ_cont).aestronglyMeasurable
  have h_dx : ∀ z₀ s, s > 0 → Integrable (fun y ↦ K1 z₀ s y * φ y) ∧
      HasDerivAt (fun z ↦ oddHeatSol ε φ z s) (∫ y : ℝ, K1 z₀ s y * φ y) z₀ := fun z₀ s hs ↦ by
    obtain ⟨K, b, _, hb, hdom⟩ :=
      heatKernel_dom_bound (A := A) hε hs le_rfl (by positivity : 0 ≤ |z₀| + 1)
    have h_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (F' := fun z y ↦ K1 z s y * φ y) (x₀ := z₀) (s := Ioo (z₀ - 1) (z₀ + 1))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun z ↦ (hint z hs).aestronglyMeasurable) (hint z₀ hs)
      ((((continuous_const.sub continuous_id).div_const _).neg.mul
        (halfLineHeatKernel_continuous_y hε hs)).mul hφ_cont).aestronglyMeasurable
      (ae_of_all _ fun y z hz ↦ halfLineHeatKernel_mul_poly_abs_le (m := (2 * ε * s)⁻¹) hε hs hC
        (by positivity) (by
          rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * ε * s), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (z - y), abs_nonneg (z - y)]) (by positivity))
        (hφ_bnd y) (hdom z s y (abs_le_abs_add_one hz) ⟨le_rfl, le_rfl⟩))
      ((integrable_exp_neg_mul_sq hb).const_mul _) (ae_of_all _ fun y z _ ↦
        ((((halfLineHeatKernel_hasDerivAt_x hε hs).comp z
          ((hasDerivAt_id' z).sub_const y)).mul_const (φ y) :
            HasDerivAt (fun w ↦ halfLineHeatKernel ε (w - y) s * φ y) _ z)).congr_deriv
          (by dsimp only [K1]; ring))
    exact ⟨h_diff.1, h_diff.2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
      ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h))⟩
  intro x s hs
  obtain ⟨K, b, _, hb, hdom⟩ := heatKernel_dom_bound (A := A) hε (by positivity : 0 < s / 2)
    (by linarith : s / 2 ≤ s + 1) (by positivity : 0 ≤ |x| + 1)
  let a₂ : ℝ := 1 / (4 * ε ^ 2 * (s / 2) ^ 2); let b₂ : ℝ := 1 / (2 * ε * (s / 2))
  let C₂ : ℝ := a₂ + b₂
  have hK2_dom : ∀ z r y, |z| ≤ |x| + 1 → r ∈ Icc (s / 2) (s + 1) →
      ‖K2 z r y * φ y‖ ≤ C₂ * K * C * Real.exp (-b * y ^ 2) := fun z r y hz hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    have h1 : (z - y) ^ 2 / (4 * ε ^ 2 * r ^ 2) ≤ (z - y) ^ 2 * a₂ := (by have := hr.1; gcongr :
      _ ≤ (z - y) ^ 2 / (4 * ε ^ 2 * (s / 2) ^ 2)).trans_eq (by dsimp [a₂]; ring)
    have h2 : 1 / (2 * ε * r) ≤ b₂ := by have := hr.1; dsimp [b₂]; gcongr
    have habs : |(z - y) ^ 2 / (4 * ε ^ 2 * r ^ 2) - 1 / (2 * ε * r)| ≤
        C₂ * (1 + |z - y| + (z - y) ^ 2) := by
      have htri := (abs_sub ((z - y) ^ 2 / (4 * ε ^ 2 * r ^ 2)) (1 / (2 * ε * r))).trans_eq
        (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
      dsimp only [C₂]; nlinarith [abs_nonneg (z - y), sq_nonneg (z - y),
        show 0 ≤ a₂ by positivity, show 0 ≤ b₂ by positivity]
    exact halfLineHeatKernel_mul_poly_abs_le hε hr_pos hC (by positivity) habs (hφ_bnd y)
      (hdom z r y hz hr)
  have hs_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F' := fun r y ↦ ε * (K2 x r y * φ y)) (x₀ := s) (s := Ioo (s / 2) (s + 1))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.mono (Ioi_mem_nhds hs) fun r hr ↦ (hint x hr).aestronglyMeasurable) (hint x hs)
    ((hK2_meas x s hs).const_mul ε) (ae_of_all _ fun y r hr ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hK2_dom x r y (le_add_of_nonneg_right zero_le_one)
        ⟨hr.1.le, hr.2.le⟩) hε.le)
    (((integrable_exp_neg_mul_sq hb).const_mul _).const_mul ε) (ae_of_all _ fun y r hr ↦ by
      have hr_pos : 0 < r := lt_trans (by positivity) hr.1
      exact ((halfLineHeatKernel_hasDerivAt_s hε hr_pos).mul_const (φ y)).congr_deriv
        (by dsimp only [K2]; field_simp [hε.ne', hr_pos.ne']; ring))
  have hdt : HasDerivAt (fun r ↦ oddHeatSol ε φ x r) (∫ y : ℝ, ε * (K2 x s y * φ y)) s :=
    hs_diff.2.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hs) fun r hr ↦
      ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h))
  have hxx_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F' := fun z y ↦ K2 z s y * φ y) (x₀ := x) (s := Ioo (x - 1) (x + 1))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun z ↦ (h_dx z s hs).1.aestronglyMeasurable) (h_dx x s hs).1
    (hK2_meas x s hs) (ae_of_all _ fun y z hz ↦ hK2_dom z s y (abs_le_abs_add_one hz)
      ⟨by linarith, by linarith⟩) ((integrable_exp_neg_mul_sq hb).const_mul _)
    (ae_of_all _ fun y z _ ↦ by
      have hk1 : HasDerivAt (fun w ↦ -((w - y) / (2 * ε * s))) (-(1 / (2 * ε * s))) z :=
        (((hasDerivAt_id' z).sub_const y).div_const (2 * ε * s)).neg.congr_deriv (by ring)
      have h2 := (halfLineHeatKernel_hasDerivAt_x hε hs (x := z - y)).comp z
        ((hasDerivAt_id' z).sub_const y)
      change HasDerivAt (fun w ↦ halfLineHeatKernel ε (w - y) s) _ z at h2
      exact ((hk1.fun_mul (h2.congr_deriv (mul_one _))).mul_const (φ y)).congr_deriv
        (by dsimp only [K2]; ring))
  have hdxx : HasDerivAt (fun z ↦ deriv (fun w ↦ oddHeatSol ε φ w s) z)
      (∫ y : ℝ, K2 x s y * φ y) x :=
    hxx_diff.2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (h_dx z s hs).2.deriv)
  refine ⟨hdt.differentiableAt.hasDerivAt, (h_dx x s hs).2.differentiableAt.hasDerivAt,
    hdxx.differentiableAt.hasDerivAt, ?_⟩
  rw [hdt.deriv, hdxx.deriv, integral_const_mul]

private lemma oddHeatSol_continuousOn {ε T C A : ℝ} (hε : 0 < ε) (hT : 0 < T) (hC : 0 ≤ C)
    (hA : 0 ≤ A) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_bnd : ∀ y, |φ y| ≤ C * Real.exp (A * |y|)) :
    ContinuousOn (Function.uncurry (oddHeatSol ε φ)) (Ici 0 ×ˢ Icc 0 T) := by
  intro ⟨x₀, s₀⟩ ⟨_, hs₀⟩
  rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
  · rw [show Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T = (Ici 0 ×ˢ {0}) ∪ (Ici 0 ×ˢ Ioc 0 T) by
      rw [← prod_union]; congr 1; ext s; exact ⟨fun h ↦ h.1.eq_or_lt'.imp id (⟨·, h.2⟩),
        fun h ↦ h.elim (fun e ↦ ⟨e.ge, e ▸ hT.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩]
    have hval0 : Function.uncurry (oddHeatSol ε φ) (x₀, 0) = φ x₀ :=
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    have hc0 : ContinuousWithinAt (Function.uncurry (oddHeatSol ε φ)) (Ici 0 ×ˢ {0}) (x₀, 0) := by
      rw [ContinuousWithinAt, hval0]
      refine ((hφ_cont.continuousAt.comp continuousAt_fst).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with ⟨x, s⟩ ⟨_, hs⟩
      obtain rfl : s = 0 := hs; exact (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h).symm
    refine hc0.union ?_; rw [ContinuousWithinAt, hval0]
    obtain ⟨K, b, _, hb, hdom⟩ := heatKernel_dom_bound (A := A) hε one_pos le_rfl le_rfl
    let C' : ℝ := C * Real.exp (A * (|x₀| + 1))
    let F : ℝ × ℝ → ℝ → ℝ := fun p w ↦ halfLineHeatKernel ε w 1 * φ (p.1 - Real.sqrt p.2 * w)
    have hmem_box : Ioo (x₀ - 1) (x₀ + 1) ×ˢ Iio (1 : ℝ) ∈ 𝓝 (x₀, (0 : ℝ)) :=
      (isOpen_Ioo.prod isOpen_Iio).mem_nhds ⟨⟨by linarith, by linarith⟩, zero_lt_one⟩
    have hF_lim : Tendsto (fun p : ℝ × ℝ ↦ ∫ w : ℝ, F p w)
        (𝓝[Ici 0 ×ˢ Ioc 0 T] (x₀, 0)) (𝓝 (φ x₀)) := by
      refine (tendsto_integral_filter_of_dominated_convergence (F := F)
        (f := fun w ↦ halfLineHeatKernel ε w 1 * φ x₀) (fun w ↦ K * C' * Real.exp (-b * w ^ 2))
        (Eventually.of_forall fun p ↦ (((halfLineHeatKernel_continuous_y (x := 0) hε
          one_pos).congr fun w ↦ by simp [halfLineHeatKernel_neg_x]).mul (hφ_cont.comp
          (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable)
        ?_ ((integrable_exp_neg_mul_sq hb).const_mul _) ?_).trans_eq
        (by rw [integral_mul_const, halfLineHeatKernel_integral_eq_one hε one_pos, one_mul])
      · filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hmem_box]
          with ⟨x, s⟩ ⟨_, _⟩ ⟨hx, hs1⟩
        refine ae_of_all _ fun w ↦ ?_
        have harg : |x - Real.sqrt s * w| ≤ |x₀| + 1 + |w| := (abs_sub x _).trans (by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          linarith [abs_le_abs_add_one hx,
            mul_le_of_le_one_left (abs_nonneg w) (Real.sqrt_le_one.mpr hs1.le)])
        have hv : |φ (x - Real.sqrt s * w)| ≤ C' * Real.exp (A * |w|) :=
          (hφ_bnd _).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left harg hA)) hC).trans_eq
            (by dsimp only [C']; rw [mul_add, Real.exp_add]; ring)
        simpa [F, zero_sub, halfLineHeatKernel_neg_x] using halfLineHeatKernel_mul_abs_le (x := 0)
          (y := w) hε one_pos (by positivity : 0 ≤ C') hv (hdom 0 1 w (by simp) ⟨le_rfl, le_rfl⟩)
      · refine ae_of_all _ fun w ↦ tendsto_const_nhds.mul (hφ_cont.continuousAt.tendsto.comp ?_)
        have hc : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 - Real.sqrt p.2 * w) (x₀, 0) :=
          continuousAt_fst.sub ((continuousAt_snd.sqrt).mul continuousAt_const)
        simpa only [Real.sqrt_zero, zero_mul, sub_zero] using
          hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[Ici 0 ×ˢ Ioc 0 T] (x₀, 0) ≤ 𝓝 (x₀, 0))
    refine hF_lim.congr' ?_; filter_upwards [eventually_mem_nhdsWithin] with ⟨x, s⟩ ⟨_, hs⟩
    dsimp only [Function.uncurry, oddHeatSol, F]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h)]
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
    have hsub : (∫ y : ℝ, halfLineHeatKernel ε (x - y) s * φ y) =
        ∫ z : ℝ, halfLineHeatKernel ε z s * φ (x - z) := by
      rw [← integral_sub_left_eq_self (fun y ↦ halfLineHeatKernel ε (x - y) s * φ y) volume x]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp; rw [sub_sub_cancel])
    have h2 := MeasureTheory.Measure.integral_comp_mul_left
      (fun z : ℝ ↦ halfLineHeatKernel ε z s * φ (x - z)) (Real.sqrt s)
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hsq_pos)] at h2
    rw [hsub, show (∫ z : ℝ, halfLineHeatKernel ε z s * φ (x - z)) = Real.sqrt s * ∫ w : ℝ,
        halfLineHeatKernel ε (Real.sqrt s * w) s * φ (x - Real.sqrt s * w) by
      rw [h2, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul], ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only; rw [← mul_assoc, show Real.sqrt s * halfLineHeatKernel ε (Real.sqrt s * w) s =
        halfLineHeatKernel ε w 1 by
      rw [halfLineHeatKernel_def, halfLineHeatKernel_def, show -(Real.sqrt s * w) ^ 2 / (4 * ε * s)
        = -w ^ 2 / (4 * ε) by rw [mul_pow, Real.sq_sqrt hs.1.le]; field_simp [hε.ne', hs.1.ne'],
        Real.sqrt_mul (by positivity) s, mul_inv_rev, mul_one]
      field_simp [hsq_pos.ne', hε.ne', hs.1.ne', Real.pi_pos.ne']]
  · let S : Set (ℝ × ℝ) := Ioo (x₀ - 1) (x₀ + 1) ×ˢ Ioo (s₀ / 2) (s₀ + 1)
    have hS_mem : (x₀, s₀) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨K, b, _, hb, hdom⟩ := heatKernel_dom_bound (A := A) hε (by positivity : 0 < s₀ / 2)
      (by linarith : s₀ / 2 ≤ s₀ + 1) (by positivity : 0 ≤ |x₀| + 1)
    have hcont_S : Continuous (fun p : S ↦
        ∫ y : ℝ, halfLineHeatKernel ε (p.1.1 - y) p.1.2 * φ y) := by
      refine continuous_of_dominated (bound := fun y ↦ K * C * Real.exp (-b * y ^ 2))
        (fun p ↦ (oddHeatSol_integrable hε hC hφ_cont hφ_bnd p.1.1
          (by linarith [p.2.2.1, hs₀_pos])).aestronglyMeasurable)
        (fun ⟨⟨x, s⟩, hp⟩ ↦ ae_of_all _ fun y ↦ halfLineHeatKernel_mul_abs_le hε
          (by linarith [hp.2.1, hs₀_pos]) hC (hφ_bnd y) (hdom x s y (abs_le_abs_add_one hp.1)
            (Ioo_subset_Icc_self hp.2))) ((integrable_exp_neg_mul_sq hb).const_mul _)
        (ae_of_all _ fun y ↦ ?_)
      have hp_pos : ∀ p : S, 0 < 4 * Real.pi * ε * p.1.2 := fun p ↦
        mul_pos (by positivity) (by linarith [p.2.2.1, hs₀_pos])
      have hden_pos : ∀ p : S, 0 < 4 * ε * p.1.2 := fun p ↦
        mul_pos (by positivity) (by linarith [p.2.2.1, hs₀_pos])
      exact (((((continuous_const.mul (continuous_snd.comp
        continuous_subtype_val)).sqrt).inv₀ fun p ↦ (Real.sqrt_pos.mpr (hp_pos p)).ne').mul
        (Real.continuous_exp.comp (Continuous.div (((continuous_fst.comp
          continuous_subtype_val).sub continuous_const).pow 2).neg (continuous_const.mul
          (continuous_snd.comp continuous_subtype_val)) fun p ↦ (hden_pos p).ne'))).congr
        fun p ↦ (halfLineHeatKernel_def ε (p.1.1 - y) p.1.2).symm).mul continuous_const
    have hcw : ContinuousWithinAt
        (fun p : ℝ × ℝ ↦ ∫ y : ℝ, halfLineHeatKernel ε (p.1 - y) p.2 * φ y) S (x₀, s₀) :=
      (continuousWithinAt_iff_continuousAt_domRestrict _ hS_mem).mpr hcont_S.continuousAt
    have heq : ∀ p ∈ S, Function.uncurry (oddHeatSol ε φ) p =
        ∫ y : ℝ, halfLineHeatKernel ε (p.1 - y) p.2 * φ y := fun ⟨x, s⟩ hp ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (by linarith [hp.2.1, hs₀_pos]) (not_lt.mpr h)
    exact ((hcw.congr heq (heq (x₀, s₀) hS_mem)).continuousAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hS_mem)).continuousWithinAt

private def negOddTrunc (D : ℝ → ℝ → ℝ) (t₁ y : ℝ) : ℝ :=
  if 0 ≤ y then min (D y t₁) 0 else -min (D (-y) t₁) 0

private lemma negOddTrunc_spec {D : ℝ → ℝ → ℝ} {C A t₁ : ℝ} (hC : 0 ≤ C)
    (hcont : ContinuousOn (fun y ↦ D y t₁) (Ici 0)) (hbc : 0 ≤ D 0 t₁)
    (hD_bnd : ∀ x > 0, |D x t₁| ≤ C * Real.exp (A * x)) :
    Continuous (negOddTrunc D t₁) ∧ (∀ y, negOddTrunc D t₁ (-y) = -negOddTrunc D t₁ y) ∧
      (∀ y, |negOddTrunc D t₁ y| ≤ C * Real.exp (A * |y|)) := by
  have h_nn : ∀ z ≥ 0, |min (D z t₁) 0| ≤ C * Real.exp (A * z) := fun z hz ↦
    (eq_or_lt_of_le hz).elim (fun h ↦ by subst h; rw [min_eq_right hbc, abs_zero]; positivity)
      fun hz_pos ↦ (abs_le.mpr ⟨le_min (neg_abs_le _) (neg_nonpos.mpr (abs_nonneg _)),
        (min_le_right _ _).trans (abs_nonneg _)⟩).trans (hD_bnd z hz_pos)
  refine ⟨continuous_if_le continuous_const continuous_id (hcont.inf continuousOn_const)
    ((hcont.comp continuous_neg.continuousOn fun y hy ↦ by
      change y ≤ 0 at hy; simp only [mem_Ici]; linarith).inf continuousOn_const).neg
    (fun y hy ↦ by obtain rfl : y = 0 := (by linarith); simp [min_eq_right hbc]), ?_, ?_⟩
  · intro y; dsimp only [negOddTrunc]; split_ifs with hy1 hy2
    · obtain rfl : y = 0 := (by linarith); simp [min_eq_right hbc]
    all_goals first | (simp; done) | linarith
  · intro y; dsimp only [negOddTrunc]; split_ifs with hy
    · rw [abs_of_nonneg hy]; exact h_nn y hy
    · rw [abs_neg, abs_of_nonpos (not_le.mp hy).le]; exact h_nn (-y) (by linarith)

/-- **Half-line Dirichlet corner nonnegativity**: if `D_t = ε D_{xx}` on `(0, ∞) × (0, T]`,
`D` is continuous on `[0, ∞) × (0, T]`, `|D| ≤ C exp(A x)`, `D(0, t) ≥ 0`, and
`liminf_{t → 0^+} D(x, t) ≥ 0`, then `D ≥ 0`. -/
theorem heat_dirichlet_corner_nonneg {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {D : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry D) (Ici 0 ×ˢ Ioc 0 T))
    (hpde : ∀ x > 0, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s ↦ D x s) (deriv (fun s ↦ D x s) t) t ∧
      HasDerivAt (fun z ↦ D z t) (deriv (fun z ↦ D z t) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ D w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ D w t) z) x) x ∧
      deriv (fun s ↦ D x s) t = ε * deriv (fun z ↦ deriv (fun w ↦ D w t) z) x)
    (hgrowth : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ x > 0, ∀ t ∈ Ioc 0 T, |D x t| ≤ C * Real.exp (A * x))
    (hbc : ∀ t ∈ Ioc 0 T, 0 ≤ D 0 t)
    (hinit : ∀ x > 0, ∀ η > 0, ∀ᶠ t in 𝓝[>] 0, 0 ≤ D x t + η) :
    ∀ x ≥ 0, ∀ t ∈ Ioc 0 T, 0 ≤ D x t := by
  intro x₀ hx₀ t₀ ht₀; rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos; · exact hbc t₀ ht₀
  obtain ⟨C, A, hC, hA, hD_bnd⟩ := hgrowth
  have hneg_spec : ∀ t₁ ∈ Ioc 0 T, Continuous (negOddTrunc D t₁) ∧
      (∀ y, negOddTrunc D t₁ (-y) = -negOddTrunc D t₁ y) ∧
      (∀ y, |negOddTrunc D t₁ y| ≤ C * Real.exp (A * |y|)) := fun t₁ ht₁ ↦
    negOddTrunc_spec hC (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy, ht₁⟩) (hbc t₁ ht₁) (fun x hx ↦ hD_bnd x hx t₁ ht₁)
  have hlower : ∀ t₁ ∈ Ioo 0 t₀, oddHeatSol ε (negOddTrunc D t₁) x₀ (t₀ - t₁) ≤ D x₀ t₀ := by
    intro t₁ ht₁; obtain ⟨hφ_cont, hφ_odd, hφ_bnd⟩ := hneg_spec t₁ ⟨ht₁.1, ht₁.2.le.trans ht₀.2⟩
    let u : ℝ → ℝ → ℝ := fun x t ↦ oddHeatSol ε (negOddTrunc D t₁) x (t - t₁)
    let W : ℝ → ℝ → ℝ := fun x t ↦ D x t - u x t
    have hW_cont : ContinuousOn (Function.uncurry W) (Ici 0 ×ˢ Icc t₁ t₀) :=
      (hcont.mono (prod_mono Subset.rfl fun t (ht : t ∈ Icc t₁ t₀) ↦
        ⟨ht₁.1.trans_le ht.1, ht.2.trans ht₀.2⟩)).sub ((oddHeatSol_continuousOn hε hT hC hA
          hφ_cont hφ_bnd).comp (continuousOn_fst.prodMk (continuousOn_snd.fun_sub
          continuousOn_const)) fun ⟨_, t⟩ ⟨hx, ht⟩ ↦
            ⟨hx, sub_nonneg.mpr ht.1, by linarith [ht.2, ht₀.2, ht₁.1]⟩)
    refine sub_nonneg.mp (parabolic_interior_comparison_nonneg (c := 0) hε hT ht₁.1.le ht₀.2
      le_rfl hW_cont (fun x hx t ht ↦ ?_) ⟨C + Real.sqrt 2 * C * Real.exp (2 * ε * T * A ^ 2), A,
        by positivity, hA, fun x hx t ht ↦ ?_⟩ (fun x hx ↦ ?_) (fun t ht δ _ hδ _ _ _ ↦ ?_)
      x₀ hx₀ t₀ ⟨ht₁.2.le, le_rfl⟩)
    · have ht_Ioc : t ∈ Ioc 0 T := ⟨ht₁.1.trans ht.1, ht.2.trans ht₀.2⟩
      obtain ⟨hDt, hDx, hDxx, hDeq⟩ := hpde x hx t ht_Ioc
      obtain ⟨hut_s, hux, huxx, hueq⟩ := oddHeatSol_heat hε hC hφ_cont hφ_bnd x (t - t₁)
        (sub_pos.mpr ht.1)
      have hut : HasDerivAt (fun s ↦ u x s)
          (deriv (fun r ↦ oddHeatSol ε (negOddTrunc D t₁) x r) (t - t₁)) t := by
        dsimp only [u]; simpa [Function.comp_def] using
          (hut_s.comp t ((hasDerivAt_id t).sub_const t₁)).congr_deriv (by ring)
      have hWxx := (hDxx.fun_sub huxx).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦ ((hpde z hz t ht_Ioc).2.1.fun_sub
          (oddHeatSol_heat hε hC hφ_cont hφ_bnd z (t - t₁) (sub_pos.mpr ht.1)).2.1).deriv)
      have hWt := hDt.fun_sub hut; have hWx := hDx.fun_sub hux
      refine ⟨hWt.differentiableAt.hasDerivAt, hWx.differentiableAt.hasDerivAt,
        hWxx.differentiableAt.hasDerivAt, by rw [hWt.deriv, hWxx.deriv, hDeq, hueq]; linarith⟩
    · have ht_Ioc : t ∈ Ioc 0 T := ⟨ht₁.1.trans_le ht.1, ht.2.trans ht₀.2⟩
      have hD_low : -D x t ≤ C * Real.exp (A * x) := (eq_or_lt_of_le hx).elim
        (fun h ↦ by subst h; linarith [hbc t ht_Ioc, mul_nonneg hC (Real.exp_pos (A * 0)).le])
        fun hx_pos ↦ (neg_le_abs _).trans (hD_bnd x hx_pos t ht_Ioc)
      have h_u := (le_abs_self _).trans (oddHeatSol_abs_le hε hT hC hA hφ_cont hφ_bnd hx
        ⟨sub_nonneg.mpr ht.1, by linarith [ht.2, ht₀.2, ht₁.1]⟩)
      dsimp only [W]; rw [add_mul]; linarith
    · dsimp only [W, u, oddHeatSol, negOddTrunc]
      rw [sub_self, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd hx h]; linarith [min_le_left (D x t₁) 0]
    · have hpsi0 : 0 < barrierPsi ε T 0 t := Real.exp_pos _
      dsimp only [W, u] at *; rw [oddHeatSol_zero hφ_odd (sub_nonneg.mpr ht.1.le), sub_zero] at *
      linarith [hbc t ⟨ht₁.1.trans ht.1, ht.2.trans ht₀.2⟩, mul_pos hδ hpsi0]
  let G : ℝ → ℝ → ℝ := fun t₁ y ↦ halfLineHeatKernel ε (x₀ - y) (t₀ - t₁) * negOddTrunc D t₁ y
  have hG_tendsto : Tendsto (fun t₁ ↦ ∫ y : ℝ, G t₁ y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hs_mem : ∀ᶠ t₁ in 𝓝[>] (0 : ℝ), t₁ ∈ Ioo 0 (t₀ / 2) := mem_nhdsWithin.mpr
      ⟨Iio (t₀ / 2), isOpen_Iio, mem_Iio.mpr (by linarith [ht₀.1]), fun t ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    let hn : ∀ t₁ ∈ Ioo 0 (t₀ / 2), t₁ ∈ Ioc 0 T :=
      fun t₁ ht₁ ↦ ⟨ht₁.1, by linarith [ht₁.2, ht₀.1, ht₀.2]⟩
    obtain ⟨K, b, _, hb, hdom⟩ := heatKernel_dom_bound (A := A) hε
      (by linarith [ht₀.1] : 0 < t₀ / 2) (by linarith [ht₀.1] : t₀ / 2 ≤ t₀) (abs_nonneg x₀)
    refine (tendsto_integral_filter_of_dominated_convergence (F := G) (f := fun _ ↦ (0 : ℝ))
      (fun y ↦ K * C * Real.exp (-b * y ^ 2))
      (hs_mem.mono fun t₁ ht₁ ↦ ((halfLineHeatKernel_continuous_y hε
        (by linarith [ht₁.2, ht₀.1])).mul (hneg_spec t₁ (hn t₁ ht₁)).1).aestronglyMeasurable)
      (hs_mem.mono fun t₁ ht₁ ↦ ae_of_all _ fun y ↦ halfLineHeatKernel_mul_abs_le hε
        (by linarith [ht₁.2, ht₀.1]) hC ((hneg_spec t₁ (hn t₁ ht₁)).2.2 y)
        (hdom x₀ (t₀ - t₁) y le_rfl ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩))
      ((integrable_exp_neg_mul_sq hb).const_mul _) ?_).trans_eq (by simp)
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ y : ℝ ∂volume, y ≠ 0)] with y hy
    have hmin_lim : ∀ z > 0, Tendsto (fun t₁ ↦ min (D z t₁) 0) (𝓝[>] 0) (𝓝 0) := fun z hz ↦
      Metric.tendsto_nhds.mpr fun η hη ↦ (hinit z hz (η / 2) (by positivity)).mono fun t₁ ht₁ ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonpos (min_le_right _ _)]
        linarith [le_min (by linarith : -(η / 2) ≤ D z t₁) (by linarith : -(η / 2) ≤ (0 : ℝ))]
    have hφ_lim : Tendsto (fun t₁ ↦ negOddTrunc D t₁ y) (𝓝[>] 0) (𝓝 0) := by
      rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
      · simp only [negOddTrunc, not_le.mpr hy_neg, ↓reduceIte]
        simpa using (hmin_lim (-y) (by linarith)).neg
      · simp only [negOddTrunc, hy_pos.le, ↓reduceIte]; exact hmin_lim y hy_pos
    have ht_lim : Tendsto (fun t₁ : ℝ ↦ t₀ - t₁) (𝓝[>] 0) (𝓝 (t₀ - 0)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at ht_lim
    simpa [G] using ((halfLineHeatKernel_hasDerivAt_s (x := x₀ - y)
      hε ht₀.1).continuousAt.tendsto.comp ht_lim).mul hφ_lim
  have hmem0 : Ioo 0 t₀ ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio t₀, isOpen_Iio, mem_Iio.mpr ht₀.1, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  refine le_of_tendsto hG_tendsto ?_; filter_upwards [hmem0] with t₁ ht₁
  simpa [oddHeatSol, not_le.mpr (sub_pos.mpr ht₁.2)] using hlower t₁ ht₁

/-! ### 3. Interior semiconcavity for Burgers (`viscousBurgers_semiconcave_interior`) -/

private lemma isOpen_quarterPlane : IsOpen quarterPlane := by
  rw [show quarterPlane = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} from Set.ext fun ⟨_, _⟩ ↦
    mem_quarterPlane_iff]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)

private lemma hasDerivAt_fst_of_diff {Φ : ℝ × ℝ → ℝ} {x t : ℝ} (hΦ : DifferentiableAt ℝ Φ (x, t)) :
    HasDerivAt (fun z ↦ Φ (z, t)) (fderiv ℝ Φ (x, t) (1, 0)) x :=
  hΦ.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

private lemma hopfCole_z_pde {ε : ℝ} (_hε : 0 < ε) {w : ℝ → ℝ → ℝ}
    (hw_c4 : ContDiffOn ℝ 4 (Function.uncurry w) quarterPlane)
    (hw_pos : ∀ x t, (x, t) ∈ quarterPlane → 0 < w x t)
    (hheat : ∀ x t, (x, t) ∈ quarterPlane →
      deriv (fun s ↦ w x s) t = ε * deriv (fun z ↦ deriv (fun y ↦ w y t) z) x) :
    let P : ℝ × ℝ → ℝ := Function.uncurry (hopfColeVelocity ε w)
    let Z : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ P q (1, 0)
    ∀ x t, (x, t) ∈ quarterPlane →
      ContDiffAt ℝ 2 Z (x, t) ∧ HasDerivAt (fun z ↦ hopfColeVelocity ε w z t) (Z (x, t)) x ∧
      HasDerivAt (fun s ↦ Z (x, s)) (deriv (fun s ↦ Z (x, s)) t) t ∧
      HasDerivAt (fun z ↦ Z (z, t)) (deriv (fun z ↦ Z (z, t)) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun y ↦ Z (y, t)) z)
        (deriv (fun z ↦ deriv (fun y ↦ Z (y, t)) z) x) x ∧
      deriv (fun s ↦ Z (x, s)) t + hopfColeVelocity ε w x t * deriv (fun z ↦ Z (z, t)) x +
        Z (x, t) ^ 2 = ε * deriv (fun z ↦ deriv (fun y ↦ Z (y, t)) z) x := by
  intro P Z; let W := Function.uncurry w; let Wx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ W q (1, 0)
  have hW_c4 : ∀ q ∈ quarterPlane, ContDiffAt ℝ 4 W q :=
    fun q hq ↦ hw_c4.contDiffAt (isOpen_quarterPlane.mem_nhds hq)
  have hP_c3 : ∀ q ∈ quarterPlane, ContDiffAt ℝ 3 P q := fun ⟨x, t⟩ hq ↦ by
    have hWx : ContDiffAt ℝ 3 Wx (x, t) :=
      ((hW_c4 (x, t) hq).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hP_eq : P =ᶠ[𝓝 (x, t)] fun q ↦ ((-2 * ε) • Wx q) / W q := by
      filter_upwards [isOpen_quarterPlane.mem_nhds hq] with ⟨z, s⟩ hzs
      have hd := hasDerivAt_fst_of_diff ((hW_c4 (z, s) hzs).differentiableAt (by norm_num))
      dsimp only [P, Wx, W, Function.uncurry] at hd ⊢; rw [hopfColeVelocity_def, hd.deriv]; simp
    exact ((hWx.const_smul (-2 * ε)).div ((hW_c4 (x, t) hq).of_le (by norm_num))
      (hw_pos x t hq).ne').congr_of_eventuallyEq hP_eq
  have hZ_c2 : ∀ q ∈ quarterPlane, ContDiffAt ℝ 2 Z q :=
    fun q hq ↦ ((hP_c3 q hq).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hburg := (hopfCole_heat_to_viscousBurgers_and_parabolic (k := 0) (c := 0) (j := 0)
    isOpen_quarterPlane (hw_c4.of_le (by norm_num)) hw_pos hheat).1
  intro x t hq; obtain ⟨hx_pos, ht_pos⟩ := mem_quarterPlane_iff.mp hq
  let hZd := (hZ_c2 (x, t) hq).differentiableAt (by norm_num)
  have hPx : HasDerivAt (fun z ↦ hopfColeVelocity ε w z t) (Z (x, t)) x :=
    hasDerivAt_fst_of_diff ((hP_c3 (x, t) hq).differentiableAt (by norm_num))
  have h01 : HasDerivAt (fun s ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have hZt := (hZd.hasFDerivAt.comp_hasDerivAt t h01).differentiableAt.hasDerivAt
  have hZx := (hasDerivAt_fst_of_diff hZd).differentiableAt.hasDerivAt
  have hZxx : HasDerivAt (fun z ↦ deriv (fun y ↦ Z (y, t)) z)
      (deriv (fun z ↦ deriv (fun y ↦ Z (y, t)) z) x) x :=
    ((hasDerivAt_fst_of_diff (((((hZ_c2 (x, t) hq).fderiv_right (by norm_num)).clm_apply
      contDiffAt_const) : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ Z q (1, 0)) (x, t)).differentiableAt
      (by norm_num))).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx_pos) fun z hz ↦
        (hasDerivAt_fst_of_diff ((hZ_c2 (z, t) ⟨hz, ht_pos⟩).differentiableAt
          (by norm_num))).deriv)).differentiableAt.hasDerivAt
  have hpde : deriv (fun s ↦ Z (x, s)) t + hopfColeVelocity ε w x t * deriv (fun z ↦ Z (z, t)) x +
      Z (x, t) ^ 2 = ε * deriv (fun z ↦ deriv (fun y ↦ Z (y, t)) z) x := by
    have hmix := mixed_partials_symm_of_contDiffAt ((hP_c3 (x, t) hq).of_le (by norm_num))
    have hPs_eq : (fun s ↦ deriv (fun z ↦ P (z, s)) x) =ᶠ[𝓝 t] fun s ↦ Z (x, s) :=
      Eventually.mono (Ioi_mem_nhds ht_pos) fun s hs ↦
        (hasDerivAt_fst_of_diff ((hP_c3 (x, s) ⟨hx_pos, hs⟩).differentiableAt (by norm_num))).deriv
    have hPt_dx : HasDerivAt (fun z ↦ deriv (fun s ↦ P (z, s)) t) (deriv (fun s ↦ Z (x, s)) t) x :=
      by have h1 := hmix.1.differentiableAt.hasDerivAt; rwa [hmix.2.2, hPs_eq.deriv_eq] at h1
    have hPz : ∀ y > 0, deriv (fun r ↦ hopfColeVelocity ε w r t) y = Z (y, t) := fun y hy ↦
      (hasDerivAt_fst_of_diff ((hP_c3 (y, t) ⟨hy, ht_pos⟩).differentiableAt (by norm_num))).deriv
    have hev : (fun z ↦ deriv (fun s ↦ P (z, s)) t + hopfColeVelocity ε w z t * Z (z, t)) =ᶠ[𝓝 x]
        fun z ↦ ε * deriv (fun y ↦ Z (y, t)) z :=
      Eventually.mono (Ioi_mem_nhds hx_pos) fun z hz ↦ by
        have hbz := (hburg z t ⟨hz, ht_pos⟩).2.2.2
        rwa [hPz z hz, EventuallyEq.deriv_eq (Eventually.mono (Ioi_mem_nhds hz) hPz)] at hbz
    linarith [((hPt_dx.fun_add (hPx.fun_mul hZx)).congr_of_eventuallyEq hev.symm).unique
      (hZxx.const_mul ε), show Z (x, t) ^ 2 = Z (x, t) * Z (x, t) by ring]
  exact ⟨hZ_c2 (x, t) hq, hPx, hZt, hZx, hZxx, hpde⟩

private lemma semiconcave_point_algebra {ε r t₀ M η₁ ηx ηxx ηt Z₁ Zx Zxx Zt p₁ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 0 < r) (_ht₀ : 0 < t₀) (hM : 0 ≤ M)
    (hη_nn : 0 ≤ η₁) (hη_le1 : η₁ ≤ 1) (hη_ne : η₁ ≠ 0) (hZ₁_pos : 0 < Z₁)
    (hηt_nn : 0 ≤ ηt) (hηt_le : ηt ≤ 2 / t₀) (hηx_abs : |ηx| ≤ 2 / r)
    (hηxx_nn : 0 ≤ -ηxx) (hηxx_le : -ηxx ≤ 2 / r ^ 2) (hp_abs : |p₁| ≤ M)
    (hWx0 : 2 * η₁ * ηx * Z₁ + η₁ ^ 2 * Zx = 0)
    (hWxx : 2 * ηx ^ 2 * Z₁ + 2 * η₁ * ηxx * Z₁ + 4 * η₁ * ηx * Zx + η₁ ^ 2 * Zxx ≤ 0)
    (hWt : 0 ≤ 2 * η₁ * ηt * Z₁ + η₁ ^ 2 * Zt) (hZpde : Zt + p₁ * Zx + Z₁ ^ 2 = ε * Zxx) :
    η₁ ^ 2 * Z₁ ≤ 4 / t₀ + 4 * M / r + 32 / r ^ 2 := by
  have hZx_eq : η₁ * Zx = -2 * ηx * Z₁ := by
    linarith [(mul_eq_zero.mp (by linarith : η₁ * (η₁ * Zx + 2 * ηx * Z₁) = 0)).resolve_left hη_ne]
  have hid : (2 * η₁ * ηt * Z₁ + η₁ ^ 2 * Zt) -
      ε * (2 * ηx ^ 2 * Z₁ + 2 * η₁ * ηxx * Z₁ + 4 * η₁ * ηx * Zx + η₁ ^ 2 * Zxx) = Z₁ *
      ((2 * η₁ * ηt + 2 * η₁ * p₁ * ηx + 6 * ε * ηx ^ 2 - 2 * ε * η₁ * ηxx) - η₁ ^ 2 * Z₁) := by
    rw [show Zt = ε * Zxx - (Z₁ * Z₁ + p₁ * Zx) by linarith]
    calc _ = -η₁ ^ 2 * Z₁ ^ 2 - η₁ * p₁ * (η₁ * Zx) + (2 * η₁ * ηt - 2 * ε * ηx ^ 2 -
          2 * ε * η₁ * ηxx) * Z₁ - 4 * ε * ηx * (η₁ * Zx) := by ring
      _ = _ := by rw [hZx_eq]; ring
  have hW_ineq := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (hid ▸ sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hε0 hWxx) hWt)) hZ₁_pos)
  have h1 : 2 * η₁ * ηt ≤ 4 / t₀ := (mul_le_mul (by linarith) hηt_le hηt_nn zero_le_two).trans_eq
    (by ring)
  have h2 : 2 * η₁ * p₁ * ηx ≤ 4 * M / r := ((le_abs_self _).trans_eq (by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hη_nn])).trans
    ((by gcongr : 2 * η₁ * |p₁| * |ηx| ≤ 2 * 1 * M * (2 / r)).trans_eq (by ring))
  have h3 : 6 * ε * ηx ^ 2 ≤ 24 / r ^ 2 := by
    have hsq : ηx ^ 2 ≤ (2 / r) ^ 2 := by rw [← sq_abs ηx]; gcongr
    exact (by gcongr : 6 * ε * ηx ^ 2 ≤ 6 * 1 * (2 / r) ^ 2).trans_eq (by ring)
  have h4 : -(2 * ε * η₁ * ηxx) ≤ 4 / r ^ 2 := (show -(2 * ε * η₁ * ηxx) = 2 * ε * η₁ * (-ηxx) by
    ring) ▸ (mul_le_mul (by nlinarith) hηxx_le hηxx_nn zero_le_two).trans_eq (by ring)
  linarith [show (0 : ℝ) ≤ 4 / r ^ 2 by positivity,
    show 24 / r ^ 2 + 4 / r ^ 2 + 4 / r ^ 2 = 32 / r ^ 2 by ring]

private def scPhi (x₀ r z : ℝ) : ℝ := (r ^ 2 - (z - x₀) ^ 2) / r ^ 2
private def scPsi (t₀ s : ℝ) : ℝ := (s - t₀ / 2) / (t₀ / 2)

private lemma scPhi_hasDerivAt (x₀ r z : ℝ) : HasDerivAt (scPhi x₀ r) (-2 * (z - x₀) / r ^ 2) z :=
  ((((hasDerivAt_id' z).sub_const x₀).pow 2).const_sub (r ^ 2)).div_const (r ^ 2) |>.congr_deriv
    (by ring)

private lemma scPhi_bnd {x₀ r z : ℝ} (hr : 0 < r) (hz : z ∈ Icc (x₀ - r) (x₀ + r)) :
    0 ≤ scPhi x₀ r z ∧ scPhi x₀ r z ≤ 1 ∧ |-2 * (z - x₀) / r ^ 2| ≤ 2 / r := by
  have hzx : |z - x₀| ≤ r := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsq : (z - x₀) ^ 2 ≤ r ^ 2 := by rw [← sq_abs (z - x₀)]; gcongr
  refine ⟨div_nonneg (sub_nonneg.mpr hsq) (sq_nonneg r),
    (div_le_one (sq_pos_of_pos hr)).mpr (by linarith [sq_nonneg (z - x₀)]), ?_⟩
  rw [abs_div, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos (sq_pos_of_pos hr),
    div_le_iff₀ (sq_pos_of_pos hr), show (2 / r) * r ^ 2 = 2 * r by field_simp [hr.ne']]; linarith

private lemma semiconcave_box_max_pt_le {ε x₀ r t₀ M x₁ t₁ : ℝ}
    (hε : ε ∈ Ioo 0 1) (hr : 0 < r) (ht₀ : 0 < t₀) (hM : 0 ≤ M) {p : ℝ → ℝ → ℝ}
    {Z : ℝ × ℝ → ℝ} (hp_bnd : |p x₁ t₁| ≤ M)
    (hZ_pde : ∀ x ∈ Icc (x₀ - r) (x₀ + r), ∀ t ∈ Icc (t₀ / 2) t₀,
      HasDerivAt (fun s ↦ Z (x, s)) (deriv (fun s ↦ Z (x, s)) t) t ∧
      HasDerivAt (fun z ↦ Z (z, t)) (deriv (fun z ↦ Z (z, t)) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun y ↦ Z (y, t)) z)
        (deriv (fun z ↦ deriv (fun y ↦ Z (y, t)) z) x) x ∧
      deriv (fun s ↦ Z (x, s)) t + p x t * deriv (fun z ↦ Z (z, t)) x + Z (x, t) ^ 2 =
        ε * deriv (fun z ↦ deriv (fun y ↦ Z (y, t)) z) x)
    (hx₁ : x₁ ∈ Icc (x₀ - r) (x₀ + r)) (ht₁ : t₁ ∈ Icc (t₀ / 2) t₀)
    (hmax : ∀ z s, z ∈ Icc (x₀ - r) (x₀ + r) → s ∈ Icc (t₀ / 2) t₀ →
      (scPhi x₀ r z * scPsi t₀ s) ^ 2 * Z (z, s) ≤
        (scPhi x₀ r x₁ * scPsi t₀ t₁) ^ 2 * Z (x₁, t₁)) :
    (scPhi x₀ r x₁ * scPsi t₀ t₁) ^ 2 * Z (x₁, t₁) ≤ 4 / t₀ + 4 * M / r + 32 / r ^ 2 := by
  let η₁ := scPhi x₀ r x₁ * scPsi t₀ t₁
  rcases le_or_gt (η₁ ^ 2 * Z (x₁, t₁)) 0 with hle0 | hpos0; · exact hle0.trans (by positivity)
  have hφ := scPhi_bnd hr hx₁
  have hψ : 0 ≤ scPsi t₀ t₁ ∧ scPsi t₀ t₁ ≤ 1 := ⟨div_nonneg (by linarith [ht₁.1])
    (by positivity), (div_le_one (by positivity)).mpr (by linarith [ht₁.2])⟩
  have hη_nn : 0 ≤ η₁ := mul_nonneg hφ.1 hψ.1
  have hη_le1 : η₁ ≤ 1 := (mul_le_mul hφ.2.1 hψ.2 hψ.1 zero_le_one).trans_eq (one_mul 1)
  have hη_ne : η₁ ≠ 0 := fun h ↦ by rw [h] at hpos0; simp at hpos0
  have hZ₁_pos : 0 < Z (x₁, t₁) := pos_of_mul_pos_right hpos0 (sq_nonneg η₁)
  have hx₁_Ioo : x₁ ∈ Ioo (x₀ - r) (x₀ + r) :=
    ⟨lt_of_le_of_ne hx₁.1 fun h ↦ hη_ne (by dsimp only [η₁, scPhi]; rw [← h]; ring),
     lt_of_le_of_ne hx₁.2 fun h ↦ hη_ne (by dsimp only [η₁, scPhi]; rw [h]; ring)⟩
  have ht₁_gt : t₀ / 2 < t₁ := lt_of_le_of_ne ht₁.1 fun h ↦
    hη_ne (by dsimp only [η₁, scPsi]; rw [← h, sub_self, zero_div, mul_zero])
  obtain ⟨hZt_d, hZx_d, hZxx_d, hZpde⟩ := hZ_pde x₁ hx₁ t₁ ht₁
  let ηx : ℝ → ℝ := fun z ↦ scPhi x₀ r z * scPsi t₀ t₁
  let g : ℝ → ℝ := fun z ↦ 2 * ηx z * ((-2 * (z - x₀) / r ^ 2) * scPsi t₀ t₁) * Z (z, t₁) +
    ηx z ^ 2 * deriv (fun y ↦ Z (y, t₁)) z
  have hφ_dd : ∀ z, HasDerivAt (fun y ↦ -2 * (y - x₀) / r ^ 2) (-2 / r ^ 2) z := fun z ↦
    ((((hasDerivAt_id' z).sub_const x₀).const_mul (-2)).div_const (r ^ 2)).congr_deriv (by ring)
  have hη_dx : ∀ z, HasDerivAt ηx ((-2 * (z - x₀) / r ^ 2) * scPsi t₀ t₁) z :=
    fun z ↦ (scPhi_hasDerivAt x₀ r z).mul_const (scPsi t₀ t₁)
  have hfg : ∀ z ∈ Ioo (x₀ - r) (x₀ + r), HasDerivAt (fun y ↦ ηx y ^ 2 * Z (y, t₁)) (g z) z :=
    fun z hz ↦ ((((hη_dx z).pow 2).fun_mul
      (hZ_pde z (Ioo_subset_Icc_self hz) t₁ ht₁).2.1)).congr_deriv
      (by dsimp only [g, ηx]; simp only [Nat.cast_ofNat, Pi.pow_apply]; ring)
  have h1 : HasDerivAt (fun z ↦ 2 * ηx z * ((-2 * (z - x₀) / r ^ 2) * scPsi t₀ t₁) * Z (z, t₁))
      (2 * ((-2 * (x₁ - x₀) / r ^ 2) * scPsi t₀ t₁) * ((-2 * (x₁ - x₀) / r ^ 2) * scPsi t₀ t₁) *
        Z (x₁, t₁) + 2 * η₁ * ((-2 / r ^ 2) * scPsi t₀ t₁) * Z (x₁, t₁) +
        2 * η₁ * ((-2 * (x₁ - x₀) / r ^ 2) * scPsi t₀ t₁) * deriv (fun z ↦ Z (z, t₁)) x₁) x₁ :=
    ((((hη_dx x₁).const_mul 2).fun_mul ((hφ_dd x₁).mul_const (scPsi t₀ t₁))).fun_mul
      hZx_d).congr_deriv (by dsimp only [η₁, ηx]; ring)
  have h2 : HasDerivAt (fun z ↦ ηx z ^ 2 * deriv (fun y ↦ Z (y, t₁)) z)
      (2 * η₁ * ((-2 * (x₁ - x₀) / r ^ 2) * scPsi t₀ t₁) * deriv (fun z ↦ Z (z, t₁)) x₁ +
        η₁ ^ 2 * deriv (fun z ↦ deriv (fun y ↦ Z (y, t₁)) z) x₁) x₁ :=
    (((hη_dx x₁).pow 2).fun_mul hZxx_d).congr_deriv
      (by dsimp only [η₁, ηx]; simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one])
  have hg_d : HasDerivAt g (2 * ((-2 * (x₁ - x₀) / r ^ 2) * scPsi t₀ t₁) ^ 2 * Z (x₁, t₁) +
        2 * η₁ * ((-2 / r ^ 2) * scPsi t₀ t₁) * Z (x₁, t₁) +
        4 * η₁ * ((-2 * (x₁ - x₀) / r ^ 2) * scPsi t₀ t₁) * deriv (fun z ↦ Z (z, t₁)) x₁ +
        η₁ ^ 2 * deriv (fun z ↦ deriv (fun y ↦ Z (y, t₁)) z) x₁) x₁ :=
    (h1.fun_add h2).congr_deriv (by ring)
  have hWx_pair := hasDerivAt_second_nonneg_of_isMinOn
    (f := fun z ↦ -(ηx z ^ 2 * Z (z, t₁))) (g := -g) hx₁_Ioo
    (fun z hz ↦ neg_le_neg (show ηx z ^ 2 * Z (z, t₁) ≤ ηx x₁ ^ 2 * Z (x₁, t₁) from
      hmax z t₁ hz ht₁)) (fun z hz ↦ (hfg z hz).neg) hg_d.neg
  have hWx0 : g x₁ = 0 := neg_eq_zero.mp hWx_pair.1
  have hWxx := neg_nonneg.mp hWx_pair.2
  have hW_dt : HasDerivAt (fun s ↦ (scPhi x₀ r x₁ * scPsi t₀ s) ^ 2 * Z (x₁, s))
      (2 * η₁ * (scPhi x₀ r x₁ * (2 / t₀)) * Z (x₁, t₁) +
        η₁ ^ 2 * deriv (fun s ↦ Z (x₁, s)) t₁) t₁ :=
    (((((((hasDerivAt_id' t₁).sub_const (t₀ / 2)).div_const (t₀ / 2)).congr_deriv
      (by field_simp [ht₀.ne']) : HasDerivAt (scPsi t₀) (2 / t₀) t₁).const_mul
      (scPhi x₀ r x₁)).pow 2).fun_mul hZt_d).congr_deriv (by
        dsimp only [η₁, scPsi]; simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one])
  have hWt := neg_nonpos.mp (hasDerivAt_nonpos_of_isMinOn_Icc_right
    (g := fun s ↦ -((scPhi x₀ r x₁ * scPsi t₀ s) ^ 2 * Z (x₁, s))) ht₁_gt ht₁.2
    (fun s hs ↦ neg_le_neg (show (scPhi x₀ r x₁ * scPsi t₀ s) ^ 2 * Z (x₁, s) ≤
      (scPhi x₀ r x₁ * scPsi t₀ t₁) ^ 2 * Z (x₁, t₁) from hmax x₁ s hx₁ hs)) hW_dt.neg)
  have hηx_abs : |(-2 * (x₁ - x₀) / r ^ 2) * scPsi t₀ t₁| ≤ 2 / r := by
    rw [abs_mul, abs_of_nonneg hψ.1]
    exact (mul_le_mul hφ.2.2 hψ.2 hψ.1 (by positivity)).trans_eq (mul_one _)
  have hηxx_eq : -((-2 / r ^ 2) * scPsi t₀ t₁) = (2 / r ^ 2) * scPsi t₀ t₁ := by ring
  exact semiconcave_point_algebra hε.1.le hε.2.le hr ht₀ hM hη_nn hη_le1 hη_ne hZ₁_pos
    (mul_nonneg hφ.1 (by positivity)) ((mul_le_mul_of_nonneg_right hφ.2.1
    (by positivity)).trans_eq (one_mul _)) hηx_abs (hηxx_eq.symm ▸ mul_nonneg (by positivity) hψ.1)
    (hηxx_eq.symm ▸ (mul_le_mul_of_nonneg_left hψ.2 (by positivity)).trans_eq (mul_one _))
    hp_bnd hWx0 hWxx hWt hZpde

/-- **Interior Oleinik/Bernstein semiconcavity for Hopf–Cole viscous Burgers velocity**: for
`ε ∈ (0, 1)` and positive `C^4` heat `w` on `quarterPlane` with `|p^ε| ≤ M` on
`[x₀ - r, x₀ + r] × [t₀ / 2, t₀]` (`0 < r < x₀`, `0 < t₀`), `(U^ε)_x = p^ε`, `p^ε(·, t₀)` is
differentiable on `(x₀ - r, x₀ + r)`, and `p^ε_x(x, t₀) ≤ 8 / t₀ + 8 M / r + 64 / r^2` on
`(x₀ - r / 2, x₀ + r / 2)`. -/
theorem viscousBurgers_semiconcave_interior {ε x₀ r t₀ M : ℝ}
    (hε : ε ∈ Ioo 0 1) (hr : 0 < r) (hrx : r < x₀) (ht₀ : 0 < t₀) (hM : 0 ≤ M)
    {w : ℝ → ℝ → ℝ} (hw_c4 : ContDiffOn ℝ 4 (Function.uncurry w) quarterPlane)
    (hw_pos : ∀ x t, (x, t) ∈ quarterPlane → 0 < w x t)
    (hheat : ∀ x t, (x, t) ∈ quarterPlane →
      deriv (fun s ↦ w x s) t = ε * deriv (fun z ↦ deriv (fun y ↦ w y t) z) x)
    (hbdd : ∀ x ∈ Icc (x₀ - r) (x₀ + r), ∀ t ∈ Icc (t₀ / 2) t₀, |hopfColeVelocity ε w x t| ≤ M) :
    let Uε : ℝ → ℝ → ℝ := fun x t ↦ -2 * ε * Real.log (w x t)
    let pε : ℝ → ℝ → ℝ := hopfColeVelocity ε w
    (∀ x ∈ Ioo (x₀ - r) (x₀ + r), HasDerivAt (fun z ↦ Uε z t₀) (pε x t₀) x ∧
      HasDerivAt (fun z ↦ pε z t₀) (deriv (fun z ↦ pε z t₀) x) x) ∧
    (∀ x ∈ Ioo (x₀ - r / 2) (x₀ + r / 2),
      deriv (fun z ↦ pε z t₀) x ≤ 8 / t₀ + 8 * M / r + 64 / r ^ 2) := by
  intro Uε pε; let Z : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry pε) q (1, 0)
  have hZ := hopfCole_z_pde hε.1 hw_c4 hw_pos hheat
  have hbox_sub : Icc (x₀ - r) (x₀ + r) ×ˢ Icc (t₀ / 2) t₀ ⊆ quarterPlane :=
    fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ⟨by linarith [hx.1], by linarith [ht.1]⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hq : (x, t₀) ∈ quarterPlane := ⟨by linarith [hx.1], ht₀⟩
    have hw_dx := hasDerivAt_fst_of_diff
      ((hw_c4.contDiffAt (isOpen_quarterPlane.mem_nhds hq)).differentiableAt (by norm_num))
    dsimp only [Function.uncurry] at hw_dx
    exact ⟨((hw_dx.log (hw_pos x t₀ hq).ne').const_mul (-2 * ε)).congr_deriv
      (by dsimp only [pε]; rw [hopfColeVelocity_def, hw_dx.deriv]; ring),
        (hZ x t₀ hq).2.1.differentiableAt.hasDerivAt⟩
  · let Wfn : ℝ × ℝ → ℝ := fun q ↦ (scPhi x₀ r q.1 * scPsi t₀ q.2) ^ 2 * Z q
    have hη_cont : Continuous (fun q : ℝ × ℝ ↦ (scPhi x₀ r q.1 * scPsi t₀ q.2) ^ 2) :=
      (((((continuous_const.sub ((continuous_fst.sub continuous_const).pow 2)).div_const
        (r ^ 2)).mul ((continuous_snd.sub continuous_const).div_const (t₀ / 2))).pow 2).congr
        fun q ↦ by simp only [Pi.pow_apply, Pi.mul_apply]; rfl)
    have hW_cont : ContinuousOn Wfn (Icc (x₀ - r) (x₀ + r) ×ˢ Icc (t₀ / 2) t₀) :=
      hη_cont.continuousOn.mul
        fun q hq ↦ (hZ q.1 q.2 (hbox_sub hq)).1.continuousAt.continuousWithinAt
    obtain ⟨⟨x₁, t₁⟩, ⟨hx₁, ht₁⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(x₀, t₀), ⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩⟩ hW_cont
    have hmax' : ∀ z s, z ∈ Icc (x₀ - r) (x₀ + r) → s ∈ Icc (t₀ / 2) t₀ →
        (scPhi x₀ r z * scPsi t₀ s) ^ 2 * Z (z, s) ≤
          (scPhi x₀ r x₁ * scPsi t₀ t₁) ^ 2 * Z (x₁, t₁) :=
      fun z s hz hs ↦ show Wfn (z, s) ≤ Wfn (x₁, t₁) from hmax ⟨hz, hs⟩
    have hWmax_le := semiconcave_box_max_pt_le hε hr ht₀ hM (hbdd x₁ hx₁ t₁ ht₁)
      (fun y hy s hs ↦ let hZy := (hZ y s (hbox_sub ⟨hy, hs⟩)).2.2
        ⟨hZy.1, hZy.2.1, hZy.2.2.1, hZy.2.2.2⟩) hx₁ ht₁ hmax'
    rw [(hZ x t₀ ⟨by linarith [hx.1], ht₀⟩).2.1.deriv]
    rcases le_or_gt (Z (x, t₀)) 0 with hZ_np | hZ_pos; · exact hZ_np.trans (by positivity)
    have hφ_gt : 3 / 4 < scPhi x₀ r x := by
      have hzx : (x - x₀) ^ 2 < (r / 2) ^ 2 := by
        rw [sq_lt_sq, abs_of_pos (by positivity : 0 < r / 2)]
        exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      dsimp only [scPhi]; rw [lt_div_iff₀ (sq_pos_of_pos hr)]
      linarith [show (r / 2) ^ 2 = r ^ 2 / 4 by ring]
    have hη_sq : 1 / 2 < (scPhi x₀ r x * scPsi t₀ t₀) ^ 2 := by
      rw [show scPsi t₀ t₀ = 1 by dsimp only [scPsi]; field_simp [ht₀.ne']; norm_num, mul_one]
      nlinarith
    linarith [mul_le_mul_of_nonneg_right hη_sq.le hZ_pos.le,
      hmax' x t₀ ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, le_rfl⟩,
      show 2 * (4 / t₀ + 4 * M / r + 32 / r ^ 2) = 8 / t₀ + 8 * M / r + 64 / r ^ 2 by ring]

end Papers.arxiv_2408_08748
