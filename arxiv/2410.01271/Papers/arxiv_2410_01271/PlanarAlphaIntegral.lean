module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_01271.SphericalIntegrals

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Planar $\alpha$-Harmonic Kernel Integral $I_\alpha(r)$

Formalizes the planar $\alpha$-harmonic kernel integral $I_\alpha(r)$ from Section 2 (`App`,
`main.tex`, L1099–1116) of M. Mateljević, N. Mutavdžić, and
B. Purtić, *"Green function for $T_\alpha$-Laplacian in higher dimensions"* (`arXiv:2410.01271v1`),
proved unconditionally under standard Lean axioms:

* rotational invariance of the complex kernel integral (`planarAlphaIntegral_eq_complex`);
* uniform positive upper and lower bounds for $\alpha > 0$ (`planarAlphaIntegral_bounded_of_pos`);
* two-sided logarithmic bounds and blowup for $\alpha = 0$
  (`planarAlphaIntegral_zero_log_bounds`, `tendsto_planarAlphaIntegral_zero_atTop`);
* two-sided power asymptotics for $\alpha < 0$ (`planarAlphaIntegral_asymp_of_neg`);
* divergence $I_\alpha(r) \to +\infty$ for $\alpha \le 0$ and $K_\alpha[1](z) = I_{\alpha+1}(\|z\|)
  \to +\infty$ for $\alpha \le -1$ (`tendsto_planarAlphaIntegral_atTop_of_nonpos`,
  `tendsto_planarAlphaIntegral_add_one_atTop_of_le_neg_one`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TauCeti
open scoped Topology Interval

namespace Papers.arxiv_2410_01271

/-- Planar $\alpha$-harmonic kernel integral
$I_\alpha(r) = \frac{1}{2\pi} \int_0^{2\pi} (1 - r^2)^\alpha / |1 - r e^{it}|^{\alpha + 1}\,dt$. -/
def planarAlphaIntegral (α r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
    (1 - r ^ 2) ^ α / ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ (α + 1)

/-- Definitional equation for `planarAlphaIntegral`. -/
theorem planarAlphaIntegral_def (α r : ℝ) :
    planarAlphaIntegral α r = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (1 - r ^ 2) ^ α /
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ (α + 1) := by rfl

private lemma norm_one_sub_real_mul_exp_I_sq (r t : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 =
      1 + r ^ 2 - 2 * r * Real.cos t := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).re =
      1 - r * Real.cos t := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).im =
      -(r * Real.sin t) := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]; nlinarith [Real.sin_sq_add_cos_sq t]

/-- Rotational invariance of `planarAlphaIntegral`: for any $z \in \mathbb{C}$, the integral with
$\bar{z} e^{it}$ depends only on $\|z\|$. -/
theorem planarAlphaIntegral_eq_complex (α : ℝ) (z : ℂ) :
    (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (1 - ‖z‖ ^ 2) ^ α /
            ‖(1 : ℂ) - (starRingEnd ℂ z) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ (α + 1) =
      planarAlphaIntegral α ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp [planarAlphaIntegral_def]
  · rw [planarAlphaIntegral_def]; congr 1
    let θ := Complex.arg z
    have hconj : starRingEnd ℂ z = (‖z‖ : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) := by
      have := congrArg (starRingEnd ℂ) (Complex.norm_mul_exp_arg_mul_I z)
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
        mul_neg] at this
      rw [← this]; congr 2; ring
    let f : ℝ → ℝ := fun s ↦
      (1 - ‖z‖ ^ 2) ^ α / ‖(1 : ℂ) - (‖z‖ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)‖ ^ (α + 1)
    have hrew : ∀ t : ℝ, (1 - ‖z‖ ^ 2) ^ α /
        ‖(1 : ℂ) - (starRingEnd ℂ z) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ (α + 1) =
        f (t - θ) :=
      fun t ↦ by
        dsimp only [f]; rw [hconj, mul_assoc, ← Complex.exp_add,
          show (-(θ : ℂ)) * Complex.I + (t : ℂ) * Complex.I = (↑(t - θ) : ℂ) * Complex.I by
            push_cast; ring]
    have hper : Function.Periodic f (2 * Real.pi) := fun s ↦ by
      dsimp only [f]
      rw [show (↑(s + 2 * Real.pi) : ℂ) * Complex.I =
          (s : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp_rw [hrew]; rw [intervalIntegral.integral_comp_sub_right f θ, zero_sub,
      show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring]
    simpa only [zero_add] using hper.intervalIntegral_add_eq (-θ) 0

private lemma planarAlphaIntegral_eq_zonal (α : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    planarAlphaIntegral α r =
      (1 - r ^ 2) ^ α * (2 * Real.pi)⁻¹ * zonalKernelIntegral 1 0 (α + 1) (unitLast 2) r := by
  have hden_pos : ∀ t : ℝ, 0 < 1 + r ^ 2 - 2 * r * Real.cos t := fun t ↦ by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr.2), hr.1, Real.cos_le_one t]
  have hvol0 : TauCeti.roundSphereVolume 0 = 2 := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
    simp only [Nat.cast_zero, zero_add]
    rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [planarAlphaIntegral_def, zonalKernelIntegral_eq_one_dim le_rfl le_rfl (α + 1) (unitLast 2) hr,
    Nat.sub_self, hvol0]
  let h : ℝ → ℝ := fun t ↦ (1 + r ^ 2 - 2 * r * Real.cos t) ^ (-(α + 1) / 2)
  have hrew : ∀ t : ℝ,
      (1 - r ^ 2) ^ α / ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ (α + 1) =
        (1 - r ^ 2) ^ α * h t := fun t ↦ by
    have hnrm_pos : 0 < ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
      nlinarith [norm_one_sub_real_mul_exp_I_sq r t, hden_pos t,
        norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))]
    dsimp only [h]
    rw [div_eq_mul_inv, ← Real.rpow_neg hnrm_pos.le, ← norm_one_sub_real_mul_exp_I_sq r t,
      show ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 =
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul hnrm_pos.le, show (2 : ℝ) * (-(α + 1) / 2) = -(α + 1) by ring]
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  have hh_cont : Continuous h :=
    Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (hden_pos t).ne'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hh_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hsymm : (∫ t in Real.pi..(2 * Real.pi), h t) = ∫ t in (0 : ℝ)..Real.pi, h t := by
    have hcomp :=
      intervalIntegral.integral_comp_sub_left h (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
    have heq_f : (fun t ↦ h (2 * Real.pi - t)) = h := by
      ext t; dsimp [h]; rw [Real.cos_two_pi_sub]
    rw [heq_f, sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp; exact hcomp.symm
  have h1_simp : (∫ s in (-1 : ℝ)..1,
      (2 * (1 - s)) ^ ((0 : ℝ) / 2) * (1 + r ^ 2 - 2 * r * s) ^ (-(α + 1) / 2) *
        (1 - s ^ 2) ^ ((((1 : ℕ) : ℝ) - 2) / 2)) = ∫ t in (0 : ℝ)..Real.pi, h t := by
    have hsub := MeasureTheory.integral_Icc_deriv_smul_of_deriv_nonpos (f := Real.cos)
      (f' := fun t ↦ -Real.sin t)
      (g := fun s ↦ (1 + r ^ 2 - 2 * r * s) ^ (-(α + 1) / 2) * (1 - s ^ 2) ^ (-1 / 2 : ℝ))
      Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
      (fun t ht ↦ neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le) Real.pi_pos.le
    rw [Real.cos_zero, Real.cos_pi] at hsub
    simp only [smul_eq_mul, neg_mul, integral_neg, neg_inj] at hsub
    have hcongr_t : ∫ t in Icc (0 : ℝ) Real.pi,
        Real.sin t * ((1 + r ^ 2 - 2 * r * Real.cos t) ^ (-(α + 1) / 2) *
          (1 - Real.cos t ^ 2) ^ (-1 / 2 : ℝ)) = ∫ t in Icc (0 : ℝ) Real.pi, h t := by
      rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2; dsimp only [h]
      rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by nlinarith [Real.sin_sq_add_cos_sq t],
        show Real.sin t ^ 2 = Real.sin t ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hsin.le,
        show (2 : ℝ) * (-1 / 2) = -1 by ring, Real.rpow_neg_one]; field_simp [hsin.ne']
    have hfun : (fun s : ℝ ↦ (2 * (1 - s)) ^ ((0 : ℝ) / 2) *
        (1 + r ^ 2 - 2 * r * s) ^ (-(α + 1) / 2) * (1 - s ^ 2) ^ ((((1 : ℕ) : ℝ) - 2) / 2)) =
        fun s : ℝ ↦ (1 + r ^ 2 - 2 * r * s) ^ (-(α + 1) / 2) * (1 - s ^ 2) ^ (-1 / 2 : ℝ) := by
      ext s; norm_num
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc, hfun,
      ← hsub, hcongr_t, intervalIntegral.integral_of_le Real.pi_pos.le,
      ← integral_Icc_eq_integral_Ioc]
  rw [← hsplit, hsymm, h1_simp]; ring

/-- For $\alpha > 0$, $I_\alpha(r)$ is bounded above and below by positive constants uniformly on
$[0, 1)$. -/
theorem planarAlphaIntegral_bounded_of_pos {α : ℝ} (hα : 0 < α) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ r ∈ Ico (0 : ℝ) 1,
      c₁ ≤ planarAlphaIntegral α r ∧ planarAlphaIntegral α r ≤ c₂ := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hsup⟩ := zonalKernelIntegral_supercritical (m := 1) le_rfl le_rfl
    (p := α + 1) (by push_cast; linarith)
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  refine ⟨(2 * Real.pi)⁻¹ * a₁, by positivity,
    (2 : ℝ) ^ α * (2 * Real.pi)⁻¹ * a₂, by positivity, fun r hr ↦ ?_⟩
  rw [planarAlphaIntegral_eq_zonal α hr]; obtain ⟨hl, hu⟩ := hsup (unitLast 2) r hr
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hfac : (1 - r ^ 2) ^ α = (1 + r) ^ α * (1 - r) ^ α := by
    rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.mul_rpow (by linarith [hr.1]) h1r.le]
  have h1_le : 1 ≤ (1 + r) ^ α := Real.one_le_rpow (by linarith [hr.1]) hα.le
  have hle_2 : (1 + r) ^ α ≤ (2 : ℝ) ^ α :=
    Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) hα.le
  rw [show ((1 : ℕ) : ℝ) + 0 - (α + 1) = -α by push_cast; ring] at hl hu
  have hcancel : (1 - r) ^ α * (1 - r) ^ (-α) = 1 := by
    rw [← Real.rpow_add h1r, add_neg_cancel, Real.rpow_zero]
  have hnn : 0 ≤ (1 - r ^ 2) ^ α * (2 * Real.pi)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _) hpi.le
  refine ⟨?_, ?_⟩
  · calc (2 * Real.pi)⁻¹ * a₁
        = 1 * ((2 * Real.pi)⁻¹ * a₁) * ((1 - r) ^ α * (1 - r) ^ (-α)) := by rw [hcancel]; ring
      _ ≤ (1 + r) ^ α * ((2 * Real.pi)⁻¹ * a₁) * ((1 - r) ^ α * (1 - r) ^ (-α)) := by gcongr
      _ = (1 - r ^ 2) ^ α * (2 * Real.pi)⁻¹ * (a₁ * (1 - r) ^ (-α)) := by rw [hfac]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hnn
  · calc _ ≤ (1 - r ^ 2) ^ α * (2 * Real.pi)⁻¹ * (a₂ * (1 - r) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hu hnn
      _ = (1 + r) ^ α * ((2 * Real.pi)⁻¹ * a₂) * ((1 - r) ^ α * (1 - r) ^ (-α)) := by
          rw [hfac]; ring
      _ ≤ (2 : ℝ) ^ α * (2 * Real.pi)⁻¹ * a₂ := by
          rw [hcancel, mul_one, mul_assoc]; exact mul_le_mul_of_nonneg_right hle_2 (by positivity)

/-- For $\alpha = 0$, $I_0(r)$ satisfies two-sided logarithmic bounds
$c_1 (-\log(1 - r)) \le I_0(r) \le c_2 (1 - \log(1 - r))$. -/
theorem planarAlphaIntegral_zero_log_bounds :
    ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ r ∈ Ico (1 / 2 : ℝ) 1, c₁ * (-Real.log (1 - r)) ≤ planarAlphaIntegral 0 r) ∧
      (∀ r ∈ Ico (0 : ℝ) 1, planarAlphaIntegral 0 r ≤ c₂ * (1 - Real.log (1 - r))) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hlo, hhi⟩ := zonalKernelIntegral_critical (m := 1) le_rfl le_rfl
    (p := 0 + 1) (by norm_num)
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  refine ⟨(2 * Real.pi)⁻¹ * a₁, by positivity, (2 * Real.pi)⁻¹ * a₂, by positivity,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [planarAlphaIntegral_eq_zonal 0 ⟨by linarith [hr.1], hr.2⟩, Real.rpow_zero, one_mul,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlo (unitLast 2) r hr) hpi.le
  · rw [planarAlphaIntegral_eq_zonal 0 hr, Real.rpow_zero, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hhi (unitLast 2) r hr) hpi.le

/-- For $\alpha = 0$, $I_0(r) \to +\infty$ as $r \to 1^-$. -/
theorem tendsto_planarAlphaIntegral_zero_atTop :
    Tendsto (planarAlphaIntegral 0) (𝓝[<] 1) atTop := by
  obtain ⟨c₁, hc₁, _, _, hlo, _⟩ := planarAlphaIntegral_zero_log_bounds
  have hcont : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
    simpa [sub_self] using ((by fun_prop : Continuous fun r : ℝ ↦ 1 - r).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr)
  refine tendsto_atTop_mono' _ ?_
    ((Filter.tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp hsub)).const_mul_atTop hc₁)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
  exact hlo r ⟨hr.1.le, hr.2⟩

/-- For $\alpha < 0$, $I_\alpha(r)$ satisfies two-sided power asymptotics
$c_1 (1 - r^2)^\alpha \le I_\alpha(r) \le c_2 (1 - r^2)^\alpha$ on $[0, 1)$. -/
theorem planarAlphaIntegral_asymp_of_neg {α : ℝ} (hα : α < 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ r ∈ Ico (0 : ℝ) 1,
      c₁ * (1 - r ^ 2) ^ α ≤ planarAlphaIntegral α r ∧
        planarAlphaIntegral α r ≤ c₂ * (1 - r ^ 2) ^ α := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hsub⟩ := zonalKernelIntegral_subcritical (m := 1) le_rfl le_rfl
    (p := α + 1) (by push_cast; linarith)
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  refine ⟨(2 * Real.pi)⁻¹ * a₁, by positivity, (2 * Real.pi)⁻¹ * a₂, by positivity,
    fun r hr ↦ ?_⟩
  rw [planarAlphaIntegral_eq_zonal α hr]; obtain ⟨hl, hu⟩ := hsub (unitLast 2) r hr
  have hnn : 0 ≤ (1 - r ^ 2) ^ α * (2 * Real.pi)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _) hpi.le
  exact ⟨(by ring : (2 * Real.pi)⁻¹ * a₁ * (1 - r ^ 2) ^ α =
      (1 - r ^ 2) ^ α * (2 * Real.pi)⁻¹ * a₁).trans_le (mul_le_mul_of_nonneg_left hl hnn),
    (mul_le_mul_of_nonneg_left hu hnn).trans_eq (by ring)⟩

/-- For every $\alpha \le 0$, $I_\alpha(r) \to +\infty$ as $r \to 1^-$. -/
theorem tendsto_planarAlphaIntegral_atTop_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    Tendsto (planarAlphaIntegral α) (𝓝[<] 1) atTop := by
  rcases eq_or_lt_of_le hα with rfl | hneg
  · exact tendsto_planarAlphaIntegral_zero_atTop
  · obtain ⟨c₁, hc₁, _, _, hlo⟩ := planarAlphaIntegral_asymp_of_neg hneg
    have hcont : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] 1) (𝓝 0) := by
      simpa [one_pow, sub_self] using
        ((by fun_prop : Continuous fun r : ℝ ↦ 1 - r ^ 2).tendsto 1).mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        change 0 < 1 - r ^ 2; nlinarith [hr.1, hr.2])
    have hpow : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) atTop := by
      refine ((tendsto_rpow_atTop (neg_pos.mpr hneg)).comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Function.comp_apply, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]
    refine tendsto_atTop_mono' _ ?_ ((hpow.comp hsub).const_mul_atTop hc₁)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact (hlo r ⟨hr.1.le, hr.2⟩).1

/-- For $\alpha \le -1$, the shifted planar Poisson constant kernel integral
$I_{\alpha + 1}(r) \to +\infty$ as $r \to 1^-$. -/
theorem tendsto_planarAlphaIntegral_add_one_atTop_of_le_neg_one {α : ℝ} (hα : α ≤ -1) :
    Tendsto (planarAlphaIntegral (α + 1)) (𝓝[<] 1) atTop :=
  tendsto_planarAlphaIntegral_atTop_of_nonpos (by linarith)

end Papers.arxiv_2410_01271
