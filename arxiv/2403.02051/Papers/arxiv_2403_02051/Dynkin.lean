/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v1), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02051.FracLaplacian
public import Papers.arxiv_2403_02051.Moments

import PaperLib.Analysis.FractionalSobolev.CosineGagliardo
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower

/-!
# Stable Scaling, Lyapunov Integrability, and Dynkin Generator Formula

Establishes self-similar scaling between `isotropicStableLaw` and `scaledNoiseLaw`, integrability
of $V_p(z + \xi)$ ($p < \alpha$) under stable and step noise, and the Dynkin / Itô generator
identity and triangle-inequality bound (`main.tex` lines 1307–1313) for `arXiv:2403.02051v1`.

## Main declarations

* `Papers.«arxiv-2403.02051».isotropicStableLaw_eq_scaledNoiseLaw`,
  `Papers.«arxiv-2403.02051».isotropicStableLaw_sigma_pow`: self-similar scaling.
* `Papers.«arxiv-2403.02051».integrable_lyapunovV_add_isotropicStableLaw`,
  `Papers.«arxiv-2403.02051».integrable_lyapunovV_add_scaledNoiseLaw`,
  `Papers.«arxiv-2403.02051».integrable_lyapunovV_map_scaledNoiseLaw`: integrability of $V_p$.
* `Papers.«arxiv-2403.02051».dynkin_lyapunovV_subordination`,
  `Papers.«arxiv-2403.02051».integrableOn_integral_abs_fracLaplacianGenerator_lyapunovV`,
  `Papers.«arxiv-2403.02051».abs_integral_scaledNoiseLaw_lyapunovV_sub_le`: generator identity
  and upper bound (Eq. (10) and Lemma 9 proof, `main.tex` lines 1307–1313).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_02051

/-! ### 1. Self-Similar Scaling and Integrability of $V_p$ -/

/-- Self-similar scaling of the isotropic $\alpha$-stable law: for $0 < \alpha \le 2$ and $r > 0$,
`isotropicStableLaw d α r = scaledNoiseLaw d α (r ^ (1 / α))`. -/
theorem isotropicStableLaw_eq_scaledNoiseLaw (d : ℕ) {α r : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hr : 0 < r) :
    isotropicStableLaw d α r = scaledNoiseLaw d α (r ^ (1 / α)) := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hc : 0 ≤ r ^ (1 / α) := (Real.rpow_pos_of_pos hr _).le
  rw [charFun_isotropicStableLaw d hα0 hα2 hr u, scaledNoiseLaw_def, charFun_map_smul,
    charFun_isotropicStableLaw d hα0 hα2 one_pos]
  congr 2
  rw [one_mul, norm_smul, Real.norm_of_nonneg hc, Real.mul_rpow hc (norm_nonneg u),
    ← Real.rpow_mul hr.le, one_div_mul_cancel hα0.ne', Real.rpow_one]

/-- Specialization of stable scaling at $r = \sigma^\alpha$ ($\sigma > 0$):
`isotropicStableLaw d α (σ ^ α) = scaledNoiseLaw d α σ`. -/
theorem isotropicStableLaw_sigma_pow (d : ℕ) {α σ : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 < σ) :
    isotropicStableLaw d α (σ ^ α) = scaledNoiseLaw d α σ := by
  rw [isotropicStableLaw_eq_scaledNoiseLaw d hα0 hα2 (Real.rpow_pos_of_pos hσ α),
    ← Real.rpow_mul hσ.le, mul_one_div_cancel hα0.ne', Real.rpow_one]

private lemma integral_isotropicStableLaw_add {d : ℕ} {α r : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hr : 0 < r) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : Measurable F) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ w, F (z + w) ∂(isotropicStableLaw d α r) =
      ∫ ξ, F (z + r ^ (1 / α) • ξ) ∂(isotropicStableLaw d α 1) := by
  rw [isotropicStableLaw_eq_scaledNoiseLaw d hα0 hα2 hr]
  exact integral_scaledNoiseLaw d α (r ^ (1 / α))
    ((hF.comp (measurable_const.add measurable_id)).aestronglyMeasurable)

private lemma lyapunovV_add_le {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2)
    (x z ξ : EuclideanSpace ℝ (Fin d)) :
    lyapunovV x p (z + ξ) ≤ (1 + 2 * ‖z - x‖ ^ 2) ^ (p / 2) + (2 : ℝ) ^ (p / 2) * ‖ξ‖ ^ p := by
  have htri : ‖z + ξ - x‖ ≤ ‖z - x‖ + ‖ξ‖ :=
    (congrArg norm (by abel : z + ξ - x = (z - x) + ξ)).trans_le (norm_add_le _ _)
  have hsq : 1 + ‖z + ξ - x‖ ^ 2 ≤ (1 + 2 * ‖z - x‖ ^ 2) + 2 * ‖ξ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) htri 2; nlinarith [sq_nonneg (‖z - x‖ - ‖ξ‖)]
  have hpow : (‖ξ‖ ^ 2) ^ (p / 2) = ‖ξ‖ ^ p := by
    rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ),
      show (2 : ℕ) * (p / 2) = p by push_cast; ring]
  rw [lyapunovV_def]
  exact (Real.rpow_le_rpow (by positivity) hsq (by positivity)).trans
    ((Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by positivity)
      (by linarith)).trans_eq (by rw [Real.mul_rpow two_pos.le (sq_nonneg ‖ξ‖), hpow]))

private lemma integrable_lyapunovV_add_of_norm {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2)
    (hn : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ p) μ)
    (x z : EuclideanSpace ℝ (Fin d)) : Integrable (fun w ↦ lyapunovV x p (z + w)) μ := by
  have hm : AEStronglyMeasurable (fun w ↦ lyapunovV x p (z + w)) μ :=
    ((continuous_lyapunovV x p).comp (continuous_const.add continuous_id))
      |>.measurable.aestronglyMeasurable
  exact ((integrable_const _).add (hn.const_mul _)).mono' hm (ae_of_all _ fun w ↦ by
    rw [Real.norm_of_nonneg (lyapunovV_nonneg x p _)]; exact lyapunovV_add_le hp0 hp2 x z w)

/-- Integrability of $w \mapsto V_p(z + w)$ under `isotropicStableLaw` ($0 \le p < \alpha$). -/
theorem integrable_lyapunovV_add_isotropicStableLaw {d : ℕ} (hd : 1 ≤ d) {α r p : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hr : 0 < r) (hp0 : 0 ≤ p) (hpα : p < α)
    (x z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ lyapunovV x p (z + w)) (isotropicStableLaw d α r) :=
  integrable_lyapunovV_add_of_norm hp0 (hpα.trans hα2).le
    (integrable_rpow_norm_isotropicStableLaw hd hα0 hα2 hr hp0 hpα) x z

/-- Integrability of $\xi \mapsto V_p(z + \xi)$ under `scaledNoiseLaw` ($0 \le p < \alpha$). -/
theorem integrable_lyapunovV_add_scaledNoiseLaw {d : ℕ} (hd : 1 ≤ d) {α σ p : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hp0 : 0 ≤ p) (hpα : p < α)
    (x z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ ↦ lyapunovV x p (z + ξ)) (scaledNoiseLaw d α σ) :=
  integrable_lyapunovV_add_of_norm hp0 (hpα.trans_le hα2).le
    (integrable_rpow_norm_scaledNoiseLaw hd hα0 hα2 hp0 hpα) x z

/-- Integrability of `lyapunovV x p` against `(scaledNoiseLaw d α σ).map (z + ·)`. -/
theorem integrable_lyapunovV_map_scaledNoiseLaw {d : ℕ} (hd : 1 ≤ d) {α σ p : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hp0 : 0 ≤ p) (hpα : p < α)
    (x z : EuclideanSpace ℝ (Fin d)) :
    Integrable (lyapunovV x p) ((scaledNoiseLaw d α σ).map (fun ξ ↦ z + ξ)) :=
  (integrable_map_measure (measurable_lyapunovV x p).aestronglyMeasurable
    (measurable_const_add z).aemeasurable).mpr
    (integrable_lyapunovV_add_scaledNoiseLaw hd hα0 hα2 hp0 hpα x z)

/-! ### 2. Cosine Fractional Kernel, Gaussian Test Function, and Generator Formula -/

private lemma integrable_restrict_prod_of_bound_snd {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {s : Set α} (hs : MeasurableSet s)
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure (μ.restrict s)] [SFinite ν]
    {F : α × β → ℝ} (hm : Measurable F) {B : β → ℝ} (hB : Integrable B ν)
    (hle : ∀ x ∈ s, ∀ᵐ y ∂ν, ‖F (x, y)‖ ≤ B y) : Integrable F ((μ.restrict s).prod ν) := by
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  have hm_n : AEStronglyMeasurable (fun x ↦ ∫ y, ‖F (x, y)‖ ∂ν) (μ.restrict s) :=
    (hm.norm.stronglyMeasurable.integral_prod_right').measurable.aestronglyMeasurable
  refine ⟨?_, (integrable_const (∫ y, B y ∂ν)).mono' hm_n ?_⟩
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact hB.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hle x hx)
  · filter_upwards [ae_restrict_mem hs] with x hx
    have hix : Integrable (fun y ↦ F (x, y)) ν :=
      hB.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hle x hx)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_mono_ae hix.norm hB (hle x hx)

private lemma abs_integral_prob_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm f).trans ((integral_mono hi.norm (integrable_const C)
    fun x ↦ by rw [Real.norm_eq_abs]; exact hC x).trans_eq (by simp))

private lemma integrable_cos_prob {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {φ : X → ℝ} (hφ : Measurable φ) :
    Integrable (fun w ↦ Real.cos (φ w)) μ :=
  Integrable.of_bound (Real.continuous_cos.measurable.comp hφ).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)

private lemma second_diff_integral_div {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g₁ g₂ g₃ : X → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) (h₃ : Integrable g₃ μ)
    (c r : ℝ) : (c * ∫ a, g₁ a ∂μ + c * ∫ a, g₂ a ∂μ - 2 * (c * ∫ a, g₃ a ∂μ)) / r =
      c * ∫ a, (g₁ a + g₂ a - 2 * g₃ a) / r ∂μ := by
  have h12 : Integrable (fun a ↦ g₁ a + g₂ a) μ := h₁.add h₂
  have h23 : Integrable (fun a ↦ 2 * g₃ a) μ := h₃.const_mul 2
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_sub h12 h23, integral_add h₁ h₂, integral_const_mul]; ring

private lemma norm_sqrt_two_mul_smul_rpow {d : ℕ} {α u : ℝ} (hu : 0 ≤ u)
    (g : EuclideanSpace ℝ (Fin d)) : ‖Real.sqrt (2 * u) • g‖ ^ α = (2 * u) ^ (α / 2) * ‖g‖ ^ α := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg g), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * α = α / 2 by ring]

private lemma rpow_neg_add_one_mul_rpow_exp {α q u : ℝ} (hu : 0 < u) (C : ℝ) :
    u ^ (-(q + 1)) * (C * (u ^ (α / 2) * Real.exp (-u))) =
      C * (u ^ ((α / 2 - q) - 1) * Real.exp (-u)) := by
  rw [show u ^ (-(q + 1)) * (C * (u ^ (α / 2) * Real.exp (-u))) =
        C * ((u ^ (-(q + 1)) * u ^ (α / 2)) * Real.exp (-u)) by ring,
    ← Real.rpow_add hu, show -(q + 1) + α / 2 = (α / 2 - q) - 1 by ring]

private def cosKernel {d : ℕ} (α : ℝ) (ξ h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - Real.cos ⟪h, ξ⟫) / ‖h‖ ^ ((d : ℝ) + α)

private lemma cosKernel_nonneg {d : ℕ} (α : ℝ) (ξ h : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cosKernel α ξ h :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg (norm_nonneg h) _)

private lemma integrable_and_integral_cosKernel {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (cosKernel α ξ) volume ∧
      ∫ h, cosKernel α ξ h = ‖ξ‖ ^ α * (MeasureTheory.fractionalKernelConst d α)⁻¹ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h0 : cosKernel α (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext h; simp [cosKernel]
    simp [h0, Real.zero_rpow hα0.ne']
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    set r : ℝ := ‖ξ‖; have hr : 0 < r := norm_pos_iff.mpr hξ
    let e : EuclideanSpace ℝ (Fin d) := r⁻¹ • ξ
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hr.ne', r]
    have hc_pos := MeasureTheory.fractionalKernelConst_pos d hα0 hα2
    have hcg := TauCeti.RealFracSobolev.cosineGagliardoConst_eq (s := α / 2) he
    rw [TauCeti.RealFracSobolev.cosineGagliardoConst_eq_fractionalKernelConst
        (by linarith) (by linarith), finrank_euclideanSpace_fin,
      show 2 * (α / 2) = α by ring] at hcg
    have hval_e : ∫ h, cosKernel α e h = (MeasureTheory.fractionalKernelConst d α)⁻¹ := by
      simpa [cosKernel] using (inv_inj.mp (by rw [← hcg, inv_inv]))
    have hmap := Measure.map_addHaar_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (r := r) hr.ne'
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr d))] at hmap
    have hme : Measurable (cosKernel α e) := by unfold cosKernel; fun_prop
    have h1 := integral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (φ := fun h ↦ r • h) (f := cosKernel α e)
      (measurable_const_smul r).aemeasurable hme.aestronglyMeasurable
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), hval_e,
      smul_eq_mul] at h1
    have hscale : cosKernel α ξ = fun h ↦ (r ^ d * r ^ α) * cosKernel α e (r • h) := by
      ext h; rw [show ξ = r • e by simp [e, smul_smul, mul_inv_cancel₀ hr.ne']]
      simp only [cosKernel, real_inner_smul_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg h), Real.rpow_add hr,
        Real.rpow_natCast]; field_simp [(by positivity : r ^ d * r ^ α ≠ 0)]
    have hval : ∫ h, cosKernel α ξ h = r ^ α * (MeasureTheory.fractionalKernelConst d α)⁻¹ := by
      rw [hscale, integral_const_mul, ← h1]; field_simp [(pow_pos hr d).ne']
    exact ⟨Integrable.of_integral_ne_zero (by rw [hval]; positivity), hval⟩

private lemma integral_cos_inner_from_charFun {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (v ξ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hcf : charFun μ ξ = ((c : ℝ) : ℂ)) :
    ∫ w, Real.cos ⟪v + w, ξ⟫ ∂μ = Real.cos ⟪v, ξ⟫ * c := by
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun w ↦ Complex.exp (((⟪v + w, ξ⟫ : ℝ) : ℂ) * Complex.I)
  have hF_int : Integrable F μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w ↦ by simp [F])
  have hre := Complex.reCLM.integral_comp_comm hF_int
  have hint_F : ∫ w, F w ∂μ = Complex.exp (((⟪v, ξ⟫ : ℝ) : ℂ) * Complex.I) * ((c : ℝ) : ℂ) := by
    rw [show F = fun w ↦ Complex.exp (((⟪v, ξ⟫ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((⟪w, ξ⟫ : ℝ) : ℂ) * Complex.I) from funext fun w ↦ by
        simp only [F, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add],
      integral_const_mul, ← charFun_apply, hcf]
  rw [show (fun w ↦ Complex.reCLM (F w)) = fun w ↦ Real.cos ⟪v + w, ξ⟫ from
      funext fun w ↦ Complex.exp_ofReal_mul_I_re ⟪v + w, ξ⟫, hint_F] at hre
  simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re] using hre

private lemma integral_cos_add_isotropicStableLaw {d : ℕ} {α r : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hr : 0 < r) (x z ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ w, Real.cos ⟪z + w - x, ξ⟫ ∂(isotropicStableLaw d α r) =
      Real.cos ⟪z - x, ξ⟫ * Real.exp (-(r * ‖ξ‖ ^ α)) := by
  rw [show (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪z + w - x, ξ⟫) =
      fun w ↦ Real.cos ⟪(z - x) + w, ξ⟫ from funext fun w ↦ by congr 2; abel]
  exact integral_cos_inner_from_charFun (z - x) ξ (by
    rw [charFun_isotropicStableLaw d hα0 hα2 hr ξ, Complex.ofReal_exp, Complex.ofReal_neg])

private def gaussTest {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (u : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-((1 + ‖y - x‖ ^ 2) * u))

private lemma gaussTest_eq_integral_stdGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {u : ℝ} (hu : 0 ≤ u) (y : EuclideanSpace ℝ (Fin d)) :
    gaussTest x u y = Real.exp (-u) *
      ∫ g, Real.cos ⟪y - x, Real.sqrt (2 * u) • g⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hcos := integral_cos_inner_from_charFun (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) 0
    (Real.sqrt (2 * u) • (y - x)) (by
      rw [TauCeti.charFun_stdGaussian_sqrt_smul hu (y - x), Complex.ofReal_exp, Complex.ofReal_neg])
  simp only [zero_add, inner_zero_left, Real.cos_zero, one_mul] at hcos
  rw [show (fun g : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪g, Real.sqrt (2 * u) • (y - x)⟫) =
      fun g ↦ Real.cos ⟪y - x, Real.sqrt (2 * u) • g⟫ from funext fun g ↦ by
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm g (y - x)]] at hcos
  rw [gaussTest, show -((1 + ‖y - x‖ ^ 2) * u) = -u + -(u * ‖y - x‖ ^ 2) by ring,
    Real.exp_add, ← hcos]

private def gaussGenFormula {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α u : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Real.exp (-u) * (2 * u) ^ (α / 2) *
    ∫ g, ‖g‖ ^ α * Real.cos ⟪y - x, Real.sqrt (2 * u) • g⟫
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

private lemma measurable_gaussGenFormula_comp {X : Type*} [MeasurableSpace X] {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (α : ℝ) {u : X → ℝ} {y : X → EuclideanSpace ℝ (Fin d)}
    (hu : Measurable u) (hy : Measurable y) :
    Measurable (fun w ↦ gaussGenFormula x α (u w) (y w)) := by
  have h1 : Measurable (fun w ↦ -Real.exp (-u w) * (2 * u w) ^ (α / 2)) := by fun_prop
  have hs : Measurable (fun w ↦ Real.sqrt (2 * u w)) := by fun_prop
  have hin : Measurable (fun q : X × EuclideanSpace ℝ (Fin d) ↦
      ⟪y q.1 - x, Real.sqrt (2 * u q.1) • q.2⟫) :=
    (Continuous.measurable (continuous_fst.inner continuous_snd)).comp
      (((hy.comp measurable_fst).sub measurable_const).prodMk
        ((hs.comp measurable_fst).smul measurable_snd))
  have h2 := ((measurable_norm.comp measurable_snd).pow_const α).mul
    (Real.continuous_cos.measurable.comp hin)
  exact h1.mul (h2.stronglyMeasurable.integral_prod_right').measurable

private lemma abs_gaussGenFormula_le {d : ℕ} (hd : 1 ≤ d) {α u : ℝ} (hα0 : 0 < α) (hu : 0 ≤ u)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |gaussGenFormula x α u y| ≤ ((2 : ℝ) ^ (α / 2) *
      ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ α ∂(stdGaussian _)) *
      (u ^ (α / 2) * Real.exp (-u)) := by
  have hg_int := integrable_rpow_norm_stdGaussian (d := d) hd (by linarith : -(d : ℝ) < α)
  have hpt : ∀ g : EuclideanSpace ℝ (Fin d),
      ‖‖g‖ ^ α * Real.cos ⟪y - x, Real.sqrt (2 * u) • g⟫‖ ≤ ‖g‖ ^ α := fun g ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg g) α)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hf_int := hg_int.mono' (by fun_prop) (ae_of_all _ hpt)
  have hbd : |∫ g, ‖g‖ ^ α * Real.cos ⟪y - x, Real.sqrt (2 * u) • g⟫ ∂(stdGaussian _)| ≤
      ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ α ∂(stdGaussian _) := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hf_int.norm hg_int hpt)
  rw [gaussGenFormula, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.mul_rpow two_pos.le hu]
  exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)

private lemma norm_mul_gaussGenFormula_le {d : ℕ} (hd : 1 ≤ d) {α q u : ℝ}
    (hα0 : 0 < α) (hu : 0 < u) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖u ^ (-(q + 1)) * gaussGenFormula x α u y‖ ≤ ((2 : ℝ) ^ (α / 2) *
      ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ α ∂(stdGaussian _)) *
      (u ^ ((α / 2 - q) - 1) * Real.exp (-u)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _)]
  exact (mul_le_mul_of_nonneg_left (abs_gaussGenFormula_le hd hα0 hu.le x y)
    (Real.rpow_nonneg hu.le _)).trans_eq (rpow_neg_add_one_mul_rpow_exp hu _)

private lemma cos_add_add_cos_sub_sub_two_cos (a b : ℝ) :
    Real.cos (a + b) + Real.cos (a - b) - 2 * Real.cos a = -2 * Real.cos a * (1 - Real.cos b) := by
  rw [Real.cos_add, Real.cos_sub]; ring

private lemma fracLaplacianGenerator_gaussTest {d : ℕ} (hd : 1 ≤ d) {α u : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hu : 0 < u) (x y : EuclideanSpace ℝ (Fin d)) :
    let D := fun h : EuclideanSpace ℝ (Fin d) ↦
      (gaussTest x u (y + h) + gaussTest x u (y - h) - 2 * gaussTest x u y) / ‖h‖ ^ ((d : ℝ) + α)
    Integrable D volume ∧
      (∫ h, ‖D h‖) ≤ (2 * (MeasureTheory.fractionalKernelConst d α)⁻¹ * (2 : ℝ) ^ (α / 2) *
        ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ α ∂(stdGaussian _)) *
        (u ^ (α / 2) * Real.exp (-u)) ∧
      fracLaplacianGenerator α (gaussTest x u) y = gaussGenFormula x α u y := by
  intro D
  let Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    -2 * Real.cos ⟪y - x, Real.sqrt (2 * u) • p.1⟫ * cosKernel α (Real.sqrt (2 * u) • p.1) p.2
  let Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    2 * cosKernel α (Real.sqrt (2 * u) • p.1) p.2
  have hD_eq : ∀ h, D h = Real.exp (-u) * ∫ g, Φ (g, h) ∂(stdGaussian _) := fun h ↦ by
    have hc (w : EuclideanSpace ℝ (Fin d)) :=
      integrable_cos_prob (μ := stdGaussian _) (φ := fun g ↦ ⟪w - x, Real.sqrt (2 * u) • g⟫)
        (by fun_prop)
    dsimp only [D]
    rw [gaussTest_eq_integral_stdGaussian x hu.le (y + h),
      gaussTest_eq_integral_stdGaussian x hu.le (y - h),
      gaussTest_eq_integral_stdGaussian x hu.le y,
      second_diff_integral_div (hc (y + h)) (hc (y - h)) (hc y)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only [Φ, cosKernel]
    rw [show ⟪y + h - x, Real.sqrt (2 * u) • g⟫ =
          ⟪y - x, Real.sqrt (2 * u) • g⟫ + ⟪h, Real.sqrt (2 * u) • g⟫ by
          rw [← inner_add_left]; congr 1; abel,
      show ⟪y - h - x, Real.sqrt (2 * u) • g⟫ =
          ⟪y - x, Real.sqrt (2 * u) • g⟫ - ⟪h, Real.sqrt (2 * u) • g⟫ by
          rw [← inner_sub_left]; congr 1; abel,
      cos_add_add_cos_sub_sub_two_cos, mul_div_assoc]
  have hmΨ : Measurable Ψ := by unfold Ψ cosKernel; fun_prop
  have hmΦ : Measurable Φ := by unfold Φ cosKernel; fun_prop
  have hΨ_slice : ∀ g, Integrable (fun h ↦ Ψ (g, h)) volume ∧
      ∫ h, Ψ (g, h) = (2 * (MeasureTheory.fractionalKernelConst d α)⁻¹ *
        (2 : ℝ) ^ (α / 2) * u ^ (α / 2)) * ‖g‖ ^ α := fun g ↦ by
    obtain ⟨hi, hv⟩ := integrable_and_integral_cosKernel hd hα0 hα2 (Real.sqrt (2 * u) • g)
    refine ⟨hi.const_mul 2, ?_⟩; dsimp only [Ψ]
    rw [integral_const_mul, hv, norm_sqrt_two_mul_smul_rpow hu.le g,
      Real.mul_rpow two_pos.le hu.le]; ring
  have hg_int := integrable_rpow_norm_stdGaussian (d := d) hd (by linarith : -(d : ℝ) < α)
  have hΨ_eq : (fun g ↦ ∫ h, Ψ (g, h)) = fun g ↦
      (2 * (MeasureTheory.fractionalKernelConst d α)⁻¹ * (2 : ℝ) ^ (α / 2) * u ^ (α / 2)) *
        ‖g‖ ^ α := funext fun g ↦ (hΨ_slice g).2
  have hΨ_prod : Integrable Ψ ((stdGaussian _).prod volume) := by
    rw [integrable_prod_iff hmΨ.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun g ↦ (hΨ_slice g).1, ?_⟩
    rw [show (fun g ↦ ∫ h, ‖Ψ (g, h)‖) = fun g ↦ ∫ h, Ψ (g, h) from funext fun g ↦
        integral_congr_ae (ae_of_all _ fun h ↦
          Real.norm_of_nonneg (mul_nonneg zero_le_two (cosKernel_nonneg α _ h))), hΨ_eq]
    exact hg_int.const_mul _
  have hΦ_le : ∀ p, ‖Φ p‖ ≤ Ψ p := fun p ↦ by
    dsimp only [Φ, Ψ]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_nonneg (cosKernel_nonneg α _ _)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) zero_le_two)
      (cosKernel_nonneg α _ _)).trans_eq (by ring)
  have hΦ_prod : Integrable Φ ((stdGaussian _).prod volume) :=
    hΨ_prod.mono' hmΦ.aestronglyMeasurable (ae_of_all _ hΦ_le)
  have hD_int : Integrable D volume := by
    rw [funext hD_eq]; exact hΦ_prod.integral_prod_right.const_mul (Real.exp (-u))
  have hae : ∀ᵐ h ∂volume, ‖D h‖ ≤ Real.exp (-u) * ∫ g, Ψ (g, h) ∂(stdGaussian _) := by
    filter_upwards [((integrable_prod_iff' hmΦ.aestronglyMeasurable).mp hΦ_prod).1,
      ((integrable_prod_iff' hmΨ.aestronglyMeasurable).mp hΨ_prod).1] with h hiΦ hiΨ
    rw [hD_eq h, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (integral_mono hiΦ.norm hiΨ fun g ↦ hΦ_le (g, h))) (Real.exp_pos _).le
  have hD_norm : (∫ h, ‖D h‖) ≤ (2 * (MeasureTheory.fractionalKernelConst d α)⁻¹ *
      (2 : ℝ) ^ (α / 2) * ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ α ∂(stdGaussian _)) *
      (u ^ (α / 2) * Real.exp (-u)) :=
    (integral_mono_ae hD_int.norm (hΨ_prod.integral_prod_right.const_mul _) hae).trans_eq (by
      rw [integral_const_mul, ← integral_prod_symm _ hΨ_prod, integral_prod _ hΨ_prod, hΨ_eq,
        integral_const_mul]; ring)
  refine ⟨hD_int, hD_norm, ?_⟩
  have hc_pos := MeasureTheory.fractionalKernelConst_pos d hα0 hα2
  rw [fracLaplacianGenerator_eq_integral]
  change (MeasureTheory.fractionalKernelConst d α / 2) * ∫ h, D h = _
  rw [funext hD_eq, integral_const_mul, ← integral_prod_symm _ hΦ_prod, integral_prod _ hΦ_prod]
  have hΦ_int_h : ∀ g, ∫ h, Φ (g, h) =
      (-2 * (MeasureTheory.fractionalKernelConst d α)⁻¹ * (2 * u) ^ (α / 2)) *
        (‖g‖ ^ α * Real.cos ⟪y - x, Real.sqrt (2 * u) • g⟫) := fun g ↦ by
    dsimp only [Φ]; rw [integral_const_mul, (integrable_and_integral_cosKernel hd hα0 hα2 _).2,
      norm_sqrt_two_mul_smul_rpow hu.le g]; ring
  simp_rw [hΦ_int_h]; rw [integral_const_mul, gaussGenFormula]; field_simp [hc_pos.ne']

private lemma dynkin_gaussTest {d : ℕ} (hd : 1 ≤ d) {α σ u : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ) (hu : 0 < u) (x z : EuclideanSpace ℝ (Fin d)) :
    ∫ r in Ioc (0 : ℝ) (σ ^ α),
        (∫ w, fracLaplacianGenerator α (gaussTest x u) (z + w) ∂(isotropicStableLaw d α r)) =
      (∫ ξ, gaussTest x u (z + ξ) ∂(scaledNoiseLaw d α σ)) - gaussTest x u z := by
  set T : ℝ := σ ^ α
  have hT : 0 < T := Real.rpow_pos_of_pos hσ α
  let lam : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦ ‖Real.sqrt (2 * u) • g‖ ^ α
  have hlam_eq : ∀ g, lam g = (2 * u) ^ (α / 2) * ‖g‖ ^ α := norm_sqrt_two_mul_smul_rpow hu.le
  have hg_int := integrable_rpow_norm_stdGaussian (d := d) hd (by linarith : -(d : ℝ) < α)
  have hlam_int : Integrable lam (stdGaussian _) := by rw [funext hlam_eq]; exact hg_int.const_mul _
  have hstep1 : ∀ r : ℝ, 0 < r →
      ∫ w, fracLaplacianGenerator α (gaussTest x u) (z + w) ∂(isotropicStableLaw d α r) =
        Real.exp (-u) * ∫ g, Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ *
          (-lam g * Real.exp (-(r * lam g))) ∂(stdGaussian _) := fun r hr ↦ by
    have heq : (fun w ↦ fracLaplacianGenerator α (gaussTest x u) (z + w)) =
        fun w ↦ (-Real.exp (-u) * (2 * u) ^ (α / 2)) *
          ∫ g, ‖g‖ ^ α * Real.cos ⟪z + w - x, Real.sqrt (2 * u) • g⟫ ∂(stdGaussian _) :=
      funext fun w ↦ (fracLaplacianGenerator_gaussTest hd hα0 hα2 hu x (z + w)).2.2
    let Fwg : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ ‖p.2‖ ^ α * Real.cos ⟪z + p.1 - x, Real.sqrt (2 * u) • p.2⟫
    have hFwg_int : Integrable Fwg ((isotropicStableLaw d α r).prod (stdGaussian _)) := by
      simpa only [Measure.restrict_univ] using
        integrable_restrict_prod_of_bound_snd MeasurableSet.univ (μ := isotropicStableLaw d α r)
          (by fun_prop) hg_int fun w _ ↦ ae_of_all _ fun g ↦ by
            dsimp only [Fwg]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg g) α)]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    rw [heq, integral_const_mul, ← integral_prod Fwg hFwg_int, integral_prod_symm Fwg hFwg_int]
    have hinner : ∀ g, ∫ w, Fwg (w, g) ∂(isotropicStableLaw d α r) =
        ‖g‖ ^ α * (Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ * Real.exp (-(r * lam g))) := fun g ↦ by
      dsimp only [Fwg, lam]
      rw [integral_const_mul, integral_cos_add_isotropicStableLaw hα0 hα2.le hr]
    simp_rw [hinner]
    rw [show (-Real.exp (-u) * (2 * u) ^ (α / 2)) *
            (∫ g, ‖g‖ ^ α * (Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ *
              Real.exp (-(r * lam g))) ∂(stdGaussian _)) =
          Real.exp (-u) * ∫ g, (-(2 * u) ^ (α / 2)) * (‖g‖ ^ α *
            (Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ * Real.exp (-(r * lam g)))) ∂(stdGaussian _) by
          rw [integral_const_mul]; ring]
    congr 1; refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    exact (by ring : -(2 * u) ^ (α / 2) * (‖g‖ ^ α *
        (Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ * Real.exp (-(r * lam g)))) =
      Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ *
        (-((2 * u) ^ (α / 2) * ‖g‖ ^ α) * Real.exp (-(r * lam g)))).trans (by rw [← hlam_eq g])
  rw [setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ hstep1 r hr.1), integral_const_mul]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let Frg : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    Real.cos ⟪z - x, Real.sqrt (2 * u) • p.2⟫ * (-lam p.2 * Real.exp (-(p.1 * lam p.2)))
  have hFrg_int : Integrable Frg ((volume.restrict (Ioc (0 : ℝ) T)).prod (stdGaussian _)) := by
    refine integrable_restrict_prod_of_bound_snd measurableSet_Ioc
      (by unfold Frg lam; fun_prop) hlam_int fun r hr ↦ ae_of_all _ fun g ↦ ?_
    have hlg : 0 ≤ lam g := Real.rpow_nonneg (norm_nonneg _) _
    have hexp : Real.exp (-(r * lam g)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1.le, hlg])
    dsimp only [Frg]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hlg, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.abs_cos_le_one _) (mul_le_mul_of_nonneg_left hexp hlg)
      (by positivity) zero_le_one).trans_eq (by ring)
  rw [← integral_prod Frg hFrg_int, integral_prod_symm Frg hFrg_int]
  have hftc : ∀ g, ∫ r in Ioc (0 : ℝ) T, Frg (r, g) =
      Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ * Real.exp (-(T * lam g)) -
        Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ := fun g ↦ by
    dsimp only [Frg]; rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le]
    have hder : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * lam g)))
        (-lam g * Real.exp (-(r * lam g))) r := fun r ↦ by
      simpa [mul_comm] using (((hasDerivAt_id r).mul_const (lam g)).neg).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hder r)
      (Continuous.intervalIntegrable (by fun_prop) 0 T)]; simp; ring
  simp_rw [hftc]
  have hi1 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ * Real.exp (-(T * lam g))) (stdGaussian _) := by
    refine Integrable.of_bound (by unfold lam; fun_prop) 1 (ae_of_all _ fun g ↦ ?_)
    have hlg : 0 ≤ lam g := Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hT.le, hlg]))).trans (Real.abs_cos_le_one _)
  rw [integral_sub hi1 (integrable_cos_prob (by fun_prop)), mul_sub,
    ← gaussTest_eq_integral_stdGaussian x hu.le z]
  congr 1
  let Fgξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ Real.cos ⟪z + p.2 - x, Real.sqrt (2 * u) • p.1⟫
  have hFgξ_int : Integrable Fgξ ((stdGaussian _).prod (isotropicStableLaw d α T)) :=
    integrable_cos_prob (by fun_prop)
  rw [show (fun g ↦ Real.cos ⟪z - x, Real.sqrt (2 * u) • g⟫ * Real.exp (-(T * lam g))) =
      fun g ↦ ∫ ξ, Fgξ (g, ξ) ∂(isotropicStableLaw d α T) from
      funext fun g ↦ (integral_cos_add_isotropicStableLaw hα0 hα2.le hT x z _).symm,
    ← integral_prod Fgξ hFgξ_int, integral_prod_symm Fgξ hFgξ_int, ← integral_const_mul,
    show (fun ξ ↦ Real.exp (-u) * ∫ g, Fgξ (g, ξ) ∂(stdGaussian _)) =
      fun ξ ↦ gaussTest x u (z + ξ) from
      funext fun ξ ↦ (gaussTest_eq_integral_stdGaussian x hu.le (z + ξ)).symm,
    isotropicStableLaw_sigma_pow d hα0 hα2.le hσ]

/-! ### 3. Gamma Subordination and the Dynkin Generator Identity for $V_p$ -/

private lemma lyapunovV_eq_gamma_integral {d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (x y : EuclideanSpace ℝ (Fin d)) :
    let q := p / 2
    IntegrableOn (fun u : ℝ ↦ u ^ (-(q + 1)) * (1 - gaussTest x u y)) (Ioi 0) volume ∧
      lyapunovV x p y = (q / Real.Gamma (1 - q)) *
        ∫ u in Ioi (0 : ℝ), u ^ (-(q + 1)) * (1 - gaussTest x u y) := by
  intro q; have hq0 : 0 < q := half_pos hp0
  have hq1 : q < 1 := by change p / 2 < 1; linarith
  have hG : 0 < Real.Gamma (1 - q) := Real.Gamma_pos_of_pos (by linarith)
  have hval := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow
    (p := 1) (q := q) (s := 1 + ‖y - x‖ ^ 2) (by positivity) hq0 hq1
  simp only [div_one, Real.rpow_one, gaussTest] at hval ⊢
  refine ⟨Integrable.of_integral_ne_zero (by rw [hval]; positivity), ?_⟩
  rw [hval, lyapunovV_def]; change (1 + ‖y - x‖ ^ 2) ^ q = _; field_simp [hq0.ne', hG.ne']

private lemma integrableOn_rpow_sub_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (Ioi 0) volume := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha one_pos
  simp only [one_mul, div_one, Real.one_rpow] at h
  exact Integrable.of_integral_ne_zero (by rw [h]; exact (Real.Gamma_pos_of_pos ha).ne')

private lemma fracLaplacianGenerator_lyapunovV_eq_gamma {d : ℕ} (hd : 1 ≤ d) {α p : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α) (x y : EuclideanSpace ℝ (Fin d)) :
    fracLaplacianGenerator α (lyapunovV x p) y = -((p / 2) / Real.Gamma (1 - p / 2)) *
      ∫ u in Ioi (0 : ℝ), u ^ (-(p / 2 + 1)) * gaussGenFormula x α u y := by
  set q : ℝ := p / 2; set cq : ℝ := q / Real.Gamma (1 - q); have hp2 : p < 2 := hpα.trans hα2
  have hα0 : 0 < α := zero_lt_one.trans hα1; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hαq : 0 < α / 2 - q := by change 0 < α / 2 - p / 2; linarith
  let Kuh : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ (-(w.1 ^ (-(q + 1)))) *
    ((gaussTest x w.1 (y + w.2) + gaussTest x w.1 (y - w.2) - 2 * gaussTest x w.1 y) /
      ‖w.2‖ ^ ((d : ℝ) + α))
  have hdiff : ∀ h : EuclideanSpace ℝ (Fin d),
      (lyapunovV x p (y + h) + lyapunovV x p (y - h) - 2 * lyapunovV x p y) /
          ‖h‖ ^ ((d : ℝ) + α) = cq * ∫ u in Ioi (0 : ℝ), Kuh (u, h) := fun h ↦ by
    obtain ⟨hi1, hv1⟩ := lyapunovV_eq_gamma_integral hp0 hp2 x (y + h)
    obtain ⟨hi2, hv2⟩ := lyapunovV_eq_gamma_integral hp0 hp2 x (y - h)
    obtain ⟨hi3, hv3⟩ := lyapunovV_eq_gamma_integral hp0 hp2 x y
    rw [hv1, hv2, hv3, second_diff_integral_div hi1 hi2 hi3]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_; dsimp only [Kuh, q]; ring
  have hmK : Measurable Kuh := by
    unfold Kuh gaussTest; exact (measurable_fst.pow_const _).neg.mul
      (Measurable.div (by fun_prop) ((measurable_norm.comp measurable_snd).pow_const _))
  set C₁ : ℝ := 2 * (MeasureTheory.fractionalKernelConst d α)⁻¹ * (2 : ℝ) ^ (α / 2) *
    ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ α ∂(stdGaussian _)
  have hK_prod : Integrable Kuh ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hmK.aestronglyMeasurable]
    have hm_n : AEStronglyMeasurable (fun u ↦ ∫ h, ‖Kuh (u, h)‖) (volume.restrict (Ioi 0)) :=
      (hmK.norm.stronglyMeasurable.integral_prod_right').measurable.aestronglyMeasurable
    refine ⟨?_, ((integrableOn_rpow_sub_exp_neg hαq).const_mul C₁).mono' hm_n ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (fracLaplacianGenerator_gaussTest hd hα0 hα2 hu x y).1.const_mul (-(u ^ (-(q + 1))))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      obtain ⟨_, hbd, _⟩ := fracLaplacianGenerator_gaussTest hd hα0 hα2 hu x y
      have hpt : ∀ h, ‖Kuh (u, h)‖ = u ^ (-(q + 1)) *
          ‖(gaussTest x u (y + h) + gaussTest x u (y - h) - 2 * gaussTest x u y) /
            ‖h‖ ^ ((d : ℝ) + α)‖ := fun h ↦ by
        dsimp only [Kuh]; rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp_rw [hpt, integral_const_mul]; exact (mul_le_mul_of_nonneg_left hbd
        (Real.rpow_nonneg hu.le _)).trans_eq (rpow_neg_add_one_mul_rpow_exp hu C₁)
  rw [fracLaplacianGenerator_eq_integral, funext hdiff, integral_const_mul,
    ← integral_prod_symm Kuh hK_prod, integral_prod Kuh hK_prod]
  have hcongr : EqOn (fun u ↦ (MeasureTheory.fractionalKernelConst d α / 2) * ∫ h, Kuh (u, h))
      (fun u ↦ -(u ^ (-(q + 1)) * gaussGenFormula x α u y)) (Ioi 0) := fun u hu ↦ by
    dsimp only [Kuh]; rw [integral_const_mul, neg_mul, mul_neg, ← mul_assoc,
      mul_comm (MeasureTheory.fractionalKernelConst d α / 2) (u ^ (-(q + 1))), mul_assoc,
      ← fracLaplacianGenerator_eq_integral,
      (fracLaplacianGenerator_gaussTest hd hα0 hα2 hu x y).2.2]
  rw [show (MeasureTheory.fractionalKernelConst d α / 2) *
          (cq * ∫ u in Ioi (0 : ℝ), ∫ h, Kuh (u, h)) =
        cq * ∫ u in Ioi (0 : ℝ), (MeasureTheory.fractionalKernelConst d α / 2) *
          ∫ h, Kuh (u, h) by rw [integral_const_mul]; ring,
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_neg, mul_neg, neg_mul]

private lemma measurable_and_bdd_fracLaplacianGenerator_lyapunovV {d : ℕ} (hd : 1 ≤ d) {α p : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fracLaplacianGenerator α (lyapunovV x p)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |fracLaplacianGenerator α (lyapunovV x p) y| ≤ M := by
  set q : ℝ := p / 2; set cq : ℝ := q / Real.Gamma (1 - q)
  have hcq : 0 ≤ cq := (div_pos (by change 0 < p / 2; linarith)
    (Real.Gamma_pos_of_pos (by change 0 < 1 - p / 2; linarith))).le
  have hαq : 0 < α / 2 - q := by change 0 < α / 2 - p / 2; linarith
  have hrep : fracLaplacianGenerator α (lyapunovV x p) = fun y ↦
      -cq * ∫ u in Ioi (0 : ℝ), u ^ (-(q + 1)) * gaussGenFormula x α u y :=
    funext fun y ↦ fracLaplacianGenerator_lyapunovV_eq_gamma hd hα1 hα2 hp1 hpα x y
  have hm_pair : Measurable (fun w : EuclideanSpace ℝ (Fin d) × ℝ ↦
      w.2 ^ (-(q + 1)) * gaussGenFormula x α w.2 w.1) :=
    (measurable_snd.pow_const _).mul
      (measurable_gaussGenFormula_comp x α measurable_snd measurable_fst)
  have hm_gen : Measurable (fracLaplacianGenerator α (lyapunovV x p)) := by
    rw [hrep]; exact (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin d) ↦ -cq).mul
      (hm_pair.stronglyMeasurable.integral_prod_right').measurable
  set MG : ℝ := (2 : ℝ) ^ (α / 2) * ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ α ∂(stdGaussian _)
  have hMG : 0 ≤ MG := mul_nonneg (by positivity)
    (integral_nonneg fun g ↦ Real.rpow_nonneg (norm_nonneg g) α)
  have hdom : IntegrableOn (fun u : ℝ ↦ MG * (u ^ ((α / 2 - q) - 1) * Real.exp (-u)))
      (Ioi 0) volume := (integrableOn_rpow_sub_exp_neg hαq).const_mul MG
  refine ⟨hm_gen, cq * ∫ u in Ioi (0 : ℝ), MG * (u ^ ((α / 2 - q) - 1) * Real.exp (-u)),
    mul_nonneg hcq (setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity),
    fun y ↦ ?_⟩
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ‖u ^ (-(q + 1)) * gaussGenFormula x α u y‖ ≤
      MG * (u ^ ((α / 2 - q) - 1) * Real.exp (-u)) :=
    fun u hu ↦ norm_mul_gaussGenFormula_le hd (by linarith) hu x y
  have hint_y := hdom.mono' ((measurable_id.pow_const _ |>.mul
      (measurable_gaussGenFormula_comp x α measurable_id measurable_const)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpt))
  rw [hrep, abs_mul, abs_neg, abs_of_nonneg hcq]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint_y.norm hdom measurableSet_Ioi hpt)) hcq

/-- **Dynkin / Itô Generator Identity** for `lyapunovV`: for $d \ge 1$, $1 < \alpha < 2$,
$\sigma > 0$, $1 \le p < \alpha$, and $x, z \in \mathbb{R}^d$,
$\mathbb{E}_{\xi}[V_p(z + \sigma \xi)] - V_p(z) =
\int_0^{\sigma^\alpha} \mathbb{E}_{w_r}[(-\Delta)^{\alpha/2} V_p(z + w_r)]\,\mathrm{d}r$. -/
theorem dynkin_lyapunovV_subordination {d : ℕ} (hd : 1 ≤ d) {α σ p : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hσ : 0 < σ) (hp1 : 1 ≤ p) (hpα : p < α)
    (x z : EuclideanSpace ℝ (Fin d)) :
    (∫ ξ, lyapunovV x p (z + ξ) ∂(scaledNoiseLaw d α σ)) - lyapunovV x p z =
      ∫ r in Ioc (0 : ℝ) (σ ^ α),
        ∫ w, fracLaplacianGenerator α (lyapunovV x p) (z + w) ∂(isotropicStableLaw d α r) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hp2 : p < 2 := hpα.trans hα2
  set q : ℝ := p / 2; set cq : ℝ := q / Real.Gamma (1 - q); set T : ℝ := σ ^ α
  have hcq_pos : 0 < cq := div_pos (half_pos hp0)
    (Real.Gamma_pos_of_pos (by change 0 < 1 - p / 2; linarith))
  have hαq : 0 < α / 2 - q := by change 0 < α / 2 - p / 2; linarith
  set MG : ℝ := (2 : ℝ) ^ (α / 2) * ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ α ∂(stdGaussian _)
  have hdom_u : Integrable (fun u : ℝ ↦ MG * (u ^ ((α / 2 - q) - 1) * Real.exp (-u)))
      (volume.restrict (Ioi (0 : ℝ))) := (integrableOn_rpow_sub_exp_neg hαq).const_mul MG
  have hrhs_r : ∀ r ∈ Ioc (0 : ℝ) T,
      ∫ w, fracLaplacianGenerator α (lyapunovV x p) (z + w) ∂(isotropicStableLaw d α r) =
        -cq * ∫ u in Ioi (0 : ℝ), u ^ (-(q + 1)) *
          ∫ ξ, gaussGenFormula x α u (z + r ^ (1 / α) • ξ) ∂(isotropicStableLaw d α 1) := by
    intro r hr
    let Fwu : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
      fun w ↦ w.2 ^ (-(q + 1)) * gaussGenFormula x α w.2 (z + w.1)
    have hmFwu : Measurable Fwu := (measurable_snd.pow_const _).mul
      (measurable_gaussGenFormula_comp x α measurable_snd (measurable_const.add measurable_fst))
    have hFwu_int : Integrable Fwu
        ((isotropicStableLaw d α r).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      simpa only [Measure.restrict_univ] using
        integrable_restrict_prod_of_bound_snd MeasurableSet.univ (μ := isotropicStableLaw d α r)
          hmFwu hdom_u fun w _ ↦ (ae_restrict_iff' measurableSet_Ioi).mpr
            (ae_of_all _ fun u hu ↦ norm_mul_gaussGenFormula_le hd hα0 hu x (z + w))
    rw [show (fun w ↦ fracLaplacianGenerator α (lyapunovV x p) (z + w)) =
          fun w ↦ -cq * ∫ u in Ioi (0 : ℝ), Fwu (w, u) from
          funext fun w ↦ fracLaplacianGenerator_lyapunovV_eq_gamma hd hα1 hα2 hp1 hpα x (z + w),
      integral_const_mul, ← integral_prod Fwu hFwu_int, integral_prod_symm Fwu hFwu_int]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_; dsimp only [Fwu]
    rw [integral_const_mul, integral_isotropicStableLaw_add hα0 hα2.le hr.1
      (fun y ↦ gaussGenFormula x α u y)
      (measurable_gaussGenFormula_comp x α measurable_const measurable_id) z]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let Gru : ℝ × ℝ → ℝ := fun w ↦ w.2 ^ (-(q + 1)) *
    ∫ ξ, gaussGenFormula x α w.2 (z + w.1 ^ (1 / α) • ξ) ∂(isotropicStableLaw d α 1)
  have hmGru : Measurable Gru :=
    (measurable_snd.pow_const _).mul ((measurable_gaussGenFormula_comp x α
      (X := (ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) measurable_fst.snd
      (measurable_const.add ((measurable_fst.fst.pow_const (1 / α)).smul measurable_snd)))
      |>.stronglyMeasurable.integral_prod_right').measurable
  have hGru_int : Integrable Gru
      ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine integrable_restrict_prod_of_bound_snd measurableSet_Ioc hmGru hdom_u fun r _ ↦
      (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦ ?_)
    have hu0 : 0 < u := hu; dsimp only [Gru]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    have h1 := abs_integral_prob_le (μ := isotropicStableLaw d α 1)
      (measurable_gaussGenFormula_comp x α measurable_const
        (measurable_const.add (measurable_id.const_smul (r ^ (1 / α)))))
      fun ξ ↦ abs_gaussGenFormula_le hd hα0 hu0.le x (z + r ^ (1 / α) • ξ)
    exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu0.le _)).trans_eq
      (rpow_neg_add_one_mul_rpow_exp hu0 MG)
  have hrhs_eq : (∫ r in Ioc (0 : ℝ) T,
        ∫ w, fracLaplacianGenerator α (lyapunovV x p) (z + w) ∂(isotropicStableLaw d α r)) =
      -cq * ∫ u in Ioi (0 : ℝ), u ^ (-(q + 1)) *
        ((∫ ξ, gaussTest x u (z + ξ) ∂(scaledNoiseLaw d α σ)) - gaussTest x u z) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hrhs_r, integral_const_mul,
      ← integral_prod Gru hGru_int, integral_prod_symm Gru hGru_int]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu; dsimp only [Gru]
    rw [integral_const_mul, ← dynkin_gaussTest hd hα0 hα2 hσ hu0 x z]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [show (fun w ↦ fracLaplacianGenerator α (gaussTest x u) (z + w)) =
        fun w ↦ gaussGenFormula x α u (z + w) from
        funext fun w ↦ (fracLaplacianGenerator_gaussTest hd hα0 hα2 hu0 x (z + w)).2.2,
      integral_isotropicStableLaw_add hα0 hα2.le hr.1 (fun y ↦ gaussGenFormula x α u y)
        (measurable_gaussGenFormula_comp x α measurable_const measurable_id) z]
  rw [hrhs_eq]; set ν := scaledNoiseLaw d α σ
  let k : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun w ↦ w.2 ^ (-(q + 1)) * (1 - gaussTest x w.2 (z + w.1))
  have hmk : Measurable k := by unfold k gaussTest; fun_prop
  have hk_nn : ∀ ξ {u : ℝ}, 0 < u → 0 ≤ k (ξ, u) := fun ξ {u} hu ↦
    mul_nonneg (Real.rpow_nonneg hu.le _)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by dsimp [gaussTest]; nlinarith [hu.le])))
  have hV_int := integrable_lyapunovV_add_scaledNoiseLaw hd hα0 hα2.le hp0.le hpα x z (σ := σ)
  have hk_prod : Integrable k (ν.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hmk.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ξ ↦ (lyapunovV_eq_gamma_integral hp0 hp2 x (z + ξ)).1, ?_⟩
    rw [show (fun ξ ↦ ∫ u in Ioi (0 : ℝ), ‖k (ξ, u)‖) =
        fun ξ ↦ cq⁻¹ * lyapunovV x p (z + ξ) from funext fun ξ ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ Real.norm_of_nonneg (hk_nn ξ hu),
        (lyapunovV_eq_gamma_integral hp0 hp2 x (z + ξ)).2]
      change ∫ u in Ioi 0, k (ξ, u) = cq⁻¹ * (cq * ∫ u in Ioi 0, k (ξ, u))
      rw [← mul_assoc, inv_mul_cancel₀ hcq_pos.ne', one_mul]]
    exact hV_int.const_mul cq⁻¹
  have hlhs_ν : ∫ ξ, lyapunovV x p (z + ξ) ∂ν = cq * ∫ u in Ioi (0 : ℝ), ∫ ξ, k (ξ, u) ∂ν := by
    rw [show (fun ξ ↦ lyapunovV x p (z + ξ)) = fun ξ ↦ cq * ∫ u in Ioi (0 : ℝ), k (ξ, u) from
        funext fun ξ ↦ (lyapunovV_eq_gamma_integral hp0 hp2 x (z + ξ)).2,
      integral_const_mul, ← integral_prod k hk_prod, integral_prod_symm k hk_prod]
  obtain ⟨hiz, hvz⟩ := lyapunovV_eq_gamma_integral hp0 hp2 x z
  change (∫ ξ, lyapunovV x p (z + ξ) ∂ν) - lyapunovV x p z = _; rw [hlhs_ν, hvz]
  change cq * (∫ u in Ioi 0, ∫ ξ, k (ξ, u) ∂ν) -
      cq * (∫ u in Ioi 0, u ^ (-(q + 1)) * (1 - gaussTest x u z)) = _
  rw [← mul_sub, ← integral_sub hk_prod.integral_prod_right hiz, neg_mul, ← mul_neg, ← integral_neg]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := hu
  have hi_g : Integrable (fun ξ ↦ gaussTest x u (z + ξ)) ν :=
    Integrable.of_bound (by unfold gaussTest; fun_prop) 1 (ae_of_all _ fun ξ ↦ by
      dsimp only [gaussTest]; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hu0.le]))
  dsimp only [k]
  rw [integral_const_mul, integral_sub (integrable_const 1) hi_g, integral_const, probReal_univ,
    one_smul]; ring

private lemma integrableOn_integral_isotropicStableLaw_of_bdd {d : ℕ} {α T : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (F : EuclideanSpace ℝ (Fin d) → ℝ) (hm : Measurable F)
    {M : ℝ} (hM : ∀ y, |F y| ≤ M) (z : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun r : ℝ ↦ ∫ w, F (z + w) ∂(isotropicStableLaw d α r)) (Ioc 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let G : ℝ → ℝ := fun r ↦ ∫ ξ, F (z + r ^ (1 / α) • ξ) ∂(isotropicStableLaw d α 1)
  have hm2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ F (z + p.1 ^ (1 / α) • p.2)) :=
    hm.comp (measurable_const.add ((measurable_fst.pow_const (1 / α)).smul measurable_snd))
  have hmG : Measurable G := (hm2.stronglyMeasurable.integral_prod_right').measurable
  have hG_int : IntegrableOn G (Ioc 0 T) volume :=
    Integrable.of_bound hmG.aestronglyMeasurable M (ae_of_all _ fun r ↦ by
      rw [Real.norm_eq_abs]; exact abs_integral_prob_le
        (hm.comp (measurable_const.add (measurable_id.const_smul (r ^ (1 / α))))) fun _ ↦ hM _)
  exact hG_int.congr_fun (fun r hr ↦ (integral_isotropicStableLaw_add hα0 hα2 hr.1 F hm z).symm)
    measurableSet_Ioc

/-- Integrability of $r \mapsto \int |(-\Delta)^{\alpha/2} V_p(z + w)|\,\mathrm{d}\nu_r(w)$ on
$(0, \sigma^\alpha]$. -/
theorem integrableOn_integral_abs_fracLaplacianGenerator_lyapunovV {d : ℕ} (hd : 1 ≤ d)
    {α σ p : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hp1 : 1 ≤ p) (hpα : p < α)
    (x z : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun r : ℝ ↦
      ∫ w, |fracLaplacianGenerator α (lyapunovV x p) (z + w)| ∂(isotropicStableLaw d α r))
      (Ioc 0 (σ ^ α)) volume := by
  obtain ⟨hm, M, _, hM⟩ := measurable_and_bdd_fracLaplacianGenerator_lyapunovV hd hα1 hα2 hp1 hpα x
  exact integrableOn_integral_isotropicStableLaw_of_bdd (by linarith) hα2.le
    (fun y ↦ |fracLaplacianGenerator α (lyapunovV x p) y|)
    (continuous_abs.measurable.comp hm) (fun y ↦ by rw [abs_abs]; exact hM y) z

/-- Triangle-inequality form of the Dynkin generator bound:
$|\mathbb{E}[V_p(z + \sigma \xi)] - V_p(z)| \le \int_0^{\sigma^\alpha} \mathbb{E}[|(-\Delta)^{\alpha
/ 2} V_p(z + w_r)|]\,\mathrm{d}r$. -/
theorem abs_integral_scaledNoiseLaw_lyapunovV_sub_le {d : ℕ} (hd : 1 ≤ d) {α σ p : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hσ : 0 < σ) (hp1 : 1 ≤ p) (hpα : p < α)
    (x z : EuclideanSpace ℝ (Fin d)) :
    |(∫ ξ, lyapunovV x p (z + ξ) ∂(scaledNoiseLaw d α σ)) - lyapunovV x p z| ≤
      ∫ r in Ioc (0 : ℝ) (σ ^ α),
        ∫ w, |fracLaplacianGenerator α (lyapunovV x p) (z + w)| ∂(isotropicStableLaw d α r) := by
  obtain ⟨hm, M, _, hM⟩ := measurable_and_bdd_fracLaplacianGenerator_lyapunovV hd hα1 hα2 hp1 hpα x
  have hi1 := integrableOn_integral_isotropicStableLaw_of_bdd (T := σ ^ α)
    (by linarith) hα2.le _ hm hM z
  have hi2 := integrableOn_integral_abs_fracLaplacianGenerator_lyapunovV
    (σ := σ) hd hα1 hα2 hp1 hpα x z
  rw [dynkin_lyapunovV_subordination hd hα1 hα2 hσ hp1 hpα x z, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hi1.norm hi2 measurableSet_Ioc
    fun r _ ↦ by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun w ↦ fracLaplacianGenerator α (lyapunovV x p) (z + w)))

end Papers.arxiv_2403_02051

end
