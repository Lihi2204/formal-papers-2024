module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00096.Defs
public import Papers.arxiv_2407_00096.DifferentialEquations
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Analysis.CylinderFunction.Hankel

import PaperLib.Analysis.RadonTransform.BesselZero
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cauchy--Poisson Distributional Laplacian, Wirtinger Form, and Hankel Sign (`2407.00096v1`)

Formalization of `src/appx4_differential_eqn.tex` (lines 12--38, 95--111): massless Cauchy--Poisson
harmonicity, Poisson delta limit, repaired 2D distributional Laplacian $\nabla^2 w_0 =
2\,\partial_\tau\delta$, Wirtinger factorization and $1/z + 1/\bar z$ representations, inner
Hankel branch $H_1^{(2)}$, and verified source discrepancies.
See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00096

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology Real

private lemma sum_sq_pos_of_ne_zero' {x y : ℝ} (h : (x, y) ≠ (0, 0)) : 0 < x ^ 2 + y ^ 2 := by
  by_contra hle; push Not at hle
  exact h (Prod.ext (by nlinarith [sq_nonneg x, sq_nonneg y])
    (by nlinarith [sq_nonneg x, sq_nonneg y]))

/-! ### Massless Cauchy--Poisson Kernel and Distributional Laplacian (`appx4:12-38`, `Eq:master`) -/

private lemma hasDerivAt_prod_left (x y : ℝ) : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x := by
  have h : ContinuousLinearMap.toSpanSingleton ℝ ((1, 0) : ℝ × ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) := by ext <;> simp
  rw [HasDerivAt, HasDerivAtFilter, h]; exact (hasDerivAt_id x).prodMk (hasDerivAt_const x y)

private lemma hasDerivAt_prod_right (x y : ℝ) : HasDerivAt (fun u : ℝ ↦ (x, u)) (0, 1) y := by
  have h : ContinuousLinearMap.toSpanSingleton ℝ ((0, 1) : ℝ × ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) := by ext <;> simp
  rw [HasDerivAt, HasDerivAtFilter, h]; exact (hasDerivAt_const y x).prodMk (hasDerivAt_id y)

private lemma prod_contDiff_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {x tau : ℝ} (hf : ContDiffAt ℝ 2 f (x, tau)) :
    (deriv (fun s ↦ f (s, tau)) x = fderiv ℝ f (x, tau) (1, 0)) ∧
      (deriv (fun s ↦ f (x, s)) tau = fderiv ℝ f (x, tau) (0, 1)) ∧
      (deriv (fun s ↦ deriv (fun u ↦ f (u, tau)) s) x =
        fderiv ℝ (fderiv ℝ f) (x, tau) (1, 0) (1, 0)) ∧
      (deriv (fun s ↦ deriv (fun u ↦ f (x, u)) s) tau =
        fderiv ℝ (fderiv ℝ f) (x, tau) (0, 1) (0, 1)) ∧
      (deriv (fun s ↦ deriv (fun u ↦ f (u, s)) x) tau =
        deriv (fun s ↦ deriv (fun u ↦ f (s, u)) tau) x) := by
  obtain ⟨W, hW, hfW⟩ := hf.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.mp hW with ⟨V, hVW, hVo, hpV⟩
  have hfd : ∀ p ∈ V, HasFDerivAt f (fderiv ℝ f p) p := fun p hp ↦
    (((hfW.mono hVW p hp).contDiffAt (hVo.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hf1 : ∀ x' τ', (x', τ') ∈ V → deriv (fun u ↦ f (u, τ')) x' = fderiv ℝ f (x', τ') (1, 0) :=
    fun x' τ' hp ↦ ((hfd (x', τ') hp).comp_hasDerivAt x' (hasDerivAt_prod_left x' τ')).deriv
  have hf2 : ∀ x' τ', (x', τ') ∈ V → deriv (fun u ↦ f (x', u)) τ' = fderiv ℝ f (x', τ') (0, 1) :=
    fun x' τ' hp ↦ ((hfd (x', τ') hp).comp_hasDerivAt τ' (hasDerivAt_prod_right x' τ')).deriv
  have hf' := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have d2 := fun (v : ℝ × ℝ) ↦ (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp (x, tau) hf'
  have ev_x : ∀ᶠ s in 𝓝 x, (s, tau) ∈ V :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (hVo.mem_nhds hpV)
  have ev_y : ∀ᶠ s in 𝓝 tau, (x, s) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually_mem (hVo.mem_nhds hpV)
  have hd_xy : deriv (fun s ↦ deriv (fun u ↦ f (u, s)) x) tau =
      fderiv ℝ (fderiv ℝ f) (x, tau) (0, 1) (1, 0) := by
    rw [EventuallyEq.deriv_eq (ev_y.mono fun s hs ↦ hf1 x s hs)]
    exact ((d2 (1, 0)).comp_hasDerivAt tau (hasDerivAt_prod_right x tau)).deriv
  have hd_yx : deriv (fun s ↦ deriv (fun u ↦ f (s, u)) tau) x =
      fderiv ℝ (fderiv ℝ f) (x, tau) (1, 0) (0, 1) := by
    rw [EventuallyEq.deriv_eq (ev_x.mono fun s hs ↦ hf2 s tau hs)]
    exact ((d2 (0, 1)).comp_hasDerivAt x (hasDerivAt_prod_left x tau)).deriv
  have hsymm := second_derivative_symmetric_of_eventually_of_real
    (Filter.eventually_of_mem (hVo.mem_nhds hpV) hfd) hf' (0, 1) (1, 0)
  refine ⟨hf1 x tau hpV, hf2 x tau hpV, ?_, ?_, by rw [hd_xy, hd_yx, hsymm]⟩
  · rw [EventuallyEq.deriv_eq (ev_x.mono fun s hs ↦ hf1 s tau hs)]
    exact ((d2 (1, 0)).comp_hasDerivAt x (hasDerivAt_prod_left x tau)).deriv
  · rw [EventuallyEq.deriv_eq (ev_y.mono fun s hs ↦ hf2 x s hs)]
    exact ((d2 (0, 1)).comp_hasDerivAt tau (hasDerivAt_prod_right x tau)).deriv

/-- Massless Wick-rotated Cauchy--Poisson kernel $w_0(x, \tau) = \frac{\tau}{\pi(x^2 + \tau^2)}$
(`Eq:Imzero2`). -/
def cauchyPoissonKernel (x tau : ℝ) : ℝ := tau / (Real.pi * (x ^ 2 + tau ^ 2))

theorem cauchyPoissonKernel_def :
    cauchyPoissonKernel = fun x tau : ℝ ↦ tau / (Real.pi * (x ^ 2 + tau ^ 2)) := by rfl

@[simp]
theorem cauchyPoissonKernel_apply (x tau : ℝ) :
    cauchyPoissonKernel x tau = tau / (Real.pi * (x ^ 2 + tau ^ 2)) := by rfl

/-- Massless Wick-rotated propagator coincides with the Cauchy--Poisson kernel (`Eq:Imzero2`). -/
theorem salpeterWick_zero_eq_cauchyPoissonKernel (x tau : ℝ) :
    salpeterWick 0 x tau = cauchyPoissonKernel x tau := by
  rw [salpeterWick_apply, baeumerPropagatorClosed_zero, cauchyPoissonKernel_apply]; ring

/-- Complex partial-fraction identity (`appx4:29`):
$\frac{2\tau}{x^2 + \tau^2} = \frac{1}{\tau + \mathrm{i}x} + \frac{1}{\tau - \mathrm{i}x}$. -/
theorem cauchyPoissonKernel_partialFrac {x tau : ℝ} (hxt : x ^ 2 + tau ^ 2 ≠ 0) :
    (2 * (tau : ℂ)) / ((x : ℂ) ^ 2 + (tau : ℂ) ^ 2) =
      1 / ((tau : ℂ) + I * (x : ℂ)) + 1 / ((tau : ℂ) - I * (x : ℂ)) := by
  have hz : ((tau : ℂ) + I * (x : ℂ)) * ((tau : ℂ) - I * (x : ℂ)) =
      (x : ℂ) ^ 2 + (tau : ℂ) ^ 2 := by ring_nf; rw [Complex.I_sq]; ring
  have h0 : ((tau : ℂ) + I * (x : ℂ)) * ((tau : ℂ) - I * (x : ℂ)) ≠ 0 := by
    rw [hz]; exact_mod_cast hxt
  obtain ⟨hz1, hz2⟩ := mul_ne_zero_iff.mp h0
  rw [← hz]; field_simp [hz1, hz2]; ring

private lemma cauchyPoissonKernel_derivs {x tau : ℝ} (hxt : x ^ 2 + tau ^ 2 ≠ 0) :
    let wx := fun s t : ℝ ↦ -2 * s * t / (Real.pi * (s ^ 2 + t ^ 2) ^ 2)
    let wt := fun s t : ℝ ↦ (s ^ 2 - t ^ 2) / (Real.pi * (s ^ 2 + t ^ 2) ^ 2)
    let wxx := fun s t : ℝ ↦ 2 * t * (3 * s ^ 2 - t ^ 2) / (Real.pi * (s ^ 2 + t ^ 2) ^ 3)
    HasDerivAt (fun s ↦ cauchyPoissonKernel s tau) (wx x tau) x ∧
      HasDerivAt (fun s ↦ wx s tau) (wxx x tau) x ∧
      HasDerivAt (fun s ↦ cauchyPoissonKernel x s) (wt x tau) tau ∧
      HasDerivAt (fun s ↦ wt x s) (-wxx x tau) tau ∧
      HasDerivAt (fun s ↦ -s / (Real.pi * (s ^ 2 + tau ^ 2))) (wt x tau) x := by
  intro wx wt wxx
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.pi * (s ^ 2 + tau ^ 2)) (2 * Real.pi * x) x :=
    (((hasDerivAt_pow 2 x).add_const (tau ^ 2)).const_mul Real.pi).congr_deriv (by simp; ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.pi * (s ^ 2 + tau ^ 2) ^ 2)
      (4 * Real.pi * x * (x ^ 2 + tau ^ 2)) x :=
    ((((hasDerivAt_pow 2 x).add_const (tau ^ 2)).pow 2).const_mul Real.pi).congr_deriv
      (by simp; ring)
  have he1 : HasDerivAt (fun s : ℝ ↦ Real.pi * (x ^ 2 + s ^ 2)) (2 * Real.pi * tau) tau :=
    (((hasDerivAt_pow 2 tau).const_add (x ^ 2)).const_mul Real.pi).congr_deriv (by simp; ring)
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.pi * (x ^ 2 + s ^ 2) ^ 2)
      (4 * Real.pi * tau * (x ^ 2 + tau ^ 2)) tau :=
    ((((hasDerivAt_pow 2 tau).const_add (x ^ 2)).pow 2).const_mul Real.pi).congr_deriv
      (by simp; ring)
  have hd : Real.pi * (x ^ 2 + tau ^ 2) ≠ 0 := mul_ne_zero Real.pi_ne_zero hxt
  have hd' : Real.pi * (x ^ 2 + tau ^ 2) ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hxt)
  refine ⟨((hasDerivAt_const x tau).div hd1 hd).congr_deriv (by dsimp [wx]; field_simp; ring),
    ((((hasDerivAt_id x).const_mul (-2 * tau)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [wx]; ring)).div hd2 hd').congr_deriv
      (by dsimp [wxx]; field_simp; ring),
    ((hasDerivAt_id tau).div he1 hd).congr_deriv (by dsimp [wt]; field_simp; ring),
    ((((hasDerivAt_pow 2 tau).const_sub (x ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).div he2 hd').congr_deriv
      (by dsimp [wxx]; field_simp; ring),
    (((hasDerivAt_id x).neg).div hd1 hd).congr_deriv (by dsimp [wt]; field_simp; ring)⟩

/-- Pointwise harmonicity of $w_0(x, \tau)$ away from $(0, 0)$ (`appx4:22`):
$(\partial_x^2 + \partial_\tau^2) w_0(x, \tau) = 0$. -/
theorem cauchyPoissonKernel_harmonic {x tau : ℝ} (hxt : x ^ 2 + tau ^ 2 ≠ 0) :
    deriv (deriv (fun s ↦ cauchyPoissonKernel s tau)) x +
      deriv (deriv (fun s ↦ cauchyPoissonKernel x s)) tau = 0 := by
  have hevx : deriv (fun s ↦ cauchyPoissonKernel s tau) =ᶠ[𝓝 x]
      fun s ↦ -2 * s * tau / (Real.pi * (s ^ 2 + tau ^ 2) ^ 2) :=
    ((continuous_id.pow 2 |>.add continuous_const).continuousAt.eventually_ne hxt).mono
      fun s hs ↦ (cauchyPoissonKernel_derivs hs).1.deriv
  have hevt : deriv (fun s ↦ cauchyPoissonKernel x s) =ᶠ[𝓝 tau]
      fun s ↦ (x ^ 2 - s ^ 2) / (Real.pi * (x ^ 2 + s ^ 2) ^ 2) :=
    ((continuous_const.add (continuous_id.pow 2)).continuousAt.eventually_ne hxt).mono
      fun s hs ↦ (cauchyPoissonKernel_derivs hs).2.2.1.deriv
  rw [hevx.deriv_eq, hevt.deriv_eq, (cauchyPoissonKernel_derivs hxt).2.1.deriv,
    (cauchyPoissonKernel_derivs hxt).2.2.2.1.deriv, add_neg_cancel]

private lemma tendsto_poissonKernel_integral_param {F : ℝ → ℝ → ℝ}
    (hF_cont : Continuous (Function.uncurry F)) (hF_bd : ∃ C, ∀ ε x, |F ε x| ≤ C) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, cauchyPoissonKernel x ε * F ε x) (𝓝[>] 0) (𝓝 (F 0 0)) := by
  obtain ⟨C, hC⟩ := hF_bd
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ x : ℝ, cauchyPoissonKernel x ε * F ε x =
      ∫ u : ℝ, (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) * F ε (ε * u) :=
    eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
      have hsc := Measure.integral_comp_mul_left (fun x ↦ cauchyPoissonKernel x ε * F ε x) ε
      rw [abs_of_pos (inv_pos.mpr hε), smul_eq_mul] at hsc
      rw [show ∫ x : ℝ, cauchyPoissonKernel x ε * F ε x =
          ε * ∫ u : ℝ, cauchyPoissonKernel (ε * u) ε * F ε (ε * u) by
        rw [hsc]; field_simp [hε.ne'], ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [cauchyPoissonKernel_apply]; have hu : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp [hε.ne', Real.pi_ne_zero, hu]; ring
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hlim : ∫ u : ℝ, (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) * F 0 0 = F 0 0 := by
    rw [integral_mul_const, integral_const_mul, integral_univ_inv_one_add_sq]
    field_simp [Real.pi_ne_zero]
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹))
    (Eventually.of_forall fun ε ↦ ((continuous_const.mul ((continuous_const.add
      (continuous_pow 2)).inv₀ fun u ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg u)).ne')).mul
      (hF_cont.comp (continuous_const.prodMk (continuous_const.mul
        continuous_id)))).aestronglyMeasurable)
    (Eventually.of_forall fun ε ↦ Eventually.of_forall fun u ↦ by
      have hp : 0 ≤ Real.pi⁻¹ * (1 + u ^ 2)⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC ε (ε * u)) hp)
    ((integrable_inv_one_add_sq.const_mul Real.pi⁻¹).const_mul C)
    (Eventually.of_forall fun u ↦ by
      have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have ht : Tendsto (fun ε : ℝ ↦ (ε, ε * u)) (𝓝[>] 0) (𝓝 (0, 0)) :=
        (nhds_prod_eq (x := (0 : ℝ)) (y := (0 : ℝ))).symm ▸
          ht0.prodMk (by simpa using ht0.mul_const u)
      exact tendsto_const_nhds.mul (hF_cont.continuousAt.tendsto.comp ht))

/-- Poisson delta identity (`appx4:17`): for continuous compactly supported
$\varphi : \mathbb{R} \to \mathbb{R}$, $\lim_{\varepsilon \to 0^+} \int_{\mathbb{R}}
\frac{\varepsilon}{\pi(x^2 + \varepsilon^2)}\varphi(x)\,dx = \varphi(0)$. -/
theorem tendsto_poissonKernel_integral {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (ε / (Real.pi * (x ^ 2 + ε ^ 2))) * φ x)
      (𝓝[>] 0) (𝓝 (φ 0)) := by
  obtain ⟨B, hB⟩ := hsupp.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  refine tendsto_poissonKernel_integral_param (F := fun _ x ↦ φ x)
    (hφ.comp continuous_snd) ⟨max B 0, fun _ x ↦ ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact le_trans (by simpa [Real.norm_eq_abs] using hB x hx) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _

private lemma abs_ge_of_notMem_Ioc {R x : ℝ} (hx : x ∉ Ioc (-R) R) : R ≤ |x| :=
  by_contra fun h ↦ let ⟨h1, h2⟩ := abs_lt.mp (not_le.mp h); hx ⟨by linarith, by linarith⟩

private lemma continuous_cpW (s : ℝ) (hs : s ≠ 0) :
    Continuous (fun x ↦ cauchyPoissonKernel x s) :=
  continuous_const.div (continuous_const.mul ((continuous_id.pow 2).add continuous_const))
    fun x ↦ mul_ne_zero Real.pi_ne_zero (by positivity)

private lemma continuous_cpWt (s : ℝ) (hs : s ≠ 0) :
    Continuous (fun x ↦ (x ^ 2 - s ^ 2) / (Real.pi * (x ^ 2 + s ^ 2) ^ 2)) :=
  ((continuous_id.pow 2).sub continuous_const).div
    (continuous_const.mul (((continuous_id.pow 2).add continuous_const).pow 2))
    fun x ↦ mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (by positivity))

private lemma cauchyPoissonKernel_l1 {τ : ℝ} (hτ : τ ≠ 0) :
    Integrable (fun x : ℝ ↦ |cauchyPoissonKernel x τ|) ∧
      ∫ x : ℝ, |cauchyPoissonKernel x τ| = 1 := by
  have hτp : 0 < |τ| := abs_pos.mpr hτ
  have heq : (fun x : ℝ ↦ |cauchyPoissonKernel x τ|) = fun x ↦ cauchyPoissonKernel x |τ| :=
    funext fun x ↦ by
      rw [cauchyPoissonKernel_apply, cauchyPoissonKernel_apply, abs_div,
        abs_of_pos (mul_pos Real.pi_pos (by positivity)), sq_abs]
  rw [heq]
  have hint : Integrable (fun x : ℝ ↦ cauchyPoissonKernel x |τ|) :=
    ((integrable_inv_one_add_sq.const_mul (Real.pi * |τ|)⁻¹).comp_mul_left'
      (inv_ne_zero hτp.ne')).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [cauchyPoissonKernel_apply]; have hd : |τ| ^ 2 + x ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hτp.ne', hd]; ring_nf)
  have hsc := Measure.integral_comp_mul_left (fun x ↦ cauchyPoissonKernel x |τ|) |τ|
  rw [abs_of_pos (inv_pos.mpr hτp), smul_eq_mul] at hsc
  have h1 : ∫ u : ℝ, cauchyPoissonKernel (|τ| * u) |τ| = |τ|⁻¹ := by
    rw [show (fun u ↦ cauchyPoissonKernel (|τ| * u) |τ|) =
        fun u ↦ (Real.pi * |τ|)⁻¹ * (1 + u ^ 2)⁻¹ from funext fun u ↦ by
      rw [cauchyPoissonKernel_apply]; have hu : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hτp.ne', hu]; ring_nf,
      integral_const_mul, integral_univ_inv_one_add_sq]
    field_simp [Real.pi_ne_zero, hτp.ne']
  exact ⟨hint, mul_left_cancel₀ (inv_ne_zero hτp.ne') (by rw [← hsc, h1, mul_one])⟩

private lemma phi_derivs {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    let d1 := fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)
    let d2 := fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)
    let d11 := fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0)
    let d22 := fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ φ) p (0, 1) (0, 1)
    let d21 := fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ φ) p (0, 1) (1, 0)
    (Continuous d1 ∧ Continuous d2 ∧ Continuous d11 ∧ Continuous d22 ∧ Continuous d21) ∧
      ∀ x τ, HasDerivAt (fun s ↦ φ (s, τ)) (d1 (x, τ)) x ∧
        HasDerivAt (fun s ↦ φ (x, s)) (d2 (x, τ)) τ ∧
        HasDerivAt (fun s ↦ d1 (s, τ)) (d11 (x, τ)) x ∧
        HasDerivAt (fun s ↦ d2 (x, s)) (d22 (x, τ)) τ ∧
        HasDerivAt (fun s ↦ d1 (x, s)) (d21 (x, τ)) τ := by
  intro d1 d2 d11 d22 d21
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have ap (v : ℝ × ℝ) : Continuous (fun p ↦ fderiv ℝ φ p v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by norm_num))
  have ap2 (u v : ℝ × ℝ) : Continuous (fun p ↦ fderiv ℝ (fderiv ℝ φ) p u v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp ((ContinuousLinearMap.apply ℝ
      ((ℝ × ℝ) →L[ℝ] ℝ) u).continuous.comp (hcd1.continuous_fderiv (by norm_num)))
  refine ⟨⟨ap (1, 0), ap (0, 1), ap2 (1, 0) (1, 0), ap2 (0, 1) (0, 1), ap2 (0, 1) (1, 0)⟩,
    fun x τ ↦ ?_⟩
  have hdφ := (hφ.differentiable (by norm_num) (x, τ)).hasFDerivAt
  have d_ap (v : ℝ × ℝ) := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x, τ)
    (hcd1.differentiable (by norm_num) (x, τ)).hasFDerivAt
  refine ⟨hdφ.comp_hasDerivAt x (hasDerivAt_prod_left x τ),
    hdφ.comp_hasDerivAt τ (hasDerivAt_prod_right x τ), ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply]
      using (d_ap (1, 0)).comp_hasDerivAt x (hasDerivAt_prod_left x τ)
  · simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply]
      using (d_ap (0, 1)).comp_hasDerivAt τ (hasDerivAt_prod_right x τ)
  · simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply]
      using (d_ap (1, 0)).comp_hasDerivAt τ (hasDerivAt_prod_right x τ)

private lemma laplacian_strip_ibp {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {R a b : ℝ} (hR : 0 < R)
    (hab : a ≤ b) (h0 : ∀ τ ∈ Icc a b, τ ≠ 0)
    (hvan : ∀ p : ℝ × ℝ, R ≤ dist p 0 →
      φ p = 0 ∧ fderiv ℝ φ p (1, 0) = 0 ∧ fderiv ℝ φ p (0, 1) = 0 ∧
        fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) = 0 ∧
        fderiv ℝ (fderiv ℝ φ) p (0, 1) (0, 1) = 0) :
    let d2 := fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)
    let d11 := fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0)
    let d22 := fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ φ) p (0, 1) (0, 1)
    let wt := fun s t : ℝ ↦ (s ^ 2 - t ^ 2) / (Real.pi * (s ^ 2 + t ^ 2) ^ 2)
    ∫ τ in a..b, ∫ x : ℝ, cauchyPoissonKernel x τ * (d11 (x, τ) + d22 (x, τ)) =
      ∫ x in (-R)..R, ((cauchyPoissonKernel x b * d2 (x, b) - wt x b * φ (x, b)) -
        (cauchyPoissonKernel x a * d2 (x, a) - wt x a * φ (x, a))) := by
  intro d2 d11 d22 wt
  obtain ⟨⟨_, _, hc11, hc22, _⟩, hpd⟩ := phi_derivs hφ
  let d1 := fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)
  let wx := fun s t : ℝ ↦ -2 * s * t / (Real.pi * (s ^ 2 + t ^ 2) ^ 2)
  let wxx := fun s t : ℝ ↦ 2 * t * (3 * s ^ 2 - t ^ 2) / (Real.pi * (s ^ 2 + t ^ 2) ^ 3)
  have hvx (x τ : ℝ) (hx : R ≤ |x|) :=
    hvan (x, τ) (by simpa only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, sub_zero] using
      le_max_of_le_left hx)
  have hcw : ContinuousOn (fun p : ℝ × ℝ ↦ cauchyPoissonKernel p.1 p.2) (Icc (-R) R ×ˢ Icc a b) :=
    continuousOn_snd.div (continuousOn_const.mul ((continuousOn_fst.pow 2).add
      (continuousOn_snd.pow 2))) fun p hp ↦ mul_ne_zero Real.pi_ne_zero
      (by have := h0 p.2 hp.2; positivity)
  have hcwxx : ContinuousOn (fun p : ℝ × ℝ ↦ wxx p.1 p.2) (Icc (-R) R ×ˢ Icc a b) :=
    (continuousOn_const.mul continuousOn_snd |>.mul ((continuousOn_const.mul
      (continuousOn_fst.pow 2)).sub (continuousOn_snd.pow 2))).div (continuousOn_const.mul
      (((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2)).pow 3))
      fun p hp ↦ mul_ne_zero Real.pi_ne_zero (pow_ne_zero 3 (by have := h0 p.2 hp.2; positivity))
  have hinner : ∀ τ ∈ Icc a b,
      ∫ x : ℝ, cauchyPoissonKernel x τ * (d11 (x, τ) + d22 (x, τ)) =
        ∫ x in (-R)..R, (wxx x τ * φ (x, τ) + cauchyPoissonKernel x τ * d22 (x, τ)) := by
    intro τ hτ; have hτ0 := h0 τ hτ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      obtain ⟨_, _, _, h11, h22⟩ := hvx x τ (abs_ge_of_notMem_Ioc hx); simp [d11, d22, h11, h22],
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have h_ii1 : IntervalIntegrable (fun x ↦ cauchyPoissonKernel x τ * d11 (x, τ)) volume (-R) R :=
      ((continuous_cpW τ hτ0).mul
        (hc11.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    have h_ii2 : IntervalIntegrable (fun x ↦ cauchyPoissonKernel x τ * d22 (x, τ)) volume (-R) R :=
      ((continuous_cpW τ hτ0).mul
        (hc22.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    have h_ii3 : IntervalIntegrable (fun x ↦ wxx x τ * φ (x, τ)) volume (-R) R :=
      ((hcwxx.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx ↦
        ⟨by simpa [uIcc_of_le (by linarith : -R ≤ R)] using hx, hτ⟩)).mul
        (hφ.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn).intervalIntegrable
    have hibp_x : ∫ x in (-R)..R,
        (cauchyPoissonKernel x τ * d11 (x, τ) - wxx x τ * φ (x, τ)) = 0 := by
      have hd : ∀ x ∈ uIcc (-R) R, HasDerivAt
          (fun s ↦ cauchyPoissonKernel s τ * d1 (s, τ) - wx s τ * φ (s, τ))
          (cauchyPoissonKernel x τ * d11 (x, τ) - wxx x τ * φ (x, τ)) x := fun x _ ↦ by
        have hkd := cauchyPoissonKernel_derivs (x := x) (tau := τ) (by positivity)
        exact ((hkd.1.mul (hpd x τ).2.2.1).sub (hkd.2.1.mul (hpd x τ).1)).congr_deriv
          (by dsimp [d1, d11, wx, wxx]; ring)
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h_ii1.sub h_ii3)
      obtain ⟨hRm, hRm1, _⟩ := hvx (-R) τ (by rw [abs_of_neg (neg_neg_of_pos hR), neg_neg])
      obtain ⟨hRp, hRp1, _⟩ := hvx R τ (by rw [abs_of_pos hR])
      simpa [d1, hRm, hRm1, hRp, hRp1] using hsub
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add h_ii1 h_ii2, show ∫ x in (-R)..R,
      cauchyPoissonKernel x τ * d11 (x, τ) = ∫ x in (-R)..R, wxx x τ * φ (x, τ) from by
        linarith [intervalIntegral.integral_sub h_ii1 h_ii3],
      ← intervalIntegral.integral_add h_ii3 h_ii2]
  rw [intervalIntegral.integral_congr (fun τ hτ ↦ hinner τ (by rwa [uIcc_of_le hab] at hτ))]
  have hswap : ∫ τ in a..b, ∫ x in (-R)..R,
        (wxx x τ * φ (x, τ) + cauchyPoissonKernel x τ * d22 (x, τ)) =
      ∫ x in (-R)..R, ∫ τ in a..b,
        (wxx x τ * φ (x, τ) + cauchyPoissonKernel x τ * d22 (x, τ)) := by
    have hm : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1))
        (Icc a b ×ˢ Icc (-R) R) (Icc (-R) R ×ˢ Icc a b) := fun _ hp ↦ ⟨hp.2, hp.1⟩
    have hcont := ((hcwxx.comp (continuous_snd.prodMk continuous_fst).continuousOn hm).mul
      (hφ.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn).add
      ((hcw.comp (continuous_snd.prodMk continuous_fst).continuousOn hm).mul
      (hc22.comp (continuous_snd.prodMk continuous_fst)).continuousOn)
    have hint : Integrable (Function.uncurry fun τ x ↦
        wxx x τ * φ (x, τ) + cauchyPoissonKernel x τ * d22 (x, τ))
        ((volume.restrict (uIoc a b)).prod (volume.restrict (Ioc (-R) R))) := by
      rw [Measure.prod_restrict]
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self) Ioc_subset_Icc_self)
    simpa only [intervalIntegral.integral_of_le (by linarith : -R ≤ R)] using
      MeasureTheory.intervalIntegral_integral_swap hint
  rw [hswap]; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by linarith : -R ≤ R)] at hx
  have h_ii_x : IntervalIntegrable
      (fun τ ↦ wxx x τ * φ (x, τ) + cauchyPoissonKernel x τ * d22 (x, τ)) volume a b :=
    (((hcwxx.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hτ ↦ ⟨hx, by simpa [uIcc_of_le hab] using hτ⟩)).mul
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).add
      ((hcw.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hτ ↦ ⟨hx, by simpa [uIcc_of_le hab] using hτ⟩)).mul
        (hc22.comp (continuous_const.prodMk continuous_id)).continuousOn)).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ by
    have hτ0 := h0 τ (by rwa [uIcc_of_le hab] at hτ)
    have hkd := cauchyPoissonKernel_derivs (x := x) (tau := τ) (by positivity)
    exact ((hkd.2.2.1.mul (hpd x τ).2.2.2.1).sub
      (hkd.2.2.2.1.mul (hpd x τ).2.1)).congr_deriv (by dsimp [d2, d22, wt, wxx]; ring)) h_ii_x

private lemma residual_x_log_bound {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∫ x in (-R)..R, |x| / (x ^ 2 + ε ^ 2) = Real.log (R ^ 2 + ε ^ 2) - 2 * Real.log ε := by
  have hden : ∀ x : ℝ, x ^ 2 + ε ^ 2 ≠ 0 := fun x ↦ by positivity
  have hd : ∀ x : ℝ, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.log (s ^ 2 + ε ^ 2))
      (x / (x ^ 2 + ε ^ 2)) x := fun x ↦
    (((hasDerivAt_pow 2 x).add_const (ε ^ 2)).log (hden x) |>.const_mul _).congr_deriv
      (by simp; ring)
  have hcont : Continuous (fun x : ℝ ↦ |x| / (x ^ 2 + ε ^ 2)) :=
    continuous_abs.div ((continuous_id.pow 2).add continuous_const) hden
  have hi2 : ∫ x in (0 : ℝ)..R, |x| / (x ^ 2 + ε ^ 2) =
      (1 / 2 : ℝ) * (Real.log (R ^ 2 + ε ^ 2) - Real.log (ε ^ 2)) := by
    rw [show ∫ x in (0 : ℝ)..R, |x| / (x ^ 2 + ε ^ 2) = ∫ x in (0 : ℝ)..R, x / (x ^ 2 + ε ^ 2) from
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hR.le] at hx; rw [abs_of_nonneg hx.1],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        ((continuous_id.div ((continuous_id.pow 2).add continuous_const)
          hden).intervalIntegrable 0 R)]
    ring_nf
  have hi1 : ∫ x in (-R)..0, |x| / (x ^ 2 + ε ^ 2) = ∫ x in (0 : ℝ)..R, |x| / (x ^ 2 + ε ^ 2) := by
    have hneg := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (fun x ↦ |x| / (x ^ 2 + ε ^ 2))).symm
    simpa only [neg_zero] using hneg.trans
      (intervalIntegral.integral_congr fun x _ ↦ by rw [abs_neg, neg_sq])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0)
    (hcont.intervalIntegrable 0 R), hi1, hi2,
    show Real.log (ε ^ 2) = 2 * Real.log ε by simp [Real.log_pow]]; ring

/-- **Repaired 2D distributional Laplacian (`appx4:22-36`, `Eq:master`)**: for every
$\varphi \in C^2_c(\mathbb{R}^2)$,
$\int_{\mathbb{R}^2} w_0(x, \tau) (\partial_x^2 + \partial_\tau^2)\varphi(x, \tau)\,dx\,d\tau =
-2\,\partial_\tau\varphi(0, 0)$, i.e. $\nabla^2 w_0 = 2\,\partial_\tau \delta$. -/
theorem cauchyPoissonKernel_distributional_laplacian {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ∫ p : ℝ × ℝ, cauchyPoissonKernel p.1 p.2 *
        (deriv (deriv (fun s ↦ φ (s, p.2))) p.1 + deriv (deriv (fun s ↦ φ (p.1, s))) p.2) =
      -2 * deriv (fun s ↦ φ (0, s)) 0 := by
  obtain ⟨⟨hc1, hc2, hc11, hc22, hc21⟩, hpd⟩ := phi_derivs hφ
  obtain ⟨r₀, hr₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max r₀ 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right r₀ 0]
  have hvan_p : ∀ p : ℝ × ℝ, R ≤ dist p (0 : ℝ × ℝ) →
      φ p = 0 ∧ fderiv ℝ φ p (1, 0) = 0 ∧ fderiv ℝ φ p (0, 1) = 0 ∧
        fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) = 0 ∧
        fderiv ℝ (fderiv ℝ φ) p (0, 1) (0, 1) = 0 ∧
        fderiv ℝ (fderiv ℝ φ) p (0, 1) (1, 0) = 0 := fun p hp ↦ by
    have hUo : IsOpen (Metric.closedBall (0 : ℝ × ℝ) r₀)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hpU : p ∈ (Metric.closedBall (0 : ℝ × ℝ) r₀)ᶜ := fun hm ↦ by
      rw [Metric.mem_closedBall] at hm; dsimp [R] at hp; linarith [le_max_left r₀ 0]
    have hφU : ∀ q ∈ (Metric.closedBall (0 : ℝ × ℝ) r₀)ᶜ, fderiv ℝ φ q = 0 := fun q hq ↦ by
      have h0 : φ =ᶠ[𝓝 q] 0 := Filter.eventually_of_mem (hUo.mem_nhds hq) fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hr₀ hts)
      rw [h0.fderiv_eq]; simp
    have hfd20 : fderiv ℝ (fderiv ℝ φ) p = 0 := by
      have h0 : fderiv ℝ φ =ᶠ[𝓝 p] 0 := Filter.eventually_of_mem (hUo.mem_nhds hpU) hφU
      rw [h0.fderiv_eq]; simp
    exact ⟨image_eq_zero_of_notMem_tsupport fun hts ↦ hpU (hr₀ hts),
      by simp [hφU p hpU], by simp [hφU p hpU], by simp [hfd20], by simp [hfd20], by simp [hfd20]⟩
  have hvan_ibp : ∀ p : ℝ × ℝ, R ≤ dist p 0 →
      φ p = 0 ∧ fderiv ℝ φ p (1, 0) = 0 ∧ fderiv ℝ φ p (0, 1) = 0 ∧
        fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) = 0 ∧
        fderiv ℝ (fderiv ℝ φ) p (0, 1) (0, 1) = 0 := fun p hp ↦
    ⟨(hvan_p p hp).1, (hvan_p p hp).2.1, (hvan_p p hp).2.2.1, (hvan_p p hp).2.2.2.1,
      (hvan_p p hp).2.2.2.2.1⟩
  have hvan : ∀ x τ, R ≤ |x| ∨ R ≤ |τ| →
      φ (x, τ) = 0 ∧ fderiv ℝ φ (x, τ) (1, 0) = 0 ∧ fderiv ℝ φ (x, τ) (0, 1) = 0 ∧
        fderiv ℝ (fderiv ℝ φ) (x, τ) (1, 0) (1, 0) = 0 ∧
        fderiv ℝ (fderiv ℝ φ) (x, τ) (0, 1) (0, 1) = 0 := fun x τ h ↦ by
    have hd : R ≤ dist (x, τ) (0 : ℝ × ℝ) := by
      simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
      exact h.elim (fun h1 ↦ le_trans h1 (le_max_left _ _))
        (fun h2 ↦ le_trans h2 (le_max_right _ _))
    exact hvan_ibp (x, τ) hd
  have hbd_of : ∀ f : ℝ × ℝ → ℝ, Continuous f → (∀ p, R ≤ dist p 0 → f p = 0) →
      ∃ M ≥ 0, ∀ p, |f p| ≤ M := fun f hcf hzf ↦ by
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn hcf.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun p ↦ ?_⟩
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · exact le_trans (by simpa [Real.norm_eq_abs] using hB p hp) (le_max_left _ _)
    · rw [Metric.mem_closedBall, not_le] at hp; rw [hzf p hp.le, abs_zero]; exact le_max_right _ _
  obtain ⟨M₂, _, hbd₂⟩ := hbd_of _ hc2 (fun p hp ↦ (hvan_p p hp).2.2.1)
  obtain ⟨M₁₁, _, hbd₁₁⟩ := hbd_of _ hc11 (fun p hp ↦ (hvan_p p hp).2.2.2.1)
  obtain ⟨M₂₂, _, hbd₂₂⟩ := hbd_of _ hc22 (fun p hp ↦ (hvan_p p hp).2.2.2.2.1)
  obtain ⟨M₂₁, _, hbd₂₁⟩ := hbd_of _ hc21 (fun p hp ↦ (hvan_p p hp).2.2.2.2.2)
  let Δφ : ℝ × ℝ → ℝ := fun p ↦
    fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ φ) p (0, 1) (0, 1)
  have hΔ_bd : ∀ p, |Δφ p| ≤ M₁₁ + M₂₂ := fun p ↦
    (abs_add_le _ _).trans (add_le_add (hbd₁₁ p) (hbd₂₂ p))
  simp_rw [show ∀ p : ℝ × ℝ, deriv (deriv (fun s ↦ φ (s, p.2))) p.1 +
      deriv (deriv (fun s ↦ φ (p.1, s))) p.2 = Δφ p from fun p ↦ by
    have hp := prod_contDiff_partials (hφ.contDiffAt (x := p)); rw [hp.2.2.1, hp.2.2.2.1]]
  let F : ℝ × ℝ → ℝ := fun p ↦ cauchyPoissonKernel p.1 p.2 * Δφ p
  have hF_meas : Measurable F :=
    (measurable_snd.div (measurable_const.mul ((measurable_fst.pow_const 2).add
      (measurable_snd.pow_const 2)))).mul (hc11.add hc22).measurable
  have hF_x_int : ∀ τ ≠ 0, Integrable (fun x ↦ F (x, τ)) := fun τ hτ ↦
    ((cauchyPoissonKernel_l1 hτ).1.const_mul (M₁₁ + M₂₂)).mono'
      (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (M₁₁ + M₂₂)]
        exact mul_le_mul_of_nonneg_left (hΔ_bd (x, τ)) (abs_nonneg _))
  have hF_abs_bd : ∀ τ ≠ 0, ∫ x : ℝ, ‖F (x, τ)‖ ≤ M₁₁ + M₂₂ := fun τ hτ ↦
    (integral_mono (hF_x_int τ hτ).norm ((cauchyPoissonKernel_l1 hτ).1.const_mul (M₁₁ + M₂₂))
      fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (M₁₁ + M₂₂)]
        exact mul_le_mul_of_nonneg_left (hΔ_bd (x, τ)) (abs_nonneg _)).trans_eq
      (by rw [integral_const_mul, (cauchyPoissonKernel_l1 hτ).2, mul_one])
  have hF_int : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hF_meas.aestronglyMeasurable).mpr
      ⟨Eventually.mono (ae_iff.mpr (by simp)) hF_x_int, ?_⟩
    have hsm : StronglyMeasurable (fun τ ↦ ∫ x : ℝ, ‖F (x, τ)‖) :=
      ((hF_meas.norm.stronglyMeasurable :
        StronglyMeasurable (Function.uncurry fun x τ ↦ ‖F (x, τ)‖))).integral_prod_left
    refine ((integrableOn_const (s := Icc (-R) R) (C := M₁₁ + M₂₂)
        (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).mono' hsm.aestronglyMeasurable ?_
    refine Eventually.mono (ae_iff.mpr (by simp)) fun τ (hτ : τ ≠ 0) ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hτR : τ ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hτR]; exact hF_abs_bd τ hτ
    · rw [Set.indicator_of_notMem hτR]
      have hz : (fun x : ℝ ↦ ‖F (x, τ)‖) = 0 := funext fun x ↦ by
        obtain ⟨_, _, _, h11, h22⟩ := hvan x τ (Or.inr
          (abs_ge_of_notMem_Ioc fun h ↦ hτR (Ioc_subset_Icc_self h)))
        simp [F, Δφ, h11, h22]
      rw [hz]; simp
  have hI_eq : ∫ p : ℝ × ℝ, F p = ∫ τ in (-R)..R, ∫ x : ℝ, F (x, τ) := by
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm F hF_int,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by
        have hz : (fun x : ℝ ↦ F (x, τ)) = 0 := funext fun x ↦ by
          obtain ⟨_, _, _, h11, h22⟩ := hvan x τ (Or.inr (abs_ge_of_notMem_Ioc hτ))
          simp [F, Δφ, h11, h22]
        simp [hz], ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hint_τ : Integrable (fun τ : ℝ ↦ ∫ x : ℝ, F (x, τ)) := hF_int.integral_prod_right
  let d1 := fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)
  let d2 := fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)
  let wt := fun s t : ℝ ↦ (s ^ 2 - t ^ 2) / (Real.pi * (s ^ 2 + t ^ 2) ^ 2)
  have h_eps_eq : ∀ ε ∈ Ioo (0 : ℝ) R, ∫ p : ℝ × ℝ, F p =
      (∫ τ in (-ε)..ε, ∫ x : ℝ, F (x, τ)) -
        (∫ x : ℝ, cauchyPoissonKernel x ε * d2 (x, -ε)) -
        (∫ x : ℝ, cauchyPoissonKernel x ε * d2 (x, ε)) +
        ∫ x in (-R)..R, wt x ε * (φ (x, ε) - φ (x, -ε)) := fun ε ⟨hε0, hεR⟩ ↦ by
    have hs_neg := laplacian_strip_ibp hφ hR (a := -R) (b := -ε) (by linarith)
      (fun τ hτ ↦ by linarith [hτ.2]) hvan_ibp
    have hs_pos := laplacian_strip_ibp hφ hR (a := ε) (b := R) hεR.le
      (fun τ hτ ↦ by linarith [hτ.1]) hvan_ibp
    dsimp only at hs_neg hs_pos
    have hR0 : ∀ s, R ≤ |s| →
        ∫ x in (-R)..R, (cauchyPoissonKernel x s * d2 (x, s) - wt x s * φ (x, s)) = 0 :=
      fun s hs ↦ by simp_rw [show ∀ x, cauchyPoissonKernel x s * d2 (x, s) - wt x s * φ (x, s) = 0
        from fun x ↦ by obtain ⟨h0p, _, h2p, _⟩ := hvan x s (Or.inr hs); simp [d2, h0p, h2p]]; simp
    have hsub_R : ∀ g : ℝ → ℝ, (∀ x, R ≤ |x| → g x = 0) → ∫ x in (-R)..R, g x = ∫ x : ℝ, g x :=
      fun g hzg ↦ by rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzg x (abs_ge_of_notMem_Ioc hx)]
    have h_ii_w : ∀ s ≠ 0, IntervalIntegrable (fun x ↦ cauchyPoissonKernel x s * d2 (x, s))
        volume (-R) R := fun s hs0 ↦ ((continuous_cpW s hs0).mul
      (hc2.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    have h_ii_wt : ∀ s ≠ 0, IntervalIntegrable (fun x ↦ wt x s * φ (x, s)) volume (-R) R :=
      fun s hs0 ↦ ((continuous_cpWt s hs0).mul (hφ.continuous.comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    have he1 : ∫ x in (-R)..R, cauchyPoissonKernel x (-ε) * d2 (x, -ε) =
        -(∫ x : ℝ, cauchyPoissonKernel x ε * d2 (x, -ε)) := by
      simp_rw [show ∀ x : ℝ, cauchyPoissonKernel x (-ε) = -cauchyPoissonKernel x ε from fun x ↦ by
        simp only [cauchyPoissonKernel_apply]; ring, neg_mul]
      rw [intervalIntegral.integral_neg, hsub_R _ (fun x hx ↦ by
        obtain ⟨_, _, h2p, _⟩ := hvan x (-ε) (Or.inl hx); simp [d2, h2p])]
    have he2 : ∫ x in (-R)..R, cauchyPoissonKernel x ε * d2 (x, ε) =
        ∫ x : ℝ, cauchyPoissonKernel x ε * d2 (x, ε) :=
      hsub_R _ (fun x hx ↦ by obtain ⟨_, _, h2p, _⟩ := hvan x ε (Or.inl hx); simp [d2, h2p])
    rw [intervalIntegral.integral_sub ((h_ii_w _ (neg_ne_zero.mpr hε0.ne')).sub
        (h_ii_wt _ (neg_ne_zero.mpr hε0.ne'))) ((h_ii_w _ (neg_ne_zero.mpr hR.ne')).sub
        (h_ii_wt _ (neg_ne_zero.mpr hR.ne'))),
      hR0 (-R) (by rw [abs_of_neg (neg_neg_of_pos hR), neg_neg]), sub_zero,
      intervalIntegral.integral_sub (h_ii_w _ (neg_ne_zero.mpr hε0.ne'))
        (h_ii_wt _ (neg_ne_zero.mpr hε0.ne')), he1] at hs_neg
    rw [intervalIntegral.integral_sub ((h_ii_w _ hR.ne').sub (h_ii_wt _ hR.ne'))
        ((h_ii_w _ hε0.ne').sub (h_ii_wt _ hε0.ne')), hR0 R (by rw [abs_of_pos hR]), zero_sub,
      intervalIntegral.integral_sub (h_ii_w _ hε0.ne') (h_ii_wt _ hε0.ne'), he2] at hs_pos
    have hwt_diff : ∫ x in (-R)..R, wt x ε * (φ (x, ε) - φ (x, -ε)) =
        (∫ x in (-R)..R, wt x ε * φ (x, ε)) - ∫ x in (-R)..R, wt x (-ε) * φ (x, -ε) := by
      simp_rw [show ∀ x, wt x ε * (φ (x, ε) - φ (x, -ε)) =
          wt x ε * φ (x, ε) - wt x (-ε) * φ (x, -ε) from fun x ↦ by simp only [wt, neg_sq]; ring]
      exact intervalIntegral.integral_sub (h_ii_wt _ hε0.ne') (h_ii_wt _ (neg_ne_zero.mpr hε0.ne'))
    rw [hI_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_τ.intervalIntegrable (a := -R) (b := ε)) (hint_τ.intervalIntegrable (a := ε) (b := R)),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hint_τ.intervalIntegrable (a := -R) (b := -ε))
      (hint_τ.intervalIntegrable (a := -ε) (b := ε)),
      hs_neg, hs_pos, hwt_diff]; ring
  have hmid : Tendsto (fun ε : ℝ ↦ ∫ τ in (-ε)..ε, ∫ x : ℝ, F (x, τ)) (𝓝[>] 0) (𝓝 0) := by
    have hbd : ∀ ε > 0, |∫ τ in (-ε)..ε, ∫ x : ℝ, F (x, τ)| ≤ 2 * (M₁₁ + M₂₂) * ε := fun ε hε ↦ by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := -ε) (b := ε)
        (by linarith) (f := fun τ ↦ ∫ x : ℝ, F (x, τ))
      have hle : (fun τ ↦ |∫ x : ℝ, F (x, τ)|) ≤ fun _ ↦ M₁₁ + M₂₂ := fun τ ↦ by
        by_cases hτ : τ = 0
        · subst hτ
          simp only [F, cauchyPoissonKernel_apply, zero_div, zero_mul, integral_zero, abs_zero]
          exact (abs_nonneg _).trans (hΔ_bd (0, 0))
        · exact abs_integral_le_integral_abs.trans
            (by simpa only [Real.norm_eq_abs] using hF_abs_bd τ hτ)
      have h2 := intervalIntegral.integral_mono (by linarith : -ε ≤ ε)
        (hint_τ.abs.intervalIntegrable (a := -ε) (b := ε)) intervalIntegrable_const hle
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2; linarith
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ?_ (eventually_mem_nhdsWithin.mono fun _ _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
        simpa [Real.norm_eq_abs] using hbd ε hε))
    have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := 2 * (M₁₁ + M₂₂))).mul ht0
  have hL1 : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, cauchyPoissonKernel x ε * d2 (x, -ε))
      (𝓝[>] 0) (𝓝 (d2 (0, 0))) := by
    simpa using tendsto_poissonKernel_integral_param (F := fun ε x ↦ d2 (x, -ε))
      (hc2.comp (continuous_snd.prodMk continuous_fst.neg)) ⟨M₂, fun ε x ↦ hbd₂ (x, -ε)⟩
  have hL2 : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, cauchyPoissonKernel x ε * d2 (x, ε))
      (𝓝[>] 0) (𝓝 (d2 (0, 0))) := by
    simpa using tendsto_poissonKernel_integral_param (F := fun ε x ↦ d2 (x, ε))
      (hc2.comp (continuous_snd.prodMk continuous_fst)) ⟨M₂, fun ε x ↦ hbd₂ (x, ε)⟩
  have hres : Tendsto (fun ε : ℝ ↦ ∫ x in (-R)..R, wt x ε * (φ (x, ε) - φ (x, -ε)))
      (𝓝[>] 0) (𝓝 0) := by
    have hbd_res : ∀ ε > 0, |∫ x in (-R)..R, wt x ε * (φ (x, ε) - φ (x, -ε))| ≤
        (2 * M₂₁ / Real.pi) * (ε * Real.log (R ^ 2 + ε ^ 2) - 2 * (ε * Real.log ε)) :=
      fun ε hε ↦ by
      have hden : ∀ x : ℝ, x ^ 2 + ε ^ 2 ≠ 0 := fun x ↦ by positivity
      have hpden : ∀ x : ℝ, Real.pi * (x ^ 2 + ε ^ 2) ≠ 0 := fun x ↦
        mul_ne_zero Real.pi_ne_zero (hden x)
      have h_iiA : IntervalIntegrable (fun x ↦ wt x ε * (φ (x, ε) - φ (x, -ε))) volume (-R) R :=
        ((continuous_cpWt ε hε.ne').mul ((hφ.continuous.comp (continuous_id.prodMk
          continuous_const)).sub (hφ.continuous.comp
          (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
      have h_iiB : IntervalIntegrable
          (fun x ↦ (x / (Real.pi * (x ^ 2 + ε ^ 2))) * (d1 (x, ε) - d1 (x, -ε))) volume (-R) R :=
        ((continuous_id.div (continuous_const.mul ((continuous_id.pow 2).add continuous_const))
          hpden).mul ((hc1.comp (continuous_id.prodMk continuous_const)).sub
          (hc1.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
      have h_ibp : ∫ x in (-R)..R, wt x ε * (φ (x, ε) - φ (x, -ε)) =
          ∫ x in (-R)..R, (x / (Real.pi * (x ^ 2 + ε ^ 2))) * (d1 (x, ε) - d1 (x, -ε)) := by
        have hd : ∀ x ∈ uIcc (-R) R, HasDerivAt
            (fun s ↦ (-s / (Real.pi * (s ^ 2 + ε ^ 2))) * (φ (s, ε) - φ (s, -ε)))
            (wt x ε * (φ (x, ε) - φ (x, -ε)) -
              (x / (Real.pi * (x ^ 2 + ε ^ 2))) * (d1 (x, ε) - d1 (x, -ε))) x := fun x _ ↦
          (((cauchyPoissonKernel_derivs (x := x) (tau := ε) (hden x)).2.2.2.2).mul
            ((hpd x ε).1.sub (hpd x (-ε)).1)).congr_deriv (by dsimp [wt, d1]; ring)
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h_iiA.sub h_iiB)
        obtain ⟨hRm1, _⟩ := hvan (-R) ε (Or.inl (by
          rw [abs_of_neg (neg_neg_of_pos hR), neg_neg]))
        obtain ⟨hRm2, _⟩ := hvan (-R) (-ε) (Or.inl (by
          rw [abs_of_neg (neg_neg_of_pos hR), neg_neg]))
        obtain ⟨hRp1, _⟩ := hvan R ε (Or.inl (by rw [abs_of_pos hR]))
        obtain ⟨hRp2, _⟩ := hvan R (-ε) (Or.inl (by rw [abs_of_pos hR]))
        simp only [hRm1, hRm2, hRp1, hRp2, sub_self, mul_zero] at hsub
        linarith [intervalIntegral.integral_sub h_iiA h_iiB]
      have hmvt : ∀ x : ℝ, |d1 (x, ε) - d1 (x, -ε)| ≤ 2 * M₂₁ * ε := fun x ↦ by
        have hm := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun s _ ↦ (hpd x s).2.2.2.2.differentiableAt)
          (fun s _ ↦ by rw [(hpd x s).2.2.2.2.deriv, Real.norm_eq_abs]; exact hbd₂₁ (x, s))
          convex_univ (mem_univ (-ε)) (mem_univ ε)
        simp only [Real.norm_eq_abs] at hm
        rw [show ε - (-ε) = 2 * ε by ring, abs_of_pos (mul_pos two_pos hε)] at hm; linarith
      have h_iiD : IntervalIntegrable
          (fun x ↦ (2 * M₂₁ * ε / Real.pi) * (|x| / (x ^ 2 + ε ^ 2))) volume (-R) R :=
        (continuous_const.mul (continuous_abs.div ((continuous_id.pow 2).add continuous_const)
          hden)).intervalIntegrable _ _
      rw [h_ibp]
      calc |∫ x in (-R)..R, (x / (Real.pi * (x ^ 2 + ε ^ 2))) * (d1 (x, ε) - d1 (x, -ε))|
          ≤ ∫ x in (-R)..R, |(x / (Real.pi * (x ^ 2 + ε ^ 2))) * (d1 (x, ε) - d1 (x, -ε))| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ x in (-R)..R, (2 * M₂₁ * ε / Real.pi) * (|x| / (x ^ 2 + ε ^ 2)) :=
              intervalIntegral.integral_mono (by linarith) h_iiB.abs h_iiD fun x ↦ by
                dsimp only; rw [abs_mul, abs_div, abs_of_pos (mul_pos Real.pi_pos (by positivity))]
                exact (mul_le_mul_of_nonneg_left (hmvt x) (by positivity)).trans_eq (by
                  field_simp [Real.pi_ne_zero, hden x])
        _ = (2 * M₂₁ * ε / Real.pi) * ∫ x in (-R)..R, |x| / (x ^ 2 + ε ^ 2) :=
              intervalIntegral.integral_const_mul _ _
        _ = (2 * M₂₁ / Real.pi) * (ε * Real.log (R ^ 2 + ε ^ 2) - 2 * (ε * Real.log ε)) := by
              rw [residual_x_log_bound hR hε]; ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ?_ (eventually_mem_nhdsWithin.mono fun _ _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
        simpa [Real.norm_eq_abs] using hbd_res ε hε))
    have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have ht1 : Tendsto (fun ε : ℝ ↦ ε * Real.log (R ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hlog : ContinuousAt (fun ε : ℝ ↦ Real.log (R ^ 2 + ε ^ 2)) 0 :=
        (continuousAt_const.add (continuousAt_id.pow 2)).log (by simp [hR.ne'])
      simpa using ht0.mul (hlog.tendsto.mono_left nhdsWithin_le_nhds)
    have ht2 : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero one_pos
    simpa using (tendsto_const_nhds (x := 2 * M₂₁ / Real.pi)).mul
      (ht1.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul ht2))
  have hconst := tendsto_const_nhds_iff.mp <| Tendsto.congr' (EventuallyEq.symm
    (eventually_nhdsWithin_iff.mpr (Eventually.mono (Iio_mem_nhds hR) fun ε hεR hε0 ↦
      h_eps_eq ε ⟨hε0, hεR⟩))) (((hmid.sub hL1).sub hL2).add hres)
  rw [(prod_contDiff_partials (hφ.contDiffAt (x := (0, 0)))).2.1]; linarith

/-- **Refuted source claim (`appx4:22-36`, `Eq:master`)**: the distributional Laplacian
$\nabla^2 w_0$
cannot equal any scalar multiple of the 2D Dirac mass $\delta(x)\delta(\tau)$ (including the
source's $-4 f(x, \tau)\delta(x)\delta(\tau)$): there exists a $C^2$ compactly supported test
function $\varphi$ with $\varphi(0, 0) = 0$ for which
$\int w_0 \nabla^2 \varphi \neq c\,\varphi(0, 0)$ for all $c \in \mathbb{R}$. -/
theorem erratum_appx4_master_ne_dirac :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ φ (0, 0) = 0 ∧
      ∀ c : ℝ,
        ∫ p : ℝ × ℝ, cauchyPoissonKernel p.1 p.2 *
          (deriv (deriv (fun s ↦ φ (s, p.2))) p.1 +
            deriv (deriv (fun s ↦ φ (p.1, s))) p.2) ≠ c * φ (0, 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.2 * b p.1 * b p.2
  have hcd : ContDiff ℝ 2 φ :=
    (contDiff_snd.mul ((b.contDiff (n := 2)).comp contDiff_fst)).mul
      ((b.contDiff (n := 2)).comp contDiff_snd)
  have hsupp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 2) fun p hp ↦ by
      simp only [φ, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
      have hb1 : p.1 ∈ Metric.ball (0 : ℝ) 2 := by rw [← b.support_eq]; exact hp.1.2
      have hb2 : p.2 ∈ Metric.ball (0 : ℝ) 2 := by rw [← b.support_eq]; exact hp.2
      rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le (Metric.mem_ball.mp hb1).le (Metric.mem_ball.mp hb2).le
  have hderiv : deriv (fun s ↦ φ (0, s)) 0 = 1 := by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    have hev : (fun s ↦ φ (0, s)) =ᶠ[𝓝 (0 : ℝ)] id :=
      Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun s hs ↦ by
        have hbs := b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hs).le)
        simp [φ, hb0, hbs]
    rw [hev.deriv_eq, deriv_id 0]
  refine ⟨φ, hcd, hsupp, by simp [φ], fun c ↦ ?_⟩
  rw [cauchyPoissonKernel_distributional_laplacian hcd hsupp, hderiv]; simp [φ]

/-! ### Wirtinger Coordinates and Inner Hankel Sign (`appx4:95, 100-111`) -/

/-- Wirtinger derivative $\partial_z f = \frac{1}{2}(\partial_\tau f - \mathrm{i}\partial_x f)$
for $z = \tau + \mathrm{i}x$ (`appx4:100`). -/
def wirtingerZ (f : ℝ × ℝ → ℂ) (x tau : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (fun s ↦ f (x, s)) tau - I * deriv (fun s ↦ f (s, tau)) x)

theorem wirtingerZ_def :
    wirtingerZ = fun (f : ℝ × ℝ → ℂ) (x tau : ℝ) ↦
      (1 / 2 : ℂ) * (deriv (fun s ↦ f (x, s)) tau - I * deriv (fun s ↦ f (s, tau)) x) := by rfl

@[simp]
theorem wirtingerZ_apply (f : ℝ × ℝ → ℂ) (x tau : ℝ) :
    wirtingerZ f x tau =
      (1 / 2 : ℂ) * (deriv (fun s ↦ f (x, s)) tau - I * deriv (fun s ↦ f (s, tau)) x) := by rfl

/-- Conjugate Wirtinger derivative $\partial_{\bar z} f = \frac{1}{2}(\partial_\tau f +
\mathrm{i}\partial_x f)$ for $\bar z = \tau - \mathrm{i}x$ (`appx4:100`). -/
def wirtingerZBar (f : ℝ × ℝ → ℂ) (x tau : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (fun s ↦ f (x, s)) tau + I * deriv (fun s ↦ f (s, tau)) x)

theorem wirtingerZBar_def :
    wirtingerZBar = fun (f : ℝ × ℝ → ℂ) (x tau : ℝ) ↦
      (1 / 2 : ℂ) * (deriv (fun s ↦ f (x, s)) tau + I * deriv (fun s ↦ f (s, tau)) x) := by rfl

@[simp]
theorem wirtingerZBar_apply (f : ℝ × ℝ → ℂ) (x tau : ℝ) :
    wirtingerZBar f x tau =
      (1 / 2 : ℂ) * (deriv (fun s ↦ f (x, s)) tau + I * deriv (fun s ↦ f (s, tau)) x) := by rfl

/-- Wirtinger Laplacian factorization (`appx4:100`): $4 \partial_z \partial_{\bar z} f =
\partial_\tau^2 f + \partial_x^2 f$ for any $C^2$ function $f : \mathbb{R}^2 \to \mathbb{C}$. -/
theorem four_mul_wirtingerZ_wirtingerZBar {f : ℝ × ℝ → ℂ} {x tau : ℝ}
    (hf : ContDiffAt ℝ 2 f (x, tau)) :
    4 * wirtingerZ (fun p ↦ wirtingerZBar f p.1 p.2) x tau =
      deriv (deriv (fun s ↦ f (x, s))) tau + deriv (deriv (fun s ↦ f (s, tau))) x := by
  obtain ⟨W, hW, hfW⟩ := hf.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.mp hW with ⟨V, hVW, hVo, hpV⟩
  have hcd (v : ℝ × ℝ) (g : ℝ × ℝ → ℂ) (hg : ∀ p ∈ V, g p = fderiv ℝ f p v) :
      ContDiffAt ℝ 1 g (x, tau) :=
    ((ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp (x, tau)
      (hf.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq
      (Eventually.mono (hVo.mem_nhds hpV) hg)
  have hτ := hcd (0, 1) (fun p ↦ deriv (fun u ↦ f (p.1, u)) p.2) fun p hp ↦
    (prod_contDiff_partials ((hfW.mono hVW p hp).contDiffAt (hVo.mem_nhds hp))).2.1
  have hx := hcd (1, 0) (fun p ↦ deriv (fun u ↦ f (u, p.2)) p.1) fun p hp ↦
    (prod_contDiff_partials ((hfW.mono hVW p hp).contDiffAt (hVo.mem_nhds hp))).1
  have hd_on {t : ℝ} {g : ℝ → ℝ × ℝ} (hg : ContDiffAt ℝ 1 g t) (hgt : g t = (x, tau)) :
      deriv (fun s ↦ (1 / 2 : ℂ) * (deriv (fun u ↦ f ((g s).1, u)) (g s).2 +
        I * deriv (fun u ↦ f (u, (g s).2)) (g s).1)) t =
      (1 / 2 : ℂ) * (deriv (fun s ↦ deriv (fun u ↦ f ((g s).1, u)) (g s).2) t +
        I * deriv (fun s ↦ deriv (fun u ↦ f (u, (g s).2)) (g s).1) t) := by
    have hτ' : ContDiffAt ℝ 1 (fun p ↦ deriv (fun u ↦ f (p.1, u)) p.2) (g t) := by rwa [hgt]
    have hx' : ContDiffAt ℝ 1 (fun p ↦ deriv (fun u ↦ f (u, p.2)) p.1) (g t) := by rwa [hgt]
    have hdτ : DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ f ((g s).1, u)) (g s).2) t :=
      (hτ'.comp t hg).differentiableAt (by simp)
    have hdx : DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ f (u, (g s).2)) (g s).1) t :=
      (hx'.comp t hg).differentiableAt (by simp)
    rw [show (fun s ↦ (1 / 2 : ℂ) * (deriv (fun u ↦ f ((g s).1, u)) (g s).2 +
        I * deriv (fun u ↦ f (u, (g s).2)) (g s).1)) =
        fun s ↦ (1 / 2 : ℂ) * ((fun y ↦ deriv (fun u ↦ f ((g y).1, u)) (g y).2) s +
          I * (fun y ↦ deriv (fun u ↦ f (u, (g y).2)) (g y).1) s) from rfl]
    exact ((hdτ.hasDerivAt.add (hdx.hasDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)).deriv
  simp only [wirtingerZ_apply, wirtingerZBar_apply]
  rw [hd_on (g := fun s ↦ (x, s)) (contDiffAt_const.prodMk contDiffAt_id) rfl,
    hd_on (g := fun s ↦ (s, tau)) (contDiffAt_id.prodMk contDiffAt_const) rfl,
    (prod_contDiff_partials hf).2.2.2.2]
  linear_combination -(deriv (deriv (fun u ↦ f (u, tau))) x) * Complex.I_sq

private lemma complex_norm_sq_ne_zero {x tau : ℝ} (hxt : x ^ 2 + tau ^ 2 ≠ 0) :
    (tau : ℂ) + I * (x : ℂ) ≠ 0 ∧ (tau : ℂ) - I * (x : ℂ) ≠ 0 :=
  mul_ne_zero_iff.mp <| by
    rw [show ((tau : ℂ) + I * (x : ℂ)) * ((tau : ℂ) - I * (x : ℂ)) =
      (tau : ℂ) ^ 2 - I ^ 2 * (x : ℂ) ^ 2 by ring, Complex.I_sq, neg_one_mul, sub_neg_eq_add]
    exact_mod_cast (show tau ^ 2 + x ^ 2 ≠ 0 from fun e ↦ hxt (by linarith))

/-- Away from $(0, 0)$, $\partial_z(1/\bar z) = 0$ and $\partial_{\bar z}(1/z) = 0$ (`appx4:104`).
-/
theorem wirtingerZ_inv_zbar_eq_zero {x tau : ℝ} (hxt : (x, tau) ≠ (0, 0)) :
    wirtingerZ (fun p ↦ ((p.2 : ℂ) - I * (p.1 : ℂ))⁻¹) x tau = 0 ∧
      wirtingerZBar (fun p ↦ ((p.2 : ℂ) + I * (p.1 : ℂ))⁻¹) x tau = 0 := by
  obtain ⟨hz2, hz1⟩ := complex_norm_sq_ne_zero (sum_sq_pos_of_ne_zero' hxt).ne'
  have h1τ : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) - I * (x : ℂ))⁻¹)
      (-1 / ((tau : ℂ) - I * (x : ℂ)) ^ 2) tau :=
    (((hasDerivAt_id (tau : ℂ)).sub_const (I * (x : ℂ))).inv hz1).comp_ofReal
  have h1x : HasDerivAt (fun s : ℝ ↦ ((tau : ℂ) - I * (s : ℂ))⁻¹)
      (I / ((tau : ℂ) - I * (x : ℂ)) ^ 2) x :=
    ((((hasDerivAt_id (x : ℂ)).const_mul I).const_sub (tau : ℂ)).inv
      hz1).comp_ofReal.congr_deriv (by simp)
  have h2τ : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) + I * (x : ℂ))⁻¹)
      (-1 / ((tau : ℂ) + I * (x : ℂ)) ^ 2) tau :=
    (((hasDerivAt_id (tau : ℂ)).add_const (I * (x : ℂ))).inv hz2).comp_ofReal
  have h2x : HasDerivAt (fun s : ℝ ↦ ((tau : ℂ) + I * (s : ℂ))⁻¹)
      (-I / ((tau : ℂ) + I * (x : ℂ)) ^ 2) x :=
    ((((hasDerivAt_id (x : ℂ)).const_mul I).const_add (tau : ℂ)).inv
      hz2).comp_ofReal.congr_deriv (by simp)
  exact ⟨by rw [wirtingerZ_apply, h1τ.deriv, h1x.deriv]; field_simp [hz1]; rw [Complex.I_sq]; ring,
    by rw [wirtingerZBar_apply, h2τ.deriv, h2x.deriv]; field_simp [hz2]; rw [Complex.I_sq]; ring⟩

/-- **Repaired massless Wirtinger form (`appx4:106`)**: for $(x, \tau) \neq (0, 0)$,
$G^{(\tau)}(x, \tau, 0) = \frac{1}{2\pi}(\frac{1}{z} + \frac{1}{\bar z})$. -/
theorem salpeterWick_zero_wirtinger {x tau : ℝ} (hxt : x ^ 2 + tau ^ 2 ≠ 0) :
    (salpeterWick 0 x tau : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        (1 / ((tau : ℂ) + I * (x : ℂ)) + 1 / ((tau : ℂ) - I * (x : ℂ))) := by
  obtain ⟨hz1, hz2⟩ := complex_norm_sq_ne_zero hxt
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : ((tau : ℂ) + I * (x : ℂ)) * ((tau : ℂ) - I * (x : ℂ)) =
      (tau : ℂ) ^ 2 + (x : ℂ) ^ 2 := by ring_nf; rw [Complex.I_sq]; ring
  rw [salpeterWick_apply, baeumerPropagatorClosed_zero]; push_cast
  rw [← hfac]; field_simp [hpi, hz1, hz2]; ring

/-- **Refuted source claim (`appx4:106`)**: the source missing-$1/2$ factor
$\frac{1}{\pi}(1/z + 1/\bar z)$ disagrees with $G^{(\tau)}(x, \tau, 0)$ (refuted at $x = 0,
\tau = 1$). -/
theorem erratum_appx4_wirtinger_zero_factor :
    (salpeterWick 0 0 1 : ℂ) ≠
      (1 / (Real.pi : ℂ)) *
        (1 / ((1 : ℂ) + I * (0 : ℂ)) + 1 / ((1 : ℂ) - I * (0 : ℂ))) := by
  rw [salpeterWick_zero_wirtinger (by norm_num)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  intro h; simp only [mul_zero, add_zero, sub_zero, div_one] at h
  field_simp [hpi] at h; norm_num at h

/-- Massive Wirtinger representation (`appx4:110`): $G^{(\tau)}(x, \tau, m)$ for $m \neq 0$ and
$(x, \tau) \neq (0, 0)$ in terms of $z = \tau + \mathrm{i}x$ and $\bar z = \tau - \mathrm{i}x$. -/
theorem salpeterWick_wirtinger_massive {m x tau : ℝ} (hm : m ≠ 0) :
    let z : ℂ := (tau : ℂ) + I * (x : ℂ)
    let zbar : ℂ := (tau : ℂ) - I * (x : ℂ)
    (salpeterWick m x tau : ℂ) =
      (m : ℂ) * ((z + zbar) / 2) * Complex.exp ((m : ℂ) * ((z + zbar) / 2)) /
        ((Real.pi : ℂ) * (Real.sqrt (z * zbar).re : ℂ)) *
        (Real.besselK 1 (m * Real.sqrt (z * zbar).re) : ℂ) := by
  intro z zbar
  have hzre : (z * zbar).re = x ^ 2 + tau ^ 2 := by
    simp only [z, zbar, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.sub_im]; ring
  rw [hzre, show (z + zbar) / 2 = (tau : ℂ) by simp only [z, zbar]; ring,
    salpeterWick_apply, baeumerPropagatorClosed_of_ne_zero hm]; push_cast; simp

/-- Inner-light-cone propagator (`appx4:95`, repaired): for $m > 0$ and $x^2 < t^2$,
$G(x, t) = -\frac{mt e^{\mathrm{i}mt}}{2\sqrt{t^2 - x^2}} H_1^{(2)}(m\sqrt{t^2 - x^2})$. -/
theorem salpeterPropagator_inner_eq_hankelH2 {m x t : ℝ} (hm : 0 < m) (hxt : x ^ 2 < t ^ 2) :
    salpeterPropagator m x t =
      -((m : ℂ) * (t : ℂ) * Complex.exp (I * (m : ℂ) * (t : ℂ))) /
        (2 * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ)) *
        Complex.hankelH2 1 ((m * Real.sqrt (t ^ 2 - x ^ 2) : ℝ) : ℂ) := by
  rw [salpeterPropagator_inner hm.ne' hxt,
    hankelH1_one_neg_ofReal (mul_pos hm (Real.sqrt_pos.mpr (sub_pos.mpr hxt)))]

/-- **Refuted source claim (`appx4:95`, `Eq:MainApp_1`)**: inside the light cone ($x^2 < t^2$),
`salpeterPropagator` uses $H_1^{(1)}(-m\sqrt{t^2 - x^2}) = H_1^{(2)}(m\sqrt{t^2 - x^2})$ and
disagrees with the source's $+m\sqrt{t^2 - x^2}$ argument in $H_1^{(1)}$ (explicitly refuted at
$m = 1, x = 0$ for a $t > 0$ in $(j_{0,1}, j_{0,2})$ where $J_1(t) = 0$ and $Y_1(t) \neq 0$). -/
theorem erratum_appx4_inner_hankel_sign :
    ∃ t : ℝ, 0 < t ∧ (0 : ℝ) ^ 2 < t ^ 2 ∧
      salpeterPropagator 1 0 t ≠
        -((1 : ℂ) * (t : ℂ) * Complex.exp (I * (1 : ℂ) * (t : ℂ))) /
          (2 * (Real.sqrt (t ^ 2 - 0 ^ 2) : ℂ)) *
          Complex.hankelH1 1 ((1 * Real.sqrt (t ^ 2 - 0 ^ 2) : ℝ) : ℂ) := by
  obtain ⟨t, htmem, hdt⟩ := exists_deriv_eq_zero
    (Real.strictMono_besselJZero (show (1 : ℕ) < 2 by norm_num))
    (Real.continuous_besselJ_natCast 0).continuousOn <| by
    simpa using (Real.besselJ_besselJZero (k := 1) (by norm_num)).trans
      (Real.besselJ_besselJZero (k := 2) (by norm_num)).symm
  have htpos : 0 < t := (Real.besselJZero_pos (by norm_num)).trans htmem.1
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
  have hJ1C : Complex.besselJ 1 (t : ℂ) = 0 := by
    have h1 : Real.besselJ 1 t = 0 := by
      simp only [Nat.cast_zero] at hdt; rw [(Real.hasDerivAt_besselJ_zero t).deriv] at hdt; linarith
    simpa [h1] using (Real.ofReal_besselJ_natCast 1 t).symm
  have hwr := Complex.besselJ_mul_besselY_sub 0 (Complex.ofReal_mem_slitPlane.mpr htpos)
  rw [zero_add, hJ1C, zero_mul, sub_zero] at hwr
  have hsq : (0 : ℝ) ^ 2 < t ^ 2 := by simpa using sq_pos_of_pos htpos
  refine ⟨t, htpos, hsq, fun heq ↦ ?_⟩
  rw [salpeterPropagator_inner_eq_hankelH2 one_pos hsq] at heq
  have hpre : -((1 : ℂ) * (t : ℂ) * Complex.exp (I * (1 : ℂ) * (t : ℂ))) /
      (2 * (Real.sqrt (t ^ 2 - 0 ^ 2) : ℂ)) ≠ 0 := by
    simp [htC, Complex.exp_ne_zero, Real.sqrt_sq htpos.le]
  have hH : Complex.hankelH2 1 (t : ℂ) = Complex.hankelH1 1 (t : ℂ) := by
    simpa [Real.sqrt_sq htpos.le] using mul_left_cancel₀ hpre heq
  rw [Complex.hankelH2_eq _ htC, Complex.hankelH1_eq _ htC] at hH
  have hY1 : Complex.besselY 1 (t : ℂ) = 0 :=
    (mul_eq_zero.mp (by linear_combination -hH : 2 * I * Complex.besselY 1 (t : ℂ) = 0)
      ).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  rw [hY1, mul_zero] at hwr
  exact div_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) htC) hwr.symm

end Papers.arxiv_2407_00096

end
