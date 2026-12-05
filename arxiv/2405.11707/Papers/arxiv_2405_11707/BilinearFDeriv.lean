module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-kun Shao, Nan-jing Huang, Donal
   O'Regan, "Blowup time and blowup rate for a pseudo-parabolic equation with singular
   potential", arXiv:2405.11707, https://arxiv.org/abs/2405.11707. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_11707.WeakSolution

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Quadratic Energy Differentiation along Bochner Primitives in $H_0^1(\Omega)$

This module establishes the second-order Taylor chain rule along Bochner primitives in normed
spaces and applies it to the Dirichlet gradient functional
$\varphi \mapsto \frac{1}{2}\|\nabla\varphi\|_2^2$ and the singular-weight functional
$\varphi \mapsto \frac{1}{2}\int_\Omega \|x\|^{-s}\varphi^2\,dx$ on $H_0^1(\Omega)$.

## Main declarations

* `Papers.«arxiv-2405.11707».integral_taylor2_comp_primitive`: chain rule along a Bochner
  primitive for any functional admitting a directional derivative linear in the direction and a
  local quadratic Taylor remainder bound.
* `Papers.«arxiv-2405.11707».intervalIntegrable_taylor2_comp_primitive`: interval integrability
  of $DF(u(\tau), v(\tau))$ under the same hypotheses.
* `Papers.«arxiv-2405.11707».integral_gradPairing_primitive`: identity
  $\int_0^t (\nabla u(\tau), \nabla u_t(\tau))\,d\tau = \frac{1}{2}\|\nabla u(t)\|_2^2 -
  \frac{1}{2}\|\nabla u_0\|_2^2$.
* `Papers.«arxiv-2405.11707».integral_weightedL2Pairing_primitive`: identity
  $\int_0^t \int_\Omega \|x\|^{-s} u(\tau) u_t(\tau)\,dx\,d\tau =
  \frac{1}{2}\int_\Omega \|x\|^{-s} u(t)^2\,dx - \frac{1}{2}\int_\Omega \|x\|^{-s} u_0^2\,dx$.
* `Papers.«arxiv-2405.11707».continuous_halfEnergyNorm`: continuity of $\mathcal{H}$ on
  $H_0^1(\Omega)$.

## Source correspondence

* `main.tex`: Section 2, Lemma 2.1 (`\label{le1}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section TaylorChainRule

private lemma taylor2_comp_step_and_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u₀ : E} {u v : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hvt : IntervalIntegrable v volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, v σ)
    {F : E → ℝ} {DF : E → E → ℝ}
    (hDF_add : ∀ x y₁ y₂ : E, DF x (y₁ + y₂) = DF x y₁ + DF x y₂)
    (hDF_smul : ∀ (x : E) (c : ℝ) (y : E), DF x (c • y) = c * DF x y)
    (hDF_bound : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y : E,
      |DF x y| ≤ M * ‖y‖)
    (hF_rem : ∀ R : ℝ≥0, ∃ K : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ h : E,
      ‖h‖ < 1 → |F (x + h) - F x - DF x h| ≤ K * ‖h‖ ^ 2) :
    AbsolutelyContinuousOnInterval (F ∘ u) 0 t ∧
      (∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → deriv (F ∘ u) τ = DF (u τ) (v τ)) := by
  have hu_ac : AbsolutelyContinuousOnInterval u 0 t :=
    absolutelyContinuousOnInterval_primitive ht hvt hu_prim
  have hcomp_img : IsCompact (u '' uIcc 0 t) :=
    isCompact_uIcc.image_of_continuousOn hu_ac.continuousOn
  obtain ⟨R₀, hR₀⟩ := hcomp_img.isBounded.subset_closedBall (0 : E)
  let R : ℝ≥0 := ⟨max R₀ 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hsubR : u '' uIcc 0 t ⊆ Metric.closedBall (0 : E) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M, hM⟩ := hDF_bound R
  obtain ⟨K, hK⟩ := hF_rem R
  have hstep : ∀ x y : E, x ∈ Metric.closedBall (0 : E) R → y ∈ Metric.closedBall (0 : E) R →
      ‖x - y‖ < 1 → |F x - F y| ≤ ((M : ℝ) + K) * ‖x - y‖ := by
    intro x y _ hy hxy1
    have h1 := hK y hy (x - y) hxy1
    have h2 := hM y hy (x - y)
    rw [add_sub_cancel] at h1
    have hsq : ‖x - y‖ ^ 2 ≤ 1 * ‖x - y‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hxy1.le (norm_nonneg _)
    calc |F x - F y|
        = |(F x - F y - DF y (x - y)) + DF y (x - y)| := by ring_nf
      _ ≤ |F x - F y - DF y (x - y)| + |DF y (x - y)| := abs_add_le _ _
      _ ≤ (K : ℝ) * ‖x - y‖ ^ 2 + (M : ℝ) * ‖x - y‖ := add_le_add h1 h2
      _ ≤ (K : ℝ) * (1 * ‖x - y‖) + (M : ℝ) * ‖x - y‖ := by gcongr
      _ = ((M : ℝ) + K) * ‖x - y‖ := by ring
  have hlip : LipschitzOnWith (M + K) F (Metric.closedBall (0 : E) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_add]
    let N : ℕ := ⌈‖x - y‖⌉₊ + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_gt : ‖x - y‖ < (N : ℝ) := by
      have h1 : ‖x - y‖ ≤ (⌈‖x - y‖⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈‖x - y‖⌉₊ : ℝ)) < (N : ℝ) := by dsimp [N]; push_cast; linarith
      exact lt_of_le_of_lt h1 h2
    let z : ℕ → E := fun k ↦ y + ((k : ℝ) / (N : ℝ)) • (x - y)
    have hz_mem : ∀ k ≤ N, z k ∈ Metric.closedBall (0 : E) R := by
      intro k hk
      have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
      have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).2 (Nat.cast_le.2 hk)
      have heq : z k = (1 - (k : ℝ) / (N : ℝ)) • y + ((k : ℝ) / (N : ℝ)) • x := by
        dsimp [z]; module
      rw [heq]
      exact (convex_closedBall (0 : E) R) hy hx (by linarith) hk0 (by ring)
    have hz_step : ∀ k < N, ‖z (k + 1) - z k‖ < 1 := by
      intro k _
      have hdiff : z (k + 1) - z k = ((1 : ℝ) / (N : ℝ)) • (x - y) := by
        dsimp [z]; push_cast; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
      exact (div_lt_one hN_pos).2 hN_gt
    have hz_norm : ∀ k < N, ‖z (k + 1) - z k‖ = ‖x - y‖ / (N : ℝ) := by
      intro k _
      have hdiff : z (k + 1) - z k = ((1 : ℝ) / (N : ℝ)) • (x - y) := by
        dsimp [z]; push_cast; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    have htele : F x - F y = ∑ k ∈ Finset.range N, (F (z (k + 1)) - F (z k)) := by
      rw [Finset.sum_range_sub (fun k ↦ F (z k)) N]
      have hz0 : z 0 = y := by dsimp [z]; simp
      have hzN : z N = x := by dsimp [z]; rw [div_self hN_pos.ne', one_smul, add_sub_cancel]
      rw [hz0, hzN]
    calc |F x - F y|
        = |∑ k ∈ Finset.range N, (F (z (k + 1)) - F (z k))| := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range N, |F (z (k + 1)) - F (z k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, ((M : ℝ) + K) * (‖x - y‖ / (N : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [← hz_norm k hk]
          exact hstep (z (k + 1)) (z k) (hz_mem (k + 1) hk) (hz_mem k hk.le) (hz_step k hk)
      _ = (N : ℝ) * (((M : ℝ) + K) * (‖x - y‖ / (N : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((M : ℝ) + K) * ‖x - y‖ := by field_simp [hN_pos.ne']
  have hcomp_ac : AbsolutelyContinuousOnInterval (F ∘ u) 0 t :=
    hlip.comp_absolutelyContinuousOnInterval
      (fun τ hτ ↦ hsubR (mem_image_of_mem u hτ)) hu_ac
  refine ⟨hcomp_ac, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hioo_ae : Ioo 0 t =ᵐ[volume] uIoc 0 t := by rw [uIoc_of_le ht]; exact Ioo_ae_eq_Ioc
    have hae_mem : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → τ ∈ Ioo 0 t := by
      filter_upwards [hioo_ae] with τ hτ hmem; exact hτ.mpr hmem
    filter_upwards [hvt.ae_hasDerivAt_integral, hae_mem] with τ hprim hmem_ioo hmem
    obtain ⟨hτ0, hτt⟩ := hmem_ioo hmem
    have hτ_uIcc : τ ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact ⟨hτ0.le, hτt.le⟩
    have hprim' : HasDerivAt (fun s ↦ u₀ + ∫ σ in (0 : ℝ)..s, v σ) (v τ) τ := by
      simpa using (hprim hτ_uIcc 0 left_mem_uIcc).const_add u₀
    have hev : u =ᶠ[𝓝 τ] fun s ↦ u₀ + ∫ σ in (0 : ℝ)..s, v σ := by
      filter_upwards [Icc_mem_nhds hτ0 hτt] with s hs; exact hu_prim s hs
    have hu_deriv : HasDerivAt u (v τ) τ := hprim'.congr_of_eventuallyEq hev
    have huτ_R : u τ ∈ Metric.closedBall (0 : E) R := hsubR (mem_image_of_mem u hτ_uIcc)
    have hcomp_deriv : HasDerivAt (F ∘ u) (DF (u τ) (v τ)) τ := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hsl : Tendsto (fun δ : ℝ ↦ δ⁻¹ • (u (τ + δ) - u τ)) (𝓝[≠] 0) (𝓝 (v τ)) :=
        hu_deriv.tendsto_slope_zero
      have hsl_sub : Tendsto (fun δ : ℝ ↦ ‖δ⁻¹ • (u (τ + δ) - u τ) - v τ‖)
          (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun δ : ℝ ↦ ‖δ⁻¹ • (u (τ + δ) - u τ) - v τ‖)
            (𝓝[≠] 0) (𝓝 ‖v τ - v τ‖) :=
          tendsto_norm.comp (hsl.sub tendsto_const_nhds)
        simpa [sub_self, norm_zero] using h1
      have hsl_norm : Tendsto (fun δ : ℝ ↦ ‖δ⁻¹ • (u (τ + δ) - u τ)‖)
          (𝓝[≠] 0) (𝓝 ‖v τ‖) :=
        tendsto_norm.comp hsl
      have habs_nhds : Tendsto (fun δ : ℝ ↦ |δ|) (𝓝[≠] 0) (𝓝 0) := by
        have h0 : Tendsto (fun δ : ℝ ↦ |δ|) (𝓝 0) (𝓝 0) := by
          simpa using continuous_abs.tendsto (0 : ℝ)
        exact h0.mono_left nhdsWithin_le_nhds
      have hrem_lim : Tendsto
          (fun δ : ℝ ↦ (K : ℝ) * |δ| * ‖δ⁻¹ • (u (τ + δ) - u τ)‖ ^ 2)
          (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun δ : ℝ ↦ (K : ℝ) * |δ|) (𝓝[≠] 0) (𝓝 0) := by
          simpa using habs_nhds.const_mul (K : ℝ)
        simpa using h1.mul (hsl_norm.pow 2)
      have hsmall : ∀ᶠ δ : ℝ in 𝓝[≠] 0, ‖u (τ + δ) - u τ‖ < 1 := by
        have hlim0 : Tendsto (fun δ : ℝ ↦ ‖u (τ + δ) - u τ‖) (𝓝[≠] 0) (𝓝 0) := by
          have h1 : Tendsto (fun δ : ℝ ↦ |δ| * ‖δ⁻¹ • (u (τ + δ) - u τ)‖) (𝓝[≠] 0) (𝓝 0) := by
            simpa using habs_nhds.mul hsl_norm
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0)
          rw [norm_smul, Real.norm_eq_abs, abs_inv]; field_simp [abs_ne_zero.2 hδ]
        exact hlim0.eventually (gt_mem_nhds zero_lt_one)
      have hM_lim : Tendsto (fun δ : ℝ ↦ (M : ℝ) * ‖δ⁻¹ • (u (τ + δ) - u τ) - v τ‖)
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using hsl_sub.const_mul (M : ℝ)
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [self_mem_nhdsWithin, hsmall,
        hM_lim.eventually (gt_mem_nhds (half_pos hε)),
        hrem_lim.eventually (gt_mem_nhds (half_pos hε))] with δ (hδ : δ ≠ 0) hsm h1 h2
      rw [dist_eq_norm, Function.comp_apply, Function.comp_apply, smul_eq_mul, Real.norm_eq_abs]
      have hDF_sub : DF (u τ) (δ⁻¹ • (u (τ + δ) - u τ) - v τ) =
          DF (u τ) (δ⁻¹ • (u (τ + δ) - u τ)) - DF (u τ) (v τ) := by
        have h := hDF_add (u τ) (δ⁻¹ • (u (τ + δ) - u τ) - v τ) (v τ)
        rw [sub_add_cancel] at h; linarith
      have hdecomp : δ⁻¹ * (F (u (τ + δ)) - F (u τ)) - DF (u τ) (v τ) =
          DF (u τ) (δ⁻¹ • (u (τ + δ) - u τ) - v τ) +
            δ⁻¹ * (F (u τ + (u (τ + δ) - u τ)) - F (u τ) - DF (u τ) (u (τ + δ) - u τ)) := by
        rw [add_sub_cancel, hDF_sub, hDF_smul]; ring
      rw [hdecomp]
      have hterm1 : |DF (u τ) (δ⁻¹ • (u (τ + δ) - u τ) - v τ)| < ε / 2 :=
        (hM (u τ) huτ_R _).trans_lt h1
      have hterm2 : |δ⁻¹ * (F (u τ + (u (τ + δ) - u τ)) - F (u τ) -
          DF (u τ) (u (τ + δ) - u τ))| < ε / 2 := by
        rw [abs_mul, abs_inv]
        have hrem_b := hK (u τ) huτ_R (u (τ + δ) - u τ) hsm
        have hnorm_eq : ‖u (τ + δ) - u τ‖ = |δ| * ‖δ⁻¹ • (u (τ + δ) - u τ)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]; field_simp [abs_ne_zero.2 hδ]
        calc |δ|⁻¹ * |F (u τ + (u (τ + δ) - u τ)) - F (u τ) - DF (u τ) (u (τ + δ) - u τ)|
            ≤ |δ|⁻¹ * ((K : ℝ) * ‖u (τ + δ) - u τ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hrem_b (by positivity)
          _ = (K : ℝ) * |δ| * ‖δ⁻¹ • (u (τ + δ) - u τ)‖ ^ 2 := by
              rw [hnorm_eq]; field_simp [abs_ne_zero.2 hδ]
          _ < ε / 2 := h2
      calc |DF (u τ) (δ⁻¹ • (u (τ + δ) - u τ) - v τ) +
            δ⁻¹ * (F (u τ + (u (τ + δ) - u τ)) - F (u τ) - DF (u τ) (u (τ + δ) - u τ))|
          ≤ |DF (u τ) (δ⁻¹ • (u (τ + δ) - u τ) - v τ)| +
            |δ⁻¹ * (F (u τ + (u (τ + δ) - u τ)) - F (u τ) -
              DF (u τ) (u (τ + δ) - u τ))| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
        _ = ε := add_halves ε
    exact hcomp_deriv.deriv

/-- Chain rule along a Bochner primitive in a Banach space for a functional $F : E \to \mathbb{R}$
whose directional derivative $DF : E \to E \to \mathbb{R}$ is linear in the direction, locally
bounded, and admits a local quadratic Taylor remainder bound:
$$\int_0^t DF(u(\tau), v(\tau))\,d\tau = F(u(t)) - F(u_0).$$ -/
theorem integral_taylor2_comp_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u₀ : E} {u v : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hvt : IntervalIntegrable v volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, v σ)
    {F : E → ℝ} {DF : E → E → ℝ}
    (hDF_add : ∀ x y₁ y₂ : E, DF x (y₁ + y₂) = DF x y₁ + DF x y₂)
    (hDF_smul : ∀ (x : E) (c : ℝ) (y : E), DF x (c • y) = c * DF x y)
    (hDF_bound : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y : E,
      |DF x y| ≤ M * ‖y‖)
    (hF_rem : ∀ R : ℝ≥0, ∃ K : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ h : E,
      ‖h‖ < 1 → |F (x + h) - F x - DF x h| ≤ K * ‖h‖ ^ 2) :
    ∫ τ in (0 : ℝ)..t, DF (u τ) (v τ) = F (u t) - F u₀ := by
  obtain ⟨hcomp_ac, hae⟩ := taylor2_comp_step_and_ae ht hvt hu_prim
    hDF_add hDF_smul hDF_bound hF_rem
  have hu0 : u 0 = u₀ := by simpa using hu_prim 0 ⟨le_rfl, ht⟩
  have hae' : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → DF (u τ) (v τ) = deriv (F ∘ u) τ := by
    filter_upwards [hae] with τ hτ hmem; exact (hτ hmem).symm
  rw [intervalIntegral.integral_congr_ae hae', hcomp_ac.integral_deriv_eq_sub,
    Function.comp_apply, Function.comp_apply, hu0]

/-- Interval integrability of $DF(u(\tau), v(\tau))$ along a Bochner primitive under the
hypotheses of `integral_taylor2_comp_primitive`. -/
theorem intervalIntegrable_taylor2_comp_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u₀ : E} {u v : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hvt : IntervalIntegrable v volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, v σ)
    {F : E → ℝ} {DF : E → E → ℝ}
    (hDF_add : ∀ x y₁ y₂ : E, DF x (y₁ + y₂) = DF x y₁ + DF x y₂)
    (hDF_smul : ∀ (x : E) (c : ℝ) (y : E), DF x (c • y) = c * DF x y)
    (hDF_bound : ∀ R : ℝ≥0, ∃ M : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y : E,
      |DF x y| ≤ M * ‖y‖)
    (hF_rem : ∀ R : ℝ≥0, ∃ K : ℝ≥0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ h : E,
      ‖h‖ < 1 → |F (x + h) - F x - DF x h| ≤ K * ‖h‖ ^ 2) :
    IntervalIntegrable (fun τ ↦ DF (u τ) (v τ)) volume 0 t := by
  obtain ⟨hcomp_ac, hae⟩ := taylor2_comp_step_and_ae ht hvt hu_prim
    hDF_add hDF_smul hDF_bound hF_rem
  exact hcomp_ac.intervalIntegrable_deriv.congr_ae
    (ae_restrict_iff' measurableSet_uIoc |>.2 hae)

end TaylorChainRule

section BilinearApplications

variable {n : ℕ} {Ω : Opens (Space n)}

private lemma gradNorm_le_norm (φ : H10 Ω) : gradNorm φ ≤ ‖φ‖ :=
  TauCeti.W1p.norm_gradient_le (φ : TauCeti.W1p volume Ω 2)

private lemma value_add (φ ψ : H10 Ω) :
    TauCeti.W1p.value ((φ + ψ : H10 Ω) : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) +
        TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) := by
  simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_add, map_add]

private lemma value_smul (c : ℝ) (φ : H10 Ω) :
    TauCeti.W1p.value ((c • φ : H10 Ω) : TauCeti.W1p volume Ω 2) =
      c • TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) := by
  simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_smul, map_smul]

private lemma gradient_add (φ ψ : H10 Ω) :
    TauCeti.W1p.gradient ((φ + ψ : H10 Ω) : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2) +
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) := by
  simp only [← TauCeti.W1p.gradientL_apply, Submodule.coe_add, map_add]

private lemma gradient_smul (c : ℝ) (φ : H10 Ω) :
    TauCeti.W1p.gradient ((c • φ : H10 Ω) : TauCeti.W1p volume Ω 2) =
      c • TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2) := by
  simp only [← TauCeti.W1p.gradientL_apply, Submodule.coe_smul, map_smul]

private lemma gradNorm_sq_le_norm_sq (h : H10 Ω) : gradNorm h ^ 2 ≤ ‖h‖ ^ 2 :=
  pow_le_pow_left₀ (gradNorm_nonneg h) (gradNorm_le_norm h) 2

private lemma gradPairing_add_right (φ ψ₁ ψ₂ : H10 Ω) :
    gradPairing φ (ψ₁ + ψ₂) = gradPairing φ ψ₁ + gradPairing φ ψ₂ := by
  simp only [gradPairing, gradient_add, inner_add_right]

private lemma gradPairing_smul_right (φ : H10 Ω) (c : ℝ) (ψ : H10 Ω) :
    gradPairing φ (c • ψ) = c * gradPairing φ ψ := by
  simp only [gradPairing, gradient_smul, inner_smul_right]

private lemma gradPairing_quad_diff (x h : H10 Ω) :
    (1 / 2 : ℝ) * gradNorm (x + h) ^ 2 - (1 / 2 : ℝ) * gradNorm x ^ 2 -
      gradPairing x h = (1 / 2 : ℝ) * gradNorm h ^ 2 := by
  let gx := TauCeti.W1p.gradient (x : TauCeti.W1p volume Ω 2)
  let gh := TauCeti.W1p.gradient (h : TauCeti.W1p volume Ω 2)
  have hgx_norm : gradNorm x ^ 2 = ⟪gx, gx⟫_ℝ := (real_inner_self_eq_norm_sq gx).symm
  have hgh_norm : gradNorm h ^ 2 = ⟪gh, gh⟫_ℝ := (real_inner_self_eq_norm_sq gh).symm
  have hgxh_norm : gradNorm (x + h) ^ 2 = ⟪gx + gh, gx + gh⟫_ℝ := by
    change ‖TauCeti.W1p.gradient ((x + h : H10 Ω) : TauCeti.W1p volume Ω 2)‖ ^ 2 = _
    rw [gradient_add]
    exact (real_inner_self_eq_norm_sq (gx + gh)).symm
  have hpair : gradPairing x h = ⟪gx, gh⟫_ℝ := rfl
  have hexp : ⟪gx + gh, gx + gh⟫_ℝ = ⟪gx, gx⟫_ℝ + 2 * ⟪gx, gh⟫_ℝ + ⟪gh, gh⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm gh gx]
    ring
  linarith

private lemma abs_gradPairing_le (φ ψ : H10 Ω) : |gradPairing φ ψ| ≤ ‖φ‖ * ‖ψ‖ := by
  let g := TauCeti.W1p.gradient (φ : TauCeti.W1p volume Ω 2)
  let h := TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2)
  have h1 : 0 ≤ ‖‖h‖ • g - ‖g‖ • h‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖‖h‖ • g + ‖g‖ • h‖ ^ 2 := sq_nonneg _
  have hexp1 : ‖‖h‖ • g - ‖g‖ • h‖ ^ 2 =
      2 * ‖g‖ * ‖h‖ * (‖g‖ * ‖h‖ - ⟪g, h⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sub_eq_add_neg, ← neg_one_smul ℝ (‖g‖ • h), smul_smul,
      inner_add_right, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm h g]
    ring
  have hexp2 : ‖‖h‖ • g + ‖g‖ • h‖ ^ 2 =
      2 * ‖g‖ * ‖h‖ * (‖g‖ * ‖h‖ + ⟪g, h⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq,
      inner_add_right, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm h g]
    ring
  rw [hexp1] at h1
  rw [hexp2] at h2
  have hab : |⟪g, h⟫_ℝ| ≤ ‖g‖ * ‖h‖ := by
    rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
    · have hg_eq : g = 0 := norm_eq_zero.1 hg0.symm
      simp [hg_eq]
    · rcases eq_or_lt_of_le (norm_nonneg h) with hh0 | hh_pos
      · have hh_eq : h = 0 := norm_eq_zero.1 hh0.symm
        simp [hh_eq]
      · have h2gh : 0 < 2 * ‖g‖ * ‖h‖ := by positivity
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  change |⟪g, h⟫_ℝ| ≤ ‖φ‖ * ‖ψ‖
  exact hab.trans (mul_le_mul (gradNorm_le_norm φ) (gradNorm_le_norm ψ)
    (norm_nonneg h) (norm_nonneg φ))

/-- Primitive integration of the Dirichlet gradient pairing:
$$\int_0^t (\nabla u(\tau), \nabla u_t(\tau))\,d\tau =
\frac{1}{2}\|\nabla u(t)\|_2^2 - \frac{1}{2}\|\nabla u_0\|_2^2.$$ -/
theorem integral_gradPairing_primitive
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω} {t : ℝ} (ht : 0 ≤ t)
    (hut : IntervalIntegrable u_t volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, u_t σ) :
    ∫ τ in (0 : ℝ)..t, gradPairing (u τ) (u_t τ) =
      (1 / 2 : ℝ) * gradNorm (u t) ^ 2 - (1 / 2 : ℝ) * gradNorm u₀ ^ 2 := by
  refine integral_taylor2_comp_primitive (F := fun ψ : H10 Ω ↦ (1 / 2 : ℝ) * gradNorm ψ ^ 2)
    ht hut hu_prim gradPairing_add_right gradPairing_smul_right
    (fun R ↦ ⟨R, fun x hx y ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact (abs_gradPairing_le x y).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg y))⟩)
    (fun _ ↦ ⟨⟨1 / 2, by norm_num⟩, fun x _ h _ ↦ by
      rw [gradPairing_quad_diff, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (gradNorm_sq_le_norm_sq h) (by norm_num)⟩)

/-- Interval integrability of $(\nabla u(\tau), \nabla u_t(\tau))$ on $[0, t]$. -/
theorem intervalIntegrable_gradPairing_primitive
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω} {t : ℝ} (ht : 0 ≤ t)
    (hut : IntervalIntegrable u_t volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, u_t σ) :
    IntervalIntegrable (fun τ ↦ gradPairing (u τ) (u_t τ)) volume 0 t := by
  refine intervalIntegrable_taylor2_comp_primitive
    (F := fun ψ : H10 Ω ↦ (1 / 2 : ℝ) * gradNorm ψ ^ 2) ht hut hu_prim
    gradPairing_add_right gradPairing_smul_right
    (fun R ↦ ⟨R, fun x hx y ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact (abs_gradPairing_le x y).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg y))⟩)
    (fun _ ↦ ⟨⟨1 / 2, by norm_num⟩, fun x _ h _ ↦ by
      rw [gradPairing_quad_diff, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (gradNorm_sq_le_norm_sq h) (by norm_num)⟩)

private lemma abs_mul_le_half_add_sq (a b : ℝ) :
    |a| * |b| ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

private lemma weightedL2Pairing_integrableOn (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (φ ψ : H10 Ω) :
    IntegrableOn
      (fun x : Space n ↦ (‖x‖ ^ s)⁻¹ *
        TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
        TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x)
      Ω volume := by
  have hφ := integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 φ
  have hψ := integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 ψ
  have hsum : IntegrableOn
      (fun x : Space n ↦ (1 / 2 : ℝ) *
        ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2 +
         (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x) ^ 2))
      Ω volume :=
    (hφ.add hψ).const_mul (1 / 2 : ℝ)
  refine hsum.mono'
    ((((continuous_norm.rpow_const fun _ ↦ Or.inr hs0).measurable.inv.aemeasurable.mul
      (Lp.aestronglyMeasurable _).aemeasurable).mul
      (Lp.aestronglyMeasurable _).aemeasurable)).aestronglyMeasurable ?_
  filter_upwards with x
  set a := TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x
  set b := TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x
  have hw : 0 ≤ (‖x‖ ^ s)⁻¹ := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw]
  calc (‖x‖ ^ s)⁻¹ * |a| * |b|
      = (‖x‖ ^ s)⁻¹ * (|a| * |b|) := by ring
    _ ≤ (‖x‖ ^ s)⁻¹ * ((1 / 2 : ℝ) * (a ^ 2 + b ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_mul_le_half_add_sq a b) hw
    _ = (1 / 2 : ℝ) * ((‖x‖ ^ s)⁻¹ * a ^ 2 + (‖x‖ ^ s)⁻¹ * b ^ 2) := by ring

private lemma abs_weightedL2Pairing_le (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) {C_ss : ℝ} (hC_ss_pos : 0 < C_ss)
    (hC_ss : ∀ ψ : H10 Ω, weightedL2Integral s ψ ≤ C_ss * gradNorm ψ ^ 2)
    (φ ψ : H10 Ω) :
    |weightedL2Pairing s φ ψ| ≤ C_ss * ‖φ‖ * ‖ψ‖ := by
  have hscaled : ∀ r : ℝ, 0 < r →
      |weightedL2Pairing s φ ψ| ≤
        (1 / 2 : ℝ) * (r * (C_ss * ‖φ‖ ^ 2) + r⁻¹ * (C_ss * ‖ψ‖ ^ 2)) := by
    intro r hr
    have hint_norm : IntegrableOn
        (fun x : Space n ↦ ‖(‖x‖ ^ s)⁻¹ *
          TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
          TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x‖) Ω volume :=
      (weightedL2Pairing_integrableOn hn hΩ_bdd hs0 hs2 φ ψ).norm
    have h1 : |weightedL2Pairing s φ ψ| ≤
        ∫ x in Ω, (1 / 2 : ℝ) *
          (r * ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2) +
           r⁻¹ * ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x) ^ 2)) := by
      rw [← Real.norm_eq_abs]
      calc ‖weightedL2Pairing s φ ψ‖
          ≤ ∫ x in Ω, ‖(‖x‖ ^ s)⁻¹ *
              TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
              TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, (1 / 2 : ℝ) *
              (r * ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2) +
               r⁻¹ * ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x) ^ 2)) := by
            refine setIntegral_mono_on hint_norm
              ((((integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 φ).const_mul r).add
                ((integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 ψ).const_mul r⁻¹)).const_mul _)
              Ω.isOpen.measurableSet fun x _ ↦ ?_
            set a := TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x
            set b := TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x
            have hw : 0 ≤ (‖x‖ ^ s)⁻¹ := by positivity
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw]
            have hpt : |a| * |b| ≤ (1 / 2 : ℝ) * (r * a ^ 2 + r⁻¹ * b ^ 2) := by
              have hsq : 0 ≤ (Real.sqrt r * |a| - Real.sqrt r⁻¹ * |b|) ^ 2 := sq_nonneg _
              have hr1 : Real.sqrt r * Real.sqrt r⁻¹ = 1 := by
                rw [← Real.sqrt_mul hr.le, mul_inv_cancel₀ hr.ne', Real.sqrt_one]
              have hexp : (Real.sqrt r * |a| - Real.sqrt r⁻¹ * |b|) ^ 2 =
                  Real.sqrt r ^ 2 * |a| ^ 2 -
                    2 * (Real.sqrt r * Real.sqrt r⁻¹) * (|a| * |b|) +
                    Real.sqrt r⁻¹ ^ 2 * |b| ^ 2 := by ring
              rw [hexp, hr1, Real.sq_sqrt hr.le, Real.sq_sqrt (inv_nonneg.2 hr.le),
                sq_abs, sq_abs] at hsq
              linarith
            calc (‖x‖ ^ s)⁻¹ * |a| * |b|
                = (‖x‖ ^ s)⁻¹ * (|a| * |b|) := by ring
              _ ≤ (‖x‖ ^ s)⁻¹ * ((1 / 2 : ℝ) * (r * a ^ 2 + r⁻¹ * b ^ 2)) :=
                  mul_le_mul_of_nonneg_left hpt hw
              _ = (1 / 2 : ℝ) *
                    (r * ((‖x‖ ^ s)⁻¹ * a ^ 2) + r⁻¹ * ((‖x‖ ^ s)⁻¹ * b ^ 2)) := by ring
    rw [integral_const_mul,
      integral_add ((integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 φ).const_mul r)
        ((integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 ψ).const_mul r⁻¹),
      integral_const_mul, integral_const_mul] at h1
    change |weightedL2Pairing s φ ψ| ≤
      (1 / 2 : ℝ) * (r * weightedL2Integral s φ + r⁻¹ * weightedL2Integral s ψ) at h1
    have hu_b : weightedL2Integral s φ ≤ C_ss * ‖φ‖ ^ 2 :=
      (hC_ss φ).trans (mul_le_mul_of_nonneg_left (gradNorm_sq_le_norm_sq φ) hC_ss_pos.le)
    have hv_b : weightedL2Integral s ψ ≤ C_ss * ‖ψ‖ ^ 2 :=
      (hC_ss ψ).trans (mul_le_mul_of_nonneg_left (gradNorm_sq_le_norm_sq ψ) hC_ss_pos.le)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hu_b hr.le)
        (mul_le_mul_of_nonneg_left hv_b (inv_nonneg.2 hr.le))) (by norm_num))
  rcases eq_or_lt_of_le (norm_nonneg φ) with hφ0 | hφ_pos
  · have hφ_eq : φ = 0 := norm_eq_zero.1 hφ0.symm
    have h0 : weightedL2Pairing s (0 : H10 Ω) ψ = 0 := by
      rw [weightedL2Pairing]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have hae : (TauCeti.W1p.value ((0 : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ) =ᵐ[
          volume.restrict Ω] 0 := by
        rw [Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
        exact Lp.coeFn_zero _ _ _
      filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae] with x hx hmem
      rw [hx hmem]
      simp
    simp [hφ_eq, h0]
  · rcases eq_or_lt_of_le (norm_nonneg ψ) with hψ0 | hψ_pos
    · have hψ_eq : ψ = 0 := norm_eq_zero.1 hψ0.symm
      rw [weightedL2Pairing_symm]
      have h0 : weightedL2Pairing s (0 : H10 Ω) φ = 0 := by
        rw [weightedL2Pairing]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        have hae : (TauCeti.W1p.value ((0 : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ) =ᵐ[
            volume.restrict Ω] 0 := by
          rw [Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
          exact Lp.coeFn_zero _ _ _
        filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae] with x hx hmem
        rw [hx hmem]
        simp
      simp [hψ_eq, h0]
    · have hb := hscaled (‖ψ‖ / ‖φ‖) (div_pos hψ_pos hφ_pos)
      have hsimp : (1 / 2 : ℝ) * ((‖ψ‖ / ‖φ‖) * (C_ss * ‖φ‖ ^ 2) +
          (‖ψ‖ / ‖φ‖)⁻¹ * (C_ss * ‖ψ‖ ^ 2)) = C_ss * ‖φ‖ * ‖ψ‖ := by
        have hφ_ne : ‖φ‖ ≠ 0 := hφ_pos.ne'
        have hψ_ne : ‖ψ‖ ≠ 0 := hψ_pos.ne'
        field_simp [hφ_ne, hψ_ne]
        ring
      linarith

private lemma weightedL2Pairing_add_right (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (φ ψ₁ ψ₂ : H10 Ω) :
    weightedL2Pairing s φ (ψ₁ + ψ₂) = weightedL2Pairing s φ ψ₁ + weightedL2Pairing s φ ψ₂ := by
  rw [weightedL2Pairing, weightedL2Pairing, weightedL2Pairing, ← integral_add
    (weightedL2Pairing_integrableOn hn hΩ_bdd hs0 hs2 φ ψ₁)
    (weightedL2Pairing_integrableOn hn hΩ_bdd hs0 hs2 φ ψ₂)]
  refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
  have hae : (TauCeti.W1p.value ((ψ₁ + ψ₂ : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      =ᵐ[volume.restrict Ω]
      (TauCeti.W1p.value (ψ₁ : TauCeti.W1p volume Ω 2) : Space n → ℝ) +
      (TauCeti.W1p.value (ψ₂ : TauCeti.W1p volume Ω 2) : Space n → ℝ) := by
    rw [value_add]; exact Lp.coeFn_add _ _
  filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae] with x hx hmem
  simp only [hx hmem, Pi.add_apply]; ring

private lemma weightedL2Pairing_smul_right {s : ℝ} (φ : H10 Ω) (c : ℝ) (ψ : H10 Ω) :
    weightedL2Pairing s φ (c • ψ) = c * weightedL2Pairing s φ ψ := by
  rw [weightedL2Pairing, weightedL2Pairing, ← integral_const_mul]
  refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
  have hae : (TauCeti.W1p.value ((c • ψ : H10 Ω) : TauCeti.W1p volume Ω 2) : Space n → ℝ)
      =ᵐ[volume.restrict Ω]
      c • (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) : Space n → ℝ) := by
    rw [value_smul]; exact Lp.coeFn_smul _ _
  filter_upwards [ae_restrict_iff' Ω.isOpen.measurableSet |>.1 hae] with x hx hmem
  simp only [hx hmem, Pi.smul_apply, smul_eq_mul]; ring

private lemma weightedL2Pairing_quad_diff (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (x h : H10 Ω) :
    (1 / 2 : ℝ) * weightedL2Integral s (x + h) -
      (1 / 2 : ℝ) * weightedL2Integral s x - weightedL2Pairing s x h =
      (1 / 2 : ℝ) * weightedL2Integral s h := by
  have h1 : weightedL2Pairing s (x + h) (x + h) =
      weightedL2Pairing s x x + weightedL2Pairing s x h +
        weightedL2Pairing s h x + weightedL2Pairing s h h := by
    calc weightedL2Pairing s (x + h) (x + h)
        = weightedL2Pairing s (x + h) x + weightedL2Pairing s (x + h) h :=
            weightedL2Pairing_add_right hn hΩ_bdd hs0 hs2 (x + h) x h
      _ = weightedL2Pairing s x (x + h) + weightedL2Pairing s h (x + h) := by
            rw [weightedL2Pairing_symm s (x + h) x, weightedL2Pairing_symm s (x + h) h]
      _ = (weightedL2Pairing s x x + weightedL2Pairing s x h) +
            (weightedL2Pairing s h x + weightedL2Pairing s h h) := by
            rw [weightedL2Pairing_add_right hn hΩ_bdd hs0 hs2 x x h,
              weightedL2Pairing_add_right hn hΩ_bdd hs0 hs2 h x h]
      _ = weightedL2Pairing s x x + weightedL2Pairing s x h +
            weightedL2Pairing s h x + weightedL2Pairing s h h := by ring
  have hs_xh : weightedL2Integral s (x + h) = weightedL2Pairing s (x + h) (x + h) :=
    (weightedL2Pairing_self s (x + h)).symm
  have hs_x : weightedL2Integral s x = weightedL2Pairing s x x := (weightedL2Pairing_self s x).symm
  have hs_h : weightedL2Integral s h = weightedL2Pairing s h h := (weightedL2Pairing_self s h).symm
  have hsym : weightedL2Pairing s h x = weightedL2Pairing s x h := weightedL2Pairing_symm s h x
  linarith

/-- Primitive integration of the singular-weight pairing:
$$\int_0^t \int_\Omega \|x\|^{-s} u(\tau) u_t(\tau)\,dx\,d\tau =
\frac{1}{2}\int_\Omega \|x\|^{-s} u(t)^2\,dx - \frac{1}{2}\int_\Omega \|x\|^{-s} u_0^2\,dx.$$ -/
theorem integral_weightedL2Pairing_primitive
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω} {t : ℝ} (ht : 0 ≤ t)
    (hut : IntervalIntegrable u_t volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, u_t σ) :
    ∫ τ in (0 : ℝ)..t, weightedL2Pairing s (u τ) (u_t τ) =
      (1 / 2 : ℝ) * weightedL2Integral s (u t) - (1 / 2 : ℝ) * weightedL2Integral s u₀ := by
  obtain ⟨C_ss, hC_ss_pos, hC_ss⟩ := exists_hardySobolevConst hn hΩ_bdd hs0 hs2
  refine integral_taylor2_comp_primitive
    (F := fun ψ : H10 Ω ↦ (1 / 2 : ℝ) * weightedL2Integral s ψ) ht hut hu_prim
    (weightedL2Pairing_add_right hn hΩ_bdd hs0 hs2) weightedL2Pairing_smul_right
    (fun R ↦ ⟨⟨C_ss * (R : ℝ), by positivity⟩, fun x hx y ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      calc |weightedL2Pairing s x y|
          ≤ C_ss * ‖x‖ * ‖y‖ := abs_weightedL2Pairing_le hn hΩ_bdd hs0 hs2 hC_ss_pos hC_ss x y
        _ ≤ C_ss * (R : ℝ) * ‖y‖ := by gcongr⟩)
    (fun _ ↦ ⟨⟨(1 / 2 : ℝ) * C_ss, by positivity⟩, fun x _ h _ ↦ by
      rw [weightedL2Pairing_quad_diff hn hΩ_bdd hs0 hs2,
        abs_of_nonneg (mul_nonneg (by norm_num) (weightedL2Integral_nonneg s h))]
      have h1 : (1 / 2 : ℝ) * weightedL2Integral s h ≤ (1 / 2 : ℝ) * (C_ss * gradNorm h ^ 2) :=
        mul_le_mul_of_nonneg_left (hC_ss h) (by norm_num)
      have h2 : (1 / 2 : ℝ) * (C_ss * gradNorm h ^ 2) ≤ ((1 / 2 : ℝ) * C_ss) * ‖h‖ ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gradNorm_sq_le_norm_sq h)
          hC_ss_pos.le) (by norm_num)
      exact h1.trans h2⟩)

/-- Interval integrability of $\int_\Omega \|x\|^{-s} u(\tau) u_t(\tau)\,dx$ on $[0, t]$. -/
theorem intervalIntegrable_weightedL2Pairing_primitive
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω} {t : ℝ} (ht : 0 ≤ t)
    (hut : IntervalIntegrable u_t volume 0 t)
    (hu_prim : ∀ τ ∈ Icc 0 t, u τ = u₀ + ∫ σ in (0 : ℝ)..τ, u_t σ) :
    IntervalIntegrable (fun τ ↦ weightedL2Pairing s (u τ) (u_t τ)) volume 0 t := by
  obtain ⟨C_ss, hC_ss_pos, hC_ss⟩ := exists_hardySobolevConst hn hΩ_bdd hs0 hs2
  refine intervalIntegrable_taylor2_comp_primitive
    (F := fun ψ : H10 Ω ↦ (1 / 2 : ℝ) * weightedL2Integral s ψ) ht hut hu_prim
    (weightedL2Pairing_add_right hn hΩ_bdd hs0 hs2) weightedL2Pairing_smul_right
    (fun R ↦ ⟨⟨C_ss * (R : ℝ), by positivity⟩, fun x hx y ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      calc |weightedL2Pairing s x y|
          ≤ C_ss * ‖x‖ * ‖y‖ := abs_weightedL2Pairing_le hn hΩ_bdd hs0 hs2 hC_ss_pos hC_ss x y
        _ ≤ C_ss * (R : ℝ) * ‖y‖ := by gcongr⟩)
    (fun _ ↦ ⟨⟨(1 / 2 : ℝ) * C_ss, by positivity⟩, fun x _ h _ ↦ by
      rw [weightedL2Pairing_quad_diff hn hΩ_bdd hs0 hs2,
        abs_of_nonneg (mul_nonneg (by norm_num) (weightedL2Integral_nonneg s h))]
      have h1 : (1 / 2 : ℝ) * weightedL2Integral s h ≤ (1 / 2 : ℝ) * (C_ss * gradNorm h ^ 2) :=
        mul_le_mul_of_nonneg_left (hC_ss h) (by norm_num)
      have h2 : (1 / 2 : ℝ) * (C_ss * gradNorm h ^ 2) ≤ ((1 / 2 : ℝ) * C_ss) * ‖h‖ ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gradNorm_sq_le_norm_sq h)
          hC_ss_pos.le) (by norm_num)
      exact h1.trans h2⟩)

private lemma scalar_halfEnergy_bound {C_ss a b c : ℝ}
    (hC : 0 ≤ C_ss) (hc : 0 ≤ c) (hab : c ≤ a + b) :
    (C_ss * b * c + (1 / 2 : ℝ) * (C_ss * c ^ 2)) + (b * c + (1 / 2 : ℝ) * c ^ 2) ≤
      (1 / 2 : ℝ) * (C_ss + 1) * (a + 3 * b) * c := by
  have h1 : 2 * b + c ≤ a + 3 * b := by linarith
  have h2 : (1 / 2 : ℝ) * (C_ss + 1) * (2 * b + c) * c ≤
      (1 / 2 : ℝ) * (C_ss + 1) * (a + 3 * b) * c :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by linarith)) hc
  have h3 : (C_ss * b * c + (1 / 2 : ℝ) * (C_ss * c ^ 2)) + (b * c + (1 / 2 : ℝ) * c ^ 2) =
      (1 / 2 : ℝ) * (C_ss + 1) * (2 * b + c) * c := by ring
  linarith

private lemma abs_halfEnergyNorm_sub_le (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) {C_ss : ℝ} (hC_ss_pos : 0 < C_ss)
    (hC_ss : ∀ φ : H10 Ω, weightedL2Integral s φ ≤ C_ss * gradNorm φ ^ 2)
    (φ ψ : H10 Ω) :
    |halfEnergyNorm s ψ - halfEnergyNorm s φ| ≤
      (1 / 2 : ℝ) * (C_ss + 1) * (‖ψ‖ + 3 * ‖φ‖) * ‖ψ - φ‖ := by
  have htri_norm : ‖ψ - φ‖ ≤ ‖ψ‖ + ‖φ‖ := by
    simpa [sub_eq_add_neg] using norm_add_le ψ (-φ)
  have hψ_eq : ψ = φ + (ψ - φ) := (add_sub_cancel φ ψ).symm
  generalize hh : ψ - φ = h at htri_norm hψ_eq ⊢
  have hdiff : halfEnergyNorm s ψ - halfEnergyNorm s φ =
      (weightedL2Pairing s φ h + (1 / 2 : ℝ) * weightedL2Integral s h) +
        (gradPairing φ h + (1 / 2 : ℝ) * gradNorm h ^ 2) := by
    have hw := weightedL2Pairing_quad_diff hn hΩ_bdd hs0 hs2 φ h
    have hg := gradPairing_quad_diff φ h
    have hEψ : halfEnergyNorm s ψ = halfEnergyNorm s (φ + h) := by rw [← hψ_eq]
    dsimp [halfEnergyNorm] at hEψ ⊢
    linarith
  have hw_b : |weightedL2Pairing s φ h + (1 / 2 : ℝ) * weightedL2Integral s h| ≤
      C_ss * ‖φ‖ * ‖h‖ + (1 / 2 : ℝ) * (C_ss * ‖h‖ ^ 2) := by
    have habs_w : |(1 / 2 : ℝ) * weightedL2Integral s h| =
        (1 / 2 : ℝ) * weightedL2Integral s h :=
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (weightedL2Integral_nonneg s h))
    have h1 : (1 / 2 : ℝ) * weightedL2Integral s h ≤ (1 / 2 : ℝ) * (C_ss * ‖h‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        ((hC_ss h).trans (mul_le_mul_of_nonneg_left (gradNorm_sq_le_norm_sq h)
          hC_ss_pos.le)) (by norm_num)
    exact (abs_add_le (weightedL2Pairing s φ h) ((1 / 2 : ℝ) * weightedL2Integral s h)).trans
      (add_le_add (abs_weightedL2Pairing_le hn hΩ_bdd hs0 hs2 hC_ss_pos hC_ss φ h)
        (habs_w.trans_le h1))
  have hg_b : |gradPairing φ h + (1 / 2 : ℝ) * gradNorm h ^ 2| ≤
      ‖φ‖ * ‖h‖ + (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    have habs_g : |(1 / 2 : ℝ) * gradNorm h ^ 2| = (1 / 2 : ℝ) * gradNorm h ^ 2 :=
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (gradNorm h)))
    have h1 : (1 / 2 : ℝ) * gradNorm h ^ 2 ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (gradNorm_sq_le_norm_sq h) (by norm_num)
    exact (abs_add_le (gradPairing φ h) ((1 / 2 : ℝ) * gradNorm h ^ 2)).trans
      (add_le_add (abs_gradPairing_le φ h) (habs_g.trans_le h1))
  have htot : |(weightedL2Pairing s φ h + (1 / 2 : ℝ) * weightedL2Integral s h) +
      (gradPairing φ h + (1 / 2 : ℝ) * gradNorm h ^ 2)| ≤
      (1 / 2 : ℝ) * (C_ss + 1) * (‖ψ‖ + 3 * ‖φ‖) * ‖h‖ :=
    ((abs_add_le _ _).trans (add_le_add hw_b hg_b)).trans
      (scalar_halfEnergy_bound hC_ss_pos.le (norm_nonneg h) htri_norm)
  have habs_diff : |halfEnergyNorm s ψ - halfEnergyNorm s φ| =
      |(weightedL2Pairing s φ h + (1 / 2 : ℝ) * weightedL2Integral s h) +
        (gradPairing φ h + (1 / 2 : ℝ) * gradNorm h ^ 2)| :=
    congrArg (fun r : ℝ ↦ |r|) hdiff
  exact habs_diff.trans_le htot

/-- Continuity of the combined energy functional $\mathcal{H}$ on $H_0^1(\Omega)$. -/
theorem continuous_halfEnergyNorm (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    Continuous (halfEnergyNorm s : H10 Ω → ℝ) := by
  obtain ⟨C_ss, hC_ss_pos, hC_ss⟩ := exists_hardySobolevConst hn hΩ_bdd hs0 hs2
  refine continuous_iff_continuousAt.2 fun φ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto
      (fun ψ : H10 Ω ↦ (1 / 2 : ℝ) * (C_ss + 1) * (‖ψ‖ + 3 * ‖φ‖) * ‖ψ - φ‖) (𝓝 φ) (𝓝 0) := by
    have h1 : Continuous
        (fun ψ : H10 Ω ↦ (1 / 2 : ℝ) * (C_ss + 1) * (‖ψ‖ + 3 * ‖φ‖) * ‖ψ - φ‖) :=
      ((continuous_const.mul (continuous_norm.add continuous_const)).mul
        (continuous_norm.comp (continuous_id.sub continuous_const)))
    simpa [sub_self, norm_zero] using h1.tendsto φ
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun ψ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_halfEnergyNorm_sub_le hn hΩ_bdd hs0 hs2 hC_ss_pos hC_ss φ ψ) hlim

end BilinearApplications

end Papers.arxiv_2405_11707
