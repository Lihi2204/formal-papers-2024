module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Peraza, Martin Reiris, "Static
   vacuum 3+1 black holes that cannot be put into stationary rotation", arXiv:2407.16960 (v1),
   https://arxiv.org/abs/2407.16960. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strong Minimum Principle and Cylinder Infimum Monotonicity

This module proves the two-dimensional Hopf strong minimum principle for elliptic supersolutions
$u_{zz} + u_{\rho\rho} + \rho^{-1} u_\rho \le 0$ on periodic cylindrical strips
$(\rho_1, \rho_3) \times \mathbb{R}$, and deduces the quasiconcavity / eventual monotonicity of
the circle infimum profile $\underline{u}(\rho) = \inf_{z \in [-L/2, L/2]} u(z, \rho)$ used in
Section 2.1 of `arXiv:2407.16960v1` to prove that $\underline{x}(\rho)$ is eventually decreasing.

## Main declarations

- `Papers.«arxiv-2407.16960».cylindricalDriftLaplacian`: the axisymmetric drift Laplacian
  $L u(z, \rho) = u_{zz}(z, \rho) + u_{\rho\rho}(z, \rho) + \rho^{-1} u_\rho(z, \rho)$.
- `Papers.«arxiv-2407.16960».cylindricalDriftLaplacian_hopfBarrier_pos`: strict positivity of
  $L v$ for the exponential barrier $v(z, \rho) = e^{-\alpha((z - z_c)^2 + (\rho - \rho_c)^2)} -
  e^{-\alpha r^2}$ on an annulus in the half-plane $\{\rho > 0\}$.
- `Papers.«arxiv-2407.16960».circleInfProfile_not_strict_valley`: $\underline{u}(\rho)$ cannot
  have $\underline{u}(\rho_1) > \underline{u}(\rho_2)$ and $\underline{u}(\rho_2) <
  \underline{u}(\rho_3)$ for $\rho_1 < \rho_2 < \rho_3$.
- `Papers.«arxiv-2407.16960».eventually_strictAnti_and_tendsto_atBot_of_not_strict_valley`: if
  $\liminf_{\rho \to \infty} \underline{u}(\rho) = -\infty$, then $\underline{u}$ is eventually
  strictly decreasing and tends to $-\infty$.

## Source correspondence

- Section 2.1 (paragraph following `\eqref{CRU}`, lines 518--524 of `SBHNST_revised.tex`):
  `cylindricalDriftLaplacian`, `cylindricalDriftLaplacian_hopfBarrier_pos`,
  `circleInfProfile_not_strict_valley`,
  `eventually_strictAnti_and_tendsto_atBot_of_not_strict_valley`.
-/

@[expose] public section

open Real Set Filter Metric
open scoped Topology

namespace Papers.arxiv_2407_16960

/-- Second partial derivative in the axial variable $z$. -/
noncomputable def partialZZ (u : ℝ → ℝ → ℝ) (z ρ : ℝ) : ℝ :=
  deriv (fun t ↦ deriv (fun s ↦ u s ρ) t) z

/-- Second partial derivative in the radial variable $\rho$. -/
noncomputable def partialRR (u : ℝ → ℝ → ℝ) (z ρ : ℝ) : ℝ :=
  deriv (fun r ↦ deriv (fun s ↦ u z s) r) ρ

/-- First partial derivative in the radial variable $\rho$. -/
noncomputable def partialR (u : ℝ → ℝ → ℝ) (z ρ : ℝ) : ℝ :=
  deriv (fun r ↦ u z r) ρ

theorem partialR_def (u : ℝ → ℝ → ℝ) (z ρ : ℝ) :
    partialR u z ρ = deriv (fun r ↦ u z r) ρ := rfl

/-- Axisymmetric drift Laplacian $L u(z, \rho) = u_{zz}(z, \rho) + u_{\rho\rho}(z, \rho) +
\rho^{-1} u_\rho(z, \rho)$ on $\{\rho > 0\}$. -/
noncomputable def cylindricalDriftLaplacian (u : ℝ → ℝ → ℝ) (z ρ : ℝ) : ℝ :=
  partialZZ u z ρ + partialRR u z ρ + ρ⁻¹ * partialR u z ρ

theorem cylindricalDriftLaplacian_def (u : ℝ → ℝ → ℝ) (z ρ : ℝ) :
    cylindricalDriftLaplacian u z ρ =
      partialZZ u z ρ + partialRR u z ρ + ρ⁻¹ * partialR u z ρ := rfl

/-- One-dimensional second-derivative test at an interior minimum: if $f : \mathbb{R} \to
\mathbb{R}$ has $f(x_0) \le f(x)$ on an open neighborhood of $x_0$ and is twice differentiable at
$x_0$, then $0 \le f''(x_0)$. -/
theorem second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin f x₀) (hd1 : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x)
    (hd2 : DifferentiableAt ℝ (deriv f) x₀) :
    0 ≤ deriv (deriv f) x₀ := by
  have hderiv0 : deriv f x₀ = 0 := IsLocalMin.deriv_eq_zero hmin
  by_contra hlt
  push Not at hlt
  have hhas : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀ := hd2.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hhas
  have hev_neg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (deriv f (x₀ + t) - deriv f x₀) < 0 :=
    (tendsto_order.1 hhas).2 0 hlt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨δ₁, hδ₁, hslope⟩ := hev_neg
  rw [Metric.eventually_nhds_iff] at hd1
  obtain ⟨δ₂, hδ₂, hdiff⟩ := hd1
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ₃, hδ₃, hle⟩ := hmin
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  set t := δ / 2
  have ht : 0 < t := half_pos hδ
  have ht_ne : t ≠ 0 := ht.ne'
  have ht_dist : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _)
  have hft_neg : deriv f (x₀ + t) < 0 := by
    have hs := hslope ht_dist ht_ne
    rw [smul_eq_mul, hderiv0, sub_zero] at hs
    have hpos_inv : 0 < t⁻¹ := inv_pos.mpr ht
    rcases mul_neg_iff.mp hs with h | h
    · exact h.2
    · exfalso; linarith [h.1]
  have hdiff_on : DifferentiableOn ℝ f (Icc x₀ (x₀ + t)) := by
    intro y hy
    refine (hdiff ?_).differentiableWithinAt
    rw [Real.dist_eq, abs_lt]
    have hy1 : x₀ ≤ y := hy.1
    have hy2 : y ≤ x₀ + t := hy.2
    have hlt2 : t < δ₂ := lt_of_lt_of_le (half_lt_self hδ)
      (le_trans (min_le_right _ _) (min_le_left _ _))
    constructor <;> linarith
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith : x₀ < x₀ + t)
    hdiff_on.continuousOn (fun y hy ↦ ((hdiff_on y (Ioo_subset_Icc_self hy)).differentiableAt
      (Icc_mem_nhds hy.1 hy.2)).hasDerivAt)
  have hc_dist : dist (c - x₀) 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    have hlt1 : t < δ₁ := lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _)
    constructor <;> linarith [hc.1, hc.2]
  have hc_ne : c - x₀ ≠ 0 := sub_ne_zero.mpr hc.1.ne'
  have hfc_neg : deriv f c < 0 := by
    have hs := hslope hc_dist hc_ne
    rw [smul_eq_mul, hderiv0, sub_zero, add_sub_cancel] at hs
    have hpos_inv : 0 < (c - x₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hc.1)
    rcases mul_neg_iff.mp hs with h | h
    · exact h.2
    · exfalso; linarith [h.1]
  have hle_t : f x₀ ≤ f (x₀ + t) := by
    refine hle ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]
    exact lt_of_lt_of_le (half_lt_self hδ)
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have hslope_nonneg : 0 ≤ (f (x₀ + t) - f x₀) / (x₀ + t - x₀) :=
    div_nonneg (sub_nonneg.mpr hle_t) (by linarith)
  linarith [hmv]

/-- Strict second-derivative test in 2D: if $u$ is $C^2$ near $(z_0, \rho_0)$ and
$L u(z_0, \rho_0) < 0$, then $u$ cannot attain a local minimum at $(z_0, \rho_0)$. -/
theorem not_isLocalMin_of_cylindricalDriftLaplacian_neg {u : ℝ → ℝ → ℝ} {z₀ ρ₀ : ℝ}
    (hLu : cylindricalDriftLaplacian u z₀ ρ₀ < 0)
    (hdz1 : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (fun s ↦ u s ρ₀) z)
    (hdz2 : DifferentiableAt ℝ (deriv (fun s ↦ u s ρ₀)) z₀)
    (hdr1 : ∀ᶠ ρ in 𝓝 ρ₀, DifferentiableAt ℝ (fun r ↦ u z₀ r) ρ)
    (hdr2 : DifferentiableAt ℝ (deriv (fun r ↦ u z₀ r)) ρ₀)
    (hmin : IsLocalMin (Function.uncurry u) (z₀, ρ₀)) : False := by
  have hmin_z : IsLocalMin (fun z ↦ u z ρ₀) z₀ := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin ⊢
    obtain ⟨δ, hδ, hle⟩ := hmin
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hp : dist (z, ρ₀) (z₀, ρ₀) < δ := by
      simpa [Prod.dist_eq, dist_self] using hz
    exact hle hp
  have hmin_r : IsLocalMin (fun ρ ↦ u z₀ ρ) ρ₀ := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin ⊢
    obtain ⟨δ, hδ, hle⟩ := hmin
    refine ⟨δ, hδ, fun ρ hρ ↦ ?_⟩
    have hp : dist (z₀, ρ) (z₀, ρ₀) < δ := by
      simpa [Prod.dist_eq, dist_self] using hρ
    exact hle hp
  have hzz : 0 ≤ partialZZ u z₀ ρ₀ := second_deriv_nonneg_of_isLocalMin hmin_z hdz1 hdz2
  have hrr : 0 ≤ partialRR u z₀ ρ₀ := second_deriv_nonneg_of_isLocalMin hmin_r hdr1 hdr2
  have hr0 : partialR u z₀ ρ₀ = 0 := IsLocalMin.deriv_eq_zero hmin_r
  unfold cylindricalDriftLaplacian at hLu
  rw [hr0, mul_zero, add_zero] at hLu
  linarith

/-- Hopf exponential barrier $v_{\alpha}(z, \rho) = e^{-\alpha((z - z_c)^2 + (\rho - \rho_c)^2)}
- e^{-\alpha r^2}$ centered at $(z_c, \rho_c)$. -/
noncomputable def hopfBarrier (z_c ρ_c r α z ρ : ℝ) : ℝ :=
  exp (-α * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2)) - exp (-α * r ^ 2)

private lemma hasDerivAt_hopfBarrier_z (z_c ρ_c r α s ρ : ℝ) :
    HasDerivAt (fun t ↦ hopfBarrier z_c ρ_c r α t ρ)
      (-2 * α * (s - z_c) * exp (-α * ((s - z_c) ^ 2 + (ρ - ρ_c) ^ 2))) s := by
  have hsq : HasDerivAt (fun t ↦ (t - z_c) ^ 2) (2 * (s - z_c)) s := by
    simpa using ((hasDerivAt_id s).sub_const z_c).fun_pow 2
  have h1 : HasDerivAt (fun t ↦ -α * ((t - z_c) ^ 2 + (ρ - ρ_c) ^ 2))
      (-2 * α * (s - z_c)) s := by
    have h1' := (hsq.add_const ((ρ - ρ_c) ^ 2)).const_mul (-α)
    have hval : -α * (2 * (s - z_c)) = -2 * α * (s - z_c) := by ring
    rwa [hval] at h1'
  have h2 := ((Real.hasDerivAt_exp _).comp s h1).sub_const (exp (-α * r ^ 2))
  have hval2 : exp (-α * ((s - z_c) ^ 2 + (ρ - ρ_c) ^ 2)) * (-2 * α * (s - z_c)) =
      -2 * α * (s - z_c) * exp (-α * ((s - z_c) ^ 2 + (ρ - ρ_c) ^ 2)) := by ring
  rwa [hval2] at h2

private lemma hasDerivAt_hopfBarrier_r (z_c ρ_c r α z s : ℝ) :
    HasDerivAt (fun t ↦ hopfBarrier z_c ρ_c r α z t)
      (-2 * α * (s - ρ_c) * exp (-α * ((z - z_c) ^ 2 + (s - ρ_c) ^ 2))) s := by
  have hsq : HasDerivAt (fun t ↦ (t - ρ_c) ^ 2) (2 * (s - ρ_c)) s := by
    simpa using ((hasDerivAt_id s).sub_const ρ_c).fun_pow 2
  have h1 : HasDerivAt (fun t ↦ -α * ((z - z_c) ^ 2 + (t - ρ_c) ^ 2))
      (-2 * α * (s - ρ_c)) s := by
    have h1' := (hsq.const_add ((z - z_c) ^ 2)).const_mul (-α)
    have hval : -α * (2 * (s - ρ_c)) = -2 * α * (s - ρ_c) := by ring
    rwa [hval] at h1'
  have h2 := ((Real.hasDerivAt_exp _).comp s h1).sub_const (exp (-α * r ^ 2))
  have hval2 : exp (-α * ((z - z_c) ^ 2 + (s - ρ_c) ^ 2)) * (-2 * α * (s - ρ_c)) =
      -2 * α * (s - ρ_c) * exp (-α * ((z - z_c) ^ 2 + (s - ρ_c) ^ 2)) := by ring
  rwa [hval2] at h2

/-- Exact formula for $L(v_\alpha)(z, \rho)$ on the Hopf exponential barrier. -/
theorem cylindricalDriftLaplacian_hopfBarrier (z_c ρ_c r α z ρ : ℝ) :
    cylindricalDriftLaplacian (hopfBarrier z_c ρ_c r α) z ρ =
      (4 * α ^ 2 * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2) - 4 * α -
        2 * α * ρ⁻¹ * (ρ - ρ_c)) * exp (-α * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2)) := by
  have hdz : ∀ s, deriv (fun t ↦ hopfBarrier z_c ρ_c r α t ρ) s =
      -2 * α * (s - z_c) * exp (-α * ((s - z_c) ^ 2 + (ρ - ρ_c) ^ 2)) :=
    fun s ↦ (hasDerivAt_hopfBarrier_z z_c ρ_c r α s ρ).deriv
  have hzz : partialZZ (hopfBarrier z_c ρ_c r α) z ρ =
      (4 * α ^ 2 * (z - z_c) ^ 2 - 2 * α) * exp (-α * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2)) := by
    unfold partialZZ
    simp_rw [hdz]
    have h1 : HasDerivAt (fun t ↦ -2 * α * (t - z_c)) (-2 * α) z := by
      simpa using ((hasDerivAt_id z).sub_const z_c).const_mul (-2 * α)
    have hsq : HasDerivAt (fun t ↦ (t - z_c) ^ 2) (2 * (z - z_c)) z := by
      simpa using ((hasDerivAt_id z).sub_const z_c).fun_pow 2
    have hinner : HasDerivAt (fun t ↦ -α * ((t - z_c) ^ 2 + (ρ - ρ_c) ^ 2))
        (-2 * α * (z - z_c)) z := by
      have h1' := (hsq.add_const ((ρ - ρ_c) ^ 2)).const_mul (-α)
      have hval : -α * (2 * (z - z_c)) = -2 * α * (z - z_c) := by ring
      rwa [hval] at h1'
    have h2 : HasDerivAt (fun t ↦ exp (-α * ((t - z_c) ^ 2 + (ρ - ρ_c) ^ 2)))
        (exp (-α * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2)) * (-2 * α * (z - z_c))) z :=
      (Real.hasDerivAt_exp _).comp z hinner
    have hm := h1.fun_mul h2
    rw [hm.deriv]
    ring
  have hdr : ∀ s, deriv (fun t ↦ hopfBarrier z_c ρ_c r α z t) s =
      -2 * α * (s - ρ_c) * exp (-α * ((z - z_c) ^ 2 + (s - ρ_c) ^ 2)) :=
    fun s ↦ (hasDerivAt_hopfBarrier_r z_c ρ_c r α z s).deriv
  have hrr : partialRR (hopfBarrier z_c ρ_c r α) z ρ =
      (4 * α ^ 2 * (ρ - ρ_c) ^ 2 - 2 * α) * exp (-α * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2)) := by
    unfold partialRR
    simp_rw [hdr]
    have h1 : HasDerivAt (fun t ↦ -2 * α * (t - ρ_c)) (-2 * α) ρ := by
      simpa using ((hasDerivAt_id ρ).sub_const ρ_c).const_mul (-2 * α)
    have hsq : HasDerivAt (fun t ↦ (t - ρ_c) ^ 2) (2 * (ρ - ρ_c)) ρ := by
      simpa using ((hasDerivAt_id ρ).sub_const ρ_c).fun_pow 2
    have hinner : HasDerivAt (fun t ↦ -α * ((z - z_c) ^ 2 + (t - ρ_c) ^ 2))
        (-2 * α * (ρ - ρ_c)) ρ := by
      have h1' := (hsq.const_add ((z - z_c) ^ 2)).const_mul (-α)
      have hval : -α * (2 * (ρ - ρ_c)) = -2 * α * (ρ - ρ_c) := by ring
      rwa [hval] at h1'
    have h2 : HasDerivAt (fun t ↦ exp (-α * ((z - z_c) ^ 2 + (t - ρ_c) ^ 2)))
        (exp (-α * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2)) * (-2 * α * (ρ - ρ_c))) ρ :=
      (Real.hasDerivAt_exp _).comp ρ hinner
    have hm := h1.fun_mul h2
    rw [hm.deriv]
    ring
  unfold cylindricalDriftLaplacian partialR
  rw [hzz, hrr, hdr]
  ring

/-- For $\alpha$ sufficiently large, $L(v_\alpha)(z, \rho) > 0$ uniformly on the annulus
$r / 2 \le \sqrt{(z - z_c)^2 + (\rho - \rho_c)^2} \le r$ inside $\{\rho \ge \rho_{\min} > 0\}$. -/
theorem cylindricalDriftLaplacian_hopfBarrier_pos {z_c ρ_c r ρ_min z ρ : ℝ}
    (hr : 0 < r) (hρ_min : 0 < ρ_min) (hρ : ρ_min ≤ ρ)
    (h_ann_low : (r / 2) ^ 2 ≤ (z - z_c) ^ 2 + (ρ - ρ_c) ^ 2)
    (h_ann_high : (z - z_c) ^ 2 + (ρ - ρ_c) ^ 2 ≤ r ^ 2) :
    0 < cylindricalDriftLaplacian (hopfBarrier z_c ρ_c r
      ((4 + 2 * r / ρ_min) / (r / 2) ^ 2 + 1)) z ρ := by
  set α := (4 + 2 * r / ρ_min) / (r / 2) ^ 2 + 1
  have hr2_pos : 0 < (r / 2) ^ 2 := sq_pos_of_pos (half_pos hr)
  have hα_pos : 0 < α := by positivity
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ_min hρ
  rw [cylindricalDriftLaplacian_hopfBarrier]
  refine mul_pos ?_ (exp_pos _)
  have h_abs : |ρ - ρ_c| ≤ r := by
    have hsq : (ρ - ρ_c) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (z - z_c)]
    rw [abs_le]
    constructor <;> nlinarith
  have h_drift : 2 * α * ρ⁻¹ * (ρ - ρ_c) ≤ 2 * α * (r / ρ_min) := by
    have h1 : ρ⁻¹ * (ρ - ρ_c) ≤ ρ_min⁻¹ * r := by
      calc ρ⁻¹ * (ρ - ρ_c) ≤ ρ⁻¹ * |ρ - ρ_c| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hρ_pos.le)
        _ ≤ ρ_min⁻¹ * r :=
            mul_le_mul (inv_anti₀ hρ_min hρ) h_abs (abs_nonneg _) (inv_nonneg.mpr hρ_min.le)
    calc 2 * α * ρ⁻¹ * (ρ - ρ_c) = 2 * α * (ρ⁻¹ * (ρ - ρ_c)) := by ring
      _ ≤ 2 * α * (ρ_min⁻¹ * r) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * α * (r / ρ_min) := by rw [div_eq_inv_mul]
  have h_quad : 4 * α + 2 * α * (r / ρ_min) < 4 * α ^ 2 * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2) := by
    have hα_eq : (4 + 2 * r / ρ_min) / (r / 2) ^ 2 + 1 = α := rfl
    have h1 : 4 + 2 * r / ρ_min + (r / 2) ^ 2 = α * (r / 2) ^ 2 := by
      calc 4 + 2 * r / ρ_min + (r / 2) ^ 2
          = ((4 + 2 * r / ρ_min) / (r / 2) ^ 2 + 1) * (r / 2) ^ 2 := by
            rw [add_mul, div_mul_cancel₀ _ hr2_pos.ne', one_mul]
        _ = α * (r / 2) ^ 2 := rfl
    have h2 : (4 + 2 * r / ρ_min) * α + (r / 2) ^ 2 * α = α ^ 2 * (r / 2) ^ 2 := by
      calc (4 + 2 * r / ρ_min) * α + (r / 2) ^ 2 * α
          = (4 + 2 * r / ρ_min + (r / 2) ^ 2) * α := by ring
        _ = (α * (r / 2) ^ 2) * α := by rw [h1]
        _ = α ^ 2 * (r / 2) ^ 2 := by ring
    have h3 : 0 < (r / 2) ^ 2 * α := mul_pos hr2_pos hα_pos
    have h4 : α ^ 2 * (r / 2) ^ 2 ≤ α ^ 2 * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2) :=
      mul_le_mul_of_nonneg_left h_ann_low (sq_nonneg α)
    have h5 : α ^ 2 * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2) ≤
        4 * α ^ 2 * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2) := by
      have : 0 ≤ α ^ 2 * ((z - z_c) ^ 2 + (ρ - ρ_c) ^ 2) := by positivity
      linarith
    have h6 : 4 * α + 2 * α * (r / ρ_min) = (4 + 2 * r / ρ_min) * α := by ring
    linarith
  linarith [h_quad, h_drift]

private lemma cylindricalDriftLaplacian_sub_const_sub_smul
    {u v : ℝ → ℝ → ℝ} {m₀ ε z ρ : ℝ}
    (huz1 : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ (fun t ↦ u t ρ) s)
    (huz2 : DifferentiableAt ℝ (deriv (fun t ↦ u t ρ)) z)
    (hur1 : ∀ᶠ r in 𝓝 ρ, DifferentiableAt ℝ (fun s ↦ u z s) r)
    (hur2 : DifferentiableAt ℝ (deriv (fun s ↦ u z s)) ρ)
    (hvz1 : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ (fun t ↦ v t ρ) s)
    (hvz2 : DifferentiableAt ℝ (deriv (fun t ↦ v t ρ)) z)
    (hvr1 : ∀ᶠ r in 𝓝 ρ, DifferentiableAt ℝ (fun s ↦ v z s) r)
    (hvr2 : DifferentiableAt ℝ (deriv (fun s ↦ v z s)) ρ) :
    cylindricalDriftLaplacian (fun a b ↦ u a b - m₀ - ε * v a b) z ρ =
      cylindricalDriftLaplacian u z ρ - ε * cylindricalDriftLaplacian v z ρ := by
  have hdz_eq : (fun s ↦ deriv (fun t ↦ u t ρ - m₀ - ε * v t ρ) s) =ᶠ[𝓝 z]
      (fun s ↦ deriv (fun t ↦ u t ρ) s - ε * deriv (fun t ↦ v t ρ) s) := by
    filter_upwards [huz1, hvz1] with s hus hvs
    have h1 : HasDerivAt (fun t ↦ u t ρ - m₀) (deriv (fun t ↦ u t ρ) s) s :=
      hus.hasDerivAt.sub_const m₀
    have h2 : HasDerivAt (fun t ↦ ε * v t ρ) (ε * deriv (fun t ↦ v t ρ) s) s :=
      hvs.hasDerivAt.const_mul ε
    exact (h1.sub h2).deriv
  have hzz : partialZZ (fun a b ↦ u a b - m₀ - ε * v a b) z ρ =
      partialZZ u z ρ - ε * partialZZ v z ρ := by
    unfold partialZZ
    rw [hdz_eq.deriv_eq]
    have h2 : HasDerivAt (fun s ↦ ε * deriv (fun t ↦ v t ρ) s) (ε * partialZZ v z ρ) z :=
      hvz2.hasDerivAt.const_mul ε
    exact (huz2.hasDerivAt.sub h2).deriv
  have hdr_eq : (fun r ↦ deriv (fun s ↦ u z s - m₀ - ε * v z s) r) =ᶠ[𝓝 ρ]
      (fun r ↦ deriv (fun s ↦ u z s) r - ε * deriv (fun s ↦ v z s) r) := by
    filter_upwards [hur1, hvr1] with r hur hvr
    have h1 : HasDerivAt (fun s ↦ u z s - m₀) (deriv (fun s ↦ u z s) r) r :=
      hur.hasDerivAt.sub_const m₀
    have h2 : HasDerivAt (fun s ↦ ε * v z s) (ε * deriv (fun s ↦ v z s) r) r :=
      hvr.hasDerivAt.const_mul ε
    exact (h1.sub h2).deriv
  have hrr : partialRR (fun a b ↦ u a b - m₀ - ε * v a b) z ρ =
      partialRR u z ρ - ε * partialRR v z ρ := by
    unfold partialRR
    rw [hdr_eq.deriv_eq]
    have h2 : HasDerivAt (fun r ↦ ε * deriv (fun s ↦ v z s) r) (ε * partialRR v z ρ) ρ :=
      hvr2.hasDerivAt.const_mul ε
    exact (hur2.hasDerivAt.sub h2).deriv
  have hr : partialR (fun a b ↦ u a b - m₀ - ε * v a b) z ρ =
      partialR u z ρ - ε * partialR v z ρ := hdr_eq.self_of_nhds
  unfold cylindricalDriftLaplacian
  rw [hzz, hrr, hr]
  ring

private lemma hopfBarrier_smooth (z_c ρ_c r α z ρ : ℝ) :
    (∀ᶠ s in 𝓝 z, DifferentiableAt ℝ (fun t ↦ hopfBarrier z_c ρ_c r α t ρ) s) ∧
    DifferentiableAt ℝ (deriv (fun t ↦ hopfBarrier z_c ρ_c r α t ρ)) z ∧
    (∀ᶠ s in 𝓝 ρ, DifferentiableAt ℝ (fun t ↦ hopfBarrier z_c ρ_c r α z t) s) ∧
    DifferentiableAt ℝ (deriv (fun t ↦ hopfBarrier z_c ρ_c r α z t)) ρ := by
  refine ⟨Eventually.of_forall fun s ↦ (hasDerivAt_hopfBarrier_z z_c ρ_c r α s ρ).differentiableAt,
    ?_,
    Eventually.of_forall fun s ↦ (hasDerivAt_hopfBarrier_r z_c ρ_c r α z s).differentiableAt,
    ?_⟩
  · have hdz : deriv (fun t ↦ hopfBarrier z_c ρ_c r α t ρ) =
        (fun s ↦ -2 * α * (s - z_c) * exp (-α * ((s - z_c) ^ 2 + (ρ - ρ_c) ^ 2))) :=
      funext fun s ↦ (hasDerivAt_hopfBarrier_z z_c ρ_c r α s ρ).deriv
    rw [hdz]
    fun_prop
  · have hdr : deriv (fun t ↦ hopfBarrier z_c ρ_c r α z t) =
        (fun s ↦ -2 * α * (s - ρ_c) * exp (-α * ((z - z_c) ^ 2 + (s - ρ_c) ^ 2))) :=
      funext fun s ↦ (hasDerivAt_hopfBarrier_r z_c ρ_c r α z s).deriv
    rw [hdr]
    fun_prop

/-- Hopf boundary-point lemma for $L_{\mathrm{cyl}} u \le 0$ on an open Euclidean disk
$\{(z, \rho) : (z - z_c)^2 + (\rho - \rho_c)^2 < r_0^2\} \subset \{\rho \ge \rho_{\min} > 0\}$. -/
theorem hopf_boundary_point_not_nhds_ge {u : ℝ → ℝ → ℝ} {z_c ρ_c r₀ ρ_min m₀ z_b ρ_b : ℝ}
    (hr₀ : 0 < r₀) (hρ_min : 0 < ρ_min) (hρ_ball : ρ_min ≤ ρ_c - r₀)
    (hcont : Continuous (Function.uncurry u))
    (hdz1 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (fun t ↦ u t ρ) z)
    (hdz2 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (deriv (fun t ↦ u t ρ)) z)
    (hdr1 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (fun t ↦ u z t) ρ)
    (hdr2 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (deriv (fun t ↦ u z t)) ρ)
    (hLu : ∀ z ρ, 0 < ρ → cylindricalDriftLaplacian u z ρ ≤ 0)
    (h_int : ∀ z ρ, (z - z_c) ^ 2 + (ρ - ρ_c) ^ 2 < r₀ ^ 2 → m₀ < u z ρ)
    (h_bdy : ∀ z ρ, (z - z_c) ^ 2 + (ρ - ρ_c) ^ 2 = r₀ ^ 2 → m₀ ≤ u z ρ)
    (hb_eq : (z_b - z_c) ^ 2 + (ρ_b - ρ_c) ^ 2 = r₀ ^ 2)
    (hb_min : u z_b ρ_b = m₀)
    (hray_diff : DifferentiableAt ℝ
      (fun s ↦ u (z_c + s * (z_b - z_c)) (ρ_c + s * (ρ_b - ρ_c))) 1) :
    ¬ ∀ᶠ p : ℝ × ℝ in 𝓝 (z_b, ρ_b), m₀ ≤ u p.1 p.2 := by
  intro hnhds
  let distSq : ℝ × ℝ → ℝ := fun p ↦ (p.1 - z_c) ^ 2 + (p.2 - ρ_c) ^ 2
  have hdistSq_cont : Continuous distSq := by unfold distSq; fun_prop
  let box : Set (ℝ × ℝ) := Icc (z_c - r₀) (z_c + r₀) ×ˢ Icc (ρ_c - r₀) (ρ_c + r₀)
  have hbox_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let innerCircle : Set (ℝ × ℝ) := {p | distSq p = (r₀ / 2) ^ 2}
  have hinner_sub : innerCircle ⊆ box := by
    intro p hp
    change distSq p = (r₀ / 2) ^ 2 at hp
    have hz_sq : (p.1 - z_c) ^ 2 ≤ r₀ ^ 2 := by
      dsimp only [distSq] at hp; nlinarith [sq_nonneg (p.2 - ρ_c)]
    have hρ_sq : (p.2 - ρ_c) ^ 2 ≤ r₀ ^ 2 := by
      dsimp only [distSq] at hp; nlinarith [sq_nonneg (p.1 - z_c)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have hinner_compact : IsCompact innerCircle :=
    hbox_compact.of_isClosed_subset (isClosed_eq hdistSq_cont continuous_const) hinner_sub
  have hinner_ne : innerCircle.Nonempty := by
    refine ⟨(z_c + r₀ / 2, ρ_c), ?_⟩
    change distSq (z_c + r₀ / 2, ρ_c) = (r₀ / 2) ^ 2
    simp [distSq]
  obtain ⟨p_in, hp_in_mem, hp_in_min⟩ :=
    hinner_compact.exists_isMinOn hinner_ne (hcont.sub continuous_const).continuousOn
  set μ : ℝ := u p_in.1 p_in.2 - m₀
  have hμ_pos : 0 < μ := by
    have hlt : distSq p_in < r₀ ^ 2 := by
      change distSq p_in = (r₀ / 2) ^ 2 at hp_in_mem
      rw [hp_in_mem]
      nlinarith
    linarith [h_int p_in.1 p_in.2 hlt]
  set α : ℝ := (4 + 2 * r₀ / ρ_min) / (r₀ / 2) ^ 2 + 1
  set ε : ℝ := μ / (2 * exp (-α * (r₀ / 2) ^ 2))
  have hε_pos : 0 < ε := by positivity
  let annulus : Set (ℝ × ℝ) := {p | (r₀ / 2) ^ 2 ≤ distSq p ∧ distSq p ≤ r₀ ^ 2}
  have hann_sub : annulus ⊆ box := by
    intro p hp
    change (r₀ / 2) ^ 2 ≤ distSq p ∧ distSq p ≤ r₀ ^ 2 at hp
    have hz_sq : (p.1 - z_c) ^ 2 ≤ r₀ ^ 2 := by
      dsimp only [distSq] at hp; nlinarith [sq_nonneg (p.2 - ρ_c)]
    have hρ_sq : (p.2 - ρ_c) ^ 2 ≤ r₀ ^ 2 := by
      dsimp only [distSq] at hp; nlinarith [sq_nonneg (p.1 - z_c)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have hann_closed : IsClosed annulus :=
    (isClosed_le continuous_const hdistSq_cont).inter (isClosed_le hdistSq_cont continuous_const)
  have hann_compact : IsCompact annulus := hbox_compact.of_isClosed_subset hann_closed hann_sub
  have hb_ann : (z_b, ρ_b) ∈ annulus := by
    change (r₀ / 2) ^ 2 ≤ distSq (z_b, ρ_b) ∧ distSq (z_b, ρ_b) ≤ r₀ ^ 2
    dsimp only [distSq]
    exact ⟨by nlinarith, hb_eq.le⟩
  let w : ℝ → ℝ → ℝ := fun z ρ ↦ u z ρ - m₀ - ε * hopfBarrier z_c ρ_c r₀ α z ρ
  have hw_cont : Continuous (Function.uncurry w) := by
    have hb_cont : Continuous (Function.uncurry (hopfBarrier z_c ρ_c r₀ α)) := by
      unfold Function.uncurry hopfBarrier; fun_prop
    exact (hcont.sub continuous_const).sub (continuous_const.mul hb_cont)
  obtain ⟨q_min, hq_ann, hq_min⟩ :=
    hann_compact.exists_isMinOn ⟨(z_b, ρ_b), hb_ann⟩ hw_cont.continuousOn
  have hwb : w z_b ρ_b = 0 := by
    simp only [w, hopfBarrier, hb_eq, sub_self, mul_zero, hb_min]
  have hw_nonneg : ∀ p ∈ annulus, 0 ≤ w p.1 p.2 := by
    intro p hp
    suffices h0 : 0 ≤ w q_min.1 q_min.2 from le_trans h0 (hq_min hp)
    by_contra hneg
    push Not at hneg
    have hq_not_inner : distSq q_min ≠ (r₀ / 2) ^ 2 := by
      intro heq
      have hμ_le : μ ≤ u q_min.1 q_min.2 - m₀ := hp_in_min heq
      have hbar_val : hopfBarrier z_c ρ_c r₀ α q_min.1 q_min.2 =
          exp (-α * (r₀ / 2) ^ 2) - exp (-α * r₀ ^ 2) := by
        unfold hopfBarrier
        have hd : (q_min.1 - z_c) ^ 2 + (q_min.2 - ρ_c) ^ 2 = (r₀ / 2) ^ 2 := heq
        rw [hd]
      have hε_bound : ε * hopfBarrier z_c ρ_c r₀ α q_min.1 q_min.2 < μ := by
        rw [hbar_val]
        have hexp_pos : 0 < exp (-α * r₀ ^ 2) := exp_pos _
        have hmul_eq : ε * exp (-α * (r₀ / 2) ^ 2) = μ / 2 := by
          unfold ε
          have hne : exp (-α * (r₀ / 2) ^ 2) ≠ 0 := (exp_pos _).ne'
          field_simp [hne]
        nlinarith
      dsimp only [w] at hneg
      linarith
    have hq_not_outer : distSq q_min ≠ r₀ ^ 2 := by
      intro heq
      have hu_ge : m₀ ≤ u q_min.1 q_min.2 := h_bdy q_min.1 q_min.2 heq
      have hbar_zero : hopfBarrier z_c ρ_c r₀ α q_min.1 q_min.2 = 0 := by
        unfold hopfBarrier
        have hd : (q_min.1 - z_c) ^ 2 + (q_min.2 - ρ_c) ^ 2 = r₀ ^ 2 := heq
        rw [hd, sub_self]
      dsimp only [w] at hneg
      rw [hbar_zero, mul_zero, sub_zero] at hneg
      linarith
    have hq_int : (r₀ / 2) ^ 2 < distSq q_min ∧ distSq q_min < r₀ ^ 2 :=
      ⟨lt_of_le_of_ne hq_ann.1 hq_not_inner.symm, lt_of_le_of_ne hq_ann.2 hq_not_outer⟩
    have hq_ρ_ge : ρ_min ≤ q_min.2 := by
      have hp_box := hann_sub hq_ann
      linarith [hp_box.2.1]
    have hq_ρ_pos : 0 < q_min.2 := lt_of_lt_of_le hρ_min hq_ρ_ge
    have hbar_pos : 0 < cylindricalDriftLaplacian (hopfBarrier z_c ρ_c r₀ α) q_min.1 q_min.2 :=
      cylindricalDriftLaplacian_hopfBarrier_pos hr₀ hρ_min hq_ρ_ge hq_ann.1 hq_ann.2
    obtain ⟨hbz1, hbz2, hbr1, hbr2⟩ := hopfBarrier_smooth z_c ρ_c r₀ α q_min.1 q_min.2
    have h_pos_nhds : ∀ᶠ r in 𝓝 q_min.2, 0 < r :=
      (isOpen_lt continuous_const continuous_id).mem_nhds hq_ρ_pos
    have hur1 : ∀ᶠ r in 𝓝 q_min.2, DifferentiableAt ℝ (fun t ↦ u q_min.1 t) r := by
      filter_upwards [h_pos_nhds] with r hr
      exact hdr1 q_min.1 r hr
    have hLw_eq : cylindricalDriftLaplacian w q_min.1 q_min.2 =
        cylindricalDriftLaplacian u q_min.1 q_min.2 -
          ε * cylindricalDriftLaplacian (hopfBarrier z_c ρ_c r₀ α) q_min.1 q_min.2 :=
      cylindricalDriftLaplacian_sub_const_sub_smul
        (Eventually.of_forall fun s ↦ hdz1 s q_min.2 hq_ρ_pos) (hdz2 q_min.1 q_min.2 hq_ρ_pos)
        hur1 (hdr2 q_min.1 q_min.2 hq_ρ_pos) hbz1 hbz2 hbr1 hbr2
    have hLw_neg : cylindricalDriftLaplacian w q_min.1 q_min.2 < 0 := by
      linarith [hLu q_min.1 q_min.2 hq_ρ_pos, mul_pos hε_pos hbar_pos]
    have hann_open_mem : annulus ∈ 𝓝 q_min := by
      have h1 : {p | (r₀ / 2) ^ 2 < distSq p} ∈ 𝓝 q_min :=
        (isOpen_lt continuous_const hdistSq_cont).mem_nhds hq_int.1
      have h2 : {p | distSq p < r₀ ^ 2} ∈ 𝓝 q_min :=
        (isOpen_lt hdistSq_cont continuous_const).mem_nhds hq_int.2
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨hp1.le, hp2.le⟩
    have hlocMin : IsLocalMin (Function.uncurry w) q_min := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [hann_open_mem] with p hp
      exact hq_min hp
    have hwr1 : ∀ᶠ r in 𝓝 q_min.2, DifferentiableAt ℝ (fun t ↦ w q_min.1 t) r := by
      filter_upwards [h_pos_nhds, hbr1] with r hr hbr
      exact ((hdr1 q_min.1 r hr).sub_const m₀).sub (hbr.const_mul ε)
    have hwr2 : DifferentiableAt ℝ (deriv (fun t ↦ w q_min.1 t)) q_min.2 := by
      have hdr_eq : (fun r ↦ deriv (fun t ↦ w q_min.1 t) r) =ᶠ[𝓝 q_min.2]
          (fun r ↦ deriv (fun t ↦ u q_min.1 t) r -
            ε * deriv (fun t ↦ hopfBarrier z_c ρ_c r₀ α q_min.1 t) r) := by
        filter_upwards [h_pos_nhds, hbr1] with r hr hbr
        exact (((hdr1 q_min.1 r hr).hasDerivAt.sub_const m₀).sub (hbr.hasDerivAt.const_mul ε)).deriv
      exact ((hdr2 q_min.1 q_min.2 hq_ρ_pos).sub (hbr2.const_mul ε)).congr_of_eventuallyEq hdr_eq
    have hwz1 : ∀ᶠ s in 𝓝 q_min.1, DifferentiableAt ℝ (fun t ↦ w t q_min.2) s := by
      filter_upwards [hbz1] with s hbs
      exact ((hdz1 s q_min.2 hq_ρ_pos).sub_const m₀).sub (hbs.const_mul ε)
    have hwz2 : DifferentiableAt ℝ (deriv (fun t ↦ w t q_min.2)) q_min.1 := by
      have hdz_eq : (fun s ↦ deriv (fun t ↦ w t q_min.2) s) =ᶠ[𝓝 q_min.1]
          (fun s ↦ deriv (fun t ↦ u t q_min.2) s -
            ε * deriv (fun t ↦ hopfBarrier z_c ρ_c r₀ α t q_min.2) s) := by
        filter_upwards [hbz1] with s hbs
        have hhd := ((hdz1 s q_min.2 hq_ρ_pos).hasDerivAt.sub_const m₀).sub
          (hbs.hasDerivAt.const_mul ε)
        exact hhd.deriv
      exact ((hdz2 q_min.1 q_min.2 hq_ρ_pos).sub (hbz2.const_mul ε)).congr_of_eventuallyEq hdz_eq
    exact not_isLocalMin_of_cylindricalDriftLaplacian_neg hLw_neg hwz1 hwz2 hwr1 hwr2 hlocMin
  let g : ℝ → ℝ := fun s ↦ u (z_c + s * (z_b - z_c)) (ρ_c + s * (ρ_b - ρ_c)) - m₀
  have hg_locMin : IsLocalMin g 1 := by
    have hray_cont : Continuous (fun s : ℝ ↦ (z_c + s * (z_b - z_c), ρ_c + s * (ρ_b - ρ_c))) := by
      fun_prop
    have htend : Tendsto (fun s : ℝ ↦ (z_c + s * (z_b - z_c), ρ_c + s * (ρ_b - ρ_c)))
        (𝓝 1) (𝓝 (z_b, ρ_b)) := by
      convert hray_cont.continuousAt.tendsto using 2
      ext <;> ring
    have hev_ge : ∀ᶠ s in 𝓝 (1 : ℝ), 0 ≤ g s := by
      filter_upwards [htend hnhds] with s hs
      change m₀ ≤ u (z_c + s * (z_b - z_c)) (ρ_c + s * (ρ_b - ρ_c)) at hs
      dsimp only [g]; linarith
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hev_ge] with s hs
    have hg1 : g 1 = 0 := by
      have hz1 : z_c + 1 * (z_b - z_c) = z_b := by ring
      have hρ1 : ρ_c + 1 * (ρ_b - ρ_c) = ρ_b := by ring
      dsimp only [g]
      rw [hz1, hρ1, hb_min, sub_self]
    linarith
  have hg_deriv0 : HasDerivAt g 0 1 := by
    have hgd : DifferentiableAt ℝ g 1 := hray_diff.sub_const m₀
    rw [← hg_locMin.deriv_eq_zero]
    exact hgd.hasDerivAt
  let φ : ℝ → ℝ := fun s ↦ ε * (exp (-α * r₀ ^ 2 * s ^ 2) - exp (-α * r₀ ^ 2))
  have hφ_deriv : HasDerivAt φ (-2 * α * r₀ ^ 2 * ε * exp (-α * r₀ ^ 2)) 1 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).fun_pow 2
    have hin : HasDerivAt (fun s : ℝ ↦ -α * r₀ ^ 2 * s ^ 2) (-2 * α * r₀ ^ 2) 1 := by
      have h1 := hsq.const_mul (-α * r₀ ^ 2)
      have hval : -α * r₀ ^ 2 * (2 * 1) = -2 * α * r₀ ^ 2 := by ring
      rwa [hval] at h1
    have hexp := ((Real.hasDerivAt_exp _).comp (1 : ℝ) hin).sub_const (exp (-α * r₀ ^ 2))
    have hmul := hexp.const_mul ε
    have hval2 : ε * (exp (-α * r₀ ^ 2 * 1 ^ 2) * (-2 * α * r₀ ^ 2)) =
        -2 * α * r₀ ^ 2 * ε * exp (-α * r₀ ^ 2) := by
      have : -α * r₀ ^ 2 * 1 ^ 2 = -α * r₀ ^ 2 := by ring
      rw [this]
      ring
    rwa [hval2] at hmul
  have hslope_g : Tendsto (fun s ↦ (g s - g 1) / (s - 1)) (𝓝[<] 1) (𝓝 0) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hg_deriv0).mono_left (nhdsLT_le_nhdsNE 1)
    refine h1.congr fun s ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]
  have hslope_φ : Tendsto (fun s ↦ (φ s - φ 1) / (s - 1)) (𝓝[<] 1)
      (𝓝 (-2 * α * r₀ ^ 2 * ε * exp (-α * r₀ ^ 2))) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left (nhdsLT_le_nhdsNE 1)
    refine h1.congr fun s ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]
  have hle_slope : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      (g s - g 1) / (s - 1) ≤ (φ s - φ 1) / (s - 1) := by
    have hIoo : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hIoo] with s hs
    have hs_sub_neg : s - 1 < 0 := sub_neg.mpr hs.2
    have hg1 : g 1 = 0 := by
      have hz1 : z_c + 1 * (z_b - z_c) = z_b := by ring
      have hρ1 : ρ_c + 1 * (ρ_b - ρ_c) = ρ_b := by ring
      dsimp only [g]
      rw [hz1, hρ1, hb_min, sub_self]
    have hφ1 : φ 1 = 0 := by simp [φ]
    have hp_ann : (z_c + s * (z_b - z_c), ρ_c + s * (ρ_b - ρ_c)) ∈ annulus := by
      change (r₀ / 2) ^ 2 ≤ distSq (z_c + s * (z_b - z_c), ρ_c + s * (ρ_b - ρ_c)) ∧
        distSq (z_c + s * (z_b - z_c), ρ_c + s * (ρ_b - ρ_c)) ≤ r₀ ^ 2
      have hd : distSq (z_c + s * (z_b - z_c), ρ_c + s * (ρ_b - ρ_c)) = s ^ 2 * r₀ ^ 2 := by
        dsimp only [distSq]
        calc (z_c + s * (z_b - z_c) - z_c) ^ 2 + (ρ_c + s * (ρ_b - ρ_c) - ρ_c) ^ 2
            = s ^ 2 * ((z_b - z_c) ^ 2 + (ρ_b - ρ_c) ^ 2) := by ring
          _ = s ^ 2 * r₀ ^ 2 := by rw [hb_eq]
      rw [hd]
      have hs_sq1 : (1 / 2 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith [hs.1]
      have hs_sq2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      refine ⟨?_, ?_⟩
      · calc (r₀ / 2) ^ 2 = (1 / 2) ^ 2 * r₀ ^ 2 := by ring
          _ ≤ s ^ 2 * r₀ ^ 2 := mul_le_mul_of_nonneg_right hs_sq1 (sq_nonneg r₀)
      · calc s ^ 2 * r₀ ^ 2 ≤ 1 * r₀ ^ 2 := mul_le_mul_of_nonneg_right hs_sq2 (sq_nonneg r₀)
          _ = r₀ ^ 2 := one_mul _
    have hw_ge := hw_nonneg _ hp_ann
    have hbar_eq : hopfBarrier z_c ρ_c r₀ α (z_c + s * (z_b - z_c)) (ρ_c + s * (ρ_b - ρ_c)) =
        exp (-α * r₀ ^ 2 * s ^ 2) - exp (-α * r₀ ^ 2) := by
      unfold hopfBarrier
      congr 2
      calc -α * ((z_c + s * (z_b - z_c) - z_c) ^ 2 + (ρ_c + s * (ρ_b - ρ_c) - ρ_c) ^ 2)
          = -α * (s ^ 2 * ((z_b - z_c) ^ 2 + (ρ_b - ρ_c) ^ 2)) := by ring
        _ = -α * (s ^ 2 * r₀ ^ 2) := by rw [hb_eq]
        _ = -α * r₀ ^ 2 * s ^ 2 := by ring
    have hφ_le_g : φ s ≤ g s := by
      dsimp only [w, g, φ] at hw_ge ⊢
      rw [hbar_eq] at hw_ge
      linarith
    rw [hg1, hφ1, sub_zero, sub_zero]
    exact div_le_div_of_nonpos_of_le hs_sub_neg.le hφ_le_g
  have hlim_le : (0 : ℝ) ≤ -2 * α * r₀ ^ 2 * ε * exp (-α * r₀ ^ 2) :=
    tendsto_le_of_eventuallyLE hslope_g hslope_φ hle_slope
  have hα_pos : 0 < α := by positivity
  have hneg_prod : -2 * α * r₀ ^ 2 * ε * exp (-α * r₀ ^ 2) < 0 := by
    have : 0 < 2 * α * r₀ ^ 2 * ε * exp (-α * r₀ ^ 2) := by positivity
    linarith
  linarith

private def euclDistSq (a b : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2

private lemma continuous_euclDistSq_right (a : ℝ × ℝ) : Continuous (euclDistSq a) := by
  unfold euclDistSq; fun_prop

private lemma euclDistSq_nonneg (a b : ℝ × ℝ) : 0 ≤ euclDistSq a b := by
  unfold euclDistSq; positivity

private lemma euclDistSq_symm (a b : ℝ × ℝ) : euclDistSq a b = euclDistSq b a := by
  unfold euclDistSq; ring

private lemma isCompact_closedEuclDisk (c : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {q : ℝ × ℝ | euclDistSq c q ≤ R ^ 2} := by
  have hsub : {q : ℝ × ℝ | euclDistSq c q ≤ R ^ 2} ⊆
      Icc (c.1 - R) (c.1 + R) ×ˢ Icc (c.2 - R) (c.2 + R) := by
    intro q hq
    change (q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2 ≤ R ^ 2 at hq
    have h1 : (q.1 - c.1) ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg (q.2 - c.2)]
    have h2 : (q.2 - c.2) ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg (q.1 - c.1)]
    have ha1 : |q.1 - c.1| ≤ R := by
      rw [← abs_of_nonneg hR]; exact sq_le_sq.mp h1
    have ha2 : |q.2 - c.2| ≤ R := by
      rw [← abs_of_nonneg hR]; exact sq_le_sq.mp h2
    rw [abs_le] at ha1 ha2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_le (continuous_euclDistSq_right c) continuous_const) hsub

private lemma exists_tangent_disk_min_point {u : ℝ → ℝ → ℝ} {ρ₁ ρ₃ z₀ ρ₀ z₁ ρ'₁ : ℝ}
    (hρ₀ : ρ₀ ∈ Ioo ρ₁ ρ₃) (hρ'₁ : ρ'₁ ∈ Ioo ρ₁ ρ₃)
    (hcont : Continuous (Function.uncurry u))
    (hmin : ∀ z : ℝ, ∀ ρ ∈ Icc ρ₁ ρ₃, u z₀ ρ₀ ≤ u z ρ)
    (hgt1 : u z₀ ρ₀ < u z₁ ρ'₁) :
    ∃ (p_c p_b : ℝ × ℝ) (r₀ : ℝ),
      0 < r₀ ∧
      ρ₁ ≤ p_c.2 - r₀ ∧
      (∀ z ρ, (z - p_c.1) ^ 2 + (ρ - p_c.2) ^ 2 ≤ r₀ ^ 2 → ρ ∈ Ioo ρ₁ ρ₃) ∧
      (∀ z ρ, (z - p_c.1) ^ 2 + (ρ - p_c.2) ^ 2 < r₀ ^ 2 → u z₀ ρ₀ < u z ρ) ∧
      (p_b.1 - p_c.1) ^ 2 + (p_b.2 - p_c.2) ^ 2 = r₀ ^ 2 ∧
      u p_b.1 p_b.2 = u z₀ ρ₀ := by
  let seg : ℝ → ℝ × ℝ := fun t ↦ ((1 - t) * z₀ + t * z₁, (1 - t) * ρ₀ + t * ρ'₁)
  have hseg_cont : Continuous seg := by unfold seg; fun_prop
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, (seg t).2 ∈ Ioo ρ₁ ρ₃ := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1t : (1 - t) + t = 1 := by ring
    have hpos1 : 0 < (1 - t) * (ρ₀ - ρ₁) + t * (ρ'₁ - ρ₁) := by
      rcases eq_or_lt_of_le ht0 with rfl | htp
      · linarith [hρ₀.1]
      · linarith [mul_nonneg ht1 (sub_nonneg.mpr hρ₀.1.le), mul_pos htp (sub_pos.mpr hρ'₁.1)]
    have hpos2 : 0 < (1 - t) * (ρ₃ - ρ₀) + t * (ρ₃ - ρ'₁) := by
      rcases eq_or_lt_of_le ht0 with rfl | htp
      · linarith [hρ₀.2]
      · linarith [mul_nonneg ht1 (sub_nonneg.mpr hρ₀.2.le), mul_pos htp (sub_pos.mpr hρ'₁.2)]
    dsimp only [seg]
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  let S₀ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | u (seg t).1 (seg t).2 = u z₀ ρ₀}
  have hS₀_closed : IsClosed S₀ :=
    isClosed_Icc.inter (isClosed_eq (hcont.comp hseg_cont) continuous_const)
  have hS₀_ne : S₀.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg]⟩
  have hS₀_bdd : BddAbove S₀ := ⟨1, fun t ht ↦ ht.1.2⟩
  set tStar : ℝ := sSup S₀
  have htStar_mem : tStar ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
  have htStar_lt1 : tStar < 1 := by
    rcases eq_or_lt_of_le htStar_mem.1.2 with heq | hlt
    · exfalso
      have h1 : u (seg 1).1 (seg 1).2 = u z₀ ρ₀ := heq ▸ htStar_mem.2
      simp only [seg, sub_self, zero_mul, zero_add, one_mul] at h1
      linarith
    · exact hlt
  have hseg_gt : ∀ t ∈ Ioc tStar 1, u z₀ ρ₀ < u (seg t).1 (seg t).2 := by
    intro t ht
    have ht_not : t ∉ S₀ := fun hm ↦ not_lt.mpr (le_csSup hS₀_bdd hm) ht.1
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans htStar_mem.1.1 ht.1.le, ht.2⟩
    have hle := hmin (seg t).1 (seg t).2 (Ioo_subset_Icc_self (hseg_in t ht_icc))
    refine lt_of_le_of_ne hle (fun heq ↦ ht_not ⟨ht_icc, heq.symm⟩)
  set pStar : ℝ × ℝ := seg tStar
  have hpStar_in : pStar.2 ∈ Ioo ρ₁ ρ₃ := hseg_in tStar htStar_mem.1
  set δ : ℝ := min (pStar.2 - ρ₁) (ρ₃ - pStar.2) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hpStar_in.1) (sub_pos.mpr hpStar_in.2))
  have hcont_t : Continuous (fun t ↦ euclDistSq pStar (seg t)) :=
    (continuous_euclDistSq_right pStar).comp hseg_cont
  have hzero_t : euclDistSq pStar (seg tStar) = 0 := by simp [euclDistSq, pStar]
  have hev_small : ∀ᶠ t in 𝓝 tStar, euclDistSq pStar (seg t) < (δ / 2) ^ 2 := by
    have hmem : Iio ((δ / 2) ^ 2) ∈ 𝓝 (euclDistSq pStar (seg tStar)) := by
      rw [hzero_t]; exact Iio_mem_nhds (by positivity)
    exact hcont_t.continuousAt.tendsto hmem
  obtain ⟨t_c, ht_c_gt, ht_c_lt1, ht_c_close⟩ :
      ∃ t_c, tStar < t_c ∧ t_c < 1 ∧ euclDistSq pStar (seg t_c) < (δ / 2) ^ 2 := by
    rw [Metric.eventually_nhds_iff] at hev_small
    obtain ⟨η, hη, hball⟩ := hev_small
    set t_c := tStar + min (η / 2) ((1 - tStar) / 2)
    have hmin_pos : 0 < min (η / 2) ((1 - tStar) / 2) :=
      lt_min (half_pos hη) (half_pos (sub_pos.mpr htStar_lt1))
    refine ⟨t_c, by linarith, by linarith [min_le_right (η / 2) ((1 - tStar) / 2)], hball ?_⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left (η / 2) ((1 - tStar) / 2)]
  set p_c : ℝ × ℝ := seg t_c
  set R_init : ℝ := Real.sqrt (euclDistSq p_c pStar)
  have hR_init_lt : R_init < δ / 2 := by
    rw [Real.sqrt_lt' (by positivity), euclDistSq_symm]
    exact ht_c_close
  let K₀ : Set (ℝ × ℝ) :=
    {q | euclDistSq p_c q ≤ R_init ^ 2} ∩ {q | u q.1 q.2 = u z₀ ρ₀}
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_closedEuclDisk p_c (Real.sqrt_nonneg _)).inter_right
      (isClosed_eq hcont continuous_const)
  have hpStar_K₀ : pStar ∈ K₀ :=
    ⟨by change euclDistSq p_c pStar ≤ R_init ^ 2; rw [Real.sq_sqrt (euclDistSq_nonneg _ _)],
      htStar_mem.2⟩
  obtain ⟨p_b, hp_b_K₀, hp_b_min⟩ :=
    hK₀_compact.exists_isMinOn ⟨pStar, hpStar_K₀⟩ (continuous_euclDistSq_right p_c).continuousOn
  set r₀ : ℝ := Real.sqrt (euclDistSq p_c p_b)
  have hr₀_sq : r₀ ^ 2 = euclDistSq p_c p_b := Real.sq_sqrt (euclDistSq_nonneg _ _)
  have hr₀_le_R : r₀ ≤ R_init := by
    have hle_sq : euclDistSq p_c p_b ≤ euclDistSq p_c pStar := by
      have h1 : euclDistSq p_c p_b ≤ R_init ^ 2 := hp_b_K₀.1
      rwa [Real.sq_sqrt (euclDistSq_nonneg _ _)] at h1
    exact Real.sqrt_le_sqrt hle_sq
  have hr₀_lt_δ : r₀ < δ / 2 := lt_of_le_of_lt hr₀_le_R hR_init_lt
  have hpc_gt : u z₀ ρ₀ < u p_c.1 p_c.2 := hseg_gt t_c ⟨ht_c_gt, ht_c_lt1.le⟩
  have hr₀_pos : 0 < r₀ := by
    rw [Real.sqrt_pos]
    by_contra hle0
    have hd0 : euclDistSq p_c p_b = 0 :=
      le_antisymm (not_lt.mp hle0) (euclDistSq_nonneg _ _)
    unfold euclDistSq at hd0
    have h1 : (p_b.1 - p_c.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p_b.2 - p_c.2)]
    have h2 : (p_b.2 - p_c.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p_b.1 - p_c.1)]
    have heq_val : u p_b.1 p_b.2 = u p_c.1 p_c.2 := by
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)]
    have hpb_val : u p_b.1 p_b.2 = u z₀ ρ₀ := hp_b_K₀.2
    linarith
  have hp_c_close_ρ : |p_c.2 - pStar.2| < δ / 2 := by
    have hsq : (p_c.2 - pStar.2) ^ 2 < (δ / 2) ^ 2 := by
      change (p_c.1 - pStar.1) ^ 2 + (p_c.2 - pStar.2) ^ 2 < (δ / 2) ^ 2 at ht_c_close
      linarith [sq_nonneg (p_c.1 - pStar.1)]
    rw [← abs_of_pos (half_pos hδ)]
    exact sq_lt_sq.mp hsq
  have hball_in_strip : ∀ z ρ, (z - p_c.1) ^ 2 + (ρ - p_c.2) ^ 2 ≤ r₀ ^ 2 → ρ ∈ Ioo ρ₁ ρ₃ := by
    intro z ρ hd
    have hρ_diff : |ρ - p_c.2| ≤ r₀ := by
      rw [← abs_of_pos hr₀_pos]
      exact sq_le_sq.mp (by linarith [sq_nonneg (z - p_c.1)])
    have hδ1 : δ ≤ (pStar.2 - ρ₁) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hδ2 : δ ≤ (ρ₃ - pStar.2) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    rw [abs_le] at hρ_diff
    rw [abs_lt] at hp_c_close_ρ
    refine ⟨?_, ?_⟩ <;> linarith
  have hb_south : (p_c.1 - p_c.1) ^ 2 + (p_c.2 - r₀ - p_c.2) ^ 2 ≤ r₀ ^ 2 := by
    have : (p_c.1 - p_c.1) ^ 2 + (p_c.2 - r₀ - p_c.2) ^ 2 = r₀ ^ 2 := by ring
    exact this.le
  refine ⟨p_c, p_b, r₀, hr₀_pos, (hball_in_strip p_c.1 (p_c.2 - r₀) hb_south).1.le,
    hball_in_strip, ?_, hr₀_sq.symm, hp_b_K₀.2⟩
  intro z ρ hd
  have hge := hmin z ρ (Ioo_subset_Icc_self (hball_in_strip z ρ hd.le))
  refine lt_of_le_of_ne hge (fun heq ↦ ?_)
  have hmem : (z, ρ) ∈ K₀ :=
    ⟨le_trans hd.le (pow_le_pow_left₀ hr₀_pos.le hr₀_le_R 2), heq.symm⟩
  have hmin_d : euclDistSq p_c p_b ≤ euclDistSq p_c (z, ρ) := hp_b_min hmem
  change euclDistSq p_c p_b ≤ (z - p_c.1) ^ 2 + (ρ - p_c.2) ^ 2 at hmin_d
  linarith [hr₀_sq]

/-- **2D Hopf Strong Minimum Principle** for elliptic supersolutions
$u_{zz} + u_{\rho\rho} + \rho^{-1} u_\rho \le 0$ on strips $\mathbb{R} \times [\rho_1, \rho_3]$
with $0 < \rho_1 < \rho_3$: if $u$ attains its minimum on $\mathbb{R} \times [\rho_1, \rho_3]$ at
an interior point $(z_0, \rho_0)$ with $\rho_0 \in (\rho_1, \rho_3)$, then $u$ is constant on
$\mathbb{R} \times [\rho_1, \rho_3]$. -/
theorem strongMinPrinciple_cylindricalDriftLaplacian {u : ℝ → ℝ → ℝ} {ρ₁ ρ₃ z₀ ρ₀ : ℝ}
    (hρ₁ : 0 < ρ₁) (h13 : ρ₁ < ρ₃) (hρ₀ : ρ₀ ∈ Ioo ρ₁ ρ₃)
    (hcont : Continuous (Function.uncurry u))
    (hdz1 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (fun t ↦ u t ρ) z)
    (hdz2 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (deriv (fun t ↦ u t ρ)) z)
    (hdr1 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (fun t ↦ u z t) ρ)
    (hdr2 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (deriv (fun t ↦ u z t)) ρ)
    (hray : ∀ z_c ρ_c dz dρ s, 0 < ρ_c + s * dρ →
      DifferentiableAt ℝ (fun t ↦ u (z_c + t * dz) (ρ_c + t * dρ)) s)
    (hLu : ∀ z ρ, 0 < ρ → cylindricalDriftLaplacian u z ρ ≤ 0)
    (hmin : ∀ z : ℝ, ∀ ρ ∈ Icc ρ₁ ρ₃, u z₀ ρ₀ ≤ u z ρ) :
    ∀ z : ℝ, ∀ ρ ∈ Icc ρ₁ ρ₃, u z ρ = u z₀ ρ₀ := by
  suffices hint : ∀ z₁ : ℝ, ∀ ρ'₁ ∈ Ioo ρ₁ ρ₃, u z₁ ρ'₁ = u z₀ ρ₀ by
    intro z ρ hρ
    have hcont_r : Continuous (fun r ↦ u z r) := hcont.comp (Continuous.prodMk_right z)
    have hcl : closure (Ioo ρ₁ ρ₃) = Icc ρ₁ ρ₃ := closure_Ioo h13.ne
    have heq_on : EqOn (fun r ↦ u z r) (fun _ ↦ u z₀ ρ₀) (Ioo ρ₁ ρ₃) :=
      fun r hr ↦ hint z r hr
    have heq_cl := heq_on.closure hcont_r continuous_const
    rw [hcl] at heq_cl
    exact heq_cl hρ
  intro z₁ ρ'₁ hρ'₁
  by_contra hne
  have hgt1 : u z₀ ρ₀ < u z₁ ρ'₁ :=
    lt_of_le_of_ne (hmin z₁ ρ'₁ (Ioo_subset_Icc_self hρ'₁)) (Ne.symm hne)
  obtain ⟨p_c, p_b, r₀, hr₀_pos, hρ_min_ball, hball_in_strip, h_int, hb_eq, hb_min⟩ :=
    exists_tangent_disk_min_point hρ₀ hρ'₁ hcont hmin hgt1
  have h_bdy : ∀ z ρ, (z - p_c.1) ^ 2 + (ρ - p_c.2) ^ 2 = r₀ ^ 2 → u z₀ ρ₀ ≤ u z ρ :=
    fun z ρ hd ↦ hmin z ρ (Ioo_subset_Icc_self (hball_in_strip z ρ hd.le))
  have hnhds_pb : ∀ᶠ p : ℝ × ℝ in 𝓝 p_b, u z₀ ρ₀ ≤ u p.1 p.2 := by
    have hpb_in : p_b.2 ∈ Ioo ρ₁ ρ₃ := hball_in_strip p_b.1 p_b.2 hb_eq.le
    have hopen : IsOpen {p : ℝ × ℝ | p.2 ∈ Ioo ρ₁ ρ₃} := isOpen_Ioo.preimage continuous_snd
    filter_upwards [hopen.mem_nhds hpb_in] with p hp
    exact hmin p.1 p.2 (Ioo_subset_Icc_self hp)
  exact hopf_boundary_point_not_nhds_ge hr₀_pos hρ₁ hρ_min_ball hcont hdz1 hdz2 hdr1 hdr2 hLu
    h_int h_bdy hb_eq hb_min (hray p_c.1 p_c.2 (p_b.1 - p_c.1) (p_b.2 - p_c.2) 1 (by
      have : p_c.2 + 1 * (p_b.2 - p_c.2) = p_b.2 := by ring
      rw [this]
      exact lt_trans hρ₁ (hball_in_strip p_b.1 p_b.2 hb_eq.le).1)) hnhds_pb

/-- Quasiconcavity / no-strict-valley property of the circle infimum profile
$\underline{u}(\rho) = \inf_{z \in [-L/2, L/2]} u(z, \rho)$ for a $C^2$ $L$-periodic
supersolution $L_{\mathrm{cyl}} u \le 0$ on $\mathbb{R} \times (0, \infty)$:
there do not exist $\rho_1 < \rho_2 < \rho_3$ with $\underline{u}(\rho_1) > \underline{u}(\rho_2)$
and $\underline{u}(\rho_2) < \underline{u}(\rho_3)$. -/
theorem circleInfProfile_not_strict_valley {L : ℝ} (hL : 0 < L)
    (u : ℝ → ℝ → ℝ)
    (hper : ∀ z ρ, u (z + L) ρ = u z ρ)
    (hcont : Continuous (Function.uncurry u))
    (hdz1 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (fun t ↦ u t ρ) z)
    (hdz2 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (deriv (fun t ↦ u t ρ)) z)
    (hdr1 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (fun t ↦ u z t) ρ)
    (hdr2 : ∀ z ρ, 0 < ρ → DifferentiableAt ℝ (deriv (fun t ↦ u z t)) ρ)
    (hray : ∀ z_c ρ_c dz dρ s, 0 < ρ_c + s * dρ →
      DifferentiableAt ℝ (fun t ↦ u (z_c + t * dz) (ρ_c + t * dρ)) s)
    (hLu : ∀ z ρ, 0 < ρ → cylindricalDriftLaplacian u z ρ ≤ 0) :
    ¬ ∃ ρ₁ ρ₂ ρ₃, 0 < ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < ρ₃ ∧
      sInf ((fun z ↦ u z ρ₂) '' Icc (-L / 2) (L / 2)) <
        sInf ((fun z ↦ u z ρ₁) '' Icc (-L / 2) (L / 2)) ∧
      sInf ((fun z ↦ u z ρ₂) '' Icc (-L / 2) (L / 2)) <
        sInf ((fun z ↦ u z ρ₃) '' Icc (-L / 2) (L / 2)) := by
  rintro ⟨ρ₁, ρ₂, ρ₃, hρ₁, h12, h23, hlt1, hlt3⟩
  set K : Set (ℝ × ℝ) := Icc (-L / 2) (L / 2) ×ˢ Icc ρ₁ ρ₃
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨(0, ρ₂), ⟨by linarith, by linarith⟩, ⟨h12.le, h23.le⟩⟩
  obtain ⟨⟨z₀, ρ₀⟩, hz₀ρ₀_mem, hmin_K⟩ := hK_compact.exists_isMinOn hK_nonempty hcont.continuousOn
  have hI_nonempty : (Icc (-L / 2) (L / 2)).Nonempty := ⟨0, by linarith, by linarith⟩
  have hI_compact : IsCompact (Icc (-L / 2) (L / 2)) := isCompact_Icc
  have hcont_z : ∀ ρ, Continuous (fun z ↦ u z ρ) := fun ρ ↦ hcont.comp (Continuous.prodMk_left ρ)
  obtain ⟨z₂, hz₂_mem, hz₂_min⟩ := hI_compact.exists_isMinOn hI_nonempty (hcont_z ρ₂).continuousOn
  have hle_ρ₂ : u z₀ ρ₀ ≤ u z₂ ρ₂ :=
    hmin_K (mk_mem_prod hz₂_mem ⟨h12.le, h23.le⟩)
  have hinf_ρ₂ : sInf ((fun z ↦ u z ρ₂) '' Icc (-L / 2) (L / 2)) = u z₂ ρ₂ :=
    le_antisymm
      (csInf_le (hI_compact.image (hcont_z ρ₂)).bddBelow (mem_image_of_mem _ hz₂_mem))
      (le_csInf (hI_nonempty.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hz₂_min hz))
  have hρ₀_ne_ρ₁ : ρ₀ ≠ ρ₁ := by
    intro h_eq
    have hge1 : sInf ((fun z ↦ u z ρ₁) '' Icc (-L / 2) (L / 2)) ≤ u z₀ ρ₁ :=
      csInf_le (hI_compact.image (hcont_z ρ₁)).bddBelow (mem_image_of_mem _ hz₀ρ₀_mem.1)
    rw [h_eq] at hle_ρ₂
    linarith [hinf_ρ₂, hlt1, hge1, hle_ρ₂]
  have hρ₀_ne_ρ₃ : ρ₀ ≠ ρ₃ := by
    intro h_eq
    have hge3 : sInf ((fun z ↦ u z ρ₃) '' Icc (-L / 2) (L / 2)) ≤ u z₀ ρ₃ :=
      csInf_le (hI_compact.image (hcont_z ρ₃)).bddBelow (mem_image_of_mem _ hz₀ρ₀_mem.1)
    rw [h_eq] at hle_ρ₂
    linarith [hinf_ρ₂, hlt3, hge3, hle_ρ₂]
  have hρ₀_int : ρ₀ ∈ Ioo ρ₁ ρ₃ :=
    ⟨lt_of_le_of_ne hz₀ρ₀_mem.2.1 hρ₀_ne_ρ₁.symm, lt_of_le_of_ne hz₀ρ₀_mem.2.2 hρ₀_ne_ρ₃⟩
  have hper_nat : ∀ (n : ℕ) (z ρ : ℝ), u (z + n * L) ρ = u z ρ := by
    intro n
    induction n with
    | zero => intro z ρ; simp
    | succ n ih =>
      intro z ρ
      have h1 : z + ((n + 1 : ℕ) : ℝ) * L = (z + n * L) + L := by push_cast; ring
      rw [h1, hper, ih]
  have hper_z : ∀ (k : ℤ) (z ρ : ℝ), u (z + k * L) ρ = u z ρ := by
    intro k
    cases k with
    | ofNat n => exact hper_nat n
    | negSucc n =>
      intro z ρ
      have h1 : (z + (Int.negSucc n : ℝ) * L) + ((n + 1 : ℕ) : ℝ) * L = z := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
        ring
      have h2 := hper_nat (n + 1) (z + (Int.negSucc n : ℝ) * L) ρ
      rw [h1] at h2
      exact h2.symm
  have hmin_all : ∀ z : ℝ, ∀ ρ ∈ Icc ρ₁ ρ₃, u z₀ ρ₀ ≤ u z ρ := by
    intro z ρ hρ
    set k : ℤ := ⌊(z + L / 2) / L⌋
    set z' : ℝ := z - k * L
    have hz'_mem : z' ∈ Icc (-L / 2) (L / 2) := by
      have hfl1 : (k : ℝ) ≤ (z + L / 2) / L := Int.floor_le _
      have hfl2 : (z + L / 2) / L < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (k : ℝ) * L ≤ z + L / 2 := (le_div_iff₀ hL).mp hfl1
      have h2 : z + L / 2 < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL).mp hfl2
      refine ⟨?_, ?_⟩ <;> dsimp only [z'] <;> linarith
    have heq : u z ρ = u z' ρ := by
      have : z = z' + k * L := by dsimp only [z']; ring
      rw [this, hper_z]
    rw [heq]
    exact hmin_K (mk_mem_prod hz'_mem hρ)
  have hconst := strongMinPrinciple_cylindricalDriftLaplacian hρ₁ (lt_trans h12 h23) hρ₀_int
    hcont hdz1 hdz2 hdr1 hdr2 hray hLu hmin_all
  have heq1 : u z₀ ρ₁ = u z₀ ρ₀ := hconst z₀ ρ₁ ⟨le_rfl, (lt_trans h12 h23).le⟩
  have hge1 : sInf ((fun z ↦ u z ρ₁) '' Icc (-L / 2) (L / 2)) ≤ u z₀ ρ₁ :=
    csInf_le (hI_compact.image (hcont_z ρ₁)).bddBelow (mem_image_of_mem _ hz₀ρ₀_mem.1)
  linarith [hinf_ρ₂, hlt1, hge1, hle_ρ₂, heq1]

/-- Dichotomy for a function $g : (0, \infty) \to \mathbb{R}$ with no strict interior valley
($\neg \exists \rho_1 < \rho_2 < \rho_3,\, g(\rho_1) > g(\rho_2) < g(\rho_3)$): either $g$ is
monotone nondecreasing on $(0, \infty)$, or there exists $\rho_0 > 0$ such that $g$ is
nonincreasing on $[\rho_0, \infty)$. -/
theorem monotone_or_eventually_antitone_of_not_strict_valley (g : ℝ → ℝ)
    (hno : ¬ ∃ ρ₁ ρ₂ ρ₃, 0 < ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < ρ₃ ∧ g ρ₂ < g ρ₁ ∧ g ρ₂ < g ρ₃) :
    MonotoneOn g (Ioi 0) ∨ ∃ ρ₀ > 0, AntitoneOn g (Ici ρ₀) := by
  by_cases hmono : MonotoneOn g (Ioi 0)
  · exact Or.inl hmono
  · right
    simp only [MonotoneOn, mem_Ioi, not_forall, not_le] at hmono
    obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, h12_le, hgt⟩ := hmono
    have h12 : ρ₁ < ρ₂ := lt_of_le_of_ne h12_le (fun h ↦ by subst h; linarith)
    refine ⟨ρ₂, hρ₂, fun a ha b hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hlt_ab
    · exact le_rfl
    · by_cases ha2 : a = ρ₂
      · subst ha2
        by_contra hlt
        push Not at hlt
        exact hno ⟨ρ₁, a, b, hρ₁, h12, hlt_ab, hgt, hlt⟩
      · have h2a : ρ₂ < a := lt_of_le_of_ne ha (Ne.symm ha2)
        have ha_le_2 : g a ≤ g ρ₂ := by
          by_contra hlt2
          push Not at hlt2
          exact hno ⟨ρ₁, ρ₂, a, hρ₁, h12, h2a, hgt, hlt2⟩
        by_contra hlt
        push Not at hlt
        rcases eq_or_lt_of_le ha_le_2 with heq_a2 | hlt_a2
        · exact hno ⟨ρ₁, ρ₂, b, hρ₁, h12, lt_trans h2a hlt_ab, hgt, heq_a2 ▸ hlt⟩
        · exact hno ⟨ρ₂, a, b, hρ₂, h2a, hlt_ab, hlt_a2, hlt⟩

/-- If $g : (0, \infty) \to \mathbb{R}$ has no strict valley and $\liminf_{\rho \to \infty} g(\rho)
= -\infty$, then $g$ is eventually nonincreasing and $g(\rho) \to -\infty$ as
$\rho \to \infty$. -/
theorem eventually_antitone_and_tendsto_atBot_of_not_strict_valley (g : ℝ → ℝ)
    (hno : ¬ ∃ ρ₁ ρ₂ ρ₃, 0 < ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < ρ₃ ∧ g ρ₂ < g ρ₁ ∧ g ρ₂ < g ρ₃)
    (hunbdd : ∀ M R : ℝ, ∃ ρ ≥ R, g ρ < M) :
    (∃ ρ₀ > 0, AntitoneOn g (Ici ρ₀)) ∧ Tendsto g atTop atBot := by
  have hdich := monotone_or_eventually_antitone_of_not_strict_valley g hno
  rcases hdich with hmono | ⟨ρ₀, hρ₀, hanti⟩
  · exfalso
    obtain ⟨ρ, hρ1, hlt⟩ := hunbdd (g 1) 1
    have h1 : g 1 ≤ g ρ := hmono (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (by linarith)) hρ1
    linarith
  · refine ⟨⟨ρ₀, hρ₀, hanti⟩, ?_⟩
    rw [tendsto_atBot]
    intro M
    obtain ⟨ρ₁, hρ₁_ge, hlt1⟩ := hunbdd M (ρ₀ + 1)
    have hρ₀_lt_1 : ρ₀ < ρ₁ := by linarith
    filter_upwards [eventually_ge_atTop ρ₁] with ρ hρ
    exact le_trans (hanti hρ₀_lt_1.le (le_trans hρ₀_lt_1.le hρ) hρ) hlt1.le

end Papers.arxiv_2407_16960
