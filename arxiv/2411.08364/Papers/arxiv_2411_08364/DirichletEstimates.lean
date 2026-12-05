module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic
public import Papers.arxiv_2411_08364.Defs

import PaperLib.Analysis.Complex.LittlewoodRectangle.Rectangle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Preliminary Dirichlet Polynomial, Projection, and Trigonometric Estimates

This module establishes the preliminary analytic, Dirichlet-polynomial, orthogonal-projection,
and oscillatory-integral estimates of Roy and You (`arXiv:2411.08364`, Section 2 and Remarks 1.8
and 1.9), together with finiteness of $a$-value sets of $\zeta_N(s)$ on compact subsets of the
upper half-plane.

## Main declarations

* `Papers.arxiv_2411_08364.exists_three_edge_argLift`,
  `Papers.arxiv_2411_08364.littlewood_lemma_rectangle`: continuous three-edge argument lifts
  and Littlewood's rectangle formula on $[\sigma_l, \sigma_r] \times [T_1, T_2]$.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_norm_F_rpow_bound`,
  `GeneralDirichletSeries.exists_norm_F_sub_a_one_le`,
  `GeneralDirichletSeries.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le`,
  `GeneralDirichletSeries.exists_sum_log_lam_rpow_bound`: polynomial-in-$N$ growth bounds and
  uniform right-half-plane tail bounds for $F_N(s)$.
* `Papers.arxiv_2411_08364.riemannZetaSeries_norm_F_le`,
  `Papers.arxiv_2411_08364.exists_riemannZetaSeries_sum_log_lam_le`: explicit $\mu = 1$ and
  $\nu > 1/2$ growth bounds for the Riemann zeta specialization $\tilde{Z}_N(s)$.
* `Papers.arxiv_2411_08364.projAlpha`, `existsUnique_orthog_decomp`, `orthog_decomp_eq`,
  `two_mul_projAlpha_ofReal`, `two_mul_projAlpha_eq_two_mul_re`, `projAlpha_sq_add_sq`: the
  $\mathbb{R}$-linear orthogonal projection $\mathrm{proj}_\alpha : \mathbb{C} \to \mathbb{R}$
  along $e^{i\alpha}$ and its decomposition identities.
* `Papers.arxiv_2411_08364.abs_integral_sin_mul_sin_le`,
  `Papers.arxiv_2411_08364.integral_sin_sq_ge`: uniform oscillatory integral bounds for
  products and squares of sine waves.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.finite_zeros_h_of_isCompact`: finiteness of
  zeros of $h_N(s) = \zeta_N(s) - a$ in any compact subset of the upper half-plane when $h_N$ is
  not identically zero.

## Source correspondence

`main.tex` (`arXiv:2411.08364`):
* Section 1, Remark 1.8 (`main.tex:303-308`): `riemannZetaSeries_norm_F_le`
* Section 1, Remark 1.9 (`main.tex:309-314`): `exists_riemannZetaSeries_sum_log_lam_le`
* Section 2, Lemma 2.1 (`main.tex:318-329`): `exists_three_edge_argLift`,
  `littlewood_lemma_rectangle`
* Section 2, Lemma 2.6 (`\label{Fn bound}`, `\eqref{fbdd}`, `\eqref{a1bdd}`, `main.tex:415-429`):
  `GeneralDirichletSeries.exists_norm_F_rpow_bound`,
  `GeneralDirichletSeries.exists_norm_F_sub_a_one_le`,
  `GeneralDirichletSeries.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le`
* Section 2, Lemma 2.7 (`\label{projlemma}`, `main.tex:436-444`): `projAlpha`,
  `existsUnique_orthog_decomp`, `orthog_decomp_eq`, `two_mul_projAlpha_ofReal`,
  `two_mul_projAlpha_eq_two_mul_re`, `projAlpha_sq_add_sq`
* Section 2, Lemma 2.8 (`\label{Trig}`, `main.tex:456-464`) and Section 7 (`main.tex:912-924`):
  `abs_integral_sin_mul_sin_le`, `integral_sin_sq_ge`,
  `GeneralDirichletSeries.exists_sum_log_lam_rpow_bound`

## Formalization Notes

None.
-/

public section

open Complex Filter Set Topology

namespace Papers.arxiv_2411_08364

/-! ### Littlewood's Rectangle Formula -/

/-- If $f : \mathbb{C} \to \mathbb{C}$ is continuous and non-vanishing along the bottom, top, and
right edges of the rectangle $[\sigma_l, \sigma_r] \times [T_1, T_2]$, then there exist continuous
argument lifts $\theta_{\mathrm{bot}}, \theta_{\mathrm{top}}, \theta_{\mathrm{right}}$ along these
three edges that match at both right corners $(\sigma_r, T_1)$ and $(\sigma_r, T_2)$. -/
theorem exists_three_edge_argLift {f : ℂ → ℂ} {σ_l σ_r T₁ T₂ : ℝ}
    (hσ : σ_l ≤ σ_r) (hT : T₁ ≤ T₂)
    (hf_bot : ContinuousOn (fun σ : ℝ ↦ f ((σ : ℂ) + (T₁ : ℂ) * I)) (Icc σ_l σ_r))
    (hf_top : ContinuousOn (fun σ : ℝ ↦ f ((σ : ℂ) + (T₂ : ℂ) * I)) (Icc σ_l σ_r))
    (hf_right : ContinuousOn (fun t : ℝ ↦ f ((σ_r : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂))
    (hbot_nz : ∀ σ ∈ Icc σ_l σ_r, f ((σ : ℂ) + (T₁ : ℂ) * I) ≠ 0)
    (htop_nz : ∀ σ ∈ Icc σ_l σ_r, f ((σ : ℂ) + (T₂ : ℂ) * I) ≠ 0)
    (hright_nz : ∀ t ∈ Icc T₁ T₂, f ((σ_r : ℂ) + (t : ℂ) * I) ≠ 0) :
    ∃ θ_bot θ_top θ_right : ℝ → ℝ,
      Complex.IsArgLift (fun σ ↦ f ((σ : ℂ) + (T₁ : ℂ) * I)) σ_l σ_r θ_bot ∧
      Complex.IsArgLift (fun σ ↦ f ((σ : ℂ) + (T₂ : ℂ) * I)) σ_l σ_r θ_top ∧
      Complex.IsArgLift (fun t ↦ f ((σ_r : ℂ) + (t : ℂ) * I)) T₁ T₂ θ_right ∧
      θ_bot σ_r = θ_right T₁ ∧ θ_top σ_r = θ_right T₂ := by
  obtain ⟨θ_b0, hb0⟩ := Complex.exists_isArgLift hσ hf_bot hbot_nz
  obtain ⟨θ_t0, ht0⟩ := Complex.exists_isArgLift hσ hf_top htop_nz
  obtain ⟨θ_r, hr⟩ := Complex.exists_isArgLift hT hf_right hright_nz
  have h_shift : ∀ {T : ℝ} {θ₀ : ℝ → ℝ},
      Complex.IsArgLift (fun σ ↦ f ((σ : ℂ) + (T : ℂ) * I)) σ_l σ_r θ₀ →
      (∀ σ ∈ Icc σ_l σ_r, f ((σ : ℂ) + (T : ℂ) * I) ≠ 0) →
      T ∈ Icc T₁ T₂ →
      Complex.IsArgLift (fun σ ↦ f ((σ : ℂ) + (T : ℂ) * I)) σ_l σ_r
        (fun σ ↦ θ₀ σ + (θ_r T - θ₀ σ_r)) := by
    intro T θ₀ hθ₀ hT_nz hT_mem
    have hc1 := hθ₀.2 σ_r (right_mem_Icc.mpr hσ)
    have hc2 := hr.2 T hT_mem
    have hne_pt : f ((σ_r : ℂ) + (T : ℂ) * I) ≠ 0 := hT_nz σ_r (right_mem_Icc.mpr hσ)
    have hnorm_ne : ((‖f ((σ_r : ℂ) + (T : ℂ) * I)‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne_pt)
    have hexp_eq : Complex.exp ((θ₀ σ_r : ℂ) * I) = Complex.exp ((θ_r T : ℂ) * I) :=
      mul_left_cancel₀ hnorm_ne (hc1.symm.trans hc2)
    have hexp_one : Complex.exp (((θ_r T - θ₀ σ_r : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp_eq,
        div_self (Complex.exp_ne_zero _)]
    exact (hθ₀.add_const (θ_r T - θ₀ σ_r)).congr fun _ _ ↦ by rw [hexp_one, mul_one]
  refine ⟨fun σ ↦ θ_b0 σ + (θ_r T₁ - θ_b0 σ_r),
    fun σ ↦ θ_t0 σ + (θ_r T₂ - θ_t0 σ_r), θ_r,
    h_shift hb0 hbot_nz (left_mem_Icc.mpr hT),
    h_shift ht0 htop_nz (right_mem_Icc.mpr hT), hr, by ring, by ring⟩

/-- **Littlewood's rectangle formula**: if $f : \mathbb{C} \to \mathbb{C}$ is analytic on an open
set $U$ containing the rectangle $R = [\sigma_l, \sigma_r] \times [T_1, T_2]$ ($\sigma_l \le
\sigma_r$, $T_1 \le T_2$), non-vanishing on the bottom, top, and right edges, and admits
continuous argument lifts $\theta_{\mathrm{bot}}$, $\theta_{\mathrm{top}}$,
$\theta_{\mathrm{right}}$ along those edges agreeing at the two right corners, then
$$2\pi \sum_{\rho \in R} \mathrm{ord}_\rho(f)\,(\mathrm{Re}(\rho) - \sigma_l)
  = \int_{T_1}^{T_2} \bigl(\log |f(\sigma_l + it)| - \log |f(\sigma_r + it)|\bigr)\,dt
    + \int_{\sigma_l}^{\sigma_r} \bigl(\theta_{\mathrm{top}}(\sigma)
      - \theta_{\mathrm{bot}}(\sigma)\bigr)\,d\sigma.$$ -/
theorem littlewood_lemma_rectangle {f : ℂ → ℂ} {U : Set ℂ} {σ_l σ_r T₁ T₂ : ℝ}
    (hσ : σ_l ≤ σ_r) (hT : T₁ ≤ T₂) (hU : IsOpen U)
    (hRU : Rectangle ((σ_l : ℂ) + (T₁ : ℂ) * I) ((σ_r : ℂ) + (T₂ : ℂ) * I) ⊆ U)
    (hf : AnalyticOnNhd ℂ f U)
    (hbot_nz : ∀ σ ∈ Icc σ_l σ_r, f ((σ : ℂ) + (T₁ : ℂ) * I) ≠ 0)
    (htop_nz : ∀ σ ∈ Icc σ_l σ_r, f ((σ : ℂ) + (T₂ : ℂ) * I) ≠ 0)
    (hright_nz : ∀ t ∈ Icc T₁ T₂, f ((σ_r : ℂ) + (t : ℂ) * I) ≠ 0)
    {θ_bot θ_top θ_right : ℝ → ℝ}
    (h_bot : Complex.IsArgLift (fun σ ↦ f ((σ : ℂ) + (T₁ : ℂ) * I)) σ_l σ_r θ_bot)
    (h_top : Complex.IsArgLift (fun σ ↦ f ((σ : ℂ) + (T₂ : ℂ) * I)) σ_l σ_r θ_top)
    (h_right : Complex.IsArgLift (fun t ↦ f ((σ_r : ℂ) + (t : ℂ) * I)) T₁ T₂ θ_right)
    (h_bot_right : θ_bot σ_r = θ_right T₁)
    (h_top_right : θ_top σ_r = θ_right T₂) :
    2 * Real.pi *
        (∑ᶠ ρ ∈ Rectangle ((σ_l : ℂ) + (T₁ : ℂ) * I) ((σ_r : ℂ) + (T₂ : ℂ) * I),
          (analyticOrderNatAt f ρ : ℝ) * (ρ.re - σ_l)) =
      (∫ t : ℝ in T₁..T₂,
        Real.log ‖f ((σ_l : ℂ) + (t : ℂ) * I)‖ - Real.log ‖f ((σ_r : ℂ) + (t : ℂ) * I)‖) +
      (∫ σ : ℝ in σ_l..σ_r, θ_top σ - θ_bot σ) := by
  let z : ℂ := (σ_l : ℂ) + (T₁ : ℂ) * I
  let w : ℂ := (σ_r : ℂ) + (T₂ : ℂ) * I
  have hz_re : z.re = σ_l := by simp [z]
  have hz_im : z.im = T₁ := by simp [z]
  have hw_re : w.re = σ_r := by simp [w]
  have hw_im : w.im = T₂ := by simp [w]
  have h := Complex.littlewood_rectangle (f := f) (U := U) (z := z) (w := w)
    (by simpa [hz_re, hw_re] using hσ) (by simpa [hz_im, hw_im] using hT) hU hRU hf
    (by simpa [hz_re, hw_re, hz_im] using hbot_nz)
    (by simpa [hz_re, hw_re, hw_im] using htop_nz)
    (by simpa [hz_im, hw_im, hw_re] using hright_nz)
    (by simpa [hz_re, hw_re, hz_im] using h_bot)
    (by simpa [hz_re, hw_re, hw_im] using h_top)
    (by simpa [hz_im, hw_im, hw_re] using h_right)
    (by simpa [hw_re, hz_im] using h_bot_right)
    (by simpa [hw_re, hw_im] using h_top_right)
  simpa only [hz_re, hz_im, hw_re, hw_im] using h

/-! ### Dirichlet Polynomial Growth, Tail, and Zero-Finiteness Bounds -/

namespace GeneralDirichletSeries

private lemma lam_le_rpow (d : GeneralDirichletSeries) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ {N n : ℕ}, 1 ≤ N → 1 ≤ n → n ≤ N → d.lam n ≤ (N : ℝ) ^ μ := by
  obtain ⟨C_l, d_l, hC_l, hd_l, hbd_l⟩ := d.lam_poly_growth
  let k_l : ℝ := Real.log (max 1 C_l) / Real.log 2
  have hk_l : 0 ≤ k_l :=
    div_nonneg (Real.log_nonneg (le_max_left 1 C_l)) (Real.log_pos one_lt_two).le
  refine ⟨k_l + d_l + 1, by linarith, fun {N n} hN hn1 hnN ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hn_eq : n = 1 := le_antisymm hnN hn1
    subst hn_eq
    simp [d.lam_one]
  · have hN2_nat : 2 ≤ N := hN2
    have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2_nat
    have hC_le_two : C_l ≤ (2 : ℝ) ^ k_l := by
      have hmax_pos : 0 < max 1 C_l := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_l)
      have h2log : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      calc C_l ≤ max 1 C_l := le_max_right 1 C_l
        _ = Real.exp (Real.log (max 1 C_l)) := (Real.exp_log hmax_pos).symm
        _ = Real.exp (Real.log 2 * k_l) := by
            congr 1; dsimp [k_l]; field_simp [h2log]
        _ = (2 : ℝ) ^ k_l := (Real.rpow_def_of_pos zero_lt_two k_l).symm
    have h2_le_N : (2 : ℝ) ^ k_l ≤ (N : ℝ) ^ k_l :=
      Real.rpow_le_rpow zero_le_two hN2_real hk_l
    have hn_le_N : (n : ℝ) ^ d_l ≤ (N : ℝ) ^ d_l :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN) hd_l
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc d.lam n ≤ C_l * (n : ℝ) ^ d_l := hbd_l n hn1
      _ ≤ (N : ℝ) ^ k_l * (N : ℝ) ^ d_l :=
          mul_le_mul (hC_le_two.trans h2_le_N) hn_le_N (by positivity) (by positivity)
      _ = (N : ℝ) ^ (k_l + d_l) := (Real.rpow_add (by positivity) k_l d_l).symm
      _ ≤ (N : ℝ) ^ (k_l + d_l + 1) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

private lemma norm_F_le_of_lam_bound (d : GeneralDirichletSeries)
    {C_a d_a μ : ℝ} (hC_a : 0 < C_a) (hd_a : 0 ≤ d_a)
    (hbd_a : ∀ n : ℕ, 1 ≤ n → ‖d.a n‖ ≤ C_a * (n : ℝ) ^ d_a)
    (hbd_lam : ∀ {N n : ℕ}, 1 ≤ N → 1 ≤ n → n ≤ N → d.lam n ≤ (N : ℝ) ^ μ)
    {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    ‖d.F N w‖ ≤ C_a * (N : ℝ) ^ (μ * |w.re| + (d_a + 1)) := by
  rw [d.F_def]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖d.a n * (d.lam n : ℂ) ^ (-w)‖ ≤ C_a * (N : ℝ) ^ d_a * (N : ℝ) ^ (μ * |w.re|) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hlam_pos : 0 < d.lam n := d.lam_pos hn1
    have hcpow : ‖(d.lam n : ℂ) ^ (-w)‖ = (d.lam n) ^ (-w.re) := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hlam_pos (-w)
    have hrpow : (d.lam n) ^ (-w.re) ≤ (N : ℝ) ^ (μ * |w.re|) := by
      calc (d.lam n) ^ (-w.re)
          ≤ (d.lam n) ^ |w.re| :=
            Real.rpow_le_rpow_of_exponent_le (d.one_le_lam hn1) (neg_le_abs w.re)
        _ ≤ ((N : ℝ) ^ μ) ^ |w.re| :=
            Real.rpow_le_rpow hlam_pos.le (hbd_lam hN hn1 hnN) (abs_nonneg w.re)
        _ = (N : ℝ) ^ (μ * |w.re|) :=
            (Real.rpow_mul (Nat.cast_nonneg N) μ |w.re|).symm
    have ha_le : ‖d.a n‖ ≤ C_a * (N : ℝ) ^ d_a :=
      (hbd_a n hn1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN) hd_a) hC_a.le)
    rw [norm_mul, hcpow]
    exact mul_le_mul ha_le hrpow (by positivity) (by positivity)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc]
    have : N + 1 - 1 = N := by omega
    rw [this]
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  calc ‖∑ n ∈ Finset.Icc 1 N, d.a n * (d.lam n : ℂ) ^ (-w)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖d.a n * (d.lam n : ℂ) ^ (-w)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (C_a * (N : ℝ) ^ d_a * (N : ℝ) ^ (μ * |w.re|)) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) * (C_a * (N : ℝ) ^ d_a * (N : ℝ) ^ (μ * |w.re|)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = C_a * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ d_a * (N : ℝ) ^ (μ * |w.re|)) := by
        rw [Real.rpow_one]; ring
    _ = C_a * (N : ℝ) ^ (μ * |w.re| + (d_a + 1)) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        congr 2; ring

/-- Polynomial-in-$N$ growth bound for the truncated Dirichlet polynomial $F_N$: there exist
constants $C, \mu, \nu > 0$ such that for all $N \ge 1$ and $s \in \mathbb{C}$, both $|F_N(s)|$
and $|F_N(\delta - s)|$ are bounded by $C N^{\mu |\mathrm{Re}(s)| + \nu}$. -/
theorem exists_norm_F_rpow_bound (d : GeneralDirichletSeries) :
    ∃ C μ ν : ℝ, 0 < C ∧ 0 < μ ∧ 0 < ν ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
        ‖d.F N s‖ ≤ C * (N : ℝ) ^ (μ * |s.re| + ν) ∧
        ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C * (N : ℝ) ^ (μ * |s.re| + ν) := by
  obtain ⟨C_a, d_a, hC_a, hd_a, hbd_a⟩ := d.a_poly_growth
  obtain ⟨μ, hμ, hbd_lam⟩ := d.lam_le_rpow
  let ν : ℝ := d_a + 1 + μ * |d.δ|
  refine ⟨C_a, μ, ν, hC_a, hμ, by positivity, fun N hN s ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  constructor
  · refine (d.norm_F_le_of_lam_bound hC_a hd_a hbd_a hbd_lam hN s).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) hC_a.le
    have : 0 ≤ μ * |d.δ| := by positivity
    dsimp [ν]; linarith
  · refine (d.norm_F_le_of_lam_bound hC_a hd_a hbd_a hbd_lam hN ((d.δ : ℂ) - s)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) hC_a.le
    have hre : (((d.δ : ℂ) - s).re) = d.δ - s.re := by simp
    have habs : |d.δ - s.re| ≤ |d.δ| + |s.re| := by
      simpa [sub_eq_add_neg] using abs_add_le d.δ (-s.re)
    rw [hre]; dsimp [ν]; nlinarith

private lemma F_sub_a_one_eq_sum_Icc_two (d : GeneralDirichletSeries) {N : ℕ} (hN : 1 ≤ N)
    (s : ℂ) :
    d.F N s - d.a 1 = ∑ n ∈ Finset.Icc 2 N, d.a n * (d.lam n : ℂ) ^ (-s) := by
  rw [d.F_def, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩),
    d.lam_one, Complex.ofReal_one, Complex.one_cpow, mul_one, add_sub_cancel_left]
  rw [show (Finset.Icc 1 N).erase 1 = Finset.Icc 2 N by
    ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega]

private lemma sum_Icc_norm_a_mul_lam_le_tsum (d : GeneralDirichletSeries) {σ₀ : ℝ}
    (hsum : Summable (fun k : ℕ ↦ ‖d.a (k + 1)‖ * (d.lam (k + 1)) ^ (-σ₀)))
    (m N : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc m N, ‖d.a n‖ * (d.lam n) ^ (-σ₀) ≤
      ∑' k : ℕ, ‖d.a (k + 1)‖ * (d.lam (k + 1)) ^ (-σ₀) := by
  let S : Finset ℕ := (Finset.Icc m N).image (fun n ↦ n - 1)
  have hmap : ∑ n ∈ Finset.Icc m N, ‖d.a n‖ * (d.lam n) ^ (-σ₀) =
      ∑ k ∈ S, ‖d.a (k + 1)‖ * (d.lam (k + 1)) ^ (-σ₀) := by
    dsimp [S]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := hm.trans (Finset.mem_Icc.mp hn).1
      rw [show n - 1 + 1 = n by omega]
    · intro x hx y hy hxy
      dsimp only at hxy; rw [Finset.mem_coe, Finset.mem_Icc] at hx hy; omega
  rw [hmap]
  exact hsum.sum_le_tsum S (fun k _ ↦ by
    have : 0 < d.lam (k + 1) := d.lam_pos (Nat.succ_pos k); positivity)

private lemma sum_Icc_norm_a_mul_lam_rpow_le (d : GeneralDirichletSeries)
    (m N : ℕ) (hm : 1 ≤ m) {σ₀ : ℝ}
    (hsum : Summable (fun k : ℕ ↦ ‖d.a (k + 1)‖ * (d.lam (k + 1)) ^ (-σ₀)))
    {s : ℂ} (hs : σ₀ ≤ s.re) :
    ∑ n ∈ Finset.Icc m N, ‖d.a n‖ * (d.lam n) ^ (-s.re) ≤
      (d.lam m) ^ (σ₀ - s.re) * ∑' k : ℕ, ‖d.a (k + 1)‖ * (d.lam (k + 1)) ^ (-σ₀) := by
  have hm_pos : 0 < d.lam m := d.lam_pos hm
  have hterm : ∀ n ∈ Finset.Icc m N,
      ‖d.a n‖ * (d.lam n) ^ (-s.re) ≤
        (d.lam m) ^ (σ₀ - s.re) * (‖d.a n‖ * (d.lam n) ^ (-σ₀)) := by
    intro n hn
    have hmn : m ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1 : 1 ≤ n := hm.trans hmn
    have hn_pos : 0 < d.lam n := d.lam_pos hn1
    have hlam_le : d.lam m ≤ d.lam n := d.lam_strictMono.monotoneOn hm hn1 hmn
    have hrpow : (d.lam n) ^ (-s.re) ≤ (d.lam m) ^ (σ₀ - s.re) * (d.lam n) ^ (-σ₀) := by
      have hle : (d.lam n) ^ (σ₀ - s.re) ≤ (d.lam m) ^ (σ₀ - s.re) :=
        Real.rpow_le_rpow_of_nonpos hm_pos hlam_le (by linarith)
      calc (d.lam n) ^ (-s.re)
          = (d.lam n) ^ ((σ₀ - s.re) + (-σ₀)) := by congr 1; ring
        _ = (d.lam n) ^ (σ₀ - s.re) * (d.lam n) ^ (-σ₀) := Real.rpow_add hn_pos _ _
        _ ≤ (d.lam m) ^ (σ₀ - s.re) * (d.lam n) ^ (-σ₀) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
    calc ‖d.a n‖ * (d.lam n) ^ (-s.re)
        ≤ ‖d.a n‖ * ((d.lam m) ^ (σ₀ - s.re) * (d.lam n) ^ (-σ₀)) :=
          mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
      _ = (d.lam m) ^ (σ₀ - s.re) * (‖d.a n‖ * (d.lam n) ^ (-σ₀)) := by ring
  have htsum := d.sum_Icc_norm_a_mul_lam_le_tsum hsum m N hm
  calc ∑ n ∈ Finset.Icc m N, ‖d.a n‖ * (d.lam n) ^ (-s.re)
      ≤ ∑ n ∈ Finset.Icc m N, (d.lam m) ^ (σ₀ - s.re) * (‖d.a n‖ * (d.lam n) ^ (-σ₀)) :=
        Finset.sum_le_sum hterm
    _ = (d.lam m) ^ (σ₀ - s.re) * ∑ n ∈ Finset.Icc m N, ‖d.a n‖ * (d.lam n) ^ (-σ₀) := by
        rw [← Finset.mul_sum]
    _ ≤ (d.lam m) ^ (σ₀ - s.re) * ∑' k : ℕ, ‖d.a (k + 1)‖ * (d.lam (k + 1)) ^ (-σ₀) :=
        mul_le_mul_of_nonneg_left htsum (by positivity)

/-- Uniform right-half-plane tail bound for $F_N(s) - a_1$: there exist $\sigma_0 \in \mathbb{R}$
and $C > 0$ such that for all $N \ge 1$ and $s \in \mathbb{C}$ with $\mathrm{Re}(s) \ge \sigma_0$,
$|F_N(s) - a_1| \le C \lambda_2^{-\mathrm{Re}(s)}$. -/
theorem exists_norm_F_sub_a_one_le (d : GeneralDirichletSeries) :
    ∃ σ₀ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, σ₀ ≤ s.re →
        ‖d.F N s - d.a 1‖ ≤ C * (d.lam 2) ^ (-s.re) := by
  obtain ⟨σ₀, hsum⟩ := d.exists_absConv
  let M : ℝ := ∑' k : ℕ, ‖d.a (k + 1)‖ * (d.lam (k + 1)) ^ (-σ₀)
  have hM : 0 ≤ M := tsum_nonneg fun k ↦ by
    have : 0 < d.lam (k + 1) := d.lam_pos (Nat.succ_pos k)
    positivity
  have hlam2 : 0 < d.lam 2 := d.lam_pos (by norm_num)
  refine ⟨σ₀, (d.lam 2) ^ σ₀ * M + 1, by positivity, fun N hN s hs ↦ ?_⟩
  rw [d.F_sub_a_one_eq_sum_Icc_two hN s]
  have hsum_le : ∑ n ∈ Finset.Icc 2 N, ‖d.a n * (d.lam n : ℂ) ^ (-s)‖ ≤
      (d.lam 2) ^ (σ₀ - s.re) * M := by
    have hcongr : ∑ n ∈ Finset.Icc 2 N, ‖d.a n * (d.lam n : ℂ) ^ (-s)‖ =
        ∑ n ∈ Finset.Icc 2 N, ‖d.a n‖ * (d.lam n) ^ (-s.re) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hpos : 0 < d.lam n := d.lam_pos (by have := (Finset.mem_Icc.mp hn).1; omega)
      rw [norm_mul, show ‖(d.lam n : ℂ) ^ (-s)‖ = (d.lam n) ^ (-s.re) by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos (-s)]
    rw [hcongr]
    exact d.sum_Icc_norm_a_mul_lam_rpow_le 2 N (by norm_num) hsum hs
  have hsplit : (d.lam 2) ^ (σ₀ - s.re) = (d.lam 2) ^ σ₀ * (d.lam 2) ^ (-s.re) := by
    rw [sub_eq_add_neg, Real.rpow_add hlam2]
  have hpos : 0 < (d.lam 2) ^ (-s.re) := Real.rpow_pos_of_pos hlam2 (-s.re)
  calc ‖∑ n ∈ Finset.Icc 2 N, d.a n * (d.lam n : ℂ) ^ (-s)‖
      ≤ ∑ n ∈ Finset.Icc 2 N, ‖d.a n * (d.lam n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ (d.lam 2) ^ σ₀ * (d.lam 2) ^ (-s.re) * M := hsplit ▸ hsum_le
    _ ≤ ((d.lam 2) ^ σ₀ * M + 1) * (d.lam 2) ^ (-s.re) := by nlinarith

/-- Second-order uniform right-half-plane tail bound: there exist $\sigma_0 \in \mathbb{R}$ and
$C > 0$ such that for all $N \ge 2$ and $s \in \mathbb{C}$ with $\mathrm{Re}(s) \ge \sigma_0$,
$|(F_N(s) - a_1)\lambda_2^s - a_2| \le C (\lambda_3 / \lambda_2)^{-\mathrm{Re}(s)}$. -/
theorem exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le (d : GeneralDirichletSeries) :
    ∃ σ₀ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ s : ℂ, σ₀ ≤ s.re →
        ‖(d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2‖ ≤
          C * (d.lam 3 / d.lam 2) ^ (-s.re) := by
  obtain ⟨σ₀, hsum⟩ := d.exists_absConv
  let M : ℝ := ∑' k : ℕ, ‖d.a (k + 1)‖ * (d.lam (k + 1)) ^ (-σ₀)
  have hM : 0 ≤ M := tsum_nonneg fun k ↦ by
    have : 0 < d.lam (k + 1) := d.lam_pos (Nat.succ_pos k)
    positivity
  have hlam2 : 0 < d.lam 2 := d.lam_pos (by norm_num)
  have hlam3 : 0 < d.lam 3 := d.lam_pos (by norm_num)
  refine ⟨σ₀, (d.lam 3) ^ σ₀ * M + 1, by positivity, fun N hN s hs ↦ ?_⟩
  have hrem : (d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2 =
      ∑ n ∈ Finset.Icc 3 N, d.a n * (d.lam n : ℂ) ^ (-s) * (d.lam 2 : ℂ) ^ s := by
    rw [d.F_sub_a_one_eq_sum_Icc_two (by omega : 1 ≤ N) s]
    have h2 : (2 : ℕ) ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    rw [← Finset.add_sum_erase _ _ h2, add_mul, Finset.sum_mul]
    have hcancel : d.a 2 * (d.lam 2 : ℂ) ^ (-s) * (d.lam 2 : ℂ) ^ s = d.a 2 := by
      rw [mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlam2.ne'),
        neg_add_cancel, Complex.cpow_zero, mul_one]
    have herase : (Finset.Icc 2 N).erase 2 = Finset.Icc 3 N := by
      ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hcancel, herase, add_sub_cancel_left]
  rw [hrem]
  have hcongr : ∑ n ∈ Finset.Icc 3 N, ‖d.a n * (d.lam n : ℂ) ^ (-s) * (d.lam 2 : ℂ) ^ s‖ =
      (d.lam 2) ^ s.re * ∑ n ∈ Finset.Icc 3 N, ‖d.a n‖ * (d.lam n) ^ (-s.re) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hpos : 0 < d.lam n := d.lam_pos (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [norm_mul, norm_mul, show ‖(d.lam n : ℂ) ^ (-s)‖ = (d.lam n) ^ (-s.re) by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos (-s),
      Complex.norm_cpow_eq_rpow_re_of_pos hlam2 s]
    ring
  have hsum_le := d.sum_Icc_norm_a_mul_lam_rpow_le 3 N (by norm_num) hsum hs
  have hsplit : (d.lam 2) ^ s.re * (d.lam 3) ^ (σ₀ - s.re) =
      (d.lam 3) ^ σ₀ * (d.lam 3 / d.lam 2) ^ (-s.re) := by
    rw [sub_eq_add_neg, Real.rpow_add hlam3, Real.div_rpow hlam3.le hlam2.le (-s.re),
      Real.rpow_neg hlam2.le, div_inv_eq_mul]
    ring
  have hpos : 0 < (d.lam 3 / d.lam 2) ^ (-s.re) :=
    Real.rpow_pos_of_pos (div_pos hlam3 hlam2) (-s.re)
  calc ‖∑ n ∈ Finset.Icc 3 N, d.a n * (d.lam n : ℂ) ^ (-s) * (d.lam 2 : ℂ) ^ s‖
      ≤ ∑ n ∈ Finset.Icc 3 N, ‖d.a n * (d.lam n : ℂ) ^ (-s) * (d.lam 2 : ℂ) ^ s‖ :=
        norm_sum_le _ _
    _ = (d.lam 2) ^ s.re * ∑ n ∈ Finset.Icc 3 N, ‖d.a n‖ * (d.lam n) ^ (-s.re) := hcongr
    _ ≤ (d.lam 2) ^ s.re * ((d.lam 3) ^ (σ₀ - s.re) * M) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (d.lam 3) ^ σ₀ * (d.lam 3 / d.lam 2) ^ (-s.re) * M := by rw [← mul_assoc, hsplit]
    _ ≤ ((d.lam 3) ^ σ₀ * M + 1) * (d.lam 3 / d.lam 2) ^ (-s.re) := by nlinarith

/-- Polynomial-in-$N$ upper bound for the weighted logarithmic frequency sum: there exist
constants $C, \nu > 0$ such that for all $N \ge 1$,
$\sum_{n=1}^N |a_n|\,\lambda_n^{-\delta/2} \log \lambda_n \le C N^\nu$. -/
theorem exists_sum_log_lam_rpow_bound (d : GeneralDirichletSeries) :
    ∃ C ν : ℝ, 0 < C ∧ 0 < ν ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∑ n ∈ Finset.Icc 1 N, ‖d.a n‖ * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n) ≤
          C * (N : ℝ) ^ ν := by
  obtain ⟨C_a, d_a, hC_a, hd_a, hbd_a⟩ := d.a_poly_growth
  obtain ⟨μ, hμ, hbd_lam⟩ := d.lam_le_rpow
  let ν : ℝ := d_a + μ * |d.δ / 2| + μ + 1
  refine ⟨C_a, ν, hC_a, by positivity, fun N hN ↦ ?_⟩
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖d.a n‖ * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n) ≤
        C_a * (N : ℝ) ^ d_a * (N : ℝ) ^ (μ * |d.δ / 2|) * (N : ℝ) ^ μ := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hlam_pos : 0 < d.lam n := d.lam_pos hn1
    have hlam_ge : 1 ≤ d.lam n := d.one_le_lam hn1
    have hlam_le : d.lam n ≤ (N : ℝ) ^ μ := hbd_lam hN hn1 hnN
    have ha_le : ‖d.a n‖ ≤ C_a * (N : ℝ) ^ d_a :=
      (hbd_a n hn1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN) hd_a) hC_a.le)
    have hrpow_le : (d.lam n) ^ (-d.δ / 2) ≤ (N : ℝ) ^ (μ * |d.δ / 2|) := by
      have hexp : -d.δ / 2 ≤ |d.δ / 2| := by simpa [neg_div] using neg_le_abs (d.δ / 2)
      calc (d.lam n) ^ (-d.δ / 2)
          ≤ (d.lam n) ^ |d.δ / 2| := Real.rpow_le_rpow_of_exponent_le hlam_ge hexp
        _ ≤ ((N : ℝ) ^ μ) ^ |d.δ / 2| := Real.rpow_le_rpow hlam_pos.le hlam_le (abs_nonneg _)
        _ = (N : ℝ) ^ (μ * |d.δ / 2|) := (Real.rpow_mul (Nat.cast_nonneg N) μ |d.δ / 2|).symm
    have hlog_le : Real.log (d.lam n) ≤ (N : ℝ) ^ μ := by
      have h1 := Real.log_le_sub_one_of_pos hlam_pos
      linarith
    exact mul_le_mul (mul_le_mul ha_le hrpow_le (by positivity) (by positivity))
      hlog_le (Real.log_nonneg hlam_ge) (by positivity)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc, show N + 1 - 1 = N by omega]
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  calc ∑ n ∈ Finset.Icc 1 N, ‖d.a n‖ * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n)
      ≤ ∑ _n ∈ Finset.Icc 1 N,
          (C_a * (N : ℝ) ^ d_a * (N : ℝ) ^ (μ * |d.δ / 2|) * (N : ℝ) ^ μ) :=
        Finset.sum_le_sum hterm
    _ = C_a * ((N : ℝ) ^ d_a * (N : ℝ) ^ (μ * |d.δ / 2|) * (N : ℝ) ^ μ * (N : ℝ) ^ (1 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, Real.rpow_one]; ring
    _ = C_a * (N : ℝ) ^ ν := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]

/-- Finiteness of zeros of $h_N(s) = \zeta_N(s) - a$ in any compact subset $K$ of the upper
half-plane whenever $h_N$ is nonzero at some point $s_0$ of the upper half-plane. -/
theorem finite_zeros_h_of_isCompact (d : GeneralDirichletSeries) {N : ℕ} {a : ℂ}
    {s₀ : ℂ} (hs₀ : 0 < s₀.im) (hne0 : d.h N a s₀ ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {s : ℂ | 0 < s.im}) :
    {s ∈ K | d.h N a s = 0}.Finite := by
  have hconv : Convex ℝ {s : ℂ | 0 < s.im} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, add_im, smul_im, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simpa using hy
    · have : 0 ≤ v * y.im := mul_nonneg hv hy.le
      have : 0 < u * x.im := mul_pos hu_pos hx
      linarith
  exact AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact
    (d.analyticOnNhd_h_upperHalfPlane N a) hconv.isPreconnected hs₀ hne0 hK hKU

end GeneralDirichletSeries

/-! ### Explicit Growth Bounds for the Riemann Zeta Specialization -/

private lemma riemannZetaSeries_norm_F_le_aux {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    ‖riemannZetaSeries.F N w‖ ≤ (N : ℝ) ^ (|w.re| + 1) := by
  rw [GeneralDirichletSeries.F_def]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖riemannZetaSeries.a n * (riemannZetaSeries.lam n : ℂ) ^ (-w)‖ ≤ (N : ℝ) ^ |w.re| := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
    rw [riemannZetaSeries_a, riemannZetaSeries_lam, one_mul, show ‖((n : ℝ) : ℂ) ^ (-w)‖ =
      (n : ℝ) ^ (-w.re) by simpa using Complex.norm_cpow_eq_rpow_re_of_pos hn_pos (-w)]
    calc (n : ℝ) ^ (-w.re)
        ≤ (n : ℝ) ^ |w.re| :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (neg_le_abs _)
      _ ≤ (N : ℝ) ^ |w.re| := Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnN) (abs_nonneg _)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc, show N + 1 - 1 = N by omega]
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  calc ‖∑ n ∈ Finset.Icc 1 N, riemannZetaSeries.a n * (riemannZetaSeries.lam n : ℂ) ^ (-w)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖riemannZetaSeries.a n * (riemannZetaSeries.lam n : ℂ) ^ (-w)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) ^ |w.re| := Finset.sum_le_sum hterm
    _ = (N : ℝ) ^ |w.re| * (N : ℝ) ^ (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, Real.rpow_one, mul_comm]
    _ = (N : ℝ) ^ (|w.re| + 1) := (Real.rpow_add hN_pos |w.re| 1).symm

/-- Explicit $\mu = 1$ growth bound for the partial Dirichlet sum $F_N(s) = \sum_{n=1}^N n^{-s}$ of
`riemannZetaSeries`: for all $N \ge 1$ and $s \in \mathbb{C}$,
$|F_N(s)| \le N^{|\mathrm{Re}(s)| + 1}$ and $|F_N(1 - s)| \le N^{|\mathrm{Re}(s)| + 2}$. -/
theorem riemannZetaSeries_norm_F_le {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    ‖riemannZetaSeries.F N s‖ ≤ (N : ℝ) ^ (|s.re| + 1) ∧
    ‖riemannZetaSeries.F N ((1 : ℂ) - s)‖ ≤ (N : ℝ) ^ (|s.re| + 2) := by
  refine ⟨riemannZetaSeries_norm_F_le_aux hN s,
    (riemannZetaSeries_norm_F_le_aux hN ((1 : ℂ) - s)).trans ?_⟩
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ?_
  have hre : ((1 : ℂ) - s).re = 1 - s.re := by simp
  have habs : |1 - s.re| ≤ 1 + |s.re| := by
    simpa [sub_eq_add_neg] using abs_add_le (1 : ℝ) (-s.re)
  rw [hre]; linarith

private lemma sum_Icc_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      set u : ℝ := Real.sqrt (m : ℝ)
      set v : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ)
      have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
      have hu2 : u ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hv2 : v ^ 2 = (m : ℝ) + 1 := by
        dsimp [v]; rw [Real.sq_sqrt (Nat.cast_nonneg (m + 1)), Nat.cast_add, Nat.cast_one]
      rw [inv_le_iff_one_le_mul₀ hv_pos]
      nlinarith [sq_nonneg (v - u)]
    linarith

/-- Explicit logarithmic sum bound for `riemannZetaSeries`: for every $\nu > 1/2$, there exists
$C > 0$ such that $\sum_{n=1}^N n^{-1/2} \log n \le C N^\nu$ for all $N \ge 1$. -/
theorem exists_riemannZetaSeries_sum_log_lam_le {ν : ℝ} (hν : 1 / 2 < ν) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∑ n ∈ Finset.Icc 1 N,
          ‖riemannZetaSeries.a n‖ * (riemannZetaSeries.lam n) ^ (-riemannZetaSeries.δ / 2) *
            Real.log (riemannZetaSeries.lam n) ≤ C * (N : ℝ) ^ ν := by
  let ε : ℝ := ν - 1 / 2
  have hε : 0 < ε := sub_pos.mpr hν
  refine ⟨2 / ε, div_pos zero_lt_two hε, fun N hN ↦ ?_⟩
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖riemannZetaSeries.a n‖ * (riemannZetaSeries.lam n) ^ (-riemannZetaSeries.δ / 2) *
        Real.log (riemannZetaSeries.lam n) ≤ Real.log (N : ℝ) * (Real.sqrt (n : ℝ))⁻¹ := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
    rw [riemannZetaSeries_a, riemannZetaSeries_lam, riemannZetaSeries_δ, norm_one, one_mul,
      neg_div, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log hn_pos (by exact_mod_cast hnN)) (by positivity)
  have hlogN : Real.log (N : ℝ) ≤ (1 / ε) * (N : ℝ) ^ ε := by
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ε)
    rw [Real.log_rpow hN_pos ε] at h2
    rw [one_div_mul_eq_div, le_div_iff₀ hε, mul_comm]; linarith
  calc ∑ n ∈ Finset.Icc 1 N,
        ‖riemannZetaSeries.a n‖ * (riemannZetaSeries.lam n) ^ (-riemannZetaSeries.δ / 2) *
          Real.log (riemannZetaSeries.lam n)
      ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (N : ℝ) * (Real.sqrt (n : ℝ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = Real.log (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (Real.sqrt (n : ℝ))⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ Real.log (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le N) (Real.log_nonneg (by exact_mod_cast hN))
    _ ≤ ((1 / ε) * (N : ℝ) ^ ε) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [← Real.sqrt_eq_rpow]; exact mul_le_mul_of_nonneg_right hlogN (by positivity)
    _ = (2 / ε) * (N : ℝ) ^ ν := by
        rw [show (2 / ε) * (N : ℝ) ^ ν = (2 / ε) * ((N : ℝ) ^ ε * (N : ℝ) ^ (1 / 2 : ℝ)) by
          rw [← Real.rpow_add hN_pos]; congr 2; dsimp [ε]; ring]
        ring

/-! ### Orthogonal Projection Along $e^{i\alpha}$ -/

/-- The $\mathbb{R}$-linear orthogonal projection $\mathrm{proj}_\alpha : \mathbb{C} \to \mathbb{R}$
onto $e^{i\alpha}$, given by $\mathrm{proj}_\alpha(z) = \mathrm{Re}(z e^{-i\alpha})$. -/
noncomputable def projAlpha (α : ℝ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (z * Complex.exp (-(α : ℂ) * I)).re
  map_add' z w := by simp [add_mul]
  map_smul' c z := by simp [Complex.real_smul, mul_assoc]

theorem projAlpha_def (α : ℝ) (z : ℂ) :
    projAlpha α z = (z * Complex.exp (-(α : ℂ) * I)).re := by
  change (z * Complex.exp (-(α : ℂ) * I)).re = _; rfl

@[simp]
theorem projAlpha_apply (α : ℝ) (z : ℂ) :
    projAlpha α z = (z * Complex.exp (-(α : ℂ) * I)).re :=
  projAlpha_def α z

private lemma exp_add_pi_div_two_mul_I (α : ℝ) :
    Complex.exp (((α + Real.pi / 2 : ℝ) : ℂ) * I) = Complex.exp ((α : ℂ) * I) * I := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  congr 1
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero,
    ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, zero_add, one_mul]

private lemma projAlpha_add_pi_div_two (α : ℝ) (z : ℂ) :
    projAlpha (α + Real.pi / 2) z = (z * Complex.exp (-(α : ℂ) * I)).im := by
  rw [projAlpha_apply]
  have hexp : Complex.exp (-((α + Real.pi / 2 : ℝ) : ℂ) * I) =
      Complex.exp (-(α : ℂ) * I) * (-I) := by
    calc Complex.exp (-((α + Real.pi / 2 : ℝ) : ℂ) * I)
        = Complex.exp (-(((α + Real.pi / 2 : ℝ) : ℂ) * I)) := by ring_nf
      _ = (Complex.exp (((α + Real.pi / 2 : ℝ) : ℂ) * I))⁻¹ := Complex.exp_neg _
      _ = (Complex.exp ((α : ℂ) * I) * I)⁻¹ := by rw [exp_add_pi_div_two_mul_I]
      _ = Complex.exp (-((α : ℂ) * I)) * (-I) := by rw [mul_inv, ← Complex.exp_neg, inv_I]
      _ = Complex.exp (-(α : ℂ) * I) * (-I) := by ring_nf
  rw [hexp, ← mul_assoc]; simp

/-- Orthogonal decomposition of any $z \in \mathbb{C}$ along the orthonormal $\mathbb{R}$-basis
$(e^{i\alpha}, e^{i(\alpha + \pi/2)})$:
$z = (\mathrm{proj}_\alpha z) e^{i\alpha} +
(\mathrm{proj}_{\alpha + \pi/2} z) e^{i(\alpha + \pi/2)}$. -/
theorem orthog_decomp_eq (α : ℝ) (z : ℂ) :
    z = (projAlpha α z : ℂ) * Complex.exp ((α : ℂ) * I) +
      (projAlpha (α + Real.pi / 2) z : ℂ) * Complex.exp (((α + Real.pi / 2 : ℝ) : ℂ) * I) := by
  rw [projAlpha_apply, projAlpha_add_pi_div_two, exp_add_pi_div_two_mul_I]
  set w : ℂ := z * Complex.exp (-(α : ℂ) * I)
  have hexp_one : Complex.exp (-(α : ℂ) * I) * Complex.exp ((α : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, show -(α : ℂ) * I + (α : ℂ) * I = 0 by ring, Complex.exp_zero]
  calc z = (z * Complex.exp (-(α : ℂ) * I)) * Complex.exp ((α : ℂ) * I) := by
        rw [mul_assoc, hexp_one, mul_one]
    _ = ((w.re : ℂ) + (w.im : ℂ) * I) * Complex.exp ((α : ℂ) * I) := by rw [Complex.re_add_im w]
    _ = (w.re : ℂ) * Complex.exp ((α : ℂ) * I) +
          (w.im : ℂ) * (Complex.exp ((α : ℂ) * I) * I) := by ring

/-- Unique orthogonal decomposition of any $z \in \mathbb{C}$ as $x e^{i\alpha} +
y e^{i(\alpha + \pi/2)}$ with $(x, y) \in \mathbb{R}^2$. -/
theorem existsUnique_orthog_decomp (α : ℝ) (z : ℂ) :
    ∃! p : ℝ × ℝ,
      z = (p.1 : ℂ) * Complex.exp ((α : ℂ) * I) +
        (p.2 : ℂ) * Complex.exp (((α + Real.pi / 2 : ℝ) : ℂ) * I) := by
  refine ⟨(projAlpha α z, projAlpha (α + Real.pi / 2) z), orthog_decomp_eq α z, ?_⟩
  rintro ⟨x, y⟩ hxy
  have hexp_one : Complex.exp ((α : ℂ) * I) * Complex.exp (-(α : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, show (α : ℂ) * I + -(α : ℂ) * I = 0 by ring, Complex.exp_zero]
  have hmul : z * Complex.exp (-(α : ℂ) * I) = (x : ℂ) + (y : ℂ) * I := by
    rw [hxy, exp_add_pi_div_two_mul_I]
    calc ((x : ℂ) * Complex.exp ((α : ℂ) * I) +
            (y : ℂ) * (Complex.exp ((α : ℂ) * I) * I)) * Complex.exp (-(α : ℂ) * I)
        = ((x : ℂ) + (y : ℂ) * I) *
            (Complex.exp ((α : ℂ) * I) * Complex.exp (-(α : ℂ) * I)) := by ring
      _ = (x : ℂ) + (y : ℂ) * I := by rw [hexp_one, mul_one]
  ext
  · rw [projAlpha_apply]; simpa using (congrArg Complex.re hmul).symm
  · rw [projAlpha_add_pi_div_two]; simpa using (congrArg Complex.im hmul).symm

/-- Conjugate formula for the orthogonal projection in $\mathbb{C}$:
$2\,\mathrm{proj}_\alpha z = z e^{-i\alpha} + \bar{z} e^{i\alpha}$. -/
theorem two_mul_projAlpha_ofReal (α : ℝ) (z : ℂ) :
    ((2 * projAlpha α z : ℝ) : ℂ) =
      z * Complex.exp (-(α : ℂ) * I) + starRingEnd ℂ z * Complex.exp ((α : ℂ) * I) := by
  rw [projAlpha_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  set w : ℂ := z * Complex.exp (-(α : ℂ) * I)
  have hconj : starRingEnd ℂ w = starRingEnd ℂ z * Complex.exp ((α : ℂ) * I) := by
    simp [w, map_mul, ← Complex.exp_conj]
  rw [← hconj, Complex.add_conj]; push_cast; ring

/-- Real-part doubling identity $2\,\mathrm{proj}_\alpha z = 2\,\mathrm{Re}(z e^{-i\alpha})$. -/
theorem two_mul_projAlpha_eq_two_mul_re (α : ℝ) (z : ℂ) :
    2 * projAlpha α z = 2 * (z * Complex.exp (-(α : ℂ) * I)).re := by
  rw [projAlpha_apply]

/-- Parseval identity for orthogonal projections:
$(\mathrm{proj}_\alpha z)^2 + (\mathrm{proj}_{\alpha + \pi/2} z)^2 = |z|^2$. -/
theorem projAlpha_sq_add_sq (α : ℝ) (z : ℂ) :
    (projAlpha α z) ^ 2 + (projAlpha (α + Real.pi / 2) z) ^ 2 = ‖z‖ ^ 2 := by
  rw [projAlpha_apply, projAlpha_add_pi_div_two]
  set w : ℂ := z * Complex.exp (-(α : ℂ) * I)
  have hnorm : ‖w‖ = ‖z‖ := by
    dsimp [w]
    rw [norm_mul, show -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc w.re ^ 2 + w.im ^ 2 = Complex.normSq w := by rw [Complex.normSq_apply]; ring
    _ = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    _ = ‖z‖ ^ 2 := by rw [hnorm]

/-! ### Oscillatory Trigonometric Integral Estimates -/

private lemma intervalIntegrable_cos_linear (ω φ a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.cos (ω * t + φ)) MeasureTheory.volume a b :=
  (Real.continuous_cos.comp ((continuous_const.mul continuous_id').add continuous_const))
    |>.intervalIntegrable a b

private lemma abs_integral_cos_linear_le {ω : ℝ} (hω : ω ≠ 0) (φ a b : ℝ) :
    |∫ t in a..b, Real.cos (ω * t + φ)| ≤ 2 / |ω| := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x + φ) / ω) (Real.cos (ω * t + φ)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ ω * x + φ) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).add_const φ
    simpa [mul_div_cancel_right₀ _ hω] using hlin.sin.div_const ω
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_cos_linear ω φ a b), ← sub_div, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  calc |Real.sin (ω * b + φ) - Real.sin (ω * a + φ)|
      ≤ |Real.sin (ω * b + φ)| + |Real.sin (ω * a + φ)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

/-- Uniform oscillatory integral bound for distinct positive frequencies $\omega_1 \neq \omega_2$:
for all phases $\varphi_1, \varphi_2 \in \mathbb{R}$ and endpoints $a, b \in \mathbb{R}$,
$\left|\int_a^b \sin(\omega_1 t + \varphi_1)\sin(\omega_2 t + \varphi_2)\,dt\right| \le
\frac{2}{|\omega_1 - \omega_2|}$. -/
theorem abs_integral_sin_mul_sin_le {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hne : ω₁ ≠ ω₂)
    (φ₁ φ₂ a b : ℝ) :
    |∫ t in a..b, Real.sin (ω₁ * t + φ₁) * Real.sin (ω₂ * t + φ₂)| ≤ 2 / |ω₁ - ω₂| := by
  have hid : ∀ t : ℝ, Real.sin (ω₁ * t + φ₁) * Real.sin (ω₂ * t + φ₂) =
      (1 / 2 : ℝ) * (Real.cos ((ω₁ - ω₂) * t + (φ₁ - φ₂)) -
        Real.cos ((ω₁ + ω₂) * t + (φ₁ + φ₂))) := fun t ↦ by
    have h1 := Real.cos_sub (ω₁ * t + φ₁) (ω₂ * t + φ₂)
    have h2 := Real.cos_add (ω₁ * t + φ₁) (ω₂ * t + φ₂)
    rw [show ω₁ * t + φ₁ - (ω₂ * t + φ₂) = (ω₁ - ω₂) * t + (φ₁ - φ₂) by ring] at h1
    rw [show ω₁ * t + φ₁ + (ω₂ * t + φ₂) = (ω₁ + ω₂) * t + (φ₁ + φ₂) by ring] at h2
    linarith
  have hcongr : (∫ t in a..b, Real.sin (ω₁ * t + φ₁) * Real.sin (ω₂ * t + φ₂)) =
      (1 / 2 : ℝ) * ((∫ t in a..b, Real.cos ((ω₁ - ω₂) * t + (φ₁ - φ₂))) -
        (∫ t in a..b, Real.cos ((ω₁ + ω₂) * t + (φ₁ + φ₂)))) := by
    simp_rw [hid]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (intervalIntegrable_cos_linear _ _ a b) (intervalIntegrable_cos_linear _ _ a b)]
  have hsub_ne : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
  have hadd_pos : 0 < ω₁ + ω₂ := add_pos hω₁ hω₂
  have hb1 := abs_integral_cos_linear_le hsub_ne (φ₁ - φ₂) a b
  have hb2 := abs_integral_cos_linear_le hadd_pos.ne' (φ₁ + φ₂) a b
  have habs_le : |ω₁ - ω₂| ≤ |ω₁ + ω₂| := by
    rw [abs_of_pos hadd_pos, abs_le]; constructor <;> linarith
  have hdiv_le : 2 / |ω₁ + ω₂| ≤ 2 / |ω₁ - ω₂| :=
    div_le_div_of_nonneg_left zero_le_two (abs_pos.mpr hsub_ne) habs_le
  rw [hcongr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := abs_sub (∫ t in a..b, Real.cos ((ω₁ - ω₂) * t + (φ₁ - φ₂)))
    (∫ t in a..b, Real.cos ((ω₁ + ω₂) * t + (φ₁ + φ₂)))
  linarith

/-- Lower bound for the integral of $\sin^2(\omega t + \varphi)$ over an interval of length
$U \ge 3 / \omega$ ($\omega > 0$): $\int_T^{T+U} \sin^2(\omega t + \varphi)\,dt \ge U / 3$. -/
theorem integral_sin_sq_ge {ω : ℝ} (hω : 0 < ω) (φ T U : ℝ) (hU : 3 / ω ≤ U) :
    U / 3 ≤ ∫ t in T..(T + U), (Real.sin (ω * t + φ)) ^ 2 := by
  have hid : ∀ t : ℝ, (Real.sin (ω * t + φ)) ^ 2 =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos ((2 * ω) * t + 2 * φ) := fun t ↦ by
    have hcos := Real.cos_two_mul (ω * t + φ)
    have hpyth := Real.sin_sq_add_cos_sq (ω * t + φ)
    rw [show 2 * (ω * t + φ) = (2 * ω) * t + 2 * φ by ring] at hcos
    linarith
  have hcongr : (∫ t in T..(T + U), (Real.sin (ω * t + φ)) ^ 2) =
      U / 2 - (1 / 2 : ℝ) * ∫ t in T..(T + U), Real.cos ((2 * ω) * t + 2 * φ) := by
    simp_rw [hid]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((intervalIntegrable_cos_linear (2 * ω) (2 * φ) T (T + U)).const_mul (1 / 2)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  have h2ω_pos : 0 < 2 * ω := by positivity
  have hb := abs_integral_cos_linear_le h2ω_pos.ne' (2 * φ) T (T + U)
  rw [abs_of_pos h2ω_pos] at hb
  have hcos_le : ∫ t in T..(T + U), Real.cos ((2 * ω) * t + 2 * φ) ≤ 1 / ω := by
    have hle := (le_abs_self _).trans hb
    have heq : 2 / (2 * ω) = 1 / ω := by field_simp [hω.ne']
    linarith
  have hU_ge : (1 : ℝ) / 2 * (1 / ω) ≤ U / 6 := by
    have h3 : 3 ≤ U * ω := (div_le_iff₀ hω).mp hU
    rw [show (1 : ℝ) / 2 * (1 / ω) = 1 / (2 * ω) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
    linarith
  rw [hcongr]
  linarith

end Papers.arxiv_2411_08364
