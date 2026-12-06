module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Christopher O'Neill, Vadim Ponomarenko, and Eric Ren,
   "Perspicacious $l_p$ norm parameters", arXiv:2404.02310 (v1),
   https://arxiv.org/abs/2404.02310.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications / Changes: Formalized in Lean 4; mathematical statements and
   proofs translated and adapted; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2404_02310.SemigroupBridge
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Properties of $\mu$ and Linear Approximation (Section 2)

This module formalizes Section 2.1 (Lemma 1 and Lemma 2) of `arXiv:2404.02310v1`:

1. **Lemma 1 (`\label{muprops}`, `paper.tex:L63-L76`)**: endpoint values and inequality
   $\frac{1}{a_1} = \mu_t(0) > \mu_t(1) = \frac{1}{a_2}$, smoothness on $(0, 1)$ for
   $t \in [1, \infty)$, first and second derivative formulas, boundary derivative limits
   $\lim_{r \to 0^+} \mu_t'(r) = -\frac{1}{a_1}$ and $\lim_{r \to 1^-} \mu_t'(r) = \frac{1}{a_2}$
   (as well as two-sided derivatives at $0$ and $1$), strict monotonicity of $\mu_t'$ on $[0, 1]$
   for $t \in (1, \infty)$, and continuity of $\mu(r, t)$ in $t \in [1, \infty]$.
2. **Lemma 2 (`\label{approx}`, `paper.tex:L103-L107`)**: sharp quadratic Taylor approximation of
   factorization $\ell_t$ lengths on compact subintervals $[u, v] \subset (0, 1)$ for all
   $t \in (1, \infty)$ (`approx_compact_Ioo`) and globally across $[0, 1]$ for all
   $t \in [2, \infty)$ (`approx_global_ge_two`).

## Source correspondence

- Lemma 1 (`\label{muprops}`, `paper.tex:L63-L76`): `muprops_endpoints`, `contDiffOn_Ioo_muAt`,
  `tendsto_deriv_muAt_nhdsGT_zero`, `tendsto_deriv_muAt_nhdsLT_one`,
  `strictMonoOn_deriv_muAt_Ioo`, `strictMonoOn_deriv_muAt_Icc`, `continuousOn_mu_Icc_top`,
  `lemma_1_muprops`.
- Lemma 2 (`\label{approx}`, `paper.tex:L103-L107`): `approx_compact_Ioo`, `approx_global_ge_two`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal
open Filter Set Topology

/-! ### 1. Explicit Representations and Positivity of $\mu_t$ -/

/-- Formula for $\mu_\infty(r)$ on $[0, 1]$. -/
theorem muAt_top_eq_max {a₁ a₂ : ℕ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    muAt a₁ a₂ ⊤ r = max ((1 - r) / (a₁ : ℝ)) (r / (a₂ : ℝ)) := by
  have hu : 0 ≤ (1 - r) / (a₁ : ℝ) := div_nonneg (by linarith [hr.2]) (Nat.cast_nonneg a₁)
  have hv : 0 ≤ r / (a₂ : ℝ) := div_nonneg hr.1 (Nat.cast_nonneg a₂)
  rw [muAt_apply, mu_def, WithLp.prod_norm_eq_sup]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
  rw [abs_of_nonneg hu, abs_of_nonneg hv]

/-- Formula for $\mu_t(r)$ for finite $t > 0$ on $\mathbb{R}$. -/
theorem muAt_ofReal_eq_abs (a₁ a₂ : ℕ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    muAt a₁ a₂ (ENNReal.ofReal t) r =
      (|(1 - r) / (a₁ : ℝ)| ^ t + |r / (a₂ : ℝ)| ^ t) ^ (1 / t) := by
  have hto : (ENNReal.ofReal t).toReal = t := ENNReal.toReal_ofReal ht.le
  have hpos : 0 < (ENNReal.ofReal t).toReal := by linarith
  rw [muAt_apply, mu_def, WithLp.prod_norm_eq_add hpos, hto]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, one_div]

/-- Formula for $\mu_t(r)$ on $[0, 1]$ for finite $t > 0$. -/
theorem muAt_ofReal_eq {a₁ a₂ : ℕ} {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    muAt a₁ a₂ (ENNReal.ofReal t) r =
      (((1 - r) / (a₁ : ℝ)) ^ t + (r / (a₂ : ℝ)) ^ t) ^ (1 / t) := by
  have hu : 0 ≤ (1 - r) / (a₁ : ℝ) := div_nonneg (by linarith [hr.2]) (Nat.cast_nonneg a₁)
  have hv : 0 ≤ r / (a₂ : ℝ) := div_nonneg hr.1 (Nat.cast_nonneg a₂)
  rw [muAt_ofReal_eq_abs a₁ a₂ ht r, abs_of_nonneg hu, abs_of_nonneg hv]

/-- Formula for $\mu_1(r)$ on $[0, 1]$. -/
theorem muAt_one_eq {a₁ a₂ : ℕ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    muAt a₁ a₂ 1 r = (1 - r) / (a₁ : ℝ) + r / (a₂ : ℝ) := by
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  rw [h1, muAt_ofReal_eq zero_lt_one hr]
  simp

/-- Uniform positive lower bound $\mu_t(r) \ge \frac{1}{2 a_2} > 0$ on $[0, 1]$ for all
$t \in [1, \infty]$. -/
theorem muAt_ge_one_div_two_mul {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ≥0∞} (ht : 1 ≤ t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    1 / (2 * (a₂ : ℝ)) ≤ muAt a₁ a₂ t r := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  have ha_le : (a₁ : ℝ) ≤ a₂ := Nat.cast_le.mpr ha.le
  have hu : 0 ≤ (1 - r) / (a₁ : ℝ) := div_nonneg (by linarith [hr.2]) ha₁_pos.le
  have hv : 0 ≤ r / (a₂ : ℝ) := div_nonneg hr.1 ha₂_pos.le
  rw [muAt_eq_pairLpNorm]
  by_cases hr_half : r ≤ 1 / 2
  · have h1 : 1 / (2 * (a₂ : ℝ)) ≤ (1 - r) / (a₁ : ℝ) := by
      have hnum : (1 : ℝ) / 2 ≤ 1 - r := by linarith
      have hden : 2 * (a₁ : ℝ) ≤ 2 * (a₂ : ℝ) := by linarith
      calc
        1 / (2 * (a₂ : ℝ)) ≤ 1 / (2 * (a₁ : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hden
        _ = (1 / 2) / (a₁ : ℝ) := by ring
        _ ≤ (1 - r) / (a₁ : ℝ) := div_le_div_of_nonneg_right hnum ha₁_pos.le
    calc
      1 / (2 * (a₂ : ℝ)) ≤ (1 - r) / (a₁ : ℝ) := h1
      _ = pairLpNorm t ((1 - r) / (a₁ : ℝ)) 0 := (pairLpNorm_fst_zero ht hu).symm
      _ ≤ pairLpNorm t ((1 - r) / (a₁ : ℝ)) (r / (a₂ : ℝ)) :=
        pairLpNorm_mono ht hu le_rfl le_rfl hv
  · push Not at hr_half
    have h2 : 1 / (2 * (a₂ : ℝ)) ≤ r / (a₂ : ℝ) := by
      calc
        1 / (2 * (a₂ : ℝ)) = (1 / 2) / (a₂ : ℝ) := by ring
        _ ≤ r / (a₂ : ℝ) := div_le_div_of_nonneg_right hr_half.le ha₂_pos.le
    calc
      1 / (2 * (a₂ : ℝ)) ≤ r / (a₂ : ℝ) := h2
      _ = pairLpNorm t 0 (r / (a₂ : ℝ)) := (pairLpNorm_zero_snd ht hv).symm
      _ ≤ pairLpNorm t ((1 - r) / (a₁ : ℝ)) (r / (a₂ : ℝ)) :=
        pairLpNorm_mono ht le_rfl hv hu le_rfl

/-! ### 2. Lemma 1 (`\label{muprops}`, `paper.tex:L63-L76`) -/

/-- Lemma 1, part (1) (`\label{muprops}`, `paper.tex:L66`): for all $t \in [1, \infty]$,
$\mu_t(0) = \frac{1}{a_1}$, $\mu_t(1) = \frac{1}{a_2}$, and $\mu_t(0) > \mu_t(1)$. -/
theorem muprops_endpoints {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ≥0∞} (ht : 1 ≤ t) :
    muAt a₁ a₂ t 0 = 1 / (a₁ : ℝ) ∧
      muAt a₁ a₂ t 1 = 1 / (a₂ : ℝ) ∧
      muAt a₁ a₂ t 1 < muAt a₁ a₂ t 0 := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  have h0 : muAt a₁ a₂ t 0 = 1 / (a₁ : ℝ) := by
    rw [muAt_eq_pairLpNorm, sub_zero, zero_div]
    exact pairLpNorm_fst_zero ht (by positivity)
  have h1 : muAt a₁ a₂ t 1 = 1 / (a₂ : ℝ) := by
    rw [muAt_eq_pairLpNorm, sub_self, zero_div]
    exact pairLpNorm_zero_snd ht (by positivity)
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  exact one_div_lt_one_div_of_lt ha₁_pos (Nat.cast_lt.mpr ha)

/-- Continuity of $\mu_t$ on $\mathbb{R}$ for all $t \in [1, \infty]$. -/
theorem continuous_muAt {a₁ a₂ : ℕ} {t : ℝ≥0∞} (ht : 1 ≤ t) :
    Continuous (muAt a₁ a₂ t) := by
  have _ : Fact (1 ≤ t) := ⟨ht⟩
  have hmap : Continuous (fun r : ℝ ↦ WithLp.toLp t ((1 - r) / (a₁ : ℝ), r / (a₂ : ℝ))) := by
    refine (WithLp.prod_continuous_toLp t ℝ ℝ).comp ?_
    exact Continuous.prodMk (by fun_prop) (by fun_prop)
  exact continuous_norm.comp hmap

/-- Lemma 1, part (2) (`\label{muprops}`, `paper.tex:L67`): for all $t \in [1, \infty)$,
$\mu_t$ is smooth ($C^\infty$) on $(0, 1)$. -/
theorem contDiffOn_Ioo_muAt {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ⊤ (muAt a₁ a₂ (ENNReal.ofReal t)) (Ioo 0 1) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  have hcongr : EqOn (muAt a₁ a₂ (ENNReal.ofReal t))
      (fun r : ℝ ↦ (((1 - r) / (a₁ : ℝ)) ^ t + (r / (a₂ : ℝ)) ^ t) ^ (1 / t)) (Ioo 0 1) := by
    intro r hr
    exact muAt_ofReal_eq ht (Ioo_subset_Icc_self hr)
  refine ContDiffOn.congr ?_ hcongr
  have hu : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ ((1 - r) / (a₁ : ℝ)) ^ t) (Ioo 0 1) := by
    refine ContDiffOn.rpow_const_of_ne (by fun_prop) ?_
    intro r hr
    exact (div_pos (by linarith [hr.2]) ha₁_pos).ne'
  have hv : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ (r / (a₂ : ℝ)) ^ t) (Ioo 0 1) := by
    refine ContDiffOn.rpow_const_of_ne (by fun_prop) ?_
    intro r hr
    exact (div_pos hr.1 ha₂_pos).ne'
  refine (hu.add hv).rpow_const_of_ne ?_
  intro r hr
  have h1 : 0 < ((1 - r) / (a₁ : ℝ)) ^ t :=
    Real.rpow_pos_of_pos (div_pos (by linarith [hr.2]) ha₁_pos) t
  have h2 : 0 < (r / (a₂ : ℝ)) ^ t :=
    Real.rpow_pos_of_pos (div_pos hr.1 ha₂_pos) t
  linarith

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * x * |x| ^ (p - 2)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnhds : Iio (0 : ℝ) ∈ 𝓝 x := isOpen_Iio.mem_nhds hx
    have heq : (fun y : ℝ ↦ |y| ^ p) =ᶠ[𝓝 x] (fun y : ℝ ↦ (-y) ^ p) := by
      filter_upwards [hnhds] with y hy
      simp [abs_of_neg hy]
    have hd : HasDerivAt (fun y : ℝ ↦ (-y) ^ p) ((-1 : ℝ) * p * (-x) ^ (p - 1)) x :=
      (hasDerivAt_id x).neg.rpow_const (Or.inl (neg_pos.mpr hx).ne')
    refine hd.congr_of_eventuallyEq heq |>.congr_deriv ?_
    have hpos : 0 < -x := neg_pos.mpr hx
    have hexp : (-x) ^ (p - 1) = (-x) * (-x) ^ (p - 2) := by
      have h1 : p - 1 = 1 + (p - 2) := by ring
      rw [h1, Real.rpow_add hpos, Real.rpow_one]
    rw [abs_of_neg hx, hexp]
    ring
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, mul_zero,
      zero_mul, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : ContinuousAt (fun h : ℝ ↦ |h| ^ (p - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (by linarith))
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using hcont.tendsto
    filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh_lt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) p)]
    rcases eq_or_ne h 0 with rfl | hh_ne
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have habs_pos : 0 < |h| := abs_pos.mpr hh_ne
      have hp_split : |h| ^ p = |h| ^ (p - 1) * |h| := by
        have h1 : p = (p - 1) + 1 := by ring
        nth_rw 1 [h1]
        rw [Real.rpow_add habs_pos, Real.rpow_one]
      rw [hp_split]
      exact mul_le_mul_of_nonneg_right hh_lt.le habs_pos.le
  · have hnhds : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
    have heq : (fun y : ℝ ↦ |y| ^ p) =ᶠ[𝓝 x] (fun y : ℝ ↦ y ^ p) := by
      filter_upwards [hnhds] with y hy
      simp [abs_of_pos hy]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ p) (1 * p * x ^ (p - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
    refine hd.congr_of_eventuallyEq heq |>.congr_deriv ?_
    have hexp : x ^ (p - 1) = x * x ^ (p - 2) := by
      have h1 : p - 1 = 1 + (p - 2) := by ring
      rw [h1, Real.rpow_add hx, Real.rpow_one]
    rw [abs_of_pos hx, hexp]
    ring

/-- Two-sided differentiability and derivative formula for $\mu_t$ on $[0, 1]$ for all $t > 1$
(`paper.tex:L84-L86`). -/
theorem hasDerivAt_muAt_of_mem_Icc {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {t : ℝ} (ht : 1 < t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (muAt a₁ a₂ (ENNReal.ofReal t))
      (muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - t) *
        (-(1 / (a₁ : ℝ)) * ((1 - r) / (a₁ : ℝ)) ^ (t - 1) +
          (1 / (a₂ : ℝ)) * (r / (a₂ : ℝ)) ^ (t - 1))) r := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hfn : muAt a₁ a₂ (ENNReal.ofReal t) =
      fun y : ℝ ↦ (|(1 - y) / (a₁ : ℝ)| ^ t + |y / (a₂ : ℝ)| ^ t) ^ (1 / t) := by
    ext y
    exact muAt_ofReal_eq_abs a₁ a₂ ht0 y
  rw [hfn]
  have hu_lin : HasDerivAt (fun y : ℝ ↦ (1 - y) / (a₁ : ℝ)) (-1 / (a₁ : ℝ)) r := by
    simpa [neg_div] using ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).div_const (a₁ : ℝ)
  have hv_lin : HasDerivAt (fun y : ℝ ↦ y / (a₂ : ℝ)) (1 / (a₂ : ℝ)) r := by
    simpa using (hasDerivAt_id r).div_const (a₂ : ℝ)
  have hu : HasDerivAt (fun y : ℝ ↦ |(1 - y) / (a₁ : ℝ)| ^ t)
      (t * (-(1 / (a₁ : ℝ)) * ((1 - r) / (a₁ : ℝ)) ^ (t - 1))) r := by
    have hcomp := (hasDerivAt_abs_rpow ht ((1 - r) / (a₁ : ℝ))).comp r hu_lin
    refine hcomp.congr_deriv ?_
    have hu0 : 0 ≤ (1 - r) / (a₁ : ℝ) := div_nonneg (by linarith [hr.2]) ha₁_pos.le
    rcases eq_or_lt_of_le hu0 with heq | hpos
    · rw [← heq, abs_zero, Real.zero_rpow (by linarith : t - 1 ≠ 0)]
      ring
    · have hexp : ((1 - r) / (a₁ : ℝ)) * ((1 - r) / (a₁ : ℝ)) ^ (t - 2) =
          ((1 - r) / (a₁ : ℝ)) ^ (t - 1) := by
        have h1 : t - 1 = 1 + (t - 2) := by ring
        rw [h1, Real.rpow_add hpos, Real.rpow_one]
      rw [abs_of_pos hpos]
      calc
        t * ((1 - r) / (a₁ : ℝ)) * ((1 - r) / (a₁ : ℝ)) ^ (t - 2) * (-1 / (a₁ : ℝ)) =
            t * ((-1 / (a₁ : ℝ)) * (((1 - r) / (a₁ : ℝ)) *
              ((1 - r) / (a₁ : ℝ)) ^ (t - 2))) := by ring
        _ = t * (-(1 / (a₁ : ℝ)) * ((1 - r) / (a₁ : ℝ)) ^ (t - 1)) := by
          rw [hexp]
          ring
  have hv : HasDerivAt (fun y : ℝ ↦ |y / (a₂ : ℝ)| ^ t)
      (t * ((1 / (a₂ : ℝ)) * (r / (a₂ : ℝ)) ^ (t - 1))) r := by
    have hcomp := (hasDerivAt_abs_rpow ht (r / (a₂ : ℝ))).comp r hv_lin
    refine hcomp.congr_deriv ?_
    have hv0 : 0 ≤ r / (a₂ : ℝ) := div_nonneg hr.1 ha₂_pos.le
    rcases eq_or_lt_of_le hv0 with heq | hpos
    · rw [← heq, abs_zero, Real.zero_rpow (by linarith : t - 1 ≠ 0)]
      ring
    · have hexp : (r / (a₂ : ℝ)) * (r / (a₂ : ℝ)) ^ (t - 2) = (r / (a₂ : ℝ)) ^ (t - 1) := by
        have h1 : t - 1 = 1 + (t - 2) := by ring
        rw [h1, Real.rpow_add hpos, Real.rpow_one]
      rw [abs_of_pos hpos]
      calc
        t * (r / (a₂ : ℝ)) * (r / (a₂ : ℝ)) ^ (t - 2) * (1 / (a₂ : ℝ)) =
            t * ((1 / (a₂ : ℝ)) * ((r / (a₂ : ℝ)) * (r / (a₂ : ℝ)) ^ (t - 2))) := by ring
        _ = t * ((1 / (a₂ : ℝ)) * (r / (a₂ : ℝ)) ^ (t - 1)) := by rw [hexp]
  have hsum_pos : 0 < |(1 - r) / (a₁ : ℝ)| ^ t + |r / (a₂ : ℝ)| ^ t := by
    by_cases hr_half : r ≤ 1 / 2
    · have h1 : 0 < |(1 - r) / (a₁ : ℝ)| ^ t :=
        Real.rpow_pos_of_pos (abs_pos.mpr (div_pos (by linarith) ha₁_pos).ne') t
      have h2 : 0 ≤ |r / (a₂ : ℝ)| ^ t := Real.rpow_nonneg (abs_nonneg _) t
      linarith
    · push Not at hr_half
      have h1 : 0 ≤ |(1 - r) / (a₁ : ℝ)| ^ t := Real.rpow_nonneg (abs_nonneg _) t
      have h2 : 0 < |r / (a₂ : ℝ)| ^ t :=
        Real.rpow_pos_of_pos (abs_pos.mpr (div_pos (by linarith) ha₂_pos).ne') t
      linarith
  have hout := (hu.add hv).rpow_const (p := 1 / t) (Or.inl hsum_pos.ne')
  refine hout.congr_deriv ?_
  have hrpow : ((|(1 - r) / (a₁ : ℝ)| ^ t + |r / (a₂ : ℝ)| ^ t) ^ (1 / t)) ^ (1 - t) =
      (|(1 - r) / (a₁ : ℝ)| ^ t + |r / (a₂ : ℝ)| ^ t) ^ (1 / t - 1) := by
    rw [← Real.rpow_mul hsum_pos.le]
    congr 1
    field_simp [ht0.ne']
  simp only [Pi.add_apply]
  rw [hrpow]
  field_simp [ht0.ne']

/-- Explicit derivative `deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r` on $[0, 1]$ for $t > 1$. -/
theorem deriv_muAt_of_mem_Icc {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {t : ℝ} (ht : 1 < t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r =
      muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - t) *
        (-(1 / (a₁ : ℝ)) * ((1 - r) / (a₁ : ℝ)) ^ (t - 1) +
          (1 / (a₂ : ℝ)) * (r / (a₂ : ℝ)) ^ (t - 1)) :=
  (hasDerivAt_muAt_of_mem_Icc ha₁ ha₂ ht hr).deriv

/-- Derivative of $\mu_t$ at $r = 0$ equals $-\frac{1}{a_1}$ for $t > 1$. -/
theorem deriv_muAt_zero {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {t : ℝ} (ht : 1 < t) :
    deriv (muAt a₁ a₂ (ENNReal.ofReal t)) 0 = -1 / (a₁ : ℝ) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  rw [deriv_muAt_of_mem_Icc ha₁ ha₂ ht ⟨le_rfl, zero_le_one⟩]
  have hmu0 : muAt a₁ a₂ (ENNReal.ofReal t) 0 = 1 / (a₁ : ℝ) := by
    rw [muAt_eq_pairLpNorm, sub_zero, zero_div]
    exact pairLpNorm_fst_zero ht_enn (by positivity)
  rw [hmu0, sub_zero, zero_div, Real.zero_rpow (by linarith : t - 1 ≠ 0), mul_zero, add_zero]
  have hpos : 0 < 1 / (a₁ : ℝ) := by positivity
  calc
    (1 / (a₁ : ℝ)) ^ (1 - t) * (-(1 / (a₁ : ℝ)) * (1 / (a₁ : ℝ)) ^ (t - 1)) =
        -(1 / (a₁ : ℝ)) * ((1 / (a₁ : ℝ)) ^ (1 - t) * (1 / (a₁ : ℝ)) ^ (t - 1)) := by ring
    _ = -(1 / (a₁ : ℝ)) * (1 / (a₁ : ℝ)) ^ ((1 - t) + (t - 1)) := by
      rw [← Real.rpow_add hpos]
    _ = -1 / (a₁ : ℝ) := by
      simp
      ring

/-- Derivative of $\mu_t$ at $r = 1$ equals $\frac{1}{a_2}$ for $t > 1$. -/
theorem deriv_muAt_one {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {t : ℝ} (ht : 1 < t) :
    deriv (muAt a₁ a₂ (ENNReal.ofReal t)) 1 = 1 / (a₂ : ℝ) := by
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  rw [deriv_muAt_of_mem_Icc ha₁ ha₂ ht ⟨zero_le_one, le_rfl⟩]
  have hmu1 : muAt a₁ a₂ (ENNReal.ofReal t) 1 = 1 / (a₂ : ℝ) := by
    rw [muAt_eq_pairLpNorm, sub_self, zero_div]
    exact pairLpNorm_zero_snd ht_enn (by positivity)
  rw [hmu1, sub_self, zero_div, Real.zero_rpow (by linarith : t - 1 ≠ 0), mul_zero, zero_add]
  have hpos : 0 < 1 / (a₂ : ℝ) := by positivity
  calc
    (1 / (a₂ : ℝ)) ^ (1 - t) * ((1 / (a₂ : ℝ)) * (1 / (a₂ : ℝ)) ^ (t - 1)) =
        (1 / (a₂ : ℝ)) * ((1 / (a₂ : ℝ)) ^ (1 - t) * (1 / (a₂ : ℝ)) ^ (t - 1)) := by ring
    _ = (1 / (a₂ : ℝ)) * (1 / (a₂ : ℝ)) ^ ((1 - t) + (t - 1)) := by
      rw [← Real.rpow_add hpos]
    _ = 1 / (a₂ : ℝ) := by simp

/-- Continuity of $\mu_t'$ on $[0, 1]$ for all $t > 1$. -/
theorem continuousOn_deriv_muAt_Icc {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) :
    ContinuousOn (deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (Icc 0 1) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hcongr : EqOn (deriv (muAt a₁ a₂ (ENNReal.ofReal t)))
      (fun r : ℝ ↦ muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - t) *
        (-(1 / (a₁ : ℝ)) * ((1 - r) / (a₁ : ℝ)) ^ (t - 1) +
          (1 / (a₂ : ℝ)) * (r / (a₂ : ℝ)) ^ (t - 1))) (Icc 0 1) :=
    fun _ hr ↦ deriv_muAt_of_mem_Icc ha₁ ha₂ ht hr
  refine ContinuousOn.congr ?_ hcongr
  have hmu_cont : ContinuousOn (muAt a₁ a₂ (ENNReal.ofReal t)) (Icc 0 1) :=
    (continuous_muAt ht_enn).continuousOn
  have hmu_ne : ∀ r ∈ Icc (0 : ℝ) 1, muAt a₁ a₂ (ENNReal.ofReal t) r ≠ 0 := by
    intro r hr
    have hge := muAt_ge_one_div_two_mul ha₁ ha ht_enn hr
    have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
    have hpos : 0 < 1 / (2 * (a₂ : ℝ)) := by positivity
    linarith
  have h1 : ContinuousOn (fun r : ℝ ↦ muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - t)) (Icc 0 1) :=
    hmu_cont.rpow_const fun r hr ↦ Or.inl (hmu_ne r hr)
  have h2 : ContinuousOn (fun r : ℝ ↦ ((1 - r) / (a₁ : ℝ)) ^ (t - 1)) (Icc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).rpow_const fun _ _ ↦ Or.inr (by linarith)
  have h3 : ContinuousOn (fun r : ℝ ↦ (r / (a₂ : ℝ)) ^ (t - 1)) (Icc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).rpow_const fun _ _ ↦ Or.inr (by linarith)
  exact h1.mul (((continuousOn_const.mul h2)).add (continuousOn_const.mul h3))

/-- Lemma 1, part (3) (`\label{muprops}`, `paper.tex:L68`): for $t \in (1, \infty)$,
$\lim_{r \to 0^+} \mu_t'(r) = -\frac{1}{a_1}$. -/
theorem tendsto_deriv_muAt_nhdsGT_zero {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) :
    Tendsto (deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (𝓝[>] 0) (𝓝 (-1 / (a₁ : ℝ))) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have hcont := continuousOn_deriv_muAt_Icc ha₁ ha ht 0 ⟨le_rfl, zero_le_one⟩
  rw [← deriv_muAt_zero ha₁ ha₂ ht]
  refine hcont.tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact Ioo_subset_Icc_self hr

/-- Lemma 1, part (4) (`\label{muprops}`, `paper.tex:L69`): for $t \in (1, \infty)$,
$\lim_{r \to 1^-} \mu_t'(r) = \frac{1}{a_2}$. -/
theorem tendsto_deriv_muAt_nhdsLT_one {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) :
    Tendsto (deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (𝓝[<] 1) (𝓝 (1 / (a₂ : ℝ))) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have hcont := continuousOn_deriv_muAt_Icc ha₁ ha ht 1 ⟨zero_le_one, le_rfl⟩
  rw [← deriv_muAt_one ha₁ ha₂ ht]
  refine hcont.tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact Ioo_subset_Icc_self hr

/-- Second derivative formula for $\mu_t$ on $(0, 1)$ (`paper.tex:L96`). -/
theorem hasDerivAt_deriv_muAt_of_mem_Ioo {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {t : ℝ} (ht : 1 < t) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (muAt a₁ a₂ (ENNReal.ofReal t)))
      ((t - 1) * ((1 - r) / (a₁ : ℝ)) ^ (t - 2) * (r / (a₂ : ℝ)) ^ (t - 2) *
        (((1 - r) / (a₁ : ℝ)) ^ t + (r / (a₂ : ℝ)) ^ t) ^ (1 / t - 2) /
          ((a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2)) r := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  let u : ℝ → ℝ := fun y ↦ (1 - y) / (a₁ : ℝ)
  let v : ℝ → ℝ := fun y ↦ y / (a₂ : ℝ)
  let S : ℝ → ℝ := fun y ↦ u y ^ t + v y ^ t
  let D : ℝ → ℝ := fun y ↦ -(1 / (a₁ : ℝ)) * u y ^ (t - 1) + (1 / (a₂ : ℝ)) * v y ^ (t - 1)
  have hu_pos : 0 < u r := div_pos (by linarith [hr.2]) ha₁_pos
  have hv_pos : 0 < v r := div_pos hr.1 ha₂_pos
  have hS_pos : 0 < S r := add_pos (Real.rpow_pos_of_pos hu_pos t) (Real.rpow_pos_of_pos hv_pos t)
  have heq : deriv (muAt a₁ a₂ (ENNReal.ofReal t)) =ᶠ[𝓝 r]
      fun y ↦ S y ^ (1 / t - 1) * D y := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    have hy_icc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    have huy : 0 < u y := div_pos (by linarith [hy.2]) ha₁_pos
    have hvy : 0 < v y := div_pos hy.1 ha₂_pos
    have hSy : 0 < S y := add_pos (Real.rpow_pos_of_pos huy t) (Real.rpow_pos_of_pos hvy t)
    rw [deriv_muAt_of_mem_Icc ha₁ ha₂ ht hy_icc, muAt_ofReal_eq ht0 hy_icc]
    have hrp : (S y ^ (1 / t)) ^ (1 - t) = S y ^ (1 / t - 1) := by
      rw [← Real.rpow_mul hSy.le]
      congr 1
      field_simp [ht0.ne']
    dsimp [S, D, u, v] at hrp ⊢
    rw [hrp]
  have hu_d : HasDerivAt u (-1 / (a₁ : ℝ)) r := by
    simpa [u, neg_div] using
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).div_const (a₁ : ℝ)
  have hv_d : HasDerivAt v (1 / (a₂ : ℝ)) r := by
    simpa [v] using (hasDerivAt_id r).div_const (a₂ : ℝ)
  have hS_d : HasDerivAt S (t * D r) r := by
    have h1 := hu_d.rpow_const (p := t) (Or.inl hu_pos.ne')
    have h2 := hv_d.rpow_const (p := t) (Or.inl hv_pos.ne')
    refine (h1.add h2).congr_deriv ?_
    dsimp [D]
    ring
  have hD_d : HasDerivAt D
      ((t - 1) * (u r ^ (t - 2) / (a₁ : ℝ) ^ 2 + v r ^ (t - 2) / (a₂ : ℝ) ^ 2)) r := by
    have h1 := (hu_d.rpow_const (p := t - 1) (Or.inl hu_pos.ne')).const_mul (-(1 / (a₁ : ℝ)))
    have h2 := (hv_d.rpow_const (p := t - 1) (Or.inl hv_pos.ne')).const_mul (1 / (a₂ : ℝ))
    refine (h1.add h2).congr_deriv ?_
    have he1 : t - 1 - 1 = t - 2 := by ring
    rw [he1]
    field_simp
  have hSpow_d : HasDerivAt (fun y ↦ S y ^ (1 / t - 1))
      ((t * D r) * (1 / t - 1) * S r ^ (1 / t - 1 - 1)) r :=
    hS_d.rpow_const (Or.inl hS_pos.ne')
  have hprod := hSpow_d.mul hD_d
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have he2 : 1 / t - 1 - 1 = 1 / t - 2 := by ring
  have hS_split : S r ^ (1 / t - 1) = S r * S r ^ (1 / t - 2) := by
    have h1 : 1 / t - 1 = 1 + (1 / t - 2) := by ring
    rw [h1, Real.rpow_add hS_pos, Real.rpow_one]
  have hu_t : u r ^ t = u r ^ 2 * u r ^ (t - 2) := by
    have h1 : t = 2 + (t - 2) := by ring
    nth_rw 1 [h1]
    rw [Real.rpow_add hu_pos, Real.rpow_two]
  have hv_t : v r ^ t = v r ^ 2 * v r ^ (t - 2) := by
    have h1 : t = 2 + (t - 2) := by ring
    nth_rw 1 [h1]
    rw [Real.rpow_add hv_pos, Real.rpow_two]
  have hu_t1 : u r ^ (t - 1) = u r * u r ^ (t - 2) := by
    have h1 : t - 1 = 1 + (t - 2) := by ring
    rw [h1, Real.rpow_add hu_pos, Real.rpow_one]
  have hv_t1 : v r ^ (t - 1) = v r * v r ^ (t - 2) := by
    have h1 : t - 1 = 1 + (t - 2) := by ring
    rw [h1, Real.rpow_add hv_pos, Real.rpow_one]
  have huv_sum : u r / (a₂ : ℝ) + v r / (a₁ : ℝ) = 1 / ((a₁ : ℝ) * (a₂ : ℝ)) := by
    dsimp [u, v]
    field_simp
    ring
  rw [he2, hS_split]
  have hcore : S r * (u r ^ (t - 2) / (a₁ : ℝ) ^ 2 + v r ^ (t - 2) / (a₂ : ℝ) ^ 2) - D r ^ 2 =
      u r ^ (t - 2) * v r ^ (t - 2) / ((a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2) := by
    dsimp [S, D]
    rw [hu_t, hv_t, hu_t1, hv_t1]
    calc
      (u r ^ 2 * u r ^ (t - 2) + v r ^ 2 * v r ^ (t - 2)) *
          (u r ^ (t - 2) / (a₁ : ℝ) ^ 2 + v r ^ (t - 2) / (a₂ : ℝ) ^ 2) -
          (-(1 / (a₁ : ℝ)) * (u r * u r ^ (t - 2)) +
            1 / (a₂ : ℝ) * (v r * v r ^ (t - 2))) ^ 2 =
        u r ^ (t - 2) * v r ^ (t - 2) * (u r / (a₂ : ℝ) + v r / (a₁ : ℝ)) ^ 2 := by
          field_simp
          ring
      _ = u r ^ (t - 2) * v r ^ (t - 2) / ((a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2) := by
          rw [huv_sum]
          field_simp
  calc
    t * D r * (1 / t - 1) * S r ^ (1 / t - 2) * D r +
        S r * S r ^ (1 / t - 2) *
          ((t - 1) * (u r ^ (t - 2) / (a₁ : ℝ) ^ 2 + v r ^ (t - 2) / (a₂ : ℝ) ^ 2)) =
        (t - 1) * S r ^ (1 / t - 2) *
          (S r * (u r ^ (t - 2) / (a₁ : ℝ) ^ 2 + v r ^ (t - 2) / (a₂ : ℝ) ^ 2) - D r ^ 2) := by
      field_simp [ht0.ne']
      ring
    _ = (t - 1) * u r ^ (t - 2) * v r ^ (t - 2) * S r ^ (1 / t - 2) /
          ((a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2) := by
      rw [hcore]
      ring

/-- Lemma 1, part (5) (`\label{muprops}`, `paper.tex:L70`): for $t \in (1, \infty)$,
$\mu_t'$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_deriv_muAt_Ioo {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) :
    StrictMonoOn (deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (Ioo 0 1) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    ((continuousOn_deriv_muAt_Icc ha₁ ha ht).mono Ioo_subset_Icc_self) ?_
  intro r hr
  rw [interior_Ioo] at hr
  rw [(hasDerivAt_deriv_muAt_of_mem_Ioo ha₁ ha₂ ht hr).deriv]
  have hu : 0 < (1 - r) / (a₁ : ℝ) := div_pos (by linarith [hr.2]) ha₁_pos
  have hv : 0 < r / (a₂ : ℝ) := div_pos hr.1 ha₂_pos
  have h1 : 0 < ((1 - r) / (a₁ : ℝ)) ^ (t - 2) := Real.rpow_pos_of_pos hu (t - 2)
  have h2 : 0 < (r / (a₂ : ℝ)) ^ (t - 2) := Real.rpow_pos_of_pos hv (t - 2)
  have h3 : 0 < (((1 - r) / (a₁ : ℝ)) ^ t + (r / (a₂ : ℝ)) ^ t) ^ (1 / t - 2) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hu t) (Real.rpow_pos_of_pos hv t)) _
  have ht1 : 0 < t - 1 := by linarith
  positivity

/-- Strict monotonicity of $\mu_t'$ on $[0, 1]$ for $t \in (1, \infty)$. -/
theorem strictMonoOn_deriv_muAt_Icc {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) :
    StrictMonoOn (deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (Icc 0 1) := by
  have hmono_open := strictMonoOn_deriv_muAt_Ioo ha₁ ha ht
  intro x hx y hy hxy
  let mid : ℝ := (x + y) / 2
  have hmid_def : mid = (x + y) / 2 := rfl
  have hmid_ioo : mid ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hy.2]⟩
  have hxm : x < mid := by linarith
  have hmy : mid < y := by linarith
  have hle1 : deriv (muAt a₁ a₂ (ENNReal.ofReal t)) x <
      deriv (muAt a₁ a₂ (ENNReal.ofReal t)) mid := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · let q : ℝ := mid / 2
      have hq_def : q = mid / 2 := rfl
      have hq_ioo : q ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hmid_ioo.1], by linarith [hmid_ioo.2]⟩
      have hqm : q < mid := by linarith [hmid_ioo.1]
      have hlt_qm := hmono_open hq_ioo hmid_ioo hqm
      have hle_0q : deriv (muAt a₁ a₂ (ENNReal.ofReal t)) 0 ≤
          deriv (muAt a₁ a₂ (ENNReal.ofReal t)) q := by
        have hlim := tendsto_deriv_muAt_nhdsGT_zero ha₁ ha ht
        rw [← deriv_muAt_zero ha₁ (lt_trans ha₁ ha) ht] at hlim
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT hq_ioo.1] with z hz
        exact (hmono_open ⟨hz.1, lt_trans hz.2 hq_ioo.2⟩ hq_ioo hz.2).le
      exact lt_of_le_of_lt hle_0q hlt_qm
    · exact hmono_open ⟨hx0, lt_of_lt_of_le hxm hmid_ioo.2.le⟩ hmid_ioo hxm
  have hle2 : deriv (muAt a₁ a₂ (ENNReal.ofReal t)) mid <
      deriv (muAt a₁ a₂ (ENNReal.ofReal t)) y := by
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · let q : ℝ := (mid + 1) / 2
      have hq_def : q = (mid + 1) / 2 := rfl
      have hq_ioo : q ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hmid_ioo.1], by linarith [hmid_ioo.2]⟩
      have hmq : mid < q := by linarith [hmid_ioo.2]
      have hlt_mq := hmono_open hmid_ioo hq_ioo hmq
      have hle_q1 : deriv (muAt a₁ a₂ (ENNReal.ofReal t)) q ≤
          deriv (muAt a₁ a₂ (ENNReal.ofReal t)) 1 := by
        have hlim := tendsto_deriv_muAt_nhdsLT_one ha₁ ha ht
        rw [← deriv_muAt_one ha₁ (lt_trans ha₁ ha) ht] at hlim
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hq_ioo.2] with z hz
        exact (hmono_open hq_ioo ⟨lt_trans hq_ioo.1 hz.1, hz.2⟩ hz.1).le
      exact lt_of_lt_of_le hlt_mq hle_q1
    · exact hmono_open hmid_ioo ⟨lt_of_le_of_lt hx.1 hxy, hy1⟩ hmy
  exact lt_trans hle1 hle2

/-- Limit $\lim_{t \to \infty} \mu_t(r) = \mu_\infty(r)$ for $r \in [0, 1]$. -/
theorem tendsto_mu_ofReal_atTop {a₁ a₂ : ℕ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun p : ℝ ↦ muAt a₁ a₂ (ENNReal.ofReal p) r) atTop (𝓝 (muAt a₁ a₂ ⊤ r)) := by
  rw [muAt_top_eq_max hr]
  let u : ℝ := (1 - r) / (a₁ : ℝ)
  let v : ℝ := r / (a₂ : ℝ)
  have hu : 0 ≤ u := div_nonneg (by linarith [hr.2]) (Nat.cast_nonneg a₁)
  have hv : 0 ≤ v := div_nonneg hr.1 (Nat.cast_nonneg a₂)
  have hm0 : 0 ≤ max u v := le_trans hu (le_max_left u v)
  have hlow : ∀ᶠ p : ℝ in atTop, max u v ≤ muAt a₁ a₂ (ENNReal.ofReal p) r := by
    filter_upwards [ eventually_gt_atTop (0 : ℝ) ] with p hp
    rw [muAt_ofReal_eq hp hr]
    have hle1 : u ≤ (u ^ p + v ^ p) ^ (1 / p) := by
      have hup : u = (u ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hu, mul_one_div_cancel hp.ne', Real.rpow_one]
      nth_rw 1 [hup]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hu p)
        (le_add_of_nonneg_right (Real.rpow_nonneg hv p)) (by positivity)
    have hle2 : v ≤ (u ^ p + v ^ p) ^ (1 / p) := by
      have hvp : v = (v ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hv, mul_one_div_cancel hp.ne', Real.rpow_one]
      nth_rw 1 [hvp]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hv p)
        (le_add_of_nonneg_left (Real.rpow_nonneg hu p)) (by positivity)
    exact max_le hle1 hle2
  have hhigh : ∀ᶠ p : ℝ in atTop,
      muAt a₁ a₂ (ENNReal.ofReal p) r ≤ (2 : ℝ) ^ (1 / p) * max u v := by
    filter_upwards [ eventually_gt_atTop (0 : ℝ) ] with p hp
    rw [muAt_ofReal_eq hp hr]
    have hu_le : u ^ p ≤ max u v ^ p := Real.rpow_le_rpow hu (le_max_left u v) hp.le
    have hv_le : v ^ p ≤ max u v ^ p := Real.rpow_le_rpow hv (le_max_right u v) hp.le
    have hsum_le : u ^ p + v ^ p ≤ 2 * max u v ^ p := by linarith
    calc
      (u ^ p + v ^ p) ^ (1 / p) ≤ (2 * max u v ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hu p) (Real.rpow_nonneg hv p))
          hsum_le (by positivity)
      _ = (2 : ℝ) ^ (1 / p) * (max u v ^ p) ^ (1 / p) :=
        Real.mul_rpow zero_le_two (Real.rpow_nonneg hm0 p)
      _ = (2 : ℝ) ^ (1 / p) * max u v := by
        rw [← Real.rpow_mul hm0, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hlim_top : Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (1 / p) * max u v) atTop (𝓝 (max u v)) := by
    have hinv : Tendsto (fun p : ℝ ↦ 1 / p) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (1 / p)) atTop (𝓝 ((2 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow two_ne_zero).tendsto.comp hinv
    simpa using h2.mul_const (max u v)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top hlow hhigh

/-- Lemma 1, continuity in $t$ (`\label{muprops}`, `paper.tex:L74`): for all $r \in [0, 1]$,
$\mu(r, t)$ is continuous in $t \in [1, \infty]$. -/
theorem continuousOn_mu_Icc_top {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (mu a₁ a₂ r) (Icc 1 ⊤) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  let u : ℝ := (1 - r) / (a₁ : ℝ)
  let v : ℝ := r / (a₂ : ℝ)
  have hu : 0 ≤ u := div_nonneg (by linarith [hr.2]) ha₁_pos.le
  have hv : 0 ≤ v := div_nonneg hr.1 ha₂_pos.le
  intro t₀ ht₀
  rcases eq_or_ne t₀ ⊤ with rfl | ht₀_ne
  · rw [ContinuousWithinAt, Metric.tendsto_nhds]
    have hlim_real := tendsto_mu_ofReal_atTop (a₁ := a₁) (a₂ := a₂) hr
    rw [Metric.tendsto_atTop] at hlim_real
    intro ε hε
    obtain ⟨B, hB⟩ := hlim_real ε hε
    let B' : ℝ := max 1 B
    have hnhds : Ioi (ENNReal.ofReal B') ∈ 𝓝[Icc 1 ⊤] (⊤ : ℝ≥0∞) :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ENNReal.ofReal_lt_top)
    filter_upwards [hnhds] with t ht_gt
    rcases eq_or_ne t ⊤ with rfl | ht_ne
    · simp [hε]
    · have hB'_le : B' ≤ t.toReal := by
        have h1 := ENNReal.toReal_mono ht_ne (le_of_lt ht_gt)
        rwa [ENNReal.toReal_ofReal (le_trans zero_le_one (le_max_left 1 B))] at h1
      have hB_le : B ≤ t.toReal := le_trans (le_max_right 1 B) hB'_le
      have h_eq : mu a₁ a₂ r t = muAt a₁ a₂ (ENNReal.ofReal t.toReal) r := by
        rw [muAt_apply, ENNReal.ofReal_toReal ht_ne]
      rw [h_eq]
      exact hB t.toReal hB_le
  · have ht₀_pos : 0 < t₀.toReal :=
      ENNReal.toReal_pos (pos_of_gt (lt_of_lt_of_le zero_lt_one ht₀.1)).ne' ht₀_ne
    have hsum_pos : 0 < u ^ t₀.toReal + v ^ t₀.toReal := by
      by_cases hr_half : r ≤ 1 / 2
      · have hu_pos : 0 < u := div_pos (by linarith) ha₁_pos
        exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_nonneg hv _)
      · push Not at hr_half
        have hv_pos : 0 < v := div_pos (by linarith) ha₂_pos
        exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg hu _) (Real.rpow_pos_of_pos hv_pos _)
    have hreal_cont : ContinuousAt (fun p : ℝ ↦ (u ^ p + v ^ p) ^ (1 / p)) t₀.toReal := by
      have hc_u : ContinuousAt (fun p : ℝ ↦ u ^ p) t₀.toReal :=
        continuousAt_const.rpow continuousAt_id (Or.inr ht₀_pos)
      have hc_v : ContinuousAt (fun p : ℝ ↦ v ^ p) t₀.toReal :=
        continuousAt_const.rpow continuousAt_id (Or.inr ht₀_pos)
      have hc_inv : ContinuousAt (fun p : ℝ ↦ 1 / p) t₀.toReal :=
        continuousAt_const.div continuousAt_id ht₀_pos.ne'
      exact (hc_u.add hc_v).rpow hc_inv (Or.inl hsum_pos.ne')
    have hcomp : ContinuousAt (fun t : ℝ≥0∞ ↦ (u ^ t.toReal + v ^ t.toReal) ^ (1 / t.toReal)) t₀ :=
      hreal_cont.comp (ENNReal.continuousAt_toReal ht₀_ne)
    have hnhds : Ioo (0 : ℝ≥0∞) ⊤ ∈ 𝓝 t₀ :=
      isOpen_Ioo.mem_nhds ⟨lt_of_lt_of_le zero_lt_one ht₀.1, lt_top_iff_ne_top.mpr ht₀_ne⟩
    have heq : mu a₁ a₂ r =ᶠ[𝓝 t₀]
        fun t : ℝ≥0∞ ↦ (u ^ t.toReal + v ^ t.toReal) ^ (1 / t.toReal) := by
      filter_upwards [hnhds] with t ht_ioo
      have ht_p : 0 < t.toReal := ENNReal.toReal_pos ht_ioo.1.ne' ht_ioo.2.ne
      rw [mu_def, WithLp.prod_norm_eq_add ht_p]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs]
      rw [abs_of_nonneg hu, abs_of_nonneg hv, one_div]
    exact (hcomp.congr heq.symm).continuousWithinAt

/-- Combined statement of **Lemma 1** (`\label{muprops}`, `paper.tex:L63-L76`). -/
theorem lemma_1_muprops {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    (∀ t ∈ Icc (1 : ℝ≥0∞) ⊤,
      muAt a₁ a₂ t 0 = 1 / (a₁ : ℝ) ∧
        muAt a₁ a₂ t 1 = 1 / (a₂ : ℝ) ∧
        muAt a₁ a₂ t 1 < muAt a₁ a₂ t 0) ∧
    (∀ t : ℝ, 1 ≤ t → ContDiffOn ℝ ⊤ (muAt a₁ a₂ (ENNReal.ofReal t)) (Ioo 0 1)) ∧
    (∀ t : ℝ, 1 < t →
      Tendsto (deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (𝓝[>] 0) (𝓝 (-1 / (a₁ : ℝ))) ∧
      Tendsto (deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (𝓝[<] 1) (𝓝 (1 / (a₂ : ℝ))) ∧
      StrictMonoOn (deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (Ioo 0 1)) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ContinuousOn (mu a₁ a₂ r) (Icc 1 ⊤)) := by
  refine ⟨fun t ht ↦ muprops_endpoints ha₁ ha ht.1,
    fun t ht ↦ contDiffOn_Ioo_muAt ha₁ (lt_trans ha₁ ha) (lt_of_lt_of_le zero_lt_one ht),
    fun t ht ↦ ⟨tendsto_deriv_muAt_nhdsGT_zero ha₁ ha ht,
      tendsto_deriv_muAt_nhdsLT_one ha₁ ha ht,
      strictMonoOn_deriv_muAt_Ioo ha₁ ha ht⟩,
    fun r hr ↦ continuousOn_mu_Icc_top ha₁ (lt_trans ha₁ ha) hr⟩

/-! ### 3. Lemma 2 (`\label{approx}`, `paper.tex:L103-L107`) -/

private lemma abs_quad_approx_of_deriv2_bound {f f' f'' : ℝ → ℝ} {u v M : ℝ}
    (hM : 0 ≤ M)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc u v))
    (hf'' : ∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x ∧ |f'' x| ≤ M)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Icc u v) (hr₂ : r₂ ∈ Icc u v) :
    |f r₁ + (r₂ - r₁) * f' r₁ - f r₂| ≤ M * (r₂ - r₁) ^ 2 := by
  have hf_cont : ContinuousOn f (Icc u v) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hsub1 : Icc r₁ r₂ ⊆ Icc u v := Icc_subset_Icc hr₁.1 hr₂.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (hf_cont.mono hsub1) (fun x hx ↦ hf x (hsub1 (Ioo_subset_Icc_self hx)))
    have hf_diff : f r₂ - f r₁ = f' ξ * (r₂ - r₁) := by
      have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      exact (eq_div_iff hne).mp hslope |>.symm
    have hsub2 : Icc r₁ ξ ⊆ Icc u v := Icc_subset_Icc hr₁.1 (le_trans hξ.2.le hr₂.2)
    have hsub2_open : Ioo r₁ ξ ⊆ Ioo u v := fun x hx ↦
      ⟨lt_of_le_of_lt hr₁.1 hx.1, lt_of_lt_of_le (lt_trans hx.2 hξ.2) hr₂.2⟩
    obtain ⟨η, hη, hslope'⟩ := exists_hasDerivAt_eq_slope f' f'' hξ.1
      (hf'_cont.mono hsub2) (fun x hx ↦ (hf'' x (hsub2_open hx)).1)
    have hf'_diff : f' ξ - f' r₁ = f'' η * (ξ - r₁) := by
      have hne : ξ - r₁ ≠ 0 := sub_ne_zero.mpr hξ.1.ne'
      exact (eq_div_iff hne).mp hslope' |>.symm
    have h_eta_bound : |f'' η| ≤ M := (hf'' η (hsub2_open hη)).2
    have h_rewrite : f r₁ + (r₂ - r₁) * f' r₁ - f r₂ = -(r₂ - r₁) * (f' ξ - f' r₁) := by
      linarith
    rw [h_rewrite, hf'_diff]
    have hpos1 : 0 < r₂ - r₁ := sub_pos.mpr hlt
    have hpos2 : 0 < ξ - r₁ := sub_pos.mpr hξ.1
    have hle_xi : ξ - r₁ ≤ r₂ - r₁ := by linarith [hξ.2]
    calc
      |-(r₂ - r₁) * (f'' η * (ξ - r₁))| = (r₂ - r₁) * (|f'' η| * (ξ - r₁)) := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hpos1, abs_of_pos hpos2]
      _ ≤ (r₂ - r₁) * (M * (r₂ - r₁)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h_eta_bound hle_xi hpos2.le hM) hpos1.le
      _ = M * (r₂ - r₁) ^ 2 := by ring
  · simp
  · have hsub1 : Icc r₂ r₁ ⊆ Icc u v := Icc_subset_Icc hr₂.1 hr₁.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (hf_cont.mono hsub1) (fun x hx ↦ hf x (hsub1 (Ioo_subset_Icc_self hx)))
    have hf_diff : f r₁ - f r₂ = f' ξ * (r₁ - r₂) := by
      have hne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hgt.ne'
      exact (eq_div_iff hne).mp hslope |>.symm
    have hsub2 : Icc ξ r₁ ⊆ Icc u v := Icc_subset_Icc (le_trans hr₂.1 hξ.1.le) hr₁.2
    have hsub2_open : Ioo ξ r₁ ⊆ Ioo u v := fun x hx ↦
      ⟨lt_of_le_of_lt hr₂.1 (lt_trans hξ.1 hx.1), lt_of_lt_of_le hx.2 hr₁.2⟩
    obtain ⟨η, hη, hslope'⟩ := exists_hasDerivAt_eq_slope f' f'' hξ.2
      (hf'_cont.mono hsub2) (fun x hx ↦ (hf'' x (hsub2_open hx)).1)
    have hf'_diff : f' r₁ - f' ξ = f'' η * (r₁ - ξ) := by
      have hne : r₁ - ξ ≠ 0 := sub_ne_zero.mpr hξ.2.ne'
      exact (eq_div_iff hne).mp hslope' |>.symm
    have h_eta_bound : |f'' η| ≤ M := (hf'' η (hsub2_open hη)).2
    have h_rewrite : f r₁ + (r₂ - r₁) * f' r₁ - f r₂ = -(r₁ - r₂) * (f' r₁ - f' ξ) := by
      linarith
    rw [h_rewrite, hf'_diff]
    have hpos1 : 0 < r₁ - r₂ := sub_pos.mpr hgt
    have hpos2 : 0 < r₁ - ξ := sub_pos.mpr hξ.2
    have hle_xi : r₁ - ξ ≤ r₁ - r₂ := by linarith [hξ.1]
    calc
      |-(r₁ - r₂) * (f'' η * (r₁ - ξ))| = (r₁ - r₂) * (|f'' η| * (r₁ - ξ)) := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hpos1, abs_of_pos hpos2]
      _ ≤ (r₁ - r₂) * (M * (r₁ - r₂)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h_eta_bound hle_xi hpos2.le hM) hpos1.le
      _ = M * (r₂ - r₁) ^ 2 := by ring

/-- **Lemma 2** (`\label{approx}`, `paper.tex:L103-L107`, interior compact subinterval form):
for every $t \in (1, \infty)$ and every compact $[u, v] \subset (0, 1)$, there exists $k_t > 0$
such that for all $x > 0$, $(m, n)$ with $m a_1 + n a_2 = x$, $n a_2 / x \in [u, v]$,
$(n a_2 + \delta) / x \in [u, v]$, and $\delta \neq 0$,
$\left|\|(m, n)\|_t + \delta \mu_t'(n a_2 / x) - \|(m - \delta / a_1, n + \delta / a_2)\|_t\right|
< k_t \delta^2 / x$. -/
theorem approx_compact_Ioo {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 1 < t) {u v : ℝ} (hu : 0 < u) (hv : v < 1) :
    ∃ k_t : ℝ, 0 < k_t ∧
      (∀ r₁ ∈ Icc u v, ∀ r₂ ∈ Icc u v,
        |muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
            (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
            muAt a₁ a₂ (ENNReal.ofReal t) r₂| ≤ k_t / 2 * (r₂ - r₁) ^ 2) ∧
      (∀ {x m n δ : ℝ}, 0 < x → m * (a₁ : ℝ) + n * (a₂ : ℝ) = x →
        n * (a₂ : ℝ) / x ∈ Icc u v → (n * (a₂ : ℝ) + δ) / x ∈ Icc u v → δ ≠ 0 →
        |pairLpNorm (ENNReal.ofReal t) m n +
            δ * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) (n * (a₂ : ℝ) / x) -
            pairLpNorm (ENNReal.ofReal t) (m - δ / (a₁ : ℝ)) (n + δ / (a₂ : ℝ))| <
          k_t * δ ^ 2 / x) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  let f'' : ℝ → ℝ := fun r ↦
    (t - 1) * ((1 - r) / (a₁ : ℝ)) ^ (t - 2) * (r / (a₂ : ℝ)) ^ (t - 2) *
      (((1 - r) / (a₁ : ℝ)) ^ t + (r / (a₂ : ℝ)) ^ t) ^ (1 / t - 2) /
        ((a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2)
  by_cases huv : u ≤ v
  · have hsub_ioo : Icc u v ⊆ Ioo (0 : ℝ) 1 :=
      fun r hr ↦ ⟨lt_of_lt_of_le hu hr.1, lt_of_le_of_lt hr.2 hv⟩
    have hsub_icc : Icc u v ⊆ Icc (0 : ℝ) 1 := fun r hr ↦ Ioo_subset_Icc_self (hsub_ioo hr)
    have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
    have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
    have hf''_cont : ContinuousOn f'' (Icc u v) := by
      have c1 : ContinuousOn (fun r : ℝ ↦ ((1 - r) / (a₁ : ℝ)) ^ (t - 2)) (Icc u v) :=
        (Continuous.continuousOn (by fun_prop)).rpow_const fun r hr ↦
          Or.inl (div_pos (by linarith [(hsub_ioo hr).2]) ha₁_pos).ne'
      have c2 : ContinuousOn (fun r : ℝ ↦ (r / (a₂ : ℝ)) ^ (t - 2)) (Icc u v) :=
        (Continuous.continuousOn (by fun_prop)).rpow_const fun r hr ↦
          Or.inl (div_pos (hsub_ioo hr).1 ha₂_pos).ne'
      have c3 : ContinuousOn
          (fun r : ℝ ↦
            (((1 - r) / (a₁ : ℝ)) ^ t + (r / (a₂ : ℝ)) ^ t) ^ (1 / t - 2)) (Icc u v) := by
        have cs1 : ContinuousOn (fun r : ℝ ↦ ((1 - r) / (a₁ : ℝ)) ^ t) (Icc u v) :=
          (Continuous.continuousOn (by fun_prop)).rpow_const fun r hr ↦
            Or.inl (div_pos (by linarith [(hsub_ioo hr).2]) ha₁_pos).ne'
        have cs2 : ContinuousOn (fun r : ℝ ↦ (r / (a₂ : ℝ)) ^ t) (Icc u v) :=
          (Continuous.continuousOn (by fun_prop)).rpow_const fun r hr ↦
            Or.inl (div_pos (hsub_ioo hr).1 ha₂_pos).ne'
        refine (cs1.add cs2).rpow_const fun r hr ↦ Or.inl ?_
        have hp1 : 0 < ((1 - r) / (a₁ : ℝ)) ^ t :=
          Real.rpow_pos_of_pos (div_pos (by linarith [(hsub_ioo hr).2]) ha₁_pos) t
        have hp2 : 0 < (r / (a₂ : ℝ)) ^ t :=
          Real.rpow_pos_of_pos (div_pos (hsub_ioo hr).1 ha₂_pos) t
        simp only [Pi.add_apply]
        linarith
      exact (((continuousOn_const.mul c1).mul c2).mul c3).div_const _
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf''_cont
    let M : ℝ := max 0 C
    let k_t : ℝ := 2 * M + 2
    refine ⟨k_t, by positivity, ?_, ?_⟩
    · intro r₁ hr₁ r₂ hr₂
      have hquad := abs_quad_approx_of_deriv2_bound (f := muAt a₁ a₂ (ENNReal.ofReal t))
        (f' := deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (f'' := f'') (u := u) (v := v) (M := M)
        (le_max_left 0 C)
        (fun x hx ↦ (hasDerivAt_muAt_of_mem_Icc ha₁ ha₂ ht (hsub_icc hx)).congr_deriv
          (deriv_muAt_of_mem_Icc ha₁ ha₂ ht (hsub_icc hx)).symm)
        ((continuousOn_deriv_muAt_Icc ha₁ ha ht).mono hsub_icc)
        (fun x hx ↦ ⟨hasDerivAt_deriv_muAt_of_mem_Ioo ha₁ ha₂ ht
          (hsub_ioo (Ioo_subset_Icc_self hx)),
          (hC x (Ioo_subset_Icc_self hx)).trans (le_max_right 0 C)⟩)
        hr₁ hr₂
      have hle : M * (r₂ - r₁) ^ 2 ≤ k_t / 2 * (r₂ - r₁) ^ 2 := by
        dsimp [k_t]
        nlinarith [sq_nonneg (r₂ - r₁)]
      exact hquad.trans hle
    · intro x m n δ hx hmn hr₁ hr₂ hδ
      have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ht.le
      have hmn' : (m - δ / (a₁ : ℝ)) * (a₁ : ℝ) + (n + δ / (a₂ : ℝ)) * (a₂ : ℝ) = x := by
        have ha₁_ne : (a₁ : ℝ) ≠ 0 := ha₁_pos.ne'
        have ha₂_ne : (a₂ : ℝ) ≠ 0 := ha₂_pos.ne'
        calc
          (m - δ / (a₁ : ℝ)) * (a₁ : ℝ) + (n + δ / (a₂ : ℝ)) * (a₂ : ℝ) =
              m * (a₁ : ℝ) - δ + (n * (a₂ : ℝ) + δ) := by
            field_simp
          _ = x := by linarith
      rw [pairLpNorm_eq_mul_muAt ha₁ ha₂ ht_enn hx hmn,
        pairLpNorm_eq_mul_muAt ha₁ ha₂ ht_enn hx hmn']
      have hr₂_eq : (n + δ / (a₂ : ℝ)) * (a₂ : ℝ) / x = (n * (a₂ : ℝ) + δ) / x := by
        have ha₂_ne : (a₂ : ℝ) ≠ 0 := ha₂_pos.ne'
        field_simp
      rw [hr₂_eq]
      let r₁ : ℝ := n * (a₂ : ℝ) / x
      let r₂ : ℝ := (n * (a₂ : ℝ) + δ) / x
      have hdiff_r : r₂ - r₁ = δ / x := by
        dsimp [r₁, r₂]
        ring
      have hquad := abs_quad_approx_of_deriv2_bound (f := muAt a₁ a₂ (ENNReal.ofReal t))
        (f' := deriv (muAt a₁ a₂ (ENNReal.ofReal t))) (f'' := f'') (u := u) (v := v) (M := M)
        (le_max_left 0 C)
        (fun z hz ↦ (hasDerivAt_muAt_of_mem_Icc ha₁ ha₂ ht (hsub_icc hz)).congr_deriv
          (deriv_muAt_of_mem_Icc ha₁ ha₂ ht (hsub_icc hz)).symm)
        ((continuousOn_deriv_muAt_Icc ha₁ ha ht).mono hsub_icc)
        (fun z hz ↦ ⟨hasDerivAt_deriv_muAt_of_mem_Ioo ha₁ ha₂ ht
          (hsub_ioo (Ioo_subset_Icc_self hz)),
          (hC z (Ioo_subset_Icc_self hz)).trans (le_max_right 0 C)⟩)
        hr₁ hr₂
      have hscale : x * muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
          δ * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
          x * muAt a₁ a₂ (ENNReal.ofReal t) r₂ =
          x * (muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
            (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
            muAt a₁ a₂ (ENNReal.ofReal t) r₂) := by
        rw [hdiff_r]
        field_simp [hx.ne']
      rw [hscale, abs_mul, abs_of_pos hx]
      have hstrict : M * (r₂ - r₁) ^ 2 < k_t * (r₂ - r₁) ^ 2 := by
        have hpos_sq : 0 < (r₂ - r₁) ^ 2 := by
          rw [hdiff_r]
          exact sq_pos_of_ne_zero (div_ne_zero hδ hx.ne')
        dsimp [k_t]
        nlinarith [le_max_left 0 C]
      calc
        x * |muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
            (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
            muAt a₁ a₂ (ENNReal.ofReal t) r₂| ≤ x * (M * (r₂ - r₁) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad hx.le
        _ < x * (k_t * (r₂ - r₁) ^ 2) := mul_lt_mul_of_pos_left hstrict hx
        _ = k_t * δ ^ 2 / x := by
          rw [hdiff_r]
          field_simp [hx.ne']
  · push Not at huv
    refine ⟨1, zero_lt_one, ?_, ?_⟩
    · intro r₁ hr₁
      exfalso
      linarith [hr₁.1, hr₁.2]
    · intro x m n δ _ _ hr₁
      exfalso
      linarith [hr₁.1, hr₁.2]

/-- **Lemma 2** (`\label{approx}`, `paper.tex:L103-L107`, global $[0, 1]$ form for $t \ge 2$):
for all $t \in [2, \infty)$, there exists $k_t > 0$ such that for all $r_1, r_2 \in [0, 1]$,
$|\mu_t(r_1) + (r_2 - r_1)\mu_t'(r_1) - \mu_t(r_2)| \le \frac{k_t}{2}(r_2 - r_1)^2$, and for all
$x > 0$, nonnegative $(m, n)$ and $(m - \delta / a_1, n + \delta / a_2)$ satisfying
$m a_1 + n a_2 = x$ with $\delta \neq 0$,
$\left|\|(m, n)\|_t + \delta \mu_t'(n a_2 / x) - \|(m - \delta / a_1, n + \delta / a_2)\|_t\right|
< k_t \delta^2 / x$. -/
theorem approx_global_ge_two {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    {t : ℝ} (ht : 2 ≤ t) :
    ∃ k_t : ℝ, 0 < k_t ∧
      (∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1,
        |muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
            (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
            muAt a₁ a₂ (ENNReal.ofReal t) r₂| ≤ k_t / 2 * (r₂ - r₁) ^ 2) ∧
      (∀ {x m n δ : ℝ}, 0 < x → 0 ≤ m → 0 ≤ n →
        0 ≤ m - δ / (a₁ : ℝ) → 0 ≤ n + δ / (a₂ : ℝ) →
        m * (a₁ : ℝ) + n * (a₂ : ℝ) = x → δ ≠ 0 →
        |pairLpNorm (ENNReal.ofReal t) m n +
            δ * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) (n * (a₂ : ℝ) / x) -
            pairLpNorm (ENNReal.ofReal t) (m - δ / (a₁ : ℝ)) (n + δ / (a₂ : ℝ))| <
          k_t * δ ^ 2 / x) := by
  have ha₂ : 0 < a₂ := lt_trans ha₁ ha
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr ha₂
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have ht_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ht1.le
  let f'' : ℝ → ℝ := fun r ↦
    (t - 1) * ((1 - r) / (a₁ : ℝ)) ^ (t - 2) * (r / (a₂ : ℝ)) ^ (t - 2) *
      (((1 - r) / (a₁ : ℝ)) ^ t + (r / (a₂ : ℝ)) ^ t) ^ (1 / t - 2) /
        ((a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2)
  let M : ℝ := (t - 1) * (2 * (a₂ : ℝ)) ^ (2 * t - 1) / ((a₁ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2)
  have hM_pos : 0 ≤ M := by
    dsimp [M]
    positivity
  have hf''_le : ∀ r ∈ Ioo (0 : ℝ) 1, |f'' r| ≤ M := by
    intro r hr
    have hu_pos : 0 < (1 - r) / (a₁ : ℝ) := div_pos (by linarith [hr.2]) ha₁_pos
    have hv_pos : 0 < r / (a₂ : ℝ) := div_pos hr.1 ha₂_pos
    have hu_le1 : (1 - r) / (a₁ : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
      calc
        (1 - r) / (a₁ : ℝ) ≤ 1 / (a₁ : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hr.1]) ha₁_pos.le
        _ ≤ 1 / 1 := one_div_le_one_div_of_le zero_lt_one h1
        _ = 1 := by norm_num
    have hv_le1 : r / (a₂ : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ a₂ := by exact_mod_cast ha₂
      calc
        r / (a₂ : ℝ) ≤ 1 / (a₂ : ℝ) := div_le_div_of_nonneg_right hr.2.le ha₂_pos.le
        _ ≤ 1 / 1 := one_div_le_one_div_of_le zero_lt_one h1
        _ = 1 := by norm_num
    have hu_pow_le : ((1 - r) / (a₁ : ℝ)) ^ (t - 2) ≤ 1 :=
      Real.rpow_le_one hu_pos.le hu_le1 (by linarith)
    have hv_pow_le : (r / (a₂ : ℝ)) ^ (t - 2) ≤ 1 :=
      Real.rpow_le_one hv_pos.le hv_le1 (by linarith)
    have hmu_ge : 1 / (2 * (a₂ : ℝ)) ≤ muAt a₁ a₂ (ENNReal.ofReal t) r :=
      muAt_ge_one_div_two_mul ha₁ ha ht_enn (Ioo_subset_Icc_self hr)
    have hmu_pos : 0 < muAt a₁ a₂ (ENNReal.ofReal t) r :=
      lt_of_lt_of_le (by positivity) hmu_ge
    have hS_eq : (((1 - r) / (a₁ : ℝ)) ^ t + (r / (a₂ : ℝ)) ^ t) ^ (1 / t - 2) =
        muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - 2 * t) := by
      rw [muAt_ofReal_eq ht0 (Ioo_subset_Icc_self hr), ← Real.rpow_mul (by positivity)]
      congr 1
      field_simp [ht0.ne']
    have hmu_pow_le : muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - 2 * t) ≤
        (2 * (a₂ : ℝ)) ^ (2 * t - 1) := by
      have h1 : muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - 2 * t) =
          (muAt a₁ a₂ (ENNReal.ofReal t) r ^ (2 * t - 1))⁻¹ := by
        rw [← Real.rpow_neg hmu_pos.le]
        congr 1
        ring
      have h2 : (2 * (a₂ : ℝ)) ^ (2 * t - 1) = ((1 / (2 * (a₂ : ℝ))) ^ (2 * t - 1))⁻¹ := by
        rw [one_div, Real.inv_rpow (by positivity), inv_inv]
      rw [h1, h2]
      refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
      exact Real.rpow_le_rpow (by positivity) hmu_ge (by linarith)
    have hf''_nonneg : 0 ≤ f'' r := by
      dsimp [f'']
      have hp1 : 0 ≤ ((1 - r) / (a₁ : ℝ)) ^ (t - 2) := Real.rpow_nonneg hu_pos.le _
      have hp2 : 0 ≤ (r / (a₂ : ℝ)) ^ (t - 2) := Real.rpow_nonneg hv_pos.le _
      have hp3 : 0 ≤ (((1 - r) / (a₁ : ℝ)) ^ t + (r / (a₂ : ℝ)) ^ t) ^ (1 / t - 2) :=
        Real.rpow_nonneg (by positivity) _
      have ht_sub : 0 ≤ t - 1 := by linarith
      positivity
    rw [abs_of_nonneg hf''_nonneg]
    dsimp [f'', M]
    rw [hS_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hprod1 : ((1 - r) / (a₁ : ℝ)) ^ (t - 2) * (r / (a₂ : ℝ)) ^ (t - 2) ≤ 1 := by
      nlinarith [Real.rpow_nonneg hv_pos.le (t - 2)]
    calc
      (t - 1) * ((1 - r) / (a₁ : ℝ)) ^ (t - 2) * (r / (a₂ : ℝ)) ^ (t - 2) *
          muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - 2 * t) =
          (t - 1) * (((1 - r) / (a₁ : ℝ)) ^ (t - 2) * (r / (a₂ : ℝ)) ^ (t - 2)) *
            muAt a₁ a₂ (ENNReal.ofReal t) r ^ (1 - 2 * t) := by ring
      _ ≤ (t - 1) * 1 * (2 * (a₂ : ℝ)) ^ (2 * t - 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hprod1 (by linarith)) hmu_pow_le
          (Real.rpow_nonneg hmu_pos.le _) (by linarith)
      _ = (t - 1) * (2 * (a₂ : ℝ)) ^ (2 * t - 1) := by ring
  let k_t : ℝ := 2 * M + 2
  have hquad_all : ∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1,
      |muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
          (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
          muAt a₁ a₂ (ENNReal.ofReal t) r₂| ≤ M * (r₂ - r₁) ^ 2 :=
    fun r₁ hr₁ r₂ hr₂ ↦ abs_quad_approx_of_deriv2_bound hM_pos
      (fun z hz ↦ (hasDerivAt_muAt_of_mem_Icc ha₁ ha₂ ht1 hz).congr_deriv
        (deriv_muAt_of_mem_Icc ha₁ ha₂ ht1 hz).symm)
      (continuousOn_deriv_muAt_Icc ha₁ ha ht1)
      (fun z hz ↦ ⟨hasDerivAt_deriv_muAt_of_mem_Ioo ha₁ ha₂ ht1 hz, hf''_le z hz⟩)
      hr₁ hr₂
  refine ⟨k_t, by positivity, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂
    refine (hquad_all r₁ hr₁ r₂ hr₂).trans ?_
    dsimp [k_t]
    nlinarith [sq_nonneg (r₂ - r₁)]
  · intro x m n δ hx hm0 hn0 hm'0 hn'0 hmn hδ
    have hr₁ : n * (a₂ : ℝ) / x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hx]
      nlinarith
    have hmn' : (m - δ / (a₁ : ℝ)) * (a₁ : ℝ) + (n + δ / (a₂ : ℝ)) * (a₂ : ℝ) = x := by
      field_simp [ha₁_pos.ne', ha₂_pos.ne']
      linarith
    have hr₂ : (n + δ / (a₂ : ℝ)) * (a₂ : ℝ) / x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hx]
      nlinarith
    rw [pairLpNorm_eq_mul_muAt ha₁ ha₂ ht_enn hx hmn,
      pairLpNorm_eq_mul_muAt ha₁ ha₂ ht_enn hx hmn']
    let r₁ : ℝ := n * (a₂ : ℝ) / x
    let r₂ : ℝ := (n + δ / (a₂ : ℝ)) * (a₂ : ℝ) / x
    have hdiff_r : r₂ - r₁ = δ / x := by
      dsimp [r₁, r₂]
      field_simp [ha₂_pos.ne', hx.ne']
      ring
    have hscale : x * muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
        δ * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
        x * muAt a₁ a₂ (ENNReal.ofReal t) r₂ =
        x * (muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
          (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
          muAt a₁ a₂ (ENNReal.ofReal t) r₂) := by
      rw [hdiff_r]
      field_simp [hx.ne']
    rw [hscale, abs_mul, abs_of_pos hx]
    have hstrict : M * (r₂ - r₁) ^ 2 < k_t * (r₂ - r₁) ^ 2 := by
      have hpos_sq : 0 < (r₂ - r₁) ^ 2 := by
        rw [hdiff_r]
        exact sq_pos_of_ne_zero (div_ne_zero hδ hx.ne')
      dsimp [k_t]
      nlinarith
    calc
      x * |muAt a₁ a₂ (ENNReal.ofReal t) r₁ +
          (r₂ - r₁) * deriv (muAt a₁ a₂ (ENNReal.ofReal t)) r₁ -
          muAt a₁ a₂ (ENNReal.ofReal t) r₂| ≤ x * (M * (r₂ - r₁) ^ 2) :=
        mul_le_mul_of_nonneg_left (hquad_all r₁ hr₁ r₂ hr₂) hx.le
      _ < x * (k_t * (r₂ - r₁) ^ 2) := mul_lt_mul_of_pos_left hstrict hx
      _ = k_t * δ ^ 2 / x := by
        rw [hdiff_r]
        field_simp [hx.ne']

end Papers.arxiv_2404_02310
