/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hong, "On local energy decay for
   solutions to the b-family of peakon equations", arXiv:2408.07043v1,
   https://arxiv.org/abs/2408.07043v1, DOI: https://doi.org/10.1016/j.na.2024.113739. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07043.MomentumEvolution
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Spatial Mollification, Transport Integration by Parts, and Negative-Part Functional

This file provides the analytic infrastructure for momentum sign preservation in `H²(ℝ)`:

1. The `L²(ℝ)` negative-part projection `lpMinZero f = min f 0`, continuity, and the exact Fréchet
   derivative of `f ↦ ‖lpMinZero f‖²`.
2. Shrinking smooth bump kernels `rho n` and commutator kernels
   `kernelK n z = rho n z + z rho'_n z`, their exact rescaling laws, zero-integral cancellation,
   and `L²(ℝ)` convergence `‖kernelK n ⋆ f‖_{L²} → 0` via
   `MeasureTheory.MemLp.tendsto_eLpNorm_comp_add_sub`.
3. The `L²`-valued time derivative of `m_n(s) = rho n ⋆ h2Momentum (u s)` along `H²(ℝ)` weak
   `b`-family solutions, and the transport integration-by-parts identity
   `2 ⟪lpMinZero m_n, -u (m_n)_x⟫ = ⟪lpMinZero m_n, u' lpMinZero m_n⟫`.

## Main declarations

* `Papers.«arxiv-2408.07043».lpMinZero`, `Papers.«arxiv-2408.07043».lpMinZero_ae`,
  `Papers.«arxiv-2408.07043».continuous_lpMinZero`,
  `Papers.«arxiv-2408.07043».hasFDerivAt_norm_sq_lpMinZero`
* `Papers.«arxiv-2408.07043».rho`, `Papers.«arxiv-2408.07043».kernelK`,
  `Papers.«arxiv-2408.07043».norm_convolutionLp_kernelK_le`,
  `Papers.«arxiv-2408.07043».tendsto_norm_convolutionLp_kernelK`
* `Papers.«arxiv-2408.07043».mollifyMomentumLp`,
  `Papers.«arxiv-2408.07043».mollifyMomentumTimeDerivLp`,
  `Papers.«arxiv-2408.07043».hasDerivWithinAt_mollifyMomentumLp`,
  `Papers.«arxiv-2408.07043».two_mul_inner_lpMinZero_transport`

## Source correspondence

* `preprint.tex`: Section 1 (`\eqref{cons-bfam}`), Section 4,
  Section 5.

## Formalization notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric RealLineHelmholtz Set TauCeti
open scoped Convolution ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma finrank_real_lt_two : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by simp

/-! ### Quadratic negative-part functional on `L²(ℝ)` -/

private lemma negPartSq_taylor_bound (a b : ℝ) :
    0 ≤ (min a 0) ^ 2 - (min b 0) ^ 2 - 2 * min b 0 * (a - b) ∧
      (min a 0) ^ 2 - (min b 0) ^ 2 - 2 * min b 0 * (a - b) ≤ (a - b) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp only [min_eq_left ha, min_eq_left hb]
    have h : a ^ 2 - b ^ 2 - 2 * b * (a - b) = (a - b) ^ 2 := by ring
    rw [h]; exact ⟨sq_nonneg _, le_rfl⟩
  · simp only [min_eq_left ha, min_eq_right hb]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · simp only [min_eq_right ha, min_eq_left hb]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · simp only [min_eq_right ha, min_eq_right hb]
    have h : (0 : ℝ) ^ 2 - 0 ^ 2 - 2 * 0 * (a - b) = 0 := by ring
    rw [h]; exact ⟨le_rfl, sq_nonneg _⟩

private lemma hasDerivAt_negPartSq (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min x 0) ^ 2) (2 * min r 0) r := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hε] with h hh
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hh
  have hb := negPartSq_taylor_bound (r + h) r
  have heq : (min (r + h) 0) ^ 2 - (min r 0) ^ 2 - 2 * min r 0 * ((r + h) - r) =
      (min (r + h) 0) ^ 2 - (min r 0) ^ 2 - h * (2 * min r 0) := by ring
  rw [heq] at hb
  rw [Real.norm_eq_abs, smul_eq_mul, mul_comm h _, abs_of_nonneg (by linarith [hb.1]),
    Real.norm_eq_abs]
  calc (min (r + h) 0) ^ 2 - (min r 0) ^ 2 - 2 * min r 0 * h
      ≤ ((r + h) - r) ^ 2 := by linarith [hb.2]
    _ = |h| * |h| := by rw [add_sub_cancel_left, ← sq_abs, sq]
    _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hh (abs_nonneg h)

private lemma memLp_minZero (f : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ min (f x) 0) 2 (volume : Measure ℝ) :=
  (Lp.memLp f).mono ((continuous_id.min continuous_const).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable f)) <| .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total (f x) 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_zero]; exact abs_nonneg _

/-- The `L²(ℝ)` negative-part projection `x ↦ min (f x) 0`. -/
def lpMinZero (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_minZero f).toLp (fun x : ℝ ↦ min (f x) 0)

/-- Almost-everywhere pointwise formula for `lpMinZero`. -/
theorem lpMinZero_ae (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (lpMinZero f : ℝ → ℝ) =ᵐ[volume] fun x ↦ min (f x) 0 :=
  (memLp_minZero f).coeFn_toLp

private lemma norm_lp_two_sq_eq_integral (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma norm_lpMinZero_sub_le (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖lpMinZero f - lpMinZero g‖ ≤ ‖f - g‖ := by
  have hsq : ‖lpMinZero f - lpMinZero g‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
    rw [norm_lp_two_sq_eq_integral, norm_lp_two_sq_eq_integral]
    have hi1 : Integrable (fun x : ℝ ↦
        ((lpMinZero f - lpMinZero g : Lp ℝ 2 volume) : ℝ → ℝ) x ^ 2) volume :=
      ((Lp.memLp (lpMinZero f - lpMinZero g)).integrable_mul
        (Lp.memLp (lpMinZero f - lpMinZero g))).congr (.of_forall fun x ↦ by simp [sq])
    have hi2 : Integrable (fun x : ℝ ↦ ((f - g : Lp ℝ 2 volume) : ℝ → ℝ) x ^ 2) volume :=
      ((Lp.memLp (f - g)).integrable_mul (Lp.memLp (f - g))).congr
        (.of_forall fun x ↦ by simp [sq])
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [Lp.coeFn_sub (lpMinZero f) (lpMinZero g), lpMinZero_ae f, lpMinZero_ae g,
      Lp.coeFn_sub f g] with x hs1 hf hg hs2
    rw [hs1, Pi.sub_apply, hf, hg, hs2, Pi.sub_apply, sq_le_sq]
    rcases le_total (f x) 0 with h1 | h1 <;> rcases le_total (g x) 0 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2, sub_zero, abs_of_nonpos h1,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_left h2, zero_sub, abs_neg, abs_of_nonpos h2,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]
      exact abs_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Continuity of `lpMinZero : L²(ℝ) → L²(ℝ)`. -/
theorem continuous_lpMinZero : Continuous lpMinZero :=
  Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ by
    rw [dist_eq_norm] at hg ⊢
    exact (norm_lpMinZero_sub_le g f).trans_lt hg⟩

/-- Exact Fréchet derivative of the quadratic negative-part functional `g ↦ ‖lpMinZero g‖²`. -/
theorem hasFDerivAt_norm_sq_lpMinZero (f : Lp ℝ 2 (volume : Measure ℝ)) :
    HasFDerivAt (fun g : Lp ℝ 2 (volume : Measure ℝ) ↦ ‖lpMinZero g‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (lpMinZero f)) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : Lp ℝ 2 volume) hε] with h hh
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  have hi_fh : Integrable (fun x : ℝ ↦ (min ((f + h) x) 0) ^ 2) volume := by
    refine ((Lp.memLp (lpMinZero (f + h))).integrable_mul
      (Lp.memLp (lpMinZero (f + h)))).congr ?_
    filter_upwards [lpMinZero_ae (f + h)] with x hx
    simp only [Pi.mul_apply, hx, sq]
  have hi_f : Integrable (fun x : ℝ ↦ (min (f x) 0) ^ 2) volume := by
    refine ((Lp.memLp (lpMinZero f)).integrable_mul (Lp.memLp (lpMinZero f))).congr ?_
    filter_upwards [lpMinZero_ae f] with x hx
    simp only [Pi.mul_apply, hx, sq]
  have hi_lin : Integrable (fun x : ℝ ↦ 2 * min (f x) 0 * h x) volume := by
    refine (((Lp.memLp (lpMinZero f)).integrable_mul (Lp.memLp h)).const_mul 2).congr ?_
    filter_upwards [lpMinZero_ae f] with x hx
    simp only [Pi.mul_apply, hx]; ring
  have hi_h2 : Integrable (fun x : ℝ ↦ (h x) ^ 2) volume :=
    ((Lp.memLp h).integrable_mul (Lp.memLp h)).congr (.of_forall fun x ↦ by simp [sq])
  have heq_fh : ‖lpMinZero (f + h)‖ ^ 2 = ∫ x : ℝ, (min ((f + h) x) 0) ^ 2 := by
    rw [norm_lp_two_sq_eq_integral]
    exact integral_congr_ae ((lpMinZero_ae (f + h)).mono fun x hx ↦ congrArg (· ^ 2) hx)
  have heq_f : ‖lpMinZero f‖ ^ 2 = ∫ x : ℝ, (min (f x) 0) ^ 2 := by
    rw [norm_lp_two_sq_eq_integral]
    exact integral_congr_ae ((lpMinZero_ae f).mono fun x hx ↦ congrArg (· ^ 2) hx)
  have heq_lin : ((2 : ℝ) • innerSL ℝ (lpMinZero f)) h = ∫ x : ℝ, 2 * min (f x) 0 * h x := by
    rw [smul_apply, innerSL_apply_apply, smul_eq_mul, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ((lpMinZero_ae f).mono fun x hx ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, hx]; ring
  have hdiff : ‖lpMinZero (f + h)‖ ^ 2 - ‖lpMinZero f‖ ^ 2 -
      ((2 : ℝ) • innerSL ℝ (lpMinZero f)) h =
      ∫ x : ℝ, ((min ((f + h) x) 0) ^ 2 - (min (f x) 0) ^ 2 - 2 * min (f x) 0 * h x) := by
    rw [heq_fh, heq_f, heq_lin, ← integral_sub hi_fh hi_f]
    have hsub1 : (fun x : ℝ ↦ min ((f + h) x) 0 ^ 2) - (fun x : ℝ ↦ min (f x) 0 ^ 2) =
        fun x : ℝ ↦ min ((f + h) x) 0 ^ 2 - min (f x) 0 ^ 2 := rfl
    rw [← hsub1, ← integral_sub (hi_fh.sub hi_f) hi_lin]
    rfl
  have hae_bd : ∀ᵐ x ∂volume,
      0 ≤ (min ((f + h) x) 0) ^ 2 - (min (f x) 0) ^ 2 - 2 * min (f x) 0 * h x ∧
      (min ((f + h) x) 0) ^ 2 - (min (f x) 0) ^ 2 - 2 * min (f x) 0 * h x ≤ (h x) ^ 2 := by
    filter_upwards [Lp.coeFn_add f h] with x hadd
    have hb := negPartSq_taylor_bound ((f + h) x) (f x)
    have hsub : (f + h) x - f x = h x := by rw [hadd, Pi.add_apply]; ring
    rwa [hsub] at hb
  have hnn : 0 ≤ ‖lpMinZero (f + h)‖ ^ 2 - ‖lpMinZero f‖ ^ 2 -
      ((2 : ℝ) • innerSL ℝ (lpMinZero f)) h := by
    rw [hdiff]
    exact integral_nonneg_of_ae (hae_bd.mono fun _ hx ↦ hx.1)
  have hle : ‖lpMinZero (f + h)‖ ^ 2 - ‖lpMinZero f‖ ^ 2 -
      ((2 : ℝ) • innerSL ℝ (lpMinZero f)) h ≤ ‖h‖ ^ 2 := by
    rw [hdiff, norm_lp_two_sq_eq_integral]
    exact integral_mono_ae ((hi_fh.sub hi_f).sub hi_lin) hi_h2 (hae_bd.mono fun _ hx ↦ hx.2)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc ‖lpMinZero (f + h)‖ ^ 2 - ‖lpMinZero f‖ ^ 2 - ((2 : ℝ) • innerSL ℝ (lpMinZero f)) h
      ≤ ‖h‖ ^ 2 := hle
    _ = ‖h‖ * ‖h‖ := sq _
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg h)

/-! ### Shrinking bump kernels, scaling, and `K_n * m → 0` in `L²(ℝ)` -/

private def bump (n : ℕ) : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos n

/-- Normalized shrinking smooth mollifier kernel `ρ_n` of outer radius `(n + 1)⁻¹`. -/
def rho (n : ℕ) (z : ℝ) : ℝ := (bump n).normed (volume : Measure ℝ) z

/-- Definitional formula for `Papers.«arxiv-2408.07043».rho`. -/
theorem rho_def (n : ℕ) :
    rho n = (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).normed (volume : Measure ℝ) := by
  unfold rho bump; rfl

/-- Commutator kernel `K_n(z) = ρ_n(z) + z * ρ_n'(z) = (z * ρ_n(z))'`. -/
def kernelK (n : ℕ) (z : ℝ) : ℝ := rho n z + z * deriv (rho n) z

/-- Definitional formula for `Papers.«arxiv-2408.07043».kernelK`. -/
theorem kernelK_def (n : ℕ) (z : ℝ) : kernelK n z = rho n z + z * deriv (rho n) z := by
  unfold kernelK; rfl

theorem contDiff_rho (n : ℕ) : ContDiff ℝ 2 (rho n) := by
  rw [rho_def]
  exact (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).contDiff_normed (μ := volume) (n := 2)

theorem continuous_rho (n : ℕ) : Continuous (rho n) := (contDiff_rho n).continuous
theorem integrable_rho (n : ℕ) : Integrable (rho n) volume := by
  rw [rho_def]; exact (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).integrable_normed
theorem hasCompactSupport_rho (n : ℕ) : HasCompactSupport (rho n) := by
  rw [rho_def]
  exact (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).hasCompactSupport_normed
theorem integral_rho (n : ℕ) : ∫ z : ℝ, rho n z = 1 := by
  rw [rho_def]; exact (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).integral_normed
theorem nonneg_rho (n : ℕ) (z : ℝ) : 0 ≤ rho n z := by
  unfold rho; exact (bump n).nonneg_normed z
theorem continuous_deriv_rho (n : ℕ) : Continuous (deriv (rho n)) :=
  (contDiff_rho n).continuous_deriv (by norm_num)
theorem hasCompactSupport_deriv_rho (n : ℕ) : HasCompactSupport (deriv (rho n)) :=
  (hasCompactSupport_rho n).deriv
theorem integrable_deriv_rho (n : ℕ) : Integrable (deriv (rho n)) volume :=
  (continuous_deriv_rho n).integrable_of_hasCompactSupport (hasCompactSupport_deriv_rho n)
theorem continuous_deriv2_rho (n : ℕ) : Continuous (deriv (deriv (rho n))) :=
  (contDiff_rho n).deriv'.continuous_deriv (le_refl 1)
theorem integrable_deriv2_rho (n : ℕ) : Integrable (deriv (deriv (rho n))) volume :=
  (continuous_deriv2_rho n).integrable_of_hasCompactSupport (hasCompactSupport_deriv_rho n).deriv

theorem rho_eq_zero_of_le_abs {n : ℕ} {z : ℝ} (hz : ((n : ℝ) + 1)⁻¹ ≤ |z|) :
    rho n z = 0 := by
  have hr : (bump n).rOut = ((n : ℝ) + 1)⁻¹ := by
    simp only [bump, ContDiffBump.rOut_shrinking, one_div]
  have hnot : z ∉ Metric.ball (0 : ℝ) (bump n).rOut := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hr, not_lt]; exact hz
  rw [← (bump n).support_normed_eq (μ := volume)] at hnot
  exact Function.notMem_support.mp hnot

theorem deriv_rho_eq_zero_of_lt_abs {n : ℕ} {z : ℝ} (hz : ((n : ℝ) + 1)⁻¹ < |z|) :
    deriv (rho n) z = 0 := by
  have hr : (bump n).rOut = ((n : ℝ) + 1)⁻¹ := by
    simp only [bump, ContDiffBump.rOut_shrinking, one_div]
  have hnot : z ∉ tsupport (rho n) := by
    rw [rho_def, show ContDiffBump.shrinking one_pos n = bump n from rfl,
      (bump n).tsupport_normed_eq (μ := volume), Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs, hr, not_le]
    exact hz
  exact image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_deriv_subset h))

theorem abs_le_of_deriv_rho_ne_zero {n : ℕ} {z : ℝ} (hz : deriv (rho n) z ≠ 0) :
    |z| ≤ ((n : ℝ) + 1)⁻¹ := by
  by_contra! hlt
  exact hz (deriv_rho_eq_zero_of_lt_abs hlt)

theorem rho_scaling (n : ℕ) (z : ℝ) :
    rho n z = ((n : ℝ) + 1) * rho 0 (((n : ℝ) + 1) * z) := by
  set S : ℝ := (n : ℝ) + 1
  have hS : 0 < S := by positivity
  have hsc : ∀ w : ℝ, bump n w = bump 0 (S * w) := fun w ↦ by
    simpa only [bump, smul_eq_mul] using ContDiffBump.shrinking_apply_eq one_pos n w
  have hI : ∫ w : ℝ, bump n w = S⁻¹ * ∫ y : ℝ, bump 0 y := by
    simp_rw [hsc]
    have hm := Measure.integral_comp_smul_of_nonneg (μ := volume) (bump 0) S (hR := hS.le)
    simpa only [Module.finrank_self, pow_one, smul_eq_mul] using hm
  have hI0 : ∫ y : ℝ, bump 0 y ≠ 0 := (bump 0).integral_pos.ne'
  have hsc_z : bump n z = bump 0 (S * z) := hsc z
  change (bump n).normed volume z = S * (bump 0).normed volume (S * z)
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, hI, hsc_z]
  field_simp [hS.ne', hI0]

theorem deriv_rho_scaling (n : ℕ) (z : ℝ) :
    deriv (rho n) z = ((n : ℝ) + 1) ^ 2 * deriv (rho 0) (((n : ℝ) + 1) * z) := by
  set S : ℝ := (n : ℝ) + 1
  have hd0 : HasDerivAt (rho 0) (deriv (rho 0) (S * z)) (S * z) :=
    ((contDiff_rho 0).differentiable (by norm_num) (S * z)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℝ ↦ S * w) S z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul S
  have hcomp := (hd0.comp z hlin).const_mul S
  have hfn : rho n = fun w : ℝ ↦ S * rho 0 (S * w) := funext (rho_scaling n)
  rw [hfn, show (fun w : ℝ ↦ S * rho 0 (S * w)) = fun y ↦ S * (rho 0 ∘ fun w ↦ S * w) y from rfl,
    hcomp.deriv]
  ring

theorem kernelK_scaling (n : ℕ) (z : ℝ) :
    kernelK n z = ((n : ℝ) + 1) * kernelK 0 (((n : ℝ) + 1) * z) := by
  rw [kernelK_def, kernelK_def, rho_scaling n z, deriv_rho_scaling n z]
  ring

theorem continuous_kernelK (n : ℕ) : Continuous (kernelK n) :=
  (continuous_rho n).add (continuous_id.mul (continuous_deriv_rho n))

theorem hasCompactSupport_kernelK (n : ℕ) : HasCompactSupport (kernelK n) :=
  (hasCompactSupport_rho n).add ((hasCompactSupport_deriv_rho n).mul_left)

theorem integrable_kernelK (n : ℕ) : Integrable (kernelK n) volume :=
  (continuous_kernelK n).integrable_of_hasCompactSupport (hasCompactSupport_kernelK n)

theorem integral_kernelK_eq_zero (n : ℕ) : ∫ z : ℝ, kernelK n z = 0 := by
  have hd : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ w * rho n w) (kernelK n z) z := fun z ↦ by
    have h := (hasDerivAt_id' z).mul ((contDiff_rho n).differentiable (by norm_num) z).hasDerivAt
    refine h.congr_deriv ?_
    rw [kernelK_def, one_mul]
  have hsupp : ∀ z : ℝ, (2 : ℝ) ≤ |z| → kernelK n z = 0 := fun z hz ↦ by
    have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlt : ((n : ℝ) + 1)⁻¹ < |z| := by linarith
    rw [kernelK_def, rho_eq_zero_of_le_abs hlt.le, deriv_rho_eq_zero_of_lt_abs hlt, mul_zero,
      add_zero]
  have hI : ∫ z : ℝ, kernelK n z = ∫ z in (-2 : ℝ)..2, kernelK n z := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hsupp z ?_
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hz
    rcases hz with h1 | h2
    · exact (neg_le_abs z).trans' (by linarith)
    · exact h2.le.trans (le_abs_self z)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-2 : ℝ)) (b := 2)
    (fun z _ ↦ hd z) ((continuous_kernelK n).intervalIntegrable (-2) 2)
  have h2 : (2 : ℝ) * rho n 2 = 0 := by
    rw [rho_eq_zero_of_le_abs (by
      have : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using this.trans one_le_two), mul_zero]
  have hn2 : (-2 : ℝ) * rho n (-2) = 0 := by
    rw [rho_eq_zero_of_le_abs (by
      have : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simpa [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using this.trans one_le_two),
      mul_zero]
  rw [hI, hftc, h2, hn2, sub_zero]

/-- Scale-invariant `L²` bound on `kernelK n ⋆ f`. -/
theorem norm_convolutionLp_kernelK_le (n : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume f‖ ≤
      (∫ z : ℝ, |kernelK 0 z|) * ‖f‖ := by
  have hle := norm_convolutionLp_le (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (kernelK n) (μ := volume)
  have hL1 : ∫ z : ℝ, ‖kernelK n z‖ = ∫ z : ℝ, |kernelK 0 z| := by
    have heq : (fun z : ℝ ↦ ‖kernelK n z‖) =
        fun z ↦ ((n : ℝ) + 1) * |kernelK 0 (((n : ℝ) + 1) * z)| := funext fun z ↦ by
      rw [Real.norm_eq_abs, kernelK_scaling n z, abs_mul,
        abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    rw [heq, integral_const_mul]
    have hm := Measure.integral_comp_smul_of_nonneg (μ := volume) (fun w : ℝ ↦ |kernelK 0 w|)
      ((n : ℝ) + 1) (hR := by positivity)
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at hm
    rw [hm, ← mul_assoc, mul_inv_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0), one_mul]
  exact ((convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (hle.trans_eq hL1) (norm_nonneg f))

/-- Strong `L²(ℝ)` convergence `‖kernelK n ⋆ f‖_{L²} → 0` as `n → ∞`. -/
theorem tendsto_norm_convolutionLp_kernelK (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun n : ℕ ↦ ‖convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume f‖)
      atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ,
      ‖convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume f‖ ≤
        ∫ w : ℝ, |kernelK 0 w| * ‖volume.translateLp 2 (-(w / ((n : ℝ) + 1))) f - f‖ := by
    intro n
    set S : ℝ := (n : ℝ) + 1
    have hS : 0 < S := by positivity
    have h0 : ∫ z : ℝ, kernelK n z • f = 0 := by
      rw [integral_smul_const, integral_kernelK_eq_zero n, zero_smul]
    have hint1 : Integrable (fun z : ℝ ↦ kernelK n z • volume.translateLp 2 (-z) f) volume :=
      integrable_smul_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (integrable_kernelK n) f
    have hint2 : Integrable (fun z : ℝ ↦ kernelK n z • f) volume :=
      (integrable_kernelK n).smul_const f
    have heq_sub : convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume f =
        ∫ z : ℝ, kernelK n z • (volume.translateLp 2 (-z) f - f) := by
      rw [convolutionLp_apply (by norm_num) (integrable_kernelK n), ← sub_zero (∫ z : ℝ, _),
        ← h0, ← integral_sub hint1 hint2]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp [smul_sub]
    have hnorm : ‖convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume f‖ ≤
        ∫ z : ℝ, |kernelK n z| * ‖volume.translateLp 2 (-z) f - f‖ := by
      rw [heq_sub]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs]
    have hchg : ∫ z : ℝ, |kernelK n z| * ‖volume.translateLp 2 (-z) f - f‖ =
        ∫ w : ℝ, |kernelK 0 w| * ‖volume.translateLp 2 (-(w / S)) f - f‖ := by
      have heq_f : (fun z : ℝ ↦ |kernelK n z| * ‖volume.translateLp 2 (-z) f - f‖) =
          fun z ↦ S * (|kernelK 0 (S * z)| * ‖volume.translateLp 2 (-((S * z) / S)) f - f‖) := by
        ext z
        rw [kernelK_scaling n z, abs_mul, abs_of_pos hS, mul_div_cancel_left₀ z hS.ne']
        ring
      rw [heq_f, integral_const_mul]
      have hm := Measure.integral_comp_smul_of_nonneg (μ := volume)
        (fun w : ℝ ↦ |kernelK 0 w| * ‖volume.translateLp 2 (-(w / S)) f - f‖) S (hR := hS.le)
      simp only [Module.finrank_self, pow_one, smul_eq_mul] at hm
      rw [hm, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
    exact hnorm.trans_eq hchg
  have hlim_int : Tendsto (fun n : ℕ ↦
      ∫ w : ℝ, |kernelK 0 w| * ‖volume.translateLp 2 (-(w / ((n : ℝ) + 1))) f - f‖)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun w : ℝ ↦ |kernelK 0 w| * (2 * ‖f‖)) ?_
      ((integrable_kernelK 0).abs.mul_const (2 * ‖f‖)) ?_ ?_
    · intro n
      have hc : Continuous fun w : ℝ ↦ ‖volume.translateLp 2 (-(w / ((n : ℝ) + 1))) f - f‖ :=
        (((Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f).comp
          (continuous_id.div_const _).neg).sub continuous_const).norm
      exact (continuous_kernelK 0).abs.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · intro n
      refine .of_forall fun w ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc ‖volume.translateLp 2 (-(w / ((n : ℝ) + 1))) f - f‖
          ≤ ‖volume.translateLp 2 (-(w / ((n : ℝ) + 1))) f‖ + ‖f‖ := norm_sub_le _ _
        _ = ‖f‖ + ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
        _ = 2 * ‖f‖ := (two_mul _).symm
    · refine .of_forall fun w ↦ ?_
      have ht_d : Tendsto (fun n : ℕ ↦ w / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
            atTop (𝓝 1)))
      have ht_h : Tendsto (fun n : ℕ ↦ -(w / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [neg_zero] using ht_d.neg
      have ht_e : Tendsto (fun h : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (x + h) - f x) 2 volume)
          (𝓝 0) (𝓝 0) :=
        (Lp.memLp f).tendsto_eLpNorm_comp_add_sub one_le_two (by norm_num)
      have ht_lp : Tendsto (fun n : ℕ ↦ ‖volume.translateLp 2 (-(w / ((n : ℝ) + 1))) f - f‖)
          atTop (𝓝 0) := by
        have heq_n : (fun n : ℕ ↦ ‖volume.translateLp 2 (-(w / ((n : ℝ) + 1))) f - f‖) =
            fun n : ℕ ↦ (eLpNorm (fun x : ℝ ↦ f (x + -(w / ((n : ℝ) + 1))) - f x)
              2 volume).toReal := by
          ext n
          rw [← toReal_eNorm, Measure.enorm_translateLp_sub]
        rw [heq_n]
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          ((ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
            (ht_e.comp ht_h))
      simpa only [mul_zero] using ht_lp.const_mul |kernelK 0 w|
  rw [integral_zero] at hlim_int
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim_int

/-! ### Mollified momentum evolution and transport integration by parts -/

private def h2OfContDiffCompact {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  h2OfContDiff hf (hf.continuous.memLp_of_hasCompactSupport hc)
    ((hf.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hc.deriv)
    ((hf.deriv'.continuous_deriv (le_refl 1)).memLp_of_hasCompactSupport hc.deriv.deriv)

private lemma h2ValueL_h2OfContDiffCompact_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    (h2ValueL (h2OfContDiffCompact hf hc) : ℝ → ℝ) =ᵐ[volume] f := by
  unfold h2OfContDiffCompact
  exact h2ValueL_h2OfContDiff_ae hf _ _ _

private lemma h2DerivL_h2OfContDiffCompact_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    (h2DerivL (h2OfContDiffCompact hf hc) : ℝ → ℝ) =ᵐ[volume] deriv f := by
  unfold h2OfContDiffCompact
  exact h2DerivL_h2OfContDiff_ae hf _ _ _

private lemma h2SecondDerivL_h2OfContDiffCompact_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    (h2SecondDerivL (h2OfContDiffCompact hf hc) : ℝ → ℝ) =ᵐ[volume] deriv (deriv f) := by
  unfold h2OfContDiffCompact
  exact h2SecondDerivL_h2OfContDiff_ae hf _ _ _

private lemma contDiff_rhoShift (n : ℕ) (x : ℝ) :
    ContDiff ℝ 2 (fun y : ℝ ↦ rho n (x - y)) :=
  (contDiff_rho n).comp (contDiff_const.sub contDiff_id)

private lemma hasCompactSupport_rhoShift (n : ℕ) (x : ℝ) :
    HasCompactSupport (fun y : ℝ ↦ rho n (x - y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x 1) fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, Real.norm_eq_abs]
  by_contra! hgt
  have hle : ((n : ℝ) + 1)⁻¹ ≤ |x - y| :=
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans hgt.le
  exact hy (rho_eq_zero_of_le_abs hle)

private def rhoShiftH2 (n : ℕ) (x : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  h2OfContDiffCompact (contDiff_rhoShift n x) (hasCompactSupport_rhoShift n x)

private lemma h2ValueL_rhoShiftH2_ae (n : ℕ) (x : ℝ) :
    (h2ValueL (rhoShiftH2 n x) : ℝ → ℝ) =ᵐ[volume] fun y ↦ rho n (x - y) :=
  h2ValueL_h2OfContDiffCompact_ae (contDiff_rhoShift n x) (hasCompactSupport_rhoShift n x)

private lemma h2DerivL_rhoShiftH2_ae (n : ℕ) (x : ℝ) :
    (h2DerivL (rhoShiftH2 n x) : ℝ → ℝ) =ᵐ[volume] fun y ↦ -deriv (rho n) (x - y) := by
  refine (h2DerivL_h2OfContDiffCompact_ae (contDiff_rhoShift n x)
    (hasCompactSupport_rhoShift n x)).trans (.of_forall fun y ↦ ?_)
  have hd : HasDerivAt (fun z : ℝ ↦ rho n (x - z)) (-deriv (rho n) (x - y)) y := by
    have h1 := ((contDiff_rho n).differentiable (by norm_num) (x - y)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℝ ↦ x - z) (-1) y := by
      simpa using (hasDerivAt_id' y).const_sub x
    simpa only [Function.comp_def, mul_neg, mul_one] using h1.comp y h2
  exact hd.deriv

private lemma h2SecondDerivL_rhoShiftH2_ae (n : ℕ) (x : ℝ) :
    (h2SecondDerivL (rhoShiftH2 n x) : ℝ → ℝ) =ᵐ[volume]
      fun y ↦ deriv (deriv (rho n)) (x - y) := by
  refine (h2SecondDerivL_h2OfContDiffCompact_ae (contDiff_rhoShift n x)
    (hasCompactSupport_rhoShift n x)).trans (.of_forall fun y ↦ ?_)
  have hd1 : deriv (fun z : ℝ ↦ rho n (x - z)) = fun z ↦ -deriv (rho n) (x - z) := by
    ext z
    have h1 := ((contDiff_rho n).differentiable (by norm_num) (x - z)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℝ ↦ x - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub x
    simpa only [Function.comp_def, mul_neg, mul_one] using (h1.comp z h2).deriv
  have hd2 : HasDerivAt (fun z : ℝ ↦ -deriv (rho n) (x - z))
      (deriv (deriv (rho n)) (x - y)) y := by
    have hr1 : ContDiff ℝ 1 (deriv (rho n)) := (contDiff_rho n).deriv'
    have h1 := (hr1.differentiable one_ne_zero (x - y)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℝ ↦ x - w) (-1) y := by
      simpa using (hasDerivAt_id' y).const_sub x
    have hneg := (h1.comp y h2).neg
    refine hneg.congr_of_eventuallyEq (.of_forall fun z ↦ rfl) |>.congr_deriv (by simp)
  rw [hd1]
  exact hd2.deriv

/-- Mollified momentum `m_n(v) = ρ_n ⋆ h2Momentum v` in `L²(ℝ)`. -/
def mollifyMomentumLp (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (bump n) volume (h2Momentum v)

/-- Definitional formula for `Papers.«arxiv-2408.07043».mollifyMomentumLp`. -/
theorem mollifyMomentumLp_def (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    mollifyMomentumLp n v =
      normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n)
        volume (h2Momentum v) := by
  unfold mollifyMomentumLp bump; rfl

/-- Continuity of `mollifyMomentumLp n : H²(ℝ) → L²(ℝ)`. -/
theorem continuous_mollifyMomentumLp (n : ℕ) : Continuous (mollifyMomentumLp n) := by
  have heq : mollifyMomentumLp n = fun v : Wkp (volume : Measure ℝ) ⊤ 2 2 ↦
      normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (bump n) volume (h2Momentum v) :=
    funext (mollifyMomentumLp_def n)
  rw [heq]
  exact (normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (bump n) volume).continuous.comp
    continuous_h2Momentum

/-- `mollifyMomentumLp n v` converges in `L²(ℝ)` to `h2Momentum v` as `n → ∞`. -/
theorem tendsto_mollifyMomentumLp (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Tendsto (fun n : ℕ ↦ mollifyMomentumLp n v) atTop (𝓝 (h2Momentum v)) := by
  simp_rw [mollifyMomentumLp_def]
  exact tendsto_normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (ContDiffBump.tendsto_rOut_shrinking one_pos) (h2Momentum v)

/-- Almost-everywhere pointwise representation `mollifyMomentumLp n v =ᵐ ρ_n ⋆ h2Momentum v`. -/
theorem mollifyMomentumLp_ae_convolution (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (mollifyMomentumLp n v : ℝ → ℝ) =ᵐ[volume]
      rho n ⋆[lsmul ℝ ℝ, volume] (h2Momentum v : ℝ → ℝ) := by
  have heq : mollifyMomentumLp n v = normedBumpLp (by norm_num) (bump n) volume
      ((Lp.memLp (h2Momentum v)).toLp (h2Momentum v : ℝ → ℝ)) := by
    rw [mollifyMomentumLp_def, Lp.toLp_coeFn]; rfl
  rw [heq, rho_def]
  exact normedBumpLp_ae_eq_convolution (by norm_num) (bump n) (Lp.memLp (h2Momentum v))

private lemma convolution_eq_integral_sub {k f : ℝ → ℝ} (x : ℝ) :
    (k ⋆[lsmul ℝ ℝ, volume] f) x = ∫ y : ℝ, k (x - y) * f y := by
  rw [convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun z ↦ k z * f (x - z)) volume x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [sub_sub_cancel]

private lemma mollifyMomentumLp_eq_convolutionLp (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    mollifyMomentumLp n v = convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun z ↦ rho n z - deriv (deriv (rho n)) z) volume (h2ValueL v) := by
  let ψ : ℝ → ℝ := fun z ↦ rho n z - deriv (deriv (rho n)) z
  have hψ : Integrable ψ volume := (integrable_rho n).sub (integrable_deriv2_rho n)
  apply Lp.ext
  have h1 := mollifyMomentumLp_ae_convolution n v
  have h2 : (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ψ volume (h2ValueL v) : ℝ → ℝ) =ᵐ[volume]
      ψ ⋆[lsmul ℝ ℝ, volume] (h2ValueL v : ℝ → ℝ) := by
    have hv : convolutionLp (by norm_num) ψ volume (h2ValueL v) =
        convolutionLp (by norm_num) ψ volume
          ((Lp.memLp (h2ValueL v)).toLp (h2ValueL v : ℝ → ℝ)) := by
      rw [Lp.toLp_coeFn]
    rw [hv]
    exact convolutionLp_ae_eq_convolution (by norm_num) hψ (Lp.memLp (h2ValueL v))
  refine h1.trans (EventuallyEq.trans (.of_forall fun x ↦ ?_) h2.symm)
  rw [convolution_eq_integral_sub x, convolution_eq_integral_sub x]
  have hL : ∫ y : ℝ, rho n (x - y) * h2Momentum v y =
      ∫ y : ℝ, h2ValueL (rhoShiftH2 n x) y * h2Momentum v y := by
    refine integral_congr_ae ((h2ValueL_rhoShiftH2_ae n x).mono fun y hy ↦ ?_)
    dsimp only; rw [hy]
  have hR : ∫ y : ℝ, ψ (x - y) * h2ValueL v y =
      ∫ y : ℝ, h2Momentum (rhoShiftH2 n x) y * h2ValueL v y := by
    refine integral_congr_ae ?_
    filter_upwards [h2Momentum_ae (rhoShiftH2 n x), h2ValueL_rhoShiftH2_ae n x,
      h2SecondDerivL_rhoShiftH2_ae n x] with y hm hv hs
    dsimp only [ψ]; rw [hm, hv, hs]
  rw [hL, hR]
  exact integral_h2ValueL_mul_h2Momentum_comm (rhoShiftH2 n x) v

/-- Time derivative in `L²(ℝ)` of the mollified momentum `mollifyMomentumLp n (u t)`. -/
def mollifyMomentumTimeDerivLp (b : ℝ) (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  -(convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume
      (lpInftyMulL2 (h2ToLInftyL v) (h2Momentum v))) -
    (b - 1) • convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume
      (lpInftyMulL2 (h2DerivToLInftyL v) (h2Momentum v))

/-- Definitional formula for `Papers.«arxiv-2408.07043».mollifyMomentumTimeDerivLp`. -/
theorem mollifyMomentumTimeDerivLp_def (b : ℝ) (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    mollifyMomentumTimeDerivLp b n v =
      -(convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume
          (lpInftyMulL2 (h2ToLInftyL v) (h2Momentum v))) -
        (b - 1) • convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume
          (lpInftyMulL2 (h2DerivToLInftyL v) (h2Momentum v)) := by
  unfold mollifyMomentumTimeDerivLp; rfl

/-- Continuity of `mollifyMomentumTimeDerivLp b n : H²(ℝ) → L²(ℝ)`. -/
theorem continuous_mollifyMomentumTimeDerivLp (b : ℝ) (n : ℕ) :
    Continuous (mollifyMomentumTimeDerivLp b n) := by
  have heq : mollifyMomentumTimeDerivLp b n = fun v : Wkp (volume : Measure ℝ) ⊤ 2 2 ↦
      -(convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume
          (lpInftyMulL2 (h2ToLInftyL v) (h2Momentum v))) -
        (b - 1) • convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume
          (lpInftyMulL2 (h2DerivToLInftyL v) (h2Momentum v)) :=
    funext (mollifyMomentumTimeDerivLp_def b n)
  rw [heq]
  have h1 : Continuous fun v : Wkp (volume : Measure ℝ) ⊤ 2 2 ↦
      -(convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume
        (lpInftyMulL2 (h2ToLInftyL v) (h2Momentum v))) :=
    ((convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume).continuous.comp
      (lpInftyMulL2.continuous₂.comp
        (h2ToLInftyL.continuous.prodMk continuous_h2Momentum))).neg
  have h2 : Continuous fun v : Wkp (volume : Measure ℝ) ⊤ 2 2 ↦
      (b - 1) • convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume
        (lpInftyMulL2 (h2DerivToLInftyL v) (h2Momentum v)) :=
    Continuous.const_smul
      ((convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume).continuous.comp
        (lpInftyMulL2.continuous₂.comp
          (h2DerivToLInftyL.continuous.prodMk continuous_h2Momentum))) (b - 1 : ℝ)
  exact h1.sub h2

/-- Differentiability of `s ↦ mollifyMomentumLp n (u s)` in `L²(ℝ)` along `[0, ∞)`. -/
theorem hasDerivWithinAt_mollifyMomentumLp {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t))) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s : ℝ ↦ mollifyMomentumLp n (u s))
      (mollifyMomentumTimeDerivLp b n (u t)) (Ici 0) t := by
  let ψ : ℝ → ℝ := fun z ↦ rho n z - deriv (deriv (rho n)) z
  have hψ : Integrable ψ volume := (integrable_rho n).sub (integrable_deriv2_rho n)
  let T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ψ volume
  have hsol := ((isWeakBFamilySolution_iff_hasDerivWithinAt_l2 b _).mp hw).2 t ht
  have hval : (fun s : ℝ ↦ h2ValueL (u s)) = fun s ↦ h1ValueL (h2ToH1L (u s)) :=
    funext fun s ↦ h2ValueL_apply (u s)
  rw [← hval] at hsol
  have hcomp := T.hasFDerivAt.comp_hasDerivWithinAt t hsol
  have heq_f : (fun s : ℝ ↦ mollifyMomentumLp n (u s)) = fun s ↦ T (h2ValueL (u s)) :=
    funext fun s ↦ mollifyMomentumLp_eq_convolutionLp n (u s)
  rw [heq_f]
  refine hcomp.congr_deriv ?_
  apply Lp.ext
  let flux_neg : Lp ℝ 2 (volume : Measure ℝ) := -bFamilyFluxDeriv b (h2ToH1L (u t))
  have hT_ae : (T flux_neg : ℝ → ℝ) =ᵐ[volume] ψ ⋆[lsmul ℝ ℝ, volume] (flux_neg : ℝ → ℝ) := by
    have hcon : T flux_neg =
        convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ψ volume
          ((Lp.memLp flux_neg).toLp (flux_neg : ℝ → ℝ)) := by
      rw [Lp.toLp_coeFn]
    rw [hcon]
    exact convolutionLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hψ (Lp.memLp flux_neg)
  let f1 := lpInftyMulL2 (h2ToLInftyL (u t)) (h2Momentum (u t))
  let f2 := lpInftyMulL2 (h2DerivToLInftyL (u t)) (h2Momentum (u t))
  have hf1_ae : (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume f1 :
      ℝ → ℝ) =ᵐ[volume] deriv (rho n) ⋆[lsmul ℝ ℝ, volume] (f1 : ℝ → ℝ) := by
    have hcon : convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume f1 =
        convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume
          ((Lp.memLp f1).toLp (f1 : ℝ → ℝ)) := by
      rw [Lp.toLp_coeFn]
    rw [hcon]
    exact convolutionLp_ae_eq_convolution (by norm_num) (integrable_deriv_rho n) (Lp.memLp f1)
  have hf2_ae : (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume f2 :
      ℝ → ℝ) =ᵐ[volume] rho n ⋆[lsmul ℝ ℝ, volume] (f2 : ℝ → ℝ) := by
    have hcon : convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume f2 =
        convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume
          ((Lp.memLp f2).toLp (f2 : ℝ → ℝ)) := by
      rw [Lp.toLp_coeFn]
    rw [hcon]
    exact convolutionLp_ae_eq_convolution (by norm_num) (integrable_rho n) (Lp.memLp f2)
  have hmoll_eq : ∀ x : ℝ,
      (ψ ⋆[lsmul ℝ ℝ, volume] (flux_neg : ℝ → ℝ)) x =
        -(deriv (rho n) ⋆[lsmul ℝ ℝ, volume] (f1 : ℝ → ℝ)) x -
          (b - 1) * (rho n ⋆[lsmul ℝ ℝ, volume] (f2 : ℝ → ℝ)) x := by
    intro x
    rw [convolution_eq_integral_sub x, convolution_eq_integral_sub x,
      convolution_eq_integral_sub x]
    have hL : ∫ y : ℝ, ψ (x - y) * flux_neg y =
        -inner ℝ (h2Momentum (rhoShiftH2 n x)) (bFamilyFluxDeriv b (h2ToH1L (u t))) := by
      rw [L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [h2Momentum_ae (rhoShiftH2 n x), h2ValueL_rhoShiftH2_ae n x,
        h2SecondDerivL_rhoShiftH2_ae n x,
        Lp.coeFn_neg (bFamilyFluxDeriv b (h2ToH1L (u t)))] with y hm hv hs hneg
      simp only [RCLike.inner_apply, conj_trivial]
      have hfn : flux_neg y = -bFamilyFluxDeriv b (h2ToH1L (u t)) y := by
        change (-bFamilyFluxDeriv b (h2ToH1L (u t)) : Lp ℝ 2 volume) y = _
        rw [hneg, Pi.neg_apply]
      dsimp only [ψ]
      rw [hfn, hm, hv, hs]
      ring
    have hR1 : ∫ y : ℝ, h2DerivL (rhoShiftH2 n x) y * (h2ValueL (u t) y * h2Momentum (u t) y) =
        -(∫ y : ℝ, deriv (rho n) (x - y) * f1 y) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [h2DerivL_rhoShiftH2_ae n x,
        lpInftyMulL2_ae (h2ToLInftyL (u t)) (h2Momentum (u t)),
        h2ToLInftyL_ae_eq (u t)] with y hd hf1 hu'
      dsimp only [f1]
      rw [hd, hf1, hu']
      ring
    have hR2 : ∫ y : ℝ, h2ValueL (rhoShiftH2 n x) y * (h2DerivL (u t) y * h2Momentum (u t) y) =
        ∫ y : ℝ, rho n (x - y) * f2 y := by
      refine integral_congr_ae ?_
      filter_upwards [h2ValueL_rhoShiftH2_ae n x,
        lpInftyMulL2_ae (h2DerivToLInftyL (u t)) (h2Momentum (u t)),
        h2DerivToLInftyL_ae_eq (u t)] with y hv hf2 hd'
      dsimp only [f2]
      rw [hv, hf2, hd']
    rw [hL, inner_h2Momentum_bFamilyFluxDeriv_eq b (rhoShiftH2 n x) (u t), hR1, hR2]
  filter_upwards [hT_ae,
    Lp.coeFn_sub (-(convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume f1))
      ((b - 1) • convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume f2),
    Lp.coeFn_neg (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume f1),
    Lp.coeFn_smul (b - 1) (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume f2),
    hf1_ae, hf2_ae] with x hT hsub hneg hsmul hf1 hf2
  change T flux_neg x = mollifyMomentumTimeDerivLp b n (u t) x
  rw [hT, hmoll_eq x, mollifyMomentumTimeDerivLp_def, hsub, Pi.sub_apply, hneg, Pi.neg_apply,
    hsmul, Pi.smul_apply, smul_eq_mul, hf1, hf2]

/-- Transport integration by parts for the negative part of `mollifyMomentumLp n v`:
`2 ⟪lpMinZero (m_n), -u * (m_n)_x⟫ = ⟪lpMinZero (m_n), u' * lpMinZero (m_n)⟫`. -/
theorem two_mul_inner_lpMinZero_transport (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    2 * inner ℝ (lpMinZero (mollifyMomentumLp n v))
        (-lpInftyMulL2 (h2ToLInftyL v)
          (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume (h2Momentum v))) =
      inner ℝ (lpMinZero (mollifyMomentumLp n v))
        (lpInftyMulL2 (h2DerivToLInftyL v) (lpMinZero (mollifyMomentumLp n v))) := by
  let M_n : ℝ → ℝ := rho n ⋆[lsmul ℝ ℝ, volume] (h2Momentum v : ℝ → ℝ)
  let M'_n : ℝ → ℝ := deriv (rho n) ⋆[lsmul ℝ ℝ, volume] (h2Momentum v : ℝ → ℝ)
  have hM_deriv : ∀ x : ℝ, HasDerivAt M_n (M'_n x) x := fun x ↦
    (hasCompactSupport_rho n).hasDerivAt_convolution_left (lsmul ℝ ℝ)
      ((contDiff_rho n).of_le one_le_two) ((Lp.memLp (h2Momentum v)).locallyIntegrable one_le_two) x
  have hM_cont : Continuous M_n :=
    continuous_iff_continuousAt.mpr fun x ↦ (hM_deriv x).continuousAt
  have hM'_cont : Continuous M'_n :=
    (hasCompactSupport_deriv_rho n).continuous_convolution_left (lsmul ℝ ℝ)
      (continuous_deriv_rho n) ((Lp.memLp (h2Momentum v)).locallyIntegrable one_le_two)
  have hM_ae : (mollifyMomentumLp n v : ℝ → ℝ) =ᵐ[volume] M_n :=
    mollifyMomentumLp_ae_convolution n v
  have hM'_ae : (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume
      (h2Momentum v) : ℝ → ℝ) =ᵐ[volume] M'_n := by
    have hcon : convolutionLp (by norm_num) (deriv (rho n)) volume (h2Momentum v) =
        convolutionLp (by norm_num) (deriv (rho n)) volume
          ((Lp.memLp (h2Momentum v)).toLp (h2Momentum v : ℝ → ℝ)) := by
      rw [Lp.toLp_coeFn]
    rw [hcon]
    exact convolutionLp_ae_eq_convolution (by norm_num) (integrable_deriv_rho n)
      (Lp.memLp (h2Momentum v))
  let uRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hu_ae : uRep =ᵐ[volume] (h2ToLInftyL v : ℝ → ℝ) := by
    have h1 := W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (h2ToH1L v) finrank_real_lt_two
    have h2 : (h2ValueL v : ℝ → ℝ) =ᵐ[volume] uRep := by
      refine h1.mono fun y hy ↦ ?_
      change (W1p.value (h2ToH1L v) : ℝ → ℝ) y = uRep y at hy
      rwa [← coeFn_h1ValueL (h2ToH1L v) y, ← h2ValueL_apply v] at hy
    exact h2.symm.trans (h2ToLInftyL_ae_eq v).symm
  have hv_ae : vRep =ᵐ[volume] (h2DerivToLInftyL v : ℝ → ℝ) := by
    have h1 := W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (h2DerivToH1L v) finrank_real_lt_two
    have h2 : (h2DerivL v : ℝ → ℝ) =ᵐ[volume] vRep := by
      refine h1.mono fun y hy ↦ ?_
      change (W1p.value (h2DerivToH1L v) : ℝ → ℝ) y = vRep y at hy
      rwa [← coeFn_h1ValueL (h2DerivToH1L v) y, h1ValueL_h2DerivToH1L] at hy
    exact h2.symm.trans (h2DerivToLInftyL_ae_eq v).symm
  have hu_bd : ∀ x : ℝ, |uRep x| ≤ ‖h2ToLInftyL v‖ := fun x ↦
    abs_morreyRepresentative_h2ToH1L_le v x
  have hv_bd : ∀ x : ℝ, |vRep x| ≤ ‖h2DerivToLInftyL v‖ := fun x ↦
    abs_morreyRepresentative_h2DerivToH1L_le v x
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ_deriv : Continuous (deriv χ) := χ.contDiff.continuous_deriv (le_refl 1)
  obtain ⟨B₁, hB₁⟩ := hχ_deriv.bounded_above_of_compact_support χ.hasCompactSupport.deriv
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  have hM2_int : Integrable (fun x : ℝ ↦ (min (M_n x) 0) ^ 2) volume := by
    refine ((Lp.memLp (lpMinZero (mollifyMomentumLp n v))).integrable_mul
      (Lp.memLp (lpMinZero (mollifyMomentumLp n v)))).congr ?_
    filter_upwards [lpMinZero_ae (mollifyMomentumLp n v), hM_ae] with x h1 h2
    simp only [Pi.mul_apply, h1, h2, sq]
  let G1 : ℝ → ℝ := fun x ↦ vRep x * (min (M_n x) 0) ^ 2
  let G2 : ℝ → ℝ := fun x ↦ 2 * uRep x * min (M_n x) 0 * M'_n x
  have hG1_int : Integrable G1 volume :=
    hM2_int.bdd_mul (W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0))
      (h2DerivToH1L v) finrank_real_lt_two).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hv_bd x)
  have hG2_int : Integrable G2 volume := by
    have hMM'_int : Integrable (fun x : ℝ ↦ min (M_n x) 0 * M'_n x) volume := by
      refine ((Lp.memLp (lpMinZero (mollifyMomentumLp n v))).integrable_mul
        (Lp.memLp (convolutionLp (by norm_num) (deriv (rho n)) volume (h2Momentum v)))).congr ?_
      filter_upwards [lpMinZero_ae (mollifyMomentumLp n v), hM_ae, hM'_ae] with x h1 h2 h3
      simp only [Pi.mul_apply, h1, h2, h3]
    have hc : Continuous fun x : ℝ ↦ 2 * uRep x :=
      continuous_const.mul (W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0))
        (h2ToH1L v) finrank_real_lt_two)
    have hbdd : ∀ x : ℝ, ‖2 * uRep x‖ ≤ 2 * ‖h2ToLInftyL v‖ := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (hu_bd x) two_pos.le
    exact (hMM'_int.bdd_mul hc.aestronglyMeasurable (.of_forall hbdd)).congr
      (.of_forall fun x ↦ by dsimp only [G2]; ring)
  have hUM_int : Integrable (fun x : ℝ ↦ uRep x * (min (M_n x) 0) ^ 2) volume :=
    hM2_int.bdd_mul (W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0))
      (h2ToH1L v) finrank_real_lt_two).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bd x)
  have hG_cont : Continuous (fun x ↦ G1 x + G2 x) := by
    have hv_c := W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0))
      (h2DerivToH1L v) finrank_real_lt_two
    have hu_c := W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0))
      (h2ToH1L v) finrank_real_lt_two
    exact (hv_c.mul ((hM_cont.min continuous_const).pow 2)).add
      (((continuous_const.mul hu_c).mul (hM_cont.min continuous_const)).mul hM'_cont)
  have hUM_cont : Continuous (fun x : ℝ ↦ uRep x * (min (M_n x) 0) ^ 2) :=
    (W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0))
      (h2ToH1L v) finrank_real_lt_two).mul ((hM_cont.min continuous_const).pow 2)
  have hstep (k : ℕ) :
      ∫ x : ℝ, (((k : ℝ) + 1)⁻¹ * deriv χ (x / ((k : ℝ) + 1)) * (uRep x * (min (M_n x) 0) ^ 2) +
        χ (x / ((k : ℝ) + 1)) * (G1 x + G2 x)) = 0 := by
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    let w : ℝ → ℝ := fun x ↦ χ (x / R) * (uRep x * (min (M_n x) 0) ^ 2)
    let w' : ℝ → ℝ := fun x ↦ R⁻¹ * deriv χ (x / R) * (uRep x * (min (M_n x) 0) ^ 2) +
      χ (x / R) * (G1 x + G2 x)
    have hwd : ∀ x : ℝ, HasDerivAt w (w' x) x := fun x ↦ by
      have hχd : HasDerivAt (fun y : ℝ ↦ χ (y / R)) (R⁻¹ * deriv χ (x / R)) x := by
        have hsc : HasDerivAt (fun y : ℝ ↦ y / R) R⁻¹ x := by
          simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const R⁻¹
        simpa only [Function.comp_def, mul_comm] using
          ((χ.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x hsc
      have hum_d : HasDerivAt (fun y : ℝ ↦ uRep y * (min (M_n y) 0) ^ 2) (G1 x + G2 x) x := by
        have hu_d : HasDerivAt uRep (vRep x) x := hasDerivAt_morreyRepresentative_h2ToH1L v x
        have hm_d := (hasDerivAt_negPartSq (M_n x)).comp x (hM_deriv x)
        refine (hu_d.mul hm_d).congr_deriv ?_
        dsimp only [Function.comp_def, G1, G2]; ring
      exact (hχd.mul hum_d).congr_deriv (by dsimp only [w'])
    have hnot_tsupp : ∀ x : ℝ, 3 * R ≤ |x| → x / R ∉ tsupport (deriv χ) ∧ x / R ∉ tsupport χ := by
      intro x hx
      have hnot : x / R ∉ tsupport χ := by
        rw [χ.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
          abs_of_pos hR, not_le]
        exact (lt_div_iff₀ hR).mpr (by linarith)
      exact ⟨fun h ↦ hnot (tsupport_deriv_subset h), hnot⟩
    have hsupp : ∀ x : ℝ, 3 * R ≤ |x| → w' x = 0 := fun x hx ↦ by
      have hn := hnot_tsupp x hx
      dsimp only [w']
      rw [image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2,
        mul_zero, zero_mul, zero_mul, zero_add]
    have hI : ∫ x : ℝ, w' x = ∫ x in (-3 * R)..(3 * R), w' x := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hsupp x ?_
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h1 | h2
      · exact (neg_le_abs x).trans' (by linarith)
      · exact h2.le.trans (le_abs_self x)
    have hw'_cont : Continuous w' :=
      ((continuous_const.mul (hχ_deriv.comp (continuous_id.div_const R))).mul hUM_cont).add
        ((χ.continuous.comp (continuous_id.div_const R)).mul hG_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -3 * R) (b := 3 * R)
      (fun x _ ↦ hwd x) (hw'_cont.intervalIntegrable _ _)
    have hw_p : w (3 * R) = 0 := by
      have hn := hnot_tsupp (3 * R) (by rw [abs_of_pos (by linarith)])
      dsimp only [w]; rw [image_eq_zero_of_notMem_tsupport hn.2, zero_mul]
    have hw_m : w (-3 * R) = 0 := by
      have hn := hnot_tsupp (-3 * R) (by rw [show -3 * R = -(3 * R) by ring, abs_neg,
        abs_of_pos (by linarith)])
      dsimp only [w]; rw [image_eq_zero_of_notMem_tsupport hn.2, zero_mul]
    rw [hI, hftc, hw_p, hw_m, sub_zero]
  have hlim : Tendsto (fun k : ℕ ↦
      ∫ x : ℝ, (((k : ℝ) + 1)⁻¹ * deriv χ (x / ((k : ℝ) + 1)) * (uRep x * (min (M_n x) 0) ^ 2) +
        χ (x / ((k : ℝ) + 1)) * (G1 x + G2 x)))
      atTop (𝓝 (∫ x : ℝ, (G1 x + G2 x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ ↦ B₁ * |uRep x * (min (M_n x) 0) ^ 2| + |G1 x + G2 x|) ?_
      ((hUM_int.abs.const_mul B₁).add (hG1_int.add hG2_int).abs) ?_ ?_
    · intro k
      exact (((continuous_const.mul (hχ_deriv.comp (continuous_id.div_const _))).mul
        hUM_cont).add ((χ.continuous.comp (continuous_id.div_const _)).mul
          hG_cont)).aestronglyMeasurable
    · intro k
      refine .of_forall fun x ↦ ?_
      have hder_bd : |deriv χ (x / ((k : ℝ) + 1))| ≤ B₁ := by
        simpa only [Real.norm_eq_abs] using hB₁ (x / ((k : ℝ) + 1))
      have hχ_bd : |χ (x / ((k : ℝ) + 1))| ≤ 1 := by
        rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
      have hinv_bd : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [Real.norm_eq_abs]
      calc |((k : ℝ) + 1)⁻¹ * deriv χ (x / ((k : ℝ) + 1)) * (uRep x * (min (M_n x) 0) ^ 2) +
            χ (x / ((k : ℝ) + 1)) * (G1 x + G2 x)|
          ≤ |((k : ℝ) + 1)⁻¹ * deriv χ (x / ((k : ℝ) + 1)) * (uRep x * (min (M_n x) 0) ^ 2)| +
            |χ (x / ((k : ℝ) + 1)) * (G1 x + G2 x)| := abs_add_le _ _
        _ = ((k : ℝ) + 1)⁻¹ * |deriv χ (x / ((k : ℝ) + 1))| * |uRep x * (min (M_n x) 0) ^ 2| +
            |χ (x / ((k : ℝ) + 1))| * |G1 x + G2 x| := by
            simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k : ℝ) + 1)⁻¹)]
        _ ≤ 1 * B₁ * |uRep x * (min (M_n x) 0) ^ 2| + 1 * |G1 x + G2 x| := by gcongr
        _ = B₁ * |uRep x * (min (M_n x) 0) ^ 2| + |G1 x + G2 x| := by ring
    · refine .of_forall fun x ↦ ?_
      have hdiv_t : Tendsto (fun k : ℕ ↦ x / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
            atTop (𝓝 1)))
      have hinv_t : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
            atTop (𝓝 1)))
      have ht1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * deriv χ (x / ((k : ℝ) + 1)) *
          (uRep x * (min (M_n x) 0) ^ 2)) atTop (𝓝 0) := by
        have hd_t : Tendsto (fun k : ℕ ↦ deriv χ (x / ((k : ℝ) + 1))) atTop (𝓝 (deriv χ 0)) :=
          (hχ_deriv.continuousAt.tendsto).comp hdiv_t
        simpa only [zero_mul] using (hinv_t.mul hd_t).mul_const _
      have ht2 : Tendsto (fun k : ℕ ↦ χ (x / ((k : ℝ) + 1)) * (G1 x + G2 x))
          atTop (𝓝 (G1 x + G2 x)) := by
        have hχ_t : Tendsto (fun k : ℕ ↦ χ (x / ((k : ℝ) + 1))) atTop (𝓝 (χ 0)) :=
          (χ.continuous.continuousAt.tendsto).comp hdiv_t
        simpa only [hχ0, one_mul] using hχ_t.mul_const _
      simpa only [zero_add] using ht1.add ht2
  have hG_zero : (∫ x : ℝ, G1 x) + ∫ x : ℝ, G2 x = 0 := by
    have hsum : ∫ x : ℝ, (G1 x + G2 x) = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hstep k).symm)
    rwa [integral_add hG1_int hG2_int] at hsum
  have hL : 2 * inner ℝ (lpMinZero (mollifyMomentumLp n v))
      (-lpInftyMulL2 (h2ToLInftyL v)
        (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume (h2Momentum v))) =
      -(∫ x : ℝ, G2 x) := by
    rw [L2.inner_def, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [lpMinZero_ae (mollifyMomentumLp n v), hM_ae,
      Lp.coeFn_neg (lpInftyMulL2 (h2ToLInftyL v)
        (convolutionLp (by norm_num) (deriv (rho n)) volume (h2Momentum v))),
      lpInftyMulL2_ae (h2ToLInftyL v)
        (convolutionLp (by norm_num) (deriv (rho n)) volume (h2Momentum v)),
      hu_ae, hM'_ae] with x hm1 hm2 hneg hlpinfty hu' hm'
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [G2]
    rw [hm1, hm2, hneg, Pi.neg_apply, hlpinfty, ← hu', hm']
    ring
  have hR : inner ℝ (lpMinZero (mollifyMomentumLp n v))
      (lpInftyMulL2 (h2DerivToLInftyL v) (lpMinZero (mollifyMomentumLp n v))) =
      ∫ x : ℝ, G1 x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpMinZero_ae (mollifyMomentumLp n v), hM_ae,
      lpInftyMulL2_ae (h2DerivToLInftyL v) (lpMinZero (mollifyMomentumLp n v)),
      hv_ae] with x hm1 hm2 hlpinfty hv'
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [G1]
    rw [hlpinfty, hm1, hm2, ← hv']
    ring
  rw [hL, hR]
  linarith [hG_zero]

end Papers.arxiv_2408_07043
