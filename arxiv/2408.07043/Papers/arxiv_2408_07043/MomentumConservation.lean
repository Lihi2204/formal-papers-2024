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

public import Papers.arxiv_2408_07043.MomentumSign

/-!
# Global `L¹` Integrability, Mass Conservation, and `L¹` Continuity of Momentum

This file establishes global `L¹(ℝ)` integrability, total-momentum conservation `\eqref{conserved}`,
`L¹`/`H¹` solution bounds, and strong `L¹(ℝ)` continuity of signed momentum curves for global
`H²(ℝ)` weak solutions of the `b`-family equation.

## Main declarations

* `Papers.«arxiv-2408.07043».integrable_bFamilyMomFlux_and_norm_le`
* `Papers.«arxiv-2408.07043».integrable_h2Momentum_of_nonneg`,
  `Papers.«arxiv-2408.07043».integral_h2Momentum_eq_of_nonneg`,
  `Papers.«arxiv-2408.07043».integral_abs_h2Momentum_eq_of_nonneg`,
  `Papers.«arxiv-2408.07043».integrable_h2ValueL_of_nonneg_h2Momentum`,
  `Papers.«arxiv-2408.07043».integrable_h2DerivL_of_nonneg_h2Momentum`,
  `Papers.«arxiv-2408.07043».integral_abs_h2ValueL_le_integral_h2Momentum`,
  `Papers.«arxiv-2408.07043».integral_abs_h2DerivL_le_integral_h2Momentum`,
  `Papers.«arxiv-2408.07043».norm_h2ToH1L_le_of_nonneg_h2Momentum`
* `Papers.«arxiv-2408.07043».integrable_h2Momentum_of_nonpos`,
  `Papers.«arxiv-2408.07043».integral_h2Momentum_eq_of_nonpos`,
  `Papers.«arxiv-2408.07043».integral_abs_h2Momentum_eq_of_nonpos`
* `Papers.«arxiv-2408.07043».tendsto_h2Momentum_l1_of_nonneg`,
  `Papers.«arxiv-2408.07043».tendsto_h2Momentum_l1_of_nonpos`

## Source correspondence

* `preprint.tex`: `\eqref{conserved}` (lines 244–245),
  `\eqref{p-estimate}` (lines 311–314), Section 4 (`TH1`), Section 5 (`TH4`).

## Formalization notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric RealLineHelmholtz Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! ### Cutoff test functions and global `L¹` mass conservation `\eqref{conserved}` -/

private def h2OfContDiffCompact' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  h2OfContDiff hf (hf.continuous.memLp_of_hasCompactSupport hc)
    ((hf.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hc.deriv)
    ((hf.deriv'.continuous_deriv (le_refl 1)).memLp_of_hasCompactSupport hc.deriv.deriv)

private lemma h2ValueL_h2OfContDiffCompact'_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    (h2ValueL (h2OfContDiffCompact' hf hc) : ℝ → ℝ) =ᵐ[volume] f := by
  unfold h2OfContDiffCompact'; exact h2ValueL_h2OfContDiff_ae hf _ _ _

private lemma h2DerivL_h2OfContDiffCompact'_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    (h2DerivL (h2OfContDiffCompact' hf hc) : ℝ → ℝ) =ᵐ[volume] deriv f := by
  unfold h2OfContDiffCompact'; exact h2DerivL_h2OfContDiff_ae hf _ _ _

private def stdBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private lemma contDiff_stdBump_div (r : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ stdBump (x / r)) :=
  (stdBump.contDiff (n := 2)).comp (contDiff_id.div_const r)

private lemma hasCompactSupport_stdBump_div {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (fun x : ℝ ↦ stdBump (x / r)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * r))
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hmem : x / r ∈ Function.support stdBump := hx
  rw [stdBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
    abs_of_pos hr] at hmem
  exact ((div_lt_iff₀ hr).mp hmem).le

private def cutoffH2 {r : ℝ} (hr : 0 < r) : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  h2OfContDiffCompact' (contDiff_stdBump_div r) (hasCompactSupport_stdBump_div hr)

private lemma h2ValueL_cutoffH2_ae {r : ℝ} (hr : 0 < r) :
    (h2ValueL (cutoffH2 hr) : ℝ → ℝ) =ᵐ[volume] fun x ↦ stdBump (x / r) :=
  h2ValueL_h2OfContDiffCompact'_ae (contDiff_stdBump_div r) (hasCompactSupport_stdBump_div hr)

private lemma h2DerivL_cutoffH2_ae {r : ℝ} (hr : 0 < r) :
    (h2DerivL (cutoffH2 hr) : ℝ → ℝ) =ᵐ[volume] fun x ↦ r⁻¹ * deriv stdBump (x / r) := by
  refine (h2DerivL_h2OfContDiffCompact'_ae (contDiff_stdBump_div r)
    (hasCompactSupport_stdBump_div hr)).trans (.of_forall fun x ↦ ?_)
  have h1 := ((stdBump.contDiff (n := 1)).differentiable one_ne_zero (x / r)).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ y / r) r⁻¹ x := by
    simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const r⁻¹
  simpa only [Function.comp_def, mul_comm] using (h1.comp x h2).deriv

private lemma integral_abs_mul_le_norm (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, |f x * g x| ≤ ‖f‖ * ‖g‖ := by
  let af : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let ag : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have haf_n : ‖af‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp,
      eLpNorm_norm (f : ℝ → ℝ) (Lp.aestronglyMeasurable f)]
  have hag_n : ‖ag‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (Lp.memLp g).norm.coeFn_toLp,
      eLpNorm_norm (g : ℝ → ℝ) (Lp.aestronglyMeasurable g)]
  have hin : ∫ x : ℝ, |f x * g x| = inner ℝ af ag := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hx hy
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  rw [hin, ← haf_n, ← hag_n]
  exact real_inner_le_norm af ag

/-- Uniform `L¹(ℝ)` integrability and norm bound on the divergence-form momentum flux along any
continuous curve `u : [0, ∞) → H²(ℝ)` on a compact interval `uIcc a c ⊆ [0, ∞)`. -/
theorem integrable_bFamilyMomFlux_and_norm_le {b : ℝ} {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hu : ContinuousOn u (Ici 0)) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ s ∈ uIcc a c,
      Integrable (fun x : ℝ ↦ h2ValueL (u s) x * h2Momentum (u s) x +
        ((b - 1) / 2) * ((h2ValueL (u s) x) ^ 2 - (h2DerivL (u s) x) ^ 2)) volume ∧
      ∫ x : ℝ, |h2ValueL (u s) x * h2Momentum (u s) x +
        ((b - 1) / 2) * ((h2ValueL (u s) x) ^ 2 - (h2DerivL (u s) x) ^ 2)| ≤ C_u := by
  have hsub : uIcc a c ⊆ Ici 0 := fun _ hx ↦ by
    rcases le_total a c with hac | hca
    · rw [uIcc_of_le hac] at hx; exact ha.trans hx.1
    · rw [uIcc_of_ge hca] at hx; exact hc.trans hx.1
  obtain ⟨Mv, hMv⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((h2ValueL.continuous.comp_continuousOn hu).mono hsub).norm
  obtain ⟨Md, hMd⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((h2DerivL.continuous.comp_continuousOn hu).mono hsub).norm
  obtain ⟨Mm, hMm⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((continuous_h2Momentum.comp_continuousOn hu).mono hsub).norm
  let C_u : ℝ := max Mv 0 * max Mm 0 + |b - 1| / 2 * ((max Mv 0) ^ 2 + (max Md 0) ^ 2)
  refine ⟨C_u, by positivity, fun s hs ↦ ?_⟩
  have hMv_s : ‖h2ValueL (u s)‖ ≤ max Mv 0 := by
    have h0 : ‖h2ValueL (u s)‖ ≤ Mv := by
      simpa only [Function.comp_def, Real.norm_eq_abs, abs_norm] using hMv s hs
    exact h0.trans (le_max_left _ _)
  have hMd_s : ‖h2DerivL (u s)‖ ≤ max Md 0 := by
    have h0 : ‖h2DerivL (u s)‖ ≤ Md := by
      simpa only [Function.comp_def, Real.norm_eq_abs, abs_norm] using hMd s hs
    exact h0.trans (le_max_left _ _)
  have hMm_s : ‖h2Momentum (u s)‖ ≤ max Mm 0 := by
    have h0 : ‖h2Momentum (u s)‖ ≤ Mm := by
      simpa only [Function.comp_def, Real.norm_eq_abs, abs_norm] using hMm s hs
    exact h0.trans (le_max_left _ _)
  have hi1 : Integrable (fun x : ℝ ↦ h2ValueL (u s) x * h2Momentum (u s) x) volume :=
    (Lp.memLp (h2ValueL (u s))).integrable_mul (Lp.memLp (h2Momentum (u s)))
  have hi2 : Integrable (fun x : ℝ ↦ (h2ValueL (u s) x) ^ 2) volume :=
    ((Lp.memLp (h2ValueL (u s))).integrable_mul (Lp.memLp (h2ValueL (u s)))).congr
      (.of_forall fun x ↦ by simp [sq])
  have hi3 : Integrable (fun x : ℝ ↦ (h2DerivL (u s) x) ^ 2) volume :=
    ((Lp.memLp (h2DerivL (u s))).integrable_mul (Lp.memLp (h2DerivL (u s)))).congr
      (.of_forall fun x ↦ by simp [sq])
  have hiG := hi1.add ((hi2.sub hi3).const_mul ((b - 1) / 2))
  refine ⟨hiG, ?_⟩
  have h1 : ∫ x : ℝ, |h2ValueL (u s) x * h2Momentum (u s) x| ≤ max Mv 0 * max Mm 0 :=
    (integral_abs_mul_le_norm (h2ValueL (u s)) (h2Momentum (u s))).trans (by gcongr)
  have h2 : ∫ x : ℝ, (h2ValueL (u s) x) ^ 2 ≤ (max Mv 0) ^ 2 := by
    have hsq : ∫ x : ℝ, |(h2ValueL (u s) x) ^ 2| ≤ ‖h2ValueL (u s)‖ * ‖h2ValueL (u s)‖ := by
      simpa only [sq] using integral_abs_mul_le_norm (h2ValueL (u s)) (h2ValueL (u s))
    have heq_nn : ∫ x : ℝ, (h2ValueL (u s) x) ^ 2 = ∫ x : ℝ, |(h2ValueL (u s) x) ^ 2| :=
      integral_congr_ae (.of_forall fun x ↦ (abs_of_nonneg (sq_nonneg _)).symm)
    rw [heq_nn]
    exact hsq.trans (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hMv_s 2)
  have h3 : ∫ x : ℝ, (h2DerivL (u s) x) ^ 2 ≤ (max Md 0) ^ 2 := by
    have hsq : ∫ x : ℝ, |(h2DerivL (u s) x) ^ 2| ≤ ‖h2DerivL (u s)‖ * ‖h2DerivL (u s)‖ := by
      simpa only [sq] using integral_abs_mul_le_norm (h2DerivL (u s)) (h2DerivL (u s))
    have heq_nn : ∫ x : ℝ, (h2DerivL (u s) x) ^ 2 = ∫ x : ℝ, |(h2DerivL (u s) x) ^ 2| :=
      integral_congr_ae (.of_forall fun x ↦ (abs_of_nonneg (sq_nonneg _)).symm)
    rw [heq_nn]
    exact hsq.trans (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hMd_s 2)
  have hpt : ∀ x : ℝ, |h2ValueL (u s) x * h2Momentum (u s) x +
        ((b - 1) / 2) * ((h2ValueL (u s) x) ^ 2 - (h2DerivL (u s) x) ^ 2)| ≤
      |h2ValueL (u s) x * h2Momentum (u s) x| +
        (|b - 1| / 2) * ((h2ValueL (u s) x) ^ 2 + (h2DerivL (u s) x) ^ 2) := fun x ↦ by
    calc |h2ValueL (u s) x * h2Momentum (u s) x +
            ((b - 1) / 2) * ((h2ValueL (u s) x) ^ 2 - (h2DerivL (u s) x) ^ 2)|
        ≤ |h2ValueL (u s) x * h2Momentum (u s) x| +
            |((b - 1) / 2) * ((h2ValueL (u s) x) ^ 2 - (h2DerivL (u s) x) ^ 2)| := abs_add_le _ _
      _ = |h2ValueL (u s) x * h2Momentum (u s) x| +
            (|b - 1| / 2) * |(h2ValueL (u s) x) ^ 2 - (h2DerivL (u s) x) ^ 2| := by
          rw [abs_mul ((b - 1) / 2), abs_div (b - 1) 2, abs_of_pos (a := (2 : ℝ)) two_pos]
      _ ≤ |h2ValueL (u s) x * h2Momentum (u s) x| +
            (|b - 1| / 2) * ((h2ValueL (u s) x) ^ 2 + (h2DerivL (u s) x) ^ 2) := by
          gcongr
          calc |(h2ValueL (u s) x) ^ 2 - (h2DerivL (u s) x) ^ 2|
              ≤ |(h2ValueL (u s) x) ^ 2| + |(h2DerivL (u s) x) ^ 2| := abs_sub _ _
            _ = (h2ValueL (u s) x) ^ 2 + (h2DerivL (u s) x) ^ 2 := by
                rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  have hi_23 : Integrable (fun x : ℝ ↦ (h2ValueL (u s) x) ^ 2 + (h2DerivL (u s) x) ^ 2) volume :=
    hi2.add hi3
  have hi_rhs : Integrable (fun x : ℝ ↦ |h2ValueL (u s) x * h2Momentum (u s) x| +
      (|b - 1| / 2) * ((h2ValueL (u s) x) ^ 2 + (h2DerivL (u s) x) ^ 2)) volume :=
    hi1.abs.add (hi_23.const_mul (|b - 1| / 2))
  refine (integral_mono hiG.abs hi_rhs hpt).trans ?_
  rw [integral_add hi1.abs (hi_23.const_mul (|b - 1| / 2)), integral_const_mul,
    integral_add hi2 hi3]
  dsimp only [C_u]; gcongr

private lemma integrable_and_integral_h2Momentum_eq_of_nonneg {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (h2Momentum (u t) : ℝ → ℝ) volume ∧
      ∫ x : ℝ, h2Momentum (u t) x = ∫ x : ℝ, h2Momentum (u 0) x := by
  have ht_nn : 0 ≤ᵐ[volume] (h2Momentum (u t) : ℝ → ℝ) :=
    h2Momentum_ae_nonneg_of_initial hu hw hm0_nn t ht
  have hχ_der : Continuous (deriv stdBump) := stdBump.contDiff.continuous_deriv (le_refl 1)
  obtain ⟨B₁, hB₁⟩ := hχ_der.bounded_above_of_compact_support stdBump.hasCompactSupport.deriv
  have hB₁_nn : 0 ≤ B₁ := (norm_nonneg (deriv stdBump 0)).trans (hB₁ 0)
  obtain ⟨C_u, hC_u_nn, hCu⟩ := integrable_bFamilyMomFlux_and_norm_le (b := b) hu le_rfl ht
  have hcutoff_diff : ∀ n : ℕ,
      |(∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * h2Momentum (u t) x) -
          ∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * h2Momentum (u 0) x| ≤
        t * (B₁ * C_u) * ((n : ℝ) + 1)⁻¹ := by
    intro n
    set r : ℝ := (n : ℝ) + 1
    have hr : 0 < r := by positivity
    let Φ := cutoffH2 hr
    have heq_t : ∫ x : ℝ, stdBump (x / r) * h2Momentum (u t) x =
        ∫ x : ℝ, h2ValueL Φ x * h2Momentum (u t) x :=
      integral_congr_ae ((h2ValueL_cutoffH2_ae hr).mono fun x hx ↦ by dsimp only [Φ]; rw [hx])
    have heq_0 : ∫ x : ℝ, stdBump (x / r) * h2Momentum (u 0) x =
        ∫ x : ℝ, h2ValueL Φ x * h2Momentum (u 0) x :=
      integral_congr_ae ((h2ValueL_cutoffH2_ae hr).mono fun x hx ↦ by dsimp only [Φ]; rw [hx])
    rw [heq_t, heq_0, integral_h2ValueL_mul_h2Momentum_sub_eq_div hu hw Φ le_rfl ht,
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := B₁ * C_u * r⁻¹) fun s hs ↦ ?_).trans_eq (by
        rw [sub_zero, abs_of_nonneg ht]; ring)
    obtain ⟨hiG, hL1_bd⟩ := hCu s (uIoc_subset_uIcc hs)
    let G_s : ℝ → ℝ := fun x ↦ h2ValueL (u s) x * h2Momentum (u s) x +
      ((b - 1) / 2) * ((h2ValueL (u s) x) ^ 2 - (h2DerivL (u s) x) ^ 2)
    have hpair_eq : ∫ x : ℝ, h2DerivL Φ x * G_s x =
        ∫ x : ℝ, (r⁻¹ * deriv stdBump (x / r)) * G_s x :=
      integral_congr_ae ((h2DerivL_cutoffH2_ae hr).mono fun x hx ↦ by dsimp only; rw [hx])
    change ‖∫ x : ℝ, h2DerivL Φ x * G_s x‖ ≤ _
    rw [hpair_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi_bd : Integrable (fun x : ℝ ↦ (B₁ * r⁻¹) * |G_s x|) volume :=
      hiG.abs.const_mul (B₁ * r⁻¹)
    have hpt2 : ∀ x : ℝ, ‖(r⁻¹ * deriv stdBump (x / r)) * G_s x‖ ≤ (B₁ * r⁻¹) * |G_s x| :=
      fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      have hbd : |deriv stdBump (x / r)| ≤ B₁ := by
        simpa only [Real.norm_eq_abs] using hB₁ (x / r)
      calc r⁻¹ * |deriv stdBump (x / r)| * |G_s x|
          ≤ r⁻¹ * B₁ * |G_s x| := by gcongr
        _ = (B₁ * r⁻¹) * |G_s x| := by ring
    have hi_left : Integrable (fun x : ℝ ↦ ‖(r⁻¹ * deriv stdBump (x / r)) * G_s x‖) volume := by
      refine (hiG.bdd_mul (c := r⁻¹ * B₁) ((continuous_const.mul (hχ_der.comp
        (continuous_id.div_const r))).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)).norm
      simp only [Pi.mul_apply, Function.comp_def, id_eq, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hr)]
      have hbd : |deriv stdBump (x / r)| ≤ B₁ := by
        simpa only [Real.norm_eq_abs] using hB₁ (x / r)
      exact mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hr).le
    refine (integral_mono hi_left hi_bd hpt2).trans ?_
    rw [integral_const_mul]
    calc B₁ * r⁻¹ * ∫ x : ℝ, |G_s x| ≤ B₁ * r⁻¹ * C_u := by gcongr
      _ = B₁ * C_u * r⁻¹ := by ring
  have hχ0 : stdBump 0 = 1 :=
    stdBump.one_of_mem_closedBall (Metric.mem_closedBall_self stdBump.rIn_pos.le)
  have htend_0 : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * h2Momentum (u 0) x)
      atTop (𝓝 (∫ x : ℝ, h2Momentum (u 0) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |h2Momentum (u 0) x|) ?_
      hm0_int.abs ?_ ?_
    · intro n
      exact ((stdBump.continuous.comp (continuous_id.div_const _)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable _)
    · intro n
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg stdBump.nonneg]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right stdBump.le_one (abs_nonneg _)
    · refine .of_forall fun x ↦ ?_
      have hdiv_t : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
            atTop (𝓝 1)))
      have hb_t : Tendsto (fun n : ℕ ↦ stdBump (x / ((n : ℝ) + 1))) atTop (𝓝 (stdBump 0)) :=
        (stdBump.continuous.continuousAt.tendsto).comp hdiv_t
      simpa only [hχ0, one_mul] using hb_t.mul_const _
  have hdiff_0 : Tendsto (fun n : ℕ ↦
      (∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * h2Momentum (u t) x) -
        ∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * h2Momentum (u 0) x) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ t * (B₁ * C_u) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
            atTop (𝓝 1)))
      simpa only [mul_zero] using h1.const_mul (t * (B₁ * C_u))
    exact squeeze_zero_norm hcutoff_diff hinv
  have htend_t : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * h2Momentum (u t) x)
      atTop (𝓝 (∫ x : ℝ, h2Momentum (u 0) x)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff_0.add htend_0
  let m_pos : ℝ → ℝ := fun x ↦ max (h2Momentum (u t) x) 0
  have hm_pos_ae : m_pos =ᵐ[volume] (h2Momentum (u t) : ℝ → ℝ) :=
    ht_nn.mono fun x hx ↦ max_eq_left hx
  have hm_pos_meas : AEStronglyMeasurable m_pos volume :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hfatou : ∫⁻ x : ℝ, ENNReal.ofReal (m_pos x) ∂volume ≤
      ENNReal.ofReal (∫ x : ℝ, h2Momentum (u 0) x) := by
    let f : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (stdBump (x / ((n : ℝ) + 1)) * m_pos x)
    have hf_meas : ∀ n : ℕ, AEMeasurable (f n) volume := fun n ↦
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (((stdBump.continuous.comp (continuous_id.div_const _)).measurable.aemeasurable).mul
          hm_pos_meas.aemeasurable)
    have hflim : ∀ x : ℝ, ENNReal.ofReal (m_pos x) = liminf (fun n ↦ f n x) atTop := fun x ↦ by
      have hdiv_t : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
            atTop (𝓝 1)))
      have hb_t : Tendsto (fun n : ℕ ↦ stdBump (x / ((n : ℝ) + 1))) atTop (𝓝 (stdBump 0)) :=
        (stdBump.continuous.continuousAt.tendsto).comp hdiv_t
      have ht : Tendsto (fun n : ℕ ↦ f n x) atTop (𝓝 (ENNReal.ofReal (m_pos x))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        simpa only [hχ0, one_mul] using hb_t.mul_const (m_pos x)
      exact ht.liminf_eq.symm
    have hfint (n : ℕ) : ∫⁻ x : ℝ, f n x ∂volume =
        ENNReal.ofReal (∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * h2Momentum (u t) x) := by
      have hi : Integrable (fun x : ℝ ↦ stdBump (x / ((n : ℝ) + 1)) * m_pos x) volume := by
        have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        refine (((Lp.memLp (h2ValueL (cutoffH2 hr))).integrable_mul
          (Lp.memLp (h2Momentum (u t)))).congr ?_)
        filter_upwards [h2ValueL_cutoffH2_ae hr, hm_pos_ae] with x h1 h2
        simp only [Pi.mul_apply, h1, h2]
      have hcongr : ∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * m_pos x =
          ∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * h2Momentum (u t) x :=
        integral_congr_ae (hm_pos_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [← hcongr, ← ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun x ↦ mul_nonneg stdBump.nonneg (le_max_right _ _))]
    have hflim_int : Tendsto (fun n : ℕ ↦ ∫⁻ x : ℝ, f n x ∂volume) atTop
        (𝓝 (ENNReal.ofReal (∫ x : ℝ, h2Momentum (u 0) x))) := by
      simp_rw [hfint]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_t
    calc ∫⁻ x : ℝ, ENNReal.ofReal (m_pos x) ∂volume
        = ∫⁻ x : ℝ, liminf (fun n ↦ f n x) atTop ∂volume := lintegral_congr hflim
      _ ≤ liminf (fun n ↦ ∫⁻ x : ℝ, f n x ∂volume) atTop := lintegral_liminf_le' hf_meas
      _ = ENNReal.ofReal (∫ x : ℝ, h2Momentum (u 0) x) := hflim_int.liminf_eq
  have hm_pos_int : Integrable m_pos volume := by
    refine ⟨hm_pos_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun x : ℝ ↦ ‖m_pos x‖ₑ) = fun x ↦ ENNReal.ofReal (m_pos x) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
    rw [heq]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hm_t_int : Integrable (h2Momentum (u t) : ℝ → ℝ) volume :=
    hm_pos_int.congr hm_pos_ae
  have htend_t2 : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, stdBump (x / ((n : ℝ) + 1)) * h2Momentum (u t) x)
      atTop (𝓝 (∫ x : ℝ, h2Momentum (u t) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |h2Momentum (u t) x|) ?_
      hm_t_int.abs ?_ ?_
    · intro n
      exact ((stdBump.continuous.comp (continuous_id.div_const _)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable _)
    · intro n
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg stdBump.nonneg]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right stdBump.le_one (abs_nonneg _)
    · refine .of_forall fun x ↦ ?_
      have hdiv_t : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
            atTop (𝓝 1)))
      have hb_t : Tendsto (fun n : ℕ ↦ stdBump (x / ((n : ℝ) + 1))) atTop (𝓝 (stdBump 0)) :=
        (stdBump.continuous.continuousAt.tendsto).comp hdiv_t
      simpa only [hχ0, one_mul] using hb_t.mul_const _
  exact ⟨hm_t_int, tendsto_nhds_unique htend_t2 htend_t⟩

/-- Global `L¹(ℝ)` integrability of `h2Momentum (u t)` for nonnegative integrable initial
momentum. -/
theorem integrable_h2Momentum_of_nonneg {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (h2Momentum (u t) : ℝ → ℝ) volume :=
  (integrable_and_integral_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int ht).1

/-- Conservation of total momentum `\eqref{conserved}` for nonnegative integrable initial
momentum: `∫ m(t) = ∫ m(0)` for all `t ≥ 0`. -/
theorem integral_h2Momentum_eq_of_nonneg {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, h2Momentum (u t) x = ∫ x : ℝ, h2Momentum (u 0) x :=
  (integrable_and_integral_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int ht).2

/-- Conservation of the `L¹(ℝ)` norm of momentum for nonnegative integrable initial momentum:
`∫ |m(t)| = ∫ m(0)` for all `t ≥ 0`. -/
theorem integral_abs_h2Momentum_eq_of_nonneg {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, |h2Momentum (u t) x| = ∫ x : ℝ, h2Momentum (u 0) x := by
  have ht_nn := h2Momentum_ae_nonneg_of_initial hu hw hm0_nn t ht
  have heq : ∫ x : ℝ, |h2Momentum (u t) x| = ∫ x : ℝ, h2Momentum (u t) x :=
    integral_congr_ae (ht_nn.mono fun x hx ↦ abs_of_nonneg hx)
  rw [heq]
  exact integral_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int ht

/-- Global `L¹(ℝ)` integrability of `h2ValueL (u t)` for nonnegative integrable initial momentum. -/
theorem integrable_h2ValueL_of_nonneg_h2Momentum {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (h2ValueL (u t) : ℝ → ℝ) volume :=
  integrable_h2ValueL_of_integrable_h2Momentum (u t)
    (integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int ht)

/-- Global `L¹(ℝ)` integrability of `h2DerivL (u t)` for nonnegative integrable initial momentum. -/
theorem integrable_h2DerivL_of_nonneg_h2Momentum {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (h2DerivL (u t) : ℝ → ℝ) volume :=
  integrable_h2DerivL_of_integrable_h2Momentum (u t)
    (integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int ht)

/-- Uniform `L¹(ℝ)` bound `∫ |u(t)| ≤ ∫ m(0)` for nonnegative integrable initial momentum. -/
theorem integral_abs_h2ValueL_le_integral_h2Momentum {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, |h2ValueL (u t) x| ≤ ∫ x : ℝ, h2Momentum (u 0) x := by
  have hint := integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int ht
  exact (integral_abs_h2ValueL_le_integral_abs_h2Momentum (u t) hint).trans_eq
    (integral_abs_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int ht)

/-- Uniform `L¹(ℝ)` bound `∫ |u'(t)| ≤ ∫ m(0)` for nonnegative integrable initial momentum. -/
theorem integral_abs_h2DerivL_le_integral_h2Momentum {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, |h2DerivL (u t) x| ≤ ∫ x : ℝ, h2Momentum (u 0) x := by
  have hint := integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int ht
  exact (integral_abs_h2DerivL_le_integral_abs_h2Momentum (u t) hint).trans_eq
    (integral_abs_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int ht)

/-- Global `H¹(ℝ)` norm bound `‖u(t)‖_{H¹} ≤ √2 ∫ m(0)` for nonnegative integrable initial
momentum. -/
theorem norm_h2ToH1L_le_of_nonneg_h2Momentum {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖h2ToH1L (u t)‖ ≤ Real.sqrt 2 * ∫ x : ℝ, h2Momentum (u 0) x := by
  have hint := integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int ht
  exact (norm_h2ToH1L_le_of_integrable_h2Momentum (u t) hint).trans_eq
    (by rw [integral_abs_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int ht])

private lemma reflectH2_nonneg_initial {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    ContinuousOn (fun s ↦ reflectH2 (u s)) (Ici 0) ∧
      IsWeakBFamilySolution b (fun s ↦ h2ToH1L (reflectH2 (u s))) ∧
      0 ≤ᵐ[volume] (h2Momentum (reflectH2 (u 0)) : ℝ → ℝ) ∧
      Integrable (h2Momentum (reflectH2 (u 0)) : ℝ → ℝ) volume := by
  refine ⟨reflectH2.continuous.comp_continuousOn hu, ?_, ?_, ?_⟩
  · have heq : (fun s ↦ h2ToH1L (reflectH2 (u s))) = fun s ↦ reflectH1 (h2ToH1L (u s)) :=
      funext fun s ↦ h2ToH1L_reflectH2 (u s)
    rw [heq]; exact isWeakBFamilySolution_reflectH1 hw
  · have hneg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hm0_np
    filter_upwards [h2Momentum_reflectH2_ae (u 0), hneg] with x hx hmx
    change 0 ≤ h2Momentum (reflectH2 (u 0)) x
    rw [hx]; exact neg_nonneg.mpr hmx
  · have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      hm0_int
    exact hneg.neg.congr (h2Momentum_reflectH2_ae (u 0)).symm

/-- Global `L¹(ℝ)` integrability of `h2Momentum (u t)` for nonpositive integrable initial
momentum. -/
theorem integrable_h2Momentum_of_nonpos {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (h2Momentum (u t) : ℝ → ℝ) volume := by
  obtain ⟨hv_cont, hv_sol, hv0_nn, hv0_int⟩ := reflectH2_nonneg_initial hu hw hm0_np hm0_int
  have hvt_int := integrable_h2Momentum_of_nonneg hv_cont hv_sol hv0_nn hv0_int ht
  have hvt_neg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hvt_int
  refine hvt_neg.neg.congr ?_
  have hrev := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (h2Momentum_reflectH2_ae (u t))
  filter_upwards [hrev] with x hx
  change -(h2Momentum (reflectH2 (u t)) (-x)) = h2Momentum (u t) x
  rw [hx, neg_neg, neg_neg]

/-- Conservation of total momentum `\eqref{conserved}` for nonpositive integrable initial
momentum: `∫ m(t) = ∫ m(0)` for all `t ≥ 0`. -/
theorem integral_h2Momentum_eq_of_nonpos {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, h2Momentum (u t) x = ∫ x : ℝ, h2Momentum (u 0) x := by
  obtain ⟨hv_cont, hv_sol, hv0_nn, hv0_int⟩ := reflectH2_nonneg_initial hu hw hm0_np hm0_int
  have heq_v := integral_h2Momentum_eq_of_nonneg hv_cont hv_sol hv0_nn hv0_int ht
  have hint_refl (s : ℝ) :
      ∫ x : ℝ, h2Momentum (reflectH2 (u s)) x = -∫ x : ℝ, h2Momentum (u s) x := by
    rw [integral_congr_ae (h2Momentum_reflectH2_ae (u s)), integral_neg,
      integral_neg_eq_self _ volume]
  rw [hint_refl t, hint_refl 0] at heq_v
  linarith

/-- Conservation of the `L¹(ℝ)` norm of momentum for nonpositive integrable initial momentum:
`∫ |m(t)| = -∫ m(0)` for all `t ≥ 0`. -/
theorem integral_abs_h2Momentum_eq_of_nonpos {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, |h2Momentum (u t) x| = -∫ x : ℝ, h2Momentum (u 0) x := by
  have ht_np := h2Momentum_ae_nonpos_of_initial hu hw hm0_np t ht
  have heq : ∫ x : ℝ, |h2Momentum (u t) x| = -∫ x : ℝ, h2Momentum (u t) x := by
    rw [← integral_neg]
    exact integral_congr_ae (ht_np.mono fun x hx ↦ abs_of_nonpos hx)
  rw [heq, integral_h2Momentum_eq_of_nonpos hu hw hm0_np hm0_int ht]

/-! ### Strong `L¹(ℝ)` continuity of signed momentum curves -/

/-- Strong `L¹(ℝ)` continuity of signed conserved nonnegative momentum curves. -/
theorem tendsto_h2Momentum_l1_of_nonneg {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ici (0 : ℝ)) :
    Tendsto (fun s : ℝ ↦ ∫ x : ℝ, |h2Momentum (u s) x - h2Momentum (u t₀) x|)
      (𝓝[Ici 0] t₀) (𝓝 0) := by
  have ht₀_int := integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int ht₀
  have ht₀_nn := h2Momentum_ae_nonneg_of_initial hu hw hm0_nn t₀ ht₀
  have hχ0 : stdBump 0 = 1 :=
    stdBump.one_of_mem_closedBall (Metric.mem_closedBall_self stdBump.rIn_pos.le)
  have htail_lim : Tendsto (fun k : ℕ ↦
      ∫ x : ℝ, (1 - stdBump (x / ((k : ℝ) + 1))) * h2Momentum (u t₀) x) atTop (𝓝 0) := by
    have ht0 := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun (k : ℕ) (x : ℝ) ↦ (1 - stdBump (x / ((k : ℝ) + 1))) * h2Momentum (u t₀) x)
      (f := fun _ : ℝ ↦ (0 : ℝ)) (bound := fun x : ℝ ↦ |h2Momentum (u t₀) x|) ?_
      ht₀_int.abs ?_ ?_
    · simpa only [integral_zero] using ht0
    · intro k
      exact ((continuous_const.sub (stdBump.continuous.comp
        (continuous_id.div_const _))).aestronglyMeasurable).mul (Lp.aestronglyMeasurable _)
    · intro k
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr stdBump.le_one)]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sub_le_self 1 stdBump.nonneg) (abs_nonneg _)
    · refine .of_forall fun x ↦ ?_
      have hdiv_t : Tendsto (fun k : ℕ ↦ x / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ))
            atTop (𝓝 1)))
      have hb_t : Tendsto (fun k : ℕ ↦ stdBump (x / ((k : ℝ) + 1))) atTop (𝓝 (stdBump 0)) :=
        (stdBump.continuous.continuousAt.tendsto).comp hdiv_t
      have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa only [hχ0, sub_self, zero_mul] using
        (hc1.sub hb_t).mul_const (h2Momentum (u t₀) x)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp htail_lim (ε / 4) (by positivity)).exists
  rw [Real.dist_eq, sub_zero] at hk
  set r : ℝ := (k : ℝ) + 1
  have hr : 0 < r := by positivity
  let χ_lp := h2ValueL (cutoffH2 hr)
  have htail_bd : ∫ x : ℝ, (1 - stdBump (x / r)) * h2Momentum (u t₀) x < ε / 4 :=
    (le_abs_self _).trans_lt hk
  have hl2_cont : ContinuousWithinAt (fun s : ℝ ↦ h2Momentum (u s)) (Ici 0) t₀ :=
    (continuous_h2Momentum.comp_continuousOn hu) t₀ ht₀
  have hnorm_tend : Tendsto (fun s : ℝ ↦ ‖h2Momentum (u s) - h2Momentum (u t₀)‖)
      (𝓝[Ici 0] t₀) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun s : ℝ ↦ ‖h2Momentum (u s) - h2Momentum (u t₀)‖)
        (Ici 0) t₀ :=
      ContinuousWithinAt.norm (hl2_cont.sub continuousWithinAt_const)
    have h0 := hc.tendsto
    rwa [sub_self, norm_zero] at h0
  have hev_l2 : ∀ᶠ s in 𝓝[Ici 0] t₀,
      2 * (‖χ_lp‖ * ‖h2Momentum (u s) - h2Momentum (u t₀)‖) < ε / 2 := by
    have h0 : Tendsto (fun s : ℝ ↦ 2 * (‖χ_lp‖ * ‖h2Momentum (u s) - h2Momentum (u t₀)‖))
        (𝓝[Ici 0] t₀) (𝓝 0) := by
      simpa only [mul_zero] using (hnorm_tend.const_mul ‖χ_lp‖).const_mul 2
    exact (Metric.tendsto_nhds.mp h0 (ε / 2) (by positivity)).mono fun s hs ↦ by
      rw [Real.dist_eq, sub_zero] at hs
      exact (le_abs_self _).trans_lt hs
  filter_upwards [hev_l2, self_mem_nhdsWithin] with s hs_l2 hs_nonneg
  have hs_int := integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int hs_nonneg
  have hs_nn := h2Momentum_ae_nonneg_of_initial hu hw hm0_nn s hs_nonneg
  have hcons : ∫ x : ℝ, h2Momentum (u s) x = ∫ x : ℝ, h2Momentum (u t₀) x :=
    (integral_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int hs_nonneg).trans
      (integral_h2Momentum_eq_of_nonneg hu hw hm0_nn hm0_int ht₀).symm
  have hi_bulk : ∫ x : ℝ, stdBump (x / r) * |h2Momentum (u s) x - h2Momentum (u t₀) x| ≤
      ‖χ_lp‖ * ‖h2Momentum (u s) - h2Momentum (u t₀)‖ := by
    have heq := integral_abs_mul_le_norm χ_lp (h2Momentum (u s) - h2Momentum (u t₀))
    refine (integral_congr_ae ?_).symm.trans_le heq
    filter_upwards [h2ValueL_cutoffH2_ae hr, Lp.coeFn_sub (h2Momentum (u s)) (h2Momentum (u t₀))]
      with x h1 h2
    rw [h1, h2, Pi.sub_apply, abs_mul, abs_of_nonneg stdBump.nonneg]
  have hi_diff_bulk : |∫ x : ℝ, stdBump (x / r) * (h2Momentum (u s) x - h2Momentum (u t₀) x)| ≤
      ‖χ_lp‖ * ‖h2Momentum (u s) - h2Momentum (u t₀)‖ := by
    have heq : ∫ x : ℝ, stdBump (x / r) * (h2Momentum (u s) x - h2Momentum (u t₀) x) =
        inner ℝ χ_lp (h2Momentum (u s) - h2Momentum (u t₀)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h2ValueL_cutoffH2_ae hr,
        Lp.coeFn_sub (h2Momentum (u s)) (h2Momentum (u t₀))] with x h1 h2
      simp only [RCLike.inner_apply, conj_trivial]
      rw [h1, h2, Pi.sub_apply, mul_comm]
    rw [heq]
    exact abs_real_inner_le_norm _ _
  have hi1 : Integrable (fun x : ℝ ↦ stdBump (x / r) * |h2Momentum (u s) x - h2Momentum (u t₀) x|)
      volume :=
    (hs_int.sub ht₀_int).abs.bdd_mul (stdBump.continuous.comp
      (continuous_id.div_const r)).aestronglyMeasurable
      (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg stdBump.nonneg]; exact stdBump.le_one)
  have hi2 : Integrable (fun x : ℝ ↦
      (1 - stdBump (x / r)) * |h2Momentum (u s) x - h2Momentum (u t₀) x|) volume :=
    (hs_int.sub ht₀_int).abs.bdd_mul ((continuous_const.sub (stdBump.continuous.comp
      (continuous_id.div_const r))).aestronglyMeasurable)
      (.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr stdBump.le_one)]
        exact sub_le_self 1 stdBump.nonneg)
  have hi_s_tail : Integrable (fun x : ℝ ↦ (1 - stdBump (x / r)) * h2Momentum (u s) x) volume :=
    hs_int.bdd_mul ((continuous_const.sub (stdBump.continuous.comp
      (continuous_id.div_const r))).aestronglyMeasurable)
      (.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr stdBump.le_one)]
        exact sub_le_self 1 stdBump.nonneg)
  have hi_t0_tail : Integrable (fun x : ℝ ↦ (1 - stdBump (x / r)) * h2Momentum (u t₀) x) volume :=
    ht₀_int.bdd_mul ((continuous_const.sub (stdBump.continuous.comp
      (continuous_id.div_const r))).aestronglyMeasurable)
      (.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr stdBump.le_one)]
        exact sub_le_self 1 stdBump.nonneg)
  have hi_tail_le : ∫ x : ℝ, (1 - stdBump (x / r)) * |h2Momentum (u s) x - h2Momentum (u t₀) x| ≤
      (∫ x : ℝ, (1 - stdBump (x / r)) * h2Momentum (u s) x) +
        ∫ x : ℝ, (1 - stdBump (x / r)) * h2Momentum (u t₀) x := by
    rw [← integral_add hi_s_tail hi_t0_tail]
    refine integral_mono_ae hi2 (hi_s_tail.add hi_t0_tail) ?_
    filter_upwards [hs_nn, ht₀_nn] with x h1 h2
    have hnn_w : 0 ≤ 1 - stdBump (x / r) := sub_nonneg.mpr stdBump.le_one
    have hab : |h2Momentum (u s) x - h2Momentum (u t₀) x| ≤
        h2Momentum (u s) x + h2Momentum (u t₀) x := by
      calc |h2Momentum (u s) x - h2Momentum (u t₀) x|
          ≤ |h2Momentum (u s) x| + |h2Momentum (u t₀) x| := abs_sub _ _
        _ = h2Momentum (u s) x + h2Momentum (u t₀) x := by
            rw [abs_of_nonneg h1, abs_of_nonneg h2]
    change _ ≤ (1 - stdBump (x / r)) * h2Momentum (u s) x +
      (1 - stdBump (x / r)) * h2Momentum (u t₀) x
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hab hnn_w
  have hcons_split : ∫ x : ℝ, (1 - stdBump (x / r)) * h2Momentum (u s) x =
      (∫ x : ℝ, (1 - stdBump (x / r)) * h2Momentum (u t₀) x) -
        ∫ x : ℝ, stdBump (x / r) * (h2Momentum (u s) x - h2Momentum (u t₀) x) := by
    have hi_sb : Integrable (fun x : ℝ ↦ stdBump (x / r) * h2Momentum (u s) x) volume :=
      hs_int.bdd_mul (stdBump.continuous.comp (continuous_id.div_const r)).aestronglyMeasurable
        (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg stdBump.nonneg]; exact stdBump.le_one)
    have hi_tb : Integrable (fun x : ℝ ↦ stdBump (x / r) * h2Momentum (u t₀) x) volume :=
      ht₀_int.bdd_mul (stdBump.continuous.comp (continuous_id.div_const r)).aestronglyMeasurable
        (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg stdBump.nonneg]; exact stdBump.le_one)
    have hs1 : (∫ x : ℝ, (1 - stdBump (x / r)) * h2Momentum (u s) x) +
        ∫ x : ℝ, stdBump (x / r) * h2Momentum (u s) x = ∫ x : ℝ, h2Momentum (u s) x := by
      rw [← integral_add hi_s_tail hi_sb]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    have ht1 : (∫ x : ℝ, (1 - stdBump (x / r)) * h2Momentum (u t₀) x) +
        ∫ x : ℝ, stdBump (x / r) * h2Momentum (u t₀) x = ∫ x : ℝ, h2Momentum (u t₀) x := by
      rw [← integral_add hi_t0_tail hi_tb]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    have hd : ∫ x : ℝ, stdBump (x / r) * (h2Momentum (u s) x - h2Momentum (u t₀) x) =
        (∫ x : ℝ, stdBump (x / r) * h2Momentum (u s) x) -
          ∫ x : ℝ, stdBump (x / r) * h2Momentum (u t₀) x := by
      rw [← integral_sub hi_sb hi_tb]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    linarith
  have hsplit : ∫ x : ℝ, |h2Momentum (u s) x - h2Momentum (u t₀) x| =
      (∫ x : ℝ, stdBump (x / r) * |h2Momentum (u s) x - h2Momentum (u t₀) x|) +
        ∫ x : ℝ, (1 - stdBump (x / r)) * |h2Momentum (u s) x - h2Momentum (u t₀) x| := by
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), hsplit]
  have hneg_diff : -(∫ x : ℝ, stdBump (x / r) * (h2Momentum (u s) x - h2Momentum (u t₀) x)) ≤
      ‖χ_lp‖ * ‖h2Momentum (u s) - h2Momentum (u t₀)‖ :=
    (neg_le_abs _).trans hi_diff_bulk
  linarith

/-- Strong `L¹(ℝ)` continuity of signed conserved nonpositive momentum curves. -/
theorem tendsto_h2Momentum_l1_of_nonpos {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ici (0 : ℝ)) :
    Tendsto (fun s : ℝ ↦ ∫ x : ℝ, |h2Momentum (u s) x - h2Momentum (u t₀) x|)
      (𝓝[Ici 0] t₀) (𝓝 0) := by
  obtain ⟨hv_cont, hv_sol, hv0_nn, hv0_int⟩ := reflectH2_nonneg_initial hu hw hm0_np hm0_int
  have htend := tendsto_h2Momentum_l1_of_nonneg hv_cont hv_sol hv0_nn hv0_int ht₀
  refine htend.congr fun s ↦ ?_
  have heq_neg : ∫ x : ℝ, |h2Momentum (reflectH2 (u s)) x - h2Momentum (reflectH2 (u t₀)) x| =
      ∫ x : ℝ, |h2Momentum (u s) (-x) - h2Momentum (u t₀) (-x)| := by
    refine integral_congr_ae ?_
    filter_upwards [h2Momentum_reflectH2_ae (u s), h2Momentum_reflectH2_ae (u t₀)] with x hs ht0
    rw [hs, ht0, show -(h2Momentum (u s) (-x)) - -(h2Momentum (u t₀) (-x)) =
      -(h2Momentum (u s) (-x) - h2Momentum (u t₀) (-x)) by ring, abs_neg]
  rw [heq_neg, integral_neg_eq_self (fun x : ℝ ↦ |h2Momentum (u s) x - h2Momentum (u t₀) x|) volume]

end Papers.arxiv_2408_07043
