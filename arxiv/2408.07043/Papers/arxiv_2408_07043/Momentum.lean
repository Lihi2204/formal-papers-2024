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

public import Papers.arxiv_2408_07043.MomentumConservation

/-!
# Time Differentiation of Weighted Momentum Integrals and `H²` Initial-Data Witness

This file completes the `H²(ℝ)` momentum theory for the `b`-family of peakon equations:

1. Time differentiation of weighted momentum integrals `s ↦ ∫ w(s, x) m(s, x) dx` along global
   `H²(ℝ)` weak solutions with signed integrable initial momentum (`0 ≤ᵐ m(0)` or `m(0) ≤ᵐ 0`),
   and more generally whenever `s ↦ h2Momentum (u s)` is `L¹(ℝ)`-continuous near `t₀`.
2. Explicit nontrivial `H²(ℝ)` initial-data witness `sechSqMomentumH2` solving
   `(1 - ∂ₓ²) u = sechSqWeight`, satisfying `0 ≤ᵐ h2Momentum sechSqMomentumH2`,
   `Integrable (h2Momentum sechSqMomentumH2)`, and `∫ h2Momentum sechSqMomentumH2 = 2`.

## Main declarations

* `Papers.«arxiv-2408.07043».hasDerivWithinAt_integral_mul_h2Momentum_of_tendsto_l1`
* `Papers.«arxiv-2408.07043».hasDerivWithinAt_integral_mul_h2Momentum`
* `Papers.«arxiv-2408.07043».hasDerivWithinAt_integral_mul_h2Momentum_of_nonpos`
* `Papers.«arxiv-2408.07043».sechSqMomentumH2`
* `Papers.«arxiv-2408.07043».h2Momentum_sechSqMomentumH2_ae`
* `Papers.«arxiv-2408.07043».h2Momentum_sechSqMomentumH2_nonneg`
* `Papers.«arxiv-2408.07043».integrable_h2Momentum_sechSqMomentumH2`
* `Papers.«arxiv-2408.07043».integral_h2Momentum_sechSqMomentumH2`
* `Papers.«arxiv-2408.07043».sechSqMomentumH2_ne_zero`

## Source correspondence

* `preprint.tex`: Section 4 (`TH1`), Section 5 (`TH4`).

## Formalization notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric RealLineHelmholtz Set TauCeti
open scoped Convolution ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! ### Time-independent bounded `C¹` weights by cutoff and mollification -/

private def h2OfContDiffCompact'' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  h2OfContDiff hf (hf.continuous.memLp_of_hasCompactSupport hc)
    ((hf.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hc.deriv)
    ((hf.deriv'.continuous_deriv (le_refl 1)).memLp_of_hasCompactSupport hc.deriv.deriv)

private lemma h2ValueL_h2OfContDiffCompact''_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    (h2ValueL (h2OfContDiffCompact'' hf hc) : ℝ → ℝ) =ᵐ[volume] f := by
  unfold h2OfContDiffCompact''; exact h2ValueL_h2OfContDiff_ae hf _ _ _

private lemma h2DerivL_h2OfContDiffCompact''_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    (h2DerivL (h2OfContDiffCompact'' hf hc) : ℝ → ℝ) =ᵐ[volume] deriv f := by
  unfold h2OfContDiffCompact''; exact h2DerivL_h2OfContDiff_ae hf _ _ _

private def stdBump' : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private lemma hasCompactSupport_stdBump'_div {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (fun x : ℝ ↦ stdBump' (x / r)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * r))
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hmem : x / r ∈ Function.support stdBump' := hx
  rw [stdBump'.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
    abs_of_pos hr] at hmem
  exact ((div_lt_iff₀ hr).mp hmem).le

private lemma notMem_tsupport_stdBump'_div {R x : ℝ} (hR : 0 < R) (hgt : 3 * R ≤ |x|) :
    x / R ∉ tsupport stdBump' := by
  have hrOut : stdBump'.rOut = 2 := rfl
  rw [stdBump'.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
    abs_of_pos hR, hrOut, not_le]
  exact (lt_div_iff₀ hR).mpr (by linarith)

private lemma integral_mul_h2Momentum_sub_eq_div_of_hasDerivAt {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    {η η' : ℝ → ℝ} (hη_d : ∀ x : ℝ, HasDerivAt η (η' x) x) (hη'_cont : Continuous η')
    {M M' : ℝ} (hη_bd : ∀ x : ℝ, |η x| ≤ M) (hη'_bd : ∀ x : ℝ, |η' x| ≤ M')
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hma : Integrable (h2Momentum (u a) : ℝ → ℝ) volume)
    (hmc : Integrable (h2Momentum (u c) : ℝ → ℝ) volume) :
    (∫ x : ℝ, η x * h2Momentum (u c) x) - (∫ x : ℝ, η x * h2Momentum (u a) x) =
      ∫ r in a..c, ∫ x : ℝ, η' x * (h2ValueL (u r) x * h2Momentum (u r) x +
        ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2)) := by
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun x ↦ (hη_d x).continuousAt
  have hχ_der : Continuous (deriv stdBump') := stdBump'.contDiff.continuous_deriv (le_refl 1)
  obtain ⟨B₁, hB₁⟩ := hχ_der.bounded_above_of_compact_support stdBump'.hasCompactSupport.deriv
  have hχ0 : stdBump' 0 = 1 :=
    stdBump'.one_of_mem_closedBall (Metric.mem_closedBall_self stdBump'.rIn_pos.le)
  have hM_nn : 0 ≤ M := (abs_nonneg (η 0)).trans (hη_bd 0)
  have hM'_nn : 0 ≤ M' := (abs_nonneg (η' 0)).trans (hη'_bd 0)
  have hB₁_nn : 0 ≤ B₁ := (norm_nonneg (deriv stdBump' 0)).trans (hB₁ 0)
  obtain ⟨C_u, hC_u_nn, hCu⟩ := integrable_bFamilyMomFlux_and_norm_le (b := b) hu ha hc
  let g_op : Wkp (volume : Measure ℝ) ⊤ 2 2 → Lp ℝ 2 (volume : Measure ℝ) := fun v ↦
    lpInftyMulL2 (h2ToLInftyL v) (h2Momentum v) +
      ((b - 1) / 2 : ℝ) • (lpInftyMulL2 (h2ToLInftyL v) (h2ValueL v) -
        lpInftyMulL2 (h2DerivToLInftyL v) (h2DerivL v))
  let G_fn : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun r ↦ g_op (u r)
  have hG_cont : ContinuousOn G_fn (uIcc a c) := by
    have hc0 : Continuous g_op := by
      dsimp only [g_op]
      refine Continuous.add ?_ (Continuous.const_smul (Continuous.sub ?_ ?_) ((b - 1) / 2 : ℝ))
      · exact lpInftyMulL2.continuous₂.comp (h2ToLInftyL.continuous.prodMk continuous_h2Momentum)
      · exact lpInftyMulL2.continuous₂.comp (h2ToLInftyL.continuous.prodMk h2ValueL.continuous)
      · exact lpInftyMulL2.continuous₂.comp
          (h2DerivToLInftyL.continuous.prodMk h2DerivL.continuous)
    have hsub : uIcc a c ⊆ Ici 0 := fun _ hx ↦ by
      rcases le_total a c with hac | hca
      · rw [uIcc_of_le hac] at hx; exact ha.trans hx.1
      · rw [uIcc_of_ge hca] at hx; exact hc.trans hx.1
    exact hc0.comp_continuousOn (hu.mono hsub)
  have hG_ae (r : ℝ) : (G_fn r : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      h2ValueL (u r) x * h2Momentum (u r) x +
        ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2) := by
    filter_upwards [Lp.coeFn_add (lpInftyMulL2 (h2ToLInftyL (u r)) (h2Momentum (u r)))
        (((b - 1) / 2 : ℝ) • (lpInftyMulL2 (h2ToLInftyL (u r)) (h2ValueL (u r)) -
          lpInftyMulL2 (h2DerivToLInftyL (u r)) (h2DerivL (u r)))),
      Lp.coeFn_smul ((b - 1) / 2 : ℝ) (lpInftyMulL2 (h2ToLInftyL (u r)) (h2ValueL (u r)) -
        lpInftyMulL2 (h2DerivToLInftyL (u r)) (h2DerivL (u r))),
      Lp.coeFn_sub (lpInftyMulL2 (h2ToLInftyL (u r)) (h2ValueL (u r)))
        (lpInftyMulL2 (h2DerivToLInftyL (u r)) (h2DerivL (u r))),
      lpInftyMulL2_ae (h2ToLInftyL (u r)) (h2Momentum (u r)),
      lpInftyMulL2_ae (h2ToLInftyL (u r)) (h2ValueL (u r)),
      lpInftyMulL2_ae (h2DerivToLInftyL (u r)) (h2DerivL (u r)),
      h2ToLInftyL_ae_eq (u r), h2DerivToLInftyL_ae_eq (u r)] with
      x ha0 hs0 hsub hm1 hm2 hm3 hv hd
    dsimp only [G_fn, g_op]
    rw [ha0, Pi.add_apply, hs0, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hm1, hm2, hm3,
      hv, hd, sq, sq]
  have hstep_n : ∀ n : ℕ,
      let R := (n : ℝ) + 1
      let η_n : ℝ → ℝ := fun x ↦ stdBump' (x / R) * η x
      let η'_n : ℝ → ℝ := fun x ↦ R⁻¹ * deriv stdBump' (x / R) * η x + stdBump' (x / R) * η' x
      (∫ x : ℝ, η_n x * h2Momentum (u c) x) - (∫ x : ℝ, η_n x * h2Momentum (u a) x) =
        ∫ r in a..c, ∫ x : ℝ, η'_n x * (h2ValueL (u r) x * h2Momentum (u r) x +
          ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2)) := by
    intro n R η_n η'_n
    have hR : 0 < R := by positivity
    have hηn_cont : Continuous η_n :=
      (stdBump'.continuous.comp (continuous_id.div_const R)).mul hη_cont
    have hη'n_cont : Continuous η'_n :=
      ((continuous_const.mul (hχ_der.comp (continuous_id.div_const R))).mul hη_cont).add
        ((stdBump'.continuous.comp (continuous_id.div_const R)).mul hη'_cont)
    have hηn_cs : HasCompactSupport η_n := (hasCompactSupport_stdBump'_div hR).mul_right
    have hη'n_cs : HasCompactSupport η'_n := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 * R))
        fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      by_contra! hgt
      have hnot := notMem_tsupport_stdBump'_div hR hgt.le
      have h0 : η'_n x = 0 := by
        dsimp only [η'_n]
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_deriv_subset h)),
          image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul, zero_mul, zero_add]
      exact hx h0
    have hηn_d : ∀ x : ℝ, HasDerivAt η_n (η'_n x) x := fun x ↦ by
      have h1 := ((stdBump'.contDiff (n := 1)).differentiable one_ne_zero (x / R)).hasDerivAt.comp x
        (by simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const R⁻¹ :
          HasDerivAt (fun y : ℝ ↦ y / R) R⁻¹ x)
      refine (h1.mul (hη_d x)).congr_deriv ?_
      dsimp only [Function.comp_def, η'_n]; ring
    have hηn_mem : MemLp η_n 2 volume := hηn_cont.memLp_of_hasCompactSupport hηn_cs
    have hη'n_mem : MemLp η'_n 2 volume := hη'n_cont.memLp_of_hasCompactSupport hη'n_cs
    let η_n_lp : Lp ℝ 2 volume := hηn_mem.toLp η_n
    let η'_n_lp : Lp ℝ 2 volume := hη'n_mem.toLp η'_n
    let Φ_k (k : ℕ) : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
      have hf : ContDiff ℝ 2 (rho k ⋆[lsmul ℝ ℝ, volume] η_n) :=
        (hasCompactSupport_rho k).contDiff_convolution_left (lsmul ℝ ℝ) (contDiff_rho k)
          (hηn_cont.locallyIntegrable (μ := volume))
      have hc : HasCompactSupport (rho k ⋆[lsmul ℝ ℝ, volume] η_n) :=
        (hasCompactSupport_rho k).convolution (lsmul ℝ ℝ) hηn_cs
      h2OfContDiffCompact'' hf hc
    have hΦk_val (k : ℕ) :
        h2ValueL (Φ_k k) = normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos k) volume η_n_lp := by
      apply Lp.ext
      have h1 := h2ValueL_h2OfContDiffCompact''_ae
        ((hasCompactSupport_rho k).contDiff_convolution_left (lsmul ℝ ℝ) (contDiff_rho k)
          (hηn_cont.locallyIntegrable (μ := volume)))
        ((hasCompactSupport_rho k).convolution (lsmul ℝ ℝ) hηn_cs)
      have h2 := normedBumpLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos k) hηn_mem
      rw [← rho_def k] at h2
      exact h1.trans h2.symm
    have hΦk_der (k : ℕ) :
        h2DerivL (Φ_k k) = normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos k) volume η'_n_lp := by
      apply Lp.ext
      have h1 := h2DerivL_h2OfContDiffCompact''_ae
        ((hasCompactSupport_rho k).contDiff_convolution_left (lsmul ℝ ℝ) (contDiff_rho k)
          (hηn_cont.locallyIntegrable (μ := volume)))
        ((hasCompactSupport_rho k).convolution (lsmul ℝ ℝ) hηn_cs)
      have h2 := normedBumpLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos k) hη'n_mem
      rw [← rho_def k] at h2
      refine h1.trans (EventuallyEq.trans (.of_forall fun x ↦ ?_) h2.symm)
      have hd_conv : HasDerivAt (rho k ⋆[lsmul ℝ ℝ, volume] η_n)
          ((deriv (rho k) ⋆[lsmul ℝ ℝ, volume] η_n) x) x :=
        (hasCompactSupport_rho k).hasDerivAt_convolution_left (lsmul ℝ ℝ)
          ((contDiff_rho k).of_le one_le_two) hηn_cont.locallyIntegrable x
      rw [hd_conv.deriv, convolution_def, convolution_def]
      simp only [lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self (fun z ↦ deriv (rho k) z * η_n (x - z)) volume x,
        ← integral_sub_left_eq_self (fun z ↦ rho k z * η'_n (x - z)) volume x]
      simp only [sub_sub_cancel]
      let p : ℝ → ℝ := fun y ↦ -rho k (x - y) * η_n y
      let p' : ℝ → ℝ := fun y ↦ deriv (rho k) (x - y) * η_n y - rho k (x - y) * η'_n y
      have hp_d : ∀ y : ℝ, HasDerivAt p (p' y) y := fun y ↦ by
        have hrho_d : HasDerivAt (fun z ↦ -rho k (x - z)) (deriv (rho k) (x - y)) y := by
          have h1 := ((contDiff_rho k).differentiable (by norm_num) (x - y)).hasDerivAt
          have h2 : HasDerivAt (fun z : ℝ ↦ x - z) (-1) y := by
            simpa using (hasDerivAt_id' y).const_sub x
          have hneg := (h1.comp y h2).neg
          refine hneg.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
        refine (hrho_d.mul (hηn_d y)).congr_deriv ?_
        dsimp only [p']; ring
      have hp_supp : ∀ y : ℝ, 3 * R ≤ |y| → p' y = 0 := fun y hy ↦ by
        have hnot := notMem_tsupport_stdBump'_div hR hy
        have hη0 : η_n y = 0 := by
          dsimp only [η_n]; rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
        have hη'0 : η'_n y = 0 := by
          dsimp only [η'_n]
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_deriv_subset h)),
            image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul, zero_mul, zero_add]
        dsimp only [p']; rw [hη0, hη'0, mul_zero, mul_zero, sub_zero]
      have hp_int : ∫ y : ℝ, p' y = 0 := by
        have hI : ∫ y : ℝ, p' y = ∫ y in (-3 * R)..(3 * R), p' y := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hp_supp y ?_
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy with h1 | h2
          · exact (neg_le_abs y).trans' (by linarith)
          · exact h2.le.trans (le_abs_self y)
        have hp'_c : Continuous p' :=
          (((continuous_deriv_rho k).comp (continuous_const.sub continuous_id)).mul hηn_cont).sub
            (((continuous_rho k).comp (continuous_const.sub continuous_id)).mul hη'n_cont)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -3 * R) (b := 3 * R)
          (fun y _ ↦ hp_d y) (hp'_c.intervalIntegrable _ _)
        have hnot_p := notMem_tsupport_stdBump'_div hR
          (by rw [abs_of_pos (by linarith)] : 3 * R ≤ |3 * R|)
        have hnot_m := notMem_tsupport_stdBump'_div hR
          (by rw [show -3 * R = -(3 * R) by ring, abs_neg, abs_of_pos (by linarith)] :
            3 * R ≤ |-3 * R|)
        have hp_p : p (3 * R) = 0 := by
          dsimp only [p, η_n]; rw [image_eq_zero_of_notMem_tsupport hnot_p, zero_mul, mul_zero]
        have hp_m : p (-3 * R) = 0 := by
          dsimp only [p, η_n]; rw [image_eq_zero_of_notMem_tsupport hnot_m, zero_mul, mul_zero]
        rw [hI, hftc, hp_p, hp_m, sub_zero]
      have hi1 : Integrable (fun y : ℝ ↦ deriv (rho k) (x - y) * η_n y) volume :=
        (((continuous_deriv_rho k).comp (continuous_const.sub continuous_id)).mul
          hηn_cont).integrable_of_hasCompactSupport hηn_cs.mul_left
      have hi2 : Integrable (fun y : ℝ ↦ rho k (x - y) * η'_n y) volume :=
        (((continuous_rho k).comp (continuous_const.sub continuous_id)).mul
          hη'n_cont).integrable_of_hasCompactSupport hη'n_cs.mul_left
      rw [show p' = fun y ↦ deriv (rho k) (x - y) * η_n y - rho k (x - y) * η'_n y from rfl,
        integral_sub hi1 hi2] at hp_int
      linarith
    have hLHS_lim : Tendsto (fun k : ℕ ↦
        (∫ x : ℝ, h2ValueL (Φ_k k) x * h2Momentum (u c) x) -
          ∫ x : ℝ, h2ValueL (Φ_k k) x * h2Momentum (u a) x)
        atTop (𝓝 ((∫ x : ℝ, η_n x * h2Momentum (u c) x) -
          ∫ x : ℝ, η_n x * h2Momentum (u a) x)) := by
      have hconv_k : Tendsto (fun k : ℕ ↦ h2ValueL (Φ_k k)) atTop (𝓝 η_n_lp) := by
        simp_rw [hΦk_val]
        exact tendsto_normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          (ContDiffBump.tendsto_rOut_shrinking one_pos) η_n_lp
      have hin_side (s : ℝ) :
          Tendsto (fun k : ℕ ↦ ∫ x : ℝ, h2ValueL (Φ_k k) x * h2Momentum (u s) x)
            atTop (𝓝 (∫ x : ℝ, η_n x * h2Momentum (u s) x)) := by
        have h1 : (fun k : ℕ ↦ ∫ x : ℝ, h2ValueL (Φ_k k) x * h2Momentum (u s) x) =
            fun k ↦ inner ℝ (h2Momentum (u s)) (h2ValueL (Φ_k k)) := by
          ext k; rw [L2.inner_def]
          exact integral_congr_ae (.of_forall fun x ↦ by simp [RCLike.inner_apply])
        have h2 : ∫ x : ℝ, η_n x * h2Momentum (u s) x = inner ℝ (h2Momentum (u s)) η_n_lp := by
          rw [L2.inner_def]
          refine integral_congr_ae (hηn_mem.coeFn_toLp.mono fun x hx ↦ ?_)
          simp only [RCLike.inner_apply, conj_trivial]; dsimp only [η_n_lp]; rw [hx]
        rw [h1, h2]
        exact ((innerSL ℝ (h2Momentum (u s))).continuous.tendsto η_n_lp).comp hconv_k
      exact (hin_side c).sub (hin_side a)
    have hRHS_lim : Tendsto (fun k : ℕ ↦
        ∫ r in a..c, ∫ x : ℝ, h2DerivL (Φ_k k) x * (h2ValueL (u r) x * h2Momentum (u r) x +
          ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2)))
        atTop (𝓝 (∫ r in a..c, ∫ x : ℝ, η'_n x * (h2ValueL (u r) x * h2Momentum (u r) x +
          ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2)))) := by
      have hconv_kd : Tendsto (fun k : ℕ ↦ h2DerivL (Φ_k k)) atTop (𝓝 η'_n_lp) := by
        simp_rw [hΦk_der]
        exact tendsto_normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          (ContDiffBump.tendsto_rOut_shrinking one_pos) η'_n_lp
      obtain ⟨Mg, hMg⟩ := isCompact_uIcc.exists_bound_of_continuousOn hG_cont.norm
      have hdiff_unif : Tendsto (fun k : ℕ ↦
          |(∫ r in a..c, inner ℝ (h2DerivL (Φ_k k)) (G_fn r)) -
            ∫ r in a..c, inner ℝ η'_n_lp (G_fn r)|) atTop (𝓝 0) := by
        have hbound_k (k : ℕ) :
            |(∫ r in a..c, inner ℝ (h2DerivL (Φ_k k)) (G_fn r)) -
              ∫ r in a..c, inner ℝ η'_n_lp (G_fn r)| ≤
              ‖h2DerivL (Φ_k k) - η'_n_lp‖ * max Mg 0 * |c - a| := by
          have hi1 : IntervalIntegrable (fun r ↦ inner ℝ (h2DerivL (Φ_k k)) (G_fn r))
              volume a c :=
            (ContinuousOn.inner continuousOn_const hG_cont).intervalIntegrable
          have hi2 : IntervalIntegrable (fun r ↦ inner ℝ η'_n_lp (G_fn r)) volume a c :=
            (ContinuousOn.inner continuousOn_const hG_cont).intervalIntegrable
          rw [← intervalIntegral.integral_sub hi1 hi2, ← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le_const
            (C := ‖h2DerivL (Φ_k k) - η'_n_lp‖ * max Mg 0) fun r hr ↦ ?_
          rw [Real.norm_eq_abs, ← inner_sub_left]
          have hMg_r0 : ‖G_fn r‖ ≤ Mg := by
            simpa only [Real.norm_eq_abs, abs_norm] using hMg r (uIoc_subset_uIcc hr)
          have hMg_r : ‖G_fn r‖ ≤ max Mg 0 := hMg_r0.trans (le_max_left _ _)
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hMg_r (norm_nonneg _))
        have h0_k : Tendsto (fun k : ℕ ↦ ‖h2DerivL (Φ_k k) - η'_n_lp‖ * max Mg 0 * |c - a|)
            atTop (𝓝 0) := by
          have hnorm0 : Tendsto (fun k : ℕ ↦ ‖h2DerivL (Φ_k k) - η'_n_lp‖) atTop (𝓝 0) := by
            have hc_const : Tendsto (fun _ : ℕ ↦ η'_n_lp) atTop (𝓝 η'_n_lp) := tendsto_const_nhds
            simpa only [sub_self, norm_zero] using (hconv_kd.sub hc_const).norm
          simpa only [zero_mul] using (hnorm0.mul_const (max Mg 0)).mul_const |c - a|
        exact squeeze_zero (fun _ ↦ abs_nonneg _) hbound_k h0_k
      have hL_eq (k : ℕ) :
          (∫ r in a..c, ∫ x : ℝ, h2DerivL (Φ_k k) x * (h2ValueL (u r) x * h2Momentum (u r) x +
            ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2))) =
          ∫ r in a..c, inner ℝ (h2DerivL (Φ_k k)) (G_fn r) := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [L2.inner_def]
        refine integral_congr_ae ((hG_ae r).mono fun x hx ↦ ?_)
        dsimp only at hx
        simp only [RCLike.inner_apply, conj_trivial]; rw [← hx, mul_comm]
      have hR_eq :
          (∫ r in a..c, ∫ x : ℝ, η'_n x * (h2ValueL (u r) x * h2Momentum (u r) x +
            ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2))) =
          ∫ r in a..c, inner ℝ η'_n_lp (G_fn r) := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hη'n_mem.coeFn_toLp, hG_ae r] with x h1 h2
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [η'_n_lp]; rw [h1, ← h2, mul_comm]
      simp_rw [hL_eq, hR_eq]
      exact tendsto_iff_norm_sub_tendsto_zero.mpr
        (by simpa only [Real.norm_eq_abs] using hdiff_unif)
    have hid (k : ℕ) :
        (∫ x : ℝ, h2ValueL (Φ_k k) x * h2Momentum (u c) x) -
          (∫ x : ℝ, h2ValueL (Φ_k k) x * h2Momentum (u a) x) =
        ∫ r in a..c, ∫ x : ℝ, h2DerivL (Φ_k k) x * (h2ValueL (u r) x * h2Momentum (u r) x +
          ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2)) :=
      integral_h2ValueL_mul_h2Momentum_sub_eq_div hu hw (Φ_k k) ha hc
    exact tendsto_nhds_unique (hLHS_lim.congr fun k ↦ hid k) hRHS_lim
  have hLHS_n : Tendsto (fun n : ℕ ↦
      (∫ x : ℝ, stdBump' (x / ((n : ℝ) + 1)) * η x * h2Momentum (u c) x) -
        ∫ x : ℝ, stdBump' (x / ((n : ℝ) + 1)) * η x * h2Momentum (u a) x)
      atTop (𝓝 ((∫ x : ℝ, η x * h2Momentum (u c) x) - ∫ x : ℝ, η x * h2Momentum (u a) x)) := by
    have hlim_side (s : ℝ) (hms : Integrable (h2Momentum (u s) : ℝ → ℝ) volume) :
        Tendsto (fun n : ℕ ↦ ∫ x : ℝ, stdBump' (x / ((n : ℝ) + 1)) * η x * h2Momentum (u s) x)
          atTop (𝓝 (∫ x : ℝ, η x * h2Momentum (u s) x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ M * |h2Momentum (u s) x|) ?_
        (hms.abs.const_mul M) ?_ ?_
      · intro n
        exact (((stdBump'.continuous.comp (continuous_id.div_const _)).mul
          hη_cont).aestronglyMeasurable).mul (Lp.aestronglyMeasurable _)
      · intro n
        refine .of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg stdBump'.nonneg]
        have h10 : stdBump' (x / ((n : ℝ) + 1)) * |η x| ≤ |η x| := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right stdBump'.le_one (abs_nonneg (η x))
        exact mul_le_mul_of_nonneg_right (h10.trans (hη_bd x)) (abs_nonneg _)
      · refine .of_forall fun x ↦ ?_
        have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
        have hdiv_t : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add hc1)
        have hb_t : Tendsto (fun n : ℕ ↦ stdBump' (x / ((n : ℝ) + 1))) atTop (𝓝 (stdBump' 0)) :=
          (stdBump'.continuous.continuousAt.tendsto).comp hdiv_t
        simpa only [hχ0, one_mul] using (hb_t.mul_const (η x)).mul_const _
    exact (hlim_side c hmc).sub (hlim_side a hma)
  have hRHS_n : Tendsto (fun n : ℕ ↦
      ∫ r in a..c, ∫ x : ℝ,
        (((n : ℝ) + 1)⁻¹ * deriv stdBump' (x / ((n : ℝ) + 1)) * η x +
          stdBump' (x / ((n : ℝ) + 1)) * η' x) *
          (h2ValueL (u r) x * h2Momentum (u r) x +
            ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2)))
      atTop (𝓝 (∫ r in a..c, ∫ x : ℝ, η' x * (h2ValueL (u r) x * h2Momentum (u r) x +
        ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2)))) := by
    let F_n (n : ℕ) (r : ℝ) : ℝ := ∫ x : ℝ,
      (((n : ℝ) + 1)⁻¹ * deriv stdBump' (x / ((n : ℝ) + 1)) * η x +
        stdBump' (x / ((n : ℝ) + 1)) * η' x) *
        (h2ValueL (u r) x * h2Momentum (u r) x +
          ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2))
    have hFn_pt (n : ℕ) (x : ℝ) :
        |((n : ℝ) + 1)⁻¹ * deriv stdBump' (x / ((n : ℝ) + 1)) * η x +
          stdBump' (x / ((n : ℝ) + 1)) * η' x| ≤ B₁ * M + M' := by
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hder_bd : |deriv stdBump' (x / ((n : ℝ) + 1))| ≤ B₁ := by
        simpa only [Real.norm_eq_abs] using hB₁ (x / ((n : ℝ) + 1))
      calc |((n : ℝ) + 1)⁻¹ * deriv stdBump' (x / ((n : ℝ) + 1)) * η x +
            stdBump' (x / ((n : ℝ) + 1)) * η' x|
          ≤ |((n : ℝ) + 1)⁻¹ * deriv stdBump' (x / ((n : ℝ) + 1)) * η x| +
            |stdBump' (x / ((n : ℝ) + 1)) * η' x| := abs_add_le _ _
        _ = ((n : ℝ) + 1)⁻¹ * |deriv stdBump' (x / ((n : ℝ) + 1))| * |η x| +
            stdBump' (x / ((n : ℝ) + 1)) * |η' x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹),
              abs_of_nonneg stdBump'.nonneg]
        _ ≤ 1 * B₁ * M + 1 * M' := by
            have := hη_bd x; have := hη'_bd x; have := stdBump'.le_one (x := x / ((n : ℝ) + 1))
            gcongr
        _ = B₁ * M + M' := by ring
    have hFn_meas (n : ℕ) : AEStronglyMeasurable (F_n n) (volume.restrict (uIoc a c)) := by
      let R := (n : ℝ) + 1
      have hR : 0 < R := by positivity
      let η'_n : ℝ → ℝ := fun x ↦ R⁻¹ * deriv stdBump' (x / R) * η x + stdBump' (x / R) * η' x
      have hη'_n_c : Continuous η'_n :=
        ((continuous_const.mul (hχ_der.comp (continuous_id.div_const R))).mul hη_cont).add
          ((stdBump'.continuous.comp (continuous_id.div_const R)).mul hη'_cont)
      have hη'_n_cs : HasCompactSupport η'_n := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 * R))
          fun x hx ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        by_contra! hgt
        have hnot := notMem_tsupport_stdBump'_div hR hgt.le
        have h0 : η'_n x = 0 := by
          dsimp only [η'_n]
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_deriv_subset h)),
            image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul, zero_mul, zero_add]
        exact hx h0
      have hη'_n_mem : MemLp η'_n 2 (volume : Measure ℝ) :=
        hη'_n_c.memLp_of_hasCompactSupport hη'_n_cs
      let η'_n_lp : Lp ℝ 2 (volume : Measure ℝ) := hη'_n_mem.toLp η'_n
      have heq : F_n n = fun r ↦ inner ℝ η'_n_lp (G_fn r) := by
        ext r; rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hη'_n_mem.coeFn_toLp, hG_ae r] with x h1 h2
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [η'_n_lp]; rw [h1, ← h2, mul_comm]
      rw [heq]
      exact ((ContinuousOn.inner continuousOn_const hG_cont).mono
        uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ (B₁ * M + M') * C_u) (.of_forall hFn_meas) ?_ intervalIntegrable_const ?_
    · refine .of_forall fun n ↦ .of_forall fun r hr ↦ ?_
      obtain ⟨hiG, hL1_bd⟩ := hCu r (uIoc_subset_uIcc hr)
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono ?_ (hiG.abs.const_mul (B₁ * M + M')) fun x ↦ ?_).trans ?_
      · refine (hiG.bdd_mul (c := B₁ * M + M') (((continuous_const.mul (hχ_der.comp
          (continuous_id.div_const _))).mul hη_cont).add
          ((stdBump'.continuous.comp (continuous_id.div_const _)).mul
            hη'_cont)).aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hFn_pt n x)).norm
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hFn_pt n x) (abs_nonneg _)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hL1_bd (by positivity)
    · refine .of_forall fun r hr ↦ ?_
      obtain ⟨hiG, _⟩ := hCu r (uIoc_subset_uIcc hr)
      refine tendsto_integral_of_dominated_convergence
        (fun x : ℝ ↦ (B₁ * M + M') * |h2ValueL (u r) x * h2Momentum (u r) x +
          ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2)|) ?_
        (hiG.abs.const_mul (B₁ * M + M')) ?_ ?_
      · intro n
        exact ((((continuous_const.mul (hχ_der.comp (continuous_id.div_const _))).mul hη_cont).add
          ((stdBump'.continuous.comp (continuous_id.div_const _)).mul
            hη'_cont)).aestronglyMeasurable).mul hiG.aestronglyMeasurable
      · intro n
        refine .of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hFn_pt n x) (abs_nonneg _)
      · refine .of_forall fun x ↦ ?_
        have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
        have hdiv_t : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add hc1)
        have hinv_t : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add hc1)
        have hd_t : Tendsto (fun n : ℕ ↦ deriv stdBump' (x / ((n : ℝ) + 1)))
            atTop (𝓝 (deriv stdBump' 0)) :=
          (hχ_der.continuousAt.tendsto).comp hdiv_t
        have hb_t : Tendsto (fun n : ℕ ↦ stdBump' (x / ((n : ℝ) + 1))) atTop (𝓝 (stdBump' 0)) :=
          (stdBump'.continuous.continuousAt.tendsto).comp hdiv_t
        have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * deriv stdBump' (x / ((n : ℝ) + 1)) * η x)
            atTop (𝓝 0) := by
          simpa only [zero_mul] using (hinv_t.mul hd_t).mul_const (η x)
        have ht2 : Tendsto (fun n : ℕ ↦ stdBump' (x / ((n : ℝ) + 1)) * η' x) atTop (𝓝 (η' x)) := by
          simpa only [hχ0, one_mul] using hb_t.mul_const (η' x)
        simpa only [zero_add] using (ht1.add ht2).mul_const _
  exact tendsto_nhds_unique (hLHS_n.congr fun n ↦ hstep_n n) hRHS_n

/-- General time differentiation of weighted momentum integrals against bounded `C¹` weight
families under `L¹(ℝ)` continuity of `s ↦ h2Momentum (u s)` near `t₀`. -/
theorem hasDerivWithinAt_integral_mul_h2Momentum_of_tendsto_l1 {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    {w : ℝ → ℝ → ℝ} {w' wx : ℝ → ℝ} {I : Set ℝ} {t₀ M Mx B : ℝ}
    (ht₀ : t₀ ∈ Ici (0 : ℝ)) (hI : I ∈ 𝓝[Ici (0 : ℝ)] t₀)
    (hm_int : ∀ s ∈ I, Integrable (h2Momentum (u s) : ℝ → ℝ) volume)
    (hm_l1 : Tendsto (fun s : ℝ ↦ ∫ x : ℝ, |h2Momentum (u s) x - h2Momentum (u t₀) x|)
      (𝓝[Ici 0] t₀) (𝓝 0))
    (hw_meas : ∀ s ∈ I, AEStronglyMeasurable (w s) volume)
    (hw'_meas : AEStronglyMeasurable w' volume)
    (hwx_cont : Continuous wx)
    (hw_bd : ∀ s ∈ I, ∀ x : ℝ, |w s x| ≤ M)
    (hwx_bd : ∀ x : ℝ, |wx x| ≤ Mx)
    (hw_space : ∀ x : ℝ, HasDerivAt (w t₀) (wx x) x)
    (hw_time : ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x) (w' x) (Ici 0) t₀)
    (hw_lip : ∀ s ∈ I, ∀ x : ℝ, |w s x - w t₀ x| ≤ B * |s - t₀|) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ x : ℝ, w s x * h2Momentum (u s) x)
      ((∫ x : ℝ, w' x * h2Momentum (u t₀) x) +
        ∫ x : ℝ, wx x * (h2ValueL (u t₀) x * h2Momentum (u t₀) x +
          ((b - 1) / 2) * ((h2ValueL (u t₀) x) ^ 2 - (h2DerivL (u t₀) x) ^ 2)))
      (Ici 0) t₀ := by
  have ht₀_I : t₀ ∈ I := mem_of_mem_nhdsWithin ht₀ hI
  have hm_t0 := hm_int t₀ ht₀_I
  have hwt0_cont : Continuous (w t₀) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hw_space x).continuousAt
  have hMx_nn : 0 ≤ Mx := (abs_nonneg (wx 0)).trans (hwx_bd 0)
  let wx_lp : Lp ℝ ⊤ (volume : Measure ℝ) :=
    (memLp_top_of_bound hwx_cont.aestronglyMeasurable Mx
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hwx_bd x)).toLp wx
  have hwx_ae : (wx_lp : ℝ → ℝ) =ᵐ[volume] wx :=
    (memLp_top_of_bound hwx_cont.aestronglyMeasurable Mx
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hwx_bd x)).coeFn_toLp
  let G_wx : ℝ → ℝ := fun r ↦ ∫ x : ℝ, wx x * (h2ValueL (u r) x * h2Momentum (u r) x +
    ((b - 1) / 2) * ((h2ValueL (u r) x) ^ 2 - (h2DerivL (u r) x) ^ 2))
  have hG_wx_cont : ContinuousOn G_wx (Ici 0) := by
    have heq : G_wx = fun r ↦
        inner ℝ (lpInftyMulL2 wx_lp (h2ValueL (u r))) (h2Momentum (u r)) +
          ((b - 1) / 2) * (inner ℝ (lpInftyMulL2 wx_lp (h2ValueL (u r))) (h2ValueL (u r)) -
            inner ℝ (lpInftyMulL2 wx_lp (h2DerivL (u r))) (h2DerivL (u r))) := by
      ext r
      rw [L2.inner_def, L2.inner_def, L2.inner_def]
      have h1 : ∫ x : ℝ, inner ℝ (lpInftyMulL2 wx_lp (h2ValueL (u r)) x) (h2Momentum (u r) x) =
          ∫ x : ℝ, wx x * (h2ValueL (u r) x * h2Momentum (u r) x) := by
        refine integral_congr_ae ?_
        filter_upwards [lpInftyMulL2_ae wx_lp (h2ValueL (u r)), hwx_ae] with x hm hwx
        simp only [RCLike.inner_apply, conj_trivial]; rw [hm, hwx]; ring
      have h2 : ∫ x : ℝ, inner ℝ (lpInftyMulL2 wx_lp (h2ValueL (u r)) x) (h2ValueL (u r) x) =
          ∫ x : ℝ, wx x * (h2ValueL (u r) x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [lpInftyMulL2_ae wx_lp (h2ValueL (u r)), hwx_ae] with x hm hwx
        simp only [RCLike.inner_apply, conj_trivial]; rw [hm, hwx]; ring
      have h3 : ∫ x : ℝ, inner ℝ (lpInftyMulL2 wx_lp (h2DerivL (u r)) x) (h2DerivL (u r) x) =
          ∫ x : ℝ, wx x * (h2DerivL (u r) x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [lpInftyMulL2_ae wx_lp (h2DerivL (u r)), hwx_ae] with x hm hwx
        simp only [RCLike.inner_apply, conj_trivial]; rw [hm, hwx]; ring
      have hi_1 : Integrable (fun x : ℝ ↦ wx x * (h2ValueL (u r) x * h2Momentum (u r) x)) volume :=
        (((Lp.memLp (h2ValueL (u r))).integrable_mul (Lp.memLp (h2Momentum (u r)))).bdd_mul
          (c := Mx) hwx_cont.aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hwx_bd x)).congr
          (.of_forall fun x ↦ by simp only [Pi.mul_apply])
      have hi_2 : Integrable (fun x : ℝ ↦ wx x * (h2ValueL (u r) x) ^ 2) volume :=
        (((Lp.memLp (h2ValueL (u r))).integrable_mul (Lp.memLp (h2ValueL (u r)))).bdd_mul
          (c := Mx) hwx_cont.aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hwx_bd x)).congr
          (.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
      have hi_3 : Integrable (fun x : ℝ ↦ wx x * (h2DerivL (u r) x) ^ 2) volume :=
        (((Lp.memLp (h2DerivL (u r))).integrable_mul (Lp.memLp (h2DerivL (u r)))).bdd_mul
          (c := Mx) hwx_cont.aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hwx_bd x)).congr
          (.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
      have hi_23 : Integrable
          (fun x : ℝ ↦ wx x * (h2ValueL (u r) x) ^ 2 - wx x * (h2DerivL (u r) x) ^ 2) volume :=
        hi_2.sub hi_3
      rw [h1, h2, h3, ← integral_sub hi_2 hi_3, ← integral_const_mul,
        ← integral_add hi_1 (hi_23.const_mul ((b - 1) / 2))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; ring
    rw [heq]
    have hc_u := h2ValueL.continuous.comp_continuousOn hu
    have hc_d := h2DerivL.continuous.comp_continuousOn hu
    have hc_m := continuous_h2Momentum.comp_continuousOn hu
    have hc_wu := (lpInftyMulL2 wx_lp).continuous.comp_continuousOn hc_u
    have hc_wd := (lpInftyMulL2 wx_lp).continuous.comp_continuousOn hc_d
    exact (hc_wu.inner hc_m).add
      (continuousOn_const.mul ((hc_wu.inner hc_u).sub (hc_wd.inner hc_d)))
  have hw'_bd : ∀ x : ℝ, |w' x| ≤ B := by
    intro x
    have ht₀_nn : 0 ≤ t₀ := ht₀
    have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add hc1)
    have ht_ev : ∀ᶠ k : ℕ in atTop, t₀ + ((k : ℝ) + 1)⁻¹ ∈ I ∩ Ici 0 := by
      have htend : Tendsto (fun k : ℕ ↦ t₀ + ((k : ℝ) + 1)⁻¹) atTop (𝓝[Ici 0] t₀) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k ↦ ?_⟩
        · simpa only [add_zero] using tendsto_const_nhds.add hinv
        · rw [mem_Ici]
          have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          linarith
      exact htend (inter_mem hI self_mem_nhdsWithin)
    have htend_punc : Tendsto (fun k : ℕ ↦ t₀ + ((k : ℝ) + 1)⁻¹) atTop (𝓝[Ici 0 \ {t₀}] t₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k ↦ ?_⟩
      · simpa only [add_zero] using tendsto_const_nhds.add hinv
      · refine ⟨?_, ?_⟩
        · rw [mem_Ici]
          have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          linarith
        · rw [mem_singleton_iff, add_eq_left]
          positivity
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hw_time x)).comp htend_punc
    have hslope' : Tendsto (fun k : ℕ ↦ |(t₀ + ((k : ℝ) + 1)⁻¹ - t₀)⁻¹ *
        (w (t₀ + ((k : ℝ) + 1)⁻¹) x - w t₀ x)|) atTop (𝓝 |w' x|) := by
      refine continuous_abs.continuousAt.tendsto.comp ?_
      simpa only [Function.comp_def, slope_def_module, vsub_eq_sub, smul_eq_mul] using hslope
    refine le_of_tendsto hslope' (ht_ev.mono fun k hk ↦ ?_)
    have hne : ((k : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    calc |(t₀ + ((k : ℝ) + 1)⁻¹ - t₀)⁻¹ * (w (t₀ + ((k : ℝ) + 1)⁻¹) x - w t₀ x)|
        = |((k : ℝ) + 1)⁻¹|⁻¹ * |w (t₀ + ((k : ℝ) + 1)⁻¹) x - w t₀ x| := by
          rw [add_sub_cancel_left, abs_mul, abs_inv]
      _ ≤ |((k : ℝ) + 1)⁻¹|⁻¹ * (B * |t₀ + ((k : ℝ) + 1)⁻¹ - t₀|) := by
          gcongr; exact hw_lip _ hk.1 x
      _ = B := by
          rw [add_sub_cancel_left, mul_comm B, inv_mul_cancel_left₀ (abs_ne_zero.mpr hne)]
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1_ev : ∀ᶠ s in 𝓝[Ici 0] t₀,
      B * (∫ x : ℝ, |h2Momentum (u s) x - h2Momentum (u t₀) x|) ≤ ε / 3 := by
    have h0 : Tendsto (fun s : ℝ ↦ B * ∫ x : ℝ, |h2Momentum (u s) x - h2Momentum (u t₀) x|)
        (𝓝[Ici 0] t₀) (𝓝 0) := by
      simpa only [mul_zero] using hm_l1.const_mul B
    exact (Metric.tendsto_nhds.mp h0 (ε / 3) (by positivity)).mono fun s hs ↦ by
      rw [Real.dist_eq, sub_zero] at hs
      exact (le_abs_self _).trans hs.le
  have h2_ev : ∀ᶠ s in 𝓝[Ici 0] t₀,
      ∀ r ∈ uIcc t₀ s, |G_wx r - G_wx t₀| ≤ ε / 3 := by
    have hmem : {r : ℝ | |G_wx r - G_wx t₀| ≤ ε / 3} ∈ 𝓝[Ici 0] t₀ := by
      have hcw := hG_wx_cont t₀ ht₀
      exact (Metric.tendsto_nhds.mp hcw (ε / 3) (by positivity)).mono fun r hr ↦ by
        rw [Real.dist_eq] at hr; exact hr.le
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ), self_mem_nhdsWithin] with
      s hs_ball hs_nn r hr
    refine hBall ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq] at hs_ball ⊢
      rcases le_total t₀ s with hle | hle
      · rw [uIcc_of_le hle, mem_Icc] at hr
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
        exact (sub_le_sub_right hr.2 t₀).trans_lt (hs_ball.trans_le' (le_abs_self _))
      · rw [uIcc_of_ge hle, mem_Icc] at hr
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]
        have : t₀ - r ≤ t₀ - s := sub_le_sub_left hr.1 t₀
        linarith [neg_le_abs (s - t₀)]
    · rcases le_total t₀ s with hle | hle
      · rw [uIcc_of_le hle, mem_Icc] at hr; exact ht₀.trans hr.1
      · rw [uIcc_of_ge hle, mem_Icc] at hr; exact hs_nn.trans hr.1
  have h3_ev : ∀ᶠ s in 𝓝[Ici 0] t₀,
      s ≠ t₀ → ∫ x : ℝ, |(s - t₀)⁻¹ * (w s x - w t₀ x) - w' x| * |h2Momentum (u t₀) x| ≤
        ε / 3 := by
    let Q (s : ℝ) (x : ℝ) : ℝ := |(s - t₀)⁻¹ * (w s x - w t₀ x) - w' x| * |h2Momentum (u t₀) x|
    have hI_punc : I ∩ (Ici 0 \ {t₀}) ∈ 𝓝[Ici 0 \ {t₀}] t₀ :=
      inter_mem (nhdsWithin_mono t₀ sdiff_subset hI) self_mem_nhdsWithin
    have hQ_lim : Tendsto (fun s : ℝ ↦ ∫ x : ℝ, Q s x) (𝓝[Ici 0 \ {t₀}] t₀) (𝓝 0) := by
      have ht0 := tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (l := 𝓝[Ici 0 \ {t₀}] t₀) (F := Q) (f := fun _ : ℝ ↦ (0 : ℝ))
        (bound := fun x : ℝ ↦ (2 * B) * |h2Momentum (u t₀) x|) ?_ ?_
        (hm_t0.abs.const_mul (2 * B)) ?_
      · simpa only [integral_zero] using ht0
      · refine Filter.eventually_of_mem hI_punc fun s hs ↦ ?_
        have hdiff_m : AEStronglyMeasurable
            (fun x : ℝ ↦ (s - t₀)⁻¹ * (w s x - w t₀ x) - w' x) volume :=
          (((hw_meas s hs.1).sub hwt0_cont.aestronglyMeasurable).const_mul (s - t₀)⁻¹).sub hw'_meas
        exact (continuous_abs.comp_aestronglyMeasurable hdiff_m).mul hm_t0.abs.aestronglyMeasurable
      · refine Filter.eventually_of_mem hI_punc fun s hs ↦ .of_forall fun x ↦ ?_
        have hne : s - t₀ ≠ 0 := sub_ne_zero.mpr hs.2.2
        have hq1 : |(s - t₀)⁻¹ * (w s x - w t₀ x)| ≤ B := by
          calc |(s - t₀)⁻¹ * (w s x - w t₀ x)|
              = |s - t₀|⁻¹ * |w s x - w t₀ x| := by rw [abs_mul, abs_inv]
            _ ≤ |s - t₀|⁻¹ * (B * |s - t₀|) := by gcongr; exact hw_lip s hs.1 x
            _ = B := by rw [mul_comm B, inv_mul_cancel_left₀ (abs_ne_zero.mpr hne)]
        have hq2 : |(s - t₀)⁻¹ * (w s x - w t₀ x) - w' x| ≤ 2 * B := by
          calc |(s - t₀)⁻¹ * (w s x - w t₀ x) - w' x|
              ≤ |(s - t₀)⁻¹ * (w s x - w t₀ x)| + |w' x| := abs_sub _ _
            _ ≤ B + B := add_le_add hq1 (hw'_bd x)
            _ = 2 * B := (two_mul B).symm
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right hq2 (abs_nonneg _)
      · refine .of_forall fun x ↦ ?_
        have hsl := hasDerivWithinAt_iff_tendsto_slope.mp (hw_time x)
        have hq0 : Tendsto (fun s : ℝ ↦ |(s - t₀)⁻¹ * (w s x - w t₀ x) - w' x|)
            (𝓝[Ici 0 \ {t₀}] t₀) (𝓝 0) := by
          have hsl' : Tendsto (fun s : ℝ ↦ (s - t₀)⁻¹ * (w s x - w t₀ x) - w' x)
              (𝓝[Ici 0 \ {t₀}] t₀) (𝓝 0) := by
            simpa only [slope_def_module, vsub_eq_sub, smul_eq_mul, sub_self] using
              hsl.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ w' x) _ _)
          simpa only [Function.comp_def, abs_zero] using
            continuous_abs.continuousAt.tendsto.comp hsl'
        simpa only [zero_mul] using hq0.mul_const |h2Momentum (u t₀) x|
    have hpunc_ev := (Metric.tendsto_nhds.mp hQ_lim (ε / 3) (by positivity)).mono fun s hs ↦ by
      rw [Real.dist_eq, sub_zero] at hs
      exact (le_abs_self _).trans hs.le
    obtain ⟨U, hU_open, ht₀_U, hU_sub⟩ := mem_nhdsWithin.mp hpunc_ev
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds ht₀_U), self_mem_nhdsWithin] with
      s hsU hs_nn hs_ne
    exact hU_sub ⟨hsU, hs_nn, hs_ne⟩
  filter_upwards [hI, self_mem_nhdsWithin, h1_ev, h2_ev, h3_ev] with s hsI hs_nn h1 h2 h3
  rcases eq_or_ne s t₀ with rfl | hs_ne
  · simp
  have hm_s := hm_int s hsI
  have hM_nn : 0 ≤ M := (abs_nonneg (w t₀ 0)).trans (hw_bd t₀ ht₀_I 0)
  have hi_ws_ms : Integrable (fun x : ℝ ↦ w s x * h2Momentum (u s) x) volume :=
    hm_s.bdd_mul (c := M) (hw_meas s hsI)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd s hsI x)
  have hi_wt0_ms : Integrable (fun x : ℝ ↦ w t₀ x * h2Momentum (u s) x) volume :=
    hm_s.bdd_mul (c := M) hwt0_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd t₀ ht₀_I x)
  have hi_ws_mt0 : Integrable (fun x : ℝ ↦ w s x * h2Momentum (u t₀) x) volume :=
    hm_t0.bdd_mul (c := M) (hw_meas s hsI)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd s hsI x)
  have hi_wt0_mt0 : Integrable (fun x : ℝ ↦ w t₀ x * h2Momentum (u t₀) x) volume :=
    hm_t0.bdd_mul (c := M) hwt0_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bd t₀ ht₀_I x)
  have hi_w'_mt0 : Integrable (fun x : ℝ ↦ w' x * h2Momentum (u t₀) x) volume :=
    hm_t0.bdd_mul (c := B) hw'_meas
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hw'_bd x)
  let A1 : ℝ := ∫ x : ℝ, (w s x - w t₀ x) * (h2Momentum (u s) x - h2Momentum (u t₀) x)
  let A2 : ℝ := (∫ x : ℝ, (w s x - w t₀ x) * h2Momentum (u t₀) x) -
    (s - t₀) * ∫ x : ℝ, w' x * h2Momentum (u t₀) x
  let A3 : ℝ := ((∫ x : ℝ, w t₀ x * h2Momentum (u s) x) -
      ∫ x : ℝ, w t₀ x * h2Momentum (u t₀) x) - (s - t₀) * G_wx t₀
  have hdecomp : (∫ x : ℝ, w s x * h2Momentum (u s) x) -
      (∫ x : ℝ, w t₀ x * h2Momentum (u t₀) x) -
      (s - t₀) • ((∫ x : ℝ, w' x * h2Momentum (u t₀) x) + G_wx t₀) =
      A1 + A2 + A3 := by
    have hs_sub : (∫ x : ℝ, w s x * h2Momentum (u s) x) -
        ∫ x : ℝ, w t₀ x * h2Momentum (u s) x =
        ∫ x : ℝ, (w s x - w t₀ x) * h2Momentum (u s) x := by
      rw [← integral_sub hi_ws_ms hi_wt0_ms]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    have ht0_sub : (∫ x : ℝ, w s x * h2Momentum (u t₀) x) -
        ∫ x : ℝ, w t₀ x * h2Momentum (u t₀) x =
        ∫ x : ℝ, (w s x - w t₀ x) * h2Momentum (u t₀) x := by
      rw [← integral_sub hi_ws_mt0 hi_wt0_mt0]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    have h1_split : ∫ x : ℝ, (w s x - w t₀ x) * (h2Momentum (u s) x - h2Momentum (u t₀) x) =
        ((∫ x : ℝ, w s x * h2Momentum (u s) x) - ∫ x : ℝ, w t₀ x * h2Momentum (u s) x) -
          ((∫ x : ℝ, w s x * h2Momentum (u t₀) x) - ∫ x : ℝ, w t₀ x * h2Momentum (u t₀) x) := by
      have hi_s' : Integrable (fun x : ℝ ↦ (w s x - w t₀ x) * h2Momentum (u s) x) volume :=
        (hi_ws_ms.sub hi_wt0_ms).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
      have hi_t0' : Integrable (fun x : ℝ ↦ (w s x - w t₀ x) * h2Momentum (u t₀) x) volume :=
        (hi_ws_mt0.sub hi_wt0_mt0).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
      rw [hs_sub, ht0_sub, ← integral_sub hi_s' hi_t0']
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    rw [smul_eq_mul]
    dsimp only [A1, A2, A3]
    linarith [ht0_sub]
  have hA1_le : |A1| ≤ (ε / 3) * |s - t₀| := by
    dsimp only [A1]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi_l : Integrable (fun x : ℝ ↦
        ‖(w s x - w t₀ x) * (h2Momentum (u s) x - h2Momentum (u t₀) x)‖) volume := by
      have hi_base := (hi_ws_ms.sub hi_wt0_ms).sub (hi_ws_mt0.sub hi_wt0_mt0)
      refine (hi_base.congr (.of_forall fun x ↦ ?_)).norm
      simp only [Pi.sub_apply]; ring
    have hi_r : Integrable (fun x : ℝ ↦
        (B * |s - t₀|) * |h2Momentum (u s) x - h2Momentum (u t₀) x|) volume :=
      (hm_s.sub hm_t0).abs.const_mul (B * |s - t₀|)
    refine (integral_mono hi_l hi_r fun x ↦ ?_).trans ?_
    · dsimp only
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hw_lip s hsI x) (abs_nonneg _)
    · rw [integral_const_mul]
      calc (B * |s - t₀|) * ∫ x : ℝ, |h2Momentum (u s) x - h2Momentum (u t₀) x|
          = (B * ∫ x : ℝ, |h2Momentum (u s) x - h2Momentum (u t₀) x|) * |s - t₀| := by ring
        _ ≤ (ε / 3) * |s - t₀| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hA2_le : |A2| ≤ (ε / 3) * |s - t₀| := by
    have hne : s - t₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    have hA2_eq : A2 = (s - t₀) * ∫ x : ℝ,
        ((s - t₀)⁻¹ * (w s x - w t₀ x) - w' x) * h2Momentum (u t₀) x := by
      have hi_diff : Integrable (fun x : ℝ ↦ (w s x - w t₀ x) * h2Momentum (u t₀) x) volume :=
        (hi_ws_mt0.sub hi_wt0_mt0).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
      have hi_inv : Integrable (fun x : ℝ ↦
          (s - t₀)⁻¹ * ((w s x - w t₀ x) * h2Momentum (u t₀) x)) volume :=
        hi_diff.const_mul (s - t₀)⁻¹
      have hsub_int : ∫ x : ℝ, ((s - t₀)⁻¹ * (w s x - w t₀ x) - w' x) * h2Momentum (u t₀) x =
          (s - t₀)⁻¹ * (∫ x : ℝ, (w s x - w t₀ x) * h2Momentum (u t₀) x) -
            ∫ x : ℝ, w' x * h2Momentum (u t₀) x := by
        rw [← integral_const_mul, ← integral_sub hi_inv hi_w'_mt0]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
      dsimp only [A2]
      rw [hsub_int, mul_sub, mul_inv_cancel_left₀ hne]
    rw [hA2_eq, abs_mul, mul_comm |s - t₀|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have heq_n : (fun x : ℝ ↦ ‖((s - t₀)⁻¹ * (w s x - w t₀ x) - w' x) * h2Momentum (u t₀) x‖) =
        fun x ↦ |(s - t₀)⁻¹ * (w s x - w t₀ x) - w' x| * |h2Momentum (u t₀) x| :=
      funext fun x ↦ by rw [Real.norm_eq_abs, abs_mul]
    rw [heq_n]
    exact h3 hs_ne
  have hA3_le : |A3| ≤ (ε / 3) * |s - t₀| := by
    have hdiv := integral_mul_h2Momentum_sub_eq_div_of_hasDerivAt hu hw hw_space hwx_cont
      (hw_bd t₀ ht₀_I) hwx_bd ht₀ hs_nn hm_t0 hm_s
    have hA3_eq : A3 = ∫ r in t₀..s, (G_wx r - G_wx t₀) := by
      have hiG_ii : IntervalIntegrable G_wx volume t₀ s := by
        have hsub : uIcc t₀ s ⊆ Ici 0 := fun r hr ↦ by
          rcases le_total t₀ s with hle | hle
          · rw [uIcc_of_le hle, mem_Icc] at hr; exact ht₀.trans hr.1
          · rw [uIcc_of_ge hle, mem_Icc] at hr; exact hs_nn.trans hr.1
        exact (hG_wx_cont.mono hsub).intervalIntegrable
      rw [intervalIntegral.integral_sub hiG_ii intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [A3, G_wx]
      linarith [hdiv]
    rw [hA3_eq, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 3) fun r hr ↦ ?_
    rw [Real.norm_eq_abs]
    exact h2 r (uIoc_subset_uIcc hr)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  change |(∫ x : ℝ, w s x * h2Momentum (u s) x) - (∫ x : ℝ, w t₀ x * h2Momentum (u t₀) x) -
    (s - t₀) • ((∫ x : ℝ, w' x * h2Momentum (u t₀) x) + G_wx t₀)| ≤ ε * |s - t₀|
  rw [hdecomp]
  calc |A1 + A2 + A3|
      ≤ |A1 + A2| + |A3| := abs_add_le _ _
    _ ≤ |A1| + |A2| + |A3| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (ε / 3) * |s - t₀| + (ε / 3) * |s - t₀| + (ε / 3) * |s - t₀| :=
        add_le_add (add_le_add hA1_le hA2_le) hA3_le
    _ = ε * |s - t₀| := by ring

/-- Time differentiation of weighted momentum integrals `s ↦ ∫ w(s, x) m(s, x) dx` along global
`H²(ℝ)` weak `b`-family solutions with nonnegative integrable initial momentum. -/
theorem hasDerivWithinAt_integral_mul_h2Momentum {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {w : ℝ → ℝ → ℝ} {w' wx : ℝ → ℝ} {I : Set ℝ} {t₀ M Mx B : ℝ}
    (ht₀ : t₀ ∈ Ici (0 : ℝ)) (hI : I ∈ 𝓝[Ici (0 : ℝ)] t₀)
    (hw_meas : ∀ s ∈ I, AEStronglyMeasurable (w s) volume)
    (hw'_meas : AEStronglyMeasurable w' volume)
    (hwx_cont : Continuous wx)
    (hw_bd : ∀ s ∈ I, ∀ x : ℝ, |w s x| ≤ M)
    (hwx_bd : ∀ x : ℝ, |wx x| ≤ Mx)
    (hw_space : ∀ x : ℝ, HasDerivAt (w t₀) (wx x) x)
    (hw_time : ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x) (w' x) (Ici 0) t₀)
    (hw_lip : ∀ s ∈ I, ∀ x : ℝ, |w s x - w t₀ x| ≤ B * |s - t₀|) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ x : ℝ, w s x * h2Momentum (u s) x)
      ((∫ x : ℝ, w' x * h2Momentum (u t₀) x) +
        ∫ x : ℝ, wx x * (h2ValueL (u t₀) x * h2Momentum (u t₀) x +
          ((b - 1) / 2) * ((h2ValueL (u t₀) x) ^ 2 - (h2DerivL (u t₀) x) ^ 2)))
      (Ici 0) t₀ :=
  hasDerivWithinAt_integral_mul_h2Momentum_of_tendsto_l1 (I := I ∩ Ici 0) hu hw ht₀
    (inter_mem hI self_mem_nhdsWithin)
    (fun _ hs ↦ integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int hs.2)
    (tendsto_h2Momentum_l1_of_nonneg hu hw hm0_nn hm0_int ht₀)
    (fun s hs ↦ hw_meas s hs.1) hw'_meas hwx_cont (fun s hs ↦ hw_bd s hs.1) hwx_bd
    hw_space hw_time (fun s hs ↦ hw_lip s hs.1)

/-- Time differentiation of weighted momentum integrals `s ↦ ∫ w(s, x) m(s, x) dx` along global
`H²(ℝ)` weak `b`-family solutions with nonpositive integrable initial momentum. -/
theorem hasDerivWithinAt_integral_mul_h2Momentum_of_nonpos {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_np : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0)
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {w : ℝ → ℝ → ℝ} {w' wx : ℝ → ℝ} {I : Set ℝ} {t₀ M Mx B : ℝ}
    (ht₀ : t₀ ∈ Ici (0 : ℝ)) (hI : I ∈ 𝓝[Ici (0 : ℝ)] t₀)
    (hw_meas : ∀ s ∈ I, AEStronglyMeasurable (w s) volume)
    (hw'_meas : AEStronglyMeasurable w' volume)
    (hwx_cont : Continuous wx)
    (hw_bd : ∀ s ∈ I, ∀ x : ℝ, |w s x| ≤ M)
    (hwx_bd : ∀ x : ℝ, |wx x| ≤ Mx)
    (hw_space : ∀ x : ℝ, HasDerivAt (w t₀) (wx x) x)
    (hw_time : ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x) (w' x) (Ici 0) t₀)
    (hw_lip : ∀ s ∈ I, ∀ x : ℝ, |w s x - w t₀ x| ≤ B * |s - t₀|) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ x : ℝ, w s x * h2Momentum (u s) x)
      ((∫ x : ℝ, w' x * h2Momentum (u t₀) x) +
        ∫ x : ℝ, wx x * (h2ValueL (u t₀) x * h2Momentum (u t₀) x +
          ((b - 1) / 2) * ((h2ValueL (u t₀) x) ^ 2 - (h2DerivL (u t₀) x) ^ 2)))
      (Ici 0) t₀ :=
  hasDerivWithinAt_integral_mul_h2Momentum_of_tendsto_l1 (I := I ∩ Ici 0) hu hw ht₀
    (inter_mem hI self_mem_nhdsWithin)
    (fun _ hs ↦ integrable_h2Momentum_of_nonpos hu hw hm0_np hm0_int hs.2)
    (tendsto_h2Momentum_l1_of_nonpos hu hw hm0_np hm0_int ht₀)
    (fun s hs ↦ hw_meas s hs.1) hw'_meas hwx_cont (fun s hs ↦ hw_bd s hs.1) hwx_bd
    hw_space hw_time (fun s hs ↦ hw_lip s hs.1)

/-! ### Non-vacuous `H²(ℝ)` initial-data witness with positive `L¹(ℝ)` momentum -/

private lemma memLp_two_sechSqWeight : MemLp sechSqWeight 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq integrable_sechSqWeight.aestronglyMeasurable]
  refine integrable_sechSqWeight.mono'
    (integrable_sechSqWeight.aestronglyMeasurable.pow 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (sechSqWeight_le_one x) (sechSqWeight_pos x).le

/-- Explicit `H²(ℝ)` initial-data witness whose momentum `(1 - ∂ₓ²) u` equals `sechSqWeight` a.e. -/
def sechSqMomentumH2 : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  (exists_h2_sub_secondDeriv_eq (memLp_two_sechSqWeight.toLp sechSqWeight)).choose

/-- Almost-everywhere evaluation `h2Momentum sechSqMomentumH2 =ᵐ sechSqWeight`. -/
theorem h2Momentum_sechSqMomentumH2_ae :
    (h2Momentum sechSqMomentumH2 : ℝ → ℝ) =ᵐ[volume] sechSqWeight := by
  have hsub :=
    (exists_h2_sub_secondDeriv_eq (memLp_two_sechSqWeight.toLp sechSqWeight)).choose_spec.1
  have hm : h2Momentum sechSqMomentumH2 = memLp_two_sechSqWeight.toLp sechSqWeight := by
    rwa [h2Momentum_def]
  rw [hm]
  exact memLp_two_sechSqWeight.coeFn_toLp

/-- Nonnegativity `0 ≤ᵐ h2Momentum sechSqMomentumH2`. -/
theorem h2Momentum_sechSqMomentumH2_nonneg :
    0 ≤ᵐ[volume] (h2Momentum sechSqMomentumH2 : ℝ → ℝ) :=
  h2Momentum_sechSqMomentumH2_ae.symm.mono fun x hx ↦ by
    change 0 ≤ h2Momentum sechSqMomentumH2 x
    rw [← hx]
    exact (sechSqWeight_pos x).le

/-- `L¹(ℝ)` integrability of `h2Momentum sechSqMomentumH2`. -/
theorem integrable_h2Momentum_sechSqMomentumH2 :
    Integrable (h2Momentum sechSqMomentumH2 : ℝ → ℝ) volume :=
  integrable_sechSqWeight.congr h2Momentum_sechSqMomentumH2_ae.symm

/-- Exact total momentum `∫ h2Momentum sechSqMomentumH2 = 2`. -/
theorem integral_h2Momentum_sechSqMomentumH2 :
    ∫ x : ℝ, h2Momentum sechSqMomentumH2 x = 2 :=
  (integral_congr_ae h2Momentum_sechSqMomentumH2_ae).trans integral_sechSqWeight

/-- `sechSqMomentumH2` is strictly nonzero in `H²(ℝ)`. -/
theorem sechSqMomentumH2_ne_zero : sechSqMomentumH2 ≠ 0 := by
  intro h0
  have hint := integral_h2Momentum_sechSqMomentumH2
  rw [h0, h2Momentum_zero] at hint
  have hz : ∫ x : ℝ, (0 : Lp ℝ 2 volume) x = 0 := by
    refine (integral_congr_ae (Lp.coeFn_zero ℝ 2 volume)).trans ?_
    simp
  linarith

end Papers.arxiv_2408_07043
