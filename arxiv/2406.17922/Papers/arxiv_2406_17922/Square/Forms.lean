/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ExteriorCalculus.CartanCalculus
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Analytic Differential Forms, Cartan Calculus, and Vector Fields on the Square

Foundational infrastructure for Section 5 ("Square") of Losev, Sheptunov, and Geng,
*On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922`,
`L-infinity_action.tex`), covering smooth forms on $\mathbb{R}^2$
(restricted to $[0, 1]^2$), exterior derivatives, planar vector fields, the Cartan calculus,
monomial basis brackets, and the projective $\mathfrak{sl}_3(\mathbb{R})$ subalgebra.

## Main declarations

* Analytic interval-integral helpers: `contDiff_omega_intervalIntegral_left`,
  `contDiff_omega_intervalIntegral_right`, `fderiv_intervalIntegral_left_one_zero`,
  `fderiv_intervalIntegral_left_zero_one`, `fderiv_intervalIntegral_right_zero_one`,
  `fderiv_intervalIntegral_right_one_zero`, `integral_fderiv_left`, `integral_fderiv_right`,
  `continuous_intervalIntegral_swap`, `fderiv_affine2_eval`.
* Forms and exterior derivatives: `Papers.arxiv_2406_17922.Square.SquareForm`, `SquareForm0`,
  `SquareForm1`, `SquareForm2`, `SquareForms`, `form0Val`, `mkForm0`, `dxForm`, `dyForm`,
  `form1CoeffX`, `form1CoeffY`, `mkForm1`, `funSmul1`, `form1_eq_decomp`, `dxWedgeDy`,
  `form2Coeff`, `mkForm2`, `form2_eq_decomp`, `d0`, `d1`, `squareD`, `d1_comp_d0`,
  `squareD_comp_squareD`.
* Planar vector fields and Cartan calculus: `Papers.arxiv_2406_17922.Square.SquareVectorField`,
  `vecX`, `vecY`, `divVec`, `interior1`, `interior2`, `lieDeriv0`, `lieDeriv1`, `lieDeriv2`,
  `lieDerivSquare`, `lieDeriv0_eq_interior1_d0`, `lieDeriv1_eq_cartan`,
  `lieDeriv2_eq_d1_interior2`, `squareD_comm_lieDerivSquare`.
* Monomial fields and projective $\mathfrak{sl}_3(\mathbb{R})$: `monomialVecX`, `monomialVecY`,
  `lie_monomialVecX_monomialVecX`, `lie_monomialVecY_monomialVecY`,
  `lie_monomialVecX_monomialVecY`, `projectiveSl3Hom`, `projectiveSl3Hom_injective`,
  `projectiveSl3_witness`.

## Source correspondence

* `L-infinity_action.tex`, `\section{Square}`, Eqs. (79)–(81).

## Formalization Notes

None in this module (see `Square.Action` for discrepancies in Eqs. (119)–(121)).
-/

@[expose] public section

noncomputable section

open ContinuousAlternatingMap Filter MeasureTheory Set
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2406_17922.Square

/-! ### 0. Analyticity and differentiation under interval integrals -/

section AnalyticIntegrals

private lemma analyticAt_intervalIntegral_of_hasFPowerSeriesOnBall
    {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ} {c y₀ : ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p (c, y₀) r) {r₁ : ℝ≥0} (hr₁_pos : 0 < r₁)
    (hr₁ : (r₁ : ℝ≥0∞) + r₁ < r) {a b : ℝ} (ha : a ∈ Metric.ball c r₁)
    (hb : b ∈ Metric.ball c r₁) :
    AnalyticAt ℝ (fun y ↦ ∫ t in a..b, f (t, y)) y₀ := by
  have hr₁_lt : (r₁ : ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt (le_add_right le_rfl) (hr₁.trans_le hf.r_le)
  have hrad : (r₁ : ℝ≥0∞) + r₁ < p.radius := hr₁.trans_le hf.r_le
  let inrL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  let q : ℝ → FormalMultilinearSeries ℝ ℝ ℝ := fun t k ↦
    (p.changeOrigin (t - c, (0 : ℝ)) k).compContinuousLinearMap (fun _ ↦ inrL)
  have hmem_ball : ∀ t ∈ uIcc a b, ‖(t - c, (0 : ℝ))‖₊ < r₁ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ha hb
    rw [mem_uIcc] at ht
    have htc : |t - c| < r₁ := by
      rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact abs_lt.2 ⟨by linarith [abs_lt.1 ha, abs_lt.1 hb],
          by linarith [abs_lt.1 ha, abs_lt.1 hb]⟩
    change max ‖t - c‖₊ ‖(0 : ℝ)‖₊ < r₁
    simpa [← NNReal.coe_lt_coe, Real.norm_eq_abs] using htc
  have hq_cont (k : ℕ) : ContinuousOn (fun t ↦ q t k) (uIcc a b) := by
    have h_an := (p.hasFPowerSeriesOnBall_changeOrigin k hf.radius_pos).analyticOnNhd.continuousOn
    have h_maps : MapsTo (fun t : ℝ ↦ (t - c, (0 : ℝ))) (uIcc a b) (Metric.eball 0 p.radius) := by
      intro t ht
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact (ENNReal.coe_lt_coe.2 (hmem_ball t ht)).trans hr₁_lt
    let compCLM : ((ℝ × ℝ) [×k]→L[ℝ] ℝ) →L[ℝ] (ℝ [×k]→L[ℝ] ℝ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k ↦ inrL)
    exact compCLM.continuous.comp_continuousOn <|
      h_an.comp (by fun_prop : Continuous fun t : ℝ ↦ (t - c, (0 : ℝ))).continuousOn h_maps
  let M : ℕ → ℝ := fun k ↦
    ∑' s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }, (‖p (k + s.1)‖₊ * r₁ ^ s.1 : ℝ)
  have hM_sum : Summable fun k ↦ M k * (r₁ : ℝ) ^ k := by
    refine (NNReal.summable_coe.2 (NNReal.summable_sigma.1
      (p.changeOriginSeries_summable_aux₁ hrad)).2).congr fun k ↦ ?_
    simp only [M, NNReal.coe_tsum, NNReal.coe_mul, NNReal.coe_pow]
    rw [← tsum_mul_right]
  have hq_bound (k : ℕ) : ∀ t ∈ uIcc a b, ‖q t k‖ ≤ M k := by
    intro t ht
    have hxt : (‖(t - c, (0 : ℝ))‖₊ : ℝ≥0∞) < p.radius :=
      (ENNReal.coe_lt_coe.2 (hmem_ball t ht)).trans hr₁_lt
    have h_le1 : ‖q t k‖ ≤ ‖p.changeOrigin (t - c, (0 : ℝ)) k‖ := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hinr : ‖inrL‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [inrL]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using pow_le_one₀ (norm_nonneg _) hinr)
    have h_le3 := (p.changeOriginSeries_summable_aux₂ hxt k).tsum_le_tsum
      (fun s ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left' (hmem_ball t ht).le _) (by positivity))
      (p.changeOriginSeries_summable_aux₂ hr₁_lt k)
    refine h_le1.trans ?_
    simpa [M, NNReal.coe_tsum, NNReal.coe_mul, NNReal.coe_pow] using
      NNReal.coe_le_coe.2 ((p.nnNorm_changeOrigin_le k hxt).trans h_le3)
  let Q : FormalMultilinearSeries ℝ ℝ ℝ := fun k ↦ ∫ t in a..b, q t k
  have hQ_rad : (r₁ : ℝ≥0∞) ≤ Q.radius := by
    refine FormalMultilinearSeries.le_radius_of_summable Q
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hM_sum.mul_left |b - a|))
    have hQ_norm : ‖Q k‖ ≤ M k * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
        hq_bound k t (Set.uIoc_subset_uIcc ht)
    calc ‖Q k‖ * (r₁ : ℝ) ^ k ≤ (M k * |b - a|) * (r₁ : ℝ) ^ k := by gcongr
      _ = |b - a| * (M k * (r₁ : ℝ) ^ k) := by ring
  have hQ_pow : HasFPowerSeriesOnBall (fun y ↦ ∫ t in a..b, f (t, y)) Q y₀ r₁ := by
    refine ⟨hQ_rad, ENNReal.coe_pos.2 hr₁_pos, fun {y} hy ↦ ?_⟩
    have hy_norm : ‖y‖ < (r₁ : ℝ) := by
      simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe] using hy
    let ev (k : ℕ) : (ℝ [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      { toFun := fun m ↦ m (fun _ ↦ y), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, cont := continuous_eval_const (fun _ ↦ y) }
    have hQ_eval (k : ℕ) : Q k (fun _ ↦ y) = ∫ t in a..b, q t k (fun _ ↦ y) :=
      ((ev k).intervalIntegral_comp_comm (hq_cont k).intervalIntegrable).symm
    simp only [hQ_eval]
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun k t ↦ q t k (fun _ ↦ y)) (f := fun t ↦ f (t, y₀ + y))
      (fun k _ ↦ M k * (r₁ : ℝ) ^ k) (fun k ↦ ?_) (fun k ↦ ?_)
      (Eventually.of_forall fun _ _ ↦ hM_sum) intervalIntegrable_const ?_
    · exact ((ev k).continuous.comp_continuousOn (hq_cont k) |>.mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun t ht ↦ ?_
      have hqt := hq_bound k t (Set.uIoc_subset_uIcc ht)
      calc ‖q t k (fun _ ↦ y)‖ ≤ ‖q t k‖ * ∏ _ : Fin k, ‖y‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖q t k‖ * ‖y‖ ^ k := by simp
        _ ≤ M k * (r₁ : ℝ) ^ k :=
            mul_le_mul hqt (pow_le_pow_left₀ (norm_nonneg _) hy_norm.le _) (by positivity)
              ((norm_nonneg _).trans hqt)
    · refine Eventually.of_forall fun t ht ↦ ?_
      have ht_nn : (‖(t - c, (0 : ℝ))‖₊ : ℝ≥0∞) < r :=
        (ENNReal.coe_lt_coe.2 (hmem_ball t (Set.uIoc_subset_uIcc ht))).trans
          (lt_of_le_of_lt (le_add_right le_rfl) hr₁)
      have hy_mem : ((0 : ℝ), y) ∈ Metric.eball (0 : ℝ × ℝ) (r - ‖(t - c, (0 : ℝ))‖₊) := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        have hy_nn : ‖((0 : ℝ), y)‖₊ < r₁ := by
          change max ‖(0 : ℝ)‖₊ ‖y‖₊ < r₁; simpa [← NNReal.coe_lt_coe] using hy_norm
        have hadd : (‖(t - c, (0 : ℝ))‖₊ : ℝ≥0∞) + ‖((0 : ℝ), y)‖₊ < r :=
          lt_of_lt_of_le (ENNReal.add_lt_add (ENNReal.coe_lt_coe.2 (hmem_ball t
            (Set.uIoc_subset_uIcc ht))) (ENNReal.coe_lt_coe.2 hy_nn)) hr₁.le
        exact lt_tsub_iff_right.2 (by simpa [add_comm] using hadd)
      convert (by simpa only [add_assoc] using (hf.changeOrigin ht_nn).hasSum hy_mem) using 2 with k
      · simp [q, inrL]
      · simp
  exact hQ_pow.analyticAt

private lemma analyticAt_intervalIntegral_const_bounds {f : ℝ × ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (x₀ y₀ : ℝ) :
    AnalyticAt ℝ (fun y ↦ ∫ t in (0 : ℝ)..x₀, f (t, y)) y₀ := by
  classical
  have hf_cont : Continuous f := continuousOn_univ.1 hf.continuousOn
  have hc_ball : ∀ c ∈ uIcc (0 : ℝ) x₀, ∃ δ > (0 : ℝ), ∀ a b,
      a ∈ Metric.ball c δ → b ∈ Metric.ball c δ →
      AnalyticAt ℝ (fun y ↦ ∫ t in a..b, f (t, y)) y₀ := by
    intro c _
    obtain ⟨p, r, hp⟩ := hf (c, y₀) (mem_univ _)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
    let r₁ : ℝ≥0 := r₂ / 3
    have hr₁_pos : 0 < r₁ := div_pos (ENNReal.coe_pos.1 hr₂_pos) (by norm_num)
    have hr₁_sum : (r₁ : ℝ≥0∞) + r₁ < r := by
      have h2 : r₁ + r₁ < r₂ := by
        rw [← NNReal.coe_lt_coe]; push_cast [r₁]
        linarith [show (0 : ℝ) < r₂ from ENNReal.coe_pos.1 hr₂_pos]
      exact (show (r₁ : ℝ≥0∞) + r₁ = ((r₁ + r₁ : ℝ≥0) : ℝ≥0∞) by simp).symm ▸
        (ENNReal.coe_lt_coe.2 h2).trans hr₂
    exact ⟨r₁, hr₁_pos, fun a b ha hb ↦
      analyticAt_intervalIntegral_of_hasFPowerSeriesOnBall hp hr₁_pos hr₁_sum ha hb⟩
  choose δ hδ_pos hδ_an using hc_ball
  let U : ℝ → Set ℝ := fun c ↦ if hc : c ∈ uIcc (0 : ℝ) x₀ then Metric.ball c (δ c hc) else ∅
  have hU_open : ∀ c, IsOpen (U c) := fun c ↦ by
    dsimp only [U]; split_ifs <;> [exact Metric.isOpen_ball; exact isOpen_empty]
  have hU_cov : uIcc (0 : ℝ) x₀ ⊆ ⋃ c, U c := fun c hc ↦
    mem_iUnion.2 ⟨c, by simp only [U, hc, ↓reduceDIte, Metric.mem_ball_self (hδ_pos c hc)]⟩
  obtain ⟨ε, hε_pos, hε⟩ := lebesgue_number_lemma_of_metric isCompact_uIcc hU_open hU_cov
  obtain ⟨N, hN⟩ := exists_nat_gt (|x₀| / ε)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  let pt : ℕ → ℝ := fun k ↦ (k : ℝ) / M * x₀
  have hstep : |x₀| / M < ε := by
    have h1 : |x₀| / ε < M := hN.trans (by norm_cast; omega)
    rw [div_lt_iff₀ hε_pos] at h1
    exact (div_lt_iff₀ hM_pos).2 (by simpa [mul_comm] using h1)
  have hsub (k : ℕ) (hk : k < M) :
      AnalyticAt ℝ (fun y ↦ ∫ t in pt k..pt (k + 1), f (t, y)) y₀ := by
    have hpt_mem : pt k ∈ uIcc (0 : ℝ) x₀ := by
      have hk0 : 0 ≤ (k : ℝ) / M := by positivity
      have hk1 : (k : ℝ) / M ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk.le) hM_pos.le
      rcases le_total 0 x₀ with hx | hx
      · rw [uIcc_of_le hx]; exact ⟨mul_nonneg hk0 hx, mul_le_of_le_one_left hx hk1⟩
      · rw [uIcc_of_ge hx]; exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨c, hcU⟩ := hε (pt k) hpt_mem
    have hc_mem : c ∈ uIcc (0 : ℝ) x₀ := by
      by_contra hnc; simp only [U, hnc, ↓reduceDIte] at hcU
      exact (hcU (Metric.mem_ball_self hε_pos)).elim
    have hball_sub : Metric.ball (pt k) ε ⊆ Metric.ball c (δ c hc_mem) := by
      simpa only [U, hc_mem, ↓reduceDIte] using hcU
    have hpt1 : pt (k + 1) ∈ Metric.ball (pt k) ε := by
      rw [Metric.mem_ball, Real.dist_eq,
        show pt (k + 1) - pt k = x₀ / M from by dsimp only [pt]; push_cast; ring,
        abs_div, Nat.abs_cast]
      exact hstep
    exact hδ_an c hc_mem (pt k) (pt (k + 1)) (hball_sub (Metric.mem_ball_self hε_pos))
      (hball_sub hpt1)
  have heq : (fun y ↦ ∫ t in (0 : ℝ)..x₀, f (t, y)) =
      fun y ↦ ∑ k ∈ Finset.range M, ∫ t in pt k..pt (k + 1), f (t, y) := by
    funext y
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun t ↦ f (t, y)) (a := pt) (n := M) fun k _ ↦
      (hf_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [show pt 0 = 0 by simp [pt], show pt M = x₀ by simp [pt, hM_pos.ne'] ] at hsum
    exact hsum.symm
  rw [heq]
  exact Finset.analyticAt_fun_sum (Finset.range M) fun k hk ↦ hsub k (Finset.mem_range.1 hk)

/-- Analyticity of parametric interval integrals with upper bound in the first coordinate. -/
theorem contDiff_omega_intervalIntegral_left {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) := by
  have hf_an : AnalyticOnNhd ℝ f univ := contDiff_omega_iff_analyticOnNhd.1 hf
  have hf_cont : Continuous f := hf.continuous
  refine contDiff_omega_iff_analyticOnNhd.2 fun ⟨x₀, y₀⟩ _ ↦ ?_
  have hsplit : (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) =
      fun p : ℝ × ℝ ↦ (∫ t in (0 : ℝ)..x₀, f (t, p.2)) +
        (p.1 - x₀) * ∫ u in (0 : ℝ)..1, f (x₀ + u * (p.1 - x₀), p.2) := by
    funext ⟨x, y⟩
    have hi1 : IntervalIntegrable (fun t ↦ f (t, y)) volume 0 x₀ :=
      (hf_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t ↦ f (t, y)) volume x₀ x :=
      (hf_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    congr 1
    simpa [smul_eq_mul, mul_comm (x - x₀)] using
      (intervalIntegral.smul_integral_comp_add_mul (fun t ↦ f (t, y)) (x - x₀) x₀
        (a := 0) (b := 1)).symm
  rw [hsplit]
  have hp1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..x₀, f (t, p.2)) (x₀, y₀) :=
    AnalyticAt.comp (g := fun y ↦ ∫ t in (0 : ℝ)..x₀, f (t, y)) (f := Prod.snd)
      (analyticAt_intervalIntegral_const_bounds hf_an x₀ y₀) analyticAt_snd
  let L : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun u ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (u, 0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (0, 1)
  have hL_cont : Continuous L :=
    (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (ℝ × ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous).comp
        (continuous_id.prodMk continuous_const)).add continuous_const
  have hL_norm : ∀ᵐ u, u ∈ Ι (0 : ℝ) 1 → ‖L u‖ ≤ 1 := by
    refine Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hu
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [show L u v = (u * v.1, v.2) by simp [L, mul_comm], one_mul]
    change max ‖u * v.1‖ ‖v.2‖ ≤ max ‖v.1‖ ‖v.2‖
    refine max_le_max ?_ le_rfl
    rw [norm_mul, Real.norm_of_nonneg hu.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2
  have hp2 : AnalyticAt ℝ
      (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, f (x₀ + u * (p.1 - x₀), p.2)) (x₀, y₀) := by
    refine ((hf_an (x₀, y₀) (mem_univ _)).intervalIntegral_comp
      hL_cont.aestronglyMeasurable hL_norm).congr
        (Eventually.of_forall fun ⟨x, y⟩ ↦ intervalIntegral.integral_congr fun u _ ↦ ?_)
    rw [show (x₀, y₀) + L u ((x, y) - (x₀, y₀)) = (x₀ + u * (x - x₀), y) by
      ext <;> (simp [L, mul_comm])]
  exact hp1.add ((analyticAt_fst.sub analyticAt_const).mul hp2)

/-- Analyticity of parametric interval integrals with upper bound in the second coordinate. -/
theorem contDiff_omega_intervalIntegral_right {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, f (p.1, t)) :=
  (contDiff_omega_intervalIntegral_left
    (hf.comp (contDiff_snd.prodMk contDiff_fst))).comp (contDiff_snd.prodMk contDiff_fst)

/-- Fundamental theorem of calculus in `x` for `∫_0^x f(t, y) dt`. -/
theorem fderiv_intervalIntegral_left_one_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x y : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) (x, y) (1, 0) = f (x, y) := by
  have hg : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) (x, y) :=
    (contDiff_omega_intervalIntegral_left hf).differentiable (by simp) _
  have hc : Continuous (fun t ↦ f (t, y)) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 : HasDerivAt (fun x' ↦ ∫ t in (0 : ℝ)..x', f (t, y))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) (x, y) (1, 0)) x := by
    simpa only [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  exact h2.unique h1

/-- Differentiation under the integral sign in `y` for `∫_0^x f(t, y) dt`. -/
theorem fderiv_intervalIntegral_left_zero_one {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x y : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) (x, y) (0, 1) =
      ∫ t in (0 : ℝ)..x, fderiv ℝ f (t, y) (0, 1) := by
  have hg : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) (x, y) :=
    (contDiff_omega_intervalIntegral_left hf).differentiable (by simp) _
  have hunc : ContDiffOn ℝ 1 (Function.uncurry fun y' t ↦ f (t, y')) (univ ×ˢ uIcc (0 : ℝ) x) :=
    ((hf.of_le (by simp)).comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
  have hparam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) Filter.univ_mem
    hunc (x₀ := y)
  have hparam_deriv : HasDerivAt (fun y' ↦ ∫ t in (0 : ℝ)..x, f (t, y'))
      (∫ t in (0 : ℝ)..x, fderiv ℝ f (t, y) (0, 1)) y := by
    refine hparam.hasDerivAt.congr_deriv ?_
    have hint : IntervalIntegrable (fun t ↦ fderiv ℝ (fun y' ↦ f (t, y')) y) volume 0 x := by
      have h' : (fun t ↦ fderiv ℝ (fun y' ↦ f (t, y')) y) =
          fun t ↦ (fderiv ℝ f (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
        funext fun t ↦ ((hf.differentiable (by simp) (t, y)).hasFDerivAt.comp y
          ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))).fderiv
      rw [h']
      have hc : Continuous (fun t ↦ fderiv ℝ f (t, y)) :=
        (hf.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
      exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ ℝ)
        |>.continuous.comp hc).intervalIntegrable _ _
    have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ t in (0 : ℝ)..x, fderiv ℝ (fun y' ↦ f (t, y')) y) = _
    rw [← happ]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact ((hf.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y))).deriv
  have h2 : HasDerivAt (fun y' ↦ ∫ t in (0 : ℝ)..x, f (t, y'))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) (x, y) (0, 1)) y := by
    simpa only [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  exact h2.unique hparam_deriv

/-- Fundamental theorem of calculus in `y` for `∫_0^y f(x, t) dt`. -/
theorem fderiv_intervalIntegral_right_zero_one {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x y : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, f (p.1, t)) (x, y) (0, 1) = f (x, y) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ f (q.2, q.1)
  have hg : ContDiff ℝ ⊤ g := hf.comp (contDiff_snd.prodMk contDiff_fst)
  let sw := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hG : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..q.1, g (t, q.2)) (y, x) :=
    (contDiff_omega_intervalIntegral_left hg).differentiable (by simp) _
  rw [show (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, f (p.1, t)) =
      (fun q : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..q.1, g (t, q.2)) ∘ sw from rfl,
    (hG.hasFDerivAt.comp (x, y) sw.hasFDerivAt).fderiv]
  simpa [sw, g] using fderiv_intervalIntegral_left_one_zero hg y x

/-- Differentiation under the integral sign in `x` for `∫_0^y f(x, t) dt`. -/
theorem fderiv_intervalIntegral_right_one_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x y : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, f (p.1, t)) (x, y) (1, 0) =
      ∫ t in (0 : ℝ)..y, fderiv ℝ f (x, t) (1, 0) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ f (q.2, q.1)
  have hg : ContDiff ℝ ⊤ g := hf.comp (contDiff_snd.prodMk contDiff_fst)
  let sw := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hG : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..q.1, g (t, q.2)) (y, x) :=
    (contDiff_omega_intervalIntegral_left hg).differentiable (by simp) _
  rw [show (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, f (p.1, t)) =
      (fun q : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..q.1, g (t, q.2)) ∘ sw from rfl,
    (hG.hasFDerivAt.comp (x, y) sw.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [show sw (1, 0) = ((0 : ℝ), (1 : ℝ)) from rfl, fderiv_intervalIntegral_left_zero_one hg y x]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show g = f ∘ sw from rfl,
    ((hf.differentiable (by simp) (x, t)).hasFDerivAt.comp (t, x) sw.hasFDerivAt).fderiv]
  rfl

/-- Fundamental theorem of calculus for `∂_x g` along `[a, b] × {y}`. -/
theorem integral_fderiv_left {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (a b y : ℝ) :
    ∫ t in a..b, fderiv ℝ g (t, y) (1, 0) = g (b, y) - g (a, y) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hg.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)))
    ((((hg.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).intervalIntegrable _ _)

/-- Fundamental theorem of calculus for `∂_y g` along `{x} × [a, b]`. -/
theorem integral_fderiv_right {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (x a b : ℝ) :
    ∫ t in a..b, fderiv ℝ g (x, t) (0, 1) = g (x, b) - g (x, a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hg.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t)))
    ((((hg.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const).intervalIntegrable _ _)

/-- Fubini's theorem for continuous integrands on `[a, b] × [c, d]`. -/
theorem continuous_intervalIntegral_swap {g : ℝ × ℝ → ℝ} (hg : Continuous g) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, g (x, y) = ∫ y in c..d, ∫ x in a..b, g (x, y) :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun x y ↦ g (x, y))
    ((hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

/-- Partial derivatives of the affine-bilinear polynomial `a x + b y + c x y + d₀`. -/
theorem fderiv_affine2_eval (a b c d₀ x y : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ a * q.1 + b * q.2 + c * (q.1 * q.2) + d₀) (x, y) (1, 0) =
      a + c * y ∧
    fderiv ℝ (fun q : ℝ × ℝ ↦ a * q.1 + b * q.2 + c * (q.1 * q.2) + d₀) (x, y) (0, 1) =
      b + c * x := by
  let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) fstCLM (x, y) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) sndCLM (x, y) := hasFDerivAt_snd
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ a * q.1 + b * q.2 + c * (q.1 * q.2) + d₀)
      ((a + c * y) • fstCLM + (b + c * x) • sndCLM) (x, y) := by
    have h := (((hfst.const_mul a).add (hsnd.const_mul b)).add
      ((hfst.mul hsnd).const_mul c)).add (hasFDerivAt_const d₀ (x, y))
    convert h using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [fstCLM, sndCLM]; ring
  simp [hd.fderiv, fstCLM, sndCLM]

end AnalyticIntegrals

/-! ### 1. Smooth forms and planar vector fields on `[0, 1]²` -/

section FormsAndFields

/-- Real-analytic (hence smooth) differential `k`-form on `ℝ × ℝ`, used on `[0, 1]²`. -/
abbrev SquareForm (k : ℕ) : Type :=
  {η : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin k]→L[ℝ] ℝ // ContDiff ℝ ⊤ η}

/-- Smooth `0`-form on `ℝ × ℝ`. -/
abbrev SquareForm0 : Type := SquareForm 0

/-- Smooth `1`-form on `ℝ × ℝ`. -/
abbrev SquareForm1 : Type := SquareForm 1

/-- Smooth `2`-form on `ℝ × ℝ`. -/
abbrev SquareForm2 : Type := SquareForm 2

/-- Graded triple of smooth forms on the square `(0-, 1-, 2-forms)`. -/
abbrev SquareForms : Type := SquareForm0 × SquareForm1 × SquareForm2

instance instAddCommGroupSquareForm (k : ℕ) : AddCommGroup (SquareForm k) where
  add a b := ⟨a.1 + b.1, a.2.add b.2⟩
  zero := ⟨0, contDiff_const⟩
  neg a := ⟨-a.1, a.2.neg⟩
  sub a b := ⟨a.1 - b.1, a.2.sub b.2⟩
  nsmul n a := ⟨n • a.1, by
    rw [show n • a.1 = fun p ↦ (n : ℝ) • a.1 p from
      funext fun p ↦ (Nat.cast_smul_eq_nsmul ℝ n (a.1 p)).symm]
    exact a.2.const_smul (n : ℝ)⟩
  zsmul n a := ⟨n • a.1, by
    rw [show n • a.1 = fun p ↦ (n : ℝ) • a.1 p from
      funext fun p ↦ (Int.cast_smul_eq_zsmul ℝ n (a.1 p)).symm]
    exact a.2.const_smul (n : ℝ)⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero a := Subtype.ext (zero_smul ℕ a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_smul ℤ a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  add_comm _ _ := Subtype.ext (add_comm _ _)

instance instModuleSquareForm (k : ℕ) : Module ℝ (SquareForm k) where
  smul c a := ⟨c • a.1, a.2.const_smul c⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul a := Subtype.ext (zero_smul ℝ a.1)

@[simp] theorem squareForm_val_zero (k : ℕ) : (0 : SquareForm k).1 = 0 := rfl
@[simp] theorem squareForm_val_add {k : ℕ} (a b : SquareForm k) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem squareForm_val_neg {k : ℕ} (a : SquareForm k) : (-a).1 = -a.1 := rfl
@[simp] theorem squareForm_val_sub {k : ℕ} (a b : SquareForm k) : (a - b).1 = a.1 - b.1 := rfl
@[simp] theorem squareForm_val_smul {k : ℕ} (c : ℝ) (a : SquareForm k) :
    (c • a).1 = c • a.1 := rfl

/-- Underlying scalar function `p ↦ g p ![]` of a `0`-form. -/
def form0Val (g : SquareForm0) (p : ℝ × ℝ) : ℝ := g.1 p ![]

@[simp] theorem form0Val_zero (p : ℝ × ℝ) : form0Val 0 p = 0 := by simp [form0Val]
@[simp] theorem form0Val_add (a b : SquareForm0) (p : ℝ × ℝ) :
    form0Val (a + b) p = form0Val a p + form0Val b p := by simp [form0Val]
@[simp] theorem form0Val_neg (a : SquareForm0) (p : ℝ × ℝ) :
    form0Val (-a) p = -form0Val a p := by simp [form0Val]
@[simp] theorem form0Val_sub (a b : SquareForm0) (p : ℝ × ℝ) :
    form0Val (a - b) p = form0Val a p - form0Val b p := by simp [form0Val]
@[simp] theorem form0Val_smul (c : ℝ) (a : SquareForm0) (p : ℝ × ℝ) :
    form0Val (c • a) p = c * form0Val a p := by simp [form0Val, smul_eq_mul]

@[simp] theorem form0Val_sum {ι : Type*} (s : Finset ι) (g : ι → SquareForm0) (p : ℝ × ℝ) :
    form0Val (∑ i ∈ s, g i) p = ∑ i ∈ s, form0Val (g i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Smoothness of `form0Val g`. -/
theorem contDiff_form0Val (g : SquareForm0) : ContDiff ℝ ⊤ (form0Val g) :=
  (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (![] : Fin 0 → ℝ × ℝ)).contDiff.comp g.2

/-- Construct a `SquareForm0` from a smooth scalar function. -/
def mkForm0 (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) : SquareForm0 :=
  ⟨fun p ↦ constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) (g p),
    (constOfIsEmptyLIE ℝ (ℝ × ℝ) ℝ (Fin 0)).contDiff.comp hg⟩

@[simp] theorem form0Val_mkForm0 (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (p : ℝ × ℝ) :
    form0Val (mkForm0 g hg) p = g p := by simp [form0Val, mkForm0]

@[ext]
theorem squareForm0_ext {a b : SquareForm0} (h : ∀ p, form0Val a p = form0Val b p) : a = b := by
  refine Subtype.ext (funext fun p ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [Subsingleton.elim v (![] : Fin 0 → ℝ × ℝ)]
  exact h p

/-- Coordinate `1`-form `dx`. -/
def dxForm : SquareForm1 := ⟨Prod.realPlaneDx, Prod.contDiff_realPlaneDx⟩

/-- Coordinate `1`-form `dy`. -/
def dyForm : SquareForm1 := ⟨Prod.realPlaneDy, Prod.contDiff_realPlaneDy⟩

/-- `x`-component `f(1, 0)` of a `1`-form. -/
def form1CoeffX (f : SquareForm1) (p : ℝ × ℝ) : ℝ := f.1 p (fun _ ↦ (1, 0))

/-- `y`-component `f(0, 1)` of a `1`-form. -/
def form1CoeffY (f : SquareForm1) (p : ℝ × ℝ) : ℝ := f.1 p (fun _ ↦ (0, 1))

theorem form1CoeffX_def (f : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffX f p = f.1 p (fun _ ↦ (1, 0)) := rfl

theorem form1CoeffY_def (f : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffY f p = f.1 p (fun _ ↦ (0, 1)) := rfl

@[simp] theorem form1CoeffX_zero (p : ℝ × ℝ) : form1CoeffX 0 p = 0 := by simp [form1CoeffX]
@[simp] theorem form1CoeffY_zero (p : ℝ × ℝ) : form1CoeffY 0 p = 0 := by simp [form1CoeffY]
@[simp] theorem form1CoeffX_add (a b : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffX (a + b) p = form1CoeffX a p + form1CoeffX b p := by simp [form1CoeffX]
@[simp] theorem form1CoeffY_add (a b : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffY (a + b) p = form1CoeffY a p + form1CoeffY b p := by simp [form1CoeffY]
@[simp] theorem form1CoeffX_neg (a : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffX (-a) p = -form1CoeffX a p := by simp [form1CoeffX]
@[simp] theorem form1CoeffY_neg (a : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffY (-a) p = -form1CoeffY a p := by simp [form1CoeffY]
@[simp] theorem form1CoeffX_sub (a b : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffX (a - b) p = form1CoeffX a p - form1CoeffX b p := by simp [form1CoeffX]
@[simp] theorem form1CoeffY_sub (a b : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffY (a - b) p = form1CoeffY a p - form1CoeffY b p := by simp [form1CoeffY]
@[simp] theorem form1CoeffX_smul (c : ℝ) (a : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffX (c • a) p = c * form1CoeffX a p := by simp [form1CoeffX, smul_eq_mul]
@[simp] theorem form1CoeffY_smul (c : ℝ) (a : SquareForm1) (p : ℝ × ℝ) :
    form1CoeffY (c • a) p = c * form1CoeffY a p := by simp [form1CoeffY, smul_eq_mul]
@[simp] theorem form1CoeffX_dxForm (p : ℝ × ℝ) : form1CoeffX dxForm p = 1 := by
  simp [form1CoeffX, dxForm]
@[simp] theorem form1CoeffY_dxForm (p : ℝ × ℝ) : form1CoeffY dxForm p = 0 := by
  simp [form1CoeffY, dxForm]
@[simp] theorem form1CoeffX_dyForm (p : ℝ × ℝ) : form1CoeffX dyForm p = 0 := by
  simp [form1CoeffX, dyForm]
@[simp] theorem form1CoeffY_dyForm (p : ℝ × ℝ) : form1CoeffY dyForm p = 1 := by
  simp [form1CoeffY, dyForm]

@[simp] theorem form1CoeffX_sum {ι : Type*} (s : Finset ι) (f : ι → SquareForm1) (p : ℝ × ℝ) :
    form1CoeffX (∑ i ∈ s, f i) p = ∑ i ∈ s, form1CoeffX (f i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem form1CoeffY_sum {ι : Type*} (s : Finset ι) (f : ι → SquareForm1) (p : ℝ × ℝ) :
    form1CoeffY (∑ i ∈ s, f i) p = ∑ i ∈ s, form1CoeffY (f i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem contDiff_form1CoeffX (f : SquareForm1) : ContDiff ℝ ⊤ (form1CoeffX f) :=
  (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ : Fin 1 ↦ (1, 0))).contDiff.comp f.2

theorem contDiff_form1CoeffY (f : SquareForm1) : ContDiff ℝ ⊤ (form1CoeffY f) :=
  (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ : Fin 1 ↦ (0, 1))).contDiff.comp f.2

/-- Construct a `SquareForm1` as `fx dx + fy dy`. -/
def mkForm1 (fx fy : ℝ × ℝ → ℝ) (hfx : ContDiff ℝ ⊤ fx) (hfy : ContDiff ℝ ⊤ fy) : SquareForm1 :=
  ⟨fun p ↦ fx p • Prod.realPlaneDx p + fy p • Prod.realPlaneDy p,
    (hfx.smul Prod.contDiff_realPlaneDx).add (hfy.smul Prod.contDiff_realPlaneDy)⟩

@[simp] theorem form1CoeffX_mkForm1 (fx fy : ℝ × ℝ → ℝ) (hfx : ContDiff ℝ ⊤ fx)
    (hfy : ContDiff ℝ ⊤ fy) (p : ℝ × ℝ) : form1CoeffX (mkForm1 fx fy hfx hfy) p = fx p := by
  simp [form1CoeffX, mkForm1]

@[simp] theorem form1CoeffY_mkForm1 (fx fy : ℝ × ℝ → ℝ) (hfx : ContDiff ℝ ⊤ fx)
    (hfy : ContDiff ℝ ⊤ fy) (p : ℝ × ℝ) : form1CoeffY (mkForm1 fx fy hfx hfy) p = fy p := by
  simp [form1CoeffY, mkForm1]

/-- Pointwise multiplication of a `SquareForm1` by a smooth scalar function. -/
def funSmul1 (c : ℝ × ℝ → ℝ) (hc : ContDiff ℝ ⊤ c) (f : SquareForm1) : SquareForm1 :=
  ⟨fun p ↦ c p • f.1 p, hc.smul f.2⟩

@[simp] theorem form1CoeffX_funSmul1 (c : ℝ × ℝ → ℝ) (hc : ContDiff ℝ ⊤ c) (f : SquareForm1)
    (p : ℝ × ℝ) : form1CoeffX (funSmul1 c hc f) p = c p * form1CoeffX f p := by
  simp [form1CoeffX, funSmul1, smul_eq_mul]

@[simp] theorem form1CoeffY_funSmul1 (c : ℝ × ℝ → ℝ) (hc : ContDiff ℝ ⊤ c) (f : SquareForm1)
    (p : ℝ × ℝ) : form1CoeffY (funSmul1 c hc f) p = c p * form1CoeffY f p := by
  simp [form1CoeffY, funSmul1, smul_eq_mul]

/-- Every `1`-form on `ℝ × ℝ` decomposes as `f_x dx + f_y dy`. -/
theorem form1_eq_decomp (f : SquareForm1) (p : ℝ × ℝ) :
    f.1 p = form1CoeffX f p • Prod.realPlaneDx p + form1CoeffY f p • Prod.realPlaneDy p := by
  ext v
  let L : (ℝ × ℝ) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (f.1 p)
  have hL (u : ℝ × ℝ) : L u = f.1 p (fun _ ↦ u) := by
    simp [L, ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply]
  have hv : v = fun _ : Fin 1 ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  have hdec : v 0 = (v 0).1 • (1, 0) + (v 0).2 • (0, 1) := by ext <;> simp
  calc f.1 p v = L (v 0) := by rw [hv, ← hL]
    _ = L ((v 0).1 • (1, 0) + (v 0).2 • (0, 1)) := by rw [← hdec]
    _ = (v 0).1 * form1CoeffX f p + (v 0).2 * form1CoeffY f p := by
        rw [L.map_add, L.map_smul, L.map_smul, hL, hL]; simp [form1CoeffX, form1CoeffY, smul_eq_mul]
    _ = (form1CoeffX f p • Prod.realPlaneDx p + form1CoeffY f p • Prod.realPlaneDy p) v := by
        simp [mul_comm]

theorem form1_apply_neg_one_zero (f : SquareForm1) (p : ℝ × ℝ) :
    f.1 p (fun _ ↦ (-1, 0)) = -form1CoeffX f p := by
  rw [form1_eq_decomp]; simp

theorem form1_apply_zero_neg_one (f : SquareForm1) (p : ℝ × ℝ) :
    f.1 p (fun _ ↦ (0, -1)) = -form1CoeffY f p := by
  rw [form1_eq_decomp]; simp

@[ext]
theorem squareForm1_ext {a b : SquareForm1}
    (hx : ∀ p, form1CoeffX a p = form1CoeffX b p)
    (hy : ∀ p, form1CoeffY a p = form1CoeffY b p) : a = b := by
  refine Subtype.ext (funext fun p ↦ ?_)
  rw [form1_eq_decomp a p, form1_eq_decomp b p, hx p, hy p]

/-- Area `2`-form `dx ∧ dy`. -/
def dxWedgeDy : SquareForm2 :=
  ⟨fun p ↦ ContinuousAlternatingMap.wedge (Prod.realPlaneDx p) (Prod.realPlaneDy p),
    Prod.contDiff_realPlaneDx.wedge Prod.contDiff_realPlaneDy⟩

/-- Coefficient `e((1,0), (0,1))` of a `2`-form. -/
def form2Coeff (e : SquareForm2) (p : ℝ × ℝ) : ℝ := e.1 p ![(1, 0), (0, 1)]

theorem form2Coeff_def (e : SquareForm2) (p : ℝ × ℝ) : form2Coeff e p = e.1 p ![(1, 0), (0, 1)] :=
  rfl

@[simp] theorem form2Coeff_zero (p : ℝ × ℝ) : form2Coeff 0 p = 0 := by simp [form2Coeff]
@[simp] theorem form2Coeff_add (a b : SquareForm2) (p : ℝ × ℝ) :
    form2Coeff (a + b) p = form2Coeff a p + form2Coeff b p := by simp [form2Coeff]
@[simp] theorem form2Coeff_neg (a : SquareForm2) (p : ℝ × ℝ) :
    form2Coeff (-a) p = -form2Coeff a p := by simp [form2Coeff]
@[simp] theorem form2Coeff_sub (a b : SquareForm2) (p : ℝ × ℝ) :
    form2Coeff (a - b) p = form2Coeff a p - form2Coeff b p := by simp [form2Coeff]
@[simp] theorem form2Coeff_smul (c : ℝ) (a : SquareForm2) (p : ℝ × ℝ) :
    form2Coeff (c • a) p = c * form2Coeff a p := by simp [form2Coeff, smul_eq_mul]
@[simp] theorem form2Coeff_dxWedgeDy (p : ℝ × ℝ) : form2Coeff dxWedgeDy p = 1 := by
  simp [form2Coeff, dxWedgeDy]

@[simp] theorem form2Coeff_sum {ι : Type*} (s : Finset ι) (e : ι → SquareForm2) (p : ℝ × ℝ) :
    form2Coeff (∑ i ∈ s, e i) p = ∑ i ∈ s, form2Coeff (e i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem contDiff_form2Coeff (e : SquareForm2) : ContDiff ℝ ⊤ (form2Coeff e) :=
  (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![(1, 0), (0, 1)]).contDiff.comp e.2

/-- Construct a `SquareForm2` from a smooth coefficient function `e dx ∧ dy`. -/
def mkForm2 (e : ℝ × ℝ → ℝ) (he : ContDiff ℝ ⊤ e) : SquareForm2 :=
  ⟨fun p ↦ e p • dxWedgeDy.1 p,
    (he.smul dxWedgeDy.2 : ContDiff ℝ ⊤ (fun p ↦ e p • dxWedgeDy.1 p))⟩

@[simp] theorem form2Coeff_mkForm2 (e : ℝ × ℝ → ℝ) (he : ContDiff ℝ ⊤ e) (p : ℝ × ℝ) :
    form2Coeff (mkForm2 e he) p = e p := by simp [form2Coeff, mkForm2, dxWedgeDy]

/-- Every `2`-form on `ℝ × ℝ` decomposes as `e dx ∧ dy`. -/
theorem form2_eq_decomp (e : SquareForm2) (p : ℝ × ℝ) :
    e.1 p = form2Coeff e p • dxWedgeDy.1 p := by
  ext v
  let A : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ := e.1 p
  let curryLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
    { toFun := fun u ↦ (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (A.curryLeft u)
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun w ↦ by
        simp [ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply]
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun w ↦ by
        simp [ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply] }
  have hcur (u w : ℝ × ℝ) : curryLin u w = A ![u, w] := by
    have hcons : Matrix.vecCons u (fun _ : Fin 1 ↦ w) = ![u, w] :=
      funext fun i ↦ by fin_cases i <;> rfl
    simp [curryLin, ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply, hcons]
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hv0 : v 0 = (v 0).1 • (1, 0) + (v 0).2 • (0, 1) := by ext <;> simp
  have hv1 : v 1 = (v 1).1 • (1, 0) + (v 1).2 • (0, 1) := by ext <;> simp
  have h00 : A ![(1, 0), (1, 0)] = 0 :=
    A.map_eq_zero_of_eq ![(1, 0), (1, 0)] (i := 0) (j := 1) rfl (by decide)
  have h11 : A ![(0, 1), (0, 1)] = 0 :=
    A.map_eq_zero_of_eq ![(0, 1), (0, 1)] (i := 0) (j := 1) rfl (by decide)
  have h10 : A ![(0, 1), (1, 0)] = -A ![(1, 0), (0, 1)] := by
    have hs := A.toAlternatingMap.map_swap (v := ![(1, 0), (0, 1)]) (i := 0) (j := 1) (by decide)
    have hsw : ![(1, 0), (0, 1)] ∘ Equiv.swap (0 : Fin 2) 1 = ![(0, 1), (1, 0)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    simpa [hsw] using hs
  have hA : A v = ((v 0).1 * (v 1).2 - (v 0).2 * (v 1).1) * A ![(1, 0), (0, 1)] := by
    conv_lhs => rw [hv, ← hcur (v 0) (v 1), hv0, hv1]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, hcur, h00, h11, h10,
      smul_eq_mul]
    ring
  have hdxdy : dxWedgeDy.1 p ![v 0, v 1] = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 := by
    simp [dxWedgeDy]; ring
  rw [show e.1 p v = A v from rfl, hA]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, form2Coeff]
  conv_rhs => rw [hv, hdxdy]
  ring

@[ext]
theorem squareForm2_ext {a b : SquareForm2}
    (h : ∀ p, form2Coeff a p = form2Coeff b p) : a = b := by
  refine Subtype.ext (funext fun p ↦ ?_)
  rw [form2_eq_decomp a p, form2_eq_decomp b p, h p]

/-- Exterior derivative `d : SquareForm0 →ₗ[ℝ] SquareForm1`. -/
def d0 : SquareForm0 →ₗ[ℝ] SquareForm1 where
  toFun g := ⟨extDeriv g.1, TauCeti.contDiff_extDeriv g.2 (by simp)⟩
  map_add' a b := Subtype.ext (funext fun p ↦
    extDeriv_add (a.2.differentiable (by simp) p) (b.2.differentiable (by simp) p))
  map_smul' c a := Subtype.ext (funext fun p ↦ extDeriv_smul c a.1)

/-- Exterior derivative `d : SquareForm1 →ₗ[ℝ] SquareForm2`. -/
def d1 : SquareForm1 →ₗ[ℝ] SquareForm2 where
  toFun f := ⟨extDeriv f.1, TauCeti.contDiff_extDeriv f.2 (by simp)⟩
  map_add' a b := Subtype.ext (funext fun p ↦
    extDeriv_add (a.2.differentiable (by simp) p) (b.2.differentiable (by simp) p))
  map_smul' c a := Subtype.ext (funext fun p ↦ extDeriv_smul c a.1)

/-- Total de Rham differential on `SquareForms`. -/
def squareD : Module.End ℝ SquareForms where
  toFun a := (0, d0 a.1, d1 a.2.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem d0_val (g : SquareForm0) : (d0 g).1 = extDeriv g.1 := rfl
@[simp] theorem d1_val (f : SquareForm1) : (d1 f).1 = extDeriv f.1 := rfl
@[simp] theorem squareD_apply (g : SquareForm0) (f : SquareForm1) (e : SquareForm2) :
    squareD (g, f, e) = (0, d0 g, d1 f) := rfl

theorem d1_comp_d0 : d1 ∘ₗ d0 = 0 := by
  ext g p
  have hd := congrFun (extDeriv_extDeriv g.2 (by simp)) p
  have hd' := congrArg (fun A : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![(1, 0), (0, 1)]) hd
  simpa [form2Coeff, d1, d0] using hd'

@[simp] theorem d1_d0 (g : SquareForm0) : d1 (d0 g) = 0 := LinearMap.congr_fun d1_comp_d0 g

@[simp] theorem squareD_comp_squareD : squareD ∘ₗ squareD = 0 :=
  LinearMap.ext fun ⟨g, _, _⟩ ↦ Prod.ext (by simp) (Prod.ext (by simp) (by simp [d1_d0]))

private lemma form1_d0_eval (g : SquareForm0) (p u : ℝ × ℝ) :
    (d0 g).1 p (fun _ ↦ u) = fderiv ℝ (form0Val g) p u := by
  have hg : DifferentiableAt ℝ g.1 p := g.2.differentiable (by simp) p
  have hu : ![u] = (fun _ : Fin 1 ↦ u) := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  have h1 := ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (![] : Fin 0 → ℝ × ℝ)).hasFDerivAt.comp
    p hg.hasFDerivAt).fderiv
  have hfd : fderiv ℝ (form0Val g) p u = fderiv ℝ g.1 p u ![] := by
    change fderiv ℝ (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (![] : Fin 0 → ℝ × ℝ) ∘ g.1) p u = _
    rw [h1]; simp
  rw [d0_val, ← hu, TauCeti.extDeriv_apply_fin_one p u, hfd]

theorem form1CoeffX_d0 (g : SquareForm0) (p : ℝ × ℝ) :
    form1CoeffX (d0 g) p = fderiv ℝ (form0Val g) p (1, 0) := form1_d0_eval g p (1, 0)

theorem form1CoeffY_d0 (g : SquareForm0) (p : ℝ × ℝ) :
    form1CoeffY (d0 g) p = fderiv ℝ (form0Val g) p (0, 1) := form1_d0_eval g p (0, 1)

theorem form2Coeff_d1 (f : SquareForm1) (p : ℝ × ℝ) :
    form2Coeff (d1 f) p =
      fderiv ℝ (form1CoeffY f) p (1, 0) - fderiv ℝ (form1CoeffX f) p (0, 1) :=
  TauCeti.extDeriv_apply_pair_of_differentiableAt (f.2.differentiable (by simp) p) (1, 0) (0, 1)

/-- Smooth planar vector fields on `ℝ × ℝ`, used on `[0, 1]²`. -/
abbrev SquareVectorField : Type := {v : ℝ × ℝ → ℝ × ℝ // ContDiff ℝ ⊤ v}

instance instAddCommGroupSquareVectorField : AddCommGroup SquareVectorField where
  add v w := ⟨v.1 + w.1, v.2.add w.2⟩
  zero := ⟨0, contDiff_const⟩
  neg v := ⟨-v.1, v.2.neg⟩
  sub v w := ⟨v.1 - w.1, v.2.sub w.2⟩
  nsmul n v := ⟨n • v.1, by
    rw [show n • v.1 = fun p ↦ (n : ℝ) • v.1 p from
      funext fun p ↦ (Nat.cast_smul_eq_nsmul ℝ n (v.1 p)).symm]
    exact v.2.const_smul (n : ℝ)⟩
  zsmul n v := ⟨n • v.1, by
    rw [show n • v.1 = fun p ↦ (n : ℝ) • v.1 p from
      funext fun p ↦ (Int.cast_smul_eq_zsmul ℝ n (v.1 p)).symm]
    exact v.2.const_smul (n : ℝ)⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero a := Subtype.ext (zero_smul ℕ a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_smul ℤ a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  add_comm _ _ := Subtype.ext (add_comm _ _)

instance instModuleSquareVectorField : Module ℝ SquareVectorField where
  smul c v := ⟨c • v.1, v.2.const_smul c⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul a := Subtype.ext (zero_smul ℝ a.1)

@[simp] theorem squareVectorField_val_zero : (0 : SquareVectorField).1 = 0 := rfl
@[simp] theorem squareVectorField_val_add (a b : SquareVectorField) :
    (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem squareVectorField_val_neg (a : SquareVectorField) : (-a).1 = -a.1 := rfl
@[simp] theorem squareVectorField_val_sub (a b : SquareVectorField) :
    (a - b).1 = a.1 - b.1 := rfl
@[simp] theorem squareVectorField_val_smul (c : ℝ) (a : SquareVectorField) :
    (c • a).1 = c • a.1 := rfl

instance instLieRingSquareVectorField : LieRing SquareVectorField where
  bracket v w := ⟨VectorField.lieBracket ℝ v.1 w.1, v.2.lieBracket_vectorField w.2 (by simp)⟩
  add_lie v₁ v₂ w := Subtype.ext (funext fun x ↦
    VectorField.lieBracket_add_left (v₁.2.differentiable (by simp) x)
      (v₂.2.differentiable (by simp) x))
  lie_add v w₁ w₂ := Subtype.ext (funext fun x ↦
    VectorField.lieBracket_add_right (w₁.2.differentiable (by simp) x)
      (w₂.2.differentiable (by simp) x))
  lie_self _ := Subtype.ext VectorField.lieBracket_self
  leibniz_lie u v w := Subtype.ext (funext fun x ↦
    VectorField.leibniz_identity_lieBracket (by simp) u.2.contDiffAt v.2.contDiffAt
      w.2.contDiffAt)

instance instLieAlgebraSquareVectorField : LieAlgebra ℝ SquareVectorField where
  lie_smul _ _ w := Subtype.ext (funext fun x ↦
    VectorField.lieBracket_const_smul_right (w.2.differentiable (by simp) x))

@[simp] theorem squareVectorField_bracket_val (v w : SquareVectorField) :
    ⁅v, w⁆.1 = VectorField.lieBracket ℝ v.1 w.1 := rfl

/-- `x`-component of a planar vector field. -/
def vecX (v : SquareVectorField) (p : ℝ × ℝ) : ℝ := (v.1 p).1

/-- `y`-component of a planar vector field. -/
def vecY (v : SquareVectorField) (p : ℝ × ℝ) : ℝ := (v.1 p).2

theorem vecX_def (v : SquareVectorField) (p : ℝ × ℝ) : vecX v p = (v.1 p).1 := rfl
theorem vecY_def (v : SquareVectorField) (p : ℝ × ℝ) : vecY v p = (v.1 p).2 := rfl

@[simp] theorem vecX_zero (p : ℝ × ℝ) : vecX 0 p = 0 := rfl
@[simp] theorem vecY_zero (p : ℝ × ℝ) : vecY 0 p = 0 := rfl
@[simp] theorem vecX_add (a b : SquareVectorField) (p : ℝ × ℝ) :
    vecX (a + b) p = vecX a p + vecX b p := rfl
@[simp] theorem vecY_add (a b : SquareVectorField) (p : ℝ × ℝ) :
    vecY (a + b) p = vecY a p + vecY b p := rfl
@[simp] theorem vecX_neg (a : SquareVectorField) (p : ℝ × ℝ) : vecX (-a) p = -vecX a p := rfl
@[simp] theorem vecY_neg (a : SquareVectorField) (p : ℝ × ℝ) : vecY (-a) p = -vecY a p := rfl
@[simp] theorem vecX_sub (a b : SquareVectorField) (p : ℝ × ℝ) :
    vecX (a - b) p = vecX a p - vecX b p := rfl
@[simp] theorem vecY_sub (a b : SquareVectorField) (p : ℝ × ℝ) :
    vecY (a - b) p = vecY a p - vecY b p := rfl
@[simp] theorem vecX_smul (c : ℝ) (a : SquareVectorField) (p : ℝ × ℝ) :
    vecX (c • a) p = c * vecX a p := rfl
@[simp] theorem vecY_smul (c : ℝ) (a : SquareVectorField) (p : ℝ × ℝ) :
    vecY (c • a) p = c * vecY a p := rfl

@[ext]
theorem squareVectorField_ext {v w : SquareVectorField}
    (hx : ∀ p, vecX v p = vecX w p) (hy : ∀ p, vecY v p = vecY w p) : v = w :=
  Subtype.ext (funext fun p ↦ Prod.ext (hx p) (hy p))

theorem contDiff_vecX (v : SquareVectorField) : ContDiff ℝ ⊤ (vecX v) := contDiff_fst.comp v.2
theorem contDiff_vecY (v : SquareVectorField) : ContDiff ℝ ⊤ (vecY v) := contDiff_snd.comp v.2

private lemma vecX_bracket (v w : SquareVectorField) (p : ℝ × ℝ) :
    vecX ⁅v, w⁆ p = fderiv ℝ (vecX w) p (v.1 p) - fderiv ℝ (vecX v) p (w.1 p) := by
  have hx (f : SquareVectorField) (u : ℝ × ℝ) :
      (fderiv ℝ f.1 p u).1 = fderiv ℝ (vecX f) p u := by
    have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p
      (f.2.differentiable (by simp) p).hasFDerivAt).fderiv
    exact (congrFun (congrArg DFunLike.coe h) u).symm
  simp only [vecX, squareVectorField_bracket_val, VectorField.lieBracket_eq, Prod.fst_sub]
  rw [hx w, hx v]

private lemma vecY_bracket (v w : SquareVectorField) (p : ℝ × ℝ) :
    vecY ⁅v, w⁆ p = fderiv ℝ (vecY w) p (v.1 p) - fderiv ℝ (vecY v) p (w.1 p) := by
  have hy (f : SquareVectorField) (u : ℝ × ℝ) :
      (fderiv ℝ f.1 p u).2 = fderiv ℝ (vecY f) p u := by
    have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p
      (f.2.differentiable (by simp) p).hasFDerivAt).fderiv
    exact (congrFun (congrArg DFunLike.coe h) u).symm
  simp only [vecY, squareVectorField_bracket_val, VectorField.lieBracket_eq, Prod.snd_sub]
  rw [hy w, hy v]

/-- Divergence `∂_x ν^x + ∂_y ν^y` of a planar vector field. -/
def divVec (v : SquareVectorField) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (vecX v) p (1, 0) + fderiv ℝ (vecY v) p (0, 1)

theorem divVec_def (v : SquareVectorField) (p : ℝ × ℝ) :
    divVec v p = fderiv ℝ (vecX v) p (1, 0) + fderiv ℝ (vecY v) p (0, 1) := rfl

theorem contDiff_divVec (v : SquareVectorField) : ContDiff ℝ ⊤ (divVec v) :=
  ((contDiff_vecX v |>.fderiv_right (m := ⊤) le_rfl).clm_apply contDiff_const).add
    ((contDiff_vecY v |>.fderiv_right (m := ⊤) le_rfl).clm_apply contDiff_const)

/-- Interior product `ι_V : SquareForm1 →ₗ[ℝ] SquareForm0`. -/
def interior1 (V : SquareVectorField) : SquareForm1 →ₗ[ℝ] SquareForm0 where
  toFun f :=
    ⟨fun p ↦ constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) ((f.1 p).curryLeft (V.1 p) ![]), by
      have h1 := ((curryLeftLI (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)
        (n := 0)).toContinuousLinearMap.contDiff.comp f.2).clm_apply V.2
      have h2 := (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (![] : Fin 0 → ℝ × ℝ)).contDiff.comp h1
      exact (constOfIsEmptyLIE ℝ (ℝ × ℝ) ℝ (Fin 0)).toContinuousLinearMap.contDiff.comp h2⟩
  map_add' _ _ := by ext p; simp [form0Val]
  map_smul' _ _ := by ext p; simp [form0Val]

/-- Interior product `ι_V : SquareForm2 →ₗ[ℝ] SquareForm1`. -/
def interior2 (V : SquareVectorField) : SquareForm2 →ₗ[ℝ] SquareForm1 where
  toFun e :=
    ⟨fun p ↦ (e.1 p).curryLeft (V.1 p),
      ((curryLeftLI (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (n := 1)).toContinuousLinearMap.contDiff.comp
        e.2).clm_apply V.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ ContinuousAlternatingMap.ext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ ContinuousAlternatingMap.ext fun _ ↦ by simp)

@[simp]
theorem form0Val_interior1 (V : SquareVectorField) (f : SquareForm1) (p : ℝ × ℝ) :
    form0Val (interior1 V f) p = vecX V p * form1CoeffX f p + vecY V p * form1CoeffY f p := by
  have hv : ![V.1 p] = (fun _ : Fin 1 ↦ V.1 p) :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  have hf := congrArg (fun A : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ ↦ A (fun _ ↦ V.1 p))
    (form1_eq_decomp f p)
  simpa [form0Val, interior1, vecX, vecY, form1CoeffX, form1CoeffY, smul_eq_mul, mul_comm, hv]
    using hf

@[simp]
theorem form1CoeffX_interior2 (V : SquareVectorField) (e : SquareForm2) (p : ℝ × ℝ) :
    form1CoeffX (interior2 V e) p = -vecY V p * form2Coeff e p := by
  have hcons : Matrix.vecCons (V.1 p) (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ))) = ![V.1 p, (1, 0)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have he := congrArg (fun A : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![V.1 p, (1, 0)])
    (form2_eq_decomp e p)
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, dxWedgeDy, wedge_apply_one_one,
    Prod.realPlaneDx_apply, Prod.realPlaneDy_apply, Matrix.cons_val_zero] at he
  rw [show form2Coeff e p * ((V.1 p).1 * 0 - 1 * (V.1 p).2) = -vecY V p * form2Coeff e p from by
    dsimp only [vecY]; ring] at he
  simpa [form1CoeffX, interior2, curryLeft_apply_apply, hcons] using he

@[simp]
theorem form1CoeffY_interior2 (V : SquareVectorField) (e : SquareForm2) (p : ℝ × ℝ) :
    form1CoeffY (interior2 V e) p = vecX V p * form2Coeff e p := by
  have hcons : Matrix.vecCons (V.1 p) (fun _ : Fin 1 ↦ ((0 : ℝ), (1 : ℝ))) = ![V.1 p, (0, 1)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have he := congrArg (fun A : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![V.1 p, (0, 1)])
    (form2_eq_decomp e p)
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, dxWedgeDy, wedge_apply_one_one,
    Prod.realPlaneDx_apply, Prod.realPlaneDy_apply, Matrix.cons_val_zero] at he
  rw [show form2Coeff e p * ((V.1 p).1 * 1 - 0 * (V.1 p).2) = vecX V p * form2Coeff e p from by
    dsimp only [vecX]; ring] at he
  simpa [form1CoeffY, interior2, curryLeft_apply_apply, hcons] using he

/-- Lie derivative `L_V` on `0`-forms via `TauCeti.lieDerivForm`. -/
def lieDeriv0 (V : SquareVectorField) : Module.End ℝ SquareForm0 where
  toFun g := ⟨TauCeti.lieDerivForm V.1 g.1,
    ExteriorCalculus.contDiff_lieDerivForm g.2 V.2 (by simp) (by simp)⟩
  map_add' a b := Subtype.ext (funext fun p ↦
    TauCeti.lieDerivForm_add (a.2.differentiable (by simp) p) (b.2.differentiable (by simp) p))
  map_smul' c a := Subtype.ext (TauCeti.lieDerivForm_smul c a.1)

/-- Lie derivative `L_V` on `1`-forms via `TauCeti.lieDerivForm`. -/
def lieDeriv1 (V : SquareVectorField) : Module.End ℝ SquareForm1 where
  toFun f := ⟨TauCeti.lieDerivForm V.1 f.1,
    ExteriorCalculus.contDiff_lieDerivForm f.2 V.2 (by simp) (by simp)⟩
  map_add' a b := Subtype.ext (funext fun p ↦
    TauCeti.lieDerivForm_add (a.2.differentiable (by simp) p) (b.2.differentiable (by simp) p))
  map_smul' c a := Subtype.ext (TauCeti.lieDerivForm_smul c a.1)

/-- Lie derivative `L_V` on `2`-forms via `TauCeti.lieDerivForm`. -/
def lieDeriv2 (V : SquareVectorField) : Module.End ℝ SquareForm2 where
  toFun e := ⟨TauCeti.lieDerivForm V.1 e.1,
    ExteriorCalculus.contDiff_lieDerivForm e.2 V.2 (by simp) (by simp)⟩
  map_add' a b := Subtype.ext (funext fun p ↦
    TauCeti.lieDerivForm_add (a.2.differentiable (by simp) p) (b.2.differentiable (by simp) p))
  map_smul' c a := Subtype.ext (TauCeti.lieDerivForm_smul c a.1)

/-- Total Lie derivative `L_V` on `SquareForms`. -/
def lieDerivSquare (V : SquareVectorField) : Module.End ℝ SquareForms where
  toFun a := (lieDeriv0 V a.1, lieDeriv1 V a.2.1, lieDeriv2 V a.2.2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem lieDeriv0_val (V : SquareVectorField) (g : SquareForm0) :
    (lieDeriv0 V g).1 = TauCeti.lieDerivForm V.1 g.1 := rfl
@[simp] theorem lieDeriv1_val (V : SquareVectorField) (f : SquareForm1) :
    (lieDeriv1 V f).1 = TauCeti.lieDerivForm V.1 f.1 := rfl
@[simp] theorem lieDeriv2_val (V : SquareVectorField) (e : SquareForm2) :
    (lieDeriv2 V e).1 = TauCeti.lieDerivForm V.1 e.1 := rfl
@[simp] theorem lieDerivSquare_apply (V : SquareVectorField) (g : SquareForm0) (f : SquareForm1)
    (e : SquareForm2) :
    lieDerivSquare V (g, f, e) = (lieDeriv0 V g, lieDeriv1 V f, lieDeriv2 V e) := rfl

theorem lieDeriv0_eq_interior1_d0 (V : SquareVectorField) (g : SquareForm0) :
    lieDeriv0 V g = interior1 V (d0 g) := by
  ext p; simp [form0Val, interior1, d0, TauCeti.lieDerivForm_eq_curryLeft_extDeriv]

theorem form0Val_lieDeriv0 (V : SquareVectorField) (g : SquareForm0) (p : ℝ × ℝ) :
    form0Val (lieDeriv0 V g) p =
      vecX V p * fderiv ℝ (form0Val g) p (1, 0) +
        vecY V p * fderiv ℝ (form0Val g) p (0, 1) := by
  rw [lieDeriv0_eq_interior1_d0, form0Val_interior1, form1CoeffX_d0, form1CoeffY_d0]

theorem lieDeriv1_eq_cartan (V : SquareVectorField) (f : SquareForm1) :
    lieDeriv1 V f = interior2 V (d1 f) + d0 (interior1 V f) := by
  refine Subtype.ext (funext fun p ↦ ?_)
  have hc := TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add (f.2.differentiable (by simp) p)
    (V.2.differentiable (by simp) p)
  have hcur : (fun y : ℝ × ℝ ↦ (f.1 y).curryLeft (V.1 y)) =
      fun y ↦ constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) ((f.1 y).curryLeft (V.1 y) ![]) :=
    funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ by
      rw [Subsingleton.elim v (![] : Fin 0 → ℝ × ℝ)]; simp
  rw [hcur] at hc
  simpa [lieDeriv1, interior2, d1, d0, interior1] using hc

theorem lieDeriv2_eq_d1_interior2 (V : SquareVectorField) (e : SquareForm2) :
    lieDeriv2 V e = d1 (interior2 V e) := by
  refine Subtype.ext (funext fun p ↦ ?_)
  have htop : extDeriv e.1 p = 0 := by
    ext v
    refine (extDeriv e.1 p).toAlternatingMap.map_linearDependent v fun hli ↦ ?_
    have hcard := hli.fintype_card_le_finrank
    have hrank : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [hrank, Fintype.card_fin] at hcard; omega
  simpa [lieDeriv2, d1, interior2] using
    ExteriorCalculus.lieDerivForm_eq_extDeriv_curryLeft_of_extDeriv_eq_zero
      (e.2.differentiable (by simp) p) (V.2.differentiable (by simp) p) htop

theorem form2Coeff_lieDeriv2_dxWedgeDy (V : SquareVectorField) (p : ℝ × ℝ) :
    form2Coeff (lieDeriv2 V dxWedgeDy) p = divVec V p := by
  rw [lieDeriv2_eq_d1_interior2, form2Coeff_d1]
  have hx : form1CoeffX (interior2 V dxWedgeDy) = -(vecY V) :=
    funext fun q ↦ by simp
  have hy : form1CoeffY (interior2 V dxWedgeDy) = vecX V :=
    funext fun q ↦ by simp
  rw [hx, hy, fderiv_neg, _root_.neg_apply, sub_neg_eq_add, divVec]

theorem d0_lieDeriv0 (V : SquareVectorField) (g : SquareForm0) :
    d0 (lieDeriv0 V g) = lieDeriv1 V (d0 g) :=
  Subtype.ext (funext fun _ ↦
    ExteriorCalculus.extDeriv_lieDerivForm g.2.contDiffAt V.2.contDiffAt (by simp))

theorem d1_lieDeriv1 (V : SquareVectorField) (f : SquareForm1) :
    d1 (lieDeriv1 V f) = lieDeriv2 V (d1 f) :=
  Subtype.ext (funext fun _ ↦
    ExteriorCalculus.extDeriv_lieDerivForm f.2.contDiffAt V.2.contDiffAt (by simp))

theorem squareD_comm_lieDerivSquare (V : SquareVectorField) :
    squareD ∘ₗ lieDerivSquare V = lieDerivSquare V ∘ₗ squareD :=
  LinearMap.ext fun ⟨g, f, _⟩ ↦
    Prod.ext (by simp) (Prod.ext (by simp [d0_lieDeriv0]) (by simp [d1_lieDeriv1]))

theorem lieDeriv0_comm (V W : SquareVectorField) (g : SquareForm0) :
    lieDeriv0 V (lieDeriv0 W g) - lieDeriv0 W (lieDeriv0 V g) = lieDeriv0 ⁅V, W⁆ g :=
  Subtype.ext (funext fun _ ↦
    ExteriorCalculus.lieDerivForm_lieDerivForm_sub g.2.contDiffAt V.2.contDiffAt W.2.contDiffAt
      (by simp))

theorem lieDeriv1_comm (V W : SquareVectorField) (f : SquareForm1) :
    lieDeriv1 V (lieDeriv1 W f) - lieDeriv1 W (lieDeriv1 V f) = lieDeriv1 ⁅V, W⁆ f :=
  Subtype.ext (funext fun _ ↦
    ExteriorCalculus.lieDerivForm_lieDerivForm_sub f.2.contDiffAt V.2.contDiffAt W.2.contDiffAt
      (by simp))

theorem lieDeriv2_comm (V W : SquareVectorField) (e : SquareForm2) :
    lieDeriv2 V (lieDeriv2 W e) - lieDeriv2 W (lieDeriv2 V e) = lieDeriv2 ⁅V, W⁆ e :=
  Subtype.ext (funext fun _ ↦
    ExteriorCalculus.lieDerivForm_lieDerivForm_sub e.2.contDiffAt V.2.contDiffAt W.2.contDiffAt
      (by simp))

/-- Monomial vector field `x^n y^m ∂_x` on `ℝ × ℝ`. -/
def monomialVecX (n m : ℕ) : SquareVectorField :=
  ⟨fun p ↦ (p.1 ^ n * p.2 ^ m, 0),
    ((contDiff_fst.pow n).mul (contDiff_snd.pow m)).prodMk contDiff_const⟩

/-- Monomial vector field `x^n y^m ∂_y` on `ℝ × ℝ`. -/
def monomialVecY (n m : ℕ) : SquareVectorField :=
  ⟨fun p ↦ (0, p.1 ^ n * p.2 ^ m),
    contDiff_const.prodMk ((contDiff_fst.pow n).mul (contDiff_snd.pow m))⟩

@[simp] theorem vecX_monomialVecX (n m : ℕ) (p : ℝ × ℝ) :
    vecX (monomialVecX n m) p = p.1 ^ n * p.2 ^ m := rfl
@[simp] theorem vecY_monomialVecX (n m : ℕ) (p : ℝ × ℝ) : vecY (monomialVecX n m) p = 0 := rfl
@[simp] theorem vecX_monomialVecY (n m : ℕ) (p : ℝ × ℝ) : vecX (monomialVecY n m) p = 0 := rfl
@[simp] theorem vecY_monomialVecY (n m : ℕ) (p : ℝ × ℝ) :
    vecY (monomialVecY n m) p = p.1 ^ n * p.2 ^ m := rfl

private lemma vecX_monomialVecX_fun (n m : ℕ) :
    vecX (monomialVecX n m) = fun p : ℝ × ℝ ↦ p.1 ^ n * p.2 ^ m := rfl
private lemma vecY_monomialVecX_fun (n m : ℕ) :
    vecY (monomialVecX n m) = fun _ : ℝ × ℝ ↦ 0 := rfl
private lemma vecX_monomialVecY_fun (n m : ℕ) :
    vecX (monomialVecY n m) = fun _ : ℝ × ℝ ↦ 0 := rfl
private lemma vecY_monomialVecY_fun (n m : ℕ) :
    vecY (monomialVecY n m) = fun p : ℝ × ℝ ↦ p.1 ^ n * p.2 ^ m := rfl

private lemma fderiv_monomialScalar (n m : ℕ) (p u : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ q.1 ^ n * q.2 ^ m) p u =
      ((n : ℝ) * p.1 ^ (n - 1) * p.2 ^ m) * u.1 +
        (p.1 ^ n * ((m : ℝ) * p.2 ^ (m - 1))) * u.2 := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ n)
      (((n : ℝ) * p.1 ^ (n - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow n
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ m)
      (((m : ℝ) * p.2 ^ (m - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow m
  rw [show (fun q : ℝ × ℝ ↦ q.1 ^ n * q.2 ^ m) = (fun q ↦ q.1 ^ n) * fun q ↦ q.2 ^ m from rfl,
    (hx.mul hy).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private lemma real_mul_nat_sub_pow (n p : ℕ) (x : ℝ) :
    (p : ℝ) * x ^ n * x ^ (p - 1) - (n : ℝ) * x ^ p * x ^ (n - 1) =
      ((p : ℝ) - (n : ℝ)) * x ^ (n + p - 1) := by
  rcases n with _ | n <;> rcases p with _ | p
  · simp
  · simp
  · simp; ring
  · rw [show (n + 1) + (p + 1) - 1 = n + p + 1 from by omega, show n + 1 - 1 = n from rfl,
      show p + 1 - 1 = p from rfl]
    simp only [Nat.cast_add, Nat.cast_one, pow_add, pow_one]; ring

private lemma real_mul_nat_pow (m q : ℕ) (y : ℝ) :
    (m : ℝ) * y ^ q * y ^ (m - 1) = (m : ℝ) * y ^ (m + q - 1) := by
  rcases m with _ | m
  · simp
  · rw [show (m + 1) + q - 1 = m + q from by omega, show m + 1 - 1 = m from rfl, pow_add]; ring

theorem lie_monomialVecX_monomialVecX (n m p q : ℕ) :
    ⁅monomialVecX n m, monomialVecX p q⁆ =
      ((p : ℝ) - (n : ℝ)) • monomialVecX (n + p - 1) (m + q) := by
  ext ⟨x, y⟩
  · rw [vecX_bracket, vecX_monomialVecX_fun, vecX_monomialVecX_fun,
      fderiv_monomialScalar, fderiv_monomialScalar]
    simp only [vecX_smul, vecX_monomialVecX]
    dsimp only [monomialVecX]
    simp only [mul_zero, add_zero]
    rw [show ((p : ℝ) * x ^ (p - 1) * y ^ q) * (x ^ n * y ^ m) -
        ((n : ℝ) * x ^ (n - 1) * y ^ m) * (x ^ p * y ^ q) =
        ((p : ℝ) * x ^ n * x ^ (p - 1) - (n : ℝ) * x ^ p * x ^ (n - 1)) * (y ^ m * y ^ q) by ring,
      real_mul_nat_sub_pow, ← pow_add]
    ring
  · rw [vecY_bracket, vecY_monomialVecX_fun, vecY_monomialVecX_fun]; simp

theorem lie_monomialVecY_monomialVecY (n m p q : ℕ) :
    ⁅monomialVecY n m, monomialVecY p q⁆ =
      ((q : ℝ) - (m : ℝ)) • monomialVecY (n + p) (m + q - 1) := by
  ext ⟨x, y⟩
  · rw [vecX_bracket, vecX_monomialVecY_fun, vecX_monomialVecY_fun]; simp
  · rw [vecY_bracket, vecY_monomialVecY_fun, vecY_monomialVecY_fun,
      fderiv_monomialScalar, fderiv_monomialScalar]
    simp only [vecY_smul, vecY_monomialVecY]
    dsimp only [monomialVecY]
    simp only [mul_zero, zero_add]
    rw [show (x ^ p * ((q : ℝ) * y ^ (q - 1))) * (x ^ n * y ^ m) -
        (x ^ n * ((m : ℝ) * y ^ (m - 1))) * (x ^ p * y ^ q) =
        (x ^ n * x ^ p) * ((q : ℝ) * y ^ m * y ^ (q - 1) -
          (m : ℝ) * y ^ q * y ^ (m - 1)) by ring,
      real_mul_nat_sub_pow, ← pow_add]
    ring

theorem lie_monomialVecX_monomialVecY (n m p q : ℕ) :
    ⁅monomialVecX n m, monomialVecY p q⁆ =
      (p : ℝ) • monomialVecY (n + p - 1) (m + q) -
        (m : ℝ) • monomialVecX (n + p) (m + q - 1) := by
  ext ⟨x, y⟩
  · rw [vecX_bracket, vecX_monomialVecY_fun, vecX_monomialVecX_fun, fderiv_monomialScalar]
    simp only [vecX_sub, vecX_smul, vecX_monomialVecY, vecX_monomialVecX, fderiv_const_apply,
      zero_apply]
    dsimp only [monomialVecX, monomialVecY]
    simp only [mul_zero, zero_add, zero_sub]
    rw [show -(x ^ n * ((m : ℝ) * y ^ (m - 1)) * (x ^ p * y ^ q)) =
        -(x ^ (n + p) * ((m : ℝ) * y ^ q * y ^ (m - 1))) by rw [pow_add]; ring,
      real_mul_nat_pow]
    ring
  · rw [vecY_bracket, vecY_monomialVecY_fun, vecY_monomialVecX_fun, fderiv_monomialScalar]
    simp only [vecY_sub, vecY_smul, vecY_monomialVecY, vecY_monomialVecX, fderiv_const_apply,
      zero_apply]
    dsimp only [monomialVecX, monomialVecY]
    simp only [mul_zero, add_zero, sub_zero]
    rw [show (p : ℝ) * x ^ (p - 1) * y ^ q * (x ^ n * y ^ m) =
        ((p : ℝ) * x ^ n * x ^ (p - 1)) * (y ^ m * y ^ q) by ring,
      real_mul_nat_pow, ← pow_add, Nat.add_comm p n]
    ring

private lemma projSl3_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : ℝ) :
    ((-A 0 2) • monomialVecX 0 0 + (A 2 2 - A 0 0) • monomialVecX 1 0 +
      (-A 0 1) • monomialVecX 0 1 + A 2 0 • monomialVecX 2 0 + A 2 1 • monomialVecX 1 1 +
      (-A 1 2) • monomialVecY 0 0 + (-A 1 0) • monomialVecY 1 0 +
      (A 2 2 - A 1 1) • monomialVecY 0 1 + A 2 0 • monomialVecY 1 1 +
      A 2 1 • monomialVecY 0 2).1 (x, y) =
      (-A 0 2 + (A 2 2 - A 0 0) * x - A 0 1 * y + A 2 0 * x ^ 2 + A 2 1 * (x * y),
        -A 1 2 - A 1 0 * x + (A 2 2 - A 1 1) * y + A 2 0 * (x * y) + A 2 1 * y ^ 2) := by
  ext <;> simp [monomialVecX, monomialVecY] <;> ring

private lemma fderiv_projSl3 (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦
      (-A 0 2 + (A 2 2 - A 0 0) * p.1 - A 0 1 * p.2 + A 2 0 * p.1 ^ 2 + A 2 1 * (p.1 * p.2),
        -A 1 2 - A 1 0 * p.1 + (A 2 2 - A 1 1) * p.2 + A 2 0 * (p.1 * p.2) + A 2 1 * p.2 ^ 2))
      (ContinuousLinearMap.prod
        (((A 2 2 - A 0 0) + 2 * A 2 0 * x + A 2 1 * y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-A 0 1 + A 2 1 * x) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((-A 1 0 + A 2 0 * y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((A 2 2 - A 1 1) + A 2 0 * x + 2 * A 2 1 * y) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (x, y) := by
  let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) fstCLM (x, y) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) sndCLM (x, y) := hasFDerivAt_snd
  have hx : HasFDerivAt (fun p : ℝ × ℝ ↦ -A 0 2 + (A 2 2 - A 0 0) * p.1 - A 0 1 * p.2 +
      A 2 0 * p.1 ^ 2 + A 2 1 * (p.1 * p.2))
      (((A 2 2 - A 0 0) + 2 * A 2 0 * x + A 2 1 * y) • fstCLM +
        (-A 0 1 + A 2 1 * x) • sndCLM) (x, y) := by
    have h := ((((hasFDerivAt_const (-A 0 2) (x, y)).add
      (hfst.const_mul (A 2 2 - A 0 0))).sub (hsnd.const_mul (A 0 1))).add
      ((hfst.pow 2).const_mul (A 2 0))).add ((hfst.mul hsnd).const_mul (A 2 1))
    convert h using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [fstCLM, sndCLM]; ring
  have hy : HasFDerivAt (fun p : ℝ × ℝ ↦ -A 1 2 - A 1 0 * p.1 + (A 2 2 - A 1 1) * p.2 +
      A 2 0 * (p.1 * p.2) + A 2 1 * p.2 ^ 2)
      ((-A 1 0 + A 2 0 * y) • fstCLM +
        ((A 2 2 - A 1 1) + A 2 0 * x + 2 * A 2 1 * y) • sndCLM) (x, y) := by
    have h := ((((hasFDerivAt_const (-A 1 2) (x, y)).sub
      (hfst.const_mul (A 1 0))).add (hsnd.const_mul (A 2 2 - A 1 1))).add
      ((hfst.mul hsnd).const_mul (A 2 0))).add ((hsnd.pow 2).const_mul (A 2 1))
    convert h using 1
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [fstCLM, sndCLM]; ring
  exact hx.prodMk hy

/-- Projective Lie-algebra embedding `sl₃(ℝ) →ₗ⁅ℝ⁆ SquareVectorField` realized by quadratic
projective vector fields on `ℝ × ℝ`. -/
def projectiveSl3Hom : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ →ₗ⁅ℝ⁆ SquareVectorField where
  toFun A :=
    (-A.1 0 2) • monomialVecX 0 0 + (A.1 2 2 - A.1 0 0) • monomialVecX 1 0 +
      (-A.1 0 1) • monomialVecX 0 1 + A.1 2 0 • monomialVecX 2 0 + A.1 2 1 • monomialVecX 1 1 +
      (-A.1 1 2) • monomialVecY 0 0 + (-A.1 1 0) • monomialVecY 1 0 +
      (A.1 2 2 - A.1 1 1) • monomialVecY 0 1 + A.1 2 0 • monomialVecY 1 1 +
      A.1 2 1 • monomialVecY 0 2
  map_add' A B := by ext ⟨x, y⟩ <;> simp [vecX, vecY] <;> ring
  map_smul' c A := by ext ⟨x, y⟩ <;> simp [vecX, vecY] <;> ring
  map_lie' {A B} := by
    let valA := fun p : ℝ × ℝ ↦ ((-A.1 0 2) • monomialVecX 0 0 +
      (A.1 2 2 - A.1 0 0) • monomialVecX 1 0 + (-A.1 0 1) • monomialVecX 0 1 +
      A.1 2 0 • monomialVecX 2 0 + A.1 2 1 • monomialVecX 1 1 + (-A.1 1 2) • monomialVecY 0 0 +
      (-A.1 1 0) • monomialVecY 1 0 + (A.1 2 2 - A.1 1 1) • monomialVecY 0 1 +
      A.1 2 0 • monomialVecY 1 1 + A.1 2 1 • monomialVecY 0 2).1 p
    let valB := fun p : ℝ × ℝ ↦ ((-B.1 0 2) • monomialVecX 0 0 +
      (B.1 2 2 - B.1 0 0) • monomialVecX 1 0 + (-B.1 0 1) • monomialVecX 0 1 +
      B.1 2 0 • monomialVecX 2 0 + B.1 2 1 • monomialVecX 1 1 + (-B.1 1 2) • monomialVecY 0 0 +
      (-B.1 1 0) • monomialVecY 1 0 + (B.1 2 2 - B.1 1 1) • monomialVecY 0 1 +
      B.1 2 0 • monomialVecY 1 1 + B.1 2 1 • monomialVecY 0 2).1 p
    ext ⟨x, y⟩
    · have hA := (fderiv_projSl3 A.1 x y).fderiv
      have hB := (fderiv_projSl3 B.1 x y).fderiv
      have heqA : valA = _ := funext fun p ↦ projSl3_apply A.1 p.1 p.2
      have heqB : valB = _ := funext fun p ↦ projSl3_apply B.1 p.1 p.2
      change vecX _ (x, y) = (fderiv ℝ valB (x, y) (valA (x, y))).1 -
        (fderiv ℝ valA (x, y) (valB (x, y))).1
      rw [vecX, projSl3_apply, heqA, heqB, hA, hB]
      simp only [ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.isValue]
      ring
    · have hA := (fderiv_projSl3 A.1 x y).fderiv
      have hB := (fderiv_projSl3 B.1 x y).fderiv
      have heqA : valA = _ := funext fun p ↦ projSl3_apply A.1 p.1 p.2
      have heqB : valB = _ := funext fun p ↦ projSl3_apply B.1 p.1 p.2
      change vecY _ (x, y) = (fderiv ℝ valB (x, y) (valA (x, y))).2 -
        (fderiv ℝ valA (x, y) (valB (x, y))).2
      rw [vecY, projSl3_apply, heqA, heqB, hA, hB]
      simp only [ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.isValue]
      ring

/-- Injectivity of the projective `sl₃(ℝ)` embedding. -/
theorem projectiveSl3Hom_injective : Function.Injective projectiveSl3Hom := by
  intro A B hAB
  have htrA : A.1 0 0 + A.1 1 1 + A.1 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using LinearMap.mem_ker.1 A.2
  have htrB : B.1 0 0 + B.1 1 1 + B.1 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using LinearMap.mem_ker.1 B.2
  have hp (x y : ℝ) : (projectiveSl3Hom A).1 (x, y) = (projectiveSl3Hom B).1 (x, y) :=
    congrArg (fun v : SquareVectorField ↦ v.1 (x, y)) hAB
  have h00 := hp 0 0; have h10 := hp 1 0; have h01 := hp 0 1
  have hm10 := hp (-1) 0; have hm01 := hp 0 (-1)
  simp only [projectiveSl3Hom, LieHom.coe_mk, projSl3_apply, Prod.mk.injEq] at h00 h10 h01 hm10 hm01
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> linarith

/-- Explicit nontriviality and quadratic-field witness for `projectiveSl3Hom`. -/
theorem projectiveSl3_witness :
    let e02 := LieAlgebra.SpecialLinear.single (n := Fin 3) (R := ℝ) 0 2 (by decide) 1
    let e20 := LieAlgebra.SpecialLinear.single (n := Fin 3) (R := ℝ) 2 0 (by decide) 1
    let h02 := LieAlgebra.SpecialLinear.singleSubSingle (n := Fin 3) (R := ℝ) 0 2 1
    ⁅projectiveSl3Hom e02, projectiveSl3Hom e20⁆ = projectiveSl3Hom h02 ∧
      projectiveSl3Hom e20 = monomialVecX 2 0 + monomialVecY 1 1 ∧
      projectiveSl3Hom h02 ≠ 0 := by
  intro e02 e20 h02
  have hbr : ⁅e02, e20⁆ = h02 := by
    ext i j
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    fin_cases i <;> fin_cases j <;> simp [e02, e20, h02]
  refine ⟨by rw [← projectiveSl3Hom.map_lie, hbr], ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [projectiveSl3Hom, e20, monomialVecX, monomialVecY]
  · intro h0
    have hval := congrArg (fun v : SquareVectorField ↦ vecX v (1, 0)) h0
    simp [projectiveSl3Hom, vecX, h02, monomialVecX, monomialVecY] at hval
    norm_num at hval

end FormsAndFields

end Papers.arxiv_2406_17922.Square

end
