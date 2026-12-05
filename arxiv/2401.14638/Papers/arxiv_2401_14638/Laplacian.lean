module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2401_14638.Defs
public import Papers.arxiv_2401_14638.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Section 2 (Part 2): Weak Harnack, Diminish of Oscillation, and Interior Hölder Estimates

This module formalizes Lemmas 2.6–2.8 and Theorem 2.4 of Héctor A. Chang-Lara,
*A Visual Approach to the Regularity Theory for Fully Nonlinear Elliptic Equations*
(`arXiv:2401.14638v2`), building on `MeanValue.lean`, under standard Lean axioms:

- `weak_harnack_laplacian` (Lemma 2.6, `cor:wharnack`): weak Harnack inequality for nonnegative
  `C²` functions.
- `diminish_osc_laplacian` (Lemma 2.7, `lem:dim_osc`): one-step diminish of oscillation from `B_1`
  to `B_{1/3}`.
- `holder_modulus_laplacian` (Lemma 2.8, `cor:dim_osc`): Hölder modulus of continuity at the
  origin.
- `interior_holder_laplacian` (Theorem 2.4, `thm:int_hold_est`): interior weighted Hölder estimate
  on open domains `Ω`.
- `weak_harnack_laplacian_ennreal`, `diminish_osc_laplacian_ennreal`,
  `holder_modulus_laplacian_ennreal`, `interior_holder_laplacian_ennreal`: `ℝ≥0∞` extensions
  covering `p ∈ [1, ∞] ∩ (n / 2, ∞]`, including `p = ⊤`.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal Topology ContDiff Pointwise
open MeasureTheory Metric Set Filter Topology InnerProductSpace Laplacian TopologicalSpace

section Section2

variable {n : ℕ}

/-- **Lemma 2.6 (`cor:wharnack`, Weak Harnack Inequality for the Laplacian)**: for `p ≥ 1` with
`p > n / 2`, there exists `C ≥ 1` such that every nonnegative `C²` function `u` on `B_1` satisfies
`\fint_{B_{1/3}} u ≤ C (\inf_{B_{1/3}} u + ‖(Δ u)_+‖_{L^p(B_1)})`. -/
theorem weak_harnack_laplacian [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : (n : ℝ) / 2 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 1) →
      (∀ x ∈ ball 0 1, 0 ≤ u x) →
      ENNReal.ofReal (⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (sInf (u '' ball 0 (1 / 3 : ℝ))) +
            eLpNorm (fun x => max (Δ u x) 0) (ENNReal.ofReal p)
              (volume.restrict (ball 0 1))) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hγ : 0 < 2 - (n : ℝ) / p := by
    rw [sub_pos, div_lt_iff₀ hp0]
    linarith [(div_lt_iff₀ (two_pos : (0 : ℝ) < 2)).1 hpn]
  obtain ⟨C₀, hC₀1, hmv⟩ := mean_value_property_ball (n := n) hp1 hpn
  set C : ℝ := (2 : ℝ) ^ n * C₀
  have hC1 : 1 ≤ C := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨C, hC1, fun u hu hu_nn => ?_⟩
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => max (Δ u x) 0
  set G_enn : ℝ≥0∞ := eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1))
  by_cases hG_top : G_enn = ⊤
  · rw [hG_top, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']
    exact le_top
  have hu_int_13 : IntegrableOn u (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)) volume :=
    ((hu.continuousOn.mono
      (closedBall_subset_ball (by norm_num : (1 / 3 : ℝ) < 1))).integrableOn_compact
      (isCompact_closedBall 0 (1 / 3 : ℝ))).mono_set ball_subset_closedBall
  have hpt : ∀ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ),
      ⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume ≤ C * (u x₀ + G_enn.toReal) := by
    intro x₀ hx₀
    rw [mem_ball_zero_iff] at hx₀
    have hsub1 : ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ) ⊆ ball x₀ (2 / 3 : ℝ) := by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      rw [mem_ball, dist_eq_norm]
      calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le _ _
        _ < 1 / 3 + 1 / 3 := add_lt_add hx hx₀
        _ = 2 / 3 := by norm_num
    have hsub2_cl : closedBall x₀ (2 / 3 : ℝ) ⊆ ball 0 1 := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ < 2 / 3 + 1 / 3 := add_lt_add_of_le_of_lt hy hx₀
        _ = 1 := by norm_num
    have hsub2 : ball x₀ (2 / 3 : ℝ) ⊆ ball 0 1 := ball_subset_closedBall.trans hsub2_cl
    have hu_int_23 : IntegrableOn u (ball x₀ (2 / 3 : ℝ)) volume :=
      ((hu.continuousOn.mono hsub2_cl).integrableOn_compact
        (isCompact_closedBall x₀ (2 / 3 : ℝ))).mono_set ball_subset_closedBall
    have hg_lp_23 : MemLp g (ENNReal.ofReal p) (volume.restrict (ball x₀ (2 / 3 : ℝ))) := by
      have hg_cont : ContinuousOn g (closedBall x₀ (2 / 3 : ℝ)) :=
        ((hu.continuousOn_laplacian isOpen_ball).mono hsub2_cl).sup continuousOn_const
      obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (2 / 3 : ℝ)).exists_bound_of_continuousOn hg_cont
      have : IsFiniteMeasure (volume.restrict (ball x₀ (2 / 3 : ℝ))) :=
        ⟨by simp [measure_ball_lt_top]⟩
      refine MemLp.of_bound
        ((hg_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) M ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hM y (ball_subset_closedBall hy)
    have hint_le : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ), u x ∂volume ≤
        ∫ x in ball x₀ (2 / 3 : ℝ), u x ∂volume :=
      setIntegral_mono_set hu_int_23
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy => hu_nn y (hsub2 hy))
        (Eventually.of_forall hsub1)
    have hvol_ratio : volume.real (ball x₀ (2 / 3 : ℝ)) =
        (2 : ℝ) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)) := by
      rw [volume_real_ball_eq_pow_mul x₀ (by norm_num : (0 : ℝ) < 2 / 3),
        volume_real_ball_eq_pow_mul 0 (by norm_num : (0 : ℝ) < 1 / 3), ← mul_assoc, ← mul_pow]
      norm_num
    have hvol13 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)) :=
      Metric.measureReal_ball_pos volume 0 (by norm_num)
    have hvol23 : 0 < volume.real (ball x₀ (2 / 3 : ℝ)) :=
      Metric.measureReal_ball_pos volume x₀ (by norm_num)
    have havg_le : ⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume ≤
        (2 : ℝ) ^ n * ⨍ x in ball x₀ (2 / 3 : ℝ), u x ∂volume := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol_ratio]
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)))⁻¹ *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ), u x ∂volume
          ≤ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)))⁻¹ *
            ∫ x in ball x₀ (2 / 3 : ℝ), u x ∂volume :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hvol13.le)
        _ = (2 : ℝ) ^ n *
            (((2 : ℝ) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)))⁻¹ *
              ∫ x in ball x₀ (2 / 3 : ℝ), u x ∂volume) := by
            field_simp [h2n.ne', hvol13.ne']
    have hmv_23 := hmv u x₀ (by norm_num : (0 : ℝ) < 2 / 3) (hu.mono hsub2) hu_int_23 hg_lp_23
    have hpow_le : (2 / 3 : ℝ) ^ (2 - (n : ℝ) / p) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) hγ.le
    have hlp_le : (eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball x₀ (2 / 3 : ℝ)))).toReal ≤
        G_enn.toReal :=
      ENNReal.toReal_mono hG_top (eLpNorm_mono_measure g (Measure.restrict_mono hsub2 le_rfl))
    have hux0_nn : 0 ≤ u x₀ := hu_nn x₀ (hsub2 (mem_ball_self (by norm_num)))
    have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hinner : ⨍ x in ball x₀ (2 / 3 : ℝ), u x ∂volume ≤ C₀ * (u x₀ + G_enn.toReal) := by
      have h1 : C₀ * (2 / 3 : ℝ) ^ (2 - (n : ℝ) / p) *
            (eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball x₀ (2 / 3 : ℝ)))).toReal ≤
          C₀ * G_enn.toReal := by
        have ha : (2 / 3 : ℝ) ^ (2 - (n : ℝ) / p) *
            (eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball x₀ (2 / 3 : ℝ)))).toReal ≤
            1 * G_enn.toReal :=
          mul_le_mul hpow_le hlp_le ENNReal.toReal_nonneg zero_le_one
        nlinarith
      nlinarith
    calc ⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume
        ≤ (2 : ℝ) ^ n * ⨍ x in ball x₀ (2 / 3 : ℝ), u x ∂volume := havg_le
      _ ≤ (2 : ℝ) ^ n * (C₀ * (u x₀ + G_enn.toReal)) := mul_le_mul_of_nonneg_left hinner h2n_nn
      _ = C * (u x₀ + G_enn.toReal) := by simp only [C]; ring
  have hne : (u '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)).Nonempty :=
    ⟨u 0, 0, mem_ball_self (by norm_num), rfl⟩
  have hinf_lb : C⁻¹ * (⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume) - G_enn.toReal ≤
      sInf (u '' ball 0 (1 / 3 : ℝ)) := by
    refine le_csInf hne ?_
    rintro _ ⟨x₀, hx₀, rfl⟩
    have h := hpt x₀ hx₀
    have hCpos : 0 < C := by linarith
    have h1 : C⁻¹ * (⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume) ≤ u x₀ + G_enn.toReal := by
      calc C⁻¹ * (⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume)
          ≤ C⁻¹ * (C * (u x₀ + G_enn.toReal)) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hCpos.le)
        _ = u x₀ + G_enn.toReal := inv_mul_cancel_left₀ hCpos.ne' _
    linarith
  have hinf_nn : 0 ≤ sInf (u '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)) := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨x₀, hx₀, rfl⟩
    exact hu_nn x₀ (ball_subset_ball (by norm_num : (1 / 3 : ℝ) ≤ 1) hx₀)
  have hreal : ⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume ≤
      C * (sInf (u '' ball 0 (1 / 3 : ℝ)) + G_enn.toReal) := by
    have hCpos : 0 < C := by linarith
    calc ⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume
        = C * (C⁻¹ * (⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume)) :=
          (mul_inv_cancel_left₀ hCpos.ne' _).symm
      _ ≤ C * (sInf (u '' ball 0 (1 / 3 : ℝ)) + G_enn.toReal) :=
          mul_le_mul_of_nonneg_left (by linarith) hCpos.le
  calc ENNReal.ofReal (⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume)
      ≤ ENNReal.ofReal (C * (sInf (u '' ball 0 (1 / 3 : ℝ)) + G_enn.toReal)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal C *
          (ENNReal.ofReal (sInf (u '' ball 0 (1 / 3 : ℝ))) + ENNReal.ofReal G_enn.toReal) := by
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add hinf_nn ENNReal.toReal_nonneg]
    _ = ENNReal.ofReal C * (ENNReal.ofReal (sInf (u '' ball 0 (1 / 3 : ℝ))) + G_enn) := by
        rw [ENNReal.ofReal_toReal hG_top]

/-- **Lemma 2.7 (`lem:dim_osc`, Diminish of Oscillation for the Laplacian)**: for `p ≥ 1` with
`p > n / 2`, there exist `δ, θ ∈ (0, 1)` such that every `C²` function `u` on `B_1` with
`‖Δ u‖_{L^p(B_1)} ≤ δ` and `\mathrm{osc}_{B_1} u ≤ 1` satisfies
`\mathrm{osc}_{B_{1/3}} u ≤ 1 - θ`. -/
theorem diminish_osc_laplacian [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : (n : ℝ) / 2 < p) :
    ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        osc u (ball 0 1) ≤ 1 →
        osc u (ball 0 (1 / 3 : ℝ)) ≤ ENNReal.ofReal (1 - θ) := by
  obtain ⟨C, hC1, hwh⟩ := weak_harnack_laplacian (n := n) hp1 hpn
  have hCpos : 0 < C := by linarith
  set δ : ℝ := 1 / (4 * C)
  set θ : ℝ := 1 / (4 * C)
  refine ⟨δ, θ, by positivity, ?_, by positivity, ?_, fun u hu hΔ hosc => ?_⟩
  · rw [show δ = 1 / (4 * C) from rfl, div_lt_one (by linarith)]; linarith
  · rw [show θ = 1 / (4 * C) from rfl, div_lt_one (by linarith)]; linarith
  obtain ⟨m, hm_bounds, _⟩ := exists_shift_nonneg_le_of_osc_le
    (S := ball (0 : EuclideanSpace ℝ (Fin n)) 1) (M := 1)
    ⟨0, mem_ball_self zero_lt_one⟩ zero_le_one (by simpa using hosc)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x - m
  have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) := hu.sub contDiffOn_const
  have hv_osc : osc v (ball 0 (1 / 3 : ℝ)) = osc u (ball 0 (1 / 3 : ℝ)) :=
    osc_sub_const u m _
  rw [← hv_osc]
  have hv_int : IntegrableOn v (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)) volume :=
    ((hv_cd.continuousOn.mono
      (closedBall_subset_ball (by norm_num : (1 / 3 : ℝ) < 1))).integrableOn_compact
      (isCompact_closedBall 0 (1 / 3 : ℝ))).mono_set ball_subset_closedBall
  have hsub13 : ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  have hbound_step : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 w (ball 0 1) →
      (∀ x ∈ ball 0 1, 0 ≤ w x) →
      1 / 2 ≤ ⨍ x in ball 0 (1 / 3 : ℝ), w x ∂volume →
      eLpNorm (fun x => max (Δ w x) 0) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal δ →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ), θ ≤ w x := by
    intro w hw hw_nn havg hwΔ x hx
    have h1 := hwh w hw hw_nn
    have hinf_nn : 0 ≤ sInf (w '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)) := by
      refine Real.sInf_nonneg ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hw_nn y (hsub13 hy)
    have hle_enn : ENNReal.ofReal (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * (sInf (w '' ball 0 (1 / 3 : ℝ)) + δ)) := by
      calc ENNReal.ofReal (1 / 2 : ℝ)
          ≤ ENNReal.ofReal (⨍ y in ball 0 (1 / 3 : ℝ), w y ∂volume) :=
            ENNReal.ofReal_le_ofReal havg
        _ ≤ ENNReal.ofReal C *
              (ENNReal.ofReal (sInf (w '' ball 0 (1 / 3 : ℝ))) +
                eLpNorm (fun y => max (Δ w y) 0) (ENNReal.ofReal p)
                  (volume.restrict (ball 0 1))) := h1
        _ ≤ ENNReal.ofReal C *
              (ENNReal.ofReal (sInf (w '' ball 0 (1 / 3 : ℝ))) + ENNReal.ofReal δ) := by gcongr
        _ = ENNReal.ofReal (C * (sInf (w '' ball 0 (1 / 3 : ℝ)) + δ)) := by
            rw [← ENNReal.ofReal_add hinf_nn (by positivity),
              ← ENNReal.ofReal_mul hCpos.le]
    have hle_real : (1 / 2 : ℝ) ≤ C * (sInf (w '' ball 0 (1 / 3 : ℝ)) + δ) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_enn
    have hθ_le : θ ≤ sInf (w '' ball 0 (1 / 3 : ℝ)) := by
      have h4 : 4 * C * θ = 1 := by simp only [θ]; field_simp [hCpos.ne']
      have h4δ : 4 * C * δ = 1 := by simp only [δ]; field_simp [hCpos.ne']
      nlinarith
    have hbdd : BddBelow (w '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)) :=
      ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hw_nn y (hsub13 hy)⟩
    exact hθ_le.trans (csInf_le hbdd ⟨x, hx, rfl⟩)
  rcases le_total (1 / 2 : ℝ) (⨍ x in ball 0 (1 / 3 : ℝ), v x ∂volume) with hge | hle
  · have hvΔ : eLpNorm (fun x => max (Δ v x) 0) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ := by
      have hm : AEStronglyMeasurable (fun x => max (Δ v x) 0) (volume.restrict (ball 0 1)) :=
        ((hv_cd.continuousOn_laplacian isOpen_ball).sup continuousOn_const).aestronglyMeasurable
          measurableSet_ball
      refine (eLpNorm_mono hm fun x => ?_).trans hΔ
      rw [show Δ v = Δ u from laplacian_sub_const u m, Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [abs_nonneg (Δ u x), le_max_right (Δ u x) 0],
        max_le (le_abs_self _) (abs_nonneg _)⟩
    have hlo : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ), θ ≤ v x :=
      hbound_step v hv_cd (fun x hx => (hm_bounds x hx).1) hge hvΔ
    exact osc_le_of_bounds hlo fun x hx => (hm_bounds x (hsub13 hx)).2
  · let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => 1 - v x
    have hw_cd : ContDiffOn ℝ 2 w (ball 0 1) := contDiffOn_const.sub hv_cd
    have hw_nn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ w x :=
      fun x hx => sub_nonneg.2 (hm_bounds x hx).2
    have hw_avg : 1 / 2 ≤ ⨍ x in ball 0 (1 / 3 : ℝ), w x ∂volume := by
      have h1_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ))
          (ball 0 (1 / 3 : ℝ)) volume :=
        integrableOn_const measure_ball_lt_top.ne
      have hsub_avg : ⨍ x in ball 0 (1 / 3 : ℝ), w x ∂volume =
          (⨍ _x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ), (1 : ℝ) ∂volume) -
            ⨍ x in ball 0 (1 / 3 : ℝ), v x ∂volume :=
        setAverage_sub h1_int hv_int
      have hne0 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ)) ≠ 0 :=
        (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      have hconst : ⨍ _x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ), (1 : ℝ) ∂volume = 1 :=
        setAverage_const hne0 measure_ball_lt_top.ne (1 : ℝ)
      linarith
    have hwΔ : eLpNorm (fun x => max (Δ w x) 0) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ := by
      have hm : AEStronglyMeasurable (fun x => max (Δ w x) 0) (volume.restrict (ball 0 1)) :=
        ((hw_cd.continuousOn_laplacian isOpen_ball).sup continuousOn_const).aestronglyMeasurable
          measurableSet_ball
      refine (eLpNorm_mono hm fun x => ?_).trans hΔ
      have hΔw : Δ w x = -(Δ u x) := by
        have h1 := congr_fun (laplacian_const_sub v 1) x
        have h2 := congr_fun (laplacian_sub_const u m) x
        calc Δ w x = -(Δ v x) := h1
          _ = -(Δ u x) := by rw [show Δ v x = Δ u x from h2]
      rw [hΔw, Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [abs_nonneg (Δ u x), le_max_right (-(Δ u x)) 0],
        max_le (neg_le_abs _) (abs_nonneg _)⟩
    have hlo_w : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ), θ ≤ 1 - v x :=
      hbound_step w hw_cd hw_nn hw_avg hwΔ
    have hhi_v : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 3 : ℝ), v x ≤ 1 - θ :=
      fun x hx => by linarith [hlo_w x hx]
    have hosc_v := osc_le_of_bounds (fun x hx => (hm_bounds x (hsub13 hx)).1) hhi_v
    simpa only [sub_zero] using hosc_v

/-- **Lemma 2.8 (`cor:dim_osc`, Hölder Modulus of Continuity for the Laplacian)**: for `p ≥ 1`
with `p > n / 2`, there exist `α ∈ (0, 1)` and `C ≥ 1` such that every `C²` function `u` on `B_1`
satisfies
`\sup_{r ∈ (0, 1)} r^{-α} \mathrm{osc}_{B_r} u ≤ C (\mathrm{osc}_{B_1} u + ‖Δ u‖_{L^p(B_1)})`.
-/
theorem holder_modulus_laplacian [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : (n : ℝ) / 2 < p) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (⨆ r ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r)) ≤
          ENNReal.ofReal C *
            (osc u (ball 0 1) +
              eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set γ : ℝ := 2 - (n : ℝ) / p
  have hγ : 0 < γ := two_sub_div_pos hp0 hpn
  obtain ⟨δ, θ, hδ0, hδ1, hθ0, hθ1, hdim⟩ := diminish_osc_laplacian (n := n) hp1 hpn
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set ρ : ℝ := min (min (1 / 3 : ℝ) ((1 - θ) ^ (1 / γ))) ((1 - θ) / 2)
  have hρ0 : 0 < ρ := by
    refine lt_min (lt_min (by norm_num) (Real.rpow_pos_of_pos h1θ _)) (half_pos h1θ)
  have hρ_le13 : ρ ≤ 1 / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_le13 (by norm_num)
  have hρ_lt1θ : ρ < 1 - θ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hρ_pow : ρ ^ γ ≤ 1 - θ := by
    have h1 : ρ ≤ (1 - θ) ^ (1 / γ) := (min_le_left _ _).trans (min_le_right _ _)
    calc ρ ^ γ ≤ ((1 - θ) ^ (1 / γ)) ^ γ := Real.rpow_le_rpow hρ0.le h1 hγ.le
      _ = (1 - θ) ^ ((1 / γ) * γ) := (Real.rpow_mul h1θ.le _ _).symm
      _ = 1 - θ := by rw [one_div_mul_cancel hγ.ne', Real.rpow_one]
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ_lt1
  have hlogθ : Real.log (1 - θ) < 0 := Real.log_neg h1θ (by linarith)
  set α : ℝ := Real.log (1 - θ) / Real.log ρ
  have hα0 : 0 < α := div_pos_of_neg_of_neg hlogθ hlogρ
  have hα1 : α < 1 := by
    rw [show α = Real.log (1 - θ) / Real.log ρ from rfl, div_lt_one_of_neg hlogρ]
    exact Real.log_lt_log hρ0 hρ_lt1θ
  set C : ℝ := max 1 ((1 - θ)⁻¹ * δ⁻¹)
  refine ⟨α, C, hα0, hα1, le_max_left _ _, fun u hu => ?_⟩
  set N : ℝ≥0∞ := osc u (ball 0 1) + eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1))
  set M : ℝ≥0∞ := osc u (ball 0 1) +
    ENNReal.ofReal δ⁻¹ * eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1))
  have hM_le : M ≤ ENNReal.ofReal δ⁻¹ * N := by
    have h1δ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ⁻¹ := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hδ0).2 hδ1.le)
    calc M = 1 * osc u (ball 0 1) +
            ENNReal.ofReal δ⁻¹ * eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
          rw [one_mul]
      _ ≤ ENNReal.ofReal δ⁻¹ * osc u (ball 0 1) +
            ENNReal.ofReal δ⁻¹ * eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1δ zero_le) le_rfl
      _ = ENNReal.ofReal δ⁻¹ * N := (mul_add _ _ _).symm
  by_cases hM_top : M = ⊤
  · have hN_top : N = ⊤ := by
      by_contra hN_ne
      have hle := hM_le
      rw [hM_top] at hle
      exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN_ne) (top_le_iff.1 hle)
    rw [hN_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith [le_max_left 1 ((1 - θ)⁻¹ * δ⁻¹)])).ne']
    exact le_top
  by_cases hM_zero : M = 0
  · have hosc0 : osc u (ball 0 1) = 0 := (add_eq_zero.1 hM_zero).1
    refine iSup₂_le fun r hr => ?_
    have hle0 : osc u (ball 0 r) = 0 :=
      le_zero_iff.1 ((osc_mono u (ball_subset_ball hr.2.le)).trans hosc0.le)
    simp [hle0]
  set m : ℝ := M.toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hM_zero hM_top
  have hm_eq : ENNReal.ofReal m = M := ENNReal.ofReal_toReal hM_top
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => m⁻¹ * u x
  have hw_cd : ContDiffOn ℝ 2 w (ball 0 1) := contDiffOn_const.mul hu
  have hw_osc : osc w (ball 0 1) ≤ 1 := by
    rw [show w = fun x => m⁻¹ * u x from rfl, osc_const_mul (inv_nonneg.2 hm_pos.le)]
    calc ENNReal.ofReal m⁻¹ * osc u (ball 0 1)
        ≤ ENNReal.ofReal m⁻¹ * M := mul_le_mul_of_nonneg_left le_self_add zero_le
      _ = ENNReal.ofReal m⁻¹ * ENNReal.ofReal m := by rw [hm_eq]
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
            ENNReal.ofReal_one]
  have hw_Δ : eLpNorm (Δ w) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ := by
    have hΔw : Δ w = m⁻¹ • Δ u := by
      funext x
      exact congr_fun (laplacian_const_mul m⁻¹ u) x
    rw [hΔw, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hm_pos.le)]
    have hleM : ENNReal.ofReal δ⁻¹ *
        eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal m := by
      rw [hm_eq]; exact le_add_self
    have hle_lp : eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal δ * ENNReal.ofReal m := by
      calc eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1))
          = (ENNReal.ofReal δ * ENNReal.ofReal δ⁻¹) *
              eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
            rw [← ENNReal.ofReal_mul hδ0.le, mul_inv_cancel₀ hδ0.ne', ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal δ * (ENNReal.ofReal δ⁻¹ *
              eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := mul_assoc _ _ _
        _ ≤ ENNReal.ofReal δ * ENNReal.ofReal m := by gcongr
    calc ENNReal.ofReal m⁻¹ * eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball 0 1))
        ≤ ENNReal.ofReal m⁻¹ * (ENNReal.ofReal δ * ENNReal.ofReal m) := by gcongr
      _ = ENNReal.ofReal δ * (ENNReal.ofReal m⁻¹ * ENNReal.ofReal m) := by ring
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
            ENNReal.ofReal_one, mul_one]
  -- Geometric decay along `ρ^k` by induction.
  have hpow : ∀ k : ℕ, osc w (ball 0 (ρ ^ k)) ≤ ENNReal.ofReal ((1 - θ) ^ k) := by
    intro k
    induction k with
    | zero => simpa using hw_osc
    | succ k ih =>
      have hρk : 0 < ρ ^ k := pow_pos hρ0 k
      have hρk1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0.le hρ_lt1.le
      have hθk : 0 < (1 - θ) ^ k := pow_pos h1θ k
      let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ((1 - θ) ^ k)⁻¹ * w (ρ ^ k • z)
      have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) := by
        have hsmul : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) => ρ ^ k • z) (ball 0 1) :=
          contDiffOn_id.const_smul (ρ ^ k)
        refine contDiffOn_const.mul (hw_cd.comp hsmul fun z hz => ?_)
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul, Real.norm_of_nonneg hρk.le]
        nlinarith
      have hv_osc : osc v (ball 0 1) ≤ 1 := by
        have heq : osc v (ball 0 1) =
            ENNReal.ofReal (((1 - θ) ^ k)⁻¹) * osc w (ball 0 (ρ ^ k)) := by
          rw [show v = fun z => ((1 - θ) ^ k)⁻¹ * (fun y => w (ρ ^ k • y + 0)) z by
            funext z; simp [v], osc_const_mul (inv_nonneg.2 hθk.le),
            osc_comp_affine_ball w 0 hρk 1, mul_one]
        rw [heq]
        calc ENNReal.ofReal (((1 - θ) ^ k)⁻¹) * osc w (ball 0 (ρ ^ k))
            ≤ ENNReal.ofReal (((1 - θ) ^ k)⁻¹) * ENNReal.ofReal ((1 - θ) ^ k) := by gcongr
          _ = 1 := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.2 hθk.le), inv_mul_cancel₀ hθk.ne',
                ENNReal.ofReal_one]
      have hv_Δ : eLpNorm (Δ v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal δ := by
        have hΔv : Δ v = (((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2) • fun z => Δ w (ρ ^ k • z + 0) := by
          funext z
          have h1 := congr_fun (laplacian_const_mul ((1 - θ) ^ k)⁻¹ (fun y => w (ρ ^ k • y + 0))) z
          have h2 := congr_fun (laplacian_comp_affine w 0 (ρ ^ k)) z
          simp only [v, Pi.smul_apply, smul_eq_mul, add_zero] at h1 h2 ⊢
          rw [h1, h2, mul_assoc]
        have hmeas : AEStronglyMeasurable (Δ w) (volume.restrict (ball 0 (ρ ^ k * 1))) := by
          rw [mul_one]
          exact ((hw_cd.continuousOn_laplacian isOpen_ball).mono
            (ball_subset_ball hρk1)).aestronglyMeasurable measurableSet_ball
        have hcomp := eLpNorm_comp_affine_ball hp0 0 hρk 1 hmeas
        rw [mul_one] at hcomp
        have hcoeff_nn : 0 ≤ ((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2 := by positivity
        have hcoeff_le : ((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2 * (ρ ^ k) ^ (-(n : ℝ) / p) ≤ 1 := by
          have h1 : (ρ ^ k) ^ 2 * (ρ ^ k) ^ (-(n : ℝ) / p) = (ρ ^ γ) ^ k := by
            rw [← Real.rpow_natCast (ρ ^ k) 2, ← Real.rpow_add hρk, ← Real.rpow_natCast ρ k,
              ← Real.rpow_mul hρ0.le, ← Real.rpow_natCast (ρ ^ γ) k, ← Real.rpow_mul hρ0.le]
            congr 1; simp only [γ]; push_cast; ring
          rw [mul_assoc, h1, inv_mul_le_iff₀ hθk, mul_one]
          exact pow_le_pow_left₀ (Real.rpow_nonneg hρ0.le _) hρ_pow k
        rw [hΔv, eLpNorm_const_smul, hcomp, ← mul_assoc, Real.eNorm_eq_ofReal hcoeff_nn,
          ← ENNReal.ofReal_mul hcoeff_nn]
        calc ENNReal.ofReal (((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2 * (ρ ^ k) ^ (-(n : ℝ) / p)) *
              eLpNorm (Δ w) (ENNReal.ofReal p) (volume.restrict (ball 0 (ρ ^ k)))
            ≤ ENNReal.ofReal 1 * eLpNorm (Δ w) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff_le)
                (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball hρk1) le_rfl))
          _ ≤ ENNReal.ofReal δ := by rw [ENNReal.ofReal_one, one_mul]; exact hw_Δ
      have hv_dim : osc v (ball 0 ρ) ≤ ENNReal.ofReal (1 - θ) :=
        (osc_mono v (ball_subset_ball hρ_le13)).trans (hdim v hv_cd hv_Δ hv_osc)
      have hv_scale : osc v (ball 0 ρ) =
          ENNReal.ofReal (((1 - θ) ^ k)⁻¹) * osc w (ball 0 (ρ ^ (k + 1))) := by
        rw [show v = fun z => ((1 - θ) ^ k)⁻¹ * (fun y => w (ρ ^ k • y + 0)) z by
          funext z; simp [v], osc_const_mul (inv_nonneg.2 hθk.le),
          osc_comp_affine_ball w 0 hρk ρ, pow_succ]
      rw [hv_scale] at hv_dim
      calc osc w (ball 0 (ρ ^ (k + 1)))
          = ENNReal.ofReal ((1 - θ) ^ k) *
              (ENNReal.ofReal (((1 - θ) ^ k)⁻¹) * osc w (ball 0 (ρ ^ (k + 1)))) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hθk.le, mul_inv_cancel₀ hθk.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal ((1 - θ) ^ k) * ENNReal.ofReal (1 - θ) := by gcongr
        _ = ENNReal.ofReal ((1 - θ) ^ (k + 1)) := by
            rw [← ENNReal.ofReal_mul hθk.le, pow_succ]
  -- Deduce the continuous-radius bound for every `r ∈ Ioo 0 1`.
  refine iSup₂_le fun r hr => ?_
  have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2.le
  set k : ℕ := ⌊Real.log r / Real.log ρ⌋₊
  have hk_le : (k : ℝ) ≤ Real.log r / Real.log ρ :=
    Nat.floor_le (div_nonneg_of_nonpos hlogr hlogρ.le)
  have hlt_k1 : Real.log r / Real.log ρ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_le_ρk : r ≤ ρ ^ k := by
    have h1 : (k : ℝ) * Real.log ρ ≥ Real.log r := (le_div_iff_of_neg hlogρ).1 hk_le
    calc r = Real.exp (Real.log r) := (Real.exp_log hr.1).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log ρ) := Real.exp_le_exp.2 h1
      _ = ρ ^ k := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, mul_comm]
  have hρk1_lt_r : ρ ^ (k + 1) < r := by
    have h1 : Real.log r > ((k : ℝ) + 1) * Real.log ρ := (div_lt_iff_of_neg hlogρ).1 hlt_k1
    calc ρ ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log ρ) := by
          rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.rpow_def_of_pos hρ0, mul_comm]
      _ < Real.exp (Real.log r) := Real.exp_lt_exp.2 h1
      _ = r := Real.exp_log hr.1
  have hρα : ρ ^ α = 1 - θ := by
    rw [Real.rpow_def_of_pos hρ0, show α = Real.log (1 - θ) / Real.log ρ from rfl,
      mul_div_cancel₀ _ hlogρ.ne, Real.exp_log h1θ]
  have hpow_eq : (1 - θ) ^ k = (1 - θ)⁻¹ * (ρ ^ (k + 1)) ^ α := by
    have h1 : (ρ ^ (k + 1)) ^ α = (1 - θ) ^ (k + 1) := by
      rw [← Real.rpow_natCast ρ (k + 1), ← Real.rpow_mul hρ0.le, mul_comm ((k + 1 : ℕ) : ℝ) α,
        Real.rpow_mul hρ0.le, hρα, Real.rpow_natCast]
    rw [h1, pow_succ', inv_mul_cancel_left₀ h1θ.ne']
  have hw_r : osc w (ball 0 r) ≤ ENNReal.ofReal ((1 - θ)⁻¹ * r ^ α) := by
    calc osc w (ball 0 r) ≤ osc w (ball 0 (ρ ^ k)) := osc_mono w (ball_subset_ball hr_le_ρk)
      _ ≤ ENNReal.ofReal ((1 - θ) ^ k) := hpow k
      _ ≤ ENNReal.ofReal ((1 - θ)⁻¹ * r ^ α) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (pow_nonneg hρ0.le _) hρk1_lt_r.le hα0.le) (inv_nonneg.2 h1θ.le)
  have hu_r : osc u (ball 0 r) = ENNReal.ofReal m * osc w (ball 0 r) := by
    have h1 : u = fun x => m * w x := by funext x; simp [w, hm_pos.ne']
    conv_lhs => rw [h1]
    exact osc_const_mul hm_pos.le w (ball 0 r)
  calc ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r)
      = ENNReal.ofReal (r ^ (-α)) * (ENNReal.ofReal m * osc w (ball 0 r)) := by rw [hu_r]
    _ ≤ ENNReal.ofReal (r ^ (-α)) * (ENNReal.ofReal m * ENNReal.ofReal ((1 - θ)⁻¹ * r ^ α)) := by
        gcongr
    _ = ENNReal.ofReal (r ^ (-α) * ((1 - θ)⁻¹ * r ^ α)) * M := by
        rw [hm_eq, mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), mul_comm]
    _ = ENNReal.ofReal (1 - θ)⁻¹ * M := by
        congr 2
        calc r ^ (-α) * ((1 - θ)⁻¹ * r ^ α)
            = (1 - θ)⁻¹ * (r ^ (-α) * r ^ α) := by ring
          _ = (1 - θ)⁻¹ := by rw [← Real.rpow_add hr.1, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ ENNReal.ofReal (1 - θ)⁻¹ * (ENNReal.ofReal δ⁻¹ * N) := by gcongr
    _ = ENNReal.ofReal ((1 - θ)⁻¹ * δ⁻¹) * N := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 h1θ.le)]
    _ ≤ ENNReal.ofReal C * N := by gcongr; exact le_max_right _ _

/-- **Theorem 2.4 (`thm:int_hold_est`, Interior Hölder Estimate for the Laplacian)**: for `p ≥ 1`
with `p > n / 2`, there exist `α ∈ (0, 1)` and `C ≥ 1` such that for every open set `Ω ⊆ ℝ^n`
and every `C²` function `u` on `Ω`,
`[u]_{C^{0, α}(Ω)}^{(α)} ≤ C (\mathrm{osc}_Ω u + ‖Δ u‖_{L^p(Ω)}^{(2 - n / p)})`. -/
theorem interior_holder_laplacian [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : (n : ℝ) / 2 < p) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω →
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 u Ω →
          weightedHolderSeminorm u α α Ω ≤
            ENNReal.ofReal C *
              (osc u Ω + weightedLpNorm (Δ u) p (2 - (n : ℝ) / p) Ω) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set γ : ℝ := 2 - (n : ℝ) / p
  have hγ : 0 < γ := two_sub_div_pos hp0 hpn
  obtain ⟨α, C₁, hα0, hα1, hC₁1, hmod⟩ := holder_modulus_laplacian (n := n) hp1 hpn
  set C : ℝ := 13 * 2 ^ α * (3 ^ α * C₁)
  have hC1 : 1 ≤ C := by
    have h2 : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) hα0.le
    have h3 : (1 : ℝ) ≤ 3 ^ α := Real.one_le_rpow (by norm_num) hα0.le
    have h3C : 1 ≤ 3 ^ α * C₁ := one_le_mul_of_one_le_of_one_le h3 hC₁1
    nlinarith
  refine ⟨α, C, hα0, hα1, hC1, fun Ω _ u hu => ?_⟩
  set B : ℝ≥0∞ := ENNReal.ofReal (3 ^ α * C₁) * (osc u Ω + weightedLpNorm (Δ u) p γ Ω)
  have hsixth : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ r > 0, ball x₀ r ⊆ Ω →
      ENNReal.ofReal (r ^ α) * holderSeminorm u α (ball x₀ (r / 6)) ≤ B := by
    intro x₀ r hr hsub
    rw [holderSeminorm_def, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hx => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun y => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hy => ?_
    by_cases hxy : y = x
    · subst hxy; simp
    set s : ℝ := r / 3
    have hs : 0 < s := by positivity
    have hball_s_half : ball x s ⊆ ball x₀ (r / 2) := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz hx ⊢
      calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
        _ < r / 3 + r / 6 := add_lt_add hz hx
        _ = r / 2 := by ring
    have hball_s_Ω : ball x s ⊆ Ω :=
      (hball_s_half.trans (ball_subset_ball (by linarith))).trans hsub
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u (s • z + x)
    have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) := by
      have haff : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) => s • z + x) (ball 0 1) :=
        (contDiffOn_id.const_smul s).add contDiffOn_const
      refine hu.comp haff fun z hz => hball_s_Ω ?_
      rw [mem_ball_zero_iff] at hz
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith
    have hv_osc : osc v (ball 0 1) ≤ osc u Ω := by
      rw [show v = fun z => u (s • z + x) from rfl, osc_comp_affine_ball u x hs 1, mul_one]
      exact osc_mono u hball_s_Ω
    have hv_lp : eLpNorm (Δ v) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        weightedLpNorm (Δ u) p γ Ω := by
      have hΔv : Δ v = (s ^ 2) • fun z => Δ u (s • z + x) := by
        funext z
        exact congr_fun (laplacian_comp_affine u x s) z
      have hmeas : AEStronglyMeasurable (Δ u) (volume.restrict (ball x (s * 1))) := by
        rw [mul_one]
        exact ((hu.mono hball_s_Ω).continuousOn_laplacian isOpen_ball).aestronglyMeasurable
          measurableSet_ball
      have hcomp := eLpNorm_comp_affine_ball hp0 x hs 1 hmeas
      rw [mul_one] at hcomp
      have hsγ_le : s ^ γ ≤ r ^ γ :=
        Real.rpow_le_rpow hs.le (show s ≤ r by simp only [s]; linarith) hγ.le
      calc eLpNorm (Δ v) (ENNReal.ofReal p) (volume.restrict (ball 0 1))
          = ENNReal.ofReal (s ^ γ) *
              eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball x s)) := by
            rw [hΔv, eLpNorm_const_smul, hcomp, ← mul_assoc, Real.eNorm_eq_ofReal (sq_nonneg s),
              ← ENNReal.ofReal_mul (sq_nonneg s)]
            congr 2
            rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]
            congr 1; simp only [γ]; push_cast; ring
        _ ≤ ENNReal.ofReal (r ^ γ) *
              eLpNorm (Δ u) (ENNReal.ofReal p) (volume.restrict (ball x₀ (r / 2))) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hsγ_le)
              (eLpNorm_mono_measure _ (Measure.restrict_mono hball_s_half le_rfl))
        _ ≤ weightedLpNorm (Δ u) p γ Ω := ball_le_weightedLpNorm hr hsub
    set R_v : ℝ≥0∞ := ENNReal.ofReal C₁ * (osc u Ω + weightedLpNorm (Δ u) p γ Ω)
    have hmod_v : ∀ t ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (-α)) * osc v (ball 0 t) ≤ R_v := fun t ht =>
      (le_iSup₂_of_le t ht le_rfl).trans ((hmod v hv_cd).trans (by dsimp only [R_v]; gcongr))
    set ρ : ℝ := ‖y - x‖
    have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hρ_lt : ρ < s := by
      rw [mem_ball, dist_eq_norm] at hx hy
      calc ρ = ‖(y - x₀) - (x - x₀)‖ := by simp only [ρ]; congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
        _ < r / 6 + r / 6 := add_lt_add hy hx
        _ = s := by simp only [s]; ring
    set t₀ : ℝ := ρ / s
    have ht₀0 : 0 < t₀ := div_pos hρ0 hs
    have ht₀1 : t₀ < 1 := (div_lt_one hs).2 hρ_lt
    -- Take `t_k = t₀ + (1 - t₀) / (k + 2) ∈ (t₀, 1)` so `y ∈ ball x (t_k * s)` and let `k → ∞`.
    let tseq : ℕ → ℝ := fun k => t₀ + (1 - t₀) / ((k : ℝ) + 2)
    have htseq_mem : ∀ k : ℕ, tseq k ∈ Ioo t₀ 1 := by
      intro k
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos : 0 < (1 - t₀) / ((k : ℝ) + 2) := div_pos (sub_pos.2 ht₀1) (by linarith)
      have hlt : (1 - t₀) / ((k : ℝ) + 2) < 1 - t₀ := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith [sub_pos.2 ht₀1]
      exact ⟨by linarith, by linarith⟩
    have htseq_bound : ∀ k : ℕ,
        ENNReal.ofReal ((tseq k) ^ (-α)) * ENNReal.ofReal |u y - u x| ≤ R_v := by
      intro k
      have htk_Ioo : tseq k ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ht₀0 (htseq_mem k).1, (htseq_mem k).2⟩
      have hpt : ENNReal.ofReal |u y - u x| ≤ osc v (ball 0 (tseq k)) := by
        rw [show v = fun z => u (s • z + x) from rfl, osc_comp_affine_ball u x hs (tseq k)]
        refine ofReal_abs_sub_le_osc (mem_ball_self (mul_pos hs htk_Ioo.1)) ?_
        rw [mem_ball, dist_eq_norm]
        have h1 : t₀ < tseq k := (htseq_mem k).1
        calc ‖y - x‖ = s * t₀ := by simp only [t₀, ρ]; field_simp [hs.ne']
          _ < s * tseq k := mul_lt_mul_of_pos_left h1 hs
      exact (mul_le_mul_of_nonneg_left hpt zero_le).trans (hmod_v (tseq k) htk_Ioo)
    have htseq_tend : Tendsto tseq atTop (𝓝 t₀) := by
      have hinv : Tendsto (fun k : ℕ => (1 - t₀) * ((k : ℝ) + 2)⁻¹) atTop (𝓝 ((1 - t₀) * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [tseq, div_eq_mul_inv] using tendsto_const_nhds.add hinv
    have hlim : Tendsto
        (fun k => ENNReal.ofReal ((tseq k) ^ (-α)) * ENNReal.ofReal |u y - u x|)
        atTop (𝓝 (ENNReal.ofReal (t₀ ^ (-α)) * ENNReal.ofReal |u y - u x|)) := by
      have h1 : Tendsto (fun k => (tseq k) ^ (-α)) atTop (𝓝 (t₀ ^ (-α))) :=
        (Real.continuousAt_rpow_const t₀ (-α) (Or.inl ht₀0.ne')).tendsto.comp htseq_tend
      exact ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp h1)
        (Or.inr ENNReal.ofReal_ne_top)
    have hlim_le : ENNReal.ofReal (t₀ ^ (-α)) * ENNReal.ofReal |u y - u x| ≤ R_v :=
      le_of_tendsto hlim (Eventually.of_forall htseq_bound)
    have hpow_alg : r ^ α * (|u y - u x| / ρ ^ α) = 3 ^ α * (t₀ ^ (-α) * |u y - u x|) := by
      have h1 : t₀ ^ (-α) = 3 ^ (-α) * (r ^ α / ρ ^ α) := by
        rw [show t₀ = ρ / (r / 3) from rfl, Real.div_rpow hρ0.le (by positivity),
          Real.div_rpow hr.le (by norm_num), Real.rpow_neg hρ0.le, Real.rpow_neg hr.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp [(Real.rpow_pos_of_pos hρ0 α).ne', (Real.rpow_pos_of_pos hr α).ne',
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) α).ne']
      rw [h1]
      have h3 : (3 : ℝ) ^ α * (3 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]
      calc r ^ α * (|u y - u x| / ρ ^ α)
          = 1 * (r ^ α / ρ ^ α * |u y - u x|) := by ring
        _ = (3 ^ α * 3 ^ (-α)) * (r ^ α / ρ ^ α * |u y - u x|) := by rw [h3]
        _ = 3 ^ α * (3 ^ (-α) * (r ^ α / ρ ^ α) * |u y - u x|) := by ring
    calc ENNReal.ofReal (r ^ α) * ENNReal.ofReal (‖u y - u x‖ / ‖y - x‖ ^ α)
        = ENNReal.ofReal (r ^ α * (|u y - u x| / ρ ^ α)) := by
          rw [Real.norm_eq_abs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      _ = ENNReal.ofReal (3 ^ α) * (ENNReal.ofReal (t₀ ^ (-α)) * ENNReal.ofReal |u y - u x|) := by
          rw [hpow_alg, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (Real.rpow_nonneg ht₀0.le _)]
      _ ≤ ENNReal.ofReal (3 ^ α) * R_v := by gcongr
      _ = B := by
          simp only [R_v, B]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  calc weightedHolderSeminorm u α α Ω
      ≤ ENNReal.ofReal (13 * 2 ^ α) * B := weightedHolderSeminorm_le_of_sixth hα0 hsixth
    _ = ENNReal.ofReal C * (osc u Ω + weightedLpNorm (Δ u) p γ Ω) := by
        simp only [B, C]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private lemma top_q_bounds (n : ℕ) :
    1 ≤ (n : ℝ) + 1 ∧ 0 < (n : ℝ) + 1 ∧ (n : ℝ) / 2 < (n : ℝ) + 1 :=
  ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],
    by linarith [Nat.cast_nonneg (α := ℝ) n],
    by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

private noncomputable def topUnitBallScale (n : ℕ) : ℝ :=
  max 1 ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / ((n : ℝ) + 1)))

private lemma one_le_topUnitBallScale (n : ℕ) : 1 ≤ topUnitBallScale n :=
  le_max_left _ _

private lemma mul_add_le_mul_of_one_le {C₀ K : ℝ} (hC₀ : 0 ≤ C₀) (hK : 1 ≤ K)
    {A B B' : ℝ≥0∞} (hB : B ≤ ENNReal.ofReal K * B') :
    ENNReal.ofReal C₀ * (A + B) ≤ ENNReal.ofReal (C₀ * K) * (A + B') := by
  have hK_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hK
  calc ENNReal.ofReal C₀ * (A + B)
      ≤ ENNReal.ofReal C₀ * (A + ENNReal.ofReal K * B') := by gcongr
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal K * (A + B')) := by
        gcongr
        rw [mul_add]
        refine add_le_add ?_ le_rfl
        calc A = 1 * A := (one_mul A).symm
          _ ≤ ENNReal.ofReal K * A := mul_le_mul_of_nonneg_right hK_enn zero_le
    _ = ENNReal.ofReal (C₀ * K) * (A + B') := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀]

private lemma eLpNorm_ofReal_le_top_mul_ball {q : ℝ} (hq : 0 < q)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    eLpNorm g (ENNReal.ofReal q) (volume.restrict (ball x₀ s)) ≤
      eLpNorm g ⊤ (volume.restrict (ball x₀ s)) *
        ENNReal.ofReal (s ^ ((n : ℝ) / q) *
          (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / q)) := by
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := g) (μ := volume.restrict (ball x₀ s))
    (le_top : ENNReal.ofReal q ≤ ⊤) (ENNReal.ofReal_pos.2 hq)
  simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_top, div_zero, sub_zero] at hcmp
  have hvol1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measureReal_ball_pos volume 0 zero_lt_one
  have hvol : (volume (ball x₀ s)) ^ (1 / q) =
      ENNReal.ofReal (s ^ ((n : ℝ) / q) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / q)) := by
    have hvol_eq : volume (ball x₀ s) =
        ENNReal.ofReal (s ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
      rw [← volume_real_ball_eq_pow_mul x₀ hs, measureReal_def,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [hvol_eq, ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hs n) hvol1)]
    congr 1
    rw [Real.mul_rpow (pow_nonneg hs.le n) hvol1.le,
      ← Real.rpow_natCast s n, ← Real.rpow_mul hs.le, mul_one_div]
  rwa [hvol] at hcmp

private lemma eLpNorm_succ_le_top_mul_unitBall (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    eLpNorm g (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal (topUnitBallScale n) *
        eLpNorm g ⊤ (volume.restrict (ball 0 1)) := by
  have hq0 : 0 < (n : ℝ) + 1 := (top_q_bounds n).2.1
  have h := eLpNorm_ofReal_le_top_mul_ball (n := n) hq0 g 0 zero_lt_one
  rw [Real.one_rpow, one_mul, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)

private lemma toReal_p_bounds {p : ℝ≥0∞}
    (hp_top : p ≠ ⊤) (hp1 : 1 ≤ p) (hpn : (n : ℝ≥0∞) / 2 < p) :
    1 ≤ p.toReal ∧ (n : ℝ) / 2 < p.toReal := by
  refine ⟨?_, ?_⟩
  · simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
  · have h := ENNReal.toReal_strict_mono hp_top hpn
    simpa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] using h

/-- **Lemma 2.6 (`cor:wharnack`, Weak Harnack Inequality for the Laplacian)** for `p : ℝ≥0∞`
(`1 ≤ p`, `n / 2 < p`), extending `weak_harnack_laplacian` to `p = ⊤`. -/
theorem weak_harnack_laplacian_ennreal [NeZero n] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpn : (n : ℝ≥0∞) / 2 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 1) →
      (∀ x ∈ ball 0 1, 0 ≤ u x) →
      ENNReal.ofReal (⨍ x in ball 0 (1 / 3 : ℝ), u x ∂volume) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (sInf (u '' ball 0 (1 / 3 : ℝ))) +
            eLpNorm (fun x => max (Δ u x) 0) p (volume.restrict (ball 0 1))) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    obtain ⟨hq1, _, hqn⟩ := top_q_bounds n
    obtain ⟨C₀, hC₀1, hwh⟩ := weak_harnack_laplacian (n := n) hq1 hqn
    have hK1 : 1 ≤ topUnitBallScale n := one_le_topUnitBallScale n
    refine ⟨C₀ * topUnitBallScale n, one_le_mul_of_one_le_of_one_le hC₀1 hK1,
      fun u hu hu_nn => ?_⟩
    exact (hwh u hu hu_nn).trans (mul_add_le_mul_of_one_le (by linarith) hK1
      (eLpNorm_succ_le_top_mul_unitBall (n := n) _))
  · obtain ⟨hp1_real, hpn_real⟩ := toReal_p_bounds (n := n) hp_top hp1 hpn
    obtain ⟨C, hC1, hwh⟩ := weak_harnack_laplacian (n := n) hp1_real hpn_real
    refine ⟨C, hC1, fun u hu hu_nn => ?_⟩
    simpa only [ENNReal.ofReal_toReal hp_top] using hwh u hu hu_nn

/-- **Lemma 2.7 (`lem:dim_osc`, Diminish of Oscillation for the Laplacian)** for `p : ℝ≥0∞`
(`1 ≤ p`, `n / 2 < p`), extending `diminish_osc_laplacian` to `p = ⊤`. -/
theorem diminish_osc_laplacian_ennreal [NeZero n] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpn : (n : ℝ≥0∞) / 2 < p) :
    ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        eLpNorm (Δ u) p (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        osc u (ball 0 1) ≤ 1 →
        osc u (ball 0 (1 / 3 : ℝ)) ≤ ENNReal.ofReal (1 - θ) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    obtain ⟨hq1, _, hqn⟩ := top_q_bounds n
    obtain ⟨δ₀, θ, hδ₀0, hδ₀1, hθ0, hθ1, hdim⟩ := diminish_osc_laplacian (n := n) hq1 hqn
    set K : ℝ := topUnitBallScale n
    have hK1 : 1 ≤ K := one_le_topUnitBallScale n
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    refine ⟨δ₀ / K, θ, div_pos hδ₀0 hKpos, (div_le_self hδ₀0.le hK1).trans_lt hδ₀1,
      hθ0, hθ1, fun u hu hΔ hosc => ?_⟩
    have hΔq : eLpNorm (Δ u) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal δ₀ := by
      calc eLpNorm (Δ u) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict (ball 0 1))
          ≤ ENNReal.ofReal K * eLpNorm (Δ u) ⊤ (volume.restrict (ball 0 1)) :=
            eLpNorm_succ_le_top_mul_unitBall (n := n) (Δ u)
        _ ≤ ENNReal.ofReal K * ENNReal.ofReal (δ₀ / K) := by gcongr
        _ = ENNReal.ofReal δ₀ := by
            rw [← ENNReal.ofReal_mul hKpos.le, mul_div_cancel₀ _ hKpos.ne']
    exact hdim u hu hΔq hosc
  · obtain ⟨hp1_real, hpn_real⟩ := toReal_p_bounds (n := n) hp_top hp1 hpn
    obtain ⟨δ, θ, hδ0, hδ1, hθ0, hθ1, hdim⟩ := diminish_osc_laplacian (n := n) hp1_real hpn_real
    refine ⟨δ, θ, hδ0, hδ1, hθ0, hθ1, fun u hu hΔ hosc => ?_⟩
    exact hdim u hu (by simpa only [ENNReal.ofReal_toReal hp_top] using hΔ) hosc

/-- **Lemma 2.8 (`cor:dim_osc`, Hölder Modulus of Continuity for the Laplacian)** for `p : ℝ≥0∞`
(`1 ≤ p`, `n / 2 < p`), extending `holder_modulus_laplacian` to `p = ⊤`. -/
theorem holder_modulus_laplacian_ennreal [NeZero n] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpn : (n : ℝ≥0∞) / 2 < p) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (⨆ r ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r)) ≤
          ENNReal.ofReal C *
            (osc u (ball 0 1) + eLpNorm (Δ u) p (volume.restrict (ball 0 1))) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    obtain ⟨hq1, _, hqn⟩ := top_q_bounds n
    obtain ⟨α, C₀, hα0, hα1, hC₀1, hmod⟩ := holder_modulus_laplacian (n := n) hq1 hqn
    have hK1 : 1 ≤ topUnitBallScale n := one_le_topUnitBallScale n
    refine ⟨α, C₀ * topUnitBallScale n, hα0, hα1,
      one_le_mul_of_one_le_of_one_le hC₀1 hK1, fun u hu => ?_⟩
    exact (hmod u hu).trans (mul_add_le_mul_of_one_le (by linarith) hK1
      (eLpNorm_succ_le_top_mul_unitBall (n := n) (Δ u)))
  · obtain ⟨hp1_real, hpn_real⟩ := toReal_p_bounds (n := n) hp_top hp1 hpn
    obtain ⟨α, C, hα0, hα1, hC1, hmod⟩ := holder_modulus_laplacian (n := n) hp1_real hpn_real
    refine ⟨α, C, hα0, hα1, hC1, fun u hu => ?_⟩
    simpa only [ENNReal.ofReal_toReal hp_top] using hmod u hu

/-- **Theorem 2.4 (`thm:int_hold_est`, Interior Hölder Estimate for the Laplacian)** for
`p : ℝ≥0∞` (`1 ≤ p`, `n / 2 < p`), extending `interior_holder_laplacian` to `p = ⊤`. -/
theorem interior_holder_laplacian_ennreal [NeZero n] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpn : (n : ℝ≥0∞) / 2 < p) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω →
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 u Ω →
          weightedHolderSeminorm u α α Ω ≤
            ENNReal.ofReal C *
              (osc u Ω +
                weightedLpNormENN (Δ u) p
                  (if p = ⊤ then 2 else 2 - (n : ℝ) / p.toReal) Ω) := by
  by_cases hp_top : p = ⊤
  · simp only [eq_true hp_top, ite_true]
    subst hp_top
    obtain ⟨hq1, hq0, hqn⟩ := top_q_bounds n
    set q : ℝ := (n : ℝ) + 1
    obtain ⟨α, C₀, hα0, hα1, hC₀1, hint⟩ := interior_holder_laplacian (n := n) hq1 hqn
    set V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    set K : ℝ := topUnitBallScale n
    have hK1 : 1 ≤ K := one_le_topUnitBallScale n
    refine ⟨α, C₀ * K, hα0, hα1, one_le_mul_of_one_le_of_one_le hC₀1 hK1, fun Ω hΩ u hu => ?_⟩
    have hwnorm :
        weightedLpNorm (Δ u) q (2 - (n : ℝ) / q) Ω ≤
          ENNReal.ofReal K * weightedLpNormENN (Δ u) ⊤ 2 Ω := by
      rw [weightedLpNorm_def]
      refine iSup_le fun x₀ => iSup_le fun r => iSup_le fun hr => iSup_le fun hsub => ?_
      have hs : 0 < r / 2 := half_pos hr
      have hlp := eLpNorm_ofReal_le_top_mul_ball (n := n) hq0 (Δ u) x₀ hs
      have hpow_le : (r / 2) ^ ((n : ℝ) / q) ≤ r ^ ((n : ℝ) / q) :=
        Real.rpow_le_rpow hs.le (by linarith) (by positivity)
      have hvol_le : (r / 2) ^ ((n : ℝ) / q) * V₁ ^ (1 / q) ≤ r ^ ((n : ℝ) / q) * K :=
        mul_le_mul hpow_le (le_max_right _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          (Real.rpow_nonneg hr.le _)
      have hr_exp : r ^ (2 - (n : ℝ) / q) * (r ^ ((n : ℝ) / q) * K) = K * r ^ (2 : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hr, sub_add_cancel, mul_comm]
      calc ENNReal.ofReal (r ^ (2 - (n : ℝ) / q)) *
              eLpNorm (Δ u) (ENNReal.ofReal q) (volume.restrict (ball x₀ (r / 2)))
          ≤ ENNReal.ofReal (r ^ (2 - (n : ℝ) / q)) *
              (eLpNorm (Δ u) ⊤ (volume.restrict (ball x₀ (r / 2))) *
                ENNReal.ofReal ((r / 2) ^ ((n : ℝ) / q) * V₁ ^ (1 / q))) := by gcongr
        _ ≤ ENNReal.ofReal (r ^ (2 - (n : ℝ) / q)) *
              (eLpNorm (Δ u) ⊤ (volume.restrict (ball x₀ (r / 2))) *
                ENNReal.ofReal (r ^ ((n : ℝ) / q) * K)) := by gcongr
        _ = ENNReal.ofReal (r ^ (2 - (n : ℝ) / q) * (r ^ ((n : ℝ) / q) * K)) *
              eLpNorm (Δ u) ⊤ (volume.restrict (ball x₀ (r / 2))) := by
            rw [mul_comm (eLpNorm (Δ u) ⊤ (volume.restrict (ball x₀ (r / 2)))), ← mul_assoc,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        _ = ENNReal.ofReal K *
              (ENNReal.ofReal (r ^ (2 : ℝ)) *
                eLpNorm (Δ u) ⊤ (volume.restrict (ball x₀ (r / 2)))) := by
            rw [hr_exp, ENNReal.ofReal_mul (by linarith), mul_assoc]
        _ ≤ ENNReal.ofReal K * weightedLpNormENN (Δ u) ⊤ 2 Ω := by
            gcongr
            exact ball_le_weightedLpNormENN hr hsub
    exact (hint Ω hΩ u hu).trans (mul_add_le_mul_of_one_le (by linarith) hK1 hwnorm)
  · simp only [eq_false hp_top, ite_false]
    obtain ⟨hp1_real, hpn_real⟩ := toReal_p_bounds (n := n) hp_top hp1 hpn
    obtain ⟨α, C, hα0, hα1, hC1, hint⟩ := interior_holder_laplacian (n := n) hp1_real hpn_real
    refine ⟨α, C, hα0, hα1, hC1, fun Ω hΩ u hu => ?_⟩
    have h := hint Ω hΩ u hu
    rwa [← weightedLpNormENN_ofReal, ENNReal.ofReal_toReal hp_top] at h

end Section2

end Papers.arxiv_2401_14638
