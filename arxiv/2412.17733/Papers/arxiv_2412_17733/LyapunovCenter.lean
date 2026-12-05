module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.LyapunovCenterReduction
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lyapunov Center Formulation and Second Proof of the Main Theorem

This module formalizes under standard Lean axioms the second proof of the main periodic
traveling-wave existence theorem (`thm_main_via_lyapunovCenter`) via the augmented Lyapunov
center bifurcation branches from `LyapunovCenterReduction` (`arXiv:2412.17733v1`, Section 4).

## Main declarations

* `Papers.arxiv_2412_17733.thm_main_via_lyapunovCenter`: second proof of the main periodic
  traveling-wave existence theorem (`C^∞` profiles, lattice solutions, and `H^r` bounds).

## Source correspondence

* `arXiv:2412.17733v1`, Section 4 (`sec: LC`, Proof 2 of `thm: main`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace Matrix NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Proof 2 of `thm: main` via the Lyapunov center formulation -/

section MainTheoremProof2

private theorem eventually_norm_sub_le_of_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (hf : DifferentiableAt ℝ f 0) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ‖f a - f 0‖ ≤ (‖deriv f 0‖ + 1) * |a| := by
  have hslope := hf.hasDerivAt.tendsto_slope_zero.eventually
    (Metric.ball_mem_nhds (deriv f 0) zero_lt_one)
  rw [eventually_nhdsWithin_iff] at hslope
  filter_upwards [hslope] with a ha
  rcases eq_or_ne a 0 with rfl | ha_ne
  · simp
  · have ha' := ha ha_ne
    rw [dist_eq_norm, zero_add] at ha'
    have htri : ‖a⁻¹ • (f a - f 0)‖ ≤ ‖deriv f 0‖ + 1 := by
      linarith [norm_sub_norm_le (a⁻¹ • (f a - f 0)) (deriv f 0)]
    rwa [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.2 ha_ne),
      mul_comm] at htri

/-- **Proof 2 of `thm: main` (Lyapunov center formulation)**: for any heterogeneous dimer FPUT
lattice (`m, κ > 0`, `1/m > 1` or `κ > 1`, `V₁, V₂ ∈ C^∞`, `V₁'(0) = V₂'(0) = 0`, `V₁''(0) = 1`,
`V₂''(0) = κ`) and supersonic wave speed `|c| > c_⋆`, there exists `a_c > 0` and a family of
`C^∞` `2π`-periodic traveling-wave profiles
`pb_c^a(X) = a ν₁^c(ω_c^a X) + a² ψ_c^a(ω_c^a X)` (`|a| ≤ a_c`) solving both the advance-delay
traveling-wave system and Newton's equations of motion, with `ψ_c^a ∈ X_c^∞`,
`ω_c^a = ω_c + a ξ_c^a`, uniform `|ξ_c^a|` bound, and uniform `H^r` bounds on `ψ_c^a` for every
`r ≥ 0`. -/
theorem thm_main_via_lyapunovCenter {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) {m : ℝ} (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    {c : ℝ} (hc : speedOfSound κ (1 / m) < |c|) :
    ∃ a_c > 0, ∃ (ω_fam ξ_fam : ℝ → ℝ) (ψ_fam : ℝ → SobolevPair 2),
      (∀ a : ℝ, |a| ≤ a_c →
        let pb : ℝ → ℝ × ℝ := fun X ↦
          a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (nub1 κ m c) (ω_fam a * X) +
            a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ_fam a) (ω_fam a * X)
        ContDiff ℝ (⊤ : ℕ∞) (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ_fam a)) ∧
          (∀ x : ℝ,
            evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ_fam a) (x + 2 * π) =
              evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ_fam a) x) ∧
          IsPositionTravelingWave V₁ V₂ m c pb ∧
          IsDimerLatticeSolution V₁ V₂ m (travelingWaveAnsatz c pb) ∧
          ψ_fam a ∈ XcInfty κ m c ∧
          inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ_fam a)) (nub1 κ m c) = 0 ∧
          ω_fam a = criticalFreq κ m c + a * ξ_fam a) ∧
      (∃ M_ξ > 0, ∀ a : ℝ, |a| ≤ a_c → |ξ_fam a| ≤ M_ξ) ∧
      (∀ (r : ℝ) (hr : 0 ≤ r), ∃ C_r > 0, ∀ a : ℝ, |a| ≤ a_c →
        ∃ ψ_r : SobolevPair r,
          pairInclusion hr ψ_r = pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ_fam a) ∧
          ‖ψ_r‖ ≤ C_r) := by
  obtain ⟨a₁, ha₁_pos, hΓ_ev⟩ :=
    Γ_c_eq_zero_eventually V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let ω_c := criticalFreq κ m c
  have hωc_pos : 0 < ω_c := criticalFreq_pos hκ hm hhet hc
  let br := branchLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let ω_fam : ℝ → ℝ := Ω_cLC V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
  let Ψ := PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  let ν₁Z : ZcSpace (s := 2) κ m c := ⟨nub1 κ m c, nub1_mem_ZcSpace κ m c⟩
  let ψ_LC : ℝ → XcInfty κ m c := fun a ↦ Ψ ((a • ν₁Z, ω_fam a), 0)
  have hbr_0 : br 0 = (ω_c, 0) := by
    dsimp only [br]; rw [branchLC_def]
    exact (contDiffAt_HcLC_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
      ).implicitFunction_apply_self one_ne_zero _
  have hbr_cd : ContDiffAt ℝ 1 br 0 := by
    dsimp only [br]; rw [branchLC_def]
    exact (contDiffAt_HcLC_crit V₁ V₂ hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' hκ hm hhet hc
      ).contDiffAt_implicitFunction one_ne_zero _
  have hω_0 : ω_fam 0 = ω_c := by
    dsimp only [ω_fam]; rw [Ω_cLC_def]; exact congrArg Prod.fst hbr_0
  have hω_cd : ContDiffAt ℝ 1 ω_fam 0 := by
    dsimp only [ω_fam]; rw [Ω_cLC_def]; exact contDiffAt_fst.comp 0 hbr_cd
  have hω_diff : DifferentiableAt ℝ ω_fam 0 := hω_cd.differentiableAt one_ne_zero
  have hψ_cd : ContDiffAt ℝ 1 ψ_LC 0 := by
    have hΨ_cd := contDiffAt_PsibLC V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
    have harg_cd : ContDiffAt ℝ 1 (fun a : ℝ ↦ ((a • ν₁Z, ω_fam a), (0 : ℝ))) 0 :=
      (((contDiff_id.smul contDiff_const).contDiffAt.prodMk hω_cd).prodMk contDiffAt_const)
    have hΨ_cd' : ContDiffAt ℝ 1 Ψ ((fun a : ℝ ↦ ((a • ν₁Z, ω_fam a), (0 : ℝ))) 0) := by
      dsimp only; rw [zero_smul, hω_0]; exact hΨ_cd
    exact hΨ_cd'.comp (f := fun a : ℝ ↦ ((a • ν₁Z, ω_fam a), (0 : ℝ))) 0 harg_cd
  have hψ_0 : ψ_LC 0 = 0 := by
    dsimp only [ψ_LC, Ψ]; rw [zero_smul, hω_0]
    exact PsibLC_crit V₁ V₂ hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc
  have hψ_diff : DifferentiableAt ℝ ψ_LC 0 := hψ_cd.differentiableAt one_ne_zero
  let L_ω : ℝ := ‖deriv ω_fam 0‖ + 1
  let L_ψ : ℝ := ‖deriv ψ_LC 0‖ + 1
  have hω_lip_ev : ∀ᶠ a in 𝓝 0, |ω_fam a - ω_c| ≤ L_ω * |a| := by
    filter_upwards [eventually_norm_sub_le_of_differentiableAt hω_diff] with a ha
    rwa [hω_0, Real.norm_eq_abs] at ha
  have hψ_lip_ev : ∀ᶠ a in 𝓝 0, ‖ψ_LC a‖ ≤ L_ψ * |a| := by
    filter_upwards [eventually_norm_sub_le_of_differentiableAt hψ_diff] with a ha
    rwa [hψ_0, sub_zero] at ha
  have hω_band : ∀ᶠ a in 𝓝 0, ω_c / 2 ≤ ω_fam a ∧ ω_fam a ≤ 2 * ω_c :=
    (hω_diff.continuousAt.tendsto.mono_right (le_of_eq (by rw [hω_0]))).eventually
      (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.1 (hω_lip_ev.and (hψ_lip_ev.and hω_band))
  let a_c : ℝ := min a₁ (r₂ / 2)
  have ha_c_pos : 0 < a_c := lt_min ha₁_pos (half_pos hr₂_pos)
  have h_le_band : ∀ a : ℝ, |a| ≤ a_c →
      |a| ≤ a₁ ∧ |ω_fam a - ω_c| ≤ L_ω * |a| ∧ ‖ψ_LC a‖ ≤ L_ψ * |a| ∧
        ω_c / 2 ≤ ω_fam a ∧ ω_fam a ≤ 2 * ω_c ∧
        Phib V₁ V₂ m c (a • nub1 κ m c + (ψ_LC a).1) (ω_fam a) = 0 := by
    intro a ha
    have ha1 : |a| ≤ a₁ := ha.trans (min_le_left _ _)
    have har : a ∈ Metric.ball (0 : ℝ) r₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [ha.trans (min_le_right _ _)]
    obtain ⟨h1, h2, h3, h4⟩ := hr₂ har
    exact ⟨ha1, h1, h2, h3, h4, (hΓ_ev a ha1).2.2⟩
  let R_in : ℝ := 2 * (‖nub1 (s := 2) κ m c‖ + L_ψ) * a_c
  obtain ⟨C_nl, _, hnl⟩ := norm_forceNonlinear_le le_rfl hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' R_in
  let C_inv : ℝ := ‖(linLEquiv hκ hm hhet hc).symm.toContinuousLinearMap‖
  let C_L : ℝ := c ^ 2 * (2 * ω_c + ω_c) * max 1 |m| + (1 + |κ|)
  let B₀ : ℝ := C_inv * (C_L * L_ω * (‖nub1 (s := 2) κ m c‖ + L_ψ) +
    2 * C_nl * (2 * (‖nub1 (s := 2) κ m c‖ + L_ψ)) ^ 2)
  let R_quad : ℝ := max 1 (max B₀ L_ω)
  have hR_quad_pos : 0 < R_quad := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hψ_quad : ∀ a : ℝ, |a| ≤ a_c → ‖ψ_LC a‖ ≤ R_quad * a ^ 2 := by
    intro a ha
    obtain ⟨_, hω_lip, hψ_lip, hω_lo, hω_hi, hPhib⟩ := h_le_band a ha
    have hω_nn : 0 ≤ ω_fam a := by linarith
    have hlin_eq : linL 0 2 (by norm_num) κ m c ω_c (ψ_LC a).1 =
        -(linL 0 2 (by norm_num) κ m c (ω_fam a) - linL 0 2 (by norm_num) κ m c ω_c)
            (a • nub1 κ m c + (ψ_LC a).1) +
          DeltaMinus (ω_fam a) (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
            (forceNonlinear (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ κ
              (DeltaPlus (ω_fam a) (a • nub1 κ m c + (ψ_LC a).1)))) := by
      have hP := Phib_eq_linL_sub V₁ V₂ κ m c (a • nub1 κ m c + (ψ_LC a).1) (ω_fam a)
      rw [hPhib] at hP
      have hsub : linL 0 2 (by norm_num) κ m c (ω_fam a) (a • nub1 κ m c + (ψ_LC a).1) =
          DeltaMinus (ω_fam a) (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
            (forceNonlinear (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ κ
              (DeltaPlus (ω_fam a) (a • nub1 κ m c + (ψ_LC a).1)))) := sub_eq_zero.1 hP.symm
      have hL0 : linL 0 2 (by norm_num) κ m c ω_c (a • nub1 κ m c + (ψ_LC a).1) =
          linL 0 2 (by norm_num) κ m c ω_c (ψ_LC a).1 := by
        rw [map_add, map_smul, linL_nub1, smul_zero, zero_add]
      rw [← hL0, ← hsub]; simp only [sub_apply]; abel
    have hψ_mem_eq : ψ_LC a = (linLEquiv hκ hm hhet hc).symm
        ⟨linL 0 2 (by norm_num) κ m c ω_c (ψ_LC a).1, linL_mem_YcInfty κ m c (ψ_LC a).1⟩ := by
      have he : linLEquiv hκ hm hhet hc (ψ_LC a) =
          ⟨linL 0 2 (by norm_num) κ m c ω_c (ψ_LC a).1, linL_mem_YcInfty κ m c (ψ_LC a).1⟩ :=
        Subtype.ext (coe_linLEquiv_apply hκ hm hhet hc (ψ_LC a))
      rw [← he, ContinuousLinearEquiv.symm_apply_apply]
    have hφ_bd :
        ‖a • nub1 (s := 2) κ m c + (ψ_LC a).1‖ ≤ (‖nub1 (s := 2) κ m c‖ + L_ψ) * |a| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |a| * ‖nub1 (s := 2) κ m c‖ + ‖(ψ_LC a).1‖
          ≤ |a| * ‖nub1 (s := 2) κ m c‖ + L_ψ * |a| := add_le_add le_rfl hψ_lip
        _ = (‖nub1 (s := 2) κ m c‖ + L_ψ) * |a| := by ring
    have hdp_bd : ‖DeltaPlus (ω_fam a) (a • nub1 κ m c + (ψ_LC a).1)‖ ≤ R_in :=
      (norm_DeltaPlus_le _ _).trans <| calc 2 * ‖a • nub1 (s := 2) κ m c + (ψ_LC a).1‖
          ≤ 2 * ((‖nub1 (s := 2) κ m c‖ + L_ψ) * |a|) := mul_le_mul_of_nonneg_left hφ_bd zero_le_two
        _ ≤ 2 * ((‖nub1 (s := 2) κ m c‖ + L_ψ) * a_c) := by gcongr
        _ = R_in := by ring
    have ht1 : ‖-(linL 0 2 (by norm_num) κ m c (ω_fam a) - linL 0 2 (by norm_num) κ m c ω_c)
        (a • nub1 κ m c + (ψ_LC a).1)‖ ≤ C_L * L_ω * (‖nub1 (s := 2) κ m c‖ + L_ψ) * a ^ 2 := by
      rw [norm_neg]
      have hL_lip := norm_linL_sub_le (by norm_num : (0 : ℝ) + 2 ≤ 2) κ m c (ω_fam a) ω_c
      have hCL : c ^ 2 * (|ω_fam a| + |ω_c|) * max 1 |m| + (1 + |κ|) ≤ C_L := by
        rw [abs_of_nonneg hω_nn, abs_of_pos hωc_pos]; dsimp [C_L]; gcongr
      calc _ ≤ ‖linL 0 2 (by norm_num) κ m c (ω_fam a) - linL 0 2 (by norm_num) κ m c ω_c‖ *
              ‖a • nub1 (s := 2) κ m c + (ψ_LC a).1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C_L * |ω_fam a - ω_c|) * ((‖nub1 (s := 2) κ m c‖ + L_ψ) * |a|) :=
            mul_le_mul (hL_lip.trans (mul_le_mul_of_nonneg_right hCL (abs_nonneg _)))
              hφ_bd (norm_nonneg _) (by positivity)
        _ ≤ (C_L * (L_ω * |a|)) * ((‖nub1 (s := 2) κ m c‖ + L_ψ) * |a|) := by gcongr
        _ = _ := by rw [← sq_abs a]; ring
    have ht2 : ‖DeltaMinus (ω_fam a) (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (forceNonlinear (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ κ
            (DeltaPlus (ω_fam a) (a • nub1 κ m c + (ψ_LC a).1))))‖ ≤
        2 * C_nl * (2 * (‖nub1 (s := 2) κ m c‖ + L_ψ)) ^ 2 * a ^ 2 := by
      have hnl_a := hnl _ hdp_bd
      have h2dp : ‖DeltaPlus (ω_fam a) (a • nub1 (s := 2) κ m c + (ψ_LC a).1)‖ ≤
          2 * (‖nub1 (s := 2) κ m c‖ + L_ψ) * |a| :=
        (norm_DeltaPlus_le _ _).trans ((mul_le_mul_of_nonneg_left hφ_bd zero_le_two).trans_eq
          (by ring))
      calc _ ≤ 2 * ‖pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
              (forceNonlinear (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ κ
                (DeltaPlus (ω_fam a) (a • nub1 κ m c + (ψ_LC a).1)))‖ := norm_DeltaMinus_le _ _
        _ ≤ 2 * ‖forceNonlinear (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ κ
              (DeltaPlus (ω_fam a) (a • nub1 κ m c + (ψ_LC a).1))‖ :=
            mul_le_mul_of_nonneg_left (norm_pairInclusion_le _ _) zero_le_two
        _ ≤ 2 * (C_nl * ‖DeltaPlus (ω_fam a) (a • nub1 (s := 2) κ m c + (ψ_LC a).1)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnl_a zero_le_two
        _ ≤ 2 * (C_nl * (2 * (‖nub1 (s := 2) κ m c‖ + L_ψ) * |a|) ^ 2) := by gcongr
        _ = _ := by rw [mul_pow, sq_abs a]; ring
    have hnorm_lin : ‖linL 0 2 (by norm_num) κ m c ω_c (ψ_LC a).1‖ ≤
        (C_L * L_ω * (‖nub1 (s := 2) κ m c‖ + L_ψ) +
          2 * C_nl * (2 * (‖nub1 (s := 2) κ m c‖ + L_ψ)) ^ 2) * a ^ 2 := by
      rw [hlin_eq]; exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
    have hψ_le_B₀ : ‖ψ_LC a‖ ≤ B₀ * a ^ 2 := by
      conv_lhs => rw [hψ_mem_eq]
      calc ‖(linLEquiv hκ hm hhet hc).symm
              ⟨linL 0 2 (by norm_num) κ m c ω_c (ψ_LC a).1, linL_mem_YcInfty κ m c (ψ_LC a).1⟩‖
          ≤ C_inv * ‖(⟨linL 0 2 (by norm_num) κ m c ω_c (ψ_LC a).1,
              linL_mem_YcInfty κ m c (ψ_LC a).1⟩ : YcInfty κ m c)‖ :=
            (linLEquiv hκ hm hhet hc).symm.toContinuousLinearMap.le_opNorm _
        _ ≤ C_inv * _ := mul_le_mul_of_nonneg_left hnorm_lin (norm_nonneg _)
        _ = B₀ * a ^ 2 := by dsimp [B₀]; ring
    exact hψ_le_B₀.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg a))
  let ψ_sub : ℝ → XcInfty κ m c := fun a ↦ if a = 0 then 0 else (a ^ 2)⁻¹ • ψ_LC a
  let ψ_fam : ℝ → SobolevPair 2 := fun a ↦ (ψ_sub a).1
  let ξ_fam : ℝ → ℝ := fun a ↦ if a = 0 then deriv ω_fam 0 else (ω_fam a - ω_c) / a
  have hψ_fam_bd : ∀ a : ℝ, |a| ≤ a_c → ‖ψ_fam a‖ ≤ R_quad := fun a ha ↦ by
    rcases eq_or_ne a 0 with rfl | ha_ne
    · simp [ψ_fam, ψ_sub, hR_quad_pos.le]
    · simp only [ψ_fam, ψ_sub, ha_ne, ↓reduceIte, SetLike.val_smul, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_pow, sq_abs]
      calc (a ^ 2)⁻¹ * ‖(ψ_LC a).1‖
          ≤ (a ^ 2)⁻¹ * (R_quad * a ^ 2) := mul_le_mul_of_nonneg_left (hψ_quad a ha) (by positivity)
        _ = R_quad := by field_simp [ha_ne]
  have hω_exp : ∀ a : ℝ, ω_fam a = ω_c + a * ξ_fam a := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha_ne
    · simp [hω_0]
    · simp only [ξ_fam, ha_ne, ↓reduceIte]; field_simp [ha_ne]; ring
  have hξ_bd : ∀ a : ℝ, |a| ≤ a_c → |ξ_fam a| ≤ R_quad := fun a ha ↦ by
    rcases eq_or_ne a 0 with rfl | ha_ne
    · simp only [ξ_fam, ↓reduceIte]
      have : |deriv ω_fam 0| ≤ L_ω := by dsimp [L_ω]; linarith
      exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
    · simp only [ξ_fam, ha_ne, ↓reduceIte, abs_div]
      calc |ω_fam a - ω_c| / |a|
          ≤ (L_ω * |a|) / |a| := div_le_div_of_nonneg_right (h_le_band a ha).2.1 (abs_nonneg _)
        _ = L_ω := by field_simp [abs_ne_zero.2 ha_ne]
        _ ≤ R_quad := (le_max_right _ _).trans (le_max_right _ _)
  have hlift : ∀ (r : ℝ) (hr : 0 ≤ r), ∃ C_r > 0, ∀ a : ℝ, |a| ≤ a_c →
      ∃ ψ_r : SobolevPair r,
        pairInclusion hr ψ_r = pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (ψ_fam a) ∧
          ‖ψ_r‖ ≤ C_r := by
    intro r hr; let n : ℕ := Nat.ceil r
    have hr_le : r ≤ ((2 * n + 2 : ℕ) : ℝ) := by
      have : r ≤ (n : ℝ) := Nat.le_ceil r
      push_cast; linarith
    obtain ⟨C_n, hCn_pos, hboot⟩ := exists_norm_scaled_lift_le hκ hm hhet hV₁ hV₂ hV₁' hV₂'
      hV₁'' hV₂'' (c_min := |c|) (c_max := |c|) (ω_min := ω_c / 2) (ω_max := 2 * ω_c)
      (A_max := a_c) (R := R_quad) ((Real.sqrt_nonneg _).trans_lt hc) le_rfl
      (by linarith) (by linarith) hc ha_c_pos hR_quad_pos n
    refine ⟨C_n, hCn_pos, fun a ha ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha_ne
    · exact ⟨0, by simp [ψ_fam, ψ_sub], by simp [hCn_pos.le]⟩
    · obtain ⟨_, hω_lip, _, hω_lo, hω_hi, hPhib⟩ := h_le_band a ha
      have hPhib' : Phib V₁ V₂ m c (a • (nub1 κ m c + a • ψ_fam a)) (ω_fam a) = 0 := by
        simp only [ψ_fam, ψ_sub, ha_ne, ↓reduceIte, SetLike.val_smul, smul_add, smul_smul]
        rw [show a * (a * (a ^ 2)⁻¹) = 1 by field_simp [ha_ne], one_smul]; exact hPhib
      have hω_lip' : |ω_fam a - ω_c| ≤ R_quad * |a| :=
        hω_lip.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg a))
      obtain ⟨ψ_n, hψn_inc, hψn_norm⟩ := hboot le_rfl le_rfl (hω_lo.trans (le_abs_self _))
        (by rw [abs_of_nonneg (by linarith)]; exact hω_hi) ha_ne ha (hψ_fam_bd a ha) hω_lip' hPhib'
      refine ⟨pairInclusion hr_le ψ_n, ?_, (norm_pairInclusion_le hr_le ψ_n).trans hψn_norm⟩
      rw [pairInclusion_pairInclusion hr hr_le,
        ← pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (by push_cast; linarith : (2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ)) ψ_n, hψn_inc]
  refine ⟨a_c, ha_c_pos, ω_fam, ξ_fam, ψ_fam, fun a ha ↦ ?_, ⟨R_quad, hR_quad_pos, hξ_bd⟩, hlift⟩
  have hsmooth :
      ContDiff ℝ (⊤ : ℕ∞) (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ_fam a)) := by
    refine contDiff_infty_evalSobolevPair (ψ_fam a) fun n ↦ ?_
    obtain ⟨_, _, hC⟩ := hlift ((n : ℝ) + 2) (by positivity)
    obtain ⟨ψ_n, hψn_inc, _⟩ := hC a ha
    exact ⟨ψ_n, pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2)
      (by rwa [pairInclusion_pairInclusion])⟩
  have hPhib_sol : Phib V₁ V₂ m c (a • nub1 κ m c + a ^ 2 • ψ_fam a) (ω_fam a) = 0 := by
    rcases eq_or_ne a 0 with rfl | ha_ne
    · simpa [ψ_fam, ψ_sub] using Phib_zero hV₁' hV₂' m c (ω_fam 0)
    · simp only [ψ_fam, ψ_sub, ha_ne, ↓reduceIte, SetLike.val_smul, smul_smul]
      rw [mul_inv_cancel₀ (pow_ne_zero 2 ha_ne), one_smul]; exact (h_le_band a ha).2.2.2.2.2
  have htw_eq : (fun X : ℝ ↦
      a • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (nub1 κ m c) (ω_fam a * X) +
        a ^ 2 • evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) (ψ_fam a) (ω_fam a * X)) =
      fun X : ℝ ↦ evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
        (a • nub1 κ m c + a ^ 2 • ψ_fam a) (ω_fam a * X) := by ext X <;> simp
  have hc_ne : c ≠ 0 := abs_pos.1 ((Real.sqrt_nonneg _).trans_lt hc)
  have hω_ne : ω_fam a ≠ 0 := by linarith [(h_le_band a ha).2.2.2.1]
  obtain ⟨_, htw, hlat⟩ := phib_solution_smooth_travelingWave hV₁ hV₂ hm.ne' hc_ne hω_ne
    (a • nub1 κ m c + a ^ 2 • ψ_fam a) hPhib_sol
  rw [← htw_eq] at htw hlat
  exact ⟨hsmooth, fun x ↦ evalSobolevPair_periodic _ _ x, htw, hlat, (ψ_sub a).2,
    ((mem_XcInfty_iff κ m c _).1 (ψ_sub a).2).2.1, hω_exp a⟩

end MainTheoremProof2

end Papers.arxiv_2412_17733
