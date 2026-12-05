module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3DiscreteActions

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Section 3 (Part III-B3a): One-Step Laplace Upper Bound

This module establishes the one-step Laplace upper propagation estimate `laplace_step_upper`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

/-- One-step Laplace upper bound preserving polynomial-exponential decay `(1 + x)^r exp(-U / 2ε)`
with `r ↦ r + 1` and factor `C_fac` independent of `ε ∈ (0, 1)`, `x ≥ 0`, `A_pre`, `C_w`. -/
theorem laplace_step_upper {β Δt L₀ C₀ : ℝ} (hΔt : 0 < Δt) (hL₀ : 0 ≤ L₀)
    {U_prev : ℝ → ℝ}
    (hLip : ∀ y₁ ≥ 0, ∀ y₂ ≥ 0, |U_prev y₁ - U_prev y₂| ≤ L₀ * |y₁ - y₂|)
    (hLow : ∀ y ≥ 0, -C₀ - L₀ * y ≤ U_prev y) (r : ℕ) :
    ∃ C_fac > 0, ∀ {ε A_pre C_w : ℝ} {K : ℝ → ℝ → ℝ} {w_prev : ℝ → ℝ},
      ε ∈ Ioo 0 1 → 0 ≤ A_pre → 0 ≤ C_w →
      (∀ y ≥ 0, 0 ≤ w_prev y ∧
        w_prev y ≤ C_w * (1 + y) ^ r * Real.exp (-U_prev y / (2 * ε))) →
      (∀ x ≥ 0, ∀ y ≥ 0, 0 ≤ K x y ∧
        K x y ≤ A_pre * Real.exp (-constCombinedAction β x y Δt / (2 * ε))) →
      (∀ x ≥ 0, ContinuousOn (K x) (Ici 0)) →
      ContinuousOn w_prev (Ici 0) →
      ∀ x ≥ 0,
        IntegrableOn (fun y ↦ K x y * w_prev y) (Ioi 0) volume ∧
        ∫ y in Ioi (0 : ℝ), K x y * w_prev y ≤
          C_fac * A_pre * C_w * (1 + x) ^ (r + 1) *
            Real.exp (-discreteActionStep β Δt U_prev x / (2 * ε)) := by
  set R₀ := 4 * L₀ * Δt + 2 * posPart β * Δt + 1
  have hR₀_ge1 : 1 ≤ R₀ := by
    dsimp [R₀]; linarith [mul_nonneg hL₀ hΔt.le, mul_nonneg (posPart_nonneg β) hΔt.le]
  set b : ℝ := 1 / (16 * Δt); have hb_pos : 0 < b := by dsimp [b]; positivity
  set tailBase : ℝ → ℝ :=
    (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ u ^ (r : ℝ) * Real.exp (-b * u ^ 2))
  have htail_int : Integrable tailBase volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_rpow_mul_exp_neg_mul_sq hb_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) r] : (-1 : ℝ) < (r : ℝ)))
  have htail_nn : ∀ u : ℝ, 0 ≤ tailBase u := fun u ↦ by
    dsimp [tailBase]
    exact indicator_nonneg (fun y (hy : 0 < y) ↦
      mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le) u
  set I_tail := ∫ u : ℝ, tailBase u; have hI_tail_nn : 0 ≤ I_tail := integral_nonneg htail_nn
  set C_fac := (1 + R₀) ^ (r + 1) + 2 ^ r * I_tail + 1
  refine ⟨C_fac, by dsimp [C_fac]; positivity,
    fun {ε A_pre C_w K w_prev} hε hA hCw hw hK hK_cont hw_cont x hx ↦ ?_⟩
  have hε0 : 0 < ε := hε.1; have hε1 : ε < 1 := hε.2
  have hBdd := (discreteActionStep_bddBelow_and_lip (β := β) hΔt hL₀ hLip hLow).1 x hx
  set U_new := discreteActionStep β Δt U_prev x
  have hU_le_y : ∀ y ≥ 0, U_new ≤ constCombinedAction β x y Δt + U_prev y := fun y hy ↦ by
    dsimp [U_new]; rw [discreteActionStep_def]; exact csInf_le hBdd ⟨y, hy, rfl⟩
  have hgap : ∀ y ≥ x + R₀, (y - x) ^ 2 / (8 * Δt) ≤
      (constCombinedAction β x y Δt + U_prev y) - U_new := fun y hy_ge ↦ by
    have hy0 : 0 ≤ y := by linarith
    have h4L_nn : 0 ≤ 4 * L₀ * Δt := by positivity
    have h2bp_nn : 0 ≤ 2 * posPart β * Δt :=
      mul_nonneg (mul_nonneg zero_le_two (posPart_nonneg β)) hΔt.le
    have hU_le_Ux : U_new ≤ U_prev x := by
      have hQ : constCombinedAction β x x Δt ≤ 0 := by
        rw [constCombinedAction_def, interiorAction_def, sub_self, zero_pow two_ne_zero, zero_div]
        exact min_le_left _ _
      linarith [hU_le_y x hx]
    have hLip_y := (abs_le.mp (hLip x hx y hy0)).2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hLip_y
    have hcoerc := constCombinedAction_coercive β hx hy0 hΔt
    have hA_gap : (y - x) ^ 2 / (8 * Δt) ≤ (x - y) ^ 2 / (2 * Δt) - L₀ * (y - x) := by
      have h1 : 4 * L₀ * Δt ≤ y - x := by dsimp [R₀] at hy_ge; linarith [h2bp_nn]
      have h2 : L₀ * (y - x) ≤ (y - x) ^ 2 / (4 * Δt) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [show 0 ≤ y - x by linarith [h1, h4L_nn]]
      have h3 : (y - x) ^ 2 / (8 * Δt) ≤ (y - x) ^ 2 / (4 * Δt) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]
      linarith [show (y - x) ^ 2 / (2 * Δt) =
        (y - x) ^ 2 / (4 * Δt) + (y - x) ^ 2 / (4 * Δt) by ring]
    have hB_gap : (y - x) ^ 2 / (8 * Δt) ≤
        -((posPart β) ^ 2 / 2) * Δt + y ^ 2 / (2 * Δt) + x ^ 2 / (2 * Δt) - L₀ * (y - x) := by
      have h4L : 4 * L₀ * Δt ≤ y := by dsimp [R₀] at hy_ge; linarith [h2bp_nn]
      have h2b : 2 * posPart β * Δt ≤ y := by dsimp [R₀] at hy_ge; linarith [h4L_nn]
      have hLy : L₀ * y ≤ y ^ 2 / (4 * Δt) := by rw [le_div_iff₀ (by positivity)]; nlinarith [hy0]
      have hbp : (posPart β) ^ 2 / 2 * Δt ≤ y ^ 2 / (8 * Δt) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [(sq_le_sq₀ h2bp_nn hy0).mpr h2b,
          show (2 * posPart β * Δt) ^ 2 = 4 * (posPart β) ^ 2 * Δt ^ 2 by ring]
      have hyx_sq : (y - x) ^ 2 / (8 * Δt) ≤ y ^ 2 / (8 * Δt) :=
        div_le_div_of_nonneg_right ((sq_le_sq₀ (by linarith) hy0).mpr (by linarith)) (by positivity)
      linarith [mul_nonneg hL₀ hx, show 0 ≤ x ^ 2 / (2 * Δt) by positivity,
        show y ^ 2 / (2 * Δt) = y ^ 2 / (4 * Δt) + y ^ 2 / (8 * Δt) + y ^ 2 / (8 * Δt) by ring]
    rcases le_total ((x - y) ^ 2 / (2 * Δt))
        (-((posPart β) ^ 2 / 2) * Δt + y ^ 2 / (2 * Δt) + x ^ 2 / (2 * Δt)) with h | h
    · rw [min_eq_left h] at hcoerc; linarith
    · rw [min_eq_right h] at hcoerc; linarith
  set E_new := Real.exp (-U_new / (2 * ε))
  have hE_new_nn : 0 ≤ E_new := (Real.exp_pos _).le
  have hpt_main : ∀ y ≥ 0, 0 ≤ K x y * w_prev y ∧
      K x y * w_prev y ≤ A_pre * C_w * (1 + y) ^ r *
        Real.exp (-(constCombinedAction β x y Δt + U_prev y) / (2 * ε)) := fun y hy ↦ by
    obtain ⟨hK_nn, hK_up⟩ := hK x hx y hy; obtain ⟨hw_nn, hw_up⟩ := hw y hy
    refine ⟨mul_nonneg hK_nn hw_nn, (mul_le_mul hK_up hw_up hw_nn
      (mul_nonneg hA (Real.exp_pos _).le)).trans_eq ?_⟩
    calc (A_pre * Real.exp (-constCombinedAction β x y Δt / (2 * ε))) *
          (C_w * (1 + y) ^ r * Real.exp (-U_prev y / (2 * ε)))
        = A_pre * C_w * (1 + y) ^ r * (Real.exp (-constCombinedAction β x y Δt / (2 * ε)) *
            Real.exp (-U_prev y / (2 * ε))) := by ring
      _ = A_pre * C_w * (1 + y) ^ r *
            Real.exp (-(constCombinedAction β x y Δt + U_prev y) / (2 * ε)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hpt_Ioc : ∀ y ∈ Ioc 0 (x + R₀),
      K x y * w_prev y ≤ A_pre * C_w * (1 + R₀) ^ r * (1 + x) ^ r * E_new := fun y ⟨hy0, hy_le⟩ ↦ by
    have hexp_le : Real.exp (-(constCombinedAction β x y Δt + U_prev y) / (2 * ε)) ≤ E_new :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (hU_le_y y hy0.le)) (by positivity))
    have hpow : (1 + y) ^ r ≤ (1 + R₀) ^ r * (1 + x) ^ r := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) r
    have hpre : 0 ≤ A_pre * C_w := mul_nonneg hA hCw
    linarith [(hpt_main y hy0.le).2, mul_le_mul (mul_le_mul_of_nonneg_left hpow hpre) hexp_le
      (Real.exp_pos _).le (mul_nonneg hpre (by positivity))]
  have hpt_Ioi : ∀ y ∈ Ioi (x + R₀), K x y * w_prev y ≤
      (A_pre * C_w * (1 + x) ^ (r + 1) * E_new * 2 ^ r) * tailBase (y - x) := fun y hy_gt ↦ by
    have hy_ge : x + R₀ ≤ y := hy_gt.le; have hy0 : 0 ≤ y := by linarith
    have hyx_nn : 0 ≤ y - x := by linarith
    have h1 : (1 + y) ^ r ≤ ((1 + x) * (2 * (y - x))) ^ r :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) r
    rw [mul_pow, mul_pow] at h1
    have hpow : (1 + y) ^ r ≤ (1 + x) ^ (r + 1) * (2 ^ r * (y - x) ^ r) :=
      le_trans h1 (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ r)) (by positivity))
    have hexp_le : Real.exp (-(constCombinedAction β x y Δt + U_prev y) / (2 * ε)) ≤
        E_new * Real.exp (-b * (y - x) ^ 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1_e : -(constCombinedAction β x y Δt + U_prev y) / (2 * ε) ≤
          -U_new / (2 * ε) - ((y - x) ^ 2 / (8 * Δt)) / (2 * ε) := by
        have h_div := div_le_div_of_nonneg_right (neg_le_neg (hgap y hy_ge))
          (by positivity : 0 ≤ 2 * ε)
        rw [show -(constCombinedAction β x y Δt + U_prev y - U_new) / (2 * ε) =
          -(constCombinedAction β x y Δt + U_prev y) / (2 * ε) - (-U_new / (2 * ε)) by ring,
          show -((y - x) ^ 2 / (8 * Δt)) / (2 * ε) =
          -((y - x) ^ 2 / (8 * Δt) / (2 * ε)) by ring] at h_div
        linarith
      have h2_e : b * (y - x) ^ 2 ≤ ((y - x) ^ 2 / (8 * Δt)) / (2 * ε) := by
        dsimp [b]
        rw [show (y - x) ^ 2 / (8 * Δt) / (2 * ε) = (1 / (16 * Δt) * (y - x) ^ 2) / ε by ring]
        exact le_div_self (by positivity) hε0 hε1.le
      linarith
    have htail_eq : tailBase (y - x) = (y - x) ^ r * Real.exp (-b * (y - x) ^ 2) := by
      dsimp [tailBase]; rw [indicator_of_mem (by linarith : (0 : ℝ) < y - x), Real.rpow_natCast]
    have hpre : 0 ≤ A_pre * C_w := mul_nonneg hA hCw
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hpow hpre) hexp_le
      (Real.exp_pos _).le (mul_nonneg hpre (by positivity))
    rw [htail_eq]
    linarith [(hpt_main y hy0).2, show A_pre * C_w * ((1 + x) ^ (r + 1) * (2 ^ r * (y - x) ^ r)) *
      (E_new * Real.exp (-b * (y - x) ^ 2)) =
      (A_pre * C_w * (1 + x) ^ (r + 1) * E_new * 2 ^ r) *
        ((y - x) ^ r * Real.exp (-b * (y - x) ^ 2)) by ring]
  have hmeas_Ioi : AEStronglyMeasurable (fun y ↦ K x y * w_prev y) (volume.restrict (Ioi 0)) :=
    (((hK_cont x hx).mono Ioi_subset_Ici_self).mul
      (hw_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  have hmeas_Ioc : AEStronglyMeasurable (fun y ↦ K x y * w_prev y)
      (volume.restrict (Ioc 0 (x + R₀))) := hmeas_Ioi.mono_set Ioc_subset_Ioi_self
  have hmeas_tail : AEStronglyMeasurable (fun y ↦ K x y * w_prev y)
      (volume.restrict (Ioi (x + R₀))) := hmeas_Ioi.mono_set (Ioi_subset_Ioi (by linarith))
  have hint_Ioc : IntegrableOn (fun y ↦ K x y * w_prev y) (Ioc 0 (x + R₀)) volume := by
    refine Integrable.mono' (integrableOn_const
      (C := A_pre * C_w * (1 + R₀) ^ r * (1 + x) ^ r * E_new)
      (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)) hmeas_Ioc ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (hpt_main y hy.1.le).1]; exact hpt_Ioc y hy
  have hint_tail_shift : IntegrableOn (fun y ↦ (A_pre * C_w * (1 + x) ^ (r + 1) * E_new * 2 ^ r) *
      tailBase (y - x)) (Ioi (x + R₀)) volume :=
    ((htail_int.comp_sub_right x).const_mul _).integrableOn
  have hint_Ioi_tail : IntegrableOn (fun y ↦ K x y * w_prev y) (Ioi (x + R₀)) volume := by
    refine Integrable.mono' hint_tail_shift hmeas_tail ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : x + R₀ < y)
    rw [Real.norm_of_nonneg (hpt_main y (by linarith)).1]; exact hpt_Ioi y hy
  refine ⟨Ioc_union_Ioi_eq_Ioi (by linarith : 0 ≤ x + R₀) ▸ hint_Ioc.union hint_Ioi_tail, ?_⟩
  have hsplit : (∫ y in Ioi (0 : ℝ), K x y * w_prev y) =
      (∫ y in Ioc 0 (x + R₀), K x y * w_prev y) + (∫ y in Ioi (x + R₀), K x y * w_prev y) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : 0 ≤ x + R₀),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi_tail]
  have hbound1 : (∫ y in Ioc 0 (x + R₀), K x y * w_prev y) ≤
      (1 + R₀) ^ (r + 1) * A_pre * C_w * (1 + x) ^ (r + 1) * E_new := by
    have h1 : (∫ y in Ioc 0 (x + R₀), K x y * w_prev y) ≤
        ∫ _ in Ioc 0 (x + R₀), A_pre * C_w * (1 + R₀) ^ r * (1 + x) ^ r * E_new := by
      refine integral_mono_ae hint_Ioc
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy; exact hpt_Ioc y hy
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), sub_zero, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right (by nlinarith : x + R₀ ≤ (1 + R₀) * (1 + x))
      (by positivity : 0 ≤ A_pre * C_w * (1 + R₀) ^ r * (1 + x) ^ r * E_new)
    linarith [show ((1 + R₀) * (1 + x)) * (A_pre * C_w * (1 + R₀) ^ r * (1 + x) ^ r * E_new) =
      (1 + R₀) ^ (r + 1) * A_pre * C_w * (1 + x) ^ (r + 1) * E_new by ring]
  have hbound2 : (∫ y in Ioi (x + R₀), K x y * w_prev y) ≤
      (2 ^ r * I_tail) * A_pre * C_w * (1 + x) ^ (r + 1) * E_new := by
    have h1 : (∫ y in Ioi (x + R₀), K x y * w_prev y) ≤
        ∫ y in Ioi (x + R₀),
          (A_pre * C_w * (1 + x) ^ (r + 1) * E_new * 2 ^ r) * tailBase (y - x) := by
      refine integral_mono_ae hint_Ioi_tail hint_tail_shift ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact hpt_Ioi y hy
    rw [integral_const_mul] at h1
    have h3 : (∫ y in Ioi (x + R₀), tailBase (y - x)) ≤ I_tail :=
      (setIntegral_le_integral (htail_int.comp_sub_right x)
        (ae_of_all _ fun y ↦ htail_nn (y - x))).trans_eq (integral_sub_right_eq_self tailBase x)
    have hmul := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ A_pre * C_w * (1 + x) ^ (r + 1) * E_new * 2 ^ r)
    linarith [show (A_pre * C_w * (1 + x) ^ (r + 1) * E_new * 2 ^ r) * I_tail =
      (2 ^ r * I_tail) * A_pre * C_w * (1 + x) ^ (r + 1) * E_new by ring]
  rw [hsplit]; dsimp [C_fac]
  nlinarith [show 0 ≤ A_pre * C_w * (1 + x) ^ (r + 1) * E_new by positivity]

end Papers.arxiv_2408_08748
