module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.CircularSetup
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Complex.Basic

import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circular Critical Points of the $h$-Averaged System (`\ref{thm:origin_average}`)

Linear stability classification, real-analyticity, quadratic expansion, and main Theorem
`\ref{thm:origin_average}` for the circular equilibrium `(0, 0)` of the $h$-averaged Poincaré
system in `arXiv:2405.14593v1` (compiled `Averaged.tex`, Sections 3.1 and 4.2).

## Main declarations

* `GammaMinus`, `GammaPlus`, `hatGammaMinus`, `hatGammaPlus`, `GammaMinus_div_eq`,
  `GammaPlus_div_eq`, `Icc_LMin_LMax_subset_Ioc_zero_LMax`, `GammaMinus_mem_Ioo`,
  `GammaPlus_mem_Ioo`, `GammaMinus_lt_GammaPlus`: critical angular momentum curves.
* `originJac_det_pos_of_center`, `origin_saddle_of_mem_Ioo`, `originJac_nilpotent_of_parabolic`:
  center, saddle (with Lyapunov instability), and parabolic/nilpotent regimes.
* `contDiffOn_hatGammaPlus`, `contDiffOn_hatGammaMinus`, `analyticOnNhd_hatGamma_Ioo`: real
  analyticity via the implicit function theorem.
* `hatGamma_quadratic_error`, `hatGamma_C0Paper_not_quadratic`, `thm_origin_average`:
  quadratic `\delta^2` expansion using the corrected derivative coefficient `C0True` and theorem
  `\ref{thm:origin_average}`.

## Notes

* In `(3.5)` (`Averaged.tex:1217`), the literal radicand `3 - 2m - 4m^2` (`C0Paper`)
  is strictly smaller than the true derivative radicand `3 - 2m - m^2` (`C0True`), so the
  quadratic expansion holds with `C0True` and fails for `C0Paper` at small `δ > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real Filter Set
open scoped ContDiff Topology

/-! ### Stability Classification, Smoothness, and Erratum Expansion -/

/-- Lower critical angular momentum curve `\Gamma_-(L) = L \sigma_-(L)`. -/
noncomputable def GammaMinus (L : ℝ) : ℝ := L * sigmaMinus L
/-- Upper critical angular momentum curve `\Gamma_+(L) = L \sigma_+(L)`. -/
noncomputable def GammaPlus (L : ℝ) : ℝ := L * sigmaPlus L
/-- Dimensionless lower bifurcation curve `\hat{\Gamma}_-(\delta) = \tilde{\sigma}_-(\delta)`. -/
noncomputable def hatGammaMinus (d : ℝ) : ℝ := tildeSigmaMinus d
/-- Dimensionless upper bifurcation curve `\hat{\Gamma}_+(\delta) = \tilde{\sigma}_+(\delta)`. -/
noncomputable def hatGammaPlus (d : ℝ) : ℝ := tildeSigmaPlus d

lemma GammaMinus_def (L : ℝ) : GammaMinus L = L * sigmaMinus L := rfl
lemma GammaPlus_def (L : ℝ) : GammaPlus L = L * sigmaPlus L := rfl
lemma hatGammaMinus_def (d : ℝ) : hatGammaMinus d = tildeSigmaMinus d := rfl
lemma hatGammaPlus_def (d : ℝ) : hatGammaPlus d = tildeSigmaPlus d := rfl

lemma GammaMinus_div_eq {L : ℝ} (hL : L ≠ 0) : GammaMinus L / L = hatGammaMinus (delta L) := by
  rw [GammaMinus_def, hatGammaMinus_def, sigmaMinus_def, mul_div_cancel_left₀ _ hL]

lemma GammaPlus_div_eq {L : ℝ} (hL : L ≠ 0) : GammaPlus L / L = hatGammaPlus (delta L) := by
  rw [GammaPlus_def, hatGammaPlus_def, sigmaPlus_def, mul_div_cancel_left₀ _ hL]

lemma Icc_LMin_LMax_subset_Ioc_zero_LMax : Set.Icc LMin LMax ⊆ Set.Ioc 0 LMax :=
  fun _ hL ↦ ⟨LMin_pos.trans_le hL.1, hL.2⟩

/-- Bounds `\Gamma_-(L) \in (0, L/2)` for `L \in (0, L_{\max}]`. -/
theorem GammaMinus_mem_Ioo {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    GammaMinus L ∈ Set.Ioo 0 (L / 2) := by
  have hm := sigmaMinus_mem_Ioo hL; rw [GammaMinus_def]
  exact ⟨mul_pos hL.1 hm.1, by nlinarith [hm.2, mResonance_bounds.2, hL.1]⟩

/-- Bounds `\Gamma_+(L) \in (0, L/2)` for `L \in (0, L_{\max}]`. -/
theorem GammaPlus_mem_Ioo {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    GammaPlus L ∈ Set.Ioo 0 (L / 2) := by
  have hm := sigmaPlus_mem_Ioo hL; rw [GammaPlus_def]
  exact ⟨mul_pos hL.1 (by linarith [hm.1, mResonance_pos]), by nlinarith [hm.2, hL.1]⟩

/-- Strict ordering `\Gamma_-(L) < \Gamma_+(L)` for `L \in (0, L_{\max}]`. -/
theorem GammaMinus_lt_GammaPlus {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    GammaMinus L < GammaPlus L := by
  rw [GammaMinus_def, GammaPlus_def]
  exact mul_lt_mul_of_pos_left (sigmaMinus_lt_sigmaPlus hL) hL.1

lemma Xxi_eq_div {L Γ : ℝ} (hL : 0 < L) :
    Xxi Γ L = (3 / 2 : ℝ) * L ^ 3 * calXPlus (Γ / L) L := by
  simpa [mul_div_cancel₀ _ hL.ne'] using Xxi_scaling (s := Γ / L) hL.le

lemma Xeta_eq_div {L Γ : ℝ} (hL : 0 < L) :
    Xeta Γ L = (3 / 2 : ℝ) * L ^ 3 * calXMinus (Γ / L) L := by
  simpa [mul_div_cancel₀ _ hL.ne'] using Xeta_scaling (s := Γ / L) hL.le

lemma Xxi_sign_of_lt {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ0 : 0 ≤ Γ) (hΓ : Γ < GammaPlus L) : 0 < Xxi Γ L := by
  have hs_lt : Γ / L < sigmaPlus L := by
    rw [div_lt_iff₀ hL.1]; simpa [GammaPlus_def, mul_comm] using hΓ
  have hm := sigmaPlus_mem_Ioo hL
  have hsp : sigmaPlus L ∈ Set.Icc 0 (1 / 2) :=
    ⟨by linarith [hm.1, mResonance_pos], by linarith [hm.2]⟩
  have hX := (calXPlus_eq_zero_iff hsp ⟨hL.1.le, hL.2⟩).mpr rfl
  have hlt := calXPlus_strictAntiOn L
    ⟨div_nonneg hΓ0 hL.1.le, hs_lt.le.trans (by linarith [hm.2])⟩ hsp hs_lt
  dsimp only at hlt; rw [Xxi_eq_div hL.1]
  exact mul_pos (mul_pos (by norm_num) (pow_pos hL.1 3)) (by linarith [hX])

lemma Xxi_sign_of_gt {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : GammaPlus L < Γ) (hΓ1 : Γ ≤ L / 2) : Xxi Γ L < 0 := by
  have hs_gt : sigmaPlus L < Γ / L := by
    rw [lt_div_iff₀ hL.1]; simpa [GammaPlus_def, mul_comm] using hΓ
  have hm := sigmaPlus_mem_Ioo hL
  have hsp : sigmaPlus L ∈ Set.Icc 0 (1 / 2) :=
    ⟨by linarith [hm.1, mResonance_pos], by linarith [hm.2]⟩
  have hX := (calXPlus_eq_zero_iff hsp ⟨hL.1.le, hL.2⟩).mpr rfl
  have hlt := calXPlus_strictAntiOn L hsp
    ⟨div_nonneg ((GammaPlus_mem_Ioo hL).1.le.trans hΓ.le) hL.1.le,
      (div_le_iff₀ hL.1).mpr (by linarith)⟩ hs_gt
  dsimp only at hlt; rw [Xxi_eq_div hL.1]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (pow_pos hL.1 3)) (by linarith [hX])

lemma Xeta_sign_of_lt {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ0 : 0 ≤ Γ) (hΓ : Γ < GammaMinus L) : 0 < Xeta Γ L := by
  have hs_lt : Γ / L < sigmaMinus L := by
    rw [div_lt_iff₀ hL.1]; simpa [GammaMinus_def, mul_comm] using hΓ
  have hm := sigmaMinus_mem_Ioo hL
  have hsm : sigmaMinus L ∈ Set.Icc 0 (1 / 2) := ⟨hm.1.le, by linarith [hm.2, mResonance_bounds.2]⟩
  have hX := (calXMinus_eq_zero_iff hsm ⟨hL.1.le, hL.2⟩).mpr rfl
  have hlt := calXMinus_strictAntiOn hL.1.le hL.2
    ⟨div_nonneg hΓ0 hL.1.le, hs_lt.le.trans hm.2.le⟩ ⟨hm.1.le, hm.2.le⟩ hs_lt
  dsimp only at hlt; rw [Xeta_eq_div hL.1]
  exact mul_pos (mul_pos (by norm_num) (pow_pos hL.1 3)) (by linarith [hX])

lemma Xeta_sign_of_gt {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : GammaMinus L < Γ) (hΓ1 : Γ ≤ L / 2) : Xeta Γ L < 0 := by
  have hm := sigmaMinus_mem_Ioo hL
  have hs_gt : sigmaMinus L < Γ / L := by
    rw [lt_div_iff₀ hL.1]; simpa [GammaMinus_def, mul_comm] using hΓ
  have hneg : calXMinus (Γ / L) L < 0 := by
    rcases le_or_gt (Γ / L) (mResonance / 2) with hle | hgt
    · have hX := (calXMinus_eq_zero_iff ⟨hm.1.le, by linarith [hm.2, mResonance_bounds.2]⟩
        ⟨hL.1.le, hL.2⟩).mpr rfl
      have hlt := calXMinus_strictAntiOn hL.1.le hL.2
        ⟨hm.1.le, hm.2.le⟩ ⟨hm.1.le.trans hs_gt.le, hle⟩ hs_gt
      dsimp only at hlt; linarith [hX]
    · exact calXMinus_neg_of_Ioc ⟨hgt, (div_le_iff₀ hL.1).mpr (by linarith)⟩
  rw [Xeta_eq_div hL.1]; exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (pow_pos hL.1 3)) hneg

private lemma Xxi_GammaPlus_eq_zero {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    Xxi (GammaPlus L) L = 0 := by
  have hm := sigmaPlus_mem_Ioo hL
  rw [GammaPlus_def, Xxi_scaling hL.1.le, (calXPlus_eq_zero_iff
    ⟨by linarith [hm.1, mResonance_pos], by linarith [hm.2]⟩ ⟨hL.1.le, hL.2⟩).mpr rfl, mul_zero]

private lemma Xeta_GammaMinus_eq_zero {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    Xeta (GammaMinus L) L = 0 := by
  have hm := sigmaMinus_mem_Ioo hL
  rw [GammaMinus_def, Xeta_scaling hL.1.le, (calXMinus_eq_zero_iff
    ⟨hm.1.le, by linarith [hm.2, mResonance_bounds.2]⟩ ⟨hL.1.le, hL.2⟩).mpr rfl, mul_zero]

/-- Center classification for `\Gamma \in (0, \Gamma_-(L)) \cup (\Gamma_+(L), L/2)`. -/
theorem originJac_det_pos_of_center {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ ∈ Set.Ioo 0 (GammaMinus L) ∪ Set.Ioo (GammaPlus L) (L / 2)) :
    0 < (originJac L Γ).det ∧ (originJac L Γ).trace = 0 ∧
      ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ μ : ℂ, ((originJac L Γ).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = Complex.I * (ω₀ : ℂ) ∨ μ = -Complex.I * (ω₀ : ℂ) := by
  have hg : 0 < gCirc L := by rw [gCirc_def]; positivity [rho0_pos, hL.1]
  have hdet : 0 < (originJac L Γ).det := by
    rw [originJac_det]; rcases hΓ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact mul_pos (mul_pos (sq_pos_of_pos hg)
        (Xxi_sign_of_lt hL h0.le (h1.trans (GammaMinus_lt_GammaPlus hL))))
        (Xeta_sign_of_lt hL h0.le h1)
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_pos hg)
        (Xxi_sign_of_gt hL h0 h1.le))
        (Xeta_sign_of_gt hL ((GammaMinus_lt_GammaPlus hL).trans h0) h1.le)
  refine ⟨hdet, originJac_trace L Γ, Real.sqrt (originJac L Γ).det, Real.sqrt_pos.mpr hdet, ?_⟩
  intro μ; set ω₀ : ℝ := Real.sqrt (originJac L Γ).det
  have hω : (ω₀ : ℂ) ^ 2 = ((originJac L Γ).det : ℂ) := by exact_mod_cast Real.sq_sqrt hdet.le
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, ← Matrix.trace_fin_two,
    ← Matrix.det_fin_two, originJac_trace, Complex.ofReal_zero, zero_mul, sub_zero,
    show μ ^ 2 + ((originJac L Γ).det : ℂ) =
      (μ - Complex.I * (ω₀ : ℂ)) * (μ - (-Complex.I * (ω₀ : ℂ))) by
      linear_combination -hω + (ω₀ : ℂ) ^ 2 * Complex.I_sq, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Saddle classification for `\Gamma \in (\Gamma_-(L), \Gamma_+(L))`: negative determinant,
positive real eigenvalue, and Lyapunov instability of `(0, 0)` under `calHAVField`. -/
theorem origin_saddle_of_mem_Ioo {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ ∈ Set.Ioo (GammaMinus L) (GammaPlus L)) :
    (originJac L Γ).det < 0 ∧
      (∃ lam : ℝ, 0 < lam ∧
        ODE.IsPlanarCharRoot (originJac L Γ 0 0) (originJac L Γ 0 1)
          (originJac L Γ 1 0) (originJac L Γ 1 1) lam) ∧
      ¬ ODE.IsLyapunovStable (calHAVField L Γ) (0, 0) := by
  have hΓ0 : 0 < Γ := (GammaMinus_mem_Ioo hL).1.trans hΓ.1
  have hΓ1 : Γ < L / 2 := hΓ.2.trans (GammaPlus_mem_Ioo hL).2
  have hg : 0 < gCirc L := by rw [gCirc_def]; positivity [rho0_pos, hL.1]
  have hdet : (originJac L Γ).det < 0 := by
    rw [originJac_det]
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hg) (Xxi_sign_of_lt hL hΓ0.le hΓ.2))
      (Xeta_sign_of_gt hL hΓ.1 hΓ1.le)
  obtain ⟨hfd, hc1⟩ := hasFDerivAt_calHAVField_zero hL.1 hΓ0.le hΓ1
  exact ⟨hdet, ODE.exists_pos_of_isPlanarCharRoot_of_det_neg (by
      simpa [Matrix.det_fin_two] using hdet),
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg (calHAVField_zero L Γ) hc1 hfd hdet⟩

/-- Parabolic / nilpotent classification at `\Gamma = \Gamma_-(L)` or `\Gamma = \Gamma_+(L)`. -/
theorem originJac_nilpotent_of_parabolic {L Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hΓ : Γ = GammaMinus L ∨ Γ = GammaPlus L) :
    (originJac L Γ).det = 0 ∧ (originJac L Γ).trace = 0 ∧
      originJac L Γ ^ 2 = 0 ∧ originJac L Γ ≠ 0 := by
  have hg : 0 < gCirc L := by rw [gCirc_def]; positivity [rho0_pos, hL.1]
  have hdet : (originJac L Γ).det = 0 := by
    rw [originJac_det]; rcases hΓ with rfl | rfl
    · rw [Xeta_GammaMinus_eq_zero hL, mul_zero]
    · rw [Xxi_GammaPlus_eq_zero hL, mul_zero, zero_mul]
  have hne : originJac L Γ ≠ 0 := by
    intro h0; rcases hΓ with rfl | rfl
    · have hxi := Xxi_sign_of_lt hL (GammaMinus_mem_Ioo hL).1.le (GammaMinus_lt_GammaPlus hL)
      have h10 : originJac L (GammaMinus L) 1 0 = gCirc L * Xxi (GammaMinus L) L := by
        simp [originJac_def]
      rw [h0, Matrix.zero_apply] at h10; linarith [mul_pos hg hxi]
    · have heta := Xeta_sign_of_gt hL (GammaMinus_lt_GammaPlus hL) (GammaPlus_mem_Ioo hL).2.le
      have h01 : originJac L (GammaPlus L) 0 1 = -gCirc L * Xeta (GammaPlus L) L := by
        simp [originJac_def]
      rw [h0, Matrix.zero_apply] at h01; linarith [mul_neg_of_pos_of_neg hg heta]
  exact ⟨hdet, originJac_trace L Γ, originJac_sq_of_det_zero hdet, hne⟩

private lemma aDelta_hasDerivAt (sgn s d : ℝ) (hs0 : -(3 / 2 : ℝ) < s) (hs1 : s < 1 / 2) :
    HasDerivAt (fun t ↦ aDelta sgn t d)
      ((1 + (U2_00 / 2) * d) * (-16 - 40 * s) + sgn * (5 * U2_10 / 3) * d *
        (-8 * s * (2 * s + 3) / Real.sqrt (3 - 4 * s - 4 * s ^ 2))) s := by
  have hrad : 0 < 3 - 4 * s - 4 * s ^ 2 := by
    rw [show 3 - 4 * s - 4 * s ^ 2 = (1 - 2 * s) * (3 + 2 * s) by ring]
    exact mul_pos (by linarith) (by linarith)
  have ha_d : HasDerivAt (fun t ↦ aCirc t) (-16 - 40 * s) s := by
    simp_rw [aCirc_def]
    exact (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul 16)).sub
      ((hasDerivAt_pow 2 s).const_mul 20)).congr_deriv (by norm_num; ring)
  have hrad_d : HasDerivAt (fun t ↦ 3 - 4 * t - 4 * t ^ 2) (-4 - 8 * s) s :=
    (((hasDerivAt_const s (3 : ℝ)).sub ((hasDerivAt_id' s).const_mul 4)).sub
      ((hasDerivAt_pow 2 s).const_mul 4)).congr_deriv (by norm_num; ring)
  have hb_d : HasDerivAt (fun t ↦ bCirc t)
      (-8 * s * (2 * s + 3) / Real.sqrt (3 - 4 * s - 4 * s ^ 2)) s := by
    simp_rw [bCirc_def]
    refine ((((hasDerivAt_id' s).const_mul 2).add_const 3).fun_mul
      (hrad_d.sqrt hrad.ne')).congr_deriv ?_
    have hs_ne : Real.sqrt (3 - 4 * s - 4 * s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    have hs_sq := Real.sq_sqrt hrad.le; field_simp [hs_ne]; rw [hs_sq]; ring
  simp_rw [aDelta_def]; exact ((ha_d.mul_const _).add (hb_d.const_mul _)).congr_deriv (by ring)

private lemma aDelta_contDiffOn (sgn : ℝ) :
    ContDiffOn ℝ ω (fun p : ℝ × ℝ ↦ aDelta sgn p.2 p.1)
      (Set.univ ×ˢ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := fun p hp ↦ by
  have hrad : 0 < 3 - 4 * p.2 - 4 * p.2 ^ 2 := by
    rw [show 3 - 4 * p.2 - 4 * p.2 ^ 2 = (1 - 2 * p.2) * (3 + 2 * p.2) by ring]
    exact mul_pos (by linarith [hp.2.2]) (by linarith [hp.2.1])
  have hsq : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.sqrt (3 - 4 * q.2 - 4 * q.2 ^ 2)) p :=
    (by fun_prop : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ 3 - 4 * q.2 - 4 * q.2 ^ 2) p).sqrt hrad.ne'
  have ha : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ aCirc q.2 * (1 + (U2_00 / 2) * q.1)) p := by
    simp_rw [aCirc_def]; fun_prop
  have hb : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ sgn * (5 * U2_10 / 3) * q.1 *
      ((2 * q.2 + 3) * Real.sqrt (3 - 4 * q.2 - 4 * q.2 ^ 2))) p :=
    (by fun_prop : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ sgn * (5 * U2_10 / 3) * q.1) p).mul
      ((by fun_prop : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ 2 * q.2 + 3) p).mul hsq)
  exact (by simpa only [aDelta_def, bCirc_def] using ha.add hb :
    ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ aDelta sgn q.2 q.1) p).contDiffWithinAt

private lemma aDelta_deriv_neg {sgn s d : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ deltaMax) (hs0 : 0 < s)
    (hs1 : (sgn = 1 → s < 1 / 2) ∧ (sgn = -1 → s ≤ mResonance / 2)) :
    (1 + (U2_00 / 2) * d) * (-16 - 40 * s) + sgn * (5 * U2_10 / 3) * d *
      (-8 * s * (2 * s + 3) / Real.sqrt (3 - 4 * s - 4 * s ^ 2)) < 0 := by
  have hU0 := U2_00_pos; have hU1 := U2_10_pos
  rw [show sgn * (5 * U2_10 / 3) * d *
      (-8 * s * (2 * s + 3) / Real.sqrt (3 - 4 * s - 4 * s ^ 2)) = -(sgn * ((5 * U2_10 / 3) * d *
      (8 * s * (2 * s + 3) / Real.sqrt (3 - 4 * s - 4 * s ^ 2)))) by ring]
  rcases hsgn with rfl | rfl
  · have hs_lt := hs1.1 rfl
    have hrad : 0 < 3 - 4 * s - 4 * s ^ 2 := by
      rw [show 3 - 4 * s - 4 * s ^ 2 = (1 - 2 * s) * (3 + 2 * s) by ring]
      exact mul_pos (by linarith) (by linarith)
    have h1 : (1 + (U2_00 / 2) * d) * (-16 - 40 * s) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have h2 : 0 ≤ (5 * U2_10 / 3) * d *
        (8 * s * (2 * s + 3) / Real.sqrt (3 - 4 * s - 4 * s ^ 2)) := by positivity
    linarith
  · have hs_le := hs1.2 rfl
    have hsq_ge : 1 < Real.sqrt (3 - 4 * s - 4 * s ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith [mResonance_bounds.2]
    have hd_lt : d < 0.12 := by linarith [hd1, deltaMax_bounds.2]
    have hU1_le : U2_10 < 0.55 := by rw [U2_10_def]; norm_num
    have hquot : 8 * s * (2 * s + 3) / Real.sqrt (3 - 4 * s - 4 * s ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [mResonance_bounds.2]
    have h2 : (5 * U2_10 / 3) * d *
        (8 * s * (2 * s + 3) / Real.sqrt (3 - 4 * s - 4 * s ^ 2)) ≤ 0.3 :=
      (mul_le_mul (by nlinarith : (5 * U2_10 / 3) * d ≤ 0.12) hquot (by positivity)
        (by norm_num)).trans (by norm_num)
    have h1 : (1 + (U2_00 / 2) * d) * (-16 - 40 * s) ≤ -16 := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ U2_00 / 2) hd0]
    linarith

private lemma contDiffOn_sigma_via_IFT {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {φ : ℝ → ℝ}
    (hmem : ∀ d ∈ Set.Icc 0 deltaMax, φ d ∈ Set.Icc 0 (1 / 2) ∧ aDelta sgn (φ d) d = 0)
    (hpos : ∀ d ∈ Set.Icc 0 deltaMax, 0 < φ d ∧
      (sgn = 1 → φ d < 1 / 2) ∧ (sgn = -1 → φ d ≤ mResonance / 2))
    (huniq : ∀ {d s : ℝ}, d ∈ Set.Icc 0 deltaMax → s ∈ Set.Icc 0 (1 / 2) →
      aDelta sgn s d = 0 → s = φ d) :
    ContDiffOn ℝ ω φ (Set.Icc 0 deltaMax) := by
  intro d₀ hd₀; let F : ℝ × ℝ → ℝ := fun p ↦ aDelta sgn p.2 p.1; have hp := hpos d₀ hd₀
  have hs_lt : φ d₀ < 1 / 2 := by
    rcases hsgn with rfl | rfl
    · exact hp.2.1 rfl
    · linarith [hp.2.2 rfl, mResonance_bounds.2]
  have hF_at : ContDiffAt ℝ ω F (d₀, φ d₀) := (aDelta_contDiffOn sgn).contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by linarith [hp.1], hs_lt⟩)
  have hderiv := aDelta_hasDerivAt sgn (φ d₀) d₀ (by linarith [hp.1]) hs_lt
  let D : ℝ := (1 + (U2_00 / 2) * d₀) * (-16 - 40 * φ d₀) + sgn * (5 * U2_10 / 3) * d₀ *
    (-8 * φ d₀ * (2 * φ d₀ + 3) / Real.sqrt (3 - 4 * φ d₀ - 4 * φ d₀ ^ 2))
  have hcomp : HasFDerivAt (fun s : ℝ ↦ F (d₀, s))
      (fderiv ℝ F (d₀, φ d₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) (φ d₀) :=
    ((hF_at.differentiableAt (by simp)).hasFDerivAt).comp (φ d₀)
      ((hasFDerivAt_const d₀ (φ d₀)).prodMk (hasFDerivAt_id (φ d₀)))
  have hslice_eq : fderiv ℝ F (d₀, φ d₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      D • ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun t ↦ by
    have ht := DFunLike.congr_fun (hcomp.unique hderiv.hasFDerivAt) t
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at ht ⊢
    exact ht.trans (mul_comm _ _)
  have hD_ne : D ≠ 0 := (aDelta_deriv_neg hsgn hd₀.1 hd₀.2 hp.1 hp.2).ne
  have hi : (fderiv ℝ F (d₀, φ d₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hslice_eq]
    refine ⟨ContinuousLinearEquiv.equivOfInverse (D • ContinuousLinearMap.id ℝ ℝ)
      (D⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun x ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hD_ne, one_mul])
      (fun x ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul]), rfl⟩
  let ψ : ℝ → ℝ := hF_at.implicitFunction (by simp) hi
  have hψ_cd : ContDiffAt ℝ ω ψ d₀ := by
    simpa only using hF_at.contDiffAt_implicitFunction (by simp) hi
  have hψ_eq0 : ψ d₀ = φ d₀ := by
    simpa only using hF_at.implicitFunction_apply_self (by simp) hi
  have hψ_mem : ∀ᶠ d in 𝓝 d₀, ψ d ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    hψ_cd.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hψ_eq0]; exact ⟨hp.1, hs_lt⟩))
  have hev : ψ =ᶠ[𝓝[Set.Icc 0 deltaMax] d₀] φ := by
    filter_upwards [nhdsWithin_le_nhds
      ((hF_at.eventually_apply_implicitFunction (by simp) hi).and hψ_mem),
      self_mem_nhdsWithin] with d ⟨hr, hm⟩ hd
    dsimp [F] at hr; rw [(hmem d₀ hd₀).2] at hr; exact huniq hd ⟨hm.1.le, hm.2.le⟩ hr
  exact hψ_cd.contDiffWithinAt.congr_of_eventuallyEq hev.symm (by rw [hψ_eq0])

/-- Smoothness (`ContDiffOn ℝ ω`) of `\hat{\Gamma}_+` on `[0, \delta_{\max}]`. -/
theorem contDiffOn_hatGammaPlus : ContDiffOn ℝ ω hatGammaPlus (Set.Icc 0 deltaMax) := by
  rw [show hatGammaPlus = tildeSigmaPlus from funext hatGammaPlus_def]
  exact contDiffOn_sigma_via_IFT (Or.inl rfl)
    (fun d hd ↦ by simpa only [aDelta_one] using tildeSigmaPlus_spec hd)
    (fun d hd ↦ let hm := tildeSigmaPlus_mem_Icc hd
      ⟨by linarith [hm.1, mResonance_pos], fun _ ↦ by linarith [hm.2], fun h ↦ by norm_num at h⟩)
    (fun {d s} hd hs h0 ↦ (aDeltaPlus_eq_zero_iff hs hd).mp (by rwa [← aDelta_one]))

/-- Smoothness (`ContDiffOn ℝ ω`) of `\hat{\Gamma}_-` on `[0, \delta_{\max}]`. -/
theorem contDiffOn_hatGammaMinus : ContDiffOn ℝ ω hatGammaMinus (Set.Icc 0 deltaMax) := by
  rw [show hatGammaMinus = tildeSigmaMinus from funext hatGammaMinus_def]
  exact contDiffOn_sigma_via_IFT (Or.inr rfl)
    (fun d hd ↦ by simpa only [aDelta_neg_one] using tildeSigmaMinus_spec hd)
    (fun d hd ↦ by
      refine ⟨?_, fun h ↦ by norm_num at h, fun _ ↦ (tildeSigmaMinus_mem_Icc hd).2⟩
      by_cases hd0 : d = 0
      · rw [hd0, tildeSigmaMinus_zero]; linarith [mResonance_pos]
      · exact (tildeSigmaMinus_mem_Ioo ⟨lt_of_le_of_ne hd.1 (Ne.symm hd0), hd.2⟩).1)
    (fun {d s} hd hs h0 ↦ (aDeltaMinus_eq_zero_iff hs hd).mp (by rwa [← aDelta_neg_one]))

/-- Real analyticity of `\hat{\Gamma}_+` and `\hat{\Gamma}_-` on `(0, \delta_{\max})`. -/
theorem analyticOnNhd_hatGamma_Ioo :
    AnalyticOnNhd ℝ hatGammaPlus (Set.Ioo 0 deltaMax) ∧
      AnalyticOnNhd ℝ hatGammaMinus (Set.Ioo 0 deltaMax) :=
  ⟨fun d hd ↦ ((contDiffOn_hatGammaPlus d ⟨hd.1.le, hd.2.le⟩).contDiffAt
      (Icc_mem_nhds hd.1 hd.2)).analyticAt,
    fun d hd ↦ ((contDiffOn_hatGammaMinus d ⟨hd.1.le, hd.2.le⟩).contDiffAt
      (Icc_mem_nhds hd.1 hd.2)).analyticAt⟩

private lemma hatGamma_quadratic_error_aux {sgn s d : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hd : d ∈ Set.Icc 0 deltaMax) (hs : s ∈ Set.Icc 0 (1 / 4)) (h0 : aDelta sgn s d = 0) :
    |s - mResonance / 2 - sgn * C0True * d| ≤ 10 * d ^ 2 := by
  let s₀ : ℝ := mResonance / 2; let h : ℝ := s - s₀
  have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    dsimp [s₀]; exact ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
  have ha_fac : aCirc s = -h * (16 + 20 * (s + s₀)) := by
    have ha0 := aCirc_mResonance_half
    rw [aCirc_def] at ha0 ⊢; dsimp [h, s₀]; linear_combination ha0
  have ha_lin : aCirc s = -(16 + 20 * mResonance) * h - 20 * h ^ 2 := by
    rw [ha_fac]; dsimp [h, s₀]; ring
  have hb_lt : bCirc s < 6 := by
    have hsq3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hle := bCirc_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨hs.1, by linarith [hs.2]⟩ hs.1
    have hb0 : bCirc 0 < 6 := by rw [bCirc_def]; norm_num; linarith
    linarith
  have hb_nn := bCirc_nonneg s (by linarith [hs.1])
  have hU0 := U2_00_pos; have hU1 := U2_10_pos
  have hU0_lt : U2_00 < 0.8 := by rw [U2_00_def]; norm_num
  have hU1_lt : U2_10 < 0.55 := by rw [U2_10_def]; norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have h_abs_a : 16 * |h| ≤ |aCirc s| := by
    have hss₀ : 0 ≤ s + s₀ := by dsimp [s₀]; linarith [hs.1, mResonance_pos]
    have h16_pos : 0 < 16 + 20 * (s + s₀) := by linarith
    rw [ha_fac, abs_mul, abs_neg, abs_of_pos h16_pos]; nlinarith [abs_nonneg h, hss₀]
  have h_eq : (1 + (U2_00 / 2) * d) * aCirc s = -sgn * (5 * U2_10 / 3) * d * bCirc s := by
    rw [aDelta_def] at h0; linarith
  have h_h_le : |h| ≤ d := by
    have hpos0 : 0 ≤ 1 + (U2_00 / 2) * d := by positivity [hd.1]
    have hpos1 : 1 ≤ 1 + (U2_00 / 2) * d := by nlinarith [hd.1]
    have h1 : 16 * |h| ≤ |(1 + (U2_00 / 2) * d) * aCirc s| := by
      rw [abs_mul, abs_of_nonneg hpos0]
      exact h_abs_a.trans (le_mul_of_one_le_left (abs_nonneg _) hpos1)
    have h2 : |-sgn * (5 * U2_10 / 3) * d * bCirc s| ≤ 10 * d := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, hsgn_abs, one_mul, abs_of_pos (by positivity),
        abs_of_nonneg hd.1, abs_of_nonneg hb_nn]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hd.1) hb_lt.le hb_nn
        (mul_nonneg zero_le_one hd.1)).trans (by linarith [hd.1])
    rw [h_eq] at h1; linarith [hd.1]
  have hb_diff : |bCirc s - bCirc s₀| ≤ 10 * d := by
    rcases lt_trichotomy s s₀ with hlt | heq | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr (bCirc_strictAntiOn.antitoneOn
        ⟨hs.1, by linarith [hs.2]⟩ ⟨hs₀_mem.1, by linarith [hs₀_mem.2]⟩ hlt.le))]
      exact (bCirc_sub_le_on_quarter hs hs₀_mem hlt).trans (by linarith [(abs_le.mp h_h_le).1])
    · rw [heq, sub_self, abs_zero]; positivity [hd.1]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (bCirc_strictAntiOn.antitoneOn
        ⟨hs₀_mem.1, by linarith [hs₀_mem.2]⟩ ⟨hs.1, by linarith [hs.2]⟩ hgt.le))]
      exact (bCirc_sub_le_on_quarter hs₀_mem hs hgt).trans (by linarith [(abs_le.mp h_h_le).2])
  have hm_pos : 0 < 16 + 20 * mResonance := by linarith [mResonance_pos]
  have hm_lt : 16 + 20 * mResonance < 20 := by linarith [mResonance_bounds.2]
  have hC0 : (16 + 20 * mResonance) * C0True = (5 * U2_10 / 3) * bCirc s₀ := by
    rw [C0True_def, bCirc_def, show 2 * s₀ + 3 = mResonance + 3 by dsimp [s₀]; ring,
      show 3 - 4 * s₀ - 4 * s₀ ^ 2 = 3 - 2 * mResonance - mResonance ^ 2 by dsimp [s₀]; ring]
    field_simp [hm_pos.ne']
  have h_main : (16 + 20 * mResonance) * (h - sgn * C0True * d) =
      sgn * (5 * U2_10 / 3) * d * (bCirc s - bCirc s₀) -
        (U2_00 / 2) * d * (16 + 20 * mResonance) * h - 20 * (1 + (U2_00 / 2) * d) * h ^ 2 := by
    rw [aDelta_def, ha_lin] at h0; linear_combination -h0 - sgn * d * hC0
  have hd_le1 : d ≤ 1 := by linarith [hd.2, deltaMax_bounds.2]
  have t1 : |sgn * (5 * U2_10 / 3) * d * (bCirc s - bCirc s₀)| ≤ 10 * d ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos (by positivity),
      abs_of_nonneg hd.1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hd.1) hb_diff (abs_nonneg _)
      (mul_nonneg zero_le_one hd.1)).trans_eq (by ring)
  have t2 : |(U2_00 / 2) * d * (16 + 20 * mResonance) * h| ≤ 10 * d ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_nonneg hd.1,
      abs_of_pos hm_pos]
    have hu : (U2_00 / 2) * (16 + 20 * mResonance) ≤ 10 := by nlinarith
    have hu_d : (U2_00 / 2) * d * (16 + 20 * mResonance) ≤ 10 * d := by nlinarith [hd.1]
    exact (mul_le_mul hu_d h_h_le (abs_nonneg _) (by positivity [hd.1])).trans_eq (by ring)
  have t3 : |20 * (1 + (U2_00 / 2) * d) * h ^ 2| ≤ 30 * d ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (by positivity [hd.1]), abs_pow]
    exact (mul_le_mul (by nlinarith : 20 * (1 + (U2_00 / 2) * d) ≤ 30)
      (pow_le_pow_left₀ (abs_nonneg h) h_h_le 2) (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have h_rhs : (16 + 20 * mResonance) * |h - sgn * C0True * d| ≤ 160 * d ^ 2 := by
    rw [← abs_of_pos hm_pos, ← abs_mul, h_main]
    exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (by linarith [sq_nonneg d]))
  have h16 : 16 * |h - sgn * C0True * d| ≤ (16 + 20 * mResonance) * |h - sgn * C0True * d| :=
    mul_le_mul_of_nonneg_right (by linarith [mResonance_pos]) (abs_nonneg _)
  change |h - sgn * C0True * d| ≤ 10 * d ^ 2; linarith

/-- Quadratic expansion bound for `\hat{\Gamma}_\pm` on `[0, \delta_{\max}]` using `C0True`. -/
theorem hatGamma_quadratic_error :
    ∃ C_star > 0, ∀ d ∈ Set.Icc 0 deltaMax,
      |hatGammaPlus d - mResonance / 2 - C0True * d| ≤ C_star * d ^ 2 ∧
      |hatGammaMinus d - mResonance / 2 + C0True * d| ≤ C_star * d ^ 2 := by
  refine ⟨10, by norm_num, fun d hd ↦ ⟨?_, ?_⟩⟩
  · have hm := tildeSigmaPlus_mem_Icc hd
    have hp := (tildeSigmaPlus_spec hd).2; rw [← aDelta_one] at hp
    simpa only [hatGammaPlus_def, one_mul] using
      hatGamma_quadratic_error_aux (Or.inl rfl) hd ⟨by linarith [hm.1, mResonance_pos], hm.2⟩ hp
  · have hm := tildeSigmaMinus_mem_Icc hd
    have hp := (tildeSigmaMinus_spec hd).2; rw [← aDelta_neg_one] at hp
    simpa only [hatGammaMinus_def, neg_mul, one_mul, sub_neg_eq_add] using
      hatGamma_quadratic_error_aux (Or.inr rfl) hd
        ⟨hm.1, by linarith [hm.2, mResonance_bounds.2]⟩ hp

private lemma not_quadratic_of_linear_gap {f : ℝ → ℝ} {cTrue cErr C_star : ℝ}
    (hgap : 0 < cTrue - cErr) (hC_star : 0 ≤ C_star)
    (hb : ∀ d ∈ Set.Icc 0 deltaMax, |f d - cTrue * d| ≤ C_star * d ^ 2) (C : ℝ) :
    ∃ d ∈ Set.Ioo 0 deltaMax, C * d ^ 2 < |f d - cErr * d| := by
  set d := min (deltaMax / 2) ((cTrue - cErr) / (2 * (|C| + C_star + 1)))
  have hden : 0 < |C| + C_star + 1 := by positivity
  have hd : d ∈ Set.Ioo 0 deltaMax :=
    ⟨lt_min (half_pos deltaMax_pos) (div_pos hgap (by positivity)),
      (min_le_left _ _).trans_lt (half_lt_self deltaMax_pos)⟩
  have hsmall : (|C| + C_star) * d < cTrue - cErr := calc
    (|C| + C_star) * d ≤ (|C| + C_star) * ((cTrue - cErr) / (2 * (|C| + C_star + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ < (|C| + C_star + 1) * ((cTrue - cErr) / (2 * (|C| + C_star + 1))) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hgap (by positivity))
    _ = (cTrue - cErr) / 2 := by field_simp [hden.ne']
    _ < cTrue - cErr := half_lt_self hgap
  have htri := abs_sub_abs_le_abs_sub ((cTrue - cErr) * d) (-(f d - cTrue * d))
  rw [abs_neg, abs_of_pos (mul_pos hgap hd.1),
    show (cTrue - cErr) * d - -(f d - cTrue * d) = f d - cErr * d by ring] at htri
  have hbd := hb d ⟨hd.1.le, hd.2.le⟩
  have hmul : C * d ^ 2 ≤ |C| * d ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg d)
  have hlow : (|C| + C_star) * d ^ 2 < (cTrue - cErr) * d := by nlinarith [hd.1]
  exact ⟨d, hd, by linarith⟩

/-- Failure of the literal constant `C0Paper` in the `O(\delta^2)` expansion for small
`\delta > 0`. -/
theorem hatGamma_C0Paper_not_quadratic :
    (∀ C : ℝ, ∃ d ∈ Set.Ioo 0 deltaMax,
      C * d ^ 2 < |hatGammaPlus d - mResonance / 2 - C0Paper * d|) ∧
    (∀ C : ℝ, ∃ d ∈ Set.Ioo 0 deltaMax,
      C * d ^ 2 < |hatGammaMinus d - mResonance / 2 + C0Paper * d|) := by
  obtain ⟨C_star, hC_pos, hbound⟩ := hatGamma_quadratic_error
  have hgap : 0 < C0True - C0Paper := sub_pos.mpr C0Paper_lt_C0True
  refine ⟨fun C ↦ not_quadratic_of_linear_gap (f := fun d ↦ hatGammaPlus d - mResonance / 2)
      hgap hC_pos.le (fun d hd ↦ (hbound d hd).1) C, fun C ↦ ?_⟩
  obtain ⟨d, hd, hlt⟩ := not_quadratic_of_linear_gap
    (f := fun d ↦ mResonance / 2 - hatGammaMinus d) hgap hC_pos.le (fun d hd ↦ by
      rw [show mResonance / 2 - hatGammaMinus d - C0True * d =
        -(hatGammaMinus d - mResonance / 2 + C0True * d) by ring, abs_neg]
      exact (hbound d hd).2) C
  rw [show mResonance / 2 - hatGammaMinus d - C0Paper * d =
    -(hatGammaMinus d - mResonance / 2 + C0Paper * d) by ring, abs_neg] at hlt
  exact ⟨d, hd, hlt⟩

/-- Circular equilibrium stability classification and asymptotic expansion of `\Gamma_\pm(L)` on
`[L_{\min}, L_{\max}]` using `C0True` (Theorem `\ref{thm:origin_average}`). -/
theorem thm_origin_average :
    (∀ L ∈ Set.Icc LMin LMax, GammaMinus L ∈ Set.Ioo 0 (L / 2) ∧
      GammaPlus L ∈ Set.Ioo 0 (L / 2) ∧ GammaMinus L < GammaPlus L) ∧
    (∀ L ∈ Set.Icc LMin LMax, ∀ Γ ∈ Set.Ioo 0 (GammaMinus L) ∪ Set.Ioo (GammaPlus L) (L / 2),
      0 < (originJac L Γ).det ∧ (originJac L Γ).trace = 0 ∧
        ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ μ : ℂ, ((originJac L Γ).map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = Complex.I * (ω₀ : ℂ) ∨ μ = -Complex.I * (ω₀ : ℂ)) ∧
    (∀ L ∈ Set.Icc LMin LMax, ∀ Γ ∈ Set.Ioo (GammaMinus L) (GammaPlus L),
      (originJac L Γ).det < 0 ∧ ¬ ODE.IsLyapunovStable (calHAVField L Γ) (0, 0)) ∧
    (∀ L ∈ Set.Icc LMin LMax, ∀ Γ, (Γ = GammaMinus L ∨ Γ = GammaPlus L) →
      (originJac L Γ).det = 0 ∧ (originJac L Γ).trace = 0 ∧
        originJac L Γ ^ 2 = 0 ∧ originJac L Γ ≠ 0) ∧
    (∃ C_star > 0, ∀ L ∈ Set.Icc LMin LMax,
      |GammaPlus L / L - mResonance / 2 - C0True * delta L| ≤ C_star * (delta L) ^ 2 ∧
      |GammaMinus L / L - mResonance / 2 + C0True * delta L| ≤ C_star * (delta L) ^ 2) ∧
    (∀ L ∈ Set.Icc LMin LMax, ∀ Γ ∈ Set.Ico 0 (L / 2),
      HasFDerivAt (fun p : ℝ × ℝ ↦ calHAV L p.2 Γ p.1) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) ∧
      calHAVField L Γ (0, 0) = (0, 0)) ∧
    (∀ L ∈ Set.Icc LMin LMax,
      GammaPlus L / L = hatGammaPlus (delta L) ∧ GammaMinus L / L = hatGammaMinus (delta L) ∧
      ContDiffOn ℝ ω hatGammaPlus (Set.Icc 0 deltaMax) ∧
      ContDiffOn ℝ ω hatGammaMinus (Set.Icc 0 deltaMax)) := by
  obtain ⟨C_star, hC_pos, hq⟩ := hatGamma_quadratic_error
  refine ⟨fun L hL ↦ ⟨GammaMinus_mem_Ioo (Icc_LMin_LMax_subset_Ioc_zero_LMax hL),
      GammaPlus_mem_Ioo (Icc_LMin_LMax_subset_Ioc_zero_LMax hL),
      GammaMinus_lt_GammaPlus (Icc_LMin_LMax_subset_Ioc_zero_LMax hL)⟩,
    fun L hL Γ hΓ ↦ originJac_det_pos_of_center (Icc_LMin_LMax_subset_Ioc_zero_LMax hL) hΓ,
    fun L hL Γ hΓ ↦ let h := origin_saddle_of_mem_Ioo (Icc_LMin_LMax_subset_Ioc_zero_LMax hL) hΓ
      ⟨h.1, h.2.2⟩,
    fun L hL Γ hΓ ↦ originJac_nilpotent_of_parabolic (Icc_LMin_LMax_subset_Ioc_zero_LMax hL) hΓ,
    ⟨C_star, hC_pos, fun L hL ↦ ?_⟩,
    fun L hL Γ hΓ ↦ let hL0 := Icc_LMin_LMax_subset_Ioc_zero_LMax hL
      ⟨hasFDerivAt_calHAV_zero hL0.1 hΓ.1 hΓ.2, calHAVField_zero L Γ⟩,
    fun L hL ↦ let hL0 := Icc_LMin_LMax_subset_Ioc_zero_LMax hL
      ⟨GammaPlus_div_eq hL0.1.ne', GammaMinus_div_eq hL0.1.ne',
        contDiffOn_hatGammaPlus, contDiffOn_hatGammaMinus⟩⟩
  have hL0 := Icc_LMin_LMax_subset_Ioc_zero_LMax hL
  rw [GammaPlus_div_eq hL0.1.ne', GammaMinus_div_eq hL0.1.ne']
  exact hq (delta L) ⟨delta_nonneg L, delta_le_deltaMax hL0.1.le hL0.2⟩

end Papers.arxiv_2405_14593

end
