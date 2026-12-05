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

public import Papers.arxiv_2405_14593.EccentricBifurcation
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eccentric Equilibrium Family `(\pi, y)` and Turning-Point Bifurcation

Global bifurcation curves `\hat\Gamma_-(\hat y; L)` and `\hat\Gamma_*^-(L)` together with the
equilibrium branches `y_-(\Gamma; L)` and `y_-^{1,2}(\Gamma; L)` (`\ref{lem:Gammanegincreasing}`,
Remark `\ref{rmk:positionGammaast}`, and `\ref{prop:fixedpointscaseneg}`) for the slow-fast
Delaunay $h$-averaged system `rHAVField` in `arXiv:2405.14593v1` (compiled `Averaged.tex`,
Section 4.7).

## Main declarations

* `hatGammaNeg`, `hatGammaMinNeg`, `hatGammaMaxNeg`, `sStarInv`, `yHatMax`, `hatGammaStarNeg`:
  dimensionless bifurcation curves `\hat\Gamma_-(\hat y; L)` and `\hat\Gamma_*^-(L)` with
  monotonicity and quantitative enclosures (`sStarInv_strictAntiOn`, `yHatMax_strictAntiOn`,
  `hatGammaStarNeg_strictAntiOn`, `hatGammaNeg_strictAntiOn_L`, `hatGammaMinNeg_bounds`,
  `hatGammaMaxNeg_bounds`, `hatGammaStarNeg_bounds`).
* `lem_Gammanegincreasing`, `rmk_positionGammaast`: unimodal/monotone transition across
  `L_*(s_{\max})` and exact ordering of `\hat\Gamma_{\min}^-`, `\hat\Gamma_{\min}^+`,
  `\hat\Gamma_{\max}^-`, `\hat\Gamma_*^-`, and `\hat\Gamma_{\max}^+`.
* `yHatNeg`, `yHatNeg1`, `yHatNeg2`, `yNeg`, `yNeg1`, `yNeg2`, `prop_fixedpointscaseneg`:
  complete branch classification of `(\pi, y)` equilibria of `rHAVField`.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 4.7
  (`\label{lem:Gammanegincreasing}`, `\label{rmk:positionGammaast}`, and Proposition at
  L2511–2531).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real Filter Set
open scoped ContDiff Topology

/-! ### Section 1: Interval, Algebraic, and Implicit-Derivative Helpers -/

private lemma GCalNeg_eq_delta (s yHat L : ℝ) :
    GCalNeg s yHat L =
      aEcc s + 2 * delta L * (bEccNeg s * yHat ^ 3 + cEccNeg s * yHat ^ 5) := by
  rw [GCalNeg_def, GCal_eq_delta, bEccNeg_def, cEccNeg_def]

private lemma rad_pos_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < 3 - 2 * s - s ^ 2 := by
  rw [show 3 - 2 * s - s ^ 2 = (1 - s) * (3 + s) by ring]
  exact mul_pos (by linarith [hs.2]) (by linarith [hs.1])

private lemma rad_pos_of_Icc_half {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < 3 - 2 * s - s ^ 2 :=
  rad_pos_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma sNegFun_gt_of_GCalNeg_neg {s yHat L : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hL : L ∈ Set.Ioc 0 LMax)
    (hG : GCalNeg s yHat L < 0) : s < sNegFun yHat L := by
  have hsm := sNegFun_mem_Ioo hy hL
  have hsm_cc : sNegFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hsm.1], by linarith [hsm.2, mResonance_bounds.2]⟩
  by_contra hle; push Not at hle
  have := (GCalNeg_strictMonoOn hy.1 hL.1).monotoneOn hsm_cc hs hle
  linarith [GCalNeg_sNegFun hy hL]

private lemma sNegFun_lt_of_GCalNeg_pos {s yHat L : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hL : L ∈ Set.Ioc 0 LMax)
    (hG : 0 < GCalNeg s yHat L) : sNegFun yHat L < s := by
  have hsm := sNegFun_mem_Ioo hy hL
  have hsm_cc : sNegFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hsm.1], by linarith [hsm.2, mResonance_bounds.2]⟩
  by_contra hle; push Not at hle
  have := (GCalNeg_strictMonoOn hy.1 hL.1).monotoneOn hs hsm_cc hle
  linarith [GCalNeg_sNegFun hy hL]

private lemma bcNeg_bounds_interval {s s₁ s₂ R₁ R₂ : ℝ} (hs : s ∈ Set.Icc s₁ s₂)
    (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ 1 / 2)
    (hR₁ : R₁ ^ 2 < 3 - 2 * s₂ - s₂ ^ 2) (hR₂ : 3 - 2 * s₁ - s₁ ^ 2 < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) :
    let F_lo := 20 * U2_10 * (3 + s₁) / (3 * R₂)
    let F_hi := 20 * U2_10 * (3 + s₂) / (3 * R₁)
    10 * U2_00 * s₁ * (1 + s₁) - F_hi * s₂ ^ 2 ≤ bEccNeg s ∧
      bEccNeg s ≤ 10 * U2_00 * s₂ * (1 + s₂) - F_lo * s₁ ^ 2 ∧
      8 * U2_00 * (3 * s₁ - 1) + F_lo * (12 - 8 * s₂) ≤ cEccNeg s ∧
      cEccNeg s ≤ 8 * U2_00 * (3 * s₂ - 1) + F_hi * (12 - 8 * s₁) := by
  intro F_lo F_hi
  have hs0 : 0 ≤ s := hs₁.trans hs.1
  have hsq₁ : R₁ < Real.sqrt (3 - 2 * s - s ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [hs.1, hs.2])
  have hsq₂ : Real.sqrt (3 - 2 * s - s ^ 2) < R₂ :=
    (Real.sqrt_lt' hR₂0).mpr (by nlinarith [hs.1, hs.2])
  have hsq0 : 0 < Real.sqrt (3 - 2 * s - s ^ 2) := hR₁0.trans hsq₁
  have hU1 := U2_10_pos; have hU0 := U2_00_pos
  set F := 20 * U2_10 * (3 + s) / (3 * Real.sqrt (3 - 2 * s - s ^ 2))
  have hF1 : F_lo < F := (div_lt_div_of_pos_left (mul_pos (by linarith) (by linarith))
    (by positivity) (by linarith)).trans_le
    (div_le_div_of_nonneg_right (by nlinarith [hs.1]) (by positivity))
  have hF2 : F < F_hi := (div_le_div_of_nonneg_right (by nlinarith [hs.2])
    (by positivity)).trans_lt (div_lt_div_of_pos_left
      (mul_pos (by linarith) (by linarith [hs.1, hs.2])) (by positivity) (by linarith))
  have hF0 : 0 < F_lo := by dsimp [F_lo]; positivity
  have hbF1 := mul_le_mul hF1.le (pow_le_pow_left₀ hs₁ hs.1 2) (sq_nonneg s₁) (hF0.le.trans hF1.le)
  have hbF2 := mul_le_mul hF2.le (pow_le_pow_left₀ hs0 hs.2 2) (sq_nonneg s)
    (hF0.le.trans hF1.le |>.trans hF2.le)
  have hcF1 : F_lo * (12 - 8 * s₂) ≤ F * (12 - 8 * s) :=
    mul_le_mul hF1.le (by linarith [hs.2]) (by linarith [hs₂]) (hF0.le.trans hF1.le)
  have hcF2 : F * (12 - 8 * s) ≤ F_hi * (12 - 8 * s₁) :=
    mul_le_mul hF2.le (by linarith [hs.1]) (by linarith [hs.2, hs₂])
      (hF0.le.trans hF1.le |>.trans hF2.le)
  have hsq1 : s₁ * (1 + s₁) ≤ s * (1 + s) := by nlinarith [hs.1, hs₁, hs0]
  have hsq2 : s * (1 + s) ≤ s₂ * (1 + s₂) := by nlinarith [hs.2, hs0, hs₂]
  have hp1 : 10 * U2_00 * s₁ * (1 + s₁) ≤ 10 * U2_00 * s * (1 + s) := calc
    10 * U2_00 * s₁ * (1 + s₁) = 10 * U2_00 * (s₁ * (1 + s₁)) := by ring
    _ ≤ 10 * U2_00 * (s * (1 + s)) := mul_le_mul_of_nonneg_left hsq1 (by positivity)
    _ = 10 * U2_00 * s * (1 + s) := by ring
  have hp2 : 10 * U2_00 * s * (1 + s) ≤ 10 * U2_00 * s₂ * (1 + s₂) := calc
    10 * U2_00 * s * (1 + s) = 10 * U2_00 * (s * (1 + s)) := by ring
    _ ≤ 10 * U2_00 * (s₂ * (1 + s₂)) := mul_le_mul_of_nonneg_left hsq2 (by positivity)
    _ = 10 * U2_00 * s₂ * (1 + s₂) := by ring
  have hc1 : 8 * U2_00 * (3 * s₁ - 1) ≤ 8 * U2_00 * (3 * s - 1) := by nlinarith [hs.1]
  have hc2 : 8 * U2_00 * (3 * s - 1) ≤ 8 * U2_00 * (3 * s₂ - 1) := by nlinarith [hs.2]
  have hbN : bEccNeg s = 10 * U2_00 * s * (1 + s) - F * s ^ 2 := by
    rw [bEccNeg_def, bEcc_def]; dsimp [F]; ring
  have hcN : cEccNeg s = 8 * U2_00 * (3 * s - 1) + F * (12 - 8 * s) := by
    rw [cEccNeg_def, cEcc_def]; dsimp [F]; ring
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma bcNeg_04m_pos :
    0 < bEccNeg (2 / 5 * mResonance) ∧ 0 < cEccNeg (2 / 5 * mResonance) := by
  have hs : 2 / 5 * mResonance ∈ Set.Icc (0.0466060 : ℝ) 0.0466064 :=
    ⟨by linarith [mResonance_bounds.1], by linarith [mResonance_bounds.2]⟩
  have hbc := bcNeg_bounds_interval hs (by norm_num) (by norm_num)
    (R₁ := 1.704292) (R₂ := 1.704295) (by norm_num) (by norm_num)
  norm_num [U2_00_def, U2_10_def] at hbc
  exact ⟨by linarith [hbc.1], by linarith [hbc.2.2.1]⟩

private lemma bEccNeg_pos_of_Icc {s : ℝ} (hs : s ∈ Set.Icc (2 / 5 * mResonance) mResonance) :
    0 < bEccNeg s :=
  bcNeg_04m_pos.1.trans_le (bEccNeg_strictMonoOn.monotoneOn
    ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
    ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2, mResonance_bounds.2]⟩ hs.1)

private lemma cEccNeg_pos_of_Icc {s : ℝ} (hs : s ∈ Set.Icc (2 / 5 * mResonance) mResonance) :
    0 < cEccNeg s :=
  bcNeg_04m_pos.2.trans_le (cEccNeg_strictMonoOn.monotoneOn
    ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
    ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2, mResonance_bounds.2]⟩ hs.1)

private lemma deltaMin_bounds : 0.00005202 < delta LMin ∧ delta LMin < 0.00005203 := by
  rw [delta_eq_pow_five, LMin_eq_LOfA, aOfL_LOfA aMin_pos.le]
  norm_num [rho_def, aMin_def, mu_def, aM_def]

private lemma deltaMax_tight_bounds : 0.119777 < deltaMax ∧ deltaMax < 0.119778 := by
  rw [deltaMax_eq, delta_eq_pow_five, LMax_eq_LOfA, aOfL_LOfA aMax_pos.le]
  norm_num [rho_def, aMax_def, mu_def, aM_def]

private lemma deltaGalileo_bounds : 0.112002 < delta LGalileo ∧ delta LGalileo < 0.112003 := by
  rw [delta_eq_pow_five, LGalileo_eq_LOfA, aOfL_LOfA (by norm_num [aGalileo_def])]
  norm_num [rho_def, aGalileo_def, mu_def, aM_def]

private lemma LMin_mem_Ioc : LMin ∈ Set.Ioc (0 : ℝ) LMax := ⟨LMin_pos, LMin_lt_LMax.le⟩
private lemma LMax_mem_Ioc : LMax ∈ Set.Ioc (0 : ℝ) LMax := ⟨LMax_pos, le_rfl⟩
private lemma LGalileo_mem_Ioc : LGalileo ∈ Set.Ioc (0 : ℝ) LMax := ⟨LGalileo_pos, LGalileo_mem.2⟩

private lemma GCalNeg_point_lt_zero {s yHat L R₁ R₂ del_lo del_hi : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hR₁ : R₁ ^ 2 < 3 - 2 * s - s ^ 2) (hR₂ : 3 - 2 * s - s ^ 2 < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) (hdel : del_lo ≤ delta L ∧ delta L ≤ del_hi)
    (hcalc : let F_lo := 20 * U2_10 * (3 + s) / (3 * R₂)
      let F_hi := 20 * U2_10 * (3 + s) / (3 * R₁)
      let b_hi := 10 * U2_00 * s * (1 + s) - F_lo * s ^ 2
      let c_hi := 8 * U2_00 * (3 * s - 1) + F_hi * (12 - 8 * s)
      0 ≤ b_hi * yHat ^ 3 + c_hi * yHat ^ 5 ∧
        aEcc s + 2 * del_hi * (b_hi * yHat ^ 3 + c_hi * yHat ^ 5) < 0) :
    GCalNeg s yHat L < 0 := by
  have hbc := bcNeg_bounds_interval ⟨le_rfl, le_rfl⟩ hs.1 hs.2 hR₁ hR₂ hR₁0 hR₂0
  dsimp only at hbc hcalc
  have hy3 : 0 ≤ yHat ^ 3 := pow_nonneg hy.1.le 3; have hy5 : 0 ≤ yHat ^ 5 := pow_nonneg hy.1.le 5
  have hdel0 : 0 ≤ delta L := delta_nonneg L
  have hsum := add_le_add (mul_le_mul_of_nonneg_right hbc.2.1 hy3)
    (mul_le_mul_of_nonneg_right hbc.2.2.2 hy5)
  rw [GCalNeg_eq_delta]
  nlinarith [hsum, hdel.2, hcalc.1, hcalc.2, hdel0]

private lemma GCalNeg_point_pos {s yHat L R₁ R₂ del_lo del_hi : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hR₁ : R₁ ^ 2 < 3 - 2 * s - s ^ 2) (hR₂ : 3 - 2 * s - s ^ 2 < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) (hdel : del_lo ≤ delta L ∧ delta L ≤ del_hi)
    (hcalc : let F_lo := 20 * U2_10 * (3 + s) / (3 * R₂)
      let F_hi := 20 * U2_10 * (3 + s) / (3 * R₁)
      let b_lo := 10 * U2_00 * s * (1 + s) - F_hi * s ^ 2
      let c_lo := 8 * U2_00 * (3 * s - 1) + F_lo * (12 - 8 * s)
      0 ≤ b_lo * yHat ^ 3 + c_lo * yHat ^ 5 ∧
        0 < aEcc s + 2 * del_lo * (b_lo * yHat ^ 3 + c_lo * yHat ^ 5)) :
    0 < GCalNeg s yHat L := by
  have hbc := bcNeg_bounds_interval ⟨le_rfl, le_rfl⟩ hs.1 hs.2 hR₁ hR₂ hR₁0 hR₂0
  dsimp only at hbc hcalc
  have hy3 : 0 ≤ yHat ^ 3 := pow_nonneg hy.1.le 3; have hy5 : 0 ≤ yHat ^ 5 := pow_nonneg hy.1.le 5
  have hdel0 : 0 ≤ delta L := delta_nonneg L
  have hsum := add_le_add (mul_le_mul_of_nonneg_right hbc.1 hy3)
    (mul_le_mul_of_nonneg_right hbc.2.2.1 hy5)
  rw [GCalNeg_eq_delta]
  nlinarith [hsum, hdel.1, hcalc.1, hcalc.2, hdel0]

private lemma one_sub_ne_zero_of_rad_pos {s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    1 - s ≠ 0 ∧ 3 + s ≠ 0 := by
  have hfac : 3 - 2 * s - s ^ 2 = (1 - s) * (3 + s) := by ring
  exact ⟨fun h ↦ by rw [h, zero_mul] at hfac; linarith,
    fun h ↦ by rw [h, mul_zero] at hfac; linarith⟩

private lemma bBar_eq {s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    bBar s = s * bEccDeriv (-1) s - 3 * bEccNeg s := by
  obtain ⟨h1s, h3s⟩ := one_sub_ne_zero_of_rad_pos hs
  have hr_ne := Real.sqrt_ne_zero'.mpr hs
  rw [bBar_def, bEccDeriv_def, bEccNeg_def, bEcc_def,
    show 3 - 2 * s - s ^ 2 = (1 - s) * (3 + s) by ring]
  field_simp [h1s, h3s, hr_ne]; ring

private lemma cBar_eq {s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    cBar s = s * cEccDeriv (-1) s - 5 * cEccNeg s := by
  have h1s := (one_sub_ne_zero_of_rad_pos hs).1; have hr_ne := Real.sqrt_ne_zero'.mpr hs
  rw [cBar_def, cEccDeriv_def, cEccNeg_def, cEcc_def]; field_simp [h1s, hr_ne]; ring

private lemma HCal_eq_bar {s yHat L : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    HCal s yHat L = aBar s + 2 * delta L * (bBar s * yHat ^ 3 + cBar s * yHat ^ 5) := by
  rw [HCal_def, GCalDerivS_def, delta_def,
    show aBar s = s * aEccDeriv s by rw [aBar_def, aEccDeriv_def]; ring,
    bBar_eq hs, cBar_eq hs, bEccNeg_def, cEccNeg_def]; ring

private lemma HCal_eq_of_GCalNeg_zero {s yHat L : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2)
    (hy0 : 0 < yHat) (hG : GCalNeg s yHat L = 0) :
    (bEccNeg s + cEccNeg s * yHat ^ 2) * HCal s yHat L = yStarDen s * yHat ^ 2 - yStarNum s := by
  rw [GCalNeg_eq_delta] at hG
  have h2del : 2 * delta L * yHat ^ 3 * (bEccNeg s + cEccNeg s * yHat ^ 2) = -aEcc s := by
    have : yHat ^ 3 ≠ 0 := pow_ne_zero 3 hy0.ne'; linear_combination hG
  rw [HCal_eq_bar hs, yStarDen_def, yStarNum_def]
  calc (bEccNeg s + cEccNeg s * yHat ^ 2) *
          (aBar s + 2 * delta L * (bBar s * yHat ^ 3 + cBar s * yHat ^ 5))
      = aBar s * (bEccNeg s + cEccNeg s * yHat ^ 2) +
          (2 * delta L * yHat ^ 3 * (bEccNeg s + cEccNeg s * yHat ^ 2)) *
            (bBar s + cBar s * yHat ^ 2) := by ring
    _ = (aBar s * cEccNeg s - aEcc s * cBar s) * yHat ^ 2 -
          (aEcc s * bBar s - aBar s * bEccNeg s) := by rw [h2del]; ring

private lemma bEccDeriv_neg_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) mResonance) :
    0 < bEccDeriv (-1) s := by
  have hs_half : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨hs.1, hs.2.trans (by linarith [mResonance_bounds.2])⟩
  have hU0 := U2_00_pos; have hU1 := U2_10_pos
  have hr_lo : 2.7 < 3 - 2 * s - s ^ 2 := by nlinarith [hs.1, hs.2, mResonance_bounds.2]
  have hr1 : 1.64 < Real.sqrt (3 - 2 * s - s ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hden_pos : 0 < 3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2) := by positivity
  have hden13 : 13 < 3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2) := by
    nlinarith [mul_lt_mul hr_lo hr1.le (by norm_num) (by linarith)]
  have h2 : 20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
      (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2)) < 2 := by
    rw [div_lt_iff₀ hden_pos]
    have : 0 ≤ s ^ 2 := sq_nonneg s
    have : s * (9 - 4 * s ^ 2 - s ^ 3) ≤ 9 * s := by nlinarith [hs.1]
    norm_num [U2_10_def]; linarith [hs.2, mResonance_bounds.2]
  have h1 : 2 < 10 * U2_00 * (1 + 2 * s) := by norm_num [U2_00_def]; linarith [hs.1]
  rw [bEccDeriv_def]; linarith [show (-1 : ℝ) * 20 * U2_10 *
    (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
    (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2)) =
    -(20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
    (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))) by ring]

private lemma cEccDeriv_neg_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < cEccDeriv (-1) s := by
  have hrad := rad_pos_of_Icc_half hs
  have h1s0 : 0 < 1 - s := by linarith [hs.2]
  have hU0 := U2_00_pos; have hU1 := U2_10_pos; have hr := Real.sqrt_pos.mpr hrad
  rw [cEccDeriv_def]
  have hneg1 : -1 * 20 * U2_10 * (8 * s ^ 2) /
      (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num [U2_10_def]) (by positivity)) (by positivity)
  linarith

private lemma yStar_0097_bounds :
    yStarNum 0.097 < -0.35 ∧ -1.2 < yStarDen 0.097 ∧ yStarDen 0.097 < 0 := by
  set r97 := Real.sqrt (3 - 2 * 0.097 - 0.097 ^ 2)
  have hsq_lo : 1.672 < r97 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq_hi : r97 < 1.673 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr_pos : 0 < 3 * (1 - (0.097 : ℝ)) * r97 := by positivity
  have hbc := bcNeg_bounds_interval (s := 0.097) (s₁ := 0.097) (s₂ := 0.097) ⟨le_rfl, le_rfl⟩
    (by norm_num) (by norm_num) (R₁ := 1.672) (R₂ := 1.673) (by norm_num) (by norm_num)
  norm_num [U2_00_def, U2_10_def] at hbc
  have hbBar : -1.5 < bBar 0.097 := by
    rw [bBar_def, show Real.sqrt (3 - 2 * 0.097 - 0.097 ^ 2) = r97 from rfl]
    have hd : 20 * U2_10 * (0.097 : ℝ) ^ 2 * (0.097 ^ 2 + 4 * 0.097 - 3) /
        (3 * (1 - 0.097) * r97) ≤ -0.059 := by
      rw [div_le_iff₀ hr_pos]; norm_num [U2_10_def]; linarith
    have h1 : (-1.552 : ℝ) < -10 * U2_00 * 0.097 * (0.097 + 2) := by norm_num [U2_00_def]
    have hsub := sub_le_sub_left hd (-10 * U2_00 * 0.097 * (0.097 + 2))
    linarith
  have hcBar_lo : -357.5 < cBar 0.097 := by
    rw [cBar_def, show Real.sqrt (3 - 2 * 0.097 - 0.097 ^ 2) = r97 from rfl]
    have hd : 80 * U2_10 * (8 * (0.097 : ℝ) ^ 3 + 5 * 0.097 ^ 2 - 60 * 0.097 + 45) /
        (3 * (1 - 0.097) * r97) ≤ 380.4 := by
      rw [div_le_iff₀ hr_pos]; norm_num [U2_10_def]; linarith
    have h1 : (23.4 : ℝ) ≤ 8 * U2_00 * (5 - 12 * 0.097) := by norm_num [U2_00_def]
    linarith
  have hcBar_hi : cBar 0.097 < -354.5 := by
    rw [cBar_def, show Real.sqrt (3 - 2 * 0.097 - 0.097 ^ 2) = r97 from rfl]
    have hd : 378 ≤ 80 * U2_10 * (8 * (0.097 : ℝ) ^ 3 + 5 * 0.097 ^ 2 - 60 * 0.097 + 45) /
        (3 * (1 - 0.097) * r97) := by
      rw [le_div_iff₀ hr_pos]; norm_num [U2_10_def]; linarith
    have h1 : 8 * U2_00 * (5 - 12 * (0.097 : ℝ)) < 23.5 := by norm_num [U2_00_def]
    linarith
  rw [yStarNum_def, yStarDen_def, aEcc_def, aBar_def]; norm_num
  exact ⟨by linarith [hbc.1], by linarith [hbc.2.2.1], by linarith [hbc.2.2.2]⟩

private lemma yStarDen_neg_on {s : ℝ} (hs : s ∈ Set.Icc (0.08 : ℝ) 0.097) : yStarDen s < 0 := by
  have h97 : (0.097 : ℝ) ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨by linarith [mResonance_bounds.2], by linarith [mResonance_bounds.1]⟩
  exact (yStarDen_strictMonoOn.monotoneOn
    ⟨by linarith [mResonance_bounds.2, hs.1], hs.2.trans h97.2⟩ h97 hs.2).trans_lt
    yStar_0097_bounds.2.2

private lemma HCal_pos_of_ge_0097 {s yHat L : ℝ}
    (hs : s ∈ Set.Icc (0.097 : ℝ) mResonance) (hy : yHat ∈ Set.Icc hatYMin (1 / 2))
    (hG : GCalNeg s yHat L = 0) : 0 < HCal s yHat L := by
  have h97 : (0.097 : ℝ) ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨by linarith [mResonance_bounds.2], by linarith [mResonance_bounds.1]⟩
  have hs_cc : s ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨by linarith [mResonance_bounds.2, hs.1], hs.2⟩
  have hb := bEccNeg_pos_of_Icc hs_cc; have hc := cEccNeg_pos_of_Icc hs_cc
  have hy0 : 0 < yHat := hatYMin_pos.trans_le hy.1
  have hNum_s := (yStarNum_strictAntiOn.antitoneOn h97 hs_cc hs.1).trans_lt yStar_0097_bounds.1
  have hDen_s := yStar_0097_bounds.2.1.trans_le (yStarDen_strictMonoOn.monotoneOn h97 hs_cc hs.1)
  have hy2 : yHat ^ 2 ≤ 1 / 4 := pow_le_pow_left₀ hy0.le hy.2 2 |>.trans (by norm_num)
  have hmul := HCal_eq_of_GCalNeg_zero
    (rad_pos_of_Icc_half ⟨by linarith [hs.1], by linarith [hs.2, mResonance_bounds.2]⟩) hy0 hG
  have hbc_pos : 0 < bEccNeg s + cEccNeg s * yHat ^ 2 := by positivity
  nlinarith

private lemma HCal_neg_of_le_008 {s yHat L : ℝ}
    (hs : s ∈ Set.Icc (2 / 5 * mResonance) 0.08) (hy : yHat ∈ Set.Icc hatYMin (1 / 2))
    (hL : L ∈ Set.Ioc 0 LMax) (hG : GCalNeg s yHat L = 0) : HCal s yHat L < 0 := by
  have hs_cc : s ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨hs.1, hs.2.trans (by linarith [mResonance_bounds.1])⟩
  have hs_half : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2]⟩
  have hrad := rad_pos_of_Icc_half hs_half
  have h1s0 : 0 < 1 - s := by linarith [hs.2]
  have hb := bEccNeg_pos_of_Icc hs_cc; have hc := cEccNeg_pos_of_Icc hs_cc
  have hy0 : 0 < yHat := hatYMin_pos.trans_le hy.1
  have hdel := delta_pos hL.1
  have hdel_le : delta L ≤ 0.1198 := by
    have h1 := delta_strictMonoOn.monotoneOn hL.1.le LMax_pos.le hL.2
    rw [← deltaMax_eq] at h1; linarith [deltaMax_tight_bounds.2]
  have hbd_le : bEccDeriv (-1) s ≤ 10 := by
    rw [bEccDeriv_def]
    have hU1 := U2_10_pos; have hr := Real.sqrt_pos.mpr hrad
    have h9 : 0 ≤ 9 - 4 * s ^ 2 - s ^ 3 := by nlinarith [hs_half.1, hs_half.2]
    have hsub : 0 ≤ 20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
        (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2)) := by positivity [hs_half.1]
    have h1 : 10 * U2_00 * (1 + 2 * s) ≤ 10 := by norm_num [U2_00_def]; linarith [hs.2]
    linarith [show (-1 : ℝ) * 20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
      (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2)) =
      -(20 * U2_10 * (2 * s * (9 - 4 * s ^ 2 - s ^ 3)) /
      (3 * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))) by ring]
  have hcd_le : cEccDeriv (-1) s ≤ 20 := by
    rw [cEccDeriv_def]
    have hU1 := U2_10_pos; have hr := Real.sqrt_pos.mpr hrad
    have hr1 : 1 < Real.sqrt (3 - 2 * s - s ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith [hs_half.1, hs_half.2])
    have hdiv : 20 * U2_10 * (8 * s ^ 2) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : s ^ 2 ≤ 0.08 ^ 2 := pow_le_pow_left₀ hs_half.1 hs.2 2
      norm_num [U2_10_def]; nlinarith [hs_half.1, hs.2]
    have h1 : 24 * U2_00 < 19 := by norm_num [U2_00_def]
    linarith [show 24 * U2_00 - -1 * 20 * U2_10 * (8 * s ^ 2) /
      (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) = 24 * U2_00 +
      20 * U2_10 * (8 * s ^ 2) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) by ring]
  have hy3 : yHat ^ 3 ≤ 1 / 8 := pow_le_pow_left₀ hy0.le hy.2 3 |>.trans (by norm_num)
  have hy5 : yHat ^ 5 ≤ 1 / 32 := pow_le_pow_left₀ hy0.le hy.2 5 |>.trans (by norm_num)
  have hbd0 := bEccDeriv_neg_pos ⟨hs_half.1, hs_cc.2⟩; have hcd0 := cEccDeriv_neg_pos hs_half
  have hgd_le : GCalDerivS (-1) s yHat L ≤ aEccDeriv s + 0.5 := by
    rw [GCalDerivS_def, show 2 * (alpha L) ^ 3 * L ^ 4 * rho = 2 * delta L by rw [delta_def]; ring]
    have hpos : 0 ≤ bEccDeriv (-1) s * yHat ^ 3 + cEccDeriv (-1) s * yHat ^ 5 := by positivity
    nlinarith [pow_nonneg hy0.le 3, pow_nonneg hy0.le 5]
  rw [GCalNeg_eq_delta] at hG
  have h3 :
      3 * (-aEcc s) ≤ 2 * delta L * (3 * bEccNeg s * yHat ^ 3 + 5 * cEccNeg s * yHat ^ 5) := by
    have hge : 3 * (bEccNeg s * yHat ^ 3 + cEccNeg s * yHat ^ 5) ≤
        3 * bEccNeg s * yHat ^ 3 + 5 * cEccNeg s * yHat ^ 5 := by
      nlinarith [pow_pos hy0 3, pow_pos hy0 5]
    nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 2 * delta L)]
  rw [HCal_def]
  have hpoly : s * (aEccDeriv s + 0.5) + 3 * aEcc s < 0 := by
    rw [aEccDeriv_def, aEcc_def]; nlinarith [hs_half.1, hs.2]
  nlinarith [hs_half.1]

private lemma critical_point_iff_sMin_sMax {s yHat L : ℝ} (hL : L ∈ Set.Icc LMin LMax)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) (hs : s ∈ Set.Icc (2 / 5 * mResonance) mResonance)
    (hG : GCalNeg s yHat L = 0) :
    HCal s yHat L = 0 ↔ s ∈ Set.Icc sMin sMax ∧ yHat = yHatStar s ∧ L = LStar s := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
  have hy_pos : 0 < yHat := hatYMin_pos.trans_le hy.1
  constructor
  · intro hH
    have hs_in : s ∈ Set.Icc (0.08 : ℝ) 0.097 :=
      ⟨by by_contra h; push Not at h; exact (HCal_neg_of_le_008 ⟨hs.1, h.le⟩ hy hL_ioc hG).ne hH,
       by by_contra h; push Not at h; exact (HCal_pos_of_ge_0097 ⟨h.le, hs.2⟩ hy hG).ne' hH⟩
    have hmul := HCal_eq_of_GCalNeg_zero
      (rad_pos_of_Icc_half ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩) hy_pos hG
    rw [hH, mul_zero] at hmul; have hdn := yStarDen_neg_on hs_in
    have hy_sq : yHat ^ 2 = yStarNum s / yStarDen s := by rw [eq_div_iff hdn.ne]; linarith
    have hy_eq : yHat = yHatStar s := by rw [yHatStar_def, ← hy_sq, Real.sqrt_sq hy_pos.le]
    have ha_pos : 0 < aOfL L := by rw [aOfL_def]; exact div_pos (pow_pos hL_ioc.1 2) mu_pos
    rw [GCalNeg_eq_delta, hy_eq, delta_eq_pow_five] at hG
    have hmu := mu_pos; have hrho := rho_pos; have haM := aM_pos
    have hys : 0 < yHatStar s := hy_eq ▸ hy_pos
    have hb := bEccNeg_pos_of_Icc hs; have hc := cEccNeg_pos_of_Icc hs
    have hden_pos :
        0 < 2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5) := by
      positivity
    have ha5 : aOfL L ^ 5 = -aEcc s * aM ^ 3 /
        (2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5)) := by
      rw [eq_div_iff hden_pos.ne']; field_simp [aM_pos.ne'] at hG ⊢; linarith
    have ha_eq : aOfL L = aStar s := by
      rw [aStar_def, ← ha5, ← Real.rpow_natCast (aOfL L) 5, ← Real.rpow_mul ha_pos.le]; norm_num
    have hL_eq : L = LStar s := by rw [LStar_def, ← ha_eq, LOfA_aOfL hL_ioc.1.le]
    have ha_le : aStar s ≤ aMax := ha_eq ▸ ((aOfL_mem_iff hL_ioc.1).mpr hL).2
    have hs_ge : sMin ≤ s := by
      by_contra hlt; push Not at hlt
      have := aStar_strictAntiOn hs_in ⟨by linarith [sMin_bounds.1],
        by linarith [sMin_bounds.2]⟩ hlt
      linarith [sMin_spec.2]
    have hs_le : s ≤ sMax := by
      by_contra hlt; push Not at hlt
      have := yHatStar_strictMonoOn ⟨by linarith [sMax_bounds.1],
        by linarith [sMax_bounds.2]⟩ hs_in hlt
      linarith [sMax_spec.2, hy_eq ▸ hy.2]
    exact ⟨⟨hs_ge, hs_le⟩, hy_eq, hL_eq⟩
  · rintro ⟨hs_mm, rfl, rfl⟩; exact (lem_yaast.2.2.2.2.2.2.2.2.2.1 s hs_mm).2.2.2

/-! ### Section 2: Family `(\pi, y)` (`lem_Gammanegincreasing`, `prop_fixedpointscaseneg`) -/

/-- Normalized angular momentum curve `\hat\Gamma_-(\hat y; L) = \hat y \, s_-(\hat y; L)`. -/
noncomputable def hatGammaNeg (yHat L : ℝ) : ℝ := yHat * sNegFun yHat L
/-- Lower threshold `\hat\Gamma_{\min}^-(L) = \hat\Gamma_-(\hat y_{\min}; L)` for `(\pi, y)`. -/
noncomputable def hatGammaMinNeg (L : ℝ) : ℝ := hatGammaNeg hatYMin L
/-- Upper boundary curve `\hat\Gamma_{\max}^-(L) = \hat\Gamma_-(1/2; L)` for `(\pi, y)`. -/
noncomputable def hatGammaMaxNeg (L : ℝ) : ℝ := hatGammaNeg (1 / 2) L
/-- Inverse turning-point parameter `s_*(L) \in [s_{\min}, s_{\max}]` solving `L_*(s) = L`. -/
noncomputable def sStarInv (L : ℝ) : ℝ :=
  Classical.epsilon (fun s ↦ s ∈ Set.Icc sMin sMax ∧ LStar s = L)
/-- Turning-point action `\hat y_{\max}(L) = \hat y_*(s_*(L))` on `(\pi, y)`. -/
noncomputable def yHatMax (L : ℝ) : ℝ := yHatStar (sStarInv L)
/-- Turning-point threshold `\hat\Gamma_*^-(L)` (`= \hat\Gamma_{\max}^-(L)` for
`L \le L_*(s_{\max})`, and `\hat y_{\max}(L) s_*(L)` for `L > L_*(s_{\max})`). -/
noncomputable def hatGammaStarNeg (L : ℝ) : ℝ :=
  if L ≤ LStar sMax then hatGammaMaxNeg L else yHatMax L * sStarInv L
/-- Unique normalized action `\hat y_-(\hat\Gamma; L)` on
`[\hat\Gamma_{\min}^-(L), \hat\Gamma_{\max}^-(L)]`. -/
noncomputable def yHatNeg (gammaHat L : ℝ) : ℝ :=
  Classical.epsilon (fun yHat ↦ yHat ∈ Set.Icc hatYMin (1 / 2) ∧ hatGammaNeg yHat L = gammaHat)
/-- Lower normalized action branch `\hat y_-^1(\hat\Gamma; L) \in [\hat y_{\min}, \hat y_{\max}(L)]`
for `L > L_*(s_{\max})`. -/
noncomputable def yHatNeg1 (gammaHat L : ℝ) : ℝ :=
  Classical.epsilon
    (fun yHat ↦ yHat ∈ Set.Icc hatYMin (yHatMax L) ∧ hatGammaNeg yHat L = gammaHat)
/-- Upper normalized action branch `\hat y_-^2(\hat\Gamma; L) \in [\hat y_{\max}(L), 1/2]`
for `L > L_*(s_{\max})`. -/
noncomputable def yHatNeg2 (gammaHat L : ℝ) : ℝ :=
  Classical.epsilon
    (fun yHat ↦ yHat ∈ Set.Icc (yHatMax L) (1 / 2) ∧ hatGammaNeg yHat L = gammaHat)
/-- Physical action `y_-(\Gamma; L) = L \hat y_-(\Gamma / L; L)` on `(\pi, y)`. -/
noncomputable def yNeg (Γ L : ℝ) : ℝ := L * yHatNeg (Γ / L) L
/-- Lower physical action branch `y_-^1(\Gamma; L) = L \hat y_-^1(\Gamma / L; L)`. -/
noncomputable def yNeg1 (Γ L : ℝ) : ℝ := L * yHatNeg1 (Γ / L) L
/-- Upper physical action branch `y_-^2(\Gamma; L) = L \hat y_-^2(\Gamma / L; L)`. -/
noncomputable def yNeg2 (Γ L : ℝ) : ℝ := L * yHatNeg2 (Γ / L) L

lemma hatGammaNeg_def (yHat L : ℝ) : hatGammaNeg yHat L = yHat * sNegFun yHat L := rfl
lemma hatGammaMinNeg_def (L : ℝ) : hatGammaMinNeg L = hatGammaNeg hatYMin L := rfl
lemma hatGammaMaxNeg_def (L : ℝ) : hatGammaMaxNeg L = hatGammaNeg (1 / 2) L := rfl
lemma sStarInv_def (L : ℝ) :
    sStarInv L = Classical.epsilon (fun s ↦ s ∈ Set.Icc sMin sMax ∧ LStar s = L) := rfl
lemma yHatMax_def (L : ℝ) : yHatMax L = yHatStar (sStarInv L) := rfl
lemma hatGammaStarNeg_def (L : ℝ) :
    hatGammaStarNeg L = if L ≤ LStar sMax then hatGammaMaxNeg L else yHatMax L * sStarInv L := rfl
lemma yHatNeg_def (gammaHat L : ℝ) : yHatNeg gammaHat L =
    Classical.epsilon (fun yHat ↦ yHat ∈ Set.Icc hatYMin (1 / 2) ∧ hatGammaNeg yHat L = gammaHat) :=
  rfl
lemma yHatNeg1_def (gammaHat L : ℝ) : yHatNeg1 gammaHat L =
    Classical.epsilon
      (fun yHat ↦ yHat ∈ Set.Icc hatYMin (yHatMax L) ∧ hatGammaNeg yHat L = gammaHat) := rfl
lemma yHatNeg2_def (gammaHat L : ℝ) : yHatNeg2 gammaHat L =
    Classical.epsilon
      (fun yHat ↦ yHat ∈ Set.Icc (yHatMax L) (1 / 2) ∧ hatGammaNeg yHat L = gammaHat) := rfl
lemma yNeg_def (Γ L : ℝ) : yNeg Γ L = L * yHatNeg (Γ / L) L := rfl
lemma yNeg1_def (Γ L : ℝ) : yNeg1 Γ L = L * yHatNeg1 (Γ / L) L := rfl
lemma yNeg2_def (Γ L : ℝ) : yNeg2 Γ L = L * yHatNeg2 (Γ / L) L := rfl

private lemma sIcc_min_max_sub {s : ℝ} (hs : s ∈ Set.Icc sMin sMax) :
    s ∈ Set.Icc (0.08 : ℝ) 0.097 :=
  ⟨by linarith [sMin_bounds.1, hs.1], by linarith [sMax_bounds.2, hs.2]⟩

private lemma LStar_continuousOn_Icc : ContinuousOn LStar (Set.Icc sMin sMax) := by
  intro s hs
  have hs_in := sIcc_min_max_sub hs
  have hrad := rad_pos_of_Icc_half (s := s) ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
  have h1s : 1 - s ≠ 0 := (one_sub_ne_zero_of_rad_pos hrad).1
  have hr_ne : Real.sqrt (3 - 2 * s - s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hrad
  have hc_rad : ContinuousAt (fun t : ℝ ↦ Real.sqrt (3 - 2 * t - t ^ 2)) s := by fun_prop
  have hc_bN : ContinuousAt (fun t ↦ bEccNeg t) s := by
    simp_rw [bEccNeg_def, bEcc_def]; fun_prop (disch := positivity)
  have hc_cN : ContinuousAt (fun t ↦ cEccNeg t) s := by
    simp_rw [cEccNeg_def, cEcc_def]; fun_prop (disch := positivity)
  have hc_bB : ContinuousAt (fun t ↦ bBar t) s := by
    simp_rw [bBar_def]; fun_prop (disch := positivity)
  have hc_cB : ContinuousAt (fun t ↦ cBar t) s := by
    simp_rw [cBar_def]; fun_prop (disch := positivity)
  have hc_num : ContinuousAt (fun t ↦ yStarNum t) s := by
    simp_rw [yStarNum_def, aEcc_def, aBar_def]; fun_prop
  have hc_den : ContinuousAt (fun t ↦ yStarDen t) s := by
    simp_rw [yStarDen_def, aEcc_def, aBar_def]; fun_prop
  have hden_ne : yStarDen s ≠ 0 := (yStarDen_neg_on hs_in).ne
  have hc_yH : ContinuousAt (fun t ↦ yHatStar t) s := by
    simp_rw [yHatStar_def]; exact (hc_num.div hc_den hden_ne).sqrt
  have hs_cc : s ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨by linarith [mResonance_bounds.2, hs_in.1], by linarith [hs_in.2, mResonance_bounds.1]⟩
  have hb := bEccNeg_pos_of_Icc hs_cc; have hc := cEccNeg_pos_of_Icc hs_cc
  have hy_pos : 0 < yHatStar s :=
    hatYMin_pos.trans_le (lem_yaast.2.2.2.2.2.2.2.2.2.1 s hs).1.1
  have hmu := mu_pos; have hrho := rho_pos
  have hc_aS : ContinuousAt (fun t ↦ aStar t) s := by
    simp_rw [aStar_def, aEcc_def]
    refine ContinuousAt.rpow_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))
      (Or.inr (by norm_num))
  have hc_LS : ContinuousAt (fun t ↦ LStar t) s := by
    simp_rw [LStar_def, LOfA_def]; exact (continuousAt_const.mul hc_aS).sqrt
  exact hc_LS.continuousWithinAt

lemma sStarInv_spec {L : ℝ} (hL : L ∈ Set.Icc (LStar sMax) LMax) :
    sStarInv L ∈ Set.Icc sMin sMax ∧ LStar (sStarInv L) = L :=
  Classical.epsilon_spec (intermediate_value_Icc' sMin_lt_sMax.le LStar_continuousOn_Icc
    ⟨hL.1, LStar_sMin_eq.symm ▸ hL.2⟩)

lemma sStarInv_eq_iff {s L : ℝ} (hs : s ∈ Set.Icc sMin sMax)
    (hL : L ∈ Set.Icc (LStar sMax) LMax) :
    LStar s = L ↔ s = sStarInv L := by
  have hsp := sStarInv_spec hL
  exact ⟨fun h ↦ LStar_strictAntiOn.injOn (sIcc_min_max_sub hs) (sIcc_min_max_sub hsp.1)
    (h.trans hsp.2.symm), by rintro rfl; exact hsp.2⟩

/-- Strict anti-monotonicity of `L \mapsto s_*(L)` on `[L_*(s_{\max}), L_{\max}]`. -/
theorem sStarInv_strictAntiOn : StrictAntiOn sStarInv (Set.Icc (LStar sMax) LMax) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  have h1 := sStarInv_spec hL₁; have h2 := sStarInv_spec hL₂
  by_contra hle; push Not at hle
  have := LStar_strictAntiOn.antitoneOn (sIcc_min_max_sub h1.1) (sIcc_min_max_sub h2.1) hle
  linarith [h1.2, h2.2]

/-- Strict anti-monotonicity of `L \mapsto \hat y_{\max}(L)` on `[L_*(s_{\max}), L_{\max}]`. -/
theorem yHatMax_strictAntiOn : StrictAntiOn yHatMax (Set.Icc (LStar sMax) LMax) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  exact yHatStar_strictMonoOn (sIcc_min_max_sub (sStarInv_spec hL₂).1)
    (sIcc_min_max_sub (sStarInv_spec hL₁).1) (sStarInv_strictAntiOn hL₁ hL₂ hlt)

lemma yHatMax_LStar_sMax : yHatMax (LStar sMax) = 1 / 2 := by
  have h1 : sStarInv (LStar sMax) = sMax :=
    ((sStarInv_eq_iff ⟨sMin_lt_sMax.le, le_rfl⟩
      ⟨le_rfl, LStar_sMax_mem_Ioo.2.le⟩).mp rfl).symm
  rw [yHatMax_def, h1, sMax_spec.2]

lemma yHatMax_mem_Ioo {L : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax) :
    yHatMax L ∈ Set.Ioo hatYMin (1 / 2) := by
  have hL_cc : L ∈ Set.Icc (LStar sMax) LMax := ⟨hL.1.le, hL.2⟩
  have hsp := sStarInv_spec hL_cc
  have h1 := (lem_yaast.2.2.2.2.2.2.2.2.2.1 (sStarInv L) hsp.1).1.1
  have hy_gt : hatYMin < yHatMax L := by
    have hmono := yHatStar_strictMonoOn.monotoneOn
      (sIcc_min_max_sub ⟨le_rfl, sMin_lt_sMax.le⟩) (sIcc_min_max_sub hsp.1) hsp.1.1
    rw [yHatMax_def]; linarith [hatYMin_bounds.2, yHatStar_sMin_bounds.1]
  have hy_lt : yHatMax L < 1 / 2 := by
    rw [← yHatMax_LStar_sMax]
    exact yHatMax_strictAntiOn ⟨le_rfl, LStar_sMax_mem_Ioo.2.le⟩ hL_cc hL.1
  exact ⟨hy_gt, hy_lt⟩

lemma sNegFun_yHatMax {L : ℝ} (hL : L ∈ Set.Icc (LStar sMax) LMax) :
    sNegFun (yHatMax L) L = sStarInv L := by
  have hsp := sStarInv_spec hL
  have hy := (lem_yaast.2.2.2.2.2.2.2.2.2.1 (sStarInv L) hsp.1).1
  have hG := (lem_yaast.2.2.2.2.2.2.2.2.2.1 (sStarInv L) hsp.1).2.2.1
  rw [← yHatMax_def, hsp.2] at hG
  have hs_cc : sStarInv L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [sMin_bounds.1, hsp.1.1], by linarith [sMax_bounds.2, hsp.1.2]⟩
  exact ((sNegFun_eq_iff hs_cc ⟨hatYMin_pos.trans_le hy.1, hy.2⟩
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1), hL.2⟩).mp hG).symm

lemma hatGammaNeg_yHatMax {L : ℝ} (hL : L ∈ Set.Icc (LStar sMax) LMax) :
    hatGammaNeg (yHatMax L) L = hatGammaStarNeg L := by
  rw [hatGammaStarNeg_def]
  split_ifs with hle
  · have heq : L = LStar sMax := le_antisymm hle hL.1
    subst heq; rw [yHatMax_LStar_sMax, hatGammaMaxNeg_def]
  · rw [hatGammaNeg_def, sNegFun_yHatMax hL]

/-- Strict anti-monotonicity of `L \mapsto \hat\Gamma_*^-(L)` on `[L_*(s_{\max}), L_{\max}]`. -/
theorem hatGammaStarNeg_strictAntiOn :
    StrictAntiOn hatGammaStarNeg (Set.Icc (LStar sMax) LMax) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  have h1 := sStarInv_spec hL₁; have h2 := sStarInv_spec hL₂
  have hs_lt : sStarInv L₂ < sStarInv L₁ := sStarInv_strictAntiOn hL₁ hL₂ hlt
  have hy_lt : yHatStar (sStarInv L₂) < yHatStar (sStarInv L₁) :=
    yHatStar_strictMonoOn (sIcc_min_max_sub h2.1) (sIcc_min_max_sub h1.1) hs_lt
  have hs2_pos : 0 < sStarInv L₂ := by linarith [sMin_bounds.1, h2.1.1]
  have hy2_pos : 0 < yHatStar (sStarInv L₂) :=
    hatYMin_pos.trans_le (lem_yaast.2.2.2.2.2.2.2.2.2.1 (sStarInv L₂) h2.1).1.1
  rw [← hatGammaNeg_yHatMax hL₁, ← hatGammaNeg_yHatMax hL₂,
    hatGammaNeg_def, hatGammaNeg_def, sNegFun_yHatMax hL₁, sNegFun_yHatMax hL₂,
    yHatMax_def, yHatMax_def]
  nlinarith

/-- Quantitative enclosure `0.03836 < \hat\Gamma_*^-(L) < 0.04840` on
`[L_*(s_{\max}), L_{\max}]`. -/
theorem hatGammaStarNeg_bounds {L : ℝ} (hL : L ∈ Set.Icc (LStar sMax) LMax) :
    0.03836 < hatGammaStarNeg L ∧ hatGammaStarNeg L < 0.04840 := by
  have hLMax : LMax ∈ Set.Icc (LStar sMax) LMax := ⟨LStar_sMax_mem_Ioo.2.le, le_rfl⟩
  have hLsMax : LStar sMax ∈ Set.Icc (LStar sMax) LMax := ⟨le_rfl, LStar_sMax_mem_Ioo.2.le⟩
  have h_lo := hatGammaStarNeg_strictAntiOn.antitoneOn hL hLMax hL.2
  have h_hi := hatGammaStarNeg_strictAntiOn.antitoneOn hLsMax hL hL.1
  have hs_LMax : sStarInv LMax = sMin :=
    ((sStarInv_eq_iff ⟨le_rfl, sMin_lt_sMax.le⟩ hLMax).mp LStar_sMin_eq).symm
  have hs_LsMax : sStarInv (LStar sMax) = sMax :=
    ((sStarInv_eq_iff ⟨sMin_lt_sMax.le, le_rfl⟩ hLsMax).mp rfl).symm
  have hv_lo : hatGammaStarNeg LMax = yHatStar sMin * sMin := by
    rw [hatGammaStarNeg_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd LStar_sMax_mem_Ioo.2 (not_lt.mpr h)),
      yHatMax_def, hs_LMax]
  have hv_hi : hatGammaStarNeg (LStar sMax) = (1 / 2) * sMax := by
    rw [hatGammaStarNeg_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      hatGammaMaxNeg_def, hatGammaNeg_def]
    have hsm := sNegFun_yHatMax hLsMax
    rw [yHatMax_LStar_sMax, hs_LsMax] at hsm; rw [hsm]
  obtain ⟨hy1, _⟩ := yHatStar_sMin_bounds; obtain ⟨hs1, _⟩ := sMin_bounds
  obtain ⟨_, hs2⟩ := sMax_bounds
  rw [hv_lo] at h_lo; rw [hv_hi] at h_hi
  exact ⟨by nlinarith, by nlinarith⟩

/-- Strict anti-monotonicity of `L \mapsto \hat\Gamma_-(\hat y; L)` on `(0, L_{\max}]` for
`\hat y \in (0, 1/2]`. -/
theorem hatGammaNeg_strictAntiOn_L {yHat : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    StrictAntiOn (hatGammaNeg yHat) (Set.Ioc 0 LMax) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  set s₁ := sNegFun yHat L₁; have hs₁ := sNegFun_mem_Ioo hy hL₁
  have hs₁_cc : s₁ ∈ Set.Icc (2 / 5 * mResonance) mResonance := ⟨hs₁.1.le, hs₁.2.le⟩
  have hs₁_half : s₁ ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hs₁.1], by linarith [hs₁.2, mResonance_bounds.2]⟩
  have hb := bEccNeg_pos_of_Icc hs₁_cc; have hc := cEccNeg_pos_of_Icc hs₁_cc
  have hG₁ := GCalNeg_sNegFun hy hL₁; rw [GCalNeg_eq_delta] at hG₁
  have hy3 := pow_pos hy.1 3; have hy5 := pow_pos hy.1 5
  have hbc_pos : 0 < bEccNeg s₁ * yHat ^ 3 + cEccNeg s₁ * yHat ^ 5 := by positivity
  have hdel_lt := delta_strictMonoOn hL₁.1.le hL₂.1.le hlt
  have hG₂ : 0 < GCalNeg s₁ yHat L₂ := by rw [GCalNeg_eq_delta]; nlinarith
  rw [hatGammaNeg_def, hatGammaNeg_def]
  exact mul_lt_mul_of_pos_left (sNegFun_lt_of_GCalNeg_pos hs₁_half hy hL₂ hG₂) hy.1

/-- Strict anti-monotonicity of `\hat\Gamma_{\min}^-` on `(0, L_{\max}]`. -/
theorem hatGammaMinNeg_strictAntiOn : StrictAntiOn hatGammaMinNeg (Set.Ioc 0 LMax) :=
  fun _ h1 _ h2 hlt ↦
    hatGammaNeg_strictAntiOn_L ⟨hatYMin_pos, by linarith [hatYMin_bounds.2]⟩ h1 h2 hlt

/-- Strict anti-monotonicity of `\hat\Gamma_{\max}^-` on `(0, L_{\max}]`. -/
theorem hatGammaMaxNeg_strictAntiOn : StrictAntiOn hatGammaMaxNeg (Set.Ioc 0 LMax) :=
  fun _ h1 _ h2 hlt ↦ hatGammaNeg_strictAntiOn_L ⟨by norm_num, le_rfl⟩ h1 h2 hlt

/-- Quantitative bounds `0.013574 < \hat\Gamma_{\min}^-(L_{\max})` and
`\hat\Gamma_{\min}^-(L_{\min}) < 0.013585`. -/
theorem hatGammaMinNeg_bounds :
    0.013574 < hatGammaMinNeg LMax ∧ hatGammaMinNeg LMin < 0.013585 := by
  have hy_ioc : hatYMin ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos, by linarith [hatYMin_bounds.2]⟩
  have h1 : 0.013574 < hatGammaMinNeg LMax := by
    have hG := GCalNeg_point_lt_zero (s := 0.116436) (yHat := hatYMin) (L := LMax)
      ⟨by norm_num, by norm_num⟩ hy_ioc (R₁ := 1.659388) (R₂ := 1.659390) (del_lo := 0.119777)
      (del_hi := 0.119778) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨deltaMax_eq ▸ deltaMax_tight_bounds.1.le, deltaMax_eq ▸ deltaMax_tight_bounds.2.le⟩
      (by
        dsimp only
        have hy_lo : (0.11658 : ℝ) < hatYMin := hatYMin_bounds.1
        have hy_hi : hatYMin < (0.11660 : ℝ) := hatYMin_bounds.2
        have hy3_lo : (0.11658 : ℝ) ^ 3 ≤ hatYMin ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hy_lo.le 3
        have hy3_hi : hatYMin ^ 3 ≤ (0.11660 : ℝ) ^ 3 :=
          pow_le_pow_left₀ hatYMin_pos.le hy_hi.le 3
        have hy5_lo : (0.11658 : ℝ) ^ 5 ≤ hatYMin ^ 5 :=
          pow_le_pow_left₀ (by norm_num) hy_lo.le 5
        have hy5_hi : hatYMin ^ 5 ≤ (0.11660 : ℝ) ^ 5 :=
          pow_le_pow_left₀ hatYMin_pos.le hy_hi.le 5
        norm_num [aEcc_def, U2_00_def, U2_10_def]; exact ⟨by linarith, by linarith⟩)
    rw [hatGammaMinNeg_def, hatGammaNeg_def]
    have hs_gt := sNegFun_gt_of_GCalNeg_neg (s := 0.116436) ⟨by norm_num, by norm_num⟩ hy_ioc
      LMax_mem_Ioc hG
    nlinarith [hatYMin_bounds.1]
  have h2 : hatGammaMinNeg LMin < 0.013585 := by
    have hs_lt := (sNegFun_mem_Ioo hy_ioc LMin_mem_Ioc).2
    have hlt : hatGammaMinNeg LMin < hatGammaMinPlus := by
      rw [hatGammaMinNeg_def, hatGammaNeg_def, hatGammaMinPlus_def]
      exact mul_lt_mul_of_pos_left hs_lt hatYMin_pos
    linarith [hatGammaMinPlus_bounds.2]
  exact ⟨h1, h2⟩

/-- Quantitative enclosure `\hat\Gamma_{\max}^-(L) \in (0.027639, 0.058245)` on
`[L_{\min}, L_{\max}]`. -/
theorem hatGammaMaxNeg_bounds {L : ℝ} (hL : L ∈ Set.Icc LMin LMax) :
    0.027639 < hatGammaMaxNeg L ∧ hatGammaMaxNeg L < 0.058245 := by
  have hy_half : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1 : 0.027639 < hatGammaMaxNeg LMax := by
    have hG := GCalNeg_point_lt_zero (s := 0.055278) (yHat := 1 / 2) (L := LMax)
      ⟨by norm_num, by norm_num⟩ hy_half (R₁ := 1.698937) (R₂ := 1.698938) (del_lo := 0.119777)
      (del_hi := 0.119778) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨deltaMax_eq ▸ deltaMax_tight_bounds.1.le, deltaMax_eq ▸ deltaMax_tight_bounds.2.le⟩
      ⟨by norm_num [aEcc_def, U2_00_def, U2_10_def], by norm_num [aEcc_def, U2_00_def, U2_10_def]⟩
    rw [hatGammaMaxNeg_def, hatGammaNeg_def]
    linarith [sNegFun_gt_of_GCalNeg_neg (s := 0.055278) ⟨by norm_num, by norm_num⟩ hy_half
      LMax_mem_Ioc hG]
  have h2 : hatGammaMaxNeg LMin < 0.058245 := by
    have hG := GCalNeg_point_pos (s := 0.116490) (yHat := 1 / 2) (L := LMin)
      ⟨by norm_num, by norm_num⟩ hy_half (R₁ := 1.659352) (R₂ := 1.659353) (del_lo := 0.00005202)
      (del_hi := 0.00005203) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨deltaMin_bounds.1.le, deltaMin_bounds.2.le⟩
      ⟨by norm_num [aEcc_def, U2_00_def, U2_10_def], by norm_num [aEcc_def, U2_00_def, U2_10_def]⟩
    rw [hatGammaMaxNeg_def, hatGammaNeg_def]
    linarith [sNegFun_lt_of_GCalNeg_pos (s := 0.116490) ⟨by norm_num, by norm_num⟩ hy_half
      LMin_mem_Ioc hG]
  have hL' : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
  exact ⟨h1.trans_le (hatGammaMaxNeg_strictAntiOn.antitoneOn hL' LMax_mem_Ioc hL.2),
    (hatGammaMaxNeg_strictAntiOn.antitoneOn LMin_mem_Ioc hL' hL.1).trans_lt h2⟩

private lemma sFun_contDiffAt_y_neg {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc 0 LMax) :
    ContDiffAt ℝ ω (fun y ↦ sNegFun y L) yHat :=
  ContDiffAt.comp (g := Function.uncurry sNegFun) (f := fun y ↦ (y, L)) yHat
    (sNegFun_contDiffAt_omega hy hL) (contDiffAt_id.prodMk contDiffAt_const)

private lemma hatGammaNeg_continuousOn {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    ContinuousOn (fun yHat ↦ hatGammaNeg yHat L) (Set.Icc hatYMin (1 / 2)) := fun yHat hy ↦
  ((continuousAt_id (x := yHat)).fun_mul
    (sFun_contDiffAt_y_neg ⟨hatYMin_pos.trans_le hy.1, hy.2⟩ hL).continuousAt).continuousWithinAt

private lemma hatGammaNeg_y_deriv_aux {yHat L : ℝ} (hy : yHat ∈ Set.Ioo 0 (1 / 2))
    (hL : L ∈ Set.Ioc 0 LMax) :
    HasDerivAt (fun y ↦ hatGammaNeg y L)
      (HCal (sNegFun yHat L) yHat L / GCalDerivS (-1) (sNegFun yHat L) yHat L) yHat := by
  have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hy.1, hy.2.le⟩
  have hdiff := (sFun_contDiffAt_y_neg hy_ioc hL).differentiableAt (by simp)
  set s := sNegFun yHat L; have hs' := hdiff.hasDerivAt
  have hs_oo := sNegFun_mem_Ioo hy_ioc hL
  have hs_cc : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hs_oo.1], by linarith [hs_oo.2, mResonance_bounds.2]⟩
  have hrad := rad_pos_of_Icc_half hs_cc
  have hy3 := (hasDerivAt_pow 3 yHat).congr_deriv
    (show ((3 : ℕ) : ℝ) * yHat ^ 2 = 3 * yHat ^ 2 by norm_num)
  have hy5 := (hasDerivAt_pow 5 yHat).congr_deriv
    (show ((5 : ℕ) : ℝ) * yHat ^ 4 = 5 * yHat ^ 4 by norm_num)
  have hp3 := ((bEcc_hasDerivAt (sgn := -1) hrad).comp yHat hs').fun_mul hy3
  have hp5 := ((cEcc_hasDerivAt (sgn := -1) hrad).comp yHat hs').fun_mul hy5
  have hpoly_d := ((aEcc_hasDerivAt s).comp yHat hs').fun_add
    ((hp3.fun_add hp5).const_mul (2 * delta L))
  have hev : (fun y ↦ aEcc (sNegFun y L) +
      2 * delta L * (bEcc (-1) (sNegFun y L) * y ^ 3 + cEcc (-1) (sNegFun y L) * y ^ 5)) =ᶠ[𝓝 yHat]
      (0 : ℝ → ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun y hy_m ↦ by
      dsimp only
      rw [← bEccNeg_def, ← cEccNeg_def, ← GCalNeg_eq_delta]
      exact GCalNeg_sNegFun ⟨hy_m.1, hy_m.2.le⟩ hL
  have hzero_d := hpoly_d.unique ((hasDerivAt_const yHat (0 : ℝ)).congr_of_eventuallyEq hev)
  dsimp only [Function.comp_apply] at hzero_d
  have hd_pos := GCalDerivS_pos (sgn := -1) (by norm_num) hs_cc hy.1 hL.1
  have hG_eq : aEccDeriv s * deriv (fun y ↦ sNegFun y L) yHat + 2 * delta L *
      ((bEccDeriv (-1) s * deriv (fun y ↦ sNegFun y L) yHat * yHat ^ 3 +
          bEcc (-1) s * (3 * yHat ^ 2)) +
        (cEccDeriv (-1) s * deriv (fun y ↦ sNegFun y L) yHat * yHat ^ 5 +
          cEcc (-1) s * (5 * yHat ^ 4))) =
      GCalDerivS (-1) s yHat L * deriv (fun y ↦ sNegFun y L) yHat + 2 * delta L *
        (3 * bEccNeg s * yHat ^ 2 + 5 * cEccNeg s * yHat ^ 4) := by
    rw [GCalDerivS_def, delta_def, bEccNeg_def, cEccNeg_def]; ring
  have hs'_eq : deriv (fun y ↦ sNegFun y L) yHat =
      -(2 * delta L * (3 * bEccNeg s * yHat ^ 2 + 5 * cEccNeg s * yHat ^ 4)) /
        GCalDerivS (-1) s yHat L := by rw [eq_div_iff hd_pos.ne']; linarith [hzero_d, hG_eq]
  simp_rw [hatGammaNeg_def]
  refine ((hasDerivAt_id' yHat).fun_mul hs').congr_deriv ?_
  rw [hs'_eq, HCal_def]; field_simp [hd_pos.ne']; dsimp [s]; ring

private lemma HCal_hatYMin_pos {L : ℝ} (hL : L ∈ Set.Icc LMin LMax) :
    0 < HCal (sNegFun hatYMin L) hatYMin L := by
  have hy_ioc : hatYMin ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos, by linarith [hatYMin_bounds.2]⟩
  have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
  have hmin := hatGammaMinNeg_bounds.1
  have hanti := hatGammaMinNeg_strictAntiOn.antitoneOn hL_ioc LMax_mem_Ioc hL.2
  simp_rw [hatGammaMinNeg_def, hatGammaNeg_def] at hmin hanti
  have hs_le : sNegFun hatYMin LMax ≤ sNegFun hatYMin L :=
    (mul_le_mul_iff_of_pos_left hatYMin_pos).mp hanti
  have hs_ge : (0.116 : ℝ) ≤ sNegFun hatYMin L := by
    nlinarith [hatYMin_bounds.2, hatYMin_pos]
  exact HCal_pos_of_ge_0097 ⟨by linarith, (sNegFun_mem_Ioo hy_ioc hL_ioc).2.le⟩
    ⟨le_rfl, by linarith [hatYMin_bounds.2]⟩ (GCalNeg_sNegFun hy_ioc hL_ioc)

private lemma HCal_half_neg_of_gt {L : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax) :
    HCal (sNegFun (1 / 2) L) (1 / 2) L < 0 := by
  have hy_half : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hLs_ioc : LStar sMax ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le LStar_sMax_mem_Ioo.1.le, LStar_sMax_mem_Ioo.2.le⟩
  set s := sNegFun (1 / 2) L
  have hs_oo := sNegFun_mem_Ioo hy_half hL_ioc
  have hs_lt_sMax : s < sMax := by
    have hanti := hatGammaMaxNeg_strictAntiOn hLs_ioc hL_ioc hL.1
    have hsm := sNegFun_yHatMax ⟨le_rfl, LStar_sMax_mem_Ioo.2.le⟩
    rw [yHatMax_LStar_sMax,
      ((sStarInv_eq_iff ⟨sMin_lt_sMax.le, le_rfl⟩ ⟨le_rfl, LStar_sMax_mem_Ioo.2.le⟩).mp rfl).symm]
      at hsm
    rw [hatGammaMaxNeg_def, hatGammaNeg_def, hatGammaMaxNeg_def, hatGammaNeg_def, hsm] at hanti
    linarith
  rcases le_or_gt s (0.08 : ℝ) with hle | hgt
  · exact HCal_neg_of_le_008 ⟨hs_oo.1.le, hle⟩ ⟨by linarith [hatYMin_bounds.2], le_rfl⟩ hL_ioc
      (GCalNeg_sNegFun hy_half hL_ioc)
  · have hs_in : s ∈ Set.Icc (0.08 : ℝ) 0.097 := ⟨hgt.le, by linarith [hs_lt_sMax, sMax_bounds.2]⟩
    have hs_half : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
    have hy_lt : yHatStar s < 1 / 2 := by
      rw [← sMax_spec.2]
      exact yHatStar_strictMonoOn hs_in ⟨by linarith [sMax_bounds.1], by linarith [sMax_bounds.2]⟩
        hs_lt_sMax
    have hy_nonneg : 0 ≤ yHatStar s := by rw [yHatStar_def]; exact Real.sqrt_nonneg _
    have hdn : yStarDen s < 0 := yStarDen_neg_on hs_in
    have hy_sq : yStarNum s / yStarDen s < (1 / 2 : ℝ) ^ 2 := by
      rw [yHatStar_def] at hy_lt
      exact (Real.sqrt_lt' (by norm_num)).mp hy_lt
    have hdiff : yStarDen s * (1 / 2 : ℝ) ^ 2 - yStarNum s < 0 := by
      rw [div_lt_iff_of_neg hdn] at hy_sq; linarith
    have hs_cc : s ∈ Set.Icc (2 / 5 * mResonance) mResonance := ⟨hs_oo.1.le, hs_oo.2.le⟩
    have hbc : 0 < bEccNeg s + cEccNeg s * (1 / 2 : ℝ) ^ 2 := by
      have := bEccNeg_pos_of_Icc hs_cc; have := cEccNeg_pos_of_Icc hs_cc; positivity
    have hmul := HCal_eq_of_GCalNeg_zero (rad_pos_of_Icc_half hs_half)
      (by norm_num : (0 : ℝ) < 1 / 2) (GCalNeg_sNegFun hy_half hL_ioc)
    nlinarith

private lemma HCal_continuousOn {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    ContinuousOn (fun yHat ↦ HCal (sNegFun yHat L) yHat L) (Set.Icc hatYMin (1 / 2)) := by
  intro yHat hy
  have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos.trans_le hy.1, hy.2⟩
  have hs_cont : ContinuousAt (fun y ↦ sNegFun y L) yHat :=
    (sFun_contDiffAt_y_neg hy_ioc hL).continuousAt
  have hs_oo := sNegFun_mem_Ioo hy_ioc hL
  have hrad := rad_pos_of_Icc_half (s := sNegFun yHat L)
    ⟨by linarith [mResonance_pos, hs_oo.1], by linarith [hs_oo.2, mResonance_bounds.2]⟩
  have h1s : 1 - sNegFun yHat L ≠ 0 := (one_sub_ne_zero_of_rad_pos hrad).1
  have hc_b : ContinuousAt (fun y ↦ bEccNeg (sNegFun y L)) yHat := by
    simp_rw [bEccNeg_def, bEcc_def]; fun_prop (disch := positivity)
  have hc_c : ContinuousAt (fun y ↦ cEccNeg (sNegFun y L)) yHat := by
    simp_rw [cEccNeg_def, cEcc_def]; fun_prop (disch := positivity)
  have hc_bd : ContinuousAt (fun y ↦ bEccDeriv (-1) (sNegFun y L)) yHat := by
    simp_rw [bEccDeriv_def]; fun_prop (disch := positivity)
  have hc_cd : ContinuousAt (fun y ↦ cEccDeriv (-1) (sNegFun y L)) yHat := by
    simp_rw [cEccDeriv_def]; fun_prop (disch := positivity)
  have hc_g : ContinuousAt (fun y ↦ GCalDerivS (-1) (sNegFun y L) y L) yHat := by
    simp_rw [GCalDerivS_def, aEccDeriv_def]; fun_prop
  have hc_tot : ContinuousAt (fun y ↦ sNegFun y L * GCalDerivS (-1) (sNegFun y L) y L -
      2 * delta L * (3 * bEccNeg (sNegFun y L) * y ^ 3 + 5 * cEccNeg (sNegFun y L) * y ^ 5))
      yHat := by
    fun_prop
  simpa only [HCal_def] using hc_tot.continuousWithinAt

private lemma hatGammaNeg_y_deriv_pos_of_HCal_pos {yHat L : ℝ}
    (hy : yHat ∈ Set.Ioo hatYMin (1 / 2)) (hL : L ∈ Set.Ioc 0 LMax)
    (hH : 0 < HCal (sNegFun yHat L) yHat L) :
    0 < deriv (fun y ↦ hatGammaNeg y L) yHat := by
  have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos.trans hy.1, hy.2.le⟩
  have hs_oo := sNegFun_mem_Ioo hy_ioc hL
  have hs_cc : sNegFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hs_oo.1], by linarith [hs_oo.2, mResonance_bounds.2]⟩
  rw [(hatGammaNeg_y_deriv_aux ⟨hatYMin_pos.trans hy.1, hy.2⟩ hL).deriv]
  exact div_pos hH (GCalDerivS_pos (sgn := -1) (by norm_num) hs_cc
    (hatYMin_pos.trans hy.1) hL.1)

private lemma hatGammaNeg_y_deriv_neg_of_HCal_neg {yHat L : ℝ}
    (hy : yHat ∈ Set.Ioo hatYMin (1 / 2)) (hL : L ∈ Set.Ioc 0 LMax)
    (hH : HCal (sNegFun yHat L) yHat L < 0) :
    deriv (fun y ↦ hatGammaNeg y L) yHat < 0 := by
  have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos.trans hy.1, hy.2.le⟩
  have hs_oo := sNegFun_mem_Ioo hy_ioc hL
  have hs_cc : sNegFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hs_oo.1], by linarith [hs_oo.2, mResonance_bounds.2]⟩
  rw [(hatGammaNeg_y_deriv_aux ⟨hatYMin_pos.trans hy.1, hy.2⟩ hL).deriv]
  exact div_neg_of_neg_of_pos hH (GCalDerivS_pos (sgn := -1) (by norm_num) hs_cc
    (hatYMin_pos.trans hy.1) hL.1)

private lemma hatGammaNeg_strictMonoOn_of_le {L : ℝ} (hL : L ∈ Set.Icc LMin (LStar sMax)) :
    StrictMonoOn (fun yHat ↦ hatGammaNeg yHat L) (Set.Icc hatYMin (1 / 2)) := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc hatYMin (1 / 2))
    (hatGammaNeg_continuousOn hL_ioc) fun yHat hy ↦ ?_
  rw [interior_Icc] at hy
  have hne : HCal (sNegFun yHat L) yHat L ≠ 0 :=
    lem_yaast.2.2.2.2.2.2.2.2.2.2 L hL yHat ⟨hy.1.le, hy.2⟩
  have h0 : 0 < HCal (sNegFun hatYMin L) hatYMin L :=
    HCal_hatYMin_pos ⟨hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
  have hpos : 0 < HCal (sNegFun yHat L) yHat L := by
    by_contra hle; push Not at hle
    have hlt : HCal (sNegFun yHat L) yHat L < 0 := lt_of_le_of_ne hle hne
    obtain ⟨y₀, hy₀, hzero⟩ := intermediate_value_Icc' hy.1.le
      ((HCal_continuousOn hL_ioc).mono (Set.Icc_subset_Icc_right hy.2.le))
      ⟨hlt.le, h0.le⟩
    exact lem_yaast.2.2.2.2.2.2.2.2.2.2 L hL y₀ ⟨hy₀.1, hy₀.2.trans_lt hy.2⟩ hzero
  exact hatGammaNeg_y_deriv_pos_of_HCal_pos hy hL_ioc hpos

private lemma HCal_eq_zero_iff_yHatMax {L yHat : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) :
    HCal (sNegFun yHat L) yHat L = 0 ↔ yHat = yHatMax L := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hL_cc : L ∈ Set.Icc LMin LMax := ⟨LStar_sMax_mem_Ioo.1.le.trans hL.1.le, hL.2⟩
  have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos.trans_le hy.1, hy.2⟩
  have hs_oo := sNegFun_mem_Ioo hy_ioc hL_ioc
  constructor
  · intro hH
    obtain ⟨hs_mm, hy_eq, hL_eq⟩ := (critical_point_iff_sMin_sMax hL_cc hy
      ⟨hs_oo.1.le, hs_oo.2.le⟩ (GCalNeg_sNegFun hy_ioc hL_ioc)).mp hH
    have hs_eq : sNegFun yHat L = sStarInv L :=
      (sStarInv_eq_iff hs_mm ⟨hL.1.le, hL.2⟩).mp hL_eq.symm
    rw [hy_eq, hs_eq, yHatMax_def]
  · rintro rfl
    have hsm := sNegFun_yHatMax ⟨hL.1.le, hL.2⟩
    have hspec := sStarInv_spec ⟨hL.1.le, hL.2⟩
    have hya := (lem_yaast.2.2.2.2.2.2.2.2.2.1 (sStarInv L) hspec.1).2.2.2
    rw [hsm, yHatMax_def]
    rwa [hspec.2] at hya

private lemma hatGammaNeg_strictMonoOn_left {L : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax) :
    StrictMonoOn (fun yHat ↦ hatGammaNeg yHat L) (Set.Icc hatYMin (yHatMax L)) := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hym := yHatMax_mem_Ioo hL
  refine strictMonoOn_of_deriv_pos (convex_Icc hatYMin (yHatMax L))
    ((hatGammaNeg_continuousOn hL_ioc).mono (Set.Icc_subset_Icc_right hym.2.le)) fun yHat hy ↦ ?_
  rw [interior_Icc] at hy
  have hy_in : yHat ∈ Set.Icc hatYMin (1 / 2) := ⟨hy.1.le, hy.2.le.trans hym.2.le⟩
  have hne : HCal (sNegFun yHat L) yHat L ≠ 0 := by
    rw [ne_eq, HCal_eq_zero_iff_yHatMax hL hy_in]; exact hy.2.ne
  have h0 : 0 < HCal (sNegFun hatYMin L) hatYMin L :=
    HCal_hatYMin_pos ⟨LStar_sMax_mem_Ioo.1.le.trans hL.1.le, hL.2⟩
  have hpos : 0 < HCal (sNegFun yHat L) yHat L := by
    by_contra hle; push Not at hle
    have hlt : HCal (sNegFun yHat L) yHat L < 0 := lt_of_le_of_ne hle hne
    obtain ⟨y₀, hy₀, hzero⟩ := intermediate_value_Icc' hy.1.le
      ((HCal_continuousOn hL_ioc).mono (Set.Icc_subset_Icc_right (hy.2.le.trans hym.2.le)))
      ⟨hlt.le, h0.le⟩
    exact absurd ((HCal_eq_zero_iff_yHatMax hL
      ⟨hy₀.1, hy₀.2.trans (hy.2.le.trans hym.2.le)⟩).mp hzero) (hy₀.2.trans_lt hy.2).ne
  exact hatGammaNeg_y_deriv_pos_of_HCal_pos ⟨hy.1, hy.2.trans hym.2⟩ hL_ioc hpos

private lemma hatGammaNeg_strictAntiOn_right {L : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax) :
    StrictAntiOn (fun yHat ↦ hatGammaNeg yHat L) (Set.Icc (yHatMax L) (1 / 2)) := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hym := yHatMax_mem_Ioo hL
  refine strictAntiOn_of_deriv_neg (convex_Icc (yHatMax L) (1 / 2))
    ((hatGammaNeg_continuousOn hL_ioc).mono (Set.Icc_subset_Icc_left hym.1.le)) fun yHat hy ↦ ?_
  rw [interior_Icc] at hy
  have hy_in : yHat ∈ Set.Icc hatYMin (1 / 2) := ⟨hym.1.le.trans hy.1.le, hy.2.le⟩
  have hne : HCal (sNegFun yHat L) yHat L ≠ 0 := by
    rw [ne_eq, HCal_eq_zero_iff_yHatMax hL hy_in]; exact hy.1.ne'
  have hhalf : HCal (sNegFun (1 / 2) L) (1 / 2) L < 0 := HCal_half_neg_of_gt hL
  have hneg : HCal (sNegFun yHat L) yHat L < 0 := by
    by_contra hge; push Not at hge
    have hgt : 0 < HCal (sNegFun yHat L) yHat L := lt_of_le_of_ne hge hne.symm
    obtain ⟨y₀, hy₀, hzero⟩ := intermediate_value_Icc' hy.2.le
      ((HCal_continuousOn hL_ioc).mono (Set.Icc_subset_Icc_left (hym.1.le.trans hy.1.le)))
      ⟨hhalf.le, hgt.le⟩
    exact absurd ((HCal_eq_zero_iff_yHatMax hL
      ⟨(hym.1.le.trans hy.1.le).trans hy₀.1, hy₀.2⟩).mp hzero) (hy.1.trans_le hy₀.1).ne'
  exact hatGammaNeg_y_deriv_neg_of_HCal_neg ⟨hym.1.trans hy.1, hy.2⟩ hL_ioc hneg

/-- Monotonicity, unimodality, and threshold enclosures for `\hat\Gamma_-(\hat y; L)`
(`lem:Gammanegincreasing`, Remark L796–799, Section 4.7). -/
theorem lem_Gammanegincreasing :
    (∀ yHat ∈ Set.Icc hatYMin (1 / 2), StrictAntiOn (hatGammaNeg yHat) (Set.Icc LMin LMax)) ∧
    StrictAntiOn hatGammaMinNeg (Set.Icc LMin LMax) ∧
    StrictAntiOn hatGammaMaxNeg (Set.Icc LMin LMax) ∧
    StrictAntiOn yHatMax (Set.Icc (LStar sMax) LMax) ∧
    StrictAntiOn hatGammaStarNeg (Set.Icc (LStar sMax) LMax) ∧
    (0.013574 < hatGammaMinNeg LMax ∧ hatGammaMinNeg LMin < 0.013585) ∧
    (∀ L ∈ Set.Icc LMin LMax, 0.027639 < hatGammaMaxNeg L ∧ hatGammaMaxNeg L < 0.058245) ∧
    (∀ L ∈ Set.Icc (LStar sMax) LMax, 0.03836 < hatGammaStarNeg L ∧ hatGammaStarNeg L < 0.04840) ∧
    (∀ L ∈ Set.Icc LMin LMax,
      hatGammaMinNeg L ∈ Set.Icc (2 / 5 * hatGammaMinPlus) hatGammaMinPlus ∧
      hatGammaMaxNeg L ∈ Set.Icc (1 / 5 * mResonance) (1 / 2 * mResonance)) ∧
    (∀ L ∈ Set.Icc LMin (LStar sMax),
      StrictMonoOn (fun yHat ↦ hatGammaNeg yHat L) (Set.Icc hatYMin (1 / 2))) ∧
    (∀ L ∈ Set.Ioc (LStar sMax) LMax,
      yHatMax L ∈ Set.Ioo hatYMin (1 / 2) ∧
      StrictMonoOn (fun yHat ↦ hatGammaNeg yHat L) (Set.Icc hatYMin (yHatMax L)) ∧
      StrictAntiOn (fun yHat ↦ hatGammaNeg yHat L) (Set.Icc (yHatMax L) (1 / 2)) ∧
      (∀ yHat ∈ Set.Icc hatYMin (1 / 2), hatGammaNeg yHat L ≤ hatGammaStarNeg L) ∧
      (∀ yHat ∈ Set.Icc hatYMin (1 / 2), yHat ≠ yHatMax L →
        hatGammaNeg yHat L < hatGammaStarNeg L)) := by
  have sub_ioc : Set.Icc LMin LMax ⊆ Set.Ioc 0 LMax := fun _ h ↦ ⟨LMin_pos.trans_le h.1, h.2⟩
  refine ⟨fun yHat hy ↦ (hatGammaNeg_strictAntiOn_L
      ⟨hatYMin_pos.trans_le hy.1, hy.2⟩).mono sub_ioc,
    hatGammaMinNeg_strictAntiOn.mono sub_ioc, hatGammaMaxNeg_strictAntiOn.mono sub_ioc,
    yHatMax_strictAntiOn, hatGammaStarNeg_strictAntiOn, hatGammaMinNeg_bounds,
    fun _ h ↦ hatGammaMaxNeg_bounds h, fun _ h ↦ hatGammaStarNeg_bounds h, ?_,
    fun L hL ↦ hatGammaNeg_strictMonoOn_of_le hL, fun L hL ↦ ?_⟩
  · intro L hL
    have hs_min := sNegFun_mem_Ioo ⟨hatYMin_pos, by linarith [hatYMin_bounds.2]⟩ (sub_ioc hL)
    have hs_max := sNegFun_mem_Ioo ⟨by norm_num, le_rfl⟩ (sub_ioc hL)
    rw [hatGammaMinNeg_def, hatGammaNeg_def, hatGammaMinPlus_def,
      hatGammaMaxNeg_def, hatGammaNeg_def]
    exact ⟨⟨by nlinarith [hatYMin_pos, hs_min.1], by nlinarith [hatYMin_pos, hs_min.2]⟩,
      ⟨by linarith [hs_max.1], by linarith [hs_max.2]⟩⟩
  · have hym := yHatMax_mem_Ioo hL
    have hmono := hatGammaNeg_strictMonoOn_left hL
    have hanti := hatGammaNeg_strictAntiOn_right hL
    have hval := hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩
    refine ⟨hym, hmono, hanti, fun yHat hy ↦ ?_, fun yHat hy hne ↦ ?_⟩
    · rcases le_total yHat (yHatMax L) with hle | hge
      · exact hval ▸ hmono.monotoneOn ⟨hy.1, hle⟩ ⟨hym.1.le, le_rfl⟩ hle
      · exact hval ▸ hanti.antitoneOn ⟨le_rfl, hym.2.le⟩ ⟨hge, hy.2⟩ hge
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hval ▸ hmono ⟨hy.1, hlt.le⟩ ⟨hym.1.le, le_rfl⟩ hlt
      · exact hval ▸ hanti ⟨le_rfl, hym.2.le⟩ ⟨hgt.le, hy.2⟩ hgt

/-- Ordering of the bifurcation curves `\hat\Gamma_{\min}^-(L) < \hat\Gamma_{\min}^+ <
\hat\Gamma_{\max}^-(L) \le \hat\Gamma_*^-(L) < \hat\Gamma_{\max}^+(L)` (Remark
`\ref{rmk:positionGammaast}`, Section 4.7). -/
theorem rmk_positionGammaast :
    hatGammaStarNeg (LStar sMax) = hatGammaMaxNeg (LStar sMax) ∧
    (∀ L ∈ Set.Ioc (LStar sMax) LMax, hatGammaMaxNeg L < hatGammaStarNeg L) ∧
    (∀ L ∈ Set.Icc LMin LMax,
      hatGammaMinNeg L < hatGammaMinPlus ∧
      hatGammaMinPlus < hatGammaMaxNeg L ∧
      hatGammaMaxNeg L ≤ hatGammaStarNeg L ∧
      hatGammaStarNeg L < hatGammaMaxPlus L) := by
  refine ⟨by rw [hatGammaStarNeg_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    fun L hL ↦ ?_, fun L hL ↦ ?_⟩
  · have hym := yHatMax_mem_Ioo hL
    rw [← hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩, hatGammaMaxNeg_def]
    exact hatGammaNeg_strictAntiOn_right hL ⟨le_rfl, hym.2.le⟩ ⟨hym.2.le, le_rfl⟩ hym.2
  · have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
    have hs_min := sNegFun_mem_Ioo ⟨hatYMin_pos, by linarith [hatYMin_bounds.2]⟩ hL_ioc
    have h1 : hatGammaMinNeg L < hatGammaMinPlus := by
      rw [hatGammaMinNeg_def, hatGammaNeg_def, hatGammaMinPlus_def]
      exact mul_lt_mul_of_pos_left hs_min.2 hatYMin_pos
    have h2 : hatGammaMinPlus < hatGammaMaxNeg L := by
      linarith [hatGammaMinPlus_bounds.2, (hatGammaMaxNeg_bounds hL).1]
    have h3 : hatGammaMaxNeg L ≤ hatGammaStarNeg L := by
      rcases le_or_gt L (LStar sMax) with hle | hgt
      · rw [hatGammaStarNeg_def]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hle h).symm.le
      · have hym := yHatMax_mem_Ioo ⟨hgt, hL.2⟩
        rw [← hatGammaNeg_yHatMax ⟨hgt.le, hL.2⟩, hatGammaMaxNeg_def]
        exact (hatGammaNeg_strictAntiOn_right ⟨hgt, hL.2⟩).antitoneOn
          ⟨le_rfl, hym.2.le⟩ ⟨hym.2.le, le_rfl⟩ hym.2.le
    have h4 : hatGammaStarNeg L < hatGammaMaxPlus L := by
      have hplus := (hatGammaMaxPlus_mem_Ioo hL_ioc).1
      rcases le_or_gt L (LStar sMax) with hle | hgt
      · rw [hatGammaStarNeg_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
          hatGammaMaxNeg_def, hatGammaNeg_def]
        have hs_max := sNegFun_mem_Ioo ⟨by norm_num, le_rfl⟩ hL_ioc
        linarith [hs_max.2]
      · have hst := (hatGammaStarNeg_bounds ⟨hgt.le, hL.2⟩).2
        linarith [mResonance_bounds.1]
    exact ⟨h1, h2, h3, h4⟩

/-- Inverse branch specification for `\hat y_-(\hat\Gamma; L)` when
`L \in [L_{\min}, L_*(s_{\max})]` and
`\hat\Gamma \in [\hat\Gamma_{\min}^-(L), \hat\Gamma_{\max}^-(L)]`. -/
theorem yHatNeg_spec {L gammaHat : ℝ} (hL : L ∈ Set.Icc LMin (LStar sMax))
    (hG : gammaHat ∈ Set.Icc (hatGammaMinNeg L) (hatGammaMaxNeg L)) :
    yHatNeg gammaHat L ∈ Set.Icc hatYMin (1 / 2) ∧
      hatGammaNeg (yHatNeg gammaHat L) L = gammaHat := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
  obtain ⟨y₀, hy₀, hval⟩ := intermediate_value_Icc (by linarith [hatYMin_bounds.2])
    (hatGammaNeg_continuousOn hL_ioc)
    (show gammaHat ∈ Set.Icc (hatGammaNeg hatYMin L) (hatGammaNeg (1 / 2) L) from ⟨hG.1, hG.2⟩)
  exact Classical.epsilon_spec
    (p := fun yHat ↦ yHat ∈ Set.Icc hatYMin (1 / 2) ∧ hatGammaNeg yHat L = gammaHat)
    ⟨y₀, hy₀, hval⟩

/-- Uniqueness characterization of `\hat y_-(\hat\Gamma; L)` for `L \in [L_{\min}, L_*(s_{\max})]`.
-/
theorem yHatNeg_eq_iff {L yHat : ℝ} (hL : L ∈ Set.Icc LMin (LStar sMax))
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) :
    yHatNeg (hatGammaNeg yHat L) L = yHat := by
  have hyMin_in : hatYMin ∈ Set.Icc hatYMin (1 / 2) := ⟨le_rfl, by linarith [hatYMin_bounds.2]⟩
  have hyHalf_in : (1 / 2 : ℝ) ∈ Set.Icc hatYMin (1 / 2) := ⟨by linarith [hatYMin_bounds.2], le_rfl⟩
  have hG : hatGammaNeg yHat L ∈ Set.Icc (hatGammaMinNeg L) (hatGammaMaxNeg L) :=
    ⟨(hatGammaNeg_strictMonoOn_of_le hL).monotoneOn hyMin_in hy hy.1,
      (hatGammaNeg_strictMonoOn_of_le hL).monotoneOn hy hyHalf_in hy.2⟩
  exact (hatGammaNeg_strictMonoOn_of_le hL).injOn (yHatNeg_spec hL hG).1 hy (yHatNeg_spec hL hG).2

/-- Strict monotonicity of `\hat\Gamma \mapsto \hat y_-(\hat\Gamma; L)` on
`[\hat\Gamma_{\min}^-(L), \hat\Gamma_{\max}^-(L)]` for `L \in [L_{\min}, L_*(s_{\max})]`. -/
theorem yHatNeg_strictMonoOn {L : ℝ} (hL : L ∈ Set.Icc LMin (LStar sMax)) :
    StrictMonoOn (fun gammaHat ↦ yHatNeg gammaHat L)
      (Set.Icc (hatGammaMinNeg L) (hatGammaMaxNeg L)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  obtain ⟨hy₁, heq₁⟩ := yHatNeg_spec hL hg₁; obtain ⟨hy₂, heq₂⟩ := yHatNeg_spec hL hg₂
  by_contra hle; push Not at hle
  have := (hatGammaNeg_strictMonoOn_of_le hL).monotoneOn hy₂ hy₁ hle
  linarith

/-- Lower inverse branch specification for `\hat y_-^1(\hat\Gamma; L)` when
`L \in (L_*(s_{\max}), L_{\max}]` and `\hat\Gamma \in [\hat\Gamma_{\min}^-(L), \hat\Gamma_*^-(L)]`.
-/
theorem yHatNeg1_spec {L gammaHat : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hG : gammaHat ∈ Set.Icc (hatGammaMinNeg L) (hatGammaStarNeg L)) :
    yHatNeg1 gammaHat L ∈ Set.Icc hatYMin (yHatMax L) ∧
      hatGammaNeg (yHatNeg1 gammaHat L) L = gammaHat := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hym := yHatMax_mem_Ioo hL
  obtain ⟨y₀, hy₀, hval⟩ := intermediate_value_Icc hym.1.le
    ((hatGammaNeg_continuousOn hL_ioc).mono (Set.Icc_subset_Icc_right hym.2.le))
    (show gammaHat ∈ Set.Icc (hatGammaNeg hatYMin L) (hatGammaNeg (yHatMax L) L) from
      ⟨hG.1, (hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩).symm ▸ hG.2⟩)
  exact Classical.epsilon_spec
    (p := fun yHat ↦ yHat ∈ Set.Icc hatYMin (yHatMax L) ∧ hatGammaNeg yHat L = gammaHat)
    ⟨y₀, hy₀, hval⟩

/-- Uniqueness characterization of `\hat y_-^1(\hat\Gamma; L)` on
`[\hat y_{\min}, \hat y_{\max}(L)]`. -/
theorem yHatNeg1_eq_iff {L yHat : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hy : yHat ∈ Set.Icc hatYMin (yHatMax L)) :
    yHatNeg1 (hatGammaNeg yHat L) L = yHat := by
  have hym := yHatMax_mem_Ioo hL
  have hval := hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩
  have hyMin_in : hatYMin ∈ Set.Icc hatYMin (yHatMax L) := ⟨le_rfl, hym.1.le⟩
  have hym_in : yHatMax L ∈ Set.Icc hatYMin (yHatMax L) := ⟨hym.1.le, le_rfl⟩
  have hG : hatGammaNeg yHat L ∈ Set.Icc (hatGammaMinNeg L) (hatGammaStarNeg L) :=
    ⟨(hatGammaNeg_strictMonoOn_left hL).monotoneOn hyMin_in hy hy.1,
      hval ▸ (hatGammaNeg_strictMonoOn_left hL).monotoneOn hy hym_in hy.2⟩
  exact (hatGammaNeg_strictMonoOn_left hL).injOn (yHatNeg1_spec hL hG).1 hy (yHatNeg1_spec hL hG).2

/-- Strict monotonicity of `\hat\Gamma \mapsto \hat y_-^1(\hat\Gamma; L)` on
`[\hat\Gamma_{\min}^-(L), \hat\Gamma_*^-(L)]` for `L \in (L_*(s_{\max}), L_{\max}]`. -/
theorem yHatNeg1_strictMonoOn {L : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax) :
    StrictMonoOn (fun gammaHat ↦ yHatNeg1 gammaHat L)
      (Set.Icc (hatGammaMinNeg L) (hatGammaStarNeg L)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  obtain ⟨hy₁, heq₁⟩ := yHatNeg1_spec hL hg₁; obtain ⟨hy₂, heq₂⟩ := yHatNeg1_spec hL hg₂
  by_contra hle; push Not at hle
  have := (hatGammaNeg_strictMonoOn_left hL).monotoneOn hy₂ hy₁ hle
  linarith

/-- Upper inverse branch specification for `\hat y_-^2(\hat\Gamma; L)` when
`L \in (L_*(s_{\max}), L_{\max}]` and `\hat\Gamma \in [\hat\Gamma_{\max}^-(L), \hat\Gamma_*^-(L)]`.
-/
theorem yHatNeg2_spec {L gammaHat : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hG : gammaHat ∈ Set.Icc (hatGammaMaxNeg L) (hatGammaStarNeg L)) :
    yHatNeg2 gammaHat L ∈ Set.Icc (yHatMax L) (1 / 2) ∧
      hatGammaNeg (yHatNeg2 gammaHat L) L = gammaHat := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hym := yHatMax_mem_Ioo hL
  obtain ⟨y₀, hy₀, hval⟩ := intermediate_value_Icc' hym.2.le
    ((hatGammaNeg_continuousOn hL_ioc).mono (Set.Icc_subset_Icc_left hym.1.le))
    (show gammaHat ∈ Set.Icc (hatGammaNeg (1 / 2) L) (hatGammaNeg (yHatMax L) L) from
      ⟨hG.1, (hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩).symm ▸ hG.2⟩)
  exact Classical.epsilon_spec
    (p := fun yHat ↦ yHat ∈ Set.Icc (yHatMax L) (1 / 2) ∧ hatGammaNeg yHat L = gammaHat)
    ⟨y₀, hy₀, hval⟩

/-- Uniqueness characterization of `\hat y_-^2(\hat\Gamma; L)` on `[\hat y_{\max}(L), 1/2]`. -/
theorem yHatNeg2_eq_iff {L yHat : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hy : yHat ∈ Set.Icc (yHatMax L) (1 / 2)) :
    yHatNeg2 (hatGammaNeg yHat L) L = yHat := by
  have hym := yHatMax_mem_Ioo hL
  have hval := hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩
  have hym_in : yHatMax L ∈ Set.Icc (yHatMax L) (1 / 2) := ⟨le_rfl, hym.2.le⟩
  have hyHalf_in : (1 / 2 : ℝ) ∈ Set.Icc (yHatMax L) (1 / 2) := ⟨hym.2.le, le_rfl⟩
  have hG : hatGammaNeg yHat L ∈ Set.Icc (hatGammaMaxNeg L) (hatGammaStarNeg L) :=
    ⟨(hatGammaNeg_strictAntiOn_right hL).antitoneOn hy hyHalf_in hy.2,
      hval ▸ (hatGammaNeg_strictAntiOn_right hL).antitoneOn hym_in hy hy.1⟩
  exact (hatGammaNeg_strictAntiOn_right hL).injOn (yHatNeg2_spec hL hG).1 hy (yHatNeg2_spec hL hG).2

/-- Strict anti-monotonicity of `\hat\Gamma \mapsto \hat y_-^2(\hat\Gamma; L)` on
`[\hat\Gamma_{\max}^-(L), \hat\Gamma_*^-(L)]` for `L \in (L_*(s_{\max}), L_{\max}]`. -/
theorem yHatNeg2_strictAntiOn {L : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax) :
    StrictAntiOn (fun gammaHat ↦ yHatNeg2 gammaHat L)
      (Set.Icc (hatGammaMaxNeg L) (hatGammaStarNeg L)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  obtain ⟨hy₁, heq₁⟩ := yHatNeg2_spec hL hg₁; obtain ⟨hy₂, heq₂⟩ := yHatNeg2_spec hL hg₂
  by_contra hge; push Not at hge
  have := (hatGammaNeg_strictAntiOn_right hL).antitoneOn hy₁ hy₂ hge
  linarith

/-- Equivalence between `(\pi, L \hat y)` being an equilibrium of `rHAVField` and
`\hat\Gamma_-(\hat y; L) = \Gamma / L` on `\hat y \in [\hat y_{\min}, 1/2]` and
`\Gamma \in (0, L \hat y / 2)`. -/
theorem hatGammaNeg_eq_iff_rHAVField_zero {L yHat Γ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (L * yHat / 2)) :
    hatGammaNeg yHat L = Γ / L ↔ rHAVField L Γ (Real.pi, L * yHat) = (0, 0) := by
  have hy_pos : 0 < yHat := hatYMin_pos.trans_le hy.1
  have hLy_pos : 0 < L * yHat := mul_pos hL.1 hy_pos
  have hp1 : 0 < P1 (L * yHat) Γ := by
    rw [P1_def]; exact mul_pos (by linarith [hΓ.2]) (by linarith [hLy_pos, hΓ.1])
  have hdiv : L * yHat / L = yHat := mul_div_cancel_left₀ yHat hL.1.ne'
  rw [rHAVField_def, Prod.mk.injEq, and_iff_left (rHAVFieldY_eq_zero_at_zero_pi L (L * yHat) Γ).2,
    rHAVFieldX_pi_iff_FCalNeg hL.1 hLy_pos hp1, FCalNeg_def,
    FCal_eq_zero_iff_GCal hL.1 hLy_pos hΓ, hdiv,
    show Γ / (L * yHat) = (Γ / L) / yHat by field_simp [hL.1.ne', hy_pos.ne']]
  change hatGammaNeg yHat L = Γ / L ↔ GCalNeg ((Γ / L) / yHat) yHat L = 0
  have hs_in : (Γ / L) / yHat ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg (div_nonneg hΓ.1.le hL.1.le) hy_pos.le,
      (div_le_iff₀ hy_pos).mpr
        (by
          rw [div_le_iff₀ hL.1]
          linarith [hΓ.2, show (1 / 2 : ℝ) * yHat * L = L * yHat / 2 by ring])⟩
  rw [sNegFun_eq_iff hs_in ⟨hy_pos, hy.2⟩ hL,
    hatGammaNeg_def, eq_comm, div_eq_iff hy_pos.ne', mul_comm]

/-- Complete classification of `(\pi, y)` equilibria of `rHAVField`
(`\ref{prop:fixedpointscaseneg}`, Section 4.7). -/
theorem prop_fixedpointscaseneg :
    (∀ L ∈ Set.Icc LMin (LStar sMax),
      (∀ Γ ∈ Set.Icc (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L),
        ∃! y : ℝ, y ∈ Set.Icc (L * hatYMin) (L / 2) ∧
          Γ ∈ Set.Ioo (0 : ℝ) (y / 2) ∧ rHAVField L Γ (Real.pi, y) = (0, 0)) ∧
      (∀ Γ ∈ Set.Icc (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L),
        yNeg Γ L ∈ Set.Icc (L * hatYMin) (L / 2) ∧
        Γ ∈ Set.Ioo (0 : ℝ) (yNeg Γ L / 2) ∧ rHAVField L Γ (Real.pi, yNeg Γ L) = (0, 0)) ∧
      StrictMonoOn (fun Γ ↦ yNeg Γ L) (Set.Icc (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L)) ∧
      (∀ Γ : ℝ, Γ ∉ Set.Icc (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L) →
        ∀ y ∈ Set.Icc (L * hatYMin) (L / 2), Γ ∈ Set.Ioo (0 : ℝ) (y / 2) →
          rHAVField L Γ (Real.pi, y) ≠ (0, 0))) ∧
    (∀ L ∈ Set.Ioc (LStar sMax) LMax,
      (∀ Γ ∈ Set.Ico (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L),
        ∃! y : ℝ, y ∈ Set.Icc (L * hatYMin) (L / 2) ∧
          Γ ∈ Set.Ioo (0 : ℝ) (y / 2) ∧ rHAVField L Γ (Real.pi, y) = (0, 0)) ∧
      (∀ Γ ∈ Set.Ico (L * hatGammaMaxNeg L) (L * hatGammaStarNeg L),
        yNeg1 Γ L < L * yHatMax L ∧ L * yHatMax L < yNeg2 Γ L ∧
        yNeg1 Γ L ∈ Set.Icc (L * hatYMin) (L / 2) ∧ yNeg2 Γ L ∈ Set.Icc (L * hatYMin) (L / 2) ∧
        Γ ∈ Set.Ioo (0 : ℝ) (yNeg1 Γ L / 2) ∧ Γ ∈ Set.Ioo (0 : ℝ) (yNeg2 Γ L / 2) ∧
        rHAVField L Γ (Real.pi, yNeg1 Γ L) = (0, 0) ∧
        rHAVField L Γ (Real.pi, yNeg2 Γ L) = (0, 0) ∧
        ∀ y ∈ Set.Icc (L * hatYMin) (L / 2), Γ ∈ Set.Ioo (0 : ℝ) (y / 2) →
          rHAVField L Γ (Real.pi, y) = (0, 0) → y = yNeg1 Γ L ∨ y = yNeg2 Γ L) ∧
      StrictMonoOn (fun Γ ↦ yNeg1 Γ L) (Set.Icc (L * hatGammaMinNeg L) (L * hatGammaStarNeg L)) ∧
      StrictAntiOn (fun Γ ↦ yNeg2 Γ L) (Set.Icc (L * hatGammaMaxNeg L) (L * hatGammaStarNeg L)) ∧
      (∃! y : ℝ, y ∈ Set.Icc (L * hatYMin) (L / 2) ∧
        (L * hatGammaStarNeg L) ∈ Set.Ioo (0 : ℝ) (y / 2) ∧
        rHAVField L (L * hatGammaStarNeg L) (Real.pi, y) = (0, 0)) ∧
      (∀ Γ : ℝ, Γ ∉ Set.Icc (L * hatGammaMinNeg L) (L * hatGammaStarNeg L) →
        ∀ y ∈ Set.Icc (L * hatYMin) (L / 2), Γ ∈ Set.Ioo (0 : ℝ) (y / 2) →
          rHAVField L Γ (Real.pi, y) ≠ (0, 0))) := by
  have hGamma_mem : ∀ {L yHat : ℝ}, L ∈ Set.Ioc 0 LMax → yHat ∈ Set.Icc hatYMin (1 / 2) →
      L * hatGammaNeg yHat L ∈ Set.Ioo (0 : ℝ) (L * yHat / 2) := by
    intro L yHat hL hy
    have hy_pos : 0 < yHat := hatYMin_pos.trans_le hy.1
    have hs := sNegFun_mem_Ioo ⟨hy_pos, hy.2⟩ hL
    have hs_half : sNegFun yHat L < 1 / 2 := by linarith [hs.2, mResonance_bounds.2]
    rw [hatGammaNeg_def]
    exact ⟨mul_pos hL.1 (mul_pos hy_pos (by linarith [mResonance_pos, hs.1])),
      by nlinarith [mul_pos hL.1 hy_pos]⟩
  have hdiv_icc : ∀ {L y : ℝ}, 0 < L → y ∈ Set.Icc (L * hatYMin) (L / 2) →
      y / L ∈ Set.Icc hatYMin (1 / 2) := fun hL hy ↦
    ⟨(le_div_iff₀ hL).mpr (by linarith [hy.1]), (div_le_iff₀ hL).mpr (by linarith [hy.2])⟩
  have hG_icc : ∀ {L Γ a b : ℝ}, 0 < L → Γ ∈ Set.Icc (L * a) (L * b) →
      Γ / L ∈ Set.Icc a b := fun hL hΓ ↦
    ⟨(le_div_iff₀ hL).mpr (by linarith [hΓ.1]), (div_le_iff₀ hL).mpr (by linarith [hΓ.2])⟩
  have hy_mul_icc : ∀ {L yHat : ℝ}, 0 < L → yHat ∈ Set.Icc hatYMin (1 / 2) →
      L * yHat ∈ Set.Icc (L * hatYMin) (L / 2) := fun hL hy ↦
    ⟨mul_le_mul_of_nonneg_left hy.1 hL.le,
      (mul_le_mul_of_nonneg_left hy.2 hL.le).trans_eq (by ring)⟩
  have heq_of_zero : ∀ {L Γ : ℝ} (y : ℝ), L ∈ Set.Ioc 0 LMax →
      y ∈ Set.Icc (L * hatYMin) (L / 2) → Γ ∈ Set.Ioo (0 : ℝ) (y / 2) →
      rHAVField L Γ (Real.pi, y) = (0, 0) → hatGammaNeg (y / L) L = Γ / L :=
    fun y hL hy hyΓ h0 ↦
      (hatGammaNeg_eq_iff_rHAVField_zero hL (hdiv_icc hL.1 hy)
        (by rwa [mul_div_cancel₀ y hL.1.ne'])).mpr (by rwa [mul_div_cancel₀ y hL.1.ne'])
  refine ⟨fun L hL ↦ ?_, fun L hL ↦ ?_⟩
  · have hL_ioc : L ∈ Set.Ioc 0 LMax :=
      ⟨LMin_pos.trans_le hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
    have hspec_all : ∀ Γ ∈ Set.Icc (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L),
        yNeg Γ L ∈ Set.Icc (L * hatYMin) (L / 2) ∧
        Γ ∈ Set.Ioo (0 : ℝ) (yNeg Γ L / 2) ∧ rHAVField L Γ (Real.pi, yNeg Γ L) = (0, 0) := by
      intro Γ hΓ
      obtain ⟨hy, heq⟩ := yHatNeg_spec hL (hG_icc hL_ioc.1 hΓ)
      have hgm := hGamma_mem hL_ioc hy
      rw [heq, mul_div_cancel₀ Γ hL_ioc.1.ne', ← yNeg_def] at hgm
      rw [yNeg_def]
      exact ⟨hy_mul_icc hL_ioc.1 hy, hgm,
        (hatGammaNeg_eq_iff_rHAVField_zero hL_ioc hy hgm).mp heq⟩
    refine ⟨fun Γ hΓ ↦ ⟨yNeg Γ L, hspec_all Γ hΓ, fun y ⟨hy, hyΓ, h0⟩ ↦ ?_⟩, hspec_all,
      fun Γ₁ hΓ₁ Γ₂ hΓ₂ hlt ↦ ?_, fun Γ hnot y hy hyΓ h0 ↦ ?_⟩
    · have hy' := hdiv_icc hL_ioc.1 hy; have heq := heq_of_zero y hL_ioc hy hyΓ h0
      rw [yNeg_def, ← heq, yHatNeg_eq_iff hL hy', mul_div_cancel₀ y hL_ioc.1.ne']
    · dsimp only; rw [yNeg_def, yNeg_def]
      exact mul_lt_mul_of_pos_left (yHatNeg_strictMonoOn hL (hG_icc hL_ioc.1 hΓ₁)
        (hG_icc hL_ioc.1 hΓ₂) (div_lt_div_of_pos_right hlt hL_ioc.1)) hL_ioc.1
    · have hy' := hdiv_icc hL_ioc.1 hy; have heq := heq_of_zero y hL_ioc hy hyΓ h0
      have hlo := (hatGammaNeg_strictMonoOn_of_le hL).monotoneOn
        ⟨le_rfl, by linarith [hatYMin_bounds.2]⟩ hy' hy'.1
      have hhi := (hatGammaNeg_strictMonoOn_of_le hL).monotoneOn hy'
        ⟨by linarith [hatYMin_bounds.2], le_rfl⟩ hy'.2
      rw [heq] at hlo hhi; rw [hatGammaMinNeg_def, hatGammaMaxNeg_def] at hnot
      exact hnot ⟨by linarith [(le_div_iff₀ hL_ioc.1).mp hlo],
        by linarith [(div_le_iff₀ hL_ioc.1).mp hhi]⟩
  · have hL_ioc : L ∈ Set.Ioc 0 LMax :=
      ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
    have hym := yHatMax_mem_Ioo hL
    have hval := hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩
    have hpos := rmk_positionGammaast.2.2 L ⟨LStar_sMax_mem_Ioo.1.le.trans hL.1.le, hL.2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Γ hΓ
      have hG := hG_icc hL_ioc.1 ⟨hΓ.1, hΓ.2.le⟩
      obtain ⟨hy1, heq1⟩ := yHatNeg1_spec hL ⟨hG.1, hG.2.trans hpos.2.2.1⟩
      have hy1_full : yHatNeg1 (Γ / L) L ∈ Set.Icc hatYMin (1 / 2) :=
        ⟨hy1.1, hy1.2.trans hym.2.le⟩
      have hgm1 := hGamma_mem hL_ioc hy1_full
      rw [heq1, mul_div_cancel₀ Γ hL_ioc.1.ne', ← yNeg1_def] at hgm1
      refine ⟨yNeg1 Γ L, ⟨hy_mul_icc hL_ioc.1 hy1_full, hgm1,
        (hatGammaNeg_eq_iff_rHAVField_zero hL_ioc hy1_full hgm1).mp heq1⟩,
        fun y ⟨hy, hyΓ, h0⟩ ↦ ?_⟩
      have hy' := hdiv_icc hL_ioc.1 hy; have heq := heq_of_zero y hL_ioc hy hyΓ h0
      have hy_le : y / L ≤ yHatMax L := by
        by_contra hgt; push Not at hgt
        have hanti := (hatGammaNeg_strictAntiOn_right hL).antitoneOn
          ⟨hgt.le, hy'.2⟩ ⟨hym.2.le, le_rfl⟩ hy'.2
        rw [heq, ← hatGammaMaxNeg_def] at hanti
        linarith [(div_lt_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2] : Γ < hatGammaMaxNeg L * L)]
      rw [yNeg1_def, ← heq, yHatNeg1_eq_iff hL ⟨hy'.1, hy_le⟩, mul_div_cancel₀ y hL_ioc.1.ne']
    · intro Γ hΓ
      have hge1 : hatGammaMaxNeg L ≤ Γ / L := (le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1])
      have hlt_star : Γ / L < hatGammaStarNeg L := (div_lt_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])
      obtain ⟨hy1, heq1⟩ := yHatNeg1_spec hL ⟨by linarith [hpos.1, hpos.2.1, hge1], hlt_star.le⟩
      obtain ⟨hy2, heq2⟩ := yHatNeg2_spec hL ⟨hge1, hlt_star.le⟩
      have hy1_full : yHatNeg1 (Γ / L) L ∈ Set.Icc hatYMin (1 / 2) :=
        ⟨hy1.1, hy1.2.trans hym.2.le⟩
      have hy2_full : yHatNeg2 (Γ / L) L ∈ Set.Icc hatYMin (1 / 2) :=
        ⟨hym.1.le.trans hy2.1, hy2.2⟩
      have hlt1 : yHatNeg1 (Γ / L) L < yHatMax L :=
        lt_of_le_of_ne hy1.2 fun h ↦ by rw [h, hval] at heq1; linarith
      have hlt2 : yHatMax L < yHatNeg2 (Γ / L) L :=
        lt_of_le_of_ne hy2.1 fun h ↦ by rw [← h, hval] at heq2; linarith
      have hgm1 := hGamma_mem hL_ioc hy1_full
      rw [heq1, mul_div_cancel₀ Γ hL_ioc.1.ne', ← yNeg1_def] at hgm1
      have hgm2 := hGamma_mem hL_ioc hy2_full
      rw [heq2, mul_div_cancel₀ Γ hL_ioc.1.ne', ← yNeg2_def] at hgm2
      refine ⟨mul_lt_mul_of_pos_left hlt1 hL_ioc.1, mul_lt_mul_of_pos_left hlt2 hL_ioc.1,
        hy_mul_icc hL_ioc.1 hy1_full, hy_mul_icc hL_ioc.1 hy2_full, hgm1, hgm2,
        (hatGammaNeg_eq_iff_rHAVField_zero hL_ioc hy1_full hgm1).mp heq1,
        (hatGammaNeg_eq_iff_rHAVField_zero hL_ioc hy2_full hgm2).mp heq2,
        fun y hy hyΓ h0 ↦ ?_⟩
      have hy' := hdiv_icc hL_ioc.1 hy; have heq := heq_of_zero y hL_ioc hy hyΓ h0
      rcases le_total (y / L) (yHatMax L) with hle | hge
      · left; rw [yNeg1_def, ← heq, yHatNeg1_eq_iff hL ⟨hy'.1, hle⟩,
          mul_div_cancel₀ y hL_ioc.1.ne']
      · right; rw [yNeg2_def, ← heq, yHatNeg2_eq_iff hL ⟨hge, hy'.2⟩,
          mul_div_cancel₀ y hL_ioc.1.ne']
    · intro Γ₁ hΓ₁ Γ₂ hΓ₂ hlt
      dsimp only; rw [yNeg1_def, yNeg1_def]
      exact mul_lt_mul_of_pos_left (yHatNeg1_strictMonoOn hL (hG_icc hL_ioc.1 hΓ₁)
        (hG_icc hL_ioc.1 hΓ₂) (div_lt_div_of_pos_right hlt hL_ioc.1)) hL_ioc.1
    · intro Γ₁ hΓ₁ Γ₂ hΓ₂ hlt
      dsimp only; rw [yNeg2_def, yNeg2_def]
      exact mul_lt_mul_of_pos_left (yHatNeg2_strictAntiOn hL (hG_icc hL_ioc.1 hΓ₁)
        (hG_icc hL_ioc.1 hΓ₂) (div_lt_div_of_pos_right hlt hL_ioc.1)) hL_ioc.1
    · have hgm := hGamma_mem hL_ioc ⟨hym.1.le, hym.2.le⟩
      rw [hval] at hgm
      refine ⟨L * yHatMax L, ⟨hy_mul_icc hL_ioc.1 ⟨hym.1.le, hym.2.le⟩, hgm,
        (hatGammaNeg_eq_iff_rHAVField_zero hL_ioc ⟨hym.1.le, hym.2.le⟩ hgm).mp
          (hval.trans (mul_div_cancel_left₀ (hatGammaStarNeg L) hL_ioc.1.ne').symm)⟩,
        fun y ⟨hy, hyΓ, h0⟩ ↦ ?_⟩
      have hy' := hdiv_icc hL_ioc.1 hy; have heq := heq_of_zero y hL_ioc hy hyΓ h0
      have hy_eq : y / L = yHatMax L := by
        by_contra hne
        have hlt := (lem_Gammanegincreasing.2.2.2.2.2.2.2.2.2.2 L hL).2.2.2.2 (y / L) hy' hne
        rw [heq, mul_div_cancel_left₀ _ hL_ioc.1.ne'] at hlt
        exact hlt.ne rfl
      rw [← hy_eq, mul_div_cancel₀ y hL_ioc.1.ne']
    · intro Γ hnot y hy hyΓ h0
      have hy' := hdiv_icc hL_ioc.1 hy; have heq := heq_of_zero y hL_ioc hy hyΓ h0
      have hhi : Γ / L ≤ hatGammaStarNeg L := by
        rw [← heq]
        exact (lem_Gammanegincreasing.2.2.2.2.2.2.2.2.2.2 L hL).2.2.2.1 (y / L) hy'
      have hlo : hatGammaMinNeg L ≤ Γ / L := by
        rw [← heq]
        rcases le_total (y / L) (yHatMax L) with hle | hge
        · rw [hatGammaMinNeg_def]
          exact (hatGammaNeg_strictMonoOn_left hL).monotoneOn
            ⟨le_rfl, hym.1.le⟩ ⟨hy'.1, hle⟩ hy'.1
        · have h2 := (hatGammaNeg_strictAntiOn_right hL).antitoneOn
            ⟨hge, hy'.2⟩ ⟨hym.2.le, le_rfl⟩ hy'.2
          rw [← hatGammaMaxNeg_def] at h2
          linarith [hpos.1, hpos.2.1]
      exact hnot ⟨by linarith [(le_div_iff₀ hL_ioc.1).mp hlo],
        by linarith [(div_le_iff₀ hL_ioc.1).mp hhi]⟩

end Papers.arxiv_2405_14593
