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

public import Papers.arxiv_2405_14593.EccentricSetup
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eccentric Bifurcation Curves `(0, y)` and Turning-Point Locus (`\ref{prop:fixedpointscasepos}`)

Global bifurcation curve `\hat\Gamma_+(\hat y; L)` for `(0, y)` equilibria and analytic
turning-point curve `(\hat y_*(s), a_*(s), L_*(s))` (`\ref{lem:yaast}`) for `(\pi, y)` equilibria of
Delaunay $h$-averaged system `rHAVField` in `arXiv:2405.14593v1` (compiled `Averaged.tex`,
Sections 4.6–4.7).

## Main declarations

* **Family `(0, y)` (`\ref{prop:fixedpointscasepos}`, Section 4.6)**: `hatGammaPos`,
  `hatGammaMinPlus`, `hatGammaMaxPlus`, `yHatPlus`, `yPlus`, `hatGammaMaxPlus_strictMonoOn`,
  `hatGammaPos_strictMonoOn`, `hatGammaPos_hatYCol_bounds`, `yHatPlus_strictMonoOn`,
  `prop_fixedpointscasepos`.
* **Turning-point locus (`\ref{lem:yaast}`, Section 4.7)**: `HCal`, `aBar`, `bBar`, `cBar`,
  `yStarNum`, `yStarDen`, `yHatStar`, `aStar`, `LStar`, `sMin`, `sMax`, `yHatStar_strictMonoOn`,
  `aStar_strictAntiOn`, `LStar_strictAntiOn`, `lem_yaast`.

## Notes

* None in Sections 4.6–4.7 (`prop:fixedpointscasepos` and `lem:yaast` hold as stated on
  `[\hat y_{\min}, 1/2]` and `[L_{\min}, L_{\max}]`).
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real Filter Set
open scoped ContDiff Topology

/-! ### Section 1: Shared Helpers and Quantitative Root Brackets -/

private lemma GCalPos_eq_delta (s yHat L : ℝ) :
    GCalPos s yHat L = aEcc s + 2 * delta L * (bEccPos s * yHat ^ 3 + cEccPos s * yHat ^ 5) :=
  GCal_eq_delta 1 s yHat L

private lemma GCalNeg_eq_delta (s yHat L : ℝ) :
    GCalNeg s yHat L = aEcc s + 2 * delta L * (bEccNeg s * yHat ^ 3 + cEccNeg s * yHat ^ 5) :=
  GCal_eq_delta (-1) s yHat L

private lemma rad_pos_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 3 - 2 * s - s ^ 2 := by
  rw [show 3 - 2 * s - s ^ 2 = (1 - s) * (3 + s) by ring]
  exact mul_pos (by linarith [hs.2]) (by linarith [hs.1])

private lemma rad_pos_of_Icc_half {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < 3 - 2 * s - s ^ 2 := rad_pos_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma sPosFun_gt_of_GCalPos_neg {s yHat L : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hneg : GCalPos s yHat L < 0) : s < sPosFun yHat L := by
  have h := sPosFun_mem_Ioo hy hL
  have hsp : sPosFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨h.1.le, h.2.le.trans (by linarith [mResonance_bounds.2])⟩
  by_contra hle; push Not at hle
  have hm := (GCal_strictMonoOn (sgn := 1) (by norm_num) hy.1 hL.1).monotoneOn hsp hs hle
  simp only [← GCalPos_def] at hm; linarith [GCalPos_sPosFun hy hL]

private lemma sPosFun_lt_of_GCalPos_pos {s yHat L : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hpos : 0 < GCalPos s yHat L) : sPosFun yHat L < s := by
  have h := sPosFun_mem_Ioo hy hL
  have hsp : sPosFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨h.1.le, h.2.le.trans (by linarith [mResonance_bounds.2])⟩
  by_contra hle; push Not at hle
  have hm := (GCal_strictMonoOn (sgn := 1) (by norm_num) hy.1 hL.1).monotoneOn hs hsp hle
  simp only [← GCalPos_def] at hm; linarith [GCalPos_sPosFun hy hL]

private lemma sNegFun_gt_of_GCalNeg_neg {s yHat L : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hneg : GCalNeg s yHat L < 0) : s < sNegFun yHat L := by
  have h := sNegFun_mem_Ioo hy hL
  have hsn : sNegFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, h.1], by linarith [h.2, mResonance_bounds.2]⟩
  by_contra hle; push Not at hle
  have hm := (GCal_strictMonoOn (sgn := -1) (by norm_num) hy.1 hL.1).monotoneOn hsn hs hle
  simp only [← GCalNeg_def] at hm; linarith [GCalNeg_sNegFun hy hL]

private lemma sNegFun_lt_of_GCalNeg_pos {s yHat L : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hpos : 0 < GCalNeg s yHat L) : sNegFun yHat L < s := by
  have h := sNegFun_mem_Ioo hy hL
  have hsn : sNegFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, h.1], by linarith [h.2, mResonance_bounds.2]⟩
  by_contra hle; push Not at hle
  have hm := (GCal_strictMonoOn (sgn := -1) (by norm_num) hy.1 hL.1).monotoneOn hs hsn hle
  simp only [← GCalNeg_def] at hm; linarith [GCalNeg_sNegFun hy hL]

private lemma bc_bounds_interval {s s₁ s₂ R₁ R₂ : ℝ} (hs : s ∈ Set.Icc s₁ s₂)
    (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ 1 / 2) (hR₁ : R₁ ^ 2 < 3 - 2 * s₂ - s₂ ^ 2)
    (hR₂ : 3 - 2 * s₁ - s₁ ^ 2 < R₂ ^ 2) (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) :
    let F_lo := 20 * U2_10 * (3 + s₁) / (3 * R₂)
    let F_hi := 20 * U2_10 * (3 + s₂) / (3 * R₁)
    10 * U2_00 * s₁ * (1 + s₁) + F_lo * s₁ ^ 2 ≤ bEccPos s ∧
      bEccPos s ≤ 10 * U2_00 * s₂ * (1 + s₂) + F_hi * s₂ ^ 2 ∧
      8 * U2_00 * (3 * s₁ - 1) - F_hi * (12 - 8 * s₁) ≤ cEccPos s ∧
      cEccPos s ≤ 8 * U2_00 * (3 * s₂ - 1) - F_lo * (12 - 8 * s₂) ∧
      10 * U2_00 * s₁ * (1 + s₁) - F_hi * s₂ ^ 2 ≤ bEccNeg s ∧
      bEccNeg s ≤ 10 * U2_00 * s₂ * (1 + s₂) - F_lo * s₁ ^ 2 ∧
      8 * U2_00 * (3 * s₁ - 1) + F_lo * (12 - 8 * s₂) ≤ cEccNeg s ∧
      cEccNeg s ≤ 8 * U2_00 * (3 * s₂ - 1) + F_hi * (12 - 8 * s₁) := by
  intro F_lo F_hi; have hs0 : 0 ≤ s := hs₁.trans hs.1
  have hsq₁ := Real.lt_sqrt_of_sq_lt (show R₁ ^ 2 < 3 - 2 * s - s ^ 2 by nlinarith [hs.1, hs.2])
  have hsq₂ :=
    (Real.sqrt_lt' hR₂0).mpr (show 3 - 2 * s - s ^ 2 < R₂ ^ 2 by nlinarith [hs.1, hs.2])
  have hsq0 : 0 < Real.sqrt (3 - 2 * s - s ^ 2) := hR₁0.trans hsq₁
  have hU1 := U2_10_pos; have hU0 := U2_00_pos
  set F := 20 * U2_10 * (3 + s) / (3 * Real.sqrt (3 - 2 * s - s ^ 2))
  have hF1 : F_lo < F := (div_lt_div_of_pos_left (mul_pos (by linarith) (by linarith))
    (by positivity) (by linarith)).trans_le (div_le_div_of_nonneg_right (by nlinarith [hs.1])
      (by positivity))
  have hF2 : F < F_hi := (div_le_div_of_nonneg_right (by nlinarith [hs.2])
    (by positivity)).trans_lt (div_lt_div_of_pos_left
      (mul_pos (by linarith) (by linarith [hs.1, hs.2])) (by positivity) (by linarith))
  have hF0 : 0 < F_lo := by dsimp [F_lo]; positivity
  have hbF1 : F_lo * s₁ ^ 2 ≤ F * s ^ 2 :=
    mul_le_mul hF1.le (pow_le_pow_left₀ hs₁ hs.1 2) (sq_nonneg s₁) (hF0.le.trans hF1.le)
  have hbF2 : F * s ^ 2 ≤ F_hi * s₂ ^ 2 := mul_le_mul hF2.le (pow_le_pow_left₀ hs0 hs.2 2)
    (sq_nonneg s) (hF0.le.trans hF1.le |>.trans hF2.le)
  have hcF1 : F_lo * (12 - 8 * s₂) ≤ F * (12 - 8 * s) :=
    mul_le_mul hF1.le (by linarith [hs.2]) (by linarith [hs₂]) (hF0.le.trans hF1.le)
  have hcF2 : F * (12 - 8 * s) ≤ F_hi * (12 - 8 * s₁) := mul_le_mul hF2.le (by linarith [hs.1])
    (by linarith [hs.2, hs₂]) (hF0.le.trans hF1.le |>.trans hF2.le)
  have hsq1 : s₁ * (1 + s₁) ≤ s * (1 + s) := by nlinarith [hs.1, hs₁, hs0]
  have hsq2 : s * (1 + s) ≤ s₂ * (1 + s₂) := by nlinarith [hs.2, hs0, hs₂]
  have hp1 : 10 * U2_00 * s₁ * (1 + s₁) ≤ 10 * U2_00 * s * (1 + s) := by
    calc 10 * U2_00 * s₁ * (1 + s₁) = 10 * U2_00 * (s₁ * (1 + s₁)) := by ring
      _ ≤ 10 * U2_00 * (s * (1 + s)) := mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = 10 * U2_00 * s * (1 + s) := by ring
  have hp2 : 10 * U2_00 * s * (1 + s) ≤ 10 * U2_00 * s₂ * (1 + s₂) := by
    calc 10 * U2_00 * s * (1 + s) = 10 * U2_00 * (s * (1 + s)) := by ring
      _ ≤ 10 * U2_00 * (s₂ * (1 + s₂)) := mul_le_mul_of_nonneg_left hsq2 (by positivity)
      _ = 10 * U2_00 * s₂ * (1 + s₂) := by ring
  have hc1 : 8 * U2_00 * (3 * s₁ - 1) ≤ 8 * U2_00 * (3 * s - 1) := by nlinarith [hs.1]
  have hc2 : 8 * U2_00 * (3 * s - 1) ≤ 8 * U2_00 * (3 * s₂ - 1) := by nlinarith [hs.2]
  have hbP : bEccPos s = 10 * U2_00 * s * (1 + s) + F * s ^ 2 := by
    rw [bEccPos_def, bEcc_def]; dsimp [F]; ring
  have hbN : bEccNeg s = 10 * U2_00 * s * (1 + s) - F * s ^ 2 := by
    rw [bEccNeg_def, bEcc_def]; dsimp [F]; ring
  have hcP : cEccPos s = 8 * U2_00 * (3 * s - 1) - F * (12 - 8 * s) := by
    rw [cEccPos_def, cEcc_def]; dsimp [F]; ring
  have hcN : cEccNeg s = 8 * U2_00 * (3 * s - 1) + F * (12 - 8 * s) := by
    rw [cEccNeg_def, cEcc_def]; dsimp [F]; ring
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma hatYMin_tight_bounds : 0.116589 < hatYMin ∧ hatYMin < 0.116590 := by
  have h1 := Real.lt_sqrt_of_sq_lt (show (4.5825756 : ℝ) ^ 2 < 21 by norm_num)
  have h2 := (Real.sqrt_lt' (by norm_num)).mpr (show (21 : ℝ) < 4.5825757 ^ 2 by norm_num)
  have hm : mResonance ∈ Set.Icc (0.1165151 : ℝ) 0.1165152 := by
    rw [mResonance_def]; exact ⟨by linarith, by linarith⟩
  have hbc := bc_bounds_interval hm (by norm_num) (by norm_num) (R₁ := 1.659335) (R₂ := 1.659336)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [U2_00_def, U2_10_def] at hbc
  have hdiv1 : (0.116589 : ℝ) ^ 2 < -(bEccPos mResonance) / cEccPos mResonance := by
    rw [show -(bEccPos mResonance) / cEccPos mResonance = bEccPos mResonance / (-cEccPos mResonance)
      by ring, lt_div_iff₀ (by linarith [hbc.2.2.2.1])]; linarith [hbc.1, hbc.2.2.1]
  have hdiv2 : -(bEccPos mResonance) / cEccPos mResonance < (0.116590 : ℝ) ^ 2 := by
    rw [show -(bEccPos mResonance) / cEccPos mResonance = bEccPos mResonance / (-cEccPos mResonance)
      by ring, div_lt_iff₀ (by linarith [hbc.2.2.2.1])]; linarith [hbc.2.1, hbc.2.2.2.1]
  rw [hatYMin_def]; exact ⟨Real.lt_sqrt_of_sq_lt hdiv1, (Real.sqrt_lt' (by norm_num)).mpr hdiv2⟩

private lemma bcNeg_04m_pos :
    0 < bEccNeg (2 / 5 * mResonance) ∧ 0 < cEccNeg (2 / 5 * mResonance) := by
  have h04 : 2 / 5 * mResonance ∈ Set.Icc (0.0466060 : ℝ) 0.0466064 :=
    ⟨by linarith [mResonance_bounds.1], by linarith [mResonance_bounds.2]⟩
  have hbc := bc_bounds_interval h04 (by norm_num) (by norm_num) (R₁ := 1.704292) (R₂ := 1.704295)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [U2_00_def, U2_10_def] at hbc
  exact ⟨by linarith [hbc.2.2.2.2.1], by linarith [hbc.2.2.2.2.2.2.1]⟩

private lemma bEccNeg_pos_of_Icc {s : ℝ} (hs : s ∈ Set.Icc (2 / 5 * mResonance) mResonance) :
    0 < bEccNeg s := by
  have hm := bEccNeg_strictMonoOn.monotoneOn
    ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
    ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2, mResonance_bounds.2]⟩ hs.1
  linarith [bcNeg_04m_pos.1]

private lemma cEccNeg_pos_of_Icc {s : ℝ} (hs : s ∈ Set.Icc (2 / 5 * mResonance) mResonance) :
    0 < cEccNeg s := by
  have hm := cEccNeg_strictMonoOn.monotoneOn
    ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
    ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2, mResonance_bounds.2]⟩ hs.1
  linarith [bcNeg_04m_pos.2]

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

private lemma GCal_point_lt_zero {sgn s yHat L R₁ R₂ del_lo del_hi : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hR₁ : R₁ ^ 2 < 3 - 2 * s - s ^ 2) (hR₂ : 3 - 2 * s - s ^ 2 < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) (hdel : del_lo ≤ delta L ∧ delta L ≤ del_hi) (hd0 : 0 ≤ del_lo)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hcalc : let F_lo := 20 * U2_10 * (3 + s) / (3 * R₂)
      let F_hi := 20 * U2_10 * (3 + s) / (3 * R₁)
      if sgn = 1 then
        let b_hi := 10 * U2_00 * s * (1 + s) + F_hi * s ^ 2
        let c_hi := 8 * U2_00 * (3 * s - 1) - F_lo * (12 - 8 * s)
        b_hi * yHat ^ 3 + c_hi * yHat ^ 5 ≤ 0 ∧
          aEcc s + 2 * del_lo * (b_hi * yHat ^ 3 + c_hi * yHat ^ 5) < 0
      else
        let b_hi := 10 * U2_00 * s * (1 + s) - F_lo * s ^ 2
        let c_hi := 8 * U2_00 * (3 * s - 1) + F_hi * (12 - 8 * s)
        0 ≤ b_hi * yHat ^ 3 + c_hi * yHat ^ 5 ∧
          aEcc s + 2 * del_hi * (b_hi * yHat ^ 3 + c_hi * yHat ^ 5) < 0) :
    GCal sgn s yHat L < 0 := by
  have hbc := bc_bounds_interval ⟨le_rfl, le_rfl⟩ hs.1 hs.2 hR₁ hR₂ hR₁0 hR₂0
  have hy3 : 0 ≤ yHat ^ 3 := pow_nonneg hy.1.le 3; have hy5 : 0 ≤ yHat ^ 5 := pow_nonneg hy.1.le 5
  rcases hsgn with rfl | rfl
  · simp only [↓reduceIte] at hcalc
    set b_hi := 10 * U2_00 * s * (1 + s) + 20 * U2_10 * (3 + s) / (3 * R₁) * s ^ 2
    set c_hi := 8 * U2_00 * (3 * s - 1) - 20 * U2_10 * (3 + s) / (3 * R₂) * (12 - 8 * s)
    have hb : bEccPos s * yHat ^ 3 + cEccPos s * yHat ^ 5 ≤ b_hi * yHat ^ 3 + c_hi * yHat ^ 5 := by
      nlinarith [hbc.2.1, hbc.2.2.2.1]
    rw [← GCalPos_def, GCalPos_eq_delta]; nlinarith [hdel.1, hcalc.1, hcalc.2]
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hcalc
    set b_hi := 10 * U2_00 * s * (1 + s) - 20 * U2_10 * (3 + s) / (3 * R₂) * s ^ 2
    set c_hi := 8 * U2_00 * (3 * s - 1) + 20 * U2_10 * (3 + s) / (3 * R₁) * (12 - 8 * s)
    have hb : bEccNeg s * yHat ^ 3 + cEccNeg s * yHat ^ 5 ≤ b_hi * yHat ^ 3 + c_hi * yHat ^ 5 := by
      nlinarith [hbc.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2]
    rw [← GCalNeg_def, GCalNeg_eq_delta]; nlinarith [hdel.2, hcalc.1, hcalc.2]

private lemma GCal_point_pos {sgn s yHat L R₁ R₂ del_lo del_hi : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hR₁ : R₁ ^ 2 < 3 - 2 * s - s ^ 2) (hR₂ : 3 - 2 * s - s ^ 2 < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) (hdel : del_lo ≤ delta L ∧ delta L ≤ del_hi) (hd0 : 0 ≤ del_lo)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hcalc : let F_lo := 20 * U2_10 * (3 + s) / (3 * R₂)
      let F_hi := 20 * U2_10 * (3 + s) / (3 * R₁)
      if sgn = 1 then
        let b_lo := 10 * U2_00 * s * (1 + s) + F_lo * s ^ 2
        let c_lo := 8 * U2_00 * (3 * s - 1) - F_hi * (12 - 8 * s)
        b_lo * yHat ^ 3 + c_lo * yHat ^ 5 ≤ 0 ∧
          0 < aEcc s + 2 * del_hi * (b_lo * yHat ^ 3 + c_lo * yHat ^ 5)
      else
        let b_lo := 10 * U2_00 * s * (1 + s) - F_hi * s ^ 2
        let c_lo := 8 * U2_00 * (3 * s - 1) + F_lo * (12 - 8 * s)
        0 ≤ b_lo * yHat ^ 3 + c_lo * yHat ^ 5 ∧
          0 < aEcc s + 2 * del_lo * (b_lo * yHat ^ 3 + c_lo * yHat ^ 5)) :
    0 < GCal sgn s yHat L := by
  have hbc := bc_bounds_interval ⟨le_rfl, le_rfl⟩ hs.1 hs.2 hR₁ hR₂ hR₁0 hR₂0
  have hy3 : 0 ≤ yHat ^ 3 := pow_nonneg hy.1.le 3; have hy5 : 0 ≤ yHat ^ 5 := pow_nonneg hy.1.le 5
  rcases hsgn with rfl | rfl
  · simp only [↓reduceIte] at hcalc
    set b_lo := 10 * U2_00 * s * (1 + s) + 20 * U2_10 * (3 + s) / (3 * R₂) * s ^ 2
    set c_lo := 8 * U2_00 * (3 * s - 1) - 20 * U2_10 * (3 + s) / (3 * R₁) * (12 - 8 * s)
    have hb : b_lo * yHat ^ 3 + c_lo * yHat ^ 5 ≤ bEccPos s * yHat ^ 3 + cEccPos s * yHat ^ 5 := by
      nlinarith [hbc.1, hbc.2.2.1]
    rw [← GCalPos_def, GCalPos_eq_delta]; nlinarith [delta_nonneg L, hdel.2, hcalc.1, hcalc.2]
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hcalc
    set b_lo := 10 * U2_00 * s * (1 + s) - 20 * U2_10 * (3 + s) / (3 * R₁) * s ^ 2
    set c_lo := 8 * U2_00 * (3 * s - 1) + 20 * U2_10 * (3 + s) / (3 * R₂) * (12 - 8 * s)
    have hb : b_lo * yHat ^ 3 + c_lo * yHat ^ 5 ≤ bEccNeg s * yHat ^ 3 + cEccNeg s * yHat ^ 5 := by
      nlinarith [hbc.2.2.2.2.1, hbc.2.2.2.2.2.2.1]
    rw [← GCalNeg_def, GCalNeg_eq_delta]; nlinarith [hdel.1, hcalc.1, hcalc.2]

private lemma hasDerivAt_y_mul_implicit {sgn yHat L : ℝ} {sFun : ℝ → ℝ}
    (hsgn : |sgn| ≤ 1) (hy : yHat ∈ Set.Ioo 0 (1 / 2)) (hL : L ∈ Set.Ioc 0 LMax)
    (hdiff : DifferentiableAt ℝ sFun yHat) (hs_cc : sFun yHat ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hev_zero : (fun y ↦ GCal sgn (sFun y) y L) =ᶠ[𝓝 yHat] (0 : ℝ → ℝ)) :
    HasDerivAt (fun y ↦ y * sFun y)
      ((sFun yHat * GCalDerivS sgn (sFun yHat) yHat L -
        yHat * (2 * delta L * (3 * bEcc sgn (sFun yHat) * yHat ^ 2 +
          5 * cEcc sgn (sFun yHat) * yHat ^ 4))) /
        GCalDerivS sgn (sFun yHat) yHat L) yHat := by
  set s := sFun yHat; have hs' := hdiff.hasDerivAt; have hrad := rad_pos_of_Icc_half hs_cc
  have hy3 := (hasDerivAt_pow 3 yHat).congr_deriv
    (show ((3 : ℕ) : ℝ) * yHat ^ 2 = 3 * yHat ^ 2 by norm_num)
  have hy5 := (hasDerivAt_pow 5 yHat).congr_deriv
    (show ((5 : ℕ) : ℝ) * yHat ^ 4 = 5 * yHat ^ 4 by norm_num)
  have hp3 := ((bEcc_hasDerivAt (sgn := sgn) hrad).comp yHat hs').fun_mul hy3
  have hp5 := ((cEcc_hasDerivAt (sgn := sgn) hrad).comp yHat hs').fun_mul hy5
  have hpoly_d := ((aEcc_hasDerivAt s).comp yHat hs').fun_add
    ((hp3.fun_add hp5).const_mul (2 * delta L))
  have hev' : (fun y ↦ aEcc (sFun y) +
      2 * delta L * (bEcc sgn (sFun y) * y ^ 3 + cEcc sgn (sFun y) * y ^ 5)) =ᶠ[𝓝 yHat] 0 :=
    hev_zero.mono fun y hy_eq ↦ by dsimp only at hy_eq ⊢; rw [← GCal_eq_delta]; exact hy_eq
  have hzero_d := hpoly_d.unique ((hasDerivAt_const yHat (0 : ℝ)).congr_of_eventuallyEq hev')
  dsimp only [Function.comp_apply] at hzero_d
  have hd_pos := GCalDerivS_pos hsgn hs_cc hy.1 hL.1
  have hG_eq : aEccDeriv s * deriv sFun yHat + 2 * delta L *
      ((bEccDeriv sgn s * deriv sFun yHat * yHat ^ 3 + bEcc sgn s * (3 * yHat ^ 2)) +
        (cEccDeriv sgn s * deriv sFun yHat * yHat ^ 5 + cEcc sgn s * (5 * yHat ^ 4))) =
      GCalDerivS sgn s yHat L * deriv sFun yHat + 2 * delta L *
        (3 * bEcc sgn s * yHat ^ 2 + 5 * cEcc sgn s * yHat ^ 4) := by
    rw [GCalDerivS_def, delta_def]; ring
  have hs'_eq : deriv sFun yHat =
      -(2 * delta L * (3 * bEcc sgn s * yHat ^ 2 + 5 * cEcc sgn s * yHat ^ 4)) /
        GCalDerivS sgn s yHat L := by rw [eq_div_iff hd_pos.ne']; linarith [hzero_d, hG_eq]
  exact ((hasDerivAt_id' yHat).fun_mul hs').congr_deriv
    (by rw [hs'_eq]; field_simp [hd_pos.ne']; dsimp [s]; ring)

private lemma sFun_contDiffAt_y {f : ℝ → ℝ → ℝ} {yHat L : ℝ}
    (hf : ContDiffAt ℝ ω (Function.uncurry f) (yHat, L)) :
    ContDiffAt ℝ ω (fun y ↦ f y L) yHat :=
  hf.comp yHat (contDiffAt_id.prodMk contDiffAt_const)

/-! ### Section 2: Fixed Points of the Form `(0, y)` (`prop:fixedpointscasepos`) -/

/-- Normalized angular momentum curve `\hat\Gamma_+(\hat y; L) = \hat y \, s_+(\hat y; L)`. -/
noncomputable def hatGammaPos (yHat L : ℝ) : ℝ := yHat * sPosFun yHat L
/-- Lower threshold `\hat\Gamma_{\min}^+ = \hat y_{\min} m` for `(0, y)` equilibria. -/
noncomputable def hatGammaMinPlus : ℝ := hatYMin * mResonance
/-- Upper threshold `\hat\Gamma_{\max}^+(L) = \hat\Gamma_+(1/2; L)` for `(0, y)` equilibria. -/
noncomputable def hatGammaMaxPlus (L : ℝ) : ℝ := hatGammaPos (1 / 2) L
/-- Normalized eccentric action `\hat y_+(\hat\Gamma; L)` on the `(0, y)` branch. -/
noncomputable def yHatPlus (gammaHat L : ℝ) : ℝ :=
  Classical.epsilon (fun yHat ↦ yHat ∈ Set.Icc hatYMin (1 / 2) ∧ hatGammaPos yHat L = gammaHat)
/-- Physical eccentric action `y_+(\Gamma; L) = L \hat y_+(\Gamma / L; L)` on `(0, y)`. -/
noncomputable def yPlus (Γ L : ℝ) : ℝ := L * yHatPlus (Γ / L) L

lemma hatGammaPos_def (yHat L : ℝ) : hatGammaPos yHat L = yHat * sPosFun yHat L := rfl
lemma hatGammaMinPlus_def : hatGammaMinPlus = hatYMin * mResonance := rfl
lemma hatGammaMaxPlus_def (L : ℝ) : hatGammaMaxPlus L = hatGammaPos (1 / 2) L := rfl
lemma yHatPlus_def (gammaHat L : ℝ) : yHatPlus gammaHat L =
    Classical.epsilon (fun yHat ↦ yHat ∈ Set.Icc hatYMin (1 / 2) ∧ hatGammaPos yHat L = gammaHat) :=
  rfl
lemma yPlus_def (Γ L : ℝ) : yPlus Γ L = L * yHatPlus (Γ / L) L := rfl

lemma hatGammaPos_hatYMin {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    hatGammaPos hatYMin L = hatGammaMinPlus := by
  rw [hatGammaPos_def, sPosFun_hatYMin hL, hatGammaMinPlus_def]

/-- Quantitative enclosure `0.013584 < \hat\Gamma_{\min}^+ < 0.013585`. -/
theorem hatGammaMinPlus_bounds : 0.013584 < hatGammaMinPlus ∧ hatGammaMinPlus < 0.013585 := by
  obtain ⟨hy1, hy2⟩ := hatYMin_tight_bounds; obtain ⟨hm1, hm2⟩ := mResonance_bounds
  rw [hatGammaMinPlus_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- Strict monotonicity of `L \mapsto \hat\Gamma_+(\hat y; L)` on `(0, L_{\max}]` for
`\hat y \in (\hat y_{\min}, 1/2]`. -/
theorem hatGammaPos_strictMonoOn_L {yHat : ℝ} (hy : yHat ∈ Set.Ioc hatYMin (1 / 2)) :
    StrictMonoOn (hatGammaPos yHat) (Set.Ioc 0 LMax) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  have hy' : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hatYMin_bounds.1, hy.1], hy.2⟩
  set s₁ := sPosFun yHat L₁; have hs₁ := sPosFun_mem_Ioo_of_gt hy hL₁
  have ha_pos := aEcc_pos_of_gt hs₁.1; have hG₁ := GCalPos_sPosFun hy' hL₁
  rw [GCalPos_eq_delta] at hG₁
  have hdel₁ := delta_pos hL₁.1; have hy3 := pow_pos hy'.1 3
  have hbc_neg : bEccPos s₁ * yHat ^ 3 + cEccPos s₁ * yHat ^ 5 < 0 := by nlinarith
  have hdel_lt := delta_strictMonoOn hL₁.1.le hL₂.1.le hlt
  have hG₂ : GCalPos s₁ yHat L₂ < 0 := by rw [GCalPos_eq_delta]; nlinarith
  have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hs₁.1], hs₁.2.le.trans (by linarith [mResonance_bounds.2])⟩
  rw [hatGammaPos_def, hatGammaPos_def]
  exact mul_lt_mul_of_pos_left (sPosFun_gt_of_GCalPos_neg hs₁_mem hy' hL₂ hG₂) hy'.1

/-- Strict monotonicity of `\hat\Gamma_{\max}^+` on `(0, L_{\max}]`. -/
theorem hatGammaMaxPlus_strictMonoOn : StrictMonoOn hatGammaMaxPlus (Set.Ioc 0 LMax) :=
  fun _ h1 _ h2 hlt ↦ hatGammaPos_strictMonoOn_L ⟨by linarith [hatYMin_bounds.2], le_rfl⟩ h1 h2 hlt

/-- Rough enclosure `\hat\Gamma_{\max}^+(L) \in (\frac{1}{2} m, \frac{3}{4} m)` on
`(0, L_{\max}]`. -/
theorem hatGammaMaxPlus_mem_Ioo {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    hatGammaMaxPlus L ∈ Set.Ioo (mResonance / 2) (3 / 4 * mResonance) := by
  have hs := sPosFun_mem_Ioo_of_gt ⟨by linarith [hatYMin_bounds.2], le_rfl⟩ hL
  rw [hatGammaMaxPlus_def, hatGammaPos_def]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Quantitative enclosure `\hat\Gamma_{\max}^+(L) \in (0.058270, 0.086681)` for
`L \in [L_{\min}, L_{\max}]`. -/
theorem hatGammaMaxPlus_bounds {L : ℝ} (hL : L ∈ Set.Icc LMin LMax) :
    0.058270 < hatGammaMaxPlus L ∧ hatGammaMaxPlus L < 0.086681 := by
  have hy_half : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1 : 0.058270 < hatGammaMaxPlus LMin := by
    have hG := GCal_point_lt_zero (sgn := 1) (s := 0.116540) (yHat := 1 / 2) (L := LMin)
      ⟨by norm_num, by norm_num⟩ hy_half (R₁ := 1.659317) (R₂ := 1.659320) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨deltaMin_bounds.1.le, deltaMin_bounds.2.le⟩
      (by norm_num) (Or.inl rfl) (by norm_num [aEcc_def, U2_00_def, U2_10_def])
    rw [hatGammaMaxPlus_def, hatGammaPos_def]
    linarith [sPosFun_gt_of_GCalPos_neg (s := 0.116540) ⟨by norm_num, by norm_num⟩ hy_half
      LMin_mem_Ioc (by simpa [GCalPos_def] using hG)]
  have h2 : hatGammaMaxPlus LMax < 0.086681 := by
    have hG := GCal_point_pos (sgn := 1) (s := 0.173362) (yHat := 1 / 2) (L := LMax)
      ⟨by norm_num, by norm_num⟩ hy_half (R₁ := 1.619635) (R₂ := 1.619638) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      ⟨deltaMax_eq ▸ deltaMax_tight_bounds.1.le, deltaMax_eq ▸ deltaMax_tight_bounds.2.le⟩
      (by norm_num) (Or.inl rfl) (by norm_num [aEcc_def, U2_00_def, U2_10_def])
    rw [hatGammaMaxPlus_def, hatGammaPos_def]
    linarith [sPosFun_lt_of_GCalPos_pos (s := 0.173362) ⟨by norm_num, by norm_num⟩ hy_half
      LMax_mem_Ioc (by simpa [GCalPos_def] using hG)]
  have hL' : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
  exact ⟨h1.trans_le (hatGammaMaxPlus_strictMonoOn.monotoneOn LMin_mem_Ioc hL' hL.1),
    (hatGammaMaxPlus_strictMonoOn.monotoneOn hL' LMax_mem_Ioc hL.2).trans_lt h2⟩

private lemma GCalPos_deriv_y_neg_coeff {s yHat : ℝ}
    (hs : s ∈ Set.Icc mResonance (3 / 2 * mResonance)) (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) :
    3 * bEccPos s + 5 * cEccPos s * yHat ^ 2 < 0 := by
  have hs32 : 3 / 2 * mResonance ∈ Set.Icc (0.1747725 : ℝ) 0.1747740 :=
    ⟨by linarith [mResonance_bounds.1], by linarith [mResonance_bounds.2]⟩
  have hbc := bc_bounds_interval hs32 (by norm_num) (by norm_num) (R₁ := 1.618611) (R₂ := 1.618615)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [U2_00_def, U2_10_def] at hbc
  have hs_sub : s ∈ Set.Icc 0 (1 / 2) :=
    ⟨mResonance_pos.le.trans hs.1, hs.2.trans (by linarith [mResonance_bounds.2])⟩
  have hm32 : 3 / 2 * mResonance ∈ Set.Icc 0 (1 / 2) :=
    ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
  have hb_le := bEccPos_strictMonoOn.monotoneOn hs_sub hm32 hs.2
  have hc_le := cEccPos_strictMonoOn.monotoneOn hs_sub hm32 hs.2
  have hy2 : (0.11658 : ℝ) ^ 2 < yHat ^ 2 := by nlinarith [hatYMin_bounds.1, hy.1]
  have hc_neg : cEccPos (3 / 2 * mResonance) < -78.79392 := by linarith [hbc.2.2.2.1]
  nlinarith [hbc.2.1]

private lemma hatGammaPos_y_deriv_aux {yHat L : ℝ} (hy : yHat ∈ Set.Ioo 0 (1 / 2))
    (hL : L ∈ Set.Ioc 0 LMax) :
    HasDerivAt (fun y ↦ hatGammaPos y L)
      ((sPosFun yHat L * GCalDerivS 1 (sPosFun yHat L) yHat L -
        yHat * (2 * delta L * (3 * bEccPos (sPosFun yHat L) * yHat ^ 2 +
          5 * cEccPos (sPosFun yHat L) * yHat ^ 4))) /
        GCalDerivS 1 (sPosFun yHat L) yHat L) yHat := by
  have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hy.1, hy.2.le⟩
  have hdiff :=
    (sFun_contDiffAt_y (sPosFun_contDiffAt_omega hy_ioc hL)).differentiableAt (by simp)
  have hs_oo := sPosFun_mem_Ioo hy_ioc hL
  have hs_cc : sPosFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨hs_oo.1.le, hs_oo.2.le.trans (by linarith [mResonance_bounds.2])⟩
  have hev : (fun y ↦ GCal 1 (sPosFun y L) y L) =ᶠ[𝓝 yHat] (0 : ℝ → ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun y hy_m ↦ by
      dsimp only; rw [← GCalPos_def]; exact GCalPos_sPosFun ⟨hy_m.1, hy_m.2.le⟩ hL
  simpa only [hatGammaPos_def, bEccPos_def, cEccPos_def] using
    hasDerivAt_y_mul_implicit (by norm_num) hy hL hdiff hs_cc hev

private lemma hatGammaPos_continuousOn {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    ContinuousOn (fun yHat ↦ hatGammaPos yHat L) (Set.Icc hatYMin (1 / 2)) := fun yHat hy ↦
  ((continuousAt_id (x := yHat)).fun_mul
    (sFun_contDiffAt_y (sPosFun_contDiffAt_omega ⟨hatYMin_pos.trans_le hy.1, hy.2⟩ hL)).continuousAt
      ).continuousWithinAt

/-- Strict monotonicity of `\hat y \mapsto \hat\Gamma_+(\hat y; L)` on `[\hat y_{\min}, 1/2]`
for any `L \in (0, L_{\max}]`. -/
theorem hatGammaPos_strictMonoOn {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    StrictMonoOn (fun yHat ↦ hatGammaPos yHat L) (Set.Icc hatYMin (1 / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (hatGammaPos_continuousOn hL)
    (fun yHat hy ↦ by
      rw [interior_Icc] at hy
      exact (hatGammaPos_y_deriv_aux ⟨hatYMin_pos.trans hy.1, hy.2⟩ hL).hasDerivWithinAt)
    (fun yHat hy ↦ ?_)
  rw [interior_Icc] at hy; have hs := sPosFun_mem_Ioo_of_gt ⟨hy.1, hy.2.le⟩ hL
  have hs0 : 0 < sPosFun yHat L := mResonance_pos.trans hs.1
  have hgd := GCalDerivS_pos (sgn := 1) (by norm_num)
    ⟨hs0.le, hs.2.le.trans (by linarith [mResonance_bounds.2])⟩ (hatYMin_pos.trans hy.1) hL.1
  have hneg := GCalPos_deriv_y_neg_coeff ⟨hs.1.le, hs.2.le⟩ ⟨hy.1.le, hy.2.le⟩
  have hdel := delta_pos hL.1; have hy0 := hatYMin_pos.trans hy.1
  have hdy_neg : 2 * delta L * (3 * bEccPos (sPosFun yHat L) * yHat ^ 2 +
      5 * cEccPos (sPosFun yHat L) * yHat ^ 4) < 0 := by
    rw [show 3 * bEccPos (sPosFun yHat L) * yHat ^ 2 + 5 * cEccPos (sPosFun yHat L) * yHat ^ 4 =
      yHat ^ 2 * (3 * bEccPos (sPosFun yHat L) + 5 * cEccPos (sPosFun yHat L) * yHat ^ 2) by ring]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hneg)
  exact div_pos (by nlinarith [mul_pos hs0 hgd]) hgd

/-- Quantitative bounds `0.035913 < \hat\Gamma_+(\hat y_{\mathrm{col}}; L) < 0.037428` for
`L \in [L_{\min}, L_{\max}]`. -/
theorem hatGammaPos_hatYCol_bounds {L : ℝ} (hL : L ∈ Set.Icc LMin LMax) :
    0.035913 < hatGammaPos hatYCol L ∧ hatGammaPos hatYCol L < 0.037428 := by
  have hyc : (0.308224 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hyc2 : (0.308225 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hlo : 0.035913 < hatGammaPos 0.308224 LMin := by
    have hG := GCal_point_lt_zero (sgn := 1) (s := 0.035913 / 0.308224) (yHat := 0.308224)
      (L := LMin) ⟨by norm_num, by norm_num⟩ hyc (R₁ := 1.659333) (R₂ := 1.659336) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨deltaMin_bounds.1.le, deltaMin_bounds.2.le⟩
      (by norm_num) (Or.inl rfl) (by norm_num [aEcc_def, U2_00_def, U2_10_def])
    rw [hatGammaPos_def]
    nlinarith [sPosFun_gt_of_GCalPos_neg (s := 0.035913 / 0.308224) ⟨by norm_num, by norm_num⟩ hyc
      LMin_mem_Ioc (by simpa [GCalPos_def] using hG)]
  have hhi : hatGammaPos 0.308225 LMax < 0.037428 := by
    have hG := GCal_point_pos (sgn := 1) (s := 0.037428 / 0.308225) (yHat := 0.308225)
      (L := LMax) ⟨by norm_num, by norm_num⟩ hyc2 (R₁ := 1.656016) (R₂ := 1.656019) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      ⟨deltaMax_eq ▸ deltaMax_tight_bounds.1.le, deltaMax_eq ▸ deltaMax_tight_bounds.2.le⟩
      (by norm_num) (Or.inl rfl) (by norm_num [aEcc_def, U2_00_def, U2_10_def])
    rw [hatGammaPos_def]
    nlinarith [sPosFun_lt_of_GCalPos_pos (s := 0.037428 / 0.308225) ⟨by norm_num, by norm_num⟩ hyc2
      LMax_mem_Ioc (by simpa [GCalPos_def] using hG)]
  have hL' : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
  have hcol_cc : hatYCol ∈ Set.Icc hatYMin (1 / 2) :=
    ⟨hatYMin_lt_hatYCol.le, by linarith [hatYCol_bounds.2]⟩
  have hm_L1 := (hatGammaPos_strictMonoOn_L (yHat := (0.308224 : ℝ))
    ⟨by linarith [hatYMin_bounds.2], by norm_num⟩).monotoneOn LMin_mem_Ioc hL' hL.1
  have hm_L2 := (hatGammaPos_strictMonoOn_L (yHat := (0.308225 : ℝ))
    ⟨by linarith [hatYMin_bounds.2], by norm_num⟩).monotoneOn hL' LMax_mem_Ioc hL.2
  have hm_y1 := (hatGammaPos_strictMonoOn hL').monotoneOn
    ⟨by linarith [hatYMin_bounds.2], by norm_num⟩ hcol_cc hatYCol_bounds.1.le
  have hm_y2 := (hatGammaPos_strictMonoOn hL').monotoneOn
    hcol_cc ⟨by linarith [hatYMin_bounds.2], by norm_num⟩ hatYCol_bounds.2.le
  exact ⟨hlo.trans_le (hm_L1.trans hm_y1), (hm_y2.trans hm_L2).trans_lt hhi⟩

lemma yHatPlus_spec {gammaHat L : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hG : gammaHat ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L)) :
    yHatPlus gammaHat L ∈ Set.Icc hatYMin (1 / 2) ∧
      hatGammaPos (yHatPlus gammaHat L) L = gammaHat :=
  Classical.epsilon_spec (intermediate_value_Icc (by linarith [hatYMin_bounds.2])
    (hatGammaPos_continuousOn hL) ⟨hatGammaPos_hatYMin hL ▸ hG.1, hG.2⟩)

lemma yHatPlus_eq_iff {yHat gammaHat L : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2))
    (hG : gammaHat ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L)) :
    hatGammaPos yHat L = gammaHat ↔ yHat = yHatPlus gammaHat L := by
  have hsp := yHatPlus_spec hL hG
  exact ⟨fun h ↦ (hatGammaPos_strictMonoOn hL).injOn hy hsp.1 (h.trans hsp.2.symm),
    by rintro rfl; exact hsp.2⟩

/-- Strict monotonicity of `\hat\Gamma \mapsto \hat y_+(\hat\Gamma; L)` on
`[\hat\Gamma_{\min}^+, \hat\Gamma_{\max}^+(L)]`. -/
theorem yHatPlus_strictMonoOn {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    StrictMonoOn (fun gammaHat ↦ yHatPlus gammaHat L)
      (Set.Icc hatGammaMinPlus (hatGammaMaxPlus L)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  have h1 := yHatPlus_spec hL hg₁; have h2 := yHatPlus_spec hL hg₂
  by_contra hle; push Not at hle
  have := (hatGammaPos_strictMonoOn hL).monotoneOn h2.1 h1.1 hle; linarith [h1.2, h2.2]

private lemma hatGammaPos_eq_iff_rHAVField_zero {yHat gammaHat L : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) (hG : gammaHat ∈ Set.Ioo 0 (yHat / 2)) :
    hatGammaPos yHat L = gammaHat ↔ rHAVField L (L * gammaHat) (0, L * yHat) = (0, 0) := by
  have hy_pos : 0 < yHat := hatYMin_pos.trans_le hy.1
  have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hy_pos, hy.2⟩
  have hLG : L * gammaHat ∈ Set.Ioo 0 (L * yHat / 2) :=
    ⟨mul_pos hL.1 hG.1, by nlinarith [hL.1, hG.2]⟩
  have hp1 : 0 < P1 (L * yHat) (L * gammaHat) := by
    rw [P1_def]; exact mul_pos (by linarith [hLG.1, hLG.2]) (by linarith [hLG.1, hLG.2])
  rw [rHAVField_def, Prod.ext_iff, (rHAVFieldY_eq_zero_at_zero_pi L (L * yHat) (L * gammaHat)).1,
    eq_self_iff_true, and_true, rHAVFieldX_zero_iff_FCalPos hL.1 (mul_pos hL.1 hy_pos) hp1,
    FCalPos_def, FCal_eq_zero_iff_GCal hL.1 (mul_pos hL.1 hy_pos) hLG,
    show L * gammaHat / (L * yHat) = gammaHat / yHat by field_simp [hL.1.ne', hy_pos.ne'],
    show L * yHat / L = yHat by field_simp [hL.1.ne'], ← GCalPos_def, sPosFun_eq_iff
      ⟨(div_pos hG.1 hy_pos).le, (div_le_iff₀ hy_pos).mpr (by linarith [hG.2])⟩ hy_ioc hL,
    hatGammaPos_def]
  exact ⟨fun h ↦ by rw [← h]; field_simp [hy_pos.ne'],
    fun h ↦ by rw [← h]; field_simp [hy_pos.ne']⟩

private lemma yHatPlus_gamma_mem_Ioo {gammaHat L : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hG : gammaHat ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L)) :
    gammaHat ∈ Set.Ioo 0 (yHatPlus gammaHat L / 2) := by
  obtain ⟨hy_cc, hgam⟩ := yHatPlus_spec hL hG
  have hy_pos : 0 < yHatPlus gammaHat L := hatYMin_pos.trans_le hy_cc.1
  have hs_oo := sPosFun_mem_Ioo ⟨hy_pos, hy_cc.2⟩ hL
  refine ⟨?_, ?_⟩
  · nth_rw 1 [← hgam]; rw [hatGammaPos_def]; exact mul_pos hy_pos hs_oo.1
  · nth_rw 1 [← hgam]; rw [hatGammaPos_def]; nlinarith [hs_oo.2, mResonance_bounds.2, hy_pos]

/-- Complete characterization of `(0, y)` equilibria of `rHAVField` on
`\hat y \in [\hat y_{\min}, 1/2]` (`prop:fixedpointscasepos`, Section 4.6). -/
theorem prop_fixedpointscasepos {L : ℝ} (hL : L ∈ Set.Icc LMin LMax) :
    StrictMonoOn hatGammaMaxPlus (Set.Icc LMin LMax) ∧
      (∀ L' ∈ Set.Icc LMin LMax, 0.058270 < hatGammaMaxPlus L' ∧ hatGammaMaxPlus L' < 0.086681) ∧
      StrictMonoOn (fun yHat ↦ hatGammaPos yHat L) (Set.Icc hatYMin (1 / 2)) ∧
      (∀ yHat ∈ Set.Icc hatYMin (1 / 2),
        hatGammaPos yHat L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L)) ∧
      (∀ gammaHat, gammaHat ∉ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) →
        ∀ yHat ∈ Set.Icc hatYMin (1 / 2), gammaHat ∈ Set.Ioo 0 (yHat / 2) →
        rHAVField L (L * gammaHat) (0, L * yHat) ≠ (0, 0)) ∧
      (∀ gammaHat ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L),
        ∃! yHat, yHat ∈ Set.Icc hatYMin (1 / 2) ∧ gammaHat ∈ Set.Ioo 0 (yHat / 2) ∧
          rHAVField L (L * gammaHat) (0, L * yHat) = (0, 0)) ∧
      (∀ gammaHat ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L),
        yHatPlus gammaHat L ∈ Set.Icc hatYMin (1 / 2) ∧
          gammaHat ∈ Set.Ioo 0 (yHatPlus gammaHat L / 2) ∧
          rHAVField L (L * gammaHat) (0, L * yHatPlus gammaHat L) = (0, 0)) ∧
      StrictMonoOn (fun gammaHat ↦ yHatPlus gammaHat L)
        (Set.Icc hatGammaMinPlus (hatGammaMaxPlus L)) := by
  have hL' : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
  refine ⟨hatGammaMaxPlus_strictMonoOn.mono (fun _ hx ↦ ⟨LMin_pos.trans_le hx.1, hx.2⟩),
    fun _ h ↦ hatGammaMaxPlus_bounds h, hatGammaPos_strictMonoOn hL', ?_, ?_, ?_, ?_,
    yHatPlus_strictMonoOn hL'⟩
  · intro yHat hy
    exact ⟨hatGammaPos_hatYMin hL' ▸ (hatGammaPos_strictMonoOn hL').monotoneOn
        ⟨le_rfl, by linarith [hatYMin_bounds.2]⟩ hy hy.1,
      (hatGammaPos_strictMonoOn hL').monotoneOn hy ⟨by linarith [hatYMin_bounds.2], le_rfl⟩ hy.2⟩
  · intro gammaHat hnot yHat hy hG heq
    rw [← hatGammaPos_eq_iff_rHAVField_zero hL' hy hG] at heq
    exact hnot ⟨hatGammaPos_hatYMin hL' ▸ (hatGammaPos_strictMonoOn hL').monotoneOn
        ⟨le_rfl, by linarith [hatYMin_bounds.2]⟩ hy hy.1 |>.trans_eq heq,
      heq ▸ (hatGammaPos_strictMonoOn hL').monotoneOn
        hy ⟨by linarith [hatYMin_bounds.2], le_rfl⟩ hy.2⟩
  · intro gammaHat hG
    obtain ⟨hy_cc, hgam⟩ := yHatPlus_spec hL' hG; have hgo := yHatPlus_gamma_mem_Ioo hL' hG
    refine ⟨yHatPlus gammaHat L,
      ⟨hy_cc, hgo, (hatGammaPos_eq_iff_rHAVField_zero hL' hy_cc hgo).mp hgam⟩, ?_⟩
    rintro y' ⟨hy', hG', heq'⟩
    exact (yHatPlus_eq_iff hL' hy' hG).mp ((hatGammaPos_eq_iff_rHAVField_zero hL' hy' hG').mpr heq')
  · intro gammaHat hG
    obtain ⟨hy_cc, hgam⟩ := yHatPlus_spec hL' hG; have hgo := yHatPlus_gamma_mem_Ioo hL' hG
    exact ⟨hy_cc, hgo, (hatGammaPos_eq_iff_rHAVField_zero hL' hy_cc hgo).mp hgam⟩

/-! ### Section 3: Turning-Point Curve `(\hat y_*, a_*, L_*)` (`lem:yaast`) -/

/-- Auxiliary polynomial `\overline{\mathbf{a}}(s) = s \mathbf{a}'(s)`. -/
def aBar (s : ℝ) : ℝ := 2 * s * (5 * s + 4)
/-- Auxiliary function `\overline{\mathbf{b}}(s) = s \mathbf{b}_-'(s) - 3 \mathbf{b}_-(s)`. -/
noncomputable def bBar (s : ℝ) : ℝ := -10 * U2_00 * s * (s + 2) -
  20 * U2_10 * s ^ 2 * (s ^ 2 + 4 * s - 3) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2))
/-- Auxiliary function `\overline{\mathbf{c}}(s) = s \mathbf{c}_-'(s) - 5 \mathbf{c}_-(s)`. -/
noncomputable def cBar (s : ℝ) : ℝ := 8 * U2_00 * (5 - 12 * s) -
  80 * U2_10 * (8 * s ^ 3 + 5 * s ^ 2 - 60 * s + 45) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2))
/-- Implicit turning-point residual `\mathcal{H}(s, \hat y; L)`. -/
noncomputable def HCal (s yHat L : ℝ) : ℝ := s * GCalDerivS (-1) s yHat L -
  2 * delta L * (3 * bEccNeg s * yHat ^ 3 + 5 * cEccNeg s * yHat ^ 5)
/-- Numerator `\mathbf{a}(s) \overline{\mathbf{b}}(s) - \overline{\mathbf{a}}(s) \mathbf{b}_-(s)`
of `\hat y_*(s)^2`. -/
noncomputable def yStarNum (s : ℝ) : ℝ := aEcc s * bBar s - aBar s * bEccNeg s
/-- Denominator `\overline{\mathbf{a}}(s) \mathbf{c}_-(s) - \mathbf{a}(s) \overline{\mathbf{c}}(s)`
of `\hat y_*(s)^2`. -/
noncomputable def yStarDen (s : ℝ) : ℝ := aBar s * cEccNeg s - aEcc s * cBar s
/-- Turning-point normalized action
`\hat y_*(s) = \sqrt{y_{\mathrm{num}}(s) / y_{\mathrm{den}}(s)}`. -/
noncomputable def yHatStar (s : ℝ) : ℝ := Real.sqrt (yStarNum s / yStarDen s)
/-- Turning-point semi-major axis `a_*(s)` solving `\mathcal{G}_-(s, \hat y_*(s); L) = 0`. -/
noncomputable def aStar (s : ℝ) : ℝ := (-aEcc s * aM ^ 3 /
  (2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5))) ^ ((1 : ℝ) / 5)
/-- Turning-point angular momentum `L_*(s) = L(a_*(s)) = \sqrt{\mu a_*(s)}`. -/
noncomputable def LStar (s : ℝ) : ℝ := LOfA (aStar s)
/-- Lower turning-point parameter `s_{\min}` satisfying `a_*(s_{\min}) = a_{\max}`. -/
noncomputable def sMin : ℝ :=
  Classical.epsilon (fun s ↦ s ∈ Set.Icc (0.0965771 : ℝ) 0.0965774 ∧ aStar s = aMax)
/-- Upper turning-point parameter `s_{\max}` satisfying `\hat y_*(s_{\max}) = 1/2`. -/
noncomputable def sMax : ℝ :=
  Classical.epsilon (fun s ↦ s ∈ Set.Icc (0.09679672 : ℝ) 0.09679690 ∧ yHatStar s = 1 / 2)

lemma aBar_def (s : ℝ) : aBar s = 2 * s * (5 * s + 4) := rfl
lemma bBar_def (s : ℝ) : bBar s = -10 * U2_00 * s * (s + 2) -
    20 * U2_10 * s ^ 2 * (s ^ 2 + 4 * s - 3) / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) := rfl
lemma cBar_def (s : ℝ) : cBar s = 8 * U2_00 * (5 - 12 * s) -
    80 * U2_10 * (8 * s ^ 3 + 5 * s ^ 2 - 60 * s + 45) /
      (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) := rfl
lemma HCal_def (s yHat L : ℝ) : HCal s yHat L = s * GCalDerivS (-1) s yHat L -
    2 * delta L * (3 * bEccNeg s * yHat ^ 3 + 5 * cEccNeg s * yHat ^ 5) := rfl
lemma yStarNum_def (s : ℝ) : yStarNum s = aEcc s * bBar s - aBar s * bEccNeg s := rfl
lemma yStarDen_def (s : ℝ) : yStarDen s = aBar s * cEccNeg s - aEcc s * cBar s := rfl
lemma yHatStar_def (s : ℝ) : yHatStar s = Real.sqrt (yStarNum s / yStarDen s) := rfl
lemma aStar_def (s : ℝ) : aStar s = (-aEcc s * aM ^ 3 /
    (2 * mu ^ 2 * rho *
      (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5))) ^ ((1 : ℝ) / 5) := rfl
lemma LStar_def (s : ℝ) : LStar s = LOfA (aStar s) := rfl
lemma sMin_def :
    sMin = Classical.epsilon (fun s ↦ s ∈ Set.Icc (0.0965771 : ℝ) 0.0965774 ∧ aStar s = aMax) := rfl
lemma sMax_def :
    sMax = Classical.epsilon
      (fun s ↦ s ∈ Set.Icc (0.09679672 : ℝ) 0.09679690 ∧ yHatStar s = 1 / 2) := rfl

private def pNum0 (s : ℝ) : ℝ := 10 * U2_00 * (2 * s - 23 * s ^ 2 - 36 * s ^ 3 - 15 * s ^ 4)
private def pNum1 (s : ℝ) : ℝ :=
  20 * U2_10 * (3 * s ^ 2 - 52 * s ^ 3 + 2 * s ^ 4 + 56 * s ^ 5 + 15 * s ^ 6)
private def qDen0 (s : ℝ) : ℝ := 8 * U2_00 * (5 - 60 * s + 85 * s ^ 2 + 90 * s ^ 3)
private def qDen1 (s : ℝ) : ℝ :=
  20 * U2_10 * (180 - 1968 * s + 1064 * s ^ 2 + 1520 * s ^ 3 - 460 * s ^ 4 - 240 * s ^ 5)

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

private lemma yStarNum_eq_poly {s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    yStarNum s = pNum0 s - pNum1 s / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) := by
  have h1s := (one_sub_ne_zero_of_rad_pos hs).1; have hr_ne := Real.sqrt_ne_zero'.mpr hs
  rw [yStarNum_def, aEcc_def, aBar_def, bBar_def, bEccNeg_def, bEcc_def, pNum0, pNum1]
  field_simp [h1s, hr_ne]; ring

private lemma yStarDen_eq_poly {s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    yStarDen s = qDen0 s - qDen1 s / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) := by
  have h1s := (one_sub_ne_zero_of_rad_pos hs).1; have hr_ne := Real.sqrt_ne_zero'.mpr hs
  rw [yStarDen_def, aEcc_def, aBar_def, cBar_def, cEccNeg_def, cEcc_def, qDen0, qDen1]
  field_simp [h1s, hr_ne]; ring

private lemma hasDerivAt_poly_div_one_sub_sqrt {P : ℝ → ℝ} {P' s : ℝ}
    (hP : HasDerivAt P P' s) (hs : 0 < 3 - 2 * s - s ^ 2) :
    HasDerivAt (fun t ↦ P t / (3 * (1 - t) * Real.sqrt (3 - 2 * t - t ^ 2)))
      ((P' * (1 - s) * (3 + s) + 2 * P s * (2 + s)) /
        (3 * (1 - s) * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))) s := by
  have h1s := (one_sub_ne_zero_of_rad_pos hs).1; set r := Real.sqrt (3 - 2 * s - s ^ 2)
  have hr_ne : r ≠ 0 := Real.sqrt_ne_zero'.mpr hs
  have hr_sq : r ^ 2 = 3 - 2 * s - s ^ 2 := Real.sq_sqrt hs.le
  have hinner : HasDerivAt (fun t : ℝ ↦ 3 - 2 * t - t ^ 2) (-2 - 2 * s) s :=
    (((hasDerivAt_const s (3 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 2)).fun_sub
      (hasDerivAt_pow 2 s)).congr_deriv (by push_cast; ring)
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (3 - 2 * t - t ^ 2)) (-(1 + s) / r) s :=
    ((Real.hasStrictDerivAt_sqrt hs.ne').hasDerivAt.comp s hinner).congr_deriv
      (by change 1 / (2 * r) * (-2 - 2 * s) = -(1 + s) / r; field_simp [hr_ne]; ring)
  have h1s_d : HasDerivAt (fun t ↦ 3 * (1 - t)) (-3) s :=
    (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).const_mul 3).congr_deriv (by ring)
  have hden_d := (h1s_d.fun_mul hsqrt).congr_deriv (show -3 * r + 3 * (1 - s) * (-(1 + s) / r) =
    -6 * (1 - s) * (2 + s) / r by field_simp [hr_ne]; rw [hr_sq]; ring)
  refine (hP.div hden_d (mul_ne_zero (mul_ne_zero three_ne_zero h1s) hr_ne)).congr_deriv ?_
  rw [show Real.sqrt (3 - 2 * s - s ^ 2) = r from rfl,
    show (3 * (1 - s) * r) ^ 2 = 9 * (1 - s) ^ 2 * (3 - 2 * s - s ^ 2) by nlinarith [hr_sq]]
  field_simp [h1s, hr_ne, hs.ne']; rw [hr_sq]; ring

private noncomputable def yStarNumDeriv (s : ℝ) : ℝ :=
  10 * U2_00 * (2 - 46 * s - 108 * s ^ 2 - 60 * s ^ 3) - 20 * U2_10 * (18 * s - 468 * s ^ 2 +
    128 * s ^ 3 + 884 * s ^ 4 - 70 * s ^ 5 - 288 * s ^ 6 - 60 * s ^ 7) /
    (3 * (1 - s) * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))

private noncomputable def yStarDenDeriv (s : ℝ) : ℝ :=
  8 * U2_00 * (-60 + 170 * s + 270 * s ^ 2) - 20 * U2_10 * (-5184 + 2808 * s + 11712 * s ^ 2 -
    8560 * s ^ 3 - 3280 * s ^ 4 + 2360 * s ^ 5 + 720 * s ^ 6) /
    (3 * (1 - s) * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))

private lemma yStarNum_hasDerivAt {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt yStarNum (yStarNumDeriv s) s := by
  have hrad := rad_pos_Ioo hs; have h1s := (one_sub_ne_zero_of_rad_pos hrad).1
  have hr_ne := Real.sqrt_ne_zero'.mpr hrad
  have hev : yStarNum =ᶠ[𝓝 s] fun t ↦ pNum0 t - pNum1 t /
      (3 * (1 - t) * Real.sqrt (3 - 2 * t - t ^ 2)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ ht ↦ yStarNum_eq_poly (rad_pos_Ioo ht)
  have hp1 : HasDerivAt pNum0 (10 * U2_00 * (2 - 46 * s - 108 * s ^ 2 - 60 * s ^ 3)) s :=
    (((((hasDerivAt_id' s).const_mul 2).fun_sub ((hasDerivAt_pow 2 s).const_mul 23)).fun_sub
      ((hasDerivAt_pow 3 s).const_mul 36)).fun_sub ((hasDerivAt_pow 4 s).const_mul 15)).const_mul
      (10 * U2_00) |>.congr_deriv (by push_cast; ring)
  have hP : HasDerivAt pNum1
      (20 * U2_10 * (6 * s - 156 * s ^ 2 + 8 * s ^ 3 + 280 * s ^ 4 + 90 * s ^ 5)) s :=
    ((((((hasDerivAt_pow 2 s).const_mul 3).fun_sub ((hasDerivAt_pow 3 s).const_mul 52)).fun_add
      ((hasDerivAt_pow 4 s).const_mul 2)).fun_add ((hasDerivAt_pow 5 s).const_mul 56)).fun_add
      ((hasDerivAt_pow 6 s).const_mul 15)).const_mul (20 * U2_10)
      |>.congr_deriv (by push_cast; ring)
  refine (hp1.fun_sub (hasDerivAt_poly_div_one_sub_sqrt hP hrad)).congr_of_eventuallyEq hev
    |>.congr_deriv ?_
  rw [yStarNumDeriv, pNum1]; field_simp [h1s, hr_ne, hrad.ne']; ring

private lemma yStarDen_hasDerivAt {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt yStarDen (yStarDenDeriv s) s := by
  have hrad := rad_pos_Ioo hs; have h1s := (one_sub_ne_zero_of_rad_pos hrad).1
  have hr_ne := Real.sqrt_ne_zero'.mpr hrad
  have hev : yStarDen =ᶠ[𝓝 s] fun t ↦ qDen0 t - qDen1 t /
      (3 * (1 - t) * Real.sqrt (3 - 2 * t - t ^ 2)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ ht ↦ yStarDen_eq_poly (rad_pos_Ioo ht)
  have hp1 : HasDerivAt qDen0 (8 * U2_00 * (-60 + 170 * s + 270 * s ^ 2)) s :=
    ((((hasDerivAt_const s (5 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 60)).fun_add
      ((hasDerivAt_pow 2 s).const_mul 85)).fun_add ((hasDerivAt_pow 3 s).const_mul 90)).const_mul
      (8 * U2_00) |>.congr_deriv (by push_cast; ring)
  have hP : HasDerivAt qDen1
      (20 * U2_10 * (-1968 + 2128 * s + 4560 * s ^ 2 - 1840 * s ^ 3 - 1200 * s ^ 4)) s :=
    ((((((hasDerivAt_const s (180 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 1968)).fun_add
      ((hasDerivAt_pow 2 s).const_mul 1064)).fun_add ((hasDerivAt_pow 3 s).const_mul 1520)).fun_sub
      ((hasDerivAt_pow 4 s).const_mul 460)).fun_sub ((hasDerivAt_pow 5 s).const_mul 240)).const_mul
      (20 * U2_10) |>.congr_deriv (by push_cast; ring)
  refine (hp1.fun_sub (hasDerivAt_poly_div_one_sub_sqrt hP hrad)).congr_of_eventuallyEq hev
    |>.congr_deriv ?_
  rw [yStarDenDeriv, qDen1]; field_simp [h1s, hr_ne, hrad.ne']; ring

private lemma denom_cubic_bounds {s s₁ s₂ R₁ R₂ : ℝ} (hs : s ∈ Set.Icc s₁ s₂)
    (hs₁ : 0 ≤ s₁) (hs₂ : s₂ ≤ 1 / 2) (hR₁ : R₁ ^ 2 < 3 - 2 * s₂ - s₂ ^ 2)
    (hR₂ : 3 - 2 * s₁ - s₁ ^ 2 < R₂ ^ 2) (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) :
    3 * (1 - s₂) * (3 - 2 * s₂ - s₂ ^ 2) * R₁ <
        3 * (1 - s) * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2) ∧
      3 * (1 - s) * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2) <
        3 * (1 - s₁) * (3 - 2 * s₁ - s₁ ^ 2) * R₂ := by
  have hsq₁ := Real.lt_sqrt_of_sq_lt (show R₁ ^ 2 < 3 - 2 * s - s ^ 2 by nlinarith [hs.1, hs.2])
  have hsq₂ :=
    (Real.sqrt_lt' hR₂0).mpr (show 3 - 2 * s - s ^ 2 < R₂ ^ 2 by nlinarith [hs.1, hs.2])
  have hr_lo : 0 < 3 - 2 * s₂ - s₂ ^ 2 := by nlinarith
  have hr1 : 3 - 2 * s₂ - s₂ ^ 2 ≤ 3 - 2 * s - s ^ 2 := by nlinarith [hs.2, hs₁.trans hs.1]
  have hr2 : 3 - 2 * s - s ^ 2 ≤ 3 - 2 * s₁ - s₁ ^ 2 := by nlinarith [hs.1, hs₁]
  have hA1 : 3 * (1 - s₂) * (3 - 2 * s₂ - s₂ ^ 2) ≤ 3 * (1 - s) * (3 - 2 * s - s ^ 2) :=
    mul_le_mul (by linarith [hs.2]) hr1 hr_lo.le (by linarith [hs.2, hs₂])
  have hA2 : 3 * (1 - s) * (3 - 2 * s - s ^ 2) ≤ 3 * (1 - s₁) * (3 - 2 * s₁ - s₁ ^ 2) :=
    mul_le_mul (by linarith [hs.1]) hr2 (hr_lo.le.trans hr1) (by linarith [hs.1, hs₁, hs.2, hs₂])
  exact ⟨(mul_lt_mul_of_pos_left hsq₁ ((mul_pos (by linarith) hr_lo).trans_le hA1)).trans_le'
      (mul_le_mul_of_nonneg_right hA1 hR₁0.le),
    (mul_lt_mul_of_pos_left hsq₂ (mul_pos (by linarith [hs.2]) (hr_lo.trans_le hr1))).trans_le
      (mul_le_mul_of_nonneg_right hA2 hR₂0.le)⟩

private lemma yStarNumDeriv_neg_aux {s s₁ s₂ R₁ R₂ q_lo den_lo : ℝ} (hs : s ∈ Set.Icc s₁ s₂)
    (hs₁ : 0 < s₁) (hs₂ : s₂ ≤ 1 / 2) (hR₁ : R₁ ^ 2 < 3 - 2 * s₂ - s₂ ^ 2)
    (hR₂ : 3 - 2 * s₁ - s₁ ^ 2 < R₂ ^ 2) (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂)
    (hden : den_lo < 3 * (1 - s₂) * (3 - 2 * s₂ - s₂ ^ 2) * R₁) (hd0 : 0 < den_lo)
    (hq0 : q_lo ≤ 0) (hq : q_lo ≤ 18 * s₁ - 468 * s₂ ^ 2 + 128 * s₁ ^ 3 + 884 * s₁ ^ 4 -
      70 * s₂ ^ 5 - 288 * s₂ ^ 6 - 60 * s₂ ^ 7)
    (htop : 10 * U2_00 * (2 - 46 * s₁ - 108 * s₁ ^ 2 - 60 * s₁ ^ 3) +
      20 * U2_10 * (-q_lo) / den_lo < 0) : yStarNumDeriv s < 0 := by
  have hden' := (denom_cubic_bounds hs hs₁.le hs₂ hR₁ hR₂ hR₁0 hR₂0).1
  have hs0 := hs₁.le.trans hs.1
  have hp2 := pow_le_pow_left₀ hs0 hs.2 2; have hp3 := pow_le_pow_left₀ hs₁.le hs.1 3
  have hp4 := pow_le_pow_left₀ hs₁.le hs.1 4; have hp5 := pow_le_pow_left₀ hs0 hs.2 5
  have hp6 := pow_le_pow_left₀ hs0 hs.2 6; have hp7 := pow_le_pow_left₀ hs0 hs.2 7
  have hp2_lo := pow_le_pow_left₀ hs₁.le hs.1 2
  have hq_s : -(18 * s - 468 * s ^ 2 + 128 * s ^ 3 + 884 * s ^ 4 - 70 * s ^ 5 - 288 * s ^ 6 -
      60 * s ^ 7) ≤ -q_lo := by linarith [hs.1]
  have hU1 := U2_10_pos; have hU0 := U2_00_pos
  have hdiv : -(20 * U2_10 * (18 * s - 468 * s ^ 2 + 128 * s ^ 3 + 884 * s ^ 4 - 70 * s ^ 5 -
      288 * s ^ 6 - 60 * s ^ 7) / (3 * (1 - s) * (3 - 2 * s - s ^ 2) *
      Real.sqrt (3 - 2 * s - s ^ 2))) ≤ 20 * U2_10 * (-q_lo) / den_lo := by
    rw [neg_div', ← mul_neg]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_s (by positivity))
      (by linarith)).trans (div_le_div_of_nonneg_left (by nlinarith) hd0 (by linarith))
  have ht1 : 10 * U2_00 * (2 - 46 * s - 108 * s ^ 2 - 60 * s ^ 3) ≤
      10 * U2_00 * (2 - 46 * s₁ - 108 * s₁ ^ 2 - 60 * s₁ ^ 3) := by nlinarith [hs.1]
  rw [yStarNumDeriv]; linarith

private lemma yStarNumDeriv_neg {s : ℝ} (hs : s ∈ Set.Icc (2 / 5 * mResonance) mResonance) :
    yStarNumDeriv s < 0 := by
  have hlo : (0.0466 : ℝ) ≤ s := by linarith [mResonance_bounds.1, hs.1]
  have hhi : s ≤ (0.1166 : ℝ) := by linarith [mResonance_bounds.2, hs.2]
  rcases le_or_gt s (0.07 : ℝ) with h1 | h2
  · exact yStarNumDeriv_neg_aux ⟨hlo, h1⟩ (by norm_num) (by norm_num) (R₁ := 1.689703)
      (R₂ := 1.7043) (q_lo := -1.44) (den_lo := 13.45) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [U2_00_def, U2_10_def])
  · exact yStarNumDeriv_neg_aux ⟨h2.le, hhi⟩ (by norm_num) (by norm_num) (R₁ := 1.659277)
      (R₂ := 1.689706) (q_lo := -5.05) (den_lo := 12.10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [U2_00_def, U2_10_def])

private lemma yStarDenDeriv_pos {s : ℝ} (hs : s ∈ Set.Icc (2 / 5 * mResonance) mResonance) :
    0 < yStarDenDeriv s := by
  have hlo : (0.0466 : ℝ) ≤ s := by linarith [mResonance_bounds.1, hs.1]
  have hhi : s ≤ (0.1166 : ℝ) := by linarith [mResonance_bounds.2, hs.2]
  have hU0 := U2_00_def; have hU1 := U2_10_def
  have hden := denom_cubic_bounds ⟨hlo, hhi⟩ (by norm_num) (by norm_num) (R₁ := 1.659277)
    (R₂ := 1.704299) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hden
  have hp2 := pow_le_pow_left₀ (by linarith : 0 ≤ s) hhi 2
  have hp3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.0466) hlo 3
  have hp4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.0466) hlo 4
  have hp5 := pow_le_pow_left₀ (by linarith : 0 ≤ s) hhi 5
  have hp6 := pow_le_pow_left₀ (by linarith : 0 ≤ s) hhi 6
  have hp2_lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.0466) hlo 2
  have hq : 4698 ≤ -(-5184 + 2808 * s + 11712 * s ^ 2 - 8560 * s ^ 3 - 3280 * s ^ 4 +
      2360 * s ^ 5 + 720 * s ^ 6) := by linarith
  have hdiv : 20 * U2_10 * 4698 / 14.16 ≤ -(20 * U2_10 * (-5184 + 2808 * s + 11712 * s ^ 2 -
      8560 * s ^ 3 - 3280 * s ^ 4 + 2360 * s ^ 5 + 720 * s ^ 6) /
      (3 * (1 - s) * (3 - 2 * s - s ^ 2) * Real.sqrt (3 - 2 * s - s ^ 2))) := by
    rw [neg_div', ← mul_neg]
    exact (div_le_div_of_nonneg_left (by norm_num [hU1]) (by linarith [hden.1])
      (by linarith [hden.2])).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq
      (by norm_num [hU1])) (by linarith [hden.1]))
  have ht1 : 8 * U2_00 * (-60 + 170 * 0.0466 + 270 * 0.0466 ^ 2) ≤
      8 * U2_00 * (-60 + 170 * s + 270 * s ^ 2) := by nlinarith [U2_00_pos]
  rw [yStarDenDeriv]; norm_num [hU0, hU1] at ht1 hdiv ⊢; linarith

/-- Strict anti-monotonicity of `yStarNum` on `[\frac{2}{5} m, m]`. -/
theorem yStarNum_strictAntiOn : StrictAntiOn yStarNum (Set.Icc (2 / 5 * mResonance) mResonance) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (fun _ hs ↦ (yStarNum_hasDerivAt ⟨by linarith [mResonance_pos, hs.1],
      by linarith [hs.2, mResonance_bounds.2]⟩).continuousAt.continuousWithinAt)
    (fun _ hs ↦ (yStarNum_hasDerivAt ⟨by linarith [mResonance_pos, (interior_subset hs).1],
      by linarith [(interior_subset hs).2, mResonance_bounds.2]⟩).hasDerivWithinAt)
    (fun _ hs ↦ yStarNumDeriv_neg (interior_subset hs))

/-- Strict monotonicity of `yStarDen` on `[\frac{2}{5} m, m]`. -/
theorem yStarDen_strictMonoOn : StrictMonoOn yStarDen (Set.Icc (2 / 5 * mResonance) mResonance) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun _ hs ↦ (yStarDen_hasDerivAt ⟨by linarith [mResonance_pos, hs.1],
      by linarith [hs.2, mResonance_bounds.2]⟩).continuousAt.continuousWithinAt)
    (fun _ hs ↦ (yStarDen_hasDerivAt ⟨by linarith [mResonance_pos, (interior_subset hs).1],
      by linarith [(interior_subset hs).2, mResonance_bounds.2]⟩).hasDerivWithinAt)
    (fun _ hs ↦ yStarDenDeriv_pos (interior_subset hs))

private lemma yStar_bounds_point (s R₁ R₂ : ℝ) (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2)
    (hR₁ : R₁ ^ 2 < 3 - 2 * s - s ^ 2) (hR₂ : 3 - 2 * s - s ^ 2 < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) (hp1 : pNum1 s ≤ 0) (hq1 : 0 ≤ qDen1 s) :
    pNum0 s - pNum1 s / (3 * (1 - s) * R₂) ≤ yStarNum s ∧
      yStarNum s ≤ pNum0 s - pNum1 s / (3 * (1 - s) * R₁) ∧
      qDen0 s - qDen1 s / (3 * (1 - s) * R₁) ≤ yStarDen s ∧
      yStarDen s ≤ qDen0 s - qDen1 s / (3 * (1 - s) * R₂) := by
  have hrad := rad_pos_of_Icc_half ⟨hs0, hs2⟩
  have hsq₁ := Real.lt_sqrt_of_sq_lt hR₁; have hsq₂ := (Real.sqrt_lt' hR₂0).mpr hR₂
  have hd1 : 3 * (1 - s) * R₁ < 3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2) := by nlinarith
  have hd2 : 3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2) < 3 * (1 - s) * R₂ := by nlinarith
  have hdn : 0 < 3 * (1 - s) * R₁ := by linarith [mul_pos (by linarith : 0 < 1 - s) hR₁0]
  have hp_lo := div_le_div_of_nonneg_left (neg_nonneg.mpr hp1) (by linarith) hd2.le
  have hp_hi := div_le_div_of_nonneg_left (neg_nonneg.mpr hp1) hdn hd1.le
  have hq_lo := div_le_div_of_nonneg_left hq1 (by linarith) hd2.le
  have hq_hi := div_le_div_of_nonneg_left hq1 hdn hd1.le
  rw [yStarNum_eq_poly hrad, yStarDen_eq_poly hrad]
  rw [sub_eq_add_neg (pNum0 s), sub_eq_add_neg (pNum0 s), sub_eq_add_neg (pNum0 s),
    ← neg_div, ← neg_div, ← neg_div]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma yStar_008_bounds :
    -0.03078 < yStarNum 0.08 ∧ yStarNum 0.08 < -0.03077 ∧
      -66.181 < yStarDen 0.08 ∧ yStarDen 0.08 < -66.180 := by
  have hy := yStar_bounds_point 0.08 1.683329 1.683332 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [pNum1, U2_10_def])
    (by norm_num [qDen1, U2_10_def])
  norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def] at hy
  exact ⟨by linarith [hy.1], by linarith [hy.2.1], by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩

private lemma yStar_0097_bounds :
    yStarNum 0.097 < -0.38672 ∧ -0.73325 < yStarDen 0.097 ∧ yStarDen 0.097 < -0.73315 := by
  have hy := yStar_bounds_point 0.097 1.672300 1.672303 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [pNum1, U2_10_def])
    (by norm_num [qDen1, U2_10_def])
  norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def] at hy
  exact ⟨by linarith [hy.2.1], by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩

private lemma yStar_s008_0097_mem {s : ℝ} (hs : s ∈ Set.Icc (0.08 : ℝ) 0.097) :
    s ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
  ⟨by linarith [mResonance_bounds.2, hs.1], by linarith [mResonance_bounds.1, hs.2]⟩

private lemma yStarNum_neg_on {s : ℝ} (hs : s ∈ Set.Icc (0.08 : ℝ) 0.097) : yStarNum s < 0 :=
  (yStarNum_strictAntiOn.antitoneOn
    ⟨by linarith [mResonance_bounds.2], by linarith [mResonance_bounds.1]⟩
    (yStar_s008_0097_mem hs) hs.1).trans_lt (by linarith [yStar_008_bounds.2.1])

private lemma yStarDen_neg_on {s : ℝ} (hs : s ∈ Set.Icc (0.08 : ℝ) 0.097) : yStarDen s < 0 :=
  (yStarDen_strictMonoOn.monotoneOn (yStar_s008_0097_mem hs) ⟨by linarith [mResonance_bounds.2],
    by linarith [mResonance_bounds.1]⟩ hs.2).trans_lt (by linarith [yStar_0097_bounds.2.2])

private lemma HCal_neg_of_le_008 {s yHat L : ℝ} (hs : s ∈ Set.Icc (2 / 5 * mResonance) 0.08)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) (hG : GCalNeg s yHat L = 0) : HCal s yHat L < 0 := by
  have hs_cc : s ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨hs.1, hs.2.trans (by linarith [mResonance_bounds.1])⟩
  have h08_cc : (0.08 : ℝ) ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨by linarith [mResonance_bounds.2], by linarith [mResonance_bounds.1]⟩
  have hden := yStarDen_strictMonoOn.monotoneOn hs_cc h08_cc hs.2
  have hnum := yStarNum_strictAntiOn.antitoneOn hs_cc h08_cc hs.2
  have hb08 := yStar_008_bounds
  have hy2 : (0.11658 : ℝ) ^ 2 < yHat ^ 2 := by nlinarith [hatYMin_bounds.1, hy.1]
  have hdiff : yStarDen s * yHat ^ 2 - yStarNum s < 0 := by nlinarith
  have hb := bEccNeg_pos_of_Icc hs_cc; have hc := cEccNeg_pos_of_Icc hs_cc
  have hy0 := hatYMin_pos.trans_le hy.1
  have hbc : 0 < bEccNeg s + cEccNeg s * yHat ^ 2 := by positivity
  have hmul := HCal_eq_of_GCalNeg_zero
    (rad_pos_of_Icc_half ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2]⟩) hy0 hG
  nlinarith

private lemma HCal_pos_of_ge_0097 {s yHat L : ℝ} (hs : s ∈ Set.Icc 0.097 mResonance)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) (hG : GCalNeg s yHat L = 0) : 0 < HCal s yHat L := by
  have hs_cc : s ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨by linarith [mResonance_bounds.2, hs.1], hs.2⟩
  have h97_cc : (0.097 : ℝ) ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨by linarith [mResonance_bounds.2], by linarith [mResonance_bounds.1]⟩
  have hnum := yStarNum_strictAntiOn.antitoneOn h97_cc hs_cc hs.1
  have hden := yStarDen_strictMonoOn.monotoneOn h97_cc hs_cc hs.1
  have hb97 := yStar_0097_bounds
  have hy2 : yHat ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hatYMin_pos.trans_le hy.1, hy.2]
  have hdiff : 0 < yStarDen s * yHat ^ 2 - yStarNum s := by
    rcases lt_or_ge (yStarDen s) 0 with hdn | hdp <;> nlinarith [sq_nonneg yHat]
  have hb := bEccNeg_pos_of_Icc hs_cc; have hc := cEccNeg_pos_of_Icc hs_cc
  have hy0 := hatYMin_pos.trans_le hy.1
  have hbc : 0 < bEccNeg s + cEccNeg s * yHat ^ 2 := by positivity
  have hmul := HCal_eq_of_GCalNeg_zero
    (rad_pos_of_Icc_half ⟨by linarith [mResonance_pos, hs_cc.1],
      by linarith [hs.2, mResonance_bounds.2]⟩) hy0 hG
  nlinarith

/-- Strict monotonicity of `\hat y_*` on `[0.08, 0.097]`. -/
theorem yHatStar_strictMonoOn : StrictMonoOn yHatStar (Set.Icc (0.08 : ℝ) 0.097) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hn1 := yStarNum_neg_on hs₁; have hd2 := yStarDen_neg_on hs₂
  have hnum_lt :=
    neg_lt_neg (yStarNum_strictAntiOn (yStar_s008_0097_mem hs₁) (yStar_s008_0097_mem hs₂) hlt)
  have hden_lt :=
    neg_lt_neg (yStarDen_strictMonoOn (yStar_s008_0097_mem hs₁) (yStar_s008_0097_mem hs₂) hlt)
  have hratio : (-yStarNum s₁) / (-yStarDen s₁) < (-yStarNum s₂) / (-yStarDen s₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  rw [yHatStar_def, yHatStar_def, ← neg_div_neg_eq (yStarNum s₁), ← neg_div_neg_eq (yStarNum s₂)]
  exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith)) hratio

private lemma yHatStar_pos_on {s : ℝ} (hs : s ∈ Set.Icc (0.08 : ℝ) 0.097) : 0 < yHatStar s := by
  rw [yHatStar_def]
  exact Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (yStarNum_neg_on hs) (yStarDen_neg_on hs))

/-- Strict anti-monotonicity of `a_*` on `[0.08, 0.097]`. -/
theorem aStar_strictAntiOn : StrictAntiOn aStar (Set.Icc (0.08 : ℝ) 0.097) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁_cc := yStar_s008_0097_mem hs₁; have hs₂_cc := yStar_s008_0097_mem hs₂
  have hs₁_h : s₁ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  have hs₂_h : s₂ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  have ha1 : 0 < -aEcc s₁ :=
    neg_pos.mpr (aEcc_neg_of_lt (s := s₁) hs₁_h.1 (by linarith [hs₁.2, mResonance_bounds.1]))
  have ha2 : 0 < -aEcc s₂ :=
    neg_pos.mpr (aEcc_neg_of_lt (s := s₂) hs₂_h.1 (by linarith [hs₂.2, mResonance_bounds.1]))
  have ha_lt := neg_lt_neg (aEcc_strictMonoOn hs₁_h hs₂_h hlt)
  have hy1 := yHatStar_pos_on hs₁; have hy_lt := yHatStar_strictMonoOn hs₁ hs₂ hlt
  have hy2 := hy1.trans hy_lt
  have hb1 := bEccNeg_pos_of_Icc hs₁_cc; have hc1 := cEccNeg_pos_of_Icc hs₁_cc
  have hb2 := bEccNeg_pos_of_Icc hs₂_cc; have hc2 := cEccNeg_pos_of_Icc hs₂_cc
  have hb_lt := bEccNeg_strictMonoOn hs₁_h hs₂_h hlt
  have hc_lt := cEccNeg_strictMonoOn hs₁_h hs₂_h hlt
  have hy3_lt := pow_lt_pow_left₀ hy_lt hy1.le (by norm_num : 3 ≠ 0)
  have hy5_lt := pow_lt_pow_left₀ hy_lt hy1.le (by norm_num : 5 ≠ 0)
  have hbc_lt : bEccNeg s₁ * yHatStar s₁ ^ 3 + cEccNeg s₁ * yHatStar s₁ ^ 5 <
      bEccNeg s₂ * yHatStar s₂ ^ 3 + cEccNeg s₂ * yHatStar s₂ ^ 5 := by
    nlinarith [pow_pos hy1 3, pow_pos hy1 5]
  have haM := aM_pos; have hmu := mu_pos; have hrho := rho_pos
  have hdiv : -aEcc s₂ * aM ^ 3 /
        (2 * mu ^ 2 * rho * (bEccNeg s₂ * yHatStar s₂ ^ 3 + cEccNeg s₂ * yHatStar s₂ ^ 5)) <
      -aEcc s₁ * aM ^ 3 /
        (2 * mu ^ 2 * rho * (bEccNeg s₁ * yHatStar s₁ ^ 3 + cEccNeg s₁ * yHatStar s₁ ^ 5)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_lt_mul_of_pos_left hbc_lt
      (by positivity : 0 < (-aEcc s₂) * aM ^ 3 * (2 * mu ^ 2 * rho))
    have h2 := mul_lt_mul_of_pos_right ha_lt (by positivity : 0 < aM ^ 3 * (2 * mu ^ 2 * rho *
      (bEccNeg s₁ * yHatStar s₁ ^ 3 + cEccNeg s₁ * yHatStar s₁ ^ 5)))
    nlinarith
  rw [aStar_def, aStar_def]; exact Real.rpow_lt_rpow (by positivity) hdiv (by norm_num)

private lemma aStar_pos_on {s : ℝ} (hs : s ∈ Set.Icc (0.08 : ℝ) 0.097) : 0 < aStar s := by
  have hs_cc := yStar_s008_0097_mem hs; have hy := yHatStar_pos_on hs
  have ha : 0 < -aEcc s := neg_pos.mpr
    (aEcc_neg_of_lt (s := s) (by linarith [hs.1]) (by linarith [hs.2, mResonance_bounds.1]))
  have hb := bEccNeg_pos_of_Icc hs_cc; have hc := cEccNeg_pos_of_Icc hs_cc
  have haM := aM_pos; have hmu := mu_pos; have hrho := rho_pos; rw [aStar_def]; positivity

/-- Strict anti-monotonicity of `L_*` on `[0.08, 0.097]`. -/
theorem LStar_strictAntiOn : StrictAntiOn LStar (Set.Icc (0.08 : ℝ) 0.097) := by
  intro s₁ hs₁ s₂ hs₂ hlt; rw [LStar_def, LStar_def, LOfA_def, LOfA_def]
  exact Real.sqrt_lt_sqrt (mul_pos mu_pos (aStar_pos_on hs₂)).le
    (mul_lt_mul_of_pos_left (aStar_strictAntiOn hs₁ hs₂ hlt) mu_pos)

private lemma yHatStar_continuousOn : ContinuousOn yHatStar (Set.Icc (0.08 : ℝ) 0.097) :=
  fun s hs ↦
    (((yStarNum_hasDerivAt ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
      ).div ((yStarDen_hasDerivAt ⟨by linarith [hs.1],
        by linarith [hs.2]⟩).continuousAt.continuousWithinAt) (yStarDen_neg_on hs).ne).sqrt

private lemma aStar_continuousOn : ContinuousOn aStar (Set.Icc (0.08 : ℝ) 0.097) := fun s hs ↦ by
  have hs_cc := yStar_s008_0097_mem hs; have hy := yHatStar_pos_on hs
  have hb := bEccNeg_pos_of_Icc hs_cc; have hc := cEccNeg_pos_of_Icc hs_cc
  have ha_neg : aEcc s < 0 :=
    aEcc_neg_of_lt (s := s) (by linarith [hs.1]) (by linarith [hs.2, mResonance_bounds.1])
  have hrad := rad_pos_of_Icc_half (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hy_c := yHatStar_continuousOn s hs
  have hmu := mu_pos; have hrho := rho_pos; have haM := aM_pos
  have hden : 0 < 2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5) := by
    positivity
  have hnum : 0 < -aEcc s * aM ^ 3 := mul_pos (neg_pos.mpr ha_neg) (pow_pos haM 3)
  exact (((((aEcc_hasDerivAt s).continuousAt.continuousWithinAt).neg.mul
    continuousWithinAt_const).div (continuousWithinAt_const.mul
      ((((bEcc_hasDerivAt (sgn := -1) (s := s) hrad).continuousAt.continuousWithinAt).mul
        (hy_c.pow 3)).add (((cEcc_hasDerivAt (sgn := -1) (s := s) hrad
          ).continuousAt.continuousWithinAt).mul (hy_c.pow 5)))) hden.ne')).rpow_const
    (Or.inl (div_pos hnum hden).ne')

private lemma LStar_continuousOn : ContinuousOn LStar (Set.Icc (0.08 : ℝ) 0.097) :=
  fun s hs ↦ (continuousWithinAt_const.mul (aStar_continuousOn s hs)).sqrt

private lemma yHatStar_pt_bounds (s R₁ R₂ y₁ y₂ : ℝ) (hs : s ∈ Set.Icc (0.08 : ℝ) 0.097)
    (hR₁ : R₁ ^ 2 < 3 - 2 * s - s ^ 2) (hR₂ : 3 - 2 * s - s ^ 2 < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) (hy₂ : 0 < y₂) (hp1 : pNum1 s ≤ 0) (hq1 : 0 ≤ qDen1 s)
    (hylo : y₁ ^ 2 * (-(qDen0 s - qDen1 s / (3 * (1 - s) * R₁))) <
      -(pNum0 s - pNum1 s / (3 * (1 - s) * R₁)))
    (hyhi : -(pNum0 s - pNum1 s / (3 * (1 - s) * R₂)) <
      y₂ ^ 2 * (-(qDen0 s - qDen1 s / (3 * (1 - s) * R₂)))) :
    y₁ < yHatStar s ∧ yHatStar s < y₂ := by
  have hy := yStar_bounds_point s R₁ R₂ (by linarith [hs.1]) (by linarith [hs.2])
    hR₁ hR₂ hR₁0 hR₂0 hp1 hq1
  have hd_pos : 0 < -yStarDen s := neg_pos.mpr (yStarDen_neg_on hs)
  have h1 : y₁ ^ 2 < yStarNum s / yStarDen s := by
    rw [show yStarNum s / yStarDen s = (-yStarNum s) / (-yStarDen s) by ring, lt_div_iff₀ hd_pos]
    nlinarith [hy.2.1, hy.2.2.1]
  have h2 : yStarNum s / yStarDen s < y₂ ^ 2 := by
    rw [show yStarNum s / yStarDen s = (-yStarNum s) / (-yStarDen s) by ring, div_lt_iff₀ hd_pos]
    nlinarith [hy.1, hy.2.2.2]
  rw [yHatStar_def]; exact ⟨Real.lt_sqrt_of_sq_lt h1, (Real.sqrt_lt' hy₂).mpr h2⟩

private lemma aStar_pt_bounds (s R₁ R₂ y₁ y₂ a₁ a₂ : ℝ) (hs : s ∈ Set.Icc (0.08 : ℝ) 0.097)
    (hR₁ : R₁ ^ 2 < 3 - 2 * s - s ^ 2) (hR₂ : 3 - 2 * s - s ^ 2 < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) (hy_in : y₁ < yHatStar s ∧ yHatStar s < y₂)
    (hy₁ : 0 < y₁) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hB_pos : 0 < 10 * U2_00 * s * (1 + s) - (20 * U2_10 * (3 + s) / (3 * R₁)) * s ^ 2)
    (hC_pos : 0 < 8 * U2_00 * (3 * s - 1) + (20 * U2_10 * (3 + s) / (3 * R₂)) * (12 - 8 * s))
    (halo : a₁ ^ 5 * (2 * mu ^ 2 * rho *
        ((10 * U2_00 * s * (1 + s) - (20 * U2_10 * (3 + s) / (3 * R₂)) * s ^ 2) * y₂ ^ 3 +
         (8 * U2_00 * (3 * s - 1) + (20 * U2_10 * (3 + s) / (3 * R₁)) * (12 - 8 * s)) * y₂ ^ 5)) <
      -aEcc s * aM ^ 3)
    (hahi : -aEcc s * aM ^ 3 < a₂ ^ 5 * (2 * mu ^ 2 * rho *
        ((10 * U2_00 * s * (1 + s) - (20 * U2_10 * (3 + s) / (3 * R₁)) * s ^ 2) * y₁ ^ 3 +
         (8 * U2_00 * (3 * s - 1) + (20 * U2_10 * (3 + s) / (3 * R₂)) * (12 - 8 * s)) * y₁ ^ 5))) :
    a₁ < aStar s ∧ aStar s < a₂ := by
  have hbc := bc_bounds_interval (s := s) (s₁ := s) (s₂ := s) ⟨le_rfl, le_rfl⟩
    (by linarith [hs.1]) (by linarith [hs.2]) hR₁ hR₂ hR₁0 hR₂0
  have hs_cc := yStar_s008_0097_mem hs; have hb_pos := bEccNeg_pos_of_Icc hs_cc
  have hc_pos := cEccNeg_pos_of_Icc hs_cc; have hy_pos := hy₁.trans hy_in.1
  have hy3_lo := pow_lt_pow_left₀ hy_in.1 hy₁.le (by norm_num : 3 ≠ 0)
  have hy3_hi := pow_lt_pow_left₀ hy_in.2 hy_pos.le (by norm_num : 3 ≠ 0)
  have hy5_lo := pow_lt_pow_left₀ hy_in.1 hy₁.le (by norm_num : 5 ≠ 0)
  have hy5_hi := pow_lt_pow_left₀ hy_in.2 hy_pos.le (by norm_num : 5 ≠ 0)
  have hmu := mu_pos; have hrho := rho_pos; have haM := aM_pos
  have hden_pos :
      0 < 2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5) := by
    positivity
  have hden_hi : bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5 <
      (10 * U2_00 * s * (1 + s) - (20 * U2_10 * (3 + s) / (3 * R₂)) * s ^ 2) * y₂ ^ 3 +
      (8 * U2_00 * (3 * s - 1) + (20 * U2_10 * (3 + s) / (3 * R₁)) * (12 - 8 * s)) * y₂ ^ 5 :=
    add_lt_add ((mul_le_mul_of_nonneg_right hbc.2.2.2.2.2.1 (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left hy3_hi (by linarith [hB_pos, hbc.2.2.2.2.1, hbc.2.2.2.2.2.1])))
      ((mul_le_mul_of_nonneg_right hbc.2.2.2.2.2.2.2 (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left hy5_hi (by linarith [hC_pos, hbc.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2])))
  have hden_lo : (10 * U2_00 * s * (1 + s) - (20 * U2_10 * (3 + s) / (3 * R₁)) * s ^ 2) * y₁ ^ 3 +
      (8 * U2_00 * (3 * s - 1) + (20 * U2_10 * (3 + s) / (3 * R₂)) * (12 - 8 * s)) * y₁ ^ 5 <
      bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5 :=
    add_lt_add ((mul_lt_mul_of_pos_left hy3_lo hB_pos).trans_le
      (mul_le_mul_of_nonneg_right hbc.2.2.2.2.1 (by positivity)))
      ((mul_lt_mul_of_pos_left hy5_lo hC_pos).trans_le
      (mul_le_mul_of_nonneg_right hbc.2.2.2.2.2.2.1 (by positivity)))
  have h1 : a₁ ^ 5 < -aEcc s * aM ^ 3 /
      (2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5)) := by
    rw [lt_div_iff₀ hden_pos]
    have := mul_lt_mul_of_pos_left hden_hi (by positivity : 0 < a₁ ^ 5 * (2 * mu ^ 2 * rho))
    linarith
  have h2 : -aEcc s * aM ^ 3 /
      (2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5)) < a₂ ^ 5 := by
    rw [div_lt_iff₀ hden_pos]
    have := mul_lt_mul_of_pos_left hden_lo (by positivity : 0 < a₂ ^ 5 * (2 * mu ^ 2 * rho))
    linarith
  have hr1 : (a₁ ^ 5 : ℝ) ^ ((1 : ℝ) / 5) = a₁ := by
    rw [← Real.rpow_natCast a₁ 5, ← Real.rpow_mul ha₁.le]; norm_num
  have hr2 : (a₂ ^ 5 : ℝ) ^ ((1 : ℝ) / 5) = a₂ := by
    rw [← Real.rpow_natCast a₂ 5, ← Real.rpow_mul ha₂.le]; norm_num
  have ha_neg : 0 < -aEcc s := neg_pos.mpr
    (aEcc_neg_of_lt (s := s) (by linarith [hs.1]) (by linarith [hs.2, mResonance_bounds.1]))
  rw [aStar_def]; exact ⟨hr1 ▸ Real.rpow_lt_rpow (by positivity) h1 (by norm_num),
    hr2 ▸ Real.rpow_lt_rpow (by positivity) h2 (by norm_num)⟩

private lemma star_sMin_pt1 : (0.397230 < yHatStar 0.0965771 ∧ yHatStar 0.0965771 < 0.397232) ∧
    (aMax < aStar 0.0965771 ∧ aStar 0.0965771 < 30010) := by
  have hy := yHatStar_pt_bounds 0.0965771 1.672577 1.672580 0.397230 0.397232
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [pNum1, U2_10_def]) (by norm_num [qDen1, U2_10_def])
    (by norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def])
    (by norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def])
  exact ⟨hy, aStar_pt_bounds 0.0965771 1.672577 1.672580 0.397230 0.397232 aMax 30010
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hy (by norm_num) aMax_pos (by norm_num) (by norm_num [U2_00_def, U2_10_def])
    (by norm_num [U2_00_def, U2_10_def])
    (by norm_num [aEcc_def, aMax_def, aM_def, mu_def, rho_def, U2_00_def, U2_10_def])
    (by norm_num [aEcc_def, aMax_def, aM_def, mu_def, rho_def, U2_00_def, U2_10_def])⟩

private lemma star_sMin_pt2 : (0.397331 < yHatStar 0.0965774 ∧ yHatStar 0.0965774 < 0.397333) ∧
    (29990 < aStar 0.0965774 ∧ aStar 0.0965774 < aMax) := by
  have hy := yHatStar_pt_bounds 0.0965774 1.672577 1.672580 0.397331 0.397333
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [pNum1, U2_10_def]) (by norm_num [qDen1, U2_10_def])
    (by norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def])
    (by norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def])
  exact ⟨hy, aStar_pt_bounds 0.0965774 1.672577 1.672580 0.397331 0.397333 29990 aMax
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hy (by norm_num) (by norm_num) aMax_pos (by norm_num [U2_00_def, U2_10_def])
    (by norm_num [U2_00_def, U2_10_def])
    (by norm_num [aEcc_def, aMax_def, aM_def, mu_def, rho_def, U2_00_def, U2_10_def])
    (by norm_num [aEcc_def, aMax_def, aM_def, mu_def, rho_def, U2_00_def, U2_10_def])⟩

private lemma star_sMax_pt1 : (0.499936 < yHatStar 0.09679672 ∧ yHatStar 0.09679672 < 1 / 2) ∧
    (23890 < aStar 0.09679672 ∧ aStar 0.09679672 < 23897) := by
  have hy := yHatStar_pt_bounds 0.09679672 1.672433 1.672436 0.499936 (1 / 2)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [pNum1, U2_10_def]) (by norm_num [qDen1, U2_10_def])
    (by norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def])
    (by norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def])
  exact ⟨hy, aStar_pt_bounds 0.09679672 1.672433 1.672436 0.499936 (1 / 2) 23890 23897
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hy (by norm_num) (by norm_num) (by norm_num) (by norm_num [U2_00_def, U2_10_def])
    (by norm_num [U2_00_def, U2_10_def])
    (by norm_num [aEcc_def, aM_def, mu_def, rho_def, U2_00_def, U2_10_def])
    (by norm_num [aEcc_def, aM_def, mu_def, rho_def, U2_00_def, U2_10_def])⟩

private lemma star_sMax_pt2 : (1 / 2 < yHatStar 0.09679690 ∧ yHatStar 0.09679690 < 0.500056) ∧
    (23890 < aStar 0.09679690 ∧ aStar 0.09679690 < 23897) := by
  have hy := yHatStar_pt_bounds 0.09679690 1.672433 1.672436 (1 / 2) 0.500056
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [pNum1, U2_10_def]) (by norm_num [qDen1, U2_10_def])
    (by norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def])
    (by norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def])
  exact ⟨hy, aStar_pt_bounds 0.09679690 1.672433 1.672436 (1 / 2) 0.500056 23890 23897
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hy (by norm_num) (by norm_num) (by norm_num) (by norm_num [U2_00_def, U2_10_def])
    (by norm_num [U2_00_def, U2_10_def])
    (by norm_num [aEcc_def, aM_def, mu_def, rho_def, U2_00_def, U2_10_def])
    (by norm_num [aEcc_def, aM_def, mu_def, rho_def, U2_00_def, U2_10_def])⟩

lemma sMin_spec : sMin ∈ Set.Icc (0.0965771 : ℝ) 0.0965774 ∧ aStar sMin = aMax :=
  Classical.epsilon_spec (intermediate_value_Icc' (by norm_num)
    (aStar_continuousOn.mono (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ⟨star_sMin_pt2.2.2.le, star_sMin_pt1.2.1.le⟩)

lemma sMax_spec : sMax ∈ Set.Icc (0.09679672 : ℝ) 0.09679690 ∧ yHatStar sMax = 1 / 2 :=
  Classical.epsilon_spec (intermediate_value_Icc (by norm_num)
    (yHatStar_continuousOn.mono (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ⟨star_sMax_pt1.1.2.le, star_sMax_pt2.1.1.le⟩)

theorem sMin_bounds : 0.0965771 < sMin ∧ sMin < 0.0965774 := by
  obtain ⟨hs, ha⟩ := sMin_spec
  exact ⟨lt_of_le_of_ne hs.1 fun h ↦ by rw [← h] at ha; linarith [star_sMin_pt1.2.1],
    lt_of_le_of_ne hs.2 fun h ↦ by rw [h] at ha; linarith [star_sMin_pt2.2.2]⟩

theorem sMax_bounds : 0.09679672 < sMax ∧ sMax < 0.09679690 := by
  obtain ⟨hs, hy⟩ := sMax_spec
  exact ⟨lt_of_le_of_ne hs.1 fun h ↦ by rw [← h] at hy; linarith [star_sMax_pt1.1.2],
    lt_of_le_of_ne hs.2 fun h ↦ by rw [h] at hy; linarith [star_sMax_pt2.1.1]⟩

lemma sMin_lt_sMax : sMin < sMax := by linarith [sMin_bounds.2, sMax_bounds.1]

private lemma sIcc_min_max_sub {s : ℝ} (hs : s ∈ Set.Icc sMin sMax) :
    s ∈ Set.Icc (0.08 : ℝ) 0.097 :=
  ⟨by linarith [sMin_bounds.1, hs.1], by linarith [sMax_bounds.2, hs.2]⟩

theorem yHatStar_sMin_bounds : 0.3972 < yHatStar sMin ∧ yHatStar sMin < 0.3974 := by
  have h1 := yHatStar_strictMonoOn ⟨by norm_num, by norm_num⟩
    ⟨by linarith [sMin_bounds.1], by linarith [sMin_bounds.2]⟩ sMin_bounds.1
  have h2 := yHatStar_strictMonoOn ⟨by linarith [sMin_bounds.1], by linarith [sMin_bounds.2]⟩
    ⟨by norm_num, by norm_num⟩ sMin_bounds.2
  exact ⟨by linarith [star_sMin_pt1.1.1], by linarith [star_sMin_pt2.1.2]⟩

theorem aStar_sMax_bounds : 23890 < aStar sMax ∧ aStar sMax < 23897 := by
  have h1 := aStar_strictAntiOn ⟨by norm_num, by norm_num⟩
    ⟨by linarith [sMax_bounds.1], by linarith [sMax_bounds.2]⟩ sMax_bounds.1
  have h2 := aStar_strictAntiOn ⟨by linarith [sMax_bounds.1], by linarith [sMax_bounds.2]⟩
    ⟨by norm_num, by norm_num⟩ sMax_bounds.2
  exact ⟨by linarith [star_sMax_pt2.2.1], by linarith [star_sMax_pt1.2.2]⟩

theorem LStar_sMax_bounds : 97580 < LStar sMax ∧ LStar sMax < 97600 := by
  obtain ⟨ha1, ha2⟩ := aStar_sMax_bounds; rw [LStar_def, LOfA_def]
  exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num [mu_def]; nlinarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [mu_def]; nlinarith)⟩

theorem LStar_sMax_mem_Ioo : LStar sMax ∈ Set.Ioo LMin LMax := by
  obtain ⟨ha1, ha2⟩ := aStar_sMax_bounds
  have hmu := mu_pos; have haMin := aMin_pos; have haMax := aMax_pos
  rw [LStar_def, LOfA_def, LMin_def, LMax_def]
  exact ⟨Real.sqrt_lt_sqrt (by positivity)
      (mul_lt_mul_of_pos_left (by norm_num [aMin_def]; linarith) mu_pos),
    Real.sqrt_lt_sqrt (by positivity)
      (mul_lt_mul_of_pos_left (by norm_num [aMax_def]; linarith) mu_pos)⟩

theorem LStar_sMax_lt_LGalileo : LStar sMax < LGalileo := by
  obtain ⟨_, ha2⟩ := aStar_sMax_bounds; have hmu := mu_pos; rw [LStar_def, LOfA_def, LGalileo_def]
  exact Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left (by norm_num [aGalileo_def]; linarith) mu_pos)

lemma LStar_sMin_eq : LStar sMin = LMax := by rw [LStar_def, sMin_spec.2, LMax_eq_LOfA]

private lemma GCalNeg_yHatStar_LStar {s : ℝ} (hs : s ∈ Set.Icc (0.08 : ℝ) 0.097) :
    GCalNeg s (yHatStar s) (LStar s) = 0 ∧ HCal s (yHatStar s) (LStar s) = 0 := by
  have hs_cc := yStar_s008_0097_mem hs; have hy := yHatStar_pos_on hs; have ha := aStar_pos_on hs
  have hb := bEccNeg_pos_of_Icc hs_cc; have hc := cEccNeg_pos_of_Icc hs_cc
  have hmu := mu_pos; have hrho := rho_pos; have haM := aM_pos
  have hden_pos :
      0 < 2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5) := by
    positivity
  have ha_neg : 0 < -aEcc s := neg_pos.mpr
    (aEcc_neg_of_lt (s := s) (by linarith [hs.1]) (by linarith [hs.2, mResonance_bounds.1]))
  have ha5 : aStar s ^ 5 = -aEcc s * aM ^ 3 /
      (2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5)) := by
    rw [aStar_def, ← Real.rpow_natCast _ 5,
      ← Real.rpow_mul (div_nonneg (mul_pos ha_neg (pow_pos haM 3)).le hden_pos.le)]; norm_num
  have hG : GCalNeg s (yHatStar s) (LStar s) = 0 := by
    rw [GCalNeg_eq_delta, delta_eq_pow_five, LStar_def, aOfL_LOfA ha.le, ha5]
    have hbc_ne : bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5 ≠ 0 := by positivity
    field_simp [hbc_ne]; ring
  refine ⟨hG, ?_⟩
  have hbc : bEccNeg s + cEccNeg s * yHatStar s ^ 2 ≠ 0 := by positivity
  have hmul := HCal_eq_of_GCalNeg_zero
    (rad_pos_of_Icc_half ⟨by linarith [hs.1], by linarith [hs.2]⟩) hy hG
  have hdn := yStarDen_neg_on hs; have hn := yStarNum_neg_on hs
  have hy_sq : yHatStar s ^ 2 = yStarNum s / yStarDen s := by
    rw [yHatStar_def]; exact Real.sq_sqrt (div_nonneg_of_nonpos hn.le hdn.le)
  have hdiff : yStarDen s * (yStarNum s / yStarDen s) - yStarNum s = 0 := by
    field_simp [hdn.ne]; ring
  rw [hy_sq, hdiff] at hmul; rw [← hy_sq] at hmul; exact (mul_eq_zero.mp hmul).resolve_left hbc

private lemma critical_point_iff_sMin_sMax {s yHat L : ℝ} (hL : L ∈ Set.Icc LMin LMax)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) (hs : s ∈ Set.Icc (2 / 5 * mResonance) mResonance)
    (hG : GCalNeg s yHat L = 0) :
    HCal s yHat L = 0 ↔ s ∈ Set.Icc sMin sMax ∧ yHat = yHatStar s ∧ L = LStar s := by
  constructor
  · intro hH
    have hs_08 : ¬ s ≤ 0.08 := fun hle ↦ (HCal_neg_of_le_008 ⟨hs.1, hle⟩ hy hG).ne hH
    have hs_97 : ¬ 0.097 ≤ s := fun hge ↦ (HCal_pos_of_ge_0097 ⟨hge, hs.2⟩ hy hG).ne' hH
    have hs_in : s ∈ Set.Icc (0.08 : ℝ) 0.097 := ⟨by linarith, by linarith⟩
    have hy_pos : 0 < yHat := hatYMin_pos.trans_le hy.1
    have hmul := HCal_eq_of_GCalNeg_zero
      (rad_pos_of_Icc_half ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩) hy_pos hG
    rw [hH, mul_zero] at hmul; have hdn := yStarDen_neg_on hs_in
    have hy_sq : yHat ^ 2 = yStarNum s / yStarDen s := by rw [eq_div_iff hdn.ne]; linarith
    have hy_eq : yHat = yHatStar s := by rw [yHatStar_def, ← hy_sq, Real.sqrt_sq hy_pos.le]
    have ha_pos : 0 < aOfL L := by
      rw [aOfL_def]; exact div_pos (pow_pos (LMin_pos.trans_le hL.1) 2) mu_pos
    rw [GCalNeg_eq_delta, hy_eq, delta_eq_pow_five] at hG
    have hmu := mu_pos; have hrho := rho_pos; have haM := aM_pos
    have hys := yHatStar_pos_on hs_in
    have hb := bEccNeg_pos_of_Icc hs; have hc := cEccNeg_pos_of_Icc hs
    have hden_pos :
        0 < 2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5) := by
      positivity
    have ha5 : aOfL L ^ 5 = -aEcc s * aM ^ 3 /
        (2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5)) := by
      rw [eq_div_iff hden_pos.ne']; field_simp [aM_pos.ne'] at hG ⊢; linarith
    have ha_eq : aOfL L = aStar s := by
      rw [aStar_def, ← ha5, ← Real.rpow_natCast (aOfL L) 5, ← Real.rpow_mul ha_pos.le]; norm_num
    have hL_eq : L = LStar s := by rw [LStar_def, ← ha_eq, LOfA_aOfL (LMin_pos.trans_le hL.1).le]
    have hy_le : yHatStar s ≤ 1 / 2 := hy_eq ▸ hy.2
    have ha_le : aStar s ≤ aMax := ha_eq ▸ ((aOfL_mem_iff (LMin_pos.trans_le hL.1)).mpr hL).2
    have hs_ge : sMin ≤ s := by
      by_contra hlt; push Not at hlt
      have := aStar_strictAntiOn hs_in (sIcc_min_max_sub ⟨le_rfl, sMin_lt_sMax.le⟩) hlt
      linarith [sMin_spec.2]
    have hs_le : s ≤ sMax := by
      by_contra hlt; push Not at hlt
      have := yHatStar_strictMonoOn (sIcc_min_max_sub ⟨sMin_lt_sMax.le, le_rfl⟩) hs_in hlt
      linarith [sMax_spec.2]
    exact ⟨⟨hs_ge, hs_le⟩, hy_eq, hL_eq⟩
  · rintro ⟨hs_mm, rfl, rfl⟩; exact (GCalNeg_yHatStar_LStar (sIcc_min_max_sub hs_mm)).2

/-- Analytic characterization of the turning-point locus `(\hat y_*, a_*, L_*)`
(`lem:yaast`, Section 4.7). -/
theorem lem_yaast :
    StrictMonoOn yHatStar (Set.Icc (0.08 : ℝ) 0.097) ∧
      StrictAntiOn aStar (Set.Icc (0.08 : ℝ) 0.097) ∧
      StrictAntiOn LStar (Set.Icc (0.08 : ℝ) 0.097) ∧
      (0.0965771 < sMin ∧ sMin < 0.0965774) ∧ (0.09679672 < sMax ∧ sMax < 0.09679690) ∧
      (0.3972 < yHatStar sMin ∧ yHatStar sMin < 0.3974) ∧
      (23890 < aStar sMax ∧ aStar sMax < 23897) ∧
      (97580 < LStar sMax ∧ LStar sMax < 97600) ∧ LStar sMax ∈ Set.Ioo LMin LMax ∧
      (∀ s ∈ Set.Icc sMin sMax, yHatStar s ∈ Set.Icc hatYMin (1 / 2) ∧
        LStar s ∈ Set.Icc (LStar sMax) LMax ∧
        GCalNeg s (yHatStar s) (LStar s) = 0 ∧ HCal s (yHatStar s) (LStar s) = 0) ∧
      (∀ L ∈ Set.Icc LMin (LStar sMax), ∀ yHat ∈ Set.Ico hatYMin (1 / 2),
        HCal (sNegFun yHat L) yHat L ≠ 0) := by
  refine ⟨yHatStar_strictMonoOn, aStar_strictAntiOn, LStar_strictAntiOn,
    sMin_bounds, sMax_bounds, yHatStar_sMin_bounds, aStar_sMax_bounds, LStar_sMax_bounds,
    LStar_sMax_mem_Ioo, ?_, ?_⟩
  · intro s hs
    have hs_in := sIcc_min_max_sub hs; have hsMin_in := sIcc_min_max_sub ⟨le_rfl, sMin_lt_sMax.le⟩
    have hsMax_in := sIcc_min_max_sub ⟨sMin_lt_sMax.le, le_rfl⟩
    have hy_lo : hatYMin ≤ yHatStar s := by
      have := yHatStar_strictMonoOn.monotoneOn hsMin_in hs_in hs.1
      linarith [hatYMin_bounds.2, yHatStar_sMin_bounds.1]
    exact ⟨⟨hy_lo, (yHatStar_strictMonoOn.monotoneOn hs_in hsMax_in hs.2).trans sMax_spec.2.le⟩,
      ⟨LStar_strictAntiOn.antitoneOn hs_in hsMax_in hs.2,
        LStar_sMin_eq ▸ LStar_strictAntiOn.antitoneOn hsMin_in hs_in hs.1⟩,
      GCalNeg_yHatStar_LStar hs_in⟩
  · intro L hL yHat hy hH
    have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
    have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos.trans_le hy.1, hy.2.le⟩
    have hs_oo := sNegFun_mem_Ioo hy_ioc hL_ioc
    obtain ⟨hs_mm, hy_eq, hL_eq⟩ := (critical_point_iff_sMin_sMax
      ⟨hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩ ⟨hy.1, hy.2.le⟩
      ⟨hs_oo.1.le, hs_oo.2.le⟩ (GCalNeg_sNegFun hy_ioc hL_ioc)).mp hH
    have hL_ge : LStar sMax ≤ L := hL_eq ▸ LStar_strictAntiOn.antitoneOn (sIcc_min_max_sub hs_mm)
      (sIcc_min_max_sub ⟨sMin_lt_sMax.le, le_rfl⟩) hs_mm.2
    have hs_eq : sNegFun yHat L = sMax := LStar_strictAntiOn.injOn (sIcc_min_max_sub hs_mm)
      (sIcc_min_max_sub ⟨sMin_lt_sMax.le, le_rfl⟩) (hL_eq.symm.trans (le_antisymm hL.2 hL_ge))
    rw [hs_eq, sMax_spec.2] at hy_eq; linarith [hy.2]

end Papers.arxiv_2405_14593

end
