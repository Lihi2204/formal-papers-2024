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

public import Papers.arxiv_2405_14593.MonodromyStability

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refined Monodromy Eigenvalue Asymptotics and `k = 1, ν = 1` Resonance Counterexample

Refined `O(\delta^{(5 - \nu) / 2})` monodromy eigenvalue error estimates near `k = 0` and away
from low-order resonances (`\ref{thm:eigenvalues_monodromy_more}`), the sharp global
`O(\delta^{(3 - \nu) / 2})` bound under the original resonance exclusions
`I_{\pm,\nu}^{(0)}(\delta) \cup I_\nu^{(1)}(\delta) \cup I_\nu^{(2)}(\delta)`, and the compiling
`k = 1`, `\nu = 1` counterexample for `arXiv:2405.14593v1` (compiled `Averaged.tex`, Section 3.2
L1236–1269 and Section 5.2.4 L3587–3698).

## Main declarations

* `abs_aDelta_sub_ge_15_of_mem_12`, `hatGammaPlus_mem_12`, `hatGammaMinus_mem_12`: linear
  coercivity of `aDeltaPlus` and `aDeltaMinus` on `[0, 0.12]` and localization of the parabolic
  splitting curves `\hat{\Gamma}_\pm(\delta)`.
* `thm_eigenvalues_monodromy_more_near_zero`: refined `O(\delta^{(5 - \nu) / 2})` eigenvalue bound
  near `k = 0` (`\sigma_0 \le 0.12`) avoiding only `exclZero C \nu \delta`.
* `thm_eigenvalues_monodromy_more_sharp_global`: sharp `O(\delta^{(3 - \nu) / 2})` global bound
  under the original exclusion neighborhoods `exclZero`, `exclRes 1`, and `exclRes 2`.
* `thm_eigenvalues_monodromy_more_repaired`: full `O(\delta^{(5 - \nu) / 2})` global bound away
  from `exclZero C \nu \delta` and enlarged `c \delta^{(\nu - 1) / 2}` resonant neighborhoods of
  `\hat{\Gamma}_0^{(1,2)}`.
* `erratum_thm_eigenvalues_monodromy_more_k1`: compiling `k = 1`, `\nu = 1` counterexample for
  every `C \in (0, C_0)`, exhibiting an elliptic periodic orbit avoiding `exclZero`, `exclRes 1`,
  and `exclRes 2` whose monodromy multipliers stay `\ge 1.5 \delta` from `\mu_{\CP}^{(0)}`.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 3.2
  (`thm:eigenvalues_monodromy_more`, L1236–1269) and Section 5.2.4
  (`subsec:lasttheorem`, L3587–3698).

## Formalization notes

- For `k = 1, 2` resonances, omitting the `O(\delta^2)` trace shift in Lemma
  `\ref{lem:trace_fondamental_matrix}` yields `|\mu - \mu_{\CP}^{(0)}| = \Theta(\delta^2 / L)`.
  When `|\sigma_0 - \hat{\Gamma}_0^{(1)}| = C' \delta^{(1+\nu)/2}` outside `I_\nu^{(1)}(\delta)`
  (for example at `\nu = 1` with `s_0 = \hat{\Gamma}_0^{(1)} + 0.1128\delta`, avoiding
  `exclZero C 1 \delta`, `exclRes 1 C 1 \delta`, and `exclRes 2 C 1 \delta` for all
  `C \in (0, C_0)`), the actual error is `\Theta(\delta^{(3-\nu)/2})` (`1.5\delta` at `\nu = 1`)
  rather than `\delta^{(5-\nu)/2}` (`\delta^2` at `\nu = 1`).
-/

public section

namespace Papers.arxiv_2405_14593

open Real Filter Set

/-! ### Section 1: Linear Coercivity Near `k = 0` and Refined Near-Zero Estimate -/

private lemma abs_bCirc_sub_le_ten {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 0.12)
    (hy : y ∈ Set.Icc (0 : ℝ) 0.12) : |bCirc x - bCirc y| ≤ 10 * |x - y| := by
  have hx14 : x ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hy14 : y ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨hy.1, hy.2.trans (by norm_num)⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hpos : 0 < bCirc x - bCirc y := sub_pos.mpr
      (bCirc_strictAntiOn ⟨hx14.1, hx14.2.trans (by norm_num)⟩
        ⟨hy14.1, hy14.2.trans (by norm_num)⟩ hxy)
    rw [abs_of_pos hpos, abs_of_neg (sub_neg.mpr hxy), neg_sub]
    exact bCirc_sub_le_on_quarter hx14 hy14 hxy
  · simp
  · have hneg : bCirc x - bCirc y < 0 := sub_neg.mpr
      (bCirc_strictAntiOn ⟨hy14.1, hy14.2.trans (by norm_num)⟩
        ⟨hx14.1, hx14.2.trans (by norm_num)⟩ hyx)
    rw [abs_of_neg hneg, abs_of_pos (sub_pos.mpr hyx), neg_sub]
    exact bCirc_sub_le_on_quarter hy14 hx14 hyx

/-- Linear coercivity of `aDelta sgn · d` on `[0, 0.12]` for `d ∈ [0, 0.01]` and `|sgn| = 1`. -/
lemma abs_aDelta_sub_ge_15_of_mem_12 {sgn σ τ d : ℝ} (hsgn : |sgn| = 1)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 0.12) (hτ : τ ∈ Set.Icc (0 : ℝ) 0.12)
    (hd : d ∈ Set.Icc (0 : ℝ) 0.01) :
    15 * |σ - τ| ≤ |aDelta sgn σ d - aDelta sgn τ d| := by
  have hdiff : aDelta sgn σ d - aDelta sgn τ d =
      (aCirc σ - aCirc τ) * (1 + (U2_00 / 2) * d) +
        sgn * (5 * U2_10 / 3) * d * (bCirc σ - bCirc τ) := by
    rw [aDelta_def, aDelta_def]; ring
  have ha_id : aCirc σ - aCirc τ = -(16 + 20 * (σ + τ)) * (σ - τ) := by
    rw [aCirc_def, aCirc_def]; ring
  have huf : 1 ≤ 1 + (U2_00 / 2) * d := by rw [U2_00_def]; nlinarith only [hd.1]
  have h16 : 16 * |σ - τ| ≤ |(aCirc σ - aCirc τ) * (1 + (U2_00 / 2) * d)| := by
    rw [ha_id, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by linarith only [hσ.1, hτ.1] : 0 < 16 + 20 * (σ + τ)),
      abs_of_pos (by linarith only [huf] : 0 < 1 + (U2_00 / 2) * d)]
    have hslope : 16 ≤ (16 + 20 * (σ + τ)) * (1 + (U2_00 / 2) * d) := by
      nlinarith only [hσ.1, hτ.1, huf]
    nlinarith only [hslope, abs_nonneg (σ - τ)]
  have hrem : |sgn * (5 * U2_10 / 3) * d * (bCirc σ - bCirc τ)| ≤ |σ - τ| := by
    have hb := abs_bCirc_sub_le_ten hσ hτ
    have hU : (5 * U2_10 / 3) * d * 10 ≤ 1 := by
      rw [U2_10_def]; nlinarith only [hd.1, hd.2]
    rw [show sgn * (5 * U2_10 / 3) * d * (bCirc σ - bCirc τ) =
        sgn * ((5 * U2_10 / 3) * d * (bCirc σ - bCirc τ)) by ring,
      abs_mul, hsgn, one_mul, abs_mul, abs_mul,
      abs_of_pos (by rw [U2_10_def]; positivity), abs_of_nonneg hd.1]
    calc (5 * U2_10 / 3) * d * |bCirc σ - bCirc τ|
        ≤ (5 * U2_10 / 3) * d * (10 * |σ - τ|) :=
          mul_le_mul_of_nonneg_left hb (by positivity [U2_10_pos, hd.1])
      _ = ((5 * U2_10 / 3) * d * 10) * |σ - τ| := by ring
      _ ≤ 1 * |σ - τ| := mul_le_mul_of_nonneg_right hU (abs_nonneg _)
      _ = |σ - τ| := one_mul _
  have htri := abs_sub_abs_le_abs_sub ((aCirc σ - aCirc τ) * (1 + (U2_00 / 2) * d))
    (-(sgn * (5 * U2_10 / 3) * d * (bCirc σ - bCirc τ)))
  rw [abs_neg, sub_neg_eq_add, ← hdiff] at htri
  linarith only [htri, h16, hrem]

/-- For `d ∈ [0, 0.01]`, the upper parabolic splitting curve `\hat{\Gamma}_+(d)` lies in
`[0, 0.12]`. -/
lemma hatGammaPlus_mem_12 {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 0.01) :
    hatGammaPlus d ∈ Set.Icc (0 : ℝ) 0.12 := by
  have hd_max : d ∈ Set.Icc 0 deltaMax :=
    ⟨hd.1, hd.2.trans (deltaMax_bounds.1.le.trans' (by norm_num))⟩
  have hm := tildeSigmaPlus_mem_Icc hd_max
  refine ⟨(hm.1.trans' (by linarith only [mResonance_pos])), ?_⟩
  by_contra hgt
  push Not at hgt
  have hap_neg : aDeltaPlus 0.12 d < 0 := by
    have ha : aCirc 0.12 = -1.208 := by rw [aCirc_def]; norm_num
    have hb := bCirc_abs_le (σ := 0.12) (by norm_num)
    have huf : 1 ≤ 1 + (U2_00 / 2) * d := by rw [U2_00_def]; nlinarith only [hd.1]
    have hrem : (5 * U2_10 / 3) * d * bCirc 0.12 ≤ 0.09 := by
      rw [U2_10_def]; nlinarith only [abs_le.mp hb, hd.1, hd.2]
    rw [aDeltaPlus_def, ha]; nlinarith only [huf, hrem]
  have hanti := (aDeltaPlus_strictAntiOn hd.1).antitoneOn
    (⟨by norm_num, by norm_num⟩ : (0.12 : ℝ) ∈ Set.Icc 0 (1 / 2))
    ⟨by linarith only [hm.1, mResonance_pos], hm.2.trans (by norm_num)⟩ hgt.le
  have hz : aDeltaPlus (tildeSigmaPlus d) d = 0 := (tildeSigmaPlus_spec hd_max).2
  linarith only [hanti, hap_neg, hz]

/-- For `d ∈ [0, \delta_{\max}]`, the lower parabolic splitting curve `\hat{\Gamma}_-(d)` lies in
`[0, 0.12]`. -/
lemma hatGammaMinus_mem_12 {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    hatGammaMinus d ∈ Set.Icc (0 : ℝ) 0.12 := by
  have hm := tildeSigmaMinus_mem_Icc hd
  rw [hatGammaMinus_def]
  exact ⟨hm.1, hm.2.trans (by linarith only [mResonance_bounds.2])⟩

private lemma rpow_two_sub_le {d a B : ℝ} (hd : 0 < d) (ha : 0 < a) (hB : 0 < B)
    (hle : d ≤ (min 1 B) ^ (1 / a)) : d ^ a ≤ B := by
  have hm_pos : 0 < min 1 B := lt_min zero_lt_one hB
  have h1 := Real.rpow_le_rpow hd.le hle ha.le
  rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel ha.ne', Real.rpow_one] at h1
  exact h1.trans (min_le_right _ _)

/-- Refined `O(\delta^{(5 - \nu) / 2})` monodromy eigenvalue estimate near `k = 0`
(`\sigma_0 \le 0.12`) avoiding only the parabolic exclusion neighborhood `exclZero C \nu \delta`
for any `C \in (0, C_0)` and `\nu \in [1, 2]`. -/
theorem thm_eigenvalues_monodromy_more_near_zero {C ν : ℝ}
    (hC : C ∈ Set.Ioo (0 : ℝ) C0True) (hν : ν ∈ Set.Icc (1 : ℝ) 2) :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∃ Cstar > 0, ∀ L ∈ Set.Ioc 0 LMax,
      ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
      d ≤ d0 → σ0 ≤ 0.12 → ¬ exclZero C ν d σ0 →
      ∃ μ : ℂ, ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤ Cstar * d ^ ((5 - ν) / 2) := by
  by_cases hν2 : ν = 2
  · subst hν2
    obtain ⟨d0, hd0, C0_nz, hC0_pos, hnz⟩ := monodromy_near_zero_regime
    refine ⟨d0, hd0, C0_nz, hC0_pos, fun L hL Γ0 hΓ0 hE ↦ ?_⟩
    intro d s0 σ0 hd_le hσ0 _
    obtain ⟨μ, hr4, hrN, hbd, _⟩ := hnz L hL Γ0 hΓ0 hE hd_le hσ0
    rw [show ((5 : ℝ) - 2) / 2 = 3 / 2 by norm_num]
    exact ⟨μ, hr4, hrN, hbd⟩
  · have hν_lt : ν < 2 := lt_of_le_of_ne hν.2 hν2
    obtain ⟨d_nz, hd_nz_mem, C0_nz, hC0_pos, hnz⟩ := monodromy_near_zero_regime
    obtain ⟨Cq, hCq_pos, hQuad⟩ := hatGamma_quadratic_error
    let c_lam : ℝ := (15 / 8 : ℝ) * Real.sqrt (C * C0True)
    have hc_lam_pos : 0 < c_lam := by positivity [hC.1, C0True_bounds.1]
    let cx : ℝ := 2.3 * c_lam
    have hcx_pos : 0 < cx := by positivity
    let r1 : ℝ := min 1 (C / (2 * Cq))
    have hr1_pos : 0 < r1 := lt_min zero_lt_one (by positivity [hC.1, hCq_pos])
    let r2 : ℝ := min 1 cx
    have hr2_pos : 0 < r2 := lt_min zero_lt_one hcx_pos
    have h2ν_pos : 0 < 2 - ν := sub_pos.mpr hν_lt
    have h2ν_half : 0 < (2 - ν) / 2 := half_pos h2ν_pos
    let d0 : ℝ := min d_nz (min 0.01 (min (C0True / (2 * Cq))
      (min (r1 ^ (1 / (2 - ν))) (r2 ^ (1 / ((2 - ν) / 2))))))
    have hd0_pos : 0 < d0 := by
      dsimp [d0]; positivity [hd_nz_mem.1, C0True_bounds.1, hCq_pos, hr1_pos, hr2_pos]
    have hd0_max : d0 ≤ deltaMax := (min_le_left _ _).trans hd_nz_mem.2
    let Cstar : ℝ := C0_nz * (1 / cx + 1)
    refine ⟨d0, ⟨hd0_pos, hd0_max⟩, Cstar, by positivity [hC0_pos, hcx_pos],
      fun L hL Γ0 hΓ0 hE ↦ ?_⟩
    intro d s0 σ0 hd_le hσ0 hexcl
    obtain ⟨hd_set, hs0, hEhat, hσ0_nn, _, _, _⟩ := monodromy_setup hL hΓ0 hE
    have hd_pos : 0 < d := hd_set.1
    have hd_max : d ≤ deltaMax := hd_set.2
    have hd_01 : d ≤ 0.01 := hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hd_le1 : d ≤ 1 := hd_01.trans (by norm_num)
    have hd_cq : 2 * Cq * d ≤ C0True := by
      have h1 : d ≤ C0True / (2 * Cq) :=
        hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [le_div_iff₀ (by positivity [hCq_pos])] at h1; linarith only [h1]
    have hCq_rpow : Cq * d ^ (2 - ν) ≤ C / 2 := by
      have h1 : d ≤ r1 ^ (1 / (2 - ν)) :=
        hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 := rpow_two_sub_le hd_pos h2ν_pos (by positivity [hC.1, hCq_pos]) h1
      rw [le_div_iff₀ (by positivity [hCq_pos])] at h2; nlinarith only [h2]
    have hCq_d2 : Cq * d ^ 2 ≤ (C / 2) * d ^ ν := by
      have hd_eq2 : d ^ 2 = d ^ (2 - ν) * d ^ ν := by
        rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd_pos]; congr 1; ring
      rw [hd_eq2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCq_rpow (Real.rpow_nonneg hd_pos.le _)
    have hexcl' : C * d ^ ν < |σ0 - (mResonance / 2 + C0True * d)| ∧
        C * d ^ ν < |σ0 - (mResonance / 2 - C0True * d)| := by
      rw [exclZero_def, not_or] at hexcl
      exact ⟨not_le.mp hexcl.1, not_le.mp hexcl.2⟩
    have hQuad_d := hQuad d ⟨hd_pos.le, hd_max⟩
    have hgp_dist : (C / 2) * d ^ ν ≤ |σ0 - hatGammaPlus d| := by
      have htri := abs_sub_abs_le_abs_sub (σ0 - (mResonance / 2 + C0True * d))
        (hatGammaPlus d - mResonance / 2 - C0True * d)
      rw [show (σ0 - (mResonance / 2 + C0True * d)) -
          (hatGammaPlus d - mResonance / 2 - C0True * d) = σ0 - hatGammaPlus d by ring] at htri
      linarith only [htri, hexcl'.1, hQuad_d.1, hCq_d2]
    have hgm_dist : (C / 2) * d ^ ν ≤ |σ0 - hatGammaMinus d| := by
      have htri := abs_sub_abs_le_abs_sub (σ0 - (mResonance / 2 - C0True * d))
        (hatGammaMinus d - mResonance / 2 + C0True * d)
      rw [show (σ0 - (mResonance / 2 - C0True * d)) -
          (hatGammaMinus d - mResonance / 2 + C0True * d) = σ0 - hatGammaMinus d by ring] at htri
      linarith only [htri, hexcl'.2, hQuad_d.2, hCq_d2]
    have hgap_pm : C0True * d ≤ |σ0 - hatGammaPlus d| + |σ0 - hatGammaMinus d| := by
      have h1 : C0True * d ≤ |hatGammaPlus d - hatGammaMinus d| := by
        have hsum2 : |(hatGammaPlus d - mResonance / 2 - C0True * d) -
            (hatGammaMinus d - mResonance / 2 + C0True * d)| ≤ 2 * Cq * d ^ 2 :=
          (abs_sub _ _).trans (by linarith only [hQuad_d.1, hQuad_d.2])
        have htri2 := abs_sub_abs_le_abs_sub (2 * C0True * d)
          (-((hatGammaPlus d - mResonance / 2 - C0True * d) -
            (hatGammaMinus d - mResonance / 2 + C0True * d)))
        have hid2 : 2 * C0True * d - -((hatGammaPlus d - mResonance / 2 - C0True * d) -
            (hatGammaMinus d - mResonance / 2 + C0True * d)) =
            hatGammaPlus d - hatGammaMinus d := by ring
        rw [hid2, abs_neg, abs_of_pos (by positivity [C0True_bounds.1, hd_pos])] at htri2
        have hCq2 : 2 * Cq * d ^ 2 ≤ C0True * d := by nlinarith only [hd_cq, hd_pos]
        linarith only [htri2, hsum2, hCq2]
      have htri : |hatGammaPlus d - hatGammaMinus d| ≤
          |σ0 - hatGammaPlus d| + |σ0 - hatGammaMinus d| := by
        rw [show hatGammaPlus d - hatGammaMinus d =
            (σ0 - hatGammaMinus d) - (σ0 - hatGammaPlus d) by ring, abs_sub_comm]
        exact (abs_sub _ _).trans (by rw [add_comm])
      exact h1.trans htri
    have hprod_dist : (C * C0True / 4) * d ^ (1 + ν) ≤
        |σ0 - hatGammaPlus d| * |σ0 - hatGammaMinus d| := by
      have hd_pow : d ^ (1 + ν) = d * d ^ ν := by
        rw [Real.rpow_add hd_pos, Real.rpow_one]
      rw [hd_pow]
      rcases le_total (C0True / 2 * d) |σ0 - hatGammaPlus d| with hp | hp
      · exact (mul_le_mul hp hgm_dist (by positivity [hC.1, Real.rpow_pos_of_pos hd_pos ν])
          (abs_nonneg _)).trans_eq' (by ring)
      · have hm : C0True / 2 * d ≤ |σ0 - hatGammaMinus d| := by linarith only [hgap_pm, hp]
        exact (mul_le_mul hgp_dist hm (by positivity [C0True_bounds.1, hd_pos])
          (abs_nonneg _)).trans_eq' (by ring)
    have hσ0_12 : σ0 ∈ Set.Icc (0 : ℝ) 0.12 := ⟨hσ0_nn.1, hσ0⟩
    have hgp_12 := hatGammaPlus_mem_12 ⟨hd_pos.le, hd_01⟩
    have hgm_12 := hatGammaMinus_mem_12 ⟨hd_pos.le, hd_max⟩
    have hap_ge : 15 * |σ0 - hatGammaPlus d| ≤ |aDeltaPlus σ0 d| := by
      have h1 := abs_aDelta_sub_ge_15_of_mem_12 (sgn := 1) (by norm_num)
        hσ0_12 hgp_12 ⟨hd_pos.le, hd_01⟩
      simp only [aDelta_one, hatGammaPlus_def] at h1
      rw [(tildeSigmaPlus_spec ⟨hd_pos.le, hd_max⟩).2, sub_zero] at h1
      exact h1
    have ham_ge : 15 * |σ0 - hatGammaMinus d| ≤ |aDeltaMinus σ0 d| := by
      have h1 := abs_aDelta_sub_ge_15_of_mem_12 (sgn := -1) (by norm_num)
        hσ0_12 hgm_12 ⟨hd_pos.le, hd_01⟩
      simp only [aDelta_neg_one, hatGammaMinus_def] at h1
      rw [(tildeSigmaMinus_spec ⟨hd_pos.le, hd_max⟩).2, sub_zero] at h1
      exact h1
    have hm_ge : c_lam ^ 2 * d ^ (1 + ν) ≤ |hatMcal σ0 d| := by
      have hprod_ad : 225 * (|σ0 - hatGammaPlus d| * |σ0 - hatGammaMinus d|) ≤
          |aDeltaPlus σ0 d| * |aDeltaMinus σ0 d| := by
        have h1 := mul_le_mul hap_ge ham_ge (by positivity) (by positivity)
        linarith only [h1]
      rw [hatMcal_def, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      have hc2 : c_lam ^ 2 = (225 / 64 : ℝ) * (C * C0True) := by
        dsimp [c_lam]; rw [mul_pow, Real.sq_sqrt (by positivity [hC.1, C0True_bounds.1])]; ring
      rw [hc2]
      nlinarith only [hprod_ad, hprod_dist]
    have hlam_ge : c_lam * d ^ ((1 + ν) / 2) ≤ ‖hatLambdaAV σ0 d‖ := by
      rw [norm_hatLambdaAV_eq]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, ← Real.rpow_natCast (d ^ ((1 + ν) / 2)) 2, ← Real.rpow_mul hd_pos.le]
      rw [show ((1 + ν) / 2) * ((2 : ℕ) : ℝ) = 1 + ν by ring]
      exact hm_ge
    have hT_lo : 2.3 ≤ hatPeriodOfEnergy d (hatHCPCirc s0 0 d) := by
      have hTb := hatPeriodOfEnergy_bounds ⟨hd_pos.le, hd_max⟩ hEhat
      have h23 : (2.3 : ℝ) ≤ 2 * Real.pi / 2.7 :=
        (le_div_iff₀ (by norm_num)).mpr (by linarith only [Real.pi_gt_d4])
      exact h23.trans hTb.1
    set x := hatPeriodOfEnergy d (hatHCPCirc s0 0 d) * ‖hatLambdaAV σ0 d‖
    have hx_ge : cx * d ^ ((1 + ν) / 2) ≤ x := by
      dsimp [x, cx]
      have h1 := mul_le_mul hT_lo hlam_ge
        (mul_nonneg hc_lam_pos.le (Real.rpow_nonneg hd_pos.le _)) (by linarith only [hT_lo])
      linarith only [h1]
    have hd_half_cx : d ^ ((2 - ν) / 2) ≤ cx :=
      rpow_two_sub_le hd_pos h2ν_half hcx_pos
        (hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))
    have hxd32 : d ^ ((3 : ℝ) / 2) ≤ x := by
      have hd32_eq : d ^ ((3 : ℝ) / 2) = d ^ ((2 - ν) / 2) * d ^ ((1 + ν) / 2) := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      rw [hd32_eq]
      exact (mul_le_mul_of_nonneg_right hd_half_cx (Real.rpow_nonneg hd_pos.le _)).trans hx_ge
    obtain ⟨μ, hr4, hrN, _, hbd_x⟩ := hnz L hL Γ0 hΓ0 hE (hd_le.trans (min_le_left _ _)) hσ0
    have hμ_x := hbd_x hxd32
    have hdiv_le : d ^ 3 / x ≤ (1 / cx) * d ^ ((5 - ν) / 2) := by
      have hd5_eq : d ^ 3 / (cx * d ^ ((1 + ν) / 2)) = (1 / cx) * d ^ ((5 - ν) / 2) := by
        have hd3 : d ^ 3 = d ^ ((5 - ν) / 2) * d ^ ((1 + ν) / 2) := by
          rw [← Real.rpow_natCast d 3, ← Real.rpow_add hd_pos]; congr 1; ring
        rw [hd3]
        field_simp [hcx_pos.ne', (Real.rpow_pos_of_pos hd_pos ((1 + ν) / 2)).ne']
      have hcx_p : 0 < cx * d ^ ((1 + ν) / 2) :=
        mul_pos hcx_pos (Real.rpow_pos_of_pos hd_pos _)
      exact (div_le_div_of_nonneg_left (by positivity [hd_pos]) hcx_p hx_ge).trans_eq hd5_eq
    have hd2_le : d ^ 2 ≤ d ^ ((5 - ν) / 2) := by
      rw [← Real.rpow_natCast d 2, show ((2 : ℕ) : ℝ) = (5 - ν) / 2 + (ν - 1) / 2 by ring,
        Real.rpow_add_of_nonneg hd_pos.le (by linarith only [hν.2]) (by linarith only [hν.1])]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hd_pos.le _)
        (Real.rpow_le_one hd_pos.le hd_le1 (by linarith only [hν.1]))
    refine ⟨μ, hr4, hrN, hμ_x.trans ?_⟩
    dsimp [Cstar]
    nlinarith only [hC0_pos, hdiv_le, hd2_le]

/-! ### Section 2: Sharp Global `(3 - \nu) / 2` Bound and Repaired Global `(5 - \nu) / 2` Bound -/

/-- Under the literal exclusions `exclZero C \nu \delta` and `exclRes 1, 2 C \nu \delta` of
Theorem `\ref{thm:eigenvalues_monodromy_more}` (with `C_0 = C0True`), the monodromy eigenvalue
approximation holds globally with sharp rate `O(\delta^{(3 - \nu) / 2})`. -/
theorem thm_eigenvalues_monodromy_more_sharp_global {C ν : ℝ}
    (hC : C ∈ Set.Ioo (0 : ℝ) C0True) (hν : ν ∈ Set.Icc (1 : ℝ) 2) :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∃ Cstar > 0, ∀ L ∈ Set.Ioc 0 LMax,
      ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
      d ≤ d0 → ¬ exclZero C ν d σ0 → ¬ exclRes 1 C ν d σ0 → ¬ exclRes 2 C ν d σ0 →
      ∃ μ : ℂ, ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤ Cstar * d ^ ((3 - ν) / 2) := by
  obtain ⟨d_nz, hd_nz_mem, C_nz, hC_nz_pos, hnz⟩ := thm_eigenvalues_monodromy_more_near_zero hC hν
  obtain ⟨M_glob, hM_glob_pos, hGlob⟩ := monodromyNormal_trace_global_bound
  obtain ⟨Cx2, hCx2_pos, hPhase⟩ := hatPhase_sub_phi0Circ_le
  obtain ⟨MT_exp, hMT_exp_pos, hExp⟩ := exp_hatT0_sub_exp_hatPeriodOfEnergy_le
  obtain ⟨C_ell, hC_ell_pos, hEll⟩ := deltaMu_elliptic_of_distPiNat_ge hM_glob_pos.le
  let d0 : ℝ := min d_nz (min 1 (min (0.08 / (6 * C + 1)) ((min 1 (C / Cx2)) ^ 2)))
  have hd0_pos : 0 < d0 := by positivity [hd_nz_mem.1, hC.1, hCx2_pos]
  have hd0_max : d0 ≤ deltaMax := (min_le_left _ _).trans hd_nz_mem.2
  let Cstar : ℝ := max C_nz ((M_glob + C_ell / (5 * C)) / 2 + MT_exp + 1)
  refine ⟨d0, ⟨hd0_pos, hd0_max⟩, Cstar, lt_of_lt_of_le hC_nz_pos (le_max_left _ _),
    fun L hL Γ0 hΓ0 hE ↦ ?_⟩
  intro d s0 σ0 hd_le hnz0 hr1 hr2
  have hd_pos : 0 < d := delta_pos hL.1
  have hd_max : d ≤ deltaMax := hd_le.trans hd0_max
  have hd_le1 : d ≤ 1 := hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  rcases le_or_gt σ0 0.12 with hle12 | hgt12
  · obtain ⟨μ, hr4, hrN, hbd⟩ :=
      hnz L hL Γ0 hΓ0 hE (hd_le.trans (min_le_left _ _)) hle12 hnz0
    have hd53 : d ^ ((5 - ν) / 2) ≤ d ^ ((3 - ν) / 2) := by
      rw [show (5 - ν) / 2 = (3 - ν) / 2 + 1 by ring,
        Real.rpow_add_of_nonneg hd_pos.le (by linarith only [hν.2]) zero_le_one, Real.rpow_one]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hd_pos.le _) hd_le1
    exact ⟨μ, hr4, hrN, hbd.trans ((mul_le_mul_of_nonneg_left hd53 hC_nz_pos.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_pos.le _)))⟩
  · obtain ⟨hd_set, hs0, hEhat, hσ0, hT_pos, _, _⟩ := monodromy_setup hL hΓ0 hE
    have hσ0_11 : σ0 ∈ Set.Icc (0.11 : ℝ) 0.495 := ⟨by linarith only [hgt12], hσ0.2⟩
    have hm_neg := (hatMcal_neg_of_mem_11_495 hσ0_11 ⟨hd_pos.le, hd_max⟩).2.2
    obtain ⟨μ, hr4, hrN, hμ_gen⟩ := monodromy_eig_sub_muCP0_le hL hΓ0 hE hExp
    set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
    set x := hatT * ‖hatLambdaAV σ0 d‖
    have hτ0_eq : (hatPsi0 σ0 d hatT).trace = 2 * Real.cos x :=
      ((hatPsi0_trace_eigBranch hT_pos.le).2 hm_neg).1
    have htr_bd := hGlob L hL Γ0 hΓ0 hE; dsimp only at htr_bd
    rw [hτ0_eq] at htr_bd
    have hx_nn : 0 ≤ x := mul_nonneg hT_pos.le (norm_nonneg _)
    have h_ell := (hEll d ⟨hd_pos.le, hd_max⟩ x hx_nn (monodromyNormal L Γ0).trace htr_bd).2
    have ha1 : C * d ^ ((1 + ν) / 2) < |σ0 - hatGamma0_1| := by
      rw [exclRes_def] at hr1; simp only [↓reduceIte] at hr1; exact not_le.mp hr1
    have ha2 : C * d ^ ((1 + ν) / 2) < |σ0 - hatGamma0_2| := by
      rw [exclRes_def] at hr2; simp only [Nat.reduceEqDiff, ↓reduceIte] at hr2
      exact not_le.mp hr2
    have h6C_08 : 6 * C * d ^ ((1 + ν) / 2) ≤ 0.08 := by
      have hd_rpow1 : d ^ ((1 + ν) / 2) ≤ d := by
        rw [show (1 + ν) / 2 = 1 + (ν - 1) / 2 by ring,
          Real.rpow_add_of_nonneg hd_pos.le zero_le_one (by linarith only [hν.1]), Real.rpow_one]
        exact mul_le_of_le_one_right hd_pos.le
          (Real.rpow_le_one hd_pos.le hd_le1 (by linarith only [hν.1]))
      have hd_08 : d ≤ 0.08 / (6 * C + 1) :=
        hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [le_div_iff₀ (by linarith only [hC.1])] at hd_08
      nlinarith only [hd_08, hd_rpow1, hd_pos, hC.1]
    have hCx2_bd : Cx2 * d ^ 2 ≤ C * d ^ ((1 + ν) / 2) := by
      have hd_cx : d ≤ (min 1 (C / Cx2)) ^ 2 :=
        hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hd12 : d ^ ((1 : ℝ) / 2) ≤ C / Cx2 := by
        have hsq := Real.sqrt_le_sqrt hd_cx
        rw [Real.sqrt_sq (by positivity [hC.1, hCx2_pos]), Real.sqrt_eq_rpow] at hsq
        exact hsq.trans (min_le_right _ _)
      have hCx12 : Cx2 * d ^ ((1 : ℝ) / 2) ≤ C := by
        rw [le_div_iff₀ hCx2_pos] at hd12; linarith only [hd12]
      have hd2_eq : d ^ 2 = d ^ ((1 : ℝ) / 2) * (d ^ ((2 - ν) / 2) * d ^ ((1 + ν) / 2)) := by
        rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
        congr 1; ring
      have h2ν_le1 : d ^ ((2 - ν) / 2) ≤ 1 :=
        Real.rpow_le_one hd_pos.le hd_le1 (by linarith only [hν.2])
      calc Cx2 * d ^ 2
          = (Cx2 * d ^ ((1 : ℝ) / 2)) * d ^ ((2 - ν) / 2) * d ^ ((1 + ν) / 2) := by
            rw [hd2_eq]; ring
        _ ≤ C * 1 * d ^ ((1 + ν) / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hCx12 h2ν_le1 (Real.rpow_nonneg hd_pos.le _) hC.1.le)
              (Real.rpow_nonneg hd_pos.le _)
        _ = C * d ^ ((1 + ν) / 2) := by ring
    have hL_ge : 5 * C * d ^ ((1 + ν) / 2) ≤ distPiNat x := by
      have hp := hPhase s0 hs0 d ⟨hd_pos.le, hd_max⟩ hEhat hσ0_11
      have hphi_nn : 0 ≤ phi0Circ σ0 := by
        rw [phi0Circ_def, aCirc_def]; have := Real.pi_pos
        exact div_nonneg (mul_nonneg (by positivity) (by nlinarith only [hσ0_11.1, hσ0_11.2]))
          (by linarith only [hσ0_11.1])
      have hdL := abs_distPiNat_sub_le hx_nn hphi_nn
      have hphi_ge := distPiNat_phi0Circ_ge hσ0_11
      have hmin := (le_min h6C_08 (le_min (by linarith only [ha1]) (by linarith only [ha2]))).trans
        hphi_ge
      linarith only [hmin, (abs_le.mp hdL).1, hp, hCx2_bd]
    have hr_pos : 0 < 5 * C * d ^ ((1 + ν) / 2) :=
      mul_pos (by positivity [hC.1]) (Real.rpow_pos_of_pos hd_pos _)
    have hdm := h_ell (5 * C * d ^ ((1 + ν) / 2)) hr_pos hL_ge
    have hdiv_eq : C_ell * d ^ 2 / (5 * C * d ^ ((1 + ν) / 2)) =
        (C_ell / (5 * C)) * d ^ ((3 - ν) / 2) := by
      have hd2 : d ^ 2 = d ^ ((3 - ν) / 2) * d ^ ((1 + ν) / 2) := by
        rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd_pos]; congr 1; ring
      rw [hd2]; field_simp [hC.1.ne', (Real.rpow_pos_of_pos hd_pos ((1 + ν) / 2)).ne']
    rw [hdiv_eq] at hdm
    have hd2_le : d ^ 2 ≤ d ^ ((3 - ν) / 2) := by
      rw [← Real.rpow_natCast d 2, show ((2 : ℕ) : ℝ) = (3 - ν) / 2 + (1 + ν) / 2 by ring,
        Real.rpow_add_of_nonneg hd_pos.le (by linarith only [hν.2]) (by linarith only [hν.1])]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hd_pos.le _)
        (Real.rpow_le_one hd_pos.le hd_le1 (by linarith only [hν.1]))
    have hμ_d : ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤
        (|(monodromyNormal L Γ0).trace - 2 * Real.cos x| +
          deltaMu (monodromyNormal L Γ0).trace (2 * Real.cos x)) / 2 + MT_exp * d ^ 2 := by
      rw [← hτ0_eq]; exact hμ_gen
    have hr3_nn : 0 ≤ d ^ ((3 - ν) / 2) := Real.rpow_nonneg hd_pos.le _
    have hτ_le : |(monodromyNormal L Γ0).trace - 2 * Real.cos x| ≤
        M_glob * d ^ ((3 - ν) / 2) :=
      htr_bd.trans (mul_le_mul_of_nonneg_left hd2_le hM_glob_pos.le)
    have hMT_le : MT_exp * d ^ 2 ≤ MT_exp * d ^ ((3 - ν) / 2) :=
      mul_le_mul_of_nonneg_left hd2_le hMT_exp_pos.le
    refine ⟨μ, hr4, hrN, (hμ_d.trans ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr3_nn)⟩
    linarith only [hτ_le, hdm, hMT_le, hr3_nn]

/-- Repaired global Theorem `\ref{thm:eigenvalues_monodromy_more}`: for `C ∈ (0, C_0)`, `c > 0`,
and `\nu ∈ [1, 2]`, the full `O(\delta^{(5 - \nu) / 2})` monodromy eigenvalue approximation holds
for all `\sigma_0 \le 0.12` avoiding `exclZero C \nu \delta`, and globally away from enlarged
`c \delta^{(\nu - 1) / 2}` neighborhoods of the `k = 1, 2` resonances `\hat{\Gamma}_0^{(1,2)}`. -/
theorem thm_eigenvalues_monodromy_more_repaired {C c ν : ℝ}
    (hC : C ∈ Set.Ioo (0 : ℝ) C0True) (hc : 0 < c) (hν : ν ∈ Set.Icc (1 : ℝ) 2) :
    ∃ d0 ∈ Set.Ioc 0 deltaMax, ∃ Cstar > 0, ∀ L ∈ Set.Ioc 0 LMax,
      ∀ Γ0 ∈ Set.Icc 0 (0.49 * L),
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
      let d := delta L; let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
      d ≤ d0 → ¬ exclZero C ν d σ0 →
      (σ0 ≤ 0.12 ∨ (c * d ^ ((ν - 1) / 2) ≤ |s0 - hatGamma0_1| ∧
        c * d ^ ((ν - 1) / 2) ≤ |s0 - hatGamma0_2|)) →
      ∃ μ : ℂ, ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ((monodromyNormal L Γ0).map Complex.ofReal).charpoly.IsRoot μ ∧
        ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤ Cstar * d ^ ((5 - ν) / 2) := by
  obtain ⟨d_nz, hd_nz_mem, C_nz, hC_nz_pos, hnz⟩ := thm_eigenvalues_monodromy_more_near_zero hC hν
  obtain ⟨M_glob, hM_glob_pos, hGlob⟩ := monodromyNormal_trace_global_bound
  obtain ⟨Cx2, hCx2_pos, hPhase⟩ := hatPhase_sub_phi0Circ_le
  obtain ⟨MT_exp, hMT_exp_pos, hExp⟩ := exp_hatT0_sub_exp_hatPeriodOfEnergy_le
  obtain ⟨C_ell, hC_ell_pos, hEll⟩ := deltaMu_elliptic_of_distPiNat_ge hM_glob_pos.le
  let c' : ℝ := min 0.04 c
  have hc'_pos : 0 < c' := lt_min (by norm_num) hc
  let d0 : ℝ := min d_nz (min 1 (min (c ^ 2 / 4) (c' / (Cx2 + 1))))
  have hd0_pos : 0 < d0 := by positivity [hd_nz_mem.1, hc, hc'_pos, hCx2_pos]
  have hd0_max : d0 ≤ deltaMax := (min_le_left _ _).trans hd_nz_mem.2
  let Cstar : ℝ := max C_nz ((M_glob + C_ell / c') / 2 + MT_exp + 1)
  refine ⟨d0, ⟨hd0_pos, hd0_max⟩, Cstar, lt_of_lt_of_le hC_nz_pos (le_max_left _ _),
    fun L hL Γ0 hΓ0 hE ↦ ?_⟩
  intro d s0 σ0 hd_le hnz0 hcond
  have hd_pos : 0 < d := delta_pos hL.1
  have hd_max : d ≤ deltaMax := hd_le.trans hd0_max
  have hd_le1 : d ≤ 1 := hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  rcases le_or_gt σ0 0.12 with hle12 | hgt12
  · obtain ⟨μ, hr4, hrN, hbd⟩ :=
      hnz L hL Γ0 hΓ0 hE (hd_le.trans (min_le_left _ _)) hle12 hnz0
    exact ⟨μ, hr4, hrN, hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hd_pos.le _))⟩
  · have haway := hcond.resolve_left hgt12.not_ge
    obtain ⟨hd_set, hs0, hEhat, hσ0, hT_pos, _, _⟩ := monodromy_setup hL hΓ0 hE
    have hσ0_11 : σ0 ∈ Set.Icc (0.11 : ℝ) 0.495 := ⟨by linarith only [hgt12], hσ0.2⟩
    have hm_neg := (hatMcal_neg_of_mem_11_495 hσ0_11 ⟨hd_pos.le, hd_max⟩).2.2
    obtain ⟨μ, hr4, hrN, hμ_gen⟩ := monodromy_eig_sub_muCP0_le hL hΓ0 hE hExp
    set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
    set x := hatT * ‖hatLambdaAV σ0 d‖
    have hτ0_eq : (hatPsi0 σ0 d hatT).trace = 2 * Real.cos x :=
      ((hatPsi0_trace_eigBranch hT_pos.le).2 hm_neg).1
    have htr_bd := hGlob L hL Γ0 hΓ0 hE; dsimp only at htr_bd
    rw [hτ0_eq] at htr_bd
    have hx_nn : 0 ≤ x := mul_nonneg hT_pos.le (norm_nonneg _)
    have h_ell := (hEll d ⟨hd_pos.le, hd_max⟩ x hx_nn (monodromyNormal L Γ0).trace htr_bd).2
    have hC0_bd := (hatC_bounds hs0 ⟨hd_pos.le, hd_max⟩).2.1
    have hC0_nn := (hatC_bounds hs0 ⟨hd_pos.le, hd_max⟩).1
    have hd_12_le : d ≤ (c / 2) * d ^ ((ν - 1) / 2) := by
      have hd_sq_c : d ≤ c ^ 2 / 4 :=
        hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hd_12_sq : (d ^ ((1 : ℝ) / 2)) ^ 2 = d := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]; norm_num
      have h12 : d ^ ((1 : ℝ) / 2) ≤ c / 2 := le_of_not_gt fun hlt ↦ by
        have hlt2 := pow_lt_pow_left₀ hlt (by linarith only [hc]) (by norm_num : 2 ≠ 0)
        rw [hd_12_sq] at hlt2; nlinarith only [hlt2, hd_sq_c]
      have hd_12_le_d : d ≤ (c / 2) * d ^ ((1 : ℝ) / 2) := by
        have hd_eq : d = d ^ ((1 : ℝ) / 2) * d ^ ((1 : ℝ) / 2) := by rw [← sq, hd_12_sq]
        calc d = d ^ ((1 : ℝ) / 2) * d ^ ((1 : ℝ) / 2) := hd_eq
          _ ≤ (c / 2) * d ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hd_pos.le _)
      have hr12_le : d ^ ((1 : ℝ) / 2) ≤ d ^ ((ν - 1) / 2) := by
        rw [show (1 : ℝ) / 2 = (ν - 1) / 2 + (2 - ν) / 2 by ring,
          Real.rpow_add_of_nonneg hd_pos.le (by linarith only [hν.1]) (by linarith only [hν.2])]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hd_pos.le _)
          (Real.rpow_le_one hd_pos.le hd_le1 (by linarith only [hν.2]))
      exact hd_12_le_d.trans (mul_le_mul_of_nonneg_left hr12_le (by positivity [hc]))
    have hsig_diff (sk : ℝ) (hask : c * d ^ ((ν - 1) / 2) ≤ |s0 - sk|) :
        (7 / 8 : ℝ) * c * d ^ ((ν - 1) / 2) ≤ |σ0 - sk| := by
      have hs0_σ0 : |s0 - σ0| ≤ 0.25 * d := by
        dsimp [σ0]; rw [abs_sub_comm, sigma0OfInit_def, add_sub_cancel_left, abs_mul,
          abs_of_nonneg hd_pos.le, abs_of_nonneg hC0_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right hC0_bd hd_pos.le
      have htri := abs_sub_abs_le_abs_sub (s0 - sk) (s0 - σ0)
      rw [show (s0 - sk) - (s0 - σ0) = σ0 - sk by ring] at htri
      linarith only [htri, hs0_σ0, hd_12_le, hask]
    have hCx2_bd : Cx2 * d ^ 2 ≤ c' * d ^ ((ν - 1) / 2) := by
      have hd_cx : d ≤ c' / (Cx2 + 1) :=
        hd_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      rw [le_div_iff₀ (by linarith only [hCx2_pos])] at hd_cx
      have hCx_d : Cx2 * d ≤ c' := by linarith only [hd_cx, hd_pos]
      have hd_le_r : d ≤ d ^ ((ν - 1) / 2) := by
        calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
          _ = d ^ ((ν - 1) / 2) * d ^ ((3 - ν) / 2) := by
            rw [← Real.rpow_add hd_pos]; congr 1; ring
          _ ≤ d ^ ((ν - 1) / 2) * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one hd_pos.le hd_le1 (by linarith only [hν.2]))
              (Real.rpow_nonneg hd_pos.le _)
          _ = d ^ ((ν - 1) / 2) := mul_one _
      calc Cx2 * d ^ 2 = (Cx2 * d) * d := by ring
        _ ≤ c' * d ^ ((ν - 1) / 2) :=
          mul_le_mul hCx_d hd_le_r hd_pos.le hc'_pos.le
    have hL_ge : c' * d ^ ((ν - 1) / 2) ≤ distPiNat x := by
      have hp := hPhase s0 hs0 d ⟨hd_pos.le, hd_max⟩ hEhat hσ0_11
      have hphi_nn : 0 ≤ phi0Circ σ0 := by
        rw [phi0Circ_def, aCirc_def]; have := Real.pi_pos
        exact div_nonneg (mul_nonneg (by positivity) (by nlinarith only [hσ0_11.1, hσ0_11.2]))
          (by linarith only [hσ0_11.1])
      have hdL := abs_distPiNat_sub_le hx_nn hphi_nn
      have hphi_ge := distPiNat_phi0Circ_ge hσ0_11
      have h08 : 2 * c' * d ^ ((ν - 1) / 2) ≤ 0.08 := by
        have hle1 : d ^ ((ν - 1) / 2) ≤ 1 :=
          Real.rpow_le_one hd_pos.le hd_le1 (by linarith only [hν.1])
        have hc04 : c' ≤ 0.04 := min_le_left _ _
        nlinarith only [hle1, hc04, hc'_pos]
      have hc_r : c' * d ^ ((ν - 1) / 2) ≤ c * d ^ ((ν - 1) / 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hd_pos.le _)
      have hcd_nn : 0 ≤ c * d ^ ((ν - 1) / 2) :=
        mul_nonneg hc.le (Real.rpow_nonneg hd_pos.le _)
      have h61 : 2 * c' * d ^ ((ν - 1) / 2) ≤ 6 * |σ0 - hatGamma0_1| := by
        have hs1 := hsig_diff hatGamma0_1 haway.1
        rw [mul_assoc] at hs1 ⊢
        linarith only [hs1, hc_r, hcd_nn]
      have h62 : 2 * c' * d ^ ((ν - 1) / 2) ≤ 6 * |σ0 - hatGamma0_2| := by
        have hs2 := hsig_diff hatGamma0_2 haway.2
        rw [mul_assoc] at hs2 ⊢
        linarith only [hs2, hc_r, hcd_nn]
      have hmin := (le_min h08 (le_min h61 h62)).trans hphi_ge
      linarith only [hmin, (abs_le.mp hdL).1, hp, hCx2_bd]
    have hr_pos : 0 < c' * d ^ ((ν - 1) / 2) :=
      mul_pos hc'_pos (Real.rpow_pos_of_pos hd_pos _)
    have hdm := h_ell (c' * d ^ ((ν - 1) / 2)) hr_pos hL_ge
    have hdiv_eq : C_ell * d ^ 2 / (c' * d ^ ((ν - 1) / 2)) =
        (C_ell / c') * d ^ ((5 - ν) / 2) := by
      have hd2 : d ^ 2 = d ^ ((5 - ν) / 2) * d ^ ((ν - 1) / 2) := by
        rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd_pos]; congr 1; ring
      rw [hd2]; field_simp [hc'_pos.ne', (Real.rpow_pos_of_pos hd_pos ((ν - 1) / 2)).ne']
    rw [hdiv_eq] at hdm
    have hd2_le : d ^ 2 ≤ d ^ ((5 - ν) / 2) := by
      rw [← Real.rpow_natCast d 2, show ((2 : ℕ) : ℝ) = (5 - ν) / 2 + (ν - 1) / 2 by ring,
        Real.rpow_add_of_nonneg hd_pos.le (by linarith only [hν.2]) (by linarith only [hν.1])]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hd_pos.le _)
        (Real.rpow_le_one hd_pos.le hd_le1 (by linarith only [hν.1]))
    have hμ_d : ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ ≤
        (|(monodromyNormal L Γ0).trace - 2 * Real.cos x| +
          deltaMu (monodromyNormal L Γ0).trace (2 * Real.cos x)) / 2 + MT_exp * d ^ 2 := by
      rw [← hτ0_eq]; exact hμ_gen
    have hr5_nn : 0 ≤ d ^ ((5 - ν) / 2) := Real.rpow_nonneg hd_pos.le _
    have hτ_le : |(monodromyNormal L Γ0).trace - 2 * Real.cos x| ≤
        M_glob * d ^ ((5 - ν) / 2) :=
      htr_bd.trans (mul_le_mul_of_nonneg_left hd2_le hM_glob_pos.le)
    have hMT_le : MT_exp * d ^ 2 ≤ MT_exp * d ^ ((5 - ν) / 2) :=
      mul_le_mul_of_nonneg_left hd2_le hMT_exp_pos.le
    refine ⟨μ, hr4, hrN, (hμ_d.trans ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr5_nn)⟩
    linarith only [hτ_le, hdm, hMT_le, hr5_nn]

/-! ### Section 3: Compiling `k = 1, \nu = 1` Counterexample -/

/-- Counterexample refuting the `O(\delta^{(5 - \nu) / 2})` error bound of the refined
eigenvalue approximation at `k = 1`, `\nu = 1`: for every `C \in (0, C_0)` (`C_0 = C0True`),
choosing `s_0 = \hat{\Gamma}_0^{(1)} + 0.1128 \delta` gives an energy-admissible elliptic
circular periodic orbit whose corrected action `\sigma_0` lies outside all three exclusion zones
`exclZero C 1 \delta`, `exclRes 1 C 1 \delta`, and `exclRes 2 C 1 \delta`, yet every
eigenvalue `\mu` of the 4D and normal monodromy matrices remains separated by `\ge 1.5 \delta`
from `\mu_{\CP}^{(0)}(\Gamma_{\CP}^{(0)}(\Gamma_0; L); L)`. -/
theorem erratum_thm_eigenvalues_monodromy_more_k1 :
    ∀ C ∈ Set.Ioo (0 : ℝ) C0True,
      ∃ d0 ∈ Set.Ioc 0 deltaMax, ∀ d ∈ Set.Ioc 0 d0,
        let L := LOfDelta d
        let s0 := hatGamma0_1 + 0.1128 * d
        let Γ0 := s0 * L
        let σ0 := sigma0OfInit s0 d
        L ∈ Set.Ioc 0 LMax ∧
          Γ0 ∈ Set.Icc 0 (0.49 * L) ∧
          calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
          ¬ exclZero C 1 d σ0 ∧ ¬ exclRes 1 C 1 d σ0 ∧ ¬ exclRes 2 C 1 d σ0 ∧
          IsEllipticPeriodicOrbit L Γ0 ∧
          ∀ μ : ℂ, ((monodromy4D L Γ0).map Complex.ofReal).charpoly.IsRoot μ →
            1.5 * d ≤ ‖μ - muCP0True (GammaCP0 Γ0 L) L‖ := by
  intro C hC
  obtain ⟨MM, hMM_pos, hMaster⟩ := monodromyNormal_trace_master
  obtain ⟨dN, hdN_pos, rN, hrN_pos, MN, hMN_pos, hdN_le, hNdet⟩ :=
    hatN1_det_near_resonance 1 (Or.inl rfl)
  obtain ⟨Cx2, hCx2_pos, hPhase⟩ := hatPhase_sub_phi0Circ_le
  let d0 : ℝ := min (min dN 0.0005) (min rN (min (0.01 / (Cx2 + 260))
    (min (0.005 / (MN + 1)) (0.01 / (MM * 140 + 1)))))
  have hd0_pos : 0 < d0 := by positivity [hdN_pos, hrN_pos, hCx2_pos, hMN_pos, hMM_pos]
  have hd0_max : d0 ≤ deltaMax := ((min_le_left _ _).trans (min_le_left _ _)).trans hdN_le
  refine ⟨d0, ⟨hd0_pos, hd0_max⟩, fun d hd ↦ ?_⟩
  intro L s0 Γ0 σ0
  have hd_pos : 0 < d := hd.1
  have hd_max : d ≤ deltaMax := hd.2.trans hd0_max
  have hd_dN : d ∈ Set.Ioc 0 dN := ⟨hd_pos, hd.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hd_0005 : d ≤ 0.0005 := hd.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd_rN : d ≤ rN := hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs0_rN : |s0 - hatGamma0_1| ≤ rN := by
    have hdiff : s0 - hatGamma0_1 = 0.1128 * d := by dsimp [s0]; ring
    rw [hdiff, abs_of_pos (by positivity [hd_pos])]
    nlinarith only [hd_rN, hd_pos]
  have hN := hNdet d hd_dN s0 hs0_rN
  dsimp only at hN
  set L' := LOfDelta d
  have hL_eq : L = L' := rfl
  have hL_mem : L ∈ Set.Ioc 0 LMax := hN.1
  have hdL : delta L = d := delta_LOfDelta hd_pos.le
  have hΓ0_mem : Γ0 ∈ Set.Icc 0 (0.49 * L) := by
    rw [show Γ0 = L * s0 by dsimp [Γ0]; ring]; exact hN.2.1
  have hE_mem : calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) := by
    rw [show Γ0 = L * s0 by dsimp [Γ0]; ring]; exact hN.2.2.1
  have hs0_near : |s0 - hatGamma0_1| ≤ 0.0005 := by
    have hdiff : s0 - hatGamma0_1 = 0.1128 * d := by dsimp [s0]; ring
    rw [hdiff, abs_of_pos (by positivity [hd_pos])]
    nlinarith only [hd_0005, hd_pos]
  have hC0 := hatC0_near_hatGamma0_1 hs0_near ⟨hd_pos.le, by linarith only [hd_0005]⟩
  have hσ_sub : 0.2588 * d ≤ σ0 - hatGamma0_1 ∧ σ0 - hatGamma0_1 ≤ 0.2608 * d := by
    have heq : σ0 - hatGamma0_1 = (0.1128 + hatC0 s0 d) * d := by
      dsimp [σ0, s0]; rw [sigma0OfInit_def]; ring
    rw [heq]
    constructor <;> nlinarith only [hC0.1, hC0.2, hd_pos]
  have hσ_19 : σ0 ∈ Set.Icc (0.189897 : ℝ) 0.1901 := by
    have h1 := hatGamma0_1_bounds
    exact ⟨by linarith only [h1.1, hσ_sub.1, hd_pos],
      by nlinarith only [h1.2, hσ_sub.2, hd_0005, hd_pos]⟩
  have hnz0 : ¬ exclZero C 1 d σ0 := by
    rw [exclZero_def, Real.rpow_one, not_or]
    have hm := mResonance_bounds; have hC0T := C0True_bounds
    have hCd : C * d ≤ 0.0002 := by nlinarith only [hC.2, hC0T.2, hd_0005, hd_pos]
    constructor <;> refine not_le.mpr ?_
    · have hgt : 0.12 < σ0 - (mResonance / 2 + C0True * d) := by
        nlinarith only [hσ_19.1, hm.1, hm.2, hC0T.2, hd_0005, hd_pos]
      exact hCd.trans_lt (lt_of_lt_of_le (by linarith only [hgt]) (le_abs_self _))
    · have hgt : 0.12 < σ0 - (mResonance / 2 - C0True * d) := by
        nlinarith only [hσ_19.1, hm.1, hm.2, hC0T.1, hd_pos]
      exact hCd.trans_lt (lt_of_lt_of_le (by linarith only [hgt]) (le_abs_self _))
  have hr1 : ¬ exclRes 1 C 1 d σ0 := by
    rw [exclRes_def]; simp only [↓reduceIte]
    rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.rpow_one]
    have hC_lt : C * d < 0.2588 * d := by nlinarith only [hC.2, C0True_bounds.2, hd_pos]
    exact not_le.mpr (hC_lt.trans_le (hσ_sub.1.trans (le_abs_self _)))
  have hr2 : ¬ exclRes 2 C 1 d σ0 := by
    rw [exclRes_def]; simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.rpow_one]
    have h2 := hatGamma0_2_bounds
    have hCd : C * d ≤ 0.0002 := by nlinarith only [hC.2, C0True_bounds.2, hd_0005, hd_pos]
    have hneg : 0.14 < -(σ0 - hatGamma0_2) := by linarith only [hσ_19.2, h2.1]
    exact not_le.mpr (((hCd.trans_lt (by norm_num)).trans hneg).trans_le
      (neg_le_abs (σ0 - hatGamma0_2)))
  have hσ0_11 : σ0 ∈ Set.Icc (0.11 : ℝ) 0.495 :=
    ⟨by linarith only [hσ_19.1], by linarith only [hσ_19.2]⟩
  have hm_neg : hatMcal σ0 d < 0 :=
    (hatMcal_neg_of_mem_11_495 hσ0_11 ⟨hd_pos.le, hd_max⟩).2.2
  have hs0_mem : s0 ∈ Set.Icc (0 : ℝ) 0.49 := by
    dsimp [s0]
    exact ⟨by nlinarith only [hatGamma0_1_bounds.1, hd_pos],
      by nlinarith only [hatGamma0_1_bounds.2, hd_0005, hd_pos]⟩
  have hEhat : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) := by
    have h1 := (monodromy_setup hL_mem hΓ0_mem hE_mem).2.2.1
    have hdiv : Γ0 / L = s0 := by dsimp [Γ0]; field_simp [hL_mem.1.ne']
    rwa [hdiv, hdL] at h1
  set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
  set x := hatT * ‖hatLambdaAV σ0 d‖
  have hT_pos := hatPeriodOfEnergy_pos ⟨hd_pos.le, hd_max⟩ hEhat
  have hp_bd := hPhase s0 hs0_mem d ⟨hd_pos.le, hd_max⟩ hEhat hσ0_11
  have hphi_sub : phi0Circ σ0 - Real.pi =
      ((Real.pi / 2) * (20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) /
        ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1))) * (σ0 - hatGamma0_1) := by
    conv_lhs => rw [← one_mul Real.pi, ← phi0Circ_eq_pi_one]
    rw [phi0Circ_sub_eq (by linarith only [hσ_19.1]) (by linarith only [hatGamma0_1_bounds.1])]
    ring
  have hslope_bds : 22.30 ≤ (Real.pi / 2) * (20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) /
        ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1)) ∧
      (Real.pi / 2) * (20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18) /
        ((1 + 2 * σ0) * (1 + 2 * hatGamma0_1)) ≤ 22.315 := by
    have hn_lo : 27.038 ≤ 20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18 := by
      nlinarith only [hσ_19.1, hatGamma0_1_bounds.1]
    have hn_hi : 20 * (σ0 + hatGamma0_1) + 40 * σ0 * hatGamma0_1 + 18 ≤ 27.044 := by
      nlinarith only [hσ_19.1, hσ_19.2, hatGamma0_1_bounds.1, hatGamma0_1_bounds.2]
    have hd_lo : 1.9038 ≤ (1 + 2 * σ0) * (1 + 2 * hatGamma0_1) := by
      nlinarith only [hσ_19.1, hatGamma0_1_bounds.1]
    have hd_hi : (1 + 2 * σ0) * (1 + 2 * hatGamma0_1) ≤ 1.9044 := by
      nlinarith only [hσ_19.1, hσ_19.2, hatGamma0_1_bounds.1, hatGamma0_1_bounds.2]
    have hpi1 := Real.pi_gt_d4; have hpi2 := Real.pi_lt_d4
    constructor
    · rw [le_div_iff₀ (by linarith only [hd_lo])]
      nlinarith only [hn_lo, hd_lo, hd_hi, hpi1]
    · rw [div_le_iff₀ (by linarith only [hd_lo])]
      nlinarith only [hn_hi, hn_lo, hd_lo, hpi2]
  have hphi_pi : 5.77 * d ≤ phi0Circ σ0 - Real.pi ∧ phi0Circ σ0 - Real.pi ≤ 5.82 * d := by
    rw [hphi_sub]
    constructor <;> nlinarith only [hslope_bds.1, hslope_bds.2, hσ_sub.1, hσ_sub.2, hd_pos]
  have hCx2_d : (Cx2 + 256) * d ≤ 0.01 := by
    have h1 : d ≤ 0.01 / (Cx2 + 260) :=
      hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity [hCx2_pos])] at h1
    nlinarith only [h1, hd_pos]
  have hx_pi : 5.76 * d ≤ x - Real.pi ∧ x - Real.pi ≤ 5.83 * d := by
    have hCx2_2 : Cx2 * d ^ 2 ≤ 0.01 * d := by nlinarith only [hCx2_d, hCx2_pos, hd_pos]
    have hp_abs := abs_le.mp hp_bd
    exact ⟨by linarith only [hp_abs.1, hphi_pi.1, hCx2_2],
      by linarith only [hp_abs.2, hphi_pi.2, hCx2_2]⟩
  have hτ0_eq : (hatPsi0 σ0 d hatT).trace = 2 * Real.cos x :=
    ((hatPsi0_trace_eigBranch hT_pos.le).2 hm_neg).1
  have hτ0_bds : -2 + 33.04 * d ^ 2 ≤ (hatPsi0 σ0 d hatT).trace ∧
      (hatPsi0 σ0 d hatT).trace ≤ -2 + 33.99 * d ^ 2 := by
    rw [hτ0_eq, show 2 * Real.cos x = -2 * Real.cos (x - Real.pi) by rw [Real.cos_sub_pi]; ring]
    set u := x - Real.pi
    have hu_lo : 5.76 * d ≤ u := hx_pi.1
    have hu_hi : u ≤ 5.83 * d := hx_pi.2
    have hu_pos : 0 < u := by linarith only [hu_lo, hd_pos]
    have hu_004 : u ≤ 0.004 := by nlinarith only [hu_hi, hd_0005, hd_pos]
    have hcos_lb := Real.one_sub_sq_div_two_le_cos (x := u)
    have hcos_ub : Real.cos u ≤ 1 - 0.999 * (u ^ 2 / 2) := by
      have hid : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have := Real.sin_sq_eq_half_sub (u / 2)
        rw [show 2 * (u / 2) = u by ring] at this
        linarith only [this]
      have hsin := Real.sin_ge_sub_cube (by positivity [hu_pos] : 0 ≤ u / 2)
      have hcube : (u / 2) ^ 3 ≤ 0.0001 * u := by
        have hsq : u ^ 2 ≤ 0.004 ^ 2 := by nlinarith only [hu_pos, hu_004]
        rw [div_pow]; nlinarith only [hsq, hu_pos]
      have hsin_lo : 0.4998 * u ≤ Real.sin (u / 2) := by linarith only [hsin, hcube, hu_pos]
      have hsq_sin := pow_le_pow_left₀ (by positivity [hu_pos]) hsin_lo 2
      rw [hid]; nlinarith only [hsq_sin, sq_nonneg u]
    have hu_sq_lo : (5.76 * d) ^ 2 ≤ u ^ 2 :=
      pow_le_pow_left₀ (by positivity [hd_pos]) hu_lo 2
    have hu_sq_hi : u ^ 2 ≤ (5.83 * d) ^ 2 :=
      pow_le_pow_left₀ hu_pos.le hu_hi 2
    constructor <;> nlinarith only [hcos_lb, hcos_ub, hu_sq_lo, hu_sq_hi, sq_nonneg d]
  have hdet_bds : -20.72 ≤ (hatN1 s0 d hatT).det ∧ (hatN1 s0 d hatT).det ≤ -20.69 := by
    have hMN_d : MN * (1.1128 * d) ≤ 0.006 := by
      have h1 : d ≤ 0.005 / (MN + 1) :=
        hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      rw [le_div_iff₀ (by linarith only [hMN_pos])] at h1
      nlinarith only [h1, hd_pos]
    have hN_sub := hN.2.2.2
    simp only [↓reduceIte] at hN_sub
    have hdiff : |s0 - hatGamma0_1| = 0.1128 * d := by
      rw [show s0 - hatGamma0_1 = 0.1128 * d by dsimp [s0]; ring,
        abs_of_pos (by positivity [hd_pos])]
    rw [hdiff, hatN1Limit_det_one] at hN_sub
    have hbd := abs_le.mp hN_sub
    have hrc := hatN1ResCoeff1_sq_bounds
    constructor <;> linarith only [hbd.1, hbd.2, hrc.1, hrc.2, hMN_d]
  have hoff_le : offDiagScale σ0 d hatT ≤ 117 * d := by
    refine (offDiagScale_11_40_le ⟨by linarith only [hσ_19.1], by linarith only [hσ_19.2]⟩
      ⟨hd_pos.le, hd_max⟩ 1).trans ?_
    have hx' : |x - ((1 : ℕ) : ℝ) * Real.pi| ≤ 5.83 * d := by
      rw [Nat.cast_one, one_mul, abs_of_pos (by linarith only [hx_pi.1, hd_pos])]; exact hx_pi.2
    exact (mul_le_mul_of_nonneg_left hx' (by norm_num)).trans (by nlinarith only [hd_pos])
  have hdiv_eq : Γ0 / L = s0 := by dsimp [Γ0]; field_simp [hL_mem.1.ne']
  have hm_bd := hMaster L hL_mem Γ0 hΓ0_mem hE_mem; dsimp only at hm_bd
  rw [hdiv_eq, hdL] at hm_bd
  have hm_err : MM * (offDiagScale σ0 d hatT * d ^ 2 + d ^ 3) ≤ 0.01 * d ^ 2 := by
    have h1 : d ≤ 0.01 / (MM * 140 + 1) :=
      hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    rw [le_div_iff₀ (by positivity [hMM_pos])] at h1
    have hMM_d : MM * (117 * d * d ^ 2 + d ^ 3) ≤ 0.01 * d ^ 2 := by
      nlinarith only [h1, sq_nonneg d, hd_pos, hMM_pos]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hoff_le (sq_nonneg d)) le_rfl)
      hMM_pos.le).trans hMM_d
  have hτ0_neg : -2 ≤ (hatPsi0 σ0 d hatT).trace ∧ (hatPsi0 σ0 d hatT).trace ≤ -1.999 :=
    ⟨by linarith only [hτ0_bds.1, sq_nonneg d], by nlinarith only [hτ0_bds.2, hd_0005, hd_pos]⟩
  have hshift_bds : -20.72 * d ^ 2 ≤
        -(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det ∧
      -(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det ≤
        -20.67 * d ^ 2 := by
    set τ0 := (hatPsi0 σ0 d hatT).trace
    set detN := (hatN1 s0 d hatT).det
    have hid : -(1 / 2 : ℝ) * τ0 * d ^ 2 * detN = -(((-τ0) / 2) * (-detN)) * d ^ 2 := by ring
    rw [hid]
    have hlo : 1.999 / 2 * 20.69 ≤ ((-τ0) / 2) * (-detN) :=
      mul_le_mul (by linarith only [hτ0_neg.2]) (by linarith only [hdet_bds.2])
        (by norm_num) (by linarith only [hτ0_neg.2])
    have hhi : ((-τ0) / 2) * (-detN) ≤ (2 / 2) * 20.72 :=
      mul_le_mul (by linarith only [hτ0_neg.1]) (by linarith only [hdet_bds.1])
        (by linarith only [hdet_bds.2]) (by norm_num)
    constructor <;> nlinarith only [hlo, hhi, sq_nonneg d]
  have hτ_bds : -2 + 12.31 * d ^ 2 ≤ (monodromyNormal L Γ0).trace ∧
      (monodromyNormal L Γ0).trace ≤ -2 + 13.33 * d ^ 2 := by
    have hm_abs := abs_le.mp (hm_bd.trans hm_err)
    constructor <;> linarith only [hm_abs.1, hm_abs.2, hτ0_bds.1, hτ0_bds.2,
      hshift_bds.1, hshift_bds.2]
  have hτ_lt2 : |(monodromyNormal L Γ0).trace| < 2 := by
    have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
    rw [abs_lt]; constructor <;> nlinarith only [hτ_bds.1, hτ_bds.2, hd2_pos, hd_0005, hd_pos]
  have hell : IsEllipticPeriodicOrbit L Γ0 := elliptic_of_abs_trace_lt_two hL_mem hE_mem hτ_lt2
  refine ⟨hL_mem, hΓ0_mem, hE_mem, hnz0, hr1, hr2, hell, fun μ hr4 ↦ ?_⟩
  have heq_hat := muCP0True_GammaCP0_eq_hat (Γ0 := Γ0) hL_mem.1.ne'
  rw [hdiv_eq, hdL] at heq_hat
  have hσ_eq : hatGammaCP0 s0 d = σ0 := by
    dsimp [σ0]; rw [hatGammaCP0_def, sigma0OfInit_def]
  have hres_eq : (hatT0 σ0 d : ℂ) * hatLambdaAV σ0 d = Complex.I * (resPhase σ0 d : ℂ) := by
    have hlam : hatLambdaAV σ0 d = Complex.I * (‖hatLambdaAV σ0 d‖ : ℂ) := by
      rw [norm_hatLambdaAV_eq, abs_of_neg hm_neg, hatLambdaAV_def]
      split_ifs with h <;> [exact absurd h hm_neg.not_ge; rfl]
    rw [hlam, resPhase_def]; push_cast; ring
  have hmu0_eq : muCP0True (GammaCP0 Γ0 L) L = Complex.exp ((resPhase σ0 d : ℂ) * Complex.I) := by
    rw [heq_hat, hσ_eq, hres_eq, mul_comm]
  have hres_phi : |resPhase σ0 d - phi0Circ σ0| ≤ 256 * d ^ 2 := by
    have hu_pos : 0 < 1 + d * U2_00 / 2 := by rw [U2_00_def]; positivity [hd_pos]
    have hv_pos : 0 < 1 + 2 * σ0 := by linarith only [hσ_19.1]
    have ha0_abs : |hatA0 σ0 d| = (1 + 2 * σ0) * (1 + d * U2_00 / 2) := by
      rw [hatA0_def, abs_mul, abs_neg, abs_of_pos hv_pos, abs_of_pos hu_pos]
    have hm_eq : -hatMcal σ0 d = (1 / 16 : ℝ) * (aCirc σ0 ^ 2 * (1 + d * U2_00 / 2) ^ 2 -
        (5 * U2_10 / 3 * d * bCirc σ0) ^ 2) := by
      rw [hatMcal_def, aDeltaPlus_def, aDeltaMinus_def]; ring
    have hid2 : resPhase σ0 d ^ 2 - phi0Circ σ0 ^ 2 = -(Real.pi ^ 2 / 4) *
        (((5 * U2_10 / 3) * d * bCirc σ0) / ((1 + 2 * σ0) * (1 + d * U2_00 / 2))) ^ 2 := by
      rw [resPhase_def, mul_pow, hatT0_def, div_pow, ha0_abs, norm_hatLambdaAV_eq,
        Real.sq_sqrt (abs_nonneg _), abs_of_neg hm_neg, hm_eq, phi0Circ_def]
      set u := 1 + d * U2_00 / 2; set v := 1 + 2 * σ0
      have hu0 : u ≠ 0 := hu_pos.ne'; have hv0 : v ≠ 0 := hv_pos.ne'
      field_simp [hv0, hu0]; ring
    have hsq_diff : |resPhase σ0 d ^ 2 - phi0Circ σ0 ^ 2| ≤ 256 * d ^ 2 := by
      rw [hid2, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg _)]
      have hpi2 : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
      have hq_abs : |((5 * U2_10 / 3) * d * bCirc σ0) /
          ((1 + 2 * σ0) * (1 + d * U2_00 / 2))| ≤ 8 * d := by
        have hb := bCirc_abs_le (σ := σ0) ⟨by linarith only [hσ_19.1], by linarith only [hσ_19.2]⟩
        have hdu : 0 ≤ d * U2_00 / 2 := mul_nonneg (mul_nonneg hd_pos.le U2_00_pos.le) (by norm_num)
        have hden : 1 ≤ (1 + 2 * σ0) * (1 + d * U2_00 / 2) := by nlinarith only [hσ_19.1, hdu]
        rw [abs_div, abs_of_pos (mul_pos hv_pos hu_pos)]
        refine (div_le_self (abs_nonneg _) hden).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by rw [U2_10_def]; positivity),
          abs_of_nonneg hd_pos.le, U2_10_def]
        nlinarith only [hb, hd_pos]
      have hq_sq : (((5 * U2_10 / 3) * d * bCirc σ0) /
          ((1 + 2 * σ0) * (1 + d * U2_00 / 2))) ^ 2 ≤ 64 * d ^ 2 := by
        simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hq_abs 2).trans_eq (by ring)
      exact (mul_le_mul hpi2 hq_sq (sq_nonneg _) (by norm_num)).trans_eq (by ring)
    have hphi1 : 1 ≤ phi0Circ σ0 := by
      rw [phi0Circ_def, aCirc_def]; have hpi := Real.pi_gt_three
      have ha_ge : 2.0 ≤ -(1 - 16 * σ0 - 20 * σ0 ^ 2) := by nlinarith only [hσ_19.1, hσ_19.2]
      rw [le_div_iff₀ (by linarith only [hσ_19.1])]
      nlinarith only [hpi, ha_ge, hσ_19.1, hσ_19.2]
    have hsum1 : 1 ≤ resPhase σ0 d + phi0Circ σ0 := by
      have hres_nn : 0 ≤ resPhase σ0 d := by
        rw [resPhase_def]
        exact mul_nonneg (hatT0_pos (by linarith only [hσ_19.1]) hd_pos.le).le (norm_nonneg _)
      linarith only [hphi1, hres_nn]
    rw [show resPhase σ0 d - phi0Circ σ0 =
        (resPhase σ0 d ^ 2 - phi0Circ σ0 ^ 2) / (resPhase σ0 d + phi0Circ σ0) by
      field_simp [(by linarith only [hsum1] : resPhase σ0 d + phi0Circ σ0 ≠ 0)]; ring,
      abs_div, abs_of_pos (by linarith only [hsum1] : 0 < resPhase σ0 d + phi0Circ σ0)]
    exact (div_le_self (abs_nonneg _) hsum1).trans hsq_diff
  have hres_pi : 5.76 * d ≤ resPhase σ0 d - Real.pi ∧ resPhase σ0 d - Real.pi ≤ 5.83 * d := by
    have h256 : 256 * d ^ 2 ≤ 0.01 * d := by nlinarith only [hCx2_d, hCx2_pos, hd_pos]
    have hr_abs := abs_le.mp hres_phi
    exact ⟨by linarith only [hr_abs.1, hphi_pi.1, h256],
      by linarith only [hr_abs.2, hphi_pi.2, h256]⟩
  have him_mu0 : 5.7 * d ≤ |(muCP0True (GammaCP0 Γ0 L) L).im| := by
    rw [hmu0_eq, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    rw [show Real.sin (resPhase σ0 d) = -Real.sin (resPhase σ0 d - Real.pi) by
      rw [Real.sin_sub_pi]; ring, abs_neg]
    set ur := resPhase σ0 d - Real.pi
    have hur_pos : 0 < ur := by linarith only [hres_pi.1, hd_pos]
    have hur_004 : ur ≤ 0.004 := by nlinarith only [hres_pi.2, hd_0005, hd_pos]
    have hsin := Real.sin_ge_sub_cube hur_pos.le
    have hcube : ur ^ 3 / 4 ≤ 0.001 * ur := by
      have hsq : ur ^ 2 ≤ 0.004 ^ 2 := by nlinarith only [hur_pos, hur_004]
      nlinarith only [hsq, hur_pos]
    have hsin_lo : 5.7 * d ≤ Real.sin ur := by linarith only [hsin, hcube, hres_pi.1, hd_pos]
    exact hsin_lo.trans (le_abs_self _)
  have him_eig (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      |(eigBranch sgn (monodromyNormal L Γ0).trace).im| ≤ 3.7 * d := by
    set τ := (monodromyNormal L Γ0).trace
    have hτ2 : τ ^ 2 ≤ 4 := by
      have := pow_lt_pow_left₀ hτ_lt2 (abs_nonneg τ) (by norm_num : 2 ≠ 0)
      rw [sq_abs] at this; linarith only [this]
    have hdisc := csqrtDisc_eq_I_mul_of_le hτ2
    have heq : eigBranch sgn τ =
        (τ / 2 : ℝ) + (sgn * Real.sqrt (4 - τ ^ 2) / 2 : ℝ) * Complex.I := by
      rw [eigBranch_def, hdisc]; push_cast; ring
    have him : |(eigBranch sgn τ).im| = Real.sqrt (4 - τ ^ 2) / 2 := by
      rw [heq]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
      rw [abs_div, abs_mul,
        show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos zero_lt_two]
    have h4τ : 4 - τ ^ 2 ≤ (7.4 * d) ^ 2 := by
      have h2m : 2 - τ ≤ 4 := by linarith only [abs_lt.mp hτ_lt2]
      have h2p : 2 + τ ≤ 13.33 * d ^ 2 := by linarith only [hτ_bds.2]
      have h2m_nn : 0 ≤ 2 - τ := by linarith only [abs_lt.mp hτ_lt2]
      have hid : 4 - τ ^ 2 = (2 - τ) * (2 + τ) := by ring
      rw [hid]
      nlinarith only [h2m, h2p, h2m_nn, sq_nonneg d]
    have hsq : Real.sqrt (4 - τ ^ 2) ≤ 7.4 * d :=
      (Real.sqrt_le_left (by positivity [hd_pos])).mpr h4τ
    rw [him]; linarith only [hsq]
  rcases roots_of_monodromy4D_cases hL_mem hE_mem hr4 with rfl | rfl | rfl
  · have hre_neg : (muCP0True (GammaCP0 Γ0 L) L).re ≤ -0.9 := by
      rw [hmu0_eq, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero]
      rw [show Real.cos (resPhase σ0 d) = -Real.cos (resPhase σ0 d - Real.pi) by
        rw [Real.cos_sub_pi]; ring]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := resPhase σ0 d - Real.pi)
      have hsq : (resPhase σ0 d - Real.pi) ^ 2 ≤ 0.1 ^ 2 := by
        have hur_pos : 0 ≤ resPhase σ0 d - Real.pi := by linarith only [hres_pi.1, hd_pos]
        have hur_01 : resPhase σ0 d - Real.pi ≤ 0.1 := by
          nlinarith only [hres_pi.2, hd_0005, hd_pos]
        nlinarith only [hur_pos, hur_01]
      linarith only [hcos, hsq]
    have h1 : (1.9 : ℝ) ≤ ((1 : ℂ) - muCP0True (GammaCP0 Γ0 L) L).re := by
      simp only [Complex.sub_re, Complex.one_re]; linarith only [hre_neg]
    exact (by nlinarith only [hd_pos, hd_0005] : 1.5 * d ≤ 1.9).trans
      (h1.trans (Complex.re_le_norm _))
  · have htri := abs_sub_abs_le_abs_sub (muCP0True (GammaCP0 Γ0 L) L).im
      (eigBranch 1 (monodromyNormal L Γ0).trace).im
    rw [abs_sub_comm] at htri
    have him := him_eig 1 (Or.inl rfl)
    have hle : 1.5 * d ≤ |(eigBranch 1 (monodromyNormal L Γ0).trace -
        muCP0True (GammaCP0 Γ0 L) L).im| := by
      rw [Complex.sub_im]; linarith only [htri, him_mu0, him, hd_pos]
    exact hle.trans (Complex.abs_im_le_norm _)
  · have htri := abs_sub_abs_le_abs_sub (muCP0True (GammaCP0 Γ0 L) L).im
      (eigBranch (-1) (monodromyNormal L Γ0).trace).im
    rw [abs_sub_comm] at htri
    have him := him_eig (-1) (Or.inr rfl)
    have hle : 1.5 * d ≤ |(eigBranch (-1) (monodromyNormal L Γ0).trace -
        muCP0True (GammaCP0 Γ0 L) L).im| := by
      rw [Complex.sub_im]; linarith only [htri, him_mu0, him, hd_pos]
    exact hle.trans (Complex.abs_im_le_norm _)

end Papers.arxiv_2405_14593

end
