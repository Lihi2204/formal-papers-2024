/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2401_14108.TheoremFourLinear

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Simple Resonance Bifurcation Theorems and Multiplicity Regimes

This module re-exports Theorems 2, 3, and 4 ($O(|\varepsilon|)$ branch and first-order expansion)
from `Papers.arxiv_2401_14108.ResonanceBranches`, `Papers.arxiv_2401_14108.ScaledResonance`,
and `Papers.arxiv_2401_14108.TheoremFourLinear`, and formalizes the full Theorem 4 (`\label{Th4}`,
`\eqref{con1}`–`\eqref{con2}`) together with Remark 2.1 (`\label{Rem2}.1`,
`\eqref{eqTh4_1}`–`\eqref{eqTh4_p2}`) of `arXiv:2401.14108v1`.

## Main declarations

* `theorem_four`: full Theorem 4 (`\label{Th4}`, `\eqref{con1}`–`\eqref{con2}`),
  combining the $O(|\varepsilon|)$ branch with the $\Theta(|\varepsilon|^{1/2})$ branches.
* `remark_two_1_con2`: 3-distinct-solution regime under `\eqref{con2}`.
* `remark_two_1_con3`: 5-solution / 1-leading-root dichotomy under repaired
  `\eqref{con3}`.
* `remarkTwo_con3_literal_no_nontrivial_roots`: counterexample witness for the
  missing $\delta_{2k_0}^2$ factor in literal `\eqref{con3}` (`P3.tex`, line 840).

## Source correspondence

* `P3.tex` (`arXiv:2401.14108v1`):
  * Theorem 2 (`\label{Th2}`, lines 661–691): `theorem_two` (`ResonanceBranches`).
  * Theorem 3 (`\label{Th3}`, lines 694–723): `theorem_three` (`ScaledResonance`).
  * Theorem 4 (`\label{Th4}`, lines 725–790): `theorem_four_order_eps`,
    `theorem_four_first_order_expansion` (`TheoremFourLinear`), and
    `theorem_four`.
  * Remark 2.1 (`\label{Rem2}.1`, `\eqref{eqTh4_1}`–`\eqref{eqTh4_p2}`, lines 795–869):
    `remark_two_1_con2`, `remark_two_1_con3`.

## Formalization Notes

* `P3.tex` (`arXiv:2401.14108v1`, lines 840): `\eqref{con3}` omits $\delta_{2k_0}^2$ in the upper
  bound $< 4 \mu_0^2$ instead of $< 4 \delta_{2k_0}^2 \mu_0^2$.
  Under the literal unscaled bound $< 4 \mu_0^2$, the slope discriminant
  $(\widetilde{a} - \widetilde{d})^2 + 4 \widetilde{b} \widetilde{c}$ can be negative even when
  $\sigma \mu_0 / \upsilon < 0$, leaving no nontrivial roots
  (`remarkTwo_con3_literal_no_nontrivial_roots`).
  The repaired condition
  $4(\mu_{2k_0}^2 + \nu_{2k_0}^2) / \delta_{2k_0}^2 > \gamma^2 \omega^2 k_0^2$
  is equivalent to $< 4 \delta_{2k_0}^2 \mu_0^2$ and yields all four nontrivial branches in
  `remark_two_1_con3`.
* See `Papers/arxiv_2401_14108/PlanarCubic.lean` for Remark 2.1 (`P3.tex`, lines 816 and 865–866)
  concerning coordinate-axis roots (`b̃ = 0` or `c̃ = 0`) and the `c` vs. `c̃` typography in `a_-`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108

/-! ### Theorem 4 (`Θ(|ε|^(1/2))` branches) and Remark 2.1 multiplicity regimes -/

section TheoremFourSqrtBranches

private theorem thm4_sqrt_jet_remainder_closedBall (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0))
    (σ R₀ : ℝ) (hR₀ : 0 ≤ R₀) :
    let υ := thmFourUpsilon la ω p k₀
    let abcd := thmFourCoeffs γ la ω p k₀ h
    let G := planarCubicMap (σ * abcd.1 / υ) (σ * abcd.2.1 / υ)
      (σ * abcd.2.2.1 / υ) (σ * abcd.2.2.2 / υ)
    ∃ δ > 0, ∃ C > 0, ∀ w : ℝ × ℝ, ‖w‖ ≤ R₀ → ∀ s : ℝ, |s| < δ →
      ‖(1 / υ) • bifurcationMap γ la ω p h hR ((s * w.1, s * w.2), σ * s ^ 2) -
        s ^ 3 • G w‖ ≤ C * |s| ^ (3 + 1) := by
  intro υ abcd G
  have hυ : υ ≠ 0 := by rw [show υ = _ from thmFourUpsilon_def _ _ _ _]; exact upsilon_ne_zero hR
  have hmu : muCoeff h k₀ = 0 := congrArg Prod.fst hmode
  have hnu : nuCoeff h k₀ = 0 := congrArg Prod.snd hmode
  obtain ⟨C₀, hC₀, hev⟩ := exists_bifurcationMap_sub_jet_bound γ la ω p h hR
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
  let δ := min (min (r / (2 * (R₀ + 1))) (Real.sqrt (r / (|σ| + 1)) / 2)) 1
  have hδ_pos : 0 < δ := by positivity
  let KR : ℝ := 2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 +
    2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 + 1
  let C : ℝ := (1 / |υ|) * (C₀ * (R₀ ^ 4 + |σ| * (R₀ ^ 2 + σ ^ 2)) + KR * σ ^ 2) + 1
  refine ⟨δ, hδ_pos, C, by positivity, fun w hwR s hs ↦ ?_⟩
  have hs1 : |s| ≤ 1 := (hs.trans_le (min_le_right _ _)).le
  have hs_r1 : |s| < r / (2 * (R₀ + 1)) := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_r2 : |s| < Real.sqrt (r / (|σ| + 1)) / 2 :=
    hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have harg_ball : ((s * w.1, s * w.2), σ * s ^ 2) ∈ Metric.ball ((0, 0), (0 : ℝ)) r := by
    rw [Metric.mem_ball, dist_eq_norm,
      show ((s * w.1, s * w.2), σ * s ^ 2) - ((0, 0), (0 : ℝ)) = ((s * w.1, s * w.2), σ * s ^ 2)
        by ext <;> simp, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hsw1 : |s * w.1| ≤ |s| * R₀ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((norm_fst_le w).trans hwR) (abs_nonneg s)
    have hsw2 : |s * w.2| ≤ |s| * R₀ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((norm_snd_le w).trans hwR) (abs_nonneg s)
    have hsw : max |s * w.1| |s * w.2| < r := by
      have : |s| * R₀ < r := by
        have hlt : |s| * (R₀ + 1) < (r / (2 * (R₀ + 1))) * (R₀ + 1) :=
          mul_lt_mul_of_pos_right hs_r1 (by positivity)
        have heq : (r / (2 * (R₀ + 1))) * (R₀ + 1) = r / 2 := by
          field_simp [show R₀ + 1 ≠ 0 by positivity]
        have hle : |s| * R₀ ≤ |s| * (R₀ + 1) := by nlinarith [abs_nonneg s]
        linarith
      exact (max_le hsw1 hsw2).trans_lt this
    have hs2 : |σ * s ^ 2| < r := by
      have hpos : 0 < Real.sqrt (r / (|σ| + 1)) := Real.sqrt_pos.mpr (by positivity)
      have hlt : |s| < Real.sqrt (r / (|σ| + 1)) := hs_r2.trans (by linarith)
      have hsq : |s| ^ 2 < r / (|σ| + 1) := by
        calc |s| ^ 2 < (Real.sqrt (r / (|σ| + 1))) ^ 2 :=
              pow_lt_pow_left₀ hlt (abs_nonneg s) two_ne_zero
          _ = r / (|σ| + 1) := Real.sq_sqrt (by positivity)
      rw [abs_mul, abs_pow]
      calc |σ| * |s| ^ 2 ≤ (|σ| + 1) * |s| ^ 2 := by nlinarith [sq_nonneg |s|]
        _ < (|σ| + 1) * (r / (|σ| + 1)) := mul_lt_mul_of_pos_left hsq (by positivity)
        _ = r := by field_simp [show |σ| + 1 ≠ 0 by positivity]
    exact max_lt hsw hs2
  have hjet_bd := hr_sub harg_ball
  have hsw_norm : ‖(s * w.1, s * w.2)‖ ≤ |s| * R₀ := by
    rw [show (s * w.1, s * w.2) = s • w by ext <;> simp, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hwR (abs_nonneg s)
  have hrem_bd : C₀ * (‖(s * w.1, s * w.2)‖ ^ 4 +
      |σ * s ^ 2| * (‖(s * w.1, s * w.2)‖ ^ 2 + |σ * s ^ 2| ^ 2)) ≤
      C₀ * (R₀ ^ 4 + |σ| * (R₀ ^ 2 + σ ^ 2)) * |s| ^ 4 := by
    have h4 : ‖(s * w.1, s * w.2)‖ ^ 4 ≤ R₀ ^ 4 * |s| ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hsw_norm 4
      linarith [show (|s| * R₀) ^ 4 = R₀ ^ 4 * |s| ^ 4 by ring]
    have h2 : ‖(s * w.1, s * w.2)‖ ^ 2 ≤ R₀ ^ 2 * |s| ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hsw_norm 2
      linarith [show (|s| * R₀) ^ 2 = R₀ ^ 2 * |s| ^ 2 by ring]
    have hs42 : |σ * s ^ 2| ^ 2 ≤ σ ^ 2 * |s| ^ 2 := by
      rw [abs_mul, abs_pow, mul_pow, sq_abs, show (|s| ^ 2) ^ 2 = |s| ^ 2 * |s| ^ 2 by ring]
      have h1 : |s| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs1
      have h2' : σ ^ 2 * (|s| ^ 2 * |s| ^ 2) ≤ σ ^ 2 * (|s| ^ 2 * 1) := by gcongr
      linarith
    have hprod : |σ * s ^ 2| * (‖(s * w.1, s * w.2)‖ ^ 2 + |σ * s ^ 2| ^ 2) ≤
        |σ| * (R₀ ^ 2 + σ ^ 2) * |s| ^ 4 := by
      have hsum : ‖(s * w.1, s * w.2)‖ ^ 2 + |σ * s ^ 2| ^ 2 ≤ R₀ ^ 2 * |s| ^ 2 + σ ^ 2 * |s| ^ 2 :=
        add_le_add h2 hs42
      have h1 : |σ * s ^ 2| * (‖(s * w.1, s * w.2)‖ ^ 2 + |σ * s ^ 2| ^ 2) ≤
          (|σ| * |s| ^ 2) * (R₀ ^ 2 * |s| ^ 2 + σ ^ 2 * |s| ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hsum (abs_nonneg (σ * s ^ 2))
        simpa [abs_mul, abs_pow] using hmul
      exact h1.trans_eq (by ring)
    calc C₀ * (‖(s * w.1, s * w.2)‖ ^ 4 +
          |σ * s ^ 2| * (‖(s * w.1, s * w.2)‖ ^ 2 + |σ * s ^ 2| ^ 2))
        ≤ C₀ * (R₀ ^ 4 * |s| ^ 4 + |σ| * (R₀ ^ 2 + σ ^ 2) * |s| ^ 4) := by gcongr
      _ = C₀ * (R₀ ^ 4 + |σ| * (R₀ ^ 2 + σ ^ 2)) * |s| ^ 4 := by ring
  have hjet_diff : ‖(1 / υ) • bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), σ * s ^ 2) -
      s ^ 3 • G w‖ ≤ (1 / |υ|) * (KR * σ ^ 2) * |s| ^ 4 := by
    have heq : (1 / υ) • bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), σ * s ^ 2) -
        s ^ 3 • G w =
        ((-1 / υ) * (2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2 * σ ^ 2 * s ^ 4),
         (-1 / υ) * (2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2 * σ ^ 2 * s ^ 4)) := by
      rw [bifurcationJet_eq_zero_mode γ la ω p h hR (s * w.1, s * w.2) (σ * s ^ 2), hmu, hnu]
      dsimp only [G, abcd, υ] at *
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
        planarCubicMap_def] <;> field_simp [hυ] <;> ring
    rw [heq, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h4 : |s ^ 4| = |s| ^ 4 := abs_pow s 4
    have hb1 : |(-1 / υ) * (2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2 * σ ^ 2 * s ^ 4)| ≤
        (1 / |υ|) * (KR * σ ^ 2) * |s| ^ 4 := by
      rw [abs_mul, abs_div, abs_neg, abs_one, abs_mul, abs_mul, abs_div, abs_mul,
        abs_of_nonneg (sq_nonneg (k₀ : ℝ)), abs_of_nonneg (sq_nonneg σ),
        show |(2 : ℝ)| = 2 by norm_num, h4]
      have hKR : 2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 ≤ KR := by
        dsimp only [KR]; linarith [div_nonneg (mul_nonneg zero_le_two
          (abs_nonneg (bifQuadSumIm la ω p k₀ h))) (sq_nonneg (k₀ : ℝ))]
      have hmul : 2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 * σ ^ 2 * |s| ^ 4 ≤
          KR * σ ^ 2 * |s| ^ 4 := by gcongr
      calc 1 / |υ| * (2 * |bifQuadSumRe la ω p k₀ h| / (k₀ : ℝ) ^ 2 * σ ^ 2 * |s| ^ 4)
          ≤ 1 / |υ| * (KR * σ ^ 2 * |s| ^ 4) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (1 / |υ|) * (KR * σ ^ 2) * |s| ^ 4 := by ring
    have hb2 : |(-1 / υ) * (2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2 * σ ^ 2 * s ^ 4)| ≤
        (1 / |υ|) * (KR * σ ^ 2) * |s| ^ 4 := by
      rw [abs_mul, abs_div, abs_neg, abs_one, abs_mul, abs_mul, abs_div, abs_mul,
        abs_of_nonneg (sq_nonneg (k₀ : ℝ)), abs_of_nonneg (sq_nonneg σ),
        show |(2 : ℝ)| = 2 by norm_num, h4]
      have hKR : 2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 ≤ KR := by
        dsimp only [KR]; linarith [div_nonneg (mul_nonneg zero_le_two
          (abs_nonneg (bifQuadSumRe la ω p k₀ h))) (sq_nonneg (k₀ : ℝ))]
      have hmul : 2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 * σ ^ 2 * |s| ^ 4 ≤
          KR * σ ^ 2 * |s| ^ 4 := by gcongr
      calc 1 / |υ| * (2 * |bifQuadSumIm la ω p k₀ h| / (k₀ : ℝ) ^ 2 * σ ^ 2 * |s| ^ 4)
          ≤ 1 / |υ| * (KR * σ ^ 2 * |s| ^ 4) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (1 / |υ|) * (KR * σ ^ 2) * |s| ^ 4 := by ring
    exact max_le hb1 hb2
  have hmap_bd : ‖(1 / υ) • bifurcationMap γ la ω p h hR ((s * w.1, s * w.2), σ * s ^ 2) -
      (1 / υ) • bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), σ * s ^ 2)‖ ≤
      (1 / |υ|) * (C₀ * (R₀ ^ 4 + |σ| * (R₀ ^ 2 + σ ^ 2))) * |s| ^ 4 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_div, abs_one]
    have hmul := mul_le_mul_of_nonneg_left (hjet_bd.trans hrem_bd) (by positivity : 0 ≤ 1 / |υ|)
    linarith [hmul]
  have htri := norm_add_le
    ((1 / υ) • bifurcationMap γ la ω p h hR ((s * w.1, s * w.2), σ * s ^ 2) -
      (1 / υ) • bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), σ * s ^ 2))
    ((1 / υ) • bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), σ * s ^ 2) - s ^ 3 • G w)
  rw [sub_add_sub_cancel] at htri
  have hpow4 : (3 + 1 : ℕ) = 4 := rfl
  rw [hpow4]
  have hC_ge : (1 / |υ|) * (C₀ * (R₀ ^ 4 + |σ| * (R₀ ^ 2 + σ ^ 2))) +
      (1 / |υ|) * (KR * σ ^ 2) ≤ C := by
    dsimp only [C]; linarith
  have h4nn : 0 ≤ |s| ^ 4 := pow_nonneg (abs_nonneg s) 4
  have hmul := mul_le_mul_of_nonneg_right hC_ge h4nn
  linarith [htri, hmap_bd, hjet_diff, hmul]

private theorem thm4_sqrt_jet_remainder (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0))
    (σ : ℝ) (w₀ : ℝ × ℝ) :
    let υ := thmFourUpsilon la ω p k₀
    let abcd := thmFourCoeffs γ la ω p k₀ h
    let G := planarCubicMap (σ * abcd.1 / υ) (σ * abcd.2.1 / υ)
      (σ * abcd.2.2.1 / υ) (σ * abcd.2.2.2 / υ)
    ∃ U ∈ 𝓝 w₀, ∃ δ > 0, ∃ C > 0, ∀ w ∈ U, ∀ s : ℝ, |s| < δ →
      ‖(1 / υ) • bifurcationMap γ la ω p h hR ((s * w.1, s * w.2), σ * s ^ 2) -
        s ^ 3 • G w‖ ≤ C * |s| ^ (3 + 1) := by
  intro υ abcd G
  obtain ⟨δ, hδ, C, hC, hbd⟩ :=
    thm4_sqrt_jet_remainder_closedBall γ la ω p h hR hmode σ (‖w₀‖ + 1) (by positivity)
  refine ⟨Metric.ball w₀ 1, Metric.ball_mem_nhds w₀ zero_lt_one, δ, hδ, C, hC,
    fun w hw s hs ↦ hbd w ?_ s hs⟩
  have htri := norm_add_le (w - w₀) w₀
  rw [sub_add_cancel] at htri
  have hlt : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  linarith

private theorem exists_thm4_sqrt_branch (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0))
    {σ : ℝ} (hσ : σ ≠ 0) {w₀ : ℝ × ℝ} (hw₀ : w₀ ≠ (0, 0))
    (hroot : planarCubicMap
      (σ * (thmFourCoeffs γ la ω p k₀ h).1 / thmFourUpsilon la ω p k₀)
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.1 / thmFourUpsilon la ω p k₀)
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.2.1 / thmFourUpsilon la ω p k₀)
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.2.2 / thmFourUpsilon la ω p k₀) w₀ = (0, 0))
    (hinv : (fderiv ℝ (planarCubicMap
      (σ * (thmFourCoeffs γ la ω p k₀ h).1 / thmFourUpsilon la ω p k₀)
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.1 / thmFourUpsilon la ω p k₀)
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.2.1 / thmFourUpsilon la ω p k₀)
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.2.2 / thmFourUpsilon la ω p k₀)) w₀).IsInvertible) :
    ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2,
      U 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧
      (∀ s : ℝ, s ≠ 0 → |s| < δ →
        let ε := σ * s ^ 2
        resFullOp γ la ω p h (U s) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U s) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U s (ω * t + p * n)) ∧
        c * |s| ≤ ‖U s‖ ∧ ‖U s‖ ≤ C * |s| ∧
        ‖U s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2) ∧
      Tendsto U (𝓝[≠] 0) (𝓝 0) := by
  let υ := thmFourUpsilon la ω p k₀
  have hυ : υ ≠ 0 := by rw [show υ = _ from thmFourUpsilon_def _ _ _ _]; exact upsilon_ne_zero hR
  let abcd := thmFourCoeffs γ la ω p k₀ h
  let G := planarCubicMap (σ * abcd.1 / υ) (σ * abcd.2.1 / υ)
    (σ * abcd.2.2.1 / υ) (σ * abcd.2.2.2 / υ)
  let Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ (1 / υ) • bifurcationMap γ la ω p h hR q
  have hΦ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Φ ((0, 0), 0) :=
    ((contDiffAt_bifurcationMap γ la ω p h hR).of_le le_top).const_smul (1 / υ)
  have hG : ContDiff ℝ (⊤ : WithTop ℕ∞) G := contDiff_planarCubicMap _ _ _ _
  obtain ⟨_, _, _, δ₁, hδ₁, C₁, _, _, _, w, _, hw_cd, hbranch, _, hbounds⟩ :=
    exists_analytic_branch_of_rescaled_jet (σ := σ) hΦ hG (by omega : 1 ≤ 3) (by omega : 1 ≤ 2)
      (thm4_sqrt_jet_remainder γ la ω p h hR hmode σ w₀) hroot hinv
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (eventually_bifurcationMap_eq_zero_iff γ la ω p h hR)
  obtain ⟨Cu, hCu, hevU⟩ := exists_lyapunovSchmidtU2_linear_expansion γ la ω p h hR
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hevU
  let r₀ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  let R := ‖w₀‖ + C₁ * δ₁ + 1
  have hR_pos : 0 < R := by positivity
  let K₁ : ℝ := 4 * ((k₀ : ℝ) ^ 2 + 1)
  let Kv : ℝ := ‖resRightInvCLM hR h‖
  let Cu' : ℝ := Cu * (R ^ 2 + |σ| * (R + |σ|)) + |σ| * Kv
  let C_rem : ℝ := Cu' + K₁ * C₁
  let δ := min (min (min δ₁ 1) (min (r₀ / (2 * R)) (Real.sqrt (r₀ / (|σ| + 1)) / 2)))
    (min (‖w₀‖ / (2 * C₁)) (‖w₀‖ / (4 * (Cu' + 1))))
  have hδ_pos : 0 < δ := by positivity
  let c : ℝ := ‖w₀‖ / 4
  let C : ℝ := K₁ * R + C_rem + 1
  let U : ℝ → PeriodicWiener 2 := fun s ↦
    lyapunovSchmidtTotal γ la ω p h hR ((s * (w s).1, s * (w s).2), σ * s ^ 2)
  have hU0 : U 0 = 0 := by simp [U]
  have hU_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 := by
    let argf : ℝ → (ℝ × ℝ) × ℝ := fun s ↦ ((s * (w s).1, s * (w s).2), σ * s ^ 2)
    have harg0 : argf 0 = ((0, 0), 0) := by simp [argf]
    have harg_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) argf 0 :=
      (((contDiffAt_id.mul (contDiff_fst.contDiffAt.comp 0 hw_cd)).prodMk
        (contDiffAt_id.mul (contDiff_snd.contDiffAt.comp 0 hw_cd))).prodMk
        (contDiffAt_const.mul (contDiffAt_id.pow 2)))
    have htot_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (lyapunovSchmidtTotal γ la ω p h hR) (argf 0) := by
      rw [harg0]; exact contDiffAt_lyapunovSchmidtTotal γ la ω p h hR
    exact htot_cd.comp 0 harg_cd
  have hmain : ∀ s : ℝ, |s| < δ →
      (s ≠ 0 →
        let ε := σ * s ^ 2
        resFullOp γ la ω p h (U s) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U s) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U s (ω * t + p * n))) ∧
      c * |s| ≤ ‖U s‖ ∧ ‖U s‖ ≤ C * |s| ∧
      ‖U s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 := by
    intro s hs_lt
    have hs1 : |s| < 1 := hs_lt.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans
      (min_le_right _ _))
    have hs_δ1 : |s| < δ₁ := hs_lt.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans
      (min_le_left _ _))
    have hs_r0a : |s| < r₀ / (2 * R) :=
      hs_lt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hs_r0b : |s| < Real.sqrt (r₀ / (|σ| + 1)) / 2 :=
      hs_lt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hs_w0a : |s| < ‖w₀‖ / (2 * C₁) :=
      hs_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hs_w0b : |s| < ‖w₀‖ / (4 * (Cu' + 1)) :=
      hs_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hb_s := hbounds s hs_δ1
    have hw_norm : ‖w s‖ ≤ R := by
      have htri := norm_add_le (w s - w₀) w₀
      rw [sub_add_cancel] at htri
      have : C₁ * |s| ≤ C₁ * δ₁ := mul_le_mul_of_nonneg_left hs_δ1.le (by positivity)
      dsimp only [R]; linarith [hb_s.1]
    let arg : (ℝ × ℝ) × ℝ := ((s * (w s).1, s * (w s).2), σ * s ^ 2)
    have harg_norm : ‖arg.1‖ ≤ |s| * R := by
      rw [show arg.1 = s • w s by ext <;> simp [arg], norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hw_norm (abs_nonneg s)
    have harg_ball : ∀ r' : ℝ, r₀ ≤ r' → arg ∈ Metric.ball ((0, 0), (0 : ℝ)) r' := fun r' hr' ↦ by
      rw [Metric.mem_ball, dist_eq_norm,
        show arg - ((0, 0), (0 : ℝ)) = arg by ext <;> simp, Prod.norm_def, Real.norm_eq_abs]
      have h1 : ‖arg.1‖ < r₀ := by
        calc ‖arg.1‖ ≤ |s| * R := harg_norm
          _ < (r₀ / (2 * R)) * R := mul_lt_mul_of_pos_right hs_r0a hR_pos
          _ = r₀ / 2 := by field_simp [hR_pos.ne']
          _ < r₀ := by linarith
      have h2 : |arg.2| < r₀ := by
        change |σ * s ^ 2| < r₀
        have hpos : 0 < Real.sqrt (r₀ / (|σ| + 1)) := Real.sqrt_pos.mpr (by positivity)
        have hlt : |s| < Real.sqrt (r₀ / (|σ| + 1)) := hs_r0b.trans (by linarith)
        have hsq : |s| ^ 2 < r₀ / (|σ| + 1) := by
          calc |s| ^ 2 < (Real.sqrt (r₀ / (|σ| + 1))) ^ 2 :=
                pow_lt_pow_left₀ hlt (abs_nonneg s) two_ne_zero
            _ = r₀ / (|σ| + 1) := Real.sq_sqrt (by positivity)
        rw [abs_mul, abs_pow]
        calc |σ| * |s| ^ 2 ≤ (|σ| + 1) * |s| ^ 2 := by nlinarith [sq_nonneg |s|]
          _ < (|σ| + 1) * (r₀ / (|σ| + 1)) := mul_lt_mul_of_pos_left hsq (by positivity)
          _ = r₀ := by field_simp [show |σ| + 1 ≠ 0 by positivity]
      exact (max_lt h1 h2).trans_le hr'
    have hu2_bd : ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1‖ ≤ Cu' * s ^ 2 := by
      have hev := hr₂_sub (harg_ball r₂ (min_le_right _ _))
      have htri := norm_add_le
        ((lyapunovSchmidtU2 γ la ω p h hR arg).1 - (σ * s ^ 2) • resRightInvCLM hR h)
        ((σ * s ^ 2) • resRightInvCLM hR h)
      rw [sub_add_cancel] at htri
      have harg1_sq : ‖arg.1‖ ^ 2 ≤ R ^ 2 * s ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) harg_norm 2
        linarith [show (|s| * R) ^ 2 = R ^ 2 * s ^ 2 by rw [mul_pow, sq_abs]; ring]
      have harg_eps : |arg.2| * (‖arg.1‖ + |arg.2|) ≤ |σ| * (R + |σ|) * s ^ 2 := by
        change |σ * s ^ 2| * (‖arg.1‖ + |σ * s ^ 2|) ≤ |σ| * (R + |σ|) * s ^ 2
        have h1 : ‖arg.1‖ ≤ R :=
          harg_norm.trans ((mul_le_mul_of_nonneg_right hs1.le (by positivity)).trans_eq (one_mul _))
        have h2 : |σ * s ^ 2| ≤ |σ| := by
          rw [abs_mul, abs_pow]
          exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg s) hs1.le)
            (abs_nonneg σ)).trans_eq (mul_one _)
        have hle1 : ‖arg.1‖ + |σ * s ^ 2| ≤ R + |σ| := by linarith
        have hle2 : |σ * s ^ 2| = |σ| * s ^ 2 := by rw [abs_mul, abs_sq]
        calc |σ * s ^ 2| * (‖arg.1‖ + |σ * s ^ 2|)
            ≤ |σ * s ^ 2| * (R + |σ|) := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
          _ = |σ| * (R + |σ|) * s ^ 2 := by rw [hle2]; ring
      have hsm : ‖(σ * s ^ 2) • resRightInvCLM hR h‖ = |σ| * Kv * s ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_sq]; dsimp only [Kv]; ring
      have hdiff_bd : Cu * (‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|)) ≤
          Cu * (R ^ 2 + |σ| * (R + |σ|)) * s ^ 2 := by
        have h1 : ‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|) ≤
            (R ^ 2 + |σ| * (R + |σ|)) * s ^ 2 := by linarith [harg1_sq, harg_eps]
        exact (mul_le_mul_of_nonneg_left h1 hCu.le).trans_eq (by ring)
      have hev' : ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1 - (σ * s ^ 2) • resRightInvCLM hR h‖ ≤
          Cu * (‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|)) := hev
      have h1 : Cu * (R ^ 2 + |σ| * (R + |σ|)) * s ^ 2 + |σ| * Kv * s ^ 2 = Cu' * s ^ 2 := by
        dsimp only [Cu']; ring
      linarith [htri, hev', hdiff_bd, hsm, h1]
    have hlead : ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
        PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ K₁ * C₁ * s ^ 2 := by
      have hpm := norm_pairModeReal_sub_le k₀ hR.k₀_ne_zero (s * (w s).1, s * (w s).2)
        (s * w₀.1, s * w₀.2)
      exact hpm.trans ((mul_le_mul_of_nonneg_left hb_s.2.1 (by positivity)).trans_eq (by ring))
    have hasymp_rem : ‖U s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C_rem * s ^ 2 := by
      have hU_eq : U s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I) =
          (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
          PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)) +
          (lyapunovSchmidtU2 γ la ω p h hR arg).1 := by
        dsimp only [U, arg]; rw [lyapunovSchmidtTotal_def]; abel
      rw [hU_eq]
      have htri := norm_add_le
        (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) -
        PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I))
        (lyapunovSchmidtU2 γ la ω p h hR arg).1
      dsimp only [C_rem]; linarith [htri, hlead, hu2_bd]
    have hasymp : ‖U s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 := by
      refine hasymp_rem.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      dsimp only [C]; linarith [show 0 ≤ K₁ * R by positivity]
    have hnormU_le : ‖U s‖ ≤ C * |s| := by
      have hU1 : ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I)‖ ≤ K₁ * R * |s| := by
        have hpm := norm_pairModeReal_le k₀ hR.k₀_ne_zero arg.1
        exact hpm.trans ((mul_le_mul_of_nonneg_left harg_norm (by positivity)).trans_eq (by ring))
      have hs21 : s ^ 2 ≤ |s| := by
        rw [← sq_abs, sq]
        exact (mul_le_mul_of_nonneg_left hs1.le (abs_nonneg s)).trans_eq (mul_one _)
      have htri : ‖U s‖ ≤ ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I)‖ +
          ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1‖ := by
        dsimp only [U, arg]; rw [lyapunovSchmidtTotal_def]; exact norm_add_le _ _
      have hu2_lin : ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1‖ ≤ C_rem * |s| := by
        calc ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1‖ ≤ Cu' * s ^ 2 := hu2_bd
          _ ≤ Cu' * |s| := mul_le_mul_of_nonneg_left hs21 (by positivity)
          _ ≤ C_rem * |s| := mul_le_mul_of_nonneg_right
              (by dsimp only [C_rem]; linarith [show 0 ≤ K₁ * C₁ by positivity]) (abs_nonneg s)
      have hC_ge : K₁ * R + C_rem ≤ C := by dsimp only [C]; linarith
      have hmul : K₁ * R * |s| + C_rem * |s| ≤ C * |s| := by
        calc K₁ * R * |s| + C_rem * |s| = (K₁ * R + C_rem) * |s| := by ring
          _ ≤ C * |s| := mul_le_mul_of_nonneg_right hC_ge (abs_nonneg s)
      linarith [htri, hU1, hu2_lin, hmul]
    have hnormU_ge : c * |s| ≤ ‖U s‖ := by
      have hge1 : ‖s • w s‖ ≥ (‖w₀‖ / 2) * |s| := by
        have htri := norm_add_le (w₀ - w s) (w s)
        rw [sub_add_cancel] at htri
        have hdiff : ‖w₀ - w s‖ ≤ C₁ * |s| := by rw [norm_sub_rev]; exact hb_s.1
        have hC1s : C₁ * |s| ≤ ‖w₀‖ / 2 := by
          have hpos : 0 < C₁ := by positivity
          calc C₁ * |s| ≤ C₁ * (‖w₀‖ / (2 * C₁)) := mul_le_mul_of_nonneg_left hs_w0a.le hpos.le
            _ = ‖w₀‖ / 2 := by field_simp [hpos.ne']
        have hws : ‖w₀‖ / 2 ≤ ‖w s‖ := by linarith
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hws (abs_nonneg s)
      have hpm : ‖s • w s‖ ≤ ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I)‖ := by
        have h1 := norm_pairModeReal_ge k₀ hR.k₀_ne_zero arg.1
        rwa [show arg.1 = s • w s from Prod.ext rfl rfl] at h1
      have htri := norm_add_le (U s) (-(lyapunovSchmidtU2 γ la ω p h hR arg).1)
      have hsub_u : U s + -(lyapunovSchmidtU2 γ la ω p h hR arg).1 =
          PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * (w s).1 : ℝ) : ℂ) + ((s * (w s).2 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [U, arg]; rw [lyapunovSchmidtTotal_def]; abel
      rw [hsub_u, norm_neg] at htri
      have hCus : Cu' * s ^ 2 ≤ (‖w₀‖ / 4) * |s| := by
        have hpos : 0 < Cu' + 1 := by positivity
        have hlt : (Cu' + 1) * |s| ≤ ‖w₀‖ / 4 := by
          calc (Cu' + 1) * |s| ≤ (Cu' + 1) * (‖w₀‖ / (4 * (Cu' + 1))) :=
                mul_le_mul_of_nonneg_left hs_w0b.le hpos.le
            _ = ‖w₀‖ / 4 := by field_simp [hpos.ne']
        have hle : Cu' * |s| ≤ ‖w₀‖ / 4 := by nlinarith [abs_nonneg s]
        rw [← sq_abs, sq]
        have hprod : (Cu' * |s|) * |s| ≤ (‖w₀‖ / 4) * |s| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg s)
        linarith
      dsimp only [c]; linarith [htri, hge1, hpm, hu2_bd, hCus]
    refine ⟨fun _ ↦ ?_, hnormU_ge, hnormU_le, hasymp⟩
    have hΦ_zero : Φ arg = (0, 0) := by
      have h2 := (hbranch s hs_δ1).2
      simpa [arg] using h2
    have hbif_zero : bifurcationMap γ la ω p h hR arg = (0, 0) := by
      have hinv_smul : υ • Φ arg = bifurcationMap γ la ω p h hR arg := by
        dsimp only [Φ]
        rw [smul_smul]
        have hcoef : υ * (1 / υ) = 1 := by field_simp [hυ]
        rw [hcoef, one_smul]
      rw [← hinv_smul, hΦ_zero]
      simp
    have hsol : resFullOp γ la ω p h (U s) (σ * s ^ 2) = 0 :=
      (hr₁_sub (harg_ball r₁ (min_le_left _ _))).mp hbif_zero
    exact ⟨hsol, lattice_of_resFullOp hR hsol⟩
  refine ⟨δ, hδ_pos, c, by positivity, C, by positivity, U, hU0, hU_cd, fun s hs0 hs_lt ↦
    ⟨(hmain s hs_lt).1 hs0 |>.1, (hmain s hs_lt).1 hs0 |>.2.1,
      (hmain s hs_lt).1 hs0 |>.2.2, (hmain s hs_lt).2.1, (hmain s hs_lt).2.2.1,
      (hmain s hs_lt).2.2.2⟩, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  refine ⟨min δ (η / (2 * C)), by positivity, fun {s} _ hdist ↦ ?_⟩
  have hs_abs : |s| < min δ (η / (2 * C)) := by simpa [Real.dist_eq] using hdist
  have h1 := (hmain s (hs_abs.trans_le (min_le_left _ _))).2.2.1
  have h2 : |s| < η / (2 * C) := hs_abs.trans_le (min_le_right _ _)
  have hCpos : 0 < C := by positivity
  rw [dist_zero_right]
  calc ‖U s‖ ≤ C * |s| := h1
    _ < C * (η / (2 * C)) := mul_lt_mul_of_pos_left h2 hCpos
    _ = η / 2 := by field_simp [hCpos.ne']
    _ < η := by linarith

/-- Existence and bifurcation of resonant periodic travelling waves when
`(μ_{k₀}, ν_{k₀}) = (0, 0)`:
1. When `thmFourDiscriminant γ la ω p k₀ h ≠ 0`, there exists a real-analytic branch
   `U₁ : ℝ → PeriodicWiener 2` of $O(|\varepsilon|)$ solutions on `|ε| < δ₁` (`U₁ 0 = 0`,
   `ContDiffAt ℝ (⊤ : WithTop ℕ∞) U₁ 0`, `Tendsto U₁ (𝓝[≠] 0) (𝓝 0)`).
2. When `thmFourDiscriminant γ la ω p k₀ h < 0`, there additionally exists for every `σ ∈ {1, -1}`
   a nontrivial real-analytic $\Theta(|\varepsilon|^{1/2})$ branch `U₂ : ℝ → PeriodicWiener 2`
   parameterized by `s` with `ε = σ * s ^ 2` (`0 < |s| < δ₂`,
   `ContDiffAt ℝ (⊤ : WithTop ℕ∞) U₂ 0`), satisfying `c * |s| ≤ ‖U₂ s‖ ≤ C * |s|` and
   `pairMode` asymptotics given by `saddleCubicRoot`. -/
theorem theorem_four (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0)) :
    (thmFourDiscriminant γ la ω p k₀ h ≠ 0 →
      ∃ δ > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2,
        U 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧
        (∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
          resFullOp γ la ω p h (U ε) ε = 0 ∧
          IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U ε) ∧
          IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U ε (ω * t + p * n)) ∧
          ‖U ε‖ ≤ C * |ε|) ∧
        Tendsto U (𝓝[≠] 0) (𝓝 0)) ∧
    (thmFourDiscriminant γ la ω p k₀ h < 0 →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let υ := thmFourUpsilon la ω p k₀
        let abcd := thmFourCoeffs γ la ω p k₀ h
        let w₀ := saddleCubicRoot (σ * abcd.1 / υ) (σ * abcd.2.1 / υ)
          (σ * abcd.2.2.1 / υ) (σ * abcd.2.2.2 / υ)
        ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2,
          U 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧
          (∀ s : ℝ, s ≠ 0 → |s| < δ →
            let ε := σ * s ^ 2
            resFullOp γ la ω p h (U s) ε = 0 ∧
            IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U s) ∧
            IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U s (ω * t + p * n)) ∧
            c * |s| ≤ ‖U s‖ ∧ ‖U s‖ ≤ C * |s| ∧
            ‖U s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
              (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2) ∧
          Tendsto U (𝓝[≠] 0) (𝓝 0)) := by
  refine ⟨fun hcon1 ↦ theorem_four_order_eps γ la ω p h hR hmode hcon1,
    fun hcon2 σ hσ ↦ ?_⟩
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hdet_neg := thmFour_con2_sign hR hcon2 σ hσ_ne
  exact exists_thm4_sqrt_branch γ la ω p h hR hmode hσ_ne (saddleCubicRoot_ne_zero hdet_neg)
    (planarCubicMap_saddleCubicRoot hdet_neg)
    (isInvertible_fderiv_planarCubicMap_saddleCubicRoot hdet_neg)

end TheoremFourSqrtBranches

/-! ### Remark 2.1: 3-solution regime (`con2`) and 5-solution / 1-root dichotomy (`con3`) -/

section RemarkTwoOne

private theorem ne_of_pairMode_asymp {la ω p : ℝ} {k₀ : ℤ}
    (hR : IsSimpleResonance la ω p k₀) {w₁ w₂ : ℝ × ℝ}
    {C₁ C₂ : ℝ} {s : ℝ} (hs : s ≠ 0)
    (hs_bd : (C₁ + C₂) * |s| < ‖w₁ - w₂‖)
    {U₁ U₂ : PeriodicWiener 2}
    (h₁ : ‖U₁ - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
      (((s * w₁.1 : ℝ) : ℂ) + ((s * w₁.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C₁ * s ^ 2)
    (h₂ : ‖U₂ - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
      (((s * w₂.1 : ℝ) : ℂ) + ((s * w₂.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C₂ * s ^ 2) :
    U₁ ≠ U₂ := by
  intro heq
  subst heq
  let P₁ := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
    (((s * w₁.1 : ℝ) : ℂ) + ((s * w₁.2 : ℝ) : ℂ) * Complex.I)
  let P₂ := PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
    (((s * w₂.1 : ℝ) : ℂ) + ((s * w₂.2 : ℝ) : ℂ) * Complex.I)
  have hsub_P : P₁ - P₂ = PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
      (((s * (w₁ - w₂).1 : ℝ) : ℂ) + ((s * (w₁ - w₂).2 : ℝ) : ℂ) * Complex.I) := by
    refine PeriodicWiener.ext_coeff fun k ↦ ?_
    rw [PeriodicWiener.coeff_sub, PeriodicWiener.coeff_pairMode, PeriodicWiener.coeff_pairMode,
      PeriodicWiener.coeff_pairMode]
    split_ifs <;> simp [star_sub] <;> ring
  have hge : ‖s • (w₁ - w₂)‖ ≤ ‖P₁ - P₂‖ := by
    rw [hsub_P]
    have h1 := norm_pairModeReal_ge k₀ hR.k₀_ne_zero (s * (w₁ - w₂).1, s * (w₁ - w₂).2)
    rwa [show (s * (w₁ - w₂).1, s * (w₁ - w₂).2) = s • (w₁ - w₂) from Prod.ext rfl rfl] at h1
  have htri := norm_add_le (P₁ - U₁) (U₁ - P₂)
  rw [sub_add_sub_cancel, norm_sub_rev P₁ U₁] at htri
  have hsm : ‖s • (w₁ - w₂)‖ = |s| * ‖w₁ - w₂‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hle : |s| * ‖w₁ - w₂‖ ≤ (C₁ + C₂) * s ^ 2 := by
    rw [← hsm]; exact hge.trans (htri.trans (by linarith [h₁, h₂]))
  have hlt : (C₁ + C₂) * s ^ 2 < |s| * ‖w₁ - w₂‖ := by
    rw [← sq_abs, sq]
    have hmul : (C₁ + C₂) * |s| * |s| < ‖w₁ - w₂‖ * |s| :=
      mul_lt_mul_of_pos_right hs_bd (abs_pos.mpr hs)
    linarith [show (C₁ + C₂) * (|s| * |s|) = (C₁ + C₂) * |s| * |s| by ring,
      show |s| * ‖w₁ - w₂‖ = ‖w₁ - w₂‖ * |s| by ring]
  linarith

private theorem ne_linear_of_sqrt_bounds {c_lo C_lin : ℝ} {s : ℝ} (hs : s ≠ 0)
    (hs_bd : C_lin * |s| < c_lo) {U_lin U_sq : PeriodicWiener 2}
    (h_lin : ‖U_lin‖ ≤ C_lin * s ^ 2) (h_sq : c_lo * |s| ≤ ‖U_sq‖) : U_lin ≠ U_sq := by
  intro heq
  rw [heq] at h_lin
  have h1 : c_lo * |s| ≤ C_lin * s ^ 2 := h_sq.trans h_lin
  have h2 : C_lin * s ^ 2 < c_lo * |s| := by
    rw [← sq_abs, sq]
    have hmul := mul_lt_mul_of_pos_right hs_bd (abs_pos.mpr hs)
    linarith [show C_lin * (|s| * |s|) = C_lin * |s| * |s| by ring]
  linarith

private theorem decompose_small_solution_ls (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) :
    ∃ r_ls > 0, ∀ {U : PeriodicWiener 2} {ε : ℝ}, ‖U‖ < r_ls → |ε| < r_ls →
      resFullOp γ la ω p h U ε = 0 →
        let w : ℝ × ℝ := ((PeriodicWiener.coeff U k₀).re, (PeriodicWiener.coeff U k₀).im)
        U = lyapunovSchmidtTotal γ la ω p h hR (w, ε) ∧
          bifurcationMap γ la ω p h hR (w, ε) = (0, 0) := by
  obtain ⟨r_q, hr_q, hr_q_sub⟩ :=
    Metric.mem_nhds_iff.mp (eventually_resProj_resFullOp_eq_zero_iff γ la ω p h hR)
  have hQ_op : 0 < ‖resProjCLM 2 k₀ hR.k₀_ne_zero‖ + 1 := by positivity
  let r_ls := min r_q (r_q / (‖resProjCLM 2 k₀ hR.k₀_ne_zero‖ + 1))
  refine ⟨r_ls, by positivity, fun {U ε} hU hε hsol ↦ ?_⟩
  let w : ℝ × ℝ := ((PeriodicWiener.coeff U k₀).re, (PeriodicWiener.coeff U k₀).im)
  let u₂ : resRangeSubmodule 2 k₀ :=
    ⟨resProjCLM 2 k₀ hR.k₀_ne_zero U, resProjCLM_mem_resRangeSubmodule 2 k₀ hR.k₀_ne_zero U⟩
  have hcw : (w.1 : ℂ) + (w.2 : ℂ) * Complex.I = PeriodicWiener.coeff U k₀ := by
    simp [w]
  have hU_decomp : PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
      ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I) + u₂.1 = U := by
    rw [hcw]; change _ + resProjCLM 2 k₀ hR.k₀_ne_zero U = U
    rw [resProjCLM_apply]; abel
  have hw_lt : ‖w‖ < r_q := by
    have hcoeff_le : ‖PeriodicWiener.coeff U k₀‖ ≤ ‖U‖ := PeriodicWiener.norm_coeff_le U k₀
    have hw_le : ‖w‖ ≤ ‖PeriodicWiener.coeff U k₀‖ :=
      max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
    exact (hw_le.trans hcoeff_le).trans_lt (hU.trans_le (min_le_left _ _))
  have hu₂_lt : ‖u₂‖ < r_q := by
    change ‖resProjCLM 2 k₀ hR.k₀_ne_zero U‖ < r_q
    have hle := (resProjCLM 2 k₀ hR.k₀_ne_zero).le_opNorm U
    have hlt1 : (‖resProjCLM 2 k₀ hR.k₀_ne_zero‖ + 1) * ‖U‖ < r_q := by
      have h1 := mul_lt_mul_of_pos_left (hU.trans_le (min_le_right _ _)) hQ_op
      rwa [mul_div_cancel₀ _ hQ_op.ne'] at h1
    nlinarith [norm_nonneg U]
  have hε_lt : |ε| < r_q := hε.trans_le (min_le_left _ _)
  have hq_ball : ((w, ε), u₂) ∈
      Metric.ball (((0, 0), (0 : ℝ)), (0 : resRangeSubmodule 2 k₀)) r_q := by
    rw [Metric.mem_ball, dist_eq_norm,
      show ((w, ε), u₂) - (((0, 0), (0 : ℝ)), (0 : resRangeSubmodule 2 k₀)) = ((w, ε), u₂) by
        ext <;> simp,
      Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
    exact max_lt (max_lt hw_lt hε_lt) hu₂_lt
  have hQ_zero : resProjCLM 0 k₀ hR.k₀_ne_zero
      (resFullOp γ la ω p h (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I) + u₂.1) ε) = 0 := by
    rw [hU_decomp, hsol, map_zero]
  have hu₂_eq : lyapunovSchmidtU2 γ la ω p h hR (w, ε) = u₂ := (hr_q_sub hq_ball).mp hQ_zero
  have htot : U = lyapunovSchmidtTotal γ la ω p h hR (w, ε) := by
    rw [lyapunovSchmidtTotal_def, hu₂_eq, hU_decomp]
  refine ⟨htot, ?_⟩
  rw [bifurcationMap_def, ← htot, hsol, PeriodicWiener.coeff_zero]; simp

private theorem exists_annulus_planarCubic_lower_bound {at_ bt ct dt r_W M : ℝ}
    (hroot0 : ∀ w : ℝ × ℝ, planarCubicMap at_ bt ct dt w = (0, 0) ↔ w = (0, 0))
    (hr_W : 0 < r_W) :
    ∃ η > 0, ∀ v : ℝ × ℝ, r_W ≤ ‖v‖ → ‖v‖ ≤ M → η ≤ ‖planarCubicMap at_ bt ct dt v‖ := by
  let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) M ∩ {v : ℝ × ℝ | r_W ≤ ‖v‖}
  by_cases hK : K.Nonempty
  · have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : ℝ × ℝ) M).inter_right
        (isClosed_le continuous_const continuous_norm)
    have hcont : ContinuousOn (fun v : ℝ × ℝ ↦ ‖planarCubicMap at_ bt ct dt v‖) K :=
      (continuous_norm.comp (contDiff_planarCubicMap at_ bt ct dt).continuous).continuousOn
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hK_comp.exists_isMinOn hK hcont
    have hv₀_ne : v₀ ≠ (0, 0) := fun h0 ↦ by
      have hz : r_W ≤ ‖v₀‖ := hv₀_mem.2
      rw [h0, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, norm_zero] at hz
      linarith
    have hpos : 0 < ‖planarCubicMap at_ bt ct dt v₀‖ :=
      norm_pos_iff.mpr fun hz ↦ hv₀_ne ((hroot0 v₀).mp hz)
    refine ⟨‖planarCubicMap at_ bt ct dt v₀‖, hpos, fun v hlo hhi ↦ hv₀_min ⟨?_, hlo⟩⟩
    rwa [Metric.mem_closedBall, dist_zero_right]
  · refine ⟨1, zero_lt_one, fun v hlo hhi ↦ False.elim (hK ⟨v, ⟨?_, hlo⟩⟩)⟩
    rwa [Metric.mem_closedBall, dist_zero_right]

/-- Three-branch multiplicity in the negative-discriminant regime: under `IsSimpleResonance`,
`(muCoeff h k₀, nuCoeff h k₀) = (0, 0)`, and `thmFourDiscriminant γ la ω p k₀ h < 0`, for each sign
`σ ∈ {1, -1}` and every sufficiently small `s ≠ 0` (`|s| < δ`), setting `ε = σ * s ^ 2`, there
exist **three** pairwise distinct small solutions `U₀, U₁, U₂` (one $O(|\varepsilon|)$ and two
$\Theta(|\varepsilon|^{1/2})$ with leading profiles determined by `±saddleCubicRoot`), all tending
to `0` as `s → 0`. -/
theorem remark_two_1_con2 (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0))
    (hcon2 : thmFourDiscriminant γ la ω p k₀ h < 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let υ := thmFourUpsilon la ω p k₀
    let abcd := thmFourCoeffs γ la ω p k₀ h
    let w₀ := saddleCubicRoot (σ * abcd.1 / υ) (σ * abcd.2.1 / υ)
      (σ * abcd.2.2.1 / υ) (σ * abcd.2.2.2 / υ)
    ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∃ U₀ U₁ U₂ : ℝ → PeriodicWiener 2,
      U₀ 0 = 0 ∧ U₁ 0 = 0 ∧ U₂ 0 = 0 ∧
      Tendsto U₀ (𝓝[≠] 0) (𝓝 0) ∧ Tendsto U₁ (𝓝[≠] 0) (𝓝 0) ∧ Tendsto U₂ (𝓝[≠] 0) (𝓝 0) ∧
      ∀ s : ℝ, s ≠ 0 → |s| < δ →
        let ε := σ * s ^ 2
        resFullOp γ la ω p h (U₀ s) ε = 0 ∧
        resFullOp γ la ω p h (U₁ s) ε = 0 ∧
        resFullOp γ la ω p h (U₂ s) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U₀ s) ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U₁ s) ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U₂ s) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U₀ s (ω * t + p * n)) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U₁ s (ω * t + p * n)) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U₂ s (ω * t + p * n)) ∧
        ‖U₀ s‖ ≤ C * s ^ 2 ∧
        c * |s| ≤ ‖U₁ s‖ ∧ ‖U₁ s‖ ≤ C * |s| ∧
        c * |s| ≤ ‖U₂ s‖ ∧ ‖U₂ s‖ ≤ C * |s| ∧
        ‖U₁ s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * w₀.1 : ℝ) : ℂ) + ((s * w₀.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 ∧
        ‖U₂ s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((s * (-w₀).1 : ℝ) : ℂ) + ((s * (-w₀).2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 ∧
        U₀ s ≠ U₁ s ∧ U₀ s ≠ U₂ s ∧ U₁ s ≠ U₂ s := by
  intro υ abcd w₁
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hcon1 : thmFourDiscriminant γ la ω p k₀ h ≠ 0 := hcon2.ne
  obtain ⟨δ₀, hδ₀, C₀, hC₀, V₀, hV₀_0, _, hV₀_prop, hV₀_tend⟩ :=
    theorem_four_order_eps γ la ω p h hR hmode hcon1
  have hdet_neg := thmFour_con2_sign hR hcon2 σ hσ_ne
  obtain ⟨δ₁, hδ₁, c₁, hc₁, C₁, hC₁, U₁, hU₁_0, _, hU₁_prop, hU₁_tend⟩ :=
    exists_thm4_sqrt_branch γ la ω p h hR hmode hσ_ne (saddleCubicRoot_ne_zero hdet_neg)
      (planarCubicMap_saddleCubicRoot hdet_neg)
      (isInvertible_fderiv_planarCubicMap_saddleCubicRoot hdet_neg)
  obtain ⟨δ₂, hδ₂, c₂, hc₂, C₂, hC₂, U₂, hU₂_0, _, hU₂_prop, hU₂_tend⟩ :=
    exists_thm4_sqrt_branch γ la ω p h hR hmode hσ_ne (neg_saddleCubicRoot_ne_zero hdet_neg)
      (planarCubicMap_neg_saddleCubicRoot hdet_neg)
      (isInvertible_fderiv_planarCubicMap_neg_saddleCubicRoot hdet_neg)
  let w₂ := -w₁
  have hw12 : w₁ ≠ w₂ := saddleCubicRoot_ne_neg hdet_neg
  have hdiff_pos : 0 < ‖w₁ - w₂‖ := norm_sub_pos_iff.mpr hw12
  let δ := min (min (Real.sqrt (δ₀ / |σ|)) (min δ₁ δ₂))
    (min (min (c₁ / (2 * (C₀ * |σ| + 1))) (c₂ / (2 * (C₀ * |σ| + 1))))
      (‖w₁ - w₂‖ / (2 * (C₁ + C₂ + 1))))
  have hδ_pos : 0 < δ := by positivity
  let c := min c₁ c₂
  let C := max (C₀ * |σ|) (max C₁ C₂)
  let U₀ : ℝ → PeriodicWiener 2 := fun s ↦ V₀ (σ * s ^ 2)
  have hU₀_0 : U₀ 0 = 0 := by simp [U₀, hV₀_0]
  have hU₀_tend : Tendsto U₀ (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ ↦ σ * s ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ mul_ne_zero hσ_ne (pow_ne_zero 2 hs)⟩
      exact (continuous_const.mul (continuous_pow 2)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds |>.trans_eq (by simp)
    exact hV₀_tend.comp ht
  refine ⟨δ, hδ_pos, c, by positivity, C, by positivity, U₀, U₁, U₂, hU₀_0, hU₁_0, hU₂_0,
    hU₀_tend, hU₁_tend, hU₂_tend, fun s hs0 hs_lt ↦ ?_⟩
  have hs_δ0 : |σ * s ^ 2| < δ₀ := by
    have hlt : |s| < Real.sqrt (δ₀ / |σ|) :=
      hs_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hsq : |s| ^ 2 < δ₀ / |σ| := by
      calc |s| ^ 2 < (Real.sqrt (δ₀ / |σ|)) ^ 2 := pow_lt_pow_left₀ hlt (abs_nonneg s) two_ne_zero
        _ = δ₀ / |σ| := Real.sq_sqrt (by positivity)
    rw [abs_mul, abs_pow]
    calc |σ| * |s| ^ 2 < |σ| * (δ₀ / |σ|) := mul_lt_mul_of_pos_left hsq (abs_pos.mpr hσ_ne)
      _ = δ₀ := by field_simp [abs_ne_zero.mpr hσ_ne]
  have hs_δ1 : |s| < δ₁ :=
    hs_lt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hs_δ2 : |s| < δ₂ :=
    hs_lt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hε_ne : σ * s ^ 2 ≠ 0 := mul_ne_zero hσ_ne (pow_ne_zero 2 hs0)
  obtain ⟨h0_sol, h0_tw, h0_lat, h0_bd⟩ := hV₀_prop (σ * s ^ 2) hε_ne hs_δ0
  obtain ⟨h1_sol, h1_tw, h1_lat, h1_lo, h1_hi, h1_as⟩ := hU₁_prop s hs0 hs_δ1
  obtain ⟨h2_sol, h2_tw, h2_lat, h2_lo, h2_hi, h2_as⟩ := hU₂_prop s hs0 hs_δ2
  have h0_sq : ‖U₀ s‖ ≤ (C₀ * |σ|) * s ^ 2 := by
    have h1 : ‖V₀ (σ * s ^ 2)‖ ≤ C₀ * |σ * s ^ 2| := h0_bd
    rw [abs_mul, abs_sq] at h1
    simpa [U₀, mul_assoc] using h1
  have hne01 : U₀ s ≠ U₁ s := by
    refine ne_linear_of_sqrt_bounds hs0 ?_ h0_sq h1_lo
    have hlt : |s| < c₁ / (2 * (C₀ * |σ| + 1)) :=
      hs_lt.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have h1 : (C₀ * |σ| + 1) * |s| < c₁ / 2 := by
      calc (C₀ * |σ| + 1) * |s| < (C₀ * |σ| + 1) * (c₁ / (2 * (C₀ * |σ| + 1))) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = c₁ / 2 := by field_simp [show C₀ * |σ| + 1 ≠ 0 by positivity]
    nlinarith [abs_nonneg s]
  have hne02 : U₀ s ≠ U₂ s := by
    refine ne_linear_of_sqrt_bounds hs0 ?_ h0_sq h2_lo
    have hlt : |s| < c₂ / (2 * (C₀ * |σ| + 1)) :=
      hs_lt.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have h1 : (C₀ * |σ| + 1) * |s| < c₂ / 2 := by
      calc (C₀ * |σ| + 1) * |s| < (C₀ * |σ| + 1) * (c₂ / (2 * (C₀ * |σ| + 1))) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = c₂ / 2 := by field_simp [show C₀ * |σ| + 1 ≠ 0 by positivity]
    nlinarith [abs_nonneg s]
  have hne12 : U₁ s ≠ U₂ s := by
    refine ne_of_pairMode_asymp hR hs0 ?_ h1_as h2_as
    have hlt : |s| < ‖w₁ - w₂‖ / (2 * (C₁ + C₂ + 1)) :=
      hs_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : (C₁ + C₂ + 1) * |s| < ‖w₁ - w₂‖ / 2 := by
      calc (C₁ + C₂ + 1) * |s| < (C₁ + C₂ + 1) * (‖w₁ - w₂‖ / (2 * (C₁ + C₂ + 1))) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ‖w₁ - w₂‖ / 2 := by field_simp [show C₁ + C₂ + 1 ≠ 0 by positivity]
    nlinarith [abs_nonneg s]
  have hC0 : C₀ * |σ| ≤ C := le_max_left _ _
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨h0_sol, h1_sol, h2_sol, h0_tw, h1_tw, h2_tw, h0_lat, h1_lat, h2_lat,
    h0_sq.trans (mul_le_mul_of_nonneg_right hC0 (sq_nonneg s)),
    (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (abs_nonneg s)).trans h1_lo,
    h1_hi.trans (mul_le_mul_of_nonneg_right hC1 (abs_nonneg s)),
    (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (abs_nonneg s)).trans h2_lo,
    h2_hi.trans (mul_le_mul_of_nonneg_right hC2 (abs_nonneg s)),
    h1_as.trans (mul_le_mul_of_nonneg_right hC1 (sq_nonneg s)),
    h2_as.trans (mul_le_mul_of_nonneg_right hC2 (sq_nonneg s)),
    hne01, hne02, hne12⟩

private theorem unique_linear_branch_in_sqrt_ball (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0))
    (hcon1 : thmFourDiscriminant γ la ω p k₀ h ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hpos1 : 0 < (σ * (thmFourCoeffs γ la ω p k₀ h).1 / thmFourUpsilon la ω p k₀) *
        (σ * (thmFourCoeffs γ la ω p k₀ h).2.2.2 / thmFourUpsilon la ω p k₀) -
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.1 / thmFourUpsilon la ω p k₀) *
        (σ * (thmFourCoeffs γ la ω p k₀ h).2.2.1 / thmFourUpsilon la ω p k₀))
    (hroot0 : ∀ w : ℝ × ℝ, planarCubicMap
      (σ * (thmFourCoeffs γ la ω p k₀ h).1 / thmFourUpsilon la ω p k₀)
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.1 / thmFourUpsilon la ω p k₀)
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.2.1 / thmFourUpsilon la ω p k₀)
      (σ * (thmFourCoeffs γ la ω p k₀ h).2.2.2 / thmFourUpsilon la ω p k₀) w = (0, 0) ↔
      w = (0, 0)) :
    let w_lin := thmFourFirstOrderRoot γ la ω p k₀ h
    ∃ δ₀ > 0, ∃ C₀ > 0, ∃ V₀ : ℝ → PeriodicWiener 2,
      V₀ 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) V₀ 0 ∧
      (∀ ε : ℝ, ε ≠ 0 → |ε| < δ₀ →
        resFullOp γ la ω p h (V₀ ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (V₀ ε) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ V₀ ε (ω * t + p * n)) ∧
        ‖V₀ ε‖ ≤ C₀ * |ε| ∧
        ‖V₀ ε - ε • (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          ((w_lin.1 : ℂ) + (w_lin.2 : ℂ) * Complex.I) + resRightInvCLM hR h)‖ ≤ C₀ * ε ^ 2) ∧
      Tendsto V₀ (𝓝[≠] 0) (𝓝 0) ∧
      ∀ M > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ → ∀ U : PeriodicWiener 2, ‖U‖ ≤ M * |s| →
        (IsTravellingWaveSolution ((σ * s ^ 2) * γ) la ω p ((σ * s ^ 2) • h) U ↔
          U = V₀ (σ * s ^ 2)) := by
  intro w_lin
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨δ₀, hδ₀, C₀, hC₀, V₀, hV₀_0, hV₀_cd, hV₀_prop, hV₀_tend⟩ :=
    theorem_four_first_order_expansion γ la ω p h hR hmode hcon1
  refine ⟨δ₀, hδ₀, C₀, hC₀, V₀, hV₀_0, hV₀_cd, hV₀_prop, hV₀_tend, fun M hM ↦ ?_⟩
  let υ := thmFourUpsilon la ω p k₀
  have hυ : υ ≠ 0 := by rw [show υ = _ from thmFourUpsilon_def _ _ _ _]; exact upsilon_ne_zero hR
  let abcd := thmFourCoeffs γ la ω p k₀ h
  let at_ := σ * abcd.1 / υ; let bt := σ * abcd.2.1 / υ
  let ct := σ * abcd.2.2.1 / υ; let dt := σ * abcd.2.2.2 / υ
  let G := planarCubicMap at_ bt ct dt
  let Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ (1 / υ) • bifurcationMap γ la ω p h hR q
  have hΦ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Φ ((0, 0), 0) :=
    ((contDiffAt_bifurcationMap γ la ω p h hR).of_le le_top).const_smul (1 / υ)
  have hG : ContDiff ℝ (⊤ : WithTop ℕ∞) G := contDiff_planarCubicMap _ _ _ _
  obtain ⟨W, hW_open, h0_W, δ_W, hδ_W, _, _, _, _, w_z, _, _, _, huniq_W, _⟩ :=
    exists_analytic_branch_of_rescaled_jet (σ := σ) hΦ hG (by omega : 1 ≤ 3) (by omega : 1 ≤ 2)
      (thm4_sqrt_jet_remainder γ la ω p h hR hmode σ (0, 0)) (planarCubicMap_zero at_ bt ct dt)
      (isInvertible_fderiv_planarCubicMap_zero hpos1.ne')
  obtain ⟨r_W, hr_W, hr_W_sub⟩ := Metric.isOpen_iff.mp hW_open (0, 0) h0_W
  obtain ⟨r_ls, hr_ls, hdecomp⟩ := decompose_small_solution_ls γ la ω p h hR
  obtain ⟨η, hη, hG_ann⟩ := exists_annulus_planarCubic_lower_bound hroot0 hr_W (M := M)
  obtain ⟨δ_jet, hδ_jet, C_jet, hC_jet, hjet_M⟩ :=
    thm4_sqrt_jet_remainder_closedBall γ la ω p h hR hmode σ M hM.le
  let δ_a := min 1 (min (min (Real.sqrt δ₀) δ_W) (min δ_jet (Real.sqrt r_ls)))
  let δ_b := min (min (r_ls / (M + 1)) (r_ls / (C₀ + 1)))
    (min (r_W / (C₀ + 1)) (η / (C_jet + 1)))
  let δ := min δ_a δ_b
  refine ⟨δ, by positivity, fun s hs0 hs_lt U hU_bd ↦ ?_⟩
  have hs_pos : 0 < |s| := abs_pos.mpr hs0
  have hs_a0 : |s| < δ_a := hs_lt.trans_le (min_le_left _ _)
  have hs1 : |s| < 1 := hs_a0.trans_le (min_le_left _ _)
  have hs_a : |s| < min (min (Real.sqrt δ₀) δ_W) (min δ_jet (Real.sqrt r_ls)) :=
    hs_a0.trans_le (min_le_right _ _)
  have hs_b : |s| < δ_b := hs_lt.trans_le (min_le_right _ _)
  have hε_abs : |σ * s ^ 2| = s ^ 2 := by rw [abs_mul, hσ_abs, one_mul, abs_sq]
  have hε_ne : σ * s ^ 2 ≠ 0 := mul_ne_zero hσ_ne (pow_ne_zero 2 hs0)
  have hε_δ0 : |σ * s ^ 2| < δ₀ := by
    have hlt : |s| < Real.sqrt δ₀ := hs_a.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    rw [hε_abs, ← sq_abs]
    exact (pow_lt_pow_left₀ hlt (abs_nonneg s) two_ne_zero).trans_eq (Real.sq_sqrt hδ₀.le)
  have hε_rls : |σ * s ^ 2| < r_ls := by
    have hlt : |s| < Real.sqrt r_ls := hs_a.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [hε_abs, ← sq_abs]
    exact (pow_lt_pow_left₀ hlt (abs_nonneg s) two_ne_zero).trans_eq (Real.sq_sqrt hr_ls.le)
  obtain ⟨hV_full, hV_tw, _, hV_norm, _⟩ := hV₀_prop (σ * s ^ 2) hε_ne hε_δ0
  refine ⟨fun hU_tw ↦ ?_, fun hU_eq ↦ hU_eq ▸ hV_tw⟩
  have hU_full : resFullOp γ la ω p h U (σ * s ^ 2) = 0 :=
    (resFullOp_eq_zero_iff_isTravellingWaveSolution γ la ω p h U (σ * s ^ 2)).mpr hU_tw
  have hU_rls : ‖U‖ < r_ls := by
    have hlt : |s| < r_ls / (M + 1) := hs_b.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h1 := mul_lt_mul_of_pos_left hlt (by positivity : 0 < M + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    nlinarith [hU_bd, hs_pos]
  have hV_rls : ‖V₀ (σ * s ^ 2)‖ < r_ls := by
    have hlt : |s| < r_ls / (C₀ + 1) := hs_b.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h1 := mul_lt_mul_of_pos_left hlt (by positivity : 0 < C₀ + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    have hV_norm' : ‖V₀ (σ * s ^ 2)‖ ≤ C₀ * (|s| * |s|) :=
      hV_norm.trans_eq (by rw [hε_abs, ← sq_abs, sq])
    have h2 : C₀ * (|s| * |s|) ≤ C₀ * |s| := by
      have hmul := mul_le_mul_of_nonneg_left hs1.le (mul_nonneg hC₀.le hs_pos.le)
      linarith [show C₀ * |s| * |s| = C₀ * (|s| * |s|) by ring,
        show C₀ * |s| * 1 = C₀ * |s| by ring]
    linarith [hV_norm', h1, h2, hs_pos]
  obtain ⟨hU_tot, hU_bif⟩ := hdecomp hU_rls hε_rls hU_full
  obtain ⟨hV_tot, hV_bif⟩ := hdecomp hV_rls hε_rls hV_full
  let vU : ℝ × ℝ := ((PeriodicWiener.coeff U k₀).re / s, (PeriodicWiener.coeff U k₀).im / s)
  let vV : ℝ × ℝ := ((PeriodicWiener.coeff (V₀ (σ * s ^ 2)) k₀).re / s,
    (PeriodicWiener.coeff (V₀ (σ * s ^ 2)) k₀).im / s)
  have hscale_eq : ∀ u : PeriodicWiener 2,
      (s * ((PeriodicWiener.coeff u k₀).re / s), s * ((PeriodicWiener.coeff u k₀).im / s)) =
      ((PeriodicWiener.coeff u k₀).re, (PeriodicWiener.coeff u k₀).im) := fun u ↦
    Prod.ext (mul_div_cancel₀ _ hs0) (mul_div_cancel₀ _ hs0)
  have hcoeff_norm_le : ∀ u : PeriodicWiener 2,
      ‖((PeriodicWiener.coeff u k₀).re, (PeriodicWiener.coeff u k₀).im)‖ ≤ ‖u‖ := fun u ↦
    (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans
      (PeriodicWiener.norm_coeff_le u k₀)
  have hvU_M : ‖vU‖ ≤ M := by
    have hsm : ‖s • vU‖ = |s| * ‖vU‖ := by rw [norm_smul, Real.norm_eq_abs]
    have heq : s • vU = ((PeriodicWiener.coeff U k₀).re, (PeriodicWiener.coeff U k₀).im) :=
      hscale_eq U
    have hle : |s| * ‖vU‖ ≤ M * |s| := by
      rw [← hsm, heq]; exact (hcoeff_norm_le U).trans hU_bd
    exact le_of_mul_le_mul_right (by linarith) hs_pos
  have hΦ_U : Φ ((s * vU.1, s * vU.2), σ * s ^ 2) = (0, 0) := by
    dsimp only [Φ, vU]; rw [hscale_eq U, hU_bif]; simp
  have hΦ_V : Φ ((s * vV.1, s * vV.2), σ * s ^ 2) = (0, 0) := by
    dsimp only [Φ, vV]; rw [hscale_eq (V₀ (σ * s ^ 2)), hV_bif]; simp
  have hvU_rW : ‖vU‖ < r_W := by
    by_contra hnot_lt
    have hge_rW : r_W ≤ ‖vU‖ := not_lt.mp hnot_lt
    have hG_ge : η ≤ ‖G vU‖ := hG_ann vU hge_rW hvU_M
    have hs_jet : |s| < δ_jet := hs_a.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hrem : ‖Φ ((s * vU.1, s * vU.2), σ * s ^ 2) - s ^ 3 • G vU‖ ≤
        C_jet * |s| ^ (3 + 1) := hjet_M vU hvU_M s hs_jet
    rw [hΦ_U, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, zero_sub, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_pow] at hrem
    have hs_η : |s| < η / (C_jet + 1) :=
      hs_b.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h1 := mul_lt_mul_of_pos_left hs_η (by positivity : 0 < C_jet + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    have hpow3 : 0 < |s| ^ 3 := pow_pos hs_pos 3
    have hlt_pow : C_jet * |s| ^ (3 + 1) < η * |s| ^ 3 := by
      rw [pow_succ, ← mul_assoc, mul_comm C_jet, mul_assoc]
      have h2 : C_jet * |s| < η := by nlinarith [hs_pos]
      nlinarith [hpow3]
    have hge_pow : η * |s| ^ 3 ≤ |s| ^ 3 * ‖G vU‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hG_ge hpow3.le
    linarith
  have hvV_rW : ‖vV‖ < r_W := by
    have hsm : |s| * ‖vV‖ ≤ C₀ * s ^ 2 := by
      have h1 : ‖s • vV‖ = |s| * ‖vV‖ := by rw [norm_smul, Real.norm_eq_abs]
      have heq : s • vV =
          ((PeriodicWiener.coeff (V₀ (σ * s ^ 2)) k₀).re,
            (PeriodicWiener.coeff (V₀ (σ * s ^ 2)) k₀).im) :=
        hscale_eq (V₀ (σ * s ^ 2))
      rw [← h1, heq]
      exact (hcoeff_norm_le _).trans (by rwa [hε_abs] at hV_norm)
    have hvV_le : ‖vV‖ ≤ C₀ * |s| := by
      rw [← sq_abs, sq] at hsm
      exact le_of_mul_le_mul_left (by linarith) hs_pos
    have hs_rW : |s| < r_W / (C₀ + 1) :=
      hs_b.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h1 := mul_lt_mul_of_pos_left hs_rW (by positivity : 0 < C₀ + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    nlinarith [hs_pos]
  have hvU_W : vU ∈ W := hr_W_sub <| by
    rw [Metric.mem_ball, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
    exact hvU_rW
  have hvV_W : vV ∈ W := hr_W_sub <| by
    rw [Metric.mem_ball, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
    exact hvV_rW
  have hs_δW : |s| < δ_W := hs_a.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hvU_eq : vU = w_z s := (huniq_W s hs_δW vU hvU_W hs0).mp hΦ_U
  have hvV_eq : vV = w_z s := (huniq_W s hs_δW vV hvV_W hs0).mp hΦ_V
  have hcoeff_eq : ((PeriodicWiener.coeff U k₀).re, (PeriodicWiener.coeff U k₀).im) =
      ((PeriodicWiener.coeff (V₀ (σ * s ^ 2)) k₀).re,
        (PeriodicWiener.coeff (V₀ (σ * s ^ 2)) k₀).im) := by
    rw [← hscale_eq U, ← hscale_eq (V₀ (σ * s ^ 2))]
    exact congrArg (fun v : ℝ × ℝ ↦ (s * v.1, s * v.2)) (hvU_eq.trans hvV_eq.symm)
  rw [hU_tot, hV_tot, hcoeff_eq]

/-- Five-branch / single-branch dichotomy in the positive-discriminant regime: under
`IsSimpleResonance`, `(muCoeff h k₀, nuCoeff h k₀) = (0, 0)`,
`thmFourDiscriminant γ la ω p k₀ h > 0`, and
`4 * (μ_{2k₀}^2 + ν_{2k₀}^2) / δ_{2k₀}^2 > γ^2 ω^2 k₀^2`, for each sign `σ ∈ {1, -1}`:
1. If `σ * muCoeff h 0 / thmFourUpsilon la ω p k₀ < 0`, there exist **five** pairwise distinct
   small solutions `U₀, U₁, U₂, U₃, U₄` (one $O(|\varepsilon|)$ with explicit first-order
   expansion and four $\Theta(|\varepsilon|^{1/2})$ with leading profiles `fourCubicRoot1`..`4`)
   for `ε = σ * s ^ 2` (`0 < |s| < δ`), tending to `0` as `s → 0`.
2. If `0 ≤ σ * muCoeff h 0 / thmFourUpsilon la ω p k₀`, `(0, 0)` is the unique root of
   `planarCubicMap` in `ℝ × ℝ`, no $\Theta(|\varepsilon|^{1/2})$ solution exists, and the
   real-analytic $O(|\varepsilon|)$ branch `V₀` is the unique travelling-wave solution in every
   ball `‖U‖ ≤ M * |s|` for sufficiently small `0 < |s| < δ`. -/
theorem remark_two_1_con3 (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0))
    (hdet_pos : 0 < thmFourDiscriminant γ la ω p k₀ h)
    (hcon3 : 4 * (muCoeff h (2 * k₀) ^ 2 + nuCoeff h (2 * k₀) ^ 2) /
      resMultiplier la ω p (2 * k₀) ^ 2 > γ ^ 2 * ω ^ 2 * (k₀ : ℝ) ^ 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let υ := thmFourUpsilon la ω p k₀
    let abcd := thmFourCoeffs γ la ω p k₀ h
    let at_ := σ * abcd.1 / υ; let bt := σ * abcd.2.1 / υ
    let ct := σ * abcd.2.2.1 / υ; let dt := σ * abcd.2.2.2 / υ
    let w_lin := thmFourFirstOrderRoot γ la ω p k₀ h
    let w₁ := fourCubicRoot1 at_ bt ct dt; let w₂ := fourCubicRoot2 at_ bt ct dt
    let w₃ := fourCubicRoot3 at_ bt ct dt; let w₄ := fourCubicRoot4 at_ bt ct dt
    (σ * muCoeff h 0 / υ < 0 →
      ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∃ U₀ U₁ U₂ U₃ U₄ : ℝ → PeriodicWiener 2,
        U₀ 0 = 0 ∧ U₁ 0 = 0 ∧ U₂ 0 = 0 ∧ U₃ 0 = 0 ∧ U₄ 0 = 0 ∧
        Tendsto U₀ (𝓝[≠] 0) (𝓝 0) ∧ Tendsto U₁ (𝓝[≠] 0) (𝓝 0) ∧
        Tendsto U₂ (𝓝[≠] 0) (𝓝 0) ∧ Tendsto U₃ (𝓝[≠] 0) (𝓝 0) ∧
        Tendsto U₄ (𝓝[≠] 0) (𝓝 0) ∧
        ∀ s : ℝ, s ≠ 0 → |s| < δ →
          let ε := σ * s ^ 2
          resFullOp γ la ω p h (U₀ s) ε = 0 ∧ resFullOp γ la ω p h (U₁ s) ε = 0 ∧
          resFullOp γ la ω p h (U₂ s) ε = 0 ∧ resFullOp γ la ω p h (U₃ s) ε = 0 ∧
          resFullOp γ la ω p h (U₄ s) ε = 0 ∧
          IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U₀ s) ∧
          IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U₁ s) ∧
          IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U₂ s) ∧
          IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U₃ s) ∧
          IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U₄ s) ∧
          IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U₀ s (ω * t + p * n)) ∧
          IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U₁ s (ω * t + p * n)) ∧
          IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U₂ s (ω * t + p * n)) ∧
          IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U₃ s (ω * t + p * n)) ∧
          IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U₄ s (ω * t + p * n)) ∧
          ‖U₀ s‖ ≤ C * s ^ 2 ∧
          ‖U₀ s - ε • (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            ((w_lin.1 : ℂ) + (w_lin.2 : ℂ) * Complex.I) + resRightInvCLM hR h)‖ ≤ C * s ^ 4 ∧
          c * |s| ≤ ‖U₁ s‖ ∧ ‖U₁ s‖ ≤ C * |s| ∧
          c * |s| ≤ ‖U₂ s‖ ∧ ‖U₂ s‖ ≤ C * |s| ∧
          c * |s| ≤ ‖U₃ s‖ ∧ ‖U₃ s‖ ≤ C * |s| ∧
          c * |s| ≤ ‖U₄ s‖ ∧ ‖U₄ s‖ ≤ C * |s| ∧
          ‖U₁ s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₁.1 : ℝ) : ℂ) + ((s * w₁.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 ∧
          ‖U₂ s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₂.1 : ℝ) : ℂ) + ((s * w₂.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 ∧
          ‖U₃ s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₃.1 : ℝ) : ℂ) + ((s * w₃.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 ∧
          ‖U₄ s - PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((s * w₄.1 : ℝ) : ℂ) + ((s * w₄.2 : ℝ) : ℂ) * Complex.I)‖ ≤ C * s ^ 2 ∧
          U₀ s ≠ U₁ s ∧ U₀ s ≠ U₂ s ∧ U₀ s ≠ U₃ s ∧ U₀ s ≠ U₄ s ∧
          U₁ s ≠ U₂ s ∧ U₁ s ≠ U₃ s ∧ U₁ s ≠ U₄ s ∧
          U₂ s ≠ U₃ s ∧ U₂ s ≠ U₄ s ∧ U₃ s ≠ U₄ s) ∧
    (0 ≤ σ * muCoeff h 0 / υ →
      (∀ w : ℝ × ℝ, planarCubicMap at_ bt ct dt w = (0, 0) ↔ w = (0, 0)) ∧
      ∃ δ₀ > 0, ∃ C₀ > 0, ∃ V₀ : ℝ → PeriodicWiener 2,
        V₀ 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) V₀ 0 ∧
        (∀ ε : ℝ, ε ≠ 0 → |ε| < δ₀ →
          resFullOp γ la ω p h (V₀ ε) ε = 0 ∧
          IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (V₀ ε) ∧
          IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ V₀ ε (ω * t + p * n)) ∧
          ‖V₀ ε‖ ≤ C₀ * |ε| ∧
          ‖V₀ ε - ε • (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            ((w_lin.1 : ℂ) + (w_lin.2 : ℂ) * Complex.I) + resRightInvCLM hR h)‖ ≤ C₀ * ε ^ 2) ∧
        Tendsto V₀ (𝓝[≠] 0) (𝓝 0) ∧
        ∀ M > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ → ∀ U : PeriodicWiener 2, ‖U‖ ≤ M * |s| →
          (IsTravellingWaveSolution ((σ * s ^ 2) * γ) la ω p ((σ * s ^ 2) • h) U ↔
            U = V₀ (σ * s ^ 2))) := by
  intro υ abcd at_ bt ct dt w_lin w₁ w₂ w₃ w₄
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcon1 : thmFourDiscriminant γ la ω p k₀ h ≠ 0 := hdet_pos.ne'
  obtain ⟨hpos1, hpos2, htr_lt, htr_ge⟩ := thmFour_con3_signs hR hcon3 hdet_pos hσ_ne
  refine ⟨fun hmu_neg ↦ ?_, fun hmu_nonneg ↦ ?_⟩
  · obtain ⟨δ₀, hδ₀, C₀, hC₀, V₀, hV₀_0, _, hV₀_prop, hV₀_tend⟩ :=
      theorem_four_first_order_expansion γ la ω p h hR hmode hcon1
    obtain ⟨_, _, hw1_ne, hw2_ne, hw3_ne, hw4_ne, hw12, hw13, hw14, hw23, hw24, hw34,
      hr1, hr2, hr3, hr4, _, _, _, _, hi1, hi2, hi3, hi4, _⟩ :=
      fourCubicRoots_spec hpos1 hpos2 (htr_lt.mpr hmu_neg)
    obtain ⟨δ₁, hδ₁, c₁, _, C₁, _, U₁, hU₁_0, _, hU₁_prop, hU₁_tend⟩ :=
      exists_thm4_sqrt_branch γ la ω p h hR hmode hσ_ne hw1_ne hr1 hi1
    obtain ⟨δ₂, hδ₂, c₂, _, C₂, _, U₂, hU₂_0, _, hU₂_prop, hU₂_tend⟩ :=
      exists_thm4_sqrt_branch γ la ω p h hR hmode hσ_ne hw2_ne hr2 hi2
    obtain ⟨δ₃, hδ₃, c₃, _, C₃, _, U₃, hU₃_0, _, hU₃_prop, hU₃_tend⟩ :=
      exists_thm4_sqrt_branch γ la ω p h hR hmode hσ_ne hw3_ne hr3 hi3
    obtain ⟨δ₄, hδ₄, c₄, _, C₄, _, U₄, hU₄_0, _, hU₄_prop, hU₄_tend⟩ :=
      exists_thm4_sqrt_branch γ la ω p h hR hmode hσ_ne hw4_ne hr4 hi4
    have hpos12 : 0 < ‖w₁ - w₂‖ := norm_sub_pos_iff.mpr hw12
    have hpos13 : 0 < ‖w₁ - w₃‖ := norm_sub_pos_iff.mpr hw13
    have hpos14 : 0 < ‖w₁ - w₄‖ := norm_sub_pos_iff.mpr hw14
    have hpos23 : 0 < ‖w₂ - w₃‖ := norm_sub_pos_iff.mpr hw23
    have hpos24 : 0 < ‖w₂ - w₄‖ := norm_sub_pos_iff.mpr hw24
    have hpos34 : 0 < ‖w₃ - w₄‖ := norm_sub_pos_iff.mpr hw34
    let d_min := min (min (min ‖w₁ - w₂‖ ‖w₁ - w₃‖) (min ‖w₁ - w₄‖ ‖w₂ - w₃‖))
      (min ‖w₂ - w₄‖ ‖w₃ - w₄‖)
    have hd_pos : 0 < d_min := by positivity
    let c_min := min (min c₁ c₂) (min c₃ c₄)
    have hc_pos : 0 < c_min := by positivity
    let C_max := max (max C₁ C₂) (max C₃ C₄)
    let C := max (C₀ * |σ|) C_max
    let δ_dom := min (Real.sqrt (δ₀ / |σ|)) (min (min δ₁ δ₂) (min δ₃ δ₄))
    let δ := min δ_dom (min (c_min / (2 * (C₀ * |σ| + 1))) (d_min / (2 * (2 * C_max + 1))))
    have hδ_pos : 0 < δ := by positivity
    let U₀ : ℝ → PeriodicWiener 2 := fun s ↦ V₀ (σ * s ^ 2)
    have hU₀_0 : U₀ 0 = 0 := by simp [U₀, hV₀_0]
    have hU₀_tend : Tendsto U₀ (𝓝[≠] 0) (𝓝 0) := by
      have ht : Tendsto (fun s : ℝ ↦ σ * s ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ mul_ne_zero hσ_ne (pow_ne_zero 2 hs)⟩
        exact (continuous_const.mul (continuous_pow 2)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp)
      exact hV₀_tend.comp ht
    refine ⟨δ, hδ_pos, c_min, hc_pos, C, by positivity, U₀, U₁, U₂, U₃, U₄,
      hU₀_0, hU₁_0, hU₂_0, hU₃_0, hU₄_0, hU₀_tend, hU₁_tend, hU₂_tend, hU₃_tend, hU₄_tend,
      fun s hs0 hs_lt ↦ ?_⟩
    have hs_dom : |s| < δ_dom := hs_lt.trans_le (min_le_left _ _)
    have hs_δ0 : |σ * s ^ 2| < δ₀ := by
      have hlt : |s| < Real.sqrt (δ₀ / |σ|) := hs_dom.trans_le (min_le_left _ _)
      have hsq : |s| ^ 2 < δ₀ / |σ| := by
        calc |s| ^ 2 < (Real.sqrt (δ₀ / |σ|)) ^ 2 := pow_lt_pow_left₀ hlt (abs_nonneg s) two_ne_zero
          _ = δ₀ / |σ| := Real.sq_sqrt (by positivity)
      rw [abs_mul, abs_pow]
      calc |σ| * |s| ^ 2 < |σ| * (δ₀ / |σ|) := mul_lt_mul_of_pos_left hsq (abs_pos.mpr hσ_ne)
        _ = δ₀ := by field_simp [abs_ne_zero.mpr hσ_ne]
    have hs_δ1 : |s| < δ₁ :=
      hs_dom.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hs_δ2 : |s| < δ₂ :=
      hs_dom.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hs_δ3 : |s| < δ₃ :=
      hs_dom.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hs_δ4 : |s| < δ₄ :=
      hs_dom.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hε_ne : σ * s ^ 2 ≠ 0 := mul_ne_zero hσ_ne (pow_ne_zero 2 hs0)
    obtain ⟨h0_sol, h0_tw, h0_lat, h0_bd, h0_as⟩ := hV₀_prop (σ * s ^ 2) hε_ne hs_δ0
    obtain ⟨h1_sol, h1_tw, h1_lat, h1_lo, h1_hi, h1_as⟩ := hU₁_prop s hs0 hs_δ1
    obtain ⟨h2_sol, h2_tw, h2_lat, h2_lo, h2_hi, h2_as⟩ := hU₂_prop s hs0 hs_δ2
    obtain ⟨h3_sol, h3_tw, h3_lat, h3_lo, h3_hi, h3_as⟩ := hU₃_prop s hs0 hs_δ3
    obtain ⟨h4_sol, h4_tw, h4_lat, h4_lo, h4_hi, h4_as⟩ := hU₄_prop s hs0 hs_δ4
    have h0_sq : ‖U₀ s‖ ≤ (C₀ * |σ|) * s ^ 2 := by
      have h1 : ‖V₀ (σ * s ^ 2)‖ ≤ C₀ * |σ * s ^ 2| := h0_bd
      rw [abs_mul, abs_sq] at h1
      simpa [U₀, mul_assoc] using h1
    have h0_as_s4 : ‖U₀ s - (σ * s ^ 2) • (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        ((w_lin.1 : ℂ) + (w_lin.2 : ℂ) * Complex.I) + resRightInvCLM hR h)‖ ≤ C * s ^ 4 := by
      have h1 : (σ * s ^ 2) ^ 2 = s ^ 4 := by linear_combination s ^ 4 * hσ_sq
      have hC0_le : C₀ ≤ C := by
        have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        calc C₀ = C₀ * |σ| := by rw [hσ1, mul_one]
          _ ≤ C := le_max_left _ _
      exact h0_as.trans ((h1 ▸ mul_le_mul_of_nonneg_right hC0_le (by positivity)))
    have h_lin_sep : ∀ {c' : ℝ}, c_min ≤ c' → (C₀ * |σ|) * |s| < c' := by
      intro c' hcc
      have hlt : |s| < c_min / (2 * (C₀ * |σ| + 1)) :=
        hs_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h1 : (C₀ * |σ| + 1) * |s| < c_min / 2 := by
        calc (C₀ * |σ| + 1) * |s| < (C₀ * |σ| + 1) * (c_min / (2 * (C₀ * |σ| + 1))) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = c_min / 2 := by field_simp [show C₀ * |σ| + 1 ≠ 0 by positivity]
      have h2 : (C₀ * |σ|) * |s| ≤ (C₀ * |σ| + 1) * |s| := by
        have : C₀ * |σ| ≤ C₀ * |σ| + 1 := by linarith
        exact mul_le_mul_of_nonneg_right this (abs_nonneg s)
      linarith
    have h_pair_sep : ∀ {Ca Cb d' : ℝ}, Ca ≤ C_max → Cb ≤ C_max → d_min ≤ d' →
        (Ca + Cb) * |s| < d' := by
      intro Ca Cb d' hCa hCb hdd
      have hlt : |s| < d_min / (2 * (2 * C_max + 1)) :=
        hs_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : (2 * C_max + 1) * |s| < d_min / 2 := by
        calc (2 * C_max + 1) * |s| < (2 * C_max + 1) * (d_min / (2 * (2 * C_max + 1))) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = d_min / 2 := by field_simp [show 2 * C_max + 1 ≠ 0 by positivity]
      have hsum : Ca + Cb ≤ 2 * C_max + 1 := by linarith
      have h2 : (Ca + Cb) * |s| ≤ (2 * C_max + 1) * |s| :=
        mul_le_mul_of_nonneg_right hsum (abs_nonneg s)
      linarith
    have hc1' : c_min ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hc2' : c_min ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hc3' : c_min ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
    have hc4' : c_min ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
    have hC1' : C₁ ≤ C_max := (le_max_left _ _).trans (le_max_left _ _)
    have hC2' : C₂ ≤ C_max := (le_max_right _ _).trans (le_max_left _ _)
    have hC3' : C₃ ≤ C_max := (le_max_left _ _).trans (le_max_right _ _)
    have hC4' : C₄ ≤ C_max := (le_max_right _ _).trans (le_max_right _ _)
    have hCmax : C_max ≤ C := le_max_right _ _
    exact ⟨h0_sol, h1_sol, h2_sol, h3_sol, h4_sol,
      h0_tw, h1_tw, h2_tw, h3_tw, h4_tw,
      h0_lat, h1_lat, h2_lat, h3_lat, h4_lat,
      h0_sq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s)),
      h0_as_s4,
      (mul_le_mul_of_nonneg_right hc1' (abs_nonneg s)).trans h1_lo,
      h1_hi.trans (mul_le_mul_of_nonneg_right (hC1'.trans hCmax) (abs_nonneg s)),
      (mul_le_mul_of_nonneg_right hc2' (abs_nonneg s)).trans h2_lo,
      h2_hi.trans (mul_le_mul_of_nonneg_right (hC2'.trans hCmax) (abs_nonneg s)),
      (mul_le_mul_of_nonneg_right hc3' (abs_nonneg s)).trans h3_lo,
      h3_hi.trans (mul_le_mul_of_nonneg_right (hC3'.trans hCmax) (abs_nonneg s)),
      (mul_le_mul_of_nonneg_right hc4' (abs_nonneg s)).trans h4_lo,
      h4_hi.trans (mul_le_mul_of_nonneg_right (hC4'.trans hCmax) (abs_nonneg s)),
      h1_as.trans (mul_le_mul_of_nonneg_right (hC1'.trans hCmax) (sq_nonneg s)),
      h2_as.trans (mul_le_mul_of_nonneg_right (hC2'.trans hCmax) (sq_nonneg s)),
      h3_as.trans (mul_le_mul_of_nonneg_right (hC3'.trans hCmax) (sq_nonneg s)),
      h4_as.trans (mul_le_mul_of_nonneg_right (hC4'.trans hCmax) (sq_nonneg s)),
      ne_linear_of_sqrt_bounds hs0 (h_lin_sep hc1') h0_sq h1_lo,
      ne_linear_of_sqrt_bounds hs0 (h_lin_sep hc2') h0_sq h2_lo,
      ne_linear_of_sqrt_bounds hs0 (h_lin_sep hc3') h0_sq h3_lo,
      ne_linear_of_sqrt_bounds hs0 (h_lin_sep hc4') h0_sq h4_lo,
      ne_of_pairMode_asymp hR hs0 (h_pair_sep hC1' hC2'
        (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))) h1_as h2_as,
      ne_of_pairMode_asymp hR hs0 (h_pair_sep hC1' hC3'
        (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))) h1_as h3_as,
      ne_of_pairMode_asymp hR hs0 (h_pair_sep hC1' hC4'
        (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))) h1_as h4_as,
      ne_of_pairMode_asymp hR hs0 (h_pair_sep hC2' hC3'
        (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))) h2_as h3_as,
      ne_of_pairMode_asymp hR hs0 (h_pair_sep hC2' hC4'
        ((min_le_right _ _).trans (min_le_left _ _))) h2_as h4_as,
      ne_of_pairMode_asymp hR hs0 (h_pair_sep hC3' hC4'
        ((min_le_right _ _).trans (min_le_right _ _))) h3_as h4_as⟩
  · have hroot0 : ∀ w : ℝ × ℝ, planarCubicMap at_ bt ct dt w = (0, 0) ↔ w = (0, 0) :=
      planarCubicMap_eq_zero_iff_of_det_pos_trace_nonneg hpos1 (htr_ge.mpr hmu_nonneg)
    exact ⟨hroot0, unique_linear_branch_in_sqrt_ball γ la ω p h hR hmode hcon1 hσ hpos1 hroot0⟩

/-- Counterexample witness for the unscaled upper bound `< 4 * μ₀ ^ 2`: taking
`δ₂ = 1 / 2`, `μ₀ = 2`, `γ ω k₀ = 2`, `μ_{2k₀} = 1 / 4`, `ν_{2k₀} = 0`, `υ = 2` (`σ = -1`,
so `σ * μ₀ / υ = -1 < 0`), the literal unscaled condition
`0 < δ₂^2 * (4 * μ₀^2 + (γ ω k₀)^2) - 4 * (μ_{2k₀}^2 + ν_{2k₀}^2) < 4 * μ₀^2` holds
(`0 < 19 / 4 < 16`), yet the normalized slope discriminant `(at_ - dt)^2 + 4 * bt * ct = -3 < 0`
and `planarCubicMap at_ bt ct dt` has only `(0, 0)` as a root in `ℝ × ℝ`. -/
theorem remarkTwo_con3_literal_no_nontrivial_roots :
    let δ₂ : ℝ := 1 / 2; let μ₀ : ℝ := 2; let α : ℝ := 2
    let μ₂ : ℝ := 1 / 4; let ν₂ : ℝ := 0; let υ : ℝ := 2; let σ : ℝ := -1
    let a := 2 * (μ₂ / δ₂ + μ₀); let b := 2 * ν₂ / δ₂ + α
    let c := 2 * ν₂ / δ₂ - α; let d := 2 * (-μ₂ / δ₂ + μ₀)
    let at_ := σ * a / υ; let bt := σ * b / υ; let ct := σ * c / υ; let dt := σ * d / υ
    let disc := δ₂ ^ 2 * (4 * μ₀ ^ 2 + α ^ 2) - 4 * (μ₂ ^ 2 + ν₂ ^ 2)
    0 < disc ∧ disc < 4 * μ₀ ^ 2 ∧ σ * μ₀ / υ < 0 ∧
      (at_ - dt) ^ 2 + 4 * bt * ct < 0 ∧
      ∀ w : ℝ × ℝ, planarCubicMap at_ bt ct dt w = (0, 0) ↔ w = (0, 0) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun w ↦ ⟨fun hroot ↦ ?_,
    fun hw ↦ by simp [hw]⟩⟩
  by_contra hw0
  have hquad := planarCubicMap_radius_quad_eq_zero hw0 hroot
  norm_num at hquad
  nlinarith [sq_nonneg (w.1 ^ 2 + w.2 ^ 2 - 2)]

end RemarkTwoOne

end Papers.arxiv_2401_14108

