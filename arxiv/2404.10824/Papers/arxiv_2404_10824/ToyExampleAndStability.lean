/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Joseph Outmezguine, Noam Levi,
   "Decoupled Weight Decay for Any $p$ Norm", arXiv:2404.10824 (v1),
   https://arxiv.org/abs/2404.10824v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2404_10824.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# One-Dimensional Toy Example and Fixed-Point Stability for $p$WD

This module formalizes Section 4.2 and Appendix D
of Outmezguine and Levi, *Decoupled Weight Decay for Any $p$ Norm* (`arXiv:2404.10824v1`):

1. **Toy loss minimizer localization (`toyLoss`)**: For any `p > 0` and `\lambda_p > 0`, the
   quadratic objective `\mathcal{L}(w) = \frac{1}{2}(w - 1)^2 + \frac{\lambda_p}{p}|w|^p` attains
   its global minimum on `\mathbb{R}`, and every global minimizer lies in `[0, 1]`. When
   `0 < p \le 1` and `\lambda_p \ge 1`, `w = 0` is the unique global minimizer.
2. **Direct gradient descent sign-flip vs. $p$WD stability**: For `0 < p < 1`, direct gradient
   descent (`toyDirectGDStep`) crosses `0` into negative values for arbitrarily small positive
   weights `w \in (0, \delta)`. By contrast, the $p$WD update (`pwdStep1D`) maps `[0, 1]` into
   `[0, 1]` for `0 < p < 2`, `0 < \alpha \le 1`, and decreases monotonically (`w_{t+1} \le w_t`)
   toward `0` when `0 < p \le 1` and `\lambda_p \ge 1`.
3. **Asymptotic stability of the `w = 0` fixed point**: Near `w = \epsilon \ne 0`, the ratio
   `w_{\mathrm{next}} / \epsilon` vanishes as `\epsilon \to 0` for `0 < p < 1` (so `w = 0` is
   asymptotically stable for every gradient `\delta w`), diverges in magnitude for `1 < p < 2` and
   `\delta w \ne 0` (so `w = 0` is unstable), and converges in magnitude to `|\delta w| / \lambda_1`
   at `p = 1` (stable for `|\delta w| < \lambda_1`, unstable for `|\delta w| > \lambda_1`).

## Main declarations

* `Papers.arxiv_2404_10824.toyLoss_zero_lt_of_lt_zero`,
  `Papers.arxiv_2404_10824.toyLoss_one_lt_of_gt_one`: strict dominance of the endpoints `0` and
  `1` over `(-\infty, 0)` and `(1, \infty)`.
* `Papers.arxiv_2404_10824.mem_Icc_of_isMinOn_toyLoss`,
  `Papers.arxiv_2404_10824.exists_isMinOn_toyLoss_Icc`: existence and `[0, 1]` localization of
  global minimizers of `toyLoss`.
* `Papers.arxiv_2404_10824.toyLoss_zero_lt_of_ne_zero`,
  `Papers.arxiv_2404_10824.unique_globalMin_toyLoss_zero`: strict global optimality and uniqueness
  of `w = 0` for `0 < p \le 1` and `\lambda_p \ge 1`.
* `Papers.arxiv_2404_10824.toyDirectGDStep_lt_zero_eventually`: sign flip of direct gradient
  descent on `toyLoss` near `0^+` for `0 < p < 1`.
* `Papers.arxiv_2404_10824.pwdStep1D_toy_mem_Icc`,
  `Papers.arxiv_2404_10824.pwdStep1D_toy_le_self_of_ge_one`: `[0, 1]` invariance and monotone
  decrease toward `0` of $p$WD on `toyLoss`.
* `Papers.arxiv_2404_10824.pwdStep1D_div_eq`: exact update-to-weight ratio identity near `0`.
* `Papers.arxiv_2404_10824.tendsto_pwdStep1D_div_zero_of_lt_one`,
  `Papers.arxiv_2404_10824.eventually_abs_pwdStep1D_le_mul_of_lt_one`: local asymptotic stability
  of `w = 0` for `0 < p < 1`.
* `Papers.arxiv_2404_10824.tendsto_abs_pwdStep1D_div_atTop_of_gt_one`,
  `Papers.arxiv_2404_10824.eventually_abs_pwdStep1D_gt_of_gt_one`: local instability of `w = 0`
  for `1 < p < 2` and `\delta w \ne 0`.
* `Papers.arxiv_2404_10824.tendsto_abs_pwdStep1D_div_of_eq_one`,
  `Papers.arxiv_2404_10824.eventually_abs_pwdStep1D_lt_of_eq_one`,
  `Papers.arxiv_2404_10824.eventually_abs_pwdStep1D_gt_of_eq_one`: boundary stability and
  instability thresholds at `p = 1`.

## Source correspondence

Read against `Main_ICML.tex` (`arXiv:2404.10824v1`):

* Section 4.2, Equations `\eqref{eq:toy_loss}` and `\eqref{eq:grad}`
  (lines 305–343): `toyLoss_zero_lt_of_lt_zero`, `toyLoss_one_lt_of_gt_one`,
  `mem_Icc_of_isMinOn_toyLoss`, `exists_isMinOn_toyLoss_Icc`, `toyLoss_zero_lt_of_ne_zero`,
  `unique_globalMin_toyLoss_zero`, `toyDirectGDStep_lt_zero_eventually`,
  `pwdStep1D_toy_mem_Icc`, `pwdStep1D_toy_le_self_of_ge_one`.
* Appendix D, Equations `\eqref{eq:small_w}`–`\eqref{eq:ratio}`
  (lines 730–747): `pwdStep1D_div_eq`, `tendsto_pwdStep1D_div_zero_of_lt_one`,
  `eventually_abs_pwdStep1D_le_mul_of_lt_one`, `tendsto_abs_pwdStep1D_div_atTop_of_gt_one`,
  `eventually_abs_pwdStep1D_gt_of_gt_one`, `tendsto_abs_pwdStep1D_div_of_eq_one`,
  `eventually_abs_pwdStep1D_lt_of_eq_one`, `eventually_abs_pwdStep1D_gt_of_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10824

/-! ### Section 4.2: Minimizer localization for the 1D toy loss -/

private lemma continuous_toyLoss {p : ℝ} (hp : 0 < p) (lambdaP : ℝ) :
    Continuous (toyLoss p lambdaP) := by
  have hFun : toyLoss p lambdaP =
      fun w ↦ (1 / 2) * (w - 1) ^ 2 + (lambdaP / p) * |w| ^ p := by
    ext w
    rw [toyLoss_def, lpRegularizer1D_def]
  rw [hFun]
  fun_prop (disch := intro x; exact Or.inr hp.le)

/-- For `0 < p`, `0 < lambdaP`, and `w < 0`, `toyLoss p lambdaP 0 < toyLoss p lambdaP w`. -/
theorem toyLoss_zero_lt_of_lt_zero {p lambdaP w : ℝ} (hp : 0 < p) (hlam : 0 < lambdaP)
    (hw : w < 0) :
    toyLoss p lambdaP 0 < toyLoss p lambdaP w := by
  rw [toyLoss_zero hp.ne', toyLoss_def]
  have hreg : 0 ≤ lpRegularizer1D p lambdaP w := lpRegularizer1D_nonneg hp hlam.le w
  have hquad : (1 : ℝ) < (w - 1) ^ 2 := by nlinarith
  linarith

/-- For `0 < p`, `0 < lambdaP`, and `1 < w`, `toyLoss p lambdaP 1 < toyLoss p lambdaP w`. -/
theorem toyLoss_one_lt_of_gt_one {p lambdaP w : ℝ} (hp : 0 < p) (hlam : 0 < lambdaP)
    (hw : 1 < w) :
    toyLoss p lambdaP 1 < toyLoss p lambdaP w := by
  rw [toyLoss_one, toyLoss_def, lpRegularizer1D_def]
  have habs : 1 < |w| := by
    rw [abs_of_pos (zero_lt_one.trans hw)]
    exact hw
  have hrpow : 1 < |w| ^ p := Real.one_lt_rpow habs hp
  have hcoeff : 0 < lambdaP / p := div_pos hlam hp
  have hpen : lambdaP / p < (lambdaP / p) * |w| ^ p := by
    simpa using mul_lt_mul_of_pos_left hrpow hcoeff
  have hquad : 0 < (1 / 2 : ℝ) * (w - 1) ^ 2 := by positivity
  linarith

/-- Every global minimizer of `toyLoss p lambdaP` on `ℝ` lies in `[0, 1]` whenever `0 < p` and
`0 < lambdaP`. -/
theorem mem_Icc_of_isMinOn_toyLoss {p lambdaP wStar : ℝ} (hp : 0 < p) (hlam : 0 < lambdaP)
    (hMin : IsMinOn (toyLoss p lambdaP) Set.univ wStar) :
    wStar ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact not_lt.2 (hMin (Set.mem_univ 0)) (toyLoss_zero_lt_of_lt_zero hp hlam hlt)
  · by_contra hgt
    push Not at hgt
    exact not_lt.2 (hMin (Set.mem_univ 1)) (toyLoss_one_lt_of_gt_one hp hlam hgt)

/-- For `0 < p` and `0 < lambdaP`, `toyLoss p lambdaP` attains a global minimum on `ℝ` at some
`wStar ∈ [0, 1]`. -/
theorem exists_isMinOn_toyLoss_Icc {p lambdaP : ℝ} (hp : 0 < p) (hlam : 0 < lambdaP) :
    ∃ wStar ∈ Set.Icc (0 : ℝ) 1, IsMinOn (toyLoss p lambdaP) Set.univ wStar := by
  obtain ⟨wStar, hwStar, hMinIcc⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 zero_le_one) (continuous_toyLoss hp lambdaP).continuousOn
  have h0Mem : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.2 zero_le_one
  have h1Mem : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.2 zero_le_one
  refine ⟨wStar, hwStar, fun w _ ↦ ?_⟩
  rcases lt_trichotomy w 0 with hw0 | rfl | hw0
  · exact (hMinIcc h0Mem).trans (toyLoss_zero_lt_of_lt_zero hp hlam hw0).le
  · exact hMinIcc h0Mem
  · rcases le_or_gt w 1 with hw1 | hw1
    · exact hMinIcc ⟨hw0.le, hw1⟩
    · exact (hMinIcc h1Mem).trans (toyLoss_one_lt_of_gt_one hp hlam hw1).le

/-- When `0 < p ≤ 1` and `1 ≤ lambdaP`, `w = 0` strictly improves on every `w ≠ 0`. -/
theorem toyLoss_zero_lt_of_ne_zero {p lambdaP w : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hlam : 1 ≤ lambdaP) (hw : w ≠ 0) :
    toyLoss p lambdaP 0 < toyLoss p lambdaP w := by
  have hlamPos : 0 < lambdaP := zero_lt_one.trans_le hlam
  rcases lt_or_gt_of_ne hw with hwNeg | hwPos
  · exact toyLoss_zero_lt_of_lt_zero hp0 hlamPos hwNeg
  · have hcoeff : 1 ≤ lambdaP / p := (one_le_div hp0).2 (hp1.trans hlam)
    rcases le_or_gt w 1 with hw1 | hw1
    · rw [toyLoss_zero hp0.ne', toyLoss_def, lpRegularizer1D_def, abs_of_pos hwPos]
      have hpow : w ≤ w ^ p := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hwPos hw1 hp1
      have hpen : w ≤ (lambdaP / p) * w ^ p := by
        calc
          w ≤ w ^ p := hpow
          _ = 1 * w ^ p := (one_mul _).symm
          _ ≤ (lambdaP / p) * w ^ p :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hwPos.le p)
      have hsq : 0 < (1 / 2 : ℝ) * w ^ 2 := by positivity
      linarith
    · have h01 : toyLoss p lambdaP 0 < toyLoss p lambdaP 1 := by
        rw [toyLoss_zero hp0.ne', toyLoss_one]
        linarith
      exact h01.trans (toyLoss_one_lt_of_gt_one hp0 hlamPos hw1)

/-- When `0 < p ≤ 1` and `1 ≤ lambdaP`, `w = 0` is the unique global minimizer of
`toyLoss p lambdaP` on `ℝ`. -/
theorem unique_globalMin_toyLoss_zero {p lambdaP : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hlam : 1 ≤ lambdaP) :
    IsMinOn (toyLoss p lambdaP) Set.univ 0 ∧
      ∀ wStar, IsMinOn (toyLoss p lambdaP) Set.univ wStar → wStar = 0 := by
  refine ⟨fun w _ ↦ ?_, fun wStar hMin ↦ ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · exact le_rfl
    · exact (toyLoss_zero_lt_of_ne_zero hp0 hp1 hlam hw).le
  · by_contra hw
    exact not_lt.2 (hMin (Set.mem_univ 0)) (toyLoss_zero_lt_of_ne_zero hp0 hp1 hlam hw)

/-! ### Section 4.2: Direct GD oscillation vs. $p$WD monotone contraction -/

/-- For `0 < p < 1`, `0 < lambdaP`, and `0 < alpha`, direct gradient descent (`toyDirectGDStep`)
crosses zero into strictly negative values for all sufficiently small `w > 0`. -/
theorem toyDirectGDStep_lt_zero_eventually {p alpha lambdaP : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlam : 0 < lambdaP) (halpha : 0 < alpha) :
    ∃ δ > 0, ∀ w ∈ Set.Ioo 0 δ, toyDirectGDStep p alpha lambdaP w < 0 := by
  have _ := hp0
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  set M : ℝ := (|1 - alpha| + alpha + 1) / (alpha * lambdaP)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (M ^ (-(1 / (1 - p)))), lt_min zero_lt_one (Real.rpow_pos_of_pos hM _), ?_⟩
  rintro w ⟨hw0, hwDelta⟩
  have hw1 : w < 1 := lt_of_lt_of_le hwDelta (min_le_left _ _)
  have hwM : w < M ^ (-(1 / (1 - p))) := lt_of_lt_of_le hwDelta (min_le_right _ _)
  have hpowLt : w ^ (1 - p) < M⁻¹ := by
    calc
      w ^ (1 - p) < (M ^ (-(1 / (1 - p)))) ^ (1 - p) :=
        Real.rpow_lt_rpow hw0.le hwM h1p
      _ = M ^ (-(1 / (1 - p)) * (1 - p)) := (Real.rpow_mul hM.le _ _).symm
      _ = M ^ (-1 : ℝ) := by
        congr 1
        field_simp [h1p.ne']
      _ = M⁻¹ := Real.rpow_neg_one M
  have hpowPos : 0 < w ^ (1 - p) := Real.rpow_pos_of_pos hw0 _
  have hMlt : M < w ^ (p - 1) := by
    have hinv : M < (w ^ (1 - p))⁻¹ := by
      have h := (inv_lt_inv₀ (inv_pos.2 hM) hpowPos).2 hpowLt
      rwa [inv_inv] at h
    have heq : (w ^ (1 - p))⁻¹ = w ^ (p - 1) := by
      rw [← Real.rpow_neg hw0.le]
      congr 1
      ring
    rwa [heq] at hinv
  have hbig : |1 - alpha| + alpha + 1 < alpha * lambdaP * w ^ (p - 1) := by
    have hmul := mul_lt_mul_of_pos_left hMlt (mul_pos halpha hlam)
    have hcancel : alpha * lambdaP * M = |1 - alpha| + alpha + 1 := by
      simp only [M]
      field_simp [halpha.ne', hlam.ne']
    linarith
  have hlin : w * (1 - alpha) ≤ |1 - alpha| := by
    calc
      w * (1 - alpha) ≤ |w * (1 - alpha)| := le_abs_self _
      _ = w * |1 - alpha| := by rw [abs_mul, abs_of_pos hw0]
      _ ≤ 1 * |1 - alpha| := mul_le_mul_of_nonneg_right hw1.le (abs_nonneg _)
      _ = |1 - alpha| := one_mul _
  have hwp : w * |w| ^ (p - 2) = w ^ (p - 1) := by
    rw [abs_of_pos hw0]
    calc
      w * w ^ (p - 2) = w ^ (1 : ℝ) * w ^ (p - 2) := by rw [Real.rpow_one]
      _ = w ^ ((1 : ℝ) + (p - 2)) := (Real.rpow_add hw0 _ _).symm
      _ = w ^ (p - 1) := by ring_nf
  rw [toyDirectGDStep_def]
  have hrewrite : w - alpha * (w * (1 + lambdaP * |w| ^ (p - 2)) - 1) =
      w * (1 - alpha) + alpha - alpha * lambdaP * (w * |w| ^ (p - 2)) := by ring
  rw [hrewrite, hwp]
  linarith

/-- For `0 < p < 2`, `0 < lambdaP`, and `0 < alpha ≤ 1`, the $p$WD step on `toyLoss` maps
`[0, 1]` into `[0, 1]`. -/
theorem pwdStep1D_toy_mem_Icc {p alpha lambdaP w : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hlam : 0 < lambdaP) (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1) (hw : w ∈ Set.Icc 0 1) :
    pwdStep1D p alpha lambdaP w (w - 1) ∈ Set.Icc 0 1 := by
  have _ := hp0
  have _ := hp2
  rw [pwdStep1D_def]
  set A : ℝ := |w| ^ (2 - p)
  set B : ℝ := alpha * lambdaP
  have hA : 0 ≤ A := Real.rpow_nonneg (abs_nonneg w) _
  have hB : 0 < B := mul_pos halpha0 hlam
  have hAB : 0 < A + B := by linarith
  have hfrac0 : 0 ≤ A / (A + B) := div_nonneg hA hAB.le
  have hfrac1 : A / (A + B) ≤ 1 := (div_le_one hAB).2 (by linarith)
  have hgrad0 : 0 ≤ w - alpha * (w - 1) := by
    have : w - alpha * (w - 1) = (1 - alpha) * w + alpha := by ring
    rw [this]
    nlinarith [hw.1]
  have hgrad1 : w - alpha * (w - 1) ≤ 1 := by
    have : w - alpha * (w - 1) = (1 - alpha) * w + alpha := by ring
    rw [this]
    nlinarith [hw.2]
  refine ⟨mul_nonneg hfrac0 hgrad0, ?_⟩
  calc
    (A / (A + B)) * (w - alpha * (w - 1)) ≤ 1 * 1 :=
      mul_le_mul hfrac1 hgrad1 hgrad0 zero_le_one
    _ = 1 := one_mul 1

/-- For `0 < p ≤ 1`, `1 ≤ lambdaP`, and `0 < alpha ≤ 1`, the $p$WD step on `toyLoss` is
monotonically non-increasing (`w_{t+1} ≤ w_t`) on `[0, 1]`. -/
theorem pwdStep1D_toy_le_self_of_ge_one {p alpha lambdaP w : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hlam : 1 ≤ lambdaP) (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1) (hw : w ∈ Set.Icc 0 1) :
    pwdStep1D p alpha lambdaP w (w - 1) ≤ w := by
  have _ := hp0
  have _ := halpha1
  have hp2 : p < 2 := lt_of_le_of_lt hp1 one_lt_two
  rcases eq_or_lt_of_le hw.1 with rfl | hwPos
  · simp [hp2]
  · rw [pwdStep1D_def, abs_of_pos hwPos]
    set A : ℝ := w ^ (2 - p)
    set B : ℝ := alpha * lambdaP
    have hA : 0 < A := Real.rpow_pos_of_pos hwPos _
    have hB : 0 < B := mul_pos halpha0 (zero_lt_one.trans_le hlam)
    have hAB : 0 < A + B := add_pos hA hB
    rw [div_mul_eq_mul_div, div_le_iff₀ hAB]
    have h2p : (1 : ℝ) ≤ 2 - p := by linarith
    have hAw : A ≤ w := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hwPos hw.2 h2p
    have h1w0 : 0 ≤ 1 - w := sub_nonneg.2 hw.2
    have h1w1 : 1 - w ≤ 1 := by linarith [hw.1]
    have hdom : A * (1 - w) ≤ w * lambdaP := by
      calc
        A * (1 - w) ≤ w * 1 := mul_le_mul hAw h1w1 h1w0 hwPos.le
        _ = w := mul_one w
        _ ≤ w * lambdaP := le_mul_of_one_le_right hwPos.le hlam
    have hmul : alpha * (A * (1 - w)) ≤ alpha * (w * lambdaP) :=
      mul_le_mul_of_nonneg_left hdom halpha0.le
    have hdiff : w * (A + B) - A * (w - alpha * (w - 1)) =
        alpha * (w * lambdaP) - alpha * (A * (1 - w)) := by
      simp only [B]
      ring
    linarith

/-! ### Appendix D: Asymptotic stability of the `w = 0` fixed point -/

/-- Exact ratio formula for `pwdStep1D p alpha lambdaP eps dw / eps` at `eps ≠ 0`. -/
theorem pwdStep1D_div_eq {p alpha lambdaP : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (halpha : 0 < alpha)
    (hlam : 0 < lambdaP) (dw : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    pwdStep1D p alpha lambdaP eps dw / eps =
      (|eps| ^ (2 - p) - alpha * dw * Real.sign eps * |eps| ^ (1 - p)) /
        (|eps| ^ (2 - p) + alpha * lambdaP) := by
  have _ := hp0
  have _ := hp2
  have _ := halpha
  have _ := hlam
  rw [pwdStep1D_def]
  have habs : 0 < |eps| := abs_pos.2 heps
  have hsign : Real.sign eps * |eps| = eps := by
    rcases lt_trichotomy eps 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
    · simp
    · simp [Real.sign_of_pos hpos, abs_of_pos hpos]
  have hsignSq : Real.sign eps * Real.sign eps = 1 := by
    rcases lt_trichotomy eps 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg]
    · exact absurd rfl heps
    · simp [Real.sign_of_pos hpos]
  have hdivEps : (eps - alpha * dw) / eps = 1 - alpha * dw * Real.sign eps * |eps|⁻¹ := by
    have h1 : eps / eps = 1 := div_self heps
    have h2 : alpha * dw / eps = alpha * dw * Real.sign eps * |eps|⁻¹ := by
      calc
        alpha * dw / eps = alpha * dw / (Real.sign eps * |eps|) := by rw [hsign]
        _ = (alpha * dw * Real.sign eps) / (Real.sign eps * Real.sign eps * |eps|) := by
          have hs0 : Real.sign eps ≠ 0 := by
            intro hs
            rw [hs, zero_mul] at hsign
            exact heps hsign.symm
          field_simp [hs0, habs.ne']
        _ = alpha * dw * Real.sign eps * |eps|⁻¹ := by
          rw [hsignSq, one_mul, div_eq_mul_inv]
    rw [sub_div, h1, h2]
  have hpow : |eps| ^ (2 - p) * |eps|⁻¹ = |eps| ^ (1 - p) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add habs]
    congr 1
    ring
  calc
    (|eps| ^ (2 - p) / (|eps| ^ (2 - p) + alpha * lambdaP)) * (eps - alpha * dw) / eps
      = (|eps| ^ (2 - p) * ((eps - alpha * dw) / eps)) / (|eps| ^ (2 - p) + alpha * lambdaP) := by
        ring
    _ = (|eps| ^ (2 - p) * (1 - alpha * dw * Real.sign eps * |eps|⁻¹)) /
          (|eps| ^ (2 - p) + alpha * lambdaP) := by rw [hdivEps]
    _ = (|eps| ^ (2 - p) - alpha * dw * Real.sign eps * (|eps| ^ (2 - p) * |eps|⁻¹)) /
          (|eps| ^ (2 - p) + alpha * lambdaP) := by ring
    _ = (|eps| ^ (2 - p) - alpha * dw * Real.sign eps * |eps| ^ (1 - p)) /
          (|eps| ^ (2 - p) + alpha * lambdaP) := by rw [hpow]

private lemma tendsto_abs_rpow_nhdsWithin_zero {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto (fun eps : ℝ ↦ |eps| ^ q) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hcont : Continuous (fun eps : ℝ ↦ |eps| ^ q) := by
    fun_prop (disch := intro x; exact Or.inr hq.le)
  simpa [Real.zero_rpow hq.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma eventually_nhdsWithin_zero_compl_iff {P : ℝ → Prop} :
    (∀ᶠ eps in nhdsWithin (0 : ℝ) {0}ᶜ, P eps) ↔
      ∃ δ > 0, ∀ eps, 0 < |eps| → |eps| < δ → P eps := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨δ, hδ, hprop⟩
    refine ⟨δ, hδ, fun eps habs0 habsDelta ↦ ?_⟩
    exact hprop (by simpa [Real.dist_eq] using habsDelta) (abs_pos.1 habs0)
  · rintro ⟨δ, hδ, hprop⟩
    refine ⟨δ, hδ, fun eps hdist heps ↦ ?_⟩
    exact hprop eps (abs_pos.2 heps) (by simpa [Real.dist_eq] using hdist)

/-- For `0 < p < 1`, `pwdStep1D p alpha lambdaP eps dw / eps → 0` as `eps → 0` (`eps ≠ 0`). -/
theorem tendsto_pwdStep1D_div_zero_of_lt_one {p alpha lambdaP : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (halpha : 0 < alpha) (hlam : 0 < lambdaP) (dw : ℝ) :
    Filter.Tendsto (fun eps ↦ pwdStep1D p alpha lambdaP eps dw / eps)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hp2 : p < 2 := lt_trans hp1 one_lt_two
  have h2p : 0 < 2 - p := sub_pos.2 hp2
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hlim2p : Filter.Tendsto (fun eps : ℝ ↦ |eps| ^ (2 - p)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_abs_rpow_nhdsWithin_zero h2p
  have hlim1p : Filter.Tendsto (fun eps : ℝ ↦ |eps| ^ (1 - p)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_abs_rpow_nhdsWithin_zero h1p
  have hsignTerm : Filter.Tendsto (fun eps : ℝ ↦ alpha * dw * Real.sign eps * |eps| ^ (1 - p))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun eps ↦ ?_)
      (by simpa using hlim1p.const_mul |alpha * dw|)
    rw [Real.norm_eq_abs, abs_mul, abs_mul (alpha * dw),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg eps) _)]
    have hsignLe : |Real.sign eps| ≤ 1 := by
      rcases lt_trichotomy eps 0 with hneg | rfl | hpos
      · simp [Real.sign_of_neg hneg]
      · simp
      · simp [Real.sign_of_pos hpos]
    calc
      |alpha * dw| * |Real.sign eps| * |eps| ^ (1 - p)
        ≤ |alpha * dw| * 1 * |eps| ^ (1 - p) := by gcongr
      _ = |alpha| * |dw| * |eps| ^ (1 - p) := by rw [abs_mul]; ring
  have hnum : Filter.Tendsto
      (fun eps : ℝ ↦ |eps| ^ (2 - p) - alpha * dw * Real.sign eps * |eps| ^ (1 - p))
      (nhdsWithin 0 {0}ᶜ) (nhds (0 - 0)) := hlim2p.sub hsignTerm
  have hden : Filter.Tendsto (fun eps : ℝ ↦ |eps| ^ (2 - p) + alpha * lambdaP)
      (nhdsWithin 0 {0}ᶜ) (nhds (0 + alpha * lambdaP)) := hlim2p.add_const _
  have hdenNe : 0 + alpha * lambdaP ≠ 0 := by positivity
  have hquot := hnum.div hden hdenNe
  simp only [sub_self, zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (pwdStep1D_div_eq hp0 hp2 halpha hlam dw heps).symm

/-- Asymptotic stability of `w = 0` for `0 < p < 1`: for every contraction factor `c ∈ (0, 1)`,
`|pwdStep1D p alpha lambdaP eps dw| ≤ c * |eps|` for all sufficiently small `eps ≠ 0`. -/
theorem eventually_abs_pwdStep1D_le_mul_of_lt_one {p alpha lambdaP c : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (halpha : 0 < alpha) (hlam : 0 < lambdaP) (dw : ℝ) (hc : c ∈ Set.Ioo 0 1) :
    ∃ δ > 0, ∀ eps, 0 < |eps| → |eps| < δ → |pwdStep1D p alpha lambdaP eps dw| ≤ c * |eps| := by
  have ht := (tendsto_pwdStep1D_div_zero_of_lt_one hp0 hp1 halpha hlam dw).abs
  rw [abs_zero] at ht
  have hev : ∀ᶠ eps in nhdsWithin (0 : ℝ) {0}ᶜ, |pwdStep1D p alpha lambdaP eps dw / eps| < c :=
    ht.eventually (Iio_mem_nhds hc.1)
  obtain ⟨δ, hδ, hprop⟩ := eventually_nhdsWithin_zero_compl_iff.1 hev
  refine ⟨δ, hδ, fun eps habs0 habsDelta ↦ ?_⟩
  have hlt : |pwdStep1D p alpha lambdaP eps dw / eps| < c := hprop eps habs0 habsDelta
  rw [abs_div, div_lt_iff₀ habs0] at hlt
  exact hlt.le

/-- For `1 < p < 2` and `dw ≠ 0`, `|pwdStep1D p alpha lambdaP eps dw / eps| → +∞` as `eps → 0`
(`eps ≠ 0`). -/
theorem tendsto_abs_pwdStep1D_div_atTop_of_gt_one {p alpha lambdaP dw : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (halpha : 0 < alpha) (hlam : 0 < lambdaP) (hdw : dw ≠ 0) :
    Filter.Tendsto (fun eps ↦ |pwdStep1D p alpha lambdaP eps dw / eps|)
      (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2p : 0 < 2 - p := sub_pos.2 hp2
  have hp1Pos : 0 < p - 1 := sub_pos.2 hp1
  set c0 : ℝ := (alpha * |dw| / 2) / (1 + alpha * lambdaP)
  have hc0 : 0 < c0 := by
    have hdwAbs : 0 < |dw| := abs_pos.2 hdw
    positivity
  have hbase : Filter.Tendsto (fun eps : ℝ ↦ (|eps| ^ (p - 1))⁻¹ * c0)
      (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
    have hpow0 : Filter.Tendsto (fun eps : ℝ ↦ |eps| ^ (p - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_abs_rpow_nhdsWithin_zero hp1Pos
    have hpowGT : Filter.Tendsto (fun eps : ℝ ↦ |eps| ^ (p - 1))
        (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0 ?_
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact Real.rpow_pos_of_pos (abs_pos.2 heps) _
    exact (tendsto_inv_nhdsGT_zero.comp hpowGT).atTop_mul_const hc0
  refine Filter.tendsto_atTop_mono' _ ?_ hbase
  have hball : ∀ᶠ eps in nhdsWithin (0 : ℝ) {0}ᶜ, |eps| < min 1 (alpha * |dw| / 2) := by
    rw [eventually_nhdsWithin_zero_compl_iff]
    have hdwAbs : 0 < |dw| := abs_pos.2 hdw
    exact ⟨min 1 (alpha * |dw| / 2), lt_min zero_lt_one (by positivity), fun _ _ hlt ↦ hlt⟩
  filter_upwards [self_mem_nhdsWithin, hball] with eps heps hsmall
  have habs : 0 < |eps| := abs_pos.2 heps
  have heps1 : |eps| ≤ 1 := (lt_of_lt_of_le hsmall (min_le_left _ _)).le
  have hepsDw : |eps| ≤ alpha * |dw| / 2 := (lt_of_lt_of_le hsmall (min_le_right _ _)).le
  rw [pwdStep1D_div_eq hp0 hp2 halpha hlam dw heps, abs_div]
  have hdenPos : 0 < |eps| ^ (2 - p) + alpha * lambdaP := by
    have := Real.rpow_nonneg habs.le (2 - p)
    positivity
  have hdenLe : |eps| ^ (2 - p) + alpha * lambdaP ≤ 1 + alpha * lambdaP := by
    have hpowLe : |eps| ^ (2 - p) ≤ 1 := Real.rpow_le_one habs.le heps1 h2p.le
    linarith
  have hsignAbs : |alpha * dw * Real.sign eps| = alpha * |dw| := by
    rw [abs_mul, abs_mul, abs_of_pos halpha]
    have hs : |Real.sign eps| = 1 := by
      rcases lt_trichotomy eps 0 with hneg | rfl | hpos
      · simp [Real.sign_of_neg hneg]
      · exact absurd rfl heps
      · simp [Real.sign_of_pos hpos]
    rw [hs, mul_one]
  have hfact : |eps| ^ (2 - p) - alpha * dw * Real.sign eps * |eps| ^ (1 - p) =
      |eps| ^ (1 - p) * (|eps| - alpha * dw * Real.sign eps) := by
    have h21 : |eps| ^ (2 - p) = |eps| ^ (1 - p) * |eps| := by
      calc
        |eps| ^ (2 - p) = |eps| ^ ((1 - p) + 1) := by congr 1; ring
        _ = |eps| ^ (1 - p) * |eps| ^ (1 : ℝ) := Real.rpow_add habs _ _
        _ = |eps| ^ (1 - p) * |eps| := by rw [Real.rpow_one]
    rw [h21]
    ring
  have hnumGe : |eps| ^ (1 - p) * (alpha * |dw| / 2) ≤
      |(|eps| ^ (2 - p) - alpha * dw * Real.sign eps * |eps| ^ (1 - p))| := by
    rw [hfact, abs_mul, abs_of_pos (Real.rpow_pos_of_pos habs _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg habs.le _)
    have hrev : |alpha * dw * Real.sign eps| - |(|eps|)| ≤
        |(|eps| - alpha * dw * Real.sign eps)| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (alpha * dw * Real.sign eps) |eps|
    rw [hsignAbs, abs_abs] at hrev
    linarith
  have hinvEq : (|eps| ^ (p - 1))⁻¹ = |eps| ^ (1 - p) := by
    rw [← Real.rpow_neg habs.le]
    congr 1
    ring
  rw [abs_of_pos hdenPos, hinvEq]
  calc
    |eps| ^ (1 - p) * c0
      = (|eps| ^ (1 - p) * (alpha * |dw| / 2)) / (1 + alpha * lambdaP) := by
        simp only [c0]
        ring
    _ ≤ |(|eps| ^ (2 - p) - alpha * dw * Real.sign eps * |eps| ^ (1 - p))| /
          (|eps| ^ (2 - p) + alpha * lambdaP) :=
        div_le_div₀ (by positivity) hnumGe hdenPos hdenLe

/-- Instability of `w = 0` for `1 < p < 2` and `dw ≠ 0`: for all sufficiently small `eps ≠ 0`,
`|eps| < |pwdStep1D p alpha lambdaP eps dw|`. -/
theorem eventually_abs_pwdStep1D_gt_of_gt_one {p alpha lambdaP dw : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (halpha : 0 < alpha) (hlam : 0 < lambdaP) (hdw : dw ≠ 0) :
    ∃ δ > 0, ∀ eps, 0 < |eps| → |eps| < δ → |eps| < |pwdStep1D p alpha lambdaP eps dw| := by
  have ht := tendsto_abs_pwdStep1D_div_atTop_of_gt_one hp1 hp2 halpha hlam hdw
  have hev : ∀ᶠ eps in nhdsWithin (0 : ℝ) {0}ᶜ,
      1 < |pwdStep1D p alpha lambdaP eps dw / eps| := ht.eventually_gt_atTop 1
  obtain ⟨δ, hδ, hprop⟩ := eventually_nhdsWithin_zero_compl_iff.1 hev
  refine ⟨δ, hδ, fun eps habs0 habsDelta ↦ ?_⟩
  have hgt : 1 < |pwdStep1D p alpha lambdaP eps dw / eps| := hprop eps habs0 habsDelta
  rw [abs_div, one_lt_div habs0] at hgt
  exact hgt

/-- At `p = 1`, `|pwdStep1D 1 alpha lambda1 eps dw / eps| → |dw| / lambda1` as `eps → 0`
(`eps ≠ 0`). -/
theorem tendsto_abs_pwdStep1D_div_of_eq_one {alpha lambda1 : ℝ} (halpha : 0 < alpha)
    (hlam : 0 < lambda1) (dw : ℝ) :
    Filter.Tendsto (fun eps ↦ |pwdStep1D 1 alpha lambda1 eps dw / eps|)
      (nhdsWithin 0 {0}ᶜ) (nhds (|dw| / lambda1)) := by
  have habsLim : Filter.Tendsto (fun eps : ℝ ↦ |eps|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using tendsto_abs_rpow_nhdsWithin_zero zero_lt_one
  have hdenLim : Filter.Tendsto (fun eps : ℝ ↦ |eps| + alpha * lambda1)
      (nhdsWithin 0 {0}ᶜ) (nhds (0 + alpha * lambda1)) := habsLim.add_const _
  have hdenNe : 0 + alpha * lambda1 ≠ 0 := by positivity
  have hlower : Filter.Tendsto (fun eps : ℝ ↦ (alpha * |dw| - |eps|) / (|eps| + alpha * lambda1))
      (nhdsWithin 0 {0}ᶜ) (nhds (|dw| / lambda1)) := by
    have hnum : Filter.Tendsto (fun eps : ℝ ↦ alpha * |dw| - |eps|)
        (nhdsWithin 0 {0}ᶜ) (nhds (alpha * |dw| - 0)) :=
      tendsto_const_nhds.sub habsLim
    have hq := hnum.div hdenLim hdenNe
    have heq : (alpha * |dw| - 0) / (0 + alpha * lambda1) = |dw| / lambda1 := by
      field_simp [halpha.ne', hlam.ne']
      ring
    rwa [heq] at hq
  have hupper : Filter.Tendsto (fun eps : ℝ ↦ (alpha * |dw| + |eps|) / (|eps| + alpha * lambda1))
      (nhdsWithin 0 {0}ᶜ) (nhds (|dw| / lambda1)) := by
    have hnum : Filter.Tendsto (fun eps : ℝ ↦ alpha * |dw| + |eps|)
        (nhdsWithin 0 {0}ᶜ) (nhds (alpha * |dw| + 0)) :=
      tendsto_const_nhds.add habsLim
    have hq := hnum.div hdenLim hdenNe
    have heq : (alpha * |dw| + 0) / (0 + alpha * lambda1) = |dw| / lambda1 := by
      field_simp [halpha.ne', hlam.ne']
      ring
    rwa [heq] at hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [pwdStep1D_div_eq zero_lt_one one_lt_two halpha hlam dw heps]
    norm_num [abs_div]
    have hdenPos : 0 < |eps| + alpha * lambda1 := by
      have := abs_nonneg eps
      positivity
    rw [abs_of_pos hdenPos]
    refine div_le_div_of_nonneg_right ?_ hdenPos.le
    have hsignAbs : |alpha * dw * Real.sign eps| = alpha * |dw| := by
      rw [abs_mul, abs_mul, abs_of_pos halpha]
      have hs : |Real.sign eps| = 1 := by
        rcases lt_trichotomy eps 0 with hneg | rfl | hpos
        · simp [Real.sign_of_neg hneg]
        · exact absurd rfl heps
        · simp [Real.sign_of_pos hpos]
      rw [hs, mul_one]
    have hrev : |alpha * dw * Real.sign eps| - |(|eps|)| ≤
        |(|eps| - alpha * dw * Real.sign eps)| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (alpha * dw * Real.sign eps) |eps|
    rw [hsignAbs, abs_abs] at hrev
    linarith
  · filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [pwdStep1D_div_eq zero_lt_one one_lt_two halpha hlam dw heps]
    norm_num [abs_div]
    have hdenPos : 0 < |eps| + alpha * lambda1 := by
      have := abs_nonneg eps
      positivity
    rw [abs_of_pos hdenPos]
    refine div_le_div_of_nonneg_right ?_ hdenPos.le
    have hsignAbs : |alpha * dw * Real.sign eps| = alpha * |dw| := by
      rw [abs_mul, abs_mul, abs_of_pos halpha]
      have hs : |Real.sign eps| = 1 := by
        rcases lt_trichotomy eps 0 with hneg | rfl | hpos
        · simp [Real.sign_of_neg hneg]
        · exact absurd rfl heps
        · simp [Real.sign_of_pos hpos]
      rw [hs, mul_one]
    have htri : |(|eps| - alpha * dw * Real.sign eps)| ≤
        |(|eps|)| + |alpha * dw * Real.sign eps| := abs_sub _ _
    rw [hsignAbs, abs_abs] at htri
    linarith

/-- Stability at `p = 1` when `|dw| < lambda1`: for all sufficiently small `eps ≠ 0`,
`|pwdStep1D 1 alpha lambda1 eps dw| < |eps|`. -/
theorem eventually_abs_pwdStep1D_lt_of_eq_one {alpha lambda1 dw : ℝ} (halpha : 0 < alpha)
    (hlam : 0 < lambda1) (hdw : |dw| < lambda1) :
    ∃ δ > 0, ∀ eps, 0 < |eps| → |eps| < δ → |pwdStep1D 1 alpha lambda1 eps dw| < |eps| := by
  have ht := tendsto_abs_pwdStep1D_div_of_eq_one halpha hlam dw
  have hlt1 : |dw| / lambda1 < 1 := (div_lt_one hlam).2 hdw
  have hev : ∀ᶠ eps in nhdsWithin (0 : ℝ) {0}ᶜ,
      |pwdStep1D 1 alpha lambda1 eps dw / eps| < 1 := ht.eventually (Iio_mem_nhds hlt1)
  obtain ⟨δ, hδ, hprop⟩ := eventually_nhdsWithin_zero_compl_iff.1 hev
  refine ⟨δ, hδ, fun eps habs0 habsDelta ↦ ?_⟩
  have hlt : |pwdStep1D 1 alpha lambda1 eps dw / eps| < 1 := hprop eps habs0 habsDelta
  rw [abs_div, div_lt_one habs0] at hlt
  exact hlt

/-- Instability at `p = 1` when `lambda1 < |dw|`: for all sufficiently small `eps ≠ 0`,
`|eps| < |pwdStep1D 1 alpha lambda1 eps dw|`. -/
theorem eventually_abs_pwdStep1D_gt_of_eq_one {alpha lambda1 dw : ℝ} (halpha : 0 < alpha)
    (hlam : 0 < lambda1) (hdw : lambda1 < |dw|) :
    ∃ δ > 0, ∀ eps, 0 < |eps| → |eps| < δ → |eps| < |pwdStep1D 1 alpha lambda1 eps dw| := by
  have ht := tendsto_abs_pwdStep1D_div_of_eq_one halpha hlam dw
  have hgt1 : 1 < |dw| / lambda1 := (one_lt_div hlam).2 hdw
  have hev : ∀ᶠ eps in nhdsWithin (0 : ℝ) {0}ᶜ,
      1 < |pwdStep1D 1 alpha lambda1 eps dw / eps| := ht.eventually (Ioi_mem_nhds hgt1)
  obtain ⟨δ, hδ, hprop⟩ := eventually_nhdsWithin_zero_compl_iff.1 hev
  refine ⟨δ, hδ, fun eps habs0 habsDelta ↦ ?_⟩
  have hgt : 1 < |pwdStep1D 1 alpha lambda1 eps dw / eps| := hprop eps habs0 habsDelta
  rw [abs_div, one_lt_div habs0] at hgt
  exact hgt

end Papers.arxiv_2404_10824
