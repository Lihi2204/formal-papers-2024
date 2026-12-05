module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.L1EstCloseBranch
public import Papers.arxiv_2403_09033.L1EstDiffs
public import Papers.arxiv_2403_09033.L1EstLower
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sublinear `ℓ₁`-Distance Upper Bound and Complete Lemma 7

This module completes Section 3.4 of Trinh and Yu (`arXiv:2403.09033`, Lemma 7, `main.tex:655-663`):

- **Per-symbol bias analysis** (`abs_l1SplitSym_bias_le`): establishes the uniform bias bound for
  the smooth 3-branch estimator `l1SplitSym` across all `ε ∈ (0, 1)`, combining 2D Chebyshev
  estimation in the light regime, 1D paired U-statistic estimation with scale-invariant
  Cauchy–Schwarz truncation tails in the heavy-close regime, and plug-in estimation in the
  heavy-far regime;
- **Sublinear `ℓ₁` upper bound** (`lemma7_l1_upper`): for `k ≥ 2 ^ 3200`, `α = 1 / 8`,
  `γ = 2 ^ 60`, and every `ε ∈ (0, 1)`, `l1DistanceEstimator k N` with
  `N = ⌈(γ / ε²) * (k / log k)⌉` achieves `|E(x, y) - ‖P₁ - P₂‖₁| < ε` with failure probability
  `≤ exp (-k ^ α)`;
- **Combined Lemma 7** (`lemma7_l1_estimation`): packages `lemma7_l1_upper` and `lemma7_l1_lower`.
-/

open scoped BigOperators
open Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 3: Full per-symbol bias bound `abs_l1SplitSym_bias_le` -/

private lemma abs_l1SplitSym_bias_le {k M L : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (hL1 : 1 ≤ L) (h4L : 4 * L ≤ M)
    (hlog : 1600 ≤ Real.log (k : ℝ)) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hb_hi : b ≤ 1 / 16)
    (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ))
    (P Q : PMF (Fin k)) (a : Fin k) :
    abs ((∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
          l1SplitSym M L b (Real.log (k : ℝ))
            (occurrenceCount x₁ a) (occurrenceCount y₁ a)
            (occurrenceCount x₂ a) (occurrenceCount y₂ a)
            (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) -
      |(P a).toReal - (Q a).toReal|) ≤
      (1 / (L : ℝ)) * Real.sqrt (b * ((P a).toReal + (Q a).toReal)) +
        b / (8 * (L : ℝ) ^ 2) +
        2100 * Real.sqrt (((P a).toReal + (Q a).toReal) * Real.log (k : ℝ) / (M : ℝ)) / (L : ℝ) +
        Real.sqrt (Real.log (k : ℝ) / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  set logk := Real.log (k : ℝ)
  set p := (P a).toReal
  set q := (Q a).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one P a)
  have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one Q a)
  have htot1 : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
      (iid P M x₁).toReal * (iid Q M y₁).toReal = 1 := by
    simp_rw [← Finset.mul_sum, sum_toReal (iid Q M), mul_one]; exact sum_toReal (iid P M)
  have htot2 : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P M x₂).toReal * (iid Q M y₂).toReal = 1 := htot1
  -- Define the three second-half branch bias functions `B_L`, `B_C`, `B_F`.
  let BL : ℝ := (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M →
    Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
      (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
          l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) +
        (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) - |p - q|
  let BC : ℕ → ℕ → ℝ := fun r₁ s₁ =>
    (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
      (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
          l1PolyClose M L (l1Width M b logk r₁ s₁) (pairedPosCount x₂ y₂ a)
            (pairedNegCount x₂ y₂ a) +
        (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
          (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) - |p - q|
  let BF : ℝ := (∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M →
    Fin k, (iid P M x₂).toReal * (iid Q M y₂).toReal *
      (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) - |p - q|
  have hcond_eq :
      (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
            l1SplitSym M L b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)
              (occurrenceCount x₂ a) (occurrenceCount y₂ a)
              (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) - |p - q| =
      (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
        (l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) * BL)) +
      (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
        (l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
          BC (occurrenceCount x₁ a) (occurrenceCount y₁ a))) +
      (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
        ((1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
            l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF)) := by
    have hpq1 : |p - q| = ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
        (iid P M x₁).toReal * (iid Q M y₁).toReal * |p - q| := by
      simp_rw [← Finset.sum_mul, htot1, one_mul]
    rw [hpq1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    set r₁ := occurrenceCount x₁ a
    set s₁ := occurrenceCount y₁ a
    set wL := l1WeightLight M b r₁ s₁
    set wC := l1WeightClose M b logk r₁ s₁
    have hinner : ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
            l1SplitSym M L b logk r₁ s₁ (occurrenceCount x₂ a) (occurrenceCount y₂ a)
              (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) =
        (iid P M x₁).toReal * (iid Q M y₁).toReal *
          (wL * (BL + |p - q|) + wC * (BC r₁ s₁ + |p - q|) + (1 - wL - wC) * (BF + |p - q|)) := by
      simp_rw [l1SplitSym_eq_convex]
      have hpt : ∀ x₂ y₂ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid Q M y₁).toReal * (iid P M x₂).toReal * (iid Q M y₂).toReal *
            (l1WeightLight M b r₁ s₁ *
              (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
                l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) +
              (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
                (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) +
            l1WeightClose M b logk r₁ s₁ *
              (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
                l1PolyClose M L (l1Width M b logk r₁ s₁)
                  (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) +
              (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
                (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) +
            (1 - l1WeightLight M b r₁ s₁ - l1WeightClose M b logk r₁ s₁) *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) =
          ((iid P M x₁).toReal * (iid Q M y₁).toReal * wL) *
            ((iid P M x₂).toReal * (iid Q M y₂).toReal *
              (l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a) *
                l1PolyLight M L b (occurrenceCount x₂ a) (occurrenceCount y₂ a) +
              (1 - l1GateLight M b (occurrenceCount x₂ a) (occurrenceCount y₂ a)) *
                (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) +
          ((iid P M x₁).toReal * (iid Q M y₁).toReal * wC) *
            ((iid P M x₂).toReal * (iid Q M y₂).toReal *
              (l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) *
                l1PolyClose M L (l1Width M b logk r₁ s₁)
                  (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) +
              (1 - l1GateClose M b logk r₁ s₁ (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)) *
                (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ)))) +
          ((iid P M x₁).toReal * (iid Q M y₁).toReal * (1 - wL - wC)) *
            ((iid P M x₂).toReal * (iid Q M y₂).toReal *
              (|(pairedPosCount x₂ y₂ a : ℝ) - (pairedNegCount x₂ y₂ a : ℝ)| / (M : ℝ))) :=
        fun _ _ => by dsimp only [wL, wC]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [BL, BC, BF]; ring
    rw [hinner]; ring
  rw [hcond_eq]
  have hk1_le : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
  have hb_le_sqrt : b ≤ (2 : ℝ) ^ (21 : ℕ) * Real.sqrt (logk / (M : ℝ)) := by
    have hdiv : logk / (M : ℝ) = b / (2 : ℝ) ^ (21 : ℕ) := by
      field_simp [hMpos.ne']; linarith only [hMb]
    have hle1 : logk / (M : ℝ) ≤ 1 := by
      rw [hdiv]; rw [div_le_one (by positivity)]; linarith only [hb_hi]
    have hsq : (logk / (M : ℝ)) ^ 2 ≤ logk / (M : ℝ) := by
      have hnn : 0 ≤ logk / (M : ℝ) := by positivity
      calc (logk / (M : ℝ)) ^ 2 = (logk / (M : ℝ)) * (logk / (M : ℝ)) := sq _
        _ ≤ (logk / (M : ℝ)) * 1 := mul_le_mul_of_nonneg_left hle1 hnn
        _ = logk / (M : ℝ) := mul_one _
    have hle_rt : logk / (M : ℝ) ≤ Real.sqrt (logk / (M : ℝ)) := Real.le_sqrt_of_sq_le hsq
    calc b = (2 : ℝ) ^ (21 : ℕ) * (logk / (M : ℝ)) := by rw [hdiv]; ring
      _ ≤ (2 : ℝ) ^ (21 : ℕ) * Real.sqrt (logk / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hle_rt (by positivity)
  have hk_pow_kill : ∀ C : ℝ, 0 ≤ C → C ≤ (2 : ℝ) ^ (30 : ℕ) →
      C * (k : ℝ) ^ (1 / 25 : ℝ) * (k : ℝ) ^ (-48 : ℤ) ≤ (1 / 8 : ℝ) * (k : ℝ) ^ (-15 : ℤ) := by
    intro C _ hC_le
    have h8C : 8 * C ≤ (k : ℝ) ^ (32 : ℝ) := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h233 : (2 : ℝ) ^ (33 : ℕ) ≤ Real.exp 33 := by
        calc (2 : ℝ) ^ (33 : ℕ) ≤ (Real.exp 1) ^ (33 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 33
          _ = Real.exp 33 := by rw [← Real.exp_nat_mul]; norm_num
      have h33 : Real.exp 33 ≤ (k : ℝ) ^ (32 : ℝ) := by
        calc Real.exp 33 ≤ Real.exp (32 * logk) := Real.exp_le_exp.mpr (by linarith only [hlog])
          _ = (k : ℝ) ^ (32 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
      have hC33 : 8 * C ≤ (2 : ℝ) ^ (33 : ℕ) := by
        have : 8 * (2 : ℝ) ^ (30 : ℕ) = (2 : ℝ) ^ (33 : ℕ) := by norm_num
        linarith only [hC_le, this]
      linarith only [hC33, h233, h33]
    have hpow : (k : ℝ) ^ (32 : ℝ) * (k : ℝ) ^ (1 / 25 : ℝ) * (k : ℝ) ^ (-48 : ℤ) ≤
        (k : ℝ) ^ (-15 : ℤ) := by
      rw [← Real.rpow_intCast (k : ℝ) (-48 : ℤ), ← Real.rpow_intCast (k : ℝ) (-15 : ℤ),
        ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
    have hprod := mul_le_mul_of_nonneg_right h8C
      (mul_nonneg (Real.rpow_nonneg hk_pos.le (1 / 25 : ℝ)) (zpow_nonneg hk_pos.le (-48 : ℤ)))
    linarith only [hprod, hpow, show (8 * C) * ((k : ℝ) ^ (1 / 25 : ℝ) * (k : ℝ) ^ (-48 : ℤ)) =
      8 * (C * (k : ℝ) ^ (1 / 25 : ℝ) * (k : ℝ) ^ (-48 : ℤ)) by ring]
  have hlog_ge2 : (2 : ℝ) ≤ logk := by linarith only [hlog]
  have hpq_le_logk : p + q ≤ logk := by linarith only [hp1, hq1, hlog_ge2]
  have hsqrt_pq_le : Real.sqrt ((p + q) / (M : ℝ)) ≤ Real.sqrt (logk / (M : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hpq_le_logk hMpos.le)
  -- Branch 1: `|E₁[wL * BL]| ≤ (1 / L) * √(b * (p + q)) + b / (8 * L²) + (1 / 8) * √(logk / M) *
  -- k^(-15)`.
  have hbranch1 :
      |∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
          (l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) * BL)| ≤
        (1 / (L : ℝ)) * Real.sqrt (b * (p + q)) + b / (8 * (L : ℝ) ^ 2) +
          (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
    have hfac : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid Q M y₁).toReal *
            (l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) * BL) =
        (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
          l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BL := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => by ring
    rw [hfac, abs_mul]
    have hwL_nn : ∀ x₁ y₁ : Fin M → Fin k,
        0 ≤ l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) ∧
        l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) ≤ 1 := fun _ _ => by
      rw [l1WeightLight_eq]; exact l1Ramp_bounds _
    have hEwL_nn : 0 ≤ ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
        (iid P M x₁).toReal * (iid Q M y₁).toReal *
          l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) :=
      Finset.sum_nonneg fun x₁ _ => Finset.sum_nonneg fun y₁ _ =>
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hwL_nn x₁ y₁).1
    rw [abs_of_nonneg hEwL_nn]
    by_cases hpq_sm : p + q ≤ b / 2
    · have hEwL_le1 : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid Q M y₁).toReal *
            l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) ≤ 1 := by
        calc _ ≤ ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
                (iid P M x₁).toReal * (iid Q M y₁).toReal * 1 :=
              Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun y₁ _ =>
                mul_le_mul_of_nonneg_left (hwL_nn x₁ y₁).2
                  (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          _ = 1 := by simp_rw [mul_one]; exact htot1
      have hBL := l1_light_branch_bias_small hk hM hL1 h4L hlog hL hb hMb P Q a hpq_sm
      have htail_le : 3 * b * (k : ℝ) ^ (-500 : ℤ) ≤
          (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
        have hk500 : (k : ℝ) ^ (-500 : ℤ) ≤ (k : ℝ) ^ (-48 : ℤ) :=
          zpow_le_zpow_right₀ hk_ge1 (by omega)
        have hkill := hk_pow_kill (3 * (2 : ℝ) ^ (21 : ℕ)) (by positivity) (by norm_num)
        calc 3 * b * (k : ℝ) ^ (-500 : ℤ)
            ≤ 3 * ((2 : ℝ) ^ (21 : ℕ) * Real.sqrt (logk / (M : ℝ))) * (k : ℝ) ^ (-48 : ℤ) := by
              gcongr
          _ = Real.sqrt (logk / (M : ℝ)) * ((3 * (2 : ℝ) ^ (21 : ℕ)) * 1 * (k : ℝ) ^ (-48 : ℤ))
            := by
              ring
          _ ≤ Real.sqrt (logk / (M : ℝ)) *
                ((3 * (2 : ℝ) ^ (21 : ℕ)) * (k : ℝ) ^ (1 / 25 : ℝ) * (k : ℝ) ^ (-48 : ℤ)) := by
              gcongr
          _ ≤ Real.sqrt (logk / (M : ℝ)) * ((1 / 8 : ℝ) * (k : ℝ) ^ (-15 : ℤ)) :=
              mul_le_mul_of_nonneg_left hkill (Real.sqrt_nonneg _)
          _ = (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by ring
      calc _ ≤ 1 * |BL| := mul_le_mul_of_nonneg_right hEwL_le1 (abs_nonneg _)
        _ = |BL| := one_mul _
        _ ≤ _ := by linarith only [hBL, htail_le]
    · push Not at hpq_sm
      have hwL_ind : ∀ x₁ y₁ : Fin M → Fin k,
          l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) ≤
            if (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) ≤
                (M : ℝ) * (p + q) / 4 then (1 : ℝ) else 0 := fun x₁ y₁ => by
        by_cases hc : (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) ≤
            (M : ℝ) * (p + q) / 4
        · simp only [hc, ↓reduceIte]; exact (hwL_nn x₁ y₁).2
        · simp only [hc, ↓reduceIte]
          have hgt : (M : ℝ) * (p + q) / 4 <
              (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) := not_le.mp hc
          have hge1 : 1 ≤ (((occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)) / (M : ℝ)) /
              (b / 8) := by
            rw [one_le_div (by positivity), le_div_iff₀ hMpos]
            have h1 := mul_le_mul_of_nonneg_left hpq_sm.le hMpos.le
            linarith only [hgt, h1]
          rw [l1WeightLight_eq, l1Ramp_eq_zero hge1]
      have hEwL_le : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
            (iid P M x₁).toReal * (iid Q M y₁).toReal *
              l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) ≤
          2 * (k : ℝ) ^ (-48 : ℤ) := by
        refine (Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun y₁ _ =>
          mul_le_mul_of_nonneg_left (hwL_ind x₁ y₁)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans ?_
        refine (paired_bernstein_sum_lower_le P Q a (by linarith only [hb, hpq_sm])).trans ?_
        refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ?_).trans
          (exp_neg_mul_log_le_zpow hk (n := 48) le_rfl)) (by norm_num)
        have hMpq : (M : ℝ) * (b / 2) ≤ (M : ℝ) * (p + q) :=
          mul_le_mul_of_nonneg_left hpq_sm.le hMpos.le
        have h48 : (48 : ℝ) * logk ≤ (2 : ℝ) ^ (21 : ℕ) * logk / 160 := by
          have : (48 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) / 160 := by norm_num
          have := mul_le_mul_of_nonneg_right this hlog_pos.le
          linarith only [this]
        linarith only [hMb, hMpq, h48]
      have hBL_any : |BL| ≤ (8 * (2 : ℝ) ^ (21 : ℕ) + 1) * Real.sqrt (logk / (M : ℝ)) *
          (k : ℝ) ^ (1 / 25 : ℝ) := by
        have h1 := l1_light_branch_bias_any hk hM h4L hL hb P Q a
        have h2 : 8 * b * (k : ℝ) ^ (1 / 25 : ℝ) ≤
            8 * ((2 : ℝ) ^ (21 : ℕ) * Real.sqrt (logk / (M : ℝ))) * (k : ℝ) ^ (1 / 25 : ℝ) := by
          gcongr
        have h3 : Real.sqrt ((p + q) / (M : ℝ)) ≤
            Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ) :=
          hsqrt_pq_le.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hk1_le)
        linarith only [h1, h2, h3]
      have hkill := hk_pow_kill (2 * (8 * (2 : ℝ) ^ (21 : ℕ) + 1)) (by positivity) (by norm_num)
      have hprod : (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
            (iid P M x₁).toReal * (iid Q M y₁).toReal *
              l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * |BL| ≤
          (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
        calc _ ≤ (2 * (k : ℝ) ^ (-48 : ℤ)) *
                ((8 * (2 : ℝ) ^ (21 : ℕ) + 1) * Real.sqrt (logk / (M : ℝ)) *
                  (k : ℝ) ^ (1 / 25 : ℝ)) :=
              mul_le_mul hEwL_le hBL_any (abs_nonneg _) (by positivity)
          _ = Real.sqrt (logk / (M : ℝ)) *
                ((2 * (8 * (2 : ℝ) ^ (21 : ℕ) + 1)) * (k : ℝ) ^ (1 / 25 : ℝ) *
                  (k : ℝ) ^ (-48 : ℤ)) := by ring
          _ ≤ Real.sqrt (logk / (M : ℝ)) * ((1 / 8 : ℝ) * (k : ℝ) ^ (-15 : ℤ)) :=
              mul_le_mul_of_nonneg_left hkill (Real.sqrt_nonneg _)
          _ = (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by ring
      have hnn1 : 0 ≤ (1 / (L : ℝ)) * Real.sqrt (b * (p + q)) := by positivity
      have hnn2 : 0 ≤ b / (8 * (L : ℝ) ^ 2) := by positivity
      linarith only [hprod, hnn1, hnn2]
  -- Branches 2 & 3 combined:
  -- `|E₁[wC * BC + (1 - wL - wC) * BF]| ≤ 2100 * √((p + q) * logk / M) / L + (3 / 8) * √(logk / M)
  -- * k^(-15)`.
  have hbranch23 :
      |(∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
          (l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
            BC (occurrenceCount x₁ a) (occurrenceCount y₁ a))) +
        (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
          ((1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
              l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF))| ≤
        2100 * Real.sqrt ((p + q) * logk / (M : ℝ)) / (L : ℝ) +
          (3 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
    have hcomb :
        (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
            (l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
              BC (occurrenceCount x₁ a) (occurrenceCount y₁ a))) +
          (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
            ((1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
                l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF)) =
        ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
          (l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
              BC (occurrenceCount x₁ a) (occurrenceCount y₁ a) +
            (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
                l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y₁ _ => by ring
    rw [hcomb]
    have hBF_any : |BF| ≤ 20000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ) := by
      have h1 := abs_sum_paired_iid_emp_sub_le (by omega : 1 ≤ M) P Q a
      have h2 : Real.sqrt ((p + q) / (M : ℝ)) ≤
          Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ) :=
        hsqrt_pq_le.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hk1_le)
      have hnn : 0 ≤ Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ) := by positivity
      linarith only [h1, h2, hnn]
    have hwt_nn : ∀ r₁ s₁ : ℕ,
        0 ≤ l1WeightClose M b logk r₁ s₁ ∧
        0 ≤ 1 - l1WeightLight M b r₁ s₁ - l1WeightClose M b logk r₁ s₁ := fun r₁ s₁ => by
      rw [l1WeightClose_eq, l1WeightLight_eq]
      have h1 := l1Ramp_bounds ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))
      have h2 := l1Ramp_bounds ((|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) /
        (l1Width M b logk r₁ s₁ / 4))
      have hsub_eq : 1 - l1Ramp ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8)) -
          (1 - l1Ramp ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))) *
            l1Ramp ((|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (l1Width M b logk r₁ s₁ / 4)) =
          (1 - l1Ramp ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))) *
            (1 - l1Ramp ((|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (l1Width M b logk r₁ s₁ / 4))) := by
        ring
      rw [hsub_eq]
      exact ⟨mul_nonneg (by linarith only [h1.2]) h2.1,
        mul_nonneg (by linarith only [h1.2]) (by linarith only [h2.2])⟩
    have hpt_any : ∀ x₁ y₁ : Fin M → Fin k,
        |l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
            BC (occurrenceCount x₁ a) (occurrenceCount y₁ a) +
          (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
              l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF| ≤
        (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a)) *
          (20000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ)) := fun x₁ y₁ => by
      have hr₁ : occurrenceCount x₁ a ≤ M := by
        have h : (occurrenceCount x₁ a : ℝ) ≤ (M : ℝ) := by
          rw [occurrenceCount_eq_sum]
          calc ∑ i : Fin M, (if x₁ i = a then (1 : ℝ) else 0)
              ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
            _ = (M : ℝ) := by simp
        exact_mod_cast h
      have hs₁ : occurrenceCount y₁ a ≤ M := by
        have h : (occurrenceCount y₁ a : ℝ) ≤ (M : ℝ) := by
          rw [occurrenceCount_eq_sum]
          calc ∑ i : Fin M, (if y₁ i = a then (1 : ℝ) else 0)
              ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
            _ = (M : ℝ) := by simp
        exact_mod_cast h
      have hBC := l1_close_branch_bias_any hk hM h4L hlog hL hb hb_hi hr₁ hs₁ P Q a
      have hwt := hwt_nn (occurrenceCount x₁ a) (occurrenceCount y₁ a)
      calc _ ≤ |l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
                BC (occurrenceCount x₁ a) (occurrenceCount y₁ a)| +
              |(1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
                  l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF| :=
            abs_add_le _ _
        _ = l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
                |BC (occurrenceCount x₁ a) (occurrenceCount y₁ a)| +
              (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
                  l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * |BF| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hwt.1, abs_of_nonneg hwt.2]
        _ ≤ l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
                (20000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ)) +
              (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
                  l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) *
                (20000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hBC hwt.1)
              (mul_le_mul_of_nonneg_left hBF_any hwt.2)
        _ = _ := by ring
    by_cases hpq_tiny : p + q < b / 128
    · -- Case `p + q < b / 128`: `1 - wL > 0 → r₁ > M b / 32 ∨ s₁ > M b / 32`.
      set R₁ : ℕ := Nat.floor ((M : ℝ) * b / 32)
      have hR1_ge : (M : ℝ) * b / 32 - 1 ≤ (R₁ : ℝ) := (Nat.sub_one_lt_floor _).le
      have hR1_le : (R₁ : ℝ) ≤ (M : ℝ) * b / 32 := Nat.floor_le (by positivity)
      have h1wL_ind : ∀ x₁ y₁ : Fin M → Fin k,
          1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) ≤
            (if R₁ < occurrenceCount x₁ a then (1 : ℝ) else 0) +
              (if R₁ < occurrenceCount y₁ a then (1 : ℝ) else 0) := fun x₁ y₁ => by
        have hw := l1Ramp_bounds ((((occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)) /
          (M : ℝ)) / (b / 8))
        by_cases hr : R₁ < occurrenceCount x₁ a
        · rw [l1WeightLight_eq]; simp only [hr, ↓reduceIte]; split_ifs <;> linarith only [hw.1,
          hw.2]
        · by_cases hs : R₁ < occurrenceCount y₁ a
          · rw [l1WeightLight_eq]; simp only [hr, hs, ↓reduceIte]; linarith only [hw.1, hw.2]
          · have hr' : (occurrenceCount x₁ a : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast not_lt.mp hr
            have hs' : (occurrenceCount y₁ a : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast not_lt.mp hs
            have hle : (((occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)) / (M : ℝ)) /
                (b / 8) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity), div_le_iff₀ hMpos]
              linarith only [hr', hs', hR1_le]
            rw [l1WeightLight_eq, l1Ramp_eq_one hle, sub_self]
            simp only [hr, hs, ↓reduceIte]; norm_num
      have hE1wL : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
            (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a)) ≤
          2 * (k : ℝ) ^ (-48 : ℤ) := by
        refine (Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun y₁ _ =>
          mul_le_mul_of_nonneg_left (h1wL_ind x₁ y₁)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans ?_
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [sum_paired_iid_left P Q a (f := fun r => if R₁ < r then (1 : ℝ) else 0),
          sum_paired_iid_right P Q a (g := fun s => if R₁ < s then (1 : ℝ) else 0)]
        have htail1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ b / 128 →
            ∑ r ∈ Finset.range (M + 1), binomialProb M r t * (if R₁ < r then (1 : ℝ) else 0) ≤
              (k : ℝ) ^ (-48 : ℤ) := fun t ht0 ht1 htb => by
          have h1 := sum_binomialProb_fallingEst_tail_le (N := M) (j := 0) (R := R₁) (Nat.zero_le M)
            (Nat.zero_le R₁) ht0 ht1
          simp only [fallingEst_zero, pow_zero, one_mul, Nat.sub_zero] at h1
          refine h1.trans ((Real.exp_le_exp.mpr ?_).trans
            (exp_neg_mul_log_le_zpow hk (n := 48) le_rfl))
          have hMt : 2 * (M : ℝ) * t ≤ (M : ℝ) * b / 64 := by
            have := mul_le_mul_of_nonneg_left htb (by positivity : 0 ≤ 2 * (M : ℝ))
            linarith only [this]
          have h48 : (48 : ℝ) * logk + 1 ≤ (2 : ℝ) ^ (21 : ℕ) * logk / 64 := by
            have : (49 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) / 64 := by norm_num
            have := mul_le_mul_of_nonneg_right this hlog_pos.le
            linarith only [this, hlog]
          push_cast; dsimp only [logk] at h48 hMb; linarith only [hMt, hR1_ge, hMb, h48]
        linarith only [htail1 p hp0 hp1 (by linarith only [hq0, hpq_tiny]),
          htail1 q hq0 hq1 (by linarith only [hp0, hpq_tiny])]
      have hkill := hk_pow_kill 40000 (by norm_num) (by norm_num)
      have htot_bd : |∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
            (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
                  BC (occurrenceCount x₁ a) (occurrenceCount y₁ a) +
                (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
                    l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF)| ≤
          (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
        have hstep : |∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
              (iid P M x₁).toReal * (iid Q M y₁).toReal *
                (l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
                    BC (occurrenceCount x₁ a) (occurrenceCount y₁ a) +
                  (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
                      l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF)| ≤
            ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
              (iid P M x₁).toReal * (iid Q M y₁).toReal *
                ((1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a)) *
                  (20000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₁ _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y₁ _ => ?_))
          rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
            abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hpt_any x₁ y₁)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        refine hstep.trans ?_
        have hpull : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
              (iid P M x₁).toReal * (iid Q M y₁).toReal *
                ((1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a)) *
                  (20000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ))) =
            (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
              (iid P M x₁).toReal * (iid Q M y₁).toReal *
                (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a))) *
              (20000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => by ring
        rw [hpull]
        calc _ ≤ (2 * (k : ℝ) ^ (-48 : ℤ)) *
                (20000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ)) :=
              mul_le_mul_of_nonneg_right hE1wL (by positivity)
          _ = Real.sqrt (logk / (M : ℝ)) *
                (40000 * (k : ℝ) ^ (1 / 25 : ℝ) * (k : ℝ) ^ (-48 : ℤ)) := by ring
          _ ≤ Real.sqrt (logk / (M : ℝ)) * ((1 / 8 : ℝ) * (k : ℝ) ^ (-15 : ℤ)) :=
              mul_le_mul_of_nonneg_left hkill (Real.sqrt_nonneg _)
          _ = (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by ring
      have hnn1 : 0 ≤ 2100 * Real.sqrt ((p + q) * logk / (M : ℝ)) / (L : ℝ) := by positivity
      have hnn2 : 0 ≤ Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by positivity
      linarith only [htot_bd, hnn1, hnn2]
    · -- Case `b / 128 ≤ p + q`: split first-half `(x₁, y₁)` into good event `G₁` and bad event.
      push Not at hpq_tiny
      have hpq_pos : 0 < p + q := by linarith only [hb, hpq_tiny]
      set δ₁ : ℝ := 44 * Real.sqrt ((p + q) * logk / (M : ℝ))
      have hδ1_pos : 0 < δ₁ := by positivity
      have hMpq : (2 : ℝ) ^ (14 : ℕ) * logk ≤ (M : ℝ) * (p + q) := by
        have := mul_le_mul_of_nonneg_left hpq_tiny hMpos.le
        calc (2 : ℝ) ^ (14 : ℕ) * logk = ((M : ℝ) * b) / 128 := by rw [hMb]; norm_num; ring
          _ = (M : ℝ) * (b / 128) := by ring
          _ ≤ (M : ℝ) * (p + q) := this
      have hδ1_le_pq : δ₁ / 2 ≤ (1 / 4 : ℝ) * (p + q) := by
        have hsq : (δ₁ / 2) ^ 2 ≤ ((1 / 4 : ℝ) * (p + q)) ^ 2 := by
          dsimp only [δ₁]
          rw [show 44 * Real.sqrt ((p + q) * logk / (M : ℝ)) / 2 =
              22 * Real.sqrt ((p + q) * logk / (M : ℝ)) by ring, mul_pow,
            Real.sq_sqrt (by positivity)]
          have hdiv : logk / (M : ℝ) ≤ (p + q) / (2 : ℝ) ^ (14 : ℕ) := by
            rw [div_le_div_iff₀ hMpos (by positivity)]; linarith only [hMpq]
          calc (22 : ℝ) ^ 2 * ((p + q) * logk / (M : ℝ))
              = (22 : ℝ) ^ 2 * (p + q) * (logk / (M : ℝ)) := by ring
            _ ≤ (22 : ℝ) ^ 2 * (p + q) * ((p + q) / (2 : ℝ) ^ (14 : ℕ)) := by gcongr
            _ = ((22 : ℝ) ^ 2 / (2 : ℝ) ^ (14 : ℕ)) * (p + q) ^ 2 := by ring
            _ ≤ (1 / 16 : ℝ) * (p + q) ^ 2 := by
                have hle : (22 : ℝ) ^ 2 / (2 : ℝ) ^ (14 : ℕ) ≤ 1 / 16 := by norm_num
                exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
            _ = ((1 / 4 : ℝ) * (p + q)) ^ 2 := by ring
        have h1 : 0 ≤ δ₁ / 2 := by positivity
        have h2 : 0 ≤ (1 / 4 : ℝ) * (p + q) := by positivity
        nlinarith only [hsq, h1, h2]
      have hP_diff : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
            (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (if δ₁ ≤ |(((occurrenceCount x₁ a : ℝ) - (occurrenceCount y₁ a : ℝ)) / (M : ℝ)) -
                  (p - q)| then (1 : ℝ) else 0) ≤
          4 * (k : ℝ) ^ (-48 : ℤ) := by
        refine (paired_bernstein_diff_tail_le (by omega) P Q a hδ1_pos).trans ?_
        refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ?_).trans
          (exp_neg_mul_log_le_zpow hk (n := 48) le_rfl)) (by norm_num)
        simp only [neg_mul, neg_div, neg_le_neg_iff]
        have hnum : (M : ℝ) * (δ₁ / 2) ^ 2 = 484 * ((p + q) * logk) := by
          dsimp only [δ₁]
          rw [show 44 * Real.sqrt ((p + q) * logk / (M : ℝ)) / 2 =
              22 * Real.sqrt ((p + q) * logk / (M : ℝ)) by ring, mul_pow,
            Real.sq_sqrt (by positivity)]
          field_simp [hMpos.ne']; ring
        rw [hnum, le_div_iff₀ (by positivity)]
        have hden : 8 * (p + q + δ₁ / 2) ≤ 10 * (p + q) := by linarith only [hδ1_le_pq]
        have hmul := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 48 * logk)
        linarith only [hmul, show 48 * logk * (10 * (p + q)) = 480 * ((p + q) * logk) by ring,
          show (0 : ℝ) ≤ (p + q) * logk by positivity]
      have hP_lo : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
            (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (if (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) ≤
                  (M : ℝ) * (p + q) / 4 then (1 : ℝ) else 0) ≤
          (k : ℝ) ^ (-48 : ℤ) := by
        refine (paired_bernstein_sum_lower_le P Q a hpq_pos).trans ?_
        have h1 : Real.exp (-(M : ℝ) * (p + q) / 80) ≤ (k : ℝ) ^ (-100 : ℤ) := by
          refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_mul_log_le_zpow hk (n := 100) le_rfl)
          have h100 : (100 : ℝ) * logk ≤ (2 : ℝ) ^ (14 : ℕ) * logk / 80 := by
            have : (100 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) / 80 := by norm_num
            have := mul_le_mul_of_nonneg_right this hlog_pos.le
            linarith only [this]
          linarith only [hMpq, h100]
        have h2k : (2 : ℝ) ≤ (k : ℝ) ^ (52 : ℤ) := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          calc (2 : ℝ) ≤ (k : ℝ) ^ (1 : ℕ) := by simpa using this
            _ ≤ (k : ℝ) ^ (52 : ℕ) := pow_le_pow_right₀ hk_ge1 (by omega)
            _ = (k : ℝ) ^ (52 : ℤ) := by norm_cast
        have hprod : (k : ℝ) ^ (52 : ℤ) * (k : ℝ) ^ (-100 : ℤ) = (k : ℝ) ^ (-48 : ℤ) := by
          rw [← zpow_add₀ hk_pos.ne']; norm_num
        have h2 := mul_le_mul_of_nonneg_right h2k (zpow_nonneg hk_pos.le (-100 : ℤ))
        linarith only [h1, h2, hprod]
      have hP_hi : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
            (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)
                then (1 : ℝ) else 0) ≤
          (k : ℝ) ^ (-48 : ℤ) := by
        refine (paired_bernstein_sum_upper_le P Q a hpq_pos).trans ?_
        have h1 : Real.exp (-(M : ℝ) * (p + q) / 3) ≤ (k : ℝ) ^ (-100 : ℤ) := by
          refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_mul_log_le_zpow hk (n := 100) le_rfl)
          have h100 : (100 : ℝ) * logk ≤ (2 : ℝ) ^ (14 : ℕ) * logk / 3 := by
            have : (100 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) / 3 := by norm_num
            have := mul_le_mul_of_nonneg_right this hlog_pos.le
            linarith only [this]
          linarith only [hMpq, h100]
        have h2k : (2 : ℝ) ≤ (k : ℝ) ^ (52 : ℤ) := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          calc (2 : ℝ) ≤ (k : ℝ) ^ (1 : ℕ) := by simpa using this
            _ ≤ (k : ℝ) ^ (52 : ℕ) := pow_le_pow_right₀ hk_ge1 (by omega)
            _ = (k : ℝ) ^ (52 : ℤ) := by norm_cast
        have hprod : (k : ℝ) ^ (52 : ℤ) * (k : ℝ) ^ (-100 : ℤ) = (k : ℝ) ^ (-48 : ℤ) := by
          rw [← zpow_add₀ hk_pos.ne']; norm_num
        have h2 := mul_le_mul_of_nonneg_right h2k (zpow_nonneg hk_pos.le (-100 : ℤ))
        linarith only [h1, h2, hprod]
      -- Pointwise bound on every `(x₁, y₁)`: good term + bad indicator * `20000 * √(logk / M) *
      -- k^(1/25)`.
      let B : ℝ := 20000 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (1 / 25 : ℝ)
      let Gbd : ℝ := 2100 * Real.sqrt ((p + q) * logk / (M : ℝ)) / (L : ℝ) +
        (1 / 4 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ)
      have hGbd_nn : 0 ≤ Gbd := by positivity
      have hpt_split : ∀ x₁ y₁ : Fin M → Fin k,
          |l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
              BC (occurrenceCount x₁ a) (occurrenceCount y₁ a) +
            (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
                l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF| ≤
          Gbd +
            ((if (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) ≤
                  (M : ℝ) * (p + q) / 4 then (1 : ℝ) else 0) +
              (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)
                  then (1 : ℝ) else 0) +
              (if δ₁ ≤ |(((occurrenceCount x₁ a : ℝ) - (occurrenceCount y₁ a : ℝ)) / (M : ℝ)) -
                  (p - q)| then (1 : ℝ) else 0)) * B := by
        intro x₁ y₁
        set r₁ := occurrenceCount x₁ a
        set s₁ := occurrenceCount y₁ a
        have hany1 : |l1WeightClose M b logk r₁ s₁ * BC r₁ s₁ +
              (1 - l1WeightLight M b r₁ s₁ - l1WeightClose M b logk r₁ s₁) * BF| ≤ B := by
          have hw := l1Ramp_bounds ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))
          have h1w : 1 - l1WeightLight M b r₁ s₁ ≤ 1 := by
            rw [l1WeightLight_eq]; linarith only [hw.1]
          exact (hpt_any x₁ y₁).trans (by
            have := mul_le_mul_of_nonneg_right h1w (by positivity : 0 ≤ B)
            linarith only [this])
        by_cases hE1 : (r₁ : ℝ) + (s₁ : ℝ) ≤ (M : ℝ) * (p + q) / 4
        · simp only [hE1, ↓reduceIte]
          have hge1 : (1 : ℝ) ≤ 1 + (if 8 * (M : ℝ) * (p + q) ≤ (r₁ : ℝ) + (s₁ : ℝ) then 1 else 0) +
              (if δ₁ ≤ |(((r₁ : ℝ) - (s₁ : ℝ)) / (M : ℝ)) - (p - q)| then 1 else 0) := by
            split_ifs <;> norm_num
          have hmul := mul_le_mul_of_nonneg_right hge1 (by positivity : 0 ≤ B)
          linarith only [hany1, hGbd_nn, hmul]
        · by_cases hE2 : 8 * (M : ℝ) * (p + q) ≤ (r₁ : ℝ) + (s₁ : ℝ)
          · simp only [hE1, hE2, ↓reduceIte]
            have hge1 : (1 : ℝ) ≤ 0 + 1 +
                (if δ₁ ≤ |(((r₁ : ℝ) - (s₁ : ℝ)) / (M : ℝ)) - (p - q)| then 1 else 0) := by
              split_ifs <;> norm_num
            have hmul := mul_le_mul_of_nonneg_right hge1 (by positivity : 0 ≤ B)
            linarith only [hany1, hGbd_nn, hmul]
          · by_cases hE3 : δ₁ ≤ |(((r₁ : ℝ) - (s₁ : ℝ)) / (M : ℝ)) - (p - q)|
            · simp only [hE1, hE2, hE3, ↓reduceIte]
              linarith only [hany1, hGbd_nn]
            · -- Good event `G₁` holds!
              have hE1' : (M : ℝ) * (p + q) / 4 < (r₁ : ℝ) + (s₁ : ℝ) := not_le.mp hE1
              have hE2' : (r₁ : ℝ) + (s₁ : ℝ) < 8 * (M : ℝ) * (p + q) := not_le.mp hE2
              have hE3' : |(((r₁ : ℝ) - (s₁ : ℝ)) / (M : ℝ)) - (p - q)| < δ₁ := not_le.mp hE3
              set S := l1EffSum M b r₁ s₁
              set W := l1Width M b logk r₁ s₁
              have hS_lo : (p + q) / 8 ≤ S := by
                dsimp only [S]; rw [l1EffSum_eq]
                refine le_trans ?_ (le_max_right _ _)
                rw [le_div_iff₀ hMpos]; linarith only [hE1', hMpos, hpq_pos]
              have hS_hi : S ≤ 8 * (p + q) := by
                dsimp only [S]; rw [l1EffSum_eq]
                refine max_le (by linarith only [hpq_tiny]) ?_
                rw [div_le_iff₀ hMpos]; linarith only [hE2']
              have hSpos : 0 < S := by linarith only [hpq_pos, hS_lo]
              have hWpos : 0 < W := by dsimp only [W]; rw [l1Width_eq]; positivity
              have hWsq : W ^ 2 = (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) := by
                dsimp only [W]; rw [l1Width_eq, mul_pow, Real.sq_sqrt (by positivity)]
              have hW_lo : 720 * Real.sqrt ((p + q) * logk / (M : ℝ)) ≤ W := by
                have hsq : (720 * Real.sqrt ((p + q) * logk / (M : ℝ))) ^ 2 ≤ W ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (by positivity), hWsq]
                  have h1 : (720 : ℝ) ^ 2 * ((p + q) * logk / (M : ℝ)) ≤
                      (2048 : ℝ) ^ 2 * (((p + q) / 8) * logk / (M : ℝ)) := by
                    have hle : (720 : ℝ) ^ 2 ≤ (2048 : ℝ) ^ 2 / 8 := by norm_num
                    have := mul_le_mul_of_nonneg_right hle
                      (by positivity : 0 ≤ (p + q) * logk / (M : ℝ))
                    linarith only [this, show (2048 : ℝ) ^ 2 * (((p + q) / 8) * logk / (M : ℝ)) =
                      ((2048 : ℝ) ^ 2 / 8) * ((p + q) * logk / (M : ℝ)) by ring]
                  have h2 : (2048 : ℝ) ^ 2 * (((p + q) / 8) * logk / (M : ℝ)) ≤
                      (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) := by gcongr
                  linarith only [h1, h2]
                have hrt := Real.sqrt_nonneg ((p + q) * logk / (M : ℝ))
                nlinarith only [hsq, hWpos, hrt]
              have hW_hi : W ≤ 6000 * Real.sqrt ((p + q) * logk / (M : ℝ)) := by
                have hsq : W ^ 2 ≤ (6000 * Real.sqrt ((p + q) * logk / (M : ℝ))) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (by positivity), hWsq]
                  have h1 : (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) ≤
                      (2048 : ℝ) ^ 2 * ((8 * (p + q)) * logk / (M : ℝ)) := by gcongr
                  have h2 : (2048 : ℝ) ^ 2 * ((8 * (p + q)) * logk / (M : ℝ)) ≤
                      (6000 : ℝ) ^ 2 * ((p + q) * logk / (M : ℝ)) := by
                    have hle : (2048 : ℝ) ^ 2 * 8 ≤ (6000 : ℝ) ^ 2 := by norm_num
                    have := mul_le_mul_of_nonneg_right hle
                      (by positivity : 0 ≤ (p + q) * logk / (M : ℝ))
                    linarith only [this, show (2048 : ℝ) ^ 2 * ((8 * (p + q)) * logk / (M : ℝ)) =
                      ((2048 : ℝ) ^ 2 * 8) * ((p + q) * logk / (M : ℝ)) by ring]
                  linarith only [h1, h2]
                have hrt := Real.sqrt_nonneg ((p + q) * logk / (M : ℝ))
                nlinarith only [hsq, hWpos, hrt]
              have hδ1_le_W16 : δ₁ ≤ W / 16 := by
                dsimp only [δ₁]
                linarith only [hW_lo, Real.sqrt_nonneg ((p + q) * logk / (M : ℝ))]
              have hwt := hwt_nn r₁ s₁
              have hwC_le1 : l1WeightClose M b logk r₁ s₁ ≤ 1 := by
                rw [l1WeightClose_eq, l1WeightLight_eq]
                have h1 := l1Ramp_bounds ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))
                have h2 := l1Ramp_bounds ((|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (W / 4))
                have h1' : 1 - l1Ramp ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8)) ≤ 1 := by
                  linarith only [h1.1]
                exact (mul_le_mul h1' h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
              have hwF_le1 : 1 - l1WeightLight M b r₁ s₁ - l1WeightClose M b logk r₁ s₁ ≤ 1 := by
                have h1 := l1Ramp_bounds ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))
                have hwL0 : 0 ≤ l1WeightLight M b r₁ s₁ := by rw [l1WeightLight_eq]; exact h1.1
                linarith only [hwL0, hwt.1]
              have hterm2 : |l1WeightClose M b logk r₁ s₁ * BC r₁ s₁| ≤
                  2100 * Real.sqrt ((p + q) * logk / (M : ℝ)) / (L : ℝ) +
                    (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
                by_cases hwC0 : l1WeightClose M b logk r₁ s₁ = 0
                · rw [hwC0, zero_mul, abs_zero]; positivity
                · have hrC_lt : (|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (W / 4) < 1 := by
                    by_contra hge; push Not at hge; dsimp only [W] at hge
                    exact hwC0 (by rw [l1WeightClose_eq, l1Ramp_eq_zero hge, mul_zero])
                  have hrC_W4 : |(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ) < W / 4 :=
                    (div_lt_one (by positivity)).mp hrC_lt
                  have hdiff_le : |p - q| ≤ W / 2 := by
                    have htri := abs_sub_le (p - q) (((r₁ : ℝ) - (s₁ : ℝ)) / (M : ℝ)) 0
                    rw [sub_zero, sub_zero, abs_sub_comm (p - q)] at htri
                    rw [abs_div, abs_of_pos hMpos] at htri
                    linarith only [htri, hrC_W4, hE3', hδ1_le_W16, hWpos]
                  have hBC_good := l1_close_branch_bias_good hk hM hL1 h4L hlog hL hb hMb P Q a
                    hpq_tiny hS_lo hdiff_le
                  have hmain : W / (3 * (L : ℝ)) ≤
                      2100 * Real.sqrt ((p + q) * logk / (M : ℝ)) / (L : ℝ) := by
                    calc W / (3 * (L : ℝ))
                        ≤ (6000 * Real.sqrt ((p + q) * logk / (M : ℝ))) / (3 * (L : ℝ)) :=
                          div_le_div_of_nonneg_right hW_hi (by positivity)
                      _ = 2000 * (Real.sqrt ((p + q) * logk / (M : ℝ)) / (L : ℝ)) := by ring
                      _ ≤ 2100 * (Real.sqrt ((p + q) * logk / (M : ℝ)) / (L : ℝ)) := by
                          have : 0 ≤ Real.sqrt ((p + q) * logk / (M : ℝ)) / (L : ℝ) := by positivity
                          linarith only [this]
                      _ = 2100 * Real.sqrt ((p + q) * logk / (M : ℝ)) / (L : ℝ) := by ring
                  have htail : 10 * W * (k : ℝ) ^ (-20 : ℤ) ≤
                      (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
                    have hW_rt : W ≤ 9000 * Real.sqrt (logk / (M : ℝ)) := by
                      have hrt2 : Real.sqrt ((p + q) * logk / (M : ℝ)) ≤
                          Real.sqrt 2 * Real.sqrt (logk / (M : ℝ)) := by
                        rw [← Real.sqrt_mul (by norm_num)]
                        apply Real.sqrt_le_sqrt
                        rw [show (2 : ℝ) * (logk / (M : ℝ)) = 2 * logk / (M : ℝ) by ring]
                        exact div_le_div_of_nonneg_right
                          (mul_le_mul_of_nonneg_right (by linarith only [hp1, hq1]) hlog_pos.le)
                          hMpos.le
                      have hsq2 : Real.sqrt 2 ≤ 3 / 2 :=
                        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
                      have hmul := mul_le_mul_of_nonneg_right hsq2
                        (Real.sqrt_nonneg (logk / (M : ℝ)))
                      linarith only [hW_hi, hrt2, hmul]
                    have hk5 : (720000 : ℝ) ≤ (k : ℝ) ^ (5 : ℤ) := by
                      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                      have h1 : (720000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
                      have h2 : (2 : ℝ) ^ (20 : ℕ) ≤ Real.exp 20 := by
                        calc (2 : ℝ) ^ (20 : ℕ) ≤ (Real.exp 1) ^ (20 : ℕ) :=
                              pow_le_pow_left₀ (by norm_num) he2 20
                          _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
                      have h3 : Real.exp 20 ≤ (k : ℝ) ^ (5 : ℤ) := by
                        calc Real.exp 20 ≤ Real.exp (5 * logk) :=
                              Real.exp_le_exp.mpr (by linarith only [hlog])
                          _ = (k : ℝ) ^ (5 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
                          _ = (k : ℝ) ^ (5 : ℤ) := by rw [← Real.rpow_intCast]; norm_cast
                      linarith only [h1, h2, h3]
                    have hkprod : (k : ℝ) ^ (5 : ℤ) * (k : ℝ) ^ (-20 : ℤ) =
                      (k : ℝ) ^ (-15 : ℤ) := by
                      rw [← zpow_add₀ hk_pos.ne']; norm_num
                    have h90 : 90000 * (k : ℝ) ^ (-20 : ℤ) ≤ (1 / 8 : ℝ) * (k : ℝ) ^ (-15 : ℤ) := by
                      have hmul := mul_le_mul_of_nonneg_right hk5 (zpow_nonneg hk_pos.le (-20 : ℤ))
                      linarith only [hmul, hkprod]
                    calc 10 * W * (k : ℝ) ^ (-20 : ℤ)
                        ≤ 10 * (9000 * Real.sqrt (logk / (M : ℝ))) * (k : ℝ) ^ (-20 : ℤ) := by
                          gcongr
                      _ = Real.sqrt (logk / (M : ℝ)) * (90000 * (k : ℝ) ^ (-20 : ℤ)) := by ring
                      _ ≤ Real.sqrt (logk / (M : ℝ)) * ((1 / 8 : ℝ) * (k : ℝ) ^ (-15 : ℤ)) :=
                          mul_le_mul_of_nonneg_left h90 (Real.sqrt_nonneg _)
                      _ = (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by ring
                  rw [abs_mul, abs_of_nonneg hwt.1]
                  calc l1WeightClose M b logk r₁ s₁ * |BC r₁ s₁|
                      ≤ 1 * |BC r₁ s₁| := mul_le_mul_of_nonneg_right hwC_le1 (abs_nonneg _)
                    _ = |BC r₁ s₁| := one_mul _
                    _ ≤ _ := by linarith only [hBC_good, hmain, htail]
              have hterm3 : |(1 - l1WeightLight M b r₁ s₁ - l1WeightClose M b logk r₁ s₁) * BF| ≤
                  (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
                by_cases hwF0 : 1 - l1WeightLight M b r₁ s₁ - l1WeightClose M b logk r₁ s₁ = 0
                · rw [hwF0, zero_mul, abs_zero]; positivity
                · have hrC_gt : 1 / 2 < (|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (W / 4) := by
                    by_contra hle; push Not at hle; dsimp only [W] at hle
                    apply hwF0
                    rw [l1WeightClose_eq, l1Ramp_eq_one hle, mul_one]; ring
                  have hrC_W8 : W / 8 < |(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ) := by
                    have := (lt_div_iff₀ (by positivity : 0 < W / 4)).mp hrC_gt
                    linarith only [this]
                  have hfar : δ₁ ≤ |p - q| := by
                    have htri := abs_sub_le (((r₁ : ℝ) - (s₁ : ℝ)) / (M : ℝ)) (p - q) 0
                    rw [sub_zero, sub_zero, abs_div, abs_of_pos hMpos] at htri
                    linarith only [htri, hrC_W8, hE3', hδ1_le_W16]
                  have hBF_far := abs_sum_paired_iid_emp_sub_far_le (M := M) (by omega) P Q a
                    hδ1_pos hfar
                  have hBF_bd : |BF| ≤ 4 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-24 : ℤ) := by
                    have hsq4 : Real.sqrt (4 * (k : ℝ) ^ (-48 : ℤ)) = 2 * (k : ℝ) ^ (-24 : ℤ) := by
                      have hsq : 4 * (k : ℝ) ^ (-48 : ℤ) = (2 * (k : ℝ) ^ (-24 : ℤ)) ^ 2 := by
                        rw [mul_pow, ← zpow_natCast ((k : ℝ) ^ (-24 : ℤ)) 2, ← zpow_mul]; norm_num
                      rw [hsq, Real.sqrt_sq (by positivity)]
                    calc |BF|
                        ≤ 2 * Real.sqrt ((p + q) / (M : ℝ)) *
                            Real.sqrt (4 * (k : ℝ) ^ (-48 : ℤ)) :=
                          hBF_far.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hP_diff)
                            (by positivity))
                      _ ≤ 2 * Real.sqrt (logk / (M : ℝ)) * (2 * (k : ℝ) ^ (-24 : ℤ)) := by
                          rw [hsq4]; gcongr
                      _ = 4 * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-24 : ℤ) := by ring
                  have hk9 : (32 : ℝ) ≤ (k : ℝ) ^ (9 : ℤ) := by
                    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                    calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
                      _ ≤ (k : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) this 5
                      _ ≤ (k : ℝ) ^ (9 : ℕ) := pow_le_pow_right₀ hk_ge1 (by omega)
                      _ = (k : ℝ) ^ (9 : ℤ) := by norm_cast
                  have hkprod : (k : ℝ) ^ (9 : ℤ) * (k : ℝ) ^ (-24 : ℤ) = (k : ℝ) ^ (-15 : ℤ) := by
                    rw [← zpow_add₀ hk_pos.ne']; norm_num
                  have h4le : 4 * (k : ℝ) ^ (-24 : ℤ) ≤ (1 / 8 : ℝ) * (k : ℝ) ^ (-15 : ℤ) := by
                    have hmul := mul_le_mul_of_nonneg_right hk9 (zpow_nonneg hk_pos.le (-24 : ℤ))
                    linarith only [hmul, hkprod]
                  rw [abs_mul, abs_of_nonneg hwt.2]
                  calc (1 - l1WeightLight M b r₁ s₁ - l1WeightClose M b logk r₁ s₁) * |BF|
                      ≤ 1 * |BF| := mul_le_mul_of_nonneg_right hwF_le1 (abs_nonneg _)
                    _ = |BF| := one_mul _
                    _ ≤ Real.sqrt (logk / (M : ℝ)) * (4 * (k : ℝ) ^ (-24 : ℤ)) := by
                        linarith only [hBF_bd]
                    _ ≤ Real.sqrt (logk / (M : ℝ)) * ((1 / 8 : ℝ) * (k : ℝ) ^ (-15 : ℤ)) :=
                        mul_le_mul_of_nonneg_left h4le (Real.sqrt_nonneg _)
                    _ = (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by ring
              have hbad_nn : 0 ≤ ((if (r₁ : ℝ) + (s₁ : ℝ) ≤
                (M : ℝ) * (p + q) / 4 then (1 : ℝ) else 0) +
                    (if 8 * (M : ℝ) * (p + q) ≤ (r₁ : ℝ) + (s₁ : ℝ) then (1 : ℝ) else 0) +
                    (if δ₁ ≤ |(((r₁ : ℝ) - (s₁ : ℝ)) / (M : ℝ)) - (p -
                      q)| then (1 : ℝ) else 0)) * B := by
                simp only [hE1, hE2, hE3, ↓reduceIte]; positivity
              have htri := (abs_add_le _ _).trans (add_le_add hterm2 hterm3)
              dsimp only [Gbd]
              linarith only [htri, hbad_nn]
      -- Sum `hpt_split` over `(x₁, y₁)`!
      have hsum_split : |∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
            (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a) *
                  BC (occurrenceCount x₁ a) (occurrenceCount y₁ a) +
                (1 - l1WeightLight M b (occurrenceCount x₁ a) (occurrenceCount y₁ a) -
                    l1WeightClose M b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)) * BF)| ≤
          ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
            (Gbd +
              ((if (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) ≤
                    (M : ℝ) * (p + q) / 4 then (1 : ℝ) else 0) +
                (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)
                    then (1 : ℝ) else 0) +
                (if δ₁ ≤ |(((occurrenceCount x₁ a : ℝ) - (occurrenceCount y₁ a : ℝ)) / (M : ℝ)) -
                    (p - q)| then (1 : ℝ) else 0)) * B) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x₁ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y₁ _ => ?_))
        rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hpt_split x₁ y₁)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      refine hsum_split.trans ?_
      have hexp : ∀ x₁ y₁ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid Q M y₁).toReal *
            (Gbd +
              ((if (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) ≤
                    (M : ℝ) * (p + q) / 4 then (1 : ℝ) else 0) +
                (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)
                    then (1 : ℝ) else 0) +
                (if δ₁ ≤ |(((occurrenceCount x₁ a : ℝ) - (occurrenceCount y₁ a : ℝ)) / (M : ℝ)) -
                    (p - q)| then (1 : ℝ) else 0)) * B) =
          (iid P M x₁).toReal * (iid Q M y₁).toReal * Gbd +
            (((iid P M x₁).toReal * (iid Q M y₁).toReal *
                (if (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) ≤
                    (M : ℝ) * (p + q) / 4 then (1 : ℝ) else 0)) +
              ((iid P M x₁).toReal * (iid Q M y₁).toReal *
                (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)
                    then (1 : ℝ) else 0)) +
              ((iid P M x₁).toReal * (iid Q M y₁).toReal *
                (if δ₁ ≤ |(((occurrenceCount x₁ a : ℝ) - (occurrenceCount y₁ a : ℝ)) / (M : ℝ)) -
                    (p - q)| then (1 : ℝ) else 0))) * B := fun _ _ => by ring
      have hGbd_sum : ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid Q M y₁).toReal * Gbd = Gbd := by
        simp_rw [← Finset.sum_mul, htot1, one_mul]
      simp_rw [hexp, Finset.sum_add_distrib]
      rw [hGbd_sum]
      simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
      have hbad_sum :
          (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (if (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) ≤
                  (M : ℝ) * (p + q) / 4 then (1 : ℝ) else 0)) +
          (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)
                  then (1 : ℝ) else 0)) +
          (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (if δ₁ ≤ |(((occurrenceCount x₁ a : ℝ) - (occurrenceCount y₁ a : ℝ)) / (M : ℝ)) -
                  (p - q)| then (1 : ℝ) else 0)) ≤
          6 * (k : ℝ) ^ (-48 : ℤ) := by linarith only [hP_lo, hP_hi, hP_diff]
      have hkill := hk_pow_kill 120000 (by norm_num) (by norm_num)
      have hbad_bd :
          ((∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (if (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ) ≤
                  (M : ℝ) * (p + q) / 4 then (1 : ℝ) else 0)) +
          (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (if 8 * (M : ℝ) * (p + q) ≤ (occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ)
                  then (1 : ℝ) else 0)) +
          (∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, (iid P M x₁).toReal * (iid Q M y₁).toReal *
              (if δ₁ ≤ |(((occurrenceCount x₁ a : ℝ) - (occurrenceCount y₁ a : ℝ)) / (M : ℝ)) -
                  (p - q)| then (1 : ℝ) else 0))) * B ≤
          (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by
        calc _ ≤ (6 * (k : ℝ) ^ (-48 : ℤ)) * B :=
              mul_le_mul_of_nonneg_right hbad_sum (by positivity)
          _ = Real.sqrt (logk / (M : ℝ)) *
                (120000 * (k : ℝ) ^ (1 / 25 : ℝ) * (k : ℝ) ^ (-48 : ℤ)) := by
              dsimp only [B]; ring
          _ ≤ Real.sqrt (logk / (M : ℝ)) * ((1 / 8 : ℝ) * (k : ℝ) ^ (-15 : ℤ)) :=
              mul_le_mul_of_nonneg_left hkill (Real.sqrt_nonneg _)
          _ = (1 / 8 : ℝ) * Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by ring
      dsimp only [Gbd]
      linarith only [hbad_bd]
  have hrew_add : ∀ a b c : ℝ, a + b + c = a + (b + c) := fun _ _ _ => add_assoc _ _ _
  rw [hrew_add]
  have hnn : 0 ≤ Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := by positivity
  exact (abs_add_le _ _).trans (by linarith only [hbranch1, hbranch23, hnn])

/-! ### Part 4: Sublinear `ℓ₁`-distance upper bound and complete Lemma 7 -/

private lemma sum_paired_iid_indicator_eq_toOuterMeasure_u {α : Type*} [Fintype α] {N : ℕ}
    (P₁ P₂ : PMF α) (A : (Fin N → α) × (Fin N → α) → Prop) [DecidablePred A] :
    ∑ x : Fin N → α, ∑ y : Fin N → α,
        (iid P₁ N x).toReal * (iid P₂ N y).toReal * (if A (x, y) then (1 : ℝ) else 0) =
      (((iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y)).toOuterMeasure
        {xy | A xy}).toReal := by
  classical
  let μ := (iid P₁ N).bind fun x => (iid P₂ N).map fun y => (x, y)
  have hμ : ∀ x y : Fin N → α, (μ (x, y)).toReal = (iid P₁ N x).toReal * (iid P₂ N y).toReal := by
    intro x y
    have hval : μ (x, y) = iid P₁ N x * iid P₂ N y := by
      dsimp only [μ]
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
      · congr 1
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'
          have hne : (x, y) ≠ (x, y') := fun h => hy' (congrArg Prod.snd h).symm
          simp [hne]
        · simp
      · intro x' _ hx'
        have h0 : (PMF.map (fun y' => (x', y')) (iid P₂ N)) (x, y) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hne : (x, y) ≠ (x', y') := fun h => hx' (congrArg Prod.fst h).symm
          simp [hne]
        rw [h0, mul_zero]
      · simp
    rw [hval, ENNReal.toReal_mul]
  change _ = (μ.toOuterMeasure {xy | A xy}).toReal
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun xy _ => by
    by_cases hxy : A xy
    · rw [Set.indicator_of_mem hxy]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hxy]; exact ENNReal.zero_ne_top)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : A (x, y)
  · simp only [hxy, ↓reduceIte, mul_one, Set.indicator_of_mem (Set.mem_ofPred.mpr hxy), hμ x y]
  · simp only [hxy, ↓reduceIte, mul_zero,
      Set.indicator_of_notMem (mt Set.mem_ofPred.mp hxy), ENNReal.toReal_zero]

private lemma rpow_ge_of_pow_two_le_u {k m n : ℕ} {α : ℝ}
    (hk : 2 ^ m ≤ k) (hα : 0 ≤ α) (hmn : (n : ℝ) ≤ (m : ℝ) * α) :
    (2 : ℝ) ^ n ≤ (k : ℝ) ^ α := by
  have hk_real : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk
  calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmn
    _ = ((2 : ℝ) ^ (m : ℝ)) ^ α := Real.rpow_mul (by norm_num) (m : ℝ) α
    _ = ((2 : ℝ) ^ m) ^ α := by rw [Real.rpow_natCast]
    _ ≤ (k : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hk_real hα

/-- **Lemma 7 upper bound (`lemma estimate diamond`, `main.tex:655-659`)**: For `k ≥ 2 ^ 3200`,
`α = 1 / 8`, `γ = 2 ^ 60`, and every `ε ∈ (0, 1)`, the universal sample-split estimator
`l1DistanceEstimator k N` using `N = ⌈(γ / ε²) * (k / log k)⌉` paired samples from `(P₁, P₂)`
estimates `ℓ₁(P₁, P₂)` to within `< ε` with failure probability `≤ exp (-k ^ α)`. -/
theorem lemma7_l1_upper :
    ∃ (k₀ : ℕ) (α γ : ℝ), 0 < α ∧ 0 < γ ∧
      ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε < 1 →
        let N : ℕ := Nat.ceil ((γ / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
        IsL1DistanceEstimator (l1DistanceEstimator k N) ε (Real.exp (-(k : ℝ) ^ α)) := by
  refine ⟨2 ^ 3200, 1 / 8, (2 : ℝ) ^ (60 : ℕ), by norm_num, by positivity, ?_⟩
  intro k hk ε hε0 hε1 N
  have hk2 : 2 ≤ k := le_trans (Nat.le_self_pow (by norm_num) 2) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  set logk := Real.log (k : ℝ)
  have hlog : 1600 ≤ logk := by
    have hk_real : (2 : ℝ) ^ (3200 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))
      rw [one_div, Real.log_inv] at h
      linarith only [h]
    have h1 := Real.log_le_log (by positivity) hk_real
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith only [h1, hlog2]
  have hlog_pos : 0 < logk := by linarith only [hlog]
  have hlog_le_pow : logk ≤ (k : ℝ) ^ (2 / 25 : ℝ) := by
    have h1 : (1 / 25 : ℝ) * logk ≤ (k : ℝ) ^ (1 / 25 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos (1 / 25 : ℝ))
      rw [Real.log_rpow hk_pos] at this
      linarith only [this]
    have h25 : (25 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) := by
      have h2 := rpow_ge_of_pow_two_le_u (m := 3200) (n := 5) (α := 1 / 25)
        hk (by norm_num) (by norm_num)
      linarith only [h2, show (25 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) by norm_num]
    calc logk = 25 * ((1 / 25 : ℝ) * logk) := by ring
      _ ≤ (k : ℝ) ^ (1 / 25 : ℝ) * (k : ℝ) ^ (1 / 25 : ℝ) :=
          mul_le_mul h25 h1 (by positivity) (Real.rpow_nonneg hk_pos.le _)
      _ = (k : ℝ) ^ (2 / 25 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
  have hlog_le_k : logk ≤ (k : ℝ) := by
    calc logk ≤ (k : ℝ) ^ (2 / 25 : ℝ) := hlog_le_pow
      _ ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  have hN_ge : ((2 : ℝ) ^ (60 : ℕ) / ε ^ 2) * ((k : ℝ) / logk) ≤ (N : ℝ) := Nat.le_ceil _
  have hk_div_log : (2 : ℝ) ^ (100 : ℕ) ≤ (k : ℝ) / logk := by
    rw [le_div_iff₀ hlog_pos]
    have hpow := rpow_ge_of_pow_two_le_u (m := 3200) (n := 100) hk (α := 23 / 25)
      (by norm_num) (by norm_num)
    calc (2 : ℝ) ^ (100 : ℕ) * logk
        ≤ (k : ℝ) ^ (23 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ) :=
          mul_le_mul hpow hlog_le_pow hlog_pos.le (Real.rpow_nonneg hk_pos.le _)
      _ = (k : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
      _ = (k : ℝ) := Real.rpow_one _
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
  have hN_big : (1000 : ℝ) ≤ (N : ℝ) := by
    have h1 : (2 : ℝ) ^ (60 : ℕ) ≤ (2 : ℝ) ^ (60 : ℕ) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (60 : ℕ) := by positivity
      nlinarith only [hε2_le1, hpos]
    have h2 : (2 : ℝ) ^ (60 : ℕ) * (2 : ℝ) ^ (100 : ℕ) ≤ (N : ℝ) :=
      (mul_le_mul h1 hk_div_log (by positivity) (by positivity)).trans hN_ge
    have h3 : (1000 : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ) * (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith only [h2, h3]
  set M : ℕ := N / 2
  set L : ℕ := Nat.floor (logk / 800)
  set b : ℝ := (2 : ℝ) ^ (21 : ℕ) * logk / (M : ℝ)
  have h2M : 2 * M ≤ N := Nat.mul_div_le N 2
  have hM_ge_N3 : (N : ℝ) / 3 ≤ (M : ℝ) := by
    have h1 : N ≤ 2 * M + 1 := by omega
    have h1r : (N : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast h1
    linarith only [h1r, hN_big]
  have hM_lb : ((2 : ℝ) ^ (58 : ℕ) / ε ^ 2) * ((k : ℝ) / logk) ≤ (M : ℝ) := by
    calc ((2 : ℝ) ^ (58 : ℕ) / ε ^ 2) * ((k : ℝ) / logk)
        ≤ (((2 : ℝ) ^ (60 : ℕ) / ε ^ 2) * ((k : ℝ) / logk)) / 3 := by
          have hle : (2 : ℝ) ^ (58 : ℕ) ≤ (2 : ℝ) ^ (60 : ℕ) / 3 := by norm_num
          have hnn : 0 ≤ (1 / ε ^ 2) * ((k : ℝ) / logk) := by positivity
          have := mul_le_mul_of_nonneg_right hle hnn
          linarith only [this,
            show ((2 : ℝ) ^ (58 : ℕ) / ε ^ 2) * ((k : ℝ) / logk) =
              (2 : ℝ) ^ (58 : ℕ) * ((1 / ε ^ 2) * ((k : ℝ) / logk)) by ring,
            show (((2 : ℝ) ^ (60 : ℕ) / ε ^ 2) * ((k : ℝ) / logk)) / 3 =
              ((2 : ℝ) ^ (60 : ℕ) / 3) * ((1 / ε ^ 2) * ((k : ℝ) / logk)) by ring]
      _ ≤ (N : ℝ) / 3 := div_le_div_of_nonneg_right hN_ge (by norm_num)
      _ ≤ (M : ℝ) := hM_ge_N3
  have hM_100 : 100 ≤ M := by
    have : (100 : ℝ) ≤ (M : ℝ) := by linarith only [hM_ge_N3, hN_big]
    exact_mod_cast this
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hL_le : (L : ℝ) ≤ logk / 800 := Nat.floor_le (by positivity)
  have hL_ge : logk / 1600 ≤ (L : ℝ) := by
    have h1 : logk / 800 - 1 ≤ (L : ℝ) := (Nat.sub_one_lt_floor _).le
    linarith only [h1, hlog]
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith only [hL_ge, hlog]
    exact_mod_cast this
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  have h4L : 4 * L ≤ M := by
    have h4Lr : (4 * L : ℝ) ≤ (M : ℝ) := by
      have hM_k : (k : ℝ) / logk ≤ (M : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (58 : ℕ) / ε ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hε0)]
          have h58 : (1 : ℝ) ≤ (2 : ℝ) ^ (58 : ℕ) := by norm_num
          linarith only [hε2_le1, h58]
        calc (k : ℝ) / logk = 1 * ((k : ℝ) / logk) := (one_mul _).symm
          _ ≤ ((2 : ℝ) ^ (58 : ℕ) / ε ^ 2) * ((k : ℝ) / logk) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ (M : ℝ) := hM_lb
      have hL_kl : (4 * L : ℝ) ≤ (k : ℝ) / logk := by
        rw [le_div_iff₀ hlog_pos]
        calc (4 * L : ℝ) * logk ≤ (4 * (logk / 800)) * logk := by gcongr
          _ ≤ logk * logk := by nlinarith only [hlog_pos]
          _ ≤ (k : ℝ) ^ (2 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ) :=
              mul_le_mul hlog_le_pow hlog_le_pow hlog_pos.le (Real.rpow_nonneg hk_pos.le _)
          _ = (k : ℝ) ^ (4 / 25 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
          _ ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
          _ = (k : ℝ) := Real.rpow_one _
      linarith only [hL_kl, hM_k]
    exact_mod_cast h4Lr
  have hb_pos : 0 < b := by positivity
  have hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * logk := by
    dsimp only [b]; field_simp [hMpos.ne']
  have hb_hi : b ≤ 1 / 16 := by
    dsimp only [b]
    rw [div_le_iff₀ hMpos]
    have hM_kl : (2 : ℝ) ^ (58 : ℕ) * ((k : ℝ) / logk) ≤ (M : ℝ) := by
      have h1 : (2 : ℝ) ^ (58 : ℕ) ≤ (2 : ℝ) ^ (58 : ℕ) / ε ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (58 : ℕ) := by positivity
        nlinarith only [hε2_le1, hpos]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hM_lb
    have hlog2_le : logk * logk ≤ (k : ℝ) := by
      calc logk * logk ≤ (k : ℝ) ^ (2 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ) :=
            mul_le_mul hlog_le_pow hlog_le_pow hlog_pos.le (Real.rpow_nonneg hk_pos.le _)
        _ = (k : ℝ) ^ (4 / 25 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
        _ ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
        _ = (k : ℝ) := Real.rpow_one _
    have hlog_div : logk ≤ (k : ℝ) / logk := (le_div_iff₀ hlog_pos).mpr hlog2_le
    calc (2 : ℝ) ^ (21 : ℕ) * logk
        ≤ (2 : ℝ) ^ (21 : ℕ) * ((k : ℝ) / logk) := by gcongr
      _ ≤ (1 / 16 : ℝ) * ((2 : ℝ) ^ (58 : ℕ) * ((k : ℝ) / logk)) := by
          have hle : (2 : ℝ) ^ (21 : ℕ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (58 : ℕ) := by norm_num
          have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (k : ℝ) / logk)
          linarith only [this]
      _ ≤ (1 / 16 : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_kl (by norm_num)
  have hk_div_Mlog : (k : ℝ) / ((M : ℝ) * logk) ≤ ε ^ 2 / (2 : ℝ) ^ (58 : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hM_lb (by positivity : 0 ≤ ε ^ 2 * logk)
    have hrew : ((2 : ℝ) ^ (58 : ℕ) / ε ^ 2) * ((k : ℝ) / logk) * (ε ^ 2 * logk) =
        (k : ℝ) * (2 : ℝ) ^ (58 : ℕ) := by field_simp [hε0.ne', hlog_pos.ne']
    rw [hrew] at h1
    linarith only [h1, show (M : ℝ) * (ε ^ 2 * logk) = ε ^ 2 * ((M : ℝ) * logk) by ring]
  have hrt_kMlog : Real.sqrt ((k : ℝ) / ((M : ℝ) * logk)) ≤ ε / (2 : ℝ) ^ (29 : ℕ) := by
    have hsq : (k : ℝ) / ((M : ℝ) * logk) ≤ (ε / (2 : ℝ) ^ (29 : ℕ)) ^ 2 := by
      rw [div_pow, show ((2 : ℝ) ^ (29 : ℕ)) ^ 2 = (2 : ℝ) ^ (58 : ℕ) by norm_num]
      exact hk_div_Mlog
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  -- Now prove accuracy for arbitrary `P₁ P₂ : PMF (Fin k)`.
  rw [isL1DistanceEstimator_iff]
  intro P₁ P₂
  let f := l1SplitTotal (k := k) (M := M) L b logk
  let μ : ℝ := ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
    ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
      (iid P₁ M x₁).toReal * (iid P₂ M y₁).toReal *
        (iid P₁ M x₂).toReal * (iid P₂ M y₂).toReal * f x₁ y₁ x₂ y₂
  -- Step 1: Total bias `|μ - lpDist 1 P₁ P₂| ≤ ε / 4`.
  have hbias : |μ - lpDist 1 P₁ P₂| ≤ ε / 4 := by
    rw [lpDist_one_eq]
    have hμ_sum : μ = ∑ a : Fin k, ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k,
        ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
          (iid P₁ M x₁).toReal * (iid P₂ M y₁).toReal *
            (iid P₁ M x₂).toReal * (iid P₂ M y₂).toReal *
              l1SplitSym M L b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)
                (occurrenceCount x₂ a) (occurrenceCount y₂ a)
                (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a) := by
      dsimp only [μ, f]
      simp_rw [l1SplitTotal_eq, Finset.mul_sum]
      trans ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, ∑ x₂ : Fin M → Fin k,
          ∑ a : Fin k, ∑ y₂ : Fin M → Fin k,
            (iid P₁ M x₁).toReal * (iid P₂ M y₁).toReal *
              (iid P₁ M x₂).toReal * (iid P₂ M y₂).toReal *
                l1SplitSym M L b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)
                  (occurrenceCount x₂ a) (occurrenceCount y₂ a)
                  (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · trans ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, ∑ a : Fin k,
            ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
              (iid P₁ M x₁).toReal * (iid P₂ M y₁).toReal *
                (iid P₁ M x₂).toReal * (iid P₂ M y₂).toReal *
                  l1SplitSym M L b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)
                    (occurrenceCount x₂ a) (occurrenceCount y₂ a)
                    (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · trans ∑ x₁ : Fin M → Fin k, ∑ a : Fin k, ∑ y₁ : Fin M → Fin k,
              ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
                (iid P₁ M x₁).toReal * (iid P₂ M y₁).toReal *
                  (iid P₁ M x₂).toReal * (iid P₂ M y₂).toReal *
                    l1SplitSym M L b logk (occurrenceCount x₁ a) (occurrenceCount y₁ a)
                      (occurrenceCount x₂ a) (occurrenceCount y₂ a)
                      (pairedPosCount x₂ y₂ a) (pairedNegCount x₂ y₂ a)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
    rw [hμ_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsym := fun a : Fin k => abs_l1SplitSym_bias_le hk2 hM_100 hL1 h4L hlog hL_le hb_pos
      hb_hi hMb P₁ P₂ a
    refine (Finset.sum_le_sum fun a _ => hsym a).trans ?_
    -- Cauchy–Schwarz on `∑ a, √(P₁ a + P₂ a) ≤ √(2 * k)`.
    have hcs_pq : ∑ a : Fin k, Real.sqrt ((P₁ a).toReal + (P₂ a).toReal) ≤
        Real.sqrt (2 * (k : ℝ)) := by
      have hsq : (∑ a : Fin k, Real.sqrt ((P₁ a).toReal + (P₂ a).toReal)) ^ 2 ≤ 2 * (k : ℝ) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
          (fun _ => (1 : ℝ)) (fun a => Real.sqrt ((P₁ a).toReal + (P₂ a).toReal))
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h1
        have h2 : ∑ a : Fin k, (Real.sqrt ((P₁ a).toReal + (P₂ a).toReal)) ^ 2 = 2 := by
          have hsq1 : ∀ a : Fin k, (Real.sqrt ((P₁ a).toReal + (P₂ a).toReal)) ^ 2 =
              (P₁ a).toReal + (P₂ a).toReal := fun _ =>
            Real.sq_sqrt (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          simp_rw [hsq1, Finset.sum_add_distrib, sum_toReal P₁, sum_toReal P₂]; norm_num
        rw [h2] at h1
        linarith only [h1]
      exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hsum_split : ∑ a : Fin k,
        ((1 / (L : ℝ)) * Real.sqrt (b * ((P₁ a).toReal + (P₂ a).toReal)) +
          b / (8 * (L : ℝ) ^ 2) +
          2100 * Real.sqrt (((P₁ a).toReal + (P₂ a).toReal) * logk / (M : ℝ)) / (L : ℝ) +
          Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ)) =
        ((1 / (L : ℝ)) * Real.sqrt b + 2100 * Real.sqrt (logk / (M : ℝ)) / (L : ℝ)) *
          (∑ a : Fin k, Real.sqrt ((P₁ a).toReal + (P₂ a).toReal)) +
        (k : ℝ) * (b / (8 * (L : ℝ) ^ 2)) +
        (k : ℝ) * (Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ)) := by
      have hpt : ∀ a : Fin k,
          (1 / (L : ℝ)) * Real.sqrt (b * ((P₁ a).toReal + (P₂ a).toReal)) +
            b / (8 * (L : ℝ) ^ 2) +
            2100 * Real.sqrt (((P₁ a).toReal + (P₂ a).toReal) * logk / (M : ℝ)) / (L : ℝ) +
            Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) =
          ((1 / (L : ℝ)) * Real.sqrt b + 2100 * Real.sqrt (logk / (M : ℝ)) / (L : ℝ)) *
            Real.sqrt ((P₁ a).toReal + (P₂ a).toReal) +
          b / (8 * (L : ℝ) ^ 2) +
          Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ) := fun a => by
        rw [Real.sqrt_mul hb_pos.le,
          show ((P₁ a).toReal + (P₂ a).toReal) * logk / (M : ℝ) =
            ((P₁ a).toReal + (P₂ a).toReal) * (logk / (M : ℝ)) by ring,
          Real.sqrt_mul (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        ring
      simp_rw [hpt, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, Finset.sum_const, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    rw [hsum_split]
    have hT1 : ((1 / (L : ℝ)) * Real.sqrt b + 2100 * Real.sqrt (logk / (M : ℝ)) / (L : ℝ)) *
        Real.sqrt (2 * (k : ℝ)) ≤ ε / 16 := by
      have hrtb : Real.sqrt b ≤ (2 : ℝ) ^ (11 : ℕ) * Real.sqrt (logk / (M : ℝ)) := by
        dsimp only [b]
        rw [show (2 : ℝ) ^ (21 : ℕ) * logk / (M : ℝ) =
          (2 : ℝ) ^ (21 : ℕ) * (logk / (M : ℝ)) by ring,
          Real.sqrt_mul (by positivity)]
        gcongr
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
      have hcoef : (1 / (L : ℝ)) * Real.sqrt b + 2100 * Real.sqrt (logk / (M : ℝ)) / (L : ℝ) ≤
          5000 * Real.sqrt (logk / (M : ℝ)) / (L : ℝ) := by
        have h1 : (1 / (L : ℝ)) * Real.sqrt b ≤
            (2 : ℝ) ^ (11 : ℕ) * Real.sqrt (logk / (M : ℝ)) / (L : ℝ) := by
          have := mul_le_mul_of_nonneg_left hrtb (by positivity : 0 ≤ 1 / (L : ℝ))
          linarith only [this,
            show (1 / (L : ℝ)) * ((2 : ℝ) ^ (11 : ℕ) * Real.sqrt (logk / (M : ℝ))) =
            (2 : ℝ) ^ (11 : ℕ) * Real.sqrt (logk / (M : ℝ)) / (L : ℝ) by ring]
        have hle : (2 : ℝ) ^ (11 : ℕ) + 2100 ≤ 5000 := by norm_num
        have hnn : 0 ≤ Real.sqrt (logk / (M : ℝ)) / (L : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right hle hnn
        linarith only [h1, this,
          show (2 : ℝ) ^ (11 : ℕ) * Real.sqrt (logk / (M : ℝ)) / (L : ℝ) +
              2100 * Real.sqrt (logk / (M : ℝ)) / (L : ℝ) =
            ((2 : ℝ) ^ (11 : ℕ) + 2100) * (Real.sqrt (logk / (M : ℝ)) / (L : ℝ)) by ring,
          show 5000 * Real.sqrt (logk / (M : ℝ)) / (L : ℝ) =
            5000 * (Real.sqrt (logk / (M : ℝ)) / (L : ℝ)) by ring]
      have hrt_prod : Real.sqrt (logk / (M : ℝ)) * Real.sqrt (2 * (k : ℝ)) / logk =
          Real.sqrt 2 * Real.sqrt ((k : ℝ) / ((M : ℝ) * logk)) := by
        rw [show Real.sqrt (logk / (M : ℝ)) * Real.sqrt (2 * (k : ℝ)) / logk =
            Real.sqrt ((logk / (M : ℝ)) * (2 * (k : ℝ))) / Real.sqrt (logk ^ 2) by
              rw [← Real.sqrt_mul (by positivity : 0 ≤ logk / (M : ℝ)), Real.sqrt_sq hlog_pos.le],
          ← Real.sqrt_div (by positivity), ← Real.sqrt_mul (by norm_num)]
        congr 1; field_simp [hMpos.ne', hlog_pos.ne']
      calc _ ≤ (5000 * Real.sqrt (logk / (M : ℝ)) / (L : ℝ)) * Real.sqrt (2 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
        _ ≤ (5000 * Real.sqrt (logk / (M : ℝ)) / (logk / 1600)) * Real.sqrt (2 * (k : ℝ)) := by
            gcongr
        _ = 8000000 * (Real.sqrt (logk / (M : ℝ)) * Real.sqrt (2 * (k : ℝ)) / logk) := by ring
        _ = 8000000 * (Real.sqrt 2 * Real.sqrt ((k : ℝ) / ((M : ℝ) * logk))) := by rw [hrt_prod]
        _ ≤ 8000000 * (2 * (ε / (2 : ℝ) ^ (29 : ℕ))) := by
            have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            gcongr
        _ ≤ ε / 16 := by
            have hle : 8000000 * (2 / (2 : ℝ) ^ (29 : ℕ)) ≤ 1 / 16 := by norm_num
            have := mul_le_mul_of_nonneg_right hle hε0.le
            linarith only [this]
    have hT2 : (k : ℝ) * (b / (8 * (L : ℝ) ^ 2)) ≤ ε / 16 := by
      have hL2 : (logk / 1600) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
      have hrew : (k : ℝ) * (b / (8 * (logk / 1600) ^ 2)) =
          ((2 : ℝ) ^ (21 : ℕ) * (1600 : ℝ) ^ 2 / 8) * ((k : ℝ) / ((M : ℝ) * logk)) := by
        dsimp only [b]; field_simp [hMpos.ne', hlog_pos.ne']
      calc (k : ℝ) * (b / (8 * (L : ℝ) ^ 2))
          ≤ (k : ℝ) * (b / (8 * (logk / 1600) ^ 2)) := by gcongr
        _ = ((2 : ℝ) ^ (21 : ℕ) * (1600 : ℝ) ^ 2 / 8) * ((k : ℝ) / ((M : ℝ) * logk)) := hrew
        _ ≤ ((2 : ℝ) ^ (21 : ℕ) * (1600 : ℝ) ^ 2 / 8) * (ε ^ 2 / (2 : ℝ) ^ (58 : ℕ)) := by
            gcongr
        _ ≤ ((2 : ℝ) ^ (21 : ℕ) * (1600 : ℝ) ^ 2 / 8) * (ε / (2 : ℝ) ^ (58 : ℕ)) := by
            have : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
            gcongr
        _ ≤ ε / 16 := by
            have hle : ((2 : ℝ) ^ (21 : ℕ) * (1600 : ℝ) ^ 2 / 8) / (2 : ℝ) ^ (58 : ℕ) ≤ 1 / 16 := by
              norm_num
            have := mul_le_mul_of_nonneg_right hle hε0.le
            linarith only [this]
    have hT3 : (k : ℝ) * (Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ)) ≤ ε / 16 := by
      have hrew : (k : ℝ) * (Real.sqrt (logk / (M : ℝ)) * (k : ℝ) ^ (-15 : ℤ)) =
          Real.sqrt ((k : ℝ) / ((M : ℝ) * logk)) * (logk * (k : ℝ) ^ (-(29 / 2 : ℝ))) := by
        have h1 : Real.sqrt (logk / (M : ℝ)) =
            Real.sqrt ((k : ℝ) / ((M : ℝ) * logk)) * (logk / Real.sqrt (k : ℝ)) := by
          rw [show logk / Real.sqrt (k : ℝ) = Real.sqrt (logk ^ 2 / (k : ℝ)) by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hlog_pos.le]]
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hMpos.ne', hlog_pos.ne', hk_pos.ne']
        rw [h1]
        have h2 : (k : ℝ) * (1 / Real.sqrt (k : ℝ)) * (k : ℝ) ^ (-15 : ℤ) =
            (k : ℝ) ^ (-(29 / 2 : ℝ)) := by
          calc (k : ℝ) * (1 / Real.sqrt (k : ℝ)) * (k : ℝ) ^ (-15 : ℤ)
              = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ ((-15 : ℤ) : ℝ) := by
                rw [Real.rpow_one, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hk_pos.le,
                  Real.rpow_intCast]
            _ = (k : ℝ) ^ (-(29 / 2 : ℝ)) := by
                rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; norm_num
        calc (k : ℝ) * (Real.sqrt ((k : ℝ) / ((M : ℝ) * logk)) * (logk / Real.sqrt (k : ℝ)) *
                (k : ℝ) ^ (-15 : ℤ))
            = Real.sqrt ((k : ℝ) / ((M : ℝ) * logk)) *
                (logk * ((k : ℝ) * (1 / Real.sqrt (k : ℝ)) * (k : ℝ) ^ (-15 : ℤ))) := by ring
          _ = Real.sqrt ((k : ℝ) / ((M : ℝ) * logk)) * (logk * (k : ℝ) ^ (-(29 / 2 : ℝ))) := by
              rw [h2]
      rw [hrew]
      have hsmall : logk * (k : ℝ) ^ (-(29 / 2 : ℝ)) ≤ 1 := by
        calc logk * (k : ℝ) ^ (-(29 / 2 : ℝ))
            ≤ (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(29 / 2 : ℝ)) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hlog_le_k (by positivity)
          _ = (k : ℝ) ^ (-(27 / 2 : ℝ)) := by rw [← Real.rpow_add hk_pos]; norm_num
          _ ≤ (k : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
          _ = 1 := Real.rpow_zero _
      calc Real.sqrt ((k : ℝ) / ((M : ℝ) * logk)) * (logk * (k : ℝ) ^ (-(29 / 2 : ℝ)))
          ≤ (ε / (2 : ℝ) ^ (29 : ℕ)) * 1 :=
            mul_le_mul hrt_kMlog hsmall (by positivity) (by positivity)
        _ ≤ ε / 16 := by
            have hle : 1 / (2 : ℝ) ^ (29 : ℕ) ≤ 1 / 16 := by norm_num
            have := mul_le_mul_of_nonneg_right hle hε0.le
            linarith only [this]
    have hT1' := (mul_le_mul_of_nonneg_left hcs_pq (by positivity)).trans hT1
    linarith only [hT1', hT2, hT3, hε0]
  -- Step 2: 4-block McDiarmid concentration around `μ`.
  rw [← sum_paired_iid_indicator_eq_toOuterMeasure_u P₁ P₂
    (fun xy => ε ≤ |l1DistanceEstimator k N xy.1 xy.2 - lpDist 1 P₁ P₂|)]
  have hstep1 : ∑ x : Fin N → Fin k, ∑ y : Fin N → Fin k,
        (iid P₁ N x).toReal * (iid P₂ N y).toReal *
          (if ε ≤ |l1DistanceEstimator k N x y - lpDist 1 P₁ P₂| then (1 : ℝ) else 0) ≤
      ∑ x₁ : Fin M → Fin k, ∑ y₁ : Fin M → Fin k, ∑ x₂ : Fin M → Fin k, ∑ y₂ : Fin M → Fin k,
        (iid P₁ M x₁).toReal * (iid P₂ M y₁).toReal *
          (iid P₁ M x₂).toReal * (iid P₂ M y₂).toReal *
            (if ε / 2 ≤ |f x₁ y₁ x₂ y₂ - μ| then (1 : ℝ) else 0) := by
    rw [← sum_paired_iid_halves_eq_quad P₁ P₂ M N h2M
      (fun x₁ y₁ x₂ y₂ => if ε / 2 ≤ |f x₁ y₁ x₂ y₂ - μ| then (1 : ℝ) else 0)]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [l1DistanceEstimator_eq]
    change (if ε ≤ |f (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => y ⟨i.1, by omega⟩)
        (fun i : Fin M => x ⟨M + i.1, by omega⟩) (fun i : Fin M => y ⟨M + i.1, by omega⟩) -
          lpDist 1 P₁ P₂| then (1 : ℝ) else 0) ≤ _
    by_cases hc : ε ≤ |f (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => y ⟨i.1, by omega⟩)
        (fun i : Fin M => x ⟨M + i.1, by omega⟩) (fun i : Fin M => y ⟨M + i.1, by omega⟩) -
          lpDist 1 P₁ P₂|
    · have hc2 : ε / 2 ≤
          |f (fun i : Fin M => x ⟨i.1, by omega⟩) (fun i : Fin M => y ⟨i.1, by omega⟩)
            (fun i : Fin M => x ⟨M + i.1, by omega⟩) (fun i : Fin M => y ⟨M + i.1, by omega⟩) -
              μ| := by
        have htri := abs_sub_le (f (fun i : Fin M => x ⟨i.1, by omega⟩)
            (fun i : Fin M => y ⟨i.1, by omega⟩) (fun i : Fin M => x ⟨M + i.1, by omega⟩)
            (fun i : Fin M => y ⟨M + i.1, by omega⟩)) μ (lpDist 1 P₁ P₂)
        linarith only [hc, htri, hbias, hε0]
      simp only [hc, hc2, ↓reduceIte, le_rfl]
    · simp only [hc, ↓reduceIte]; split_ifs <;> norm_num
  refine hstep1.trans ?_
  obtain ⟨hbd1, hbd2, hbd3, hbd4⟩ := l1SplitTotal_bounded_diffs hk2 hM_100 hL1 h4L hlog hL_le
    hb_pos hMb
  have hmc := quad_iid_abs_sub_mean_ge_le P₁ P₂ (M := M) f
    (c := 2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) hbd1 hbd2 hbd3 hbd4 (ε := ε / 2)
    (by positivity)
  refine hmc.trans ?_
  -- Step 3: Show `2 * exp (-2 * (ε / 2)² / (4 * M * (2000 * k^(1/25) / M)²)) ≤ exp (-k^(1/8))`.
  have hexp_ge : (k : ℝ) ^ (1 / 8 : ℝ) + 1 ≤
      2 * (ε / 2) ^ 2 / (4 * (M : ℝ) * (2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2) := by
    have hrew : 2 * (ε / 2) ^ 2 / (4 * (M : ℝ) * (2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2) =
        ((M : ℝ) * ε ^ 2) / (32000000 * (k : ℝ) ^ (2 / 25 : ℝ)) := by
      have hsq : ((k : ℝ) ^ (1 / 25 : ℝ)) ^ 2 = (k : ℝ) ^ (2 / 25 : ℝ) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 25 : ℝ)) 2, ← Real.rpow_mul hk_pos.le]; norm_num
      rw [div_pow, div_pow, mul_pow, hsq]
      field_simp [hMpos.ne']
      ring
    rw [hrew]
    have hMε2 : (2 : ℝ) ^ (58 : ℕ) * ((k : ℝ) / logk) ≤ (M : ℝ) * ε ^ 2 := by
      have := mul_le_mul_of_nonneg_right hM_lb (sq_nonneg ε)
      have hrew2 : ((2 : ℝ) ^ (58 : ℕ) / ε ^ 2) * ((k : ℝ) / logk) * ε ^ 2 =
          (2 : ℝ) ^ (58 : ℕ) * ((k : ℝ) / logk) := by field_simp [hε0.ne']
      linarith only [this, hrew2]
    have hk_div_log_pow : (k : ℝ) ^ (23 / 25 : ℝ) ≤ (k : ℝ) / logk := by
      rw [le_div_iff₀ hlog_pos]
      calc (k : ℝ) ^ (23 / 25 : ℝ) * logk
          ≤ (k : ℝ) ^ (23 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le_pow (Real.rpow_nonneg hk_pos.le _)
        _ = (k : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
        _ = (k : ℝ) := Real.rpow_one _
    have hk18_le : (k : ℝ) ^ (1 / 8 : ℝ) + 1 ≤ 2 * (k : ℝ) ^ (21 / 25 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (21 / 25 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
      have h2 : (k : ℝ) ^ (1 / 8 : ℝ) ≤ (k : ℝ) ^ (21 / 25 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      linarith only [h1, h2]
    calc (k : ℝ) ^ (1 / 8 : ℝ) + 1 ≤ 2 * (k : ℝ) ^ (21 / 25 : ℝ) := hk18_le
      _ ≤ ((2 : ℝ) ^ (58 : ℕ) / 32000000) * (k : ℝ) ^ (21 / 25 : ℝ) := by
          have hle : (2 : ℝ) ≤ (2 : ℝ) ^ (58 : ℕ) / 32000000 := by norm_num
          exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hk_pos.le _)
      _ = ((2 : ℝ) ^ (58 : ℕ) * (k : ℝ) ^ (23 / 25 : ℝ)) /
            (32000000 * (k : ℝ) ^ (2 / 25 : ℝ)) := by
          have hsub : (k : ℝ) ^ (23 / 25 : ℝ) =
            (k : ℝ) ^ (21 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          rw [hsub]
          field_simp [(Real.rpow_pos_of_pos hk_pos (2 / 25 : ℝ)).ne']
      _ ≤ ((2 : ℝ) ^ (58 : ℕ) * ((k : ℝ) / logk)) / (32000000 * (k : ℝ) ^ (2 / 25 : ℝ)) := by
          gcongr
      _ ≤ ((M : ℝ) * ε ^ 2) / (32000000 * (k : ℝ) ^ (2 / 25 : ℝ)) := by gcongr
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [neg_mul, neg_div]
  calc 2 * Real.exp (-(2 * (ε / 2) ^ 2 /
          (4 * (M : ℝ) * (2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2)))
      ≤ 2 * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ) + 1)) := by gcongr
    _ = (2 * Real.exp (-1)) * Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [neg_add, Real.exp_add]; ring
    _ ≤ 1 * Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ)) := by
        have h2e : 2 * Real.exp (-1) ≤ 1 := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 1)]; linarith only [he2]
        exact mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _)
    _ = Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ)) := one_mul _

/-- **Lemma 7 (`lemma estimate diamond`, `main.tex:655-663`)**: Sublinear `ℓ₁`-distance estimation
over `[k]` has optimal sample complexity `Θ(k / (ε² log k))`: for sufficiently large `k` and
every `ε ∈ (0, 1)`, `l1DistanceEstimator` achieves `< ε` error with failure probability
`≤ exp (-k ^ α)` using `⌈(γ / ε²) * (k / log k)⌉` paired samples, and any `1/8`-failure
estimator for `0 < ε ≤ ε₀` requires `Ω(k / (ε² log k))` samples. -/
theorem lemma7_l1_estimation :
    (∃ (k₀ : ℕ) (α γ : ℝ), 0 < α ∧ 0 < γ ∧
      ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε < 1 →
        let N : ℕ := Nat.ceil ((γ / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
        IsL1DistanceEstimator (l1DistanceEstimator k N) ε (Real.exp (-(k : ℝ) ^ α))) ∧
    (∃ (k₀ : ℕ) (c ε₀ : ℝ), 0 < c ∧ 0 < ε₀ ∧
      ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ N : ℕ,
        (∃ E : (Fin N → Fin k) → (Fin N → Fin k) → ℝ,
          IsL1DistanceEstimator E ε (1 / 8)) →
        c * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) ≤ (N : ℝ)) :=
  ⟨lemma7_l1_upper, lemma7_l1_lower⟩

end

end Papers.arxiv_2403_09033
