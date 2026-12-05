module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Finkelshtein, Anatoliy Malyarenko,
   Yuliya Mishura, Kostiantyn Ralchenko, "Entropies of the Poisson distribution as functions of
   intensity: "normal" and "anomalous" behavior", arXiv:2411.16913,
   https://arxiv.org/abs/2411.16913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2411_16913.PoissonBasic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2411_16913.PoissonSeriesLimits

/-!
# Large-Intensity Asymptotics of Poisson Power Sums and Entropies

This module proves the large-intensity (`λ → ∞`) saddle-point asymptotic of `poissonPsi α` for
every `α > 0` together with the divergence, limiting values, floor estimates, and asymptotic
equivalences of all six discrete entropies of the Poisson distribution in `arXiv:2411.16913v1`.
All results are proved under standard Lean axioms.

## Main declarations
- `tendsto_poissonPsi_div_asymptotic`, `isEquivalent_poissonPsi_atTop`: saddle-point asymptotic
  `ψ(α, λ) ~ (1 / √α) * (2 * π * λ) ^ ((1 - α) / 2)` as `λ → ∞` for `α > 0`.
- `tendsto_poissonShannonEntropy_atTop`, `tendsto_poissonRenyiEntropy_atTop`,
  `tendsto_poissonGenRenyiOne_atTop`, `tendsto_poissonGenRenyiTwo_atTop`: divergence to `+∞` of
  Shannon, Rényi, and both generalized Rényi entropies as `λ → ∞`.
- `log_div_two_mul_sub_one_pos`, `log_sub_log_div_two_mul_sub_pos`,
  `tendsto_poissonShannonEntropy_sub_asymptotic`, `isEquivalent_poissonShannonEntropy_atTop`,
  `tendsto_poissonRenyiEntropy_sub_asymptotic`, `isEquivalent_poissonRenyiEntropy_atTop`,
  `tendsto_poissonGenRenyiTwo_sub_asymptotic`, `isEquivalent_poissonGenRenyiTwo_atTop`:
  logarithmic asymptotics for Shannon, Rényi, and two-parameter generalized Rényi entropies.
- `poissonTsallisEntropy_ge_floor_of_lt_one`, `poissonTsallisEntropy_bounds_floor_of_one_lt`,
  `tendsto_poissonTsallisEntropy_atTop`, `isEquivalent_poissonTsallisEntropy_atTop`,
  `tendsto_poissonTsallisEntropy_of_one_lt`, `tendsto_poissonTsallisEntropy_atTop_iff`,
  `poissonSharmaMittalEntropy_ge_floor_of_lt_one`,
  `poissonSharmaMittalEntropy_bounds_floor_of_one_lt`,
  `tendsto_poissonSharmaMittalEntropy_atTop`, `isEquivalent_poissonSharmaMittalEntropy_atTop`,
  `tendsto_poissonSharmaMittalEntropy_of_one_lt`, `tendsto_poissonSharmaMittalEntropy_atTop_iff`:
  floor bounds, power-law asymptotics, and finite limits for Tsallis and Sharma--Mittal entropies.

## Source correspondence
In `entropies.tex`:
- `\label{le:psi-asymp}` and `\label{prop:psi-monot}`:
  `tendsto_poissonPsi_div_asymptotic`, `isEquivalent_poissonPsi_atTop`.
- `\label{thm:limits}` part `(a)`:
  `tendsto_poissonShannonEntropy_atTop`, `tendsto_poissonRenyiEntropy_atTop`,
  `tendsto_poissonGenRenyiOne_atTop`, `tendsto_poissonGenRenyiTwo_atTop`,
  `log_div_two_mul_sub_one_pos`, `log_sub_log_div_two_mul_sub_pos`,
  `tendsto_poissonShannonEntropy_sub_asymptotic`, `isEquivalent_poissonShannonEntropy_atTop`,
  `tendsto_poissonRenyiEntropy_sub_asymptotic`, `isEquivalent_poissonRenyiEntropy_atTop`,
  `tendsto_poissonGenRenyiTwo_sub_asymptotic`, `isEquivalent_poissonGenRenyiTwo_atTop`.
- `\label{thm:limits}` part `(b)`:
  `poissonTsallisEntropy_ge_floor_of_lt_one`, `poissonTsallisEntropy_bounds_floor_of_one_lt`,
  `tendsto_poissonTsallisEntropy_atTop`, `isEquivalent_poissonTsallisEntropy_atTop`,
  `tendsto_poissonTsallisEntropy_of_one_lt`, `tendsto_poissonTsallisEntropy_atTop_iff`.
- `\label{thm:limits}` part `(c)`:
  `poissonSharmaMittalEntropy_ge_floor_of_lt_one`,
  `poissonSharmaMittalEntropy_bounds_floor_of_one_lt`,
  `tendsto_poissonSharmaMittalEntropy_atTop`, `isEquivalent_poissonSharmaMittalEntropy_atTop`,
  `tendsto_poissonSharmaMittalEntropy_of_one_lt`, `tendsto_poissonSharmaMittalEntropy_atTop_iff`.

## Formalization Notes
None.
-/

public section
noncomputable section

open scoped BigOperators
open Filter

namespace Papers.arxiv_2411_16913

/-! ### 1. Saddle-point asymptotic of `poissonPsi` (`λ → ∞`) -/

private def saddleTerm (α lam : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    let t := ((n : ℝ) - lam) / lam
    (1 + t) ^ (-α / 2) *
      Real.exp (α * lam * (t - (1 + t) * Real.log (1 + t)) - α * Real.robbinsRem n)

private lemma saddleTerm_zero (α lam : ℝ) : saddleTerm α lam 0 = 0 := by simp [saddleTerm]

private lemma saddleTerm_of_pos {n : ℕ} (hn : 1 ≤ n) (α lam : ℝ) :
    saddleTerm α lam n =
      let t := ((n : ℝ) - lam) / lam
      (1 + t) ^ (-α / 2) *
        Real.exp (α * lam * (t - (1 + t) * Real.log (1 + t)) - α * Real.robbinsRem n) := by
  have hne : n ≠ 0 := by omega
  simp [saddleTerm, hne]

private lemma saddleTerm_nonneg {α lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 ≤ saddleTerm α lam n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [saddleTerm_zero]
  · rw [saddleTerm_of_pos hn]; dsimp only
    rw [show 1 + ((n : ℝ) - lam) / lam = (n : ℝ) / lam by field_simp [hlam.ne']; ring]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

private lemma poissonProb_rpow_eq_saddleTerm {α lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    poissonProb lam n ^ α = (2 * Real.pi * lam) ^ (-α / 2) * saddleTerm α lam n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set t := ((n : ℝ) - lam) / lam
  have h1t_eq : 1 + t = (n : ℝ) / lam := by dsimp [t]; field_simp [hlam.ne']; ring
  have h1t_pos : 0 < 1 + t := h1t_eq ▸ div_pos hn_pos hlam
  have hn_eq : (n : ℝ) = lam * (1 + t) := by rw [h1t_eq]; field_simp [hlam.ne']
  have hlog_n : Real.log (n : ℝ) = Real.log lam + Real.log (1 + t) := by
    rw [hn_eq, Real.log_mul hlam.ne' h1t_pos.ne']
  have hlog_2pin : Real.log (2 * Real.pi * (n : ℝ)) =
      Real.log (2 * Real.pi * lam) + Real.log (1 + t) := by
    rw [hn_eq, show 2 * Real.pi * (lam * (1 + t)) = (2 * Real.pi * lam) * (1 + t) by ring,
      Real.log_mul (by positivity) h1t_pos.ne']
  have hlog_p : α * Real.log (poissonProb lam n) =
      Real.log (2 * Real.pi * lam) * (-α / 2) + Real.log (1 + t) * (-α / 2) +
        (α * lam * (t - (1 + t) * Real.log (1 + t)) - α * Real.robbinsRem n) := by
    have hfac : Real.log (n.factorial : ℝ) =
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2 +
          Real.robbinsRem n := by linarith [Real.robbinsRem_def n]
    rw [log_poissonProb hlam n, hfac, hlog_n, hlog_2pin, hn_eq]
    linarith [show lam * t = lam * (1 + t) - lam by ring]
  rw [saddleTerm_of_pos hn]; dsimp only
  change poissonProb lam n ^ α = (2 * Real.pi * lam) ^ (-α / 2) * ((1 + t) ^ (-α / 2) *
    Real.exp (α * lam * (t - (1 + t) * Real.log (1 + t)) - α * Real.robbinsRem n))
  rw [Real.rpow_def_of_pos (poissonProb_pos hlam n), mul_comm _ α, hlog_p, Real.exp_add,
    Real.exp_add, Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi * lam),
    Real.rpow_def_of_pos h1t_pos, mul_assoc]

private lemma summable_saddleTerm {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Summable (saddleTerm α lam) := by
  have hs := ((summable_nat_add_iff 1).mpr (summable_poissonProb_rpow hα hlam)).mul_left
    ((2 * Real.pi * lam) ^ (α / 2))
  refine (summable_nat_add_iff 1).mp (hs.congr fun k ↦ ?_)
  rw [poissonProb_rpow_eq_saddleTerm hlam (Nat.succ_le_succ (Nat.zero_le k)), ← mul_assoc,
    ← Real.rpow_add (by positivity : 0 < 2 * Real.pi * lam), show α / 2 + -α / 2 = 0 by ring,
    Real.rpow_zero, one_mul]

private lemma poissonPsi_div_rpow_eq_zero_add_saddleTerm {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) :
    poissonPsi α lam / (2 * Real.pi * lam) ^ ((1 - α) / 2) =
      Real.exp (-α * lam) / (2 * Real.pi * lam) ^ ((1 - α) / 2) +
        (1 / Real.sqrt (2 * Real.pi * lam)) * ∑' n : ℕ, saddleTerm α lam n := by
  rw [poissonPsi_def, discretePsi_def, (summable_poissonProb_rpow hα hlam).tsum_eq_zero_add,
    poissonProb_zero, ← Real.exp_mul, show -lam * α = -α * lam by ring]
  have htail : (∑' k : ℕ, poissonProb lam (k + 1) ^ α) =
      (2 * Real.pi * lam) ^ (-α / 2) * ∑' n : ℕ, saddleTerm α lam n := by
    rw [(summable_saddleTerm hα hlam).tsum_eq_zero_add, saddleTerm_zero, zero_add, ← tsum_mul_left]
    exact tsum_congr fun k ↦ poissonProb_rpow_eq_saddleTerm hlam (Nat.succ_le_succ (Nat.zero_le k))
  have hrpow : (2 * Real.pi * lam) ^ (-α / 2) / (2 * Real.pi * lam) ^ ((1 - α) / 2) =
      1 / Real.sqrt (2 * Real.pi * lam) := by
    rw [← Real.rpow_sub (by positivity : 0 < 2 * Real.pi * lam),
      show -α / 2 - (1 - α) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  rw [htail, add_div, mul_div_right_comm, hrpow]

private lemma tendsto_rpow_mul_exp_neg_rpow_fifth (s : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun lam : ℝ ↦ lam ^ s * Real.exp (-b * lam ^ (1 / 5 : ℝ))) atTop (nhds 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 * s) b hb).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_mul hlam.le, show (1 / 5 : ℝ) * (5 * s) = s by ring]

private lemma tendsto_zero_term_div_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ Real.exp (-α * lam) / (2 * Real.pi * lam) ^ ((1 - α) / 2))
      atTop (nhds 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((α - 1) / 2) α hα).const_mul
    ((2 * Real.pi) ^ ((α - 1) / 2))
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [eq_div_iff (Real.rpow_pos_of_pos (by positivity) _).ne',
    ← mul_assoc ((2 * Real.pi) ^ ((α - 1) / 2)), ← Real.mul_rpow (by positivity) hlam.le,
    mul_right_comm, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi * lam),
    show (α - 1) / 2 + (1 - α) / 2 = 0 by ring, Real.rpow_zero, one_mul]

private lemma rpow_neg_two_fifths_le_quarter {lam : ℝ} (hlam : 32 ≤ lam) :
    lam ^ (-2 / 5 : ℝ) ≤ 1 / 4 := by
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hlam (by norm_num)).trans_eq ?_
  rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma rpow_three_fifths_le_quarter_mul {lam : ℝ} (hlam : 32 ≤ lam) :
    lam ^ (3 / 5 : ℝ) ≤ lam / 4 := by
  rw [show (3 / 5 : ℝ) = 1 + (-2 / 5 : ℝ) by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  nlinarith [rpow_neg_two_fifths_le_quarter hlam]

private lemma tendsto_saddle_far_tail {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ (1 / Real.sqrt lam) *
        ∑' k : ℕ, saddleTerm α lam (k + (Nat.floor (2 * lam) + 1))) atTop (nhds 0) := by
  set r := Real.exp (-(α / 3))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr_pos.le hr_lt1
  have hub : Tendsto (fun lam : ℝ ↦ (1 / (1 - r)) *
      (lam ^ (-1 / 2 : ℝ) * Real.exp (-(α / 3) * lam))) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-1 / 2) (α / 3)
      (by positivity)).const_mul (1 / (1 - r))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ saddleTerm_nonneg hlam _)
  · filter_upwards [eventually_ge_atTop (32 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    set N := Nat.floor (2 * lam)
    have hterm (k : ℕ) : saddleTerm α lam (k + (N + 1)) ≤ Real.exp (-(α / 3) * lam) * r ^ k := by
      set n := k + (N + 1)
      have hn1 : 1 ≤ n := by omega
      rw [saddleTerm_of_pos hn1]; dsimp only
      set t := ((n : ℝ) - lam) / lam
      have hn_gt : (k : ℝ) + 2 * lam < (n : ℝ) := by
        have hfl := Nat.lt_floor_add_one (2 * lam); dsimp [n, N] at hfl ⊢; push_cast; linarith
      have ht_ge1 : 1 ≤ t := by dsimp [t]; rw [le_div_iff₀ hlam_pos]; linarith
      have h1t_pow : (1 + t) ^ (-α / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hrob_pos : 0 < Real.robbinsRem n :=
        lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem hn1)
      have hmul := mul_le_mul_of_nonneg_left
        (sub_one_add_mul_log_le_neg_div_three_of_one_le ht_ge1) (by positivity : 0 ≤ α * lam)
      rw [show α * lam * -(t / 3) = -(α / 3) * ((n : ℝ) - lam) by
        dsimp [t]; field_simp [hlam_pos.ne']] at hmul
      exact (mul_le_mul h1t_pow (Real.exp_le_exp.mpr
        (by nlinarith : α * lam * (t - (1 + t) * Real.log (1 + t)) - α * Real.robbinsRem n ≤
          -(α / 3) * lam + (k : ℝ) * (-(α / 3)))) (Real.exp_nonneg _) zero_le_one).trans_eq
        (by rw [one_mul, Real.exp_add, Real.exp_nat_mul])
    have htsum_le := Summable.tsum_le_tsum hterm
      ((summable_nat_add_iff (N + 1)).mpr (summable_saddleTerm hα hlam_pos))
      (hgeom.mul_left (Real.exp (-(α / 3) * lam)))
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1] at htsum_le
    refine (mul_le_mul_of_nonneg_left htsum_le (by positivity)).trans_eq ?_
    rw [show 1 / Real.sqrt lam = lam ^ (-1 / 2 : ℝ) by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hlam_pos.le, neg_div]]; ring

private def centralNatWindow (lam : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (2 * lam))).filter fun n : ℕ ↦ |(n : ℝ) - lam| ≤ lam ^ (3 / 5 : ℝ)

private def midTailNatWindow (lam : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (2 * lam))).filter fun n : ℕ ↦ ¬ |(n : ℝ) - lam| ≤ lam ^ (3 / 5 : ℝ)

private lemma tendsto_saddle_mid_tail {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ (1 / Real.sqrt lam) * ∑ n ∈ midTailNatWindow lam, saddleTerm α lam n)
      atTop (nhds 0) := by
  have hub : Tendsto (fun lam : ℝ ↦ 2 * (lam ^ ((α + 1) / 2) *
      Real.exp (-(α / 3) * lam ^ (1 / 5 : ℝ)))) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_rpow_mul_exp_neg_rpow_fifth ((α + 1) / 2)
      (b := α / 3) (by positivity)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ saddleTerm_nonneg hlam n)
  · filter_upwards [eventually_ge_atTop (32 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    set N := Nat.floor (2 * lam)
    have hterm : ∀ n ∈ midTailNatWindow lam,
        saddleTerm α lam n ≤ lam ^ (α / 2) * Real.exp (-(α / 3) * lam ^ (1 / 5 : ℝ)) := by
      intro n hn
      simp only [midTailNatWindow, Finset.mem_filter, Finset.mem_Icc, not_le] at hn
      rcases hn with ⟨⟨hn1, hnN⟩, habs_gt⟩
      rw [saddleTerm_of_pos hn1]; dsimp only
      set t := ((n : ℝ) - lam) / lam
      have hn_le_2lam : (n : ℝ) ≤ 2 * lam :=
        (Nat.cast_le.mpr hnN).trans (Nat.floor_le (by positivity))
      have h1t_ge : lam⁻¹ ≤ 1 + t := by
        rw [show 1 + t = (n : ℝ) / lam by dsimp [t]; field_simp [hlam_pos.ne']; ring,
          inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hn1) hlam_pos.le
      have hpow_le : (1 + t) ^ (-α / 2) ≤ lam ^ (α / 2) :=
        (Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hlam_pos) h1t_ge (by linarith)).trans_eq
          (by rw [Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le, neg_div, neg_neg])
      have hrob_pos : 0 < Real.robbinsRem n :=
        lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem hn1)
      have hprof := sub_one_add_mul_log_le_neg_sq_div_three
        (by linarith [inv_pos.mpr hlam_pos] : -1 < t)
        (by dsimp [t]; rw [div_le_one hlam_pos]; linarith)
      have hlam_t2 : lam ^ (1 / 5 : ℝ) ≤ lam * t ^ 2 := by
        have h15 : lam ^ (1 / 5 : ℝ) = (lam ^ (3 / 5 : ℝ)) ^ 2 / lam := by
          rw [← Real.rpow_natCast (lam ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hlam_pos.le,
            ← Real.rpow_sub_one hlam_pos.ne']; congr 1; norm_num
        have hlt2 : lam * t ^ 2 = ((n : ℝ) - lam) ^ 2 / lam := by
          dsimp [t]; field_simp [hlam_pos.ne']
        rw [h15, hlt2]
        refine div_le_div_of_nonneg_right ?_ hlam_pos.le
        rw [← sq_abs ((n : ℝ) - lam)]
        exact pow_le_pow_left₀ (by positivity) habs_gt.le 2
      have hmul := mul_le_mul_of_nonneg_left hprof (by positivity : 0 ≤ α * lam)
      exact mul_le_mul hpow_le (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_nonneg _) (by positivity)
    have hcard : ((midTailNatWindow lam).card : ℝ) ≤ 2 * lam := by
      have hsub : (midTailNatWindow lam).card ≤ N :=
        (Finset.card_filter_le (Finset.Icc 1 N) _).trans_eq (by simp)
      exact (Nat.cast_le.mpr hsub).trans (Nat.floor_le (by positivity))
    have hsum_le : (∑ n ∈ midTailNatWindow lam, saddleTerm α lam n) ≤
        (2 * lam) * (lam ^ (α / 2) * Real.exp (-(α / 3) * lam ^ (1 / 5 : ℝ))) :=
      (Finset.sum_le_card_nsmul _ _ _ hterm).trans
        (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity))
    have hrpow_id : (1 / Real.sqrt lam) * (2 * lam) * lam ^ (α / 2) = 2 * lam ^ ((α + 1) / 2) := by
      have h1 : (1 / Real.sqrt lam) * lam = lam ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, inv_mul_eq_div,
          ← Real.rpow_one_sub' hlam_pos.le (by norm_num)]; norm_num
      rw [show (1 / Real.sqrt lam) * (2 * lam) * lam ^ (α / 2) =
        2 * (((1 / Real.sqrt lam) * lam) * lam ^ (α / 2)) by ring, h1, ← Real.rpow_add hlam_pos]
      congr 2; ring
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by rw [← mul_assoc, ← mul_assoc, hrpow_id, mul_assoc])

private def centralIntWindow (lam : ℝ) : Finset ℤ :=
  Finset.Icc (Int.ceil (lam - lam ^ (3 / 5 : ℝ))) (Int.floor (lam + lam ^ (3 / 5 : ℝ)))

private lemma mem_centralIntWindow_iff {lam : ℝ} {z : ℤ} :
    z ∈ centralIntWindow lam ↔ |(z : ℝ) - lam| ≤ lam ^ (3 / 5 : ℝ) := by
  rw [centralIntWindow, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma sum_centralNatWindow_gaussian_eq_int {α lam : ℝ} (hlam : 32 ≤ lam) :
    (∑ n ∈ centralNatWindow lam, Real.exp (-(α / 2) * (((n : ℝ) - lam) / Real.sqrt lam) ^ 2)) =
      ∑ z ∈ centralIntWindow lam,
        Real.exp (-(α / 2) * ((z : ℝ) * (1 / Real.sqrt lam) - Real.sqrt lam) ^ 2) := by
  have hlam_pos : 0 < lam := by linarith
  have h35 := rpow_three_fifths_le_quarter_mul hlam
  refine Finset.sum_bij (fun n _ ↦ (n : ℤ)) ?_ (fun _ _ _ _ ↦ Int.ofNat.inj) ?_ ?_
  · intro n hn
    simp only [centralNatWindow, Finset.mem_filter] at hn
    exact mem_centralIntWindow_iff.mpr (by simpa using hn.2)
  · intro z hz
    rw [mem_centralIntWindow_iff] at hz
    have hz_lo : 24 ≤ (z : ℝ) := by linarith [(abs_sub_le_iff.mp hz).2]
    have hz_hi : (z : ℝ) ≤ 5 / 4 * lam := by linarith [(abs_sub_le_iff.mp hz).1]
    have hz_nn : 0 ≤ z := by exact_mod_cast (by linarith : (0 : ℝ) ≤ z)
    have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_nn
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hz_nn⟩
    simp only [centralNatWindow, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by exact_mod_cast (by rw [hcast]; linarith : (1 : ℝ) ≤ (z.toNat : ℕ)),
      Nat.le_floor (by rw [hcast]; linarith)⟩, by rwa [hcast]⟩
  · intro n _
    congr 2; push_cast; congr 1
    field_simp [(Real.sqrt_pos.mpr hlam_pos).ne']; rw [Real.sq_sqrt hlam_pos.le]

private lemma tendsto_gaussian_centralNatWindow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ (1 / Real.sqrt lam) *
        ∑ n ∈ centralNatWindow lam, Real.exp (-(α / 2) * (((n : ℝ) - lam) / Real.sqrt lam) ^ 2))
      atTop (nhds (Real.sqrt (2 * Real.pi / α))) := by
  have hfull : Tendsto (fun lam : ℝ ↦ (1 / Real.sqrt lam) *
      ∑' z : ℤ, Real.exp (-(α / 2) * ((z : ℝ) * (1 / Real.sqrt lam) - Real.sqrt lam) ^ 2))
      atTop (nhds (Real.sqrt (2 * Real.pi / α))) := by
    have herr : Tendsto (fun lam : ℝ ↦ 2 * (1 / Real.sqrt lam)) atTop (nhds 0) := by
      simpa [mul_zero, one_div] using Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
      show Real.sqrt (2 * Real.pi / α) = Real.sqrt (Real.pi / (α / 2)) by congr 1; ring]
    exact abs_mul_tsum_exp_neg_mul_sq_sub_sqrt_le (by positivity) (by positivity)
  have htail : Tendsto (fun lam : ℝ ↦ (1 / Real.sqrt lam) *
      ((∑' z : ℤ, Real.exp (-(α / 2) * ((z : ℝ) * (1 / Real.sqrt lam) - Real.sqrt lam) ^ 2)) -
        ∑ z ∈ centralIntWindow lam,
          Real.exp (-(α / 2) * ((z : ℝ) * (1 / Real.sqrt lam) - Real.sqrt lam) ^ 2)))
      atTop (nhds 0) := by
    let C : ℝ := Real.sqrt (Real.pi / (α / 4)) + 2
    have hub : Tendsto (fun lam : ℝ ↦ C * Real.exp (-(α / 4) * lam ^ (1 / 5 : ℝ)))
        atTop (nhds 0) := by
      simpa [Real.rpow_zero, one_mul, mul_zero] using
        (tendsto_rpow_mul_exp_neg_rpow_fifth 0 (b := α / 4) (by positivity)).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      have hs := summable_exp_neg_mul_int_mul_sub_sq (a := α / 2) (c := Real.sqrt lam)
        (h := 1 / Real.sqrt lam) (by positivity) (by positivity)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr
        (hs.sum_le_tsum (centralIntWindow lam) fun _ _ ↦ (Real.exp_pos _).le))
    · filter_upwards [eventually_ge_atTop (32 : ℝ)] with lam hlam
      have hlam_pos : 0 < lam := by linarith
      set h := 1 / Real.sqrt lam
      have hh_pos : 0 < h := by positivity
      have hh_le1 : h ≤ 1 := by
        dsimp [h]; rw [div_le_one (Real.sqrt_pos.mpr hlam_pos), Real.one_le_sqrt]; linarith
      let F2 : ℤ → ℝ := fun z ↦ Real.exp (-(α / 2) * ((z : ℝ) * h - Real.sqrt lam) ^ 2)
      let F4 : ℤ → ℝ := fun z ↦ Real.exp (-(α / 4) * ((z : ℝ) * h - Real.sqrt lam) ^ 2)
      have hs2 : Summable F2 := summable_exp_neg_mul_int_mul_sub_sq (by positivity) hh_pos
      have hs4 : Summable F4 := summable_exp_neg_mul_int_mul_sub_sq (by positivity) hh_pos
      let F_in : ℤ → ℝ := fun z ↦ if z ∈ centralIntWindow lam then F2 z else 0
      let F_out : ℤ → ℝ := fun z ↦ if z ∈ centralIntWindow lam then 0 else F2 z
      have hs_in : Summable F_in := Summable.of_nonneg_of_le
        (fun z ↦ by dsimp [F_in]; split_ifs <;> positivity)
        (fun z ↦ by dsimp [F_in]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hs2
      have hs_out : Summable F_out := Summable.of_nonneg_of_le
        (fun z ↦ by dsimp [F_out]; split_ifs <;> positivity)
        (fun z ↦ by dsimp [F_out]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hs2
      have hsplit_tsum :
          (∑' z : ℤ, F2 z) - ∑ z ∈ centralIntWindow lam, F2 z = ∑' z : ℤ, F_out z := by
        have hadd : (∑' z : ℤ, F2 z) = (∑' z : ℤ, F_in z) + ∑' z : ℤ, F_out z := by
          rw [← hs_in.tsum_add hs_out]
          exact tsum_congr fun z ↦ by dsimp [F_in, F_out]; split_ifs <;> simp
        have hin_eq : (∑' z : ℤ, F_in z) = ∑ z ∈ centralIntWindow lam, F2 z :=
          (tsum_eq_sum (s := centralIntWindow lam) fun z hz ↦ by simp [F_in, hz]).trans
            (Finset.sum_congr rfl fun z hz ↦ by simp [F_in, hz])
        linarith
      have hout_le (z : ℤ) : F_out z ≤ Real.exp (-(α / 4) * lam ^ (1 / 5 : ℝ)) * F4 z := by
        dsimp [F_out]; split_ifs with hz
        · positivity
        · rw [mem_centralIntWindow_iff, not_le] at hz
          have hu_sq : ((z : ℝ) * h - Real.sqrt lam) ^ 2 = ((z : ℝ) - lam) ^ 2 / lam := by
            dsimp [h]; field_simp [(Real.sqrt_pos.mpr hlam_pos).ne']
            rw [Real.sq_sqrt hlam_pos.le]; ring
          have h15 : lam ^ (1 / 5 : ℝ) ≤ ((z : ℝ) * h - Real.sqrt lam) ^ 2 := by
            rw [show lam ^ (1 / 5 : ℝ) = (lam ^ (3 / 5 : ℝ)) ^ 2 / lam by
              rw [← Real.rpow_natCast (lam ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hlam_pos.le,
                ← Real.rpow_sub_one hlam_pos.ne']; congr 1; norm_num, hu_sq]
            refine div_le_div_of_nonneg_right ?_ hlam_pos.le
            rw [← sq_abs ((z : ℝ) - lam)]; exact pow_le_pow_left₀ (by positivity) hz.le 2
          have hexp1 : F4 z ≤ Real.exp (-(α / 4) * lam ^ (1 / 5 : ℝ)) := by
            dsimp [F4]; exact Real.exp_le_exp.mpr (by nlinarith)
          rw [show F2 z = F4 z * F4 z by dsimp [F2, F4]; rw [← Real.exp_add]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
      have htsum_out := Summable.tsum_le_tsum hout_le hs_out (hs4.mul_left _)
      rw [tsum_mul_left] at htsum_out
      have hZ4 : h * (∑' z : ℤ, F4 z) ≤ C := by
        have habs := abs_mul_tsum_exp_neg_mul_sq_sub_sqrt_le (a := α / 4) (c := Real.sqrt lam)
          (by positivity) hh_pos
        dsimp [C]; linarith [(abs_le.mp habs).2]
      rw [hsplit_tsum]
      exact (by linarith [mul_le_mul_of_nonneg_left htsum_out hh_pos.le] :
          h * ∑' z : ℤ, F_out z ≤ Real.exp (-(α / 4) * lam ^ (1 / 5 : ℝ)) * (h * ∑' z : ℤ, F4 z))
        |>.trans ((mul_le_mul_of_nonneg_left hZ4 (Real.exp_nonneg _)).trans_eq (mul_comm _ _))
  have hsub := hfull.sub htail
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (32 : ℝ)] with lam hlam
  rw [← mul_sub, sub_sub_cancel, ← sum_centralNatWindow_gaussian_eq_int hlam]

private lemma tendsto_saddle_central {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ (1 / Real.sqrt lam) *
        ∑ n ∈ centralNatWindow lam, saddleTerm α lam n)
      atTop (nhds (Real.sqrt (2 * Real.pi / α))) := by
  let δ : ℝ → ℝ := fun lam ↦ lam ^ (-2 / 5 : ℝ)
  let ε : ℝ → ℝ := fun lam ↦ α * lam ^ (-1 / 5 : ℝ) + α / (6 * lam)
  let SG : ℝ → ℝ := fun lam ↦ (1 / Real.sqrt lam) *
    ∑ n ∈ centralNatWindow lam, Real.exp (-(α / 2) * (((n : ℝ) - lam) / Real.sqrt lam) ^ 2)
  have hδ0 : Tendsto δ atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).congr fun _ ↦ by congr 1; norm_num
  have hε0 : Tendsto ε atTop (nhds 0) := by
    have h1 : Tendsto (fun lam : ℝ ↦ α * lam ^ (-1 / 5 : ℝ)) atTop (nhds 0) := by
      simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).congr
        fun _ ↦ by congr 1; norm_num).const_mul α
    simpa using h1.add (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) tendsto_id))
  have hpref (s : ℝ) :
      Tendsto (fun lam ↦ (1 + s * δ lam) ^ (-α / 2) * Real.exp (-s * ε lam)) atTop (nhds 1) := by
    have h1 : Tendsto (fun lam ↦ (1 + s * δ lam) ^ (-α / 2))
        atTop (nhds ((1 + s * 0 : ℝ) ^ (-α / 2))) :=
      (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow continuousAt_const
        (Or.inl (by norm_num))).tendsto).comp hδ0
    have h2 : Tendsto (fun lam ↦ Real.exp (-s * ε lam)) atTop (nhds (Real.exp (-s * 0))) :=
      (Real.continuous_exp.tendsto (-s * 0)).comp (hε0.const_mul (-s))
    simpa using h1.mul h2
  have hlo_lim := (hpref 1).mul (tendsto_gaussian_centralNatWindow hα)
  have hhi_lim := (hpref (-1)).mul (tendsto_gaussian_centralNatWindow hα)
  rw [one_mul] at hlo_lim hhi_lim
  have hbounds : ∀ᶠ lam in atTop,
      (1 + 1 * δ lam) ^ (-α / 2) * Real.exp (-1 * ε lam) * SG lam ≤
        (1 / Real.sqrt lam) * (∑ n ∈ centralNatWindow lam, saddleTerm α lam n) ∧
      (1 / Real.sqrt lam) * (∑ n ∈ centralNatWindow lam, saddleTerm α lam n) ≤
        (1 + (-1) * δ lam) ^ (-α / 2) * Real.exp (-(-1) * ε lam) * SG lam := by
    filter_upwards [eventually_ge_atTop (32 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    have hδ_le : δ lam ≤ 1 / 4 := rpow_neg_two_fifths_le_quarter hlam
    have h35 := rpow_three_fifths_le_quarter_mul hlam
    have hterm : ∀ n ∈ centralNatWindow lam,
        ((1 + 1 * δ lam) ^ (-α / 2) * Real.exp (-1 * ε lam)) *
            Real.exp (-(α / 2) * (((n : ℝ) - lam) / Real.sqrt lam) ^ 2) ≤ saddleTerm α lam n ∧
        saddleTerm α lam n ≤ ((1 + (-1) * δ lam) ^ (-α / 2) * Real.exp (-(-1) * ε lam)) *
            Real.exp (-(α / 2) * (((n : ℝ) - lam) / Real.sqrt lam) ^ 2) := by
      intro n hn
      simp only [centralNatWindow, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, _⟩, habs⟩
      rw [saddleTerm_of_pos hn1]; dsimp only
      set t := ((n : ℝ) - lam) / lam
      have ht_abs : |t| ≤ δ lam := by
        have h35_div : lam ^ (3 / 5 : ℝ) / lam = δ lam := by
          dsimp [δ]; rw [← Real.rpow_sub_one hlam_pos.ne']; congr 1; norm_num
        dsimp [t]; rw [abs_div, abs_of_pos hlam_pos, ← h35_div]
        exact div_le_div_of_nonneg_right habs hlam_pos.le
      have ht_bounds := abs_le.mp ht_abs
      have hpow_lo : (1 + 1 * δ lam) ^ (-α / 2) ≤ (1 + t) ^ (-α / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      have hpow_hi : (1 + t) ^ (-α / 2) ≤ (1 + (-1) * δ lam) ^ (-α / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      have hn_ge_half : lam / 2 ≤ (n : ℝ) := by linarith [(abs_sub_le_iff.mp habs).2]
      have hα_rob_nn : 0 ≤ α * Real.robbinsRem n := mul_nonneg hα.le
        (lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem hn1)).le
      have hα_rob_hi : α * Real.robbinsRem n ≤ α / (6 * lam) := by
        have hrob_hi : Real.robbinsRem n ≤ 1 / (6 * lam) :=
          (Real.robbinsRem_lt_one_div_twelve_mul hn1).le.trans
            (one_div_le_one_div_of_le (by positivity) (by linarith))
        exact (mul_le_mul_of_nonneg_left hrob_hi hα.le).trans_eq (by ring)
      have htaylor := abs_sub_one_add_mul_log_add_sq_div_two_le (δ := δ lam) (by linarith) ht_abs
      have hR_abs : |α * lam * (t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2)| ≤
          α * lam ^ (-1 / 5 : ℝ) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < α * lam)]
        have h2 : |t| ^ 3 / (6 * (1 - δ lam) ^ 2) ≤ δ lam ^ 3 / (6 * (1 / 2) ^ 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg t) ht_abs 3)
            (by norm_num) (by nlinarith)
        rw [show δ lam ^ 3 = lam ^ (-6 / 5 : ℝ) by
            dsimp [δ]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hlam_pos.le]; congr 1; norm_num,
          show (6 : ℝ) * (1 / 2) ^ 2 = 3 / 2 by norm_num] at h2
        have ht3_le : |t| ^ 3 / (6 * (1 - δ lam) ^ 2) ≤ lam ^ (-6 / 5 : ℝ) := by
          linarith [Real.rpow_nonneg hlam_pos.le (-6 / 5 : ℝ)]
        exact (mul_le_mul_of_nonneg_left (htaylor.trans ht3_le) (by positivity)).trans_eq
          (by rw [mul_assoc, show (-1 / 5 : ℝ) = 1 + (-6 / 5 : ℝ) by norm_num,
            Real.rpow_add hlam_pos, Real.rpow_one])
      have hexp_split : α * lam * (t - (1 + t) * Real.log (1 + t)) - α * Real.robbinsRem n =
          (α * lam * (t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2) - α * Real.robbinsRem n) +
            (-(α / 2) * (((n : ℝ) - lam) / Real.sqrt lam) ^ 2) := by
        have hq : -(α / 2) * (((n : ℝ) - lam) / Real.sqrt lam) ^ 2 = -(α * lam * (t ^ 2 / 2)) := by
          dsimp [t]; rw [div_pow, Real.sq_sqrt hlam_pos.le]; field_simp [hlam_pos.ne']
        rw [hq]; ring
      have herr_bounds := abs_le.mp hR_abs
      rw [hexp_split, Real.exp_add]
      refine ⟨?_, ?_⟩
      · rw [mul_assoc]
        exact mul_le_mul hpow_lo (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by dsimp [ε]; linarith)) (Real.exp_nonneg _))
          (by positivity) (Real.rpow_nonneg (by linarith) _)
      · exact (mul_le_mul hpow_hi (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by dsimp [ε]; linarith)) (Real.exp_nonneg _))
          (by positivity) (Real.rpow_nonneg (by linarith) _)).trans_eq (mul_assoc _ _ _).symm
    refine ⟨?_, ?_⟩
    · have hsum := Finset.sum_le_sum fun n hn ↦ (hterm n hn).1
      rw [← Finset.mul_sum] at hsum
      exact (by dsimp [SG]; ring : (1 + 1 * δ lam) ^ (-α / 2) * Real.exp (-1 * ε lam) * SG lam =
        (1 / Real.sqrt lam) * (((1 + 1 * δ lam) ^ (-α / 2) * Real.exp (-1 * ε lam)) *
          ∑ n ∈ centralNatWindow lam,
            Real.exp (-(α / 2) * (((n : ℝ) - lam) / Real.sqrt lam) ^ 2))).trans_le
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    · have hsum := Finset.sum_le_sum fun n hn ↦ (hterm n hn).2
      rw [← Finset.mul_sum] at hsum
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp [SG]; ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- For every `α > 0`, the ratio of `poissonPsi α lam` to
`(1 / √α) * (2 * π * lam) ^ ((1 - α) / 2)` converges to `1` as `lam → ∞`. -/
theorem tendsto_poissonPsi_div_asymptotic {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun lam : ℝ ↦ poissonPsi α lam / ((1 / Real.sqrt α) * (2 * Real.pi * lam) ^ ((1 - α) / 2)))
      Filter.atTop (nhds 1) := by
  have hsaddle_sum : Tendsto (fun lam : ℝ ↦ (1 / Real.sqrt lam) * ∑' n : ℕ, saddleTerm α lam n)
      atTop (nhds (Real.sqrt (2 * Real.pi / α))) := by
    have h3 := ((tendsto_saddle_central hα).add (tendsto_saddle_mid_tail hα)).add
      (tendsto_saddle_far_tail hα)
    rw [add_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (32 : ℝ)] with lam hlam
    set N := Nat.floor (2 * lam)
    have htot := (summable_saddleTerm hα (by linarith)).sum_add_tsum_nat_add (N + 1)
    have hrange : (∑ n ∈ Finset.range (N + 1), saddleTerm α lam n) =
        ∑ n ∈ Finset.Icc 1 N, saddleTerm α lam n := by
      have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), saddleTerm_zero, zero_add]
    have hfilt := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
      (fun n : ℕ ↦ |(n : ℝ) - lam| ≤ lam ^ (3 / 5 : ℝ)) (saddleTerm α lam)).symm
    change ((1 / Real.sqrt lam) * ∑ n ∈ centralNatWindow lam, saddleTerm α lam n) +
        ((1 / Real.sqrt lam) * ∑ n ∈ midTailNatWindow lam, saddleTerm α lam n) +
        ((1 / Real.sqrt lam) * ∑' k : ℕ, saddleTerm α lam (k + (N + 1))) =
      (1 / Real.sqrt lam) * ∑' n : ℕ, saddleTerm α lam n
    rw [← htot, hrange, hfilt, centralNatWindow, midTailNatWindow]; ring
  have hscaled : Tendsto (fun lam : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * lam)) *
      ∑' n : ℕ, saddleTerm α lam n) atTop (nhds (1 / Real.sqrt α)) := by
    have hm := hsaddle_sum.const_mul (1 / Real.sqrt (2 * Real.pi))
    rw [show (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * Real.pi / α) = 1 / Real.sqrt α by
      rw [Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
        (Real.sqrt_pos.mpr hα).ne']] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) lam]; ring
  have hpsi_div : Tendsto (fun lam : ℝ ↦ poissonPsi α lam / (2 * Real.pi * lam) ^ ((1 - α) / 2))
      atTop (nhds (1 / Real.sqrt α)) := by
    have h := (tendsto_zero_term_div_rpow hα).add hscaled
    rw [zero_add] at h
    exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦
      (poissonPsi_div_rpow_eq_zero_add_saddleTerm hα hlam).symm)
  have h1 := hpsi_div.div_const (1 / Real.sqrt α)
  rw [div_self (one_div_ne_zero (Real.sqrt_pos.mpr hα).ne')] at h1
  exact h1.congr fun lam ↦ by rw [div_div, mul_comm ((2 * Real.pi * lam) ^ ((1 - α) / 2))]

/-- Asymptotic equivalence `poissonPsi α lam ~ (1 / √α) * (2 * π * lam) ^ ((1 - α) / 2)` as
`lam → ∞` for every `α > 0`. -/
theorem isEquivalent_poissonPsi_atTop {α : ℝ} (hα : 0 < α) :
    Asymptotics.IsEquivalent Filter.atTop (poissonPsi α)
      (fun lam : ℝ ↦ (1 / Real.sqrt α) * (2 * Real.pi * lam) ^ ((1 - α) / 2)) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr (tendsto_poissonPsi_div_asymptotic hα)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
  exact mul_ne_zero (one_div_ne_zero (Real.sqrt_pos.mpr hα).ne')
    (Real.rpow_pos_of_pos (by positivity) _).ne'

/-! ### 2. Divergence and logarithmic asymptotics of Shannon, Rényi, and generalized Rényi -/

private lemma tendsto_floor_atTop : Tendsto (fun lam : ℝ ↦ (Nat.floor lam : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun b ↦ ⟨max (b + 1) 1, fun lam hlam ↦ by
    linarith [Nat.lt_floor_add_one lam, le_max_left (b + 1) 1]⟩

private lemma tendsto_neg_log_poissonMode_atTop :
    Tendsto (fun lam : ℝ ↦ -Real.log (poissonMode lam)) atTop atTop := by
  have hlb : Tendsto (fun lam : ℝ ↦ (1 / 2 : ℝ) * Real.log (2 * Real.pi * (Nat.floor lam : ℝ)))
      atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      (Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_floor_atTop))
  refine tendsto_atTop_mono' atTop ?_ hlb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
  have hn1 : 1 ≤ Nat.floor lam := Nat.le_floor (by exact_mod_cast hlam)
  have hlog := Real.log_le_log (poissonMode_pos (by linarith))
    (poissonMode_lt_inv_sqrt_floor hlam).le
  rw [one_div, Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow (by positivity)] at hlog
  linarith

/-- The Shannon entropy of the Poisson distribution diverges to `+∞` as `lam → ∞`. -/
theorem tendsto_poissonShannonEntropy_atTop :
    Tendsto poissonShannonEntropy atTop atTop :=
  tendsto_atTop_mono' atTop
    ((eventually_gt_atTop 0).mono fun _ ↦ neg_log_poissonMode_le_poissonShannonEntropy)
    tendsto_neg_log_poissonMode_atTop

/-- For every `α > 0` with `α ≠ 1`, the Rényi entropy `poissonRenyiEntropy α lam` diverges to `+∞`
as `lam → ∞`. -/
theorem tendsto_poissonRenyiEntropy_atTop {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    Tendsto (poissonRenyiEntropy α) atTop atTop :=
  tendsto_atTop_mono' atTop
    ((eventually_gt_atTop 0).mono fun _ ↦ neg_log_poissonMode_le_poissonRenyiEntropy hα hα1)
    tendsto_neg_log_poissonMode_atTop

/-- For every `α > 0`, the one-parameter generalized Rényi entropy `poissonGenRenyiOne α lam`
diverges to `+∞` as `lam → ∞`. -/
theorem tendsto_poissonGenRenyiOne_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (poissonGenRenyiOne α) atTop atTop :=
  tendsto_atTop_mono' atTop
    ((eventually_gt_atTop 0).mono fun _ ↦ neg_log_poissonMode_le_poissonGenRenyiOne hα)
    tendsto_neg_log_poissonMode_atTop

/-- For all `α, β > 0` with `α ≠ β`, the two-parameter generalized Rényi entropy
`poissonGenRenyiTwo α β lam` diverges to `+∞` as `lam → ∞`. -/
theorem tendsto_poissonGenRenyiTwo_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hne : α ≠ β) :
    Tendsto (poissonGenRenyiTwo α β) atTop atTop :=
  tendsto_atTop_mono' atTop
    ((eventually_gt_atTop 0).mono fun _ ↦ neg_log_poissonMode_le_poissonGenRenyiTwo hα hβ hne)
    tendsto_neg_log_poissonMode_atTop

/-- Strict positivity `0 < log α / (2 * (α - 1))` for `α > 0` with `α ≠ 1`. -/
theorem log_div_two_mul_sub_one_pos {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    0 < Real.log α / (2 * (α - 1)) := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact div_pos_of_neg_of_neg (Real.log_neg hα hlt) (by linarith)
  · exact div_pos (Real.log_pos hgt) (by linarith)

/-- Strict positivity `0 < (log β - log α) / (2 * (β - α))` for `α, β > 0` with `α ≠ β`. -/
theorem log_sub_log_div_two_mul_sub_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hne : α ≠ β) :
    0 < (Real.log β - Real.log α) / (2 * (β - α)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact div_pos (sub_pos.mpr (Real.log_lt_log hα hlt)) (by linarith)
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log hβ hgt)) (by linarith)

private lemma isEquivalent_of_sub_tendsto_zero {u v : ℝ → ℝ}
    (hsub : Tendsto (fun x ↦ u x - v x) atTop (nhds 0)) (hv : Tendsto v atTop atTop) :
    Asymptotics.IsEquivalent atTop u v := by
  have hv_pos : ∀ᶠ x in atTop, 0 < v x := hv.eventually_gt_atTop 0
  refine (Asymptotics.isEquivalent_iff_tendsto_one (hv_pos.mono fun _ h ↦ h.ne')).mpr ?_
  have hdiv : Tendsto (fun x ↦ 1 + (u x - v x) / v x) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (hsub.div_atTop hv)
  rw [add_zero] at hdiv
  exact hdiv.congr' (hv_pos.mono fun x hx ↦ by simp only [Pi.div_apply]; field_simp [hx.ne']; ring)

private lemma tendsto_half_log_two_pi_add_atTop (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ 1 / 2 * Real.log (2 * Real.pi * lam) + c) atTop atTop :=
  (Tendsto.const_mul_atTop (by norm_num)
    (Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id))).atTop_add
    tendsto_const_nhds

private def descFactReal : ℕ → ℝ → ℝ
  | 0, _ => 1
  | m + 1, x => x * descFactReal m (x - 1)

private lemma hasSum_descFactReal_mul_poissonProb (m : ℕ) (lam : ℝ) :
    HasSum (fun k : ℕ ↦ descFactReal m (k : ℝ) * poissonProb lam k) (lam ^ m) := by
  induction m with
  | zero => simpa [descFactReal] using hasSum_poissonProb lam
  | succ m ih =>
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, descFactReal, zero_mul, sub_zero, pow_succ']
    refine (ih.mul_left lam).congr_fun fun k ↦ ?_
    rw [show (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) * descFactReal m (k : ℝ) * poissonProb lam (k + 1) =
        descFactReal m (k : ℝ) * (((k + 1 : ℕ) : ℝ) * poissonProb lam (k + 1)) by ring,
      poissonProb_succ_mul, mul_left_comm]

private lemma hasSum_sub_mul_poissonProb (lam : ℝ) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) - lam) * poissonProb lam k) 0 := by
  have h := (hasSum_descFactReal_mul_poissonProb 1 lam).add
    ((hasSum_descFactReal_mul_poissonProb 0 lam).mul_left (-lam))
  simp only [pow_one, pow_zero, mul_one, add_neg_cancel] at h
  exact h.congr_fun fun k ↦ by dsimp only [descFactReal]; ring

private lemma hasSum_sub_sq_mul_poissonProb (lam : ℝ) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) - lam) ^ 2 * poissonProb lam k) lam := by
  have h := ((hasSum_descFactReal_mul_poissonProb 2 lam).add
    ((hasSum_descFactReal_mul_poissonProb 1 lam).mul_left (1 - 2 * lam))).add
    ((hasSum_descFactReal_mul_poissonProb 0 lam).mul_left (lam ^ 2))
  rw [show lam ^ 2 + (1 - 2 * lam) * lam ^ 1 + lam ^ 2 * lam ^ 0 = lam by ring] at h
  exact h.congr_fun fun k ↦ by dsimp only [descFactReal]; ring

private lemma hasSum_sub_pow_four_mul_poissonProb (lam : ℝ) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) - lam) ^ 4 * poissonProb lam k) (3 * lam ^ 2 + lam) := by
  have h := ((((hasSum_descFactReal_mul_poissonProb 4 lam).add
    ((hasSum_descFactReal_mul_poissonProb 3 lam).mul_left (6 - 4 * lam))).add
    ((hasSum_descFactReal_mul_poissonProb 2 lam).mul_left (7 - 12 * lam + 6 * lam ^ 2))).add
    ((hasSum_descFactReal_mul_poissonProb 1 lam).mul_left
      (1 - 4 * lam + 6 * lam ^ 2 - 4 * lam ^ 3))).add
    ((hasSum_descFactReal_mul_poissonProb 0 lam).mul_left (lam ^ 4))
  rw [show lam ^ 4 + (6 - 4 * lam) * lam ^ 3 + (7 - 12 * lam + 6 * lam ^ 2) * lam ^ 2 +
      (1 - 4 * lam + 6 * lam ^ 2 - 4 * lam ^ 3) * lam ^ 1 + lam ^ 4 * lam ^ 0 =
      3 * lam ^ 2 + lam by ring] at h
  exact h.congr_fun fun k ↦ by dsimp only [descFactReal]; ring

private def shannonRem (lam : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1 / 2) * Real.log ((k : ℝ) / lam) -
    (((k : ℝ) - lam) + ((k : ℝ) - lam) ^ 2 / (2 * lam))

private lemma shannon_profile_bound {lam t : ℝ} (hlam : 1 ≤ lam) (h1t_ge : 1 / lam ≤ 1 + t) :
    lam * |t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2| + (1 / 2) * |Real.log (1 + t)| ≤
      42 * (lam * Real.sqrt lam * t ^ 4) + 2 * (Real.sqrt lam * t ^ 2) + 1 / Real.sqrt lam := by
  have hlam_pos : 0 < lam := by linarith
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.mpr hlam
  have hlam_sqrt_ge1 : 1 ≤ lam * Real.sqrt lam := by nlinarith
  have h1t_pos : 0 < 1 + t := lt_of_lt_of_le (by positivity) h1t_ge
  by_cases ht : |t| ≤ 1 / 2
  · have ht_lo : -(1 / 2) ≤ t := (abs_le.mp ht).1
    have hΔ := abs_sub_one_add_mul_log_add_sq_div_two_le (t := t) (δ := 1 / 2) (by norm_num) ht
    rw [show (6 : ℝ) * (1 - 1 / 2) ^ 2 = 3 / 2 by norm_num] at hΔ
    have hΔ_t3 : |t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2| ≤ |t| ^ 3 :=
      hΔ.trans (by linarith [pow_nonneg (abs_nonneg t) 3])
    have hlog_hi : Real.log (1 + t) ≤ 2 * |t| :=
      (Real.log_le_sub_one_of_pos h1t_pos).trans (by linarith [le_abs_self t, abs_nonneg t])
    have hlog_lo : -(2 * |t|) ≤ Real.log (1 + t) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
      rw [Real.log_inv] at hinv
      have hfrac : (1 + t)⁻¹ - 1 ≤ 2 * |t| := by
        rw [inv_eq_one_div, div_sub_one h1t_pos.ne', div_le_iff₀ h1t_pos]
        nlinarith [neg_abs_le t, abs_nonneg t]
      linarith
    have hhalf_log : (1 / 2) * |Real.log (1 + t)| ≤ |t| := by
      linarith [abs_le.mpr ⟨hlog_lo, hlog_hi⟩]
    have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
    have ht3 : t ^ 2 * |t| = |t| ^ 3 := by rw [← ht2]; ring
    have hlam_t3 : lam * |t| ^ 3 ≤
        (1 / 2) * (lam * Real.sqrt lam * t ^ 4) + (1 / 2) * (Real.sqrt lam * t ^ 2) := by
      have hsq : 0 ≤ Real.sqrt lam * (Real.sqrt lam * t ^ 2 - |t|) ^ 2 := by positivity
      have hexp : Real.sqrt lam * (Real.sqrt lam * t ^ 2 - |t|) ^ 2 =
          lam * Real.sqrt lam * t ^ 4 - 2 * (lam * |t| ^ 3) + Real.sqrt lam * t ^ 2 :=
        calc Real.sqrt lam * (Real.sqrt lam * t ^ 2 - |t|) ^ 2
            = Real.sqrt lam * ((Real.sqrt lam) ^ 2 * t ^ 4 - 2 * Real.sqrt lam * (t ^ 2 * |t|) +
                |t| ^ 2) := by ring
          _ = Real.sqrt lam * (lam * t ^ 4 - 2 * Real.sqrt lam * |t| ^ 3 + t ^ 2) := by
                rw [Real.sq_sqrt hlam_pos.le, ht3, ht2]
          _ = lam * Real.sqrt lam * t ^ 4 - 2 * ((Real.sqrt lam) ^ 2 * |t| ^ 3) +
                Real.sqrt lam * t ^ 2 := by ring
          _ = lam * Real.sqrt lam * t ^ 4 - 2 * (lam * |t| ^ 3) + Real.sqrt lam * t ^ 2 := by
                rw [Real.sq_sqrt hlam_pos.le]
      linarith
    have hyoung1 : 2 * |t| ≤ Real.sqrt lam * t ^ 2 + 1 / Real.sqrt lam := by
      have hsq : 0 ≤ (Real.sqrt lam * |t| - 1) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt lam * t ^ 2 + 1 / Real.sqrt lam - 2 * |t|) * Real.sqrt lam =
          (Real.sqrt lam * |t| - 1) ^ 2 := by
        calc (Real.sqrt lam * t ^ 2 + 1 / Real.sqrt lam - 2 * |t|) * Real.sqrt lam
            = (Real.sqrt lam) ^ 2 * |t| ^ 2 + 1 - 2 * Real.sqrt lam * |t| := by
                rw [ht2]; field_simp [hsqrt_pos.ne']
          _ = (Real.sqrt lam * |t| - 1) ^ 2 := by ring
      nlinarith
    have hlam_Δ := mul_le_mul_of_nonneg_left hΔ_t3 hlam_pos.le
    linarith [(by positivity : 0 ≤ lam * Real.sqrt lam * t ^ 4),
      (by positivity : 0 ≤ Real.sqrt lam * t ^ 2), (by positivity : 0 ≤ 1 / Real.sqrt lam)]
  · push Not at ht
    have ht2 : 1 / 4 < t ^ 2 := by rw [← sq_abs]; nlinarith
    have ht4 : 1 / 16 < t ^ 4 := by nlinarith
    have hlog_lam : Real.log lam ≤ 2 * Real.sqrt lam := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos, Real.log_sqrt hlam_pos.le]
    have habs_t : |t| ≤ 8 * t ^ 4 := by
      have habs4 : |t| ^ 4 = t ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      nlinarith [sq_nonneg (|t| - 1 / 2)]
    have hpoly : |t + t ^ 2 / 2| ≤ 10 * Real.sqrt lam * t ^ 4 := by
      have h1 : |t + t ^ 2 / 2| ≤ |t| + t ^ 2 / 2 :=
        (abs_add_le _ _).trans (by rw [abs_div, abs_pow, sq_abs]; norm_num)
      nlinarith
    have hlog_bounds : |(1 + t) * Real.log (1 + t)| ≤ 16 * Real.sqrt lam * t ^ 4 ∧
        (1 / 2) * |Real.log (1 + t)| ≤ 16 * (lam * Real.sqrt lam * t ^ 4) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · have ht_gt : 1 / 2 < t := by rwa [abs_of_nonneg ht0] at ht
        have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
        have hlog_le : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos h1t_pos]
        rw [abs_mul, abs_of_pos h1t_pos, abs_of_nonneg hlog_nn]
        exact ⟨by nlinarith, by nlinarith⟩
      · have ht_lt : t < -(1 / 2) := by rw [abs_of_neg ht0] at ht; linarith
        have hlog_np : Real.log (1 + t) ≤ 0 := Real.log_nonpos h1t_pos.le (by linarith)
        have hlog_le_lam : -Real.log (1 + t) ≤ Real.log lam := by
          have h := Real.log_le_log (by positivity : 0 < 1 / lam) h1t_ge
          rw [one_div, Real.log_inv] at h; linarith
        rw [abs_mul, abs_of_pos h1t_pos, abs_of_nonpos hlog_np]
        exact ⟨by nlinarith, by nlinarith⟩
    have hΔ_bd : |t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2| ≤ 26 * Real.sqrt lam * t ^ 4 := by
      have h1 : |t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2| ≤
          |t + t ^ 2 / 2| + |(1 + t) * Real.log (1 + t)| := by
        rw [show t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2 =
          (t + t ^ 2 / 2) - (1 + t) * Real.log (1 + t) by ring]
        exact abs_sub _ _
      linarith [hlog_bounds.1]
    have hlam_Δ : lam * |t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2| ≤
        26 * (lam * Real.sqrt lam * t ^ 4) :=
      (mul_le_mul_of_nonneg_left hΔ_bd hlam_pos.le).trans_eq (by ring)
    linarith [hlog_bounds.2, (by positivity : 0 ≤ Real.sqrt lam * t ^ 2),
      (by positivity : 0 ≤ 1 / Real.sqrt lam)]

private lemma abs_shannonRem_le {lam : ℝ} (hlam : 1 ≤ lam) {k : ℕ} (hk : 1 ≤ k) :
    |shannonRem lam k| ≤ 42 * ((k : ℝ) - lam) ^ 4 / (lam ^ 2 * Real.sqrt lam) +
      2 * ((k : ℝ) - lam) ^ 2 / (lam * Real.sqrt lam) + 1 / Real.sqrt lam := by
  have hlam_pos : 0 < lam := by linarith
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  set t := ((k : ℝ) - lam) / lam
  have h1t_eq : 1 + t = (k : ℝ) / lam := by dsimp [t]; field_simp [hlam_pos.ne']; ring
  have h1t_ge : 1 / lam ≤ 1 + t :=
    h1t_eq ▸ div_le_div_of_nonneg_right (by exact_mod_cast hk) hlam_pos.le
  have hrem_eq : shannonRem lam k =
      -lam * (t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2) + (1 / 2) * Real.log (1 + t) := by
    have hk_eq : (k : ℝ) = lam * (1 + t) := by rw [h1t_eq]; field_simp [hlam_pos.ne']
    rw [shannonRem, ← h1t_eq, hk_eq]; field_simp [hlam_pos.ne']; ring
  have htri : |shannonRem lam k| ≤
      lam * |t - (1 + t) * Real.log (1 + t) + t ^ 2 / 2| + (1 / 2) * |Real.log (1 + t)| := by
    rw [hrem_eq]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos hlam_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hbd := shannon_profile_bound hlam h1t_ge
  have hr4 : 42 * (lam * Real.sqrt lam * t ^ 4) =
      42 * ((k : ℝ) - lam) ^ 4 / (lam ^ 2 * Real.sqrt lam) := by
    dsimp [t]; field_simp [hlam_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hlam_pos.le]
  have hr2 : 2 * (Real.sqrt lam * t ^ 2) =
      2 * ((k : ℝ) - lam) ^ 2 / (lam * Real.sqrt lam) := by
    dsimp [t]; field_simp [hlam_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hlam_pos.le]
  linarith

private lemma poissonProb_succ_mul_robbinsRem_le {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    poissonProb lam (i + 1) * Real.robbinsRem (i + 1) ≤ (1 / lam) * poissonProb lam (i + 2) := by
  have hrob : Real.robbinsRem (i + 1) ≤ 1 / ((i + 2 : ℕ) : ℝ) :=
    (Real.robbinsRem_lt_one_div_twelve_mul (by omega)).le.trans
      (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  refine (mul_le_mul_of_nonneg_left hrob (poissonProb_pos hlam _).le).trans_eq ?_
  have h := poissonProb_succ_mul lam (i + 1)
  field_simp [hlam.ne', (by positivity : ((i + 2 : ℕ) : ℝ) ≠ 0)]; push_cast at h ⊢; linarith

private lemma summable_poissonProb_succ_mul_robbinsRem {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun i : ℕ ↦ poissonProb lam (i + 1) * Real.robbinsRem (i + 1)) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (poissonProb_pos hlam _).le
    (lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem (by omega))).le)
    (poissonProb_succ_mul_robbinsRem_le hlam)
    (((summable_nat_add_iff 2).mpr (hasSum_poissonProb lam).summable).mul_left (1 / lam))

private lemma tendsto_tsum_poissonProb_succ_mul_robbinsRem :
    Tendsto (fun lam : ℝ ↦ ∑' i : ℕ, poissonProb lam (i + 1) * Real.robbinsRem (i + 1))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact tsum_nonneg fun _ ↦ mul_nonneg (poissonProb_pos hlam _).le
      (lt_trans (by positivity) (Real.one_div_twelve_mul_add_one_lt_robbinsRem (by omega))).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hs_p2 := (summable_nat_add_iff 2).mpr (hasSum_poissonProb lam).summable
    have hle := Summable.tsum_le_tsum (poissonProb_succ_mul_robbinsRem_le hlam)
      (summable_poissonProb_succ_mul_robbinsRem hlam) (hs_p2.mul_left (1 / lam))
    rw [tsum_mul_left] at hle
    have hsub1 : (∑' i : ℕ, poissonProb lam (i + 2)) ≤ 1 := by
      rw [← tsum_poissonProb lam]
      exact hs_p2.tsum_le_tsum_of_inj (fun i ↦ i + 2) (fun _ _ h ↦ by dsimp at h; omega)
        (fun k _ ↦ (poissonProb_pos hlam k).le) (fun _ ↦ le_rfl) (hasSum_poissonProb lam).summable
    exact hle.trans ((mul_le_mul_of_nonneg_left hsub1 (by positivity)).trans_eq (by simp [one_div]))

/-- Additive asymptotic `poissonShannonEntropy lam - (1 / 2 * log (2 * π * lam) + 1 / 2) → 0` as
`lam → ∞`. -/
theorem tendsto_poissonShannonEntropy_sub_asymptotic :
    Tendsto (fun lam ↦ poissonShannonEntropy lam - (1 / 2 * Real.log (2 * Real.pi * lam) + 1 / 2))
      atTop (nhds 0) := by
  have h0_term : Tendsto (fun lam : ℝ ↦
      (lam / 2 - 1 / 2 * Real.log (2 * Real.pi * lam)) * Real.exp (-lam)) atTop (nhds 0) := by
    have hbd : Tendsto (fun lam : ℝ ↦ (4 * Real.pi) * (lam * Real.exp (-lam))) atTop (nhds 0) := by
      simpa [Real.rpow_one, neg_one_mul, mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).const_mul (4 * Real.pi)
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlog_nn : 0 ≤ Real.log (2 * Real.pi * lam) :=
      Real.log_nonneg (by nlinarith [Real.two_le_pi])
    have hlog_le : Real.log (2 * Real.pi * lam) ≤ 2 * Real.pi * lam :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |lam / 2 - 1 / 2 * Real.log (2 * Real.pi * lam)| ≤ 4 * Real.pi * lam := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)]; nlinarith [Real.two_le_pi]
    exact (mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)).trans_eq (by ring)
  have hrem_lim : Tendsto (fun lam : ℝ ↦
      ∑' i : ℕ, poissonProb lam (i + 1) * shannonRem lam (i + 1)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (171 : ℝ))).div_atTop Real.tendsto_sqrt_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    let maj : ℕ → ℝ := fun k ↦ poissonProb lam k *
      (42 * ((k : ℝ) - lam) ^ 4 / (lam ^ 2 * Real.sqrt lam) +
        2 * ((k : ℝ) - lam) ^ 2 / (lam * Real.sqrt lam) + 1 / Real.sqrt lam)
    have hs_maj_hasSum : HasSum maj
        (42 / (lam ^ 2 * Real.sqrt lam) * (3 * lam ^ 2 + lam) +
          2 / (lam * Real.sqrt lam) * lam + 1 / Real.sqrt lam * 1) :=
      ((((hasSum_sub_pow_four_mul_poissonProb lam).mul_left (42 / (lam ^ 2 * Real.sqrt lam))).add
        ((hasSum_sub_sq_mul_poissonProb lam).mul_left (2 / (lam * Real.sqrt lam)))).add
        ((hasSum_poissonProb lam).mul_left (1 / Real.sqrt lam))).congr_fun fun k ↦ by
        dsimp [maj]; ring
    have hterm_maj (i : ℕ) : ‖poissonProb lam (i + 1) * shannonRem lam (i + 1)‖ ≤ maj (i + 1) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonProb_pos hlam_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_shannonRem_le hlam (by omega))
        (poissonProb_pos hlam_pos _).le
    have hs_rem : Summable (fun i : ℕ ↦ poissonProb lam (i + 1) * shannonRem lam (i + 1)) :=
      Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hs_maj_hasSum.summable) hterm_maj
    have hle1 := (norm_tsum_le_tsum_norm hs_rem.norm).trans (Summable.tsum_le_tsum hterm_maj
      hs_rem.norm ((summable_nat_add_iff 1).mpr hs_maj_hasSum.summable))
    have hdrop : (∑' i : ℕ, maj (i + 1)) ≤ ∑' k : ℕ, maj k := by
      rw [hs_maj_hasSum.summable.tsum_eq_zero_add]
      exact le_add_of_nonneg_left (mul_nonneg (poissonProb_pos hlam_pos 0).le (by positivity))
    have hval_le : 42 / (lam ^ 2 * Real.sqrt lam) * (3 * lam ^ 2 + lam) +
        2 / (lam * Real.sqrt lam) * lam + 1 / Real.sqrt lam * 1 ≤ 171 / Real.sqrt lam := by
      have h1 : 42 / (lam ^ 2 * Real.sqrt lam) * (3 * lam ^ 2 + lam) ≤
          42 / (lam ^ 2 * Real.sqrt lam) * (4 * lam ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have heq : 42 / (lam ^ 2 * Real.sqrt lam) * (4 * lam ^ 2) +
          2 / (lam * Real.sqrt lam) * lam + 1 / Real.sqrt lam * 1 = 171 / Real.sqrt lam := by
        field_simp [hlam_pos.ne', (Real.sqrt_pos.mpr hlam_pos).ne']; ring
      linarith
    exact hle1.trans (hdrop.trans (hs_maj_hasSum.tsum_eq.trans_le hval_le))
  have hsum := (h0_term.add hrem_lim).add tendsto_tsum_poissonProb_succ_mul_robbinsRem
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
  have hlam_pos : 0 < lam := by linarith
  have hs_fac : Summable (fun i : ℕ ↦
      lam ^ (i + 1) * Real.log ((i + 1).factorial : ℝ) / ((i + 1).factorial : ℝ)) :=
    ((summable_nat_add_iff 1).mpr
      (summable_log_factorial_mul_rpow_div_factorial_rpow zero_lt_one hlam_pos.le)).congr fun i ↦ by
      rw [mul_one, Real.rpow_natCast, Real.rpow_one]; ring
  rw [poissonShannonEntropy_eq_tsum_from_one hlam_pos, Real.log_div hlam_pos.ne'
    (Real.exp_ne_zero 1), Real.log_exp, ← hs_fac.tsum_mul_left (Real.exp (-lam))]
  let q : ℕ → ℝ := fun k ↦ ((k : ℝ) - lam) * poissonProb lam k +
    (1 / (2 * lam)) * (((k : ℝ) - lam) ^ 2 * poissonProb lam k)
  have hq_hasSum : HasSum q (1 / 2) := by
    have h := (hasSum_sub_mul_poissonProb lam).add
      ((hasSum_sub_sq_mul_poissonProb lam).mul_left (1 / (2 * lam)))
    rwa [show 0 + 1 / (2 * lam) * lam = 1 / 2 by field_simp [hlam_pos.ne']; ring] at h
  have hs_1 := ((summable_nat_add_iff 1).mpr (hasSum_nat_mul_poissonProb lam).summable).mul_left
    (Real.log lam - 1)
  have hs_2 := ((summable_nat_add_iff 1).mpr (hasSum_poissonProb lam).summable).mul_left
    (1 / 2 * Real.log (2 * Real.pi * lam))
  have hs_3 := (summable_nat_add_iff 1).mpr hq_hasSum.summable
  have hs_5 := summable_poissonProb_succ_mul_robbinsRem hlam_pos
  have hterm_id (i : ℕ) :
      Real.exp (-lam) *
          (lam ^ (i + 1) * Real.log ((i + 1).factorial : ℝ) / ((i + 1).factorial : ℝ)) =
        (Real.log lam - 1) * (((i + 1 : ℕ) : ℝ) * poissonProb lam (i + 1)) +
          (1 / 2 * Real.log (2 * Real.pi * lam)) * poissonProb lam (i + 1) + q (i + 1) +
          poissonProb lam (i + 1) * shannonRem lam (i + 1) +
          poissonProb lam (i + 1) * Real.robbinsRem (i + 1) := by
    have hk_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hlog_k : Real.log ((i + 1 : ℕ) : ℝ) =
        Real.log lam + Real.log (((i + 1 : ℕ) : ℝ) / lam) := by
      rw [← Real.log_mul hlam_pos.ne' (div_pos hk_pos hlam_pos).ne', mul_div_cancel₀ _ hlam_pos.ne']
    have hlog_2pik : Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) =
        Real.log (2 * Real.pi * lam) + Real.log (((i + 1 : ℕ) : ℝ) / lam) := by
      rw [← Real.log_mul (by positivity) (div_pos hk_pos hlam_pos).ne',
        show (2 * Real.pi * lam) * (((i + 1 : ℕ) : ℝ) / lam) =
          2 * Real.pi * (lam * (((i + 1 : ℕ) : ℝ) / lam)) by ring, mul_div_cancel₀ _ hlam_pos.ne']
    have hfac : Real.log ((i + 1).factorial : ℝ) =
        ((i + 1 : ℕ) : ℝ) * Real.log ((i + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) +
          Real.log (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) / 2 + Real.robbinsRem (i + 1) := by
      linarith [Real.robbinsRem_def (i + 1)]
    rw [show Real.exp (-lam) * (lam ^ (i + 1) * Real.log ((i + 1).factorial : ℝ) /
        ((i + 1).factorial : ℝ)) = poissonProb lam (i + 1) * Real.log ((i + 1).factorial : ℝ) by
      rw [poissonProb_def]; ring, hfac, hlog_k, hlog_2pik, shannonRem]; dsimp [q]; ring
  have hs_4 : Summable (fun i : ℕ ↦ poissonProb lam (i + 1) * shannonRem lam (i + 1)) :=
    (((hs_fac.mul_left (Real.exp (-lam))).sub ((hs_1.add hs_2).add hs_3)).sub hs_5).congr
      fun i ↦ by linarith [hterm_id i]
  rw [tsum_congr hterm_id, (((hs_1.add hs_2).add hs_3).add hs_4).tsum_add hs_5,
    ((hs_1.add hs_2).add hs_3).tsum_add hs_4, (hs_1.add hs_2).tsum_add hs_3, hs_1.tsum_add hs_2,
    tsum_mul_left, tsum_mul_left]
  have htsum_nat : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * poissonProb lam (i + 1)) = lam := by
    have h := (hasSum_nat_mul_poissonProb lam).summable.tsum_eq_zero_add
    rw [tsum_nat_mul_poissonProb, Nat.cast_zero, zero_mul, zero_add] at h; exact h.symm
  have htsum_prob : (∑' i : ℕ, poissonProb lam (i + 1)) = 1 - Real.exp (-lam) := by
    have h := (hasSum_poissonProb lam).summable.tsum_eq_zero_add
    rw [tsum_poissonProb, poissonProb_zero] at h; linarith
  have htsum_q : (∑' i : ℕ, q (i + 1)) = 1 / 2 + (lam / 2) * Real.exp (-lam) := by
    have h := hq_hasSum.summable.tsum_eq_zero_add
    have hq0 : q 0 = -(lam / 2) * Real.exp (-lam) := by
      dsimp [q]; rw [poissonProb_zero, Nat.cast_zero]; field_simp [hlam_pos.ne']; ring
    rw [hq_hasSum.tsum_eq, hq0] at h; linarith
  rw [htsum_nat, htsum_prob, htsum_q]; ring

/-- Asymptotic equivalence `poissonShannonEntropy lam ~ 1 / 2 * log (2 * π * lam) + 1 / 2` as
`lam → ∞`. -/
theorem isEquivalent_poissonShannonEntropy_atTop :
    Asymptotics.IsEquivalent atTop poissonShannonEntropy
      (fun lam ↦ 1 / 2 * Real.log (2 * Real.pi * lam) + 1 / 2) :=
  isEquivalent_of_sub_tendsto_zero tendsto_poissonShannonEntropy_sub_asymptotic
    (tendsto_half_log_two_pi_add_atTop (1 / 2))

private lemma tendsto_log_poissonPsi_sub {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ ↦ Real.log (poissonPsi α lam) -
        (-1 / 2 * Real.log α + ((1 - α) / 2) * Real.log (2 * Real.pi * lam)))
      atTop (nhds 0) := by
  have hlog_ratio : Tendsto (fun lam : ℝ ↦ Real.log
      (poissonPsi α lam / ((1 / Real.sqrt α) * (2 * Real.pi * lam) ^ ((1 - α) / 2))))
      atTop (nhds (Real.log 1)) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_poissonPsi_div_asymptotic hα)).congr
      fun _ ↦ rfl
  rw [Real.log_one] at hlog_ratio
  refine hlog_ratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have h2pi_pos : 0 < 2 * Real.pi * lam := by positivity
  rw [Real.log_div (poissonPsi_pos hα hlam).ne' (mul_ne_zero
      (one_div_ne_zero (Real.sqrt_pos.mpr hα).ne') (Real.rpow_pos_of_pos h2pi_pos _).ne'),
    Real.log_mul (one_div_ne_zero (Real.sqrt_pos.mpr hα).ne')
      (Real.rpow_pos_of_pos h2pi_pos _).ne',
    one_div, Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow hα, Real.log_rpow h2pi_pos]; ring

/-- For every `α > 0` with `α ≠ 1`,
`poissonRenyiEntropy α lam - (1 / 2 * log (2 * π * lam) + log α / (2 * (α - 1))) → 0` as
`lam → ∞`. -/
theorem tendsto_poissonRenyiEntropy_sub_asymptotic {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    Tendsto (fun lam ↦ poissonRenyiEntropy α lam -
        (1 / 2 * Real.log (2 * Real.pi * lam) + Real.log α / (2 * (α - 1)))) atTop (nhds 0) := by
  have h := (tendsto_log_poissonPsi_sub hα).const_mul (1 - α)⁻¹
  rw [mul_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam _ ↦ ?_)
  dsimp only
  rw [poissonRenyiEntropy_eq_log_poissonPsi]
  field_simp [sub_ne_zero.mpr hα1.symm, sub_ne_zero.mpr hα1]; ring

/-- For every `α > 0` with `α ≠ 1`,
`poissonRenyiEntropy α lam ~ 1 / 2 * log (2 * π * lam) + log α / (2 * (α - 1))` as `lam → ∞`. -/
theorem isEquivalent_poissonRenyiEntropy_atTop {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    Asymptotics.IsEquivalent atTop (poissonRenyiEntropy α)
      (fun lam ↦ 1 / 2 * Real.log (2 * Real.pi * lam) + Real.log α / (2 * (α - 1))) :=
  isEquivalent_of_sub_tendsto_zero (tendsto_poissonRenyiEntropy_sub_asymptotic hα hα1)
    (tendsto_half_log_two_pi_add_atTop _)

/-- For all `α, β > 0` with `α ≠ β`,
`poissonGenRenyiTwo α β lam - (1 / 2 * log (2 * π * lam) + (log β - log α) / (2 * (β - α))) → 0`
as `lam → ∞`. -/
theorem tendsto_poissonGenRenyiTwo_sub_asymptotic {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hne : α ≠ β) :
    Tendsto (fun lam ↦ poissonGenRenyiTwo α β lam -
        (1 / 2 * Real.log (2 * Real.pi * lam) + (Real.log β - Real.log α) / (2 * (β - α))))
      atTop (nhds 0) := by
  have h := ((tendsto_log_poissonPsi_sub hα).sub (tendsto_log_poissonPsi_sub hβ)).const_mul
    (β - α)⁻¹
  rw [sub_zero, mul_zero] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only
  rw [poissonGenRenyiTwo_eq_log_poissonPsi,
    Real.log_div (poissonPsi_pos hα hlam).ne' (poissonPsi_pos hβ hlam).ne']
  field_simp [sub_ne_zero.mpr hne.symm]; ring

/-- For all `α, β > 0` with `α ≠ β`,
`poissonGenRenyiTwo α β lam ~ 1 / 2 * log (2 * π * lam) + (log β - log α) / (2 * (β - α))` as
`lam → ∞`. -/
theorem isEquivalent_poissonGenRenyiTwo_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hne : α ≠ β) :
    Asymptotics.IsEquivalent atTop (poissonGenRenyiTwo α β)
      (fun lam ↦ 1 / 2 * Real.log (2 * Real.pi * lam) +
        (Real.log β - Real.log α) / (2 * (β - α))) :=
  isEquivalent_of_sub_tendsto_zero (tendsto_poissonGenRenyiTwo_sub_asymptotic hα hβ hne)
    (tendsto_half_log_two_pi_add_atTop _)

/-! ### 3. Tsallis and Sharma--Mittal entropies: floor bounds, limits, and asymptotics -/

private lemma floor_power_le_mode_power_bound {γ lam : ℝ} (hγ1 : γ ≠ 1) (hlam : 1 ≤ lam) :
    (1 - γ)⁻¹ * ((2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - γ) / 2) - 1) ≤
      (1 - γ)⁻¹ * (poissonMode lam ^ (γ - 1) - 1) := by
  have hlam_pos : 0 < lam := by linarith
  have hn1 : 1 ≤ Nat.floor lam := Nat.le_floor (by exact_mod_cast hlam)
  have h2pin_pos : 0 < 2 * Real.pi * (Nat.floor lam : ℝ) := by positivity
  have hmode_pos := poissonMode_pos hlam_pos
  have hmode_le : poissonMode lam ≤ (2 * Real.pi * (Nat.floor lam : ℝ)) ^ (-1 / 2 : ℝ) :=
    (poissonMode_lt_inv_sqrt_floor hlam).le.trans_eq
      (by rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg h2pin_pos.le, neg_div])
  have hrpow_id : ((2 * Real.pi * (Nat.floor lam : ℝ)) ^ (-1 / 2 : ℝ)) ^ (γ - 1) =
      (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - γ) / 2) := by
    rw [← Real.rpow_mul h2pin_pos.le]; congr 1; ring
  rcases lt_or_gt_of_ne hγ1 with hlt | hgt
  · have hpow : (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - γ) / 2) ≤ poissonMode lam ^ (γ - 1) :=
      hrpow_id ▸ Real.rpow_le_rpow_of_nonpos hmode_pos hmode_le (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))
  · have hpow : poissonMode lam ^ (γ - 1) ≤ (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - γ) / 2) :=
      hrpow_id ▸ Real.rpow_le_rpow hmode_pos.le hmode_le (by linarith)
    exact mul_le_mul_of_nonpos_left (by linarith) (inv_nonpos.mpr (by linarith))

private lemma tendsto_floor_rpow_sub_atTop {γ : ℝ} (hγ : γ < 1) :
    Tendsto (fun lam : ℝ ↦ (1 - γ)⁻¹ * ((2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - γ) / 2) - 1))
      atTop atTop :=
  Tendsto.const_mul_atTop (inv_pos.mpr (by linarith))
    ((tendsto_rpow_atTop (by linarith : 0 < (1 - γ) / 2)).comp
      (Tendsto.const_mul_atTop (by positivity) tendsto_floor_atTop) |>.atTop_add tendsto_const_nhds)

private lemma tendsto_one_sub_floor_rpow_nhds {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun lam : ℝ ↦ (γ - 1)⁻¹ * (1 - (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - γ) / 2)))
      atTop (nhds (1 / (γ - 1))) := by
  have hrpow : Tendsto (fun lam : ℝ ↦ (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - γ) / 2))
      atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < (γ - 1) / 2)).comp
      (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi) tendsto_floor_atTop)).congr
      fun _ ↦ by dsimp only [Function.comp_apply]; rw [show -((γ - 1) / 2) = (1 - γ) / 2 by ring]
  simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hrpow).const_mul (γ - 1)⁻¹

private lemma poissonSharmaMittalEntropy_diag {β : ℝ} (hβ1 : β ≠ 1) (lam : ℝ) :
    poissonSharmaMittalEntropy β β lam = poissonTsallisEntropy β lam := by
  rw [poissonSharmaMittalEntropy_eq_poissonPsi, poissonTsallisEntropy_eq_poissonPsi,
    div_self (sub_ne_zero.mpr hβ1.symm), Real.rpow_one]

/-- Floor lower bound `(1 - α)⁻¹ * ((2 * π * ⌊lam⌋₊) ^ ((1 - α) / 2) - 1) ≤ H_T(α, lam)` for
`0 < α < 1` and `1 ≤ lam`. -/
theorem poissonTsallisEntropy_ge_floor_of_lt_one {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 1 ≤ lam) :
    (1 - α)⁻¹ * ((2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - α) / 2) - 1) ≤
      poissonTsallisEntropy α lam :=
  (floor_power_le_mode_power_bound hα1.ne hlam).trans
    (poissonTsallisEntropy_ge_poissonMode_bound hα0 hα1.ne (by linarith))

/-- Two-sided floor bounds `(α - 1)⁻¹ * (1 - (2 * π * ⌊lam⌋₊) ^ ((1 - α) / 2)) ≤ H_T(α, lam)` and
`H_T(α, lam) < (α - 1)⁻¹` for `1 < α` and `1 ≤ lam`. -/
theorem poissonTsallisEntropy_bounds_floor_of_one_lt {α lam : ℝ} (hα : 1 < α) (hlam : 1 ≤ lam) :
    (α - 1)⁻¹ * (1 - (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - α) / 2)) ≤
        poissonTsallisEntropy α lam ∧
      poissonTsallisEntropy α lam < (α - 1)⁻¹ := by
  have hlam_pos : 0 < lam := by linarith
  refine ⟨?_, poissonTsallisEntropy_lt_inv_sub_one hα hlam_pos⟩
  have h1 := (floor_power_le_mode_power_bound hα.ne' hlam).trans
    (poissonTsallisEntropy_ge_poissonMode_bound (by linarith) hα.ne' hlam_pos)
  rwa [show (α - 1)⁻¹ * (1 - (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - α) / 2)) =
    (1 - α)⁻¹ * ((2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - α) / 2) - 1) by
      field_simp [(by linarith : α - 1 ≠ 0), (by linarith : 1 - α ≠ 0)]; ring]

/-- For `0 < α < 1`, the Tsallis entropy `poissonTsallisEntropy α lam` diverges to `+∞` as
`lam → ∞`. -/
theorem tendsto_poissonTsallisEntropy_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (poissonTsallisEntropy α) atTop atTop :=
  tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ ↦ poissonTsallisEntropy_ge_floor_of_lt_one hα0 hα1)
    (tendsto_floor_rpow_sub_atTop hα1)

/-- For `0 < α < 1`,
`poissonTsallisEntropy α lam ~ 1 / (√α * (1 - α)) * (2 * π * lam) ^ ((1 - α) / 2)` as
`lam → ∞`. -/
theorem isEquivalent_poissonTsallisEntropy_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Asymptotics.IsEquivalent atTop (poissonTsallisEntropy α)
      (fun lam ↦ 1 / (Real.sqrt α * (1 - α)) * (2 * Real.pi * lam) ^ ((1 - α) / 2)) := by
  set v : ℝ → ℝ := fun lam ↦ 1 / (Real.sqrt α * (1 - α)) * (2 * Real.pi * lam) ^ ((1 - α) / 2)
  have hv_top : Tendsto v atTop atTop :=
    Tendsto.const_mul_atTop (div_pos zero_lt_one (mul_pos (Real.sqrt_pos.mpr hα0) (by linarith)))
      ((tendsto_rpow_atTop (by linarith : 0 < (1 - α) / 2)).comp
        (Tendsto.const_mul_atTop (by positivity) tendsto_id))
  refine (Asymptotics.isEquivalent_iff_tendsto_one
    ((hv_top.eventually_gt_atTop 0).mono fun _ h ↦ h.ne')).mpr ?_
  have hlim := (tendsto_poissonPsi_div_asymptotic hα0).sub
    (tendsto_const_nhds.div_atTop hv_top (a := (1 - α)⁻¹))
  rw [sub_zero] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam _ ↦ ?_)
  simp only [Pi.div_apply, poissonTsallisEntropy_eq_poissonPsi, v]
  field_simp [(Real.sqrt_pos.mpr hα0).ne', (by linarith : 1 - α ≠ 0),
    (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi * lam) _).ne']

/-- For `1 < α`, the Tsallis entropy `poissonTsallisEntropy α lam` converges to `1 / (α - 1)` as
`lam → ∞`. -/
theorem tendsto_poissonTsallisEntropy_of_one_lt {α : ℝ} (hα : 1 < α) :
    Tendsto (poissonTsallisEntropy α) atTop (nhds (1 / (α - 1))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_floor_rpow_nhds hα)
    (by simp [one_div])
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ h ↦
      (poissonTsallisEntropy_bounds_floor_of_one_lt hα h).1)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ h ↦
      (poissonTsallisEntropy_bounds_floor_of_one_lt hα h).2.le)

/-- For `α > 0` with `α ≠ 1`, `poissonTsallisEntropy α` diverges to `+∞` as `lam → ∞` if and only
if `α < 1`. -/
theorem tendsto_poissonTsallisEntropy_atTop_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    Tendsto (poissonTsallisEntropy α) atTop atTop ↔ α < 1 := by
  refine ⟨fun htop ↦ ?_, tendsto_poissonTsallisEntropy_atTop hα0⟩
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact hlt
  · exact absurd htop (not_tendsto_atTop_of_tendsto_nhds
      (tendsto_poissonTsallisEntropy_of_one_lt hgt))

/-- Floor lower bound `(1 - β)⁻¹ * ((2 * π * ⌊lam⌋₊) ^ ((1 - β) / 2) - 1) ≤ H_SM(α, β, lam)` for
`α > 0`, `α ≠ 1`, `0 < β < 1`, and `1 ≤ lam`. -/
theorem poissonSharmaMittalEntropy_ge_floor_of_lt_one {α β lam : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 ≤ lam) :
    (1 - β)⁻¹ * ((2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - β) / 2) - 1) ≤
      poissonSharmaMittalEntropy α β lam := by
  by_cases hαβ : α = β
  · rw [hαβ, poissonSharmaMittalEntropy_diag hβ1.ne]
    exact poissonTsallisEntropy_ge_floor_of_lt_one hβ0 hβ1 hlam
  · exact (floor_power_le_mode_power_bound hβ1.ne hlam).trans
      (poissonSharmaMittalEntropy_ge_poissonMode_bound hα0 hα1 hβ1.ne (by linarith))

/-- Two-sided floor bounds `(β - 1)⁻¹ * (1 - (2 * π * ⌊lam⌋₊) ^ ((1 - β) / 2)) ≤ H_SM(α, β, lam)`
and `H_SM(α, β, lam) < (β - 1)⁻¹` for `α > 0`, `α ≠ 1`, `1 < β`, and `1 ≤ lam`. -/
theorem poissonSharmaMittalEntropy_bounds_floor_of_one_lt {α β lam : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) (hβ : 1 < β) (hlam : 1 ≤ lam) :
    (β - 1)⁻¹ * (1 - (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - β) / 2)) ≤
        poissonSharmaMittalEntropy α β lam ∧
      poissonSharmaMittalEntropy α β lam < (β - 1)⁻¹ := by
  have hlam_pos : 0 < lam := by linarith
  refine ⟨?_, poissonSharmaMittalEntropy_lt_inv_sub_one hα0 hβ hlam_pos⟩
  have h1 := (floor_power_le_mode_power_bound hβ.ne' hlam).trans
    (poissonSharmaMittalEntropy_ge_poissonMode_bound hα0 hα1 hβ.ne' hlam_pos)
  rwa [show (β - 1)⁻¹ * (1 - (2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - β) / 2)) =
    (1 - β)⁻¹ * ((2 * Real.pi * (Nat.floor lam : ℝ)) ^ ((1 - β) / 2) - 1) by
      field_simp [(by linarith : β - 1 ≠ 0), (by linarith : 1 - β ≠ 0)]; ring]

/-- For `α > 0`, `α ≠ 1`, and `0 < β < 1`, the Sharma--Mittal entropy
`poissonSharmaMittalEntropy α β lam` diverges to `+∞` as `lam → ∞`. -/
theorem tendsto_poissonSharmaMittalEntropy_atTop {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (poissonSharmaMittalEntropy α β) atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun _ ↦
    poissonSharmaMittalEntropy_ge_floor_of_lt_one hα0 hα1 hβ0 hβ1)
    (tendsto_floor_rpow_sub_atTop hβ1)

/-- For `α > 0`, `α ≠ 1`, and `0 < β < 1`,
`poissonSharmaMittalEntropy α β lam ~ 1 / ((1 - β) * α ^ ((1 - β) / (2 * (1 - α)))) *
(2 * π * lam) ^ ((1 - β) / 2)` as `lam → ∞`. -/
theorem isEquivalent_poissonSharmaMittalEntropy_atTop {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Asymptotics.IsEquivalent atTop (poissonSharmaMittalEntropy α β)
      (fun lam ↦ 1 / ((1 - β) * α ^ ((1 - β) / (2 * (1 - α)))) *
        (2 * Real.pi * lam) ^ ((1 - β) / 2)) := by
  by_cases hαβ : α = β
  · rw [hαβ]
    have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
    have hpow : β ^ ((1 - β) / (2 * (1 - β))) = Real.sqrt β := by
      rw [show (1 - β) / (2 * (1 - β)) = (1 / 2 : ℝ) by field_simp [h1b], ← Real.sqrt_eq_rpow]
    exact (isEquivalent_poissonTsallisEntropy_atTop hβ0 hβ1).congr_left
        (Eventually.of_forall fun lam ↦ (poissonSharmaMittalEntropy_diag hβ1.ne lam).symm)
      |>.congr_right (Eventually.of_forall fun _ ↦ by rw [hpow, mul_comm (1 - β)])
  · set p := (1 - β) / (1 - α)
    set w : ℝ → ℝ := fun lam ↦
      1 / ((1 - β) * α ^ ((1 - β) / (2 * (1 - α)))) * (2 * Real.pi * lam) ^ ((1 - β) / 2)
    have hw_top : Tendsto w atTop atTop :=
      Tendsto.const_mul_atTop
        (div_pos zero_lt_one (mul_pos (by linarith) (Real.rpow_pos_of_pos hα0 _)))
        ((tendsto_rpow_atTop (by linarith : 0 < (1 - β) / 2)).comp
          (Tendsto.const_mul_atTop (by positivity) tendsto_id))
    refine (Asymptotics.isEquivalent_iff_tendsto_one
      ((hw_top.eventually_gt_atTop 0).mono fun _ h ↦ h.ne')).mpr ?_
    let r : ℝ → ℝ := fun lam ↦
      poissonPsi α lam / ((1 / Real.sqrt α) * (2 * Real.pi * lam) ^ ((1 - α) / 2))
    have hr_pow : Tendsto (fun lam ↦ r lam ^ p) atTop (nhds 1) := by
      have hc : Tendsto (fun x : ℝ ↦ x ^ p) (nhds 1) (nhds ((1 : ℝ) ^ p)) :=
        (continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at hc; exact hc.comp (tendsto_poissonPsi_div_asymptotic hα0)
    have hlim := hr_pow.sub (tendsto_const_nhds.div_atTop hw_top (a := (1 - β)⁻¹))
    rw [sub_zero] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
    simp only [Pi.div_apply, poissonSharmaMittalEntropy_eq_poissonPsi]
    have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    have h2pi_pos : 0 < 2 * Real.pi * lam := by positivity
    have hden_pos : 0 < (1 / Real.sqrt α) * (2 * Real.pi * lam) ^ ((1 - α) / 2) := by positivity
    have hpsi_eq : poissonPsi α lam =
        r lam * ((1 / Real.sqrt α) * (2 * Real.pi * lam) ^ ((1 - α) / 2)) := by
      dsimp [r]; rw [div_mul_cancel₀ _ hden_pos.ne']
    have hr_pos : 0 < r lam := div_pos (poissonPsi_pos hα0 hlam) hden_pos
    have hpsi_p : poissonPsi α lam ^ p =
        r lam ^ p * ((α ^ ((1 - β) / (2 * (1 - α))))⁻¹ * (2 * Real.pi * lam) ^ ((1 - β) / 2)) := by
      have hα_pow : (1 / Real.sqrt α) ^ p = (α ^ ((1 - β) / (2 * (1 - α))))⁻¹ := by
        rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hα0.le, ← Real.rpow_mul hα0.le,
          ← Real.rpow_neg hα0.le]; congr 1; dsimp [p]; field_simp [h1a]
      have hlam_pow : ((2 * Real.pi * lam) ^ ((1 - α) / 2)) ^ p =
          (2 * Real.pi * lam) ^ ((1 - β) / 2) := by
        rw [← Real.rpow_mul h2pi_pos.le]; congr 1; dsimp [p]; field_simp [h1a]
      rw [hpsi_eq, Real.mul_rpow hr_pos.le hden_pos.le,
        Real.mul_rpow (by positivity) (by positivity), hα_pow, hlam_pow]
    change r lam ^ p - (1 - β)⁻¹ / w lam = (1 - β)⁻¹ * (poissonPsi α lam ^ p - 1) / w lam
    rw [hpsi_p]; dsimp [w]
    field_simp [(by linarith : 1 - β ≠ 0), (Real.rpow_pos_of_pos hα0 _).ne',
      (Real.rpow_pos_of_pos h2pi_pos _).ne']

/-- For `α > 0`, `α ≠ 1`, and `1 < β`, the Sharma--Mittal entropy
`poissonSharmaMittalEntropy α β lam` converges to `1 / (β - 1)` as `lam → ∞`. -/
theorem tendsto_poissonSharmaMittalEntropy_of_one_lt {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hβ : 1 < β) :
    Tendsto (poissonSharmaMittalEntropy α β) atTop (nhds (1 / (β - 1))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_floor_rpow_nhds hβ)
    (by simp [one_div])
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ h ↦
      (poissonSharmaMittalEntropy_bounds_floor_of_one_lt hα0 hα1 hβ h).1)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ h ↦
      (poissonSharmaMittalEntropy_bounds_floor_of_one_lt hα0 hα1 hβ h).2.le)

/-- For `α, β > 0` with `α ≠ 1` and `β ≠ 1`, `poissonSharmaMittalEntropy α β` diverges to `+∞` as
`lam → ∞` if and only if `β < 1`. -/
theorem tendsto_poissonSharmaMittalEntropy_atTop_iff {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    Tendsto (poissonSharmaMittalEntropy α β) atTop atTop ↔ β < 1 := by
  refine ⟨fun htop ↦ ?_, tendsto_poissonSharmaMittalEntropy_atTop hα0 hα1 hβ0⟩
  rcases lt_or_gt_of_ne hβ1 with hlt | hgt
  · exact hlt
  · exact absurd htop (not_tendsto_atTop_of_tendsto_nhds
      (tendsto_poissonSharmaMittalEntropy_of_one_lt hα0 hα1 hgt))

end Papers.arxiv_2411_16913

end
