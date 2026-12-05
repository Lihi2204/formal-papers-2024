module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinghao Ma, Jiaxi Su, Dong-Ling Deng,
   "Classical Verification of Quantum Learning Advantages with Noises", arXiv:2411.09210,
   https://arxiv.org/abs/2411.09210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09210.ErrorRectAlgo

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good Sample/Noise Events for Theorem 1 Error-Rectification

This module defines the deterministic sample/noise regularity events (`GoodS`, `GoodG2`, `GoodG3`)
and proves that each fails with probability at most `δ / 6` under independent signal/noise draws
for `k = errorRectSampleCount n θ δ` and `η ≤ θ / 10`.

## Main definitions

* `Papers.arxiv_2411_09210.hitIndices`, `Papers.arxiv_2411_09210.smallWeightUniv`.
* `Papers.arxiv_2411_09210.GoodS`, `Papers.arxiv_2411_09210.GoodG2`,
  `Papers.arxiv_2411_09210.GoodG3`.

## Main results

* `Papers.arxiv_2411_09210.prob_not_GoodS_le`: `Pr_S[¬ GoodS] ≤ δ / 6`.
* `Papers.arxiv_2411_09210.prob_not_GoodG2_le`: `Pr_E[¬ GoodG2 | GoodS] ≤ δ / 6`.
* `Papers.arxiv_2411_09210.prob_not_GoodG3_le`: `Pr_E[¬ GoodG3 | GoodS] ≤ δ / 6`.
-/

public section

namespace Papers.arxiv_2411_09210

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Good sample/noise events and elementary arithmetic bounds -/

/-- Indices `j : Fin k` whose clean sample prefix matches `s : BitString (m + 1)`. -/
def hitIndices {n k m : ℕ} (hm : m + 1 ≤ n) (S : Fin k → BitString n)
    (s : BitString (m + 1)) : Finset (Fin k) :=
  Finset.univ.filter fun j => prefixBits hm (S j) = s

theorem mem_hitIndices_iff {n k m : ℕ} (hm : m + 1 ≤ n) (S : Fin k → BitString n)
    (s : BitString (m + 1)) (j : Fin k) :
    j ∈ hitIndices hm S s ↔ prefixBits hm (S j) = s := by
  simp [hitIndices]

/-- Nonzero bitstrings of length `m + 1` with Hamming weight at most `19`. -/
def smallWeightUniv (m : ℕ) : Finset (BitString (m + 1)) :=
  Finset.univ.filter fun u => 1 ≤ hammingWeight u ∧ hammingWeight u ≤ 19

theorem mem_smallWeightUniv_iff {m : ℕ} (u : BitString (m + 1)) :
    u ∈ smallWeightUniv m ↔ 1 ≤ hammingWeight u ∧ hammingWeight u ≤ 19 := by
  simp [smallWeightUniv]

/-- Signal-count regularity event (G1): every heavy prefix `s ∈ H_{m+1}` appears at least
`(39 / 40) θ k` times among the `k` clean samples `S`. -/
def GoodS (n : ℕ) (p₀ : PMF (BitString n)) (θ : ℝ) (k : ℕ)
    (S : Fin k → BitString n) : Prop :=
  ∀ (m : Fin n) (s : BitString (m.1 + 1)),
    s ∈ heavySet (prefixMarginal p₀ m.2) θ →
      (39 / 40 : ℝ) * θ * k ≤ ((hitIndices m.2 S s).card : ℝ)

/-- Small-weight noise-mismatch regularity event (G2) conditioned on `S`. -/
def GoodG2 (n : ℕ) (p₀ : PMF (BitString n)) (θ : ℝ) (k : ℕ)
    (S E : Fin k → BitString n) : Prop :=
  ∀ (m : Fin n) (s : BitString (m.1 + 1)),
    s ∈ heavySet (prefixMarginal p₀ m.2) θ →
      ∀ A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * Nat.floor (2 / θ)),
        (∑ j ∈ hitIndices m.2 S s, min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)) ≤
          (17 / 40 : ℝ) * ((hitIndices m.2 S s).card : ℝ)

/-- Large-weight noise-mismatch regularity event (G3) conditioned on `S`. -/
def GoodG3 (n : ℕ) (p₀ : PMF (BitString n)) (θ : ℝ) (k : ℕ)
    (S E : Fin k → BitString n) : Prop :=
  ∀ (m : Fin n) (s : BitString (m.1 + 1)),
    s ∈ heavySet (prefixMarginal p₀ m.2) θ →
      ∀ u : BitString (m.1 + 1), 20 ≤ hammingWeight u →
        (∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u) ≤
          (θ / 160 : ℝ) * ((hitIndices m.2 S s).card : ℝ)

theorem GoodS.card_ge {n : ℕ} {p₀ : PMF (BitString n)} {θ : ℝ} {k : ℕ}
    {S : Fin k → BitString n} (h : GoodS n p₀ θ k S)
    (m : Fin n) {s : BitString (m.1 + 1)} (hs : s ∈ heavySet (prefixMarginal p₀ m.2) θ) :
    (39 / 40 : ℝ) * θ * k ≤ ((hitIndices m.2 S s).card : ℝ) :=
  h m s hs

theorem GoodG2.sum_le {n : ℕ} {p₀ : PMF (BitString n)} {θ : ℝ} {k : ℕ}
    {S E : Fin k → BitString n} (h : GoodG2 n p₀ θ k S E)
    (m : Fin n) {s : BitString (m.1 + 1)} (hs : s ∈ heavySet (prefixMarginal p₀ m.2) θ)
    {A : Finset (BitString (m.1 + 1))}
    (hA : A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * Nat.floor (2 / θ))) :
    (∑ j ∈ hitIndices m.2 S s, min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)) ≤
      (17 / 40 : ℝ) * ((hitIndices m.2 S s).card : ℝ) :=
  h m s hs A hA

theorem GoodG3.sum_le {n : ℕ} {p₀ : PMF (BitString n)} {θ : ℝ} {k : ℕ}
    {S E : Fin k → BitString n} (h : GoodG3 n p₀ θ k S E)
    (m : Fin n) {s : BitString (m.1 + 1)} (hs : s ∈ heavySet (prefixMarginal p₀ m.2) θ)
    {u : BitString (m.1 + 1)} (hu : 20 ≤ hammingWeight u) :
    (∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u) ≤
      (θ / 160 : ℝ) * ((hitIndices m.2 S s).card : ℝ) :=
  h m s hs u hu

private theorem exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

private theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have h1 : Real.exp 1 < 4 := by linarith [exp_one_lt_three]
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

private theorem log_three_halves_gt_third : (1 / 3 : ℝ) < Real.log (3 / 2) := by
  have h1 : Real.exp 1 < (3 / 2 : ℝ) ^ 3 := by
    have : (3 / 2 : ℝ) ^ 3 = 27 / 8 := by norm_num
    linarith [exp_one_lt_three]
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rw [Real.log_exp, Real.log_pow] at h2
  push_cast at h2
  linarith

private theorem choose_le_pow_self (m d : ℕ) : m.choose d ≤ m ^ d := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow m d)

theorem log_n_div_delta_gt_half {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2 : ℝ) < Real.log ((n : ℝ) / δ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  exact lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) hnd)

private theorem log_n_le_log_n_div_delta {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / δ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  refine Real.log_le_log hn0 ?_
  rw [le_div_iff₀ hδ0]
  nlinarith

theorem n_mul_inv_theta_mul_exp_le {n : ℕ} (hn : 2 ≤ n) {θ δ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {A : ℝ}
    (hA : 10 * Real.log ((n : ℝ) / δ) / θ ≤ A) :
    (n : ℝ) * (1 / θ) * Real.exp (-A) ≤ δ / 6 := by
  set L := Real.log ((n : ℝ) / δ)
  have hL : (1 / 2 : ℝ) < L := log_n_div_delta_gt_half hn hδ0 hδ1
  have hinv_ge : (1 : ℝ) ≤ 1 / θ := (one_le_div hθ0).mpr hθ1
  have h6 : (6 : ℝ) ≤ Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have hinv_exp : 1 / θ ≤ Real.exp (1 / θ) := by linarith [Real.add_one_le_exp (1 / θ)]
  have hnd_eq : (n : ℝ) / δ = Real.exp L := (Real.exp_log (by positivity)).symm
  have hbound : 2 + L + 1 / θ ≤ A := by
    have h1 : 10 * L / θ = 2 * (L / θ) + 8 * (L / θ) := by ring
    have h2 : L ≤ L / θ := by
      rw [le_div_iff₀ hθ0]
      nlinarith
    have h3 : 4 * (1 / θ) ≤ 8 * (L / θ) := by
      have : 8 * (L / θ) = (8 * L) * (1 / θ) := by ring
      nlinarith
    have h4 : 2 + 1 / θ ≤ 4 * (1 / θ) := by linarith
    linarith
  have hprod : 6 * ((n : ℝ) / δ) * (1 / θ) ≤ Real.exp A := by
    calc
      6 * ((n : ℝ) / δ) * (1 / θ)
          ≤ Real.exp 2 * Real.exp L * Real.exp (1 / θ) := by
            rw [hnd_eq]
            gcongr
      _ = Real.exp (2 + L + 1 / θ) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp A := Real.exp_le_exp.mpr hbound
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos A)]
  have hmul : 6 * ((n : ℝ) * (1 / θ)) ≤ δ * Real.exp A := by
    have := mul_le_mul_of_nonneg_left hprod hδ0.le
    have heq : δ * (6 * ((n : ℝ) / δ) * (1 / θ)) = 6 * ((n : ℝ) * (1 / θ)) := by field_simp
    linarith
  linarith

private theorem card_smallWeightUniv_le {n : ℕ} (hn : 2 ≤ n) (m : Fin n) :
    ((smallWeightUniv m.1).card : ℝ) + 1 ≤ (n : ℝ) ^ 24 := by
  have hm_le : m.1 + 1 ≤ n := m.2
  have hsub : smallWeightUniv m.1 ⊆
      (Finset.Icc 1 19).biUnion fun d =>
        Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d := by
    intro u hu
    rw [smallWeightUniv, Finset.mem_filter] at hu
    exact Finset.mem_biUnion.mpr ⟨hammingWeight u, Finset.mem_Icc.mpr hu.2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_nat : (smallWeightUniv m.1).card ≤ 19 * n ^ 19 := by
    calc
      (smallWeightUniv m.1).card
          ≤ ((Finset.Icc 1 19).biUnion fun d =>
              Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.Icc 1 19,
            (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d).card :=
            Finset.card_biUnion_le
      _ = ∑ d ∈ Finset.Icc 1 19, (m.1 + 1).choose d := by
            refine Finset.sum_congr rfl fun d _ => card_filter_hammingWeight_eq (m.1 + 1) d
      _ ≤ ∑ _d ∈ Finset.Icc 1 19, n ^ 19 := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd19 : d ≤ 19 := (Finset.mem_Icc.mp hd).2
            calc
              (m.1 + 1).choose d ≤ (m.1 + 1) ^ d := choose_le_pow_self (m.1 + 1) d
              _ ≤ n ^ d := Nat.pow_le_pow_left hm_le d
              _ ≤ n ^ 19 := Nat.pow_le_pow_right (by omega) hd19
      _ = 19 * n ^ 19 := by simp
  have hcard_real : ((smallWeightUniv m.1).card : ℝ) ≤ 19 * (n : ℝ) ^ 19 := by
    exact_mod_cast hcard_nat
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn5 : (20 : ℝ) ≤ (n : ℝ) ^ 5 := by
    have : (2 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hn2 5
    norm_num at this
    linarith
  have hn19 : (1 : ℝ) ≤ (n : ℝ) ^ 19 := one_le_pow₀ (by linarith)
  calc
    ((smallWeightUniv m.1).card : ℝ) + 1 ≤ 19 * (n : ℝ) ^ 19 + (n : ℝ) ^ 19 := by linarith
    _ = 20 * (n : ℝ) ^ 19 := by ring
    _ ≤ (n : ℝ) ^ 5 * (n : ℝ) ^ 19 := by gcongr
    _ = (n : ℝ) ^ 24 := by ring

/-! ### Part 1: High probability of `GoodS` (G1) -/

theorem prob_not_GoodS_le {n : ℕ} (hn : 2 ≤ n) (p₀ : PMF (BitString n))
    {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((Probability.PMF.iid p₀ (errorRectSampleCount n θ δ)).toOuterMeasure
      {S | ¬GoodS n p₀ θ (errorRectSampleCount n θ δ) S}).toReal ≤ δ / 6 := by
  classical
  let k := errorRectSampleCount n θ δ
  have hk_ge : 200000 * Real.log ((n : ℝ) / δ) / θ ^ 2 ≤ (k : ℝ) :=
    errorRectSampleCount_ge hn θ δ
  have hcov : {S : Fin k → BitString n | ¬GoodS n p₀ θ k S} ⊆
      ⋃ m ∈ (Finset.univ : Finset (Fin n)),
        ⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
          {S | ((hitIndices m.2 S s).card : ℝ) ≤ (39 / 40 : ℝ) * θ * k} := by
    intro S hS
    simp only [Set.mem_ofPred_eq, GoodS, not_forall, not_le] at hS
    rcases hS with ⟨m, s, hs, hlt⟩
    exact Set.mem_biUnion (Finset.mem_univ m) (Set.mem_biUnion hs (le_of_lt hlt))
  have hsingle : ∀ (m : Fin n) (s : BitString (m.1 + 1)),
      s ∈ heavySet (prefixMarginal p₀ m.2) θ →
      ((Probability.PMF.iid p₀ k).toOuterMeasure
        {S | ((hitIndices m.2 S s).card : ℝ) ≤ (39 / 40 : ℝ) * θ * k}).toReal ≤
      Real.exp (-((k : ℝ) * θ) / 3200) := by
    intro m s hs
    have hq_ge : θ ≤ (prefixMarginal p₀ m.2 s).toReal := (mem_heavySet_iff _ _ _).mp hs
    let bPMF : PMF Bool := (prefixMarginal p₀ m.2).map fun x => decide (x = s)
    have hbtrue : (bPMF true).toReal = (prefixMarginal p₀ m.2 s).toReal := by
      have h1 : bPMF true = prefixMarginal p₀ m.2 s := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s]
        · simp
        · intro x _ hx
          have hne : (true : Bool) ≠ decide (x = s) := by simp [hx]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [h1]
    have hmap : (Probability.PMF.iid p₀ k).map (fun S j => decide (prefixBits m.2 (S j) = s)) =
        Probability.PMF.pi fun _ : Fin k => bPMF := by
      rw [← Probability.PMF.piFin_const]
      have hpf := Probability.PMF.piFin_map (fun _ : Fin k => p₀)
        (fun (_ : Fin k) (x : BitString n) => decide (prefixBits m.2 x = s))
      rw [← hpf, ← Probability.PMF.iid_eq_pi, ← Probability.PMF.piFin_const]
      congr 1
      funext _
      simp only [bPMF, prefixMarginal_eq_map, PMF.map_comp]
      rfl
    have hsub_ev :
        {S : Fin k → BitString n | ((hitIndices m.2 S s).card : ℝ) ≤ (39 / 40 : ℝ) * θ * k} ⊆
        (fun S j => decide (prefixBits m.2 (S j) = s)) ⁻¹'
          {ω : Fin k → Bool | ((Finset.univ.filter fun j : Fin k => ω j = true).card : ℝ) ≤
            (1 - 1 / 40 : ℝ) * k * (bPMF true).toReal} := by
      intro S hS
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hS ⊢
      have hcard_eq :
          (Finset.univ.filter fun j : Fin k => decide (prefixBits m.2 (S j) = s) = true) =
            hitIndices m.2 S s := by
        ext j; simp [hitIndices]
      rw [hcard_eq, hbtrue]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hle : (39 / 40 : ℝ) * θ * k ≤
          (1 - 1 / 40 : ℝ) * k * (prefixMarginal p₀ m.2 s).toReal := by
        nlinarith
      exact hS.trans hle
    have hmono :
        ((Probability.PMF.iid p₀ k).toOuterMeasure
          {S | ((hitIndices m.2 S s).card : ℝ) ≤ (39 / 40 : ℝ) * θ * k}).toReal ≤
        ((Probability.PMF.pi fun _ : Fin k => bPMF).toOuterMeasure
          {ω : Fin k → Bool | ((Finset.univ.filter fun j : Fin k => ω j = true).card : ℝ) ≤
            (1 - 1 / 40 : ℝ) * k * (bPMF true).toReal}).toReal := by
      rw [← hmap, toOuterMeasure_map_apply_toReal]
      exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub_ev)
    refine hmono.trans ((pi_bern_lower_tail bPMF (by norm_num : (0 : ℝ) ≤ 1 / 40)).trans ?_)
    refine Real.exp_le_exp.mpr ?_
    rw [hbtrue]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hmono_cov :
      ((Probability.PMF.iid p₀ k).toOuterMeasure {S | ¬GoodS n p₀ θ k S}).toReal ≤
        ∑ m ∈ (Finset.univ : Finset (Fin n)),
          ∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ,
            Real.exp (-((k : ℝ) * θ) / 3200) := by
    calc
      ((Probability.PMF.iid p₀ k).toOuterMeasure {S | ¬GoodS n p₀ θ k S}).toReal
          ≤ ((Probability.PMF.iid p₀ k).toOuterMeasure
              (⋃ m ∈ (Finset.univ : Finset (Fin n)),
                ⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                  {S | ((hitIndices m.2 S s).card : ℝ) ≤ (39 / 40 : ℝ) * θ * k})).toReal :=
            ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hcov)
      _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
            ((Probability.PMF.iid p₀ k).toOuterMeasure
              (⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                {S | ((hitIndices m.2 S s).card : ℝ) ≤ (39 / 40 : ℝ) * θ * k})).toReal :=
            toOuterMeasure_biUnion_finset_toReal_le _ _ _
      _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
            ∑ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
              ((Probability.PMF.iid p₀ k).toOuterMeasure
                {S | ((hitIndices m.2 S s).card : ℝ) ≤ (39 / 40 : ℝ) * θ * k}).toReal :=
            Finset.sum_le_sum fun m _ => toOuterMeasure_biUnion_finset_toReal_le _ _ _
      _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
            ∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ, Real.exp (-((k : ℝ) * θ) / 3200) :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun s hs => hsingle m s hs
  have hsum_le :
      (∑ m ∈ (Finset.univ : Finset (Fin n)),
        ∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ, Real.exp (-((k : ℝ) * θ) / 3200)) ≤
      (n : ℝ) * (1 / θ) * Real.exp (-(((k : ℝ) * θ) / 3200)) := by
    have hinner : ∀ m : Fin n,
        (∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ, Real.exp (-((k : ℝ) * θ) / 3200)) ≤
          (1 / θ) * Real.exp (-(((k : ℝ) * θ) / 3200)) := by
      intro m
      rw [Finset.sum_const, nsmul_eq_mul,
        show -((k : ℝ) * θ) / 3200 = -(((k : ℝ) * θ) / 3200) by ring]
      exact mul_le_mul_of_nonneg_right (card_heavySet_le _ hθ0) (Real.exp_pos _).le
    calc
      _ ≤ ∑ _m ∈ (Finset.univ : Finset (Fin n)), (1 / θ) * Real.exp (-(((k : ℝ) * θ) / 3200)) :=
          Finset.sum_le_sum fun m _ => hinner m
      _ = (n : ℝ) * (1 / θ) * Real.exp (-(((k : ℝ) * θ) / 3200)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  refine (hmono_cov.trans hsum_le).trans (n_mul_inv_theta_mul_exp_le hn hθ0 hθ1 hδ0 hδ1 ?_)
  have hkt : 200000 * Real.log ((n : ℝ) / δ) / θ ≤ (k : ℝ) * θ := by
    have hmul := mul_le_mul_of_nonneg_right hk_ge hθ0.le
    have heq : 200000 * Real.log ((n : ℝ) / δ) / θ ^ 2 * θ =
        200000 * Real.log ((n : ℝ) / δ) / θ := by field_simp
    linarith
  have hL0 : 0 ≤ Real.log ((n : ℝ) / δ) / θ :=
    div_nonneg (by linarith [log_n_div_delta_gt_half hn hδ0 hδ1]) hθ0.le
  have heq : 200000 * Real.log ((n : ℝ) / δ) / θ / 3200 =
      (200000 / 3200 : ℝ) * (Real.log ((n : ℝ) / δ) / θ) := by ring
  have heq2 : 10 * Real.log ((n : ℝ) / δ) / θ = 10 * (Real.log ((n : ℝ) / δ) / θ) := by ring
  linarith

/-! ### Part 2: Conditional high probability of `GoodG2` (G2) given `GoodS` -/

private theorem map_iid_bitFlipVec_restrict {n k m : ℕ} (hm : m + 1 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (J : Finset (Fin k)) :
    (Probability.PMF.iid (bitFlipVec n η hη0 hη1) k).map
        (fun E (j : J) => prefixBits hm (E j.1)) =
      Probability.PMF.pi (fun _ : J => bitFlipVec (m + 1) η hη0 hη1) := by
  have h1 :
      (fun E : Fin k → BitString n => fun j : J => prefixBits hm (E j.1)) =
      (fun E' : Fin k → BitString (m + 1) => fun j : J => E' j.1) ∘
        (fun E j => prefixBits hm (E j)) := rfl
  rw [h1, ← PMF.map_comp]
  have hpref :
      (Probability.PMF.iid (bitFlipVec n η hη0 hη1) k).map (fun E j => prefixBits hm (E j)) =
        Probability.PMF.pi (fun _ : Fin k => bitFlipVec (m + 1) η hη0 hη1) := by
    rw [← Probability.PMF.piFin_const]
    have hpf := Probability.PMF.piFin_map (fun _ : Fin k => bitFlipVec n η hη0 hη1)
      (fun (_ : Fin k) (e : BitString n) => prefixBits hm e)
    rw [← hpf, ← Probability.PMF.iid_eq_pi, ← Probability.PMF.piFin_const]
    congr 1
    funext _
    exact bitFlipVec_map_prefixBits hm hη0 hη1
  rw [hpref, pi_map_restrict_finset]

theorem prob_not_GoodG2_le {n : ℕ} (hn : 2 ≤ n) (p₀ : PMF (BitString n))
    {θ δ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη : η ≤ θ / 10) (S : Fin (errorRectSampleCount n θ δ) → BitString n)
    (hGoodS : GoodS n p₀ θ (errorRectSampleCount n θ δ) S) :
    have hη1 : η ≤ 1 := by linarith
    ((Probability.PMF.iid (bitFlipVec n η hη0 hη1) (errorRectSampleCount n θ δ)).toOuterMeasure
      {E | ¬GoodG2 n p₀ θ (errorRectSampleCount n θ δ) S E}).toReal ≤ δ / 6 := by
  classical
  intro hη1
  let k := errorRectSampleCount n θ δ
  let cap := Nat.floor (2 / θ)
  let μE := Probability.PMF.iid (bitFlipVec n η hη0 hη1) k
  set L := Real.log ((n : ℝ) / δ)
  have hηhalf : η ≤ 1 / 2 := by linarith
  have hk_ge : 200000 * L / θ ^ 2 ≤ (k : ℝ) := errorRectSampleCount_ge hn θ δ
  have hcap_le : (cap : ℝ) ≤ 2 / θ := Nat.floor_le (by positivity)
  have hcov : {E : Fin k → BitString n | ¬GoodG2 n p₀ θ k S E} ⊆
      ⋃ m ∈ (Finset.univ : Finset (Fin n)),
        ⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
          ⋃ A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap),
            {E | (17 / 40 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
              ∑ j ∈ hitIndices m.2 S s,
                min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)} := by
    intro E hE
    simp only [Set.mem_ofPred_eq, GoodG2, not_forall, not_le] at hE
    rcases hE with ⟨m, s, hs, A, hA, hlt⟩
    exact Set.mem_biUnion (Finset.mem_univ m)
      (Set.mem_biUnion hs (Set.mem_biUnion hA (le_of_lt hlt)))
  have hN0_exp : ∀ (m : Fin n) (s : BitString (m.1 + 1)),
      s ∈ heavySet (prefixMarginal p₀ m.2) θ →
      ∀ A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap),
        (μE.toOuterMeasure
          {E | (17 / 40 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
            ∑ j ∈ hitIndices m.2 S s,
              min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)}).toReal ≤
        Real.exp (-(((39 / 40 : ℝ) * θ * k) / 800)) := by
    intro m s hs A hA
    set J := hitIndices m.2 S s
    have hN_ge : (39 / 40 : ℝ) * θ * k ≤ (J.card : ℝ) := hGoodS m s hs
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    rcases hA with ⟨hAsub, hAcard⟩
    let score : J → BitString (m.1 + 1) → ℝ :=
      fun _ e => min 1 (∑ u ∈ A, pairWeight e u)
    have hscore : ∀ (j : J) (e : BitString (m.1 + 1)),
        e ∈ (bitFlipVec (m.1 + 1) η hη0 hη1).support → score j e ∈ Set.Icc 0 1 := by
      intro _ e _
      refine ⟨le_min zero_le_one (Finset.sum_nonneg fun u _ => pairWeight_nonneg e u),
        min_le_left _ _⟩
    have hmean_single :
        (∑ e : BitString (m.1 + 1),
          (bitFlipVec (m.1 + 1) η hη0 hη1 e).toReal * min 1 (∑ u ∈ A, pairWeight e u)) ≤
        (16 / 40 : ℝ) := by
      calc
        ∑ e : BitString (m.1 + 1),
            (bitFlipVec (m.1 + 1) η hη0 hη1 e).toReal * min 1 (∑ u ∈ A, pairWeight e u)
            ≤ ∑ e : BitString (m.1 + 1),
                (bitFlipVec (m.1 + 1) η hη0 hη1 e).toReal * (∑ u ∈ A, pairWeight e u) :=
              Finset.sum_le_sum fun e _ =>
                mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg
        _ = ∑ u ∈ A, ∑ e : BitString (m.1 + 1),
              (bitFlipVec (m.1 + 1) η hη0 hη1 e).toReal * pairWeight e u := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
        _ ≤ ∑ _u ∈ A, η := by
              refine Finset.sum_le_sum fun u hu => ?_
              have huU : u ∈ smallWeightUniv m.1 := hAsub hu
              have hwt : 1 ≤ hammingWeight u := (mem_smallWeightUniv_iff u).mp huU |>.1
              rw [bitFlipVec_pairWeight_expect hη0 hη1]
              exact pairMismatchProb_le_eta hwt hη0 hηhalf
        _ = (A.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (cap : ℝ)) * (θ / 10) := by
              have hAreal : (A.card : ℝ) ≤ 2 * (cap : ℝ) := by exact_mod_cast hAcard
              exact mul_le_mul hAreal hη hη0 (by positivity)
        _ ≤ (2 * (2 / θ)) * (θ / 10) := by gcongr
        _ = 16 / 40 := by field_simp; norm_num
    have hmean_sum :
        (∑ j : J, ∑ e : BitString (m.1 + 1),
          (bitFlipVec (m.1 + 1) η hη0 hη1 e).toReal * score j e) +
          (Fintype.card J : ℝ) * (1 / 40 : ℝ) ≤
        (17 / 40 : ℝ) * (J.card : ℝ) := by
      have h1 : (∑ j : J, ∑ e : BitString (m.1 + 1),
          (bitFlipVec (m.1 + 1) η hη0 hη1 e).toReal * score j e) ≤
          (J.card : ℝ) * (16 / 40 : ℝ) := by
        calc
          _ ≤ ∑ _j : J, (16 / 40 : ℝ) := Finset.sum_le_sum fun _ _ => hmean_single
          _ = (J.card : ℝ) * (16 / 40 : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [Fintype.card_coe]
      linarith
    have hsub_ev :
        {E : Fin k → BitString n | (17 / 40 : ℝ) * (J.card : ℝ) ≤
          ∑ j ∈ J, min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)} ⊆
        (fun E (j : J) => prefixBits m.2 (E j.1)) ⁻¹'
          {ω : J → BitString (m.1 + 1) |
            (∑ j : J, ∑ e : BitString (m.1 + 1),
              (bitFlipVec (m.1 + 1) η hη0 hη1 e).toReal * score j e) +
              (Fintype.card J : ℝ) * (1 / 40 : ℝ) ≤ ∑ j : J, score j (ω j)} := by
      intro E hE
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hE ⊢
      have hsum_coe : (∑ j : J, score j (prefixBits m.2 (E j.1))) =
          ∑ j ∈ J, min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u) :=
        Finset.sum_coe_sort J (fun j => min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u))
      rw [hsum_coe]
      exact hmean_sum.trans hE
    have hhoeff := Probability.PMF.pi_sum_ge_mean_add_card_mul
      (fun _ : J => bitFlipVec (m.1 + 1) η hη0 hη1) score hscore
      (by norm_num : (0 : ℝ) ≤ 1 / 40)
    have hprob :
        (μE.toOuterMeasure
          {E | (17 / 40 : ℝ) * (J.card : ℝ) ≤
            ∑ j ∈ J, min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)}).toReal ≤
        Real.exp (-2 * (Fintype.card J : ℝ) * (1 / 40 : ℝ) ^ 2) := by
      calc
        _ ≤ (μE.toOuterMeasure
              ((fun E (j : J) => prefixBits m.2 (E j.1)) ⁻¹'
                {ω : J → BitString (m.1 + 1) |
                  (∑ j : J, ∑ e : BitString (m.1 + 1),
                    (bitFlipVec (m.1 + 1) η hη0 hη1 e).toReal * score j e) +
                    (Fintype.card J : ℝ) * (1 / 40 : ℝ) ≤ ∑ j : J, score j (ω j)})).toReal :=
            ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub_ev)
        _ = ((Probability.PMF.pi fun _ : J => bitFlipVec (m.1 + 1) η hη0 hη1).toOuterMeasure
              {ω : J → BitString (m.1 + 1) |
                (∑ j : J, ∑ e : BitString (m.1 + 1),
                  (bitFlipVec (m.1 + 1) η hη0 hη1 e).toReal * score j e) +
                  (Fintype.card J : ℝ) * (1 / 40 : ℝ) ≤ ∑ j : J, score j (ω j)}).toReal := by
            rw [← map_iid_bitFlipVec_restrict m.2 hη0 hη1 J, toOuterMeasure_map_apply_toReal]
        _ ≤ Real.exp (-2 * (Fintype.card J : ℝ) * (1 / 40 : ℝ) ^ 2) := hhoeff
    refine hprob.trans (Real.exp_le_exp.mpr ?_)
    rw [Fintype.card_coe]
    linarith
  have hcount_A : ∀ m : Fin n,
      (((smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap)).card : ℝ) ≤
        Real.exp (96 * L / θ) := by
    intro m
    have h1 : (((smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap)).card : ℝ) ≤
        (((smallWeightUniv m.1).card : ℝ) + 1) ^ (2 * cap) := by
      exact_mod_cast card_powerset_le_card_le (smallWeightUniv m.1) (2 * cap)
    have h2 : (((smallWeightUniv m.1).card : ℝ) + 1) ^ (2 * cap) ≤ ((n : ℝ) ^ 24) ^ (2 * cap) :=
      pow_le_pow_left₀ (by positivity) (card_smallWeightUniv_le hn m) (2 * cap)
    have hn_pos : (0 : ℝ) < n := by positivity
    have h3 : ((n : ℝ) ^ 24) ^ (2 * cap) = Real.exp ((48 * (cap : ℝ)) * Real.log (n : ℝ)) := by
      conv_lhs => rw [← pow_mul, ← Real.exp_log hn_pos, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine (h1.trans h2).trans (h3.le.trans (Real.exp_le_exp.mpr ?_))
    have hlog_n : Real.log (n : ℝ) ≤ L := log_n_le_log_n_div_delta hn hδ0 hδ1
    have hlog_n0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    calc
      48 * (cap : ℝ) * Real.log (n : ℝ) ≤ 48 * (2 / θ) * L :=
        mul_le_mul (by linarith) hlog_n hlog_n0 (by positivity)
      _ = 96 * L / θ := by ring
  have hunion :
      (μE.toOuterMeasure {E | ¬GoodG2 n p₀ θ k S E}).toReal ≤
        (n : ℝ) * (1 / θ) * Real.exp (96 * L / θ - ((39 / 40 : ℝ) * θ * k) / 800) := by
    have hstep1 :
        (μE.toOuterMeasure {E | ¬GoodG2 n p₀ θ k S E}).toReal ≤
          ∑ m ∈ (Finset.univ : Finset (Fin n)),
            ∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ,
              ∑ _A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap),
                Real.exp (-(((39 / 40 : ℝ) * θ * k) / 800)) := by
      calc
        (μE.toOuterMeasure {E | ¬GoodG2 n p₀ θ k S E}).toReal
            ≤ (μE.toOuterMeasure
                (⋃ m ∈ (Finset.univ : Finset (Fin n)),
                  ⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                    ⋃ A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap),
                      {E | (17 / 40 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                        ∑ j ∈ hitIndices m.2 S s,
                          min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)})).toReal :=
              ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
                (MeasureTheory.measure_mono hcov)
        _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
              (μE.toOuterMeasure
                (⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                  ⋃ A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap),
                    {E | (17 / 40 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                      ∑ j ∈ hitIndices m.2 S s,
                        min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)})).toReal :=
              toOuterMeasure_biUnion_finset_toReal_le _ _ _
        _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
              ∑ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                (μE.toOuterMeasure
                  (⋃ A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap),
                    {E | (17 / 40 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                      ∑ j ∈ hitIndices m.2 S s,
                        min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)})).toReal :=
              Finset.sum_le_sum fun m _ => toOuterMeasure_biUnion_finset_toReal_le _ _ _
        _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
              ∑ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                ∑ A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap),
                  (μE.toOuterMeasure
                    {E | (17 / 40 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                      ∑ j ∈ hitIndices m.2 S s,
                        min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)}).toReal :=
              Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun s _ =>
                toOuterMeasure_biUnion_finset_toReal_le _ _ _
        _ ≤ _ :=
              Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun s hs =>
                Finset.sum_le_sum fun A hA => hN0_exp m s hs A hA
    refine hstep1.trans ?_
    have hinner : ∀ m : Fin n,
        (∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ,
          ∑ _A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap),
            Real.exp (-(((39 / 40 : ℝ) * θ * k) / 800))) ≤
        (1 / θ) * Real.exp (96 * L / θ - ((39 / 40 : ℝ) * θ * k) / 800) := by
      intro m
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, sub_eq_add_neg,
        Real.exp_add]
      refine mul_le_mul (card_heavySet_le _ hθ0)
        (mul_le_mul_of_nonneg_right (hcount_A m) (Real.exp_pos _).le)
        (by positivity) (by positivity)
    calc
      _ ≤ ∑ _m ∈ (Finset.univ : Finset (Fin n)),
            (1 / θ) * Real.exp (96 * L / θ - ((39 / 40 : ℝ) * θ * k) / 800) :=
          Finset.sum_le_sum fun m _ => hinner m
      _ = (n : ℝ) * (1 / θ) * Real.exp (96 * L / θ - ((39 / 40 : ℝ) * θ * k) / 800) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [show 96 * L / θ - ((39 / 40 : ℝ) * θ * k) / 800 =
      -(((39 / 40 : ℝ) * θ * k) / 800 - 96 * L / θ) by ring] at hunion
  refine hunion.trans (n_mul_inv_theta_mul_exp_le hn hθ0 hθ1 hδ0 hδ1 ?_)
  have hkt : 200000 * L / θ ≤ (k : ℝ) * θ := by
    have hmul := mul_le_mul_of_nonneg_right hk_ge hθ0.le
    have heq : 200000 * L / θ ^ 2 * θ = 200000 * L / θ := by field_simp
    linarith
  have hL0 : 0 ≤ L / θ := div_nonneg (by linarith [log_n_div_delta_gt_half hn hδ0 hδ1]) hθ0.le
  have heq1 : ((39 / 40 : ℝ) * (200000 * L / θ)) / 800 = (39 * 200000 / 32000 : ℝ) * (L / θ) := by
    ring
  have heq2 : 96 * L / θ = 96 * (L / θ) := by ring
  have heq3 : 10 * L / θ = 10 * (L / θ) := by ring
  have hle : ((39 / 40 : ℝ) * (200000 * L / θ)) / 800 ≤ ((39 / 40 : ℝ) * θ * k) / 800 := by
    nlinarith
  linarith

/-! ### Part 3: Conditional high probability of `GoodG3` (G3) given `GoodS` -/

theorem prob_not_GoodG3_le {n : ℕ} (hn : 2 ≤ n) (p₀ : PMF (BitString n))
    {θ δ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη : η ≤ θ / 10) (S : Fin (errorRectSampleCount n θ δ) → BitString n)
    (hGoodS : GoodS n p₀ θ (errorRectSampleCount n θ δ) S) :
    have hη1 : η ≤ 1 := by linarith
    ((Probability.PMF.iid (bitFlipVec n η hη0 hη1) (errorRectSampleCount n θ δ)).toOuterMeasure
      {E | ¬GoodG3 n p₀ θ (errorRectSampleCount n θ δ) S E}).toReal ≤ δ / 6 := by
  classical
  intro hη1
  let k := errorRectSampleCount n θ δ
  let μE := Probability.PMF.iid (bitFlipVec n η hη0 hη1) k
  set L := Real.log ((n : ℝ) / δ)
  rcases eq_or_lt_of_le hη0 with rfl | hηpos
  · have hzero : μE.toOuterMeasure {E | ¬GoodG3 n p₀ θ k S E} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro E hsupp hnot
      apply hnot
      dsimp only [GoodG3]
      intro m s _ u hu
      have hEz : ∀ j : Fin k, E j = 0 := by
        intro j
        have hsupp' : E ∈ (Probability.PMF.iid (bitFlipVec n 0 le_rfl (by norm_num)) k).support :=
          hsupp
        have hj : E j ∈ (bitFlipVec n 0 le_rfl (by norm_num)).support := by
          rw [← Probability.PMF.piFin_const, Probability.PMF.mem_support_piFin_iff] at hsupp'
          exact hsupp' j
        funext i
        by_contra hne
        have htrue : E j i = true := by cases h : E j i <;> simp_all [Bool.zero_eq_false]
        have hwt : 1 ≤ hammingWeight (E j) := by
          rw [← card_supportFinset_eq_hammingWeight]
          exact Finset.card_pos.mpr ⟨i, (mem_supportFinset (E j) i).mpr htrue⟩
        have hval : (bitFlipVec n 0 le_rfl (by norm_num) (E j)).toReal = 0 := by
          rw [bitFlipVec_apply_toReal, zero_pow (by omega), zero_mul]
        have hpos : 0 < (bitFlipVec n 0 le_rfl (by norm_num) (E j)).toReal :=
          ENNReal.toReal_pos hj (PMF.apply_ne_top _ _)
        linarith
      have hsum0 : (∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hp0 : prefixBits m.2 (E j) = 0 := by
          rw [hEz j]
          have h := prefixBits_add m.2 (0 : BitString n) 0
          have h00 : (0 : BitString n) + 0 = 0 := by
            funext l; simp [Pi.add_apply, Bool.add_eq_xor, Bool.zero_eq_false]
          rw [h00] at h
          rw [h]
          funext l
          simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor, Bool.zero_eq_false]
          cases prefixBits m.2 0 l <;> decide
        rw [hp0]
        exact pairWeight_zero_eq_zero (by omega)
      rw [hsum0]
      positivity
    change (μE.toOuterMeasure {E | ¬GoodG3 n p₀ θ k S E}).toReal ≤ δ / 6
    rw [hzero, ENNReal.toReal_zero]
    positivity
  · have hηhalf : η ≤ 1 / 2 := by linarith
    have hk_ge : 200000 * L / θ ^ 2 ≤ (k : ℝ) := errorRectSampleCount_ge hn θ δ
    have hL_gt : (1 / 2 : ℝ) < L := log_n_div_delta_gt_half hn hδ0 hδ1
    have hlog_n : Real.log (n : ℝ) ≤ L := log_n_le_log_n_div_delta hn hδ0 hδ1
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have hlog2_le_L : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hnd
    have hcov : {E : Fin k → BitString n | ¬GoodG3 n p₀ θ k S E} ⊆
        ⋃ m ∈ (Finset.univ : Finset (Fin n)),
          ⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
            ⋃ d ∈ Finset.Icc 20 (m.1 + 1),
              ⋃ u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
                {E | (θ / 160 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                  ∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u} := by
      intro E hE
      simp only [Set.mem_ofPred_eq, GoodG3, not_forall, not_le] at hE
      rcases hE with ⟨m, s, hs, u, hu, hlt⟩
      have hd_le : hammingWeight u ≤ m.1 + 1 := hammingWeight_le u
      exact Set.mem_biUnion (Finset.mem_univ m)
        (Set.mem_biUnion hs
          (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hu, hd_le⟩)
            (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩) (le_of_lt hlt))))
    have hsingle : ∀ (m : Fin n) (s : BitString (m.1 + 1)),
        s ∈ heavySet (prefixMarginal p₀ m.2) θ →
        ∀ (d : ℕ), 20 ≤ d →
        ∀ u : BitString (m.1 + 1), hammingWeight u = d →
          (μE.toOuterMeasure
            {E | (θ / 160 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
              ∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u}).toReal ≤
          θ * Real.exp (-1200 * L) * (1 / (2 * (n : ℝ))) ^ (d - 20) := by
      intro m s hs d hd u hu
      let J := hitIndices m.2 S s
      let N := J.card
      have hN_ge : (39 / 40 : ℝ) * θ * k ≤ (N : ℝ) := hGoodS m s hs
      set α : ℝ := θ / 160
      have hα_pos : 0 < α := by positivity
      have hαN_ge : 1200 * L ≤ α * (N : ℝ) := by
        have h1 : α * ((39 / 40 : ℝ) * θ * k) ≤ α * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hN_ge hα_pos.le
        have h2 : (39 / 6400 : ℝ) * (θ ^ 2 * k) = α * ((39 / 40 : ℝ) * θ * k) := by
          simp only [α]; ring
        have h3 : 200000 * L ≤ θ ^ 2 * k := by
          have hmul := mul_le_mul_of_nonneg_left hk_ge (by positivity : (0 : ℝ) ≤ θ ^ 2)
          have heq : θ ^ 2 * (200000 * L / θ ^ 2) = 200000 * L := by field_simp
          linarith
        have h4 : 1200 * L ≤ (39 / 6400 : ℝ) * (200000 * L) := by nlinarith
        nlinarith
      have hαN_ge1 : (1 : ℝ) ≤ α * (N : ℝ) := by linarith
      set q₀ : ℝ := (2 * Real.sqrt (θ / 10)) ^ d
      have hq₀_pos : 0 < q₀ := by positivity
      have hsqrt_le : 2 * Real.sqrt (θ / 10) ≤ (2 / 3 : ℝ) * Real.sqrt θ := by
        have hsq : (2 * Real.sqrt (θ / 10)) ^ 2 ≤ ((2 / 3 : ℝ) * Real.sqrt θ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hθ0.le]
          linarith
        nlinarith [show (0 : ℝ) ≤ 2 * Real.sqrt (θ / 10) by positivity,
          show (0 : ℝ) ≤ (2 / 3 : ℝ) * Real.sqrt θ by positivity]
      have hratio_le :
          Real.exp 1 * q₀ / α ≤ (1 / 4 : ℝ) * (2 / 3 : ℝ) ^ (d - 20) * θ := by
        have hq_le1 : q₀ ≤ ((2 / 3 : ℝ) * Real.sqrt θ) ^ d :=
          pow_le_pow_left₀ (by positivity) hsqrt_le d
        have hsqrt_pow : Real.sqrt θ ^ d ≤ θ ^ 2 := by
          have hsqrt1 : Real.sqrt θ ≤ 1 := by rw [Real.sqrt_le_one]; exact hθ1
          have h1 : Real.sqrt θ ^ d ≤ Real.sqrt θ ^ 4 :=
            pow_le_pow_of_le_one (Real.sqrt_nonneg θ) hsqrt1 (by omega)
          have h2 : Real.sqrt θ ^ 4 = θ ^ 2 := by
            have : Real.sqrt θ ^ 4 = (Real.sqrt θ ^ 2) ^ 2 := by ring
            rw [this, Real.sq_sqrt hθ0.le]
          linarith
        have hq_le2 : q₀ ≤ (2 / 3 : ℝ) ^ d * θ ^ 2 := by
          calc
            q₀ ≤ ((2 / 3 : ℝ) * Real.sqrt θ) ^ d := hq_le1
            _ = (2 / 3 : ℝ) ^ d * Real.sqrt θ ^ d := mul_pow _ _ _
            _ ≤ (2 / 3 : ℝ) ^ d * θ ^ 2 := by gcongr
        have hpow_split : (2 / 3 : ℝ) ^ d = (2 / 3 : ℝ) ^ 20 * (2 / 3 : ℝ) ^ (d - 20) := by
          rw [← pow_add, Nat.add_sub_of_le hd]
        have h480 : 480 * (2 / 3 : ℝ) ^ 20 ≤ 1 / 4 := by norm_num
        calc
          Real.exp 1 * q₀ / α
              ≤ 3 * ((2 / 3 : ℝ) ^ d * θ ^ 2) / (θ / 160) := by
                have h1 : Real.exp 1 * q₀ ≤ 3 * ((2 / 3 : ℝ) ^ d * θ ^ 2) :=
                  mul_le_mul exp_one_lt_three.le hq_le2 hq₀_pos.le (by norm_num)
                exact div_le_div_of_nonneg_right h1 hα_pos.le
          _ = 480 * (2 / 3 : ℝ) ^ d * θ := by field_simp; ring
          _ = (480 * (2 / 3 : ℝ) ^ 20) * (2 / 3 : ℝ) ^ (d - 20) * θ := by rw [hpow_split]; ring
          _ ≤ (1 / 4 : ℝ) * (2 / 3 : ℝ) ^ (d - 20) * θ := by gcongr
      have hq₀_le_α : q₀ ≤ α := by
        have h1 : Real.exp 1 * q₀ / α ≤ 1 := by
          refine hratio_le.trans ?_
          have h23 : (2 / 3 : ℝ) ^ (d - 20) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        have h2 : q₀ ≤ Real.exp 1 * q₀ := by
          have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
        have h3 : Real.exp 1 * q₀ ≤ α := (div_le_one hα_pos).mp h1
        linarith
      let bPMF : PMF Bool := (bitFlipVec (m.1 + 1) η hη0 hη1).map fun e => pairIndicator e u
      have hb_le : (bPMF true).toReal ≤ q₀ := by
        have hbt : (bPMF true).toReal =
            ((bitFlipVec (m.1 + 1) η hη0 hη1).toOuterMeasure
              {e | pairIndicator e u = true}).toReal := by
          rw [Probability.PMF.toOuterMeasure_apply_toReal, PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum fun e _ => by
              split_ifs <;> simp [PMF.apply_ne_top]]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : pairIndicator e u = true
          · simp [he]
          · simp [he]
        rw [hbt]
        have hbound := bitFlipVec_pairIndicator_prob_le hη0 hηhalf u
        rw [hu] at hbound
        refine hbound.trans (pow_le_pow_left₀ (by positivity) ?_ d)
        gcongr
      let eJ : Fin N ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
      let proj : (Fin k → BitString n) → (Fin N → Bool) :=
        fun E i => pairIndicator (prefixBits m.2 (E (eJ i).1)) u
      have hmap_proj : μE.map proj = Probability.PMF.pi (fun _ : Fin N => bPMF) := by
        have hcomp : proj =
            (fun ω : J → BitString (m.1 + 1) => fun i : Fin N => pairIndicator (ω (eJ i)) u) ∘
              (fun E (j : J) => prefixBits m.2 (E j.1)) := rfl
        rw [hcomp, ← PMF.map_comp, map_iid_bitFlipVec_restrict m.2 hη0 hη1 J]
        ext v
        rw [PMF.map_apply, tsum_fintype, Probability.PMF.pi_apply]
        let equivDom : (J → BitString (m.1 + 1)) ≃ (Fin N → BitString (m.1 + 1)) :=
          Equiv.arrowCongr eJ.symm (Equiv.refl _)
        have hprod_eq : ∀ ω : J → BitString (m.1 + 1),
            Probability.PMF.pi (fun _ : J => bitFlipVec (m.1 + 1) η hη0 hη1) ω =
            ∏ i : Fin N, bitFlipVec (m.1 + 1) η hη0 hη1 (ω (eJ i)) := by
          intro ω
          rw [Probability.PMF.pi_apply]
          exact (Fintype.prod_equiv eJ (fun i => bitFlipVec (m.1 + 1) η hη0 hη1 (ω (eJ i)))
            (fun j => bitFlipVec (m.1 + 1) η hη0 hη1 (ω j)) (fun _ => rfl)).symm
        have hsum_eq := Fintype.sum_equiv equivDom
          (fun ω => if v = fun i : Fin N => pairIndicator (ω (eJ i)) u then
            Probability.PMF.pi (fun _ : J => bitFlipVec (m.1 + 1) η hη0 hη1) ω else 0)
          (fun w => if v = fun i : Fin N => pairIndicator (w i) u then
            ∏ i : Fin N, bitFlipVec (m.1 + 1) η hη0 hη1 (w i) else 0)
          (fun ω => by
            have hw : ∀ i : Fin N, equivDom ω i = ω (eJ i) := fun i => by
              simp [equivDom, Equiv.arrowCongr]
            simp only [hw, hprod_eq ω])
        have hcongr :
            (∑ ω : J → BitString (m.1 + 1),
              @ite ℝ≥0∞ (v = fun i : Fin N => pairIndicator (ω (eJ i)) u)
                (Classical.propDecidable _)
                (Probability.PMF.pi (fun _ : J => bitFlipVec (m.1 + 1) η hη0 hη1) ω) 0) =
            ∑ w : Fin N → BitString (m.1 + 1),
              if v = fun i : Fin N => pairIndicator (w i) u then
                ∏ i : Fin N, bitFlipVec (m.1 + 1) η hη0 hη1 (w i)
              else 0 := by
          refine (Finset.sum_congr rfl fun ω _ => ?_).trans hsum_eq
          split_ifs <;> rfl
        rw [hcongr]
        have hfactor :
            (∑ w : Fin N → BitString (m.1 + 1),
              if v = fun i : Fin N => pairIndicator (w i) u then
                ∏ i : Fin N, bitFlipVec (m.1 + 1) η hη0 hη1 (w i)
              else 0) =
            ∑ w : Fin N → BitString (m.1 + 1),
              ∏ i : Fin N,
                if v i = pairIndicator (w i) u then
                  bitFlipVec (m.1 + 1) η hη0 hη1 (w i)
                else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hv : v = fun i : Fin N => pairIndicator (w i) u
          · simp only [hv, ite_true]
          · simp only [hv, ite_false]
            have hex : ∃ i : Fin N, v i ≠ pairIndicator (w i) u := by
              by_contra hall
              push Not at hall
              exact hv (funext hall)
            rcases hex with ⟨i, hi⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
        rw [hfactor, ← Fintype.prod_sum
          (fun (i : Fin N) (e : BitString (m.1 + 1)) =>
            if v i = pairIndicator e u then bitFlipVec (m.1 + 1) η hη0 hη1 e else 0)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> rfl
      have hsub_ev :
          {E : Fin k → BitString n | α * (N : ℝ) ≤
            ∑ j ∈ J, pairWeight (prefixBits m.2 (E j)) u} ⊆
          proj ⁻¹' {ω : Fin N → Bool | α * (N : ℝ) ≤
            ((Finset.univ.filter fun i : Fin N => ω i = true).card : ℝ)} := by
        intro E hE
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hE ⊢
        have hsum_le_card :
            (∑ j ∈ J, pairWeight (prefixBits m.2 (E j)) u) ≤
              ((Finset.univ.filter fun i : Fin N => proj E i = true).card : ℝ) := by
          calc
            (∑ j ∈ J, pairWeight (prefixBits m.2 (E j)) u)
                = ∑ j : J, pairWeight (prefixBits m.2 (E j.1)) u :=
                  (Finset.sum_coe_sort J _).symm
            _ = ∑ i : Fin N, pairWeight (prefixBits m.2 (E (eJ i).1)) u :=
                  (Fintype.sum_equiv eJ _ _ (fun _ => rfl)).symm
            _ ≤ ∑ i : Fin N, (if proj E i = true then (1 : ℝ) else 0) :=
                  Finset.sum_le_sum fun i _ => pairWeight_le_pairIndicator _ _
            _ = ((Finset.univ.filter fun i : Fin N => proj E i = true).card : ℝ) := by
                  simp
        exact hE.trans hsum_le_card
      have hprob :
          (μE.toOuterMeasure
            {E | α * (N : ℝ) ≤ ∑ j ∈ J, pairWeight (prefixBits m.2 (E j)) u}).toReal ≤
          (Real.exp 1 * q₀ / α) ^ (α * (N : ℝ)) := by
        calc
          _ ≤ (μE.toOuterMeasure (proj ⁻¹' {ω : Fin N → Bool | α * (N : ℝ) ≤
                ((Finset.univ.filter fun i : Fin N => ω i = true).card : ℝ)})).toReal :=
              ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
                (MeasureTheory.measure_mono hsub_ev)
          _ = ((Probability.PMF.pi fun _ : Fin N => bPMF).toOuterMeasure
                {ω : Fin N → Bool | α * (N : ℝ) ≤
                  ((Finset.univ.filter fun i : Fin N => ω i = true).card : ℝ)}).toReal := by
              rw [← hmap_proj, toOuterMeasure_map_apply_toReal]
          _ ≤ (Real.exp 1 * q₀ / α) ^ (α * (N : ℝ)) :=
              pi_bern_upper_tail bPMF hq₀_pos hb_le hq₀_le_α
      refine hprob.trans ?_
      have hpow1 :
          (Real.exp 1 * q₀ / α) ^ (α * (N : ℝ)) ≤
            ((1 / 4 : ℝ) * (2 / 3 : ℝ) ^ (d - 20) * θ) ^ (α * (N : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hratio_le (by positivity)
      refine hpow1.trans ?_
      rw [Real.mul_rpow (by positivity) hθ0.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (by positivity)]
      have hθ_pow : θ ^ (α * (N : ℝ)) ≤ θ := by
        calc
          θ ^ (α * (N : ℝ)) ≤ θ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 hαN_ge1
          _ = θ := Real.rpow_one θ
      have hquarter_pow : (1 / 4 : ℝ) ^ (α * (N : ℝ)) ≤ Real.exp (-1200 * L) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        refine Real.exp_le_exp.mpr ?_
        have hlog14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
          rw [one_div, Real.log_inv]
        rw [hlog14]
        nlinarith [log_four_gt_one]
      have h23_pow :
          ((2 / 3 : ℝ) ^ (d - 20)) ^ (α * (N : ℝ)) ≤ (1 / (2 * (n : ℝ))) ^ (d - 20) := by
        rw [← Real.rpow_natCast (2 / 3 : ℝ) (d - 20),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
          mul_comm ((d - 20 : ℕ) : ℝ) (α * (N : ℝ)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
          Real.rpow_natCast]
        refine pow_le_pow_left₀ (by positivity) ?_ (d - 20)
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
        have hlog23 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
          have : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
          rw [this, Real.log_inv]
        rw [hlog23]
        have hexp_le : Real.exp (-Real.log (3 / 2) * (α * (N : ℝ))) ≤ Real.exp (-(2 * L)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [log_three_halves_gt_third]
        refine hexp_le.trans ?_
        have h2n_le : 2 * (n : ℝ) ≤ Real.exp (2 * L) := by
          have hn_exp : (n : ℝ) ≤ Real.exp L := by
            have := Real.exp_le_exp.mpr hlog_n
            rwa [Real.exp_log (by positivity)] at this
          have h2_exp : (2 : ℝ) ≤ Real.exp L := by
            have : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            rw [this]
            exact Real.exp_le_exp.mpr hlog2_le_L
          calc
            2 * (n : ℝ) ≤ Real.exp L * Real.exp L :=
              mul_le_mul h2_exp hn_exp (by positivity) (Real.exp_pos _).le
            _ = Real.exp (2 * L) := by rw [← Real.exp_add]; congr 1; ring
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) h2n_le
      calc
        (1 / 4 : ℝ) ^ (α * (N : ℝ)) * ((2 / 3 : ℝ) ^ (d - 20)) ^ (α * (N : ℝ)) *
            θ ^ (α * (N : ℝ))
            ≤ Real.exp (-1200 * L) * (1 / (2 * (n : ℝ))) ^ (d - 20) * θ := by
              gcongr
        _ = θ * Real.exp (-1200 * L) * (1 / (2 * (n : ℝ))) ^ (d - 20) := by ring
    have hgeom : ∀ R : ℕ, (∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ r) ≤ 2 := by
      intro R
      have hclosed : (∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ r) = 2 - 2 * (1 / 2 : ℝ) ^ R := by
        induction R with
        | zero => norm_num
        | succ r ih =>
            rw [Finset.sum_range_succ, ih]
            ring
      rw [hclosed]
      have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ R := by positivity
      linarith
    have hstep_union :
        (μE.toOuterMeasure {E | ¬GoodG3 n p₀ θ k S E}).toReal ≤
          ∑ m ∈ (Finset.univ : Finset (Fin n)),
            ∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ,
              ∑ d ∈ Finset.Icc 20 (m.1 + 1),
                ∑ _u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
                  θ * Real.exp (-1200 * L) * (1 / (2 * (n : ℝ))) ^ (d - 20) := by
      calc
        _ ≤ (μE.toOuterMeasure
              (⋃ m ∈ (Finset.univ : Finset (Fin n)),
                ⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                  ⋃ d ∈ Finset.Icc 20 (m.1 + 1),
                    ⋃ u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
                      {E | (θ / 160 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                        ∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u})).toReal :=
            ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hcov)
        _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
              (μE.toOuterMeasure
                (⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                  ⋃ d ∈ Finset.Icc 20 (m.1 + 1),
                    ⋃ u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
                      {E | (θ / 160 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                        ∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u})).toReal :=
            toOuterMeasure_biUnion_finset_toReal_le _ _ _
        _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
              ∑ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                (μE.toOuterMeasure
                  (⋃ d ∈ Finset.Icc 20 (m.1 + 1),
                    ⋃ u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
                      {E | (θ / 160 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                        ∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u})).toReal :=
            Finset.sum_le_sum fun m _ => toOuterMeasure_biUnion_finset_toReal_le _ _ _
        _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
              ∑ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                ∑ d ∈ Finset.Icc 20 (m.1 + 1),
                  (μE.toOuterMeasure
                    (⋃ u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
                      {E | (θ / 160 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                        ∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u})).toReal :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun s _ =>
              toOuterMeasure_biUnion_finset_toReal_le _ _ _
        _ ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)),
              ∑ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                ∑ d ∈ Finset.Icc 20 (m.1 + 1),
                  ∑ u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
                    (μE.toOuterMeasure
                      {E | (θ / 160 : ℝ) * ((hitIndices m.2 S s).card : ℝ) ≤
                        ∑ j ∈ hitIndices m.2 S s, pairWeight (prefixBits m.2 (E j)) u}).toReal :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun d _ =>
              toOuterMeasure_biUnion_finset_toReal_le _ _ _
        _ ≤ _ :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun d hd =>
              Finset.sum_le_sum fun u hu =>
                hsingle m s hs d (Finset.mem_Icc.mp hd).1 u (Finset.mem_filter.mp hu).2
    have hd_sum_le : ∀ m : Fin n,
        (∑ d ∈ Finset.Icc 20 (m.1 + 1),
          ∑ _u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
            θ * Real.exp (-1200 * L) * (1 / (2 * (n : ℝ))) ^ (d - 20)) ≤
        2 * θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L) := by
      intro m
      have hterm : ∀ d ∈ Finset.Icc 20 (m.1 + 1),
          (∑ _u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
            θ * Real.exp (-1200 * L) * (1 / (2 * (n : ℝ))) ^ (d - 20)) ≤
          θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L) * (1 / 2 : ℝ) ^ (d - 20) := by
        intro d hd
        have hd20 : 20 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [Finset.sum_const, nsmul_eq_mul, card_filter_hammingWeight_eq]
        have hch : (((m.1 + 1).choose d : ℕ) : ℝ) ≤ (n : ℝ) ^ d := by
          have hnat : (m.1 + 1).choose d ≤ n ^ d :=
            (choose_le_pow_self (m.1 + 1) d).trans (Nat.pow_le_pow_left m.2 d)
          exact_mod_cast hnat
        have hsplit : (n : ℝ) ^ d * (1 / (2 * (n : ℝ))) ^ (d - 20) =
            (n : ℝ) ^ 20 * (1 / 2 : ℝ) ^ (d - 20) := by
          have hnd' : (n : ℝ) ^ d = (n : ℝ) ^ 20 * (n : ℝ) ^ (d - 20) := by
            rw [← pow_add, Nat.add_sub_of_le hd20]
          rw [hnd', mul_assoc, ← mul_pow]
          congr 2
          field_simp
        calc
          (((m.1 + 1).choose d : ℕ) : ℝ) *
              (θ * Real.exp (-1200 * L) * (1 / (2 * (n : ℝ))) ^ (d - 20))
              ≤ (n : ℝ) ^ d * (θ * Real.exp (-1200 * L) * (1 / (2 * (n : ℝ))) ^ (d - 20)) := by
                gcongr
          _ = θ * Real.exp (-1200 * L) * ((n : ℝ) ^ d * (1 / (2 * (n : ℝ))) ^ (d - 20)) := by ring
          _ = θ * Real.exp (-1200 * L) * ((n : ℝ) ^ 20 * (1 / 2 : ℝ) ^ (d - 20)) := by rw [hsplit]
          _ = θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L) * (1 / 2 : ℝ) ^ (d - 20) := by ring
      calc
        _ ≤ ∑ d ∈ Finset.Icc 20 (m.1 + 1),
              θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L) * (1 / 2 : ℝ) ^ (d - 20) :=
            Finset.sum_le_sum hterm
        _ = (θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L)) *
              ∑ d ∈ Finset.Icc 20 (m.1 + 1), (1 / 2 : ℝ) ^ (d - 20) := (Finset.mul_sum _ _ _).symm
        _ ≤ (θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L)) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsum_img :
                (∑ d ∈ Finset.Icc 20 (m.1 + 1), (1 / 2 : ℝ) ^ (d - 20)) ≤
                  ∑ r ∈ Finset.range (m.1 + 2), (1 / 2 : ℝ) ^ r := by
              have hsub : (Finset.Icc 20 (m.1 + 1)).image (fun d => d - 20) ⊆
                  Finset.range (m.1 + 2) := by
                intro r hr
                rcases Finset.mem_image.mp hr with ⟨d, hd, rfl⟩
                have hd2 := (Finset.mem_Icc.mp hd).2
                exact Finset.mem_range.mpr (by omega)
              calc
                (∑ d ∈ Finset.Icc 20 (m.1 + 1), (1 / 2 : ℝ) ^ (d - 20))
                    = ∑ r ∈ (Finset.Icc 20 (m.1 + 1)).image (fun d => d - 20), (1 / 2 : ℝ) ^ r := by
                      refine (Finset.sum_image ?_).symm
                      intro a ha b hb hab
                      have ha20 : 20 ≤ a := (Finset.mem_Icc.mp ha).1
                      have hb20 : 20 ≤ b := (Finset.mem_Icc.mp hb).1
                      have hsub_eq : a - 20 = b - 20 := hab
                      omega
                _ ≤ ∑ r ∈ Finset.range (m.1 + 2), (1 / 2 : ℝ) ^ r :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            exact hsum_img.trans (hgeom (m.1 + 2))
        _ = 2 * θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L) := by ring
    have htotal :
        (μE.toOuterMeasure {E | ¬GoodG3 n p₀ θ k S E}).toReal ≤
          2 * (n : ℝ) ^ 21 * Real.exp (-1200 * L) := by
      refine hstep_union.trans ?_
      have hm_le : ∀ m : Fin n,
          (∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ,
            ∑ d ∈ Finset.Icc 20 (m.1 + 1),
              ∑ _u ∈ (Finset.univ.filter fun u : BitString (m.1 + 1) => hammingWeight u = d),
                θ * Real.exp (-1200 * L) * (1 / (2 * (n : ℝ))) ^ (d - 20)) ≤
          2 * (n : ℝ) ^ 20 * Real.exp (-1200 * L) := by
        intro m
        calc
          _ ≤ ∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ,
                2 * θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L) :=
              Finset.sum_le_sum fun _ _ => hd_sum_le m
          _ = ((heavySet (prefixMarginal p₀ m.2) θ).card : ℝ) *
                (2 * θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1 / θ) * (2 * θ * (n : ℝ) ^ 20 * Real.exp (-1200 * L)) := by
              exact mul_le_mul_of_nonneg_right (card_heavySet_le _ hθ0) (by positivity)
          _ = 2 * (n : ℝ) ^ 20 * Real.exp (-1200 * L) := by field_simp
      calc
        _ ≤ ∑ _m ∈ (Finset.univ : Finset (Fin n)), 2 * (n : ℝ) ^ 20 * Real.exp (-1200 * L) :=
            Finset.sum_le_sum fun m _ => hm_le m
        _ = (n : ℝ) * (2 * (n : ℝ) ^ 20 * Real.exp (-1200 * L)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 2 * (n : ℝ) ^ 21 * Real.exp (-1200 * L) := by ring
    refine htotal.trans ?_
    have hexp_le : Real.exp (-1200 * L) ≤ (δ / (n : ℝ)) ^ 25 := by
      have h1 : Real.exp (-L) = δ / (n : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      calc
        Real.exp (-1200 * L) ≤ Real.exp (-25 * L) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp ((25 : ℕ) * (-L)) := by congr 1; push_cast; ring
        _ = (Real.exp (-L)) ^ 25 := Real.exp_nat_mul _ 25
        _ = (δ / (n : ℝ)) ^ 25 := by rw [h1]
    have hδ_pow : δ ^ 25 ≤ δ := by
      rw [show δ ^ 25 = δ * δ ^ 24 by ring]
      exact mul_le_of_le_one_right hδ0.le (pow_le_one₀ hδ0.le hδ1.le)
    have hn4 : (12 : ℝ) ≤ (n : ℝ) ^ 4 :=
      (by norm_num : (12 : ℝ) ≤ (2 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hn2 4)
    calc
      2 * (n : ℝ) ^ 21 * Real.exp (-1200 * L)
          ≤ 2 * (n : ℝ) ^ 21 * (δ / (n : ℝ)) ^ 25 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 2 * δ ^ 25 / (n : ℝ) ^ 4 := by
            rw [div_pow]
            field_simp
      _ ≤ 2 * δ / 12 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hδ_pow (by norm_num))
              (by norm_num) hn4
      _ = δ / 6 := by ring

end Papers.arxiv_2411_09210
