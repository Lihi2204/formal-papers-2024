module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew D. Laws, Jocelyn Bliven, Kit
   Conklin, Elyes Laalai, Samuel McCauley, Zach S. Sturdevant, "SPIDER: Improved Succinct Rank
   and Select Performance", arXiv:2405.05214, https://arxiv.org/abs/2405.05214, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2024.22. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2405_05214.CacheLine
public import Papers.arxiv_2405_05214.RankSelect
public import Papers.arxiv_2405_05214.SpiderRank

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SPIDER Select Data Structure, Predictive Interpolation, and Space Bounds

This module formalizes Section 2.2 (`sec:spider_select`) of Laws et al., *SPIDER: Improved
Succinct Rank and Select Performance* (`arXiv:2405.05214`, `main.tex:376-521`), including the
two-level select arrays, power-of-two sampling thresholds `σ_h` and `σ_ℓ`, well-specified queries,
linear prediction (Equation 1) with its `b < a` boundary adjustment, end-to-end `Select`
correctness, and the `3.82%–3.83%` total space overhead bound.

## Main definitions

* `Papers.arxiv_2405_05214.spiderSigmaH`, `Papers.arxiv_2405_05214.spiderSigmaL`:
  high-level and low-level power-of-two sampling thresholds (`main.tex:392, 410`).
* `Papers.arxiv_2405_05214.SpiderIndex`: full SPIDER index combining `SpiderRankIndex` with
  the 64-bit high-level and 16-bit low-level select arrays (`main.tex:383-424`).
* `Papers.arxiv_2405_05214.spiderRawPrediction`,
  `Papers.arxiv_2405_05214.spiderAdjustedPrediction`: Equation (1) prediction and `b < a`
  boundary-adjusted prediction (`main.tex:490, 507-510`).
* `Papers.arxiv_2405_05214.IsWellSpecified`: well-specified select query predicate
  (`main.tex:473-477`).
* `Papers.arxiv_2405_05214.spiderSelectQuery`: full SPIDER `Select(i)` query algorithm.

## Main results

* `Papers.arxiv_2405_05214.spiderSigmaH_eq_real_formula`,
  `Papers.arxiv_2405_05214.spiderSigmaL_eq_real_formula`,
  `Papers.arxiv_2405_05214.spiderSigmaL_density_threshold_fn3`: threshold formulas and the
  `0.99` factor threshold effect (`main.tex:392, 410-412`).
* `Papers.arxiv_2405_05214.spiderWellSpecified_bounds`,
  `Papers.arxiv_2405_05214.spiderPrediction_exact_of_uniform`: well-specified bracketing and
  exact prediction under uniform spacing (`main.tex:478-491`).
* `Papers.arxiv_2405_05214.spiderAdjustedPrediction_mem_range`: case-by-case proof that the
  adjusted prediction always lies in `[0, n - 1]` (`main.tex:510`).
* `Papers.arxiv_2405_05214.spiderAdjustedPrediction_adjacent_superblocks`: exact linear
  interpolation across adjacent superblocks when `b < a` (`main.tex:509`).
* `Papers.arxiv_2405_05214.spiderSelectQuery_eq_select`: end-to-end correctness of SPIDER
  `Select` (`main.tex:426-515`).
* `Papers.arxiv_2405_05214.spiderTotalExtraBits_le`: exact `7507 / 196416` (`≈ 3.822% < 3.83%`)
  asymptotic overhead plus `160` boundary bits (`main.tex:517-520`).
-/

public section

namespace Papers.arxiv_2405_05214

open Cslib

/-! ### 1. High-Level and Low-Level Sampling Thresholds (`main.tex:388-412`) -/

section SamplingThresholds

/-- High-level sampling threshold `σ_h = 2 ^ ⌈log₂(63488 * n₁ / n)⌉₊` for `n = 63488 * m`
(`main.tex:392`). Since `63488 * n₁ / (63488 * m) = n₁ / m`, this equals
`samplingThreshold n₁ m`. -/
@[expose] def spiderSigmaH (numSuperblocks n₁ : ℕ) : ℕ :=
  samplingThreshold n₁ numSuperblocks

/-- Low-level sampling threshold `σ_ℓ = 2 ^ ⌈log₂(4096 * 0.99 * n₁ / n)⌉₊` for `n = 63488 * m`
(`main.tex:410`). Since `4096 * (99 / 100) / 63488 = 99 / 1550`, this equals
`samplingThreshold (99 * n₁) (1550 * m)`. -/
@[expose] def spiderSigmaL (numSuperblocks n₁ : ℕ) : ℕ :=
  samplingThreshold (99 * n₁) (1550 * numSuperblocks)

/-- `spiderSigmaH` is always positive. -/
theorem spiderSigmaH_pos (numSuperblocks n₁ : ℕ) : 0 < spiderSigmaH numSuperblocks n₁ :=
  samplingThreshold_pos _ _

/-- `spiderSigmaL` is always positive. -/
theorem spiderSigmaL_pos (numSuperblocks n₁ : ℕ) : 0 < spiderSigmaL numSuperblocks n₁ :=
  samplingThreshold_pos _ _

/-- Exact agreement of `spiderSigmaH` with `2 ^ ⌈log₂(63488 * n₁ / n)⌉₊` (`main.tex:392`). -/
theorem spiderSigmaH_eq_real_formula {numSuperblocks n₁ : ℕ}
    (hm : 0 < numSuperblocks) (hn₁ : 0 < n₁) :
    spiderSigmaH numSuperblocks n₁ =
      2 ^ Nat.ceil (Real.logb 2 ((63488 * (n₁ : ℝ)) / (63488 * (numSuperblocks : ℝ)))) := by
  have hcancel : (63488 * (n₁ : ℝ)) / (63488 * (numSuperblocks : ℝ)) =
      (n₁ : ℝ) / (numSuperblocks : ℝ) := by
    field_simp
  rw [hcancel]
  exact samplingThreshold_eq_two_pow_ceil_logb hn₁ hm

/-- Exact agreement of `spiderSigmaL` with `2 ^ ⌈log₂(4096 * 0.99 * n₁ / n)⌉₊`
(`main.tex:410`). -/
theorem spiderSigmaL_eq_real_formula {numSuperblocks n₁ : ℕ}
    (hm : 0 < numSuperblocks) (hn₁ : 0 < n₁) :
    spiderSigmaL numSuperblocks n₁ =
      2 ^ Nat.ceil
        (Real.logb 2 ((4096 * (99 / 100 : ℝ) * (n₁ : ℝ)) / (63488 * (numSuperblocks : ℝ)))) := by
  have hratio : (4096 * (99 / 100 : ℝ) * (n₁ : ℝ)) / (63488 * (numSuperblocks : ℝ)) =
      ((99 * n₁ : ℕ) : ℝ) / ((1550 * numSuperblocks : ℕ) : ℝ) := by
    push_cast
    have hmR : (numSuperblocks : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
    ring
  rw [hratio]
  exact samplingThreshold_eq_two_pow_ceil_logb (by omega) (by omega)

/-- Exact power-of-two minimality of `spiderSigmaH` (`main.tex:393`):
`n₁ / 2 ^ k ≤ n / 63488 ↔ spiderSigmaH m n₁ ≤ 2 ^ k`. -/
theorem spiderSigmaH_le_two_pow_iff {numSuperblocks n₁ k : ℕ} (hm : 0 < numSuperblocks) :
    spiderSigmaH numSuperblocks n₁ ≤ 2 ^ k ↔ n₁ ≤ numSuperblocks * 2 ^ k :=
  samplingThreshold_le_two_pow_iff hm

/-- Exact power-of-two minimality of `spiderSigmaL` (`main.tex:412`):
`n₁ / 2 ^ k ≤ n / (0.99 * 4096) ↔ spiderSigmaL m n₁ ≤ 2 ^ k`. -/
theorem spiderSigmaL_le_two_pow_iff {numSuperblocks n₁ k : ℕ} (hm : 0 < numSuperblocks) :
    spiderSigmaL numSuperblocks n₁ ≤ 2 ^ k ↔
      (n₁ : ℚ) / (2 ^ k : ℚ) ≤ (63488 * numSuperblocks : ℚ) / ((99 / 100 : ℚ) * 4096) := by
  rw [spiderSigmaL, samplingThreshold_le_two_pow_iff (by omega : 0 < 1550 * numSuperblocks)]
  have hpow : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
  have hden : (0 : ℚ) < (99 / 100 : ℚ) * 4096 := by norm_num
  rw [div_le_div_iff₀ hpow hden]
  constructor
  · intro h
    have hq : ((99 * n₁ : ℕ) : ℚ) ≤ ((1550 * numSuperblocks * 2 ^ k : ℕ) : ℚ) :=
      Nat.cast_le.mpr h
    push_cast at hq
    linarith
  · intro h
    have hq : ((99 * n₁ : ℕ) : ℚ) ≤ ((1550 * numSuperblocks * 2 ^ k : ℕ) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hq

/-- Density threshold effect of the `0.99` factor (`main.tex:412`, fn. 3): whenever
`0.5 < n₁ / n ≤ 0.505`, `spiderSigmaL` stays at `2048` (sampling roughly `n / 4096` ones),
whereas omitting the `0.99` factor forces `σ_ℓ = 4096` (sampling only roughly `n / 8192` ones). -/
theorem spiderSigmaL_density_threshold_fn3 {numSuperblocks n₁ : ℕ}
    (hm : 0 < numSuperblocks)
    (hlo : (1 / 2 : ℚ) < (n₁ : ℚ) / (63488 * numSuperblocks : ℚ))
    (hhi : (n₁ : ℚ) / (63488 * numSuperblocks : ℚ) ≤ 505 / 1000) :
    spiderSigmaL numSuperblocks n₁ = 2048 ∧
      samplingThreshold (4096 * n₁) (63488 * numSuperblocks) = 4096 := by
  have hn_pos : (0 : ℚ) < (63488 * numSuperblocks : ℚ) := by positivity
  rw [lt_div_iff₀ hn_pos] at hlo
  rw [div_le_iff₀ hn_pos] at hhi
  have h1 : spiderSigmaL numSuperblocks n₁ ≤ 2 ^ 11 := by
    rw [spiderSigmaL, samplingThreshold_le_two_pow_iff (by omega : 0 < 1550 * numSuperblocks)]
    have hq : (99 * (n₁ : ℚ)) ≤ 1550 * (numSuperblocks : ℚ) * (2 ^ 11 : ℚ) := by linarith
    exact_mod_cast hq
  have h2 : ¬ (spiderSigmaL numSuperblocks n₁ ≤ 2 ^ 10) := by
    rw [spiderSigmaL, samplingThreshold_le_two_pow_iff (by omega : 0 < 1550 * numSuperblocks)]
    intro h
    have hq : (99 * (n₁ : ℚ)) ≤ 1550 * (numSuperblocks : ℚ) * (2 ^ 10 : ℚ) := by exact_mod_cast h
    linarith
  have hL_eq : spiderSigmaL numSuperblocks n₁ = 2048 := by
    obtain ⟨k, hk⟩ := samplingThreshold_isPow2 (99 * n₁) (1550 * numSuperblocks)
    change spiderSigmaL numSuperblocks n₁ = 2 ^ k at hk
    rw [hk] at h1 h2 ⊢
    have hk_le : k ≤ 11 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
    have hk_gt : 10 < k := by
      by_contra hle
      exact h2 ((Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mpr (Nat.le_of_not_lt hle))
    have hk11 : k = 11 := by omega
    rw [hk11]
    norm_num
  have h3 : samplingThreshold (4096 * n₁) (63488 * numSuperblocks) ≤ 2 ^ 12 := by
    rw [samplingThreshold_le_two_pow_iff (by omega : 0 < 63488 * numSuperblocks)]
    have hq : (4096 * (n₁ : ℚ)) ≤ 63488 * (numSuperblocks : ℚ) * (2 ^ 12 : ℚ) := by linarith
    exact_mod_cast hq
  have h4 : ¬ (samplingThreshold (4096 * n₁) (63488 * numSuperblocks) ≤ 2 ^ 11) := by
    rw [samplingThreshold_le_two_pow_iff (by omega : 0 < 63488 * numSuperblocks)]
    intro h
    have hq : (4096 * (n₁ : ℚ)) ≤ 63488 * (numSuperblocks : ℚ) * (2 ^ 11 : ℚ) := by
      exact_mod_cast h
    linarith
  have hNo99_eq : samplingThreshold (4096 * n₁) (63488 * numSuperblocks) = 4096 := by
    obtain ⟨k, hk⟩ := samplingThreshold_isPow2 (4096 * n₁) (63488 * numSuperblocks)
    rw [hk] at h3 h4 ⊢
    have hk_le : k ≤ 12 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h3
    have hk_gt : 11 < k := by
      by_contra hle
      exact h4 ((Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mpr (Nat.le_of_not_lt hle))
    have hk12 : k = 12 := by omega
    rw [hk12]
    norm_num
  exact ⟨hL_eq, hNo99_eq⟩

end SamplingThresholds

/-! ### 2. Full SPIDER Index Structure and Construction (`main.tex:383-424`) -/

/-- The full SPIDER data structure (`main.tex:383-424`): combines the interleaved rank index
(`SpiderRankIndex`) with the 64-bit high-level select array and 16-bit low-level select array. -/
@[ext] structure SpiderIndex (numSuperblocks : ℕ) where
  /-- Interleaved SPIDER rank data structure (`rankArray` + `modifiedBitVector`). -/
  rankIndex : SpiderRankIndex numSuperblocks
  /-- Total number of `1`-bits `n₁ = Rank(n - 1) = weight V` (`main.tex:423`). -/
  totalOnes : ℕ
  /-- High-level sampling threshold `σ_h` (`main.tex:392`). -/
  sigmaH : ℕ
  /-- Low-level sampling threshold `σ_ℓ` (`main.tex:410`). -/
  sigmaL : ℕ
  /-- High-level select array of `⌊(n₁ - 1) / σ_h⌋ + 2` 64-bit entries: entry `k` stores the
  nearest superblock boundary `⌊Select(k * σ_h + 1) / 63488 + 1/2⌋`, and the final entry stores
  `numSuperblocks - 1` (`main.tex:397-403`). -/
  highSelectArray : List ℕ
  /-- Low-level select array of `⌊(n₁ - 1) / σ_ℓ⌋ + 2` 16-bit entries: entry `0` stores `0`,
  entry `k` (`1 ≤ k ≤ ⌊(n₁ - 1) / σ_ℓ⌋`) stores the superblock offset `Select(σ_ℓ * k) % 63488`,
  and the final entry stores `Select(n₁) % 63488` (`main.tex:406-418`). -/
  lowSelectArray : List ℕ

/-- Nearest superblock boundary to slot `s'`: `⌊s' / 63488 + 1/2⌋ = (s' + 31744) / 63488`
(`main.tex:397`). -/
@[expose] def nearestSuperblock (s' : ℕ) : ℕ :=
  (s' + 31744) / 63488

/-- Superblock offset of slot `s'`: `s' - 63488 * ⌊s' / 63488⌋ = s' % 63488` (`main.tex:406`). -/
@[expose] def superblockOffset (s' : ℕ) : ℕ :=
  s' % 63488

/-- `nearestSuperblock` equals `⌊(s' : ℚ) / 63488 + 1 / 2⌋₊` (`main.tex:397`). -/
theorem nearestSuperblock_eq_floor (s' : ℕ) :
    nearestSuperblock s' = Nat.floor ((s' : ℚ) / 63488 + 1 / 2) := by
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  unfold nearestSuperblock
  have hdiv := Nat.div_add_mod (s' + 31744) 63488
  have hmod := Nat.mod_lt (s' + 31744) (by omega : 0 < 63488)
  have hq : ((63488 * ((s' + 31744) / 63488) + (s' + 31744) % 63488 : ℕ) : ℚ) =
      ((s' + 31744 : ℕ) : ℚ) := by
    exact_mod_cast hdiv
  have hqm : (((s' + 31744) % 63488 : ℕ) : ℚ) < 63488 := Nat.cast_lt.mpr hmod
  have hqm0 : (0 : ℚ) ≤ (((s' + 31744) % 63488 : ℕ) : ℚ) := Nat.cast_nonneg _
  push_cast at hq
  constructor <;> linarith

/-- `superblockOffset` equals `s' - 63488 * (s' / 63488)` (`main.tex:406`). -/
theorem superblockOffset_eq_sub (s' : ℕ) :
    superblockOffset s' = s' - 63488 * (s' / 63488) := by
  unfold superblockOffset
  have := Nat.div_add_mod s' 63488
  omega

/-- Build the full SPIDER data structure from `V : BitString (63488 * numSuperblocks)`
(`main.tex:383-424`). -/
def SpiderIndex.build {numSuperblocks : ℕ} (V : BitString (63488 * numSuperblocks)) :
    SpiderIndex numSuperblocks :=
  let n₁ := BitString.weight V
  let σH := spiderSigmaH numSuperblocks n₁
  let σL := spiderSigmaL numSuperblocks n₁
  { rankIndex := SpiderRankIndex.build V
    totalOnes := n₁
    sigmaH := σH
    sigmaL := σL
    highSelectArray :=
      if h : 0 < n₁ then
        List.ofFn fun k : Fin ((n₁ - 1) / σH + 2) ↦
          if hk : k.val ≤ (n₁ - 1) / σH then
            nearestSuperblock
              (select V (k.val * σH + 1) (by omega) (by
                have hmul : k.val * σH ≤ n₁ - 1 := by
                  rw [Nat.mul_comm]
                  exact (Nat.mul_le_mul_left σH hk).trans (Nat.mul_div_le (n₁ - 1) σH)
                omega)).val
          else
            numSuperblocks - 1
      else
        []
    lowSelectArray :=
      if h : 0 < n₁ then
        List.ofFn fun k : Fin ((n₁ - 1) / σL + 2) ↦
          if hk0 : k.val = 0 then
            0
          else if hk : k.val ≤ (n₁ - 1) / σL then
            superblockOffset
              (select V (σL * k.val) (by
                have hpos := spiderSigmaL_pos numSuperblocks n₁
                have hk1 : 1 ≤ k.val := by omega
                exact Nat.mul_pos hpos hk1) (by
                have hmul : σL * k.val ≤ n₁ - 1 :=
                  (Nat.mul_le_mul_left σL hk).trans (Nat.mul_div_le (n₁ - 1) σL)
                omega)).val
          else
            superblockOffset (select V n₁ h le_rfl).val
      else
        [] }

/-- Field projection: `(SpiderIndex.build V).rankIndex = SpiderRankIndex.build V`. -/
@[simp] theorem SpiderIndex.build_rankIndex {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) :
    (SpiderIndex.build V).rankIndex = SpiderRankIndex.build V := by
  unfold SpiderIndex.build
  rfl

/-- Field projection: `(SpiderIndex.build V).totalOnes = BitString.weight V`. -/
@[simp] theorem SpiderIndex.build_totalOnes {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) :
    (SpiderIndex.build V).totalOnes = BitString.weight V := by
  unfold SpiderIndex.build
  rfl

/-- Field projection: `(SpiderIndex.build V).sigmaH = spiderSigmaH m (weight V)`. -/
@[simp] theorem SpiderIndex.build_sigmaH {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) :
    (SpiderIndex.build V).sigmaH = spiderSigmaH numSuperblocks (BitString.weight V) := by
  unfold SpiderIndex.build
  rfl

/-- Field projection: `(SpiderIndex.build V).sigmaL = spiderSigmaL m (weight V)`. -/
@[simp] theorem SpiderIndex.build_sigmaL {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) :
    (SpiderIndex.build V).sigmaL = spiderSigmaL numSuperblocks (BitString.weight V) := by
  unfold SpiderIndex.build
  rfl

/-- Length bound on `highSelectArray`: at most `n / 63488 + 2 = numSuperblocks + 2` entries
(`main.tex:390, 393, 402`). -/
theorem spiderHighSelectArray_length_le {numSuperblocks : ℕ} (hm : 0 < numSuperblocks)
    (V : BitString (63488 * numSuperblocks)) :
    (SpiderIndex.build V).highSelectArray.length ≤ numSuperblocks + 2 := by
  unfold SpiderIndex.build
  dsimp only
  split_ifs with h
  · rw [List.length_ofFn]
    have hmul : BitString.weight V ≤
        spiderSigmaH numSuperblocks (BitString.weight V) * numSuperblocks := by
      calc BitString.weight V
        _ ≤ numSuperblocks * spiderSigmaH numSuperblocks (BitString.weight V) :=
          le_mul_samplingThreshold hm
        _ = spiderSigmaH numSuperblocks (BitString.weight V) * numSuperblocks :=
          Nat.mul_comm _ _
    have hmul' : BitString.weight V - 1 ≤
        spiderSigmaH numSuperblocks (BitString.weight V) * numSuperblocks +
          (spiderSigmaH numSuperblocks (BitString.weight V) - 1) := by
      omega
    have hdiv : (BitString.weight V - 1) / spiderSigmaH numSuperblocks (BitString.weight V) ≤
        numSuperblocks :=
      (Nat.div_le_iff_le_mul_add_pred (spiderSigmaH_pos _ _)).mpr hmul'
    omega
  · simp

/-- Length bound on `lowSelectArray`: at most `n / (0.99 * 4096) + 2` entries
(`main.tex:411-412`). -/
theorem spiderLowSelectArray_length_le {numSuperblocks : ℕ} (hm : 0 < numSuperblocks)
    (V : BitString (63488 * numSuperblocks)) :
    ((SpiderIndex.build V).lowSelectArray.length : ℚ) ≤
      (63488 * numSuperblocks : ℚ) / ((99 / 100 : ℚ) * 4096) + 2 := by
  unfold SpiderIndex.build
  dsimp only
  split_ifs with h
  · rw [List.length_ofFn]
    set n₁ := BitString.weight V
    set σL := spiderSigmaL numSuperblocks n₁
    have hσL_pos : (0 : ℚ) < (σL : ℚ) := Nat.cast_pos.mpr (spiderSigmaL_pos _ _)
    have hle_div : (((n₁ - 1) / σL : ℕ) : ℚ) ≤ (n₁ : ℚ) / (σL : ℚ) := by
      rw [le_div_iff₀ hσL_pos]
      have h1 : (n₁ - 1) / σL * σL ≤ n₁ - 1 := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (n₁ - 1) σL
      have h2 : (n₁ - 1) / σL * σL ≤ n₁ := h1.trans (Nat.sub_le n₁ 1)
      exact_mod_cast h2
    have hbound : (n₁ : ℚ) / (σL : ℚ) ≤
        (63488 * numSuperblocks : ℚ) / ((99 / 100 : ℚ) * 4096) := by
      obtain ⟨k, hk⟩ := samplingThreshold_isPow2 (99 * n₁) (1550 * numSuperblocks)
      change σL = 2 ^ k at hk
      have hiff := (spiderSigmaL_le_two_pow_iff (n₁ := n₁) (k := k) hm).mp hk.le
      simpa only [hk, Nat.cast_pow, Nat.cast_ofNat] using hiff
    push_cast
    linarith
  · simp only [List.length_nil, Nat.cast_zero]
    positivity

/-- Every entry of `lowSelectArray` is `< 63488 < 2 ^ 16` and hence fits in 16 bits
(`main.tex:418`). -/
theorem spiderLowSelectArray_lt_superblock {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {x : ℕ}
    (hx : x ∈ (SpiderIndex.build V).lowSelectArray) :
    x < 63488 ∧ x < 2 ^ 16 := by
  unfold SpiderIndex.build at hx
  dsimp only at hx
  split_ifs at hx with h
  · rw [List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    split_ifs
    · exact ⟨by norm_num, by norm_num⟩
    · refine ⟨Nat.mod_lt _ (by omega), Nat.lt_trans (Nat.mod_lt _ (by omega)) (by norm_num)⟩
    · refine ⟨Nat.mod_lt _ (by omega), Nat.lt_trans (Nat.mod_lt _ (by omega)) (by norm_num)⟩
  · cases hx

/-! ### 3. Superblock Search (`main.tex:427-431`) -/

/-- Extended SPIDER rank array with sentinel `totalOnes` at index `numSuperblocks`. -/
def spiderRankBound {numSuperblocks : ℕ} (idx : SpiderIndex numSuperblocks) (k : ℕ) : ℕ :=
  if hk : k < numSuperblocks then idx.rankIndex.rankArray ⟨k, hk⟩ else idx.totalOnes

/-- SPIDER superblock search (`main.tex:427-431`): starts from the high-level select guess
`highSelectArray[(i - 1) / σ_h]` and runs a bidirectional linear scan over `rankArray`. -/
def spiderFindSuperblock {numSuperblocks : ℕ} (idx : SpiderIndex numSuperblocks) (i : ℕ) : ℕ :=
  let s₀ := idx.highSelectArray.getD ((i - 1) / idx.sigmaH) 0
  blockScan (spiderRankBound idx) numSuperblocks i s₀

/-- Nearest superblock boundary of any slot `< 63488 * m` is at most `m`. -/
private theorem nearestSuperblock_le {s' m : ℕ} (hs : s' < 63488 * m) :
    nearestSuperblock s' ≤ m := by
  unfold nearestSuperblock
  omega

/-- Every entry of `highSelectArray` is at most `numSuperblocks`. -/
private theorem spiderHighSelect_getD_le {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) (k : ℕ) :
    (SpiderIndex.build V).highSelectArray.getD k 0 ≤ numSuperblocks := by
  unfold SpiderIndex.build
  dsimp only
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD]
    by_cases hk :
        k < (BitString.weight V - 1) / spiderSigmaH numSuperblocks (BitString.weight V) + 2
    · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk), Option.getD_some,
        List.getElem_ofFn]
      split_ifs
      · exact nearestSuperblock_le (Fin.isLt _)
      · omega
    · rw [List.getElem?_eq_none (by rw [List.length_ofFn]; omega), Option.getD_none]
      exact Nat.zero_le _
  · simp

/-- Evaluation of `spiderRankBound` on `SpiderIndex.build V` at `k ≤ numSuperblocks`. -/
private theorem spiderRankBound_build_eq {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {k : ℕ} (hk : k ≤ numSuperblocks) :
    spiderRankBound (SpiderIndex.build V) k = rankBefore V (63488 * k) := by
  unfold spiderRankBound
  by_cases hlt : k < numSuperblocks
  · simp only [hlt, ↓reduceDIte, SpiderIndex.build_rankIndex]
    exact spiderRankIndex_rankArray_apply V ⟨k, hlt⟩
  · have heq : k = numSuperblocks := by omega
    subst heq
    simp only [lt_self_iff_false, ↓reduceDIte, SpiderIndex.build_totalOnes, rankBefore_self]

/-- Correctness of SPIDER superblock search: for all `1 ≤ i ≤ weight V`, `spiderFindSuperblock`
returns the exact superblock `Select(i) / 63488` (`main.tex:427-431`). -/
theorem spiderFindSuperblock_eq {numSuperblocks : ℕ} (V : BitString (63488 * numSuperblocks))
    {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    spiderFindSuperblock (SpiderIndex.build V) i = (select V i h1 hi).val / 63488 := by
  unfold spiderFindSuperblock
  set V' : BitString (numSuperblocks * 63488) := V ∘ Fin.cast (Nat.mul_comm numSuperblocks 63488)
  have hw' : i ≤ BitString.weight V' := by
    rw [weight_comp_finCast]
    exact hi
  have hR : ∀ k ≤ numSuperblocks,
      spiderRankBound (SpiderIndex.build V) k = rankBefore V' (63488 * k) := by
    intro k hk
    rw [rankBefore_comp_finCast]
    exact spiderRankBound_build_eq V hk
  have hb0 : (SpiderIndex.build V).highSelectArray.getD ((i - 1) / (SpiderIndex.build V).sigmaH) 0 ≤
      numSuperblocks :=
    spiderHighSelect_getD_le V _
  rw [blockScan_eq_select_div (M := numSuperblocks) (B := 63488) V' hR (by omega) h1 hw' hb0,
    select_comp_finCast_val]

/-! ### 4. Prediction Formula (Equation 1), Well-Specified Queries, and `b < a` Adjustment
(`main.tex:433-511`) -/

/-- Unadjusted SPIDER linear prediction formula (Equation 1, `main.tex:490`):
`p = 63488 * s + a + ((b - a) / σ_ℓ) * (i - σ_ℓ * ℓ)`. -/
@[expose] def spiderRawPrediction (s σL ℓ i a b : ℕ) : ℚ :=
  (63488 * s + a : ℚ) + ((b : ℚ) - (a : ℚ)) / (σL : ℚ) * ((i : ℚ) - (σL * ℓ : ℚ))

/-- SPIDER boundary-adjusted prediction `p'` (`main.tex:507-510`): when `b < a`, if
`rankArray[s] ≥ σ_ℓ * ℓ` we replace `a` with `a' = a - 63488`; otherwise we replace `b` with
`b' = b + 63488`. -/
@[expose] def spiderAdjustedPrediction (s rS σL ℓ i a b : ℕ) : ℚ :=
  if b < a then
    if σL * ℓ ≤ rS then
      let a' : ℚ := (a : ℚ) - 63488
      (63488 * s : ℚ) + a' + ((b : ℚ) - a') / (σL : ℚ) * ((i : ℚ) - (σL * ℓ : ℚ))
    else
      let b' : ℚ := (b : ℚ) + 63488
      (63488 * s + a : ℚ) + (b' - (a : ℚ)) / (σL : ℚ) * ((i : ℚ) - (σL * ℓ : ℚ))
  else
    spiderRawPrediction s σL ℓ i a b

/-- Evaluation of `spiderAdjustedPrediction` in the `b < a` and `σ_ℓ * ℓ ≤ rS` branch
(`a' = a - 63488`, `main.tex:507`). -/
theorem spiderAdjustedPrediction_of_lt_of_le {s rS σL ℓ i a b : ℕ}
    (hba : b < a) (hle : σL * ℓ ≤ rS) :
    spiderAdjustedPrediction s rS σL ℓ i a b =
      (63488 * s : ℚ) + ((a : ℚ) - 63488) +
        ((b : ℚ) - ((a : ℚ) - 63488)) / (σL : ℚ) * ((i : ℚ) - (σL * ℓ : ℚ)) := by
  unfold spiderAdjustedPrediction
  simp only [hba, hle, ↓reduceIte]

/-- Exact lookup of entry `0` in `lowSelectArray` (`0`). -/
private theorem lowSelect_getD_zero {numSuperblocks : ℕ} (V : BitString (63488 * numSuperblocks)) :
    (SpiderIndex.build V).lowSelectArray.getD 0 0 = 0 := by
  unfold SpiderIndex.build
  dsimp only
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact Nat.zero_lt_succ _),
      Option.getD_some, List.getElem_ofFn]
    simp
  · simp

/-- Exact lookup of the lower endpoint `a = lowSelectArray[ℓ]` for `ℓ = (i - 1) / σ_ℓ > 0`. -/
theorem lowSelect_getD_lo_pos {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V)
    (hℓ : 0 < (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) :
    (SpiderIndex.build V).lowSelectArray.getD
        ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) 0 =
      superblockOffset
        (select V
          (spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
          (Nat.mul_pos (spiderSigmaL_pos _ _) hℓ)
          (by
            have hmul := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
            omega)).val := by
  have hn₁ : 0 < BitString.weight V := by omega
  have hℓ_le : (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) ≤
      (BitString.weight V - 1) / spiderSigmaL numSuperblocks (BitString.weight V) :=
    Nat.div_le_div_right (by omega)
  unfold SpiderIndex.build
  dsimp only
  simp only [hn₁, ↓reduceDIte]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
    Option.getD_some, List.getElem_ofFn]
  have hne : (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) ≠ 0 := hℓ.ne'
  simp only [hne, hℓ_le, ↓reduceDIte]

/-- Exact lookup of the upper endpoint `b = lowSelectArray[ℓ + 1]` for `ℓ = (i - 1) / σ_ℓ`. -/
theorem lowSelect_getD_hi {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    (SpiderIndex.build V).lowSelectArray.getD
        ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) 0 =
      superblockOffset
        (select V
          (min (spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1)) (BitString.weight V))
          (le_min (Nat.mul_pos (spiderSigmaL_pos _ _) (Nat.succ_pos _)) (by omega))
          (min_le_right _ _)).val := by
  have hn₁ : 0 < BitString.weight V := by omega
  have hpos := spiderSigmaL_pos numSuperblocks (BitString.weight V)
  have hℓ_le : (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) ≤
      (BitString.weight V - 1) / spiderSigmaL numSuperblocks (BitString.weight V) :=
    Nat.div_le_div_right (by omega)
  unfold SpiderIndex.build
  dsimp only
  simp only [hn₁, ↓reduceDIte]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
    Option.getD_some, List.getElem_ofFn]
  have hne : (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1 ≠ 0 :=
    Nat.succ_ne_zero _
  simp only [hne, ↓reduceDIte]
  split_ifs with hkle
  · have hmin_eq :
        min (spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1)) (BitString.weight V) =
        spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) := by
      have hmul : spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) ≤
          BitString.weight V - 1 :=
        (Nat.mul_le_mul_left _ hkle).trans (Nat.mul_div_le _ _)
      exact min_eq_left (by omega)
    congr 1
    exact congrArg Fin.val (select_congr rfl hmin_eq.symm _ _ _ _)
  · have hmin_eq :
        min (spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1)) (BitString.weight V) =
        BitString.weight V := by
      have hgt : (BitString.weight V - 1) / spiderSigmaL numSuperblocks (BitString.weight V) <
          (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1 := Nat.lt_of_not_ge hkle
      have hdiv := Nat.div_add_mod (BitString.weight V - 1)
        (spiderSigmaL numSuperblocks (BitString.weight V))
      have hmod := Nat.mod_lt (BitString.weight V - 1) hpos
      have hge : BitString.weight V ≤ spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) := by
        have hmul := Nat.mul_le_mul_left (spiderSigmaL numSuperblocks (BitString.weight V))
          (Nat.succ_le_of_lt hgt)
        rw [Nat.mul_succ] at hmul
        omega
      exact min_eq_right hge
    congr 1
    exact congrArg Fin.val (select_congr rfl hmin_eq.symm _ _ _ _)

/-- Helper: for any convex weight `t ∈ [0, 1]`, `u + (v - u) * t` lies between `min u v` and
`max u v`. -/
private theorem linear_interp_bounds {u v t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min u v ≤ u + (v - u) * t ∧ u + (v - u) * t ≤ max u v := by
  have hrew : u + (v - u) * t = (1 - t) * u + t * v := by ring
  rw [hrew]
  have h1t : 0 ≤ 1 - t := by linarith
  constructor
  · calc min u v = (1 - t) * min u v + t * min u v := by ring
      _ ≤ (1 - t) * u + t * v := by
          gcongr
          · exact min_le_left u v
          · exact min_le_right u v
  · calc (1 - t) * u + t * v ≤ (1 - t) * max u v + t * max u v := by
          gcongr
          · exact le_max_left u v
          · exact le_max_right u v
      _ = max u v := by ring

/-- Helper: for `ℓ = (i - 1) / σL`, `1 ≤ i`, and `0 < σL`, the interpolation fraction
`t = (i - σL * ℓ) / σL` satisfies `0 < t ≤ 1`. -/
private theorem interp_weight_bounds {σL i : ℕ} (hσ : 0 < σL) (h1 : 1 ≤ i) :
    (0 : ℚ) < ((i : ℚ) - ((σL * ((i - 1) / σL) : ℕ) : ℚ)) / (σL : ℚ) ∧
      ((i : ℚ) - ((σL * ((i - 1) / σL) : ℕ) : ℚ)) / (σL : ℚ) ≤ 1 := by
  have hdiv := Nat.div_add_mod (i - 1) σL
  have hmod := Nat.mod_lt (i - 1) hσ
  have hσq : (0 : ℚ) < (σL : ℚ) := Nat.cast_pos.mpr hσ
  have hlo_nat : σL * ((i - 1) / σL) < i := by omega
  have hhi_nat : i ≤ σL * ((i - 1) / σL) + σL := by omega
  have hlo : ((σL * ((i - 1) / σL) : ℕ) : ℚ) < (i : ℚ) := Nat.cast_lt.mpr hlo_nat
  have hhi : (i : ℚ) ≤ ((σL * ((i - 1) / σL) + σL : ℕ) : ℚ) := Nat.cast_le.mpr hhi_nat
  rw [Nat.cast_add] at hhi
  constructor
  · exact div_pos (by linarith) hσq
  · rw [div_le_one hσq]
    linarith

/-- In exact rational arithmetic, the unadjusted Equation (1) prediction always remains inside
superblock `s` (i.e. `[63488 * s, 63488 * (s + 1) - 1]`), even when `b < a`. -/
theorem spiderRawPrediction_mem_superblock {s σL i a b : ℕ}
    (hσ : 0 < σL) (h1 : 1 ≤ i) (ha : a < 63488) (hb : b < 63488) :
    (63488 * s : ℚ) ≤ spiderRawPrediction s σL ((i - 1) / σL) i a b ∧
      spiderRawPrediction s σL ((i - 1) / σL) i a b ≤ (63488 * (s + 1) - 1 : ℚ) := by
  unfold spiderRawPrediction
  set ℓ : ℕ := (i - 1) / σL
  set t : ℚ := ((i : ℚ) - ((σL * ℓ : ℕ) : ℚ)) / (σL : ℚ)
  have ht : (0 : ℚ) < t ∧ t ≤ 1 := interp_weight_bounds hσ h1
  have hrew : (63488 * s + a : ℚ) + ((b : ℚ) - (a : ℚ)) / (σL : ℚ) * ((i : ℚ) - (σL * ℓ : ℚ)) =
      (63488 * s : ℚ) + ((a : ℚ) + ((b : ℚ) - (a : ℚ)) * t) := by
    dsimp only [t]
    push_cast
    ring
  rw [hrew]
  have hbounds := linear_interp_bounds (u := (a : ℚ)) (v := (b : ℚ)) ht.1.le ht.2
  have ha0 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have hb0 : (0 : ℚ) ≤ (b : ℚ) := Nat.cast_nonneg b
  have ha_le : (a : ℚ) ≤ 63487 := by exact_mod_cast Nat.le_pred_of_lt ha
  have hb_le : (b : ℚ) ≤ 63487 := by exact_mod_cast Nat.le_pred_of_lt hb
  have hmin : (0 : ℚ) ≤ min (a : ℚ) (b : ℚ) := le_min ha0 hb0
  have hmax : max (a : ℚ) (b : ℚ) ≤ 63487 := max_le ha_le hb_le
  constructor <;> linarith

/-- Well-specified query predicate (`main.tex:473-477`): `i` is well-specified when superblock
`s = Select(i) / 63488` contains both low-level endpoints `Select(σ_ℓ * ℓ)` (or slot `0` when
`ℓ = 0`) and `Select(min (σ_ℓ * (ℓ + 1)) n₁)`. -/
@[expose] def IsWellSpecified {numSuperblocks : ℕ} (V : BitString (63488 * numSuperblocks))
    (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) : Prop :=
  let σL := spiderSigmaL numSuperblocks (BitString.weight V)
  let ℓ := (i - 1) / σL
  let s := (select V i h1 hi).val / 63488
  let jHi := min (σL * (ℓ + 1)) (BitString.weight V)
  (if hℓ : 0 < ℓ then
      (select V (σL * ℓ) (Nat.mul_pos (spiderSigmaL_pos _ _) hℓ)
        (by
          have hmul : σL * ℓ ≤ i - 1 := Nat.mul_div_le (i - 1) σL
          omega)).val / 63488 = s
    else
      s = 0) ∧
    (select V jHi
      (le_min (Nat.mul_pos (spiderSigmaL_pos _ _) (Nat.succ_pos ℓ)) (by omega))
      (min_le_right _ _)).val / 63488 = s

/-- Constructor for `IsWellSpecified` when `ℓ = (i - 1) / σ_ℓ > 0` (`main.tex:473-477`). -/
theorem isWellSpecified_of_pos {numSuperblocks : ℕ} (V : BitString (63488 * numSuperblocks))
    {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V)
    (hℓ : 0 < (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V))
    (hlo :
      (select V
        (spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
        (Nat.mul_pos (spiderSigmaL_pos _ _) hℓ)
        (by
          have hmul := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
          omega)).val / 63488 = (select V i h1 hi).val / 63488)
    (hhi :
      (select V
        (min (spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1))
          (BitString.weight V))
        (le_min (Nat.mul_pos (spiderSigmaL_pos _ _) (Nat.succ_pos _)) (by omega))
        (min_le_right _ _)).val / 63488 = (select V i h1 hi).val / 63488) :
    IsWellSpecified V i h1 hi := by
  unfold IsWellSpecified
  dsimp only
  exact ⟨by simp only [hℓ, ↓reduceDIte]; exact hlo, hhi⟩

/-- If `i` is well-specified, then `a ≤ b` and `63488 * s + a ≤ Select(i) ≤ 63488 * s + b`
(`main.tex:478`). -/
theorem spiderWellSpecified_bounds {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V)
    (hws : IsWellSpecified V i h1 hi) :
    let idx := SpiderIndex.build V
    let s := (select V i h1 hi).val / 63488
    let ℓ := (i - 1) / idx.sigmaL
    let a := idx.lowSelectArray.getD ℓ 0
    let b := idx.lowSelectArray.getD (ℓ + 1) 0
    a ≤ b ∧ 63488 * s + a ≤ (select V i h1 hi).val ∧
      (select V i h1 hi).val ≤ 63488 * s + b := by
  dsimp only
  rw [SpiderIndex.build_sigmaL]
  rcases hws with ⟨hlo_s, hhi_s⟩
  have hpos := spiderSigmaL_pos numSuperblocks (BitString.weight V)
  have hjHi_ge : i ≤ min (spiderSigmaL numSuperblocks (BitString.weight V) *
      ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1)) (BitString.weight V) := by
    have hdiv := Nat.div_add_mod (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
    have hmod := Nat.mod_lt (i - 1) hpos
    exact le_min (by rw [Nat.mul_add, Nat.mul_one]; omega) hi
  have hjHi_pos : 1 ≤ min (spiderSigmaL numSuperblocks (BitString.weight V) *
      ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1)) (BitString.weight V) :=
    le_trans h1 hjHi_ge
  have hb_val := lowSelect_getD_hi V h1 hi
  have hsel_hi_decomp :
      63488 * ((select V i h1 hi).val / 63488) +
        (SpiderIndex.build V).lowSelectArray.getD
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) 0 =
        (select V (min (spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1))
            (BitString.weight V)) hjHi_pos (min_le_right _ _)).val := by
    rw [hb_val, superblockOffset]
    have hdiv := Nat.div_add_mod (select V (min (spiderSigmaL numSuperblocks (BitString.weight V) *
        ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1))
        (BitString.weight V)) hjHi_pos (min_le_right _ _)).val 63488
    rw [hhi_s] at hdiv
    exact hdiv
  have hsel_le_hi : (select V i h1 hi).val ≤
      63488 * ((select V i h1 hi).val / 63488) +
        (SpiderIndex.build V).lowSelectArray.getD
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) 0 := by
    rw [hsel_hi_decomp]
    exact select_mono V h1 hi hjHi_pos (min_le_right _ _) hjHi_ge
  have hlo_le_sel :
      63488 * ((select V i h1 hi).val / 63488) +
        (SpiderIndex.build V).lowSelectArray.getD
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) 0 ≤
        (select V i h1 hi).val := by
    by_cases hℓ0 : (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) = 0
    · rw [hℓ0, lowSelect_getD_zero]
      have hs0 : (select V i h1 hi).val / 63488 = 0 := by
        simpa only [hℓ0, lt_self_iff_false, ↓reduceDIte] using hlo_s
      rw [hs0]
      simp
    · have hℓpos : 0 < (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) :=
        Nat.pos_of_ne_zero hℓ0
      rw [lowSelect_getD_lo_pos V h1 hi hℓpos, superblockOffset]
      have hlo_s' :
          (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
              ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
            (Nat.mul_pos hpos hℓpos)
            (by
              have hmul := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
              omega)).val / 63488 = (select V i h1 hi).val / 63488 := by
        simpa only [hℓpos, ↓reduceDIte] using hlo_s
      have hdiv := Nat.div_add_mod
        (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
          (Nat.mul_pos hpos hℓpos)
          (by
            have hmul := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
            omega)).val 63488
      rw [hlo_s'] at hdiv
      rw [hdiv]
      have hmul := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
      exact select_mono V (Nat.mul_pos hpos hℓpos) (by omega) h1 hi (by omega)
  exact ⟨by omega, hlo_le_sel, hsel_le_hi⟩

/-- Under a well-specified query with evenly spaced `1`-bits, `spiderAdjustedPrediction` equals
`Select(i)` identically (`main.tex:480-491`). -/
theorem spiderPrediction_exact_of_uniform {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V)
    (hws : IsWellSpecified V i h1 hi)
    (hunif :
      let idx := SpiderIndex.build V
      let s := (select V i h1 hi).val / 63488
      let ℓ := (i - 1) / idx.sigmaL
      let a := idx.lowSelectArray.getD ℓ 0
      let b := idx.lowSelectArray.getD (ℓ + 1) 0
      ((select V i h1 hi).val : ℚ) =
        (63488 * s + a : ℚ) + ((b : ℚ) - (a : ℚ)) / (idx.sigmaL : ℚ) *
          ((i : ℚ) - (idx.sigmaL * ℓ : ℚ))) :
    let idx := SpiderIndex.build V
    let s := spiderFindSuperblock idx i
    let rS := spiderRankBound idx s
    let ℓ := (i - 1) / idx.sigmaL
    let a := idx.lowSelectArray.getD ℓ 0
    let b := idx.lowSelectArray.getD (ℓ + 1) 0
    spiderAdjustedPrediction s rS idx.sigmaL ℓ i a b = ((select V i h1 hi).val : ℚ) := by
  dsimp only
  have hs_eq : spiderFindSuperblock (SpiderIndex.build V) i = (select V i h1 hi).val / 63488 :=
    spiderFindSuperblock_eq V h1 hi
  rw [hs_eq]
  have hab := (spiderWellSpecified_bounds V h1 hi hws).1
  unfold spiderAdjustedPrediction
  have hnot : ¬ ((SpiderIndex.build V).lowSelectArray.getD
      ((i - 1) / (SpiderIndex.build V).sigmaL + 1) 0 <
      (SpiderIndex.build V).lowSelectArray.getD
      ((i - 1) / (SpiderIndex.build V).sigmaL) 0) := Nat.not_lt.mpr hab
  simp only [hnot, ↓reduceIte]
  exact hunif.symm

/-- Case-by-case range theorem (`main.tex:510`): with the `b < a` boundary adjustment, SPIDER's
predicted position `p'` ALWAYS lies in `[0, n - 1]`. -/
theorem spiderAdjustedPrediction_mem_range {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    let idx := SpiderIndex.build V
    let s := spiderFindSuperblock idx i
    let rS := spiderRankBound idx s
    let ℓ := (i - 1) / idx.sigmaL
    let a := idx.lowSelectArray.getD ℓ 0
    let b := idx.lowSelectArray.getD (ℓ + 1) 0
    (0 : ℚ) ≤ spiderAdjustedPrediction s rS idx.sigmaL ℓ i a b ∧
      spiderAdjustedPrediction s rS idx.sigmaL ℓ i a b ≤ (63488 * numSuperblocks - 1 : ℚ) := by
  dsimp only
  rw [spiderFindSuperblock_eq V h1 hi, SpiderIndex.build_sigmaL]
  have hσ_pos : 0 < spiderSigmaL numSuperblocks (BitString.weight V) := spiderSigmaL_pos _ _
  have hs_lt : (select V i h1 hi).val / 63488 < numSuperblocks :=
    Nat.div_lt_of_lt_mul (select V i h1 hi).isLt
  have ha_lt : (SpiderIndex.build V).lowSelectArray.getD
      ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) 0 < 63488 := by
    by_cases hℓ0 : (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) = 0
    · rw [hℓ0, lowSelect_getD_zero]
      norm_num
    · rw [lowSelect_getD_lo_pos V h1 hi (Nat.pos_of_ne_zero hℓ0)]
      exact Nat.mod_lt _ (by omega)
  have hb_lt : (SpiderIndex.build V).lowSelectArray.getD
      ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) 0 < 63488 := by
    rw [lowSelect_getD_hi V h1 hi]
    exact Nat.mod_lt _ (by omega)
  have ha_q0 : (0 : ℚ) ≤ ((SpiderIndex.build V).lowSelectArray.getD
      ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) 0 : ℚ) := Nat.cast_nonneg _
  have hb_q0 : (0 : ℚ) ≤ ((SpiderIndex.build V).lowSelectArray.getD
      ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) 0 : ℚ) := Nat.cast_nonneg _
  have ha_qle : ((SpiderIndex.build V).lowSelectArray.getD
      ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) 0 : ℚ) ≤ 63487 := by
    exact_mod_cast Nat.le_pred_of_lt ha_lt
  have hb_qle : ((SpiderIndex.build V).lowSelectArray.getD
      ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) 0 : ℚ) ≤ 63487 := by
    exact_mod_cast Nat.le_pred_of_lt hb_lt
  have hs_q0 : (0 : ℚ) ≤ (((select V i h1 hi).val / 63488 : ℕ) : ℚ) := Nat.cast_nonneg _
  have hs_qle : (((select V i h1 hi).val / 63488 : ℕ) : ℚ) ≤ (numSuperblocks : ℚ) - 1 := by
    have hq : ((((select V i h1 hi).val / 63488 + 1 : ℕ) : ℚ)) ≤ (numSuperblocks : ℚ) :=
      Nat.cast_le.mpr hs_lt
    push_cast at hq
    linarith
  unfold spiderAdjustedPrediction
  by_cases hba :
      (SpiderIndex.build V).lowSelectArray.getD
        ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) 0 <
      (SpiderIndex.build V).lowSelectArray.getD
        ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) 0
  · simp only [hba, ↓reduceIte]
    have hℓ_pos : 0 < (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) := by
      by_contra h0
      have hzero : (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) = 0 :=
        Nat.eq_zero_of_not_pos h0
      rw [hzero, lowSelect_getD_zero] at hba
      omega
    have ht := interp_weight_bounds hσ_pos h1
    have hrS_eq : spiderRankBound (SpiderIndex.build V) ((select V i h1 hi).val / 63488) =
        rankBefore V (63488 * ((select V i h1 hi).val / 63488)) :=
      spiderRankBound_build_eq V hs_lt.le
    by_cases hcmp :
        spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) ≤
        spiderRankBound (SpiderIndex.build V) ((select V i h1 hi).val / 63488)
    · simp only [hcmp, ↓reduceIte]
      -- Case B1: `σ_ℓ * ℓ ≤ R[s]` with `ℓ ≥ 1` forces `s ≥ 1`.
      have hs_pos : 1 ≤ (select V i h1 hi).val / 63488 := by
        by_contra hs0
        have hs_zero : (select V i h1 hi).val / 63488 = 0 := by omega
        rw [hrS_eq, hs_zero, Nat.mul_zero, rankBefore_zero] at hcmp
        have hprod_pos := Nat.mul_pos hσ_pos hℓ_pos
        omega
      set s := (select V i h1 hi).val / 63488
      set σL := spiderSigmaL numSuperblocks (BitString.weight V)
      set ℓ := (i - 1) / σL
      set a := (SpiderIndex.build V).lowSelectArray.getD ℓ 0
      set b := (SpiderIndex.build V).lowSelectArray.getD (ℓ + 1) 0
      set t : ℚ := ((i : ℚ) - ((σL * ℓ : ℕ) : ℚ)) / (σL : ℚ)
      have hrew : (63488 * s : ℚ) + ((a : ℚ) - 63488) +
            ((b : ℚ) - ((a : ℚ) - 63488)) / (σL : ℚ) * ((i : ℚ) - (σL * ℓ : ℚ)) =
          ((63488 * s + a - 63488 : ℚ) +
            ((63488 * s + b : ℚ) - (63488 * s + a - 63488 : ℚ)) * t) := by
        dsimp only [t]
        push_cast
        ring
      rw [hrew]
      have hbounds := linear_interp_bounds
        (u := (63488 * s + a - 63488 : ℚ)) (v := (63488 * s + b : ℚ)) ht.1.le ht.2
      have hs_ge1 : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs_pos
      have hu0 : (0 : ℚ) ≤ 63488 * (s : ℚ) + (a : ℚ) - 63488 := by linarith
      have hv0 : (0 : ℚ) ≤ 63488 * (s : ℚ) + (b : ℚ) := by linarith
      have hu_hi : 63488 * (s : ℚ) + (a : ℚ) - 63488 ≤ 63488 * (numSuperblocks : ℚ) - 1 := by
        linarith
      have hv_hi : 63488 * (s : ℚ) + (b : ℚ) ≤ 63488 * (numSuperblocks : ℚ) - 1 := by linarith
      exact ⟨le_trans (le_min hu0 hv0) hbounds.1, le_trans hbounds.2 (max_le hu_hi hv_hi)⟩
    · simp only [hcmp, ↓reduceIte]
      -- Case B2: `R[s] < σ_ℓ * ℓ` and `b < a` force `s + 1 < numSuperblocks`.
      have hs_not_last : (select V i h1 hi).val / 63488 + 1 < numSuperblocks := by
        by_contra hlast
        have hs_last : (select V i h1 hi).val / 63488 + 1 = numSuperblocks := by omega
        have hlo_lt_i : spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) < i := by
          have := Nat.div_add_mod (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
          omega
        have hlo_mem : (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
            (Nat.mul_pos hσ_pos hℓ_pos) (by omega)).val / 63488 =
            (select V i h1 hi).val / 63488 := by
          rw [select_div_eq_iff V (by omega : 0 < 63488) (Nat.mul_pos hσ_pos hℓ_pos) (by omega)]
          rw [hrS_eq] at hcmp
          refine ⟨by omega, ?_⟩
          rw [hs_last, rankBefore_self]
          omega
        have hjHi_pos : 1 ≤ min (spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1))
            (BitString.weight V) :=
          le_min (Nat.mul_pos hσ_pos (Nat.succ_pos _)) (by omega)
        have hjHi_lt : spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) <
            min (spiderSigmaL numSuperblocks (BitString.weight V) *
              ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1))
              (BitString.weight V) := by
          have hstep : spiderSigmaL numSuperblocks (BitString.weight V) *
              ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) <
              spiderSigmaL numSuperblocks (BitString.weight V) *
              ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            omega
          exact lt_min hstep (by omega)
        have hhi_mem : (select V (min (spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1))
            (BitString.weight V)) hjHi_pos (min_le_right _ _)).val / 63488 =
            (select V i h1 hi).val / 63488 := by
          rw [select_div_eq_iff V (by omega : 0 < 63488) hjHi_pos (min_le_right _ _)]
          rw [hrS_eq] at hcmp
          refine ⟨by omega, ?_⟩
          rw [hs_last, rankBefore_self]
          exact min_le_right _ _
        have hstrict : (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
            (Nat.mul_pos hσ_pos hℓ_pos) (by omega)).val <
            (select V (min (spiderSigmaL numSuperblocks (BitString.weight V) *
              ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1))
              (BitString.weight V)) hjHi_pos (min_le_right _ _)).val :=
          select_strictMono V (Nat.mul_pos hσ_pos hℓ_pos) (by omega)
            hjHi_pos (min_le_right _ _) hjHi_lt
        have hda := Nat.div_add_mod (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
            ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
            (Nat.mul_pos hσ_pos hℓ_pos) (by omega)).val 63488
        have hdb := Nat.div_add_mod (select V
            (min (spiderSigmaL numSuperblocks (BitString.weight V) *
              ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1))
              (BitString.weight V)) hjHi_pos (min_le_right _ _)).val 63488
        rw [hlo_mem] at hda
        rw [hhi_mem] at hdb
        rw [lowSelect_getD_lo_pos V h1 hi hℓ_pos, lowSelect_getD_hi V h1 hi,
          superblockOffset, superblockOffset] at hba
        omega
      set s := (select V i h1 hi).val / 63488
      set σL := spiderSigmaL numSuperblocks (BitString.weight V)
      set ℓ := (i - 1) / σL
      set a := (SpiderIndex.build V).lowSelectArray.getD ℓ 0
      set b := (SpiderIndex.build V).lowSelectArray.getD (ℓ + 1) 0
      set t : ℚ := ((i : ℚ) - ((σL * ℓ : ℕ) : ℚ)) / (σL : ℚ)
      have hrew : (63488 * s + a : ℚ) +
            (((b : ℚ) + 63488) - (a : ℚ)) / (σL : ℚ) * ((i : ℚ) - (σL * ℓ : ℚ)) =
          ((63488 * s + a : ℚ) +
            ((63488 * s + b + 63488 : ℚ) - (63488 * s + a : ℚ)) * t) := by
        dsimp only [t]
        push_cast
        ring
      rw [hrew]
      have hbounds := linear_interp_bounds
        (u := (63488 * s + a : ℚ)) (v := (63488 * s + b + 63488 : ℚ)) ht.1.le ht.2
      have hs_le2 : (s : ℚ) ≤ (numSuperblocks : ℚ) - 2 := by
        have : s + 2 ≤ numSuperblocks := hs_not_last
        have hq : ((s + 2 : ℕ) : ℚ) ≤ (numSuperblocks : ℚ) := Nat.cast_le.mpr this
        push_cast at hq
        linarith
      have hu0 : (0 : ℚ) ≤ 63488 * (s : ℚ) + (a : ℚ) := by linarith
      have hv0 : (0 : ℚ) ≤ 63488 * (s : ℚ) + (b : ℚ) + 63488 := by linarith
      have hu_hi : 63488 * (s : ℚ) + (a : ℚ) ≤ 63488 * (numSuperblocks : ℚ) - 1 := by linarith
      have hv_hi : 63488 * (s : ℚ) + (b : ℚ) + 63488 ≤ 63488 * (numSuperblocks : ℚ) - 1 := by
        linarith
      exact ⟨le_trans (le_min hu0 hv0) hbounds.1, le_trans hbounds.2 (max_le hu_hi hv_hi)⟩
  · simp only [hba, ↓reduceIte]
    have hraw := spiderRawPrediction_mem_superblock
      (s := (select V i h1 hi).val / 63488) hσ_pos h1 ha_lt hb_lt
    have hm_ge : (((select V i h1 hi).val / 63488 : ℕ) : ℚ) + 1 ≤ (numSuperblocks : ℚ) := by
      have hq : ((((select V i h1 hi).val / 63488 + 1 : ℕ) : ℚ)) ≤ (numSuperblocks : ℚ) :=
        Nat.cast_le.mpr hs_lt
      push_cast at hq
      linarith
    constructor <;> linarith [hraw.1, hraw.2]

/-- Adjacent-superblock exactness of the `b < a` fix (`main.tex:509`): when `b < a` and the two
sampled `1`-bits lie in consecutive superblocks `(s - 1, s)` or `(s, s + 1)`, the adjusted
prediction `p'` is the exact linear interpolation between their true global positions. -/
theorem spiderAdjustedPrediction_adjacent_superblocks {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V)
    (hba :
      let idx := SpiderIndex.build V
      let ℓ := (i - 1) / idx.sigmaL
      idx.lowSelectArray.getD (ℓ + 1) 0 < idx.lowSelectArray.getD ℓ 0)
    (hℓ : 0 < (i - 1) / spiderSigmaL numSuperblocks (BitString.weight V))
    (hadj :
      let σL := spiderSigmaL numSuperblocks (BitString.weight V)
      let ℓ := (i - 1) / σL
      let s := (select V i h1 hi).val / 63488
      let pLo := (select V (σL * ℓ) (Nat.mul_pos (spiderSigmaL_pos _ _) hℓ)
        (by
          have hmul : σL * ((i - 1) / σL) ≤ i - 1 := Nat.mul_div_le (i - 1) σL
          change σL * ((i - 1) / σL) ≤ BitString.weight V
          omega)).val
      let pHi := (select V (min (σL * (ℓ + 1)) (BitString.weight V))
        (le_min (Nat.mul_pos (spiderSigmaL_pos _ _) (Nat.succ_pos ℓ)) (by omega))
        (min_le_right _ _)).val
      (pLo / 63488 + 1 = s ∧ pHi / 63488 = s) ∨
      (pLo / 63488 = s ∧ pHi / 63488 = s + 1)) :
    let idx := SpiderIndex.build V
    let σL := spiderSigmaL numSuperblocks (BitString.weight V)
    let ℓ := (i - 1) / σL
    let s := spiderFindSuperblock idx i
    let rS := spiderRankBound idx s
    let a := idx.lowSelectArray.getD ℓ 0
    let b := idx.lowSelectArray.getD (ℓ + 1) 0
    let pLo := (select V (σL * ℓ) (Nat.mul_pos (spiderSigmaL_pos _ _) hℓ)
      (by
        have hmul : σL * ((i - 1) / σL) ≤ i - 1 := Nat.mul_div_le (i - 1) σL
        change σL * ((i - 1) / σL) ≤ BitString.weight V
        omega)).val
    let pHi := (select V (min (σL * (ℓ + 1)) (BitString.weight V))
      (le_min (Nat.mul_pos (spiderSigmaL_pos _ _) (Nat.succ_pos ℓ)) (by omega))
      (min_le_right _ _)).val
    spiderAdjustedPrediction s rS σL ℓ i a b =
      (pLo : ℚ) + ((pHi : ℚ) - (pLo : ℚ)) / (σL : ℚ) * ((i : ℚ) - (σL * ℓ : ℚ)) := by
  dsimp only at hba hadj ⊢
  rw [SpiderIndex.build_sigmaL] at hba
  rw [spiderFindSuperblock_eq V h1 hi]
  have hs_lt : (select V i h1 hi).val / 63488 < numSuperblocks :=
    Nat.div_lt_of_lt_mul (select V i h1 hi).isLt
  have hσ_pos : 0 < spiderSigmaL numSuperblocks (BitString.weight V) := spiderSigmaL_pos _ _
  have hrS_eq : spiderRankBound (SpiderIndex.build V) ((select V i h1 hi).val / 63488) =
      rankBefore V (63488 * ((select V i h1 hi).val / 63488)) :=
    spiderRankBound_build_eq V hs_lt.le
  have ha_val := lowSelect_getD_lo_pos V h1 hi hℓ
  have hb_val := lowSelect_getD_hi V h1 hi
  unfold spiderAdjustedPrediction
  simp only [hba, ↓reduceIte]
  rcases hadj with ⟨hlo_prev, hhi_same⟩ | ⟨hlo_same, hhi_next⟩
  · have hcmp :
        spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) ≤
        spiderRankBound (SpiderIndex.build V) ((select V i h1 hi).val / 63488) := by
      rw [hrS_eq, ← select_lt_iff_le_rankBefore V (Nat.mul_pos hσ_pos hℓ)
        (by
          have := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
          omega)]
      have hdiv := Nat.div_add_mod
        (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
          (Nat.mul_pos hσ_pos hℓ)
          (by have := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
              omega)).val 63488
      have hmod := Nat.mod_lt
        (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
          (Nat.mul_pos hσ_pos hℓ)
          (by have := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
              omega)).val (by omega : 0 < 63488)
      omega
    simp only [hcmp, ↓reduceIte]
    rw [ha_val, hb_val, superblockOffset, superblockOffset]
    set pLo := (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
        ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
        (Nat.mul_pos hσ_pos hℓ)
        (by have := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
            omega)).val
    set pHi := (select V (min (spiderSigmaL numSuperblocks (BitString.weight V) *
        ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1)) (BitString.weight V))
        (le_min (Nat.mul_pos hσ_pos (Nat.succ_pos _)) (by omega)) (min_le_right _ _)).val
    set s := (select V i h1 hi).val / 63488
    have hpLo_eq : (63488 * (s : ℚ)) + ((pLo % 63488 : ℕ) : ℚ) - 63488 = (pLo : ℚ) := by
      have hdiv := Nat.div_add_mod pLo 63488
      have hq : ((63488 * (pLo / 63488) + pLo % 63488 : ℕ) : ℚ) = (pLo : ℚ) := by
        exact_mod_cast hdiv
      have hs_q : ((pLo / 63488 + 1 : ℕ) : ℚ) = (s : ℚ) := by exact_mod_cast hlo_prev
      push_cast at hq hs_q
      linarith
    have hpHi_eq : (63488 * (s : ℚ)) + ((pHi % 63488 : ℕ) : ℚ) = (pHi : ℚ) := by
      have hdiv := Nat.div_add_mod pHi 63488
      rw [hhi_same] at hdiv
      exact_mod_cast hdiv
    have hdiff : ((pHi % 63488 : ℕ) : ℚ) - (((pLo % 63488 : ℕ) : ℚ) - 63488) =
        (pHi : ℚ) - (pLo : ℚ) := by
      linarith
    rw [hdiff]
    linarith
  · have hcmp : ¬ (spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)) ≤
        spiderRankBound (SpiderIndex.build V) ((select V i h1 hi).val / 63488)) := by
      rw [hrS_eq, ← select_lt_iff_le_rankBefore V (Nat.mul_pos hσ_pos hℓ)
        (by
          have := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
          omega)]
      have hdiv := Nat.div_add_mod
        (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
          ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
          (Nat.mul_pos hσ_pos hℓ)
          (by have := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
              omega)).val 63488
      rw [hlo_same] at hdiv
      omega
    simp only [hcmp, ↓reduceIte]
    rw [ha_val, hb_val, superblockOffset, superblockOffset]
    set pLo := (select V (spiderSigmaL numSuperblocks (BitString.weight V) *
        ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V)))
        (Nat.mul_pos hσ_pos hℓ)
        (by have := Nat.mul_div_le (i - 1) (spiderSigmaL numSuperblocks (BitString.weight V))
            omega)).val
    set pHi := (select V (min (spiderSigmaL numSuperblocks (BitString.weight V) *
        ((i - 1) / spiderSigmaL numSuperblocks (BitString.weight V) + 1)) (BitString.weight V))
        (le_min (Nat.mul_pos hσ_pos (Nat.succ_pos _)) (by omega)) (min_le_right _ _)).val
    set s := (select V i h1 hi).val / 63488
    have hpLo_eq : (63488 * (s : ℚ)) + ((pLo % 63488 : ℕ) : ℚ) = (pLo : ℚ) := by
      have hdiv := Nat.div_add_mod pLo 63488
      rw [hlo_same] at hdiv
      exact_mod_cast hdiv
    have hpHi_eq : (63488 * (s : ℚ)) + ((pHi % 63488 : ℕ) : ℚ) + 63488 = (pHi : ℚ) := by
      have hdiv := Nat.div_add_mod pHi 63488
      rw [hhi_next] at hdiv
      have hq : ((63488 * (s + 1) + pHi % 63488 : ℕ) : ℚ) = (pHi : ℚ) := by exact_mod_cast hdiv
      push_cast at hq
      linarith
    have hdiff : (((pHi % 63488 : ℕ) : ℚ) + 63488) - ((pLo % 63488 : ℕ) : ℚ) =
        (pHi : ℚ) - (pLo : ℚ) := by
      linarith
    rw [hdiff, hpLo_eq]

/-! ### 5. Basic-Block Scan and End-to-End SPIDER Select Correctness (`main.tex:494-515`) -/

/-- Extended basic-block prefix-rank boundary function for SPIDER: returns `r₁ + r₂` for
`B < 128 * numSuperblocks` and sentinel `totalOnes` at `B = 128 * numSuperblocks`. -/
def spiderBasicBlockBound {numSuperblocks : ℕ} (idx : SpiderIndex numSuperblocks) (B : ℕ) : ℕ :=
  if hB : B < 128 * numSuperblocks then
    idx.rankIndex.rankArray ⟨B / 128, by omega⟩ +
      (idx.rankIndex.modifiedBitVector ⟨B, hB⟩).localRank
  else
    idx.totalOnes

/-- Initial basic-block guess `B₀ = ⌊p' / 496⌋` computed from SPIDER's adjusted prediction
(`main.tex:494, 507`). -/
def spiderInitBasicBlock {numSuperblocks : ℕ} (idx : SpiderIndex numSuperblocks) (i : ℕ) : ℕ :=
  let s := spiderFindSuperblock idx i
  let rS := spiderRankBound idx s
  let ℓ := (i - 1) / idx.sigmaL
  let a := idx.lowSelectArray.getD ℓ 0
  let b := idx.lowSelectArray.getD (ℓ + 1) 0
  Nat.floor (spiderAdjustedPrediction s rS idx.sigmaL ℓ i a b / 496)

/-- Because `p' ∈ [0, n - 1]`, the initial basic-block guess `B₀ = ⌊p' / 496⌋` always lies strictly
within `0, …, 128 * numSuperblocks - 1` (`main.tex:507-510`). -/
theorem spiderInitBasicBlock_lt {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    spiderInitBasicBlock (SpiderIndex.build V) i < 128 * numSuperblocks := by
  unfold spiderInitBasicBlock
  have hrange := spiderAdjustedPrediction_mem_range V h1 hi
  have hlt : spiderAdjustedPrediction (spiderFindSuperblock (SpiderIndex.build V) i)
      (spiderRankBound (SpiderIndex.build V) (spiderFindSuperblock (SpiderIndex.build V) i))
      (SpiderIndex.build V).sigmaL ((i - 1) / (SpiderIndex.build V).sigmaL) i
      ((SpiderIndex.build V).lowSelectArray.getD ((i - 1) / (SpiderIndex.build V).sigmaL) 0)
      ((SpiderIndex.build V).lowSelectArray.getD ((i - 1) / (SpiderIndex.build V).sigmaL + 1) 0) /
      496 < ((128 * numSuperblocks : ℕ) : ℚ) := by
    push_cast
    linarith [hrange.2]
  exact (Nat.floor_lt (div_nonneg hrange.1 (by norm_num))).mpr hlt

/-- Basic-block linear scan for SPIDER starting from `B₀ = ⌊p' / 496⌋` (`main.tex:494-498`). -/
def spiderFindBasicBlock {numSuperblocks : ℕ} (idx : SpiderIndex numSuperblocks) (i : ℕ) : ℕ :=
  blockScan (spiderBasicBlockBound idx) (128 * numSuperblocks) i (spiderInitBasicBlock idx i)

/-- Correctness of SPIDER basic-block search: returns `Select(i) / 496` (`main.tex:494-498`). -/
theorem spiderFindBasicBlock_eq {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    spiderFindBasicBlock (SpiderIndex.build V) i = (select V i h1 hi).val / 496 := by
  unfold spiderFindBasicBlock
  set V' : BitString ((128 * numSuperblocks) * 496) := V ∘ Fin.cast (spider_len_eq numSuperblocks)
  have hw' : i ≤ BitString.weight V' := by
    rw [weight_comp_finCast]
    exact hi
  have hR : ∀ B ≤ 128 * numSuperblocks,
      spiderBasicBlockBound (SpiderIndex.build V) B = rankBefore V' (496 * B) := by
    intro B hB
    unfold spiderBasicBlockBound
    rw [rankBefore_comp_finCast]
    by_cases hlt : B < 128 * numSuperblocks
    · simp only [hlt, ↓reduceDIte, SpiderIndex.build_rankIndex]
      exact spiderRankArray_add_localRank_eq_rankBefore V ⟨B, hlt⟩
    · have heq : B = 128 * numSuperblocks := by omega
      subst heq
      simp only [lt_self_iff_false, ↓reduceDIte, SpiderIndex.build_totalOnes]
      have hmul : 496 * (128 * numSuperblocks) = 63488 * numSuperblocks := by omega
      rw [hmul, rankBefore_self]
  have hb0 : spiderInitBasicBlock (SpiderIndex.build V) i ≤ 128 * numSuperblocks :=
    (spiderInitBasicBlock_lt V h1 hi).le
  rw [blockScan_eq_select_div (M := 128 * numSuperblocks) (B := 496) V' hR (by omega) h1 hw' hb0,
    select_comp_finCast_val]

/-- Full SPIDER `Select(i)` query (`main.tex:426-515`): locates superblock `s`, forms the
boundary-adjusted prediction `p'`, scans for basic block `B`, masks out the 16-bit local rank
header, and applies 8-word fast select within `B`. -/
def spiderSelectQuery {numSuperblocks : ℕ} (idx : SpiderIndex numSuperblocks) (i : ℕ) :
    Option (Fin (63488 * numSuperblocks)) :=
  let B := spiderFindBasicBlock idx i
  if hB : B < 128 * numSuperblocks then
    let beforeB := spiderBasicBlockBound idx B
    let blk := idx.rankIndex.modifiedBitVector ⟨B, hB⟩
    match cacheLineFastSelect blk.maskedCacheLine (i - beforeB) with
    | some pos =>
      if hpos : 16 ≤ pos.val then
        some ⟨496 * B + (pos.val - 16), by omega⟩
      else
        none
    | none => none
  else
    none

/-- End-to-end correctness of SPIDER `Select`: for every non-empty padded bit vector `V` and every
valid query `1 ≤ i ≤ weight V`, `spiderSelectQuery (SpiderIndex.build V) i = some (select V i)`
(`main.tex:426-515`). -/
theorem spiderSelectQuery_eq_select {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    spiderSelectQuery (SpiderIndex.build V) i = some (select V i h1 hi) := by
  unfold spiderSelectQuery
  set V' : BitString ((128 * numSuperblocks) * 496) := V ∘ Fin.cast (spider_len_eq numSuperblocks)
  have hw' : i ≤ BitString.weight V' := by
    rw [weight_comp_finCast]
    exact hi
  have hB_eq : spiderFindBasicBlock (SpiderIndex.build V) i = (select V i h1 hi).val / 496 :=
    spiderFindBasicBlock_eq V h1 hi
  have hB_lt : (select V i h1 hi).val / 496 < 128 * numSuperblocks := by
    have := (select V i h1 hi).isLt
    omega
  simp only [hB_eq, hB_lt, ↓reduceDIte]
  let Bfin : Fin (128 * numSuperblocks) := ⟨(select V i h1 hi).val / 496, hB_lt⟩
  have hbefore : spiderBasicBlockBound (SpiderIndex.build V) Bfin.val =
      rankBefore V' (496 * Bfin.val) := by
    unfold spiderBasicBlockBound
    simp only [Bfin.isLt, ↓reduceDIte, SpiderIndex.build_rankIndex]
    rw [rankBefore_comp_finCast]
    exact spiderRankArray_add_localRank_eq_rankBefore V Bfin
  have hbounds := (select_div_eq_iff V' (by omega : 0 < 496) h1 hw').mp (by
    rw [select_comp_finCast_val (hj := hi)])
  have hpay : ((SpiderIndex.build V).rankIndex.modifiedBitVector Bfin).payload =
      BitString.block V' Bfin := by
    rw [SpiderIndex.build_rankIndex]
    exact spiderRankIndex_payload_apply V Bfin
  have hr1 : 1 ≤ i - spiderBasicBlockBound (SpiderIndex.build V) Bfin.val := by
    rw [hbefore]
    exact Nat.sub_pos_of_lt hbounds.1
  have hrw : i - spiderBasicBlockBound (SpiderIndex.build V) Bfin.val ≤
      BitString.weight ((SpiderIndex.build V).rankIndex.modifiedBitVector Bfin).payload := by
    rw [hbefore, hpay]
    have hms := rankBefore_mul_succ (m := 128 * numSuperblocks) (B := 496) V' Bfin
    dsimp only [Bfin] at hms ⊢
    omega
  rw [SpiderBasicBlock.cacheLineFastSelect_masked_eq _ hr1 hrw]
  dsimp only
  have h16 : 16 ≤ 16 + (select ((SpiderIndex.build V).rankIndex.modifiedBitVector Bfin).payload
      (i - spiderBasicBlockBound (SpiderIndex.build V) Bfin.val) hr1 hrw).val :=
    Nat.le_add_right _ _
  simp only [h16, ↓reduceDIte, Nat.add_sub_cancel_left]
  congr 1
  apply Fin.ext
  have hblk := select_block_eq (m := 128 * numSuperblocks) (B := 496) V' Bfin h1 hw'
    hbounds.1 hbounds.2
  rw [select_comp_finCast_val (hj := hi)] at hblk
  change 496 * Bfin.val + (select ((SpiderIndex.build V).rankIndex.modifiedBitVector Bfin).payload
      (i - spiderBasicBlockBound (SpiderIndex.build V) Bfin.val) hr1 hrw).val =
      (select V i h1 hi).val
  rw [hblk]
  congr 1
  exact congrArg Fin.val (select_congr hpay (by rw [hbefore]) hr1 hrw _ _)

/-! ### 6. Total SPIDER Space Overhead Bounds (`main.tex:517-520`) -/

/-- Space (in bits) of the two SPIDER select arrays: 64 bits per high-level entry plus 16 bits
per low-level entry (`main.tex:403, 406, 519`). -/
@[expose] def spiderSelectExtraBits {numSuperblocks : ℕ} (idx : SpiderIndex numSuperblocks) : ℕ :=
  64 * idx.highSelectArray.length + 16 * idx.lowSelectArray.length

/-- Total extra space (in bits) of SPIDER beyond the `n = 63488 * numSuperblocks` bits of `V`
(`main.tex:517-520`). -/
@[expose] def spiderTotalExtraBits {numSuperblocks : ℕ} (idx : SpiderIndex numSuperblocks) : ℕ :=
  spiderRankExtraBits numSuperblocks + spiderSelectExtraBits idx

/-- Space overhead of SPIDER select metadata (`main.tex:519`): at most
`(973 / 196416) * n + 160` bits, with asymptotic rate `973 / 196416 ≈ 0.4954%`. -/
theorem spiderSelectExtraBits_le {numSuperblocks : ℕ} (hm : 0 < numSuperblocks)
    (V : BitString (63488 * numSuperblocks)) :
    (spiderSelectExtraBits (SpiderIndex.build V) : ℚ) ≤
      (973 / 196416 : ℚ) * (63488 * numSuperblocks : ℚ) + 160 ∧
      (495 / 100000 : ℚ) < 973 / 196416 ∧ (973 / 196416 : ℚ) < 496 / 100000 := by
  unfold spiderSelectExtraBits
  have hhi : ((SpiderIndex.build V).highSelectArray.length : ℚ) ≤ (numSuperblocks : ℚ) + 2 := by
    exact_mod_cast spiderHighSelectArray_length_le hm V
  have hlo := spiderLowSelectArray_length_le hm V
  have hsimp : (63488 * (numSuperblocks : ℚ)) / ((99 / 100 : ℚ) * 4096) =
      (1550 / 99 : ℚ) * (numSuperblocks : ℚ) := by
    ring
  rw [hsimp] at hlo
  push_cast
  refine ⟨by linarith, by norm_num, by norm_num⟩

/-- Total SPIDER space overhead (`main.tex:104, 234, 517-520`): at most
`(7507 / 196416) * n + 160` bits, where the asymptotic overhead ratio `7507 / 196416 ≈ 3.822%`
lies strictly between `3.82%` and `3.83%`. -/
theorem spiderTotalExtraBits_le {numSuperblocks : ℕ} (hm : 0 < numSuperblocks)
    (V : BitString (63488 * numSuperblocks)) :
    (spiderTotalExtraBits (SpiderIndex.build V) : ℚ) ≤
      (7507 / 196416 : ℚ) * (63488 * numSuperblocks : ℚ) + 160 ∧
      (382 / 10000 : ℚ) < 7507 / 196416 ∧ (7507 / 196416 : ℚ) < 383 / 10000 := by
  unfold spiderTotalExtraBits
  have hrank := (spiderRankOverhead_eq numSuperblocks).1
  have hsel := (spiderSelectExtraBits_le hm V).1
  push_cast
  refine ⟨by linarith, by norm_num, by norm_num⟩

end Papers.arxiv_2405_05214
