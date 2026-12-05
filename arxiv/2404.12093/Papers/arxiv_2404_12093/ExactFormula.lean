module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin, "Evaluating the Security of
   Merkle Trees in the Internet of Things: An Analysis of Data Falsification Probabilities",
   arXiv:2404.12093, https://arxiv.org/abs/2404.12093, DOI:
   https://doi.org/10.3390/cryptography8030033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12093.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Closed-Form Falsification Probability Formula and Qualitative Trends

Formalizes the algebraic derivation of Formula (3) from the stepwise geometric series in
Section IV of Kuznetsov et al. (`arXiv:2404.12093`), together with the probability bounds,
monotonicity trends in hash bit length `b` and Merkle path length `m`, and asymptotic limits
analyzed in Sections IV–VI.

## Main results

* `geom_progression_sum`, `geom_sum_one_sub_inv_two_pow`: geometric progression summation
  `G_m = g * (1 - z ^ m) / (1 - z)` and its specialization to `g = z = 1 - 1 / 2 ^ b`.
* `exactFalsificationSum_eq_intermediate`, `exactFalsificationSum_eq_exact`,
  `exactFalsificationProb_eq_one_sub_pow`: exact equivalences between the stepwise sum,
  Formula (3), and `1 - (1 - 1 / 2 ^ b) ^ (m + 1)`.
* `exactFalsificationProb_one`, `exactFalsificationProb_two`, `exactFalsificationProb_succ`:
  the explicit `m = 1`, `m = 2`, and inductive recurrence forms of Section IV.
* `exactFalsificationProb_strictMono_pathLen`, `exactFalsificationProb_strictAnti_hashLen`:
  strict increase with Merkle path length `m` (for `b > 0`) and strict decrease with hash length
  `b`.
* `tendsto_exactFalsificationProb_atTop_pathLen`,
  `tendsto_exactFalsificationProb_atTop_hashLen`,
  `tendsto_exactFalsificationProb_div_linear`: asymptotic limits as `m → ∞` and `b → ∞`.
-/

public section

namespace Papers.arxiv_2404_12093

open Filter Topology

/-! ### Geometric progression summation (Section IV) -/

/-- Sum of the first `m` terms of a geometric progression with first term `g` and common ratio
`z ≠ 1` (Section IV): `∑ k ∈ range m, g * z ^ k = g * (1 - z ^ m) / (1 - z)`. -/
theorem geom_progression_sum {g z : ℝ} (hz : z ≠ 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, g * z ^ k = g * ((1 - z ^ m) / (1 - z)) := by
  have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp [hsub]
    ring

/-- Specialization of the geometric progression sum to `g = z = 1 - 1 / 2 ^ b` (Section IV):
`G_m = ∑_{k=1}^m (1 - 1 / 2^b)^k = (-1 + 2^b) * (1 - (1 - 1 / 2^b)^m)`. -/
theorem geom_sum_one_sub_inv_two_pow (b m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 - 1 / (2 : ℝ) ^ b) ^ k =
      (-1 + (2 : ℝ) ^ b) * (1 - (1 - 1 / (2 : ℝ) ^ b) ^ m) := by
  have hshift :
      ∑ k ∈ Finset.Icc 1 m, (1 - 1 / (2 : ℝ) ^ b) ^ k =
        ∑ k ∈ Finset.range m, (1 - 1 / (2 : ℝ) ^ b) * (1 - 1 / (2 : ℝ) ^ b) ^ k := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [← pow_succ', show k - 1 + 1 = k by omega]
  rw [hshift]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h2ne : (2 : ℝ) ^ b ≠ 0 := h2pos.ne'
  have hz : (1 : ℝ) - 1 / (2 : ℝ) ^ b ≠ 1 := by
    intro h
    have : (1 : ℝ) / (2 : ℝ) ^ b = 0 := by linarith
    exact div_ne_zero one_ne_zero h2ne this
  rw [geom_progression_sum hz m]
  field_simp [h2ne]
  ring

/-! ### Exact equivalence of Formula (3) forms -/

/-- Intermediate form of Formula (3) obtained by substituting `G_m` into the stepwise sum
(Section IV, Eq. (3)). -/
theorem exactFalsificationSum_eq_intermediate (b m : ℕ) :
    exactFalsificationSum b m =
      1 / (2 : ℝ) ^ b +
        (1 / (2 : ℝ) ^ b) * (-1 + (2 : ℝ) ^ b) * (1 - (1 - 1 / (2 : ℝ) ^ b) ^ m) := by
  rw [exactFalsificationSum_eq_add_sum_mul, geom_sum_one_sub_inv_two_pow]
  ring

/-- The stepwise falsification sum equals the closed-form Formula (3) (Section IV, Eq. (3)). -/
theorem exactFalsificationSum_eq_exact (b m : ℕ) :
    exactFalsificationSum b m = exactFalsificationProb b m := by
  rw [exactFalsificationSum_eq_intermediate, exactFalsificationProb_eq_one_sub_pow, pow_succ']
  have h2ne : (2 : ℝ) ^ b ≠ 0 := by positivity
  field_simp [h2ne]
  ring

/-- Stepwise recurrence of Formula (3) when extending the Merkle path by one sibling. -/
theorem exactFalsificationProb_succ (b m : ℕ) :
    exactFalsificationProb b (m + 1) =
      exactFalsificationProb b m + (1 - exactFalsificationProb b m) * (1 / (2 : ℝ) ^ b) := by
  rw [exactFalsificationProb_eq_one_sub_pow, exactFalsificationProb_eq_one_sub_pow, pow_succ]
  ring

/-- Explicit `m = 1` formula from Section IV:
`1 / 2^b + (1 - 1 / 2^b) * (1 / 2^b)`. -/
theorem exactFalsificationProb_one (b : ℕ) :
    exactFalsificationProb b 1 =
      1 / (2 : ℝ) ^ b + (1 - 1 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ b) := by
  rw [exactFalsificationProb_eq_one_sub_pow]
  ring

/-- Explicit `m = 2` formula from Section IV:
`1 / 2^b + (1 - 1 / 2^b) * (1 / 2^b) + (1 - 1 / 2^b) * (1 - 1 / 2^b) * (1 / 2^b)`. -/
theorem exactFalsificationProb_two (b : ℕ) :
    exactFalsificationProb b 2 =
      1 / (2 : ℝ) ^ b + (1 - 1 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ b) +
        (1 - 1 / (2 : ℝ) ^ b) * (1 - 1 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ b) := by
  rw [exactFalsificationProb_eq_one_sub_pow]
  ring

/-- At `b = 0` (1-element hash space), collision is certain for every path length `m`. -/
@[simp]
theorem exactFalsificationProb_hashLen_zero (m : ℕ) :
    exactFalsificationProb 0 m = 1 := by
  rw [exactFalsificationProb_eq_one_sub_pow]
  simp

/-! ### Range, bounds, monotonicity, and asymptotic limits -/

private lemma one_sub_inv_two_pow_nonneg (b : ℕ) : 0 ≤ (1 : ℝ) - 1 / (2 : ℝ) ^ b := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hle : (1 : ℝ) / (2 : ℝ) ^ b ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  linarith

private lemma one_sub_inv_two_pow_lt_one (b : ℕ) : (1 : ℝ) - 1 / (2 : ℝ) ^ b < 1 := by
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ b := by positivity
  linarith

private lemma one_sub_inv_two_pow_pos {b : ℕ} (hb : 0 < b) :
    0 < (1 : ℝ) - 1 / (2 : ℝ) ^ b := by
  have h2 : (1 : ℝ) < (2 : ℝ) ^ b := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.ne_of_gt hb)
  have hlt : (1 : ℝ) / (2 : ℝ) ^ b < 1 := (div_lt_one (by positivity)).mpr h2
  linarith

/-- Formula (3) is always strictly positive. -/
theorem exactFalsificationProb_pos (b m : ℕ) : 0 < exactFalsificationProb b m := by
  rw [exactFalsificationProb_eq_one_sub_pow]
  have hlt : (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1) < 1 :=
    pow_lt_one₀ (one_sub_inv_two_pow_nonneg b) (one_sub_inv_two_pow_lt_one b) (Nat.succ_ne_zero m)
  linarith

/-- Formula (3) never exceeds `1`. -/
theorem exactFalsificationProb_le_one (b m : ℕ) : exactFalsificationProb b m ≤ 1 := by
  rw [exactFalsificationProb_eq_one_sub_pow]
  have hnn : 0 ≤ (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1) := pow_nonneg (one_sub_inv_two_pow_nonneg b) _
  linarith

/-- For any positive hash bit length `b > 0`, Formula (3) is strictly less than `1`. -/
theorem exactFalsificationProb_lt_one {b : ℕ} (hb : 0 < b) (m : ℕ) :
    exactFalsificationProb b m < 1 := by
  rw [exactFalsificationProb_eq_one_sub_pow]
  have hpos : 0 < (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1) := pow_pos (one_sub_inv_two_pow_pos hb) _
  linarith

/-- Union-bound upper estimate: `exactFalsificationProb b m ≤ (m + 1) / 2 ^ b`. -/
theorem exactFalsificationProb_le_union_bound (b m : ℕ) :
    exactFalsificationProb b m ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [exactFalsificationProb_succ]
    have hpos : 0 ≤ exactFalsificationProb b m := (exactFalsificationProb_pos b m).le
    have hp : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ b := by positivity
    have hstep : (1 - exactFalsificationProb b m) * (1 / (2 : ℝ) ^ b) ≤ 1 / (2 : ℝ) ^ b := by
      nlinarith
    push_cast
    linarith [show ((m : ℝ) + 1) / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ b =
        ((m : ℝ) + 1 + 1) / (2 : ℝ) ^ b by ring]

/-- Formula (3) is non-decreasing in the Merkle path length `m` for every hash bit length `b`. -/
theorem exactFalsificationProb_mono_pathLen (b : ℕ) : Monotone (exactFalsificationProb b) := by
  intro m₁ m₂ hle
  rw [exactFalsificationProb_eq_one_sub_pow, exactFalsificationProb_eq_one_sub_pow]
  have hpow : (1 - 1 / (2 : ℝ) ^ b) ^ (m₂ + 1) ≤ (1 - 1 / (2 : ℝ) ^ b) ^ (m₁ + 1) :=
    pow_le_pow_of_le_one (one_sub_inv_two_pow_nonneg b) (one_sub_inv_two_pow_lt_one b).le
      (Nat.add_le_add_right hle 1)
  linarith

/-- Trend 2 (Sections IV–VI): for every positive hash bit length `b > 0`, the exact falsification
probability strictly increases with the Merkle path length `m`. -/
theorem exactFalsificationProb_strictMono_pathLen {b : ℕ} (hb : 0 < b) :
    StrictMono (exactFalsificationProb b) := by
  intro m₁ m₂ hlt
  rw [exactFalsificationProb_eq_one_sub_pow, exactFalsificationProb_eq_one_sub_pow]
  have hpow : (1 - 1 / (2 : ℝ) ^ b) ^ (m₂ + 1) < (1 - 1 / (2 : ℝ) ^ b) ^ (m₁ + 1) :=
    pow_lt_pow_right_of_lt_one₀ (one_sub_inv_two_pow_pos hb) (one_sub_inv_two_pow_lt_one b)
      (Nat.add_lt_add_right hlt 1)
  linarith

/-- Trend 1 (Abstract and Sections V–VI): for every Merkle path length `m`, the exact falsification
probability strictly decreases as the hash bit length `b` increases. -/
theorem exactFalsificationProb_strictAnti_hashLen (m : ℕ) :
    StrictAnti (fun b => exactFalsificationProb b m) := by
  intro b₁ b₂ hlt
  dsimp only
  rw [exactFalsificationProb_eq_one_sub_pow, exactFalsificationProb_eq_one_sub_pow]
  have h2lt : (2 : ℝ) ^ b₁ < (2 : ℝ) ^ b₂ := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
  have hinv : 1 / (2 : ℝ) ^ b₂ < 1 / (2 : ℝ) ^ b₁ :=
    one_div_lt_one_div_of_lt (by positivity) h2lt
  have hbase : 1 - 1 / (2 : ℝ) ^ b₁ < 1 - 1 / (2 : ℝ) ^ b₂ := by linarith
  have hpow : (1 - 1 / (2 : ℝ) ^ b₁) ^ (m + 1) < (1 - 1 / (2 : ℝ) ^ b₂) ^ (m + 1) :=
    pow_lt_pow_left₀ hbase (one_sub_inv_two_pow_nonneg b₁) (Nat.succ_ne_zero m)
  linarith

/-- As the Merkle path length `m → ∞` for fixed hash length `b`, the exact falsification
probability converges to `1`. -/
theorem tendsto_exactFalsificationProb_atTop_pathLen (b : ℕ) :
    Tendsto (exactFalsificationProb b) atTop (𝓝 1) := by
  have hpow : Tendsto (fun m : ℕ => (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (one_sub_inv_two_pow_nonneg b)
      (one_sub_inv_two_pow_lt_one b)).comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun m : ℕ => 1 - (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1)) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  have heq : exactFalsificationProb b = fun m => 1 - (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1) :=
    funext (exactFalsificationProb_eq_one_sub_pow b)
  rw [heq]
  simpa using hsub

/-- As the hash bit length `b → ∞` for fixed Merkle path length `m`, the exact falsification
probability converges to `0`. -/
theorem tendsto_exactFalsificationProb_atTop_hashLen (m : ℕ) :
    Tendsto (fun b : ℕ => exactFalsificationProb b m) atTop (𝓝 0) := by
  have hinv : Tendsto (fun b : ℕ => (1 : ℝ) / (2 : ℝ) ^ b) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hbase : Tendsto (fun b : ℕ => (1 : ℝ) - 1 / (2 : ℝ) ^ b) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hpow :
      Tendsto (fun b : ℕ => (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1)) atTop (𝓝 1) := by
    simpa using hbase.pow (m + 1)
  have hsub :
      Tendsto (fun b : ℕ => 1 - (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1)) atTop (𝓝 (1 - 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  simpa [exactFalsificationProb_eq_one_sub_pow] using hsub

/-- First-order asymptotic equivalence: for fixed path length `m`, the exact falsification
probability is asymptotically equivalent to `(m + 1) / 2 ^ b` as `b → ∞`. -/
theorem tendsto_exactFalsificationProb_div_linear (m : ℕ) :
    Tendsto (fun b : ℕ => exactFalsificationProb b m / (((m : ℝ) + 1) / (2 : ℝ) ^ b))
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun b : ℕ => (1 : ℝ) / (2 : ℝ) ^ b) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hbase : Tendsto (fun b : ℕ => (1 : ℝ) - 1 / (2 : ℝ) ^ b) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hratio :
      ∀ b : ℕ, exactFalsificationProb b m / (((m : ℝ) + 1) / (2 : ℝ) ^ b) =
        (∑ k ∈ Finset.range (m + 1), (1 - 1 / (2 : ℝ) ^ b) ^ k) / ((m : ℝ) + 1) := by
    intro b
    have hsum :
        exactFalsificationProb b m =
          (∑ k ∈ Finset.range (m + 1), (1 - 1 / (2 : ℝ) ^ b) ^ k) * (1 / (2 : ℝ) ^ b) := by
      rw [← exactFalsificationSum_eq_exact, exactFalsificationSum_eq_add_sum_mul]
      have hrange :
          ∑ k ∈ Finset.range (m + 1), (1 - 1 / (2 : ℝ) ^ b) ^ k =
            1 + ∑ k ∈ Finset.Icc 1 m, (1 - 1 / (2 : ℝ) ^ b) ^ k := by
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
        simp only [pow_zero]
        congr 1
      rw [hrange]
      ring
    rw [hsum]
    have h2ne : (2 : ℝ) ^ b ≠ 0 := by positivity
    have hmne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2ne, hmne]
  simp_rw [hratio]
  have hsumLim : ∀ n : ℕ,
      Tendsto (fun b : ℕ => ∑ k ∈ Finset.range n, (1 - 1 / (2 : ℝ) ^ b) ^ k)
        atTop (𝓝 (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      have hterm : Tendsto (fun b : ℕ => (1 - 1 / (2 : ℝ) ^ b) ^ n) atTop (𝓝 1) := by
        simpa using hbase.pow n
      simpa [Nat.cast_add, Nat.cast_one] using ih.add hterm
  have hmne : (m : ℝ) + 1 ≠ 0 := by positivity
  simpa [Nat.cast_add, Nat.cast_one, div_self hmne] using (hsumLim (m + 1)).div_const ((m : ℝ) + 1)

end Papers.arxiv_2404_12093
