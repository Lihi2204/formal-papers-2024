module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin, "Merkle Trees in Blockchain: A
   Study of Collision Probability and Security Implications", arXiv:2402.04367,
   https://arxiv.org/abs/2402.04367, DOI: https://doi.org/10.1016/j.iot.2024.101193. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2402_04367.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Properties and Taylor Approximations of Merkle Collision Probabilities
(`arXiv:2402.04367`)

This module proves the algebraic derivations, monotonicity properties, Taylor/exponential
approximation error bounds, asymptotic `1 - 1 / e` limit at `k = 2^m`, and practical blockchain
parameter bounds from Section 4.1 (lines 171–242 and 363–364) of Kuznetsov et al., *Merkle Trees
in Blockchain: A Study of Collision Probability and Security Implications* (`arXiv:2402.04367`).

## Main results

- `Papers.arxiv_2402_04367.geom_sum_merkle_standard`,
  `Papers.arxiv_2402_04367.merkleCollisionProbStandard_eq_sum`: Geometric series derivation of
  Formula (1) (lines 171 and 183).
- `Papers.arxiv_2402_04367.merkleCollisionProbStandard_strictMono_k`,
  `Papers.arxiv_2402_04367.merkleCollisionProbStandard_strictAnti_m`: Strict monotonicity in
  path length `k` and hash length `m` (Abstract; Sections 4.1, 4.2, 5, and 6).
- `Papers.arxiv_2402_04367.exp_taylor_hasSum`,
  `Papers.arxiv_2402_04367.exp_neg_sub_one_sub_bounds`: Exponential Taylor series and
  two-sided error bounds for `1 - q ≈ exp (-q)` (lines 213–221).
- `Papers.arxiv_2402_04367.merkleCollisionApprox_sub_prob_le`,
  `Papers.arxiv_2402_04367.merkleCollisionProb_sub_approx_le`,
  `Papers.arxiv_2402_04367.abs_merkleCollisionApprox_sub_prob_le_half`: Quantitative and
  uniform-in-`k` error bounds between Formula (1) and Formula (2) (and Formula (5) LHS/RHS).
- `Papers.arxiv_2402_04367.one_lt_merkleCollisionApprox_limit`,
  `Papers.arxiv_2402_04367.one_lt_merkleCollisionApproxStandard_one_four`: Formalization note
  witnessing that Formula (2) exceeds `1` for sufficiently large `k`.
- `Papers.arxiv_2402_04367.merkleCollisionApproxStandard_two_pow`,
  `Papers.arxiv_2402_04367.tendsto_merkleCollisionProbStandard_two_pow`,
  `Papers.arxiv_2402_04367.tendsto_merkleCollisionApproxStandard_two_pow`,
  `Papers.arxiv_2402_04367.one_sub_inv_exp_bounds`,
  `Papers.arxiv_2402_04367.merkleCollisionProbStandard_four_sixteen_bounds`: Critical path
  length `k = 2^m`, asymptotic limit `1 - 1/e ≈ 0.63`, and `m = 4, k = 16` check (lines 230–241).
- `Papers.arxiv_2402_04367.ethereum_merkle_collision_bound`,
  `Papers.arxiv_2402_04367.modern_blockchain_merkle_collision_bound`: Concrete upper bounds for
  Ethereum (`m = 256, k ≤ 56`) and general blockchain parameters (`m ≥ 128, k ≤ 64`) (line 363).
-/

public section

namespace Papers.arxiv_2402_04367

open Filter Topology

/-! ### Geometric Series Derivation of Formula (1) -/

/-- Geometric progression sum in Section 4.1 (line 183):
`∑_{i=1}^k (1 - 2⁻ᵐ)^i = (2^m - 1) * (1 - (1 - 2⁻ᵐ)^k)`. -/
theorem geom_sum_merkle_standard (m k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (1 - (2 : ℝ)⁻¹ ^ m) ^ i =
      ((2 : ℝ) ^ m - 1) * (1 - (1 - (2 : ℝ)⁻¹ ^ m) ^ k) := by
  have hne : ((2 : ℝ)⁻¹ ^ m) ≠ 0 := by positivity
  rw [geom_sum_one_sub_Icc hne k, inv_pow, inv_inv]

/-- Series form of Formula (1) (Section 4.1, line 171):
`merkleCollisionProbStandard m k = 2⁻ᵐ + 2⁻ᵐ * ∑_{i=1}^k (1 - 2⁻ᵐ)^i`. -/
theorem merkleCollisionProbStandard_eq_sum (m k : ℕ) :
    merkleCollisionProbStandard m k =
      (2 : ℝ)⁻¹ ^ m + (2 : ℝ)⁻¹ ^ m * ∑ i ∈ Finset.Icc 1 k, (1 - (2 : ℝ)⁻¹ ^ m) ^ i := by
  rw [merkleCollisionProbStandard_eq_merkleCollisionProb, merkleCollisionProb_eq_sum]

/-- Formula (1) at `k = 0`: `merkleCollisionProbStandard m 0 = 2⁻ᵐ`. -/
@[simp]
theorem merkleCollisionProbStandard_zero (m : ℕ) :
    merkleCollisionProbStandard m 0 = (2 : ℝ)⁻¹ ^ m := by
  rw [merkleCollisionProbStandard_eq_merkleCollisionProb, merkleCollisionProb_zero]

/-- Formula (1) at `k = 1` (Section 4.1, line 147): `2⁻ᵐ + (1 - 2⁻ᵐ) * 2⁻ᵐ`. -/
theorem merkleCollisionProbStandard_one (m : ℕ) :
    merkleCollisionProbStandard m 1 = (2 : ℝ)⁻¹ ^ m + (1 - (2 : ℝ)⁻¹ ^ m) * (2 : ℝ)⁻¹ ^ m := by
  rw [merkleCollisionProbStandard_eq]
  ring

/-- Formula (1) at `k = 2` (Section 4.1, line 166):
`2⁻ᵐ + (1 - 2⁻ᵐ) * 2⁻ᵐ + (1 - 2⁻ᵐ)² * 2⁻ᵐ`. -/
theorem merkleCollisionProbStandard_two (m : ℕ) :
    merkleCollisionProbStandard m 2 =
      (2 : ℝ)⁻¹ ^ m + (1 - (2 : ℝ)⁻¹ ^ m) * (2 : ℝ)⁻¹ ^ m +
        (1 - (2 : ℝ)⁻¹ ^ m) ^ 2 * (2 : ℝ)⁻¹ ^ m := by
  rw [merkleCollisionProbStandard_eq]
  ring

/-! ### Range, Monotonicity, Bernoulli Bounds, and Limits -/

/-- For `q ∈ [0, 1]`, `merkleCollisionProb q k ∈ [0, 1]`. -/
theorem merkleCollisionProb_mem_Icc {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ merkleCollisionProb q k ∧ merkleCollisionProb q k ≤ 1 := by
  rw [merkleCollisionProb_eq_one_sub_pow]
  have h1 : 0 ≤ (1 - q) ^ (k + 1) := pow_nonneg (by linarith) _
  have h2 : (1 - q) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- For `0 < q < 1`, `merkleCollisionProb q k` lies strictly in `(0, 1)`. -/
theorem merkleCollisionProb_pos_and_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    0 < merkleCollisionProb q k ∧ merkleCollisionProb q k < 1 := by
  rw [merkleCollisionProb_eq_one_sub_pow]
  have h1 : 0 < (1 - q) ^ (k + 1) := pow_pos (by linarith) _
  have h2 : (1 - q) ^ (k + 1) < 1 := pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero k)
  exact ⟨by linarith, by linarith⟩

/-- For `0 < q < 1`, `k ↦ merkleCollisionProb q k` is strictly increasing. -/
theorem merkleCollisionProb_strictMono_k {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMono (fun k : ℕ ↦ merkleCollisionProb q k) := by
  intro k₁ k₂ hlt
  simp only [merkleCollisionProb_eq_one_sub_pow]
  have hpow : (1 - q) ^ (k₂ + 1) < (1 - q) ^ (k₁ + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) (Nat.add_lt_add_right hlt 1)
  linarith

/-- For fixed `k`, `q ↦ merkleCollisionProb q k` is strictly increasing on `(-∞, 1]`. -/
theorem merkleCollisionProb_lt_of_lt_q {q₁ q₂ : ℝ} (hq₂ : q₂ ≤ 1)
    (hlt : q₁ < q₂) (k : ℕ) :
    merkleCollisionProb q₁ k < merkleCollisionProb q₂ k := by
  simp only [merkleCollisionProb_eq_one_sub_pow]
  have hpow : (1 - q₂) ^ (k + 1) < (1 - q₁) ^ (k + 1) :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (Nat.succ_ne_zero k)
  linarith

/-- Increasing Merkle path length `k` strictly increases the root collision probability for every
hash length `m ≥ 1` (Abstract; Section 4.1, lines 174 and 209; Section 5). -/
theorem merkleCollisionProbStandard_strictMono_k {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (fun k : ℕ ↦ merkleCollisionProbStandard m k) := by
  have hq0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have hq1 : (2 : ℝ)⁻¹ ^ m < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  simpa only [merkleCollisionProbStandard_eq_merkleCollisionProb] using
    merkleCollisionProb_strictMono_k hq0 hq1

/-- Increasing hash length `m` strictly decreases the root collision probability for every path
length `k` (Abstract; Section 4.2, line 433; Section 5). -/
theorem merkleCollisionProbStandard_strictAnti_m (k : ℕ) :
    StrictAnti (fun m : ℕ ↦ merkleCollisionProbStandard m k) := by
  intro m₁ m₂ hlt
  simp only [merkleCollisionProbStandard_eq_merkleCollisionProb]
  refine merkleCollisionProb_lt_of_lt_q ?_ ?_ k
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt

/-- Bernoulli linear upper bound: for `0 ≤ q ≤ 1`, `merkleCollisionProb q k ≤ (k + 1) * q`. -/
theorem merkleCollisionProb_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    merkleCollisionProb q k ≤ ((k + 1 : ℕ) : ℝ) * q := by
  rw [merkleCollisionProb_eq_sum_range]
  have hsum : ∑ i ∈ Finset.range (k + 1), (1 - q) ^ i ≤ ((k + 1 : ℕ) : ℝ) := by
    calc ∑ i ∈ Finset.range (k + 1), (1 - q) ^ i
        ≤ ∑ _i ∈ Finset.range (k + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ pow_le_one₀ (by linarith) (by linarith)
      _ = ((k + 1 : ℕ) : ℝ) := by simp
  have hmul := mul_le_mul_of_nonneg_left hsum hq0
  linarith

/-- Linear upper bound on Formula (1): `merkleCollisionProbStandard m k ≤ (k + 1) * 2⁻ᵐ`. -/
theorem merkleCollisionProbStandard_le_mul (m k : ℕ) :
    merkleCollisionProbStandard m k ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m := by
  rw [merkleCollisionProbStandard_eq_merkleCollisionProb]
  exact merkleCollisionProb_le_mul (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) k

/-- As path length `k → ∞` (for fixed `m ≥ 1`), the root collision probability approaches `1`. -/
theorem tendsto_merkleCollisionProbStandard_atTop_k {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦ merkleCollisionProbStandard m k) atTop (𝓝 1) := by
  have hq0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have hq1 : (2 : ℝ)⁻¹ ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpow : Tendsto (fun k : ℕ ↦ (1 - (2 : ℝ)⁻¹ ^ m) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun k : ℕ ↦ 1 - (1 - (2 : ℝ)⁻¹ ^ m) ^ (k + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  simpa only [merkleCollisionProbStandard_eq_one_sub_pow, sub_zero] using hsub

/-- As hash length `m → ∞` (for fixed `k`), the root collision probability approaches `0`. -/
theorem tendsto_merkleCollisionProbStandard_atTop_m (k : ℕ) :
    Tendsto (fun m : ℕ ↦ merkleCollisionProbStandard m k) atTop (𝓝 0) := by
  have hupper : Tendsto (fun m : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using hpow.const_mul ((k + 1 : ℕ) : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [merkleCollisionProbStandard_eq_merkleCollisionProb]
    exact (merkleCollisionProb_mem_Icc (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) k).1
  · exact merkleCollisionProbStandard_le_mul m k

/-! ### Taylor Series and Formula (2) Approximation Error Bounds -/

/-- Exponential Taylor series around `0` (Section 4.1, line 213):
`∑' n, x^n / n! = exp x`. -/
theorem exp_taylor_hasSum (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

/-- Two-sided quantitative error bound for `1 - q ≈ exp (-q)` (Section 4.1, lines 218–221):
for all `q ≥ 0`, `0 ≤ exp (-q) - (1 - q) ≤ q² / 2`. -/
theorem exp_neg_sub_one_sub_bounds {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ Real.exp (-q) - (1 - q) ∧ Real.exp (-q) - (1 - q) ≤ q ^ 2 / 2 := by
  have hlo : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have hhi : Real.exp (-q) ≤ 1 - q + q ^ 2 / 2 := Real.exp_neg_le_one_sub_add_sq_div_two hq
  exact ⟨by linarith, by linarith⟩

/-- Expanded form of Formula (2) (Section 4.1, line 226):
`merkleCollisionApproxStandard m k = 2⁻ᵐ + exp (-2⁻ᵐ) - exp (-(k + 1) * 2⁻ᵐ)`. -/
theorem merkleCollisionApproxStandard_eq_sub (m k : ℕ) :
    merkleCollisionApproxStandard m k =
      (2 : ℝ)⁻¹ ^ m + Real.exp (-((2 : ℝ)⁻¹ ^ m)) -
        Real.exp (-((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m) := by
  rw [merkleCollisionApproxStandard_eq_merkleCollisionApprox, merkleCollisionApprox_eq_sub]

/-- Helper bound on `exp (-n * q) - (1 - q) ^ n` for `0 ≤ q ≤ 1`. -/
private theorem exp_neg_mul_sub_one_sub_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ Real.exp (-((k + 1 : ℕ) : ℝ) * q) - (1 - q) ^ (k + 1) ∧
    Real.exp (-((k + 1 : ℕ) : ℝ) * q) - (1 - q) ^ (k + 1) ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) * (q ^ 2 / 2) := by
  have ha : 0 ≤ 1 - q := by linarith
  have hab : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have hexp_pow : Real.exp (-((k + 1 : ℕ) : ℝ) * q) = Real.exp (-q) ^ (k + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_pow]
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ ha hab _), ?_⟩
  have hdiff : Real.exp (-q) ^ (k + 1) - (1 - q) ^ (k + 1) =
      (Real.exp (-q) - (1 - q)) *
        ∑ j ∈ Finset.range (k + 1), Real.exp (-q) ^ j * (1 - q) ^ (k - j) := by
    have h := geom_sum₂_mul (Real.exp (-q)) (1 - q) (k + 1)
    have hsimp : ∑ j ∈ Finset.range (k + 1), Real.exp (-q) ^ j * (1 - q) ^ (k + 1 - 1 - j) =
        ∑ j ∈ Finset.range (k + 1), Real.exp (-q) ^ j * (1 - q) ^ (k - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hsimp] at h
    linarith
  have hsum :
      ∑ j ∈ Finset.range (k + 1), Real.exp (-q) ^ j * (1 - q) ^ (k - j) ≤
        ((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) := by
    calc ∑ j ∈ Finset.range (k + 1), Real.exp (-q) ^ j * (1 - q) ^ (k - j)
        ≤ ∑ _j ∈ Finset.range (k + 1), Real.exp (-(k : ℝ) * q) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : (1 - q) ^ (k - j) ≤ Real.exp (-q) ^ (k - j) := pow_le_pow_left₀ ha hab _
          calc Real.exp (-q) ^ j * (1 - q) ^ (k - j)
              ≤ Real.exp (-q) ^ j * Real.exp (-q) ^ (k - j) :=
                mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.exp_pos _).le _)
            _ = Real.exp (-q) ^ (j + (k - j)) := by rw [← pow_add]
            _ = Real.exp (-q) ^ k := by rw [Nat.add_sub_of_le hjk]
            _ = Real.exp (-(k : ℝ) * q) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hstep := (exp_neg_sub_one_sub_bounds hq0).2
  rw [hdiff]
  calc (Real.exp (-q) - (1 - q)) *
        ∑ j ∈ Finset.range (k + 1), Real.exp (-q) ^ j * (1 - q) ^ (k - j)
      ≤ (q ^ 2 / 2) * (((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q)) := by
        refine mul_le_mul hstep hsum ?_ (by positivity)
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg ha _)
    _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) * (q ^ 2 / 2) := by ring

/-- Upper bound on the positive overshoot of `merkleCollisionApprox` over `merkleCollisionProb`:
for `0 ≤ q ≤ 1`, `merkleCollisionApprox q k - merkleCollisionProb q k ≤ q² / 2`. -/
theorem merkleCollisionApprox_sub_prob_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    merkleCollisionApprox q k - merkleCollisionProb q k ≤ q ^ 2 / 2 := by
  rw [merkleCollisionApprox_eq_sub, merkleCollisionProb_eq_one_sub_pow]
  have h1 := (exp_neg_sub_one_sub_bounds hq0).2
  have h2 := (exp_neg_mul_sub_one_sub_pow_le hq0 hq1 k).1
  linarith

/-- Upper bound on the undershoot of `merkleCollisionApprox` below `merkleCollisionProb`:
for `0 ≤ q ≤ 1`, `merkleCollisionProb q k - merkleCollisionApprox q k ≤ (k + 1) * q² / 2`. -/
theorem merkleCollisionProb_sub_approx_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    merkleCollisionProb q k - merkleCollisionApprox q k ≤ ((k + 1 : ℕ) : ℝ) * q ^ 2 / 2 := by
  rw [merkleCollisionApprox_eq_sub, merkleCollisionProb_eq_one_sub_pow]
  have h1 := (exp_neg_sub_one_sub_bounds hq0).1
  have h2 := (exp_neg_mul_sub_one_sub_pow_le hq0 hq1 k).2
  have hexp1 : Real.exp (-(k : ℝ) * q) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 : ((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) * (q ^ 2 / 2) ≤
      ((k + 1 : ℕ) : ℝ) * 1 * (q ^ 2 / 2) := by
    gcongr
  linarith

/-- **Uniform-in-`k` approximation error bound**: for all `0 ≤ q ≤ 1 / 2` and all `k : ℕ`,
`|merkleCollisionApprox q k - merkleCollisionProb q k| ≤ q / 2`.
In particular, for every hash length `m ≥ 1` and every path length `k : ℕ`, Formula (2) agrees
with Formula (1) to within `2^{-(m + 1)}` uniformly in `k`. -/
theorem abs_merkleCollisionApprox_sub_prob_le_half {q : ℝ} (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2)
    (k : ℕ) :
    |merkleCollisionApprox q k - merkleCollisionProb q k| ≤ q / 2 := by
  have hq1 : q ≤ 1 := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · -- Show `merkleCollisionProb q k - merkleCollisionApprox q k ≤ q / 2`.
    rw [merkleCollisionApprox_eq_sub, merkleCollisionProb_eq_one_sub_pow]
    have h1 := (exp_neg_sub_one_sub_bounds hq0).1
    have h2 := (exp_neg_mul_sub_one_sub_pow_le hq0 hq1 k).2
    set x : ℝ := (k : ℝ) * q
    have hx : 0 ≤ x := by positivity
    have hquad : 2 * x ≤ Real.exp x := by
      have hqexp := Real.quadratic_le_exp_of_nonneg hx
      nlinarith [sq_nonneg (x - 1)]
    have hxexp : x * Real.exp (-x) ≤ 1 / 2 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x)]
      linarith
    have hqexp1 : q * Real.exp (-x) ≤ 1 / 2 := by
      have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hfactor : ((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) * q ≤ 1 := by
      have hsplit : ((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) * q =
          x * Real.exp (-x) + q * Real.exp (-x) := by
        have harg : -(k : ℝ) * q = -x := by simp only [x]; ring
        rw [harg]
        simp only [x, Nat.cast_add, Nat.cast_one]
        ring
      linarith
    have hprod : ((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) * (q ^ 2 / 2) ≤ q / 2 := by
      have hrewrite : ((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) * (q ^ 2 / 2) =
          (((k + 1 : ℕ) : ℝ) * Real.exp (-(k : ℝ) * q) * q) * (q / 2) := by ring
      rw [hrewrite]
      nlinarith
    linarith
  · have hup := merkleCollisionApprox_sub_prob_le hq0 hq1 k
    nlinarith

/-- Uniform-in-`k` error bound specialized to Formulas (1) and (2): for `m ≥ 1` and all `k : ℕ`,
`|merkleCollisionApproxStandard m k - merkleCollisionProbStandard m k| ≤ 2⁻ᵐ / 2`. -/
theorem abs_merkleCollisionApproxStandard_sub_prob_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    |merkleCollisionApproxStandard m k - merkleCollisionProbStandard m k| ≤
      (2 : ℝ)⁻¹ ^ m / 2 := by
  have hqhalf : (2 : ℝ)⁻¹ ^ m ≤ 1 / 2 := by
    calc (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 2 := by norm_num
  rw [merkleCollisionApproxStandard_eq_merkleCollisionApprox,
    merkleCollisionProbStandard_eq_merkleCollisionProb]
  exact abs_merkleCollisionApprox_sub_prob_le_half (by positivity) hqhalf k

/-! ### Formalization Note: Overshoot of Formula (2) Above `1` for Large `k` -/

/-- For every `q > 0`, the `k → ∞` limit of `merkleCollisionApprox q k` is `q + exp (-q)`, which
is strictly greater than `1` (because `1 - q < exp (-q)` for `q > 0`). -/
theorem one_lt_merkleCollisionApprox_limit {q : ℝ} (hq : 0 < q) :
    1 < q + Real.exp (-q) ∧
      Tendsto (fun k : ℕ ↦ merkleCollisionApprox q k) atTop (𝓝 (q + Real.exp (-q))) := by
  refine ⟨?_, ?_⟩
  · have hlt : 1 - q < Real.exp (-q) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr hq.ne')
      linarith
    linarith
  · have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-((k + 1 : ℕ) : ℝ) * q)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun k : ℕ ↦ -((k + 1 : ℕ) : ℝ) * q) atTop atBot := by
        have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hq
        have h2 : Tendsto (fun k : ℕ ↦ -(((k + 1 : ℕ) : ℝ) * q)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp h1
        simpa only [neg_mul] using h2
      exact Real.tendsto_exp_atBot.comp hneg
    have hsub := tendsto_const_nhds (x := q + Real.exp (-q)) |>.sub hlim
    simpa only [merkleCollisionApprox_eq_sub, sub_zero] using hsub

/-- Concrete witness of the Formula (2) overshoot above `1` (Formalization Note): for `m = 1`
and `k = 4`, Formula (2) evaluates strictly above `1` (`> 1`), whereas exact Formula (1) stays
strictly below `1` (`31 / 32`). -/
theorem one_lt_merkleCollisionApproxStandard_one_four :
    1 < merkleCollisionApproxStandard 1 4 ∧ merkleCollisionProbStandard 1 4 = 31 / 32 := by
  refine ⟨?_, ?_⟩
  · rw [merkleCollisionApproxStandard_eq_sub]
    have hq : (2 : ℝ)⁻¹ ^ 1 = 1 / 2 := by norm_num
    rw [hq]
    have h2 : Real.exp (-((4 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) < 1 / 10 := by
      have harg : -((4 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = -(5 / 2 : ℝ) := by norm_num
      rw [harg, Real.exp_neg]
      have hexp1 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow5 : (10 : ℝ) < Real.exp (5 / 2 : ℝ) := by
        have hsq : Real.exp (5 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 5 := by
          rw [sq, ← Real.exp_add, ← Real.exp_nat_mul]
          norm_num
        have hgt : (100 : ℝ) < Real.exp 1 ^ 5 := by
          have : (27 / 10 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
            pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
          linarith [show (100 : ℝ) < (27 / 10 : ℝ) ^ 5 by norm_num]
        nlinarith [Real.exp_pos (5 / 2 : ℝ)]
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos (5 / 2 : ℝ))]
      linarith
    have h3 : (3 / 5 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have hexp1 : Real.exp 1 < (25 : ℝ) / 9 := by linarith [Real.exp_one_lt_d9]
      have hhalf_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hhalf : Real.exp (1 / 2 : ℝ) < 5 / 3 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos (1 / 2 : ℝ))]
      linarith
    linarith
  · rw [merkleCollisionProbStandard_eq_one_sub_pow]
    norm_num

/-! ### Critical Path Length `k = 2^m`, Limit `1 - 1 / e ≈ 0.63`, and `m = 4, k = 16` -/

/-- Formula (2) specialized to `k = 2^m` (Section 4.1, line 232):
`2⁻ᵐ + exp (-2⁻ᵐ) * (1 - e⁻¹)`. -/
theorem merkleCollisionApproxStandard_two_pow (m : ℕ) :
    merkleCollisionApproxStandard m (2 ^ m) =
      (2 : ℝ)⁻¹ ^ m + Real.exp (-((2 : ℝ)⁻¹ ^ m)) * (1 - (Real.exp 1)⁻¹) := by
  rw [merkleCollisionApproxStandard_eq]
  have hprod : -((2 ^ m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m = -1 := by
    have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, neg_mul, mul_inv_cancel₀ hne]
  rw [hprod, Real.exp_neg 1]

/-- Asymptotic limit of Formula (2) at `k = 2^m` as `m → ∞` (Section 4.1, line 237):
`merkleCollisionApproxStandard m (2^m) → 1 - e⁻¹`. -/
theorem tendsto_merkleCollisionApproxStandard_two_pow :
    Tendsto (fun m : ℕ ↦ merkleCollisionApproxStandard m (2 ^ m)) atTop
      (𝓝 (1 - (Real.exp 1)⁻¹)) := by
  have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-((2 : ℝ)⁻¹ ^ m))) atTop (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto (-0)).comp hpow.neg
  have hlim :
      Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m + Real.exp (-((2 : ℝ)⁻¹ ^ m)) * (1 - (Real.exp 1)⁻¹))
        atTop (𝓝 (0 + Real.exp (-0) * (1 - (Real.exp 1)⁻¹))) :=
    hpow.add (hexp.mul_const (1 - (Real.exp 1)⁻¹))
  simpa only [merkleCollisionApproxStandard_two_pow, neg_zero, Real.exp_zero, one_mul, zero_add]
    using hlim

/-- Asymptotic limit of exact Formula (1) at `k = 2^m` as `m → ∞` (Section 4.1, line 237):
`merkleCollisionProbStandard m (2^m) → 1 - e⁻¹`. -/
theorem tendsto_merkleCollisionProbStandard_two_pow :
    Tendsto (fun m : ℕ ↦ merkleCollisionProbStandard m (2 ^ m)) atTop (𝓝 (1 - (Real.exp 1)⁻¹)) := by
  have hdiff : Tendsto
      (fun m : ℕ ↦ merkleCollisionProbStandard m (2 ^ m) - merkleCollisionApproxStandard m (2 ^ m))
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m / 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [zero_div] using hpow.div_const 2
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_merkleCollisionApproxStandard_sub_prob_le hm (2 ^ m)
  have hsum := hdiff.add tendsto_merkleCollisionApproxStandard_two_pow
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Numerical enclosure of `1 - e⁻¹` confirming `1 - 1 / e ≈ 0.63` (Section 4.1, line 237):
`0.632 < 1 - e⁻¹ < 0.633`. -/
theorem one_sub_inv_exp_bounds :
    (632 : ℝ) / 1000 < 1 - (Real.exp 1)⁻¹ ∧ 1 - (Real.exp 1)⁻¹ < (633 : ℝ) / 1000 := by
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  have hpos := Real.exp_pos 1
  have hinv_lt : (Real.exp 1)⁻¹ < 368 / 1000 := by
    rw [inv_lt_iff_one_lt_mul₀ hpos]
    linarith
  have hinv_gt : 367 / 1000 < (Real.exp 1)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hpos]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Explicit numerical verification for `m = 4, k = 2^4 = 16` (Section 4.1, line 241):
`P(r = r') = 1 - (15/16)^17` strictly exceeds `50%` and lies in `(0.66, 0.67)`. -/
theorem merkleCollisionProbStandard_four_sixteen_bounds :
    (1 / 2 : ℝ) < merkleCollisionProbStandard 4 16 ∧
      (66 : ℝ) / 100 < merkleCollisionProbStandard 4 16 ∧
      merkleCollisionProbStandard 4 16 < (67 : ℝ) / 100 := by
  rw [merkleCollisionProbStandard_eq_one_sub_pow]
  norm_num

/-! ### Practical Blockchain Security Bounds (Section 4.1, line 363) -/

/-- Practical Ethereum parameter bound (Section 4.1, line 363): for Keccak-256 (`m = 256`) and
Merkle path length `k ≤ 56`, the root collision probability is at most `57 * 2⁻²⁵⁶ < 2⁻²⁵⁰`. -/
theorem ethereum_merkle_collision_bound {k : ℕ} (hk : k ≤ 56) :
    merkleCollisionProbStandard 256 k ≤ 57 * (2 : ℝ)⁻¹ ^ 256 ∧
      merkleCollisionProbStandard 256 k < (2 : ℝ)⁻¹ ^ 250 := by
  have h1 : merkleCollisionProbStandard 256 k ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 256 :=
    merkleCollisionProbStandard_le_mul 256 k
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ 57 := by exact_mod_cast Nat.succ_le_succ hk
  have h2 : merkleCollisionProbStandard 256 k ≤ 57 * (2 : ℝ)⁻¹ ^ 256 :=
    h1.trans (mul_le_mul_of_nonneg_right hk' (by positivity))
  refine ⟨h2, lt_of_le_of_lt h2 ?_⟩
  have hpow : (2 : ℝ)⁻¹ ^ 256 = (2 : ℝ)⁻¹ ^ 6 * (2 : ℝ)⁻¹ ^ 250 := by
    rw [← pow_add]
  rw [hpow, ← mul_assoc]
  have hlt : 57 * (2 : ℝ)⁻¹ ^ 6 < 1 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 250 := by positivity
  nlinarith

/-- Modern blockchain parameter bound (Section 4.1, line 363): for `m ≥ 128` and `k ≤ 64`,
the root collision probability is at most `65 * 2⁻¹²⁸ < 2⁻¹²¹`. -/
theorem modern_blockchain_merkle_collision_bound {m k : ℕ} (hm : 128 ≤ m) (hk : k ≤ 64) :
    merkleCollisionProbStandard m k ≤ 65 * (2 : ℝ)⁻¹ ^ 128 ∧
      merkleCollisionProbStandard m k < (2 : ℝ)⁻¹ ^ 121 := by
  have h1 : merkleCollisionProbStandard m k ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m :=
    merkleCollisionProbStandard_le_mul m k
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ 65 := by exact_mod_cast Nat.succ_le_succ hk
  have hm' : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ 128 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h2 : merkleCollisionProbStandard m k ≤ 65 * (2 : ℝ)⁻¹ ^ 128 := by
    calc merkleCollisionProbStandard m k
        ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m := h1
      _ ≤ 65 * (2 : ℝ)⁻¹ ^ 128 := mul_le_mul hk' hm' (by positivity) (by norm_num)
  refine ⟨h2, lt_of_le_of_lt h2 ?_⟩
  have hpow : (2 : ℝ)⁻¹ ^ 128 = (2 : ℝ)⁻¹ ^ 7 * (2 : ℝ)⁻¹ ^ 121 := by
    rw [← pow_add]
  rw [hpow, ← mul_assoc]
  have hlt : 65 * (2 : ℝ)⁻¹ ^ 7 < 1 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 121 := by positivity
  nlinarith

end Papers.arxiv_2402_04367
