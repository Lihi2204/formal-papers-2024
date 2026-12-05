module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, "Completely greedy coin
   sets", arXiv:2407.19137, https://arxiv.org/abs/2407.19137v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2407_19137.CompleteGreediness
public import Papers.arxiv_2407_19137.CostBounds
public import Papers.arxiv_2407_19137.Defs
public import Papers.arxiv_2407_19137.ProductSum
public import Papers.arxiv_2407_19137.SumLowerBound

import Mathlib.Tactic

/-!
# Main Asymptotic Lower Bound for Infinite Completely Greedy Coin Sets

This module formalizes Theorem 7 (`theorem_icg_lb`) and its variants from Section 4 of Andrew J.
Young, *"Completely greedy coin sets"* (`arXiv:2407.19137`), proving that every infinite
completely greedy coin set `C` satisfies
`limsup_{N → ∞} cost(N ; C) / ((⌊log₂(N - 1)⌋ + 2) * N) ≥ 1 / 2`,
together with intended-domain instantiation checks on the infinite binary coin set.

## Main declarations

* `Papers.arxiv_2407_19137.icgRatio`: normalized cumulative cost ratio
  `totalCost C N / ((⌊log₂(N - 1)⌋ + 2) * N)`.
* `Papers.arxiv_2407_19137.frequently_icgRatio_ge`: for every `ε > 0`, `1 / 2 - ε ≤ icgRatio C N`
  holds frequently as `N → ∞`.
* `Papers.arxiv_2407_19137.theorem_icg_lb`, `Papers.arxiv_2407_19137.theorem_icg_lb_real`,
  `Papers.arxiv_2407_19137.theorem_icg_lb_natLog`: `EReal`, real-valued, and integer-logarithm
  forms of the `1 / 2` `limsup` lower bound.
* `Papers.arxiv_2407_19137.binaryCoinSet_theorem_icg_lb`: concrete instantiation of the main
  asymptotic lower bound on `binaryCoinSet`.

## Source correspondence

* Section 4, main theorem (Theorem 7): `icgRatio`,
  `frequently_icgRatio_ge`, `theorem_icg_lb`, `theorem_icg_lb_real`, `theorem_icg_lb_natLog`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_19137

open Filter

/-! ### Main asymptotic lower bound (`theorem_icg_lb`) -/

/-- Normalized cumulative cost ratio for infinite completely greedy coin sets. -/
noncomputable def icgRatio (C : Set ℕ) (N : ℕ) : ℝ :=
  (totalCost C N : ℝ) / ((⌊Real.log (N - 1) / Real.log 2⌋₊ + 2 : ℝ) * N)

/-- Definitional unfolding lemma for `icgRatio`. -/
theorem icgRatio_def (C : Set ℕ) (N : ℕ) :
    icgRatio C N = (totalCost C N : ℝ) / ((⌊Real.log (N - 1) / Real.log 2⌋₊ + 2 : ℝ) * N) :=
  rfl

/-- For every `ε > 0`, `1 / 2 - ε ≤ icgRatio C N` holds frequently as `N → ∞`. -/
theorem frequently_icgRatio_ge {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N in Filter.atTop, 1 / 2 - ε ≤ icgRatio C N := by
  obtain ⟨E, hE0, hEtend, hElb⟩ := lemma_sum_lb hC hinf hcg
  obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_atTop.mp hEtend) (ε / 4) (by positivity)
  set n₀ := max (max n₁ 6) (Nat.ceil (6 / ε) + 1)
  rw [Filter.frequently_atTop]
  intro M
  set n := max n₀ M
  set N := coin C (n + 1) - 1
  have hn_le_N : n ≤ N := by
    have hcn1 := le_coin_of_infinite hC hinf (n + 1)
    omega
  refine ⟨N, by omega, ?_⟩
  have hcn_lt : coin C n < coin C (n + 1) :=
    coin_lt_coin_of_infinite hinf (by omega) (Nat.lt_succ_self n)
  have hcn_ge16 : 16 ≤ coin C n := by
    have hp := two_pow_sub_two_le_coin_of_infinite hC hinf hcg (by omega : 1 ≤ n)
    have h16 : 16 ≤ 2 ^ (n - 2) := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hN_ge16 : 16 ≤ N := by omega
  have hcount : coinCount C N = n :=
    (coinCount_eq_iff_of_infinite hC hinf (by omega : 1 ≤ n)).mpr ⟨by omega, by omega⟩
  have hD_ge_n : (n : ℝ) ≤ (⌊Real.log ((N : ℝ) - 1) / Real.log 2⌋₊ + 2 : ℝ) := by
    have h := coinCount_le_log_add_two_real hC hcg (by omega : 2 ≤ N)
    rwa [hcount] at h
  set D : ℝ := (⌊Real.log ((N : ℝ) - 1) / Real.log 2⌋₊ + 2 : ℝ)
  have hD_pos : 0 < D := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    linarith
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (16 : ℝ) ≤ N := by exact_mod_cast hN_ge16
    linarith
  have hNm1_le : (N : ℝ) - 1 ≤ coin C (n + 1) := by
    have h1 : (N : ℝ) ≤ coin C (n + 1) := by exact_mod_cast (by omega : N ≤ coin C (n + 1))
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) - 1) / Real.log 2 := by
    refine div_nonneg (Real.log_nonneg ?_) hlog2.le
    have : (16 : ℝ) ≤ N := by exact_mod_cast hN_ge16
    linarith
  have hD_le_seqS : D - 3 ≤ (seqS C n : ℝ) := by
    have hfl : (⌊Real.log ((N : ℝ) - 1) / Real.log 2⌋₊ : ℝ) ≤
        Real.log ((N : ℝ) - 1) / Real.log 2 := Nat.floor_le hlog_nonneg
    have hlog_cmp : Real.log ((N : ℝ) - 1) ≤ Real.log (coin C (n + 1)) :=
      Real.log_le_log hNm1_pos hNm1_le
    have hdiv_cmp : Real.log ((N : ℝ) - 1) / Real.log 2 ≤
        Real.log (coin C (n + 1)) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_cmp hlog2.le
    have hs_lb := log_coin_sub_one_le_seqS hC hinf n
    dsimp [D]
    linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) * coin C (n + 1) :=
    mul_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)))
  have hdist := hn₁ n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hE0 n) hden_pos.le),
    div_lt_iff₀ hden_pos] at hdist
  have hEn_le : E n ≤ (ε / 4) * D * coin C (n + 1) := by
    have h1 : E n ≤ (ε / 4) * (n * coin C (n + 1)) := hdist.le
    have h2 : (ε / 4) * (n * coin C (n + 1)) ≤ (ε / 4) * (D * coin C (n + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD_ge_n (Nat.cast_nonneg _))
        (by positivity)
    linarith
  have htc_lb : ((1 / 2 - ε / 2) * D) * N ≤ (totalCost C N : ℝ) := by
    have hElb' := hElb n (by omega)
    have h1 : ((seqS C n : ℝ) / 2 - (ε / 4) * D) * coin C (n + 1) ≤ (totalCost C N : ℝ) := by
      dsimp [N]; linarith
    have h2 : (1 / 2 - ε / 2) * D ≤ (seqS C n : ℝ) / 2 - (ε / 4) * D := by
      have hceil : 6 / ε ≤ (n : ℝ) := by
        have h1 : 6 / ε ≤ (Nat.ceil (6 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (6 / ε) : ℝ) ≤ n := by exact_mod_cast (by omega : Nat.ceil (6 / ε) ≤ n)
        exact h1.trans h2
      have h3_le : 3 / 2 ≤ (ε / 4) * D := by
        have hD6 : 6 / ε ≤ D := hceil.trans hD_ge_n
        have hmul := mul_le_mul_of_nonneg_left hD6 (by positivity : (0 : ℝ) ≤ ε / 4)
        have hsimp : ε / 4 * (6 / ε) = 3 / 2 := by field_simp [hε.ne']; norm_num
        linarith
      linarith
    have hN_le_c : (N : ℝ) ≤ coin C (n + 1) := by
      exact_mod_cast (by omega : N ≤ coin C (n + 1))
    by_cases hsign : 0 ≤ 1 / 2 - ε / 2
    · calc ((1 / 2 - ε / 2) * D) * N
          ≤ ((1 / 2 - ε / 2) * D) * coin C (n + 1) :=
            mul_le_mul_of_nonneg_left hN_le_c (mul_nonneg hsign hD_pos.le)
        _ ≤ ((seqS C n : ℝ) / 2 - (ε / 4) * D) * coin C (n + 1) :=
            mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ ≤ (totalCost C N : ℝ) := h1
    · push Not at hsign
      have hneg1 : ((1 / 2 - ε / 2) * D) * N ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hsign.le hD_pos.le)
          hNR_pos.le
      exact hneg1.trans (Nat.cast_nonneg _)
  rw [icgRatio, le_div_iff₀ (mul_pos hD_pos hNR_pos)]
  calc (1 / 2 - ε) * (D * N)
      ≤ (1 / 2 - ε / 2) * (D * N) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hD_pos.le hNR_pos.le)
    _ = ((1 / 2 - ε / 2) * D) * N := by ring
    _ ≤ (totalCost C N : ℝ) := htc_lb

/-- Main theorem (Theorem 7): for every infinite completely greedy coin set `C`,
`limsup_{N → ∞} totalCost C N / ((⌊log₂(N - 1)⌋ + 2) * N) ≥ 1 / 2`. -/
theorem theorem_icg_lb {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) :
    (1 / 2 : EReal) ≤ Filter.limsup (fun N : ℕ ↦ (icgRatio C N : EReal)) Filter.atTop := by
  by_contra hlt
  rw [not_le] at hlt
  set L := Filter.limsup (fun N : ℕ ↦ (icgRatio C N : EReal)) Filter.atTop
  have hfreq_bound : ∀ k : ℕ, ((1 / 2 - 1 / ((k : ℝ) + 3) : ℝ) : EReal) ≤ L := by
    intro k
    have hfreq := frequently_icgRatio_ge hC hinf hcg
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 3))
    exact Filter.le_limsup_of_frequently_le
      (hfreq.mono fun N hN ↦ EReal.coe_le_coe_iff.mpr hN)
  have hne_top : L ≠ ⊤ := hlt.ne_top
  have hne_bot : L ≠ ⊥ := by
    intro hbot
    have h0 := hfreq_bound 0
    rw [hbot] at h0
    exact absurd h0 (by decide)
  set r : ℝ := L.toReal
  have hL_eq : L = (r : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  rw [hL_eq] at hlt hfreq_bound
  have hr_lt : r < 1 / 2 := EReal.coe_lt_coe_iff.mp hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 / 2 - r))
  have hpos : 0 < 1 / 2 - r := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have h1 : 1 / ((k : ℝ) + 3) < 1 / 2 - r := by
    rw [div_lt_iff₀ hk_pos]
    rw [div_lt_iff₀ hpos] at hk
    linarith
  have hle := EReal.coe_le_coe_iff.mp (hfreq_bound k)
  linarith

/-- Real-valued `limsup` form of `theorem_icg_lb` when `icgRatio C` is eventually bounded above. -/
theorem theorem_icg_lb_real {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (icgRatio C)) :
    (1 / 2 : ℝ) ≤ Filter.limsup (icgRatio C) Filter.atTop := by
  by_contra hlt
  rw [not_le] at hlt
  set L := Filter.limsup (icgRatio C) Filter.atTop
  set ε := (1 / 2 - L) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hle : 1 / 2 - ε ≤ L :=
    Filter.le_limsup_of_frequently_le (frequently_icgRatio_ge hC hinf hcg hε) hbdd
  dsimp [ε] at hle
  linarith

/-- Integer-logarithm `limsup` form of `theorem_icg_lb` using `Nat.log 2 (N - 1)`. -/
theorem theorem_icg_lb_natLog {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) :
    (1 / 2 : EReal) ≤
      Filter.limsup
        (fun N : ℕ ↦
          (((totalCost C N : ℝ) / (((Nat.log 2 (N - 1) : ℝ) + 2) * N) : ℝ) : EReal))
        Filter.atTop := by
  have hle_event :
      (fun N : ℕ ↦ (icgRatio C N : EReal)) ≤ᶠ[Filter.atTop]
        (fun N : ℕ ↦
          (((totalCost C N : ℝ) / (((Nat.log 2 (N - 1) : ℝ) + 2) * N) : ℝ) : EReal)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    rw [EReal.coe_le_coe_iff, icgRatio]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hpow : (2 : ℝ) ^ Nat.log 2 (N - 1) ≤ (N : ℝ) - 1 := by
      have h1 : 2 ^ Nat.log 2 (N - 1) ≤ N - 1 := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ Nat.log 2 (N - 1) : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h2
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h2
      exact h2
    have hlog_le : (Nat.log 2 (N - 1) : ℝ) ≤ Real.log ((N : ℝ) - 1) / Real.log 2 := by
      rw [le_div_iff₀ hlog2, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    have hnat_le_fl : Nat.log 2 (N - 1) ≤ ⌊Real.log ((N : ℝ) - 1) / Real.log 2⌋₊ :=
      Nat.le_floor hlog_le
    have hden1 : (0 : ℝ) < ((Nat.log 2 (N - 1) : ℝ) + 2) * N := by positivity
    have hden2 : ((Nat.log 2 (N - 1) : ℝ) + 2) * N ≤
        (⌊Real.log ((N : ℝ) - 1) / Real.log 2⌋₊ + 2 : ℝ) * N := by
      have hflR : (Nat.log 2 (N - 1) : ℝ) ≤ ⌊Real.log ((N : ℝ) - 1) / Real.log 2⌋₊ := by
        exact_mod_cast hnat_le_fl
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg (totalCost C N)) hden1 hden2
  exact (theorem_icg_lb hC hinf hcg).trans (Filter.limsup_le_limsup hle_event)

/-- Intended-domain instantiation of `theorem_icg_lb` on the infinite binary coin set
`binaryCoinSet`, verifying joint satisfiability of `IsCoinSet`, `Infinite`, and
`IsCompletelyGreedy`. -/
theorem binaryCoinSet_theorem_icg_lb :
    (1 / 2 : EReal) ≤
      Filter.limsup (fun N : ℕ ↦ (icgRatio binaryCoinSet N : EReal)) Filter.atTop :=
  theorem_icg_lb isCoinSet_binaryCoinSet binaryCoinSet_infinite
    binaryCoinSet_completelyGreedy_completelyUnique.1

end Papers.arxiv_2407_19137
