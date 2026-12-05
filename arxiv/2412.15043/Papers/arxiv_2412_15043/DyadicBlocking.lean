/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import Papers.arxiv_2412_15043.Haar

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dyadic Blocking Procedure for Non-Identically Distributed Sums

This module formalizes the dyadic blocking index hierarchy, variance-time rescaling, and dyadic
block variance bounds used in the functional Komlós–Major–Tusnády construction for independent
non-identically distributed random variables.

## Main declarations

* `Papers.arxiv_2412_15043.minBlockSize`, `Papers.arxiv_2412_15043.blockMaxLevel`: minimum
  block size $n_{\min} = \lfloor 2 C_{\max} / C_{\min} \rfloor + 1$ and top dyadic resolution
  $M = \lfloor \log_2 (n / n_{\min}) \rfloor$, with
  `Papers.arxiv_2412_15043.n_min_gt_two_mul_div`,
  `Papers.arxiv_2412_15043.two_le_minBlockSize`, and
  `Papers.arxiv_2412_15043.blockMaxLevel_bounds`.
* `Papers.arxiv_2412_15043.blockIndices`, `Papers.arxiv_2412_15043.blockOddIndices`,
  `Papers.arxiv_2412_15043.blockEvenIndices`: levelwise index sets $J_m$, $J_m^1$, $J_m^2$ with
  cardinality bounds, `Papers.arxiv_2412_15043.blockIndices_disjUnion_odd_even`, and the exact
  disjoint partition of `Finset.Icc 1 n` across levels `0 ≤ m ≤ M`.
* `Papers.arxiv_2412_15043.blockDesignPoint`: rescaled grid points $t_i^m = t_{i 2^{M-m}}$.
* `Papers.arxiv_2412_15043.blockDensity`, `Papers.arxiv_2412_15043.blockTimeScale`,
  `Papers.arxiv_2412_15043.blockTimeInv`: piecewise-constant variance density $\beta_m$,
  normalized cumulative variance map $b_m : [0, 1] \to [0, 1]$, and inverse
  $a_m : [0, 1] \to [0, 1]$, with `Papers.arxiv_2412_15043.blockTimeScale_eq_sum`,
  `Papers.arxiv_2412_15043.blockTimeScale_sub_step`,
  `Papers.arxiv_2412_15043.blockTimeInv_eq_sInf_lt`,
  `Papers.arxiv_2412_15043.blockTimeScale_lipschitzOn`,
  `Papers.arxiv_2412_15043.blockTimeInv_lipschitzOn`, and
  `Papers.arxiv_2412_15043.holderHalfBall_comp_blockTimeInv`.
* `Papers.arxiv_2412_15043.dyadicBlockIdx`, `Papers.arxiv_2412_15043.blockVarSum`: dyadic
  index blocks $I_{k, j}^m$ (0-indexed in `j < 2 ^ k`) and block variance sums $B_{k, j}^m$, with
  `Papers.arxiv_2412_15043.dyadicBlockIdx_zero`,
  `Papers.arxiv_2412_15043.dyadicBlockIdx_split`, `Papers.arxiv_2412_15043.prop_IMKJ`,
  `Papers.arxiv_2412_15043.prop_P_B1`, and `Papers.arxiv_2412_15043.prop_P_B2`.

## Source correspondence

* `main.tex`: Section 5.1 (`\label{sec:SNot}`, lines 763–875),
  including Propositions `\label{Prop-IMKJ}`, and the levelwise
  odd/even decomposition $J_m = J_m^1 + J_m^2$ (lines 1083–1093).

## Formalization Notes

* In Section 5.1 of `main.tex`, $\beta_m$ (line 806) writes
  $t_{n_m}^n$ for $t_{n_m}^m$, line 835 repeats $I_{k+1, 2j-1}^m + I_{k+1, 2j-1}^m$ for
  $I_{k+1, 2j-1}^m + I_{k+1, 2j}^m$, and Propositions `P B1`–`P B2` (lines 863, 871) state
  $k = 0, \dots, M - 1$ rather than $k = 0, \dots, m - 1$ (cf. line 832 and Lemma `L B5`).
-/

@[expose] public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory MeasureTheory Set
open scoped BigOperators

/-! ### Minimum Block Size and Top Resolution Level -/

section BlockParameters

/-- Minimum block size `n_min = ⌊2 * Cmax / Cmin⌋₊ + 1`. -/
noncomputable def minBlockSize (Cmin Cmax : ℝ) : ℕ := Nat.floor (2 * Cmax / Cmin) + 1

lemma minBlockSize_def (Cmin Cmax : ℝ) :
    minBlockSize Cmin Cmax = Nat.floor (2 * Cmax / Cmin) + 1 := rfl

@[simp] lemma minBlockSize_pos (Cmin Cmax : ℝ) : 0 < minBlockSize Cmin Cmax := by
  rw [minBlockSize_def]; omega

/-- Strict lower bound `2 * Cmax / Cmin < minBlockSize Cmin Cmax`. -/
lemma n_min_gt_two_mul_div (Cmin Cmax : ℝ) : 2 * Cmax / Cmin < (minBlockSize Cmin Cmax : ℝ) := by
  rw [minBlockSize_def]; push_cast; exact Nat.lt_floor_add_one _

/-- When `0 < Cmin ≤ Cmax`, `minBlockSize Cmin Cmax ≥ 3`. -/
lemma two_le_minBlockSize {Cmin Cmax : ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) :
    3 ≤ minBlockSize Cmin Cmax := by
  rw [minBlockSize_def]
  have h2 : (2 : ℝ) ≤ 2 * Cmax / Cmin := (le_div_iff₀ hCmin).mpr (by linarith)
  have hfloor : 2 ≤ Nat.floor (2 * Cmax / Cmin) := Nat.le_floor (by exact_mod_cast h2)
  omega

/-- Top dyadic resolution level `M = ⌊log₂ (n / nMin)⌋`. -/
def blockMaxLevel (n nMin : ℕ) : ℕ := Nat.log 2 (n / nMin)

lemma blockMaxLevel_def (n nMin : ℕ) : blockMaxLevel n nMin = Nat.log 2 (n / nMin) := rfl

@[simp] lemma blockMaxLevel_zero (nMin : ℕ) : blockMaxLevel 0 nMin = 0 := by
  simp [blockMaxLevel_def]

/-- Dyadic bounds `nMin * 2 ^ M ≤ n < nMin * 2 ^ (M + 1)` when `0 < nMin ≤ n`. -/
theorem blockMaxLevel_bounds {n nMin : ℕ} (hnMin : 0 < nMin) (hn : nMin ≤ n) :
    nMin * 2 ^ blockMaxLevel n nMin ≤ n ∧ n < nMin * 2 ^ (blockMaxLevel n nMin + 1) := by
  rw [blockMaxLevel_def]
  have hdiv : 0 < n / nMin := Nat.div_pos hn hnMin
  refine ⟨(Nat.mul_le_mul_left nMin (Nat.pow_log_le_self 2 hdiv.ne')).trans
    (Nat.mul_div_le n nMin), ?_⟩
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / nMin)
  calc n = nMin * (n / nMin) + n % nMin := (Nat.div_add_mod n nMin).symm
    _ < nMin * (n / nMin) + nMin := by gcongr; exact Nat.mod_lt n hnMin
    _ = nMin * (n / nMin + 1) := by ring
    _ ≤ nMin * 2 ^ (Nat.log 2 (n / nMin) + 1) := Nat.mul_le_mul_left nMin hlt

end BlockParameters

/-! ### Levelwise Block Index Sets and Odd/Even Decomposition -/

section BlockIndices

/-- Level-`m` block index set `J_m = {i | 1 ≤ i ≤ n / 2 ^ (M - m)}`. -/
def blockIndices (n M m : ℕ) : Finset ℕ := Finset.Icc 1 (n / 2 ^ (M - m))

lemma blockIndices_def (n M m : ℕ) :
    blockIndices n M m = Finset.Icc 1 (n / 2 ^ (M - m)) := rfl

@[simp] lemma blockIndices_max (n M : ℕ) : blockIndices n M M = Finset.Icc 1 n := by
  simp [blockIndices_def]

@[simp] lemma mem_blockIndices_iff {n M m i : ℕ} :
    i ∈ blockIndices n M m ↔ 1 ≤ i ∧ i ≤ n / 2 ^ (M - m) := by rw [blockIndices_def, Finset.mem_Icc]

/-- Equivalent multiplicative characterization `1 ≤ i * 2 ^ (M - m) ≤ n` of `i ∈ J_m`. -/
lemma mem_blockIndices_iff_mul {n M m i : ℕ} :
    i ∈ blockIndices n M m ↔ 1 ≤ i * 2 ^ (M - m) ∧ i * 2 ^ (M - m) ≤ n := by
  rw [mem_blockIndices_iff, Nat.le_div_iff_mul_le (Nat.two_pow_pos (M - m))]
  refine ⟨fun ⟨hi, hin⟩ ↦ ⟨Nat.mul_pos hi (Nat.two_pow_pos _), hin⟩, fun ⟨hi, hin⟩ ↦ ⟨?_, hin⟩⟩
  by_contra h0; have hi0 : i = 0 := by omega
  subst hi0; simp at hi

/-- Inductive characterization `i ∈ J_m ↔ 2 * i ∈ J_{m + 1}` for `m < M`. -/
lemma mem_blockIndices_succ_iff {n M m i : ℕ} (hm : m < M) :
    i ∈ blockIndices n M m ↔ 2 * i ∈ blockIndices n M (m + 1) := by
  rw [mem_blockIndices_iff_mul, mem_blockIndices_iff_mul]
  have hpow : 2 ^ (M - m) = 2 * 2 ^ (M - (m + 1)) := by
    rw [← pow_succ', show M - (m + 1) + 1 = M - m by omega]
  rw [hpow, show i * (2 * 2 ^ (M - (m + 1))) = 2 * i * 2 ^ (M - (m + 1)) by ring]

lemma blockIndices_card (n M m : ℕ) : (blockIndices n M m).card = n / 2 ^ (M - m) := by
  rw [blockIndices_def, Nat.card_Icc, Nat.add_sub_cancel]

/-- Upper bound `#J_m < nMin * 2 ^ (m + 1)` for `m ≤ M` and `n < nMin * 2 ^ (M + 1)`. -/
lemma blockIndices_card_lt {n nMin M m : ℕ} (hn : n < nMin * 2 ^ (M + 1)) (hm : m ≤ M) :
    (blockIndices n M m).card < nMin * 2 ^ (m + 1) := by
  rw [blockIndices_card]; refine Nat.div_lt_of_lt_mul ?_
  calc n < nMin * 2 ^ (M + 1) := hn
    _ = 2 ^ (M - m) * (nMin * 2 ^ (m + 1)) := by
        rw [mul_left_comm, ← pow_add, show M - m + (m + 1) = M + 1 by omega]

lemma blockIndices_card_le {n nMin M m : ℕ} (hn : n < nMin * 2 ^ (M + 1)) (hm : m ≤ M) :
    (blockIndices n M m).card ≤ nMin * 2 ^ (m + 1) := (blockIndices_card_lt hn hm).le

/-- Level-`0` cardinality bounds `nMin ≤ #J_0 ≤ 2 * nMin`. -/
lemma blockIndices_zero_card_bounds {n nMin M : ℕ}
    (hlb : nMin * 2 ^ M ≤ n) (hub : n < nMin * 2 ^ (M + 1)) :
    nMin ≤ (blockIndices n M 0).card ∧ (blockIndices n M 0).card ≤ 2 * nMin := by
  rw [blockIndices_card, Nat.sub_zero]
  refine ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos M)).mpr hlb, (Nat.div_lt_of_lt_mul ?_).le⟩
  calc n < nMin * 2 ^ (M + 1) := hub
    _ = 2 ^ M * (2 * nMin) := by rw [pow_succ']; ring

/-- Odd part `J_m^1` of `J_m`, with `J_0^1 = J_0`. -/
def blockOddIndices (n M m : ℕ) : Finset ℕ :=
  if m = 0 then blockIndices n M 0 else (blockIndices n M m).filter Odd

/-- Even part `J_m^2` of `J_m`, with `J_0^2 = ∅`. -/
def blockEvenIndices (n M m : ℕ) : Finset ℕ :=
  if m = 0 then ∅ else (blockIndices n M m).filter Even

lemma blockOddIndices_def (n M m : ℕ) : blockOddIndices n M m =
    if m = 0 then blockIndices n M 0 else (blockIndices n M m).filter Odd := rfl

lemma blockEvenIndices_def (n M m : ℕ) : blockEvenIndices n M m =
    if m = 0 then ∅ else (blockIndices n M m).filter Even := rfl

@[simp] lemma blockOddIndices_zero (n M : ℕ) : blockOddIndices n M 0 = blockIndices n M 0 := by
  simp [blockOddIndices_def]

@[simp] lemma blockEvenIndices_zero (n M : ℕ) : blockEvenIndices n M 0 = ∅ := by
  simp [blockEvenIndices_def]

lemma mem_blockOddIndices_iff {n M m i : ℕ} :
    i ∈ blockOddIndices n M m ↔ i ∈ blockIndices n M m ∧ (m = 0 ∨ Odd i) := by
  by_cases hm : m = 0 <;> simp [blockOddIndices_def, hm]

lemma mem_blockEvenIndices_iff {n M m i : ℕ} :
    i ∈ blockEvenIndices n M m ↔ i ∈ blockIndices n M m ∧ m ≠ 0 ∧ Even i := by
  by_cases hm : m = 0 <;> simp [blockEvenIndices_def, hm]

lemma disjoint_blockOddIndices_blockEvenIndices (n M m : ℕ) :
    Disjoint (blockOddIndices n M m) (blockEvenIndices n M m) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  rcases mem_blockOddIndices_iff.mp hi1 with ⟨_, rfl | hodd⟩
  · simp at hi2
  · exact (Nat.not_even_iff_odd.mpr hodd) (mem_blockEvenIndices_iff.mp hi2).2.2

/-- Exact disjoint union `J_m^1 ⊔ J_m^2 = J_m`. -/
lemma blockIndices_disjUnion_odd_even (n M m : ℕ) :
    (blockOddIndices n M m).disjUnion (blockEvenIndices n M m)
      (disjoint_blockOddIndices_blockEvenIndices n M m) = blockIndices n M m := by
  rw [Finset.disjUnion_eq_union]; ext i
  simp only [Finset.mem_union, mem_blockOddIndices_iff, mem_blockEvenIndices_iff]
  by_cases hm : m = 0
  · subst hm; simp
  · rcases Nat.even_or_odd i with he | ho
    · simp [hm, he, Nat.not_odd_iff_even.mpr he]
    · simp [hm, ho, Nat.not_even_iff_odd.mpr ho]

/-- `i ∈ J_m ↔ 2 * i ∈ J_{m + 1}^2` for `m < M`. -/
lemma mem_blockIndices_iff_two_mul_mem_even {n M m i : ℕ} (hm : m < M) :
    i ∈ blockIndices n M m ↔ 2 * i ∈ blockEvenIndices n M (m + 1) := by
  rw [mem_blockIndices_succ_iff hm, mem_blockEvenIndices_iff]; simp

private def stripTwoPow (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, k)
  | r + 1 => if Even k then let p := stripTwoPow (k / 2) r; (p.1 + 1, p.2) else (0, k)

private lemma stripTwoPow_spec (k r : ℕ) :
    let p := stripTwoPow k r; p.1 ≤ r ∧ k = p.2 * 2 ^ p.1 ∧ (p.1 < r → Odd p.2) := by
  induction r generalizing k with
  | zero => simp [stripTwoPow]
  | succ r ih =>
    by_cases hk : Even k
    · have ih' := ih (k / 2); simp only [stripTwoPow, hk, ↓reduceIte]
      refine ⟨Nat.succ_le_succ ih'.1, ?_, fun hlt ↦ ih'.2.2 (Nat.lt_of_succ_lt_succ hlt)⟩
      calc k = k / 2 * 2 := (Nat.div_mul_cancel (even_iff_two_dvd.mp hk)).symm
        _ = (stripTwoPow (k / 2) r).2 * 2 ^ ((stripTwoPow (k / 2) r).1 + 1) := by
            nth_rw 1 [ih'.2.1]; rw [pow_succ']; ring
    · simp [stripTwoPow, hk, Nat.not_even_iff_odd.mp hk]

/-- Pairwise disjointness of the images of `J_m^1` under `i ↦ i * 2 ^ (M - m)` for `m ≤ M`. -/
lemma pairwiseDisjoint_blockOddIndices_image (n M : ℕ) :
    Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ)
      fun m ↦ (blockOddIndices n M m).image (fun i ↦ i * 2 ^ (M - m)) := by
  intro m₁ hm₁ m₂ hm₂ hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hm₂ hm₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂; rw [Function.onFun, Finset.disjoint_left]
  intro k hk₁ hk₂; rw [Finset.mem_image] at hk₁ hk₂
  rcases hk₁ with ⟨i₁, _, rfl⟩; rcases hk₂ with ⟨i₂, hi₂, heq⟩
  have hodd₂ : Odd i₂ := (mem_blockOddIndices_iff.mp hi₂).2.resolve_left (by omega)
  rw [show 2 ^ (M - m₁) = 2 ^ (m₂ - m₁) * 2 ^ (M - m₂) by rw [← pow_add]; congr 1; omega] at heq
  have hi₂_eq : i₁ * 2 ^ (m₂ - m₁) = i₂ :=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (M - m₂)) (by linarith)
  have heven₂ : Even i₂ := by
    rw [← hi₂_eq, show m₂ - m₁ = (m₂ - m₁ - 1) + 1 by omega, pow_succ]
    exact (even_two.mul_left _).mul_left i₁
  exact (Nat.not_even_iff_odd.mpr hodd₂) heven₂

/-- Exact covering of `{1, ..., n}` by the levelwise odd block images `J_m^1`. -/
lemma biUnion_blockOddIndices_image (n M : ℕ) :
    (Finset.range (M + 1)).biUnion
      (fun m ↦ (blockOddIndices n M m).image (fun i ↦ i * 2 ^ (M - m))) = Finset.Icc 1 n := by
  ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
  refine ⟨fun ⟨_, _, _, hi, h⟩ ↦ h ▸ mem_blockIndices_iff_mul.mp (mem_blockOddIndices_iff.mp hi).1,
    fun ⟨hk1, hkn⟩ ↦ ?_⟩
  obtain ⟨hr, hkeq, hodd⟩ := stripTwoPow_spec k M
  set r := (stripTwoPow k M).1; set i := (stripTwoPow k M).2
  refine ⟨M - r, by omega, i, ?_, ?_⟩
  · rw [mem_blockOddIndices_iff, mem_blockIndices_iff_mul, show M - (M - r) = r by omega]
    exact ⟨⟨by omega, by omega⟩, by
      by_cases hm0 : M - r = 0 <;> [exact Or.inl hm0; exact Or.inr (hodd (by omega))]⟩
  · rw [show M - (M - r) = r by omega]; exact hkeq.symm

/-- Every `k ∈ {1, ..., n}` has a unique decomposition `(m, i)` with `m ≤ M`, `i ∈ J_m^1`, and
`k = i * 2 ^ (M - m)`. -/
lemma existsUnique_blockOddIndices_of_mem_Icc {n M k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    ∃! p : ℕ × ℕ, p.1 ≤ M ∧ p.2 ∈ blockOddIndices n M p.1 ∧ k = p.2 * 2 ^ (M - p.1) := by
  have hk' := hk; rw [← biUnion_blockOddIndices_image n M, Finset.mem_biUnion] at hk'
  rcases hk' with ⟨m, hm, hmem⟩; rw [Finset.mem_image] at hmem; rcases hmem with ⟨i, hi, rfl⟩
  refine ⟨(m, i), ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), hi, rfl⟩, ?_⟩
  rintro ⟨m', i'⟩ ⟨hm', hi', heq⟩
  have hm_eq : m' = m := by
    by_contra hne
    have hdisj := pairwiseDisjoint_blockOddIndices_image n M
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm')) hm hne
    exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ hi')
      (heq ▸ Finset.mem_image_of_mem _ hi)
  subst hm_eq; obtain rfl := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (M - m')) heq.symm; rfl

/-- Partitioning a sum over `{1, ..., n}` into the levelwise odd blocks `J_m^1`. -/
lemma sum_Icc_eq_sum_blockOddIndices {α : Type*} [AddCommMonoid α] (n M : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 n, f k =
      ∑ m ∈ Finset.range (M + 1), ∑ i ∈ blockOddIndices n M m, f (i * 2 ^ (M - m)) := by
  rw [← biUnion_blockOddIndices_image n M,
    Finset.sum_biUnion (pairwiseDisjoint_blockOddIndices_image n M)]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_image fun _ _ _ _ hab ↦
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (M - m)) hab

end BlockIndices

/-! ### Rescaled Design Points -/

section BlockDesignPoint

/-- Level-`m` design point `t_i^m = (i * 2 ^ (M - m)) / n`. -/
noncomputable def blockDesignPoint (n M m i : ℕ) : ℝ := designPoint n (i * 2 ^ (M - m))

lemma blockDesignPoint_def (n M m i : ℕ) :
    blockDesignPoint n M m i = designPoint n (i * 2 ^ (M - m)) := rfl

@[simp] lemma blockDesignPoint_zero (n M m : ℕ) : blockDesignPoint n M m 0 = 0 := by
  rw [blockDesignPoint_def, zero_mul, designPoint_zero]

lemma blockDesignPoint_max (n M i : ℕ) : blockDesignPoint n M M i = designPoint n i := by
  rw [blockDesignPoint_def, Nat.sub_self, pow_zero, mul_one]

lemma blockDesignPoint_nonneg (n M m i : ℕ) : 0 ≤ blockDesignPoint n M m i :=
  designPoint_nonneg n (i * 2 ^ (M - m))

lemma blockDesignPoint_le_one {n M m i : ℕ} (hi : i ≤ n / 2 ^ (M - m)) :
    blockDesignPoint n M m i ≤ 1 :=
  designPoint_le_one ((Nat.le_div_iff_mul_le (Nat.two_pow_pos (M - m))).mp hi)

lemma blockDesignPoint_mem_Icc {n M m i : ℕ} (hi : i ≤ n / 2 ^ (M - m)) :
    blockDesignPoint n M m i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨blockDesignPoint_nonneg n M m i, blockDesignPoint_le_one hi⟩

lemma blockDesignPoint_mono {n M m i j : ℕ} (hij : i ≤ j) :
    blockDesignPoint n M m i ≤ blockDesignPoint n M m j :=
  designPoint_mono (Nat.mul_le_mul_right _ hij)

lemma blockDesignPoint_strictMono {n M m i j : ℕ} (hn : 0 < n) (hij : i < j) :
    blockDesignPoint n M m i < blockDesignPoint n M m j := by
  rw [blockDesignPoint_def, blockDesignPoint_def, designPoint_def, designPoint_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr
    (Nat.mul_lt_mul_of_pos_right hij (Nat.two_pow_pos (M - m)))) (Nat.cast_pos.mpr hn)

/-- Level shift identity `t_i^m = t_{2i}^{m + 1}` for `m < M`. -/
lemma blockDesignPoint_succ_level {n M m i : ℕ} (hm : m < M) :
    blockDesignPoint n M m i = blockDesignPoint n M (m + 1) (2 * i) := by
  rw [blockDesignPoint_def, blockDesignPoint_def]
  have hpow : 2 ^ (M - m) = 2 * 2 ^ (M - (m + 1)) := by
    rw [← pow_succ', show M - (m + 1) + 1 = M - m by omega]
  rw [hpow, show i * (2 * 2 ^ (M - (m + 1))) = 2 * i * 2 ^ (M - (m + 1)) by ring]

lemma blockDesignPoint_succ_sub (n M m i : ℕ) :
    blockDesignPoint n M m (i + 1) - blockDesignPoint n M m i = (2 ^ (M - m) : ℝ) / n := by
  rw [blockDesignPoint_def, blockDesignPoint_def, designPoint_def, designPoint_def]; push_cast; ring

lemma blockDesignPoint_sub_pred {n M m i : ℕ} (hi : 1 ≤ i) :
    blockDesignPoint n M m i - blockDesignPoint n M m (i - 1) = (2 ^ (M - m) : ℝ) / n := by
  rw [show i = (i - 1) + 1 from (Nat.sub_add_cancel hi).symm]
  simpa using blockDesignPoint_succ_sub n M m (i - 1)

end BlockDesignPoint

/-! ### Variance Time Scale and Inverse Map -/

section BlockTimeScale

/-- Piecewise-constant variance density `β_m(s)` on `(0, 1]`. -/
noncomputable def blockDensity (n M m : ℕ) (v : ℕ → ℝ) (s : ℝ) : ℝ :=
  (∑ i ∈ blockIndices n M m,
    (Set.Ioc (blockDesignPoint n M m (i - 1)) (blockDesignPoint n M m i)).indicator
      (fun _ ↦ v (i * 2 ^ (M - m))) s) +
  (Set.Ioc (blockDesignPoint n M m (n / 2 ^ (M - m))) 1).indicator
    (fun _ ↦ v ((n / 2 ^ (M - m)) * 2 ^ (M - m))) s

lemma blockDensity_def (n M m : ℕ) (v : ℕ → ℝ) (s : ℝ) :
    blockDensity n M m v s =
      (∑ i ∈ blockIndices n M m,
        (Set.Ioc (blockDesignPoint n M m (i - 1)) (blockDesignPoint n M m i)).indicator
          (fun _ ↦ v (i * 2 ^ (M - m))) s) +
      (Set.Ioc (blockDesignPoint n M m (n / 2 ^ (M - m))) 1).indicator
        (fun _ ↦ v ((n / 2 ^ (M - m)) * 2 ^ (M - m))) s := rfl

lemma blockDensity_eq_zero_of_notMem {n M m : ℕ} {v : ℕ → ℝ} {s : ℝ}
    (hs : s ∉ Set.Ioc (0 : ℝ) 1) : blockDensity n M m v s = 0 := by
  rw [blockDensity_def, Finset.sum_eq_zero (fun i hi ↦ Set.indicator_of_notMem
    (fun (h : s ∈ Set.Ioc _ _) ↦ hs ⟨(blockDesignPoint_nonneg _ _ _ _).trans_lt h.1,
      h.2.trans (blockDesignPoint_le_one (mem_blockIndices_iff.mp hi).2)⟩) _),
    Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc _ _) ↦
      hs ⟨(blockDesignPoint_nonneg _ _ _ _).trans_lt h.1, h.2⟩), add_zero]

lemma blockDensity_eq_of_mem_Ioc {n M m i : ℕ} {v : ℕ → ℝ} {s : ℝ}
    (hi : i ∈ blockIndices n M m)
    (hs : s ∈ Set.Ioc (blockDesignPoint n M m (i - 1)) (blockDesignPoint n M m i)) :
    blockDensity n M m v s = v (i * 2 ^ (M - m)) := by
  rw [blockDensity_def, Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc _ _) ↦ by
    linarith [hs.2, h.1, blockDesignPoint_mono (n := n) (M := M) (m := m)
      (mem_blockIndices_iff.mp hi).2]), add_zero, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hs _
  · intro j _ hji; refine Set.indicator_of_notMem (fun (h : s ∈ Set.Ioc _ _) ↦ ?_) _
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · linarith [hs.1, h.2, blockDesignPoint_mono (n := n) (M := M) (m := m) (by omega : j ≤ i - 1)]
    · linarith [hs.2, h.1, blockDesignPoint_mono (n := n) (M := M) (m := m) (by omega : i ≤ j - 1)]
  · exact fun hnot ↦ absurd hi hnot

lemma blockDensity_eq_tail {n M m : ℕ} {v : ℕ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioc (blockDesignPoint n M m (n / 2 ^ (M - m))) 1) :
    blockDensity n M m v s = v ((n / 2 ^ (M - m)) * 2 ^ (M - m)) := by
  rw [blockDensity_def, Finset.sum_eq_zero (fun i hi ↦ Set.indicator_of_notMem
    (fun (h : s ∈ Set.Ioc _ _) ↦ by
      linarith [hs.1, h.2, blockDesignPoint_mono (n := n) (M := M) (m := m)
        (mem_blockIndices_iff.mp hi).2]) _), zero_add, Set.indicator_of_mem hs]

private lemma blockDensity_eq_piece {n M m : ℕ} (v : ℕ → ℝ) {s : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ i ∈ blockIndices n M m, blockDensity n M m v s = v (i * 2 ^ (M - m)) := by
  have hnm_mem : n / 2 ^ (M - m) ∈ blockIndices n M m :=
    mem_blockIndices_iff.mpr ⟨Nat.div_pos hnm (Nat.two_pow_pos (M - m)), le_rfl⟩
  by_cases htail : blockDesignPoint n M m (n / 2 ^ (M - m)) < s
  · exact ⟨_, hnm_mem, blockDensity_eq_tail ⟨htail, hs.2⟩⟩
  · push Not at htail
    have hex : ∃ i ∈ blockIndices n M m, s ≤ blockDesignPoint n M m i := ⟨_, hnm_mem, htail⟩
    classical
    let i₀ := Nat.find hex; have hi₀ := Nat.find_spec hex
    have hgt : blockDesignPoint n M m (i₀ - 1) < s := by
      have hpos : 1 ≤ i₀ := (mem_blockIndices_iff.mp hi₀.1).1
      by_cases hi1 : i₀ = 1
      · simpa [hi1] using hs.1
      · by_contra hle; push Not at hle
        exact Nat.find_min hex (by omega : i₀ - 1 < i₀) ⟨mem_blockIndices_iff.mpr
          ⟨by omega, (mem_blockIndices_iff.mp hi₀.1).2.trans' (by omega)⟩, hle⟩
    exact ⟨i₀, hi₀.1, blockDensity_eq_of_mem_Ioc hi₀.1 ⟨hgt, hi₀.2⟩⟩

private lemma integrable_Ioc_indicator_const (a b c : ℝ) :
    Integrable ((Set.Ioc a b).indicator fun _ : ℝ ↦ c) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))

lemma blockDensity_integrable (n M m : ℕ) (v : ℕ → ℝ) :
    Integrable (blockDensity n M m v) volume := by
  have hfun : blockDensity n M m v =
      (∑ i ∈ blockIndices n M m,
        (Set.Ioc (blockDesignPoint n M m (i - 1)) (blockDesignPoint n M m i)).indicator
          (fun _ ↦ v (i * 2 ^ (M - m)))) +
      (Set.Ioc (blockDesignPoint n M m (n / 2 ^ (M - m))) 1).indicator
        (fun _ ↦ v ((n / 2 ^ (M - m)) * 2 ^ (M - m))) := by ext s; simp [blockDensity_def]
  rw [hfun]
  exact (integrable_finsetSum' _ fun _ _ ↦ integrable_Ioc_indicator_const _ _ _).add
    (integrable_Ioc_indicator_const _ _ _)

lemma blockDensity_intervalIntegrable (n M m : ℕ) (v : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (blockDensity n M m v) volume a b :=
  (blockDensity_integrable n M m v).intervalIntegrable

private lemma intervalIntegral_Ioc_indicator_const {a b c t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (Set.Ioc a b).indicator (fun _ ↦ c) s = max 0 (min t b - a) * c := by
  rw [intervalIntegral.integral_of_le ht, setIntegral_indicator measurableSet_Ioc,
    setIntegral_const, smul_eq_mul, Set.Ioc_inter_Ioc, sup_eq_right.mpr ha,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal', max_comm]

/-- Closed-form piecewise-linear sum formula for
`∫ s in (0 : ℝ)..t, blockDensity n M m v s` on `[0, 1]`. -/
lemma integral_blockDensity_eq_sum (n M m : ℕ) (v : ℕ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..t, blockDensity n M m v s =
      (∑ i ∈ blockIndices n M m,
          max 0 (min t (blockDesignPoint n M m i) - blockDesignPoint n M m (i - 1)) *
            v (i * 2 ^ (M - m))) +
        max 0 (t - blockDesignPoint n M m (n / 2 ^ (M - m))) *
          v ((n / 2 ^ (M - m)) * 2 ^ (M - m)) := by
  have hfun : blockDensity n M m v =
      (∑ i ∈ blockIndices n M m,
        (Set.Ioc (blockDesignPoint n M m (i - 1)) (blockDesignPoint n M m i)).indicator
          (fun _ ↦ v (i * 2 ^ (M - m)))) +
      (Set.Ioc (blockDesignPoint n M m (n / 2 ^ (M - m))) 1).indicator
        (fun _ ↦ v ((n / 2 ^ (M - m)) * 2 ^ (M - m))) := by ext s; simp [blockDensity_def]
  rw [hfun, Pi.add_def, intervalIntegral.integral_add
    (IntervalIntegrable.sum _ fun _ _ ↦ (integrable_Ioc_indicator_const _ _ _).intervalIntegrable)
    (integrable_Ioc_indicator_const _ _ _).intervalIntegrable]
  simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum
    (fun _ _ ↦ (integrable_Ioc_indicator_const _ _ _).intervalIntegrable)]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦
      intervalIntegral_Ioc_indicator_const (blockDesignPoint_nonneg n M m (i - 1)) ht.1
  · rw [intervalIntegral_Ioc_indicator_const (blockDesignPoint_nonneg n M m _) ht.1,
      min_eq_left ht.2]

/-- Total integral `∫ s in 0..1, blockDensity n M m v s` on `[0, 1]`. -/
lemma integral_blockDensity_total (n M m : ℕ) (v : ℕ → ℝ) :
    ∫ s in (0 : ℝ)..1, blockDensity n M m v s =
      (∑ i ∈ blockIndices n M m, ((2 ^ (M - m) : ℝ) / n) * v (i * 2 ^ (M - m))) +
        (1 - blockDesignPoint n M m (n / 2 ^ (M - m))) *
          v ((n / 2 ^ (M - m)) * 2 ^ (M - m)) := by
  rw [integral_blockDensity_eq_sum n M m v (Set.right_mem_Icc.mpr zero_le_one)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hin⟩ := mem_blockIndices_iff.mp hi
    rw [min_eq_right (blockDesignPoint_le_one hin), blockDesignPoint_sub_pred hi1,
      max_eq_right (by positivity)]
  · rw [max_eq_right (sub_nonneg.mpr (blockDesignPoint_le_one le_rfl))]

/-- Normalized cumulative variance time scale `b_m(t)`. -/
noncomputable def blockTimeScale (n M m : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, blockDensity n M m v s) / (∫ s in (0 : ℝ)..1, blockDensity n M m v s)

lemma blockTimeScale_def (n M m : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    blockTimeScale n M m v t =
      (∫ s in (0 : ℝ)..t, blockDensity n M m v s) /
        (∫ s in (0 : ℝ)..1, blockDensity n M m v s) := rfl

@[simp] lemma blockTimeScale_zero (n M m : ℕ) (v : ℕ → ℝ) : blockTimeScale n M m v 0 = 0 := by
  simp [blockTimeScale_def]

lemma blockTimeScale_continuous (n M m : ℕ) (v : ℕ → ℝ) : Continuous (blockTimeScale n M m v) :=
  (intervalIntegral.continuous_primitive (blockDensity_intervalIntegrable n M m v) 0).div_const _

/-- Closed-form piecewise-linear representation of `blockTimeScale` on `[0, 1]`. -/
lemma blockTimeScale_eq_sum (n M m : ℕ) (v : ℕ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    blockTimeScale n M m v t =
      ((∑ i ∈ blockIndices n M m,
          max 0 (min t (blockDesignPoint n M m i) - blockDesignPoint n M m (i - 1)) *
            v (i * 2 ^ (M - m))) +
        max 0 (t - blockDesignPoint n M m (n / 2 ^ (M - m))) *
          v ((n / 2 ^ (M - m)) * 2 ^ (M - m))) /
        ∫ s in (0 : ℝ)..1, blockDensity n M m v s := by
  rw [blockTimeScale_def, integral_blockDensity_eq_sum n M m v ht]

/-- Step increment identity `b_m(t_i^m) - b_m(t_{i-1}^m) = (Δt / I_tot) * v(i * 2^(M - m))`. -/
lemma blockTimeScale_sub_step {n M m i : ℕ} {v : ℕ → ℝ} (hi : i ∈ blockIndices n M m) :
    blockTimeScale n M m v (blockDesignPoint n M m i) -
        blockTimeScale n M m v (blockDesignPoint n M m (i - 1)) =
      (((2 ^ (M - m) : ℝ) / n) / ∫ s in (0 : ℝ)..1, blockDensity n M m v s) *
        v (i * 2 ^ (M - m)) := by
  obtain ⟨hi1, _⟩ := mem_blockIndices_iff.mp hi
  have hint := intervalIntegral.integral_interval_sub_left
    (blockDensity_intervalIntegrable n M m v 0 (blockDesignPoint n M m i))
    (blockDensity_intervalIntegrable n M m v 0 (blockDesignPoint n M m (i - 1)))
  have hcongr :
      ∫ s in blockDesignPoint n M m (i - 1)..blockDesignPoint n M m i, blockDensity n M m v s =
        ∫ _ in blockDesignPoint n M m (i - 1)..blockDesignPoint n M m i, v (i * 2 ^ (M - m)) :=
    intervalIntegral.integral_congr_Ioo_of_le (blockDesignPoint_mono (Nat.sub_le i 1))
      fun _ hs ↦ blockDensity_eq_of_mem_Ioc hi ⟨hs.1, hs.2.le⟩
  rw [blockTimeScale_def, blockTimeScale_def, ← sub_div, hint, hcongr,
    intervalIntegral.integral_const, smul_eq_mul, blockDesignPoint_sub_pred hi1]
  ring

private lemma integral_blockDensity_mono_lb {n M m : ℕ} {v : ℕ → ℝ} {l t₁ t₂ : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hvl : ∀ i ∈ blockIndices n M m, l ≤ v (i * 2 ^ (M - m)))
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    (t₂ - t₁) * l ≤ ∫ s in t₁..t₂, blockDensity n M m v s := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hle intervalIntegrable_const
    (blockDensity_intervalIntegrable n M m v t₁ t₂) fun _ hs ↦
      (blockDensity_eq_piece v hnm ⟨ht₁.trans_lt hs.1, hs.2.le.trans ht₂⟩).elim
        fun i ⟨hi, heq⟩ ↦ heq ▸ hvl i hi
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

private lemma integral_blockDensity_mono_ub {n M m : ℕ} {v : ℕ → ℝ} {u t₁ t₂ : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ u)
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    ∫ s in t₁..t₂, blockDensity n M m v s ≤ (t₂ - t₁) * u := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hle
    (blockDensity_intervalIntegrable n M m v t₁ t₂) intervalIntegrable_const fun _ hs ↦
      (blockDensity_eq_piece v hnm ⟨ht₁.trans_lt hs.1, hs.2.le.trans ht₂⟩).elim
        fun i ⟨hi, heq⟩ ↦ heq ▸ hvu i hi
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

lemma integral_blockDensity_total_pos {n M m : ℕ} {v : ℕ → ℝ} {Cmin r : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hv : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m))) :
    0 < ∫ s in (0 : ℝ)..1, blockDensity n M m v s := by
  linarith [integral_blockDensity_mono_lb hnm hv le_rfl zero_le_one le_rfl,
    show (0 : ℝ) < (1 - 0) * (r ^ 2 * Cmin) by positivity]

lemma blockTimeScale_one {n M m : ℕ} {v : ℕ → ℝ} {Cmin r : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hv : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m))) :
    blockTimeScale n M m v 1 = 1 :=
  div_self (integral_blockDensity_total_pos hnm hCmin hr hv).ne'

lemma blockTimeScale_sub_nonneg {n M m : ℕ} {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hv : ∀ i ∈ blockIndices n M m, 0 ≤ v (i * 2 ^ (M - m)))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    0 ≤ blockTimeScale n M m v t₂ - blockTimeScale n M m v t₁ := by
  rw [blockTimeScale_def, blockTimeScale_def, ← sub_div,
    intervalIntegral.integral_interval_sub_left
      (blockDensity_intervalIntegrable n M m v _ _)
      (blockDensity_intervalIntegrable n M m v _ _)]
  exact div_nonneg (by simpa using integral_blockDensity_mono_lb hnm hv ht₁ ht₁₂ ht₂)
    (by simpa using integral_blockDensity_mono_lb hnm hv le_rfl zero_le_one le_rfl)

lemma blockTimeScale_mapsTo {n M m : ℕ} {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hv : ∀ i ∈ blockIndices n M m, 0 ≤ v (i * 2 ^ (M - m))) :
    Set.MapsTo (blockTimeScale n M m v) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have hb1 : blockTimeScale n M m v 1 ≤ 1 := by
    rw [blockTimeScale_def]
    by_cases h0' : ∫ s in (0 : ℝ)..1, blockDensity n M m v s = 0 <;> simp [h0']
  exact ⟨by simpa using blockTimeScale_sub_nonneg hnm hv le_rfl ht.1 ht.2,
    by linarith [blockTimeScale_sub_nonneg hnm hv ht.1 ht.2 le_rfl, hb1]⟩

lemma blockTimeScale_strictMonoOn {n M m : ℕ} {v : ℕ → ℝ} {Cmin r : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hv : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m))) :
    StrictMonoOn (blockTimeScale n M m v) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [← sub_pos, blockTimeScale_def, blockTimeScale_def, ← sub_div,
    intervalIntegral.integral_interval_sub_left
      (blockDensity_intervalIntegrable n M m v _ _)
      (blockDensity_intervalIntegrable n M m v _ _)]
  refine div_pos (intervalIntegral.intervalIntegral_pos_of_pos_on
    (blockDensity_intervalIntegrable n M m v _ _) (fun _ hs ↦ ?_) hlt)
    (integral_blockDensity_total_pos hnm hCmin hr hv)
  exact (blockDensity_eq_piece v hnm ⟨ht₁.1.trans_lt hs.1, hs.2.le.trans ht₂.2⟩).elim
    fun i ⟨hi, heq⟩ ↦ lt_of_lt_of_le (by positivity) (heq ▸ hv i hi)

lemma blockTimeScale_bijOn {n M m : ℕ} {v : ℕ → ℝ} {Cmin r : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hv : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m))) :
    Set.BijOn (blockTimeScale n M m v) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  refine ⟨blockTimeScale_mapsTo hnm fun i hi ↦ le_trans (by positivity) (hv i hi),
    (blockTimeScale_strictMonoOn hnm hCmin hr hv).injOn, fun t ht ↦ ?_⟩
  have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (blockTimeScale_continuous n M m v).continuousOn
  rw [blockTimeScale_zero, blockTimeScale_one hnm hCmin hr hv] at hivt; exact hivt ht

private lemma blockTimeScale_sub_div {n M m : ℕ} {v : ℕ → ℝ} (t₁ t₂ : ℝ) :
    blockTimeScale n M m v t₂ - blockTimeScale n M m v t₁ =
      (∫ s in t₁..t₂, blockDensity n M m v s) / ∫ s in (0 : ℝ)..1, blockDensity n M m v s := by
  rw [blockTimeScale_def, blockTimeScale_def, ← sub_div,
    intervalIntegral.integral_interval_sub_left (blockDensity_intervalIntegrable n M m v _ _)
      (blockDensity_intervalIntegrable n M m v _ _)]

/-- Upper Lipschitz bound `|b_m(t₂) - b_m(t₁)| ≤ (Cmax / Cmin) * |t₂ - t₁|` on `[0, 1]`. -/
theorem blockTimeScale_lipschitzOn {n M m : ℕ} {v : ℕ → ℝ} {Cmin Cmax r : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    |blockTimeScale n M m v t₂ - blockTimeScale n M m v t₁| ≤ (Cmax / Cmin) * |t₂ - t₁| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₂ t₁]; exact this ht₂ ht₁ (le_of_not_ge hle)
  have hvl0 : ∀ i ∈ blockIndices n M m, 0 ≤ v (i * 2 ^ (M - m)) :=
    fun i hi ↦ le_trans (by positivity) (hvl i hi)
  rw [abs_of_nonneg (blockTimeScale_sub_nonneg hnm hvl0 ht₁.1 hle ht₂.2),
    abs_of_nonneg (sub_nonneg.mpr hle), blockTimeScale_sub_div]
  have hden_lb : r ^ 2 * Cmin ≤ ∫ s in (0 : ℝ)..1, blockDensity n M m v s := by
    simpa using integral_blockDensity_mono_lb hnm hvl le_rfl zero_le_one le_rfl
  have hden_ub : ∫ s in (0 : ℝ)..1, blockDensity n M m v s ≤ r ^ 2 * Cmax := by
    simpa using integral_blockDensity_mono_ub hnm hvu le_rfl zero_le_one le_rfl
  have hCmax_nn : 0 ≤ Cmax := (pos_of_mul_pos_right
    ((integral_blockDensity_total_pos hnm hCmin hr hvl).trans_le hden_ub)
    (sq_pos_of_pos hr).le).le
  calc (∫ s in t₁..t₂, blockDensity n M m v s) / (∫ s in (0 : ℝ)..1, blockDensity n M m v s)
      ≤ ((t₂ - t₁) * (r ^ 2 * Cmax)) / (r ^ 2 * Cmin) :=
        div_le_div₀ (mul_nonneg (sub_nonneg.mpr hle) (mul_nonneg (sq_nonneg r) hCmax_nn))
          (integral_blockDensity_mono_ub hnm hvu ht₁.1 hle ht₂.2) (by positivity) hden_lb
    _ = (Cmax / Cmin) * (t₂ - t₁) := by field_simp [pow_ne_zero 2 hr.ne', hCmin.ne']

/-- Lower expansion bound `(Cmin / Cmax) * (t₂ - t₁) ≤ b_m(t₂) - b_m(t₁)` on `0 ≤ t₁ ≤ t₂ ≤ 1`. -/
lemma blockTimeScale_lower_bound_sub {n M m : ℕ} {v : ℕ → ℝ} {Cmin Cmax r : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    (Cmin / Cmax) * (t₂ - t₁) ≤ blockTimeScale n M m v t₂ - blockTimeScale n M m v t₁ := by
  have hden_ub : ∫ s in (0 : ℝ)..1, blockDensity n M m v s ≤ r ^ 2 * Cmax := by
    simpa using integral_blockDensity_mono_ub hnm hvu le_rfl zero_le_one le_rfl
  have hden_pos := integral_blockDensity_total_pos hnm hCmin hr hvl
  have hCmax_pos : 0 < Cmax :=
    pos_of_mul_pos_right (hden_pos.trans_le hden_ub) (sq_pos_of_pos hr).le
  have hnum_lb := integral_blockDensity_mono_lb hnm hvl ht₁ hle ht₂
  rw [blockTimeScale_sub_div]
  calc (Cmin / Cmax) * (t₂ - t₁) = ((t₂ - t₁) * (r ^ 2 * Cmin)) / (r ^ 2 * Cmax) := by
        field_simp [pow_ne_zero 2 hr.ne', hCmax_pos.ne']
    _ ≤ (∫ s in t₁..t₂, blockDensity n M m v s) / (∫ s in (0 : ℝ)..1, blockDensity n M m v s) :=
        div_le_div₀ (le_trans (mul_nonneg (sub_nonneg.mpr hle) (by positivity)) hnum_lb)
          hnum_lb hden_pos hden_ub

/-- Inverse cumulative variance map `a_m(t)`, guarded at `t = 1` via `t ≤ b_m(s)`. -/
noncomputable def blockTimeInv (n M m : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  sInf {s ∈ Set.Icc (0 : ℝ) 1 | t ≤ blockTimeScale n M m v s}

lemma blockTimeInv_def (n M m : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    blockTimeInv n M m v t = sInf {s ∈ Set.Icc (0 : ℝ) 1 | t ≤ blockTimeScale n M m v s} := rfl

section BlockTimeInvProps

variable {n M m : ℕ} {v : ℕ → ℝ} {Cmin r : ℝ}
  (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
  (hv : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
include hnm hCmin hr hv

lemma blockTimeScale_blockTimeInv {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    blockTimeInv n M m v t ∈ Set.Icc (0 : ℝ) 1 ∧
      blockTimeScale n M m v (blockTimeInv n M m v t) = t := by
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := (blockTimeScale_bijOn hnm hCmin hr hv).surjOn ht
  have hmono := blockTimeScale_strictMonoOn hnm hCmin hr hv
  have hset_eq : blockTimeInv n M m v t = s₀ := by
    rw [blockTimeInv_def]
    exact le_antisymm (csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩ ⟨hs₀_mem, hs₀_eq.symm.le⟩)
      (le_csInf ⟨s₀, hs₀_mem, hs₀_eq.symm.le⟩ fun s hs ↦
        (hmono.le_iff_le hs₀_mem hs.1).mp (hs₀_eq.symm ▸ hs.2))
  exact hset_eq ▸ ⟨hs₀_mem, hs₀_eq⟩

lemma blockTimeInv_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    blockTimeInv n M m v t ∈ Set.Icc (0 : ℝ) 1 :=
  (blockTimeScale_blockTimeInv hnm hCmin hr hv ht).1

lemma blockTimeInv_mapsTo :
    Set.MapsTo (blockTimeInv n M m v) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  fun _ ht ↦ blockTimeInv_mem_Icc hnm hCmin hr hv ht

lemma blockTimeInv_blockTimeScale {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    blockTimeInv n M m v (blockTimeScale n M m v s) = s := by
  have hp := blockTimeScale_blockTimeInv hnm hCmin hr hv
    ((blockTimeScale_bijOn hnm hCmin hr hv).mapsTo hs)
  exact (blockTimeScale_bijOn hnm hCmin hr hv).injOn hp.1 hs hp.2

lemma blockTimeInv_zero : blockTimeInv n M m v 0 = 0 := by
  simpa [blockTimeScale_zero] using
    blockTimeInv_blockTimeScale hnm hCmin hr hv (Set.left_mem_Icc.mpr zero_le_one)

lemma blockTimeInv_one : blockTimeInv n M m v 1 = 1 := by
  simpa [blockTimeScale_one hnm hCmin hr hv] using
    blockTimeInv_blockTimeScale hnm hCmin hr hv (Set.right_mem_Icc.mpr zero_le_one)

lemma blockTimeInv_strictMonoOn : StrictMonoOn (blockTimeInv n M m v) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 := blockTimeScale_blockTimeInv hnm hCmin hr hv ht₁
  have h2 := blockTimeScale_blockTimeInv hnm hCmin hr hv ht₂
  by_contra hle; push Not at hle
  linarith [(blockTimeScale_strictMonoOn hnm hCmin hr hv).monotoneOn h2.1 h1.1 hle, h1.2, h2.2]

lemma blockTimeInv_bijOn :
    Set.BijOn (blockTimeInv n M m v) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  ⟨blockTimeInv_mapsTo hnm hCmin hr hv, (blockTimeInv_strictMonoOn hnm hCmin hr hv).injOn,
    fun s hs ↦ ⟨blockTimeScale n M m v s, (blockTimeScale_bijOn hnm hCmin hr hv).mapsTo hs,
      blockTimeInv_blockTimeScale hnm hCmin hr hv hs⟩⟩

/-- On `[0, 1)`, `blockTimeInv` agrees with `sInf {s ∈ [0, 1] | t < b_m(s)}`. -/
lemma blockTimeInv_eq_sInf_lt {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    blockTimeInv n M m v t = sInf {s ∈ Set.Icc (0 : ℝ) 1 | t < blockTimeScale n M m v s} := by
  set S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | t < blockTimeScale n M m v s}
  have h1_mem : (1 : ℝ) ∈ S :=
    ⟨Set.right_mem_Icc.mpr zero_le_one, (blockTimeScale_one hnm hCmin hr hv).symm ▸ ht.2⟩
  have hbdd : BddBelow S := ⟨0, fun _ (hs : _ ∈ S) ↦ hs.1.1⟩
  have hpair := blockTimeScale_blockTimeInv hnm hCmin hr hv (Set.Ico_subset_Icc_self ht)
  set s₀ := blockTimeInv n M m v t
  refine le_antisymm (le_csInf ⟨1, h1_mem⟩ fun s (hs : s ∈ S) ↦
    ((blockTimeScale_strictMonoOn hnm hCmin hr hv).le_iff_le hpair.1 hs.1).mp
      (by linarith [hpair.2, hs.2])) ?_
  by_contra hlt; push Not at hlt
  have hsInf_le : sInf S ≤ 1 := csInf_le hbdd h1_mem
  have hu_mem : (s₀ + sInf S) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hpair.1.1, hlt], by linarith [hpair.1.2, hlt, hsInf_le]⟩
  have hbu : t < blockTimeScale n M m v ((s₀ + sInf S) / 2) :=
    hpair.2 ▸ blockTimeScale_strictMonoOn hnm hCmin hr hv hpair.1 hu_mem (by linarith [hlt])
  linarith [csInf_le hbdd ⟨hu_mem, hbu⟩]

end BlockTimeInvProps

/-- Upper Lipschitz bound `|a_m(t₂) - a_m(t₁)| ≤ (Cmax / Cmin) * |t₂ - t₁|` on `[0, 1]`. -/
theorem blockTimeInv_lipschitzOn {n M m : ℕ} {v : ℕ → ℝ} {Cmin Cmax r : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    |blockTimeInv n M m v t₂ - blockTimeInv n M m v t₁| ≤ (Cmax / Cmin) * |t₂ - t₁| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₂ t₁]; exact this ht₂ ht₁ (le_of_not_ge hle)
  have h1 := blockTimeScale_blockTimeInv hnm hCmin hr hvl ht₁
  have h2 := blockTimeScale_blockTimeInv hnm hCmin hr hvl ht₂
  have ha_le : blockTimeInv n M m v t₁ ≤ blockTimeInv n M m v t₂ :=
    (blockTimeInv_strictMonoOn hnm hCmin hr hvl).monotoneOn ht₁ ht₂ hle
  rw [abs_of_nonneg (sub_nonneg.mpr ha_le), abs_of_nonneg (sub_nonneg.mpr hle)]
  have hlb := blockTimeScale_lower_bound_sub hnm hCmin hr hvl hvu h1.1.1 ha_le h2.1.2
  rw [h1.2, h2.2] at hlb
  have hden_ub : ∫ s in (0 : ℝ)..1, blockDensity n M m v s ≤ r ^ 2 * Cmax := by
    simpa using integral_blockDensity_mono_ub hnm hvu le_rfl zero_le_one le_rfl
  have hCmax_pos : 0 < Cmax := pos_of_mul_pos_right
    ((integral_blockDensity_total_pos hnm hCmin hr hvl).trans_le hden_ub) (sq_pos_of_pos hr).le
  calc blockTimeInv n M m v t₂ - blockTimeInv n M m v t₁
      = (Cmax / Cmin) * ((Cmin / Cmax) * (blockTimeInv n M m v t₂ - blockTimeInv n M m v t₁)) := by
        field_simp [hCmin.ne', hCmax_pos.ne']
    _ ≤ (Cmax / Cmin) * (t₂ - t₁) :=
        mul_le_mul_of_nonneg_left hlb (div_nonneg hCmax_pos.le hCmin.le)

/-- Precomposing `f ∈ holderHalfBall L` with `blockTimeInv` lands in
`holderHalfBall (L * √(Cmax / Cmin))`. -/
theorem holderHalfBall_comp_blockTimeInv {n M m : ℕ} {v : ℕ → ℝ} {Cmin Cmax r L : ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax)
    (hL : 0 ≤ L) {f : ℝ → ℝ} (hf : f ∈ holderHalfBall L) :
    (f ∘ blockTimeInv n M m v) ∈ holderHalfBall (L * Real.sqrt (Cmax / Cmin)) :=
  holderHalfBall_comp_lipschitzOn hL hf ((one_le_div hCmin).mpr hC)
    (blockTimeInv_mapsTo hnm hCmin hr hvl)
    fun _ hx _ hy ↦ blockTimeInv_lipschitzOn hnm hCmin hr hvl hvu hy hx

end BlockTimeScale

/-! ### Dyadic Block Index Sets and Variance Balance Propositions -/

section DyadicBlockIdx

/-- Dyadic block index set `I_{k, j}^m = {i ∈ J_m | b_m(t_i^m) ∈ Δ_{k, j}}` (0-indexed `j`). -/
noncomputable def dyadicBlockIdx (n M m k j : ℕ) (v : ℕ → ℝ) : Finset ℕ := by
  classical
  exact (blockIndices n M m).filter fun i ↦
    blockTimeScale n M m v (blockDesignPoint n M m i) ∈ dyadicInterval k j

lemma dyadicBlockIdx_def (n M m k j : ℕ) (v : ℕ → ℝ) :
    dyadicBlockIdx n M m k j v =
      let _ := Classical.propDecidable
      (blockIndices n M m).filter fun i ↦
        blockTimeScale n M m v (blockDesignPoint n M m i) ∈ dyadicInterval k j := rfl

@[simp] lemma mem_dyadicBlockIdx_iff {n M m k j i : ℕ} {v : ℕ → ℝ} :
    i ∈ dyadicBlockIdx n M m k j v ↔
      i ∈ blockIndices n M m ∧
        blockTimeScale n M m v (blockDesignPoint n M m i) ∈ dyadicInterval k j := by
  classical
  rw [dyadicBlockIdx_def, Finset.mem_filter]

lemma dyadicBlockIdx_subset_blockIndices (n M m k j : ℕ) (v : ℕ → ℝ) :
    dyadicBlockIdx n M m k j v ⊆ blockIndices n M m := fun _ hi ↦
  (mem_dyadicBlockIdx_iff.mp hi).1

lemma dyadicBlockIdx_zero {n M m : ℕ} {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hv : ∀ i ∈ blockIndices n M m, 0 ≤ v (i * 2 ^ (M - m))) :
    dyadicBlockIdx n M m 0 0 v = blockIndices n M m := by
  ext i; rw [mem_dyadicBlockIdx_iff, dyadicInterval_zero_zero]
  exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, blockTimeScale_mapsTo hnm hv
    (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi).2)⟩⟩

lemma disjoint_dyadicBlockIdx_children (n M m k j : ℕ) (v : ℕ → ℝ) :
    Disjoint (dyadicBlockIdx n M m (k + 1) (2 * j) v)
      (dyadicBlockIdx n M m (k + 1) (2 * j + 1) v) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  exact Set.disjoint_left.mp (disjoint_dyadicInterval_children k j)
    (mem_dyadicBlockIdx_iff.mp hi1).2 (mem_dyadicBlockIdx_iff.mp hi2).2

lemma dyadicBlockIdx_split (n M m k j : ℕ) (v : ℕ → ℝ) :
    dyadicBlockIdx n M m k j v =
      dyadicBlockIdx n M m (k + 1) (2 * j) v ∪
        dyadicBlockIdx n M m (k + 1) (2 * j + 1) v := by
  ext i; simp only [Finset.mem_union, mem_dyadicBlockIdx_iff, dyadicInterval_eq_union_children k j,
    Set.mem_union]; tauto

lemma dyadicBlockIdx_disjoint {n M m k j₁ j₂ : ℕ} (v : ℕ → ℝ) (h : j₁ ≠ j₂) :
    Disjoint (dyadicBlockIdx n M m k j₁ v) (dyadicBlockIdx n M m k j₂ v) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  exact Set.disjoint_left.mp (dyadicInterval_disjoint h)
    (mem_dyadicBlockIdx_iff.mp hi1).2 (mem_dyadicBlockIdx_iff.mp hi2).2

lemma biUnion_dyadicBlockIdx {n M m : ℕ} (k : ℕ) {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hv : ∀ i ∈ blockIndices n M m, 0 ≤ v (i * 2 ^ (M - m))) :
    (Finset.range (2 ^ k)).biUnion (fun j ↦ dyadicBlockIdx n M m k j v) = blockIndices n M m := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_range, mem_dyadicBlockIdx_iff]
  refine ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ?_⟩
  have hb := blockTimeScale_mapsTo hnm hv (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi).2)
  rw [← iUnion_dyadicInterval_eq_Icc k] at hb
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hb
  rcases hb with ⟨j, hj, hmem⟩; exact ⟨j, hj, hi, hmem⟩

private lemma three_le_of_gt_two_mul_div {nMin : ℕ} {Cmin Cmax : ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) : 3 ≤ nMin := by
  have h2 : (2 : ℝ) ≤ 2 * Cmax / Cmin := (le_div_iff₀ hCmin).mpr (by linarith)
  exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h2.trans_lt hnMin : 2 < nMin)

private lemma mul_pow_le_of_blockMaxLevel {n nMin M : ℕ} {Cmin Cmax : ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
    (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin) : 3 ≤ nMin ∧ nMin * 2 ^ M ≤ n := by
  have h3 := three_le_of_gt_two_mul_div hCmin hC hnMin
  exact ⟨h3, hM ▸ (blockMaxLevel_bounds (by omega) hn).1⟩

private lemma two_pow_sub_le_of_le {n nMin M m : ℕ}
    (hnMin : 0 < nMin) (hlb : nMin * 2 ^ M ≤ n) : 2 ^ (M - m) ≤ n :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le M m)).trans
    ((Nat.le_mul_of_pos_left _ hnMin).trans hlb)

private lemma blockTimeScale_step_le {n M m i : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r) (hi : i ∈ blockIndices n M m)
    (hvl : ∀ j ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (j * 2 ^ (M - m)))
    (hvu : ∀ j ∈ blockIndices n M m, v (j * 2 ^ (M - m)) ≤ r ^ 2 * Cmax) :
    blockTimeScale n M m v (blockDesignPoint n M m i) -
        blockTimeScale n M m v (blockDesignPoint n M m (i - 1)) ≤
      ((2 ^ (M - m) : ℝ) / n / ∫ s in (0 : ℝ)..1, blockDensity n M m v s) * (r ^ 2 * Cmax) := by
  have hden := integral_blockDensity_total_pos hnm hCmin hr hvl
  rw [blockTimeScale_sub_step hi]
  exact mul_le_mul_of_nonneg_left (hvu i hi) (div_nonneg (by positivity) hden.le)

private lemma blockTimeScale_step_lt_half_pow {n nMin M m : ℕ} {Cmin Cmax r : ℝ}
    {v : ℕ → ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hlb : nMin * 2 ^ M ≤ n) (hm : m ≤ M)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m))) :
    ((2 ^ (M - m) : ℝ) / n / ∫ s in (0 : ℝ)..1, blockDensity n M m v s) * (r ^ 2 * Cmax) <
      (2 : ℝ)⁻¹ ^ (m + 1) := by
  have h3 := three_le_of_gt_two_mul_div hCmin hC hnMin
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.two_pow_pos M)) hlb
  have hnm := two_pow_sub_le_of_le (m := m) (by omega) hlb
  have hden_lb : r ^ 2 * Cmin ≤ ∫ s in (0 : ℝ)..1, blockDensity n M m v s := by
    simpa using integral_blockDensity_mono_lb hnm hvl le_rfl zero_le_one le_rfl
  have hstep_le : (2 ^ (M - m) : ℝ) / n ≤ 1 / ((nMin : ℝ) * 2 ^ m) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn_pos) (by positivity)]
    calc (2 ^ (M - m) : ℝ) * ((nMin : ℝ) * (2 : ℝ) ^ m)
        = (nMin : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (M - m)) := by ring
      _ = (nMin : ℝ) * (2 : ℝ) ^ M := by rw [← pow_add, show m + (M - m) = M by omega]
      _ ≤ 1 * (n : ℝ) := by simpa using (by exact_mod_cast hlb : (nMin : ℝ) * (2 : ℝ) ^ M ≤ n)
  have hfrac_lt : (Cmax / Cmin) / (nMin : ℝ) < (2 : ℝ)⁻¹ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < nMin))]
    linarith [hnMin, show (2 : ℝ)⁻¹ * (nMin : ℝ) = (nMin : ℝ) / 2 by ring,
      show 2 * Cmax / Cmin = 2 * (Cmax / Cmin) by ring]
  have hCmax_nn : 0 ≤ Cmax := (hCmin.trans_le hC).le
  calc ((2 ^ (M - m) : ℝ) / n / ∫ s in (0 : ℝ)..1, blockDensity n M m v s) * (r ^ 2 * Cmax)
      ≤ (1 / ((nMin : ℝ) * (2 : ℝ) ^ m) / (r ^ 2 * Cmin)) * (r ^ 2 * Cmax) :=
        mul_le_mul_of_nonneg_right
          (div_le_div₀ (by positivity) hstep_le (by positivity) hden_lb) (by positivity)
    _ = ((Cmax / Cmin) / (nMin : ℝ)) * (2 : ℝ)⁻¹ ^ m := by
        rw [inv_pow]; field_simp [pow_ne_zero 2 hr.ne', hCmin.ne',
          (Nat.cast_pos.mpr (by omega : 0 < nMin)).ne']
    _ < (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m := mul_lt_mul_of_pos_right hfrac_lt (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (m + 1) := by rw [pow_succ']

private lemma blockTimeScale_tail_lt_step {n M m : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax) :
    1 - blockTimeScale n M m v (blockDesignPoint n M m (n / 2 ^ (M - m))) <
      ((2 ^ (M - m) : ℝ) / n / ∫ s in (0 : ℝ)..1, blockDensity n M m v s) * (r ^ 2 * Cmax) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos (M - m)) hnm
  have hnm_mem : n / 2 ^ (M - m) ∈ blockIndices n M m :=
    mem_blockIndices_iff.mpr ⟨Nat.div_pos hnm (Nat.two_pow_pos (M - m)), le_rfl⟩
  have hden_pos := integral_blockDensity_total_pos hnm hCmin hr hvl
  have hcongr :
      ∫ s in blockDesignPoint n M m (n / 2 ^ (M - m))..1, blockDensity n M m v s =
        ∫ _ in blockDesignPoint n M m (n / 2 ^ (M - m))..1,
          v ((n / 2 ^ (M - m)) * 2 ^ (M - m)) :=
    intervalIntegral.integral_congr_Ioo_of_le (blockDesignPoint_le_one le_rfl) fun _ hs ↦
      blockDensity_eq_tail ⟨hs.1, hs.2.le⟩
  have h1_sub_lt : 1 - blockDesignPoint n M m (n / 2 ^ (M - m)) < (2 ^ (M - m) : ℝ) / n := by
    rw [blockDesignPoint_def, designPoint_def]
    have hrem : n - n / 2 ^ (M - m) * 2 ^ (M - m) < 2 ^ (M - m) := by
      rw [Nat.sub_eq_of_eq_add
        (add_comm (n % 2 ^ (M - m)) _ ▸ (Nat.div_add_mod' n (2 ^ (M - m))).symm)]
      exact Nat.mod_lt n (Nat.two_pow_pos (M - m))
    have hrem_r : (n : ℝ) - ((n / 2 ^ (M - m) * 2 ^ (M - m) : ℕ) : ℝ) < (2 ^ (M - m) : ℝ) := by
      rw [← Nat.cast_sub (Nat.div_mul_le_self n _)]; exact_mod_cast hrem
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    calc 1 - ((n / 2 ^ (M - m) * 2 ^ (M - m) : ℕ) : ℝ) / n
        = ((n : ℝ) - ((n / 2 ^ (M - m) * 2 ^ (M - m) : ℕ) : ℝ)) / n := by
          field_simp [hn_r.ne']
      _ < (2 ^ (M - m) : ℝ) / n := div_lt_div_of_pos_right hrem_r hn_r
  have hv_pos : 0 < v ((n / 2 ^ (M - m)) * 2 ^ (M - m)) :=
    (by positivity : 0 < r ^ 2 * Cmin).trans_le (hvl _ hnm_mem)
  nth_rw 1 [← blockTimeScale_one hnm hCmin hr hvl]
  rw [blockTimeScale_sub_div, hcongr, intervalIntegral.integral_const, smul_eq_mul]
  calc (1 - blockDesignPoint n M m (n / 2 ^ (M - m))) * v ((n / 2 ^ (M - m)) * 2 ^ (M - m)) /
          (∫ s in (0 : ℝ)..1, blockDensity n M m v s)
      < ((2 ^ (M - m) : ℝ) / n) * v ((n / 2 ^ (M - m)) * 2 ^ (M - m)) /
          (∫ s in (0 : ℝ)..1, blockDensity n M m v s) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1_sub_lt hv_pos) hden_pos
    _ ≤ ((2 ^ (M - m) : ℝ) / n / ∫ s in (0 : ℝ)..1, blockDensity n M m v s) * (r ^ 2 * Cmax) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left (hvu _ hnm_mem) (div_nonneg (by positivity) hden_pos.le)

private lemma prop_IMKJ_of_mul_pow_le {n nMin M m k j : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hlb : nMin * 2 ^ M ≤ n)
    (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax) :
    2 ≤ (dyadicBlockIdx n M m k j v).card := by
  have h3 := three_le_of_gt_two_mul_div hCmin hC hnMin
  have hnm := two_pow_sub_le_of_le (m := m) (by omega) hlb
  have hnm_ge3 : 3 ≤ n / 2 ^ (M - m) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (M - m))).mpr
    ((Nat.mul_le_mul_right _ h3).trans
      ((Nat.mul_le_mul_left nMin (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le M m))).trans hlb))
  have hpow_m : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : k + 1 ≤ m + 1)
  have hstep_ub := (blockTimeScale_step_lt_half_pow hCmin hC hr hnMin hlb hm hvl).trans_le hpow_m
  have hstep_lt : ∀ i ∈ blockIndices n M m,
      blockTimeScale n M m v (blockDesignPoint n M m i) -
          blockTimeScale n M m v (blockDesignPoint n M m (i - 1)) < (2 : ℝ)⁻¹ ^ (k + 1) :=
    fun i hi ↦ (blockTimeScale_step_le hnm hCmin hr hi hvl hvu).trans_lt hstep_ub
  have htail_lt := (blockTimeScale_tail_lt_step hnm hCmin hr hvl hvu).trans hstep_ub
  have hpow_2 : (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) := by
    rw [pow_succ']; ring
  by_cases hj0 : j = 0
  · subst hj0
    have h1_mem : 1 ∈ blockIndices n M m := mem_blockIndices_iff.mpr ⟨le_rfl, by omega⟩
    have h2_mem : 2 ∈ blockIndices n M m := mem_blockIndices_iff.mpr ⟨by omega, by omega⟩
    have hb1 := hstep_lt 1 h1_mem; have hb2 := hstep_lt 2 h2_mem
    simp only [Nat.sub_self, blockDesignPoint_zero, blockTimeScale_zero, sub_zero] at hb1
    have hmaps := blockTimeScale_mapsTo hnm fun i hi ↦ le_trans (by positivity) (hvl i hi)
    have hsub : {1, 2} ⊆ dyadicBlockIdx n M m k 0 v := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [mem_dyadicBlockIdx_iff, dyadicInterval_zero]
      rcases hi with rfl | rfl
      · exact ⟨h1_mem, (hmaps (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp h1_mem).2)).1,
          by linarith [hb1, show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) by positivity, hpow_2]⟩
      · exact ⟨h2_mem, (hmaps (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp h2_mem).2)).1,
          by linarith [hb1, hb2, hpow_2]⟩
    exact (by norm_num : 2 = ({1, 2} : Finset ℕ).card) ▸ Finset.card_le_card hsub
  · set a : ℝ := (j : ℝ) * (2 : ℝ)⁻¹ ^ k; set b : ℝ := ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k
    have ha_lt : a < blockTimeScale n M m v (blockDesignPoint n M m (n / 2 ^ (M - m))) := by
      have hj1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (hj : j + 1 ≤ 2 ^ k)
      have ha_ub : a ≤ 1 - (2 : ℝ)⁻¹ ^ k := by
        calc a ≤ ((2 : ℝ) ^ k - 1) * (2 : ℝ)⁻¹ ^ k :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1 - (2 : ℝ)⁻¹ ^ k := by
              rw [sub_mul, one_mul, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      linarith [htail_lt, ha_ub, hpow_2, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
    have hex : ∃ i ∈ blockIndices n M m,
        a < blockTimeScale n M m v (blockDesignPoint n M m i) :=
      ⟨n / 2 ^ (M - m), mem_blockIndices_iff.mpr ⟨by omega, le_rfl⟩, ha_lt⟩
    classical
    let i₀ := Nat.find hex; have hi₀_spec := Nat.find_spec hex
    have hi₀_prev : blockTimeScale n M m v (blockDesignPoint n M m (i₀ - 1)) ≤ a := by
      have hi₀_pos : 1 ≤ i₀ := (mem_blockIndices_iff.mp hi₀_spec.1).1
      by_cases hi1 : i₀ = 1
      · rw [hi1, Nat.sub_self, blockDesignPoint_zero, blockTimeScale_zero]; positivity
      · by_contra hgt; push Not at hgt
        exact Nat.find_min hex (by omega : i₀ - 1 < i₀) ⟨mem_blockIndices_iff.mpr
          ⟨by omega, (mem_blockIndices_iff.mp hi₀_spec.1).2.trans' (by omega)⟩, hgt⟩
    have hi₀_ub : blockTimeScale n M m v (blockDesignPoint n M m i₀) <
        a + (2 : ℝ)⁻¹ ^ (k + 1) := by linarith [hstep_lt i₀ hi₀_spec.1, hi₀_prev]
    have hi₀_lt_nm : i₀ < n / 2 ^ (M - m) := by
      by_contra hge
      have hi₀_eq : i₀ = n / 2 ^ (M - m) :=
        le_antisymm (mem_blockIndices_iff.mp hi₀_spec.1).2 (not_lt.mp hge)
      have hb_le : b ≤ 1 := by
        calc b ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_of_lt hj) (by positivity)
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      rw [hi₀_eq] at hi₀_ub
      linarith [htail_lt, hi₀_ub, hb_le, hpow_2, show b = a + (2 : ℝ)⁻¹ ^ k by dsimp [a, b]; ring]
    have hi₁_mem : i₀ + 1 ∈ blockIndices n M m := mem_blockIndices_iff.mpr ⟨by omega, hi₀_lt_nm⟩
    have hi₁_gt : a < blockTimeScale n M m v (blockDesignPoint n M m (i₀ + 1)) := by
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos (M - m)) hnm
      exact hi₀_spec.2.trans (blockTimeScale_strictMonoOn hnm hCmin hr hvl
        (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi₀_spec.1).2)
        (blockDesignPoint_mem_Icc hi₀_lt_nm)
        (blockDesignPoint_strictMono hn_pos (Nat.lt_succ_self i₀)))
    have hba : b = a + (2 : ℝ)⁻¹ ^ k := by dsimp [a, b]; ring
    have hi₁_ub : blockTimeScale n M m v (blockDesignPoint n M m (i₀ + 1)) < b := by
      have h1 := hstep_lt (i₀ + 1) hi₁_mem; simp only [Nat.add_sub_cancel] at h1
      linarith [hi₀_ub, h1, hba, hpow_2]
    have hsub : {i₀, i₀ + 1} ⊆ dyadicBlockIdx n M m k j v := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [mem_dyadicBlockIdx_iff, dyadicInterval_of_ne_zero hj0]
      rcases hi with rfl | rfl
      · exact ⟨hi₀_spec.1, hi₀_spec.2, by
          dsimp only [a, b] at hba hi₀_ub ⊢
          linarith [hi₀_ub, hba, hpow_2, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) by positivity]⟩
      · exact ⟨hi₁_mem, hi₁_gt, hi₁_ub.le⟩
    exact (Finset.card_pair (by omega : i₀ ≠ i₀ + 1)) ▸ Finset.card_le_card hsub

/-- Proposition `Prop-IMKJ`: every dyadic block `I_{k, j}^m` (`k ≤ m ≤ M`, `j < 2 ^ k`) has at
least two elements whenever `nMin > 2 * Cmax / Cmin` and `0 < Cmin ≤ Cmax`. -/
theorem prop_IMKJ {n nMin M m k j : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax) :
    2 ≤ (dyadicBlockIdx n M m k j v).card :=
  prop_IMKJ_of_mul_pow_le hCmin hC hr hnMin
    (mul_pow_le_of_blockMaxLevel hCmin hC hnMin hn hM).2 hm hk hj hvl hvu

/-- Block variance sum `B_{k, j}^m = ∑ i ∈ I_{k, j}^m, v (i * 2 ^ (M - m))`. -/
noncomputable def blockVarSum (n M m k j : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ dyadicBlockIdx n M m k j v, v (i * 2 ^ (M - m))

lemma blockVarSum_def (n M m k j : ℕ) (v : ℕ → ℝ) :
    blockVarSum n M m k j v = ∑ i ∈ dyadicBlockIdx n M m k j v, v (i * 2 ^ (M - m)) := rfl

lemma blockVarSum_split (n M m k j : ℕ) (v : ℕ → ℝ) :
    blockVarSum n M m k j v =
      blockVarSum n M m (k + 1) (2 * j) v + blockVarSum n M m (k + 1) (2 * j + 1) v := by
  rw [blockVarSum_def, blockVarSum_def, blockVarSum_def, dyadicBlockIdx_split,
    Finset.sum_union (disjoint_dyadicBlockIdx_children n M m k j v)]

private lemma dyadicInterval_order_convex {k j : ℕ} {x y z : ℝ}
    (hx : x ∈ dyadicInterval k j) (hz : z ∈ dyadicInterval k j) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ dyadicInterval k j := by
  rw [dyadicInterval_def] at hx hz ⊢
  split_ifs at hx hz ⊢ <;> [exact ⟨hx.1.trans hxy, hyz.trans hz.2⟩;
    exact ⟨hx.1.trans_le hxy, hyz.trans hz.2⟩]

private lemma sum_Icc_sub {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc a b, (f i - f (i - 1)) = f b - f (a - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring

private lemma blockVarSum_eq_sub {n M m k l : ℕ} {Cmin r : ℝ} {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hS : (dyadicBlockIdx n M m k l v).Nonempty) :
    blockVarSum n M m k l v =
      ((∫ s in (0 : ℝ)..1, blockDensity n M m v s) / ((2 ^ (M - m) : ℝ) / n)) *
        (blockTimeScale n M m v (blockDesignPoint n M m ((dyadicBlockIdx n M m k l v).max' hS)) -
          blockTimeScale n M m v
            (blockDesignPoint n M m ((dyadicBlockIdx n M m k l v).min' hS - 1))) := by
  let S := dyadicBlockIdx n M m k l v; let a := S.min' hS; let b := S.max' hS
  have ha_J := (mem_dyadicBlockIdx_iff.mp (S.min'_mem hS)).1
  have hb_J := (mem_dyadicBlockIdx_iff.mp (S.max'_mem hS)).1
  have ha1 := (mem_blockIndices_iff.mp ha_J).1; have hb_nm := (mem_blockIndices_iff.mp hb_J).2
  have hab : a ≤ b := S.min'_le b (S.max'_mem hS)
  have hS_eq : S = Finset.Icc a b := by
    ext i; rw [Finset.mem_Icc]
    refine ⟨fun hi ↦ ⟨S.min'_le i hi, S.le_max' i hi⟩, fun ⟨hai, hib⟩ ↦ ?_⟩
    have hi_J : i ∈ blockIndices n M m := mem_blockIndices_iff.mpr ⟨ha1.trans hai, hib.trans hb_nm⟩
    have hmono := (blockTimeScale_strictMonoOn hnm hCmin hr hvl).monotoneOn
    exact mem_dyadicBlockIdx_iff.mpr ⟨hi_J, dyadicInterval_order_convex
      (mem_dyadicBlockIdx_iff.mp (S.min'_mem hS)).2 (mem_dyadicBlockIdx_iff.mp (S.max'_mem hS)).2
      (hmono (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp ha_J).2)
        (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi_J).2) (blockDesignPoint_mono hai))
      (hmono (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi_J).2)
        (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hb_J).2) (blockDesignPoint_mono hib))⟩
  set I_tot := ∫ s in (0 : ℝ)..1, blockDensity n M m v s; set dt := (2 ^ (M - m) : ℝ) / n
  have hI_pos := integral_blockDensity_total_pos hnm hCmin hr hvl
  have hdt_pos : 0 < dt :=
    div_pos (by positivity) (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos (M - m)) hnm))
  have hstep_sum :
      ∑ i ∈ Finset.Icc a b,
          (blockTimeScale n M m v (blockDesignPoint n M m i) -
            blockTimeScale n M m v (blockDesignPoint n M m (i - 1))) =
        (dt / I_tot) * ∑ i ∈ Finset.Icc a b, v (i * 2 ^ (M - m)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact blockTimeScale_sub_step (mem_blockIndices_iff.mpr ⟨ha1.trans hi.1, hi.2.trans hb_nm⟩)
  change ∑ i ∈ S, v (i * 2 ^ (M - m)) = _
  rw [hS_eq, ← sum_Icc_sub hab (fun i ↦ blockTimeScale n M m v (blockDesignPoint n M m i)),
    hstep_sum, ← mul_assoc, div_mul_div_cancel₀ hdt_pos.ne', div_self hI_pos.ne', one_mul]

private lemma blockTimeScale_min_prev_bounds {n M m k l : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax)
    (hS : (dyadicBlockIdx n M m (k + 1) l v).Nonempty)
    (heps_lt : ((2 ^ (M - m) : ℝ) / n / ∫ s in (0 : ℝ)..1, blockDensity n M m v s) *
      (r ^ 2 * Cmax) < (2 : ℝ)⁻¹ ^ (k + 1)) :
    let a := (dyadicBlockIdx n M m (k + 1) l v).min' hS
    let eps := ((2 ^ (M - m) : ℝ) / n / ∫ s in (0 : ℝ)..1, blockDensity n M m v s) *
      (r ^ 2 * Cmax)
    (l : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) - eps <
        blockTimeScale n M m v (blockDesignPoint n M m (a - 1)) ∧
      blockTimeScale n M m v (blockDesignPoint n M m (a - 1)) ≤
        (l : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
  set S := dyadicBlockIdx n M m (k + 1) l v; set a := S.min' hS
  set I_tot := ∫ s in (0 : ℝ)..1, blockDensity n M m v s
  set eps := ((2 ^ (M - m) : ℝ) / n / I_tot) * (r ^ 2 * Cmax)
  have hI_pos := integral_blockDensity_total_pos hnm hCmin hr hvl
  have hdt_pos : 0 < (2 ^ (M - m) : ℝ) / n :=
    div_pos (by positivity) (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos (M - m)) hnm))
  have ha_mem := S.min'_mem hS; have ha_J := (mem_dyadicBlockIdx_iff.mp ha_mem).1
  have ha1 := (mem_blockIndices_iff.mp ha_J).1
  by_cases hl0 : l = 0
  · subst hl0
    have h1_J : 1 ∈ blockIndices n M m :=
      mem_blockIndices_iff.mpr ⟨le_rfl, Nat.div_pos hnm (Nat.two_pow_pos (M - m))⟩
    have hb1_lt : blockTimeScale n M m v (blockDesignPoint n M m 1) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
      have h1 := blockTimeScale_step_le hnm hCmin hr h1_J hvl hvu
      simp only [Nat.sub_self, blockDesignPoint_zero, blockTimeScale_zero, sub_zero] at h1
      exact h1.trans heps_lt.le
    have h1_mem : 1 ∈ S := mem_dyadicBlockIdx_iff.mpr ⟨h1_J, dyadicInterval_zero (k + 1) ▸
      ⟨(blockTimeScale_mapsTo hnm (fun i hi ↦ le_trans (by positivity) (hvl i hi))
        (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp h1_J).2)).1, hb1_lt⟩⟩
    have ha_eq : a = 1 := le_antisymm (S.min'_le 1 h1_mem) ha1
    have heps_pos : 0 < eps := mul_pos (div_pos hdt_pos hI_pos)
      (mul_pos (sq_pos_of_pos hr) (hCmin.trans_le hC))
    simp only [Nat.cast_zero, zero_mul, zero_sub, ha_eq, Nat.sub_self, blockDesignPoint_zero,
      blockTimeScale_zero]; exact ⟨by linarith, le_rfl⟩
  · have ha_dyad := (mem_dyadicBlockIdx_iff.mp ha_mem).2
    rw [dyadicInterval_of_ne_zero hl0] at ha_dyad
    refine ⟨by linarith [ha_dyad.1, blockTimeScale_step_le hnm hCmin hr ha_J hvl hvu], ?_⟩
    by_cases ha1_eq : a = 1
    · rw [ha1_eq, Nat.sub_self, blockDesignPoint_zero, blockTimeScale_zero]; positivity
    · have hprev_J : a - 1 ∈ blockIndices n M m :=
        mem_blockIndices_iff.mpr ⟨by omega, (mem_blockIndices_iff.mp ha_J).2.trans' (by omega)⟩
      have hnot : blockTimeScale n M m v (blockDesignPoint n M m (a - 1)) ∉
          dyadicInterval (k + 1) l := fun hmem ↦ by
        have := S.min'_le (a - 1) (mem_dyadicBlockIdx_iff.mpr ⟨hprev_J, hmem⟩); omega
      have hle_w := (blockTimeScale_strictMonoOn hnm hCmin hr hvl).monotoneOn
        (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hprev_J).2)
        (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp ha_J).2)
        (blockDesignPoint_mono (by omega : a - 1 ≤ a))
      rw [dyadicInterval_of_ne_zero hl0, Set.mem_Ioc, not_and_or] at hnot
      exact hnot.elim not_lt.mp fun hgt ↦ absurd (hle_w.trans ha_dyad.2) hgt

private lemma blockTimeScale_max_bounds {n M m k l : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax)
    (hl : l < 2 ^ (k + 1)) (hS : (dyadicBlockIdx n M m (k + 1) l v).Nonempty)
    (htail_half : 1 - blockTimeScale n M m v (blockDesignPoint n M m (n / 2 ^ (M - m))) <
      (2 : ℝ)⁻¹ ^ (k + 1)) :
    let b := (dyadicBlockIdx n M m (k + 1) l v).max' hS
    let eps := ((2 ^ (M - m) : ℝ) / n / ∫ s in (0 : ℝ)..1, blockDensity n M m v s) *
      (r ^ 2 * Cmax)
    ((l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) - eps <
        blockTimeScale n M m v (blockDesignPoint n M m b) ∧
      blockTimeScale n M m v (blockDesignPoint n M m b) ≤
        ((l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by
  set S := dyadicBlockIdx n M m (k + 1) l v; set b := S.max' hS
  set w : ℝ := ((l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)
  have hb_mem := S.max'_mem hS; have hb_J := (mem_dyadicBlockIdx_iff.mp hb_mem).1
  have hb_nm := (mem_blockIndices_iff.mp hb_J).2
  have hb_ub : blockTimeScale n M m v (blockDesignPoint n M m b) ≤ w :=
    (dyadicInterval_subset_Icc_endpoints (k + 1) l (mem_dyadicBlockIdx_iff.mp hb_mem).2).2
  refine ⟨?_, hb_ub⟩
  by_cases hbn : b = n / 2 ^ (M - m)
  · have hl_eq : l = 2 ^ (k + 1) - 1 := by
      by_contra hne
      have hw_le : w ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 1) := by
        have hl1 : ((l : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) - 1 := by
          have : (l : ℝ) + 1 + 1 ≤ (2 : ℝ) ^ (k + 1) := by
            exact_mod_cast (by omega : l + 2 ≤ 2 ^ (k + 1))
          linarith
        calc w ≤ ((2 : ℝ) ^ (k + 1) - 1) * (2 : ℝ)⁻¹ ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hl1 (by positivity)
          _ = 1 - (2 : ℝ)⁻¹ ^ (k + 1) := by
              rw [sub_mul, one_mul, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      rw [hbn] at hb_ub; linarith [htail_half, hw_le, hb_ub]
    have hw1 : w = 1 := by
      have hl1 : l + 1 = 2 ^ (k + 1) := by have := Nat.one_le_two_pow (n := k + 1); omega
      calc w = (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by dsimp [w]; congr 1; exact_mod_cast hl1
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    rw [hw1, hbn]; linarith [blockTimeScale_tail_lt_step hnm hCmin hr hvl hvu]
  · have hnext_J : b + 1 ∈ blockIndices n M m :=
      mem_blockIndices_iff.mpr ⟨by omega, lt_of_le_of_ne hb_nm hbn⟩
    have hnot : blockTimeScale n M m v (blockDesignPoint n M m (b + 1)) ∉
        dyadicInterval (k + 1) l := fun hmem ↦ by
      have := S.le_max' (b + 1) (mem_dyadicBlockIdx_iff.mpr ⟨hnext_J, hmem⟩); omega
    have hle_b := (blockTimeScale_strictMonoOn hnm hCmin hr hvl).monotoneOn
      (blockDesignPoint_mem_Icc hb_nm)
      (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hnext_J).2)
      (blockDesignPoint_mono (Nat.le_succ b))
    have hb_dyad := (mem_dyadicBlockIdx_iff.mp hb_mem).2
    have hgt_w : w < blockTimeScale n M m v (blockDesignPoint n M m (b + 1)) := by
      rw [dyadicInterval_def] at hb_dyad hnot
      split_ifs at hb_dyad hnot with hl0
      · rw [Set.mem_Icc, not_and_or] at hnot
        exact hnot.elim (fun h ↦ absurd (hb_dyad.1.trans hle_b) h)
          (fun h ↦ by simpa [w, hl0] using not_le.mp h)
      · rw [Set.mem_Ioc, not_and_or] at hnot
        exact hnot.elim (fun h ↦ absurd (hb_dyad.1.trans_le hle_b) h) not_le.mp
    have hstep := blockTimeScale_step_le hnm hCmin hr hnext_J hvl hvu
    simp only [Nat.add_sub_cancel] at hstep; linarith

private lemma blockVarSum_child_bounds {n nMin M m k l : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hlb : nMin * 2 ^ M ≤ n)
    (hm : m ≤ M) (hk : k < m) (hl : l < 2 ^ (k + 1))
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax) :
    let I_tot := ∫ s in (0 : ℝ)..1, blockDensity n M m v s; let dt := (2 ^ (M - m) : ℝ) / n
    (I_tot / dt) * (2 : ℝ)⁻¹ ^ (k + 1) - r ^ 2 * Cmax < blockVarSum n M m (k + 1) l v ∧
      blockVarSum n M m (k + 1) l v < (I_tot / dt) * (2 : ℝ)⁻¹ ^ (k + 1) + r ^ 2 * Cmax ∧
      (1 / 2 : ℝ) * (I_tot / dt) * (2 : ℝ)⁻¹ ^ (k + 1) < blockVarSum n M m (k + 1) l v ∧
      blockVarSum n M m (k + 1) l v < (3 / 2 : ℝ) * (I_tot / dt) * (2 : ℝ)⁻¹ ^ (k + 1) := by
  have h3 := three_le_of_gt_two_mul_div hCmin hC hnMin
  have hnm := two_pow_sub_le_of_le (m := m) (by omega) hlb
  have hS : (dyadicBlockIdx n M m (k + 1) l v).Nonempty := Finset.card_pos.mp
    (lt_of_lt_of_le (by norm_num) (prop_IMKJ_of_mul_pow_le hCmin hC hr hnMin hlb hm hk hl hvl hvu))
  set I_tot := ∫ s in (0 : ℝ)..1, blockDensity n M m v s; set dt := (2 ^ (M - m) : ℝ) / n
  set eps := (dt / I_tot) * (r ^ 2 * Cmax)
  have heps_m : eps < (2 : ℝ)⁻¹ ^ (m + 1) :=
    blockTimeScale_step_lt_half_pow hCmin hC hr hnMin hlb hm hvl
  have heps_half : eps < (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
    have hle : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      calc (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ ((k + 1) + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ']; ring
    exact heps_m.trans_le hle
  have heps_k : eps < (2 : ℝ)⁻¹ ^ (k + 1) :=
    by linarith [heps_half, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
  have htail_half : 1 - blockTimeScale n M m v (blockDesignPoint n M m (n / 2 ^ (M - m))) <
      (2 : ℝ)⁻¹ ^ (k + 1) := (blockTimeScale_tail_lt_step hnm hCmin hr hvl hvu).trans heps_k
  have hmin := blockTimeScale_min_prev_bounds hnm hCmin hC hr hvl hvu hS heps_k
  have hmax := blockTimeScale_max_bounds hnm hCmin hr hvl hvu hl hS htail_half
  have hwu : ((l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) - (l : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) =
      (2 : ℝ)⁻¹ ^ (k + 1) := by ring
  have hI_pos := integral_blockDensity_total_pos hnm hCmin hr hvl
  have hdt_pos : 0 < dt :=
    div_pos (by positivity) (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos (M - m)) hnm))
  have hIdt_pos : 0 < I_tot / dt := div_pos hI_pos hdt_pos
  have hIdt_eps : (I_tot / dt) * eps = r ^ 2 * Cmax := by
    dsimp [eps]; rw [← mul_assoc, div_mul_div_cancel₀ hdt_pos.ne', div_self hI_pos.ne', one_mul]
  let diff := blockTimeScale n M m v
      (blockDesignPoint n M m ((dyadicBlockIdx n M m (k + 1) l v).max' hS)) -
    blockTimeScale n M m v
      (blockDesignPoint n M m ((dyadicBlockIdx n M m (k + 1) l v).min' hS - 1))
  have hdiff_lb : (2 : ℝ)⁻¹ ^ (k + 1) - eps < diff := by
    dsimp only [diff]; linarith [hmin.2, hmax.1, hwu]
  have hdiff_ub : diff < (2 : ℝ)⁻¹ ^ (k + 1) + eps := by
    dsimp only [diff]; linarith [hmin.1, hmax.2, hwu]
  have hsub : blockVarSum n M m (k + 1) l v = (I_tot / dt) * diff :=
    blockVarSum_eq_sub hnm hCmin hr hvl hS
  rw [hsub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_left hdiff_lb hIdt_pos; rwa [mul_sub, hIdt_eps] at h
  · have h := mul_lt_mul_of_pos_left hdiff_ub hIdt_pos; rwa [mul_add, hIdt_eps] at h
  · have h := mul_lt_mul_of_pos_left (by linarith [hdiff_lb, heps_half] :
      (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) < diff) hIdt_pos
    rwa [← mul_assoc, mul_comm (I_tot / dt) (1 / 2 : ℝ)] at h
  · have h := mul_lt_mul_of_pos_left (by linarith [hdiff_ub, heps_half] :
      diff < (3 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) hIdt_pos
    rwa [← mul_assoc, mul_comm (I_tot / dt) (3 / 2 : ℝ)] at h

/-- Positivity of block variance sums `0 < B_{k, j}^m` for `k ≤ m ≤ M`, `j < 2 ^ k`. -/
lemma blockVarSum_pos {n nMin M m k j : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax) :
    0 < blockVarSum n M m k j v := by
  have hcard := prop_IMKJ hCmin hC hr hnMin hn hM hm hk hj hvl hvu
  exact Finset.sum_pos (fun i hi ↦ (by positivity : 0 < r ^ 2 * Cmin).trans_le
    (hvl i (dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ hi)))
    (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) hcard))

/-- Symmetric positivity of both child block variances `B_{k+1, 2j}^m` and `B_{k+1, 2j+1}^m`. -/
lemma blockVarSum_children_pos {n nMin M m k j : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm : m ≤ M) (hk : k < m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax) :
    0 < blockVarSum n M m (k + 1) (2 * j) v ∧
      0 < blockVarSum n M m (k + 1) (2 * j + 1) v :=
  ⟨blockVarSum_pos hCmin hC hr hnMin hn hM hm hk (by rw [pow_succ']; omega) hvl hvu,
    blockVarSum_pos hCmin hC hr hnMin hn hM hm hk (by rw [pow_succ']; omega) hvl hvu⟩

/-- Proposition `P B1`: adjacent child block variances differ by at most `3 * Cmax * r ^ 2`
for `k < m ≤ M` and `j < 2 ^ k`. -/
theorem prop_P_B1 {n nMin M m k j : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm : m ≤ M) (hk : k < m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax) :
    |blockVarSum n M m (k + 1) (2 * j) v - blockVarSum n M m (k + 1) (2 * j + 1) v| ≤
      3 * Cmax * r ^ 2 := by
  have hlb := (mul_pow_le_of_blockMaxLevel hCmin hC hnMin hn hM).2
  have hL := blockVarSum_child_bounds hCmin hC hr hnMin hlb hm hk
    (by rw [pow_succ']; omega : 2 * j < 2 ^ (k + 1)) hvl hvu
  have hR := blockVarSum_child_bounds hCmin hC hr hnMin hlb hm hk
    (by rw [pow_succ']; omega : 2 * j + 1 < 2 ^ (k + 1)) hvl hvu
  have h2_le_3 : 2 * Cmax * r ^ 2 ≤ 3 * Cmax * r ^ 2 := by
    have hnn : 0 ≤ Cmax * r ^ 2 := mul_nonneg (hCmin.trans_le hC).le (sq_nonneg r)
    linarith
  exact (abs_le.mpr ⟨by linarith [hL.1, hR.2.1], by linarith [hL.2.1, hR.1]⟩).trans h2_le_3

/-- Proposition `P B2`: sibling child block variances have ratio in `[1 / 3, 3]`
for `k < m ≤ M` and `j < 2 ^ k`. -/
theorem prop_P_B2 {n nMin M m k j : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm : m ≤ M) (hk : k < m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hvu : ∀ i ∈ blockIndices n M m, v (i * 2 ^ (M - m)) ≤ r ^ 2 * Cmax) :
    (1 / 3 : ℝ) ≤
        blockVarSum n M m (k + 1) (2 * j) v / blockVarSum n M m (k + 1) (2 * j + 1) v ∧
      blockVarSum n M m (k + 1) (2 * j) v / blockVarSum n M m (k + 1) (2 * j + 1) v ≤ 3 := by
  have hlb := (mul_pow_le_of_blockMaxLevel hCmin hC hnMin hn hM).2
  have hL := blockVarSum_child_bounds hCmin hC hr hnMin hlb hm hk
    (by rw [pow_succ']; omega : 2 * j < 2 ^ (k + 1)) hvl hvu
  have hR := blockVarSum_child_bounds hCmin hC hr hnMin hlb hm hk
    (by rw [pow_succ']; omega : 2 * j + 1 < 2 ^ (k + 1)) hvl hvu
  have hR_pos := (blockVarSum_children_pos hCmin hC hr hnMin hn hM hm hk hj hvl hvu).2
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hR_pos]; nlinarith [hL.2.2.1, hR.2.2.2]
  · rw [div_le_iff₀ hR_pos]; nlinarith [hL.2.2.2, hR.2.2.1]

end DyadicBlockIdx

/-! ### Concrete Non-Vacuity Witness Check -/

section WitnessCheck

private lemma blocking_witness_check :
    minBlockSize 1 2 = 5 ∧ blockMaxLevel 10 5 = 1 ∧
      2 ≤ (dyadicBlockIdx 10 1 1 1 0 (fun _ ↦ (3 / 2 : ℝ))).card ∧
      |blockVarSum 10 1 1 1 0 (fun _ ↦ (3 / 2 : ℝ)) -
        blockVarSum 10 1 1 1 1 (fun _ ↦ (3 / 2 : ℝ))| ≤ 3 * 2 * (1 : ℝ) ^ 2 ∧
      ((1 / 3 : ℝ) ≤
        blockVarSum 10 1 1 1 0 (fun _ ↦ (3 / 2 : ℝ)) /
          blockVarSum 10 1 1 1 1 (fun _ ↦ (3 / 2 : ℝ)) ∧
        blockVarSum 10 1 1 1 0 (fun _ ↦ (3 / 2 : ℝ)) /
          blockVarSum 10 1 1 1 1 (fun _ ↦ (3 / 2 : ℝ)) ≤ 3) ∧
      ((fun x : ℝ ↦ (1 : ℝ) * Real.sqrt x - 1 / 2) ∘
          blockTimeInv 10 1 1 (fun _ ↦ (3 / 2 : ℝ))) ∈
        holderHalfBall (1 * Real.sqrt (2 / 1)) := by
  have hnMin : minBlockSize 1 2 = 5 := by rw [minBlockSize_def]; norm_num
  have hM : blockMaxLevel 10 5 = 1 := by rw [blockMaxLevel_def]; decide
  have hvl : ∀ i ∈ blockIndices 10 1 1, (1 : ℝ) ^ 2 * 1 ≤ (fun _ : ℕ ↦ (3 / 2 : ℝ))
      (i * 2 ^ (1 - 1)) := fun _ _ ↦ by norm_num
  have hvu : ∀ i ∈ blockIndices 10 1 1, (fun _ : ℕ ↦ (3 / 2 : ℝ))
      (i * 2 ^ (1 - 1)) ≤ (1 : ℝ) ^ 2 * 2 := fun _ _ ↦ by norm_num
  refine ⟨hnMin, hM,
    prop_IMKJ (n := 10) (nMin := 5) (M := 1) (m := 1) (k := 1) (j := 0) (Cmin := 1) (Cmax := 2)
      (r := 1) (v := fun _ ↦ (3 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hM.symm (by norm_num) (by norm_num) (by norm_num) hvl hvu, ?_, ?_,
    holderHalfBall_comp_blockTimeInv (n := 10) (M := 1) (m := 1) (Cmin := 1) (Cmax := 2) (r := 1)
      (L := 1) (v := fun _ ↦ (3 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hvl hvu (by norm_num) (sqrtSubHalf_mem_holderHalfBall (by norm_num))⟩
  · simpa using prop_P_B1 (n := 10) (nMin := 5) (M := 1) (m := 1) (k := 0) (j := 0)
      (Cmin := 1) (Cmax := 2) (r := 1) (v := fun _ ↦ (3 / 2 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hM.symm (by norm_num) (by norm_num) (by norm_num)
      hvl hvu
  · simpa using prop_P_B2 (n := 10) (nMin := 5) (M := 1) (m := 1) (k := 0) (j := 0)
      (Cmin := 1) (Cmax := 2) (r := 1) (v := fun _ ↦ (3 / 2 : ℝ)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hM.symm (by norm_num) (by norm_num) (by norm_num)
      hvl hvu

end WitnessCheck

end Papers.arxiv_2412_15043
