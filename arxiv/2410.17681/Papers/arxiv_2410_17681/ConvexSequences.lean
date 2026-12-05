module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convex Sequences, Telescoping Series, and Power-Exponential Bounds

This module formalizes the convex-sequence lemmas and real power-exponential upper bounds used in
Ryan L. Acosta Babb, *A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series
of order zero* (`arXiv:2410.17681v1`).

Specifically, we establish:
1. Nonnegative convex real sequences `Papers.arxiv_2410_17681.IsConvexSeq`, their
   second-difference nonnegativity, and automatic antitonicity whenever they tend to `0` at
   infinity.
2. Construction of a convex, antitone majorant sequence `c : ℕ → ℝ` tending to `0` above any
   nonnegative null sequence `a : ℕ → ℝ`
   (`Papers.arxiv_2410_17681.exists_convex_antitone_tendsto_zero`).
3. Weighted second-difference telescoping series
   (`Papers.arxiv_2410_17681.hasSum_nat_add_one_mul_secondDiff`,
   `Papers.arxiv_2410_17681.tsum_nat_add_one_mul_secondDiff`), the shifted `l ≥ 1` series
   formula and `c 0` bound (`Papers.arxiv_2410_17681.tsum_succ_add_one_mul_secondDiff`,
   `Papers.arxiv_2410_17681.tsum_succ_add_one_mul_secondDiff_le`), and the exact Cesàro-weighted
   telescoping identity (`Papers.arxiv_2410_17681.tsum_ite_cesaro_secondDiff`).
4. Sharp global maximization of `y ^ α * Real.exp (-y * u)` on `(0, ∞)` at `y = α / u` for `α > 0`
   and `u > 0`, together with the uniform `0 ≤ α` power-exponential estimate
   (`Papers.arxiv_2410_17681.rpow_mul_exp_neg_le`,
   `Papers.arxiv_2410_17681.rpow_mul_exp_neg_eq_at`,
   `Papers.arxiv_2410_17681.rpow_mul_exp_neg_le_nonneg`).

## Main declarations

* `Papers.arxiv_2410_17681.IsConvexSeq`, `Papers.arxiv_2410_17681.isConvexSeq_def`,
  `Papers.arxiv_2410_17681.isConvexSeq_iff`, `Papers.arxiv_2410_17681.IsConvexSeq.nonneg`,
  `Papers.arxiv_2410_17681.IsConvexSeq.two_mul_le`,
  `Papers.arxiv_2410_17681.IsConvexSeq.secondDiff_nonneg`,
  `Papers.arxiv_2410_17681.IsConvexSeq.antitone_sub_succ`,
  `Papers.arxiv_2410_17681.IsConvexSeq.comp_add_right`,
  `Papers.arxiv_2410_17681.IsConvexSeq.antitone_of_tendsto_zero`:
  nonnegative convex sequences on `ℕ`, nonnegativity of second differences, antitonicity of backward
  steps, shift invariance, and antitonicity of convex null sequences.
* `Papers.arxiv_2410_17681.exists_convex_antitone_tendsto_zero`: existence of a convex, antitone
  null sequence majorizing any nonnegative null sequence on `ℕ`.
* `Papers.arxiv_2410_17681.sum_range_nat_add_one_mul_secondDiff`,
  `Papers.arxiv_2410_17681.hasSum_nat_add_one_mul_secondDiff`,
  `Papers.arxiv_2410_17681.summable_nat_add_one_mul_secondDiff`,
  `Papers.arxiv_2410_17681.tsum_nat_add_one_mul_secondDiff`: convergence and exact sum `c k` of
  the weighted second-difference series
  `∑' l, (l + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1))`.
* `Papers.arxiv_2410_17681.summable_succ_add_one_mul_secondDiff`,
  `Papers.arxiv_2410_17681.tsum_succ_add_one_mul_secondDiff`,
  `Papers.arxiv_2410_17681.tsum_succ_add_one_mul_secondDiff_le`,
  `Papers.arxiv_2410_17681.tsum_ite_cesaro_secondDiff`,
  `Papers.arxiv_2410_17681.summable_ite_cesaro_secondDiff`: shifted `l + 1` series evaluation
  `2 * c 1 - c 2 ≤ c 0` and exact Cesàro-weighted telescoping recovery of `c m` for `1 ≤ m`.
* `Papers.arxiv_2410_17681.rpow_mul_exp_neg_le`,
  `Papers.arxiv_2410_17681.rpow_mul_exp_neg_eq_at`,
  `Papers.arxiv_2410_17681.isGreatest_rpow_mul_exp_neg`,
  `Papers.arxiv_2410_17681.rpow_mul_exp_neg_le_nonneg`: maximization of `y ^ α * exp (-y * u)` on
  `(0, ∞)` and its extension to `0 ≤ α`.

## Source correspondence

* `wdthm.tex`:
  * Convex sequence definition (lines 6–8): `Papers.arxiv_2410_17681.IsConvexSeq`
  * `\label{lem:conv}` (lines 9–12, 50–53):
    `Papers.arxiv_2410_17681.exists_convex_antitone_tendsto_zero`,
    `Papers.arxiv_2410_17681.IsConvexSeq.antitone_of_tendsto_zero`
  * `\label{lem:telescope}` and `\label{eqn:fdefn}` (lines 13–17, 55–57, 100–106):
    `Papers.arxiv_2410_17681.sum_range_nat_add_one_mul_secondDiff`,
    `Papers.arxiv_2410_17681.hasSum_nat_add_one_mul_secondDiff`,
    `Papers.arxiv_2410_17681.summable_nat_add_one_mul_secondDiff`,
    `Papers.arxiv_2410_17681.tsum_nat_add_one_mul_secondDiff`,
    `Papers.arxiv_2410_17681.summable_succ_add_one_mul_secondDiff`,
    `Papers.arxiv_2410_17681.tsum_succ_add_one_mul_secondDiff`,
    `Papers.arxiv_2410_17681.tsum_succ_add_one_mul_secondDiff_le`,
    `Papers.arxiv_2410_17681.tsum_ite_cesaro_secondDiff`,
    `Papers.arxiv_2410_17681.summable_ite_cesaro_secondDiff`
* `KMbounds.tex`:
  * `\label{lem:malphaebounds}` (lines 5–19): `Papers.arxiv_2410_17681.rpow_mul_exp_neg_le`,
    `Papers.arxiv_2410_17681.rpow_mul_exp_neg_eq_at`,
    `Papers.arxiv_2410_17681.isGreatest_rpow_mul_exp_neg`,
    `Papers.arxiv_2410_17681.rpow_mul_exp_neg_le_nonneg`

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2410_17681

/-! ### 1. Nonnegative Convex Real Sequences -/

section ConvexSeq

/-- A sequence `c : ℕ → ℝ` is convex (in the sense of Grafakos, *Classical Fourier Analysis*,
§3.3) if it is pointwise nonnegative and satisfies `2 * c (m + 1) ≤ c m + c (m + 2)` for every
`m : ℕ`. -/
def IsConvexSeq (c : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 0 ≤ c m ∧ 2 * c (m + 1) ≤ c m + c (m + 2)

/-- Definitional equality for `Papers.arxiv_2410_17681.IsConvexSeq`. -/
theorem isConvexSeq_def (c : ℕ → ℝ) :
    IsConvexSeq c = ∀ m : ℕ, 0 ≤ c m ∧ 2 * c (m + 1) ≤ c m + c (m + 2) := by
  rfl

@[simp, grind =]
theorem isConvexSeq_iff {c : ℕ → ℝ} :
    IsConvexSeq c ↔ ∀ m : ℕ, 0 ≤ c m ∧ 2 * c (m + 1) ≤ c m + c (m + 2) := by
  rfl

/-- Every term of a `Papers.arxiv_2410_17681.IsConvexSeq` sequence is nonnegative. -/
theorem IsConvexSeq.nonneg {c : ℕ → ℝ} (hc : IsConvexSeq c) (m : ℕ) : 0 ≤ c m := by
  exact (hc m).1

/-- Midpoint-convexity inequality `2 * c (m + 1) ≤ c m + c (m + 2)` for a
`Papers.arxiv_2410_17681.IsConvexSeq` sequence. -/
theorem IsConvexSeq.two_mul_le {c : ℕ → ℝ} (hc : IsConvexSeq c) (m : ℕ) :
    2 * c (m + 1) ≤ c m + c (m + 2) := by
  exact (hc m).2

/-- The second difference `c m + c (m + 2) - 2 * c (m + 1)` of a
`Papers.arxiv_2410_17681.IsConvexSeq` sequence is nonnegative for every `m : ℕ`. -/
theorem IsConvexSeq.secondDiff_nonneg {c : ℕ → ℝ} (hc : IsConvexSeq c) (m : ℕ) :
    0 ≤ c m + c (m + 2) - 2 * c (m + 1) := by
  have h := hc.two_mul_le m
  linarith

/-- For any `Papers.arxiv_2410_17681.IsConvexSeq` sequence `c`, the consecutive downward
differences `m ↦ c m - c (m + 1)` form an antitone sequence. -/
theorem IsConvexSeq.antitone_sub_succ {c : ℕ → ℝ} (hc : IsConvexSeq c) :
    Antitone (fun m : ℕ ↦ c m - c (m + 1)) :=
  antitone_nat_of_succ_le fun m ↦ by
    have h := hc.two_mul_le m
    linarith

/-- Shifting a `Papers.arxiv_2410_17681.IsConvexSeq` sequence by `k : ℕ` preserves
`Papers.arxiv_2410_17681.IsConvexSeq`. -/
theorem IsConvexSeq.comp_add_right {c : ℕ → ℝ} (hc : IsConvexSeq c) (k : ℕ) :
    IsConvexSeq (fun m ↦ c (m + k)) := fun m ↦ by
  refine ⟨hc.nonneg (m + k), ?_⟩
  dsimp only
  have h := hc.two_mul_le (m + k)
  have e1 : m + 1 + k = m + k + 1 := by omega
  have e2 : m + 2 + k = m + k + 2 := by omega
  rw [e1, e2]
  exact h

/-- Any convex sequence `c : ℕ → ℝ` tending to `0` at infinity is antitone. Indeed, if
`c m < c (m + 1)` for some `m`, convexity forces the forward differences `c (m + k + 1) - c (m + k)`
to remain at least `c (m + 1) - c m > 0`, contradicting `c → 0`. -/
theorem IsConvexSeq.antitone_of_tendsto_zero {c : ℕ → ℝ} (hc : IsConvexSeq c)
    (hlim : Tendsto c atTop (𝓝 0)) : Antitone c := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  by_contra hlt
  push Not at hlt
  set δ : ℝ := c (m + 1) - c m
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hdiff : ∀ k : ℕ, δ ≤ c (m + k + 1) - c (m + k) := by
    intro k
    have h := hc.antitone_sub_succ (Nat.le_add_right m k)
    dsimp only at h
    linarith
  have hgrow : ∀ k : ℕ, c m + (k : ℝ) * δ ≤ c (m + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hdiff k
      have e1 : m + (k + 1) = m + k + 1 := by omega
      rw [e1, Nat.cast_add, Nat.cast_one]
      linarith
  have hshift : Tendsto (fun k : ℕ ↦ c (m + k)) atTop (𝓝 0) := by
    have hcomp := hlim.comp (tendsto_add_atTop_nat m)
    exact hcomp.congr fun k ↦ congrArg c (Nat.add_comm k m)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hshift δ hδ
  set M : ℕ := max N 2
  have hMN : N ≤ M := le_max_left _ _
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast le_max_right N 2
  have hN_lt : dist (c (m + M)) 0 < δ := hN M hMN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc.nonneg (m + M))] at hN_lt
  have hcm : 0 ≤ c m := hc.nonneg m
  have hg := hgrow M
  nlinarith

end ConvexSeq

/-! ### 2. Convex Majorant Construction -/

section Majorant

/-- Given a nonnegative sequence `a : ℕ → ℝ` tending to `0`, its suffix supremum sequence
`s m = sSup (a '' Set.Ici m)` is nonnegative, antitone, majorizes `a`, and tends to `0`. -/
private lemma exists_antitone_tendsto_zero_ge {a : ℕ → ℝ} (ha_nonneg : ∀ m : ℕ, 0 ≤ a m)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    ∃ s : ℕ → ℝ, (∀ m : ℕ, 0 ≤ s m) ∧ Antitone s ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ m : ℕ, a m ≤ s m := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ha_lim 1 zero_lt_one
  have hbdd_univ : BddAbove (Set.range a) := by
    refine ⟨max 1 ((Finset.range (N₀ + 1)).sup' nonempty_range_add_one a), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ N₀
    · exact (Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
        (le_max_right _ _)
    · have hk' : N₀ ≤ k := by omega
      have hdist := hN₀ k hk'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg k)] at hdist
      exact hdist.le.trans (le_max_left _ _)
  have hbdd : ∀ m : ℕ, BddAbove (a '' Set.Ici m) := fun m ↦
    hbdd_univ.mono (Set.image_subset_range a (Set.Ici m))
  let s : ℕ → ℝ := fun m ↦ sSup (a '' Set.Ici m)
  have ha_le_s : ∀ m : ℕ, a m ≤ s m := fun m ↦
    le_csSup (hbdd m) ⟨m, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hs_nonneg : ∀ m : ℕ, 0 ≤ s m := fun m ↦ (ha_nonneg m).trans (ha_le_s m)
  have hs_anti : Antitone s := by
    intro m n hmn
    exact csSup_le_csSup (hbdd m) ⟨a n, n, Set.mem_Ici.mpr le_rfl, rfl⟩
      (Set.image_mono (Set.Ici_subset_Ici.mpr hmn))
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nonneg n)]
    have hle : s n ≤ ε / 2 := by
      refine csSup_le ⟨a n, n, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨k, hk, rfl⟩
      have hkN : N ≤ k := hn.trans (Set.mem_Ici.mp hk)
      have hdist := hN k hkN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg k)] at hdist
      exact hdist.le
    linarith
  exact ⟨s, hs_nonneg, hs_anti, hs_lim, ha_le_s⟩

/-- Every nonnegative sequence `a : ℕ → ℝ` tending to `0` at infinity is majorized by a convex,
antitone sequence `c : ℕ → ℝ` that also tends to `0` at infinity. -/
theorem exists_convex_antitone_tendsto_zero {a : ℕ → ℝ} (ha_nonneg : ∀ m : ℕ, 0 ≤ a m)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    ∃ c : ℕ → ℝ, IsConvexSeq c ∧ Antitone c ∧ Tendsto c atTop (𝓝 0) ∧ ∀ m : ℕ, a m ≤ c m := by
  classical
  obtain ⟨s, hs_nonneg, hs_anti, hs_lim, ha_le_s⟩ :=
    exists_antitone_tendsto_zero_ge ha_nonneg ha_lim
  let B : ℝ := s 0 + 1
  have hB_pos : 0 < B := by have := hs_nonneg 0; positivity
  have hex : ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M, s m ≤ (1 / 2 : ℝ) ^ (k + 1) * B := by
    intro k
    have hε : 0 < (1 / 2 : ℝ) ^ (k + 1) * B := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hs_lim ((1 / 2 : ℝ) ^ (k + 1) * B) hε
    refine ⟨M, fun m hm ↦ ?_⟩
    have hd := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nonneg m)] at hd
    exact hd.le
  let rawM : ℕ → ℕ := fun k ↦ Classical.choose (hex k)
  have hrawM : ∀ k m, rawM k ≤ m → s m ≤ (1 / 2 : ℝ) ^ (k + 1) * B :=
    fun k ↦ Classical.choose_spec (hex k)
  let step : ℕ → ℕ := Nat.rec (max 1 (rawM 0))
    (fun k prev ↦ max prev (rawM (k + 1)))
  have hstep_pos : ∀ k, 1 ≤ step k := by
    intro k
    induction k with
    | zero => exact le_max_left 1 (rawM 0)
    | succ k ih => exact ih.trans (le_max_left _ _)
  have hstep_mono : Monotone step := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  have hstep_raw : ∀ k, rawM k ≤ step k := by
    intro k
    cases k with
    | zero => exact le_max_right 1 (rawM 0)
    | succ k => exact le_max_right (step k) (rawM (k + 1))
  let N : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range k, step i
  have hN_zero : N 0 = 0 := Finset.sum_range_zero step
  have hN_succ : ∀ k, N (k + 1) = N k + step k := fun k ↦ Finset.sum_range_succ step k
  have hN_ge_id : ∀ k, k ≤ N k := by
    intro k
    induction k with
    | zero => simp [hN_zero]
    | succ k ih =>
      rw [hN_succ]
      have := hstep_pos k
      omega
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun k ↦ by
    rw [hN_succ]
    exact Nat.le_add_right _ _
  have hex_bin : ∀ m : ℕ, ∃ k : ℕ, m < N (k + 1) := fun m ↦ ⟨m, by
    have := hN_ge_id (m + 1)
    omega⟩
  let bin : ℕ → ℕ := fun m ↦ Nat.find (hex_bin m)
  have hbin_lt : ∀ m, m < N (bin m + 1) := fun m ↦ Nat.find_spec (hex_bin m)
  have hbin_ge : ∀ m, N (bin m) ≤ m := by
    intro m
    by_cases hb : bin m = 0
    · simp [hb, hN_zero]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hb
      have hmin := Nat.find_min (hex_bin m) (show j < bin m by omega)
      rw [hj]
      exact not_lt.mp hmin
  have hbin_mono : Monotone bin := by
    intro m n hmn
    by_contra hlt
    push Not at hlt
    have h1 : m < N (bin n + 1) := lt_of_le_of_lt hmn (hbin_lt n)
    exact Nat.find_min (hex_bin m) hlt h1
  have hbin_eq : ∀ k m, N k ≤ m → m < N (k + 1) → bin m = k := by
    intro k m hle hlt
    apply le_antisymm
    · exact Nat.find_min' (hex_bin m) hlt
    · by_contra hlt'
      push Not at hlt'
      have h1 : N (bin m + 1) ≤ N k := hN_mono (Nat.succ_le_of_lt hlt')
      have h2 := hbin_lt m
      omega
  let d : ℕ → ℝ := fun i ↦ B * (1 / 2 : ℝ) ^ bin i / Nat.cast (step (bin i))
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
    dsimp only [d]
    positivity
  have hd_anti : Antitone d := by
    intro i j hij
    dsimp only [d]
    have hbij : bin i ≤ bin j := hbin_mono hij
    have hpow : (1 / 2 : ℝ) ^ bin j ≤ (1 / 2 : ℝ) ^ bin i :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hbij
    have hst : (Nat.cast (step (bin i)) : ℝ) ≤ Nat.cast (step (bin j)) :=
      Nat.cast_le.mpr (hstep_mono hbij)
    have hst_pos : (0 : ℝ) < Nat.cast (step (bin i)) := Nat.cast_pos.mpr (hstep_pos (bin i))
    gcongr
  let c : ℕ → ℝ := fun m ↦ 2 * B - ∑ i ∈ Finset.range m, d i
  have hc_succ : ∀ m, c (m + 1) = c m - d m := fun m ↦ by
    dsimp only [c]
    rw [Finset.sum_range_succ]
    ring
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun m ↦ by
    rw [hc_succ]
    linarith [hd_nonneg m]
  have hc_at_N : ∀ k, c (N k) = 2 * B * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [c, hN_zero]
    | succ k ih =>
      have hsum_split : ∑ i ∈ Finset.range (N (k + 1)), d i =
          ∑ i ∈ Finset.range (N k), d i + ∑ i ∈ Finset.Ico (N k) (N (k + 1)), d i := by
        rw [Finset.sum_range_add_sum_Ico _ (hN_mono (Nat.le_succ k))]
      have hsum_Ico : ∑ i ∈ Finset.Ico (N k) (N (k + 1)), d i = B * (1 / 2 : ℝ) ^ k := by
        have hconst : ∀ i ∈ Finset.Ico (N k) (N (k + 1)),
            d i = B * (1 / 2 : ℝ) ^ k / Nat.cast (step k) := by
          intro i hi
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
          dsimp only [d]
          rw [hbin_eq k i h1 h2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, hN_succ,
          Nat.add_sub_cancel_left, nsmul_eq_mul]
        have hst_ne : (Nat.cast (step k) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := hstep_pos k; omega)
        field_simp [hst_ne]
      dsimp only [c] at ih ⊢
      rw [hsum_split, hsum_Ico, pow_succ]
      linarith
  have hc_ge_s : ∀ m, s m ≤ c m := by
    intro m
    have hm_le : m ≤ N (bin m + 1) := (hbin_lt m).le
    have hc_le : c (N (bin m + 1)) ≤ c m := hc_anti hm_le
    rw [hc_at_N (bin m + 1)] at hc_le
    have hv_eq : 2 * B * (1 / 2 : ℝ) ^ (bin m + 1) = (1 / 2 : ℝ) ^ bin m * B := by
      rw [pow_succ]
      ring
    rw [hv_eq] at hc_le
    rcases hk : bin m with _ | j
    · rw [hk, pow_zero, one_mul] at hc_le
      have hs0 : s m ≤ s 0 := hs_anti (Nat.zero_le m)
      have hB_def : s 0 ≤ B := by dsimp [B]; linarith
      exact hs0.trans (hB_def.trans hc_le)
    · rw [hk] at hc_le
      have hNj_le_m : N (j + 1) ≤ m := hk ▸ hbin_ge m
      have hraw_le : rawM j ≤ m := by
        have h1 : rawM j ≤ step j := hstep_raw j
        have h2 : step j ≤ N (j + 1) := by
          rw [hN_succ j]
          exact Nat.le_add_left _ _
        exact (h1.trans h2).trans hNj_le_m
      exact (hrawM j m hraw_le).trans hc_le
  have hc_nonneg : ∀ m, 0 ≤ c m := fun m ↦ (hs_nonneg m).trans (hc_ge_s m)
  have hc_conv : IsConvexSeq c := by
    intro m
    refine ⟨hc_nonneg m, ?_⟩
    have h1 := hc_succ m
    have h2 := hc_succ (m + 1)
    have hd_le : d (m + 1) ≤ d m := hd_anti (Nat.le_succ m)
    linarith
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow_lim : Tendsto (fun k : ℕ ↦ 2 * B * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * B)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow_lim ε hε
    refine ⟨N K, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc_nonneg m)]
    have hc_le : c m ≤ c (N K) := hc_anti hm
    have hK_lt := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK_lt
    rw [hc_at_N K] at hc_le
    exact lt_of_le_of_lt hc_le hK_lt
  exact ⟨c, hc_conv, hc_anti, hc_lim, fun m ↦ (ha_le_s m).trans (hc_ge_s m)⟩

end Majorant

/-! ### 3. Telescoping Series of Second Differences -/

section Telescoping

/-- Finite partial-sum telescoping identity for weighted second differences:
`∑ l ∈ range M, (l + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1))`
equals `c k - c (M + k) - M * (c (M + k) - c (M + k + 1))`. -/
theorem sum_range_nat_add_one_mul_secondDiff (c : ℕ → ℝ) (k M : ℕ) :
    ∑ l ∈ Finset.range M,
      ((l : ℝ) + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1)) =
      c k - c (M + k) - (M : ℝ) * (c (M + k) - c (M + k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : M + 1 + k = M + k + 1 := by omega
    have e2 : M + k + 1 + 1 = M + k + 2 := by omega
    rw [e1, e2, Nat.cast_add, Nat.cast_one]
    ring

/-- For any convex, antitone sequence `c : ℕ → ℝ` tending to `0` at infinity,
`(M : ℝ) * (c M - c (M + 1))` tends to `0` as `M → ∞`. -/
private lemma tendsto_nat_mul_sub_succ_zero {c : ℕ → ℝ} (hc_conv : IsConvexSeq c)
    (hc_anti : Antitone c) (hc_lim : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * (c M - c (M + 1))) atTop (𝓝 0) := by
  have hnonneg : ∀ M : ℕ, 0 ≤ (M : ℝ) * (c M - c (M + 1)) := fun M ↦
    mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr (hc_anti (Nat.le_succ M)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hc_lim (ε / 4) (by positivity)
  set N := max N₀ 1
  refine ⟨2 * N, fun M hM ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg M)]
  set K := M / 2
  have hKN₀ : N₀ ≤ K := by
    have : N ≤ K := by omega
    exact (le_max_left N₀ 1).trans this
  have hKM : K ≤ M := Nat.div_le_self M 2
  have hstep_nonneg : 0 ≤ c M - c (M + 1) := sub_nonneg.mpr (hc_anti (Nat.le_succ M))
  have hsum_le : ((M - K : ℕ) : ℝ) * (c M - c (M + 1)) ≤ c K - c M := by
    have h1 : ∑ _j ∈ Finset.Ico K M, (c M - c (M + 1)) ≤
        ∑ j ∈ Finset.Ico K M, (c j - c (j + 1)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact hc_conv.antitone_sub_succ (Finset.mem_Ico.mp hj).2.le
    have htel : ∑ j ∈ Finset.Ico K M, (c j - c (j + 1)) = c K - c M := by
      have hneg := Finset.sum_Ico_sub (fun j ↦ c j) hKM
      have hcongr : ∑ j ∈ Finset.Ico K M, (c j - c (j + 1)) =
          -(∑ j ∈ Finset.Ico K M, (c (j + 1) - c j)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcongr, hneg]
      ring
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    linarith
  have hM_le_3 : (M : ℝ) ≤ 3 * ((M - K : ℕ) : ℝ) := by
    have hnat : M ≤ 3 * (M - K) := by omega
    exact_mod_cast hnat
  have hprod_le : (M : ℝ) * (c M - c (M + 1)) ≤ 3 * (c K - c M) := by
    have hmul := mul_le_mul_of_nonneg_right hM_le_3 hstep_nonneg
    linarith
  have hcK_lt : c K < ε / 4 := by
    have hd := hN₀ K hKN₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc_conv.nonneg K)] at hd
    exact hd
  have hcM_nonneg : 0 ≤ c M := hc_conv.nonneg M
  linarith

/-- Given a convex, antitone sequence `c : ℕ → ℝ` tending to `0` at infinity and `k : ℕ`, the
weighted second-difference series `∑ l, (l + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1))`
converges with sum `c k`. -/
theorem hasSum_nat_add_one_mul_secondDiff {c : ℕ → ℝ} (hc_conv : IsConvexSeq c)
    (hc_anti : Antitone c) (hc_lim : Tendsto c atTop (𝓝 0)) (k : ℕ) :
    HasSum (fun l : ℕ ↦ ((l : ℝ) + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1)))
      (c k) := by
  have hterm_nonneg : ∀ l : ℕ,
      0 ≤ ((l : ℝ) + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1)) := fun l ↦
    mul_nonneg (by positivity) (hc_conv.secondDiff_nonneg (l + k))
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nonneg]
  have hcongr : (fun M : ℕ ↦
      ∑ l ∈ Finset.range M, ((l : ℝ) + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1))) =
      fun M : ℕ ↦ c k - c (M + k) - (M : ℝ) * (c (M + k) - c (M + k + 1)) :=
    funext (sum_range_nat_add_one_mul_secondDiff c k)
  rw [hcongr]
  let c' : ℕ → ℝ := fun m ↦ c (m + k)
  have hc'_conv : IsConvexSeq c' := hc_conv.comp_add_right k
  have hc'_anti : Antitone c' := fun i j hij ↦ hc_anti (Nat.add_le_add_right hij k)
  have hc'_lim : Tendsto c' atTop (𝓝 0) := hc_lim.comp (tendsto_add_atTop_nat k)
  have hrem' : Tendsto (fun M : ℕ ↦ (M : ℝ) * (c' M - c' (M + 1))) atTop (𝓝 0) :=
    tendsto_nat_mul_sub_succ_zero hc'_conv hc'_anti hc'_lim
  have hrem : Tendsto (fun M : ℕ ↦ (M : ℝ) * (c (M + k) - c (M + k + 1))) atTop (𝓝 0) :=
    hrem'.congr fun M ↦ by
      dsimp only [c']
      rw [show M + 1 + k = M + k + 1 by omega]
  have hlim_sub : Tendsto (fun M : ℕ ↦ c k - c' M - (M : ℝ) * (c (M + k) - c (M + k + 1)))
      atTop (𝓝 (c k - 0 - 0)) :=
    (tendsto_const_nhds.sub hc'_lim).sub hrem
  simpa [c'] using hlim_sub

/-- Summability of `l ↦ (l + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1))` for any convex,
antitone sequence `c : ℕ → ℝ` tending to `0` at infinity. -/
theorem summable_nat_add_one_mul_secondDiff {c : ℕ → ℝ} (hc_conv : IsConvexSeq c)
    (hc_anti : Antitone c) (hc_lim : Tendsto c atTop (𝓝 0)) (k : ℕ) :
    Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1))) :=
  (hasSum_nat_add_one_mul_secondDiff hc_conv hc_anti hc_lim k).summable

/-- Evaluation `∑' l, (l + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1)) = c k` for any
convex, antitone sequence `c : ℕ → ℝ` tending to `0` at infinity. -/
theorem tsum_nat_add_one_mul_secondDiff {c : ℕ → ℝ} (hc_conv : IsConvexSeq c)
    (hc_anti : Antitone c) (hc_lim : Tendsto c atTop (𝓝 0)) (k : ℕ) :
    (∑' l : ℕ, ((l : ℝ) + 1) * (c (l + k) + c (l + k + 2) - 2 * c (l + k + 1))) = c k :=
  (hasSum_nat_add_one_mul_secondDiff hc_conv hc_anti hc_lim k).tsum_eq

/-- Summability of the shifted `l ≥ 1` weighted second-difference series
`l ↦ ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2))`. -/
theorem summable_succ_add_one_mul_secondDiff {c : ℕ → ℝ} (hc_conv : IsConvexSeq c)
    (hc_anti : Antitone c) (hc_lim : Tendsto c atTop (𝓝 0)) :
    Summable (fun l : ℕ ↦ ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2))) := by
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * (c n + c (n + 2) - 2 * c (n + 1))
  have hf : Summable f := by
    simpa [f] using summable_nat_add_one_mul_secondDiff hc_conv hc_anti hc_lim 0
  exact (summable_nat_add_iff 1).mpr hf

/-- Exact closed form `2 * c 1 - c 2` of the shifted `l ≥ 1` weighted second-difference series
`∑' l, ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2))`. -/
theorem tsum_succ_add_one_mul_secondDiff {c : ℕ → ℝ} (hc_conv : IsConvexSeq c)
    (hc_anti : Antitone c) (hc_lim : Tendsto c atTop (𝓝 0)) :
    (∑' l : ℕ, ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2))) =
      2 * c 1 - c 2 := by
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * (c n + c (n + 2) - 2 * c (n + 1))
  have hf_sum : HasSum f (c 0) := by
    simpa [f] using hasSum_nat_add_one_mul_secondDiff hc_conv hc_anti hc_lim 0
  have hsplit := hf_sum.summable.sum_add_tsum_nat_add 1
  rw [hf_sum.tsum_eq, Finset.sum_range_one] at hsplit
  have hf0 : f 0 = c 0 + c 2 - 2 * c 1 := by simp [f]
  have htail : (∑' i : ℕ, f (i + 1)) =
      ∑' l : ℕ, ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) :=
    tsum_congr fun l ↦ by simp [f]
  linarith

/-- Upper bound `∑' l, ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) ≤ c 0`
for the shifted `l ≥ 1` weighted second-difference series of a convex, antitone sequence tending
to `0` at infinity. -/
theorem tsum_succ_add_one_mul_secondDiff_le {c : ℕ → ℝ} (hc_conv : IsConvexSeq c)
    (hc_anti : Antitone c) (hc_lim : Tendsto c atTop (𝓝 0)) :
    (∑' l : ℕ, ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2))) ≤ c 0 := by
  rw [tsum_succ_add_one_mul_secondDiff hc_conv hc_anti hc_lim]
  have hconv := hc_conv.two_mul_le 0
  linarith

/-- Exact Cesàro-weighted telescoping identity for `1 ≤ m`: summing the modified Fejér weights
`((l + 1) + 1) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) * (1 - m / ((l + 1) + 1))` over all
`l : ℕ` with `m ≤ l + 1` recovers `c m`. -/
theorem tsum_ite_cesaro_secondDiff {c : ℕ → ℝ} (hc_conv : IsConvexSeq c)
    (hc_anti : Antitone c) (hc_lim : Tendsto c atTop (𝓝 0)) {m : ℕ} (hm : 1 ≤ m) :
    (∑' l : ℕ, if m ≤ l + 1 then
      ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
        (1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
      else 0) = c m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let g : ℕ → ℝ := fun l ↦
    if k + 1 ≤ l + 1 then
      ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
        (1 - ((k + 1 : ℕ) : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
    else 0
  have hg_shift : ∀ r : ℕ,
      g (r + k) = ((r : ℝ) + 1) * (c (r + (k + 1)) + c (r + (k + 1) + 2) -
        2 * c (r + (k + 1) + 1)) := by
    intro r
    have hle : k + 1 ≤ r + k + 1 := by omega
    dsimp only [g]
    rw [ite_eq_left hle]
    have e1 : r + k + 1 = r + (k + 1) := by omega
    have e2 : r + k + 3 = r + (k + 1) + 2 := by omega
    have e3 : r + k + 2 = r + (k + 1) + 1 := by omega
    rw [e1, e2, e3]
    have hden_pos : (0 : ℝ) < ((r + (k + 1) : ℕ) : ℝ) + 1 := by positivity
    have hden_ne : (((r + (k + 1) : ℕ) : ℝ) + 1) ≠ 0 := hden_pos.ne'
    have halg : (((r + (k + 1) : ℕ) : ℝ) + 1) *
        (1 - ((k + 1 : ℕ) : ℝ) / (((r + (k + 1) : ℕ) : ℝ) + 1)) = (r : ℝ) + 1 := by
      field_simp [hden_ne]
      push_cast
      ring
    calc
      (((r + (k + 1) : ℕ) : ℝ) + 1) *
          (c (r + (k + 1)) + c (r + (k + 1) + 2) - 2 * c (r + (k + 1) + 1)) *
          (1 - ((k + 1 : ℕ) : ℝ) / (((r + (k + 1) : ℕ) : ℝ) + 1))
        = (((r + (k + 1) : ℕ) : ℝ) + 1) *
            (1 - ((k + 1 : ℕ) : ℝ) / (((r + (k + 1) : ℕ) : ℝ) + 1)) *
            (c (r + (k + 1)) + c (r + (k + 1) + 2) - 2 * c (r + (k + 1) + 1)) := by ring
      _ = ((r : ℝ) + 1) *
            (c (r + (k + 1)) + c (r + (k + 1) + 2) - 2 * c (r + (k + 1) + 1)) := by rw [halg]
  have hsum_shift : HasSum (fun r : ℕ ↦ g (r + k)) (c (k + 1)) := by
    simpa only [hg_shift] using
      hasSum_nat_add_one_mul_secondDiff hc_conv hc_anti hc_lim (k + 1)
  have hprefix_zero : ∑ i ∈ Finset.range k, g i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hnot : ¬ (k + 1 ≤ i + 1) := by omega
    dsimp only [g]
    rw [ite_eq_right hnot]
  have hg_hasSum : HasSum g (c (k + 1)) := by
    have h := (hasSum_nat_add_iff k).mp hsum_shift
    rwa [hprefix_zero, add_zero] at h
  exact hg_hasSum.tsum_eq

/-- Summability of the Cesàro-weighted second-difference series for any `m : ℕ` when `c` is a
convex, antitone sequence tending to `0` at infinity. -/
theorem summable_ite_cesaro_secondDiff {c : ℕ → ℝ} (hc_conv : IsConvexSeq c)
    (hc_anti : Antitone c) (hc_lim : Tendsto c atTop (𝓝 0)) (m : ℕ) :
    Summable (fun l : ℕ ↦ if m ≤ l + 1 then
      ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
        (1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
      else 0) := by
  refine Summable.of_nonneg_of_le (fun l ↦ ?_) (fun l ↦ ?_)
    (summable_succ_add_one_mul_secondDiff hc_conv hc_anti hc_lim)
  · split_ifs with hml
    · have hsd : 0 ≤ c (l + 1) + c (l + 3) - 2 * c (l + 2) :=
        hc_conv.secondDiff_nonneg (l + 1)
      have hdiv_le : (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hm_le : (m : ℝ) ≤ (l + 1 : ℕ) := Nat.cast_le.mpr hml
        linarith
      exact mul_nonneg (mul_nonneg (by positivity) hsd) (sub_nonneg.mpr hdiv_le)
    · exact le_rfl
  · split_ifs with hml
    · have hsd : 0 ≤ c (l + 1) + c (l + 3) - 2 * c (l + 2) :=
        hc_conv.secondDiff_nonneg (l + 1)
      have hcoef_nonneg :
          0 ≤ ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) :=
        mul_nonneg (by positivity) hsd
      have hone_sub_le : 1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
        have hdiv_nonneg : 0 ≤ (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1) := by positivity
        linarith
      simpa using mul_le_mul_of_nonneg_left hone_sub_le hcoef_nonneg
    · exact mul_nonneg (by positivity) (hc_conv.secondDiff_nonneg (l + 1))

end Telescoping

/-! ### 4. Global Maximization of `y ^ α * exp (-y * u)` -/

section PowerExpBound

/-- For `α > 0`, `u > 0`, and `y > 0`, `y ^ α * exp (-y * u) ≤ (α / (exp 1 * u)) ^ α`. -/
theorem rpow_mul_exp_neg_le {α u y : ℝ} (hα : 0 < α) (hu : 0 < u) (hy : 0 < y) :
    y ^ α * Real.exp (-y * u) ≤ (α / (Real.exp 1 * u)) ^ α := by
  set t : ℝ := y * u / α
  have ht_pos : 0 < t := by positivity
  have ht_le_exp : t ≤ Real.exp (t - 1) := by
    have h := Real.add_one_le_exp (t - 1)
    linarith
  have hpow : t ^ α ≤ (Real.exp (t - 1)) ^ α :=
    Real.rpow_le_rpow ht_pos.le ht_le_exp hα.le
  rw [← Real.exp_mul] at hpow
  have ht_mul : (t - 1) * α = y * u - α := by
    dsimp only [t]
    field_simp [hα.ne']
  rw [ht_mul] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-y * u)).le
  rw [← Real.exp_add] at hmul
  have hexp_arg : y * u - α + -y * u = -α := by ring
  rw [hexp_arg] at hmul
  have hy_eq : y = t * (α / u) := by
    dsimp only [t]
    field_simp [hα.ne', hu.ne']
  have hy_rpow : y ^ α = t ^ α * (α / u) ^ α := by
    rw [hy_eq, Real.mul_rpow ht_pos.le (div_pos hα hu).le]
  have hrhs : (α / (Real.exp 1 * u)) ^ α = (α / u) ^ α * Real.exp (-α) := by
    have hdiv : α / (Real.exp 1 * u) = (α / u) * (Real.exp 1)⁻¹ := by
      field_simp [(Real.exp_pos 1).ne', hu.ne']
    rw [hdiv, Real.mul_rpow (div_pos hα hu).le (inv_nonneg.mpr (Real.exp_pos 1).le),
      Real.inv_rpow (Real.exp_pos 1).le, Real.exp_one_rpow, ← Real.exp_neg]
  rw [hy_rpow, hrhs]
  have hscale := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg (div_pos hα hu).le α)
  linarith

/-- Attainment of the global maximum of `y ↦ y ^ α * exp (-y * u)` on `(0, ∞)` at `y = α / u` for
`α > 0` and `u > 0`. -/
theorem rpow_mul_exp_neg_eq_at {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    (α / u) ^ α * Real.exp (-(α / u) * u) = (α / (Real.exp 1 * u)) ^ α := by
  have hexp_cancel : -(α / u) * u = -α := by
    field_simp [hu.ne']
  have hdiv : α / (Real.exp 1 * u) = (α / u) * (Real.exp 1)⁻¹ := by
    field_simp [(Real.exp_pos 1).ne', hu.ne']
  rw [hexp_cancel, hdiv, Real.mul_rpow (div_pos hα hu).le (inv_nonneg.mpr (Real.exp_pos 1).le),
    Real.inv_rpow (Real.exp_pos 1).le, Real.exp_one_rpow, ← Real.exp_neg]

/-- Exact maximum characterization `\max_{y > 0} y^α e^{-y u} = (α / (e u))^α` for `α > 0` and
`u > 0`. -/
theorem isGreatest_rpow_mul_exp_neg {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    IsGreatest ((fun y : ℝ ↦ y ^ α * Real.exp (-y * u)) '' Set.Ioi 0)
      ((α / (Real.exp 1 * u)) ^ α) := by
  refine ⟨⟨α / u, div_pos hα hu, rpow_mul_exp_neg_eq_at hα hu⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact rpow_mul_exp_neg_le hα hu hy

/-- Uniform power-exponential upper bound for `0 ≤ α`, `0 < u`, and `0 ≤ y`:
`y ^ α * exp (-y * u) ≤ (if α = 0 then 1 else (α / exp 1) ^ α) * u ^ (-α)`.
This covers both `α = 0` and `α > 0` uniformly, as well as `y = 0`. -/
theorem rpow_mul_exp_neg_le_nonneg {α u y : ℝ} (hα : 0 ≤ α) (hu : 0 < u) (hy : 0 ≤ y) :
    y ^ α * Real.exp (-y * u) ≤
      (if α = 0 then (1 : ℝ) else (α / Real.exp 1) ^ α) * u ^ (-α) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp only [↓reduceIte, Real.rpow_zero, one_mul, neg_zero]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · rw [ite_eq_right hα_pos.ne']
    rcases hy.eq_or_lt with rfl | hy_pos
    · rw [Real.zero_rpow hα_pos.ne', zero_mul]
      positivity
    · have hbound := rpow_mul_exp_neg_le hα_pos hu hy_pos
      have hrhs : (α / (Real.exp 1 * u)) ^ α = (α / Real.exp 1) ^ α * u ^ (-α) := by
        have hdiv : α / (Real.exp 1 * u) = (α / Real.exp 1) * u⁻¹ := by
          field_simp [(Real.exp_pos 1).ne', hu.ne']
        rw [hdiv, Real.mul_rpow (div_pos hα_pos (Real.exp_pos 1)).le (inv_nonneg.mpr hu.le),
          Real.inv_rpow hu.le, Real.rpow_neg hu.le]
      rwa [hrhs] at hbound

end PowerExpBound

end Papers.arxiv_2410_17681
