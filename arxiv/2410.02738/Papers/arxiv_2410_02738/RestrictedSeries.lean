module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews and Mohamed El Bachraoui,
   "Identities involving partitions with distinct even parts and $4$-regular partitions",
   arXiv:2410.02738 (v1), https://arxiv.org/abs/2410.02738v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Summation
public import PaperLib.Combinatorics.Overpartition.Basic

import PaperLib.Combinatorics.Partition.Boltzmann
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Analytic Generating Series for Restricted Partitions

Convergent complex generating series on the open unit disk $\lVert q \rVert < 1$ for partitions
with distinct even parts (`Nat.Partition.evenDistinctParts`, `Nat.Partition.pedCount`), $4$-regular
partitions (`Nat.Partition.restricted n (¬ 4 ∣ ·)`), and $4$-regular partitions into parts greater
than $1$ (`Nat.Partition.restricted n (fun i ↦ 1 < i ∧ ¬ 4 ∣ i)`), together with coefficient
uniqueness for convergent power series on $\lVert q \rVert < 1$ and the enumerative identity
$\mathrm{ped}(n) = \lvert\text{$4$-regular partitions of $n$}\rvert$.

## Main declarations

- **Power series coefficient uniqueness**:
  - `Nat.Partition.eq_of_hasSum_mul_pow`
- **Absolute summability of partition subset counts**:
  - `Nat.Partition.summable_card_subset_partition_mul_pow_real`
  - `Nat.Partition.summable_norm_card_subset_partition_mul_pow`
  - `Nat.Partition.summable_card_subset_partition_mul_pow`
- **Finite-part-bound generating series for `evenDistinctParts`**:
  - `Nat.Partition.hasSum_evenDistinctParts_le_two_mul`
  - `Nat.Partition.hasSum_evenDistinctParts_le_two_mul_add_one`
- **Infinite-product generating series for $\mathrm{ped}(n)$ and $4$-regular partitions**:
  - `Nat.Partition.hasSum_pedCount_mul_pow_odd`, `Nat.Partition.tsum_pedCount_mul_pow_odd`
  - `Nat.Partition.hasSum_pedCount_mul_pow`, `Nat.Partition.tsum_pedCount_mul_pow`
  - `Nat.Partition.hasSum_card_fourRegular_mul_pow`, `Nat.Partition.tsum_card_fourRegular_mul_pow`
  - `Nat.Partition.pedCount_eq_card_fourRegular`
  - `Nat.Partition.hasSum_card_fourRegularGtOne_mul_pow`,
    `Nat.Partition.tsum_card_fourRegularGtOne_mul_pow`

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 123–132`, generating function of $\mathrm{ped}(n)$ and equality with
    $4$-regular partitions): `Nat.Partition.hasSum_pedCount_mul_pow_odd`,
    `Nat.Partition.tsum_pedCount_mul_pow_odd`, `Nat.Partition.hasSum_pedCount_mul_pow`,
    `Nat.Partition.tsum_pedCount_mul_pow`, `Nat.Partition.hasSum_card_fourRegular_mul_pow`,
    `Nat.Partition.tsum_card_fourRegular_mul_pow`, `Nat.Partition.pedCount_eq_card_fourRegular`.
  - Section 2 (`lines 143–150, 189–195`, finite-part-bound building blocks for largest-odd-part
    partitions with distinct even parts): `Nat.Partition.hasSum_evenDistinctParts_le_two_mul`,
    `Nat.Partition.hasSum_evenDistinctParts_le_two_mul_add_one`.
  - Section 2 (`line 210`, infinite-product generating function of $4$-regular partitions into
    parts $> 1$): `Nat.Partition.hasSum_card_fourRegularGtOne_mul_pow`,
    `Nat.Partition.tsum_card_fourRegularGtOne_mul_pow`.
-/

public section

namespace Papers.arxiv_2410_02738

open _root_.Nat (Partition)
open _root_.Nat.Partition

namespace Nat.Partition

/-! ### Uniqueness of Convergent Power Series Coefficients on `‖q‖ < 1` -/

/-- Uniqueness of complex power series coefficients on the open unit disk: if two sequences
`c, d : ℕ → ℂ` have the same convergent power series sum `F q` for every complex `q` satisfying
`‖q‖ < 1`, then `c n = d n` for all `n : ℕ`. -/
theorem eq_of_hasSum_mul_pow {c d : ℕ → ℂ} {F : ℂ → ℂ}
    (hc : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ c n * q ^ n) (F q))
    (hd : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ d n * q ^ n) (F q)) :
    ∀ n : ℕ, c n = d n := by
  let e : ℕ → ℂ := fun n ↦ c n - d n
  have he : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ e n * q ^ n) 0 := fun hq ↦ by
    simpa only [e, sub_mul, sub_self] using (hc hq).sub (hd hq)
  have h12 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((he h12).summable.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 one_pos))
  let M : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    fun n ↦ ‖e n * (1 / 2 : ℂ) ^ n‖
  let B : ℝ := max M 1
  have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_right M 1)
  have he_bound : ∀ n : ℕ, ‖e n‖ ≤ B * 2 ^ n := fun n ↦ by
    have hle : ‖e n * (1 / 2 : ℂ) ^ n‖ ≤ B := by
      by_cases hn : n < K + 1
      · exact (Finset.le_sup' (f := fun j ↦ ‖e j * (1 / 2 : ℂ) ^ j‖)
          (Finset.mem_range.mpr hn)).trans (le_max_left M 1)
      · have hlt := hK n (by omega)
        rw [dist_zero_right] at hlt
        exact hlt.le.trans (le_max_right M 1)
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg (by positivity : (0 : ℝ) ≤ 2) n)
    simpa only [mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
      using hmul
  suffices hzero : ∀ N : ℕ, e N = 0 from fun n ↦ sub_eq_zero.mp (hzero n)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have htail_zero : ∀ {q : ℂ}, ‖q‖ < 1 → q ≠ 0 → ∑' m : ℕ, e (m + N) * q ^ m = 0 :=
      fun {q} hq hq0 ↦ by
        have hshift := (hasSum_nat_add_iff' N).mpr (he hq)
        have hsum_range : ∑ k ∈ Finset.range N, e k * q ^ k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
        rw [hsum_range, sub_zero] at hshift
        have hqN : q ^ N ≠ 0 := pow_ne_zero N hq0
        have hdiv : HasSum (fun m : ℕ ↦ e (m + N) * q ^ m) 0 := by
          simpa only [mul_zero] using (hshift.mul_left (q ^ N)⁻¹).congr_fun fun m ↦ by
            rw [pow_add]; field_simp [hqN]
        exact hdiv.tsum_eq
    let qSeq : ℕ → ℂ := fun j ↦ ((j + 4 : ℕ) : ℂ)⁻¹
    have hq_le : ∀ j : ℕ, ‖qSeq j‖ ≤ 1 / 4 := fun j ↦ by
      rw [norm_inv, Complex.norm_natCast]
      have h4 : (4 : ℝ) ≤ (j + 4 : ℕ) := by exact_mod_cast Nat.le_add_left 4 j
      exact (inv_anti₀ (by positivity) h4).trans_eq (by norm_num)
    have hreal : Filter.Tendsto (fun j : ℕ ↦ ((j + 4 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 4))
    have hq_tendsto : Filter.Tendsto qSeq Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (hreal.congr fun j ↦ by simp only [qSeq, sub_zero, norm_inv, Complex.norm_natCast])
    have hdom : Filter.Tendsto (fun j : ℕ ↦ ∑' m : ℕ, e (m + N) * qSeq j ^ m)
        Filter.atTop (nhds (∑' m : ℕ, if m = 0 then e N else 0)) :=
      tendsto_tsum_of_dominated_convergence
        (bound := fun m : ℕ ↦ B * 2 ^ N * (1 / 2 : ℝ) ^ m)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B * 2 ^ N))
        (fun m ↦ by
          cases m with
          | zero => simp
          | succ m =>
            simpa only [Nat.succ_eq_add_one, add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
              zero_pow (Nat.succ_ne_zero m), mul_zero] using
              (hq_tendsto.pow (m + 1)).const_mul (e (m + 1 + N)))
        (Filter.Eventually.of_forall fun j m ↦ by
          rw [norm_mul, norm_pow]
          have h1 := mul_le_mul (he_bound (m + N))
            (pow_le_pow_left₀ (norm_nonneg _) (hq_le j) m)
            (pow_nonneg (norm_nonneg _) m) (by positivity)
          exact h1.trans_eq (by
            rw [pow_add 2 m N, show B * (2 ^ m * 2 ^ N) * (1 / 4 : ℝ) ^ m =
              B * 2 ^ N * ((2 : ℝ) * (1 / 4)) ^ m by rw [mul_pow]; ring]
            norm_num))
    have hconst : Filter.Tendsto (fun j : ℕ ↦ ∑' m : ℕ, e (m + N) * qSeq j ^ m)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun j ↦
        (htail_zero ((hq_le j).trans_lt (by norm_num))
          (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))).symm
    have hlim := tendsto_nhds_unique hdom hconst
    rwa [(hasSum_ite_eq 0 (e N)).tsum_eq] at hlim

/-! ### Absolute Summability of Partition Subset Counts on `‖q‖ < 1` -/

/-- For any family of partition subsets `s n ⊆ Nat.Partition n` and real radius `0 ≤ r < 1`, the
weighted count series `∑' n, (s n).card * r ^ n` is summable over `ℝ`. -/
theorem summable_card_subset_partition_mul_pow_real (s : ∀ n : ℕ, Finset (Nat.Partition n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((s n).card : ℝ) * r ^ n := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  · let t : ℝ := -Real.log r
    have ht : 0 < t := neg_pos.mpr (Real.log_neg hr_pos hr1)
    have hpart : Summable fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ) * Real.exp (-t * n) := by
      by_contra hns
      have hz := tsum_card_partition_mul_exp ht
      rw [tsum_eq_zero_of_not_summable hns] at hz
      exact (boltzmannZ_pos ht).ne hz
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hpart
    have hexp : r ^ n = Real.exp (-t * n) := by
      rw [← Real.exp_log hr_pos, ← Real.exp_nat_mul]
      congr 1
      simp only [t]
      ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ (s n)))
      (Real.exp_nonneg _)

/-- For any family of partition subsets `s n ⊆ Nat.Partition n` and complex `q` with `‖q‖ < 1`, the
norm series `∑' n, ‖((s n).card : ℂ) * q ^ n‖` is summable. -/
theorem summable_norm_card_subset_partition_mul_pow (s : ∀ n : ℕ, Finset (Nat.Partition n))
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((s n).card : ℂ) * q ^ n‖ :=
  (summable_card_subset_partition_mul_pow_real s (norm_nonneg q) hq).congr fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_natCast]

/-- For any family of partition subsets `s n ⊆ Nat.Partition n` and complex `q` with `‖q‖ < 1`, the
complex generating series `∑' n, ((s n).card : ℂ) * q ^ n` is summable. -/
theorem summable_card_subset_partition_mul_pow (s : ∀ n : ℕ, Finset (Nat.Partition n))
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((s n).card : ℂ) * q ^ n :=
  (summable_norm_card_subset_partition_mul_pow s hq).of_norm

/-! ### Private Helpers for Part-Bounded Partition Generating Series -/

private lemma part_le_of_mem_parts {m : ℕ} (p : Nat.Partition m) {a : ℕ} (ha : a ∈ p.parts) :
    a ≤ m :=
  (Multiset.le_sum_of_mem ha).trans p.parts_sum.le

private lemma filter_le_eq_self_of_ge {m N : ℕ} (s : Finset (Nat.Partition m)) (hm : m ≤ N) :
    s.filter (fun p ↦ ∀ a ∈ p.parts, a ≤ N) = s :=
  Finset.filter_true_of_mem fun p _ _ ha ↦ (part_le_of_mem_parts p ha).trans hm

private lemma filter_le_succ_eq_of_lt {m N : ℕ} (s : Finset (Nat.Partition m)) (hm : m < N + 1) :
    s.filter (fun p ↦ ∀ a ∈ p.parts, a ≤ N + 1) = s.filter (fun p ↦ ∀ a ∈ p.parts, a ≤ N) := by
  rw [filter_le_eq_self_of_ge s (by omega), filter_le_eq_self_of_ge s (by omega)]

private lemma filter_le_succ_filter_notMem {m N : ℕ} (s : Finset (Nat.Partition m)) :
    (s.filter (fun p ↦ ∀ a ∈ p.parts, a ≤ N + 1)).filter (fun p ↦ N + 1 ∉ p.parts) =
      s.filter (fun p ↦ ∀ a ∈ p.parts, a ≤ N) := by
  ext p
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨⟨hs, hle⟩, hnot⟩ ↦ ⟨hs, fun a ha ↦ ?_⟩,
    fun ⟨hs, hle⟩ ↦ ⟨⟨hs, fun a ha ↦ Nat.le_succ_of_le (hle a ha)⟩, fun hmem ↦ ?_⟩⟩
  · have h1 := hle a ha
    have hne : a ≠ N + 1 := fun h ↦ hnot (h ▸ ha)
    omega
  · exact Nat.not_succ_le_self N (hle (N + 1) hmem)

private lemma hasSum_card_filter_le_zero (s : ∀ m : ℕ, Finset (Nat.Partition m))
    (h0 : ∀ p : Nat.Partition 0, p ∈ s 0) (q : ℂ) :
    HasSum (fun m : ℕ ↦ (((s m).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ 0)).card : ℂ) * q ^ m) 1 := by
  refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun m ↦ ?_
  cases m with
  | zero =>
    have huniv : s 0 = Finset.univ := Finset.eq_univ_iff_forall.mpr h0
    rw [filter_le_eq_self_of_ge (s 0) le_rfl, huniv, Finset.card_univ, Fintype.card_unique]
    simp
  | succ m =>
    have hempty : (s (m + 1)).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hle
      have hzero : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦
        Nat.not_lt.mpr (hle a ha) (p.parts_pos ha)
      have hsum := p.parts_sum
      rw [hzero, Multiset.sum_zero] at hsum
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
    simp

private def partitionAddPartEquiv {m d : ℕ} (hd1 : 1 ≤ d) :
    {p : (m + d).Partition // d ∈ p.parts} ≃ m.Partition where
  toFun p :=
    ⟨p.1.parts.erase d, by
      intro _ hi
      exact p.1.parts_pos (p.1.parts.erase_subset d hi), by
      have hs : d + (p.1.parts.erase d).sum = m + d := by
        simpa [p.1.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase p.2)
      omega⟩
  invFun r :=
    ⟨⟨d ::ₘ r.parts, by
        intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · omega
        · exact r.parts_pos ha,
      by simp [r.parts_sum, Nat.add_comm]⟩, Multiset.mem_cons_self d r.parts⟩
  left_inv p := Subtype.ext <| Nat.Partition.ext <| Multiset.cons_erase p.2
  right_inv r := Nat.Partition.ext <| Multiset.erase_cons_head d r.parts

private lemma partitionAddPartEquiv_apply_parts {m d : ℕ} (hd1 : 1 ≤ d)
    (p : {p : (m + d).Partition // d ∈ p.parts}) :
    (partitionAddPartEquiv hd1 p).parts = p.1.parts.erase d := rfl

private lemma partitionAddPartEquiv_symm_apply_parts {m d : ℕ} (hd1 : 1 ≤ d) (r : m.Partition) :
    ((partitionAddPartEquiv hd1).symm r).1.parts = d ::ₘ r.parts := rfl

private lemma card_eq_card_filter_notMem_add {m d : ℕ} (hd1 : 1 ≤ d)
    (s : Finset (Nat.Partition (m + d))) (t : Finset (Nat.Partition m))
    (hfwd : ∀ p ∈ s, (h : d ∈ p.parts) → partitionAddPartEquiv hd1 ⟨p, h⟩ ∈ t)
    (hbwd : ∀ r ∈ t, ((partitionAddPartEquiv hd1).symm r).1 ∈ s) :
    s.card = (s.filter (fun p ↦ d ∉ p.parts)).card + t.card := by
  rw [← Finset.card_filter_add_card_filter_not (fun p : Nat.Partition (m + d) ↦ d ∈ p.parts),
    add_comm]
  congr 1
  refine Finset.card_bij
    (fun p hp ↦ partitionAddPartEquiv hd1 ⟨p, (Finset.mem_filter.mp hp).2⟩)
    (fun p hp ↦ hfwd p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
    (fun p₁ _ p₂ _ heq ↦ congrArg Subtype.val ((partitionAddPartEquiv hd1).injective heq))
    (fun r hr ↦ ?_)
  let p := (partitionAddPartEquiv hd1).symm r
  exact ⟨p.1, Finset.mem_filter.mpr ⟨hbwd r hr, p.2⟩,
    (partitionAddPartEquiv hd1).apply_symm_apply r⟩

private lemma tsum_card_eq_add_pow_mul (a b c : ∀ m : ℕ, Finset (Nat.Partition m)) (d : ℕ)
    (hlt : ∀ m < d, (b m).card = (a m).card)
    (hadd : ∀ m : ℕ, (b (m + d)).card = (a (m + d)).card + (c m).card)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ((b m).card : ℂ) * q ^ m) =
      (∑' m : ℕ, ((a m).card : ℂ) * q ^ m) +
        q ^ d * (∑' m : ℕ, ((c m).card : ℂ) * q ^ m) := by
  have ha := summable_card_subset_partition_mul_pow a hq
  have hb := summable_card_subset_partition_mul_pow b hq
  have hc := summable_card_subset_partition_mul_pow c hq
  have ha_shift : Summable (fun m : ℕ ↦ ((a (m + d)).card : ℂ) * q ^ (m + d)) :=
    (summable_nat_add_iff d).mpr ha
  have hc_mul : Summable (fun m : ℕ ↦ q ^ d * (((c m).card : ℂ) * q ^ m)) :=
    hc.mul_left (q ^ d)
  rw [← hb.sum_add_tsum_nat_add d, ← ha.sum_add_tsum_nat_add d, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun m hm ↦ by rw [hlt m (Finset.mem_range.mp hm)]
  · have hcongr : (fun m : ℕ ↦ ((b (m + d)).card : ℂ) * q ^ (m + d)) =
        fun m : ℕ ↦ ((a (m + d)).card : ℂ) * q ^ (m + d) +
          q ^ d * (((c m).card : ℂ) * q ^ m) := by
      ext m
      rw [hadd m, Nat.cast_add, pow_add]
      ring
    rw [hcongr, ha_shift.tsum_add hc_mul, tsum_mul_left]

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {d : ℕ} (hd : d ≠ 0) :
    1 - q ^ d ≠ 0 := by
  intro h
  have hlt : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hd
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma tendsto_mul_atTop_nat {c : ℕ} (hc : 0 < c) :
    Filter.Tendsto (fun k : ℕ ↦ c * k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left c h)
    fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hc⟩

private lemma hasSum_card_of_tendsto_filter_le
    (s : ∀ m : ℕ, Finset (Nat.Partition m)) {u : ℕ → ℕ}
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) {q L : ℂ} (hq : ‖q‖ < 1) {F : ℕ → ℂ}
    (hF : ∀ k : ℕ, HasSum
      (fun m : ℕ ↦ (((s m).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ u k)).card : ℂ) * q ^ m) (F k))
    (hlim : Filter.Tendsto F Filter.atTop (nhds L)) :
    HasSum (fun m : ℕ ↦ ((s m).card : ℂ) * q ^ m) L := by
  have hs := summable_card_subset_partition_mul_pow s hq
  have hdom : Filter.Tendsto
      (fun k : ℕ ↦ ∑' m : ℕ,
        (((s m).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ u k)).card : ℂ) * q ^ m)
      Filter.atTop (nhds (∑' m : ℕ, ((s m).card : ℂ) * q ^ m)) :=
    tendsto_tsum_of_dominated_convergence
      (bound := fun m : ℕ ↦ ((s m).card : ℝ) * ‖q‖ ^ m)
      (summable_card_subset_partition_mul_pow_real s (norm_nonneg q) hq)
      (fun m ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [hu.eventually (Filter.eventually_ge_atTop m)] with k hmk
        rw [filter_le_eq_self_of_ge (s m) hmk])
      (Filter.Eventually.of_forall fun k m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (pow_nonneg (norm_nonneg q) m))
  have htsum_eq : (∑' m : ℕ, ((s m).card : ℂ) * q ^ m) = L :=
    tendsto_nhds_unique hdom (hlim.congr fun k ↦ ((hF k).tsum_eq).symm)
  exact htsum_eq ▸ hs.hasSum

/-! ### Finite-Part-Bound Generating Series for `evenDistinctParts` -/

private def evenDistinctLe (N m : ℕ) : Finset (Nat.Partition m) :=
  (evenDistinctParts m).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ N)

private lemma hasSum_evenDistinctLe_odd_of_even (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1)
    (ih : HasSum (fun m : ℕ ↦ ((evenDistinctLe (2 * k) m).card : ℂ) * q ^ m)
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / TauCeti.qPochhammer q (q ^ 2) k)) :
    HasSum (fun m : ℕ ↦ ((evenDistinctLe (2 * k + 1) m).card : ℂ) * q ^ m)
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / TauCeti.qPochhammer q (q ^ 2) (k + 1)) := by
  let d : ℕ := 2 * k + 1
  have hd1 : 1 ≤ d := Nat.succ_pos (2 * k)
  have hd_odd : ¬ Even d := by intro ⟨r, hr⟩; omega
  have hrec := tsum_card_eq_add_pow_mul (evenDistinctLe (2 * k)) (evenDistinctLe d)
    (evenDistinctLe d) d
    (fun m hm ↦ by simp only [evenDistinctLe, d, filter_le_succ_eq_of_lt _ hm])
    (fun m ↦ by
      have hcard := card_eq_card_filter_notMem_add hd1
        (evenDistinctLe d (m + d)) (evenDistinctLe d m)
        (fun p hp hmem ↦ by
          simp only [evenDistinctLe, Finset.mem_filter, mem_evenDistinctParts,
            isEvenDistinctPart_iff] at hp ⊢
          refine ⟨fun a ha ha_ev ↦ ?_, fun a ha ↦ hp.2 a ?_⟩
          · rw [partitionAddPartEquiv_apply_parts] at ha ⊢
            exact (Multiset.count_le_of_le a (Multiset.erase_le d p.parts)).trans
              (hp.1 a (Multiset.mem_of_mem_erase ha) ha_ev)
          · rw [partitionAddPartEquiv_apply_parts] at ha
            exact Multiset.mem_of_mem_erase ha)
        (fun r hr ↦ by
          simp only [evenDistinctLe, Finset.mem_filter, mem_evenDistinctParts,
            isEvenDistinctPart_iff] at hr ⊢
          refine ⟨fun a ha ha_ev ↦ ?_, fun a ha ↦ ?_⟩
          · rw [partitionAddPartEquiv_symm_apply_parts] at ha ⊢
            have hne : a ≠ d := fun h ↦ hd_odd (h ▸ ha_ev)
            rw [Multiset.count_cons_of_ne hne]
            rcases Multiset.mem_cons.mp ha with rfl | ha
            · exact absurd rfl hne
            · exact hr.1 a ha ha_ev
          · rw [partitionAddPartEquiv_symm_apply_parts, Multiset.mem_cons] at ha
            rcases ha with rfl | ha
            · exact le_rfl
            · exact hr.2 a ha)
      simpa only [evenDistinctLe, d, filter_le_succ_filter_notMem] using hcard)
    hq
  have hlin : (∑' m : ℕ, ((evenDistinctLe d m).card : ℂ) * q ^ m) * (1 - q ^ d) =
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / TauCeti.qPochhammer q (q ^ 2) k := by
    rw [← ih.tsum_eq]
    linear_combination hrec
  have hne : 1 - q ^ d ≠ 0 := one_sub_pow_ne_zero hq (Nat.succ_ne_zero (2 * k))
  have hpow : q ^ d = q * (q ^ 2) ^ k := by
    simp only [d]; rw [pow_add, pow_one, mul_comm, pow_mul]
  have hval : (∑' m : ℕ, ((evenDistinctLe d m).card : ℂ) * q ^ m) =
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / TauCeti.qPochhammer q (q ^ 2) (k + 1) := by
    rw [eq_div_of_mul_eq hne hlin, div_div, hpow, ← TauCeti.qPochhammer_succ]
  exact hval ▸ (summable_card_subset_partition_mul_pow (evenDistinctLe d) hq).hasSum

private lemma hasSum_evenDistinctLe_even_of_odd (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1)
    (ih : HasSum (fun m : ℕ ↦ ((evenDistinctLe (2 * k + 1) m).card : ℂ) * q ^ m)
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / TauCeti.qPochhammer q (q ^ 2) (k + 1))) :
    HasSum (fun m : ℕ ↦ ((evenDistinctLe (2 * (k + 1)) m).card : ℂ) * q ^ m)
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (k + 1) /
        TauCeti.qPochhammer q (q ^ 2) (k + 1)) := by
  let e : ℕ := 2 * k + 2
  have he_eq : 2 * (k + 1) = e := by omega
  have he1 : 1 ≤ e := by omega
  have he_ev : Even e := ⟨k + 1, by omega⟩
  have hrec := tsum_card_eq_add_pow_mul (evenDistinctLe (2 * k + 1)) (evenDistinctLe e)
    (evenDistinctLe (2 * k + 1)) e
    (fun m hm ↦ by simp only [evenDistinctLe, e, filter_le_succ_eq_of_lt _ hm])
    (fun m ↦ by
      have hcard := card_eq_card_filter_notMem_add he1
        (evenDistinctLe e (m + e)) (evenDistinctLe (2 * k + 1) m)
        (fun p hp hmem ↦ by
          simp only [evenDistinctLe, Finset.mem_filter, mem_evenDistinctParts,
            isEvenDistinctPart_iff] at hp ⊢
          refine ⟨fun a ha ha_ev ↦ ?_, fun a ha ↦ ?_⟩
          · rw [partitionAddPartEquiv_apply_parts] at ha ⊢
            exact (Multiset.count_le_of_le a (Multiset.erase_le e p.parts)).trans
              (hp.1 a (Multiset.mem_of_mem_erase ha) ha_ev)
          · rw [partitionAddPartEquiv_apply_parts] at ha
            have hle := hp.2 a (Multiset.mem_of_mem_erase ha)
            have hcnt : p.parts.count e ≤ 1 := hp.1 e hmem he_ev
            have hne : a ≠ e := fun h ↦ by
              have hpos : 0 < (p.parts.erase e).count e :=
                Multiset.count_pos.mpr (h ▸ ha)
              rw [Multiset.count_erase_self] at hpos
              omega
            omega)
        (fun r hr ↦ by
          simp only [evenDistinctLe, Finset.mem_filter, mem_evenDistinctParts,
            isEvenDistinctPart_iff] at hr ⊢
          have hnotMem : e ∉ r.parts := fun h ↦ by have := hr.2 e h; omega
          refine ⟨fun a ha ha_ev ↦ ?_, fun a ha ↦ ?_⟩
          · rw [partitionAddPartEquiv_symm_apply_parts] at ha ⊢
            by_cases hae : a = e
            · subst hae
              rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hnotMem]
            · rw [Multiset.count_cons_of_ne hae]
              rcases Multiset.mem_cons.mp ha with rfl | ha
              · exact absurd rfl hae
              · exact hr.1 a ha ha_ev
          · rw [partitionAddPartEquiv_symm_apply_parts, Multiset.mem_cons] at ha
            rcases ha with rfl | ha
            · exact le_rfl
            · exact Nat.le_succ_of_le (hr.2 a ha))
      simpa only [evenDistinctLe, e, filter_le_succ_filter_notMem] using hcard)
    hq
  have hval : (∑' m : ℕ, ((evenDistinctLe (2 * (k + 1)) m).card : ℂ) * q ^ m) =
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (k + 1) /
        TauCeti.qPochhammer q (q ^ 2) (k + 1) := by
    rw [he_eq, hrec, ih.tsum_eq, TauCeti.qPochhammer_succ (-q ^ 2) (q ^ 2) k]
    have hpow : (1 : ℂ) + q ^ e = 1 - -q ^ 2 * (q ^ 2) ^ k := by
      simp only [e]; rw [← pow_mul, pow_add]; ring
    linear_combination (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k /
      TauCeti.qPochhammer q (q ^ 2) (k + 1)) * hpow
  exact hval ▸ (summable_card_subset_partition_mul_pow (evenDistinctLe (2 * (k + 1))) hq).hasSum

/-- For every `k : ℕ` and complex `q` with `‖q‖ < 1`, the generating series of partitions in
`evenDistinctParts m` whose parts are all at most `2 * k` converges to
`(-q^2; q^2)_k / (q; q^2)_k`. -/
theorem hasSum_evenDistinctParts_le_two_mul (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun m : ℕ ↦
        (((evenDistinctParts m).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ 2 * k)).card : ℂ) * q ^ m)
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / TauCeti.qPochhammer q (q ^ 2) k) := by
  change HasSum (fun m : ℕ ↦ ((evenDistinctLe (2 * k) m).card : ℂ) * q ^ m) _
  induction k with
  | zero =>
    simpa only [Nat.mul_zero, TauCeti.qPochhammer_zero, div_one, evenDistinctLe] using
      hasSum_card_filter_le_zero evenDistinctParts
        (fun p ↦ mem_evenDistinctParts.mpr <| isEvenDistinctPart_iff.mpr fun _ ha ↦
          False.elim <| Nat.not_lt.mpr (part_le_of_mem_parts p ha) (p.parts_pos ha)) q
  | succ k ih =>
    exact hasSum_evenDistinctLe_even_of_odd k hq (hasSum_evenDistinctLe_odd_of_even k hq ih)

/-- For every `k : ℕ` and complex `q` with `‖q‖ < 1`, the generating series of partitions in
`evenDistinctParts m` whose parts are all at most `2 * k + 1` converges to
`(-q^2; q^2)_k / (q; q^2)_{k + 1}`. -/
theorem hasSum_evenDistinctParts_le_two_mul_add_one (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun m : ℕ ↦
        (((evenDistinctParts m).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ 2 * k + 1)).card : ℂ) * q ^ m)
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / TauCeti.qPochhammer q (q ^ 2) (k + 1)) :=
  hasSum_evenDistinctLe_odd_of_even k hq (hasSum_evenDistinctParts_le_two_mul k hq)

/-! ### Infinite-Product Generating Series for `ped`, `4`-Regular, and `4`-Regular `> 1` -/

/-- For `‖q‖ < 1`, the generating series `∑_{n ≥ 0} \mathrm{ped}(n) q^n` converges to
`(-q^2; q^2)_∞ / (q; q^2)_∞`. -/
theorem hasSum_pedCount_mul_pow_odd {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (pedCount n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_ne_zero
  have hsum := hasSum_card_of_tendsto_filter_le evenDistinctParts
    (tendsto_mul_atTop_nat two_pos) hq
    (fun k ↦ hasSum_evenDistinctParts_le_two_mul k hq)
    ((TauCeti.tendsto_qPochhammer hq2 (-q ^ 2)).div
      (TauCeti.tendsto_qPochhammer hq2 q)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq))
  exact hsum.congr_fun fun n ↦ by rw [pedCount_def]

/-- `tsum` form of the parity-factored generating series for `\mathrm{ped}(n)` on `‖q‖ < 1`. -/
theorem tsum_pedCount_mul_pow_odd {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) :=
  (hasSum_pedCount_mul_pow_odd hq).tsum_eq

/-- For `‖q‖ < 1`, the generating series `∑_{n ≥ 0} \mathrm{ped}(n) q^n` converges to
`(q^4; q^4)_∞ / (q; q)_∞`. -/
theorem hasSum_pedCount_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (pedCount n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_ne_zero
  have hnum : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  have hden : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) := by
    rw [QCalculus.qPochhammerInf_eq_mul_even_odd q hq, show q * q = q ^ 2 by ring, mul_comm]
  have hne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  rw [hnum, hden, mul_div_mul_left _ _ hne]
  exact hasSum_pedCount_mul_pow_odd hq

/-- `tsum` form of the generating series `∑' n, \mathrm{ped}(n) q^n = (q^4; q^4)_∞ / (q; q)_∞`
on `‖q‖ < 1`. -/
theorem tsum_pedCount_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q :=
  (hasSum_pedCount_mul_pow hq).tsum_eq

private def restrictedLe (P : ℕ → Prop) [DecidablePred P] (N m : ℕ) : Finset (Nat.Partition m) :=
  (restricted m P).filter (fun p ↦ ∀ a ∈ p.parts, a ≤ N)

private lemma mem_restricted_iff {m : ℕ} {P : ℕ → Prop} [DecidablePred P] {p : Nat.Partition m} :
    p ∈ restricted m P ↔ ∀ i ∈ p.parts, P i := by
  simp [restricted]

private lemma tsum_restrictedLe_zero (P : ℕ → Prop) [DecidablePred P] (q : ℂ) :
    (∑' m : ℕ, ((restrictedLe P 0 m).card : ℂ) * q ^ m) = 1 :=
  (hasSum_card_filter_le_zero (fun m ↦ restricted m P)
    (fun p ↦ mem_restricted_iff.mpr fun _ ha ↦
      False.elim <| Nat.not_lt.mpr (part_le_of_mem_parts p ha) (p.parts_pos ha)) q).tsum_eq

private lemma tsum_restrictedLe_succ_of_pos {P : ℕ → Prop} [DecidablePred P] {N : ℕ}
    (hP : P (N + 1)) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ((restrictedLe P (N + 1) m).card : ℂ) * q ^ m) =
      (∑' m : ℕ, ((restrictedLe P N m).card : ℂ) * q ^ m) / (1 - q ^ (N + 1)) := by
  let d : ℕ := N + 1
  have hd1 : 1 ≤ d := Nat.succ_pos N
  have hrec := tsum_card_eq_add_pow_mul (restrictedLe P N) (restrictedLe P d)
    (restrictedLe P d) d
    (fun m hm ↦ by simp only [restrictedLe, d, filter_le_succ_eq_of_lt _ hm])
    (fun m ↦ by
      have hcard := card_eq_card_filter_notMem_add hd1
        (restrictedLe P d (m + d)) (restrictedLe P d m)
        (fun p hp hmem ↦ by
          simp only [restrictedLe, Finset.mem_filter, mem_restricted_iff] at hp ⊢
          refine ⟨fun i hi ↦ hp.1 i ?_, fun a ha ↦ hp.2 a ?_⟩ <;>
            (rw [partitionAddPartEquiv_apply_parts] at *; exact Multiset.mem_of_mem_erase ‹_›))
        (fun r hr ↦ by
          simp only [restrictedLe, Finset.mem_filter, mem_restricted_iff] at hr ⊢
          refine ⟨fun i hi ↦ ?_, fun a ha ↦ ?_⟩
          · rw [partitionAddPartEquiv_symm_apply_parts, Multiset.mem_cons] at hi
            rcases hi with rfl | hi
            · exact hP
            · exact hr.1 i hi
          · rw [partitionAddPartEquiv_symm_apply_parts, Multiset.mem_cons] at ha
            rcases ha with rfl | ha
            · exact le_rfl
            · exact hr.2 a ha)
      simpa only [restrictedLe, d, filter_le_succ_filter_notMem] using hcard)
    hq
  have hne : 1 - q ^ d ≠ 0 := one_sub_pow_ne_zero hq (Nat.succ_ne_zero N)
  exact eq_div_of_mul_eq hne (by linear_combination hrec)

private lemma tsum_restrictedLe_succ_of_neg {P : ℕ → Prop} [DecidablePred P] {N : ℕ}
    (hP : ¬ P (N + 1)) (q : ℂ) :
    (∑' m : ℕ, ((restrictedLe P (N + 1) m).card : ℂ) * q ^ m) =
      ∑' m : ℕ, ((restrictedLe P N m).card : ℂ) * q ^ m := by
  refine tsum_congr fun m ↦ ?_
  have heq : restrictedLe P (N + 1) m = restrictedLe P N m := by
    ext p
    simp only [restrictedLe, Finset.mem_filter, mem_restricted_iff]
    refine ⟨fun ⟨hpP, hle⟩ ↦ ⟨hpP, fun a ha ↦ ?_⟩,
      fun ⟨hpP, hle⟩ ↦ ⟨hpP, fun a ha ↦ Nat.le_succ_of_le (hle a ha)⟩⟩
    have h1 := hle a ha
    have hne : a ≠ N + 1 := fun h ↦ hP (h ▸ hpP a ha)
    omega
  rw [heq]

private lemma hasSum_fourRegularLe_four_mul (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ ((restrictedLe (¬ 4 ∣ ·) (4 * k) m).card : ℂ) * q ^ m)
      (TauCeti.qPochhammer (q ^ 4) (q ^ 4) k / TauCeti.qPochhammer q q (4 * k)) := by
  have hval : (∑' m : ℕ, ((restrictedLe (¬ 4 ∣ ·) (4 * k) m).card : ℂ) * q ^ m) =
      TauCeti.qPochhammer (q ^ 4) (q ^ 4) k / TauCeti.qPochhammer q q (4 * k) := by
    induction k with
    | zero =>
      simp [tsum_restrictedLe_zero]
    | succ k ih =>
      have hp1 : ¬ 4 ∣ (4 * k + 1) := by omega
      have hp2 : ¬ 4 ∣ (4 * k + 2) := by omega
      have hp3 : ¬ 4 ∣ (4 * k + 3) := by omega
      have hp4 : ¬ ¬ 4 ∣ (4 * k + 4) := not_not.mpr ⟨k + 1, by omega⟩
      have s1 : (∑' m : ℕ, ((restrictedLe (¬ 4 ∣ ·) (4 * k + 1) m).card : ℂ) * q ^ m) =
          (TauCeti.qPochhammer (q ^ 4) (q ^ 4) k / TauCeti.qPochhammer q q (4 * k)) /
            (1 - q ^ (4 * k + 1)) := by
        rw [tsum_restrictedLe_succ_of_pos hp1 hq, ih]
      have s2 : (∑' m : ℕ, ((restrictedLe (¬ 4 ∣ ·) (4 * k + 2) m).card : ℂ) * q ^ m) =
          (TauCeti.qPochhammer (q ^ 4) (q ^ 4) k / TauCeti.qPochhammer q q (4 * k)) /
            (1 - q ^ (4 * k + 1)) / (1 - q ^ (4 * k + 2)) := by
        have hstep := tsum_restrictedLe_succ_of_pos (P := (¬ 4 ∣ ·)) (N := 4 * k + 1) hp2 hq
        simpa only [show 4 * k + 1 + 1 = 4 * k + 2 by omega, s1] using hstep
      have s3 : (∑' m : ℕ, ((restrictedLe (¬ 4 ∣ ·) (4 * k + 3) m).card : ℂ) * q ^ m) =
          (TauCeti.qPochhammer (q ^ 4) (q ^ 4) k / TauCeti.qPochhammer q q (4 * k)) /
            (1 - q ^ (4 * k + 1)) / (1 - q ^ (4 * k + 2)) / (1 - q ^ (4 * k + 3)) := by
        have hstep := tsum_restrictedLe_succ_of_pos (P := (¬ 4 ∣ ·)) (N := 4 * k + 2) hp3 hq
        simpa only [show 4 * k + 2 + 1 = 4 * k + 3 by omega, s2] using hstep
      have s4 : (∑' m : ℕ, ((restrictedLe (¬ 4 ∣ ·) (4 * (k + 1)) m).card : ℂ) * q ^ m) =
          (TauCeti.qPochhammer (q ^ 4) (q ^ 4) k / TauCeti.qPochhammer q q (4 * k)) /
            (1 - q ^ (4 * k + 1)) / (1 - q ^ (4 * k + 2)) / (1 - q ^ (4 * k + 3)) := by
        have hstep := tsum_restrictedLe_succ_of_neg (P := (¬ 4 ∣ ·)) (N := 4 * k + 3) hp4 q
        simpa only [show 4 * k + 3 + 1 = 4 * k + 4 by omega,
          show 4 * (k + 1) = 4 * k + 4 by omega, s3] using hstep
      have hne4 : 1 - q ^ (4 * k + 4) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
      have hnum : TauCeti.qPochhammer (q ^ 4) (q ^ 4) (k + 1) =
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) k * (1 - q ^ (4 * k + 4)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add, add_comm 4 (4 * k)]
      have hden : TauCeti.qPochhammer q q (4 * (k + 1)) =
          TauCeti.qPochhammer q q (4 * k) * (1 - q ^ (4 * k + 1)) *
            (1 - q ^ (4 * k + 2)) * (1 - q ^ (4 * k + 3)) * (1 - q ^ (4 * k + 4)) := by
        rw [show 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 by omega]
        simp only [TauCeti.qPochhammer_succ, pow_add]
        ring
      rw [s4, hnum, hden, div_div, div_div, div_div, mul_div_mul_right _ _ hne4]
      congr 1
      ring
  exact hval ▸
    (summable_card_subset_partition_mul_pow (restrictedLe (¬ 4 ∣ ·) (4 * k)) hq).hasSum

/-- For `‖q‖ < 1`, the generating series of $4$-regular partitions of `n` converges to
`(q^4; q^4)_∞ / (q; q)_∞`. -/
theorem hasSum_card_fourRegular_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((restricted n (¬ 4 ∣ ·)).card : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
  exact hasSum_card_of_tendsto_filter_le (fun n ↦ restricted n (¬ 4 ∣ ·))
    (tendsto_mul_atTop_nat (by omega : 0 < 4)) hq
    (fun k ↦ hasSum_fourRegularLe_four_mul k hq)
    ((TauCeti.tendsto_qPochhammer hq4 (q ^ 4)).div
      ((TauCeti.tendsto_qPochhammer hq q).comp (tendsto_mul_atTop_nat (by omega : 0 < 4)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))

/-- `tsum` form of the generating series for $4$-regular partitions on `‖q‖ < 1`. -/
theorem tsum_card_fourRegular_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((restricted n (¬ 4 ∣ ·)).card : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q :=
  (hasSum_card_fourRegular_mul_pow hq).tsum_eq

/-- For every `n : ℕ`, the number `\mathrm{ped}(n)` of partitions of `n` with distinct even parts
equals the number of $4$-regular partitions of `n`. -/
theorem pedCount_eq_card_fourRegular (n : ℕ) :
    pedCount n = (restricted n (¬ 4 ∣ ·)).card :=
  Nat.cast_injective (R := ℂ) <|
    eq_of_hasSum_mul_pow (fun hq ↦ hasSum_pedCount_mul_pow hq)
      (fun hq ↦ hasSum_card_fourRegular_mul_pow hq) n

private lemma tsum_fourRegularGtOneLe_succ_eq (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ((restrictedLe (fun i ↦ 1 < i ∧ ¬ 4 ∣ i) (N + 1) m).card : ℂ) * q ^ m) =
      (1 - q) * (∑' m : ℕ, ((restrictedLe (¬ 4 ∣ ·) (N + 1) m).card : ℂ) * q ^ m) := by
  induction N with
  | zero =>
    have hfalse : ¬ (1 < 0 + 1 ∧ ¬ 4 ∣ (0 + 1)) := by omega
    have htrue : ¬ 4 ∣ (0 + 1) := by omega
    have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
    rw [tsum_restrictedLe_succ_of_neg (P := fun i ↦ 1 < i ∧ ¬ 4 ∣ i) hfalse q,
      tsum_restrictedLe_succ_of_pos (P := (¬ 4 ∣ ·)) htrue hq,
      tsum_restrictedLe_zero, tsum_restrictedLe_zero, zero_add, pow_one, mul_div_cancel₀ _ h1q]
  | succ N ih =>
    have hgt : 1 < N + 1 + 1 := by omega
    by_cases hdvd : ¬ 4 ∣ (N + 1 + 1)
    · rw [tsum_restrictedLe_succ_of_pos (P := fun i ↦ 1 < i ∧ ¬ 4 ∣ i) ⟨hgt, hdvd⟩ hq,
        tsum_restrictedLe_succ_of_pos (P := (¬ 4 ∣ ·)) hdvd hq, ih, mul_div_assoc]
    · have hnot : ¬ (1 < N + 1 + 1 ∧ ¬ 4 ∣ (N + 1 + 1)) := fun h ↦ hdvd h.2
      rw [tsum_restrictedLe_succ_of_neg (P := fun i ↦ 1 < i ∧ ¬ 4 ∣ i) hnot q,
        tsum_restrictedLe_succ_of_neg (P := (¬ 4 ∣ ·)) hdvd q, ih]

/-- For `‖q‖ < 1`, the generating series of $4$-regular partitions of `n` into parts strictly
greater than `1` converges to `(q^4; q^4)_∞ / (q^2; q)_∞`. -/
theorem hasSum_card_fourRegularGtOne_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((restricted n (fun i ↦ 1 < i ∧ ¬ 4 ∣ i)).card : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) q) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
  have hu : Filter.Tendsto (fun k : ℕ ↦ 4 * (k + 1)) Filter.atTop Filter.atTop :=
    (tendsto_mul_atTop_nat (by omega : 0 < 4)).comp (Filter.tendsto_add_atTop_nat 1)
  have hF : ∀ k : ℕ, HasSum
      (fun m : ℕ ↦ ((restrictedLe (fun i ↦ 1 < i ∧ ¬ 4 ∣ i) (4 * (k + 1)) m).card : ℂ) * q ^ m)
      ((1 - q) *
        (TauCeti.qPochhammer (q ^ 4) (q ^ 4) (k + 1) / TauCeti.qPochhammer q q (4 * (k + 1)))) :=
    fun k ↦ by
      have hpos : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
      have htsum : (∑' m : ℕ,
          ((restrictedLe (fun i ↦ 1 < i ∧ ¬ 4 ∣ i) (4 * (k + 1)) m).card : ℂ) * q ^ m) =
          (1 - q) * (TauCeti.qPochhammer (q ^ 4) (q ^ 4) (k + 1) /
            TauCeti.qPochhammer q q (4 * (k + 1))) := by
        rw [hpos, tsum_fourRegularGtOneLe_succ_eq (4 * k + 3) hq, ← hpos,
          (hasSum_fourRegularLe_four_mul (k + 1) hq).tsum_eq]
      exact htsum ▸
        (summable_card_subset_partition_mul_pow
          (restrictedLe (fun i ↦ 1 < i ∧ ¬ 4 ∣ i) (4 * (k + 1))) hq).hasSum
  have hlim_ratio : Filter.Tendsto
      (fun k : ℕ ↦ (1 - q) *
        (TauCeti.qPochhammer (q ^ 4) (q ^ 4) (k + 1) / TauCeti.qPochhammer q q (4 * (k + 1))))
      Filter.atTop
      (nhds ((1 - q) *
        (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q))) :=
    (((TauCeti.tendsto_qPochhammer hq4 (q ^ 4)).comp (Filter.tendsto_add_atTop_nat 1)).div
      ((TauCeti.tendsto_qPochhammer hq q).comp hu)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)).const_mul (1 - q)
  have hshift : (1 - q) *
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq q, show q * q = q ^ 2 by ring,
      mul_div_assoc', mul_div_mul_left _ _ h1q]
  rw [hshift] at hlim_ratio
  exact hasSum_card_of_tendsto_filter_le
    (fun n ↦ restricted n (fun i ↦ 1 < i ∧ ¬ 4 ∣ i)) hu hq hF hlim_ratio

/-- `tsum` form of the generating series for $4$-regular partitions into parts strictly greater
than `1` on `‖q‖ < 1`. -/
theorem tsum_card_fourRegularGtOne_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((restricted n (fun i ↦ 1 < i ∧ ¬ 4 ∣ i)).card : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) q :=
  (hasSum_card_fourRegularGtOne_mul_pow hq).tsum_eq

end Nat.Partition

end Papers.arxiv_2410_02738
