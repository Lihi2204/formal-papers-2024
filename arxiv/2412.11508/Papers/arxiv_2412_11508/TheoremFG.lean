module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Legendre theorems for certain overpartitions and overpartition pairs", arXiv:2412.11508,
   https://arxiv.org/abs/2412.11508. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Papers.arxiv_2412_11508.GeneratingSeries

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt

/-!
# Classical Legendre Theorem, Fine's Identity, and Proof of Theorem 1 (`F'` and `G'`)

Formalization of the classical Legendre distinct-partition identities `(1.2)`–`(1.5)` from
Section 1, reusable real power-series coefficient uniqueness and overpartition summability lemmas,
and the complete proof of Theorem 1(a),(b) (`F'` and `G'`) via Euler's pentagonal decomposition
`(3.1)` and Fine's identity `(3.2)` in Section 3 of George E. Andrews and Mohamed El Bachraoui,
*"Legendre theorems for certain overpartitions and overpartition pairs"* (`arXiv:2412.11508v1`).

## Main declarations

- `Papers.arxiv_2412_11508.eq_of_tsum_real_pow_eq`,
  `Papers.arxiv_2412_11508.int_eq_of_tsum_real_pow_eq`,
  `Papers.arxiv_2412_11508.int_eq_of_tsum_real_sq_pow_eq`,
  `Papers.arxiv_2412_11508.summable_distinctOverpartitions_mul_pow`,
  `Papers.arxiv_2412_11508.summable_distinctOverpartitionPairs_mul_pow`: analytic power-series
  coefficient uniqueness on `(0, 1)` and absolute summability bounds for overpartitions and
  overpartition pairs.
- `Papers.arxiv_2412_11508.distinctPartitionsEven`,
  `Papers.arxiv_2412_11508.distinctPartitionsOdd`,
  `Papers.arxiv_2412_11508.powerSeries_distinctPartitions_diff_eq_tprod`,
  `Papers.arxiv_2412_11508.powerSeries_distinctPartitions_diff`,
  `Papers.arxiv_2412_11508.tsum_distinctPartitions_diff_eq_qPochhammerInf`,
  `Papers.arxiv_2412_11508.tsum_distinctPartitions_diff_eq_pentagonal`,
  `Papers.arxiv_2412_11508.distinctPartitions_diff_pentagonal`,
  `Papers.arxiv_2412_11508.distinctPartitions_diff_eq_zero`,
  `Papers.arxiv_2412_11508.distinctPartitionsEven_eq_odd`: classical Legendre distinct-partition
  generating series and pentagonal evaluations `(1.2)`–`(1.5)`.
- `Papers.arxiv_2412_11508.qPochhammerInf_self_eq_one_add_pentagonal`,
  `Papers.arxiv_2412_11508.tsum_fine_25_94`: Euler's one-sided pentagonal decomposition `(3.1)`
  and Fine's identity `(25.94)` (`(3.2)`).
- `Papers.arxiv_2412_11508.thm_F'_qPochhammer_tsum`, `Papers.arxiv_2412_11508.thm_F'_tsum`,
  `Papers.arxiv_2412_11508.thm_G'_qPochhammer_tsum`, `Papers.arxiv_2412_11508.thm_G'_tsum`,
  `Papers.arxiv_2412_11508.F'_eq`, `Papers.arxiv_2412_11508.G'_eq`,
  `Papers.arxiv_2412_11508.F'_pentagonal_pos`,
  `Papers.arxiv_2412_11508.F'_eq_zero_of_forall_ne`,
  `Papers.arxiv_2412_11508.G'_pentagonal_pos`,
  `Papers.arxiv_2412_11508.G'_second_pentagonal_odd`,
  `Papers.arxiv_2412_11508.G'_eq_zero_of_forall_ne`: Theorem 1(a),(b) analytic identities and
  exact integer coefficient evaluations for `F'` and `G'`.

## Source correspondence

Corresponds to Section 1 (`\label{sec introduction}`, Equations `(1.2)`–`(1.5)`), Theorem 1, and
Section 3 (`\label{sec proof FG'}`, Equations `(3.1)`–`(3.2)`) of `main.tex`
(`arXiv:2412.11508v1`).

## Formalization Notes

None (note only an inconsequential intermediate display slip in the proof of Theorem 1(b) on line
503 of `main.tex`, where `(-1)^n` is copied from part (a) and immediately replaced on line 506 by
the intended sign `1^n = 1` from `(a, t) = (-q^{-1}, q)`).
-/

public section

namespace Papers.arxiv_2412_11508

open TauCeti (qPochhammer qPochhammerInf)
open PowerSeries (X)
open scoped PowerSeries.WithPiTopology

/-! ### Reusable Analytic Power-Series Uniqueness and Overpartition Summability -/

/-- Uniqueness of real power-series coefficients on `(0, 1)`: if two real sequences `f` and `g`
define absolutely convergent power series on `[0, 1)` that agree for every `q ∈ (0, 1)`, then
`f n = g n` for all `n : ℕ`. -/
theorem eq_of_tsum_real_pow_eq {f g : ℕ → ℝ}
    (hf : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n : ℕ ↦ |f n| * r ^ n)
    (hg : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n : ℕ ↦ |g n| * r ^ n)
    (heq : ∀ q : ℝ, 0 < q → q < 1 →
      (∑' n : ℕ, f n * q ^ n) = ∑' n : ℕ, g n * q ^ n) :
    ∀ n : ℕ, f n = g n := by
  let h : ℕ → ℝ := fun n ↦ f n - g n
  have hh_abs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n : ℕ ↦ |h n| * r ^ n :=
      fun r hr0 hr1 ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hf r hr0 hr1).add (hg r hr0 hr1))
    have htri : |f n - g n| ≤ |f n| + |g n| := abs_sub _ _
    dsimp only [h]
    nlinarith [pow_nonneg hr0 n]
  have hh_zero : ∀ q : ℝ, 0 < q → q < 1 → (∑' n : ℕ, h n * q ^ n) = 0 := fun q hq0 hq1 ↦ by
    have hsf : Summable fun n : ℕ ↦ f n * q ^ n :=
      Summable.of_norm ((hf q hq0.le hq1).congr fun n ↦ by
        rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
    have hsg : Summable fun n : ℕ ↦ g n * q ^ n :=
      Summable.of_norm ((hg q hq0.le hq1).congr fun n ↦ by
        rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
    have hsub : (fun n : ℕ ↦ h n * q ^ n) = fun n : ℕ ↦ f n * q ^ n - g n * q ^ n :=
      funext fun n ↦ sub_mul (f n) (g n) (q ^ n)
    rw [hsub, hsf.tsum_sub hsg, heq q hq0 hq1, sub_self]
  suffices hvan : ∀ n : ℕ, h n = 0 from fun n ↦ sub_eq_zero.mp (hvan n)
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hs_half_shift :
        Summable fun m : ℕ ↦ |h (m + (N + 1))| * (1 / 2 : ℝ) ^ (m + (N + 1)) :=
      (summable_nat_add_iff (N + 1)).mpr (hh_abs (1 / 2) (by norm_num) (by norm_num))
    have hs_tail : Summable fun m : ℕ ↦ |h (m + (N + 1))| * (1 / 2 : ℝ) ^ m := by
      refine (hs_half_shift.mul_left ((2 : ℝ) ^ (N + 1))).congr fun m ↦ ?_
      rw [pow_add (1 / 2 : ℝ) m (N + 1)]
      have h2 : (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1) = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination |h (m + (N + 1))| * (1 / 2 : ℝ) ^ m * h2
    let C : ℝ := ∑' m : ℕ, |h (m + (N + 1))| * (1 / 2 : ℝ) ^ m
    have hC_nn : 0 ≤ C := tsum_nonneg fun m ↦ by positivity
    have hbound : ∀ q : ℝ, 0 < q → q ≤ 1 / 2 → |h N| ≤ q * C := fun q hq0 hqhalf ↦ by
      have hq1 : q < 1 := by linarith
      have hsq_abs : Summable fun n : ℕ ↦ |h n| * q ^ n := hh_abs q hq0.le hq1
      have hsq : Summable fun n : ℕ ↦ h n * q ^ n :=
        Summable.of_norm (hsq_abs.congr fun n ↦ by
          rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
      have hsplit := hsq.sum_add_tsum_nat_add (N + 1)
      rw [hh_zero q hq0 hq1, Finset.sum_range_succ,
        Finset.sum_eq_zero (fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]),
        zero_add] at hsplit
      have htail_q : (∑' m : ℕ, h (m + (N + 1)) * q ^ (m + (N + 1))) =
          q ^ N * (q * ∑' m : ℕ, h (m + (N + 1)) * q ^ m) := by
        have hrew : (fun m : ℕ ↦ h (m + (N + 1)) * q ^ (m + (N + 1))) =
            fun m ↦ (q ^ N * q) * (h (m + (N + 1)) * q ^ m) := funext fun m ↦ by
          rw [pow_add q m (N + 1), pow_succ q N]; ring
        rw [hrew, tsum_mul_left, mul_assoc]
      rw [htail_q] at hsplit
      have hlin : h N + q * ∑' m : ℕ, h (m + (N + 1)) * q ^ m = 0 :=
        mul_left_cancel₀ (pow_ne_zero N hq0.ne') (by linear_combination hsplit)
      have hhN_eq : h N = -(q * ∑' m : ℕ, h (m + (N + 1)) * q ^ m) :=
        eq_neg_of_add_eq_zero_left hlin
      have hsq_tail_norm : Summable fun m : ℕ ↦ ‖h (m + (N + 1)) * q ^ m‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hs_tail
        rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqhalf m) (abs_nonneg _)
      rw [hhN_eq, abs_neg, abs_mul, abs_of_pos hq0]
      refine mul_le_mul_of_nonneg_left ?_ hq0.le
      calc |∑' m : ℕ, h (m + (N + 1)) * q ^ m|
          = ‖∑' m : ℕ, h (m + (N + 1)) * q ^ m‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : ℕ, ‖h (m + (N + 1)) * q ^ m‖ := norm_tsum_le_tsum_norm hsq_tail_norm
        _ ≤ C := hsq_tail_norm.tsum_le_tsum (fun m ↦ by
            rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqhalf m) (abs_nonneg _))
          hs_tail
    by_contra hne
    have hpos : 0 < |h N| := abs_pos.mpr hne
    let q₀ : ℝ := min (1 / 4) (|h N| / (2 * (C + 1)))
    have hq₀_pos : 0 < q₀ := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hq₀_half : q₀ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
    have hq₀_le : q₀ ≤ |h N| / (2 * (C + 1)) := min_le_right _ _
    have hle := hbound q₀ hq₀_pos hq₀_half
    have hlt : q₀ * C < |h N| := by
      calc q₀ * C ≤ (|h N| / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right hq₀_le hC_nn
        _ < (|h N| / (2 * (C + 1))) * (C + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hpos (by linarith))
        _ = |h N| / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
        _ < |h N| := by linarith
    linarith

/-- Integer specialization of `eq_of_tsum_real_pow_eq` on `(0, 1)`. -/
theorem int_eq_of_tsum_real_pow_eq {f g : ℕ → ℤ}
    (hf : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n : ℕ ↦ |(f n : ℝ)| * r ^ n)
    (hg : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n : ℕ ↦ |(g n : ℝ)| * r ^ n)
    (heq : ∀ q : ℝ, 0 < q → q < 1 →
      (∑' n : ℕ, (f n : ℝ) * q ^ n) = ∑' n : ℕ, (g n : ℝ) * q ^ n) :
    ∀ n : ℕ, f n = g n := fun n ↦
  Int.cast_injective (α := ℝ) (eq_of_tsum_real_pow_eq hf hg heq n)

/-- Squared-argument specialization of `int_eq_of_tsum_real_pow_eq`: if the generating series of
`f` and `g : ℕ → ℤ` agree at `q = r ^ 2` for every `r ∈ (0, 1)`, then `f = g`. -/
theorem int_eq_of_tsum_real_sq_pow_eq {f g : ℕ → ℤ}
    (hf : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n : ℕ ↦ |(f n : ℝ)| * r ^ n)
    (hg : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n : ℕ ↦ |(g n : ℝ)| * r ^ n)
    (heq : ∀ r : ℝ, 0 < r → r < 1 →
      (∑' n : ℕ, (f n : ℝ) * (r ^ 2) ^ n) = ∑' n : ℕ, (g n : ℝ) * (r ^ 2) ^ n) :
    ∀ n : ℕ, f n = g n := by
  refine int_eq_of_tsum_real_pow_eq hf hg fun q hq0 hq1 ↦ ?_
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hlt : Real.sqrt q < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq0.le hq1
  simpa only [hsq] using heq (Real.sqrt q) hpos hlt

private def subsetSumCount (d : ℕ) : ℕ :=
  ((Finset.Icc 1 d).powerset.filter (fun S ↦ S.sum id = d)).card

private theorem prod_pow_const_eq_pow_sum_local {ι M : Type*} [CommMonoid M]
    (s : Finset ι) (c : M) (e : ι → ℕ) :
    (∏ i ∈ s, c ^ e i) = c ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]

private theorem summable_subsetSumCount {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun d : ℕ ↦ (subsetSumCount d : ℝ) * r ^ d := by
  refine summable_of_sum_range_le (c := Real.exp (∑' x : ℕ, r ^ x))
    (fun _ ↦ by positivity) fun N ↦ ?_
  have h1 : (∑ d ∈ Finset.range N, (subsetSumCount d : ℝ) * r ^ d) =
      ∑ d ∈ Finset.range N,
        ∑ S ∈ (Finset.Icc 1 d).powerset.filter (fun S ↦ S.sum id = d), r ^ S.sum id := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [subsetSumCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [Nat.cast_one, one_mul, (Finset.mem_filter.mp hS).2]
  have hbu := Finset.sum_biUnion (s := Finset.range N)
    (t := fun d ↦ (Finset.Icc 1 d).powerset.filter (fun S ↦ S.sum id = d))
    (f := fun S ↦ r ^ S.sum id)
    (by
      intro d₁ _ d₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro S hS₁ hS₂
      exact hne ((Finset.mem_filter.mp hS₁).2.symm.trans (Finset.mem_filter.mp hS₂).2))
  have h2 : (∑ d ∈ Finset.range N,
        ∑ S ∈ (Finset.Icc 1 d).powerset.filter (fun S ↦ S.sum id = d), r ^ S.sum id) ≤
      ∑ S ∈ (Finset.Icc 1 N).powerset, r ^ S.sum id := by
    rw [← hbu]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) (fun _ _ _ ↦ pow_nonneg hr0 _)
    obtain ⟨d, hd, hSd⟩ := Finset.mem_biUnion.mp hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hSd
    exact Finset.mem_powerset.mpr
      (hSd.1.trans (Finset.Icc_subset_Icc_right (Finset.mem_range.mp hd).le))
  have h3 : (∑ S ∈ (Finset.Icc 1 N).powerset, r ^ S.sum id) =
      ∏ x ∈ Finset.Icc 1 N, (1 + r ^ x) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun S _ ↦ (prod_pow_const_eq_pow_sum_local S r id).symm
  have h4 : (∏ x ∈ Finset.Icc 1 N, (1 + r ^ x)) ≤ Real.exp (∑' x : ℕ, r ^ x) := by
    have hle : (∏ x ∈ Finset.Icc 1 N, (1 + r ^ x)) ≤
        ∏ x ∈ Finset.Icc 1 N, Real.exp (r ^ x) := by
      induction (Finset.Icc 1 N) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul ((add_comm 1 (r ^ a)).le.trans (Real.add_one_le_exp (r ^ a))) ih
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le
    rw [← Real.exp_sum] at hle
    have hsub_r : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun x hx ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hx).2; omega)
    exact hle.trans (Real.exp_le_exp.mpr
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ ↦ pow_nonneg hr0 _)).trans
        ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range (N + 1))
          (fun _ _ ↦ pow_nonneg hr0 _))))
  exact h1.le.trans (h2.trans (h3.le.trans h4))

/-- Summability of the generating series of `(distinctOverpartitions n).card` on `[0, 1)`. -/
theorem summable_distinctOverpartitions_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((distinctOverpartitions n).card : ℝ) * r ^ n := by
  have hs1 := summable_subsetSumCount hr0 hr1
  let F : ℕ → ℕ → ℝ := fun n k ↦
    ((subsetSumCount k : ℝ) * r ^ k) * ((subsetSumCount (n - k) : ℝ) * r ^ (n - k))
  have hF : Summable fun p : ℕ × ℕ ↦ F (p.1 + p.2) p.1 := by
    refine (hs1.mul_of_nonneg hs1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun p ↦ ?_
    dsimp only [F]; rw [Nat.add_sub_cancel_left]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (QCalculus.summable_range_triangular hF)
  have hcard : (distinctOverpartitions n).card ≤
      ∑ k ∈ Finset.range (n + 1), subsetSumCount k * subsetSumCount (n - k) := by
    let U : Finset (Finset ℕ × Finset ℕ) :=
      (Finset.range (n + 1)).biUnion fun k ↦
        ((Finset.Icc 1 k).powerset.filter (fun S ↦ S.sum id = k)) ×ˢ
          ((Finset.Icc 1 (n - k)).powerset.filter (fun S ↦ S.sum id = n - k))
    have hinj : Function.Injective (fun x : {x // x ∈ distinctOverpartitions n} ↦
        (distinctOverpartitionsEquiv n x).1) :=
      Subtype.val_injective.comp (distinctOverpartitionsEquiv n).injective
    have hmap_sub : Finset.univ.image (fun x : {x // x ∈ distinctOverpartitions n} ↦
        (distinctOverpartitionsEquiv n x).1) ⊆ U := by
      intro p hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hO, hN, hsum⟩ := (distinctOverpartitionsEquiv n x).2
      let k := (distinctOverpartitionsEquiv n x).1.1.sum id
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ Finset.mem_Icc.mpr
          ⟨hO a ha, Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) ha⟩, rfl⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ Finset.mem_Icc.mpr
          ⟨hN a ha, by
            have hle : a ≤ (distinctOverpartitionsEquiv n x).1.2.sum id :=
              Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) ha
            omega⟩, by omega⟩⟩⟩
    calc (distinctOverpartitions n).card
        = Fintype.card {x // x ∈ distinctOverpartitions n} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image (fun x : {x // x ∈ distinctOverpartitions n} ↦
            (distinctOverpartitionsEquiv n x).1)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ U.card := Finset.card_le_card hmap_sub
      _ ≤ ∑ k ∈ Finset.range (n + 1), subsetSumCount k * subsetSumCount (n - k) :=
          (Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun k _ ↦ Finset.card_product _ _)
  calc ((distinctOverpartitions n).card : ℝ) * r ^ n
      ≤ ((∑ k ∈ Finset.range (n + 1), subsetSumCount k * subsetSumCount (n - k) : ℕ) : ℝ) *
          r ^ n :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hr0 n)
    _ = ∑ k ∈ Finset.range (n + 1), F n k := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        dsimp only [F]
        rw [Nat.cast_mul, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hkn]

/-- Summability of the generating series of `(distinctOverpartitionPairs n).card` on `[0, 1)`. -/
theorem summable_distinctOverpartitionPairs_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((distinctOverpartitionPairs n).card : ℝ) * r ^ n := by
  have hs := summable_distinctOverpartitions_mul_pow hr0 hr1
  let F : ℕ → ℕ → ℝ := fun n k ↦
    (((distinctOverpartitions k).card : ℝ) * r ^ k) *
      (((distinctOverpartitions (n - k)).card : ℝ) * r ^ (n - k))
  have hF : Summable fun p : ℕ × ℕ ↦ F (p.1 + p.2) p.1 := by
    refine (hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun p ↦ ?_
    dsimp only [F]; rw [Nat.add_sub_cancel_left]
  refine (QCalculus.summable_range_triangular hF).congr fun n ↦ ?_
  rw [distinctOverpartitionPairs_def, Finset.card_sigma, Fin.sum_univ_eq_sum_range
    (fun k ↦ (distinctOverpartitions k ×ˢ distinctOverpartitions (n - k)).card) (n + 1),
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  dsimp only [F]
  rw [Finset.card_product, Nat.cast_mul, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hkn]

private theorem summable_abs_F'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(F' n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_distinctOverpartitions_mul_pow hr0 hr1)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  have hsub₀ : (FSet n).filter (fun x ↦ Even x.1.parts.card) ⊆ distinctOverpartitions n :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsub₁ : (FSet n).filter (fun x ↦ Odd x.1.parts.card) ⊆ distinctOverpartitions n :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have h0 : (F₀ n : ℝ) ≤ (distinctOverpartitions n).card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub₀)
  have h1 : (F₁ n : ℝ) ≤ (distinctOverpartitions n).card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub₁)
  have h0_nn : (0 : ℝ) ≤ F₀ n := Nat.cast_nonneg _
  have h1_nn : (0 : ℝ) ≤ F₁ n := Nat.cast_nonneg _
  rw [F'_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem summable_abs_G'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(G' n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_distinctOverpartitions_mul_pow hr0 hr1)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  have hsub₀ : (FSet n).filter (fun x ↦ Even x.2.card) ⊆ distinctOverpartitions n :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsub₁ : (FSet n).filter (fun x ↦ Odd x.2.card) ⊆ distinctOverpartitions n :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have h0 : (G₀ n : ℝ) ≤ (distinctOverpartitions n).card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub₀)
  have h1 : (G₁ n : ℝ) ≤ (distinctOverpartitions n).card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub₁)
  have h0_nn : (0 : ℝ) ≤ G₀ n := Nat.cast_nonneg _
  have h1_nn : (0 : ℝ) ≤ G₁ n := Nat.cast_nonneg _
  rw [G'_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 1: Classical Legendre Theorem for Distinct Partitions (Equations (1.2)–(1.5)) -/

/-- `distinctPartitionsEven n` (`p_e(\mathcal{D}, n)`) is the number of partitions of `n` into an
even number of distinct parts. -/
def distinctPartitionsEven (n : ℕ) : ℕ :=
  ((Nat.Partition.distincts n).filter fun p ↦ Even p.parts.card).card

/-- Definitional unfolding of `distinctPartitionsEven`. -/
theorem distinctPartitionsEven_def (n : ℕ) :
    distinctPartitionsEven n =
      ((Nat.Partition.distincts n).filter fun p ↦ Even p.parts.card).card := by
  unfold distinctPartitionsEven; rfl

/-- `distinctPartitionsOdd n` (`p_o(\mathcal{D}, n)`) is the number of partitions of `n` into an
odd number of distinct parts. -/
def distinctPartitionsOdd (n : ℕ) : ℕ :=
  ((Nat.Partition.distincts n).filter fun p ↦ Odd p.parts.card).card

/-- Definitional unfolding of `distinctPartitionsOdd`. -/
theorem distinctPartitionsOdd_def (n : ℕ) :
    distinctPartitionsOdd n =
      ((Nat.Partition.distincts n).filter fun p ↦ Odd p.parts.card).card := by
  unfold distinctPartitionsOdd; rfl

private theorem distinctPartitions_diff_eq_coeff (n : ℕ) :
    (distinctPartitionsEven n : ℤ) - (distinctPartitionsOdd n : ℤ) =
      ((FactorSpec.inf 1 le_rfl true).toPowerSeries).coeff n := by
  rw [coeff_toPowerSeries]
  have hparity :
      (distinctPartitionsEven n : ℤ) - (distinctPartitionsOdd n : ℤ) =
        ∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card := by
    rw [distinctPartitionsEven_def, distinctPartitionsOdd_def, Finset.card_eq_sum_ones,
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum]
    simp only [Nat.cast_one, Finset.sum_filter]
    have hsplit :
        (∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card) =
          (∑ p ∈ Nat.Partition.distincts n,
            if Even p.parts.card then (-1 : ℤ) ^ p.parts.card else 0) +
          (∑ p ∈ Nat.Partition.distincts n,
            if ¬ Even p.parts.card then (-1 : ℤ) ^ p.parts.card else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : Even p.parts.card <;> simp [h]
    rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun p _ ↦ by
        split_ifs with h
        · exact (Even.neg_one_pow h).symm
        · rfl
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : Even p.parts.card
      · simp [h, Nat.not_odd_iff_even.mpr h]
      · have ho : Odd p.parts.card := Nat.not_even_iff_odd.mp h
        simp [h, ho, Odd.neg_one_pow ho]
  rw [hparity]
  refine Finset.sum_bij' (fun p _ ↦ p.parts.toFinset)
    (fun S hS ↦
      have hSf := Finset.mem_filter.mp hS
      have hSp := Finset.mem_powerset.mp hSf.1
      ⟨S.val, fun {_} ha ↦ (Finset.mem_Icc.mp (hSp ha)).1, by
        simpa only [Finset.sum_eq_multiset_sum, Multiset.map_id] using hSf.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    have hdedup : p.parts.toFinset.val = p.parts := Multiset.dedup_eq_self.mpr hnd
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun x hx ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact p.parts_pos (Multiset.mem_toFinset.mp hx)
    · have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp hx)
      rwa [p.parts_sum] at hle
    · simp only [Finset.sum_eq_multiset_sum, Multiset.map_id, hdedup, p.parts_sum]
  · intro S _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.nodup⟩
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    exact Nat.Partition.ext (Multiset.dedup_eq_self.mpr hnd)
  · intro S _; ext x; simp
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    have hcard : p.parts.toFinset.card = p.parts.card := by
      change p.parts.dedup.card = p.parts.card
      rw [Multiset.dedup_eq_self.mpr hnd]
    simp [FactorSpec.weight_def, hcard]

/-- Formal `PowerSeries ℤ` generating function `(1.2)` in infinite-product
form:
$\sum_{n \ge 0} (p_e(\mathcal{D}, n) - p_o(\mathcal{D}, n)) X^n = \prod_{k \ge 0} (1 - X^{k+1})$. -/
theorem powerSeries_distinctPartitions_diff_eq_tprod :
    PowerSeries.mk (fun n ↦ (distinctPartitionsEven n : ℤ) - (distinctPartitionsOdd n : ℤ)) =
      ∏' k : ℕ, (1 - (X : PowerSeries ℤ) ^ (k + 1)) := by
  have heq : PowerSeries.mk (fun n ↦
      (distinctPartitionsEven n : ℤ) - (distinctPartitionsOdd n : ℤ)) =
      (FactorSpec.inf 1 le_rfl true).toPowerSeries := by
    ext n; rw [PowerSeries.coeff_mk, distinctPartitions_diff_eq_coeff]
  rw [heq, FactorSpec.toPowerSeries_inf]
  refine tprod_congr fun k ↦ ?_
  simp [add_comm 1 k, sub_eq_add_neg]

/-- Formal `PowerSeries ℤ` generating function `(1.4)`: the signed
distinct-partition generating series equals `PowerSeries.pentagonalSeries ℤ`. -/
theorem powerSeries_distinctPartitions_diff :
    PowerSeries.mk (fun n ↦ (distinctPartitionsEven n : ℤ) - (distinctPartitionsOdd n : ℤ)) =
      PowerSeries.pentagonalSeries ℤ :=
  powerSeries_distinctPartitions_diff_eq_tprod.trans
    (PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ)

/-- Legendre's pentagonal evaluation `(1.5)` at generalized pentagonal numbers
`pentagonal k`: $p_e(\mathcal{D}, k(3k - 1)/2) - p_o(\mathcal{D}, k(3k - 1)/2) = (-1)^k$. -/
theorem distinctPartitions_diff_pentagonal (k : ℤ) :
    (distinctPartitionsEven (pentagonal k) : ℤ) - (distinctPartitionsOdd (pentagonal k) : ℤ) =
      k.negOnePow := by
  have h := congrArg (PowerSeries.coeff (pentagonal k)) powerSeries_distinctPartitions_diff
  rwa [PowerSeries.coeff_mk, PowerSeries.coeff_pentagonalSeries_pentagonal] at h

/-- Legendre's vanishing theorem `(1.5)` outside generalized pentagonal
numbers: if `n ∉ Set.range pentagonal`, then `p_e(\mathcal{D}, n) - p_o(\mathcal{D}, n) = 0`. -/
theorem distinctPartitions_diff_eq_zero {n : ℕ} (hn : n ∉ Set.range pentagonal) :
    (distinctPartitionsEven n : ℤ) - (distinctPartitionsOdd n : ℤ) = 0 := by
  have h := congrArg (PowerSeries.coeff n) powerSeries_distinctPartitions_diff
  rwa [PowerSeries.coeff_mk, PowerSeries.coeff_pentagonalSeries_eq_zero (R := ℤ) hn] at h

/-- Equinumerosity of even-length and odd-length distinct partitions when `n` is not a generalized
pentagonal number (`main.tex` lines 109–111). -/
theorem distinctPartitionsEven_eq_odd {n : ℕ} (hn : n ∉ Set.range pentagonal) :
    distinctPartitionsEven n = distinctPartitionsOdd n :=
  Int.ofNat.inj (sub_eq_zero.mp (distinctPartitions_diff_eq_zero hn))

private lemma cast_negOnePow_eq_zpow {𝕜 : Type*} [DivisionRing 𝕜] (k : ℤ) :
    ((k.negOnePow : ℤ) : 𝕜) = (-1 : 𝕜) ^ k := by
  rcases k with m | m
  · simp [Int.negOnePow_def, Units.val_pow_eq_pow_val]
  · rw [Int.negOnePow_def, Int.negSucc_eq, zpow_neg, zpow_neg, ← Nat.cast_succ, zpow_natCast,
      zpow_natCast, ← inv_pow (-1 : ℤˣ), show (-1 : ℤˣ)⁻¹ = -1 by decide,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
      Int.cast_one, ← inv_pow (-1 : 𝕜), inv_neg, inv_one]

/-- Analytic generating series `(1.4)` over any division ring `𝕜` with a
topology:
$\sum_{n \ge 0} (p_e(\mathcal{D}, n) - p_o(\mathcal{D}, n)) q^n =
\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2}$. -/
theorem tsum_distinctPartitions_diff_eq_pentagonal {𝕜 : Type*} [DivisionRing 𝕜]
    [TopologicalSpace 𝕜] (q : 𝕜) :
    (∑' n : ℕ, ((distinctPartitionsEven n : 𝕜) - (distinctPartitionsOdd n : 𝕜)) * q ^ n) =
      ∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) := by
  let g : ℕ → 𝕜 := fun n ↦
    ((distinctPartitionsEven n : 𝕜) - (distinctPartitionsOdd n : 𝕜)) * q ^ n
  have hsupp : ∀ n : ℕ, n ∉ Set.range pentagonal → g n = 0 := fun n hn ↦ by
    dsimp only [g]
    have hz : (((distinctPartitionsEven n : ℤ) - (distinctPartitionsOdd n : ℤ) : ℤ) : 𝕜) = 0 := by
      rw [distinctPartitions_diff_eq_zero hn, Int.cast_zero]
    push_cast at hz
    rw [hz, zero_mul]
  have hbij := pentagonal_injective.tsum_eq fun n hn ↦ by_contra fun h ↦ hn (hsupp n h)
  change (∑' n : ℕ, g n) = _
  rw [← hbij]
  refine tsum_congr fun k ↦ ?_
  dsimp only [g]
  have hp : ((distinctPartitionsEven (pentagonal k) : 𝕜) -
      (distinctPartitionsOdd (pentagonal k) : 𝕜)) = (-1 : 𝕜) ^ k := by
    rw [← cast_negOnePow_eq_zpow, ← distinctPartitions_diff_pentagonal]
    push_cast; rfl
  rw [hp, ← zpow_natCast q (pentagonal k), natCast_pentagonal]

/-- Analytic generating series `(1.2)` over any complete normed field `𝕜`
with `‖q‖ < 1`:
$\sum_{n \ge 0} (p_e(\mathcal{D}, n) - p_o(\mathcal{D}, n)) q^n = (q; q)_\infty$. -/
theorem tsum_distinctPartitions_diff_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((distinctPartitionsEven n : 𝕜) - (distinctPartitionsOdd n : 𝕜)) * q ^ n) =
      qPochhammerInf q q :=
  (tsum_distinctPartitions_diff_eq_pentagonal q).trans
    (QCalculus.tsum_pentagonal_eq_qPochhammerInf hq)

/-! ### Section 3: Euler's Formula (3.1), Fine's Identity (3.2), and Proof of Theorem 1 -/

private def boolProdNatEquivInt : Bool × ℕ ≃ ℤ where
  toFun p := cond p.1 (p.2 : ℤ) (Int.negSucc p.2)
  invFun | Int.ofNat n => (true, n) | Int.negSucc n => (false, n)
  left_inv := by rintro ⟨_ | _, n⟩ <;> rfl
  right_inv := by rintro (n | n) <;> rfl

private lemma summable_norm_pentagonal_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q‖ ^ ((n + 1) * (3 * (n + 1) - 1) / 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
  rw [show 3 * (n + 1) - 1 = 3 * n + 2 by omega]
  have : 2 * n ≤ (n + 1) * (3 * n + 2) := by nlinarith
  omega

private lemma summable_norm_pentagonal_neg {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q‖ ^ ((n + 1) * (3 * (n + 1) + 1) / 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
  have : 2 * n ≤ (n + 1) * (3 * (n + 1) + 1) := by nlinarith
  omega

/-- Euler's pentagonal decomposition `(3.1)` over any complete normed field `𝕜`
with `‖q‖ < 1`:
$(q; q)_\infty = 1 + \sum_{n \ge 1} (-1)^n q^{(3n^2 + n)/2} +
\sum_{n \ge 1} (-1)^n q^{(3n^2 - n)/2}$. -/
theorem qPochhammerInf_self_eq_one_add_pentagonal {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    qPochhammerInf q q =
      1 +
        (∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2)) +
        ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2) := by
  rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]
  let g : ℤ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2)
  have hg_inl0 : g (0 : ℕ) = 1 := by simp [g]
  have hg_inl : ∀ n : ℕ, g ((n + 1 : ℕ) : ℤ) =
      (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2) := fun n ↦ by
    dsimp only [g]
    have hexp : (((n + 1 : ℕ) : ℤ) * (3 * ((n + 1 : ℕ) : ℤ) - 1) / 2) =
        (((n + 1) * (3 * (n + 1) - 1) / 2 : ℕ) : ℤ) := by
      have hnum : ((n + 1 : ℕ) : ℤ) * (3 * ((n + 1 : ℕ) : ℤ) - 1) =
          (((n + 1) * (3 * (n + 1) - 1) : ℕ) : ℤ) := by
        rw [show 3 * (n + 1) - 1 = 3 * n + 2 by omega]; push_cast; ring
      rw [hnum]; omega
    rw [zpow_natCast (-1 : 𝕜) (n + 1), hexp, zpow_natCast]
  have hg_inr : ∀ n : ℕ, g (Int.negSucc n) =
      (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) := fun n ↦ by
    dsimp only [g]
    have hexp : ((Int.negSucc n) * (3 * (Int.negSucc n) - 1) / 2) =
        (((n + 1) * (3 * (n + 1) + 1) / 2 : ℕ) : ℤ) := by
      have hnum : (Int.negSucc n) * (3 * (Int.negSucc n) - 1) =
          (((n + 1) * (3 * (n + 1) + 1) : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [hnum]; omega
    have hsign : (-1 : 𝕜) ^ (Int.negSucc n) = (-1 : 𝕜) ^ (n + 1) := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [hsign, hexp, zpow_natCast]
  have hs_pos : Summable fun n : ℕ ↦ g (n : ℤ) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm ((summable_norm_pentagonal_pos hq).congr fun n ↦ ?_)
    rw [hg_inl n, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hs_neg : Summable fun n : ℕ ↦ g (Int.negSucc n) := by
    refine Summable.of_norm ((summable_norm_pentagonal_neg hq).congr fun n ↦ ?_)
    rw [hg_inr n, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  let gPos : Bool × ℕ → 𝕜 := fun p ↦ if p.1 = true then g (p.2 : ℤ) else 0
  let gNeg : Bool × ℕ → 𝕜 := fun p ↦ if p.1 = false then g (Int.negSucc p.2) else 0
  have hG_add : ∀ p : Bool × ℕ, g (boolProdNatEquivInt p) = gPos p + gNeg p := by
    rintro ⟨_ | _, n⟩ <;> simp [gPos, gNeg, boolProdNatEquivInt]
  have hi₁ : Function.Injective (fun n : ℕ ↦ (true, n)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsupp₁ : ∀ p : Bool × ℕ, p ∉ Set.range (fun n : ℕ ↦ (true, n)) → gPos p = 0 := by
    rintro ⟨_ | _, n⟩ hp
    · rfl
    · exact (hp ⟨n, rfl⟩).elim
  have hi₂ : Function.Injective (fun n : ℕ ↦ (false, n)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsupp₂ : ∀ p : Bool × ℕ, p ∉ Set.range (fun n : ℕ ↦ (false, n)) → gNeg p = 0 := by
    rintro ⟨_ | _, n⟩ hp
    · exact (hp ⟨n, rfl⟩).elim
    · rfl
  have hs₁ : Summable gPos := (hi₁.summable_iff hsupp₁).mp hs_pos
  have hs₂ : Summable gNeg := (hi₂.summable_iff hsupp₂).mp hs_neg
  change (∑' k : ℤ, g k) = _
  rw [← boolProdNatEquivInt.tsum_eq g, tsum_congr hG_add, hs₁.tsum_add hs₂,
    ← hi₁.tsum_eq (fun p hp ↦ by_contra fun h ↦ hp (hsupp₁ p h)),
    ← hi₂.tsum_eq (fun p hp ↦ by_contra fun h ↦ hp (hsupp₂ p h))]
  simp only [gPos, gNeg, ↓reduceIte]
  rw [hs_pos.tsum_eq_zero_add, hg_inl0, tsum_congr hg_inl, tsum_congr hg_inr]
  ring

private lemma choose_two_add_mul_eq_pentagonal (k m : ℕ) :
    k.choose 2 + (k + m + 1) * k = k * (3 * k + 1) / 2 + k * m := by
  have hcho : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hpen : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by
    refine Nat.mul_div_cancel' ?_
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (3 * (r + r) + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel] at hcho
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by nlinarith)

/-- Fine's identity `(25.94)` (`(3.2)`) over any complete normed field `𝕜` with
`‖q‖ < 1` and `‖t‖ < 1`:
$\sum_{n \ge 0} \frac{(a q^{n+1}; q)_n t^n}{(q; q)_n} =
(t; q)_\infty^{-1} \sum_{n \ge 0} \frac{(t; q)_n}{(q; q)_n} (-a t)^n q^{(3n^2 + n)/2}$. -/
theorem tsum_fine_25_94 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {a t q : 𝕜}
    (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, qPochhammer (a * q ^ (n + 1)) q n * t ^ n / qPochhammer q q n) =
      (qPochhammerInf t q)⁻¹ *
        ∑' n : ℕ, qPochhammer t q n / qPochhammer q q n * (-a * t) ^ n *
          q ^ (n * (3 * n + 1) / 2) := by
  have hq_inf : qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have ht_inf : qPochhammerInf t q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ht
  let F : ℕ → ℕ → 𝕜 := fun n k ↦
    (-1 : 𝕜) ^ k * q ^ (k.choose 2) * (a * q ^ (n + 1)) ^ k * t ^ n /
      (qPochhammer q q k * qPochhammer q q (n - k))
  have hF_diag : ∀ k m : ℕ,
      F (k + m) k =
        ((-a * t) ^ k * q ^ (k * (3 * k + 1) / 2) / qPochhammer q q k) *
          ((t * q ^ k) ^ m / qPochhammer q q m) := fun k m ↦ by
    dsimp only [F]
    rw [Nat.add_sub_cancel_left, mul_pow a (q ^ (k + m + 1)) k, ← pow_mul q (k + m + 1) k,
      pow_add t k m]
    have hqpow : q ^ (k.choose 2) * q ^ ((k + m + 1) * k) =
        q ^ (k * (3 * k + 1) / 2) * (q ^ k) ^ m := by
      rw [← pow_add, choose_two_add_mul_eq_pentagonal k m, pow_add, pow_mul]
    have hsign : (-1 : 𝕜) ^ k * a ^ k * t ^ k = (-a * t) ^ k := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    calc (-1 : 𝕜) ^ k * q ^ (k.choose 2) * (a ^ k * q ^ ((k + m + 1) * k)) *
            (t ^ k * t ^ m) / (qPochhammer q q k * qPochhammer q q m)
        = ((-1 : 𝕜) ^ k * a ^ k * t ^ k) * (q ^ (k.choose 2) * q ^ ((k + m + 1) * k)) *
            t ^ m / (qPochhammer q q k * qPochhammer q q m) := by ring
      _ = (-a * t) ^ k * (q ^ (k * (3 * k + 1) / 2) * (q ^ k) ^ m) * t ^ m /
            (qPochhammer q q k * qPochhammer q q m) := by rw [hsign, hqpow]
      _ = _ := by rw [mul_pow t (q ^ k) m]; ring
  have hF_sum : Summable fun p : ℕ × ℕ ↦ F (p.1 + p.2) p.1 := by
    let Cq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
    have hk_sum : Summable fun k : ℕ ↦ ‖q‖ ^ (k * (3 * k + 1) / 2) * ‖-a * t‖ ^ k := by
      have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ (3 * k + 2) * ‖-a * t‖)
          Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto (fun k : ℕ ↦ 3 * k + 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp hsub).mul_const
          ‖-a * t‖
      refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
      filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      have hexp_step : (k + 1) * (3 * (k + 1) + 1) / 2 = k * (3 * k + 1) / 2 + (3 * k + 2) := by
        have hpen : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by
          refine Nat.mul_div_cancel' ?_
          rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨r * (3 * (r + r) + 1), by ring⟩
          · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩
        have h2 : (k + 1) * (3 * (k + 1) + 1) = 2 * (k * (3 * k + 1) / 2 + (3 * k + 2)) := by
          linear_combination -hpen
        rw [h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      have hnn : 0 ≤ ‖q‖ ^ (k * (3 * k + 1) / 2) * ‖-a * t‖ ^ k := by positivity
      have hnn1 : 0 ≤ ‖q‖ ^ ((k + 1) * (3 * (k + 1) + 1) / 2) * ‖-a * t‖ ^ (k + 1) := by positivity
      rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hexp_step, pow_add, pow_succ]
      calc ‖q‖ ^ (k * (3 * k + 1) / 2) * ‖q‖ ^ (3 * k + 2) * (‖-a * t‖ ^ k * ‖-a * t‖)
          = (‖q‖ ^ (3 * k + 2) * ‖-a * t‖) * (‖q‖ ^ (k * (3 * k + 1) / 2) * ‖-a * t‖ ^ k) := by ring
        _ ≤ (1 / 2) * (‖q‖ ^ (k * (3 * k + 1) / 2) * ‖-a * t‖ ^ k) :=
            mul_le_mul_of_nonneg_right hk.le hnn
    have hprod_sum : Summable fun p : ℕ × ℕ ↦
        (‖q‖ ^ (p.1 * (3 * p.1 + 1) / 2) * ‖-a * t‖ ^ p.1) * ‖t‖ ^ p.2 :=
      hk_sum.mul_of_nonneg (summable_geometric_of_lt_one (norm_nonneg t) ht)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hprod_sum.mul_left (Cq * Cq))
    rw [hF_diag]
    have h1 := QCalculus.norm_inv_qPochhammer_le hq hq_inf p.1
    have h2 := QCalculus.norm_inv_qPochhammer_le hq hq_inf p.2
    have htq : ‖t * q ^ p.1‖ ^ p.2 ≤ ‖t‖ ^ p.2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ p.2
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg t) (pow_le_one₀ (norm_nonneg q) hq.le)
    rw [div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow (-a * t), norm_pow q, norm_pow (t * q ^ p.1)]
    dsimp only [Cq]
    calc ‖-a * t‖ ^ p.1 * ‖q‖ ^ (p.1 * (3 * p.1 + 1) / 2) * ‖(qPochhammer q q p.1)⁻¹‖ *
            (‖t * q ^ p.1‖ ^ p.2 * ‖(qPochhammer q q p.2)⁻¹‖)
        = (‖(qPochhammer q q p.1)⁻¹‖ * ‖(qPochhammer q q p.2)⁻¹‖) *
            ((‖q‖ ^ (p.1 * (3 * p.1 + 1) / 2) * ‖-a * t‖ ^ p.1) * ‖t * q ^ p.1‖ ^ p.2) := by ring
      _ ≤ _ := by gcongr
  have hlhs :
      (∑' n : ℕ, qPochhammer (a * q ^ (n + 1)) q n * t ^ n / qPochhammer q q n) =
        ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), F n k := by
    refine tsum_congr fun n ↦ ?_
    rw [QCalculus.qPochhammer_eq_sum_qBinom (a * q ^ (n + 1)) q n, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hqn_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
    have hqk_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    have hqnk_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - k)
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkn]
    dsimp only [F]
    field_simp [hqn_ne, hqk_ne, hqnk_ne]
  rw [hlhs, QCalculus.tsum_range_triangular hF_sum]
  have hrow : ∀ k : ℕ,
      (∑' m : ℕ, F (k + m) k) =
        (qPochhammerInf t q)⁻¹ *
          (qPochhammer t q k / qPochhammer q q k * (-a * t) ^ k * q ^ (k * (3 * k + 1) / 2)) :=
      fun k ↦ by
    have htqk : ‖t * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg t)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ht
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq t k
    have htqk_inf : qPochhammerInf (t * q ^ k) q ≠ 0 := right_ne_zero_of_mul (hfac ▸ ht_inf)
    have htk_ne : qPochhammer t q k ≠ 0 := left_ne_zero_of_mul (hfac ▸ ht_inf)
    rw [tsum_congr (hF_diag k), tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow hq htqk,
      hfac]
    field_simp [htk_ne, htqk_inf, QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k]
  rw [tsum_congr hrow, tsum_mul_left]

/-- Theorem 1(a) intermediate `q`-Pochhammer series evaluation (`\label{thm FG'}`, Section 3):
for `‖q‖ < 1`,
$\sum_{n \ge 1} q^n (q^{n+1}; q)_\infty (q^n; q)_n =
\sum_{n \ge 1} (-1)^{n+1} q^{(3n^2 - n)/2}$. -/
theorem thm_F'_qPochhammer_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n + 1) * qPochhammerInf (q ^ (n + 2)) q *
        qPochhammer (q ^ (n + 1)) q (n + 1)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpos : ∀ n : ℕ, (n + 1) * (3 * (n + 1) - 1) / 2 ≠ 0 := fun n ↦ by
      rw [show 3 * (n + 1) - 1 = 3 * n + 2 by omega]
      have : 2 ≤ (n + 1) * (3 * n + 2) := by nlinarith
      omega
    simp only [zero_pow (Nat.succ_ne_zero _), zero_pow (hpos _), zero_mul, mul_zero, tsum_zero]
  have hq_inf : qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hrewrite : ∀ n : ℕ,
      q ^ (n + 1) * qPochhammerInf (q ^ (n + 2)) q * qPochhammer (q ^ (n + 1)) q (n + 1) =
        qPochhammerInf q q *
          (qPochhammer (q⁻¹ * q ^ (n + 1 + 1)) q (n + 1) * q ^ (n + 1) /
            qPochhammer q q (n + 1)) := fun n ↦ by
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (n + 1)
    rw [← pow_succ' q (n + 1)] at hfac
    have hinv : q⁻¹ * q ^ (n + 1 + 1) = q ^ (n + 1) := by
      rw [pow_succ' q (n + 1), inv_mul_cancel_left₀ hq0]
    rw [hfac, hinv]
    field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)]
  let u : ℕ → 𝕜 := fun n ↦ qPochhammer (q⁻¹ * q ^ (n + 1)) q n * q ^ n / qPochhammer q q n
  have hu_sum : Summable u := by
    let C : ℝ := Real.exp (‖q⁻¹‖ / (1 - ‖q‖)) *
      ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖)
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    dsimp only [u, C]
    have harg : ‖q⁻¹ * q ^ (n + 1)‖ ≤ ‖q⁻¹‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)
    have h1 := (QCalculus.norm_qPochhammer_le_exp (q⁻¹ * q ^ (n + 1)) hq n).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right harg (by linarith)))
    have h2 := QCalculus.norm_inv_qPochhammer_le hq hq_inf n
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, mul_right_comm]
    gcongr
  have hu0 : u 0 = 1 := by simp [u]
  have hfine := tsum_fine_25_94 (a := q⁻¹) (t := q) hq hq
  have hfine_rhs :
      (∑' n : ℕ, qPochhammer q q n / qPochhammer q q n * (-(q⁻¹) * q) ^ n *
          q ^ (n * (3 * n + 1) / 2)) =
        1 + ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) := by
    have hsimp :
        (fun n : ℕ ↦ qPochhammer q q n / qPochhammer q q n * (-(q⁻¹) * q) ^ n *
            q ^ (n * (3 * n + 1) / 2)) =
          fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n * (3 * n + 1) / 2) := funext fun n ↦ by
      rw [div_self (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n), one_mul,
        neg_mul, inv_mul_cancel₀ hq0]
    have hs_v : Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n * (3 * n + 1) / 2) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm ((summable_norm_pentagonal_neg hq).congr fun n ↦ ?_)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    rw [hsimp, hs_v.tsum_eq_zero_add]
    simp
  rw [tsum_congr hrewrite, tsum_mul_left]
  have hshift := hu_sum.tsum_eq_zero_add
  rw [hu0] at hshift
  have hsum_u1 : (∑' n : ℕ, u (n + 1)) = (∑' n : ℕ, u n) - 1 := eq_sub_of_add_eq' hshift.symm
  change qPochhammerInf q q * (∑' n : ℕ, u (n + 1)) = _
  rw [hsum_u1, mul_sub, mul_one]
  change qPochhammerInf q q *
      (∑' n : ℕ, qPochhammer (q⁻¹ * q ^ (n + 1)) q n * q ^ n / qPochhammer q q n) -
    qPochhammerInf q q = _
  rw [hfine, hfine_rhs, mul_inv_cancel_left₀ hq_inf,
    qPochhammerInf_self_eq_one_add_pentagonal hq]
  have hneg_tsum :
      -(∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2)) =
        ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2) := by
    rw [← tsum_neg]
    exact tsum_congr fun n ↦ by rw [pow_succ (-1 : 𝕜) (n + 1)]; ring
  linear_combination hneg_tsum

/-- Theorem 1(a): for any complete normed field `𝕜` with `‖q‖ < 1`,
$\sum_{n = 1}^\infty F'(n) q^n = \sum_{n = 1}^\infty (-1)^{n+1} q^{(3n^2 - n)/2}$. -/
theorem thm_F'_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (F' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2) :=
  (tsum_F' hq).2.trans (thm_F'_qPochhammer_tsum hq)

/-- Theorem 1(b) intermediate `q`-Pochhammer series evaluation (`\label{thm FG'}`, Section 3):
for `‖q‖ < 1`,
$\sum_{n \ge 1} q^n (q^{n+1}; q)_\infty (-q^n; q)_n =
\sum_{n \ge 1} (-1)^{n+1} q^{(3n^2 - n)/2} + 2 \sum_{n \ge 0} q^{6n^2 + 7n + 2}$. -/
theorem thm_G'_qPochhammer_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n + 1) * qPochhammerInf (q ^ (n + 2)) q *
        qPochhammer (-q ^ (n + 1)) q (n + 1)) =
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2)) +
        2 * ∑' n : ℕ, q ^ (6 * n ^ 2 + 7 * n + 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpos : ∀ n : ℕ, (n + 1) * (3 * (n + 1) - 1) / 2 ≠ 0 := fun n ↦ by
      rw [show 3 * (n + 1) - 1 = 3 * n + 2 by omega]
      have : 2 ≤ (n + 1) * (3 * n + 2) := by nlinarith
      omega
    simp only [zero_pow (Nat.succ_ne_zero _), zero_pow (hpos _),
      zero_mul, mul_zero, tsum_zero, add_zero]
  have hq_inf : qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hrewrite : ∀ n : ℕ,
      q ^ (n + 1) * qPochhammerInf (q ^ (n + 2)) q * qPochhammer (-q ^ (n + 1)) q (n + 1) =
        qPochhammerInf q q *
          (qPochhammer ((-q⁻¹) * q ^ (n + 1 + 1)) q (n + 1) * q ^ (n + 1) /
            qPochhammer q q (n + 1)) := fun n ↦ by
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (n + 1)
    rw [← pow_succ' q (n + 1)] at hfac
    have hinv : (-q⁻¹) * q ^ (n + 1 + 1) = -q ^ (n + 1) := by
      rw [pow_succ' q (n + 1), neg_mul, inv_mul_cancel_left₀ hq0]
    rw [hfac, hinv]
    field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)]
  let u : ℕ → 𝕜 := fun n ↦ qPochhammer ((-q⁻¹) * q ^ (n + 1)) q n * q ^ n / qPochhammer q q n
  have hu_sum : Summable u := by
    let C : ℝ := Real.exp (‖-q⁻¹‖ / (1 - ‖q‖)) *
      ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖)
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    dsimp only [u, C]
    have harg : ‖(-q⁻¹) * q ^ (n + 1)‖ ≤ ‖-q⁻¹‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)
    have h1 := (QCalculus.norm_qPochhammer_le_exp ((-q⁻¹) * q ^ (n + 1)) hq n).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right harg (by linarith)))
    have h2 := QCalculus.norm_inv_qPochhammer_le hq hq_inf n
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, mul_right_comm]
    gcongr
  have hu0 : u 0 = 1 := by simp [u]
  have hfine := tsum_fine_25_94 (a := -q⁻¹) (t := q) hq hq
  have hs_one : Summable fun n : ℕ ↦ q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) :=
    Summable.of_norm ((summable_norm_pentagonal_neg hq).congr fun n ↦ (norm_pow _ _).symm)
  have hs_alt : Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) := by
    refine Summable.of_norm ((summable_norm_pentagonal_neg hq).congr fun n ↦ ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hfine_rhs :
      (∑' n : ℕ, qPochhammer q q n / qPochhammer q q n * (-(-q⁻¹) * q) ^ n *
          q ^ (n * (3 * n + 1) / 2)) =
        1 + ∑' n : ℕ, q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) := by
    have hsimp :
        (fun n : ℕ ↦ qPochhammer q q n / qPochhammer q q n * (-(-q⁻¹) * q) ^ n *
            q ^ (n * (3 * n + 1) / 2)) =
          fun n : ℕ ↦ q ^ (n * (3 * n + 1) / 2) := funext fun n ↦ by
      rw [div_self (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n), one_mul,
        neg_neg, inv_mul_cancel₀ hq0, one_pow, one_mul]
    have hs_v : Summable fun n : ℕ ↦ q ^ (n * (3 * n + 1) / 2) :=
      (summable_nat_add_iff 1).mp hs_one
    rw [hsimp, hs_v.tsum_eq_zero_add]
    simp
  have hodd_eval :
      (∑' n : ℕ, q ^ ((n + 1) * (3 * (n + 1) + 1) / 2)) -
        (∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2)) =
        2 * ∑' k : ℕ, q ^ (6 * k ^ 2 + 7 * k + 2) := by
    rw [← hs_one.tsum_sub hs_alt]
    let w : ℕ → 𝕜 := fun n ↦
      q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) -
        (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2)
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
      fun k₁ k₂ (h : 2 * k₁ = 2 * k₂) ↦ by omega
    have hw_supp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k) → w n = 0 := fun n hn ↦ by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact (hn ⟨k, by ring⟩).elim
      · dsimp only [w]
        have hev : (-1 : 𝕜) ^ (2 * k + 1 + 1) = 1 := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
        rw [hev, one_mul, sub_self]
    have hbij := hinj.tsum_eq fun n hn ↦ by_contra fun h ↦ hn (hw_supp n h)
    change (∑' n : ℕ, w n) = _
    rw [← hbij, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [w]
    have hodd_sign : (-1 : 𝕜) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hexp_odd : (2 * k + 1) * (3 * (2 * k + 1) + 1) / 2 = 6 * k ^ 2 + 7 * k + 2 := by
      have h2 : (2 * k + 1) * (3 * (2 * k + 1) + 1) = 2 * (6 * k ^ 2 + 7 * k + 2) := by ring
      rw [h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [hodd_sign, hexp_odd]
    ring
  have hneg_tsum :
      -(∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2)) =
        ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2) := by
    rw [← tsum_neg]
    exact tsum_congr fun n ↦ by rw [pow_succ (-1 : 𝕜) (n + 1)]; ring
  rw [tsum_congr hrewrite, tsum_mul_left]
  have hshift := hu_sum.tsum_eq_zero_add
  rw [hu0] at hshift
  have hsum_u1 : (∑' n : ℕ, u (n + 1)) = (∑' n : ℕ, u n) - 1 := eq_sub_of_add_eq' hshift.symm
  change qPochhammerInf q q * (∑' n : ℕ, u (n + 1)) = _
  rw [hsum_u1, mul_sub, mul_one]
  change qPochhammerInf q q *
      (∑' n : ℕ, qPochhammer ((-q⁻¹) * q ^ (n + 1)) q n * q ^ n / qPochhammer q q n) -
    qPochhammerInf q q = _
  rw [hfine, hfine_rhs, mul_inv_cancel_left₀ hq_inf,
    qPochhammerInf_self_eq_one_add_pentagonal hq]
  linear_combination hodd_eval + hneg_tsum

/-- Theorem 1(b): for any complete normed field `𝕜` with `‖q‖ < 1`,
$\sum_{n = 1}^\infty G'(n) q^n =
\sum_{n = 1}^\infty (-1)^{n+1} q^{(3n^2 - n)/2} + 2 \sum_{n = 0}^\infty q^{6n^2 + 7n + 2}$. -/
theorem thm_G'_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (G' (n + 1) : 𝕜) * q ^ (n + 1)) =
      (∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2)) +
        2 * ∑' n : ℕ, q ^ (6 * n ^ 2 + 7 * n + 2) :=
  (tsum_G' hq).2.trans (thm_G'_qPochhammer_tsum hq)

/-! ### Exact Integer Coefficient Evaluations for `F'` and `G'` -/

private lemma pentagonal_pos_eq (m : ℕ) :
    pentagonal ((m + 1 : ℕ) : ℤ) = (m + 1) * (3 * (m + 1) - 1) / 2 := by
  have h : (pentagonal ((m + 1 : ℕ) : ℤ) : ℤ) = (((m + 1) * (3 * (m + 1) - 1) / 2 : ℕ) : ℤ) := by
    rw [natCast_pentagonal]
    have hnum : ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 1) =
        (((m + 1) * (3 * (m + 1) - 1) : ℕ) : ℤ) := by
      rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; push_cast; ring
    rw [hnum]; omega
  exact Int.ofNat.inj h

private lemma pentagonal_neg_odd_eq (k : ℕ) :
    pentagonal (-((2 * k + 1 : ℕ) : ℤ)) = 6 * k ^ 2 + 7 * k + 2 := by
  have h : (pentagonal (-((2 * k + 1 : ℕ) : ℤ)) : ℤ) = ((6 * k ^ 2 + 7 * k + 2 : ℕ) : ℤ) := by
    rw [natCast_pentagonal]
    have h2 : (-((2 * k + 1 : ℕ) : ℤ)) * (3 * (-((2 * k + 1 : ℕ) : ℤ)) - 1) =
        2 * ((6 * k ^ 2 + 7 * k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
  exact Int.ofNat.inj h

private lemma lt_pentagonal_pos (m : ℕ) : m < (m + 1) * (3 * (m + 1) - 1) / 2 := by
  rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
  have : 2 * (m + 1) ≤ (m + 1) * (3 * m + 2) := by nlinarith
  omega

private lemma lt_pentagonal_neg_odd (k : ℕ) : k < 6 * k ^ 2 + 7 * k + 2 := by nlinarith

private def rhsF' (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range n, if n = (m + 1) * (3 * (m + 1) - 1) / 2 then (-1 : ℤ) ^ (m + 2) else 0

private lemma rhsF'_eval_pos (m : ℕ) :
    rhsF' ((m + 1) * (3 * (m + 1) - 1) / 2) = (-1 : ℤ) ^ (m + 2) := by
  dsimp only [rhsF']
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hjm
    rw [ite_eq_right_iff]; intro heq
    rw [← pentagonal_pos_eq m, ← pentagonal_pos_eq j] at heq
    have hinj := pentagonal_injective heq
    omega
  · intro hm; exact (hm (Finset.mem_range.mpr (lt_pentagonal_pos m))).elim

private lemma rhsF'_eq_zero {n : ℕ} (hn : ∀ m : ℕ, n ≠ (m + 1) * (3 * (m + 1) - 1) / 2) :
    rhsF' n = 0 :=
  Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ (hn m h).elim

private lemma summable_abs_rhsF'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(rhsF' n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_geometric_of_lt_one hr0 hr1)
  have hle1 : |(rhsF' n : ℝ)| ≤ 1 := by
    by_cases h : ∃ m : ℕ, n = (m + 1) * (3 * (m + 1) - 1) / 2
    · obtain ⟨m, rfl⟩ := h
      rw [rhsF'_eval_pos, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one,
        one_pow]
    · push Not at h
      rw [rhsF'_eq_zero h, Int.cast_zero, abs_zero]
      norm_num
  nlinarith [pow_nonneg hr0 n]

/-- Closed-form integer evaluation of `F' n` deduced analytically from Theorem 1(a). -/
theorem F'_eq (n : ℕ) :
    F' n = ∑ m ∈ Finset.range n,
      if n = (m + 1) * (3 * (m + 1) - 1) / 2 then (-1 : ℤ) ^ (m + 2) else 0 := by
  refine int_eq_of_tsum_real_pow_eq (fun _ ↦ summable_abs_F'_mul_pow)
    (fun _ ↦ summable_abs_rhsF'_mul_pow) (fun q hq0 hq1 ↦ ?_) n
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hsF : Summable fun k : ℕ ↦ (F' k : ℝ) * q ^ k :=
    Summable.of_norm ((summable_abs_F'_mul_pow hq0.le hq1).congr fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  rw [hsF.tsum_eq_zero_add, F'_zero, Int.cast_zero, zero_mul, zero_add]
  have hf_rew : (∑' k : ℕ, (F' (k + 1) : ℝ) * q ^ (k + 1)) =
      ∑' m : ℕ, (-1 : ℝ) ^ (m + 2) * q ^ ((m + 1) * (3 * (m + 1) - 1) / 2) := thm_F'_tsum hq_norm
  rw [hf_rew]
  let φ : ℕ → ℕ := fun m ↦ (m + 1) * (3 * (m + 1) - 1) / 2
  have hφ_inj : Function.Injective φ := fun m₁ m₂ hm ↦ by
    dsimp only [φ] at hm
    rw [← pentagonal_pos_eq m₁, ← pentagonal_pos_eq m₂] at hm
    have := pentagonal_injective hm; omega
  have hbij := hφ_inj.tsum_eq (f := fun k : ℕ ↦ (rhsF' k : ℝ) * q ^ k) fun k hk ↦
    by_contra fun hnot ↦ hk (by
      dsimp only
      rw [rhsF'_eq_zero (fun m hm ↦ hnot ⟨m, hm.symm⟩), Int.cast_zero, zero_mul])
  change _ = ∑' k : ℕ, (rhsF' k : ℝ) * q ^ k
  rw [← hbij]
  refine tsum_congr fun m ↦ ?_
  dsimp only [φ]
  rw [rhsF'_eval_pos, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Exact value of `F'` at positive-index pentagonal numbers `(m + 1)(3(m + 1) - 1)/2`. -/
theorem F'_pentagonal_pos (m : ℕ) :
    F' ((m + 1) * (3 * (m + 1) - 1) / 2) = (-1 : ℤ) ^ (m + 2) := by
  rw [F'_eq]; exact rhsF'_eval_pos m

/-- Vanishing of `F' n` outside positive-index pentagonal numbers. -/
theorem F'_eq_zero_of_forall_ne {n : ℕ}
    (hn : ∀ m : ℕ, n ≠ (m + 1) * (3 * (m + 1) - 1) / 2) : F' n = 0 := by
  rw [F'_eq]; exact rhsF'_eq_zero hn

private def rhsG'Extra (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, if n = 6 * k ^ 2 + 7 * k + 2 then 2 else 0

private lemma rhsG'Extra_eval (k : ℕ) : rhsG'Extra (6 * k ^ 2 + 7 * k + 2) = 2 := by
  dsimp only [rhsG'Extra]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [ite_eq_right_iff]; intro heq
    rw [← pentagonal_neg_odd_eq k, ← pentagonal_neg_odd_eq j] at heq
    have hinj := pentagonal_injective heq
    omega
  · intro hk; exact (hk (Finset.mem_range.mpr (lt_pentagonal_neg_odd k))).elim

private lemma rhsG'Extra_eq_zero {n : ℕ} (hn : ∀ k : ℕ, n ≠ 6 * k ^ 2 + 7 * k + 2) :
    rhsG'Extra n = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ (hn k h).elim

private lemma summable_abs_rhsG'Extra_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(rhsG'Extra n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)
  have hle2 : |(rhsG'Extra n : ℝ)| ≤ 2 := by
    by_cases h : ∃ k : ℕ, n = 6 * k ^ 2 + 7 * k + 2
    · obtain ⟨k, rfl⟩ := h
      rw [rhsG'Extra_eval]; norm_num
    · push Not at h
      rw [rhsG'Extra_eq_zero h, Int.cast_zero, abs_zero]; norm_num
  nlinarith [pow_nonneg hr0 n]

/-- Closed-form integer evaluation of `G' n` deduced analytically from Theorem 1(b). -/
theorem G'_eq (n : ℕ) :
    G' n =
      (∑ m ∈ Finset.range n,
        if n = (m + 1) * (3 * (m + 1) - 1) / 2 then (-1 : ℤ) ^ (m + 2) else 0) +
      ∑ k ∈ Finset.range n, if n = 6 * k ^ 2 + 7 * k + 2 then 2 else 0 := by
  let g : ℕ → ℤ := fun k ↦ rhsF' k + rhsG'Extra k
  have hg_abs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun k : ℕ ↦ |(g k : ℝ)| * r ^ k :=
      fun r hr0 hr1 ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_abs_rhsF'_mul_pow hr0 hr1).add (summable_abs_rhsG'Extra_mul_pow hr0 hr1))
    dsimp only [g]
    rw [Int.cast_add]
    have htri : |(rhsF' k : ℝ) + (rhsG'Extra k : ℝ)| ≤ |(rhsF' k : ℝ)| + |(rhsG'Extra k : ℝ)| :=
      abs_add_le _ _
    nlinarith [pow_nonneg hr0 k]
  refine int_eq_of_tsum_real_pow_eq (fun _ ↦ summable_abs_G'_mul_pow) hg_abs
    (fun q hq0 hq1 ↦ ?_) n
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hsG : Summable fun k : ℕ ↦ (G' k : ℝ) * q ^ k :=
    Summable.of_norm ((summable_abs_G'_mul_pow hq0.le hq1).congr fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  rw [hsG.tsum_eq_zero_add, G'_zero, Int.cast_zero, zero_mul, zero_add, thm_G'_tsum hq_norm]
  have hs1 : Summable fun k : ℕ ↦ (rhsF' k : ℝ) * q ^ k :=
    Summable.of_norm ((summable_abs_rhsF'_mul_pow hq0.le hq1).congr fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  have hs2 : Summable fun k : ℕ ↦ (rhsG'Extra k : ℝ) * q ^ k :=
    Summable.of_norm ((summable_abs_rhsG'Extra_mul_pow hq0.le hq1).congr fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
  have hg_split : (∑' k : ℕ, (g k : ℝ) * q ^ k) =
      (∑' k : ℕ, (rhsF' k : ℝ) * q ^ k) + ∑' k : ℕ, (rhsG'Extra k : ℝ) * q ^ k := by
    rw [← hs1.tsum_add hs2]
    exact tsum_congr fun k ↦ by dsimp only [g]; rw [Int.cast_add, add_mul]
  rw [hg_split]
  congr 1
  · have hsF : Summable fun k : ℕ ↦ (F' k : ℝ) * q ^ k :=
      Summable.of_norm ((summable_abs_F'_mul_pow hq0.le hq1).congr fun k ↦ by
        rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hq0.le])
    have hFeq : (fun k : ℕ ↦ (rhsF' k : ℝ) * q ^ k) = fun k ↦ (F' k : ℝ) * q ^ k :=
      funext fun k ↦ by rw [F'_eq]; rfl
    rw [hFeq, hsF.tsum_eq_zero_add, F'_zero, Int.cast_zero, zero_mul, zero_add, thm_F'_tsum hq_norm]
  · let ψ : ℕ → ℕ := fun k ↦ 6 * k ^ 2 + 7 * k + 2
    have hψ_inj : Function.Injective ψ := fun k₁ k₂ hk ↦ by
      dsimp only [ψ] at hk
      rw [← pentagonal_neg_odd_eq k₁, ← pentagonal_neg_odd_eq k₂] at hk
      have := pentagonal_injective hk; omega
    have hbij := hψ_inj.tsum_eq (f := fun j : ℕ ↦ (rhsG'Extra j : ℝ) * q ^ j) fun j hj ↦
      by_contra fun hnot ↦ hj (by
        dsimp only
        rw [rhsG'Extra_eq_zero (fun k hk ↦ hnot ⟨k, hk.symm⟩), Int.cast_zero, zero_mul])
    rw [← hbij, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [ψ]
    rw [rhsG'Extra_eval]; norm_num

private lemma pentagonal_pos_ne_neg_odd (m k : ℕ) :
    (m + 1) * (3 * (m + 1) - 1) / 2 ≠ 6 * k ^ 2 + 7 * k + 2 := by
  intro heq
  rw [← pentagonal_pos_eq m, ← pentagonal_neg_odd_eq k] at heq
  have := pentagonal_injective heq
  omega

/-- Exact value of `G'` at positive-index pentagonal numbers `(m + 1)(3(m + 1) - 1)/2`. -/
theorem G'_pentagonal_pos (m : ℕ) :
    G' ((m + 1) * (3 * (m + 1) - 1) / 2) = (-1 : ℤ) ^ (m + 2) := by
  rw [G'_eq]
  change rhsF' _ + rhsG'Extra _ = _
  rw [rhsF'_eval_pos m, rhsG'Extra_eq_zero (fun k ↦ pentagonal_pos_ne_neg_odd m k), add_zero]

/-- Exact value `G'(6k^2 + 7k + 2) = 2` at odd negative-index pentagonal numbers. -/
theorem G'_second_pentagonal_odd (k : ℕ) :
    G' (6 * k ^ 2 + 7 * k + 2) = 2 := by
  rw [G'_eq]
  change rhsF' _ + rhsG'Extra _ = _
  rw [rhsF'_eq_zero (fun m ↦ (pentagonal_pos_ne_neg_odd m k).symm), rhsG'Extra_eval k, zero_add]

/-- Vanishing of `G' n` outside both pentagonal families. -/
theorem G'_eq_zero_of_forall_ne {n : ℕ}
    (h1 : ∀ m : ℕ, n ≠ (m + 1) * (3 * (m + 1) - 1) / 2)
    (h2 : ∀ k : ℕ, n ≠ 6 * k ^ 2 + 7 * k + 2) : G' n = 0 := by
  rw [G'_eq]
  change rhsF' n + rhsG'Extra n = 0
  rw [rhsF'_eq_zero h1, rhsG'Extra_eq_zero h2, add_zero]

end Papers.arxiv_2412_11508
