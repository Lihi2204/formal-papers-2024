module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabi Biswas, Nipen Saikia, "Some restricted
   partition functions in terms of 2-adic valuation", arXiv:2410.20064 (v1),
   https://arxiv.org/abs/2410.20064. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2410_20064.Preliminaries

import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Partitions into Distinct Parts and $2$-Adic Valuation Identities

Formalization of the distinct-parts partition function $p_d(n)$ in Section 2 of
`arXiv:2410.20064v1`, expressing both its analytic generating function on the open unit disc and
its exact finite binomial-multiplicity sum in terms of the $2$-adic valuation $v_2(4n - 2)$,
proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Odd-base $q$-Pochhammer non-vanishing**: `qPochhammerInf_odd_ne_zero`,
  `qPochhammerInf_odd_complex_ne_zero`, `qPochhammerInf_odd_real_ne_zero`.
- **Formal generating series and weight growth**: `card_distincts_zero`,
  `hasPolyWeightGrowth_padicValNat_four_mul_sub_two`, `hasProd_distinctsSeries_padicValNat`,
  `hasProd_int_distinctsSeries_padicValNat`, `card_distincts_eq_binomialPartitionSum`.
- **Analytic generating function and $2$-adic infinite products**:
  `summable_distincts_mul_pow`, `hasSum_distincts_eq_tprod_pnat_padicValNat`,
  `hasProd_distincts_padicValNat`, `tsum_distincts_eq_one_div_qPochhammerInf`,
  `tsum_distincts_eq_one_div_qPochhammerInf_complex`,
  `tsum_distincts_eq_one_div_qPochhammerInf_real`, `tsum_distincts_eq_tprod_inv_odd`,
  `tsum_distincts_eq_tprod_dyadic`, `tsum_distincts_eq_tprod_pnat_padicValNat`,
  `tsum_distincts_eq_tprod_pnat_padicValNat_complex`,
  `tsum_distincts_eq_tprod_pnat_padicValNat_real`, `tsum_distincts_eq_tprod_padicValNat`,
  `one_div_qPochhammerInf_odd_eq_tprod_pnat`.
- **Exact binomial-multiplicity formulas and $n = 5$ benchmark**:
  `card_distincts_eq_sum_boundedMultiplicityTuples`, `card_distincts_eq_sum_multiplicityTuples`,
  `card_distincts_eq_sum_partitions`, `card_distincts_eq_sum_filter_partitions`,
  `image_sort_parts_distinctsVal_five`, `card_distincts_five`,
  `card_distincts_five_eq_choose_sum`, `exists_distincts_and_not_five`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.20064v1`, lines 258–290):
- Theorem 2.7 (`\label{th4}`, equation `(2.7)`/`\label{3}`): `card_distincts_zero`,
  `tsum_distincts_eq_one_div_qPochhammerInf`, `tsum_distincts_eq_tprod_inv_odd`,
  `tsum_distincts_eq_tprod_dyadic`, `tsum_distincts_eq_tprod_pnat_padicValNat`,
  `one_div_qPochhammerInf_odd_eq_tprod_pnat`.
- Corollary 2.8 (`\label{thm2}`): `card_distincts_eq_sum_boundedMultiplicityTuples`,
  `card_distincts_eq_sum_multiplicityTuples`, `card_distincts_eq_sum_partitions`,
  `card_distincts_eq_sum_filter_partitions`.
- Remark 2.9 (`main.tex` lines 283–290): `image_sort_parts_distinctsVal_five`,
  `card_distincts_five`, `card_distincts_five_eq_choose_sum`, `exists_distincts_and_not_five`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_20064

open Filter
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology Topology

section PrivateHelpers

private def partitionOfList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem count_parts_eq_count_sort {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    p.parts.count k = (p.parts.sort (· ≥ ·)).count k := by
  conv_lhs => rw [← Multiset.sort_eq p.parts (· ≥ ·), Multiset.coe_count]

private theorem image_sort_parts_five :
    (Finset.univ : Finset (Nat.Partition 5)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ Nat.Partition.sort_parts_five p, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨partitionOfList 5 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_filter_five_eq {v w : ℕ → ℕ}
    (hw : ∀ k ∈ Finset.Icc (1 : ℕ) 5, v k = w k) :
    ((Finset.univ : Finset (Nat.Partition 5)).filter (fun p ↦
        ∀ k ∈ Finset.Icc (1 : ℕ) 5, p.parts.count k ≤ v k)).image
      (fun p ↦ p.parts.sort (· ≥ ·)) =
    ({[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]} :
      Finset (List ℕ)).filter (fun l ↦ ∀ k ∈ Finset.Icc (1 : ℕ) 5, List.count k l ≤ w k) := by
  rw [← image_sort_parts_five, Finset.filter_image]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, count_parts_eq_count_sort]
  exact forall₂_congr fun k hk ↦ by rw [hw k hk]

private theorem binomialPartitionSum_five_eq_sum_of_image {v w : ℕ → ℕ} {s : Finset (List ℕ)}
    (hs : ((Finset.univ : Finset (Nat.Partition 5)).filter (fun p ↦
        ∀ k ∈ Finset.Icc (1 : ℕ) 5, p.parts.count k ≤ v k)).image
      (fun p ↦ (p.parts.sort (· ≥ ·) : List ℕ)) = s)
    (hw : ∀ k ∈ Finset.Icc (1 : ℕ) 5, v k = w k) :
    binomialPartitionSum v 5 =
      ∑ l ∈ s, ∏ k ∈ Finset.Icc (1 : ℕ) 5, (w k).choose (List.count k l) := by
  rw [binomialPartitionSum_eq_sum_filter_partitions, ← hs,
    Finset.sum_image fun a _ b _ h ↦ Nat.Partition.sort_parts_injective h]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
  rw [count_parts_eq_count_sort, hw k hk]

private theorem norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private theorem hasProd_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - a * q ^ k) (TauCeti.qPochhammerInf a q) := by
  have hsum : Summable fun k : ℕ ↦ ‖-(a * q ^ k)‖ :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖).congr fun k ↦ by
      rw [norm_neg, norm_mul, norm_pow]
  have hmul : Multipliable fun k : ℕ ↦ 1 - a * q ^ k := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hsum
  rw [QSeries.qPochhammerInf_eq_tprod a hq]; exact hmul.hasProd

private theorem hasProd_one_sub_pow_odd {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - q ^ (2 * k + 1)) (TauCeti.qPochhammerInf q (q ^ 2)) :=
  (hasProd_qPochhammerInf q (norm_sq_lt_one hq)).congr_fun fun k ↦ by
    rw [← pow_mul, ← pow_succ']

private theorem hasProd_inv_one_sub_pow_odd {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 / (1 - q ^ (2 * k + 1))) (1 / TauCeti.qPochhammerInf q (q ^ 2)) := by
  have hsub_pos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hden_lb : ∀ k : ℕ, 1 - ‖q‖ ≤ ‖(1 : 𝕜) - q ^ (2 * k + 1)‖ := fun k ↦ by
    have htri : (1 : ℝ) ≤ ‖(1 : 𝕜) - q ^ (2 * k + 1)‖ + ‖q ^ (2 * k + 1)‖ := by
      simpa only [sub_add_cancel, norm_one] using
        norm_add_le ((1 : 𝕜) - q ^ (2 * k + 1)) (q ^ (2 * k + 1))
    have hpow : ‖q ^ (2 * k + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    linarith
  have hden_ne : ∀ k : ℕ, (1 : 𝕜) - q ^ (2 * k + 1) ≠ 0 := fun k h0 ↦ by
    have hlb := hden_lb k; rw [h0, norm_zero] at hlb; linarith
  have hsum : Summable fun k : ℕ ↦ ‖1 / (1 - q ^ (2 * k + 1)) - 1‖ := by
    have hgeom := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (1 - ‖q‖)⁻¹
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hrew : 1 / (1 - q ^ (2 * k + 1)) - 1 = q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) := by
      rw [div_sub_one (hden_ne k), sub_sub_cancel]
    rw [hrew, norm_div, norm_pow, div_eq_inv_mul]
    have hpow : ‖q‖ ^ (2 * k + 1) ≤ ‖q‖ ^ k :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    exact mul_le_mul (inv_anti₀ hsub_pos (hden_lb k)) hpow
      (pow_nonneg (norm_nonneg q) _) (inv_nonneg.mpr hsub_pos.le)
  have hmul : Multipliable fun k : ℕ ↦ 1 / (1 - q ^ (2 * k + 1)) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum
  have hprod_one :
      (∏' k : ℕ, 1 / (1 - q ^ (2 * k + 1))) * TauCeti.qPochhammerInf q (q ^ 2) = 1 :=
    (hmul.hasProd.mul (hasProd_one_sub_pow_odd hq)).unique <|
      hasProd_one.congr_fun fun k ↦ one_div_mul_cancel (hden_ne k)
  rw [← eq_one_div_of_mul_eq_one_left hprod_one]; exact hmul.hasProd

end PrivateHelpers

/-! ### Odd-Base $q$-Pochhammer Non-Vanishing -/

/-- Non-vanishing of $(q; q^2)_\infty$ for $\lVert q \rVert < 1$ in any normed field `𝕜`. -/
theorem qPochhammerInf_odd_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) hq

/-- Complex specialization: $(q; q^2)_\infty \ne 0$ on $\lVert q \rVert < 1$. -/
theorem qPochhammerInf_odd_complex_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 := qPochhammerInf_odd_ne_zero hq

/-- Real specialization: $(q; q^2)_\infty \ne 0$ on $|q| < 1$. -/
theorem qPochhammerInf_odd_real_ne_zero {q : ℝ} (hq : |q| < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
  qPochhammerInf_odd_ne_zero (by rwa [Real.norm_eq_abs])

/-! ### Formal Generating Series and Weight Growth for $p_d(n)$ -/

/-- Base case $p_d(0) = 1$: there is a unique partition of $0$ into distinct parts. -/
theorem card_distincts_zero : (Nat.Partition.distincts 0).card = 1 := by
  have h := Nat.Partition.constantCoeff_distinctsSeries ℕ
  rwa [← PowerSeries.coeff_zero_eq_constantCoeff, Nat.Partition.coeff_distinctsSeries,
    Nat.cast_id] at h

/-- Polynomial weight growth of the $2$-adic valuation sequence $n \mapsto v_2(4n - 2)$. -/
theorem hasPolyWeightGrowth_padicValNat_four_mul_sub_two :
    Combinatorics.HasPolyWeightGrowth (fun n ↦ padicValNat 2 (4 * n - 2)) :=
  (Combinatorics.hasPolyWeightGrowth_congr fun _ hm ↦ padicValNat_four_mul_sub_two hm).mpr
    Combinatorics.hasPolyWeightGrowth_const_one

/-- Formal infinite product identity over any topological commutative semiring $R$:
$\prod_{k=0}^{\infty} (1 + X^{k+1})^{v_2(4(k+1) - 2)} = \sum_{n=0}^{\infty} p_d(n) X^n$. -/
theorem hasProd_distinctsSeries_padicValNat (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦
        (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ padicValNat 2 (4 * (k + 1) - 2))
      (Nat.Partition.distinctsSeries R) :=
  (Nat.Partition.hasProd_distinctsSeries R).congr_fun fun k ↦ by
    rw [padicValNat_four_mul_sub_two (Nat.succ_le_succ (Nat.zero_le k)), pow_one]

/-- Integer formal power series infinite product
$\prod_{k=0}^{\infty} (1 + X^{k+1})^{v_2(4(k+1) - 2)} = \sum_{n=0}^{\infty} p_d(n) X^n$ in
`ℤ⟦X⟧`. -/
theorem hasProd_int_distinctsSeries_padicValNat :
    HasProd (fun k : ℕ ↦
        (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ padicValNat 2 (4 * (k + 1) - 2))
      (PowerSeries.mk fun n ↦ ((Nat.Partition.distincts n).card : ℤ)) := by
  rw [← Nat.Partition.distinctsSeries_def]; exact hasProd_distinctsSeries_padicValNat ℤ

/-- Equality between $p_d(n)$ and `binomialPartitionSum (fun k ↦ padicValNat 2 (4 * k - 2)) n`. -/
theorem card_distincts_eq_binomialPartitionSum (n : ℕ) :
    (Nat.Partition.distincts n).card =
      binomialPartitionSum (fun k ↦ padicValNat 2 (4 * k - 2)) n :=
  eq_binomialPartitionSum_of_hasProd_int
    (c := fun m ↦ (Nat.Partition.distincts m).card)
    (v := fun m ↦ padicValNat 2 (4 * m - 2))
    hasProd_int_distinctsSeries_padicValNat n

/-! ### Analytic Generating Function and $2$-Adic Infinite Products -/

section DistinctsAnalytic
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Summability of $\sum_{n=0}^{\infty} p_d(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_distincts_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ((Nat.Partition.distincts n).card : 𝕜) * q ^ n :=
  (summable_norm_distincts_mul_pow hq).of_norm

/-- `HasSum` identity equating $\sum_{n=0}^{\infty} p_d(n) q^n$ to
$\prod_{n \in \mathbb{N}_+} (1 + q^n)^{v_2(4n - 2)}$ on $\lVert q \rVert < 1$. -/
theorem hasSum_distincts_eq_tprod_pnat_padicValNat {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((Nat.Partition.distincts n).card : 𝕜) * q ^ n)
      (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (4 * (n : ℕ) - 2)) :=
  hasSum_pnat_of_hasProd_int
    (c := fun m ↦ (Nat.Partition.distincts m).card)
    (v := fun m ↦ padicValNat 2 (4 * m - 2))
    hasPolyWeightGrowth_padicValNat_four_mul_sub_two hasProd_int_distinctsSeries_padicValNat hq

/-- Unconditional `HasProd` convergence of
$\prod_{k=0}^{\infty} (1 + q^{k+1})^{v_2(4(k+1) - 2)}$ to $\sum_{n=0}^{\infty} p_d(n) q^n$ on
$\lVert q \rVert < 1$. -/
theorem hasProd_distincts_padicValNat {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ (1 + q ^ (k + 1)) ^ padicValNat 2 (4 * (k + 1) - 2))
      (∑' n : ℕ, ((Nat.Partition.distincts n).card : 𝕜) * q ^ n) := by
  have heq :
      (∑' n : ℕ, (binomialPartitionSum (fun m ↦ padicValNat 2 (4 * m - 2)) n : 𝕜) * q ^ n) =
        ∑' n : ℕ, ((Nat.Partition.distincts n).card : 𝕜) * q ^ n :=
    tsum_congr fun n ↦ by rw [card_distincts_eq_binomialPartitionSum n]
  exact heq ▸ hasProd_binomialPartitionSum hasPolyWeightGrowth_padicValNat_four_mul_sub_two hq

/-- Euler's odd-denominator generating function for partitions into distinct parts on
$\lVert q \rVert < 1$: $\sum_{n=0}^{\infty} p_d(n) q^n = \frac{1}{(q; q^2)_\infty}$. -/
theorem tsum_distincts_eq_one_div_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : 𝕜) * q ^ n) =
      1 / TauCeti.qPochhammerInf q (q ^ 2) := by
  rw [tsum_distincts_eq_qPochhammerInf hq, QCalculus.qPochhammerInf_neg_eq_inv_odd hq, one_div]

/-- Complex specialization: $\sum_{n=0}^{\infty} p_d(n) q^n = \frac{1}{(q; q^2)_\infty}$ on
$\lVert q \rVert < 1$. -/
theorem tsum_distincts_eq_one_div_qPochhammerInf_complex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q (q ^ 2) :=
  tsum_distincts_eq_one_div_qPochhammerInf hq

/-- Real specialization: $\sum_{n=0}^{\infty} p_d(n) q^n = \frac{1}{(q; q^2)_\infty}$ on
$|q| < 1$. -/
theorem tsum_distincts_eq_one_div_qPochhammerInf_real {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : ℝ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q (q ^ 2) :=
  tsum_distincts_eq_one_div_qPochhammerInf (by rwa [Real.norm_eq_abs])

/-- Odd-denominator infinite product representation on $\lVert q \rVert < 1$:
$\sum_{n=0}^{\infty} p_d(n) q^n = \prod_{n \in \mathbb{N}_+} \frac{1}{1 - q^{2n - 1}}$. -/
theorem tsum_distincts_eq_tprod_inv_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : 𝕜) * q ^ n) =
      ∏' n : ℕ+, 1 / (1 - q ^ (2 * (n : ℕ) - 1)) := by
  rw [tsum_distincts_eq_one_div_qPochhammerInf hq,
    tprod_pnat_eq_tprod_succ (f := fun m : ℕ ↦ 1 / (1 - q ^ (2 * m - 1)))]
  have hp : HasProd (fun k : ℕ ↦ 1 / (1 - q ^ (2 * (k + 1) - 1)))
      (1 / TauCeti.qPochhammerInf q (q ^ 2)) :=
    (hasProd_inv_one_sub_pow_odd hq).congr_fun fun k ↦ by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  exact hp.tprod_eq.symm

/-- Dyadic nested-product representation on $\lVert q \rVert < 1$:
$\sum_{n=0}^{\infty} p_d(n) q^n =
\prod_{n \in \mathbb{N}_+} \prod_{k=0}^{\infty} (1 + q^{2^k (2n - 1)})$. -/
theorem tsum_distincts_eq_tprod_dyadic {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : 𝕜) * q ^ n) =
      ∏' n : ℕ+, ∏' k : ℕ, (1 + q ^ (2 ^ k * (2 * (n : ℕ) - 1))) := by
  rw [tsum_distincts_eq_tprod_inv_odd hq]
  exact tprod_congr fun n ↦ inv_one_sub_pow_odd_eq_tprod_two_pow hq n.pos

/-- Representation of the distinct-parts generating function in terms of $2$-adic valuation on
$\lVert q \rVert < 1$:
$\sum_{n=0}^{\infty} p_d(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v_2(4n - 2)}$. -/
theorem tsum_distincts_eq_tprod_pnat_padicValNat {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : 𝕜) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (4 * (n : ℕ) - 2) :=
  (hasSum_distincts_eq_tprod_pnat_padicValNat hq).tsum_eq

/-- Complex specialization: for $q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$\sum_{n=0}^{\infty} p_d(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v_2(4n - 2)}$. -/
theorem tsum_distincts_eq_tprod_pnat_padicValNat_complex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : ℂ) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (4 * (n : ℕ) - 2) :=
  tsum_distincts_eq_tprod_pnat_padicValNat hq

/-- Real specialization: for $q \in \mathbb{R}$ with $|q| < 1$,
$\sum_{n=0}^{\infty} p_d(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v_2(4n - 2)}$. -/
theorem tsum_distincts_eq_tprod_pnat_padicValNat_real {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : ℝ) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (4 * (n : ℕ) - 2) :=
  tsum_distincts_eq_tprod_pnat_padicValNat (by rwa [Real.norm_eq_abs])

/-- `ℕ`-indexed infinite product form on $\lVert q \rVert < 1$:
$\sum_{n=0}^{\infty} p_d(n) q^n = \prod_{k=0}^{\infty} (1 + q^{k+1})^{v_2(4(k+1) - 2)}$. -/
theorem tsum_distincts_eq_tprod_padicValNat {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : 𝕜) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) ^ padicValNat 2 (4 * (k + 1) - 2) := by
  rw [tsum_distincts_eq_tprod_pnat_padicValNat hq,
    tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ (1 + q ^ n) ^ padicValNat 2 (4 * n - 2))]

/-- Direct $q$-Pochhammer to $2$-adic infinite product identity
$\frac{1}{(q; q^2)_\infty} = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v_2(4n - 2)}$ on
$\lVert q \rVert < 1$. -/
theorem one_div_qPochhammerInf_odd_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    1 / TauCeti.qPochhammerInf q (q ^ 2) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ padicValNat 2 (4 * (n : ℕ) - 2) := by
  rw [← tsum_distincts_eq_one_div_qPochhammerInf hq, tsum_distincts_eq_tprod_pnat_padicValNat hq]

end DistinctsAnalytic

/-! ### Exact Binomial-Multiplicity Formulas and $n = 5$ Benchmark -/

/-- Exact binomial representation of $p_d(n)$ over bounded multiplicity tuples in terms of
$v_2(4k - 2)$:
$p_d(n) = \sum_{t_1 + 2 t_2 + \dots + n t_n = n,\, t_k \le v_2(4k - 2)}
\prod_{k=1}^n \binom{v_2(4k - 2)}{t_k}$. -/
theorem card_distincts_eq_sum_boundedMultiplicityTuples (n : ℕ) :
    (Nat.Partition.distincts n).card =
      ∑ t ∈ boundedMultiplicityTuples (fun k ↦ padicValNat 2 (4 * k - 2)) n,
        ∏ k : Fin n, (padicValNat 2 (4 * (k.1 + 1) - 2)).choose (t k) := by
  rw [card_distincts_eq_binomialPartitionSum, binomialPartitionSum_def]

/-- Unrestricted multiplicity-tuple binomial formula for $p_d(n)$ in terms of $v_2(4k - 2)$. -/
theorem card_distincts_eq_sum_multiplicityTuples (n : ℕ) :
    (Nat.Partition.distincts n).card =
      ∑ t ∈ multiplicityTuples n,
        ∏ k : Fin n, (padicValNat 2 (4 * (k.1 + 1) - 2)).choose (t k) := by
  rw [card_distincts_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_multiplicityTuples]

/-- Partition-indexed binomial formula for $p_d(n)$ over all partitions of $n$ in terms of
$v_2(4k - 2)$. -/
theorem card_distincts_eq_sum_partitions (n : ℕ) :
    (Nat.Partition.distincts n).card =
      ∑ p : Nat.Partition n,
        ∏ k ∈ Finset.Icc 1 n, (padicValNat 2 (4 * k - 2)).choose (p.parts.count k) := by
  rw [card_distincts_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_partitions]

/-- Partition-indexed binomial formula for $p_d(n)$ summing over partitions of $n$ in which each
part $k \in \{1, \dots, n\}$ has multiplicity at most `padicValNat 2 (4 * k - 2)`. -/
theorem card_distincts_eq_sum_filter_partitions (n : ℕ) :
    (Nat.Partition.distincts n).card =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p ↦ ∀ k ∈ Finset.Icc 1 n, p.parts.count k ≤ padicValNat 2 (4 * k - 2)),
        ∏ k ∈ Finset.Icc 1 n, (padicValNat 2 (4 * k - 2)).choose (p.parts.count k) := by
  rw [card_distincts_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_filter_partitions]

/-- The decreasingly sorted parts of the partitions of $5$ in which each part $k$ has multiplicity
at most `padicValNat 2 (4 * k - 2)` are $[5]$, $[4, 1]$, and $[3, 2]$. -/
theorem image_sort_parts_distinctsVal_five :
    ((Finset.univ : Finset (Nat.Partition 5)).filter (fun p ↦
        ∀ k ∈ Finset.Icc (1 : ℕ) 5, p.parts.count k ≤ padicValNat 2 (4 * k - 2))).image
      (fun p ↦ p.parts.sort (· ≥ ·)) = {[5], [4, 1], [3, 2]} := by
  rw [image_sort_parts_filter_five_eq (w := fun _ ↦ 1) fun k hk ↦
    padicValNat_four_mul_sub_two (Finset.mem_Icc.mp hk).1]
  decide

/-- Exact benchmark evaluation $p_d(5) = 3$. -/
theorem card_distincts_five : (Nat.Partition.distincts 5).card = 3 := by
  rw [card_distincts_eq_binomialPartitionSum,
    binomialPartitionSum_five_eq_sum_of_image image_sort_parts_distinctsVal_five
      (w := fun _ ↦ 1) fun k hk ↦ padicValNat_four_mul_sub_two (Finset.mem_Icc.mp hk).1]
  decide

/-- Binomial-sum evaluation of $p_d(5)$ from $[5]$, $[4, 1]$, and $[3, 2]$. -/
theorem card_distincts_five_eq_choose_sum :
    (Nat.Partition.distincts 5).card =
      (padicValNat 2 18).choose 1 +
        (padicValNat 2 14).choose 1 * (padicValNat 2 2).choose 1 +
        (padicValNat 2 10).choose 1 * (padicValNat 2 6).choose 1 := by
  rw [card_distincts_five]
  have h1 : padicValNat 2 2 = 1 := padicValNat_four_mul_sub_two (n := 1) (by decide)
  have h2 : padicValNat 2 6 = 1 := padicValNat_four_mul_sub_two (n := 2) (by decide)
  have h3 : padicValNat 2 10 = 1 := padicValNat_four_mul_sub_two (n := 3) (by decide)
  have h4 : padicValNat 2 14 = 1 := padicValNat_four_mul_sub_two (n := 4) (by decide)
  have h5 : padicValNat 2 18 = 1 := padicValNat_four_mul_sub_two (n := 5) (by decide)
  rw [h1, h2, h3, h4, h5]
  decide

/-- Non-vacuity and proper-subset witness for `Nat.Partition.distincts 5`: there exist partitions
of $5$ with distinct parts (e.g. $[3, 2]$) and with repeated parts (e.g. $[3, 1, 1]$). -/
theorem exists_distincts_and_not_five :
    ∃ p q : Nat.Partition 5,
      p ∈ Nat.Partition.distincts 5 ∧ q ∉ Nat.Partition.distincts 5 := by
  refine ⟨partitionOfList 5 [3, 2] (by decide) rfl,
    partitionOfList 5 [3, 1, 1] (by decide) rfl, ?_, ?_⟩
  · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      partitionOfList]
    decide
  · simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      partitionOfList]
    decide

end Papers.arxiv_2410_20064
