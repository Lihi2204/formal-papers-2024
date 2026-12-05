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
# Odd-Denominator Restricted Partition Generating Functions and $2$-Adic Valuation Identities

Formalization of the odd-denominator $(q; q^2)_\infty$ restricted partition families
$\overline{p}_o(n)$ (overpartitions into odd parts) and $\mathrm{ped}(n)$ (partitions with even
parts distinct and odd parts unrestricted) in Section 2 of `arXiv:2410.20064v1`, proved under
standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.20064v1`, lines 163–256):
- Theorem 2.1 (`\label{th1}`, `(2.1)`/`\label{1}`), Corollary 2.2 (`\label{th2}`,
  `(2.4)`/`\label{o4}`, `(2.5)`/`\label{o5}`), Remark 2.3 (`main.tex` lines 163–215):
  `oddOverpartitionCount_zero`, `oddOverpartitionVal`, `oddOverpartitionVal_one_ne_two`,
  `tsum_oddOverpartitionCount_eq_div_qPochhammerInf`, `tsum_oddOverpartitionCount_eq_tprod_pnat`,
  `oddOverpartitionCount_eq_sum_boundedMultiplicityTuples`, `oddOverpartitionCount_five`.
- Theorem 2.4 (`\label{th3}`, `(2.6)`/`\label{2}`), Corollary 2.5 (`\label{thm1}`), Remark 2.6
  (`main.tex` lines 218–256): `pedCount_zero`, `pedVal`, `pedVal_one_ne_two`,
  `tsum_pedCount_eq_div_qPochhammerInf`, `tsum_pedCount_eq_tprod_pnat`,
  `pedCount_eq_sum_boundedMultiplicityTuples`, `pedCount_five`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_20064

open Filter
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology Topology

open Combinatorics (HasPolyWeightGrowth)
open Nat.Partition (distinctsSeries oddDistinctsSeries oddOverpartitionCount
  oddOverpartitionSeries oddsSeries pedCount pedSeries)
open PowerSeries (X expand)
open TauCeti (qPochhammerInf)

section PrivateHelpers

private def partitionOfList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n :=
  ⟨l, fun ha ↦ hl _ (Multiset.mem_coe.mp ha), (Multiset.sum_coe l).trans hs⟩
private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ ↦ by omega) (Multiset.pairwise_sort _ _) h
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))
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
        ∀ k ∈ Finset.Icc (1 : ℕ) 5, p.parts.count k ≤ v k)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
    ({[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]} :
      Finset (List ℕ)).filter (fun l ↦ ∀ k ∈ Finset.Icc (1 : ℕ) 5, List.count k l ≤ w k) := by
  rw [← image_sort_parts_five, Finset.filter_image]; congr 1; ext p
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
    Finset.sum_image fun _ _ _ _ h ↦ Nat.Partition.sort_parts_injective h]
  exact Finset.sum_congr rfl fun p _ ↦
    Finset.prod_congr rfl fun k hk ↦ by rw [count_parts_eq_count_sort, hw k hk]

private theorem norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
private theorem hasProd_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - a * q ^ k) (qPochhammerInf a q) := by
  have hsum : Summable fun k : ℕ ↦ ‖-(a * q ^ k)‖ :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖).congr fun k ↦ by
      rw [norm_neg, norm_mul, norm_pow]
  have hmul : Multipliable fun k : ℕ ↦ 1 - a * q ^ k := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hsum
  rw [QSeries.qPochhammerInf_eq_tprod a hq]; exact hmul.hasProd
private theorem hasProd_one_add_pow_odd {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (2 * k + 1)) (qPochhammerInf (-q) (q ^ 2)) :=
  (hasProd_qPochhammerInf (-q) (norm_sq_lt_one hq)).congr_fun fun k ↦ by
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
private theorem hasProd_one_add_pow_even {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (2 * (k + 1))) (qPochhammerInf (-(q ^ 2)) (q ^ 2)) :=
  (hasProd_qPochhammerInf (-(q ^ 2)) (norm_sq_lt_one hq)).congr_fun fun k ↦ by
    rw [neg_mul, sub_neg_eq_add, ← pow_succ', ← pow_mul]
private theorem hasProd_inv_one_sub_pow_odd {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 / (1 - q ^ (2 * k + 1))) (1 / qPochhammerInf q (q ^ 2)) := by
  have hodd : HasProd (fun k : ℕ ↦ 1 - q ^ (2 * k + 1)) (qPochhammerInf q (q ^ 2)) :=
    (hasProd_qPochhammerInf q (norm_sq_lt_one hq)).congr_fun fun k ↦ by rw [← pow_mul, ← pow_succ']
  have hne : qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq) hq
  simpa only [HasProd, Function.comp_def, ← Finset.prod_inv_distrib, one_div] using
    (continuousAt_inv₀ hne).tendsto.comp hodd
private theorem qPochhammerInf_neg_split {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) =
      (qPochhammerInf q (q ^ 2))⁻¹ := by
  have hsplit : qPochhammerInf (-q) q =
      qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    simpa only [show -q * q = -(q ^ 2) by ring] using
      QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [← hsplit, QCalculus.qPochhammerInf_neg_eq_inv_odd hq]
private theorem hasProd_of_hasProd_int {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {c v : ℕ → ℕ} (hv : HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ (1 + q ^ (k + 1)) ^ v (k + 1)) (∑' n : ℕ, (c n : 𝕜) * q ^ n) := by
  have heq : (∑' n : ℕ, (binomialPartitionSum v n : 𝕜) * q ^ n) =
      ∑' n : ℕ, (c n : 𝕜) * q ^ n :=
    tsum_congr fun n ↦ by rw [eq_binomialPartitionSum_of_hasProd_int h n]
  exact heq ▸ hasProd_binomialPartitionSum hv hq
private theorem div_qPochhammerInf_eq_tprod_pnat_div_odd {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {f : ℕ → 𝕜} {a : 𝕜}
    (hf : HasProd (fun k : ℕ ↦ f (k + 1)) a) :
    a / qPochhammerInf q (q ^ 2) = ∏' n : ℕ+, f (n : ℕ) / (1 - q ^ (2 * (n : ℕ) - 1)) := by
  rw [tprod_pnat_eq_tprod_succ (f := fun m : ℕ ↦ f m / (1 - q ^ (2 * m - 1)))]
  have hp : HasProd (fun k : ℕ ↦ f (k + 1) / (1 - q ^ (2 * (k + 1) - 1)))
      (a * (1 / qPochhammerInf q (q ^ 2))) :=
    (hf.mul (hasProd_inv_one_sub_pow_odd hq)).congr_fun fun k ↦ by
      rw [mul_one_div, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  rw [mul_one_div] at hp; exact hp.tprod_eq.symm

end PrivateHelpers

/-! ### Overpartitions into Odd Parts $\overline{p}_o(n)$ -/

/-- Base case $\overline{p}_o(0) = 1$: there is a unique odd-part overpartition of $0$. -/
theorem oddOverpartitionCount_zero : oddOverpartitionCount 0 = 1 :=
  Nat.Partition.oddOverpartitionCount_zero

/-- Valuation exponent for $\overline{p}_o(n)$: $1 + v_2(4n - 2)$ if $n$ odd, else $v_2(4n - 2)$. -/
def oddOverpartitionVal (n : ℕ) : ℕ :=
  if Odd n then 1 + padicValNat 2 (4 * n - 2) else padicValNat 2 (4 * n - 2)
/-- Definitional unfolding of `oddOverpartitionVal`. -/
theorem oddOverpartitionVal_def (n : ℕ) :
    oddOverpartitionVal n =
      if Odd n then 1 + padicValNat 2 (4 * n - 2) else padicValNat 2 (4 * n - 2) := by rfl
/-- At $n = 0$, `oddOverpartitionVal 0 = 0`. -/
@[simp] theorem oddOverpartitionVal_zero : oddOverpartitionVal 0 = 0 := by
  simp [oddOverpartitionVal_def, Nat.padicValNat_def]
/-- Odd-index branch: for $k \ge 1$, $v(2k - 1) = 1 + v_2(4(2k - 1) - 2)$. -/
theorem oddOverpartitionVal_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    oddOverpartitionVal (2 * k - 1) = 1 + padicValNat 2 (4 * (2 * k - 1) - 2) := by
  rw [oddOverpartitionVal_def, ite_eq_left ⟨k - 1, by omega⟩]
/-- Even-index branch: for $k \ge 1$, $v(2k) = v_2(4(2k) - 2)$. -/
theorem oddOverpartitionVal_two_mul {k : ℕ} (hk : 1 ≤ k) :
    oddOverpartitionVal (2 * k) = padicValNat 2 (4 * (2 * k) - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [oddOverpartitionVal_def, ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul (m + 1)))]
/-- For $n \ge 1$, `oddOverpartitionVal n` equals $2$ if $n$ is odd and $1$ if $n$ is even. -/
theorem oddOverpartitionVal_of_pos {n : ℕ} (hn : 1 ≤ n) :
    oddOverpartitionVal n = if Odd n then 2 else 1 := by
  rw [oddOverpartitionVal_def, padicValNat_four_mul_sub_two hn]
/-- For every $k \ge 1$, `oddOverpartitionVal (2 * k - 1) = 2`. -/
theorem oddOverpartitionVal_two_mul_sub_one_eq_two {k : ℕ} (hk : 1 ≤ k) :
    oddOverpartitionVal (2 * k - 1) = 2 := by
  rw [oddOverpartitionVal_two_mul_sub_one hk, padicValNat_four_mul_sub_two (by omega)]
/-- For every $k \ge 1$, `oddOverpartitionVal (2 * k) = 1`. -/
theorem oddOverpartitionVal_two_mul_eq_one {k : ℕ} (hk : 1 ≤ k) :
    oddOverpartitionVal (2 * k) = 1 := by
  rw [oddOverpartitionVal_two_mul hk, padicValNat_four_mul_sub_two (by omega)]
/-- Non-constancy witness: `oddOverpartitionVal 1 ≠ oddOverpartitionVal 2` ($2 \ne 1$). -/
theorem oddOverpartitionVal_one_ne_two : oddOverpartitionVal 1 ≠ oddOverpartitionVal 2 := by
  rw [oddOverpartitionVal_of_pos (by decide : 1 ≤ 1),
    oddOverpartitionVal_of_pos (by decide : 1 ≤ 2)]; decide

private theorem oddOverpartitionVal_two_mul_add_one (k : ℕ) :
    oddOverpartitionVal (2 * k + 1) = 2 := by
  simpa only [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
    oddOverpartitionVal_two_mul_sub_one_eq_two (Nat.succ_le_succ (Nat.zero_le k))
private theorem oddOverpartitionVal_two_mul_succ (k : ℕ) :
    oddOverpartitionVal (2 * (k + 1)) = 1 :=
  oddOverpartitionVal_two_mul_eq_one (Nat.succ_le_succ (Nat.zero_le k))

/-- `oddOverpartitionVal` satisfies `Combinatorics.HasPolyWeightGrowth`. -/
theorem hasPolyWeightGrowth_oddOverpartitionVal : HasPolyWeightGrowth oddOverpartitionVal :=
  (Combinatorics.hasPolyWeightGrowth_const 2).mono fun _ hm ↦ by
    rw [oddOverpartitionVal_of_pos hm]; split_ifs <;> omega
private theorem hasProd_int_oddOverpartitionSeries_aux :
    HasProd (fun k : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (k + 1)) ^ oddOverpartitionVal (k + 1))
      (PowerSeries.mk fun n ↦ (oddOverpartitionCount n : ℤ)) := by
  rw [← Nat.Partition.oddOverpartitionSeries_def]
  let f : ℕ → ℤ⟦X⟧ := fun k ↦ (1 + (X : ℤ⟦X⟧) ^ (k + 1)) ^ oddOverpartitionVal (k + 1)
  have heven : HasProd (fun k : ℕ ↦ f (2 * k)) (oddDistinctsSeries ℤ * oddDistinctsSeries ℤ) :=
    ((Nat.Partition.hasProd_oddDistinctsSeries ℤ).mul
      (Nat.Partition.hasProd_oddDistinctsSeries ℤ)).congr_fun fun k ↦ by
      dsimp only [f]; rw [oddOverpartitionVal_two_mul_add_one, sq]
  have hodd :
      HasProd (fun k : ℕ ↦ f (2 * k + 1)) (expand 2 (NeZero.ne 2) (distinctsSeries ℤ)) :=
    (PowerSeries.hasProd_expand_comp (Nat.Partition.hasProd_distinctsSeries ℤ) 2
      (NeZero.ne 2)).congr_fun fun k ↦ by
      dsimp only [f]
      simp only [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, oddOverpartitionVal_two_mul_succ, pow_one]
  have hprod := HasProd.even_mul_odd (f := f) heven hodd
  rwa [mul_assoc, ← Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand,
    ← Nat.Partition.oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries] at hprod
private theorem oddOverpartitionCount_eq_binomialPartitionSum_aux (n : ℕ) :
    oddOverpartitionCount n = binomialPartitionSum oddOverpartitionVal n :=
  eq_binomialPartitionSum_of_hasProd_int hasProd_int_oddOverpartitionSeries_aux n
/-- Formal product $\prod_{k=0}^{\infty} (1 + X^{k+1})^{v(k+1)} =
\sum_{n=0}^{\infty} \overline{p}_o(n) X^n$ over any topological commutative semiring $R$. -/
theorem hasProd_oddOverpartitionSeries_binomial (R : Type*) [CommSemiring R]
    [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ (1 + (X : R⟦X⟧) ^ (k + 1)) ^ oddOverpartitionVal (k + 1))
      (oddOverpartitionSeries R) := by
  have heq : (PowerSeries.mk fun n ↦ (binomialPartitionSum oddOverpartitionVal n : R)) =
      oddOverpartitionSeries R := by
    ext n
    rw [PowerSeries.coeff_mk, Nat.Partition.coeff_oddOverpartitionSeries,
      oddOverpartitionCount_eq_binomialPartitionSum_aux]
  simpa only [heq] using hasProd_one_add_X_pow_binomial R oddOverpartitionVal
/-- Integer formal power series infinite product for $\overline{p}_o(n)$ in `ℤ⟦X⟧`. -/
theorem hasProd_int_oddOverpartitionSeries :
    HasProd (fun k : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (k + 1)) ^ oddOverpartitionVal (k + 1))
      (PowerSeries.mk fun n ↦ (oddOverpartitionCount n : ℤ)) := by
  rw [← Nat.Partition.oddOverpartitionSeries_def]; exact hasProd_oddOverpartitionSeries_binomial ℤ

section OddOverpartitionAnalytic
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^{\infty} \overline{p}_o(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_oddOverpartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(oddOverpartitionCount n : 𝕜) * q ^ n‖ :=
  summable_norm_of_hasProd_int hasPolyWeightGrowth_oddOverpartitionVal
    hasProd_int_oddOverpartitionSeries hq
/-- Summability of $\sum_{n=0}^{\infty} \overline{p}_o(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_oddOverpartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (oddOverpartitionCount n : 𝕜) * q ^ n :=
  summable_of_hasProd_int hasPolyWeightGrowth_oddOverpartitionVal
    hasProd_int_oddOverpartitionSeries hq
/-- `HasSum` identity equating $\sum \overline{p}_o(n) q^n$ to the $2$-adic product. -/
theorem hasSum_oddOverpartitionCount_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (oddOverpartitionCount n : 𝕜) * q ^ n)
      (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ oddOverpartitionVal n) :=
  hasSum_pnat_of_hasProd_int hasPolyWeightGrowth_oddOverpartitionVal
    hasProd_int_oddOverpartitionSeries hq
/-- Unconditional `HasProd` convergence of the $2$-adic product to $\sum \overline{p}_o(n) q^n$. -/
theorem hasProd_oddOverpartitionCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ (1 + q ^ (k + 1)) ^ oddOverpartitionVal (k + 1))
      (∑' n : ℕ, (oddOverpartitionCount n : 𝕜) * q ^ n) :=
  hasProd_of_hasProd_int hasPolyWeightGrowth_oddOverpartitionVal
    hasProd_int_oddOverpartitionSeries hq

/-- Analytic generating function $\sum_{n=0}^{\infty} \overline{p}_o(n) q^n =
\frac{(-q; q^2)_\infty}{(q; q^2)_\infty}$ on $\lVert q \rVert < 1$. -/
theorem tsum_oddOverpartitionCount_eq_div_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : 𝕜) * q ^ n) =
      qPochhammerInf (-q) (q ^ 2) / qPochhammerInf q (q ^ 2) := by
  let f : ℕ → 𝕜 := fun k ↦ (1 + q ^ (k + 1)) ^ oddOverpartitionVal (k + 1)
  have heven : HasProd (fun k : ℕ ↦ f (2 * k))
      (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q) (q ^ 2)) :=
    ((hasProd_one_add_pow_odd hq).mul (hasProd_one_add_pow_odd hq)).congr_fun fun k ↦ by
      dsimp only [f]; rw [oddOverpartitionVal_two_mul_add_one, sq]
  have hodd : HasProd (fun k : ℕ ↦ f (2 * k + 1)) (qPochhammerInf (-(q ^ 2)) (q ^ 2)) :=
    (hasProd_one_add_pow_even hq).congr_fun fun k ↦ by
      dsimp only [f]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, oddOverpartitionVal_two_mul_succ, pow_one]
  have hrhs : (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q) (q ^ 2)) *
      qPochhammerInf (-(q ^ 2)) (q ^ 2) =
        qPochhammerInf (-q) (q ^ 2) / qPochhammerInf q (q ^ 2) := by
    rw [mul_assoc, qPochhammerInf_neg_split hq, ← div_eq_mul_inv]
  exact (hasProd_oddOverpartitionCount hq).unique (hrhs ▸ HasProd.even_mul_odd (f := f) heven hodd)
/-- Complex specialization of `tsum_oddOverpartitionCount_eq_div_qPochhammerInf`. -/
theorem tsum_oddOverpartitionCount_eq_div_qPochhammerInf_complex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : ℂ) * q ^ n) =
      qPochhammerInf (-q) (q ^ 2) / qPochhammerInf q (q ^ 2) :=
  tsum_oddOverpartitionCount_eq_div_qPochhammerInf hq
/-- Real specialization of `tsum_oddOverpartitionCount_eq_div_qPochhammerInf`. -/
theorem tsum_oddOverpartitionCount_eq_div_qPochhammerInf_real {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : ℝ) * q ^ n) =
      qPochhammerInf (-q) (q ^ 2) / qPochhammerInf q (q ^ 2) :=
  tsum_oddOverpartitionCount_eq_div_qPochhammerInf (by rwa [Real.norm_eq_abs])

/-- Odd-power quotient product $\sum \overline{p}_o(n) q^n =
\prod_{n \in \mathbb{N}_+} \frac{1 + q^{2n - 1}}{1 - q^{2n - 1}}$. -/
theorem tsum_oddOverpartitionCount_eq_tprod_odd_div {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (2 * (n : ℕ) - 1)) / (1 - q ^ (2 * (n : ℕ) - 1)) := by
  rw [tsum_oddOverpartitionCount_eq_div_qPochhammerInf hq]
  exact div_qPochhammerInf_eq_tprod_pnat_div_odd hq (f := fun m : ℕ ↦ 1 + q ^ (2 * m - 1))
    ((hasProd_one_add_pow_odd hq).congr_fun fun k ↦ by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega])
/-- Dyadic nested-product representation of $\sum_{n=0}^{\infty} \overline{p}_o(n) q^n$. -/
theorem tsum_oddOverpartitionCount_eq_tprod_dyadic {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (2 * (n : ℕ) - 1)) * ∏' k : ℕ, (1 + q ^ (2 ^ k * (2 * (n : ℕ) - 1))) := by
  rw [tsum_oddOverpartitionCount_eq_tprod_odd_div hq]
  exact tprod_congr fun n ↦ by rw [← inv_one_sub_pow_odd_eq_tprod_two_pow hq n.pos, mul_one_div]

/-- $2$-adic product $\sum \overline{p}_o(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$. -/
theorem tsum_oddOverpartitionCount_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ oddOverpartitionVal n :=
  tsum_eq_tprod_pnat_of_hasProd_int hasPolyWeightGrowth_oddOverpartitionVal
    hasProd_int_oddOverpartitionSeries hq
/-- Complex specialization of `tsum_oddOverpartitionCount_eq_tprod_pnat`. -/
theorem tsum_oddOverpartitionCount_eq_tprod_pnat_complex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : ℂ) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ oddOverpartitionVal n :=
  tsum_oddOverpartitionCount_eq_tprod_pnat hq
/-- Real specialization of `tsum_oddOverpartitionCount_eq_tprod_pnat`. -/
theorem tsum_oddOverpartitionCount_eq_tprod_pnat_real {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : ℝ) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ oddOverpartitionVal n :=
  tsum_oddOverpartitionCount_eq_tprod_pnat (by rwa [Real.norm_eq_abs])
/-- `ℕ`-indexed infinite product form of `tsum_oddOverpartitionCount_eq_tprod_pnat`. -/
theorem tsum_oddOverpartitionCount_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : 𝕜) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) ^ oddOverpartitionVal (k + 1) :=
  tsum_eq_tprod_of_hasProd_int hasPolyWeightGrowth_oddOverpartitionVal
    hasProd_int_oddOverpartitionSeries hq
/-- Direct $q$-Pochhammer quotient to $2$-adic product identity for $\overline{p}_o(n)$. -/
theorem div_qPochhammerInf_oddOverpartition_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) (q ^ 2) / qPochhammerInf q (q ^ 2) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ oddOverpartitionVal n := by
  rw [← tsum_oddOverpartitionCount_eq_div_qPochhammerInf hq,
    tsum_oddOverpartitionCount_eq_tprod_pnat hq]

/-- Binomial-expanded infinite product representation of $\sum \overline{p}_o(n) q^n$. -/
theorem tsum_oddOverpartitionCount_eq_tprod_sum_choose {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, (∑ j ∈ Finset.range (oddOverpartitionVal n + 1),
        ((oddOverpartitionVal n).choose j : 𝕜) * q ^ (j * (n : ℕ))) := by
  rw [tsum_oddOverpartitionCount_eq_tprod_pnat hq,
    tprod_pnat_one_add_pow_eq_tprod_sum_choose oddOverpartitionVal q]
/-- Complex specialization of `tsum_oddOverpartitionCount_eq_tprod_sum_choose`. -/
theorem tsum_oddOverpartitionCount_eq_tprod_sum_choose_complex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : ℂ) * q ^ n) =
      ∏' n : ℕ+, (∑ j ∈ Finset.range (oddOverpartitionVal n + 1),
        ((oddOverpartitionVal n).choose j : ℂ) * q ^ (j * (n : ℕ))) :=
  tsum_oddOverpartitionCount_eq_tprod_sum_choose hq

/-- `HasSum` form of the Cauchy-multiplied multiplicity-tuple series for $\overline{p}_o(n)$. -/
theorem hasSum_oddOverpartitionCount_multiplicityTuples {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ n * ∑ t ∈ multiplicityTuples n,
        ∏ j : Fin n, ((oddOverpartitionVal (j.1 + 1)).choose (t j) : 𝕜))
      (∑' n : ℕ, (oddOverpartitionCount n : 𝕜) * q ^ n) :=
  (summable_oddOverpartitionCount_mul_pow hq).hasSum.congr_fun fun n ↦ by
    rw [eq_binomialPartitionSum_of_hasProd_int hasProd_int_oddOverpartitionSeries n,
      binomialPartitionSum_eq_sum_multiplicityTuples, Nat.cast_sum, mul_comm]
    simp only [Nat.cast_prod]
/-- Cauchy-multiplied multiplicity-tuple series representation for $\overline{p}_o(n)$. -/
theorem tsum_oddOverpartitionCount_eq_tsum_multiplicityTuples {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : 𝕜) * q ^ n) =
      ∑' n : ℕ, q ^ n * ∑ t ∈ multiplicityTuples n,
        ∏ j : Fin n, ((oddOverpartitionVal (j.1 + 1)).choose (t j) : 𝕜) :=
  (hasSum_oddOverpartitionCount_multiplicityTuples hq).tsum_eq.symm
/-- Complex specialization of `tsum_oddOverpartitionCount_eq_tsum_multiplicityTuples`. -/
theorem tsum_oddOverpartitionCount_eq_tsum_multiplicityTuples_complex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddOverpartitionCount n : ℂ) * q ^ n) =
      ∑' n : ℕ, q ^ n * ∑ t ∈ multiplicityTuples n,
        ∏ j : Fin n, ((oddOverpartitionVal (j.1 + 1)).choose (t j) : ℂ) :=
  tsum_oddOverpartitionCount_eq_tsum_multiplicityTuples hq

end OddOverpartitionAnalytic

/-- Equality between $\overline{p}_o(n)$ and `binomialPartitionSum oddOverpartitionVal n`. -/
theorem oddOverpartitionCount_eq_binomialPartitionSum (n : ℕ) :
    oddOverpartitionCount n = binomialPartitionSum oddOverpartitionVal n :=
  eq_binomialPartitionSum_of_hasProd_int hasProd_int_oddOverpartitionSeries n
/-- Exact binomial representation of $\overline{p}_o(n)$ over bounded multiplicity tuples. -/
theorem oddOverpartitionCount_eq_sum_boundedMultiplicityTuples (n : ℕ) :
    oddOverpartitionCount n = ∑ t ∈ boundedMultiplicityTuples oddOverpartitionVal n,
      ∏ k : Fin n, (oddOverpartitionVal (k.1 + 1)).choose (t k) := by
  rw [oddOverpartitionCount_eq_binomialPartitionSum, binomialPartitionSum_def]
/-- Unrestricted multiplicity-tuple binomial formula for $\overline{p}_o(n)$. -/
theorem oddOverpartitionCount_eq_sum_multiplicityTuples (n : ℕ) :
    oddOverpartitionCount n = ∑ t ∈ multiplicityTuples n,
      ∏ k : Fin n, (oddOverpartitionVal (k.1 + 1)).choose (t k) := by
  rw [oddOverpartitionCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_multiplicityTuples]
/-- Partition-indexed binomial formula for $\overline{p}_o(n)$ over all partitions of $n$. -/
theorem oddOverpartitionCount_eq_sum_partitions (n : ℕ) :
    oddOverpartitionCount n = ∑ p : Nat.Partition n,
      ∏ k ∈ Finset.Icc 1 n, (oddOverpartitionVal k).choose (p.parts.count k) := by
  rw [oddOverpartitionCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_partitions]
/-- Filtered partition-indexed binomial formula for $\overline{p}_o(n)$. -/
theorem oddOverpartitionCount_eq_sum_filter_partitions (n : ℕ) :
    oddOverpartitionCount n = ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p ↦ ∀ k ∈ Finset.Icc 1 n, p.parts.count k ≤ oddOverpartitionVal k),
        ∏ k ∈ Finset.Icc 1 n, (oddOverpartitionVal k).choose (p.parts.count k) := by
  rw [oddOverpartitionCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_filter_partitions]

/-- Sorted parts of the `oddOverpartitionVal`-bounded partitions of $5$. -/
theorem image_sort_parts_oddOverpartitionVal_five :
    ((Finset.univ : Finset (Nat.Partition 5)).filter (fun p ↦
        ∀ k ∈ Finset.Icc (1 : ℕ) 5, p.parts.count k ≤ oddOverpartitionVal k)).image
      (fun p ↦ p.parts.sort (· ≥ ·)) = {[5], [4, 1], [3, 2], [3, 1, 1]} := by
  rw [image_sort_parts_filter_five_eq (w := fun k ↦ if k % 2 = 1 then 2 else 1) fun k hk ↦ by
    rw [oddOverpartitionVal_of_pos (Finset.mem_Icc.mp hk).1]; simp only [Nat.odd_iff]]; decide
/-- Exact benchmark evaluation $\overline{p}_o(5) = 8$. -/
theorem oddOverpartitionCount_five : oddOverpartitionCount 5 = 8 := by
  rw [oddOverpartitionCount_eq_binomialPartitionSum,
    binomialPartitionSum_five_eq_sum_of_image image_sort_parts_oddOverpartitionVal_five
      (w := fun k ↦ if k % 2 = 1 then 2 else 1) fun k hk ↦ by
        rw [oddOverpartitionVal_of_pos (Finset.mem_Icc.mp hk).1]; simp only [Nat.odd_iff]]; decide
/-- Binomial-sum evaluation of $\overline{p}_o(5)$ from $[5]$, $[4, 1]$, $[3, 2]$, $[3, 1, 1]$. -/
theorem oddOverpartitionCount_five_eq_choose_sum :
    oddOverpartitionCount 5 = (oddOverpartitionVal 5).choose 1 +
      (oddOverpartitionVal 4).choose 1 * (oddOverpartitionVal 1).choose 1 +
      (oddOverpartitionVal 3).choose 1 * (oddOverpartitionVal 2).choose 1 +
      (oddOverpartitionVal 3).choose 1 * (oddOverpartitionVal 1).choose 2 := by
  have hv (k) (hk : 1 ≤ k) := oddOverpartitionVal_of_pos hk
  rw [oddOverpartitionCount_five, hv 5 (by decide), hv 4 (by decide), hv 3 (by decide),
    hv 2 (by decide), hv 1 (by decide)]; decide

/-! ### Partitions with Even Parts Distinct $\mathrm{ped}(n)$ -/

/-- Base case $\mathrm{ped}(0) = 1$: there is a unique even-distinct partition of $0$. -/
theorem pedCount_zero : pedCount 0 = 1 := Nat.Partition.pedCount_zero

/-- Valuation exponent for $\mathrm{ped}(n)$: $1 + v_2(4n - 2)$ if $n$ even, else $v_2(4n - 2)$. -/
def pedVal (n : ℕ) : ℕ :=
  if Even n then 1 + padicValNat 2 (4 * n - 2) else padicValNat 2 (4 * n - 2)
/-- Definitional unfolding of `pedVal`. -/
theorem pedVal_def (n : ℕ) :
    pedVal n = if Even n then 1 + padicValNat 2 (4 * n - 2) else padicValNat 2 (4 * n - 2) := by rfl
/-- At $n = 0$, `pedVal 0 = 1`. -/
@[simp] theorem pedVal_zero : pedVal 0 = 1 := by simp [pedVal_def, Nat.padicValNat_def]
/-- Even-index branch: for $k \ge 1$, $v(2k) = 1 + v_2(4(2k) - 2)$. -/
theorem pedVal_two_mul {k : ℕ} (hk : 1 ≤ k) :
    pedVal (2 * k) = 1 + padicValNat 2 (4 * (2 * k) - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [pedVal_def, ite_eq_left (even_two_mul (m + 1))]
/-- Odd-index branch: for $k \ge 1$, $v(2k - 1) = v_2(4(2k - 1) - 2)$. -/
theorem pedVal_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    pedVal (2 * k - 1) = padicValNat 2 (4 * (2 * k - 1) - 2) := by
  rw [pedVal_def, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩)]
/-- For $n \ge 1$, `pedVal n` equals $2$ if $n$ is even and $1$ if $n$ is odd. -/
theorem pedVal_of_pos {n : ℕ} (hn : 1 ≤ n) : pedVal n = if Even n then 2 else 1 := by
  rw [pedVal_def, padicValNat_four_mul_sub_two hn]
/-- For every $k \ge 1$, `pedVal (2 * k) = 2`. -/
theorem pedVal_two_mul_eq_two {k : ℕ} (hk : 1 ≤ k) : pedVal (2 * k) = 2 := by
  rw [pedVal_two_mul hk, padicValNat_four_mul_sub_two (by omega)]
/-- For every $k \ge 1$, `pedVal (2 * k - 1) = 1`. -/
theorem pedVal_two_mul_sub_one_eq_one {k : ℕ} (hk : 1 ≤ k) : pedVal (2 * k - 1) = 1 := by
  rw [pedVal_two_mul_sub_one hk, padicValNat_four_mul_sub_two (by omega)]
/-- Non-constancy witness: `pedVal 1 ≠ pedVal 2` ($1 \ne 2$). -/
theorem pedVal_one_ne_two : pedVal 1 ≠ pedVal 2 := by
  rw [pedVal_of_pos (by decide : 1 ≤ 1), pedVal_of_pos (by decide : 1 ≤ 2)]; decide

private theorem pedVal_two_mul_add_one (k : ℕ) : pedVal (2 * k + 1) = 1 := by
  simpa only [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
    pedVal_two_mul_sub_one_eq_one (Nat.succ_le_succ (Nat.zero_le k))
private theorem pedVal_two_mul_succ (k : ℕ) : pedVal (2 * (k + 1)) = 2 :=
  pedVal_two_mul_eq_two (Nat.succ_le_succ (Nat.zero_le k))

/-- `pedVal` satisfies `Combinatorics.HasPolyWeightGrowth`. -/
theorem hasPolyWeightGrowth_pedVal : HasPolyWeightGrowth pedVal :=
  (Combinatorics.hasPolyWeightGrowth_const 2).mono fun _ hm ↦ by
    rw [pedVal_of_pos hm]; split_ifs <;> omega
private theorem hasProd_int_pedSeries_aux :
    HasProd (fun k : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (k + 1)) ^ pedVal (k + 1))
      (PowerSeries.mk fun n ↦ (pedCount n : ℤ)) := by
  rw [← Nat.Partition.pedSeries_def]
  let f : ℕ → ℤ⟦X⟧ := fun k ↦ (1 + (X : ℤ⟦X⟧) ^ (k + 1)) ^ pedVal (k + 1)
  have heven : HasProd (fun k : ℕ ↦ f (2 * k)) (oddDistinctsSeries ℤ) :=
    (Nat.Partition.hasProd_oddDistinctsSeries ℤ).congr_fun fun k ↦ by
      dsimp only [f]; rw [pedVal_two_mul_add_one, pow_one]
  have hexp : HasProd (fun k : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (2 * (k + 1))))
      (expand 2 (NeZero.ne 2) (distinctsSeries ℤ)) :=
    (PowerSeries.hasProd_expand_comp (Nat.Partition.hasProd_distinctsSeries ℤ) 2
      (NeZero.ne 2)).congr_fun fun k ↦ by
      simp only [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  have hodd : HasProd (fun k : ℕ ↦ f (2 * k + 1))
      (expand 2 (NeZero.ne 2) (distinctsSeries ℤ) *
        expand 2 (NeZero.ne 2) (distinctsSeries ℤ)) :=
    (hexp.mul hexp).congr_fun fun k ↦ by
      dsimp only [f]; rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pedVal_two_mul_succ, sq]
  have hser : oddDistinctsSeries ℤ * (expand 2 (NeZero.ne 2) (distinctsSeries ℤ) *
      expand 2 (NeZero.ne 2) (distinctsSeries ℤ)) = pedSeries ℤ := by
    rw [Nat.Partition.pedSeries_eq_oddsSeries_mul_expand_distinctsSeries,
      Nat.Partition.oddsSeries_eq_distinctsSeries, ← mul_assoc,
      ← Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand]
  exact hser ▸ HasProd.even_mul_odd (f := f) heven hodd
private theorem pedCount_eq_binomialPartitionSum_aux (n : ℕ) :
    pedCount n = binomialPartitionSum pedVal n :=
  eq_binomialPartitionSum_of_hasProd_int hasProd_int_pedSeries_aux n
/-- Formal product $\prod_{k=0}^{\infty} (1 + X^{k+1})^{v(k+1)} =
\sum_{n=0}^{\infty} \mathrm{ped}(n) X^n$ over any topological commutative semiring $R$. -/
theorem hasProd_pedSeries_binomial (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ (1 + (X : R⟦X⟧) ^ (k + 1)) ^ pedVal (k + 1)) (pedSeries R) := by
  have heq : (PowerSeries.mk fun n ↦ (binomialPartitionSum pedVal n : R)) = pedSeries R := by
    ext n
    rw [PowerSeries.coeff_mk, Nat.Partition.coeff_pedSeries, pedCount_eq_binomialPartitionSum_aux]
  simpa only [heq] using hasProd_one_add_X_pow_binomial R pedVal
/-- Integer formal power series infinite product for $\mathrm{ped}(n)$ in `ℤ⟦X⟧`. -/
theorem hasProd_int_pedSeries :
    HasProd (fun k : ℕ ↦ (1 + (X : ℤ⟦X⟧) ^ (k + 1)) ^ pedVal (k + 1))
      (PowerSeries.mk fun n ↦ (pedCount n : ℤ)) := by
  rw [← Nat.Partition.pedSeries_def]; exact hasProd_pedSeries_binomial ℤ

section PedAnalytic
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^{\infty} \mathrm{ped}(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_pedCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(pedCount n : 𝕜) * q ^ n‖ :=
  summable_norm_of_hasProd_int hasPolyWeightGrowth_pedVal hasProd_int_pedSeries hq
/-- Summability of $\sum_{n=0}^{\infty} \mathrm{ped}(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_pedCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (pedCount n : 𝕜) * q ^ n :=
  summable_of_hasProd_int hasPolyWeightGrowth_pedVal hasProd_int_pedSeries hq
/-- `HasSum` identity equating $\sum \mathrm{ped}(n) q^n$ to the $2$-adic product. -/
theorem hasSum_pedCount_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (pedCount n : 𝕜) * q ^ n) (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ pedVal n) :=
  hasSum_pnat_of_hasProd_int hasPolyWeightGrowth_pedVal hasProd_int_pedSeries hq
/-- Unconditional `HasProd` convergence of the $2$-adic product to $\sum \mathrm{ped}(n) q^n$. -/
theorem hasProd_pedCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ (1 + q ^ (k + 1)) ^ pedVal (k + 1))
      (∑' n : ℕ, (pedCount n : 𝕜) * q ^ n) :=
  hasProd_of_hasProd_int hasPolyWeightGrowth_pedVal hasProd_int_pedSeries hq

/-- Analytic generating function $\sum_{n=0}^{\infty} \mathrm{ped}(n) q^n =
\frac{(-q^2; q^2)_\infty}{(q; q^2)_\infty}$ on $\lVert q \rVert < 1$. -/
theorem tsum_pedCount_eq_div_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : 𝕜) * q ^ n) =
      qPochhammerInf (-(q ^ 2)) (q ^ 2) / qPochhammerInf q (q ^ 2) := by
  let f : ℕ → 𝕜 := fun k ↦ (1 + q ^ (k + 1)) ^ pedVal (k + 1)
  have heven : HasProd (fun k : ℕ ↦ f (2 * k)) (qPochhammerInf (-q) (q ^ 2)) :=
    (hasProd_one_add_pow_odd hq).congr_fun fun k ↦ by
      dsimp only [f]; rw [pedVal_two_mul_add_one, pow_one]
  have hodd : HasProd (fun k : ℕ ↦ f (2 * k + 1))
      (qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2)) :=
    ((hasProd_one_add_pow_even hq).mul (hasProd_one_add_pow_even hq)).congr_fun fun k ↦ by
      dsimp only [f]; rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pedVal_two_mul_succ, sq]
  have hrhs : qPochhammerInf (-q) (q ^ 2) *
      (qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2)) =
      qPochhammerInf (-(q ^ 2)) (q ^ 2) / qPochhammerInf q (q ^ 2) := by
    rw [mul_left_comm, qPochhammerInf_neg_split hq, ← div_eq_mul_inv]
  exact (hasProd_pedCount hq).unique (hrhs ▸ HasProd.even_mul_odd (f := f) heven hodd)
/-- Complex specialization of `tsum_pedCount_eq_div_qPochhammerInf`. -/
theorem tsum_pedCount_eq_div_qPochhammerInf_complex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : ℂ) * q ^ n) =
      qPochhammerInf (-(q ^ 2)) (q ^ 2) / qPochhammerInf q (q ^ 2) :=
  tsum_pedCount_eq_div_qPochhammerInf hq
/-- Real specialization of `tsum_pedCount_eq_div_qPochhammerInf`. -/
theorem tsum_pedCount_eq_div_qPochhammerInf_real {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (pedCount n : ℝ) * q ^ n) =
      qPochhammerInf (-(q ^ 2)) (q ^ 2) / qPochhammerInf q (q ^ 2) :=
  tsum_pedCount_eq_div_qPochhammerInf (by rwa [Real.norm_eq_abs])

/-- Parity-quotient product $\sum \mathrm{ped}(n) q^n =
\prod_{n \in \mathbb{N}_+} \frac{1 + q^{2n}}{1 - q^{2n - 1}}$. -/
theorem tsum_pedCount_eq_tprod_even_div_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (2 * (n : ℕ))) / (1 - q ^ (2 * (n : ℕ) - 1)) := by
  rw [tsum_pedCount_eq_div_qPochhammerInf hq]
  exact div_qPochhammerInf_eq_tprod_pnat_div_odd hq (f := fun m : ℕ ↦ 1 + q ^ (2 * m))
    (hasProd_one_add_pow_even hq)
/-- Dyadic nested-product representation of $\sum_{n=0}^{\infty} \mathrm{ped}(n) q^n$. -/
theorem tsum_pedCount_eq_tprod_dyadic {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : 𝕜) * q ^ n) =
      ∏' n : ℕ+, (1 + q ^ (2 * (n : ℕ))) * ∏' k : ℕ, (1 + q ^ (2 ^ k * (2 * (n : ℕ) - 1))) := by
  rw [tsum_pedCount_eq_tprod_even_div_odd hq]
  exact tprod_congr fun n ↦ by rw [← inv_one_sub_pow_odd_eq_tprod_two_pow hq n.pos, mul_one_div]

/-- $2$-adic product $\sum \mathrm{ped}(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$. -/
theorem tsum_pedCount_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : 𝕜) * q ^ n) = ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ pedVal n :=
  tsum_eq_tprod_pnat_of_hasProd_int hasPolyWeightGrowth_pedVal hasProd_int_pedSeries hq
/-- Complex specialization of `tsum_pedCount_eq_tprod_pnat`. -/
theorem tsum_pedCount_eq_tprod_pnat_complex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : ℂ) * q ^ n) = ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ pedVal n :=
  tsum_pedCount_eq_tprod_pnat hq
/-- Real specialization of `tsum_pedCount_eq_tprod_pnat`. -/
theorem tsum_pedCount_eq_tprod_pnat_real {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (pedCount n : ℝ) * q ^ n) = ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ pedVal n :=
  tsum_pedCount_eq_tprod_pnat (by rwa [Real.norm_eq_abs])
/-- `ℕ`-indexed infinite product form of `tsum_pedCount_eq_tprod_pnat`. -/
theorem tsum_pedCount_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (pedCount n : 𝕜) * q ^ n) = ∏' k : ℕ, (1 + q ^ (k + 1)) ^ pedVal (k + 1) :=
  tsum_eq_tprod_of_hasProd_int hasPolyWeightGrowth_pedVal hasProd_int_pedSeries hq
/-- Direct $q$-Pochhammer quotient to $2$-adic product identity for $\mathrm{ped}(n)$. -/
theorem div_qPochhammerInf_ped_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    qPochhammerInf (-(q ^ 2)) (q ^ 2) / qPochhammerInf q (q ^ 2) =
      ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ pedVal n := by
  rw [← tsum_pedCount_eq_div_qPochhammerInf hq, tsum_pedCount_eq_tprod_pnat hq]

end PedAnalytic

/-- Equality between $\mathrm{ped}(n)$ and `binomialPartitionSum pedVal n`. -/
theorem pedCount_eq_binomialPartitionSum (n : ℕ) : pedCount n = binomialPartitionSum pedVal n :=
  eq_binomialPartitionSum_of_hasProd_int hasProd_int_pedSeries n
/-- Exact binomial representation of $\mathrm{ped}(n)$ over bounded multiplicity tuples. -/
theorem pedCount_eq_sum_boundedMultiplicityTuples (n : ℕ) :
    pedCount n = ∑ t ∈ boundedMultiplicityTuples pedVal n,
      ∏ k : Fin n, (pedVal (k.1 + 1)).choose (t k) := by
  rw [pedCount_eq_binomialPartitionSum, binomialPartitionSum_def]
/-- Unrestricted multiplicity-tuple binomial formula for $\mathrm{ped}(n)$. -/
theorem pedCount_eq_sum_multiplicityTuples (n : ℕ) :
    pedCount n = ∑ t ∈ multiplicityTuples n, ∏ k : Fin n, (pedVal (k.1 + 1)).choose (t k) := by
  rw [pedCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_multiplicityTuples]
/-- Partition-indexed binomial formula for $\mathrm{ped}(n)$ over all partitions of $n$. -/
theorem pedCount_eq_sum_partitions (n : ℕ) :
    pedCount n = ∑ p : Nat.Partition n,
      ∏ k ∈ Finset.Icc 1 n, (pedVal k).choose (p.parts.count k) := by
  rw [pedCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_partitions]
/-- Filtered partition-indexed binomial formula for $\mathrm{ped}(n)$. -/
theorem pedCount_eq_sum_filter_partitions (n : ℕ) :
    pedCount n = ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p ↦ ∀ k ∈ Finset.Icc 1 n, p.parts.count k ≤ pedVal k),
        ∏ k ∈ Finset.Icc 1 n, (pedVal k).choose (p.parts.count k) := by
  rw [pedCount_eq_binomialPartitionSum, binomialPartitionSum_eq_sum_filter_partitions]

/-- Sorted parts of the `pedVal`-bounded partitions of $5$. -/
theorem image_sort_parts_pedVal_five :
    ((Finset.univ : Finset (Nat.Partition 5)).filter (fun p ↦
        ∀ k ∈ Finset.Icc (1 : ℕ) 5, p.parts.count k ≤ pedVal k)).image
      (fun p ↦ p.parts.sort (· ≥ ·)) = {[5], [4, 1], [3, 2], [2, 2, 1]} := by
  rw [image_sort_parts_filter_five_eq (w := fun k ↦ if k % 2 = 0 then 2 else 1) fun k hk ↦ by
    rw [pedVal_of_pos (Finset.mem_Icc.mp hk).1]; simp only [Nat.even_iff]]; decide
/-- Exact benchmark evaluation $\mathrm{ped}(5) = 6$. -/
theorem pedCount_five : pedCount 5 = 6 := by
  rw [pedCount_eq_binomialPartitionSum,
    binomialPartitionSum_five_eq_sum_of_image image_sort_parts_pedVal_five
      (w := fun k ↦ if k % 2 = 0 then 2 else 1) fun k hk ↦ by
        rw [pedVal_of_pos (Finset.mem_Icc.mp hk).1]; simp only [Nat.even_iff]]; decide
/-- Binomial-sum evaluation of $\mathrm{ped}(5)$ from $[5]$, $[4, 1]$, $[3, 2]$, $[2, 2, 1]$. -/
theorem pedCount_five_eq_choose_sum :
    pedCount 5 = (pedVal 5).choose 1 + (pedVal 4).choose 1 * (pedVal 1).choose 1 +
      (pedVal 3).choose 1 * (pedVal 2).choose 1 + (pedVal 2).choose 2 * (pedVal 1).choose 1 := by
  have hv (k) (hk : 1 ≤ k) := pedVal_of_pos hk
  rw [pedCount_five, hv 5 (by decide), hv 4 (by decide), hv 3 (by decide),
    hv 2 (by decide), hv 1 (by decide)]; decide

end Papers.arxiv_2410_20064
