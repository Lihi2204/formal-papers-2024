module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew V. Sills, "On integer partitions and
   the Wilcoxon rank-sum statistic", arXiv:2409.05741, https://arxiv.org/abs/2409.05741, DOI:
   https://doi.org/10.1080/03610926.2024.2315297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RotheQBinomial
public import PaperLib.Statistics.Nonparametric.RankSum.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Integer Partitions and the Untied Wilcoxon Rank-Sum Statistic

Formalization of Sections 1–3.1 of Andrew V. Sills, *On integer partitions and the Wilcoxon
rank-sum statistic* (`arXiv:2409.05741`, https://arxiv.org/abs/2409.05741):

- **Wilcoxon–Mann–Whitney equivalence**: exact affine relations between
  `ProbabilityTheory.mannWhitneyU` and `ProbabilityTheory.wilcoxonRankSum` (in both sample
  directions and in both tied and untied settings: `mannWhitneyU_eq_wilcoxonRankSum_sub`,
  `mannWhitneyU_eq_sub_wilcoxonRankSum_swap`), rank-sum conservation, and pair-counting
  specialization for injective pooled samples.
- **Integer partitions and strict-partitions**: concrete enumeration of the seven partitions of `5`
  and three strict-partitions of `5`, the restricted count `p_3(5, {1, 2, 3, 4}) = 4` and strict
  count `s(5, 2, {1, 2, 3, 4}) = 2`, the Gaussian $q$-binomial generating function and
  product-quotient representation (`prod_one_sub_div_one_sub_eq_qBinom`), and MacMahon's
  staircase-shift bijection and counting identity (`strictPartitionEquivBoundedLen`,
  `strictExactLenCount_Icc_eq_boundedLenCount_of_le`).
- **Untied Wilcoxon null distribution and moments**: bijection between untied pooled sample ranks
  and `{1, ..., n₁ + n₂}` (`untiedRankEquivIcc`, also via `TauCeti.orderStatistic`), bridge from
  `ProbabilityTheory.rankSumCount` and `ProbabilityTheory.nullRankSumProb` to strict exact-length
  partitions (`nullRankSumProb_of_injective`), Euler's product, Rothe's $q$-binomial theorem
  (`rothe_qBinomial`) and its $q = 1$ binomial specialization (`rothe_qBinomial_eval_one`), full
  bivariate expansion for `(n₁, n₂) = (2, 3)` with explicit partition-sum terms and pmfs
  (`nullRankSumProb_two_three_of_injective`, `nullRankSumProb_one_four_of_injective`),
  complementary and shifted symmetry identities (`coeff_prod_one_add_sub_self`,
  `nullRankSumProb_sub_eq_of_injective`, `nullRankSumProb_add_tri_eq_of_injective`,
  `nullRankSumProb_self_symm_of_injective`), and exact first moment (`expectation_untied_eq`),
  second moment (`secondMoment_untied_eq`), and variance (`variance_untied_eq`) derived via both
  $q$-derivatives at $q = 1$ and finite-population subset averages
  (`ProbabilityTheory.nullSubsetMeasure`).

## Source correspondence

Anchored to `main.tex` (lines 74–313):

- Section 1 (`main.tex:74–131`): Wilcoxon–Mann–Whitney affine relations
  (`mannWhitneyU_eq_wilcoxonRankSum_sub`, `wilcoxonRankSum_eq_mannWhitneyU_add`,
  `mannWhitneyU_eq_sub_wilcoxonRankSum_swap`, `wilcoxonRankSum_add_swap`,
  `wilcoxonRankSum_eq_iff_mannWhitneyU_eq`, `wilcoxonRankSum_swap_eq_iff_mannWhitneyU_eq`,
  `mannWhitneyU_eq_card_lt_of_injective`).
- Section 2.1 (`main.tex:143–170`): `card_partition_five`,
  `boundedLenCount_three_five_Icc_four`, `sum_boundedLenCount_mul_pow`,
  `sum_C_boundedLenCount_mul_X_pow`, `natDegree_polyQBinom_add`,
  `qBinom_mul_prod_one_sub_eq_prod_one_sub`, `prod_one_sub_div_one_sub_eq_qBinom`.
- Section 2.2 (`main.tex:172–192`): `card_distincts_five`,
  `strictExactLenCount_five_two_Icc_four`, `strictPartitionEquivBoundedLen`,
  `strictExactLenCount_Icc_eq_boundedLenCount_of_le`, `strictExactLenCount_Icc_eq_boundedLenCount`.
- Section 3.1 (`main.tex:196–313`): `untiedRankEquivIcc`, `midrank_sort_eq_add_one_of_injective`,
  `nullRankSumProb_of_injective`, `rothe_qBinomial`, `sum_nullRankSumProb_mul_pow_of_injective`,
  `rothe_qBinomial_eval_one`, `eulerProd_five_eq_middle_and_collected`,
  `nullRankSumProb_two_three_of_injective`, `nullRankSumProb_one_four_of_injective`,
  `nullRankSumProb_sub_eq_of_injective`, `nullRankSumProb_add_tri_eq_of_injective`,
  `nullRankSumProb_self_symm_of_injective`, `expectation_untied_eq`, `secondMoment_untied_eq`,
  `variance_untied_eq`, `variance_untied_eq_variance_subsetRankSum`.

## Formalization Notes

See `README.md#formalization-notes` for the sign/index convention note in Section 1.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2409_05741

/-! ### Section 1: Mann–Whitney U and Wilcoxon Rank-Sum Equivalence -/

section Background

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Mann–Whitney `U(x, y)` expressed as `W(x, y) - |ι₁|(|ι₁| + 1)/2` for general (possibly tied)
samples. -/
theorem mannWhitneyU_eq_wilcoxonRankSum_sub (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ProbabilityTheory.mannWhitneyU x y =
      ProbabilityTheory.wilcoxonRankSum x y -
        (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 :=
  ProbabilityTheory.mannWhitneyU_eq_wilcoxonRankSum_sub x y

/-- Wilcoxon `W(x, y)` expressed as `U(x, y) + |ι₁|(|ι₁| + 1)/2` for general (possibly tied)
samples. -/
theorem wilcoxonRankSum_eq_mannWhitneyU_add (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ProbabilityTheory.wilcoxonRankSum x y =
      ProbabilityTheory.mannWhitneyU x y +
        (Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) + 1) / 2 :=
  ProbabilityTheory.wilcoxonRankSum_eq_mannWhitneyU_add x y

/-- Mann–Whitney `U(x, y)` expressed via the complementary Wilcoxon rank-sum `W(y, x)`:
`U(x, y) = |ι₁| |ι₂| + |ι₂|(|ι₂| + 1)/2 - W(y, x)`. -/
theorem mannWhitneyU_eq_sub_wilcoxonRankSum_swap (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ProbabilityTheory.mannWhitneyU x y =
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) +
        (Fintype.card ι₂ : ℝ) * ((Fintype.card ι₂ : ℝ) + 1) / 2 -
        ProbabilityTheory.wilcoxonRankSum y x :=
  ProbabilityTheory.mannWhitneyU_eq_sub_wilcoxonRankSum_swap x y

/-- Total rank-sum conservation across the two samples:
`W(x, y) + W(y, x) = (|ι₁| + |ι₂|)(|ι₁| + |ι₂| + 1)/2`. -/
theorem wilcoxonRankSum_add_swap (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    ProbabilityTheory.wilcoxonRankSum x y + ProbabilityTheory.wilcoxonRankSum y x =
      ((Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ)) *
        ((Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ) + 1) / 2 :=
  ProbabilityTheory.wilcoxonRankSum_add_swap x y

/-- Equivalence between `W(x, y)` and `U(x, y)` at fixed sample sizes: equality of Wilcoxon
rank-sums holds if and only if equality of Mann–Whitney `U`-statistics holds. -/
theorem wilcoxonRankSum_eq_iff_mannWhitneyU_eq {ι₁' ι₂' : Type*} [Fintype ι₁'] [Fintype ι₂']
    (h1 : Fintype.card ι₁ = Fintype.card ι₁') (x₁ : ι₁ → ℝ) (y₁ : ι₂ → ℝ)
    (x₂ : ι₁' → ℝ) (y₂ : ι₂' → ℝ) :
    ProbabilityTheory.wilcoxonRankSum x₁ y₁ = ProbabilityTheory.wilcoxonRankSum x₂ y₂ ↔
      ProbabilityTheory.mannWhitneyU x₁ y₁ = ProbabilityTheory.mannWhitneyU x₂ y₂ := by
  rw [wilcoxonRankSum_eq_mannWhitneyU_add, wilcoxonRankSum_eq_mannWhitneyU_add, h1]
  constructor <;> intro h <;> linarith

/-- Equivalence between `W(y, x)` and `U(x, y)` at fixed sample sizes: equality of complementary
Wilcoxon rank-sums holds if and only if equality of Mann–Whitney `U`-statistics holds. -/
theorem wilcoxonRankSum_swap_eq_iff_mannWhitneyU_eq {ι₁' ι₂' : Type*} [Fintype ι₁'] [Fintype ι₂']
    (h1 : Fintype.card ι₁ = Fintype.card ι₁') (h2 : Fintype.card ι₂ = Fintype.card ι₂')
    (x₁ : ι₁ → ℝ) (y₁ : ι₂ → ℝ) (x₂ : ι₁' → ℝ) (y₂ : ι₂' → ℝ) :
    ProbabilityTheory.wilcoxonRankSum y₁ x₁ = ProbabilityTheory.wilcoxonRankSum y₂ x₂ ↔
      ProbabilityTheory.mannWhitneyU x₁ y₁ = ProbabilityTheory.mannWhitneyU x₂ y₂ := by
  have he1 : ProbabilityTheory.mannWhitneyU x₁ y₁ =
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) +
        (Fintype.card ι₂ : ℝ) * ((Fintype.card ι₂ : ℝ) + 1) / 2 -
        ProbabilityTheory.wilcoxonRankSum y₁ x₁ :=
    mannWhitneyU_eq_sub_wilcoxonRankSum_swap x₁ y₁
  have he2 : ProbabilityTheory.mannWhitneyU x₂ y₂ =
      (Fintype.card ι₁' : ℝ) * (Fintype.card ι₂' : ℝ) +
        (Fintype.card ι₂' : ℝ) * ((Fintype.card ι₂' : ℝ) + 1) / 2 -
        ProbabilityTheory.wilcoxonRankSum y₂ x₂ :=
    mannWhitneyU_eq_sub_wilcoxonRankSum_swap x₂ y₂
  rw [h1, h2] at he1
  constructor <;> intro h <;> linarith

/-- In the untied setting (`Function.Injective (Sum.elim x y)`), `mannWhitneyU x y` counts pairs
`(i, j)` with `y j < x i`. -/
theorem mannWhitneyU_eq_card_lt_of_injective {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hxy : Function.Injective (Sum.elim x y)) :
    ProbabilityTheory.mannWhitneyU x y =
      ((Finset.univ.filter fun p : ι₁ × ι₂ ↦ y p.2 < x p.1).card : ℝ) := by
  classical
  rw [ProbabilityTheory.mannWhitneyU_def, Finset.card_filter, Nat.cast_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hne : x p.1 ≠ y p.2 := fun heq ↦ Sum.inl_ne_inr (hxy heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ProbabilityTheory.rocIndicator_of_gt hlt, ite_eq_right (not_lt.mpr hlt.le), Nat.cast_zero]
  · rw [ProbabilityTheory.rocIndicator_of_lt hgt, ite_eq_left hgt, Nat.cast_one]

end Background

/-! ### Section 2.1: Integer Partitions and Gaussian $q$-Binomial Generating Functions -/

section IntegerPartitions

private lemma list_of_sum_five (L : List ℕ) (hpos : ∀ a ∈ L, 0 < a)
    (hanti : L.Pairwise (· ≥ ·)) (hsum : L.sum = 5) :
    L ∈ ([[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]] :
      List (List ℕ)) := by
  rcases L with _ | ⟨a, L₁⟩
  · simp at hsum
  have ha : 0 < a := hpos a (by simp)
  rcases L₁ with _ | ⟨b, L₂⟩
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    subst hsum; simp
  have hb : 0 < b := hpos b (by simp)
  have hab : a ≥ b := (List.pairwise_cons.mp hanti).1 b (by simp)
  rcases L₂ with _ | ⟨c, L₃⟩
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have h41 : (a = 4 ∧ b = 1) ∨ (a = 3 ∧ b = 2) := by omega
    rcases h41 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hc : 0 < c := hpos c (by simp)
  have hbc : b ≥ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hanti).2).1 c (by simp)
  rcases L₃ with _ | ⟨d, L₄⟩
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have h311 : (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 1) := by omega
    rcases h311 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  have hd : 0 < d := hpos d (by simp)
  have hcd : c ≥ d :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hanti).2).2).1 d
      (by simp)
  rcases L₄ with _ | ⟨e, L₅⟩
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    simp
  have he : 0 < e := hpos e (by simp)
  have hde : d ≥ e :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hanti).2).2).2).1 e (by simp)
  rcases L₅ with _ | ⟨f, L₆⟩
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
    simp
  have hf : 0 < f := hpos f (by simp)
  simp only [List.sum_cons] at hsum
  omega

private def part5_5 : Nat.Partition 5 := ⟨↑[5], by simp, by simp⟩
private def part5_41 : Nat.Partition 5 := ⟨↑[4, 1], by simp, by simp⟩
private def part5_32 : Nat.Partition 5 := ⟨↑[3, 2], by simp, by simp⟩
private def part5_311 : Nat.Partition 5 := ⟨↑[3, 1, 1], by simp, by simp⟩
private def part5_221 : Nat.Partition 5 := ⟨↑[2, 2, 1], by simp, by simp⟩
private def part5_2111 : Nat.Partition 5 := ⟨↑[2, 1, 1, 1], by simp, by simp⟩
private def part5_11111 : Nat.Partition 5 := ⟨↑[1, 1, 1, 1, 1], by simp, by simp⟩

private lemma univ_partition_five_eq :
    (Finset.univ : Finset (Nat.Partition 5)) =
      {part5_11111, part5_2111, part5_221, part5_311, part5_41, part5_32, part5_5} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hmem := list_of_sum_five (p.parts.sort (· ≥ ·))
    (fun a ha ↦ p.parts_pos ((Multiset.mem_sort _).mp ha))
    (Multiset.pairwise_sort p.parts (· ≥ ·)) p.sum_sort_parts
  have hsort : p.parts = ↑(p.parts.sort (· ≥ ·)) := (Multiset.sort_eq p.parts (· ≥ ·)).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · right; right; right; right; right; right; exact Nat.Partition.ext (by rw [hsort, h]; rfl)
  · right; right; right; right; left; exact Nat.Partition.ext (by rw [hsort, h]; rfl)
  · right; right; right; right; right; left; exact Nat.Partition.ext (by rw [hsort, h]; rfl)
  · right; right; right; left; exact Nat.Partition.ext (by rw [hsort, h]; rfl)
  · right; right; left; exact Nat.Partition.ext (by rw [hsort, h]; rfl)
  · right; left; exact Nat.Partition.ext (by rw [hsort, h]; rfl)
  · left; exact Nat.Partition.ext (by rw [hsort, h]; rfl)

/-- Explicit enumeration of the seven partitions of `5`:
`(1,1,1,1,1)`, `(1,1,1,2)`, `(1,1,3)`, `(1,2,2)`, `(1,4)`, `(2,3)`, `(5)`. -/
theorem card_partition_five :
    Fintype.card (Nat.Partition 5) = 7 ∧
      ∀ p : Nat.Partition 5,
        p.parts ∈ ([↑[1, 1, 1, 1, 1], ↑[2, 1, 1, 1], ↑[2, 2, 1], ↑[3, 1, 1],
          ↑[4, 1], ↑[3, 2], ↑[5]] : List (Multiset ℕ)) := by
  have hcard : Fintype.card (Nat.Partition 5) = 7 := by
    rw [← Finset.card_univ, univ_partition_five_eq]
    decide
  refine ⟨hcard, fun p ↦ ?_⟩
  have hp : p ∈ ({part5_11111, part5_2111, part5_221, part5_311, part5_41, part5_32, part5_5} :
      Finset (Nat.Partition 5)) := univ_partition_five_eq ▸ Finset.mem_univ p
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [part5_11111, part5_2111, part5_221, part5_311, part5_41, part5_32, part5_5]

/-- Restricted partition count `p_3(5, {1, 2, 3, 4}) = 4`. -/
theorem boundedLenCount_three_five_Icc_four :
    Nat.Partition.boundedLenCount 3 5 (Set.Icc 1 4) = 4 :=
  QAnalogue.boundedLenCount_three_five_Icc_four

/-- Ordinary generating function for bounded-length partitions into at most `ℓ` parts from
`{1, ..., m}` in any semiring `A`:
`∑ w ∈ Finset.range (ℓ * m + 1), p_ℓ(w, {1, ..., m}) q^w = qBinom q (m + ℓ) ℓ`. -/
theorem sum_boundedLenCount_mul_pow {A : Type*} [Semiring A] (q : A) (ℓ m : ℕ) :
    ∑ w ∈ Finset.range (ℓ * m + 1),
        (Nat.Partition.boundedLenCount ℓ w (Set.Icc 1 m) : A) * q ^ w =
      QAnalogue.qBinom q (m + ℓ) ℓ :=
  QAnalogue.sum_boundedLenCount_mul_pow q ℓ m

/-- Polynomial generating function for bounded-length partitions in `A[X]` over any semiring `A`:
`∑ w ∈ Finset.range (ℓ * m + 1), C (p_ℓ(w, {1, ..., m})) * X^w = polyQBinom A (m + ℓ) ℓ`. -/
theorem sum_C_boundedLenCount_mul_X_pow (A : Type*) [Semiring A] (ℓ m : ℕ) :
    ∑ w ∈ Finset.range (ℓ * m + 1),
        Polynomial.C (Nat.Partition.boundedLenCount ℓ w (Set.Icc 1 m) : A) *
          (Polynomial.X : A[X]) ^ w =
      QAnalogue.polyQBinom A (m + ℓ) ℓ :=
  QAnalogue.sum_C_boundedLenCount_mul_X_pow A ℓ m

/-- Over a nontrivial semiring `A`, `polyQBinom A (m + ℓ) ℓ` has exact degree `ℓ * m`. -/
theorem natDegree_polyQBinom_add (A : Type*) [Semiring A] [Nontrivial A] (ℓ m : ℕ) :
    (QAnalogue.polyQBinom A (m + ℓ) ℓ).natDegree = ℓ * m := by
  have hle : (QAnalogue.polyQBinom A (m + ℓ) ℓ).natDegree ≤ ℓ * m := by
    rw [← sum_C_boundedLenCount_mul_X_pow A ℓ m]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun w hw ↦ ?_
    rw [Finset.mem_range] at hw
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have htop : (QAnalogue.polyQBinom A (m + ℓ) ℓ).coeff (ℓ * m) ≠ 0 := by
    have hcnt : Nat.Partition.boundedLenCount ℓ (ℓ * m) (Set.Icc 1 m) = 1 := by
      simpa using Nat.Partition.boundedLenCount_Icc_sub (Nat.zero_le (ℓ * m))
    rw [QAnalogue.coeff_polyQBinom, hcnt, Nat.cast_one]
    exact one_ne_zero
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero htop)

private lemma qFactorial_add_eq_prod_Icc {A : Type*} [CommSemiring A] (q : A) (m ℓ : ℕ) :
    QAnalogue.qFactorial q (m + ℓ) =
      (∏ i ∈ Finset.Icc 1 ℓ, QAnalogue.qInt q (m + i)) * QAnalogue.qFactorial q m := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Nat.add_succ, QAnalogue.qFactorial_succ, Finset.prod_Icc_succ_top (Nat.succ_pos ℓ), ih,
      Nat.add_assoc]
    ring

private lemma qBinom_mul_qFactorial_eq_prod_Icc {A : Type*} [CommSemiring A] (q : A) (m ℓ : ℕ) :
    QAnalogue.qBinom q (m + ℓ) ℓ * QAnalogue.qFactorial q ℓ =
      ∏ i ∈ Finset.Icc 1 ℓ, QAnalogue.qInt q (m + i) := by
  have hZ : QAnalogue.polyQBinom ℤ (m + ℓ) ℓ * QAnalogue.polyQFactorial ℤ ℓ =
      ∏ i ∈ Finset.Icc 1 ℓ, QAnalogue.polyQInt ℤ (m + i) := by
    apply (QAnalogue.isRegular_polyQFactorial ℤ m).right
    have hmul := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : ℤ[X])
      (Nat.le_add_left ℓ m)
    rw [Nat.add_sub_cancel] at hmul
    rw [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def, QAnalogue.polyQFactorial_def]
    simp only [QAnalogue.polyQInt_def]
    rw [hmul, ← qFactorial_add_eq_prod_Icc (Polynomial.X : ℤ[X]) m ℓ]
  have hN : QAnalogue.polyQBinom ℕ (m + ℓ) ℓ * QAnalogue.polyQFactorial ℕ ℓ =
      ∏ i ∈ Finset.Icc 1 ℓ, QAnalogue.polyQInt ℕ (m + i) := by
    refine Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    simpa [Polynomial.map_mul, Polynomial.map_prod, QAnalogue.map_polyQBinom,
      QAnalogue.map_polyQFactorial, QAnalogue.map_polyQInt] using hZ
  have h := congrArg (Polynomial.aeval q) hN
  simpa only [map_mul, map_prod, QAnalogue.aeval_polyQBinom, QAnalogue.aeval_polyQFactorial,
    QAnalogue.aeval_polyQInt] using h

/-- Denominator-cleared product representation of Gaussian $q$-binomial coefficients in any
commutative ring `A`:
`qBinom q (m + ℓ) ℓ * ∏ i ∈ Finset.Icc 1 ℓ, (1 - q ^ i) = ∏ i ∈ Finset.Icc 1 ℓ, (1 - q ^ (m + i))`.
-/
theorem qBinom_mul_prod_one_sub_eq_prod_one_sub {A : Type*} [CommRing A] (q : A) (m ℓ : ℕ) :
    QAnalogue.qBinom q (m + ℓ) ℓ * ∏ i ∈ Finset.Icc 1 ℓ, (1 - q ^ i) =
      ∏ i ∈ Finset.Icc 1 ℓ, (1 - q ^ (m + i)) := by
  have hbase := congrArg ((1 - q) ^ ℓ * ·) (qBinom_mul_qFactorial_eq_prod_Icc q m ℓ)
  have hcard : (Finset.Icc 1 ℓ).card = ℓ := by simp
  have hpow : (1 - q) ^ ℓ = ∏ _i ∈ Finset.Icc 1 ℓ, (1 - q) := by
    rw [Finset.prod_const, hcard]
  have hL : (1 - q) ^ ℓ * (QAnalogue.qBinom q (m + ℓ) ℓ * QAnalogue.qFactorial q ℓ) =
      QAnalogue.qBinom q (m + ℓ) ℓ * ∏ i ∈ Finset.Icc 1 ℓ, (1 - q ^ i) := by
    rw [mul_left_comm, QAnalogue.qFactorial_eq_prod_Icc, hpow, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ QAnalogue.one_sub_mul_qInt q i
  have hR : (1 - q) ^ ℓ * ∏ i ∈ Finset.Icc 1 ℓ, QAnalogue.qInt q (m + i) =
      ∏ i ∈ Finset.Icc 1 ℓ, (1 - q ^ (m + i)) := by
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ QAnalogue.one_sub_mul_qInt q (m + i)
  rw [hL, hR] at hbase
  exact hbase

/-- Product-fraction representation of `QAnalogue.qBinom` over any field `K` whenever
`q ^ i ≠ 1` for all `i ∈ Finset.Icc 1 ℓ`:
`∏ i ∈ Finset.Icc 1 ℓ, (1 - q ^ (m + i)) / (1 - q ^ i) = qBinom q (m + ℓ) ℓ`. -/
theorem prod_one_sub_div_one_sub_eq_qBinom {K : Type*} [Field K] {q : K} {m ℓ : ℕ}
    (hq : ∀ i ∈ Finset.Icc 1 ℓ, q ^ i ≠ 1) :
    ∏ i ∈ Finset.Icc 1 ℓ, (1 - q ^ (m + i)) / (1 - q ^ i) = QAnalogue.qBinom q (m + ℓ) ℓ := by
  have hne : ∏ i ∈ Finset.Icc 1 ℓ, (1 - q ^ i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    exact sub_ne_zero.mpr (Ne.symm (hq i hi))
  rw [Finset.prod_div_distrib, div_eq_iff hne]
  exact (qBinom_mul_prod_one_sub_eq_prod_one_sub q m ℓ).symm

end IntegerPartitions

/-! ### Section 2.2: Strict-Partitions and MacMahon's Staircase-Shift Bijection -/

section StrictPartitions

/-- Concrete strict-partition enumeration of `5`: there are three strict-partitions of `5`, namely
`(1, 4)`, `(2, 3)`, and `(5)`. -/
theorem card_distincts_five :
    (Nat.Partition.distincts 5).card = 3 ∧
      ∀ p : Nat.Partition 5,
        p ∈ Nat.Partition.distincts 5 ↔
          p.parts ∈ ([↑[4, 1], ↑[3, 2], ↑[5]] : List (Multiset ℕ)) := by
  have hset : Nat.Partition.distincts 5 = {part5_41, part5_32, part5_5} := by
    ext p
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp : p ∈ ({part5_11111, part5_2111, part5_221, part5_311, part5_41, part5_32, part5_5} :
        Finset (Nat.Partition 5)) := by rw [← univ_partition_five_eq]; exact Finset.mem_univ p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨by rw [hset]; decide, fun p ↦ ?_⟩
  rw [hset]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp [part5_41, part5_32, part5_5]
  · intro hp
    have hmem : p ∈ ({part5_11111, part5_2111, part5_221, part5_311, part5_41, part5_32, part5_5} :
        Finset (Nat.Partition 5)) := by rw [← univ_partition_five_eq]; exact Finset.mem_univ p
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        exact absurd hp (by decide)

/-- Concrete strict exact-length partition count `s(5, 2, {1, 2, 3, 4}) = 2`. -/
theorem strictExactLenCount_five_two_Icc_four :
    Nat.Partition.strictExactLenCount 5 2 (Set.Icc 1 4) = 2 :=
  QAnalogue.strictExactLenCount_five_two_Icc_four

/-- MacMahon's staircase-shift bijection between strict partitions of `w` into `ℓ` parts in
`{1, ..., m}` and partitions of `w - ℓ(ℓ + 1)/2` into at most `ℓ` parts in `{1, ..., m - ℓ}` when
`ℓ ≤ m` and `ℓ(ℓ + 1)/2 ≤ w`. -/
def strictPartitionEquivBoundedLen (w ℓ m : ℕ) (hℓm : ℓ ≤ m) (hw : ℓ * (ℓ + 1) / 2 ≤ w) :
    {p : Nat.Partition w // p.parts.Nodup ∧ p.parts.card = ℓ ∧ ∀ a ∈ p.parts, a ∈ Set.Icc 1 m} ≃
      {q : Nat.Partition (w - ℓ * (ℓ + 1) / 2) //
        q.parts.card ≤ ℓ ∧ ∀ b ∈ q.parts, b ∈ Set.Icc 1 (m - ℓ)} :=
  Nat.Partition.strictPartitionEquivBoundedLen w ℓ m hℓm hw

/-- Unfolding formula for `strictPartitionEquivBoundedLen`. -/
lemma strictPartitionEquivBoundedLen_def (w ℓ m : ℕ) (hℓm : ℓ ≤ m) (hw : ℓ * (ℓ + 1) / 2 ≤ w) :
    strictPartitionEquivBoundedLen w ℓ m hℓm hw =
      Nat.Partition.strictPartitionEquivBoundedLen w ℓ m hℓm hw := rfl

/-- Conditional MacMahon staircase-shift counting identity: when `ℓ ≤ m` and `ℓ(ℓ + 1)/2 ≤ w`,
`s(w, ℓ, {1, ..., m}) = p_ℓ(w - ℓ(ℓ + 1)/2, {1, ..., m - ℓ})`. -/
theorem strictExactLenCount_Icc_eq_boundedLenCount_of_le (w ℓ m : ℕ) (hℓm : ℓ ≤ m)
    (hw : ℓ * (ℓ + 1) / 2 ≤ w) :
    Nat.Partition.strictExactLenCount w ℓ (Set.Icc 1 m) =
      Nat.Partition.boundedLenCount ℓ (w - ℓ * (ℓ + 1) / 2) (Set.Icc 1 (m - ℓ)) :=
  Nat.Partition.strictExactLenCount_Icc_eq_boundedLenCount_of_le w ℓ m hℓm hw

/-- Unconditional staircase-shift counting identity across all `w, ℓ, m : ℕ`. -/
theorem strictExactLenCount_Icc_eq_boundedLenCount (w ℓ m : ℕ) :
    Nat.Partition.strictExactLenCount w ℓ (Set.Icc 1 m) =
      if ℓ ≤ m ∧ ℓ * (ℓ + 1) / 2 ≤ w then
        Nat.Partition.boundedLenCount ℓ (w - ℓ * (ℓ + 1) / 2) (Set.Icc 1 (m - ℓ))
      else 0 :=
  Nat.Partition.strictExactLenCount_Icc_eq_boundedLenCount w ℓ m

end StrictPartitions

/-! ### Section 3.1: Untied Wilcoxon Null Distribution, Generating Functions, and Moments -/

section UntiedRankSum

/-- For an untied pooled sample `z : ι → ℝ`, the 1-based rank function
`i ↦ #{j | z j < z i} + 1` gives an explicit bijection `ι ≃ Finset.Icc 1 (Fintype.card ι)`. -/
noncomputable def untiedRankEquivIcc {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) :
    ι ≃ Finset.Icc 1 (Fintype.card ι) := by
  classical
  let r : ι → ℕ := fun i ↦ (Finset.univ.filter fun j : ι ↦ z j < z i).card + 1
  have hr_mem : ∀ i : ι, r i ∈ Finset.Icc 1 (Fintype.card ι) := fun i ↦ by
    rw [Finset.mem_Icc]
    refine ⟨Nat.succ_pos _, ?_⟩
    have hi : i ∉ Finset.univ.filter fun j : ι ↦ z j < z i := by simp
    have hss : (Finset.univ.filter fun j : ι ↦ z j < z i) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun h ↦ hi (h.symm ▸ Finset.mem_univ i)⟩
    have hlt : (Finset.univ.filter fun j : ι ↦ z j < z i).card < Fintype.card ι := by
      simpa [Finset.card_univ] using Finset.card_lt_card hss
    exact hlt
  let f : ι → Finset.Icc 1 (Fintype.card ι) := fun i ↦ ⟨r i, hr_mem i⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hmt : ProbabilityTheory.midrankTwo z i = ProbabilityTheory.midrankTwo z j := by
      rw [ProbabilityTheory.midrankTwo_eq_two_mul_add_two_of_injective hz,
        ProbabilityTheory.midrankTwo_eq_two_mul_add_two_of_injective hz]
      exact congrArg (fun k ↦ 2 * k) (congrArg Subtype.val hij)
    exact hz ((ProbabilityTheory.midrankTwo_eq_iff_eq z i j).mp hmt)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)

/-- Unfolding formula for `untiedRankEquivIcc`: its `ℕ`-value at `i` is
`#{j | z j < z i} + 1`. -/
@[simp]
theorem untiedRankEquivIcc_apply_coe {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) (i : ι) :
    ((untiedRankEquivIcc hz i : Finset.Icc 1 (Fintype.card ι)) : ℕ) =
      (Finset.univ.filter fun j : ι ↦ z j < z i).card + 1 := rfl

/-- `untiedRankEquivIcc` strictly preserves the sample ordering: rank of `i` is below rank of `j`
if and only if `z i < z j`. -/
theorem untiedRankEquivIcc_lt_iff {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) (i j : ι) :
    ((untiedRankEquivIcc hz i : Finset.Icc 1 (Fintype.card ι)) : ℕ) <
        ((untiedRankEquivIcc hz j : Finset.Icc 1 (Fintype.card ι)) : ℕ) ↔
      z i < z j := by
  classical
  rw [untiedRankEquivIcc_apply_coe, untiedRankEquivIcc_apply_coe, add_lt_add_iff_right]
  constructor
  · intro hlt
    by_contra hle
    have hsub : (Finset.univ.filter fun u : ι ↦ z u < z j) ⊆
        (Finset.univ.filter fun u : ι ↦ z u < z i) := fun u hu ↦ by
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ u, lt_of_lt_of_le hu.2 (not_lt.mp hle)⟩
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
  · intro hij
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩)
    · rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ u, lt_trans hu.2 hij⟩
    · have hi : i ∈ Finset.univ.filter fun u : ι ↦ z u < z j := by simp [hij]
      rw [← heq] at hi
      simp at hi

/-- For an untied pooled sample `z : ι → ℝ`, `midrank z i` equals `(untiedRankEquivIcc hz i : ℝ)`.
-/
theorem midrank_eq_untiedRankEquivIcc {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) (i : ι) :
    ProbabilityTheory.midrank z i =
      (((untiedRankEquivIcc hz i : Finset.Icc 1 (Fintype.card ι)) : ℕ) : ℝ) := by
  rw [ProbabilityTheory.midrank_eq_add_one_of_injective hz, untiedRankEquivIcc_apply_coe]
  push_cast; rfl

/-- For an untied tuple `z : Fin N → ℝ`, sorting produces strictly increasing order statistics and
assigns ranks `1, 2, ..., N`. -/
theorem midrank_sort_eq_add_one_of_injective {N : ℕ} {z : Fin N → ℝ} (hz : Function.Injective z)
    (k : Fin N) :
    StrictMono (fun j : Fin N ↦ TauCeti.orderStatistic j z) ∧
      ProbabilityTheory.midrank z (Tuple.sort z k) = (k.1 : ℝ) + 1 := by
  have hstrict : StrictMono (fun j : Fin N ↦ TauCeti.orderStatistic j z) := by
    intro a b hab
    dsimp only
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact lt_of_le_of_ne (Tuple.monotone_sort z hab.le)
      (fun h ↦ hab.ne ((Tuple.sort z).injective (hz h)))
  refine ⟨hstrict, ?_⟩
  rw [ProbabilityTheory.midrank_eq_add_one_of_injective hz]
  have hflt : (Finset.univ.filter fun j : Fin N ↦ z j < z (Tuple.sort z k)).card = k.1 := by
    have hbij : (Finset.univ.filter fun j : Fin N ↦ z j < z (Tuple.sort z k)).card =
        (Finset.univ.filter fun m : Fin N ↦ z (Tuple.sort z m) < z (Tuple.sort z k)).card :=
      Finset.card_equiv (Tuple.sort z).symm fun j ↦ by simp
    have heq : (Finset.univ.filter fun m : Fin N ↦ z (Tuple.sort z m) < z (Tuple.sort z k)) =
        Finset.Iio k := by
      ext m
      have hm : z (Tuple.sort z m) < z (Tuple.sort z k) ↔ m < k := by
        simpa [TauCeti.orderStatistic_def] using hstrict.lt_iff_lt (a := m) (b := k)
      simp [hm]
    rw [hbij, heq, Fin.card_Iio]
  rw [hflt]

private lemma subsetRankSum_eq_sum_untiedRankEquivIcc {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) (s : Finset ι) :
    ProbabilityTheory.subsetRankSum z s =
      ((∑ i ∈ s, ((untiedRankEquivIcc hz i : Finset.Icc 1 (Fintype.card ι)) : ℕ) : ℕ) : ℝ) := by
  rw [ProbabilityTheory.subsetRankSum_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ midrank_eq_untiedRankEquivIcc hz i

/-- Integer rank-sum count bridge: for any injective pooled sample `z : ι → ℝ` with
`Fintype.card ι = n₁ + n₂` and any `w : ℕ`, `rankSumCount (w : ℝ) n₁ z` equals the strict
exact-length partition count `s(w, n₁, {1, ..., n₁ + n₂})`. -/
theorem rankSumCount_natCast_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (w : ℕ) :
    ProbabilityTheory.rankSumCount (w : ℝ) n₁ z =
      Nat.Partition.strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) := by
  classical
  let emb : ι ↪ ℕ :=
    (untiedRankEquivIcc hz).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hemb_val : ∀ i : ι, emb i =
      ((untiedRankEquivIcc hz i : Finset.Icc 1 (Fintype.card ι)) : ℕ) := fun _ ↦ rfl
  have hemb_mem : ∀ i : ι, emb i ∈ Finset.Icc 1 (n₁ + n₂) := fun i ↦ by
    rw [hemb_val, ← hcard]
    exact (untiedRankEquivIcc hz i).2
  have hIcc_pos : ∀ k ∈ Finset.Icc 1 (n₁ + n₂), 0 < k := fun k hk ↦ (Finset.mem_Icc.mp hk).1
  rw [ProbabilityTheory.rankSumCount_def, ← Finset.coe_Icc 1 (n₁ + n₂),
    Nat.Partition.strictExactLenCount_finset_eq_card_filter w n₁ hIcc_pos]
  refine Finset.card_bij (fun s _ ↦ s.map emb) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
    (fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs ⊢
    refine ⟨⟨fun k hk ↦ ?_, by rw [Finset.card_map, hs.1]⟩, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
      exact hemb_mem i
    · have hsum : (∑ i ∈ s, emb i : ℝ) = (w : ℝ) := by
        simpa [Nat.cast_sum, hemb_val, subsetRankSum_eq_sum_untiedRankEquivIcc hz] using hs.2
      rw [Finset.sum_map]
      exact_mod_cast hsum
  · exact Finset.map_injective emb h
  · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    let f_inv : Finset.Icc 1 (n₁ + n₂) ↪ ι :=
      ⟨fun k ↦ (untiedRankEquivIcc hz).symm ⟨k.1,
          Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp k.2; omega)⟩,
        fun a b hab ↦ by
          have hab' := (untiedRankEquivIcc hz).symm.injective hab
          exact Subtype.ext
            (congrArg (fun x : Finset.Icc 1 (Fintype.card ι) ↦ (x : ℕ)) hab')⟩
    let T_sub : Finset (Finset.Icc 1 (n₁ + n₂)) := T.subtype (· ∈ Finset.Icc 1 (n₁ + n₂))
    refine ⟨T_sub.map f_inv, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hT_sub_card : T_sub.card = n₁ := by
        rw [Finset.card_subtype, Finset.filter_eq_self.mpr (fun k hk ↦ hT.1.1 hk), hT.1.2]
      have hmap_back : (T_sub.map f_inv).map emb = T := by
        ext k
        simp only [Finset.mem_map, T_sub, Finset.mem_subtype, f_inv, emb,
          Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          have hmem : a.1 ∈ Finset.Icc 1 (Fintype.card ι) :=
            Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp a.2; omega)
          change (((untiedRankEquivIcc hz) ((untiedRankEquivIcc hz).symm
            ⟨a.1, hmem⟩) : Finset.Icc 1 (Fintype.card ι)) : ℕ) ∈ T
          simp [ha]
        · intro hk
          have hmem : k ∈ Finset.Icc 1 (Fintype.card ι) :=
            Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp (hT.1.1 hk); omega)
          refine ⟨(untiedRankEquivIcc hz).symm ⟨k, hmem⟩, ⟨⟨k, hT.1.1 hk⟩, hk, rfl⟩, ?_⟩
          change (((untiedRankEquivIcc hz) ((untiedRankEquivIcc hz).symm
            ⟨k, hmem⟩) : Finset.Icc 1 (Fintype.card ι)) : ℕ) = k
          simp
      refine ⟨by rw [Finset.card_map, hT_sub_card], ?_⟩
      have hsum_nat : ∑ i ∈ T_sub.map f_inv, emb i = w := by
        calc ∑ i ∈ T_sub.map f_inv, emb i
            = ∑ k ∈ (T_sub.map f_inv).map emb, k := (Finset.sum_map _ emb id).symm
          _ = ∑ k ∈ T, k := by rw [hmap_back]
          _ = w := hT.2
      rw [subsetRankSum_eq_sum_untiedRankEquivIcc hz]
      exact_mod_cast hsum_nat
    · ext k
      simp only [Finset.mem_map, T_sub, Finset.mem_subtype, f_inv, emb,
        Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have hmem : a.1 ∈ Finset.Icc 1 (Fintype.card ι) :=
          Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp a.2; omega)
        change (((untiedRankEquivIcc hz) ((untiedRankEquivIcc hz).symm
          ⟨a.1, hmem⟩) : Finset.Icc 1 (Fintype.card ι)) : ℕ) ∈ T
        simp [ha]
      · intro hk
        have hmem : k ∈ Finset.Icc 1 (Fintype.card ι) :=
          Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp (hT.1.1 hk); omega)
        refine ⟨(untiedRankEquivIcc hz).symm ⟨k, hmem⟩, ⟨⟨k, hT.1.1 hk⟩, hk, rfl⟩, ?_⟩
        change (((untiedRankEquivIcc hz) ((untiedRankEquivIcc hz).symm
          ⟨k, hmem⟩) : Finset.Icc 1 (Fintype.card ι)) : ℕ) = k
        simp

/-- Non-integer vanishing of `rankSumCount` for an untied pooled sample `z : ι → ℝ`. -/
theorem rankSumCount_eq_zero_of_not_nat_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {w : ℝ} (hw : ∀ k : ℕ, w ≠ (k : ℝ)) (n₁ : ℕ) :
    ProbabilityTheory.rankSumCount w n₁ z = 0 := by
  classical
  rw [ProbabilityTheory.rankSumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hsum
  rw [subsetRankSum_eq_sum_untiedRankEquivIcc hz] at hsum
  exact hw _ hsum.symm

/-- Complete bridge from `ProbabilityTheory.rankSumCount` of an untied sample `z : ι → ℝ` with
`Fintype.card ι = n₁ + n₂` to `Nat.Partition.strictExactLenCount` over `{1, ..., n₁ + n₂}`. -/
theorem rankSumCount_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (w : ℝ) :
    ProbabilityTheory.rankSumCount w n₁ z =
      if w = (Nat.floor w : ℝ) then
        Nat.Partition.strictExactLenCount (Nat.floor w) n₁ (Set.Icc 1 (n₁ + n₂))
      else 0 := by
  split_ifs with h
  · nth_rw 1 [h]
    exact rankSumCount_natCast_of_injective hz hcard (Nat.floor w)
  · exact rankSumCount_eq_zero_of_not_nat_of_injective hz (fun k hk ↦ by
      apply h; rw [hk, Nat.floor_natCast]) n₁

/-- Upper-bound vanishing for `strictExactLenCount` on `{1, ..., n₁ + n₂}`: if
`n₁ * (n₁ + 2 * n₂ + 1) / 2 < w`, then `s(w, n₁, {1, ..., n₁ + n₂}) = 0`. -/
theorem strictExactLenCount_Icc_eq_zero_of_max_lt {n₁ n₂ w : ℕ}
    (hw : n₁ * (n₁ + 2 * n₂ + 1) / 2 < w) :
    Nat.Partition.strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) = 0 := by
  have hdvd : 2 ∣ n₁ * (n₁ + 1) := (Nat.even_mul_succ_self n₁).two_dvd
  have hmul : 2 * (n₁ * n₂ + n₁ * (n₁ + 1) / 2) = n₁ * (n₁ + 2 * n₂ + 1) := by
    rw [mul_add, Nat.mul_div_cancel' hdvd]; ring
  have hmax : n₁ * n₂ + n₁ * (n₁ + 1) / 2 = n₁ * (n₁ + 2 * n₂ + 1) / 2 := by omega
  rw [Nat.Partition.strictExactLenCount_Icc_eq_boundedLenCount,
    ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]
  exact Nat.Partition.boundedLenCount_eq_zero_of_mul_lt Set.Subset.rfl (by omega)

/-- Exact null pmf on integer support for an untied pooled sample `z : ι → ℝ` with
`Fintype.card ι = n₁ + n₂`:
`P(W = w) = s(w, n₁, {1, ..., n₁ + n₂}) / choose (n₁ + n₂) n₁`. -/
theorem nullRankSumProb_natCast_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (w : ℕ) :
    ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
      (Nat.Partition.strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) : ℝ) /
        ((n₁ + n₂).choose n₁ : ℝ) := by
  rw [ProbabilityTheory.nullRankSumProb_def, hcard, rankSumCount_natCast_of_injective hz hcard w]

/-- Vanishing of the untied null pmf outside the integer interval
`[n₁(n₁ + 1)/2, n₁(n₁ + 2n₂ + 1)/2]`. -/
theorem nullRankSumProb_eq_zero_of_not_mem_Icc_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) {w : ℝ}
    (hw : ∀ k ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2), w ≠ (k : ℝ)) :
    ProbabilityTheory.nullRankSumProb z n₁ w = 0 := by
  by_cases hnat : ∃ k : ℕ, w = (k : ℝ)
  · obtain ⟨k, rfl⟩ := hnat
    rw [nullRankSumProb_natCast_of_injective hz hcard k]
    have hnot : k ∉ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2) :=
      fun hk ↦ hw k hk rfl
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [Nat.Partition.strictExactLenCount_eq_zero_of_lt_tri _ hlt, Nat.cast_zero, zero_div]
    · rw [strictExactLenCount_Icc_eq_zero_of_max_lt hgt, Nat.cast_zero, zero_div]
  · push Not at hnat
    rw [ProbabilityTheory.nullRankSumProb_def, rankSumCount_eq_zero_of_not_nat_of_injective hz hnat,
      Nat.cast_zero, zero_div]

/-- Full untied null pmf characterization: for any injective `z : ι → ℝ` with
`Fintype.card ι = n₁ + n₂`, `nullRankSumProb z n₁ w` equals
`s(⌊w⌋, n₁, {1, ..., n₁ + n₂}) / choose (n₁ + n₂) n₁` when `w` is an integer in
`[n₁(n₁ + 1)/2, n₁(n₁ + 2n₂ + 1)/2]`, and `0` otherwise. -/
theorem nullRankSumProb_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (w : ℝ) :
    ProbabilityTheory.nullRankSumProb z n₁ w =
      if Nat.floor w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2) ∧
          w = (Nat.floor w : ℝ) then
        (Nat.Partition.strictExactLenCount (Nat.floor w) n₁ (Set.Icc 1 (n₁ + n₂)) : ℝ) /
          ((n₁ + n₂).choose n₁ : ℝ)
      else 0 := by
  split_ifs with h
  · nth_rw 1 [h.2]
    exact nullRankSumProb_natCast_of_injective hz hcard (Nat.floor w)
  · refine nullRankSumProb_eq_zero_of_not_mem_Icc_of_injective hz hcard fun k hk heq ↦ h ?_
    rw [heq, Nat.floor_natCast]
    exact ⟨hk, rfl⟩

/-- Euler's product expansion over `{1, ..., n₁ + n₂}` in any commutative semiring `A`. -/
theorem prod_one_add_mul_pow_Icc (A : Type*) [CommSemiring A] (n₁ n₂ : ℕ) (z q : A) :
    ∏ i ∈ Finset.Icc 1 (n₁ + n₂), (1 + z * q ^ i) =
      ∑ k ∈ Finset.range (n₁ + n₂ + 1),
        z ^ k * ∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
          (Nat.Partition.strictExactLenCount w k (Set.Icc 1 (n₁ + n₂)) : A) * q ^ w := by
  have hsum : ∑ i ∈ Finset.Icc 1 (n₁ + n₂), i = (n₁ + n₂) * (n₁ + n₂ + 1) / 2 := by
    have h := Nat.Partition.sum_fin_sub (n₁ + n₂)
    have hbij : ∑ i ∈ Finset.Icc 1 (n₁ + n₂), i = ∑ i : Fin (n₁ + n₂), (n₁ + n₂ - (i : ℕ)) := by
      refine Finset.sum_bij (fun k hk ↦ ⟨n₁ + n₂ - k, by
        rw [Finset.mem_Icc] at hk; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        have h' : n₁ + n₂ - a = n₁ + n₂ - b := congrArg Fin.val hab
        omega
      · intro i _
        refine ⟨n₁ + n₂ - i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by
          dsimp only; omega)⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        dsimp only; omega
    rw [hbij, h]
  have h := QAnalogue.prod_one_add_mul_pow_eq_sum_strictExactLenCount
    (R := A) (S := Finset.Icc 1 (n₁ + n₂)) (fun i hi ↦ (Finset.mem_Icc.mp hi).1) z q
  have hcard_icc : (Finset.Icc 1 (n₁ + n₂)).card = n₁ + n₂ := by simp
  simpa [hcard_icc, hsum] using h

/-- Double coefficient extraction in Euler's product over `{1, ..., n₁ + n₂}`: the coefficient of
`Z^{n₁} X^w` in `∏ i ∈ Finset.Icc 1 (n₁ + n₂), (1 + Z * X ^ i)` is `s(w, n₁, {1, ..., n₁ + n₂})`.
-/
theorem coeff_coeff_prod_one_add_X_mul_C_X_pow_Icc (A : Type*) [CommSemiring A]
    (n₁ n₂ w : ℕ) :
    ((∏ i ∈ Finset.Icc 1 (n₁ + n₂),
        (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ i))).coeff n₁).coeff w =
      (Nat.Partition.strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) : A) := by
  simpa only [Finset.coe_Icc] using QAnalogue.coeff_coeff_prod_one_add_X_mul_C_X_pow
    (R := A) (S := Finset.Icc 1 (n₁ + n₂)) (fun i hi ↦ (Finset.mem_Icc.mp hi).1) n₁ w

/-- Bridge from `ProbabilityTheory.rankEulerPoly` of an untied sample `z : ι → ℝ` (doubled ranks)
to Euler's product over `{1, ..., Fintype.card ι}` evaluated at `X^2`. -/
theorem rankEulerPoly_midrankTwo_of_injective (A : Type*) [CommSemiring A] {ι : Type*}
    [Fintype ι] {z : ι → ℝ} (hz : Function.Injective z) :
    ProbabilityTheory.rankEulerPoly A (ProbabilityTheory.midrankTwo z) =
      ∏ i ∈ Finset.Icc 1 (Fintype.card ι),
        (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ (2 * i))) := by
  rw [ProbabilityTheory.rankEulerPoly_def]
  have hmt : ∀ i : ι, ProbabilityTheory.midrankTwo z i =
      2 * ((untiedRankEquivIcc hz i : Finset.Icc 1 (Fintype.card ι)) : ℕ) := fun i ↦ by
    rw [ProbabilityTheory.midrankTwo_eq_two_mul_add_two_of_injective hz,
      untiedRankEquivIcc_apply_coe]
  simp_rw [hmt]
  rw [Fintype.prod_equiv (untiedRankEquivIcc hz)
    (fun i ↦ 1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^
      (2 * ((untiedRankEquivIcc hz i : Finset.Icc 1 (Fintype.card ι)) : ℕ))))
    (fun k : Finset.Icc 1 (Fintype.card ι) ↦
      1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ (2 * (k : ℕ)))) (fun _ ↦ rfl)]
  exact Finset.prod_coe_sort (Finset.Icc 1 (Fintype.card ι))
    (fun k : ℕ ↦ 1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ (2 * k)))

/-- Rothe's $q$-binomial theorem in any commutative semiring `A`:
`∏ i ∈ Finset.Icc 1 N, (1 + z * q ^ i)` equals
`∑ k ∈ Finset.range (N + 1), z ^ k * qBinom q N k * q ^ (k * (k + 1) / 2)`. -/
theorem rothe_qBinomial {A : Type*} [CommSemiring A] (q z : A) (N : ℕ) :
    ∏ i ∈ Finset.Icc 1 N, (1 + z * q ^ i) =
      ∑ k ∈ Finset.range (N + 1), z ^ k * QAnalogue.qBinom q N k * q ^ (k * (k + 1) / 2) :=
  QAnalogue.rothe_qBinomial q z N

/-- Generating polynomial for strict exact-length partition counts over `{1, ..., N}`:
`∑ w ∈ Finset.range (N * (N + 1) / 2 + 1), s(w, k, {1, ..., N}) q^w = q^{k(k+1)/2} qBinom q N k`.
-/
theorem sum_strictExactLenCount_mul_pow {A : Type*} [Semiring A] (q : A) (N k : ℕ) :
    ∑ w ∈ Finset.range (N * (N + 1) / 2 + 1),
        (Nat.Partition.strictExactLenCount w k (Set.Icc 1 N) : A) * q ^ w =
      q ^ (k * (k + 1) / 2) * QAnalogue.qBinom q N k :=
  QAnalogue.sum_strictExactLenCount_mul_pow q N k

/-- Untied null probability generating polynomial: for any injective `z : ι → ℝ` with
`Fintype.card ι = n₁ + n₂`, `∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1), P(W = w) q^w`
equals `((n₁ + n₂).choose n₁)⁻¹ * q^{n₁(n₁+1)/2} qBinom q (n₁ + n₂) n₁`. -/
theorem sum_nullRankSumProb_mul_pow_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (q : ℝ) :
    ∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
        ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) * q ^ w =
      (((n₁ + n₂).choose n₁ : ℝ)⁻¹) *
        (q ^ (n₁ * (n₁ + 1) / 2) * QAnalogue.qBinom q (n₁ + n₂) n₁) := by
  simp_rw [nullRankSumProb_natCast_of_injective hz hcard, div_eq_inv_mul, mul_assoc,
    ← Finset.mul_sum]
  rw [sum_strictExactLenCount_mul_pow]

/-- Coefficient extraction for the untied null pmf from `X^{n₁(n₁+1)/2} polyQBinom ℝ (n₁ + n₂) n₁`.
-/
theorem nullRankSumProb_eq_inv_choose_mul_coeff {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (w : ℕ) :
    ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
      (((n₁ + n₂).choose n₁ : ℝ)⁻¹) *
        ((Polynomial.X : ℝ[X]) ^ (n₁ * (n₁ + 1) / 2) *
          QAnalogue.polyQBinom ℝ (n₁ + n₂) n₁).coeff w := by
  rw [nullRankSumProb_natCast_of_injective hz hcard, QAnalogue.coeff_pow_mul_polyQBinom,
    div_eq_inv_mul]

/-- Specialization of Rothe's $q$-binomial theorem at `q = 1`, recovering the binomial theorem. -/
theorem rothe_qBinomial_eval_one {A : Type*} [CommSemiring A] (z : A) (N : ℕ) :
    (1 + z) ^ N = ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : A) * z ^ k :=
  QAnalogue.rothe_qBinomial_eval_one z N

/-- Middle member of the `(n₁, n₂) = (2, 3)` expansion displaying all strict-partition subset sums
explicitly in the exponents of `q`. -/
def eulerFiveMiddle {A : Type*} [CommSemiring A] (z q : A) : A :=
  z ^ 5 * q ^ (1 + 2 + 3 + 4 + 5) +
    z ^ 4 * (q ^ (2 + 3 + 4 + 5) + q ^ (1 + 3 + 4 + 5) + q ^ (1 + 2 + 4 + 5) +
      q ^ (1 + 2 + 3 + 5) + q ^ (1 + 2 + 3 + 4)) +
    z ^ 3 * (q ^ (3 + 4 + 5) + q ^ (2 + 4 + 5) + q ^ (1 + 4 + 5) + q ^ (2 + 3 + 5) +
      q ^ (1 + 3 + 5) + q ^ (2 + 3 + 4) + q ^ (1 + 3 + 4) + q ^ (1 + 2 + 5) +
      q ^ (1 + 2 + 4) + q ^ (1 + 2 + 3)) +
    z ^ 2 * (q ^ (4 + 5) + q ^ (3 + 5) + q ^ (2 + 5) + q ^ (3 + 4) + q ^ (1 + 5) +
      q ^ (2 + 4) + q ^ (1 + 4) + q ^ (2 + 3) + q ^ (1 + 3) + q ^ (1 + 2)) +
    z * (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q) + 1

/-- Simplified collected form of the `(n₁, n₂) = (2, 3)` expansion in powers of `z` and `q`. -/
def eulerFiveCollected {A : Type*} [CommSemiring A] (z q : A) : A :=
  q ^ 15 * z ^ 5 +
    (q ^ 14 + q ^ 13 + q ^ 12 + q ^ 11 + q ^ 10) * z ^ 4 +
    (q ^ 12 + q ^ 11 + 2 * q ^ 10 + 2 * q ^ 9 + 2 * q ^ 8 + q ^ 7 + q ^ 6) * z ^ 3 +
    (q ^ 9 + q ^ 8 + 2 * q ^ 7 + 2 * q ^ 6 + 2 * q ^ 5 + q ^ 4 + q ^ 3) * z ^ 2 +
    (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q) * z + 1

/-- Unfolding formula for `eulerFiveMiddle`. -/
lemma eulerFiveMiddle_def {A : Type*} [CommSemiring A] (z q : A) :
    eulerFiveMiddle z q =
      z ^ 5 * q ^ (1 + 2 + 3 + 4 + 5) +
        z ^ 4 * (q ^ (2 + 3 + 4 + 5) + q ^ (1 + 3 + 4 + 5) + q ^ (1 + 2 + 4 + 5) +
          q ^ (1 + 2 + 3 + 5) + q ^ (1 + 2 + 3 + 4)) +
        z ^ 3 * (q ^ (3 + 4 + 5) + q ^ (2 + 4 + 5) + q ^ (1 + 4 + 5) + q ^ (2 + 3 + 5) +
          q ^ (1 + 3 + 5) + q ^ (2 + 3 + 4) + q ^ (1 + 3 + 4) + q ^ (1 + 2 + 5) +
          q ^ (1 + 2 + 4) + q ^ (1 + 2 + 3)) +
        z ^ 2 * (q ^ (4 + 5) + q ^ (3 + 5) + q ^ (2 + 5) + q ^ (3 + 4) + q ^ (1 + 5) +
          q ^ (2 + 4) + q ^ (1 + 4) + q ^ (2 + 3) + q ^ (1 + 3) + q ^ (1 + 2)) +
        z * (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q) + 1 := rfl

/-- Unfolding formula for `eulerFiveCollected`. -/
lemma eulerFiveCollected_def {A : Type*} [CommSemiring A] (z q : A) :
    eulerFiveCollected z q =
      q ^ 15 * z ^ 5 +
        (q ^ 14 + q ^ 13 + q ^ 12 + q ^ 11 + q ^ 10) * z ^ 4 +
        (q ^ 12 + q ^ 11 + 2 * q ^ 10 + 2 * q ^ 9 + 2 * q ^ 8 + q ^ 7 + q ^ 6) * z ^ 3 +
        (q ^ 9 + q ^ 8 + 2 * q ^ 7 + 2 * q ^ 6 + 2 * q ^ 5 + q ^ 4 + q ^ 3) * z ^ 2 +
        (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q) * z + 1 := rfl

/-- Complete expansion for `N = 5` over any commutative semiring `A`: Euler's product equals both
the explicit strict-partition sum form `eulerFiveMiddle` and the collected expansion
`eulerFiveCollected`. -/
theorem eulerProd_five_eq_middle_and_collected {A : Type*} [CommSemiring A] (z q : A) :
    ∏ i ∈ Finset.Icc 1 5, (1 + z * q ^ i) = eulerFiveMiddle z q ∧
      eulerFiveMiddle z q = eulerFiveCollected z q := by
  have hprod : ∏ i ∈ Finset.Icc 1 5, (1 + z * q ^ i) =
      (1 + z * q ^ 1) * (1 + z * q ^ 2) * (1 + z * q ^ 3) *
        (1 + z * q ^ 4) * (1 + z * q ^ 5) := by
    rw [Finset.prod_Icc_succ_top (by decide), Finset.prod_Icc_succ_top (by decide),
      Finset.prod_Icc_succ_top (by decide), Finset.prod_Icc_succ_top (by decide),
      Finset.Icc_self, Finset.prod_singleton]
  have hmid_col : eulerFiveMiddle z q = eulerFiveCollected z q := by
    rw [eulerFiveMiddle, eulerFiveCollected]
    norm_num only
    ring
  have hL : (1 + z * q ^ 1) * (1 + z * q ^ 2) * (1 + z * q ^ 3) *
      (1 + z * q ^ 4) * (1 + z * q ^ 5) = eulerFiveCollected z q := by
    rw [eulerFiveCollected]
    ring
  exact ⟨hprod.trans (hL.trans hmid_col.symm), hmid_col⟩

/-- Bivariate polynomial expansion of `∏ i ∈ Finset.Icc 1 5, (1 + Z * X ^ i)` in `(R[X])[Z]`
over any commutative semiring `R`, matching both the partition-sum middle form and the collected
polynomial expansion. -/
theorem poly_eulerProd_five_eq_middle_and_collected (R : Type*) [CommSemiring R] :
    (∏ i ∈ Finset.Icc 1 5, (1 + Polynomial.X * Polynomial.C ((Polynomial.X : R[X]) ^ i)) =
        eulerFiveMiddle (Polynomial.X : (R[X])[X]) (Polynomial.C (Polynomial.X : R[X]))) ∧
      (eulerFiveMiddle (Polynomial.X : (R[X])[X]) (Polynomial.C (Polynomial.X : R[X])) =
        eulerFiveCollected (Polynomial.X : (R[X])[X]) (Polynomial.C (Polynomial.X : R[X]))) := by
  simp_rw [Polynomial.C_pow]
  exact eulerProd_five_eq_middle_and_collected
    (Polynomial.X : (R[X])[X]) (Polynomial.C (Polynomial.X : R[X]))

/-- Explicit untied `(n₁, n₂) = (2, 3)` null pmf for any injective sample `z : ι → ℝ` on
`Fintype.card ι = 5`: `P(W = w)` is `1 / 10` for `w ∈ {3, 4, 8, 9}`, `2 / 10` for
`w ∈ {5, 6, 7}`, and `0` otherwise. -/
theorem nullRankSumProb_two_three_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) (hcard : Fintype.card ι = 5) (w : ℝ) :
    ProbabilityTheory.nullRankSumProb z 2 w =
      if w = 3 ∨ w = 4 ∨ w = 8 ∨ w = 9 then 1 / 10
      else if w = 5 ∨ w = 6 ∨ w = 7 then 2 / 10
      else 0 := by
  have hcard' : Fintype.card ι = 2 + 3 := hcard
  have h52 : Nat.choose (2 + 3) 2 = 10 := by decide
  have hcoeff : ∀ k : ℕ, ((Polynomial.X : ℤ[X]) ^ 3 * QAnalogue.polyQBinom ℤ 5 2).coeff k =
      (Nat.Partition.strictExactLenCount k 2 (Set.Icc 1 5) : ℤ) := fun k ↦ by
    simpa using QAnalogue.coeff_pow_mul_polyQBinom ℤ 5 2 k
  have hpoly : (Polynomial.X : ℤ[X]) ^ 3 * QAnalogue.polyQBinom ℤ 5 2 =
      Polynomial.X ^ 3 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 +
        2 * Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9 :=
    QAnalogue.X_cube_mul_polyQBinom_five_two.1
  have hval : ∀ k ∈ Finset.Icc (3 : ℕ) 9,
      ProbabilityTheory.nullRankSumProb z 2 (k : ℝ) =
        if k = 3 ∨ k = 4 ∨ k = 8 ∨ k = 9 then 1 / 10
        else if k = 5 ∨ k = 6 ∨ k = 7 then 2 / 10
        else 0 := by
    intro k hk
    have hk_le : 3 ≤ k ∧ k ≤ 9 := Finset.mem_Icc.mp hk
    have hc := hcoeff k
    rw [hpoly] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul] at hc
    rw [nullRankSumProb_natCast_of_injective hz hcard', h52, show (2 + 3 : ℕ) = 5 from rfl]
    rcases hk_le with ⟨h3, h9⟩
    interval_cases k <;> norm_num at hc ⊢
    · rw [show Nat.Partition.strictExactLenCount 3 2 (Set.Icc 1 5) = 1 from
        by exact_mod_cast hc.symm]
    · rw [show Nat.Partition.strictExactLenCount 4 2 (Set.Icc 1 5) = 1 from
        by exact_mod_cast hc.symm]
    · rw [show Nat.Partition.strictExactLenCount 5 2 (Set.Icc 1 5) = 2 from
        by exact_mod_cast hc.symm]; norm_num
    · rw [show Nat.Partition.strictExactLenCount 6 2 (Set.Icc 1 5) = 2 from
        by exact_mod_cast hc.symm]; norm_num
    · rw [show Nat.Partition.strictExactLenCount 7 2 (Set.Icc 1 5) = 2 from
        by exact_mod_cast hc.symm]; norm_num
    · rw [show Nat.Partition.strictExactLenCount 8 2 (Set.Icc 1 5) = 1 from
        by exact_mod_cast hc.symm]
    · rw [show Nat.Partition.strictExactLenCount 9 2 (Set.Icc 1 5) = 1 from
        by exact_mod_cast hc.symm]
  by_cases hmem : ∃ k ∈ Finset.Icc (2 * (2 + 1) / 2 : ℕ) (2 * (2 + 2 * 3 + 1) / 2), w = (k : ℝ)
  · obtain ⟨k, hk, rfl⟩ := hmem
    have hk' : k ∈ Finset.Icc (3 : ℕ) 9 := by simpa using hk
    rw [hval k hk']
    obtain ⟨h3, h9⟩ := Finset.mem_Icc.mp hk'
    interval_cases k <;> norm_num
  · have hnot : w ∉ ({3, 4, 8, 9, 5, 6, 7} : Set ℝ) := by
      intro hw
      apply hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨3, by decide, by norm_num⟩
      · exact ⟨4, by decide, by norm_num⟩
      · exact ⟨8, by decide, by norm_num⟩
      · exact ⟨9, by decide, by norm_num⟩
      · exact ⟨5, by decide, by norm_num⟩
      · exact ⟨6, by decide, by norm_num⟩
      · exact ⟨7, by decide, by norm_num⟩
    push Not at hmem
    rw [nullRankSumProb_eq_zero_of_not_mem_Icc_of_injective hz hcard' hmem]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    split_ifs with ha hb
    · exfalso; rcases ha with h | h | h | h <;> simp_all
    · exfalso; rcases hb with h | h | h <;> simp_all
    · rfl

/-- Specialization of the `(n₁, n₂) = (2, 3)` null pmf to any injective `z : Fin 5 → ℝ`. -/
theorem nullRankSumProb_two_three_fin_of_injective {z : Fin 5 → ℝ} (hz : Function.Injective z)
    (w : ℝ) :
    ProbabilityTheory.nullRankSumProb z 2 w =
      if w = 3 ∨ w = 4 ∨ w = 8 ∨ w = 9 then 1 / 10
      else if w = 5 ∨ w = 6 ∨ w = 7 then 2 / 10
      else 0 :=
  nullRankSumProb_two_three_of_injective hz (Fintype.card_fin 5) w

/-- Explicit untied `(n₁, n₂) = (1, 4)` null pmf for any injective sample `z : ι → ℝ` on
`Fintype.card ι = 5`: `P(W = w) = 1 / 5` on `{1, 2, 3, 4, 5}` and `0` otherwise. -/
theorem nullRankSumProb_one_four_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) (hcard : Fintype.card ι = 5) (w : ℝ) :
    ProbabilityTheory.nullRankSumProb z 1 w =
      if w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 then 1 / 5 else 0 := by
  have hcard' : Fintype.card ι = 1 + 4 := hcard
  have h51 : Nat.choose (1 + 4) 1 = 5 := by decide
  have hcoeff : ∀ k : ℕ, ((Polynomial.X : ℤ[X]) ^ 1 * QAnalogue.polyQBinom ℤ 5 1).coeff k =
      (Nat.Partition.strictExactLenCount k 1 (Set.Icc 1 5) : ℤ) := fun k ↦ by
    simpa using QAnalogue.coeff_pow_mul_polyQBinom ℤ 5 1 k
  have hpoly : (Polynomial.X : ℤ[X]) ^ 1 * QAnalogue.polyQBinom ℤ 5 1 =
      Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
    rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_one_right]
    simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero, pow_one]
    ring
  have hval : ∀ k ∈ Finset.Icc (1 : ℕ) 5,
      ProbabilityTheory.nullRankSumProb z 1 (k : ℝ) = 1 / 5 := by
    intro k hk
    have hc := hcoeff k
    rw [hpoly] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
    rw [nullRankSumProb_natCast_of_injective hz hcard', h51, show (1 + 4 : ℕ) = 5 from rfl]
    obtain ⟨h1, h5⟩ := Finset.mem_Icc.mp hk
    interval_cases k <;> norm_num at hc ⊢
    · rw [show Nat.Partition.strictExactLenCount 1 1 (Set.Icc 1 5) = 1 from
        by exact_mod_cast hc.symm]
    · rw [show Nat.Partition.strictExactLenCount 2 1 (Set.Icc 1 5) = 1 from
        by exact_mod_cast hc.symm]
    · rw [show Nat.Partition.strictExactLenCount 3 1 (Set.Icc 1 5) = 1 from
        by exact_mod_cast hc.symm]
    · rw [show Nat.Partition.strictExactLenCount 4 1 (Set.Icc 1 5) = 1 from
        by exact_mod_cast hc.symm]
    · rw [show Nat.Partition.strictExactLenCount 5 1 (Set.Icc 1 5) = 1 from
        by exact_mod_cast hc.symm]
  by_cases hmem : ∃ k ∈ Finset.Icc (1 * (1 + 1) / 2 : ℕ) (1 * (1 + 2 * 4 + 1) / 2), w = (k : ℝ)
  · obtain ⟨k, hk, rfl⟩ := hmem
    have hk' : k ∈ Finset.Icc (1 : ℕ) 5 := by simpa using hk
    rw [hval k hk']
    obtain ⟨h1, h5⟩ := Finset.mem_Icc.mp hk'
    interval_cases k <;> norm_num
  · have hnot : w ∉ ({1, 2, 3, 4, 5} : Set ℝ) := by
      intro hw
      apply hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by decide, by norm_num⟩
      · exact ⟨2, by decide, by norm_num⟩
      · exact ⟨3, by decide, by norm_num⟩
      · exact ⟨4, by decide, by norm_num⟩
      · exact ⟨5, by decide, by norm_num⟩
    push Not at hmem
    rw [nullRankSumProb_eq_zero_of_not_mem_Icc_of_injective hz hcard' hmem]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    split_ifs with ha
    · exfalso; rcases ha with h | h | h | h | h <;> simp_all
    · rfl

/-- Shifted length symmetry for strict partitions in `{1, ..., n₁ + n₂}`:
`s(n₁(n₁ + 1)/2 + t, n₁, {1, ..., n₁ + n₂}) = s(n₂(n₂ + 1)/2 + t, n₂, {1, ..., n₁ + n₂})`. -/
theorem strictExactLenCount_Icc_add_tri (n₁ n₂ t : ℕ) :
    Nat.Partition.strictExactLenCount (n₁ * (n₁ + 1) / 2 + t) n₁ (Set.Icc 1 (n₁ + n₂)) =
      Nat.Partition.strictExactLenCount (n₂ * (n₂ + 1) / 2 + t) n₂ (Set.Icc 1 (n₁ + n₂)) :=
  Nat.Partition.strictExactLenCount_Icc_add_tri n₁ n₂ t

/-- Complement-reversal symmetry for strict partitions in `{1, ..., n₁ + n₂}`: for
`w ≤ (n₁ + n₂)(n₁ + n₂ + 1)/2`,
`s((n₁ + n₂)(n₁ + n₂ + 1)/2 - w, n₂, {1, ..., n₁ + n₂}) = s(w, n₁, {1, ..., n₁ + n₂})`. -/
theorem strictExactLenCount_Icc_sub {n₁ n₂ w : ℕ} (hw : w ≤ (n₁ + n₂) * (n₁ + n₂ + 1) / 2) :
    Nat.Partition.strictExactLenCount ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 - w) n₂
        (Set.Icc 1 (n₁ + n₂)) =
      Nat.Partition.strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) :=
  Nat.Partition.strictExactLenCount_Icc_sub hw

/-- Coefficient duality between `Z^{n₁}` and `Z^{n₂}` in Euler's product over
`{1, ..., n₁ + n₂}` in `(A[X])[Z]`. -/
theorem coeff_prod_one_add_sub_self (A : Type*) [CommSemiring A] (n₁ n₂ : ℕ) :
    (∏ i ∈ Finset.Icc 1 (n₁ + n₂),
        (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ i))).coeff n₁ *
      (Polynomial.X : A[X]) ^ (n₂ * (n₂ + 1) / 2) =
    (∏ i ∈ Finset.Icc 1 (n₁ + n₂),
        (1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ i))).coeff n₂ *
      (Polynomial.X : A[X]) ^ (n₁ * (n₁ + 1) / 2) :=
  QAnalogue.coeff_prod_one_add_sub_self A n₁ n₂

/-- Complementary reversal symmetry of the untied null pmf across sample sizes `n₁` and `n₂`:
`nullRankSumProb z n₁ w = nullRankSumProb z n₂ ((n₁ + n₂)(n₁ + n₂ + 1)/2 - w)`. -/
theorem nullRankSumProb_sub_eq_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (w : ℝ) :
    ProbabilityTheory.nullRankSumProb z n₁ w =
      ProbabilityTheory.nullRankSumProb z n₂
        ((((n₁ + n₂) * (n₁ + n₂ + 1) / 2 : ℕ) : ℝ) - w) := by
  have hcard2 : Fintype.card ι = n₂ + n₁ := by omega
  have hchoose : (n₁ + n₂).choose n₁ = (n₁ + n₂).choose n₂ := by
    have h := Nat.choose_symm (Nat.le_add_right n₁ n₂)
    rw [Nat.add_sub_cancel_left] at h
    exact h.symm
  let M : ℕ := (n₁ + n₂) * (n₁ + n₂ + 1) / 2
  by_cases hnat : ∃ k : ℕ, w = (k : ℝ)
  · obtain ⟨k, rfl⟩ := hnat
    by_cases hle : k ≤ M
    · have hsub : (M : ℝ) - (k : ℝ) = ((M - k : ℕ) : ℝ) := by rw [Nat.cast_sub hle]
      rw [hsub, nullRankSumProb_natCast_of_injective hz hcard k,
        nullRankSumProb_natCast_of_injective hz hcard2 (M - k), hchoose, add_comm n₂ n₁,
        strictExactLenCount_Icc_sub hle]
    · have hgt : M < k := Nat.lt_of_not_ge hle
      have h1 : ProbabilityTheory.nullRankSumProb z n₁ (k : ℝ) = 0 := by
        rw [nullRankSumProb_natCast_of_injective hz hcard k,
          Nat.Partition.strictExactLenCount_Icc_eq_zero_of_tri_lt hgt, Nat.cast_zero, zero_div]
      have h2 : ProbabilityTheory.nullRankSumProb z n₂ ((M : ℝ) - (k : ℝ)) = 0 := by
        refine nullRankSumProb_eq_zero_of_not_mem_Icc_of_injective hz hcard2 fun m _ heq ↦ ?_
        have hlt : (M : ℝ) - (k : ℝ) < 0 := by
          have : (M : ℝ) < (k : ℝ) := by exact_mod_cast hgt
          linarith
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      rw [h1, h2]
  · push Not at hnat
    have h1 : ProbabilityTheory.nullRankSumProb z n₁ w = 0 := by
      rw [ProbabilityTheory.nullRankSumProb_def,
        rankSumCount_eq_zero_of_not_nat_of_injective hz hnat, Nat.cast_zero, zero_div]
    have h2 : ProbabilityTheory.nullRankSumProb z n₂ ((M : ℝ) - w) = 0 := by
      by_cases hnat2 : ∃ m : ℕ, (M : ℝ) - w = (m : ℝ)
      · obtain ⟨m, hm⟩ := hnat2
        by_cases hmle : m ≤ M
        · exfalso
          apply hnat (M - m)
          rw [Nat.cast_sub hmle]
          linarith
        · have hm_gt : M < m := Nat.lt_of_not_ge hmle
          rw [hm, nullRankSumProb_natCast_of_injective hz hcard2 m, add_comm n₂ n₁,
            Nat.Partition.strictExactLenCount_Icc_eq_zero_of_tri_lt hm_gt, Nat.cast_zero, zero_div]
      · push Not at hnat2
        rw [ProbabilityTheory.nullRankSumProb_def,
          rankSumCount_eq_zero_of_not_nat_of_injective hz hnat2, Nat.cast_zero, zero_div]
    rw [h1, h2]

/-- Shifted forward equality of untied null probabilities for `(n₁, n₂)` vs `(n₂, n₁)`:
`nullRankSumProb z n₁ (n₁(n₁ + 1)/2 + t) = nullRankSumProb z n₂ (n₂(n₂ + 1)/2 + t)`. -/
theorem nullRankSumProb_add_tri_eq_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (t : ℕ) :
    ProbabilityTheory.nullRankSumProb z n₁ ((n₁ * (n₁ + 1) / 2 + t : ℕ) : ℝ) =
      ProbabilityTheory.nullRankSumProb z n₂ ((n₂ * (n₂ + 1) / 2 + t : ℕ) : ℝ) := by
  have hcard2 : Fintype.card ι = n₂ + n₁ := by omega
  have hchoose : (n₁ + n₂).choose n₁ = (n₂ + n₁).choose n₂ := by
    have h := Nat.choose_symm (Nat.le_add_right n₁ n₂)
    rw [Nat.add_sub_cancel_left] at h
    rw [add_comm n₂ n₁]; exact h.symm
  rw [nullRankSumProb_natCast_of_injective hz hcard,
    nullRankSumProb_natCast_of_injective hz hcard2, hchoose, add_comm n₂ n₁,
    strictExactLenCount_Icc_add_tri n₁ n₂ t]

/-- Self-palindromy of the untied null distribution: reflecting around the center
`n₁ * (n₁ + n₂ + 1) / 2` leaves `nullRankSumProb z n₁` invariant. -/
theorem nullRankSumProb_self_symm_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (w : ℝ) :
    ProbabilityTheory.nullRankSumProb z n₁ (((n₁ * (n₁ + n₂ + 1) : ℕ) : ℝ) - w) =
      ProbabilityTheory.nullRankSumProb z n₁ w := by
  let a : ℕ := n₁ * (n₁ + 1) / 2
  let b : ℕ := n₁ * (n₁ + 2 * n₂ + 1) / 2
  have hdvd : 2 ∣ n₁ * (n₁ + 1) := (Nat.even_mul_succ_self n₁).two_dvd
  have h2a : 2 * a = n₁ * (n₁ + 1) := Nat.mul_div_cancel' hdvd
  have hmax : n₁ * n₂ + a = b := by
    have hmul : 2 * (n₁ * n₂ + a) = n₁ * (n₁ + 2 * n₂ + 1) := by
      rw [mul_add, h2a]; ring
    dsimp only [b]; omega
  have hab : a + b = n₁ * (n₁ + n₂ + 1) := by
    have h2 : 2 * (a + b) = 2 * (n₁ * (n₁ + n₂ + 1)) := by nlinarith [hmax, h2a]
    omega
  by_cases hmem : ∃ k ∈ Finset.Icc a b, w = (k : ℝ)
  · obtain ⟨k, hk, rfl⟩ := hmem
    obtain ⟨hak, hkb⟩ := Finset.mem_Icc.mp hk
    have hle : k ≤ n₁ * (n₁ + n₂ + 1) := by omega
    have hsub : ((n₁ * (n₁ + n₂ + 1) : ℕ) : ℝ) - (k : ℝ) =
        ((n₁ * (n₁ + n₂ + 1) - k : ℕ) : ℝ) := by rw [Nat.cast_sub hle]
    rw [hsub, nullRankSumProb_natCast_of_injective hz hcard,
      nullRankSumProb_natCast_of_injective hz hcard]
    congr 1
    let t : ℕ := k - a
    have hkt : k = a + t := by dsimp only [t]; omega
    have htle : t ≤ n₁ * n₂ := by omega
    have hrev : n₁ * (n₁ + n₂ + 1) - k = a + (n₁ * n₂ - t) := by omega
    have hs1 : Nat.Partition.strictExactLenCount (a + t) n₁ (Set.Icc 1 (n₁ + n₂)) =
        Nat.Partition.boundedLenCount n₁ t (Set.Icc 1 n₂) := by
      rw [strictExactLenCount_Icc_eq_boundedLenCount_of_le (a + t) n₁ (n₁ + n₂)
        (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
      simp [a]
    have hs2 : Nat.Partition.strictExactLenCount (a + (n₁ * n₂ - t)) n₁ (Set.Icc 1 (n₁ + n₂)) =
        Nat.Partition.boundedLenCount n₁ (n₁ * n₂ - t) (Set.Icc 1 n₂) := by
      rw [strictExactLenCount_Icc_eq_boundedLenCount_of_le (a + (n₁ * n₂ - t)) n₁ (n₁ + n₂)
        (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
      simp [a]
    rw [hrev, hkt, hs2, hs1, Nat.Partition.boundedLenCount_Icc_sub htle]
  · push Not at hmem
    have hmem' : ∀ m ∈ Finset.Icc a b, ((n₁ * (n₁ + n₂ + 1) : ℕ) : ℝ) - w ≠ (m : ℝ) := by
      intro m hm heq
      rw [Finset.mem_Icc] at hm
      apply hmem (n₁ * (n₁ + n₂ + 1) - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [Nat.cast_sub (by omega : m ≤ n₁ * (n₁ + n₂ + 1))]
      linarith
    rw [nullRankSumProb_eq_zero_of_not_mem_Icc_of_injective hz hcard hmem',
      nullRankSumProb_eq_zero_of_not_mem_Icc_of_injective hz hcard hmem]

private lemma sum_Icc_nullRankSumProb_mul_eq_powersetCard {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (f : ℝ → ℝ) :
    ∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
        f (w : ℝ) * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, f (ProbabilityTheory.subsetRankSum z s)) /
        ((n₁ + n₂).choose n₁ : ℝ) := by
  classical
  let g : Finset ι → ℕ := fun s ↦
    ∑ i ∈ s, ((untiedRankEquivIcc hz i : Finset.Icc 1 (Fintype.card ι)) : ℕ)
  have hg_real : ∀ s : Finset ι, ProbabilityTheory.subsetRankSum z s = (g s : ℝ) := fun s ↦
    subsetRankSum_eq_sum_untiedRankEquivIcc hz s
  have hg_maps : ∀ s ∈ (Finset.univ : Finset ι).powersetCard n₁,
      g s ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2) := by
    intro s hs
    have hpos : 0 < ProbabilityTheory.rankSumCount (g s : ℝ) n₁ z := by
      rw [ProbabilityTheory.rankSumCount_def]
      exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hg_real s⟩⟩
    rw [rankSumCount_natCast_of_injective hz hcard] at hpos
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hlt' : g s < n₁ * (n₁ + 1) / 2 := Nat.lt_of_not_ge hlt
      rw [Nat.Partition.strictExactLenCount_eq_zero_of_lt_tri _ hlt'] at hpos
      omega
    · by_contra hlt
      have hlt' : n₁ * (n₁ + 2 * n₂ + 1) / 2 < g s := Nat.lt_of_not_ge hlt
      rw [strictExactLenCount_Icc_eq_zero_of_max_lt hlt'] at hpos
      omega
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset ι).powersetCard n₁)
    (t := Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2))
    (g := g) hg_maps (fun s ↦ f (g s : ℝ))
  have hsum_eq :
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, f (ProbabilityTheory.subsetRankSum z s) =
        ∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
          f (w : ℝ) * (ProbabilityTheory.rankSumCount (w : ℝ) n₁ z : ℝ) := by
    rw [Finset.sum_congr rfl (fun s _ ↦ by rw [hg_real s]), ← hfib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcon :
        ∑ s ∈ ((Finset.univ : Finset ι).powersetCard n₁).filter (fun s ↦ g s = w),
            f (g s : ℝ) =
          ∑ _s ∈ ((Finset.univ : Finset ι).powersetCard n₁).filter (fun s ↦ g s = w),
            f (w : ℝ) :=
      Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul, mul_comm, ProbabilityTheory.rankSumCount_def]
    refine congrArg (fun n : ℕ ↦ f (w : ℝ) * (n : ℝ))
      (congrArg Finset.card (Finset.ext fun s ↦ ?_))
    simp [hg_real s]
  rw [hsum_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ProbabilityTheory.nullRankSumProb_def, hcard, mul_div_assoc]

private lemma sum_Icc_eq_sum_range_of_injective {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) (f : ℝ → ℝ) :
    ∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
        f (w : ℝ) * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
      ∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
        f (w : ℝ) * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) := by
  have hsub : Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2) ⊆
      Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1) := by
    intro w hw
    rw [Finset.mem_Icc] at hw
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle : n₁ * (n₁ + 2 * n₂ + 1) ≤ (n₁ + n₂) * (n₁ + n₂ + 1) := by nlinarith
    exact hw.2.trans (Nat.div_le_div_right hle)
  refine Finset.sum_subset hsub fun w _ hnot ↦ ?_
  have h0 : ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) = 0 :=
    nullRankSumProb_eq_zero_of_not_mem_Icc_of_injective hz hcard
      fun k hk heq ↦ hnot (by exact_mod_cast (by
        have heq' : w = k := by exact_mod_cast heq
        simpa [heq'] using hk))
  rw [h0, mul_zero]

/-- Normalized first $q$-derivative at $q = 1$ of `q^{n₁(n₁ + 1)/2} qBinom q (n₁ + n₂) n₁`. -/
theorem inv_choose_mul_deriv_pow_mul_qBinom_one (n₁ n₂ : ℕ) :
    (((n₁ + n₂).choose n₁ : ℝ)⁻¹) *
        deriv (fun q : ℝ ↦ q ^ (n₁ * (n₁ + 1) / 2) * QAnalogue.qBinom q (n₁ + n₂) n₁) 1 =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2 := by
  rw [QAnalogue.deriv_pow_mul_qBinom_one]
  have hpos : (0 : ℝ) < (n₁ + n₂).choose n₁ :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n₁ n₂))
  have hmul : (((n₁ + n₂).choose n₁ : ℝ)⁻¹) *
      ((n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2 * ((n₁ + n₂).choose n₁ : ℝ)) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2 := by
    field_simp [hpos.ne']
  simpa [add_assoc] using hmul

/-- Untied null expectation `E(W) = n₁(n₁ + n₂ + 1)/2`, unified across the pmf sum,
`Finset.range` sum, finite-population subset average (`mean_subsetRankSum_powersetCard`),
Bochner integral (`integral_subsetRankSum_nullSubsetMeasure`), and $q$-derivative at $q = 1$. -/
theorem expectation_untied_eq {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : Function.Injective z)
    {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) :
    (∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
        (w : ℝ) * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2) ∧
    (∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
        (w : ℝ) * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2) ∧
    ((∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, ProbabilityTheory.subsetRankSum z s) /
        ((n₁ + n₂).choose n₁ : ℝ) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2) ∧
    (∫ s, ProbabilityTheory.subsetRankSum z s ∂(ProbabilityTheory.nullSubsetMeasure ι n₁) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2) ∧
    ((((n₁ + n₂).choose n₁ : ℝ)⁻¹) *
        deriv (fun q : ℝ ↦ q ^ (n₁ * (n₁ + 1) / 2) * QAnalogue.qBinom q (n₁ + n₂) n₁) 1 =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2) := by
  have hn : n₁ ≤ Fintype.card ι := by omega
  have hpow :
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, ProbabilityTheory.subsetRankSum z s) /
          ((n₁ + n₂).choose n₁ : ℝ) =
        (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2 := by
    have hmean := ProbabilityTheory.mean_subsetRankSum_powersetCard z hn
    rw [hcard] at hmean
    simpa [Nat.cast_add, add_assoc] using hmean
  have hint :
      ∫ s, ProbabilityTheory.subsetRankSum z s ∂(ProbabilityTheory.nullSubsetMeasure ι n₁) =
        (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2 := by
    have hi := ProbabilityTheory.integral_subsetRankSum_nullSubsetMeasure z hn
    rw [hcard] at hi
    simpa [Nat.cast_add, add_assoc] using hi
  have hIcc :
      ∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
          (w : ℝ) * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
        (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2 := by
    rw [sum_Icc_nullRankSumProb_mul_eq_powersetCard hz hcard (fun x ↦ x)]
    exact hpow
  have hrng :
      ∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
          (w : ℝ) * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
        (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2 := by
    rw [← sum_Icc_eq_sum_range_of_injective hz hcard (fun x ↦ x)]
    exact hIcc
  exact ⟨hIcc, hrng, hpow, hint, inv_choose_mul_deriv_pow_mul_qBinom_one n₁ n₂⟩

/-- Normalized second-moment $q$-derivative at $q = 1$:
`((n₁ + n₂).choose n₁)⁻¹ * d/dq (q * d/dq (q^{n₁(n₁+1)/2} qBinom q (n₁ + n₂) n₁))|_{q=1}`
equals `n₁(n₁ + n₂ + 1)(n₂ + 3 n₁(n₁ + n₂ + 1)) / 12`. -/
theorem inv_choose_mul_deriv_mul_deriv_pow_mul_qBinom_one (n₁ n₂ : ℕ) :
    (((n₁ + n₂).choose n₁ : ℝ)⁻¹) *
        deriv (fun q : ℝ ↦
          q * deriv (fun r : ℝ ↦ r ^ (n₁ * (n₁ + 1) / 2) * QAnalogue.qBinom r (n₁ + n₂) n₁) q)
          1 =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12 := by
  rw [QAnalogue.deriv_mul_deriv_pow_mul_qBinom_one]
  have hpos : (0 : ℝ) < (n₁ + n₂).choose n₁ :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n₁ n₂))
  have hmul : (((n₁ + n₂).choose n₁ : ℝ)⁻¹) *
      ((n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12 *
        ((n₁ + n₂).choose n₁ : ℝ)) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12 := by
    field_simp [hpos.ne']
  simpa [add_assoc] using hmul

/-- Untied null second moment `E(W^2) = n₁(n₁ + n₂ + 1)(n₂ + 3 n₁(n₁ + n₂ + 1))/12`, unified
across the `Finset.Icc` pmf sum, `Finset.range` sum, finite-population subset sum average,
Bochner integral under `nullSubsetMeasure`, and $q$-derivative at $q = 1$. -/
theorem secondMoment_untied_eq {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : Function.Injective z)
    {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) :
    (∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
        (w : ℝ) ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12) ∧
    (∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
        (w : ℝ) ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12) ∧
    ((∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁,
          (ProbabilityTheory.subsetRankSum z s) ^ 2) / ((n₁ + n₂).choose n₁ : ℝ) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12) ∧
    (∫ s, (ProbabilityTheory.subsetRankSum z s) ^ 2 ∂(ProbabilityTheory.nullSubsetMeasure ι n₁) =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12) ∧
    ((((n₁ + n₂).choose n₁ : ℝ)⁻¹) *
        deriv (fun q : ℝ ↦
          q * deriv (fun r : ℝ ↦ r ^ (n₁ * (n₁ + 1) / 2) * QAnalogue.qBinom r (n₁ + n₂) n₁) q)
          1 =
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12) := by
  have hpos : (0 : ℝ) < (n₁ + n₂).choose n₁ :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n₁ n₂))
  have hrng :
      ∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
          (w : ℝ) ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
        (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12 := by
    simp_rw [nullRankSumProb_natCast_of_injective hz hcard, mul_div_assoc', ← Finset.sum_div]
    have hnat : (12 : ℝ) *
        ∑ w ∈ Finset.range ((n₁ + n₂) * (n₁ + n₂ + 1) / 2 + 1),
          (w : ℝ) ^ 2 * (Nat.Partition.strictExactLenCount w n₁ (Set.Icc 1 (n₁ + n₂)) : ℝ) =
        (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) *
          ((n₁ + n₂).choose n₁ : ℝ) := by
      exact_mod_cast QAnalogue.sum_sq_mul_strictExactLenCount n₁ n₂
    rw [div_eq_iff hpos.ne']
    linarith
  have hIcc :
      ∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
          (w : ℝ) ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
        (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12 := by
    rw [sum_Icc_eq_sum_range_of_injective hz hcard (· ^ 2)]
    exact hrng
  have hpow :
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁,
          (ProbabilityTheory.subsetRankSum z s) ^ 2) / ((n₁ + n₂).choose n₁ : ℝ) =
        (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12 := by
    rw [← sum_Icc_nullRankSumProb_mul_eq_powersetCard hz hcard (· ^ 2)]
    exact hIcc
  have hint :
      ∫ s, (ProbabilityTheory.subsetRankSum z s) ^ 2 ∂(ProbabilityTheory.nullSubsetMeasure ι n₁) =
        (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12 := by
    rw [ProbabilityTheory.integral_nullSubsetMeasure_eq_div_choose, hcard]
    exact hpow
  exact ⟨hIcc, hrng, hpow, hint, inv_choose_mul_deriv_mul_deriv_pow_mul_qBinom_one n₁ n₂⟩

/-- Sum of untied null probabilities over the integer support `Finset.Icc` equals `1`. -/
theorem sum_Icc_nullRankSumProb_eq_one {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) :
    ∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
        ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) = 1 := by
  have h := sum_Icc_nullRankSumProb_mul_eq_powersetCard hz hcard (fun _ ↦ (1 : ℝ))
  simp only [one_mul, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
    mul_one, hcard] at h
  have hpos : (0 : ℝ) < (n₁ + n₂).choose n₁ :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n₁ n₂))
  rwa [div_self hpos.ne'] at h

/-- Untied null variance `Var(W) = E(W^2) - (E(W))^2 = n₁ n₂ (n₁ + n₂ + 1) / 12`, derived both
from the first and second moments and linked to the pmf variance, subset-sum variance
(`variance_subsetRankSum_powersetCard_of_injective` when `2 ≤ n₁ + n₂`), and Bochner variance. -/
theorem variance_untied_eq {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : Function.Injective z)
    {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂) :
    let μ : ℝ := (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2
    let EW2 : ℝ :=
      (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) * ((n₂ : ℝ) + 3 * n₁ * ((n₁ : ℝ) + n₂ + 1)) / 12
    (EW2 - μ ^ 2 = (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12) ∧
    (∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
        ((w : ℝ) - μ) ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
      (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12) ∧
    ((∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁,
          (ProbabilityTheory.subsetRankSum z s - μ) ^ 2) / ((n₁ + n₂).choose n₁ : ℝ) =
      (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12) ∧
    (∫ s, (ProbabilityTheory.subsetRankSum z s - μ) ^ 2
        ∂(ProbabilityTheory.nullSubsetMeasure ι n₁) =
      (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12) := by
  intro μ EW2
  have hdiff : EW2 - μ ^ 2 = (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12 := by
    dsimp only [μ, EW2]; ring
  have h1 := (expectation_untied_eq hz hcard).1
  have h2 := (secondMoment_untied_eq hz hcard).1
  have hsum1 := sum_Icc_nullRankSumProb_eq_one hz hcard
  have hpmf :
      ∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
          ((w : ℝ) - μ) ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
        (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12 := by
    have hexp :
        ∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
            ((w : ℝ) - μ) ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ) =
          (∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
              (w : ℝ) ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ)) -
            2 * μ * (∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
              (w : ℝ) * ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ)) +
            μ ^ 2 * (∑ w ∈ Finset.Icc (n₁ * (n₁ + 1) / 2) (n₁ * (n₁ + 2 * n₂ + 1) / 2),
              ProbabilityTheory.nullRankSumProb z n₁ (w : ℝ)) := by
      simp_rw [show ∀ w : ℝ, (w - μ) ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ w =
          w ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ w -
            2 * μ * (w * ProbabilityTheory.nullRankSumProb z n₁ w) +
            μ ^ 2 * ProbabilityTheory.nullRankSumProb z n₁ w from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, h2, h1, hsum1]
    change EW2 - 2 * μ * μ + μ ^ 2 * 1 = (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12
    linarith [hdiff]
  have hpow :
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁,
          (ProbabilityTheory.subsetRankSum z s - μ) ^ 2) / ((n₁ + n₂).choose n₁ : ℝ) =
        (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12 := by
    rw [← sum_Icc_nullRankSumProb_mul_eq_powersetCard hz hcard (fun w ↦ (w - μ) ^ 2)]
    exact hpmf
  have hint :
      ∫ s, (ProbabilityTheory.subsetRankSum z s - μ) ^ 2
          ∂(ProbabilityTheory.nullSubsetMeasure ι n₁) =
        (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12 := by
    rw [ProbabilityTheory.integral_nullSubsetMeasure_eq_div_choose, hcard]
    exact hpow
  exact ⟨hdiff, hpmf, hpow, hint⟩

/-- Direct bridge to `ProbabilityTheory.variance_subsetRankSum_powersetCard_of_injective` and
`ProbabilityTheory.integral_sq_sub_subsetRankSum_nullSubsetMeasure` when `2 ≤ n₁ + n₂`. -/
theorem variance_untied_eq_variance_subsetRankSum {ι : Type*} [Fintype ι] {z : ι → ℝ}
    (hz : Function.Injective z) {n₁ n₂ : ℕ} (hcard : Fintype.card ι = n₁ + n₂)
    (hN2 : 2 ≤ n₁ + n₂) :
    (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁,
        (ProbabilityTheory.subsetRankSum z s - (n₁ : ℝ) * ((n₁ : ℝ) + n₂ + 1) / 2) ^ 2) /
      ((n₁ + n₂).choose n₁ : ℝ) =
      (n₁ : ℝ) * n₂ * ((n₁ : ℝ) + n₂ + 1) / 12 := by
  have hvar := ProbabilityTheory.variance_subsetRankSum_powersetCard_of_injective hz
    (hcard ▸ hN2) (hcard ▸ Nat.le_add_right n₁ n₂)
  rw [hcard] at hvar
  simpa [Nat.add_sub_cancel_left, Nat.cast_add, add_assoc] using hvar

end UntiedRankSum

end Papers.arxiv_2409_05741
