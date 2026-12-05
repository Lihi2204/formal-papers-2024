module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Dickens, Eric Bax, Alexander
   Saydakov, "Key Compression Limits for $k$-Minimum Value Sketches", arXiv:2409.02852 (v1),
   https://arxiv.org/abs/2409.02852. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Entropy of the $k$-Least Subset Distribution

Formalizes the discrete distribution over size-`k` subsets formed by taking the `k` least
elements of a uniformly random size-`n` subset of `Fin s`, together with its combinatorial
decomposition (`pj_def`, `pk_def`, `hkn_one_term`, `two_terms`), empirical-entropy identities
(`emp_mean_sec`, `eq:expectation-over-j-again`), and exact sequential chain-rule decomposition
from Section 6 and Appendix B of Dickens, Bax, and Saydakov (`arXiv:2409.02852v1`).

## Main declarations

- `NSubset`, `card_NSubset`, `nonempty_NSubset`: size-`n` subsets of `Fin s`.
- `leastKSubset`, `leastKSubset_subset`, `card_leastKSubset`, `leastKSubset_eq_iff`: selection
  of the `k` least elements of a `Finset (Fin s)` and its exact fiber characterization.
- `subsetKLeastPMF`, `subsetKLeastPMF_apply`, `entropyKLeast`, `entropyKLeastBits`,
  `entropyKLeastBits_eq_div_log_two`: probability mass function and discrete entropies $H_{K|N}$
  in nats and bits.
- `kthLeastProb`, `condSubsetProb`, `sum_kthLeastProb_eq_one`, `card_subset_max_eq`,
  `entropyKLeast_eq_one_term`, `entropyKLeast_eq_two_terms`, `entropyKLeast_eq_log_choose_sub`:
  combinatorial decomposition into $p_j$ and $p_k$.
- `expectation_neg_log_prod_eq_entropyKLeast`, `expectation_uniform_neg_log_subsetKLeastPMF`,
  `neg_log_prod_eq_sum_logs`, `neg_log_prod_le_emp_upper`, `neg_log_prod_le_emp_ratio`,
  `emp_lower_le_neg_log_prod`: empirical-entropy identities and sample bounds.
- `entropyKLeast_succ`, `entropyKLeast_eq_sum_chain`: one-step Shannon grouping recursion and
  exact sequential chain-rule decomposition.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_02852

open scoped BigOperators ENNReal NNReal

/-! ## Section 1: Size-`n` Subsets, `k`-Least Selection, and `subsetKLeastPMF` -/

/-- Type of size-`n` subsets of `Fin s`. -/
abbrev NSubset (s n : ℕ) : Type :=
  {A : Finset (Fin s) // A.card = n}

/-- Cardinality of `NSubset s n` equals `Nat.choose s n`. -/
theorem card_NSubset (s n : ℕ) : Fintype.card (NSubset s n) = Nat.choose s n := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- `NSubset s n` is nonempty whenever `n ≤ s`. -/
theorem nonempty_NSubset {s n : ℕ} (hns : n ≤ s) : Nonempty (NSubset s n) :=
  ⟨⟨(Finset.univ : Finset (Fin n)).map (Fin.castLEEmb hns), by simp⟩⟩

/-- The `k` least elements of `A : Finset (Fin s)`: those `x ∈ A` with strictly fewer than `k`
elements of `A` strictly below `x`. -/
def leastKSubset {s : ℕ} (k : ℕ) (A : Finset (Fin s)) : Finset (Fin s) :=
  A.filter fun x ↦ (A.filter (· < x)).card < k

/-- Unapplied definitional equation for `leastKSubset`. -/
theorem leastKSubset_def {s : ℕ} (k : ℕ) :
    (leastKSubset (s := s) k) = fun A ↦ A.filter fun x ↦ (A.filter (· < x)).card < k := by
  rfl

/-- Applied evaluation rule for `leastKSubset`. -/
@[simp]
theorem leastKSubset_apply {s : ℕ} (k : ℕ) (A : Finset (Fin s)) :
    leastKSubset k A = A.filter fun x ↦ (A.filter (· < x)).card < k := by
  rfl

/-- Membership characterization for `leastKSubset`. -/
theorem mem_leastKSubset {s k : ℕ} {A : Finset (Fin s)} {x : Fin s} :
    x ∈ leastKSubset k A ↔ x ∈ A ∧ (A.filter (· < x)).card < k := by
  rw [leastKSubset_apply, Finset.mem_filter]

/-- `leastKSubset k A` is a subset of `A`. -/
theorem leastKSubset_subset {s : ℕ} (k : ℕ) (A : Finset (Fin s)) :
    leastKSubset k A ⊆ A :=
  Finset.filter_subset _ A

private lemma rank_lt_rank_of_lt {s : ℕ} {A : Finset (Fin s)} {x y : Fin s}
    (hx : x ∈ A) (_hy : y ∈ A) (hxy : x < y) :
    (A.filter (· < x)).card < (A.filter (· < y)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩)
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hxy⟩
  · exact Finset.mem_filter.mpr ⟨hx, hxy⟩
  · simp

private lemma rank_injOn {s : ℕ} (A : Finset (Fin s)) :
    Set.InjOn (fun x ↦ (A.filter (· < x)).card) A := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd hxy (Nat.ne_of_lt (rank_lt_rank_of_lt hx hy hlt))
  · rfl
  · exact absurd hxy.symm (Nat.ne_of_lt (rank_lt_rank_of_lt hy hx hgt))

private lemma rank_lt_card {s : ℕ} {A : Finset (Fin s)} {x : Fin s} (hx : x ∈ A) :
    (A.filter (· < x)).card < A.card := by
  have hsub : A.filter (· < x) ⊆ A.erase x := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact Finset.mem_erase.mpr ⟨ne_of_lt hz.2, hz.1⟩
  have hle : (A.filter (· < x)).card ≤ (A.erase x).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hle
  exact Nat.lt_of_le_of_lt hle (Nat.pred_lt (Finset.card_ne_zero_of_mem hx))

private lemma image_rank_eq_range {s : ℕ} (A : Finset (Fin s)) :
    A.image (fun x ↦ (A.filter (· < x)).card) = Finset.range A.card := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (rank_lt_card hx)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rank_injOn A)]

/-- Exact cardinality of `leastKSubset k A` equals `min k A.card`. -/
theorem card_leastKSubset_eq_min {s : ℕ} (k : ℕ) (A : Finset (Fin s)) :
    (leastKSubset k A).card = min k A.card := by
  have hinj : Set.InjOn (fun x ↦ (A.filter (· < x)).card) (leastKSubset k A) :=
    (rank_injOn A).mono (leastKSubset_subset k A)
  have himg : (leastKSubset k A).image (fun x ↦ (A.filter (· < x)).card) =
      Finset.range (min k A.card) := by
    ext y
    simp only [Finset.mem_image, mem_leastKSubset, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨x, ⟨hxA, hxk⟩, rfl⟩
      exact ⟨hxk, rank_lt_card hxA⟩
    · rintro ⟨hyk, hyA⟩
      have hymem : y ∈ A.image (fun x ↦ (A.filter (· < x)).card) := by
        rw [image_rank_eq_range]
        exact Finset.mem_range.mpr hyA
      rcases Finset.mem_image.mp hymem with ⟨x, hxA, rfl⟩
      exact ⟨x, ⟨hxA, hyk⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

/-- When `k ≤ A.card`, `leastKSubset k A` has cardinality `k`. -/
theorem card_leastKSubset {s k : ℕ} {A : Finset (Fin s)} (hkA : k ≤ A.card) :
    (leastKSubset k A).card = k := by
  rw [card_leastKSubset_eq_min, Nat.min_eq_left hkA]

/-- Exact fiber characterization: for `1 ≤ k ≤ A.card` and `B.card = k`, `leastKSubset k A = B`
iff `B ⊆ A` and every element of `A \ B` is strictly greater than `B.max'`. -/
theorem leastKSubset_eq_iff {s k : ℕ} {A B : Finset (Fin s)}
    (hk : 1 ≤ k) (hkA : k ≤ A.card) (hB : B.card = k) :
    leastKSubset k A = B ↔
      B ⊆ A ∧ ∀ y ∈ A \ B, B.max' (Finset.card_pos.mp (hB.symm ▸ hk)) < y := by
  have hBne : B.Nonempty := Finset.card_pos.mp (hB.symm ▸ hk)
  constructor
  · rintro rfl
    refine ⟨leastKSubset_subset k A, fun y hy ↦ ?_⟩
    rw [Finset.mem_sdiff] at hy
    rcases hy with ⟨hyA, hyNot⟩
    have hyRank : k ≤ (A.filter (· < y)).card := by
      rw [mem_leastKSubset, not_and, not_lt] at hyNot
      exact hyNot hyA
    have hmaxMem : (leastKSubset k A).max' hBne ∈ A ∧
        (A.filter (· < (leastKSubset k A).max' hBne)).card < k :=
      mem_leastKSubset.mp (Finset.max'_mem _ hBne)
    by_contra hle
    simp only [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hmaxMem
      omega
    · have hrank := rank_lt_rank_of_lt hyA hmaxMem.1 hlt
      omega
  · rintro ⟨hBA, hgt⟩
    refine (Finset.eq_of_subset_of_card_le (s := B) (t := leastKSubset k A) ?_ ?_).symm
    · intro x hxB
      rw [mem_leastKSubset]
      refine ⟨hBA hxB, ?_⟩
      have hsub : A.filter (· < x) ⊆ B.erase x := by
        intro z hz
        rw [Finset.mem_filter] at hz
        refine Finset.mem_erase.mpr ⟨ne_of_lt hz.2, ?_⟩
        by_contra hzNotB
        have hlt := hgt z (Finset.mem_sdiff.mpr ⟨hz.1, hzNotB⟩)
        have hle := Finset.le_max' B x hxB
        exact absurd (lt_of_le_of_lt hle hlt) (lt_asymm hz.2)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxB, hB] at hcard
      omega
    · rw [card_leastKSubset hkA, hB]

/-- For a nonempty `A : Finset (Fin s)`, `leastKSubset 1 A` is `{A.min' _}`. -/
theorem leastKSubset_one_eq_singleton {s : ℕ} {A : Finset (Fin s)} (hA : A.Nonempty) :
    leastKSubset 1 A = {A.min' hA} := by
  have hkA : 1 ≤ A.card := Finset.card_pos.mpr hA
  rw [leastKSubset_eq_iff (le_refl 1) hkA (Finset.card_singleton (A.min' hA))]
  refine ⟨Finset.singleton_subset_iff.mpr (Finset.min'_mem A hA), fun y hy ↦ ?_⟩
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
  rw [Finset.max'_singleton]
  exact lt_of_le_of_ne (Finset.min'_le A y hy.1) (Ne.symm hy.2)

/-- For `1 ≤ k ≤ A.card`, the minimum element of `leastKSubset k A` equals `A.min'`. -/
theorem min'_leastKSubset {s k : ℕ} {A : Finset (Fin s)} (hk : 1 ≤ k) (hkA : k ≤ A.card) :
    (leastKSubset k A).min' (Finset.card_pos.mp ((card_leastKSubset hkA).symm ▸ hk)) =
      A.min' (Finset.card_pos.mp (lt_of_lt_of_le hk hkA)) := by
  have hAne : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk hkA)
  have hLne : (leastKSubset k A).Nonempty :=
    Finset.card_pos.mp ((card_leastKSubset hkA).symm ▸ hk)
  refine le_antisymm ?_ (Finset.min'_le A _ (leastKSubset_subset k A (Finset.min'_mem _ hLne)))
  refine Finset.min'_le _ _ ?_
  rw [mem_leastKSubset]
  refine ⟨Finset.min'_mem A hAne, ?_⟩
  have hemp : A.filter (· < A.min' hAne) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
    exact fun hz ↦ Finset.min'_le A z hz
  rw [hemp, Finset.card_empty]
  exact hk

/-- Map selecting the `k` least elements from an `NSubset s n` when `k ≤ n`. -/
def leastKSubsetMap {s n k : ℕ} (hkn : k ≤ n) (A : NSubset s n) : NSubset s k :=
  ⟨leastKSubset k A.1, card_leastKSubset (A.2.symm ▸ hkn)⟩

/-- Definitional unfolding of `leastKSubsetMap`. -/
theorem leastKSubsetMap_def {s n k : ℕ} (hkn : k ≤ n) :
    leastKSubsetMap (s := s) hkn =
      fun A ↦ ⟨leastKSubset k A.1, card_leastKSubset (A.2.symm ▸ hkn)⟩ := by
  rfl

/-- Evaluation of the underlying `Finset` of `leastKSubsetMap`. -/
@[simp]
theorem leastKSubsetMap_apply {s n k : ℕ} (hkn : k ≤ n) (A : NSubset s n) :
    (leastKSubsetMap hkn A).1 = leastKSubset k A.1 := by
  rfl

/-- Distribution over `NSubset s k` obtained by drawing `A : NSubset s n` uniformly at random
and taking `leastKSubset k A`. -/
def subsetKLeastPMF {s n k : ℕ} (_hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    PMF (NSubset s k) :=
  (@PMF.uniformFintype (NSubset s n) inferInstance (nonempty_NSubset hns)).map
    (leastKSubsetMap hkn)

/-- Definitional unfolding of `subsetKLeastPMF`. -/
theorem subsetKLeastPMF_def {s n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    subsetKLeastPMF hk hkn hns =
      (@PMF.uniformFintype (NSubset s n) inferInstance (nonempty_NSubset hns)).map
        (leastKSubsetMap hkn) := by
  rfl

/-- Natural-logarithm Shannon entropy $H_{K|N}$ of `subsetKLeastPMF`. -/
def entropyKLeast {s n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (subsetKLeastPMF hk hkn hns)

/-- Definitional unfolding of `entropyKLeast`. -/
theorem entropyKLeast_def {s n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    entropyKLeast hk hkn hns =
      InformationTheory.pmfShannonEntropyReal (subsetKLeastPMF hk hkn hns) := by
  rfl

/-- `entropyKLeast` is nonnegative. -/
theorem entropyKLeast_nonneg {s n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    0 ≤ entropyKLeast hk hkn hns :=
  InformationTheory.pmfShannonEntropyReal_nonneg _

/-- Base-2 Shannon entropy (in bits) of `subsetKLeastPMF`. -/
def entropyKLeastBits {s n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) : ℝ :=
  InformationTheory.pmfEntropyBase 2 (subsetKLeastPMF hk hkn hns)

/-- Definitional unfolding of `entropyKLeastBits`. -/
theorem entropyKLeastBits_def {s n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    entropyKLeastBits hk hkn hns =
      InformationTheory.pmfEntropyBase 2 (subsetKLeastPMF hk hkn hns) := by
  rfl

/-- `entropyKLeastBits` equals `entropyKLeast` divided by `Real.log 2`. -/
theorem entropyKLeastBits_eq_div_log_two {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    entropyKLeastBits hk hkn hns = entropyKLeast hk hkn hns / Real.log 2 := by
  rw [entropyKLeastBits_def, entropyKLeast_def, InformationTheory.pmfEntropyBase_def,
    InformationTheory.pmfShannonEntropyReal_def]
  norm_num

/-- `entropyKLeastBits` is nonnegative. -/
theorem entropyKLeastBits_nonneg {s n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    0 ≤ entropyKLeastBits hk hkn hns :=
  InformationTheory.pmfEntropyBase_nonneg 2 _

/-! ## Section 2: Combinatorial Fiber Counts, `p_j`, `p_k`, and Exact Entropy Formulas -/

private lemma card_finset_gt_eq {s : ℕ} (m : Fin s) :
    ((Finset.univ : Finset (Fin s)).filter (m < ·)).card = s - 1 - m.1 := by
  have himg : ((Finset.univ : Finset (Fin s)).filter (m < ·)).image Fin.val =
      Finset.Ico (m.1 + 1) s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, a.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
  omega

private lemma card_finset_lt_eq {s : ℕ} (m : Fin s) :
    ((Finset.univ : Finset (Fin s)).filter (· < m)).card = m.1 := by
  have himg : ((Finset.univ : Finset (Fin s)).filter (· < m)).image Fin.val =
      Finset.range m.1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, lt_trans hx m.isLt⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Number of size-`n` subsets `A` of `Fin s` whose `k` least elements equal `B`, with
`m = B.1.max'`, equals `Nat.choose (s - 1 - m.1) (n - k)`. -/
theorem card_fiber_leastKSubset {s n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (B : NSubset s k) :
    (Finset.univ.filter fun A : NSubset s n ↦ leastKSubsetMap hkn A = B).card =
      Nat.choose (s - 1 - (B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk))).1) (n - k) := by
  set m : Fin s := B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk))
  set upper : Finset (Fin s) := (Finset.univ : Finset (Fin s)).filter (m < ·)
  rw [← card_finset_gt_eq m, ← Finset.card_powersetCard (n - k) upper]
  refine Finset.card_bij
    (fun A _ ↦ A.1 \ B.1)
    (fun A hA ↦ ?_)
    (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_)
    (fun C hC ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff,
      leastKSubsetMap_apply] at hA
    have hA_card : k ≤ A.1.card := A.2.symm ▸ hkn
    have hfib := (leastKSubset_eq_iff hk hA_card B.2).mp hA
    rw [Finset.mem_powersetCard]
    refine ⟨fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfib.2 y hy⟩, ?_⟩
    rw [Finset.card_sdiff_of_subset hfib.1, A.2, B.2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff,
      leastKSubsetMap_apply] at hA₁ hA₂
    have h1 := ((leastKSubset_eq_iff hk (A₁.2.symm ▸ hkn) B.2).mp hA₁).1
    have h2 := ((leastKSubset_eq_iff hk (A₂.2.symm ▸ hkn) B.2).mp hA₂).1
    apply Subtype.ext
    rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
  · rw [Finset.mem_powersetCard] at hC
    have hdisj : Disjoint B.1 C := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      have hx_le : x ≤ m := Finset.le_max' B.1 x hxB
      have hx_gt : m < x := (Finset.mem_filter.mp (hC.1 hxC)).2
      exact absurd (lt_of_le_of_lt hx_le hx_gt) (lt_irrefl x)
    have hcard : (B.1 ∪ C).card = n := by
      rw [Finset.card_union_of_disjoint hdisj, B.2, hC.2]
      omega
    refine ⟨⟨B.1 ∪ C, hcard⟩, ?_, Finset.union_sdiff_cancel_left hdisj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff,
      leastKSubsetMap_apply]
    rw [leastKSubset_eq_iff hk (hcard.symm ▸ hkn) B.2]
    refine ⟨Finset.subset_union_left, fun y hy ↦ ?_⟩
    rw [Finset.union_sdiff_cancel_left hdisj] at hy
    exact (Finset.mem_filter.mp (hC.1 hy)).2

private lemma subsetKLeastPMF_apply_ennreal {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) (B : NSubset s k) :
    subsetKLeastPMF hk hkn hns B =
      (Nat.choose (s - 1 - (B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk))).1) (n - k) : ℝ≥0∞) *
        (Nat.choose s n : ℝ≥0∞)⁻¹ := by
  rw [subsetKLeastPMF_def, PMF.map_apply, tsum_fintype]
  trans ∑ A ∈ Finset.univ.filter (fun A : NSubset s n ↦ leastKSubsetMap hkn A = B),
      (Nat.choose s n : ℝ≥0∞)⁻¹
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs <;> simp_all [PMF.uniformFintype_apply]
  · rw [Finset.sum_const, nsmul_eq_mul, card_fiber_leastKSubset hk hkn B]

/-- Pointwise `.toReal` evaluation of `subsetKLeastPMF`. -/
@[simp]
theorem subsetKLeastPMF_apply {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) (B : NSubset s k) :
    (subsetKLeastPMF hk hkn hns B).toReal =
      (Nat.choose (s - 1 - (B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk))).1) (n - k) : ℝ) /
        (Nat.choose s n : ℝ) := by
  rw [subsetKLeastPMF_apply_ennreal hk hkn hns B, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Probability `p_j` that the `k`-th least element (1-indexed, `1 ≤ j ≤ s`) of a uniform
size-`n` subset of `Fin s` equals `j`. -/
def kthLeastProb (k n s j : ℕ) : ℝ :=
  (Nat.choose (j - 1) (k - 1) * Nat.choose (s - j) (n - k) : ℝ) / (Nat.choose s n : ℝ)

/-- Unapplied definitional equation for `kthLeastProb`. -/
theorem kthLeastProb_def (k n s : ℕ) :
    kthLeastProb k n s = fun j ↦
      (Nat.choose (j - 1) (k - 1) * Nat.choose (s - j) (n - k) : ℝ) / (Nat.choose s n : ℝ) := by
  rfl

/-- Applied evaluation rule for `kthLeastProb`. -/
@[simp]
theorem kthLeastProb_apply (k n s j : ℕ) :
    kthLeastProb k n s j =
      (Nat.choose (j - 1) (k - 1) * Nat.choose (s - j) (n - k) : ℝ) / (Nat.choose s n : ℝ) := by
  rfl

/-- Conditional probability `p_k = 1 / C(j - 1, k - 1)` of a specific size-`k` subset given
that its `k`-th (greatest) element is `j`. -/
def condSubsetProb (k j : ℕ) : ℝ :=
  (Nat.choose (j - 1) (k - 1) : ℝ)⁻¹

/-- Unapplied definitional equation for `condSubsetProb`. -/
theorem condSubsetProb_def (k : ℕ) :
    condSubsetProb k = fun j ↦ (Nat.choose (j - 1) (k - 1) : ℝ)⁻¹ := by
  rfl

/-- Applied evaluation rule for `condSubsetProb`. -/
@[simp]
theorem condSubsetProb_apply (k j : ℕ) :
    condSubsetProb k j = (Nat.choose (j - 1) (k - 1) : ℝ)⁻¹ := by
  rfl

/-- `kthLeastProb` is always nonnegative. -/
theorem kthLeastProb_nonneg (k n s j : ℕ) : 0 ≤ kthLeastProb k n s j := by
  rw [kthLeastProb_apply]
  positivity

/-- For `1 ≤ j < k`, `kthLeastProb k n s j = 0`. -/
theorem kthLeastProb_eq_zero_of_lt {k n s j : ℕ} (_hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj : j < k) :
    kthLeastProb k n s j = 0 := by
  have hlt : j - 1 < k - 1 := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- For `s - n + k < j ≤ s` with `k ≤ n ≤ s`, `kthLeastProb k n s j = 0`. -/
theorem kthLeastProb_eq_zero_of_gt {k n s j : ℕ}
    (hkn : k ≤ n) (hns : n ≤ s) (hj : s - n + k < j) (hjs : j ≤ s) :
    kthLeastProb k n s j = 0 := by
  have hlt : s - j < n - k := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- For `1 ≤ k ≤ n ≤ s` and `k ≤ j ≤ s - n + k`, `kthLeastProb k n s j` is strictly positive. -/
theorem kthLeastProb_pos {k n s j : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) (hjk : k ≤ j) (hjs : j ≤ s - n + k) :
    0 < kthLeastProb k n s j := by
  rw [kthLeastProb_apply]
  have h1 : 0 < Nat.choose (j - 1) (k - 1) := Nat.choose_pos (by omega)
  have h2 : 0 < Nat.choose (s - j) (n - k) := Nat.choose_pos (by omega)
  have h3 : 0 < Nat.choose s n := Nat.choose_pos hns
  positivity

/-- For `1 ≤ k ≤ j`, `condSubsetProb k j` is strictly positive. -/
theorem condSubsetProb_pos {k j : ℕ} (hk : 1 ≤ k) (hjk : k ≤ j) :
    0 < condSubsetProb k j := by
  rw [condSubsetProb_apply]
  have h1 : 0 < Nat.choose (j - 1) (k - 1) := Nat.choose_pos (by omega)
  positivity

/-- Product identity `p_j * p_k = C(s - j, n - k) / C(s, n)` for `1 ≤ k ≤ j`. -/
theorem kthLeastProb_mul_condSubsetProb {k n s j : ℕ} (hk : 1 ≤ k) (hjk : k ≤ j) :
    kthLeastProb k n s j * condSubsetProb k j =
      (Nat.choose (s - j) (n - k) : ℝ) / (Nat.choose s n : ℝ) := by
  rw [kthLeastProb_apply, condSubsetProb_apply]
  have hne : (Nat.choose (j - 1) (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hne]

/-- At `k = 1`, `kthLeastProb 1 n s j` simplifies to `C(s - j, n - 1) / C(s, n)`. -/
theorem kthLeastProb_one (n s j : ℕ) :
    kthLeastProb 1 n s j = (Nat.choose (s - j) (n - 1) : ℝ) / (Nat.choose s n : ℝ) := by
  simp

/-- Number of size-`k` subsets of `Fin s` whose maximum element is `m` equals
`Nat.choose m.1 (k - 1)`. -/
theorem card_subset_max_eq {s k : ℕ} (hk : 1 ≤ k) (m : Fin s) :
    (Finset.univ.filter fun B : NSubset s k ↦
        B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk)) = m).card =
      Nat.choose m.1 (k - 1) := by
  set lower : Finset (Fin s) := (Finset.univ : Finset (Fin s)).filter (· < m)
  rw [← card_finset_lt_eq m, ← Finset.card_powersetCard (k - 1) lower]
  refine Finset.card_bij
    (fun B _ ↦ B.1.erase m)
    (fun B hB ↦ ?_)
    (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_)
    (fun C hC ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    have hmMem : m ∈ B.1 := by
      rw [← hB]
      exact Finset.max'_mem _ _
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Finset.mem_erase] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact lt_of_le_of_ne (hB ▸ Finset.le_max' B.1 x hx.2) hx.1
    · rw [Finset.card_erase_of_mem hmMem, B.2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
    have hm1 : m ∈ B₁.1 := hB₁ ▸ Finset.max'_mem _ _
    have hm2 : m ∈ B₂.1 := hB₂ ▸ Finset.max'_mem _ _
    apply Subtype.ext
    rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, hEq]
  · rw [Finset.mem_powersetCard] at hC
    have hmNot : m ∉ C := fun hmC ↦ lt_irrefl m (Finset.mem_filter.mp (hC.1 hmC)).2
    have hcard : (insert m C).card = k := by
      rw [Finset.card_insert_of_notMem hmNot, hC.2]
      omega
    refine ⟨⟨insert m C, hcard⟩, ?_, Finset.erase_insert hmNot⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine (Finset.max'_eq_iff _ _ m).mpr ⟨Finset.mem_insert_self m C, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxC
    · exact le_rfl
    · exact (Finset.mem_filter.mp (hC.1 hxC)).2.le

/-- The pushforward of `subsetKLeastPMF` under the maximum-element map `B ↦ B.1.max'` has
probability mass `kthLeastProb k n s (m.1 + 1)` at `m : Fin s`. -/
theorem map_max_subsetKLeastPMF_toReal {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) (m : Fin s) :
    ((subsetKLeastPMF hk hkn hns).map
        (fun B : NSubset s k ↦ B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk))) m).toReal =
      kthLeastProb k n s (m.1 + 1) := by
  set f : NSubset s k → Fin s := fun B ↦ B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk))
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun B _ ↦ by
    split_ifs
    · exact (subsetKLeastPMF hk hkn hns).apply_ne_top B
    · exact ENNReal.zero_ne_top)]
  trans ∑ B ∈ Finset.univ.filter (fun B : NSubset s k ↦
        B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk)) = m),
      (Nat.choose (s - 1 - m.1) (n - k) : ℝ) / (Nat.choose s n : ℝ)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    split_ifs <;> simp_all [f, subsetKLeastPMF_apply]
  · rw [Finset.sum_const, nsmul_eq_mul, card_subset_max_eq hk m,
      kthLeastProb_apply, show m.1 + 1 - 1 = m.1 from rfl,
      show s - (m.1 + 1) = s - 1 - m.1 by omega, mul_div_assoc]

private lemma sum_Icc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a c, f j =
      (∑ j ∈ Finset.Icc a b, f j) + ∑ j ∈ Finset.Ioc b c, f j := by
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1
    rw [Finset.mem_Ioc] at hx2
    omega
  have hunion : Finset.Icc a b ∪ Finset.Ioc b c = Finset.Icc a c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma sum_Icc_split_Ico {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a c, f j =
      (∑ j ∈ Finset.Ico a b, f j) + ∑ j ∈ Finset.Icc b c, f j := by
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Icc b c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1
    rw [Finset.mem_Icc] at hx2
    omega
  have hunion : Finset.Ico a b ∪ Finset.Icc b c = Finset.Icc a c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj]

/-- The probabilities `kthLeastProb k n s j` sum to `1` over `j ∈ Finset.Icc k s`. -/
theorem sum_kthLeastProb_eq_one {k n s : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    ∑ j ∈ Finset.Icc k s, kthLeastProb k n s j = 1 := by
  set pmax := (subsetKLeastPMF hk hkn hns).map
    (fun B : NSubset s k ↦ B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk)))
  have hpmax_one : ∑ m : Fin s, pmax m = 1 :=
    (tsum_fintype fun m : Fin s ↦ pmax m).symm.trans pmax.tsum_coe
  have hpmax_sum : ∑ m : Fin s, (pmax m).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun m _ ↦ pmax.apply_ne_top m), hpmax_one, ENNReal.toReal_one]
  dsimp only [pmax] at hpmax_sum
  have hsum1 : ∑ m : Fin s, kthLeastProb k n s (m.1 + 1) = 1 := by
    simpa only [map_max_subsetKLeastPMF_toReal hk hkn hns] using hpmax_sum
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ kthLeastProb k n s (i + 1))] at hsum1
  have hIcc1 : ∑ j ∈ Finset.Icc 1 s, kthLeastProb k n s j = 1 := by
    rw [← hsum1]
    refine (Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
        rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ rfl)).symm
  have hks : k ≤ s := le_trans hkn hns
  have hsplit := sum_Icc_split_Ico hk hks (kthLeastProb k n s)
  have hzero : ∑ j ∈ Finset.Ico 1 k, kthLeastProb k n s j = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      kthLeastProb_eq_zero_of_lt hk (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  linarith

/-- The probabilities `kthLeastProb k n s j` sum to `1` over the support
`Finset.Icc k (s - n + k)`. -/
theorem sum_kthLeastProb_Icc_supp_eq_one {k n s : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    ∑ j ∈ Finset.Icc k (s - n + k), kthLeastProb k n s j = 1 := by
  have hsplit := sum_Icc_split (by omega : k ≤ s - n + k) (by omega : s - n + k ≤ s)
    (kthLeastProb k n s)
  have hzero : ∑ j ∈ Finset.Ioc (s - n + k) s, kthLeastProb k n s j = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      kthLeastProb_eq_zero_of_gt hkn hns (Finset.mem_Ioc.mp hj).1 (Finset.mem_Ioc.mp hj).2
  linarith [sum_kthLeastProb_eq_one hk hkn hns]

/-- Expression (`hkn_one_term`) writing `entropyKLeast` as a sum over the `k`-th least
element `j ∈ Finset.Icc k s`. -/
theorem entropyKLeast_eq_one_term {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    entropyKLeast hk hkn hns =
      - ∑ j ∈ Finset.Icc k s,
          kthLeastProb k n s j * Real.log (kthLeastProb k n s j * condSubsetProb k j) := by
  classical
  set f : NSubset s k → Fin s := fun B ↦ B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk))
  rw [entropyKLeast_def, InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (fun B _ ↦ Finset.mem_univ (f B))]
  have hfib : ∀ m : Fin s,
      (∑ B ∈ Finset.univ with f B = m, Real.negMulLog (subsetKLeastPMF hk hkn hns B).toReal) =
        - (kthLeastProb k n s (m.1 + 1) *
            Real.log (kthLeastProb k n s (m.1 + 1) * condSubsetProb k (m.1 + 1))) := by
    intro m
    have hconst : ∀ B ∈ Finset.univ.filter (fun B : NSubset s k ↦ f B = m),
        Real.negMulLog (subsetKLeastPMF hk hkn hns B).toReal =
          - (Nat.choose (s - 1 - m.1) (n - k) : ℝ) / (Nat.choose s n : ℝ) *
            Real.log ((Nat.choose (s - 1 - m.1) (n - k) : ℝ) / (Nat.choose s n : ℝ)) := by
      intro B hB
      have hfm : B.1.max' (Finset.card_pos.mp (B.2.symm ▸ hk)) = m := (Finset.mem_filter.mp hB).2
      rw [subsetKLeastPMF_apply, hfm, Real.negMulLog_def]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_subset_max_eq hk m]
    by_cases hmk : m.1 + 1 < k
    · have hc0 : Nat.choose m.1 (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hp0 : kthLeastProb k n s (m.1 + 1) = 0 :=
        kthLeastProb_eq_zero_of_lt hk (Nat.le_add_left 1 m.1) hmk
      rw [hc0, hp0]
      simp
    · have hkm : k ≤ m.1 + 1 := Nat.le_of_not_lt hmk
      have hprod := kthLeastProb_mul_condSubsetProb (n := n) (s := s) hk hkm
      rw [show s - (m.1 + 1) = s - 1 - m.1 by omega] at hprod
      rw [← hprod, kthLeastProb_apply, condSubsetProb_apply]
      have hne : (Nat.choose (m.1 + 1 - 1) (k - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [show m.1 + 1 - 1 = m.1 from rfl] at hne ⊢
      rw [show s - (m.1 + 1) = s - 1 - m.1 by omega]
      field_simp [hne]
  simp_rw [hfib, Finset.sum_neg_distrib, neg_inj]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ kthLeastProb k n s (i + 1) *
    Real.log (kthLeastProb k n s (i + 1) * condSubsetProb k (i + 1)))]
  have hIcc1 : (∑ i ∈ Finset.range s, kthLeastProb k n s (i + 1) *
        Real.log (kthLeastProb k n s (i + 1) * condSubsetProb k (i + 1))) =
      ∑ j ∈ Finset.Icc 1 s, kthLeastProb k n s j *
        Real.log (kthLeastProb k n s j * condSubsetProb k j) := by
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
        rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hIcc1, sum_Icc_split_Ico hk (le_trans hkn hns)]
  have hzero : (∑ j ∈ Finset.Ico 1 k, kthLeastProb k n s j *
      Real.log (kthLeastProb k n s j * condSubsetProb k j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [kthLeastProb_eq_zero_of_lt hk (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2,
        zero_mul]
  rw [hzero, zero_add]

/-- Two-term decomposition (`two_terms`) splitting `entropyKLeast` into the entropy of `p_j`
and the expected conditional log-cardinality. -/
theorem entropyKLeast_eq_two_terms {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    entropyKLeast hk hkn hns =
      (- ∑ j ∈ Finset.Icc k s, kthLeastProb k n s j * Real.log (kthLeastProb k n s j)) +
        (- ∑ j ∈ Finset.Icc k s, kthLeastProb k n s j * Real.log (condSubsetProb k j)) := by
  rw [entropyKLeast_eq_one_term hk hkn hns, ← neg_add, neg_inj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : k ≤ j := (Finset.mem_Icc.mp hj).1
  by_cases hpj : kthLeastProb k n s j = 0
  · rw [hpj]
    simp
  · have hpk : condSubsetProb k j ≠ 0 := (condSubsetProb_pos hk hjk).ne'
    rw [Real.log_mul hpj hpk, mul_add]

/-- Exact combinatorial identity expressing `entropyKLeast` as
`log C(s, n) - ∑ j ∈ Icc k (s - n + k), p_j * log C(s - j, n - k)`. -/
theorem entropyKLeast_eq_log_choose_sub {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    entropyKLeast hk hkn hns =
      Real.log (Nat.choose s n) -
        ∑ j ∈ Finset.Icc k (s - n + k),
          kthLeastProb k n s j * Real.log (Nat.choose (s - j) (n - k)) := by
  rw [entropyKLeast_eq_one_term hk hkn hns]
  have hsplit := sum_Icc_split (by omega : k ≤ s - n + k) (by omega : s - n + k ≤ s)
    (fun j ↦ kthLeastProb k n s j * Real.log (kthLeastProb k n s j * condSubsetProb k j))
  have hzero : (∑ j ∈ Finset.Ioc (s - n + k) s, kthLeastProb k n s j *
      Real.log (kthLeastProb k n s j * condSubsetProb k j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [kthLeastProb_eq_zero_of_gt hkn hns (Finset.mem_Ioc.mp hj).1 (Finset.mem_Ioc.mp hj).2,
        zero_mul]
  rw [hsplit, hzero, add_zero]
  have hterm : ∀ j ∈ Finset.Icc k (s - n + k),
      kthLeastProb k n s j * Real.log (kthLeastProb k n s j * condSubsetProb k j) =
        kthLeastProb k n s j * Real.log (Nat.choose (s - j) (n - k)) -
          kthLeastProb k n s j * Real.log (Nat.choose s n) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [kthLeastProb_mul_condSubsetProb hk hj.1]
    have hnum : (Nat.choose (s - j) (n - k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hden : (Nat.choose s n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hns).ne'
    rw [Real.log_div hnum hden, mul_sub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_kthLeastProb_Icc_supp_eq_one hk hkn hns, one_mul]
  ring

/-- At `k = 1` and `n = 1` (`1 ≤ s`), `entropyKLeast = Real.log s`. -/
theorem entropyKLeast_one_one {s : ℕ} (hs : 1 ≤ s) :
    entropyKLeast (le_refl 1) (le_refl 1) hs = Real.log s := by
  rw [entropyKLeast_eq_log_choose_sub (le_refl 1) (le_refl 1) hs]
  simp [Nat.choose_one_right]

/-- At `k = n` (`1 ≤ n ≤ s`), `entropyKLeast = Real.log (Nat.choose s n)`. -/
theorem entropyKLeast_self {s n : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) :
    entropyKLeast hn (le_refl n) hns = Real.log (Nat.choose s n) := by
  rw [entropyKLeast_eq_log_choose_sub hn (le_refl n) hns]
  simp

/-! ## Section 3: Empirical Mean Identities and Sample Bounds (`emp_mean_sec`) -/

/-- Exact expectation identity (`eq:expectation-over-j-again`): the expectation of
`- Real.log (p_j * p_k)` under `p_j` equals `entropyKLeast`. -/
theorem expectation_neg_log_prod_eq_entropyKLeast {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    ∑ j ∈ Finset.Icc k s,
        kthLeastProb k n s j * (- Real.log (kthLeastProb k n s j * condSubsetProb k j)) =
      entropyKLeast hk hkn hns := by
  rw [entropyKLeast_eq_one_term hk hkn hns, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Uniform sample average of `- Real.log ((subsetKLeastPMF ...) (leastKSubset k A))` over
all size-`n` subsets `A : NSubset s n` equals `entropyKLeast`. -/
theorem expectation_uniform_neg_log_subsetKLeastPMF {s n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    (Nat.choose s n : ℝ)⁻¹ *
        ∑ A : NSubset s n,
          (- Real.log (subsetKLeastPMF hk hkn hns (leastKSubsetMap hkn A)).toReal) =
      entropyKLeast hk hkn hns := by
  classical
  rw [entropyKLeast_def, InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_fiberwise_of_maps_to (g := leastKSubsetMap hkn)
      (fun A _ ↦ Finset.mem_univ (leastKSubsetMap hkn A)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hconst : ∀ A ∈ Finset.univ.filter (fun A : NSubset s n ↦ leastKSubsetMap hkn A = B),
      - Real.log (subsetKLeastPMF hk hkn hns (leastKSubsetMap hkn A)).toReal =
        - Real.log (subsetKLeastPMF hk hkn hns B).toReal := by
    intro A hA
    rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_fiber_leastKSubset hk hkn B, subsetKLeastPMF_apply hk hkn hns B,
    Real.negMulLog_def]
  ring

private lemma prod_sub_eq_descFactorial_cast (a b : ℕ) (hba : b ≤ a) :
    (∏ i ∈ Finset.range b, ((a : ℝ) - i)) = (a.descFactorial b : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ a := le_trans (Finset.mem_range.mp hi).le hba
  rw [Nat.cast_sub hi_le]

private lemma descFactorial_mul_sub_factorial (n k : ℕ) (hkn : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n k
  have h2 := Nat.choose_mul_factorial_mul_factorial hkn
  calc
    n.descFactorial k * (n - k).factorial = k.factorial * n.choose k * (n - k).factorial := by
      rw [h1]
    _ = n.factorial := by linarith

/-- Exact logarithmic sample identity for `- Real.log (p_j * p_k)` when `k ≤ j ≤ s - n + k`:
`- Real.log (p_j * p_k) = ∑_{i<n} log(s - i) - ∑_{i<k} log(n - i) - ∑_{r<n-k} log(s - j - r)`. -/
theorem neg_log_prod_eq_sum_logs {k n s j : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) (hjk : k ≤ j) (hjs : j ≤ s - n + k) :
    - Real.log (kthLeastProb k n s j * condSubsetProb k j) =
      (∑ i ∈ Finset.range n, Real.log ((s : ℝ) - i)) -
        (∑ i ∈ Finset.range k, Real.log ((n : ℝ) - i)) -
        (∑ r ∈ Finset.range (n - k), Real.log ((s : ℝ) - j - r)) := by
  rw [kthLeastProb_mul_condSubsetProb hk hjk]
  have hnum_pos : 0 < (Nat.choose (s - j) (n - k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hden_pos : 0 < (Nat.choose s n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hns)
  rw [Real.log_div hnum_pos.ne' hden_pos.ne', neg_sub]
  have hs_pos : ∀ i ∈ Finset.range n, 0 < (s : ℝ) - i := fun i hi ↦ by
    have : (i : ℝ) < s := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hi) hns
    linarith
  have hn_pos : ∀ i ∈ Finset.range k, 0 < (n : ℝ) - i := fun i hi ↦ by
    have : (i : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hi) hkn
    linarith
  have hsj_pos : ∀ r ∈ Finset.range (n - k), 0 < (s : ℝ) - j - r := fun r hr ↦ by
    have hr_lt : r < n - k := Finset.mem_range.mp hr
    have h1 : (j : ℝ) + r < s := by exact_mod_cast (by omega : j + r < s)
    linarith
  rw [← Real.log_prod (fun i hi ↦ (hs_pos i hi).ne'),
    ← Real.log_prod (fun i hi ↦ (hn_pos i hi).ne'),
    ← Real.log_prod (fun r hr ↦ (hsj_pos r hr).ne')]
  have hprod1 : (∏ i ∈ Finset.range n, ((s : ℝ) - i)) =
      (n.factorial : ℝ) * (Nat.choose s n : ℝ) := by
    rw [prod_sub_eq_descFactorial_cast s n hns, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have hprod2 : (∏ i ∈ Finset.range k, ((n : ℝ) - i)) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    rw [prod_sub_eq_descFactorial_cast n k hkn, ← Nat.cast_mul,
      descFactorial_mul_sub_factorial n k hkn]
  have hprod3 : (∏ r ∈ Finset.range (n - k), ((s : ℝ) - j - r)) =
      ((n - k).factorial : ℝ) * (Nat.choose (s - j) (n - k) : ℝ) := by
    have hsub : ∏ r ∈ Finset.range (n - k), ((s : ℝ) - j - r) =
        ∏ r ∈ Finset.range (n - k), (((s - j : ℕ) : ℝ) - r) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_sub (by omega : j ≤ s)]
    rw [hsub, prod_sub_eq_descFactorial_cast (s - j) (n - k) (by omega),
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hp2_pos : 0 < ∏ i ∈ Finset.range k, ((n : ℝ) - i) :=
    Finset.prod_pos hn_pos
  have hp3_pos : 0 < ∏ r ∈ Finset.range (n - k), ((s : ℝ) - j - r) :=
    Finset.prod_pos hsj_pos
  rw [← Real.log_div hden_pos.ne' hnum_pos.ne',
    ← Real.log_div (Finset.prod_pos hs_pos).ne' hp2_pos.ne',
    ← Real.log_div (div_pos (Finset.prod_pos hs_pos) hp2_pos).ne' hp3_pos.ne']
  congr 1
  have hfac_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_div, hprod1, hprod3, ← mul_assoc, hprod2]
  field_simp [hfac_n, hnum_pos.ne']

/-- Upper bound replacing each `s - j - r` (`r < n - k`) in `neg_log_prod_eq_sum_logs` by
the smallest factor `s - j - (n - k - 1)`. -/
theorem neg_log_prod_le_emp_upper {k n s j : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) (hjk : k ≤ j) (hjs : j + (n - k) ≤ s) :
    - Real.log (kthLeastProb k n s j * condSubsetProb k j) ≤
      (∑ i ∈ Finset.range n, Real.log ((s : ℝ) - i)) -
        (∑ i ∈ Finset.range k, Real.log ((n : ℝ) - i)) -
        (n - k : ℝ) * Real.log ((s : ℝ) - j - ((n - k - 1 : ℕ) : ℝ)) := by
  have hjs' : j ≤ s - n + k := by omega
  rw [neg_log_prod_eq_sum_logs hk hkn hns hjk hjs']
  have hconst : (n - k : ℝ) * Real.log ((s : ℝ) - j - ((n - k - 1 : ℕ) : ℝ)) =
      ∑ _ ∈ Finset.range (n - k), Real.log ((s : ℝ) - j - ((n - k - 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hkn]
  have hsum : (n - k : ℝ) * Real.log ((s : ℝ) - j - ((n - k - 1 : ℕ) : ℝ)) ≤
      ∑ r ∈ Finset.range (n - k), Real.log ((s : ℝ) - j - r) := by
    rw [hconst]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_lt : r < n - k := Finset.mem_range.mp hr
    have hpos : 0 < (s : ℝ) - j - ((n - k - 1 : ℕ) : ℝ) := by
      have hle : j + (n - k - 1) < s := by omega
      have : (j : ℝ) + ((n - k - 1 : ℕ) : ℝ) < s := by exact_mod_cast hle
      linarith
    have hle_val : (s : ℝ) - j - ((n - k - 1 : ℕ) : ℝ) ≤ (s : ℝ) - j - r := by
      have hrle : (r : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ n - k - 1)
      linarith
    exact Real.log_le_log hpos hle_val
  linarith

/-- Empirical-entropy upper bound in terms of the scaled variable `t = j / s`
(`emp_mean_sec`) when `k < n` and `j + (n - k) ≤ s`. -/
theorem neg_log_prod_le_emp_ratio {k n s j : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hns : n ≤ s) (hjk : k ≤ j) (hjs : j + (n - k) ≤ s) :
    - Real.log (kthLeastProb k n s j * condSubsetProb k j) ≤
      (∑ i ∈ Finset.range n, Real.log ((s : ℝ) - i)) -
        (∑ i ∈ Finset.range k, Real.log ((n : ℝ) - i)) -
        (n - k : ℝ) * Real.log s -
        (n - k : ℝ) * Real.log (1 - (j : ℝ) / s - ((n - k : ℝ) - 1) / s) := by
  have hle := neg_log_prod_le_emp_upper hk hkn.le hns hjk hjs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub hkn.le, Nat.cast_one]
  have hratio_pos : 0 < 1 - (j : ℝ) / s - ((n - k : ℝ) - 1) / s := by
    have hmul : (s : ℝ) * (1 - (j : ℝ) / s - ((n - k : ℝ) - 1) / s) =
        (s : ℝ) - j - ((n - k - 1 : ℕ) : ℝ) := by
      rw [hcast]
      field_simp [hs_pos.ne']
    have hpos : 0 < (s : ℝ) - j - ((n - k - 1 : ℕ) : ℝ) := by
      have hlt : j + (n - k - 1) < s := by omega
      have : (j : ℝ) + ((n - k - 1 : ℕ) : ℝ) < s := by exact_mod_cast hlt
      linarith
    nlinarith
  have hlog_eq : Real.log ((s : ℝ) - j - ((n - k - 1 : ℕ) : ℝ)) =
      Real.log s + Real.log (1 - (j : ℝ) / s - ((n - k : ℝ) - 1) / s) := by
    rw [← Real.log_mul hs_pos.ne' hratio_pos.ne']
    congr 1
    rw [hcast]
    field_simp [hs_pos.ne']
  rw [hlog_eq] at hle
  linarith

/-- Matching lower bound replacing each `s - j - r` (`r < n - k`) in `neg_log_prod_eq_sum_logs`
by the largest factor `s - j`. -/
theorem emp_lower_le_neg_log_prod {k n s j : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) (hjk : k ≤ j) (hjs : j + (n - k) ≤ s) :
    (∑ i ∈ Finset.range n, Real.log ((s : ℝ) - i)) -
        (∑ i ∈ Finset.range k, Real.log ((n : ℝ) - i)) -
        (n - k : ℝ) * Real.log ((s : ℝ) - j) ≤
      - Real.log (kthLeastProb k n s j * condSubsetProb k j) := by
  have hjs' : j ≤ s - n + k := by omega
  rw [neg_log_prod_eq_sum_logs hk hkn hns hjk hjs']
  have hconst : (n - k : ℝ) * Real.log ((s : ℝ) - j) =
      ∑ _ ∈ Finset.range (n - k), Real.log ((s : ℝ) - j) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hkn]
  have hsum : ∑ r ∈ Finset.range (n - k), Real.log ((s : ℝ) - j - r) ≤
      (n - k : ℝ) * Real.log ((s : ℝ) - j) := by
    rw [hconst]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_lt : r < n - k := Finset.mem_range.mp hr
    have hpos : 0 < (s : ℝ) - j - r := by
      have : (j : ℝ) + r < s := by exact_mod_cast (by omega : j + r < s)
      linarith
    exact Real.log_le_log hpos (by linarith [Nat.cast_nonneg (α := ℝ) r])
  linarith

/-! ## Section 4: Sequential Chain-Rule Decomposition -/

private def singletonNSubset {s : ℕ} (m : Fin s) : NSubset s 1 :=
  ⟨{m}, Finset.card_singleton m⟩

private lemma singletonNSubset_inj {s : ℕ} : Function.Injective (@singletonNSubset s) := by
  intro m₁ m₂ h
  have h1 := congr_arg Subtype.val h
  exact Finset.singleton_injective h1

private def shiftAboveEmb {s : ℕ} (m : Fin s) : Fin (s - (m.1 + 1)) ↪ Fin s where
  toFun x := ⟨m.1 + 1 + x.1, by omega⟩
  inj' x y h := Fin.ext (by simp only [Fin.ext_iff] at h; omega)

private lemma shiftAboveEmb_gt {s : ℕ} (m : Fin s) (x : Fin (s - (m.1 + 1))) :
    m < shiftAboveEmb m x := by
  change m.1 < m.1 + 1 + x.1
  omega

private def liftTail {s k : ℕ} (m : Fin s) (C : NSubset (s - (m.1 + 1)) k) :
    NSubset s (k + 1) :=
  ⟨insert m (C.1.map (shiftAboveEmb m)), by
    have hm : m ∉ C.1.map (shiftAboveEmb m) := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
      exact (shiftAboveEmb_gt m x).ne' hx
    rw [Finset.card_insert_of_notMem hm, Finset.card_map, C.2]⟩

private lemma liftTail_inj {s k : ℕ} (m : Fin s) : Function.Injective (@liftTail s k m) := by
  intro C₁ C₂ h
  have h1 := congr_arg Subtype.val h
  dsimp only [liftTail] at h1
  have hm₁ : m ∉ C₁.1.map (shiftAboveEmb m) := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
    exact (shiftAboveEmb_gt m x).ne' hx
  have hm₂ : m ∉ C₂.1.map (shiftAboveEmb m) := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
    exact (shiftAboveEmb_gt m x).ne' hx
  have he := congr_arg (fun T : Finset (Fin s) ↦ T.erase m) h1
  rw [Finset.erase_insert hm₁, Finset.erase_insert hm₂] at he
  exact Subtype.ext (Finset.map_injective (shiftAboveEmb m) he)

private lemma min'_liftTail {s k : ℕ} (m : Fin s) (C : NSubset (s - (m.1 + 1)) k) :
    (liftTail m C).1.min' (Finset.card_pos.mp ((liftTail m C).2.symm ▸ Nat.succ_pos k)) = m := by
  refine (Finset.min'_eq_iff _ _ m).mpr ⟨Finset.mem_insert_self m _, fun y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hy with hyEq | hyC
  · rw [hyEq]
  · rcases Finset.mem_map.mp hyC with ⟨x, _, rfl⟩
    exact (shiftAboveEmb_gt m x).le

private lemma max'_liftTail_val {s k : ℕ} (hk : 1 ≤ k) (m : Fin s)
    (C : NSubset (s - (m.1 + 1)) k) :
    ((liftTail m C).1.max'
        (Finset.card_pos.mp ((liftTail m C).2.symm ▸ Nat.succ_pos k))).1 =
      m.1 + 1 + (C.1.max' (Finset.card_pos.mp (C.2.symm ▸ hk))).1 := by
  set cMax := C.1.max' (Finset.card_pos.mp (C.2.symm ▸ hk))
  have hcMem : shiftAboveEmb m cMax ∈ (liftTail m C).1 :=
    Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.max'_mem C.1 _))
  have hmax : (liftTail m C).1.max'
      (Finset.card_pos.mp ((liftTail m C).2.symm ▸ Nat.succ_pos k)) = shiftAboveEmb m cMax := by
    refine (Finset.max'_eq_iff _ _ (shiftAboveEmb m cMax)).mpr ⟨hcMem, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with hyEq | hyC
    · rw [hyEq]
      exact (shiftAboveEmb_gt m cMax).le
    · rcases Finset.mem_map.mp hyC with ⟨x, hxC, rfl⟩
      exact Fin.mk_le_mk.mpr (Nat.add_le_add_left (Finset.le_max' C.1 x hxC) (m.1 + 1))
  rw [hmax]
  rfl

private lemma surj_liftTail {s k : ℕ} {m : Fin s} {B : NSubset s (k + 1)}
    (hmin : B.1.min' (Finset.card_pos.mp (B.2.symm ▸ Nat.succ_pos k)) = m) :
    ∃ C : NSubset (s - (m.1 + 1)) k, liftTail m C = B := by
  have hmMem : m ∈ B.1 := hmin ▸ Finset.min'_mem B.1 _
  set C0 : Finset (Fin (s - (m.1 + 1))) :=
    Finset.univ.filter (fun x ↦ shiftAboveEmb m x ∈ B.1)
  have hmap : C0.map (shiftAboveEmb m) = B.1.erase m := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, C0]
    constructor
    · rintro ⟨x, hxB, rfl⟩
      exact ⟨(shiftAboveEmb_gt m x).ne', hxB⟩
    · rintro ⟨hne, hyB⟩
      have hle : m ≤ y := hmin ▸ Finset.min'_le B.1 y hyB
      have hlt : m < y := lt_of_le_of_ne hle (Ne.symm hne)
      have hlt_val : m.1 < y.1 := hlt
      have heq : shiftAboveEmb m ⟨y.1 - (m.1 + 1), by omega⟩ = y :=
        Fin.ext (by change m.1 + 1 + (y.1 - (m.1 + 1)) = y.1; omega)
      refine ⟨⟨y.1 - (m.1 + 1), by omega⟩, ?_, heq⟩
      rw [heq]
      exact hyB
  have hcard : C0.card = k := by
    rw [← Finset.card_map (shiftAboveEmb m), hmap, Finset.card_erase_of_mem hmMem, B.2]
    rfl
  refine ⟨⟨C0, hcard⟩, Subtype.ext ?_⟩
  dsimp only [liftTail]
  rw [hmap, Finset.insert_erase hmMem]

/-- One-step Shannon grouping recursion for `entropyKLeast`. -/
theorem entropyKLeast_succ {s n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (hns : n ≤ s) :
    entropyKLeast (Nat.le_add_left 1 k) hkn hns =
      entropyKLeast (le_refl 1) (Nat.le_trans hk (Nat.le_of_succ_le hkn)) hns +
        ∑ j ∈ Finset.Icc 1 (s - n + 1),
          if h : n - 1 ≤ s - j then
            kthLeastProb 1 n s j * entropyKLeast hk (Nat.le_sub_one_of_lt hkn) h
          else 0 := by
  have h1n : 1 ≤ n := Nat.le_trans hk (Nat.le_of_succ_le hkn)
  set p := subsetKLeastPMF (Nat.le_add_left 1 k) hkn hns
  set minMap : NSubset s (k + 1) → Fin s :=
    fun B ↦ B.1.min' (Finset.card_pos.mp (B.2.symm ▸ Nat.succ_pos k))
  have hcomp : (p.map minMap).map singletonNSubset = subsetKLeastPMF (le_refl 1) h1n hns := by
    dsimp only [p]
    rw [subsetKLeastPMF_def, subsetKLeastPMF_def, PMF.map_comp, PMF.map_comp]
    congr 1
    funext A
    apply Subtype.ext
    dsimp only [Function.comp_def, singletonNSubset, leastKSubsetMap, minMap]
    rw [leastKSubset_one_eq_singleton (Finset.card_pos.mp (A.2.symm ▸ h1n)),
      min'_leastKSubset (Nat.le_add_left 1 k) (A.2.symm ▸ hkn)]
  have hfirst : InformationTheory.pmfShannonEntropyReal (p.map minMap) =
      entropyKLeast (le_refl 1) h1n hns := by
    rw [← InformationTheory.pmfShannonEntropyReal_map_of_injective _ singletonNSubset_inj,
      hcomp, entropyKLeast_def]
  have hp_map_eval : ∀ m : Fin s, p.map minMap m =
      subsetKLeastPMF (le_refl 1) h1n hns (singletonNSubset m) := by
    intro m
    have h := congr_arg (fun q : PMF (NSubset s 1) ↦ q (singletonNSubset m)) hcomp
    rw [PMF.map_apply, tsum_eq_single m (fun m' hm' ↦ by
      simp [singletonNSubset_inj.eq_iff, Ne.symm hm'])] at h
    split_ifs at h with heq
    · exact h
    · exact absurd rfl heq
  have hp_map_toReal : ∀ m : Fin s,
      (p.map minMap m).toReal = kthLeastProb 1 n s (m.1 + 1) := by
    intro m
    rw [hp_map_eval m, subsetKLeastPMF_apply, kthLeastProb_one,
      show s - (m.1 + 1) = s - 1 - m.1 by omega,
      show ((singletonNSubset m).1.max'
        (Finset.card_pos.mp ((singletonNSubset m).2.symm ▸ (le_refl 1)))).1 = m.1 by
        simp [singletonNSubset]]
  have hp_map_ne_zero : ∀ m : Fin s, p.map minMap m ≠ 0 ↔ n - 1 ≤ s - (m.1 + 1) := by
    intro m
    have h0 : p.map minMap m ≠ 0 ↔ (p.map minMap m).toReal ≠ 0 := by
      rw [ne_eq, ne_eq, ENNReal.toReal_eq_zero_iff, not_or,
        and_iff_left (PMF.apply_ne_top _ m)]
    rw [h0, hp_map_toReal, kthLeastProb_one]
    have hden : (Nat.choose s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hns).ne'
    rw [div_ne_zero_iff, and_iff_left hden, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero]
    exact ⟨fun hpos ↦ by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at hpos
      omega,
      fun hle ↦ Nat.choose_pos hle⟩
  have hfib_ent : ∀ (m : Fin s) (hm : p.map minMap m ≠ 0),
      InformationTheory.pmfShannonEntropyReal (p.fiberCond minMap m hm) =
        entropyKLeast hk (Nat.le_sub_one_of_lt hkn) ((hp_map_ne_zero m).mp hm) := by
    intro m hm
    have hns_rem : n - 1 ≤ s - (m.1 + 1) := (hp_map_ne_zero m).mp hm
    set q := subsetKLeastPMF hk (Nat.le_sub_one_of_lt hkn) hns_rem
    have hfib_eq : p.fiberCond minMap m hm = q.map (liftTail m) := by
      ext B
      by_cases hminB : minMap B = m
      · obtain ⟨C, rfl⟩ := surj_liftTail hminB
        rw [PMF.map_apply, tsum_eq_single C (fun C' hC' ↦ by
          simp [(liftTail_inj m).eq_iff, Ne.symm hC'])]
        split_ifs with heq
        · rw [PMF.fiberCond_apply, Set.indicator_of_mem (by
            change minMap (liftTail m C) = m
            exact min'_liftTail m C)]
          rw [← ENNReal.toReal_eq_toReal_iff'
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.inv_ne_top.mpr hm))
            (PMF.apply_ne_top _ _)]
          rw [ENNReal.toReal_mul, ENNReal.toReal_inv, hp_map_toReal, kthLeastProb_one]
          simp only [p, q, subsetKLeastPMF_apply]
          rw [max'_liftTail_val hk m C]
          have hc_sn : (Nat.choose s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hns).ne'
          have hc_rem : (Nat.choose (s - (m.1 + 1)) (n - 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hns_rem).ne'
          rw [show s - 1 - (m.1 + 1 + (C.1.max' _).1) =
              s - (m.1 + 1) - 1 - (C.1.max' _).1 by omega,
            show n - (k + 1) = n - 1 - k by omega]
          field_simp [hc_sn, hc_rem]
        · exact absurd rfl heq
      · rw [PMF.fiberCond_apply, Set.indicator_of_notMem (by
          change minMap B ≠ m
          exact hminB), zero_mul, PMF.map_apply, tsum_eq_zero_iff.mpr (fun C ↦ ?_)]
        split_ifs with hCB
        · exact absurd (hCB ▸ min'_liftTail m C) hminB
        · rfl
    rw [hfib_eq, InformationTheory.pmfShannonEntropyReal_map_of_injective q (liftTail_inj m),
      entropyKLeast_def]
  have hgroup := InformationTheory.pmfShannonEntropyReal_grouping p minMap
  rw [← entropyKLeast_def, hfirst] at hgroup
  rw [hgroup]
  congr 1
  have hsum_m : (∑ m : Fin s, if hm : p.map minMap m ≠ 0 then
        (p.map minMap m).toReal *
          InformationTheory.pmfShannonEntropyReal (p.fiberCond minMap m hm)
      else 0) =
      ∑ m : Fin s, if h : n - 1 ≤ s - (m.1 + 1) then
        kthLeastProb 1 n s (m.1 + 1) * entropyKLeast hk (Nat.le_sub_one_of_lt hkn) h else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : p.map minMap m ≠ 0
    · have h : n - 1 ≤ s - (m.1 + 1) := (hp_map_ne_zero m).mp hm
      rw [dite_eq_left hm, dite_eq_left h, hp_map_toReal, hfib_ent m hm]
    · have h : ¬(n - 1 ≤ s - (m.1 + 1)) := fun hle ↦ hm ((hp_map_ne_zero m).mpr hle)
      rw [dite_eq_right hm, dite_eq_right h]
  rw [hsum_m, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    if h : n - 1 ≤ s - (i + 1) then
      kthLeastProb 1 n s (i + 1) * entropyKLeast hk (Nat.le_sub_one_of_lt hkn) h
    else 0)]
  have hIcc1 : (∑ i ∈ Finset.range s, if h : n - 1 ≤ s - (i + 1) then
        kthLeastProb 1 n s (i + 1) * entropyKLeast hk (Nat.le_sub_one_of_lt hkn) h else 0) =
      ∑ j ∈ Finset.Icc 1 s, if h : n - 1 ≤ s - j then
        kthLeastProb 1 n s j * entropyKLeast hk (Nat.le_sub_one_of_lt hkn) h else 0 := by
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
        rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hIcc1]
  have hsplit := sum_Icc_split (by omega : 1 ≤ s - n + 1) (by omega : s - n + 1 ≤ s)
    (fun j ↦ if h : n - 1 ≤ s - j then
      kthLeastProb 1 n s j * entropyKLeast hk (Nat.le_sub_one_of_lt hkn) h else 0)
  have hzero : (∑ j ∈ Finset.Ioc (s - n + 1) s, if h : n - 1 ≤ s - j then
      kthLeastProb 1 n s j * entropyKLeast hk (Nat.le_sub_one_of_lt hkn) h else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [dite_eq_right (by rw [Finset.mem_Ioc] at hj; omega)]
  rw [hsplit, hzero, add_zero]

private lemma hockey_stick_kthLeast {r j : ℕ} (hr : 1 ≤ r) (hrj : r + 1 ≤ j) :
    ∑ j₁ ∈ Finset.Icc 1 (j - r), Nat.choose (j - j₁ - 1) (r - 1) = Nat.choose (j - 1) r := by
  have hbij : (∑ j₁ ∈ Finset.Icc 1 (j - r), Nat.choose (j - j₁ - 1) (r - 1)) =
      ∑ m ∈ Finset.Icc (r - 1) (j - 2), Nat.choose m (r - 1) := by
    refine Finset.sum_bij (fun j₁ _ ↦ j - j₁ - 1)
      (fun j₁ hj₁ ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj₁; omega))
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun m hm ↦ ⟨j - 1 - m, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega),
        by rw [Finset.mem_Icc] at hm; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Nat.sum_Icc_choose (j - 2) (r - 1),
    show j - 2 + 1 = j - 1 by omega, show r - 1 + 1 = r by omega]

/-- Exact sequential chain-rule decomposition of `entropyKLeast` into a sum of expected
1-minimum entropies `entropyKLeast (le_refl 1) ...` over `r = 0, ..., k - 1`. -/
theorem entropyKLeast_eq_sum_chain {s n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hns : n ≤ s) :
    entropyKLeast hk hkn hns =
      entropyKLeast (le_refl 1) (le_trans hk hkn) hns +
        ∑ r ∈ Finset.Ico 1 k, ∑ j ∈ Finset.Icc r (s - n + r),
          if h : 1 ≤ n - r ∧ n - r ≤ s - j then
            kthLeastProb r n s j * entropyKLeast (le_refl 1) h.1 h.2
          else 0 := by
  induction k, hk using Nat.le_induction generalizing s n with
  | base =>
    simp
  | succ k hk ih =>
    have hkn' : k ≤ n - 1 := Nat.le_sub_one_of_lt hkn
    rw [entropyKLeast_succ hk hkn hns]
    have ih_apply : ∀ j ∈ Finset.Icc 1 (s - n + 1),
        (if h : n - 1 ≤ s - j then
          kthLeastProb 1 n s j * entropyKLeast hk hkn' h else 0) =
        (if h : n - 1 ≤ s - j then
          kthLeastProb 1 n s j * entropyKLeast (le_refl 1) (le_trans hk hkn') h else 0) +
        ∑ r' ∈ Finset.Ico 1 k, ∑ j₂ ∈ Finset.Icc r' ((s - j) - (n - 1) + r'),
          if h₂ : 1 ≤ (n - 1) - r' ∧ (n - 1) - r' ≤ (s - j) - j₂ then
            kthLeastProb 1 n s j * kthLeastProb r' (n - 1) (s - j) j₂ *
              entropyKLeast (le_refl 1) h₂.1 h₂.2
          else 0 := by
      intro j hj
      have hrem : n - 1 ≤ s - j := by rw [Finset.mem_Icc] at hj; omega
      rw [dite_eq_left hrem, dite_eq_left hrem, ih hkn' hrem, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl ih_apply, Finset.sum_add_distrib]
    have hico12 : Finset.Ico 1 2 = {1} := by decide
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ k + 1), hico12,
      Finset.sum_singleton]
    have hr1 : (∑ j ∈ Finset.Icc 1 (s - n + 1),
          if h : 1 ≤ n - 1 ∧ n - 1 ≤ s - j then
            kthLeastProb 1 n s j * entropyKLeast (le_refl 1) h.1 h.2
          else 0) =
        ∑ j ∈ Finset.Icc 1 (s - n + 1),
          if h : n - 1 ≤ s - j then
            kthLeastProb 1 n s j * entropyKLeast (le_refl 1) (le_trans hk hkn') h
          else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hrem : n - 1 ≤ s - j
      · rw [dite_eq_left ⟨le_trans hk hkn', hrem⟩, dite_eq_left hrem]
      · rw [dite_eq_right (fun h ↦ absurd h.2 hrem), dite_eq_right hrem]
    congr 1
    rw [← hr1]
    congr 1
    rw [Finset.sum_comm]
    have hshift : (∑ r ∈ Finset.Ico 2 (k + 1), ∑ j ∈ Finset.Icc r (s - n + r),
          if h : 1 ≤ n - r ∧ n - r ≤ s - j then
            kthLeastProb r n s j * entropyKLeast (le_refl 1) h.1 h.2
          else 0) =
        ∑ r' ∈ Finset.Ico 1 k, ∑ j ∈ Finset.Icc (r' + 1) (s - n + (r' + 1)),
          if h : 1 ≤ n - (r' + 1) ∧ n - (r' + 1) ≤ s - j then
            kthLeastProb (r' + 1) n s j * entropyKLeast (le_refl 1) h.1 h.2
          else 0 := by
      refine (Finset.sum_bij (fun r' _ ↦ r' + 1)
        (fun r' hr' ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hr'; omega))
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun r hr ↦ ⟨r - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hr; omega),
          by rw [Finset.mem_Ico] at hr; omega⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hshift]
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    have hr'B := Finset.mem_Ico.mp hr'
    have hbij_pair : (∑ j₁ ∈ Finset.Icc 1 (s - n + 1),
          ∑ j₂ ∈ Finset.Icc r' ((s - j₁) - (n - 1) + r'),
            if h₂ : 1 ≤ (n - 1) - r' ∧ (n - 1) - r' ≤ (s - j₁) - j₂ then
              kthLeastProb 1 n s j₁ * kthLeastProb r' (n - 1) (s - j₁) j₂ *
                entropyKLeast (le_refl 1) h₂.1 h₂.2
            else 0) =
        ∑ j ∈ Finset.Icc (r' + 1) (s - n + (r' + 1)), ∑ j₁ ∈ Finset.Icc 1 (j - r'),
          if h : 1 ≤ n - (r' + 1) ∧ n - (r' + 1) ≤ s - j then
            kthLeastProb 1 n s j₁ * kthLeastProb r' (n - 1) (s - j₁) (j - j₁) *
              entropyKLeast (le_refl 1) h.1 h.2
          else 0 := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
        (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
        (fun q hq ↦ ?_)
        (fun p hp ↦ ?_)
      · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
        dsimp only
        omega
      · rcases p₁ with ⟨a₁, b₁⟩
        rcases p₂ with ⟨a₂, b₂⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        have ha : a₁ = a₂ := hEq.2
        subst ha
        have hb : b₁ = b₂ := by omega
        subst hb
        rfl
      · rcases q with ⟨j, j₁⟩
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
        dsimp only at hq
        refine ⟨⟨j₁, j - j₁⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
          dsimp only
          omega
        · exact Sigma.ext (by dsimp only; omega) HEq.rfl
      · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
        have hsub : (n - 1) - r' = n - (r' + 1) := by omega
        have hsub2 : (s - p.1) - p.2 = s - (p.1 + p.2) := by omega
        have hsub3 : (p.1 + p.2) - p.1 = p.2 := by omega
        rw [hsub3]
        simp only [hsub, hsub2]
    rw [hbij_pair]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjB := Finset.mem_Icc.mp hj
    have hcond : 1 ≤ n - (r' + 1) ∧ n - (r' + 1) ≤ s - j := by omega
    rw [dite_eq_left hcond]
    have hsum_coef : (∑ j₁ ∈ Finset.Icc 1 (j - r'),
          if h : 1 ≤ n - (r' + 1) ∧ n - (r' + 1) ≤ s - j then
            kthLeastProb 1 n s j₁ * kthLeastProb r' (n - 1) (s - j₁) (j - j₁) *
              entropyKLeast (le_refl 1) h.1 h.2
          else 0) =
        (∑ j₁ ∈ Finset.Icc 1 (j - r'),
            kthLeastProb 1 n s j₁ * kthLeastProb r' (n - 1) (s - j₁) (j - j₁)) *
          entropyKLeast (le_refl 1) hcond.1 hcond.2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [dite_eq_left hcond]
    rw [hsum_coef]
    congr 1
    have hprod_term : ∀ j₁ ∈ Finset.Icc 1 (j - r'),
        kthLeastProb 1 n s j₁ * kthLeastProb r' (n - 1) (s - j₁) (j - j₁) =
          (Nat.choose (j - j₁ - 1) (r' - 1) : ℝ) *
            ((Nat.choose (s - j) (n - (r' + 1)) : ℝ) / (Nat.choose s n : ℝ)) := by
      intro j₁ hj₁
      have hj₁B := Finset.mem_Icc.mp hj₁
      rw [kthLeastProb_one, kthLeastProb_apply]
      have hrem_pos : (Nat.choose (s - j₁) (n - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [show (s - j₁) - (j - j₁) = s - j by omega,
        show (n - 1) - r' = n - (r' + 1) by omega]
      field_simp [hrem_pos]
    rw [Finset.sum_congr rfl hprod_term, ← Finset.sum_mul, ← Nat.cast_sum,
      hockey_stick_kthLeast hr'B.1 hjB.1, kthLeastProb_apply,
      show r' + 1 - 1 = r' from rfl, mul_div_assoc]

end Papers.arxiv_2409_02852
