module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, Rubén
   Rodríguez-Ballesteros, "Linear codes in the folded Hamming distance and the quasi MDS
   property", arXiv:2406.13355 (v1), https://arxiv.org/abs/2406.13355. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.13355/README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2406_13355.Subcodes
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Folded Weight Distributions and MacWilliams Equations

This module formalizes folded Hamming weight distributions for linear codes over finite fields,
the explicit weight distribution of dually quasi MDS codes, the MacWilliams equations in the
folded Hamming distance, the binomial matrix inversion identity, the degrees-of-freedom
representation of outer weights via inner weights, the weight-distribution characterization of
dually quasi MDS codes, and the `[3, 3, 4, 2]` binary counterexample (`arXiv:2406.13355v1`,
Section 5).

## Main declarations

* `foldedWeightDist`: the folded Hamming weight distribution `A_j(C)` counting codewords of folded
  weight `j` (`\label{sec weight dist}`).
* `duallyQMDSWeightFormula`, `IsDuallyQMDS.foldedWeightDist_eq`: closed-form weight distribution
  of dually quasi MDS codes (`\label{dist}`).
* `folded_macWilliams_equations_nat`, `folded_macWilliams_equations`: cleared-denominator and
  rational MacWilliams equations for the folded Hamming distance (`\label{mw}`).
* `binomialInvMatrix`, `binomialCoeffMatrix`, `binomialInvMatrix_mul_binomialCoeffMatrix`,
  `binomialCoeffMatrix_mul_binomialInvMatrix`: mutual inverses of the `(n + 1) × (n + 1)` integer
  binomial matrices (`\label{lemma M N inverses}`).
* `foldedWeightDist_eq_of_ge_sub_dual_dist`: expression of outer weights `A_j(C)` (`j > n - d^⊥`)
  in terms of `A_d(C), ..., A_{n - d^⊥}(C)` (`\label{th distribution degree freedom}`).
* `isDuallyQMDS_iff_foldedWeightDist_eq`: characterization of dually quasi MDS codes by their
  folded weight distribution.
* `four_le_foldedWeightDist_example10Code_two`, `duallyQMDSWeightFormula_example10`: verification
  that the `[3, 3, 4, 2]` binary quasi MDS code satisfies `A_2(C) ≥ 4 > 3`.

## Source correspondence

* `main.tex` (`arXiv:2406.13355v1`), Section 5
  (`\label{sec weight dist}`): Definition 30, Theorem 4 (`\label{dist}`), Theorem 5
  (`\label{mw}`), Lemma 31 (`\label{lemma M N inverses}`), Theorem 6
  (`\label{th distribution degree freedom}`), Remark 32, Corollary 33, Example 34.
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2406_13355

/-! ### 1. Folded weight distribution (Definition 30) -/

section FoldedWeightDistribution

variable {F : Type*} [Field F] {n r : ℕ}

/-- **Definition 30**: the folded Hamming weight distribution `A_j(C)` counting the number of
codewords in `C : LinearArrayCode F (Fin n) (Fin r)` of folded weight `j`. -/
noncomputable def foldedWeightDist (C : LinearArrayCode F (Fin n) (Fin r)) (j : ℕ) : ℕ :=
  by classical exact Set.weightDistribution (C : Set (Fin n → (Fin r → F))) j

/-- Definitional equation for `foldedWeightDist`. -/
theorem foldedWeightDist_def (C : LinearArrayCode F (Fin n) (Fin r)) (j : ℕ) :
    foldedWeightDist C j =
      by classical exact Set.weightDistribution (C : Set (Fin n → (Fin r → F))) j :=
  rfl

/-- Every linear code contains a unique codeword of folded weight `0`. -/
@[simp]
theorem foldedWeightDist_zero_eq_one (C : LinearArrayCode F (Fin n) (Fin r)) :
    foldedWeightDist C 0 = 1 := by
  classical
  rw [foldedWeightDist_def]
  exact Set.weightDistribution_zero C.zero_mem

/-- A code has no codewords of positive folded weight strictly below its minimum distance. -/
theorem foldedWeightDist_eq_zero_of_lt_foldedMinDist
    {C : LinearArrayCode F (Fin n) (Fin r)} {j : ℕ} (hj1 : 1 ≤ j) (hjd : j < foldedMinDist C) :
    foldedWeightDist C j = 0 := by
  classical
  rw [foldedWeightDist_def, Set.weightDistribution_def, Nat.card_eq_zero]
  refine .inl ⟨fun x ↦ ?_⟩
  have hx0 : x.1 ≠ 0 := fun h0 ↦ by
    have : hammingNorm x.1 = 0 := h0 ▸ hammingNorm_zero
    omega
  have hle : foldedMinDist C ≤ hammingNorm x.1 := by
    rw [← foldedWeight_eq_hammingNorm]
    exact foldedMinDist_le_foldedWeight x.2.1 hx0
  omega

/-- There are no codewords of folded weight exceeding the block length `n`. -/
theorem foldedWeightDist_eq_zero_of_length_lt
    (C : LinearArrayCode F (Fin n) (Fin r)) {j : ℕ} (hj : n < j) :
    foldedWeightDist C j = 0 := by
  classical
  rw [foldedWeightDist_def]
  exact Set.weightDistribution_eq_zero_of_card_lt (by simpa using hj)

/-- Explicit `Finset.filter` cardinality formula for `foldedWeightDist`. -/
theorem foldedWeightDist_eq_card_filter [Finite F]
    (C : LinearArrayCode F (Fin n) (Fin r)) [Fintype C] (j : ℕ) :
    foldedWeightDist C j = (Finset.univ.filter fun c : C ↦ foldedWeight c.1 = j).card := by
  classical
  have hfin : (C : Set (Fin n → (Fin r → F))).Finite := Set.toFinite _
  rw [foldedWeightDist_def]
  convert Set.weightDistribution_eq_card_filter hfin j using 1
  refine Finset.card_bij (fun c _ ↦ c.1)
    (fun c hc ↦ by
      have hw : foldedWeight c.1 = j := (Finset.mem_filter.mp hc).2
      rw [foldedWeight_eq_hammingNorm] at hw
      exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr c.2, hw⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ?_)
  obtain ⟨hxC, hw⟩ := Finset.mem_filter.mp hx
  rw [← foldedWeight_eq_hammingNorm] at hw
  exact ⟨⟨x, hfin.mem_toFinset.mp hxC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩

variable [Fintype F]

/-- The folded weight distribution sums to the cardinality `(Fintype.card F) ^ finrank F C`. -/
theorem sum_foldedWeightDist_eq_natCard (C : LinearArrayCode F (Fin n) (Fin r)) :
    ∑ j ∈ Finset.range (n + 1), foldedWeightDist C j =
      Fintype.card F ^ Module.finrank F C := by
  classical
  have hfin : (C : Set (Fin n → (Fin r → F))).Finite := Set.toFinite _
  have hsum := Set.sum_weightDistribution hfin
  simp only [Fintype.card_fin] at hsum
  rw [← natCard_foldedCode]
  exact hsum

end FoldedWeightDistribution

/-! ### 2. Binomial identities and double-counting helpers -/

section CombinatorialHelpers

private lemma alternating_sum_range_choose_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    ∑ m ∈ Finset.range (d + 1), (-1 : ℤ) ^ m * (d.choose m : ℤ) = 0 := by
  have h := add_pow (-1 : ℤ) (1 : ℤ) d
  rw [neg_add_cancel, zero_pow (by omega)] at h
  symm
  convert h using 2 with m _
  rw [one_pow, mul_one]

private lemma alternating_sum_Ico_choose {j m : ℕ} (hj : 1 ≤ j) (hm : m ≤ j) :
    ∑ i ∈ Finset.Ico (m + 1) (j + 1), (-1 : ℤ) ^ i * (j.choose i : ℤ) =
      -∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (j.choose i : ℤ) := by
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun i ↦ (-1 : ℤ) ^ i * (j.choose i : ℤ)) (by omega : m + 1 ≤ j + 1)
  rw [alternating_sum_range_choose_eq_zero hj] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit

private lemma choose_sub_mul_choose_eq {n j i : ℕ} (hjn : j ≤ n) :
    (n - j + i).choose i * n.choose (n - j + i) = n.choose j * j.choose i := by
  have hsub : n - j + i - i = n - j := by omega
  have hsymm : (n - j + i).choose (n - j) = (n - j + i).choose i := by
    have h1 := Nat.choose_symm (by omega : i ≤ n - j + i)
    rwa [hsub] at h1
  have hcm : n.choose (n - j + i) * (n - j + i).choose (n - j) =
      n.choose (n - j) * (n - (n - j)).choose (n - j + i - (n - j)) :=
    Nat.choose_mul (by omega)
  rw [← hsymm, mul_comm, hcm]
  have hsub1 : n - (n - j) = j := by omega
  have hsub2 : n - j + i - (n - j) = i := by omega
  rw [hsub1, hsub2, Nat.choose_symm hjn]

private noncomputable def blockSupp {F : Type*} [Zero F] {n r : ℕ}
    (c : Fin n → (Fin r → F)) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun i : Fin n ↦ c i ≠ 0

private lemma card_blockSupp_eq_foldedWeight {F : Type*} [Field F] {n r : ℕ}
    (c : Fin n → (Fin r → F)) : (blockSupp c).card = foldedWeight c := by
  classical
  rw [foldedWeight_eq_card_filter]
  congr 1

private lemma blockSupp_subset_iff {F : Type*} [Zero F] {n r : ℕ}
    (c : Fin n → (Fin r → F)) (I : Finset (Fin n)) :
    blockSupp c ⊆ I ↔ ∀ i ∉ I, c i = 0 := by
  classical
  simp only [blockSupp, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i hi ↦ by by_contra hne; exact hi (h hne),
    fun h i hne ↦ by by_contra hi; exact hne (h i hi)⟩

private lemma natCard_blockShorten_eq_card_filter
    {F : Type*} [Field F] [Finite F] {n r : ℕ}
    (C : LinearArrayCode F (Fin n) (Fin r)) [Fintype C] (I : Finset (Fin n)) :
    Nat.card (blockShorten C I) =
      (Finset.univ.filter fun c : C ↦ blockSupp c.1 ⊆ I).card := by
  classical
  have : Fintype (blockShorten C I) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,
    ← Fintype.card_coe (Finset.univ.filter fun c : C ↦ blockSupp c.1 ⊆ I)]
  refine Fintype.card_congr (Equiv.ofBijective
    (fun y : blockShorten C I ↦
      (⟨⟨blockExtendZero I y.1, mem_blockShorten_iff.mp y.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (blockSupp_subset_iff _ I).mpr fun i hi ↦ blockExtendZero_eq_zero_of_not_mem I y.1 hi⟩⟩ :
        {c : C // c ∈ Finset.univ.filter fun c : C ↦ blockSupp c.1 ⊆ I})) ?_)
  constructor
  · intro y₁ y₂ h
    have hp := congrArg (blockProj I) (congrArg (fun z ↦ z.1.1) h)
    rw [blockProj_blockExtendZero, blockProj_blockExtendZero] at hp
    exact Subtype.ext hp
  · rintro ⟨c, hc⟩
    have hsupp := (blockSupp_subset_iff c.1 I).mp (Finset.mem_filter.mp hc).2
    have hext : blockExtendZero I (blockProj I c.1) = c.1 := by
      ext i
      by_cases hi : i ∈ I
      · let k : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨i, hi⟩
        have heq : (I.orderIsoOfFin rfl k).1 = i :=
          congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
        refine congrFun ?_ _
        calc
          blockExtendZero I (blockProj I c.1) i =
              blockExtendZero I (blockProj I c.1) (I.orderIsoOfFin rfl k).1 := by rw [heq]
          _ = blockProj I (blockExtendZero I (blockProj I c.1)) k :=
              (blockProj_apply I _ k).symm
          _ = blockProj I c.1 k := by rw [blockProj_blockExtendZero]
          _ = c.1 (I.orderIsoOfFin rfl k).1 := blockProj_apply I c.1 k
          _ = c.1 i := by rw [heq]
      · rw [blockExtendZero_eq_zero_of_not_mem I (blockProj I c.1) hi, hsupp i hi]
    exact ⟨⟨blockProj I c.1, mem_blockShorten_iff.mpr (hext.symm ▸ c.2)⟩,
      Subtype.ext (Subtype.ext hext)⟩

private lemma card_finset_card_eq_and_subset {n s : ℕ} (hs : s ≤ n) (S : Finset (Fin n)) :
    (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = s ∧ S ⊆ I).card =
      if S.card ≤ s then (n - S.card).choose (n - s) else 0 := by
  split_ifs with hSs
  · have hcompl_card : (Finset.univ \ S).card = n - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hchoose : (n - S.card).choose (s - S.card) = (n - S.card).choose (n - s) := by
      have hsub : n - S.card - (s - S.card) = n - s := by omega
      rw [← hsub]; exact (Nat.choose_symm (by omega : s - S.card ≤ n - S.card)).symm
    rw [← hchoose, ← hcompl_card, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun I _ ↦ I \ S)
      (fun I hI ↦ ?_)
      (fun I₁ hI₁ I₂ hI₂ h ↦ ?_)
      (fun J hJ ↦ ?_)
    · obtain ⟨hIc, hSI⟩ := (Finset.mem_filter.mp hI).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, by rw [Finset.card_sdiff_of_subset hSI, hIc]⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hI₁).2.2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hI₂).2.2, h]
    · obtain ⟨hJsub, hJc⟩ := Finset.mem_powersetCard.mp hJ
      have hdisj : Disjoint S J := Finset.disjoint_left.mpr fun x hxS hxJ ↦
        (Finset.mem_sdiff.mp (hJsub hxJ)).2 hxS
      exact ⟨S ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Finset.card_union_of_disjoint hdisj, hJc]; omega, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left hdisj⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro I _ ⟨hIc, hSI⟩
    have := Finset.card_le_card hSI
    omega

private lemma sum_natCard_blockShorten_eq {F : Type*} [Field F] [Finite F] {n r : ℕ}
    (C : LinearArrayCode F (Fin n) (Fin r)) {s : ℕ} (hs : s ≤ n) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = s),
      Nat.card (blockShorten C I) =
    ∑ j ∈ Finset.range (s + 1), (n - j).choose (n - s) * foldedWeightDist C j := by
  classical
  have : Fintype C := Fintype.ofFinite C
  simp_rw [natCard_blockShorten_eq_card_filter, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ c : C,
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = s),
        (if blockSupp c.1 ⊆ I then 1 else 0) =
      if foldedWeight c.1 ≤ s then (n - foldedWeight c.1).choose (n - s) else 0 := by
    intro c
    rw [← Finset.card_filter, Finset.filter_filter, card_finset_card_eq_and_subset hs,
      card_blockSupp_eq_foldedWeight]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : C ↦ foldedWeight c.1)
    (t := Finset.range (n + 1))
    (fun c _ ↦ Finset.mem_range_succ_iff.mpr (by
      rw [← card_blockSupp_eq_foldedWeight]; simpa using Finset.card_le_univ (blockSupp c.1)))]
  have hrange : Finset.range (n + 1) =
      Finset.range (s + 1) ∪ Finset.Ico (s + 1) (n + 1) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Ico (s + 1) (n + 1)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
  rw [hrange, Finset.sum_union hdisj]
  have htail : ∑ j ∈ Finset.Ico (s + 1) (n + 1),
      ∑ c ∈ Finset.univ.filter (fun c : C ↦ foldedWeight c.1 = j),
        (if foldedWeight c.1 ≤ s then (n - foldedWeight c.1).choose (n - s) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun c hc ↦ ?_
    have hj_gt := (Finset.mem_Ico.mp hj).1; have hwc := (Finset.mem_filter.mp hc).2
    have hnot : ¬ foldedWeight c.1 ≤ s := by omega
    simp [hnot]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hconst : ∑ c ∈ Finset.univ.filter (fun c : C ↦ foldedWeight c.1 = j),
      (if foldedWeight c.1 ≤ s then (n - foldedWeight c.1).choose (n - s) else 0) =
      (Finset.univ.filter (fun c : C ↦ foldedWeight c.1 = j)).card *
        (n - j).choose (n - s) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp [(Finset.mem_filter.mp hc).2, hjs]
  rw [hconst, ← foldedWeightDist_eq_card_filter, mul_comm]

end CombinatorialHelpers

/-! ### 3. Binomial matrix inverse lemma (Lemma 31) -/

section BinomialMatrices

/-- **Lemma 31 (`M_n`)**: the `(n + 1) × (n + 1)` integer matrix with `(i, j)` entry
`(-1)^(n - i + j) * j.choose (n - i)`. -/
def binomialInvMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦ (-1 : ℤ) ^ (n - i.1 + j.1) * (j.1.choose (n - i.1) : ℤ)

/-- **Lemma 31 (`N_n`)**: the `(n + 1) × (n + 1)` integer matrix with `(i, j)` entry
`(n - j).choose i`. -/
def binomialCoeffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦ ((n - j.1).choose i.1 : ℤ)

/-- **Lemma 31 (`\label{lemma M N inverses}`)**: `M_n * N_n = 1` over `ℤ`. -/
theorem binomialInvMatrix_mul_binomialCoeffMatrix (n : ℕ) :
    binomialInvMatrix n * binomialCoeffMatrix n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [binomialInvMatrix, binomialCoeffMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single ⟨n - i.1, by omega⟩]
    · have heven : Even (n - i.1 + (n - i.1)) := ⟨n - i.1, by omega⟩
      simp [heven.neg_one_pow]
    · intro l _ hl
      have hl' : l.1 ≠ n - i.1 := fun h ↦ hl (Fin.ext h)
      rcases lt_or_gt_of_ne hl' with hlt | hgt
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · simp [Nat.choose_eq_zero_of_lt hgt]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hij, ↓reduceIte]
    have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij_val with hlt | hgt
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : l.1 < n - i.1
      · simp [Nat.choose_eq_zero_of_lt hl]
      · simp [Nat.choose_eq_zero_of_lt (by omega : n - j.1 < l.1)]
    · set a := n - i.1
      set b := n - j.1
      have hsum_ico :
          ∑ l : Fin (n + 1), (-1 : ℤ) ^ (a + l.1) * (l.1.choose a : ℤ) * (b.choose l.1 : ℤ) =
          ∑ l ∈ Finset.Ico a (b + 1),
            (-1 : ℤ) ^ (a + l) * (l.choose a : ℤ) * (b.choose l : ℤ) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun l ↦ (-1 : ℤ) ^ (a + l) * (l.choose a : ℤ) * (b.choose l : ℤ))]
        refine (Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr (by
          have := Finset.mem_Ico.mp hl; omega)) fun l _ hl ↦ ?_).symm
        rw [Finset.mem_Ico] at hl
        rcases lt_or_ge l a with h1 | h2
        · simp [Nat.choose_eq_zero_of_lt h1]
        · simp [Nat.choose_eq_zero_of_lt (by omega : b < l)]
      rw [hsum_ico]
      have hbij :
          ∑ l ∈ Finset.Ico a (b + 1),
            (-1 : ℤ) ^ (a + l) * (l.choose a : ℤ) * (b.choose l : ℤ) =
          (b.choose a : ℤ) *
            ∑ m ∈ Finset.range (b - a + 1), (-1 : ℤ) ^ m * ((b - a).choose m : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun l _ ↦ l - a)
          (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hl; omega))
          (fun l₁ hl₁ l₂ hl₂ h ↦ by
            have := Finset.mem_Ico.mp hl₁; have := Finset.mem_Ico.mp hl₂; omega)
          (fun m hm ↦ ⟨a + m, Finset.mem_Ico.mpr (by
            have := Finset.mem_range.mp hm; omega), by omega⟩)
          (fun l hl ↦ ?_)
        have hl' := Finset.mem_Ico.mp hl
        have hcm : b.choose l * l.choose a = b.choose a * (b - a).choose (l - a) :=
          Nat.choose_mul hl'.1
        have hcm_z : (l.choose a : ℤ) * (b.choose l : ℤ) =
            (b.choose a : ℤ) * ((b - a).choose (l - a) : ℤ) := by
          exact_mod_cast (mul_comm (l.choose a) (b.choose l)).trans hcm
        have hpow : (-1 : ℤ) ^ (a + l) = (-1 : ℤ) ^ (l - a) := by
          rw [show a + l = 2 * a + (l - a) by omega, pow_add, pow_mul]; norm_num
        rw [mul_assoc, hcm_z, ← mul_assoc, mul_left_comm, hpow, mul_assoc]
      rw [hbij, alternating_sum_range_choose_eq_zero (by omega : 1 ≤ b - a), mul_zero]

/-- **Lemma 31 (`\label{lemma M N inverses}`)**: `N_n * M_n = 1` over `ℤ`. -/
theorem binomialCoeffMatrix_mul_binomialInvMatrix (n : ℕ) :
    binomialCoeffMatrix n * binomialInvMatrix n = 1 :=
  _root_.mul_eq_one_comm.mp (binomialInvMatrix_mul_binomialCoeffMatrix n)

private lemma sum_binomialInvRow_mul {n a : ℕ} (ha : a ≤ n) (f : Fin (n + 1) → ℤ) :
    (∑ u : Fin (n + 1), (-1 : ℤ) ^ (a + u.1) * (u.1.choose a : ℤ) * f u) =
      ∑ i ∈ Finset.range (n - a + 1),
        (-1 : ℤ) ^ i * ((a + i).choose i : ℤ) *
          (if h : a + i < n + 1 then f ⟨a + i, h⟩ else 0) := by
  have hf : ∀ u : Fin (n + 1),
      (-1 : ℤ) ^ (a + u.1) * (u.1.choose a : ℤ) * f u =
        (-1 : ℤ) ^ (a + u.1) * (u.1.choose a : ℤ) *
          (if h : u.1 < n + 1 then f ⟨u.1, h⟩ else 0) := by
    intro u; simp [u.2]
  simp_rw [hf]
  rw [Fin.sum_univ_eq_sum_range
    (fun u ↦ (-1 : ℤ) ^ (a + u) * (u.choose a : ℤ) *
      (if h : u < n + 1 then f ⟨u, h⟩ else 0))]
  refine (Finset.sum_bij_ne_zero (fun i _ _ ↦ a + i)
    (fun i hi _ ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ _ _ _ _ _ h ↦ by omega)
    (fun u hu hnz ↦ ?_)
    (fun i hi _ ↦ ?_)).symm
  · have hau : a ≤ u := by
      by_contra hlt; apply hnz; simp [Nat.choose_eq_zero_of_lt (by omega : u < a)]
    have hu_eq : a + (u - a) = u := by omega
    have hch_u : u.choose (u - a) = u.choose a := Nat.choose_symm hau
    have hpow_u : (-1 : ℤ) ^ (u - a) = (-1 : ℤ) ^ (a + u) := by
      rw [show a + u = 2 * a + (u - a) by omega, pow_add, pow_mul]; norm_num
    refine ⟨u - a, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega), ?_, hu_eq⟩
    intro h0
    rw [hu_eq, hch_u, hpow_u] at h0
    exact hnz h0
  · have hlt : a + i < n + 1 := by have := Finset.mem_range.mp hi; omega
    have hpow : (-1 : ℤ) ^ (a + (a + i)) = (-1 : ℤ) ^ i := by
      rw [show a + (a + i) = 2 * a + i by omega, pow_add, pow_mul]; norm_num
    have hch : (a + i).choose a = (a + i).choose i := by
      have h1 := Nat.choose_symm (by omega : i ≤ a + i)
      rwa [show a + i - i = a by omega] at h1
    simp only [hlt, ↓reduceDIte]
    rw [hpow, hch]

private lemma binomialCoeffMatrix_mulVec_foldedWeightDist_eq
    {F : Type*} [Field F] {n r : ℕ}
    (C : LinearArrayCode F (Fin n) (Fin r)) (t : Fin (n + 1)) :
    (binomialCoeffMatrix n *ᵥ fun u : Fin (n + 1) ↦ (foldedWeightDist C u.1 : ℤ)) t =
      ∑ j ∈ Finset.range (n - t.1 + 1),
        ((n - j).choose t.1 : ℤ) * (foldedWeightDist C j : ℤ) := by
  simp only [Matrix.mulVec, dotProduct, binomialCoeffMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun u ↦ ((n - u).choose t.1 : ℤ) * (foldedWeightDist C u : ℤ))]
  refine (Finset.sum_subset (Finset.range_mono (by omega : n - t.1 + 1 ≤ n + 1))
    fun u hu1 hu2 ↦ ?_).symm
  rw [Finset.mem_range] at hu1 hu2
  simp [Nat.choose_eq_zero_of_lt (by omega : n - u < t.1)]

end BinomialMatrices

/-! ### 4. Weight distribution of dually QMDS codes (Theorem 4) -/

section DuallyQMDSWeightDistribution

/-- Explicit closed-form weight formula for dually QMDS codes of type `[n, r, k, d]` over
`F_q` (`\label{dist}`). -/
def duallyQMDSWeightFormula (q n r k d j : ℕ) : ℤ :=
  (n.choose j : ℤ) * ∑ i ∈ Finset.range (j - d + 1),
    (-1 : ℤ) ^ i * (j.choose i : ℤ) * ((q : ℤ) ^ (k - r * (n - j + i)) - 1)

/-- Definitional equation for `duallyQMDSWeightFormula`. -/
theorem duallyQMDSWeightFormula_def (q n r k d j : ℕ) :
    duallyQMDSWeightFormula q n r k d j =
      (n.choose j : ℤ) * ∑ i ∈ Finset.range (j - d + 1),
        (-1 : ℤ) ^ i * (j.choose i : ℤ) * ((q : ℤ) ^ (k - r * (n - j + i)) - 1) :=
  rfl

private noncomputable def duallyQMDSMomentVec (q n r k : ℕ) : Fin (n + 1) → ℤ :=
  fun t ↦ if r * t.1 ≤ k then (n.choose t.1 : ℤ) * (q : ℤ) ^ (k - r * t.1) else (n.choose t.1 : ℤ)

private lemma duallyQMDSWeightFormula_eq_zero_of_lt {q n r k j : ℕ}
    (hr : 1 ≤ r) (hk : 0 < k) (hj1 : 1 ≤ j) (hjd : j < n - (k - 1) / r) :
    duallyQMDSWeightFormula q n r k (n - (k - 1) / r) j = 0 := by
  have hsub0 : j - (n - (k - 1) / r) = 0 := by omega
  rw [duallyQMDSWeightFormula, hsub0, zero_add, Finset.sum_range_one]
  have hle_mul : k ≤ r * (n - j) := by
    have hmod : k - 1 = r * ((k - 1) / r) + (k - 1) % r := (Nat.div_add_mod _ r).symm
    have hrem : (k - 1) % r < r := Nat.mod_lt _ hr
    have hmul : r * ((k - 1) / r + 1) ≤ r * (n - j) := Nat.mul_le_mul_left r (by omega)
    rw [mul_add, mul_one] at hmul; omega
  have hzero : k - r * (n - j) = 0 := by omega
  simp [hzero]

private lemma mulVec_binomialInvMatrix_momentVec_zero {q n r k : ℕ} (hkn : k < r * n) :
    (binomialInvMatrix n *ᵥ duallyQMDSMomentVec q n r k) ⟨0, Nat.zero_lt_succ n⟩ = 1 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
  · simp [binomialInvMatrix, duallyQMDSMomentVec, show ¬ r * n ≤ k by omega]
  · intro t _ ht
    have ht_lt : t.1 < n := by have := t.2; have : t.1 ≠ n := fun h ↦ ht (Fin.ext h); omega
    simp [binomialInvMatrix, Nat.choose_eq_zero_of_lt ht_lt]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma mulVec_binomialInvMatrix_momentVec_eq
    {q n r k j : ℕ} (hr : 1 ≤ r) (hk : 0 < k) (hkn : k < r * n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (binomialInvMatrix n *ᵥ duallyQMDSMomentVec q n r k) ⟨j, Nat.lt_succ_of_le hjn⟩ =
      duallyQMDSWeightFormula q n r k (n - (k - 1) / r) j := by
  let vecN := duallyQMDSMomentVec q n r k
  have hAj_sum :
      (binomialInvMatrix n *ᵥ vecN) ⟨j, Nat.lt_succ_of_le hjn⟩ =
      ∑ i ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) *
          (if h : n - j + i < n + 1 then vecN ⟨n - j + i, h⟩ else 0) := by
    simp only [Matrix.mulVec, dotProduct, binomialInvMatrix, Matrix.of_apply]
    simpa [show n - (n - j) = j by omega] using sum_binomialInvRow_mul (by omega : n - j ≤ n) vecN
  have hq_lt_n : k / r < n := by rw [Nat.div_lt_iff_lt_mul hr]; linarith [Nat.mul_comm n r]
  have hdiv_le : (k - 1) / r ≤ k / r := Nat.div_le_div_right (by omega)
  have hk_div_iff : ∀ t : ℕ, r * t ≤ k ↔ t ≤ k / r := fun t ↦ by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr).symm
  by_cases hj_lo : j < n - (k - 1) / r
  · rw [duallyQMDSWeightFormula_eq_zero_of_lt hr hk hj1 hj_lo, hAj_sum]
    have hle_mul : k ≤ r * (n - j) := by
      have hmod1 : r * ((k - 1) / r) + (k - 1) % r = k - 1 := Nat.div_add_mod (k - 1) r
      have hrem1 : (k - 1) % r < r := Nat.mod_lt _ hr
      have hmul : r * ((k - 1) / r + 1) ≤ r * (n - j) := Nat.mul_le_mul_left r (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    have hrewrite :
        ∑ i ∈ Finset.range (j + 1),
          (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) *
            (if h : n - j + i < n + 1 then vecN ⟨n - j + i, h⟩ else 0) =
        (n.choose j : ℤ) *
          ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ i * (j.choose i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : n - j + i < n + 1 := by have := Finset.mem_range.mp hi; omega
      have hzero : k - r * (n - j + i) = 0 := by
        have hle_i : r * (n - j) ≤ r * (n - j + i) := Nat.mul_le_mul_left r (by omega)
        omega
      have hvec : vecN ⟨n - j + i, hi_lt⟩ = (n.choose (n - j + i) : ℤ) := by
        dsimp only [vecN, duallyQMDSMomentVec]; split_ifs <;> simp [hzero]
      simp only [hi_lt, ↓reduceDIte, hvec]
      have hch : ((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ) =
          (n.choose j : ℤ) * (j.choose i : ℤ) := by
        exact_mod_cast choose_sub_mul_choose_eq hjn
      calc
        (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ) =
          (-1 : ℤ) ^ i * (((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ)) := by ring
        _ = (n.choose j : ℤ) * ((-1 : ℤ) ^ i * (j.choose i : ℤ)) := by rw [hch]; ring
    rw [hrewrite, alternating_sum_range_choose_eq_zero hj1, mul_zero]
  · push Not at hj_lo
    let m := k / r + j - n
    rw [hAj_sum, ← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ j + 1)]
    have hhead :
        ∑ i ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) *
            (if h : n - j + i < n + 1 then vecN ⟨n - j + i, h⟩ else 0) =
        (n.choose j : ℤ) * ∑ i ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ i * (j.choose i : ℤ) * (q : ℤ) ^ (k - r * (n - j + i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [m] at him
      have hi_lt : n - j + i < n + 1 := by omega
      have hle_i : r * (n - j + i) ≤ k := (hk_div_iff _).mpr (by omega : n - j + i ≤ k / r)
      simp only [hi_lt, ↓reduceDIte, vecN, duallyQMDSMomentVec, hle_i, ↓reduceIte]
      have hch : ((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ) =
          (n.choose j : ℤ) * (j.choose i : ℤ) := by
        exact_mod_cast choose_sub_mul_choose_eq hjn
      calc
        (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) *
            ((n.choose (n - j + i) : ℤ) * (q : ℤ) ^ (k - r * (n - j + i))) =
          (-1 : ℤ) ^ i * (((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ)) *
            (q : ℤ) ^ (k - r * (n - j + i)) := by ring
        _ = (n.choose j : ℤ) *
            ((-1 : ℤ) ^ i * (j.choose i : ℤ) * (q : ℤ) ^ (k - r * (n - j + i))) := by
          rw [hch]; ring
    have htail :
        ∑ i ∈ Finset.Ico (m + 1) (j + 1),
          (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) *
            (if h : n - j + i < n + 1 then vecN ⟨n - j + i, h⟩ else 0) =
        -(n.choose j : ℤ) *
          ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (j.choose i : ℤ) := by
      have h1 :
          ∑ i ∈ Finset.Ico (m + 1) (j + 1),
            (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) *
              (if h : n - j + i < n + 1 then vecN ⟨n - j + i, h⟩ else 0) =
          (n.choose j : ℤ) *
            ∑ i ∈ Finset.Ico (m + 1) (j + 1), (-1 : ℤ) ^ i * (j.choose i : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_Ico.mp hi
        have hi_lt : n - j + i < n + 1 := by omega
        have hgt_i : ¬ r * (n - j + i) ≤ k := by rw [hk_div_iff]; omega
        simp only [hi_lt, ↓reduceDIte, vecN, duallyQMDSMomentVec, hgt_i, ↓reduceIte]
        have hch : ((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ) =
            (n.choose j : ℤ) * (j.choose i : ℤ) := by
          exact_mod_cast choose_sub_mul_choose_eq hjn
        calc
          (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ) =
            (-1 : ℤ) ^ i * (((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ)) := by ring
          _ = (n.choose j : ℤ) * ((-1 : ℤ) ^ i * (j.choose i : ℤ)) := by rw [hch]; ring
      rw [h1, alternating_sum_Ico_choose hj1 (by omega : m ≤ j)]; ring
    rw [hhead, htail]
    have hcomb :
        (n.choose j : ℤ) * ∑ i ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ i * (j.choose i : ℤ) * (q : ℤ) ^ (k - r * (n - j + i)) +
          -(n.choose j : ℤ) *
            ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (j.choose i : ℤ) =
        (n.choose j : ℤ) * ∑ i ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ i * (j.choose i : ℤ) * ((q : ℤ) ^ (k - r * (n - j + i)) - 1) := by
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcomb, duallyQMDSWeightFormula]
    congr 1
    by_cases hdvd : r ∣ k
    · obtain ⟨q₀, hkq₀⟩ := hdvd
      have hq₀_pos : 1 ≤ q₀ := by
        cases q₀ with
        | zero => simp [hkq₀] at hk
        | succ q₀ => omega
      have hdiv1 : k / r = q₀ := by rw [hkq₀, Nat.mul_div_right _ hr]
      have hdiv2 : (k - 1) / r = q₀ - 1 := by
        have hnum : k - 1 = (r - 1) + (q₀ - 1) * r := by
          have : q₀ - 1 + 1 = q₀ := by omega
          conv_lhs => rw [hkq₀, ← this, mul_add, mul_one, mul_comm r (q₀ - 1)]
          omega
        rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
      have harg : n - j + (j - (n - (q₀ - 1)) + 1) = q₀ := by omega
      have hzero : k - r * (n - j + (j - (n - (k - 1) / r) + 1)) = 0 := by
        rw [hdiv2, hkq₀, harg, Nat.sub_self]
      rw [show m = j - (n - (k - 1) / r) + 1 by dsimp only [m]; omega,
        Finset.sum_range_succ, hzero]
      simp
    · have hpred := (pred_div_eq_div_iff_not_dvd hr hk).mpr hdvd
      rw [show m = j - (n - (k - 1) / r) by dsimp only [m]; omega]

variable {F : Type*} [Field F] [Fintype F] {n r : ℕ}

/-- **Theorem 4 (`\label{dist}`)**: the folded weight distribution of a dually QMDS code `C` of
type `[n, r, k, d]` over `F_q` satisfies `A_0(C) = 1`, `A_j(C) = 0` for `1 ≤ j < d`, and
`A_j(C) = duallyQMDSWeightFormula q n r k d j` for `d ≤ j ≤ n`. -/
theorem IsDuallyQMDS.foldedWeightDist_eq
    {C : LinearArrayCode F (Fin n) (Fin r)} (hC : IsDuallyQMDS C) :
    foldedWeightDist C 0 = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < foldedMinDist C → foldedWeightDist C j = 0) ∧
      (∀ j : ℕ, foldedMinDist C ≤ j → j ≤ n →
        (foldedWeightDist C j : ℤ) =
          duallyQMDSWeightFormula (Fintype.card F) n r
            (Module.finrank F C) (foldedMinDist C) j) := by
  refine ⟨foldedWeightDist_zero_eq_one C,
    fun j hj1 hjd ↦ foldedWeightDist_eq_zero_of_lt_foldedMinDist hj1 hjd,
    fun j hdj hjn ↦ ?_⟩
  have hr := hC.1.1; have hne := hC.1.2.1; have hd_eq := hC.1.2.2; have hne_dual := hC.2.2.1
  have hk_pos : 0 < Module.finrank F C := by
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne; exact Module.finrank_pos
  have hk_lt : Module.finrank F C < r * n := by
    have : Nontrivial (foldedDual C) := Submodule.nontrivial_iff_ne_bot.mpr hne_dual
    have : 0 < Module.finrank F (foldedDual C) := Module.finrank_pos
    have hsum := finrank_add_finrank_foldedDual C; omega
  have hj1 : 1 ≤ j := by have := foldedMinDist_pos_iff.mpr hne; omega
  rw [hd_eq] at hdj ⊢
  let vecA : Fin (n + 1) → ℤ := fun u ↦ (foldedWeightDist C u.1 : ℤ)
  let vecN := duallyQMDSMomentVec (Fintype.card F) n r (Module.finrank F C)
  have hNA : binomialCoeffMatrix n *ᵥ vecA = vecN := by
    ext t
    rw [binomialCoeffMatrix_mulVec_foldedWeightDist_eq]
    have ht : t.1 ≤ n := Nat.lt_succ_iff.mp t.2
    have hsum := sum_natCard_blockShorten_eq C (by omega : n - t.1 ≤ n)
    rw [show n - (n - t.1) = t.1 by omega] at hsum
    have hshort := (isDuallyQMDS_iff_forall_finrank_blockShorten hr hne hne_dual).mp hC
    have hcard_each : ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = n - t.1),
        Nat.card (Papers.arxiv_2406_13355.blockShorten C I) =
          if r * t.1 ≤ Module.finrank F C then
            Fintype.card F ^ (Module.finrank F C - r * t.1)
          else 1 := by
      intro I hI
      have hIc : I.card = n - t.1 := (Finset.mem_filter.mp hI).2
      have hrt : r * (n - I.card) = r * t.1 := by rw [hIc]; congr 1; omega
      rw [natCard_foldedCode]
      split_ifs with hle
      · rw [(hshort I).1 (by omega), show n - I.card = t.1 by omega]
      · rw [(hshort I).2 (by omega), pow_zero]
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_const] at hsum
    have hcount : (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = n - t.1)).card =
        n.choose t.1 := by
      have hp : (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = n - t.1)).card =
          (Finset.univ : Finset (Fin n)).card.choose (n - t.1) := by
        rw [← Finset.card_powersetCard]; congr 1; ext I; simp
      rw [hp, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_symm ht
    rw [hcount, smul_eq_mul] at hsum
    have hsum_z : (∑ j ∈ Finset.range (n - t.1 + 1),
        ((n - j).choose t.1 : ℤ) * (foldedWeightDist C j : ℤ)) =
        (n.choose t.1 *
          (if r * t.1 ≤ Module.finrank F C then
            Fintype.card F ^ (Module.finrank F C - r * t.1)
          else 1) : ℕ) := by
      exact_mod_cast hsum.symm
    rw [hsum_z]
    dsimp only [vecN, duallyQMDSMomentVec]
    split_ifs <;> push_cast <;> ring
  have hAN : vecA = binomialInvMatrix n *ᵥ vecN := by
    rw [← hNA, Matrix.mulVec_mulVec, binomialInvMatrix_mul_binomialCoeffMatrix, Matrix.one_mulVec]
  exact (congrFun hAN ⟨j, Nat.lt_succ_of_le hjn⟩).trans
    (mulVec_binomialInvMatrix_momentVec_eq hr hk_pos hk_lt hj1 hjn)

end DuallyQMDSWeightDistribution

/-! ### 5. MacWilliams equations for the folded Hamming distance (Theorem 5) -/

section FoldedMacWilliams

variable {F : Type*} [Field F] [Fintype F] {n r : ℕ}

/-- **Theorem 5 (cleared-denominator form, `\label{mw}`)**: for any folded linear code `C` of
length `n` and folding parameter `r` over `F_q` and any `v ≤ n`,
`q^(r*v) * ∑_{j=0}^{n-v} \binom{n-j}{v} A_j(C) = q^k * ∑_{j=0}^v \binom{n-j}{n-v} A_j(C^⊥)`. -/
theorem folded_macWilliams_equations_nat
    (C : LinearArrayCode F (Fin n) (Fin r)) {v : ℕ} (hv : v ≤ n) :
    Fintype.card F ^ (r * v) *
        ∑ j ∈ Finset.range (n - v + 1), (n - j).choose v * foldedWeightDist C j =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ Finset.range (v + 1),
          (n - j).choose (n - v) * foldedWeightDist (foldedDual C) j := by
  have h1 := sum_natCard_blockShorten_eq C (by omega : n - v ≤ n)
  rw [show n - (n - v) = v by omega] at h1
  have h2 := sum_natCard_blockShorten_eq (foldedDual C) hv
  rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun I _ ↦ Finset.univ \ I)
    (fun I hI ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hIc : I.card = n - v := (Finset.mem_filter.mp hI).2
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      omega⟩)
    (fun I₁ _ I₂ _ h ↦ by
      have h1' := congrArg (fun S : Finset (Fin n) ↦ Finset.univ \ S) h
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1')
    (fun J hJ ↦ ⟨Finset.univ \ J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hJc : J.card = v := (Finset.mem_filter.mp hJ).2
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
      omega⟩, Finset.sdiff_sdiff_eq_self (Finset.subset_univ J)⟩)
    (fun I hI ↦ ?_)
  have hIc : I.card = n - v := (Finset.mem_filter.mp hI).2
  set J := Finset.univ \ I
  have hJc : J.card = v := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    omega
  rw [natCard_foldedCode, natCard_foldedCode, ← pow_add, ← pow_add, ← foldedDual_blockRestrict]
  congr 1
  have hdim_sum := finrank_blockRestrict_compl_add_finrank_blockShorten C I
  change Module.finrank F (blockRestrict C J) + Module.finrank F (blockShorten C I) =
    Module.finrank F C at hdim_sum
  have hdual_sum := finrank_add_finrank_foldedDual (blockRestrict C J)
  have hrv : r * J.card = r * v := by rw [hJc]
  omega

/-- **Theorem 5 (`\label{mw}`)**: MacWilliams equations in the folded Hamming distance for any
folded linear code `C` of type `[n, r, k, d]` over `F_q` and `v ≤ n`. -/
theorem folded_macWilliams_equations
    (C : LinearArrayCode F (Fin n) (Fin r)) {v : ℕ} (hv : v ≤ n) :
    ∑ j ∈ Finset.range (n - v + 1),
        ((n - j).choose v : ℚ) * (foldedWeightDist C j : ℚ) =
      (Fintype.card F : ℚ) ^ ((Module.finrank F C : ℤ) - (r * v : ℤ)) *
        ∑ j ∈ Finset.range (v + 1),
          ((n - j).choose (n - v) : ℚ) * (foldedWeightDist (foldedDual C) j : ℚ) := by
  have hq_pos : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hnat_q :
      ((Fintype.card F : ℚ) ^ (r * v)) *
        ∑ j ∈ Finset.range (n - v + 1),
          ((n - j).choose v : ℚ) * (foldedWeightDist C j : ℚ) =
      ((Fintype.card F : ℚ) ^ Module.finrank F C) *
        ∑ j ∈ Finset.range (v + 1),
          ((n - j).choose (n - v) : ℚ) * (foldedWeightDist (foldedDual C) j : ℚ) := by
    exact_mod_cast folded_macWilliams_equations_nat C hv
  rw [zpow_sub₀ (ne_of_gt hq_pos), zpow_natCast, ← Nat.cast_mul, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ (ne_of_gt hq_pos)), mul_comm]
  exact hnat_q

end FoldedMacWilliams

/-! ### 6. Degrees of freedom, characterization, and Example 34 -/

section WeightDistributionDegreesOfFreedom

variable {F : Type*} [Field F] [Fintype F] {n r : ℕ}

/-- **Theorem 6 (`\label{th distribution degree freedom}`)**: for a nontrivial proper folded
linear code `C` of type `[n, r, k, d]` with dual minimum distance
`d^⊥ = foldedMinDist (foldedDual C)`, every outer weight `A_j(C)` with `n - d^⊥ + 1 ≤ j ≤ n` is
uniquely determined by `A_d(C), ..., A_{n - d^⊥}(C)`. -/
theorem foldedWeightDist_eq_of_ge_sub_dual_dist
    {C : LinearArrayCode F (Fin n) (Fin r)} (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥)
    {j : ℕ} (hj_lo : n - foldedMinDist (foldedDual C) + 1 ≤ j) (hj_hi : j ≤ n) :
    (foldedWeightDist C j : ℤ) =
      ∑ i ∈ Finset.range (j + foldedMinDist (foldedDual C) - n),
        (-1 : ℤ) ^ i *
          ((n.choose j : ℤ) * (j.choose i : ℤ) *
              ((Fintype.card F : ℤ) ^ (Module.finrank F C - r * (n - j + i)) - 1) -
            ∑ v ∈ Finset.Icc (foldedMinDist C) (n - foldedMinDist (foldedDual C)),
              ((n - j + i).choose i : ℤ) * ((n - v).choose (n - j + i) : ℤ) *
                (foldedWeightDist C v : ℤ)) := by
  set d := foldedMinDist C
  set dDual := foldedMinDist (foldedDual C)
  set k := Module.finrank F C
  set q := Fintype.card F
  have hd_pos : 1 ≤ d := foldedMinDist_pos_iff.mpr hC
  have hdDual_pos : 1 ≤ dDual := foldedMinDist_pos_iff.mpr hCdual
  have hdDual_le : dDual ≤ n := foldedMinDist_le_length (foldedDual C)
  have hk_bound : r * (dDual - 1) ≤ k := by
    have hsb := folded_singleton_bound_finrank hCdual
    rw [finrank_foldedDual] at hsb
    have hk_le : k ≤ r * n := finrank_le_mul C
    have hmul : r * (n - dDual + 1) = r * n - r * (dDual - 1) := by
      rw [show n - dDual + 1 = n - (dDual - 1) by omega, Nat.mul_sub]
    have hmul_le : r * (dDual - 1) ≤ r * n := Nat.mul_le_mul_left r (by omega)
    dsimp only [k, dDual] at *
    omega
  let m := dDual - 1
  let vecX : Fin (m + 1) → ℤ := fun a ↦ (foldedWeightDist C (n - m + a.1) : ℤ)
  let vecY : Fin (m + 1) → ℤ := fun u ↦
    (n.choose u.1 : ℤ) * ((q : ℤ) ^ (k - r * u.1) - 1) -
      ∑ v ∈ Finset.Icc d (n - dDual), ((n - v).choose u.1 : ℤ) * (foldedWeightDist C v : ℤ)
  have hNX : binomialCoeffMatrix m *ᵥ vecX = vecY := by
    ext u
    have hu_lt : u.1 < dDual := by omega
    have hu_le_n : u.1 ≤ n := by omega
    have hmw := folded_macWilliams_equations_nat C hu_le_n
    have hrhs_mw :
        ∑ j' ∈ Finset.range (u.1 + 1),
          (n - j').choose (n - u.1) * foldedWeightDist (foldedDual C) j' =
        n.choose u.1 := by
      rw [Finset.sum_eq_single 0]
      · simp [Nat.choose_symm hu_le_n]
      · intro j' hj1 hj0
        have := Finset.mem_range.mp hj1
        rw [foldedWeightDist_eq_zero_of_lt_foldedMinDist
          (Nat.one_le_iff_ne_zero.mpr hj0) (by omega), mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [hrhs_mw] at hmw
    have hpow_eq : q ^ (r * u.1) * q ^ (k - r * u.1) = q ^ k := by
      rw [← pow_add, Nat.add_sub_of_le (le_trans (Nat.mul_le_mul_left r (by omega)) hk_bound)]
    have hlhs_mw :
        ∑ j' ∈ Finset.range (n - u.1 + 1), (n - j').choose u.1 * foldedWeightDist C j' =
        n.choose u.1 * q ^ (k - r * u.1) := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fintype.card_pos (α := F)) _)
      rw [hmw, ← hpow_eq]; ring
    have hsplit_range :
        ∑ j' ∈ Finset.range (n - u.1 + 1),
          ((n - j').choose u.1 : ℤ) * (foldedWeightDist C j' : ℤ) =
        ((n.choose u.1 : ℤ) * 1) +
          (∑ v ∈ Finset.Icc d (n - dDual),
            ((n - v).choose u.1 : ℤ) * (foldedWeightDist C v : ℤ)) +
          (∑ j' ∈ Finset.Ico (n - m) (n - u.1 + 1),
            ((n - j').choose u.1 : ℤ) * (foldedWeightDist C j' : ℤ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n - u.1 + 1))]
      have herase : (Finset.range (n - u.1 + 1)).erase 0 = Finset.Ico 1 (n - u.1 + 1) := by
        ext x; simp [Finset.mem_Ico]; omega
      rw [herase,
        ← Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ n - m) (by omega : n - m ≤ n - u.1 + 1),
        Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (n - m) (n - u.1 + 1))]
      simp only [foldedWeightDist_zero_eq_one, Nat.cast_one, Nat.sub_zero, mul_one]
      rw [← add_assoc]
      congr 1; congr 1
      by_cases hd_le_mid : d ≤ n - dDual
      · have hIcc : Finset.Icc d (n - dDual) = Finset.Ico d (n - m) := by
          ext x; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [← Finset.Ico_union_Ico_eq_Ico hd_pos (by omega : d ≤ n - m),
          Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 d (n - m)), hIcc]
        have hvanish : ∑ j' ∈ Finset.Ico 1 d,
            ((n - j').choose u.1 : ℤ) * (foldedWeightDist C j' : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun j' hj' ↦ ?_
          have hj'_mem := Finset.mem_Ico.mp hj'
          rw [foldedWeightDist_eq_zero_of_lt_foldedMinDist hj'_mem.1 hj'_mem.2,
            Nat.cast_zero, mul_zero]
        rw [hvanish, zero_add]
      · have hIcc_empty : Finset.Icc d (n - dDual) = ∅ := by
          ext x; simp [Finset.mem_Icc]; omega
        rw [hIcc_empty, Finset.sum_empty]
        refine Finset.sum_eq_zero fun j' hj' ↦ ?_
        have hj'_mem := Finset.mem_Ico.mp hj'
        rw [foldedWeightDist_eq_zero_of_lt_foldedMinDist hj'_mem.1 (by omega : j' < d),
          Nat.cast_zero, mul_zero]
    have hlhs_z :
        ∑ j' ∈ Finset.range (n - u.1 + 1),
          ((n - j').choose u.1 : ℤ) * (foldedWeightDist C j' : ℤ) =
        (n.choose u.1 : ℤ) * (q : ℤ) ^ (k - r * u.1) := by exact_mod_cast hlhs_mw
    rw [Matrix.mulVec, dotProduct]
    simp only [binomialCoeffMatrix, Matrix.of_apply, vecX, vecY]
    have hmat_sum :
        ∑ a : Fin (m + 1), ((m - a.1).choose u.1 : ℤ) * (foldedWeightDist C (n - m + a.1) : ℤ) =
        ∑ j' ∈ Finset.Ico (n - m) (n - u.1 + 1),
          ((n - j').choose u.1 : ℤ) * (foldedWeightDist C j' : ℤ) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun a ↦ ((m - a).choose u.1 : ℤ) * (foldedWeightDist C (n - m + a) : ℤ))]
      refine Finset.sum_bij_ne_zero (fun a _ _ ↦ n - m + a)
        (fun a ha hnz ↦ ?_)
        (fun _ _ _ _ _ _ h ↦ by omega)
        (fun j' hj' hnz ↦ ⟨j' - (n - m), Finset.mem_range.mpr (by
          have := Finset.mem_Ico.mp hj'; dsimp only [m]; omega), ?_, by
          have := Finset.mem_Ico.mp hj'; omega⟩)
        (fun a _ _ ↦ by rw [show m - a = n - (n - m + a) by dsimp only [m]; omega])
      · have := Finset.mem_range.mp ha
        by_cases hle : u.1 ≤ m - a
        · exact Finset.mem_Ico.mpr ⟨by omega, by dsimp only [m] at *; omega⟩
        · exfalso; apply hnz
          simp [Nat.choose_eq_zero_of_lt (by dsimp only [m] at hle; omega : m - a < u.1)]
      · intro h0
        have := Finset.mem_Ico.mp hj'
        rw [show m - (j' - (n - m)) = n - j' by dsimp only [m]; omega,
          show n - m + (j' - (n - m)) = j' by omega] at h0
        exact hnz (by exact_mod_cast h0)
    rw [hmat_sum]; linarith [hsplit_range, hlhs_z]
  have hX : vecX = binomialInvMatrix m *ᵥ vecY := by
    rw [← hNX, Matrix.mulVec_mulVec, binomialInvMatrix_mul_binomialCoeffMatrix, Matrix.one_mulVec]
  let a0 : Fin (m + 1) := ⟨j - (n - m), by dsimp only [m]; omega⟩
  have hrow := congrFun hX a0
  simp only [vecX, show n - m + a0.1 = j by simp only [a0, m]; omega,
    Matrix.mulVec, dotProduct, binomialInvMatrix, Matrix.of_apply] at hrow
  rw [hrow, sum_binomialInvRow_mul (by dsimp only [m]; omega : m - a0.1 ≤ m) vecY]
  have ha0_val : a0.1 = j - (n - (dDual - 1)) := rfl
  have ha0_le : a0.1 ≤ m := by rw [ha0_val]; dsimp only [m]; dsimp only [dDual] at hj_lo; omega
  have hbound : m - (m - a0.1) + 1 = j + dDual - n := by
    rw [Nat.sub_sub_self ha0_le, ha0_val]
    dsimp only [dDual] at hj_lo; omega
  rw [hbound]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt_m : m - a0.1 + i < m + 1 := by
    have := Finset.mem_range.mp hi; simp only [a0, m] at *; omega
  simp only [hlt_m, ↓reduceDIte]
  have hidx : m - a0.1 + i = n - j + i := by simp only [a0, m]; omega
  have hch2 : ((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ) =
      (n.choose j : ℤ) * (j.choose i : ℤ) := by
    exact_mod_cast choose_sub_mul_choose_eq hj_hi
  dsimp only [vecY]
  rw [hidx]
  have hterm1 :
      (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) *
          ((n.choose (n - j + i) : ℤ) * ((q : ℤ) ^ (k - r * (n - j + i)) - 1)) =
        (-1 : ℤ) ^ i *
          ((n.choose j : ℤ) * (j.choose i : ℤ) * ((q : ℤ) ^ (k - r * (n - j + i)) - 1)) := by
    calc
      (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) *
          ((n.choose (n - j + i) : ℤ) * ((q : ℤ) ^ (k - r * (n - j + i)) - 1)) =
        (-1 : ℤ) ^ i * (((n - j + i).choose i : ℤ) * (n.choose (n - j + i) : ℤ)) *
          ((q : ℤ) ^ (k - r * (n - j + i)) - 1) := by ring
      _ = (-1 : ℤ) ^ i *
          ((n.choose j : ℤ) * (j.choose i : ℤ) * ((q : ℤ) ^ (k - r * (n - j + i)) - 1)) := by
        rw [hch2]; ring
  have hterm2 :
      (-1 : ℤ) ^ i * ((n - j + i).choose i : ℤ) *
          (∑ v ∈ Finset.Icc d (n - dDual),
            ((n - v).choose (n - j + i) : ℤ) * (foldedWeightDist C v : ℤ)) =
        (-1 : ℤ) ^ i *
          (∑ v ∈ Finset.Icc d (n - dDual),
            ((n - j + i).choose i : ℤ) * ((n - v).choose (n - j + i) : ℤ) *
              (foldedWeightDist C v : ℤ)) := by
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [mul_sub, hterm1, hterm2, ← mul_sub]

/-- **Corollary 33**: a nontrivial proper folded linear code `C` of type `[n, r, k, d]` over `F_q`
is dually QMDS if and only if its folded weight distribution `A_j(C)` (`1 ≤ j ≤ n`) is given by
`duallyQMDSWeightFormula q n r k (n - (k - 1) / r) j`. -/
theorem isDuallyQMDS_iff_foldedWeightDist_eq
    {C : LinearArrayCode F (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥) :
    IsDuallyQMDS C ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ n →
        (foldedWeightDist C j : ℤ) =
          duallyQMDSWeightFormula (Fintype.card F) n r (Module.finrank F C)
            (n - (Module.finrank F C - 1) / r) j := by
  classical
  have : Fintype C := Fintype.ofFinite C
  have : Fintype (foldedDual C) := Fintype.ofFinite _
  have hk_pos : 0 < Module.finrank F C := by
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC; exact Module.finrank_pos
  have hk_lt : Module.finrank F C < r * n := by
    have : Nontrivial (foldedDual C) := Submodule.nontrivial_iff_ne_bot.mpr hCdual
    have : 0 < Module.finrank F (foldedDual C) := Module.finrank_pos
    have hsum := finrank_add_finrank_foldedDual C; omega
  constructor
  · intro hQMDS j hj1 hjn
    have hd_eq : foldedMinDist C = n - (Module.finrank F C - 1) / r := hQMDS.1.2.2
    obtain ⟨_, hlt, hge⟩ := hQMDS.foldedWeightDist_eq
    by_cases hjd : j < foldedMinDist C
    · rw [hlt j hj1 hjd, Nat.cast_zero,
        duallyQMDSWeightFormula_eq_zero_of_lt hr hk_pos hj1 (hd_eq ▸ hjd)]
    · push Not at hjd; have h1 := hge j hjd hjn; rwa [hd_eq] at h1
  · intro hform
    have hQMDS_C : IsQMDS C := by
      refine ⟨hr, hC, le_antisymm (folded_singleton_bound_dist hC hr) ?_⟩
      rw [le_foldedMinDist_iff hC]
      intro c hc hc0
      by_contra hlt; push Not at hlt
      have hw_pos : 1 ≤ foldedWeight c := by
        by_contra h0; exact hc0 (foldedWeight_eq_zero_iff.mp (by omega))
      have hw_le : foldedWeight c ≤ n := by
        rw [← card_blockSupp_eq_foldedWeight]; simpa using Finset.card_le_univ (blockSupp c)
      have h0 : (foldedWeightDist C (foldedWeight c) : ℤ) = 0 := by
        rw [hform _ hw_pos hw_le, duallyQMDSWeightFormula_eq_zero_of_lt hr hk_pos hw_pos hlt]
      have hcard0 :
          (Finset.univ.filter fun x : C ↦ foldedWeight x.1 = foldedWeight c).card = 0 := by
        rw [← foldedWeightDist_eq_card_filter]; exact_mod_cast h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
      exact hcard0 (Finset.mem_univ (⟨c, hc⟩ : C)) rfl
    refine ⟨hQMDS_C, hr, hCdual, le_antisymm (folded_singleton_bound_dist hCdual hr) ?_⟩
    have hdual_d0 : n - (Module.finrank F (foldedDual C) - 1) / r = Module.finrank F C / r + 1 := by
      rw [finrank_foldedDual C]
      set qk := Module.finrank F C / r
      set rk := Module.finrank F C % r
      have hmod : Module.finrank F C = r * qk + rk := (Nat.div_add_mod _ r).symm
      have hrem : rk < r := Nat.mod_lt _ hr
      have hrem_lt : r - 1 - rk < r := by omega
      have hmul_comm : n * r = r * n := Nat.mul_comm n r
      have hq_lt : qk < n := by rw [Nat.div_lt_iff_lt_mul hr]; omega
      have hsum_n : qk + 1 + (n - 1 - qk) = n := by omega
      have hnum : r * n - Module.finrank F C - 1 = (r - 1 - rk) + (n - 1 - qk) * r := by
        have hrn : r * n = qk * r + r + (n - 1 - qk) * r := by
          calc r * n = r * (qk + 1 + (n - 1 - qk)) := congrArg (r * ·) hsum_n.symm
            _ = qk * r + r + (n - 1 - qk) * r := by ring
        have hmod' : Module.finrank F C = qk * r + rk := by
          linarith [Nat.mul_comm r qk]
        have hsub1 : r * n - Module.finrank F C = (r - rk) + (n - 1 - qk) * r := by
          apply Nat.sub_eq_of_eq_add; omega
        rw [hsub1]; omega
      have hsub : n - (n - 1 - qk) = qk + 1 := Nat.sub_eq_of_eq_add hsum_n.symm
      rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hrem_lt, zero_add, hsub]
    rw [hdual_d0, le_foldedMinDist_iff hCdual]
    intro y hy hy0
    by_contra hlt; push Not at hlt
    set v := foldedWeight y
    have hv1 : 1 ≤ v := by by_contra h0; exact hy0 (foldedWeight_eq_zero_iff.mp (by omega))
    have hq_lt_n : Module.finrank F C / r < n := by
      rw [Nat.div_lt_iff_lt_mul hr]; linarith [Nat.mul_comm n r]
    have hv_le_n : v ≤ n := by omega
    have hrv_le_k : r * v ≤ Module.finrank F C := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr).mp (by omega)
    let vecA : Fin (n + 1) → ℤ := fun u ↦ (foldedWeightDist C u.1 : ℤ)
    let vecN := duallyQMDSMomentVec (Fintype.card F) n r (Module.finrank F C)
    have hAN : vecA = binomialInvMatrix n *ᵥ vecN := by
      ext u; simp only [vecA]
      by_cases hu0 : u.1 = 0
      · rw [show u = ⟨0, Nat.zero_lt_succ n⟩ from Fin.ext hu0,
          foldedWeightDist_zero_eq_one, Nat.cast_one]
        exact (mulVec_binomialInvMatrix_momentVec_zero hk_lt).symm
      · have hu1 : 1 ≤ u.1 := Nat.one_le_iff_ne_zero.mpr hu0
        have hun : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
        rw [hform u.1 hu1 hun]
        exact (mulVec_binomialInvMatrix_momentVec_eq hr hk_pos hk_lt hu1 hun).symm
    have hNA : binomialCoeffMatrix n *ᵥ vecA = vecN := by
      rw [hAN, Matrix.mulVec_mulVec, binomialCoeffMatrix_mul_binomialInvMatrix, Matrix.one_mulVec]
    have hmoment_v := congrFun hNA ⟨v, Nat.lt_succ_of_le hv_le_n⟩
    rw [binomialCoeffMatrix_mulVec_foldedWeightDist_eq] at hmoment_v
    simp only [vecN, duallyQMDSMomentVec, hrv_le_k, ↓reduceIte] at hmoment_v
    have hmoment_nat :
        ∑ j ∈ Finset.range (n - v + 1), (n - j).choose v * foldedWeightDist C j =
          n.choose v * Fintype.card F ^ (Module.finrank F C - r * v) := by
      exact_mod_cast hmoment_v
    have hmw := folded_macWilliams_equations_nat C hv_le_n
    rw [hmoment_nat] at hmw
    have hpow_eq :
        Fintype.card F ^ (r * v) * Fintype.card F ^ (Module.finrank F C - r * v) =
          Fintype.card F ^ Module.finrank F C := by
      rw [← pow_add, Nat.add_sub_of_le hrv_le_k]
    have hrhs_eq :
        ∑ j ∈ Finset.range (v + 1),
          (n - j).choose (n - v) * foldedWeightDist (foldedDual C) j = n.choose v := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fintype.card_pos (α := F)) _)
      rw [← hmw, ← hpow_eq]; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < v + 1))] at hrhs_eq
    simp only [Nat.sub_zero, Nat.choose_symm hv_le_n, foldedWeightDist_zero_eq_one,
      mul_one] at hrhs_eq
    have herase_zero :
        ∑ j ∈ (Finset.range (v + 1)).erase 0,
          (n - j).choose (n - v) * foldedWeightDist (foldedDual C) j = 0 := by omega
    have hterm_zero := Finset.sum_eq_zero_iff.mp herase_zero v
      (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩)
    simp only [Nat.choose_self, one_mul] at hterm_zero
    have hcard0 :
        (Finset.univ.filter fun x : foldedDual C ↦ foldedWeight x.1 = v).card = 0 := by
      rwa [← foldedWeightDist_eq_card_filter]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
    exact hcard0 (Finset.mem_univ (⟨y, hy⟩ : foldedDual C)) rfl

/-- **Example 34**: the `[3, 3, 4, 2]` binary QMDS code `example10Code (ZMod 2)` has at least `4`
codewords of folded weight `2`. -/
theorem four_le_foldedWeightDist_example10Code_two :
    4 ≤ foldedWeightDist (example10Code (ZMod 2)) 2 := by
  let c₀ : Fin 3 → (Fin 3 → ZMod 2) := fun i j ↦
    if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 0) then 1 else 0
  let c₁ : Fin 3 → (Fin 3 → ZMod 2) := fun i j ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0
  let c₂ : Fin 3 → (Fin 3 → ZMod 2) := fun i j ↦
    if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then 1 else 0
  let c₃ : Fin 3 → (Fin 3 → ZMod 2) := fun i j ↦
    if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 2 ∧ j.1 = 0) then 1 else 0
  have hmem : ∀ (a : Fin 4 → ZMod 2) (c : Fin 3 → (Fin 3 → ZMod 2)),
      (∀ i j, c i j = (a ᵥ* example10GenMatrix (ZMod 2)) (i, j)) →
      c ∈ example10Code (ZMod 2) := by
    intro a c hca
    have hflat : arrayFlattenLinearEquiv (ZMod 2) (Fin 3) (Fin 3) c ∈
        flattenCode (example10Code (ZMod 2)) := by
      rw [← (isFoldedGeneratorMatrix_example10Code (ZMod 2)).eq, Matrix.mem_generatedBy_iff]
      exact ⟨a, by ext ⟨i, j⟩; exact (hca i j).symm⟩
    rwa [mem_flattenCode, LinearEquiv.symm_apply_apply] at hflat
  have hc₀_mem : c₀ ∈ example10Code (ZMod 2) := hmem ![1, 0, 0, 0] c₀ (by decide)
  have hc₁_mem : c₁ ∈ example10Code (ZMod 2) := hmem ![0, 1, 0, 0] c₁ (by decide)
  have hc₂_mem : c₂ ∈ example10Code (ZMod 2) := hmem ![0, 0, 1, 0] c₂ (by decide)
  have hc₃_mem : c₃ ∈ example10Code (ZMod 2) := hmem ![0, 1, 0, 1] c₃ (by decide)
  have hc₀_wt : foldedWeight c₀ = 2 := by rw [foldedWeight_eq_card_filter]; decide
  have hc₁_wt : foldedWeight c₁ = 2 := by rw [foldedWeight_eq_card_filter]; decide
  have hc₂_wt : foldedWeight c₂ = 2 := by rw [foldedWeight_eq_card_filter]; decide
  have hc₃_wt : foldedWeight c₃ = 2 := by rw [foldedWeight_eq_card_filter]; decide
  have h01 : c₀ ≠ c₁ := by decide
  have h02 : c₀ ≠ c₂ := by decide
  have h03 : c₀ ≠ c₃ := by decide
  have h12 : c₁ ≠ c₂ := by decide
  have h13 : c₁ ≠ c₃ := by decide
  have h23 : c₂ ≠ c₃ := by decide
  classical
  have : Fintype (example10Code (ZMod 2)) := Fintype.ofFinite _
  let S : Finset (example10Code (ZMod 2)) :=
    {⟨c₀, hc₀_mem⟩, ⟨c₁, hc₁_mem⟩, ⟨c₂, hc₂_mem⟩, ⟨c₃, hc₃_mem⟩}
  have hS_sub : S ⊆ Finset.univ.filter fun c : example10Code (ZMod 2) ↦ foldedWeight c.1 = 2 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hS_card : S.card = 4 := by
    simp [S, Subtype.ext_iff, h01, h02, h03, h12, h13, h23]
  rw [foldedWeightDist_eq_card_filter, ← hS_card]
  exact Finset.card_le_card hS_sub

/-- **Example 34**: the dually QMDS weight formula for parameters `[3, 3, 4, 2]` over `F_2`
gives `A_2 = 3`. -/
theorem duallyQMDSWeightFormula_example10 :
    duallyQMDSWeightFormula 2 3 3 4 2 2 = 3 := by
  norm_num [duallyQMDSWeightFormula]

end WeightDistributionDegreesOfFreedom

end Papers.arxiv_2406_13355
