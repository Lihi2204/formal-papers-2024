module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew C. Brady, "New Strongly Regular
   Graphs Found via Local Search for Partial Difference Sets", arXiv:2406.09550 (v2),
   https://arxiv.org/abs/2406.09550 (DOI: https://doi.org/10.37236/13296). Dedicated to the
   public domain (2024) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.StronglyRegular

/-!
# Local Search State Space, Group-Ring Error Function, and Incremental Swap Updates

This module formalizes the local-search state space, single-element swap transitions,
convergence threshold, integral group-ring error function, zero-error partial difference set
characterizations, and `O(k)` incremental swap-update algebra from Sections 1 and 3 of Andrew C.
Brady, *New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*
(`arXiv:2406.09550v2`).

1. **Squared `ℓ₂` norm on `MonoidAlgebra ℤ G`**:
   Defines `l2NormSq` (`∑ g, |c_g|²`), proves its finite-group sum representations over `ℕ` and `ℤ`,
   establishes `l2NormSq_eq_zero_iff` (`l2NormSq x = 0 ↔ x = 0`), and proves the sparse
   difference-support update formula `natCast_l2NormSq_sub_eq_sum_support_sub`.
2. **Search space, swaps, and convergence threshold**:
   Formalizes the naive `|G|.choose k` `k`-subset search-space count
   (`card_powersetCard_univ_eq_choose`), the regular local-search state space `pdsCandidateSubsets`
   of `k`-subsets of `G \ {1}`, the single-element swap move `swapElem`, the `#D * (|G| - 1)`
   candidate swap-pair space `pdsSwapCandidates`, the `#D * (|G| - 1 - #D)` valid swap-pair
   space `pdsValidSwaps`, the strictly improving swap predicate `IsImprovingSwap`, local-minimum
   convergence `IsLocalMinimum`, and the sharp `α = (|G| - 1) * #D` versus `( |G| - 1 ) * #D - 1`
   exhaustion property (`eq_pdsSwapCandidates_of_card`, `exists_notMem_pdsSwapCandidates_of_lt`).
3. **Group-ring residual `Diff(D)` and search error `e(D)`**:
   Defines `pdsGroupRingDiff` and `pdsSearchError`, proves that every regular
   `(n, k, ℓ, μ)`-partial difference set has zero error, and characterizes `pdsSearchError = 0`
   completely (both with the exact `D = {1}` boundary case and under `1 ∉ D` or `2 ≤ k`,
   automatically forcing inverse closure `D⁻¹ = D` and yielding a strongly regular Cayley graph).
4. **Exact `O(k)` incremental swap-update identity in `ℤ[G]`**:
   Establishes the noncommutative swap-difference identities `groupRingSum_swapElem_sub`,
   `groupRingSum_swapElem_sq_sub`, and `pdsGroupRingDiff_swapElem_sub` in any (not necessarily
   abelian) group `G`, together with the explicit affected-coordinate superset
   `support_pdsGroupRingDiff_swapElem_sub_subset` and support bound
   `card_support_pdsGroupRingDiff_swapElem_sub_le` (`≤ 4 * (#D - 1) + 4`).
5. **Concrete witnesses**:
   Verifies zero search error and positive single-swap error on `Multiplicative (ZMod 5)` (Paley
   `5`-cycle) and on the nonabelian symmetric group `Equiv.Perm (Fin 3)` (`S₃`, order `6`).

## Main declarations

- `l2NormSq`, `l2NormSq_eq_sum_univ`, `natCast_l2NormSq_eq_sum_sq`, `l2NormSq_eq_zero_iff`,
  `natCast_l2NormSq_sub_eq_sum_support_sub`.
- `card_powersetCard_univ_eq_choose`, `pdsCandidateSubsets`, `card_pdsCandidateSubsets`, `swapElem`,
  `card_swapElem_of_mem_of_notMem`, `one_notMem_swapElem`, `pdsSwapCandidates`,
  `card_pdsSwapCandidates`, `pdsValidSwaps`, `pdsValidSwaps_eq_filter_pdsSwapCandidates`,
  `card_pdsValidSwaps_of_one_notMem`, `swapElem_mem_pdsCandidateSubsets_of_mem_pdsValidSwaps`,
  `IsImprovingSwap`, `IsLocalMinimum`, `isLocalMinimum_iff_not_exists_isImprovingSwap`,
  `eq_pdsSwapCandidates_of_card`, `exists_notMem_pdsSwapCandidates_of_lt`.
- `pdsGroupRingDiff`, `pdsSearchError`, `pdsSearchError_eq_zero_iff_pdsGroupRingDiff_eq_zero`,
  `isRegularMulPDS_pdsGroupRingDiff_eq_zero`, `isRegularMulPDS_pdsSearchError_eq_zero`,
  `pdsSearchError_eq_zero_iff`, `isRegularMulPDS_iff_pdsSearchError_eq_zero`,
  `isRegularMulPDS_iff_pdsSearchError_eq_zero_of_two_le_card`,
  `isSRGWith_mulCayley_of_pdsSearchError_eq_zero`.
- `single_one_mul_groupRingSum`, `groupRingSum_mul_single_one`, `groupRingSum_swapElem_sub`,
  `groupRingSum_swapElem_sq_sub`, `pdsGroupRingDiff_swapElem_sub`,
  `support_pdsGroupRingDiff_swapElem_sub_subset`, `card_support_pdsGroupRingDiff_swapElem_sub_le`,
  `natCast_pdsSearchError_swapElem_sub_eq_sum_support`.
- `pdsSearchError_paleyFive_eq_zero`, `swapElem_paleyFive_eq_and_pdsSearchError_pos`,
  `pdsSearchError_symThree_transpositions`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Section 1 (naive `n.choose k` search-space cardinality for `k`-subsets of a group of order
    `n`): `card_powersetCard_univ_eq_choose`, `mem_powersetCard_univ_of_isMulPartialDifferenceSet`.
  - Section `\label{M}` (local-search states, single-element swap moves, `(n - 1)k` candidate
    swaps, valid swaps, hill-climb step, and `α = (n - 1)k` vs `(n - 1)k - 1` convergence):
    `pdsCandidateSubsets`, `card_pdsCandidateSubsets`, `swapElem`,
    `card_swapElem_of_mem_of_notMem`, `one_notMem_swapElem`, `pdsSwapCandidates`,
    `card_pdsSwapCandidates`, `pdsValidSwaps`, `pdsValidSwaps_eq_filter_pdsSwapCandidates`,
    `card_pdsValidSwaps_of_one_notMem`, `swapElem_mem_pdsCandidateSubsets_of_mem_pdsValidSwaps`,
    `IsImprovingSwap`, `IsLocalMinimum`, `isLocalMinimum_iff_not_exists_isImprovingSwap`,
    `eq_pdsSwapCandidates_of_card`, `exists_notMem_pdsSwapCandidates_of_lt`.
  - Section `\label{M}` (squared `ℓ₂` norm `l₂`, group-ring residual `Diff(D)`, error function
    `e(D)`, and `e(D) = 0` partial difference set characterization): `l2NormSq`,
    `l2NormSq_eq_sum_univ`, `natCast_l2NormSq_eq_sum_sq`, `l2NormSq_eq_zero_iff`,
    `pdsGroupRingDiff`, `pdsSearchError`, `isRegularMulPDS_pdsSearchError_eq_zero`,
    `pdsSearchError_eq_zero_iff`, `isRegularMulPDS_iff_pdsSearchError_eq_zero`,
    `isRegularMulPDS_iff_pdsSearchError_eq_zero_of_two_le_card`,
    `isSRGWith_mulCayley_of_pdsSearchError_eq_zero`.
  - Section `\label{M}` (`O(k)` incremental update of `Diff(D)` and `e(D)` after a single-element
    swap): `groupRingSum_swapElem_sub`, `groupRingSum_swapElem_sq_sub`,
    `pdsGroupRingDiff_swapElem_sub`, `support_pdsGroupRingDiff_swapElem_sub_subset`,
    `card_support_pdsGroupRingDiff_swapElem_sub_le`, `natCast_l2NormSq_sub_eq_sum_support_sub`,
    `natCast_pdsSearchError_swapElem_sub_eq_sum_support`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09550

open Finset MonoidAlgebra

section L2Norm

/-- Squared `ℓ₂` norm `∑ g, |c_g|²` of an element `x = ∑ g, c_g g` in the integral monoid algebra
`MonoidAlgebra ℤ G`. -/
def l2NormSq {G : Type*} (x : MonoidAlgebra ℤ G) : ℕ :=
  x.coeff.sum fun _ c ↦ c.natAbs ^ 2

lemma l2NormSq_def {G : Type*} (x : MonoidAlgebra ℤ G) :
    l2NormSq x = x.coeff.sum fun _ c ↦ c.natAbs ^ 2 := rfl

@[simp]
lemma l2NormSq_zero {G : Type*} : l2NormSq (0 : MonoidAlgebra ℤ G) = 0 := by
  simp [l2NormSq_def]

@[simp]
lemma l2NormSq_neg {G : Type*} (x : MonoidAlgebra ℤ G) : l2NormSq (-x) = l2NormSq x := by
  rw [l2NormSq_def, l2NormSq_def, coeff_neg, Finsupp.sum_neg_index (by simp)]
  simp only [Int.natAbs_neg]

@[simp, grind =]
lemma l2NormSq_single {G : Type*} (g : G) (c : ℤ) :
    l2NormSq (single g c) = c.natAbs ^ 2 := by
  rw [l2NormSq_def, coeff_single]
  exact Finsupp.sum_single_index (by simp)

/-- Over a finite carrier `G`, `l2NormSq x` equals the full sum
`∑ g : G, (x.coeff g).natAbs ^ 2`. -/
theorem l2NormSq_eq_sum_univ {G : Type*} [Fintype G] (x : MonoidAlgebra ℤ G) :
    l2NormSq x = ∑ g : G, (x.coeff g).natAbs ^ 2 := by
  rw [l2NormSq_def]
  exact Finsupp.sum_fintype x.coeff _ (by simp)

/-- Cast to `ℤ`, `l2NormSq x` over a finite carrier `G` equals the sum of squared coefficients
`∑ g : G, (x.coeff g) ^ 2`. -/
theorem natCast_l2NormSq_eq_sum_sq {G : Type*} [Fintype G] (x : MonoidAlgebra ℤ G) :
    (l2NormSq x : ℤ) = ∑ g : G, (x.coeff g) ^ 2 := by
  rw [l2NormSq_eq_sum_univ, Nat.cast_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]

/-- The squared `ℓ₂` norm of `x : MonoidAlgebra ℤ G` vanishes if and only if `x = 0`. -/
@[simp, grind =]
theorem l2NormSq_eq_zero_iff {G : Type*} {x : MonoidAlgebra ℤ G} :
    l2NormSq x = 0 ↔ x = 0 := by
  rw [l2NormSq_def, Finsupp.sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext g : 2
    by_cases hg : g ∈ x.coeff.support
    · have h0 := h g hg
      have habs : (x.coeff g).natAbs = 0 := sq_eq_zero_iff.mp h0
      simpa using Int.natAbs_eq_zero.mp habs
    · simpa using Finsupp.notMem_support_iff.mp hg
  · rintro rfl
    simp

/-- The squared `ℓ₂` norm of `x : MonoidAlgebra ℤ G` is strictly positive if and only if
`x ≠ 0`. -/
theorem l2NormSq_pos_iff {G : Type*} {x : MonoidAlgebra ℤ G} :
    0 < l2NormSq x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, l2NormSq_eq_zero_iff]

/-- Updating `l2NormSq` from `x` to `y` touches only coordinates in the support of `y - x`:
`(l2NormSq y : ℤ) - (l2NormSq x : ℤ)` equals the sum of `(y.coeff g)² - (x.coeff g)²` over
`(y - x).coeff.support`. -/
theorem natCast_l2NormSq_sub_eq_sum_support_sub {G : Type*} (x y : MonoidAlgebra ℤ G) :
    (l2NormSq y : ℤ) - (l2NormSq x : ℤ) =
      ∑ g ∈ (y - x).coeff.support, ((y.coeff g) ^ 2 - (x.coeff g) ^ 2) := by
  classical
  let S : Finset G := x.coeff.support ∪ y.coeff.support
  have hx : (l2NormSq x : ℤ) = ∑ g ∈ S, (x.coeff g) ^ 2 := by
    rw [l2NormSq_def, Finsupp.sum_of_support_subset x.coeff Finset.subset_union_left _ (by simp),
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hy : (l2NormSq y : ℤ) = ∑ g ∈ S, (y.coeff g) ^ 2 := by
    rw [l2NormSq_def, Finsupp.sum_of_support_subset y.coeff Finset.subset_union_right _ (by simp),
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hsubS : (y - x).coeff.support ⊆ S := by
    rw [coeff_sub]
    exact Finsupp.support_sub.trans (Finset.union_comm _ _).subset
  rw [hy, hx, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset hsubS fun g _ hg ↦ ?_
  have hsub : (y - x).coeff g = 0 := Finsupp.notMem_support_iff.mp hg
  rw [coeff_sub, Finsupp.sub_apply, sub_eq_zero] at hsub
  rw [hsub, sub_self]

end L2Norm

section SearchSpaceAndSwaps

/-- Naive search-space cardinality: a finite group (or type) `G` has `(Fintype.card G).choose k`
subsets of size `k`. -/
theorem card_powersetCard_univ_eq_choose (G : Type*) [Fintype G] (k : ℕ) :
    #(powersetCard k (univ : Finset G)) = (Fintype.card G).choose k := by
  rw [card_powersetCard, card_univ]

/-- Every `(n, k, ℓ, μ)`-partial difference set `D ⊆ G` belongs to the `k`-subset family
`powersetCard k (univ : Finset G)`. -/
theorem mem_powersetCard_univ_of_isMulPartialDifferenceSet {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n k ℓ μ : ℕ} {D : Finset G} (hD : D.IsMulPartialDifferenceSet n k ℓ μ) :
    D ∈ powersetCard k (univ : Finset G) :=
  mem_powersetCard.mpr ⟨subset_univ D, hD.card⟩

/-- The regular local-search state space consisting of all `k`-element subsets of `G \ {1}`. -/
def pdsCandidateSubsets (G : Type*) [One G] [Fintype G] [DecidableEq G] (k : ℕ) :
    Finset (Finset G) :=
  powersetCard k (univ.erase 1)

lemma pdsCandidateSubsets_def (G : Type*) [One G] [Fintype G] [DecidableEq G] (k : ℕ) :
    pdsCandidateSubsets G k = powersetCard k (univ.erase 1) := rfl

@[simp, grind =]
lemma mem_pdsCandidateSubsets_iff {G : Type*} [One G] [Fintype G] [DecidableEq G]
    {k : ℕ} {D : Finset G} :
    D ∈ pdsCandidateSubsets G k ↔ (1 : G) ∉ D ∧ #D = k := by
  rw [pdsCandidateSubsets_def, mem_powersetCard, subset_iff]
  refine and_congr_left fun _ ↦ ?_
  simp only [mem_erase, mem_univ, and_true]
  exact ⟨fun h h1 ↦ h h1 rfl, fun h1 x hx hxeq ↦ h1 (hxeq ▸ hx)⟩

/-- The regular local-search state space `pdsCandidateSubsets G k` has cardinality
`(|G| - 1).choose k`. -/
@[simp]
theorem card_pdsCandidateSubsets (G : Type*) [One G] [Fintype G] [DecidableEq G] (k : ℕ) :
    #(pdsCandidateSubsets G k) = (Fintype.card G - 1).choose k := by
  rw [pdsCandidateSubsets_def, card_powersetCard, card_erase_of_mem (mem_univ (1 : G)), card_univ]

/-- Every regular `(n, k, ℓ, μ)`-partial difference set `D ⊆ G` belongs to
`pdsCandidateSubsets G k`. -/
theorem mem_pdsCandidateSubsets_of_isRegularMulPDS {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n k ℓ μ : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS n k ℓ μ) :
    D ∈ pdsCandidateSubsets G k :=
  mem_pdsCandidateSubsets_iff.mpr ⟨hD.one_notMem, hD.isMulPartialDifferenceSet.card⟩

/-- Single-element local-search swap move replacing `dOut` with `gIn` in `D`. -/
def swapElem {G : Type*} [DecidableEq G] (D : Finset G) (dOut gIn : G) : Finset G :=
  insert gIn (D.erase dOut)

lemma swapElem_def {G : Type*} [DecidableEq G] (D : Finset G) (dOut gIn : G) :
    swapElem D dOut gIn = insert gIn (D.erase dOut) := rfl

@[simp, grind =]
lemma mem_swapElem_iff {G : Type*} [DecidableEq G] {D : Finset G} {dOut gIn x : G} :
    x ∈ swapElem D dOut gIn ↔ x = gIn ∨ (x ≠ dOut ∧ x ∈ D) := by
  rw [swapElem_def, mem_insert, mem_erase]

@[simp]
lemma swapElem_self_of_mem {G : Type*} [DecidableEq G] {D : Finset G} {d : G} (hd : d ∈ D) :
    swapElem D d d = D :=
  insert_erase hd

/-- Replacing `dOut ∈ D` by a fresh element `gIn ∉ D` preserves subset cardinality `#D`. -/
theorem card_swapElem_of_mem_of_notMem {G : Type*} [DecidableEq G] {D : Finset G}
    {dOut gIn : G} (hd : dOut ∈ D) (hg : gIn ∉ D) :
    #(swapElem D dOut gIn) = #D := by
  have hnot : gIn ∉ D.erase dOut := fun h ↦ hg (erase_subset dOut D h)
  rw [swapElem_def, card_insert_of_notMem hnot, card_erase_of_mem hd]
  have hpos : 1 ≤ #D := Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr ⟨dOut, hd⟩)
  omega

/-- Replacing `dOut` by `gIn ≠ 1` preserves exclusion of the identity `1 ∉ D`. -/
theorem one_notMem_swapElem {G : Type*} [One G] [DecidableEq G] {D : Finset G}
    {dOut gIn : G} (h1 : (1 : G) ∉ D) (hg1 : gIn ≠ 1) :
    (1 : G) ∉ swapElem D dOut gIn := by
  rw [mem_swapElem_iff]
  rintro (heq | ⟨_, hmem⟩)
  · exact hg1 heq.symm
  · exact h1 hmem

/-- Space `D ×ˢ (G \ {1})` of all candidate swap pairs `(dOut, gIn)` choosing `dOut ∈ D` and
`gIn ∈ G \ {1}`. -/
def pdsSwapCandidates {G : Type*} [One G] [Fintype G] [DecidableEq G] (D : Finset G) :
    Finset (G × G) :=
  D ×ˢ (univ.erase 1)

lemma pdsSwapCandidates_def {G : Type*} [One G] [Fintype G] [DecidableEq G] (D : Finset G) :
    pdsSwapCandidates D = D ×ˢ (univ.erase 1) := rfl

@[simp, grind =]
lemma mem_pdsSwapCandidates_iff {G : Type*} [One G] [Fintype G] [DecidableEq G]
    {D : Finset G} {p : G × G} :
    p ∈ pdsSwapCandidates D ↔ p.1 ∈ D ∧ p.2 ≠ 1 := by
  simp [pdsSwapCandidates_def]

/-- Total number of candidate swap pairs in `D ×ˢ (G \ {1})` equals `#D * (|G| - 1)`
(matching `(n - 1)k` when `|G| = n` and `#D = k`). -/
@[simp]
theorem card_pdsSwapCandidates {G : Type*} [One G] [Fintype G] [DecidableEq G] (D : Finset G) :
    #(pdsSwapCandidates D) = #D * (Fintype.card G - 1) := by
  rw [pdsSwapCandidates_def, card_product, card_erase_of_mem (mem_univ (1 : G)), card_univ]

/-- Any subset `S ⊆ pdsSwapCandidates D` of `α = #D * (|G| - 1)` distinct candidate swaps
covers all candidate swaps (confirming why `α = (n - 1)k` exhausts all neighbors of `D`). -/
theorem eq_pdsSwapCandidates_of_card {G : Type*} [One G] [Fintype G] [DecidableEq G]
    {D : Finset G} {S : Finset (G × G)} (hsub : S ⊆ pdsSwapCandidates D)
    (hcard : #S = #D * (Fintype.card G - 1)) : S = pdsSwapCandidates D :=
  eq_of_subset_of_card_le hsub (by rw [card_pdsSwapCandidates, hcard])

/-- Any subset `S ⊆ pdsSwapCandidates D` of size strictly smaller than `#D * (|G| - 1)`
(such as the paper's `(n - 1)k - 1` budget) leaves at least one candidate swap unchecked. -/
theorem exists_notMem_pdsSwapCandidates_of_lt {G : Type*} [One G] [Fintype G] [DecidableEq G]
    {D : Finset G} {S : Finset (G × G)} (hsub : S ⊆ pdsSwapCandidates D)
    (hcard : #S < #D * (Fintype.card G - 1)) :
    ∃ p ∈ pdsSwapCandidates D, p ∉ S := by
  have hpos : 0 < #(pdsSwapCandidates D \ S) := by
    rw [card_sdiff_of_subset hsub, card_pdsSwapCandidates]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩

/-- Space `D ×ˢ ((G \ {1}) \ D)` of valid swap pairs `(dOut, gIn)` with `dOut ∈ D`, `gIn ≠ 1`,
and `gIn ∉ D`. -/
def pdsValidSwaps {G : Type*} [One G] [Fintype G] [DecidableEq G] (D : Finset G) :
    Finset (G × G) :=
  D ×ˢ ((univ.erase 1) \ D)

lemma pdsValidSwaps_def {G : Type*} [One G] [Fintype G] [DecidableEq G] (D : Finset G) :
    pdsValidSwaps D = D ×ˢ ((univ.erase 1) \ D) := rfl

@[simp, grind =]
lemma mem_pdsValidSwaps_iff {G : Type*} [One G] [Fintype G] [DecidableEq G]
    {D : Finset G} {p : G × G} :
    p ∈ pdsValidSwaps D ↔ p.1 ∈ D ∧ p.2 ≠ 1 ∧ p.2 ∉ D := by
  rw [pdsValidSwaps_def, mem_product, mem_sdiff, mem_erase]
  simp only [mem_univ, and_true]

/-- Valid swap pairs are precisely the candidate swap pairs whose inserted element is not already
in `D`. -/
theorem pdsValidSwaps_eq_filter_pdsSwapCandidates {G : Type*} [One G] [Fintype G]
    [DecidableEq G] (D : Finset G) :
    pdsValidSwaps D = (pdsSwapCandidates D).filter fun p ↦ p.2 ∉ D := by
  ext p
  simp [and_assoc]

/-- Every valid swap pair is a candidate swap pair. -/
theorem pdsValidSwaps_subset_pdsSwapCandidates {G : Type*} [One G] [Fintype G]
    [DecidableEq G] (D : Finset G) :
    pdsValidSwaps D ⊆ pdsSwapCandidates D := by
  rw [pdsValidSwaps_eq_filter_pdsSwapCandidates]
  exact filter_subset _ _

/-- When `1 ∉ D`, the number of valid swap pairs from `D` equals `#D * (|G| - 1 - #D)`. -/
theorem card_pdsValidSwaps_of_one_notMem {G : Type*} [One G] [Fintype G] [DecidableEq G]
    {D : Finset G} (h1 : (1 : G) ∉ D) :
    #(pdsValidSwaps D) = #D * (Fintype.card G - 1 - #D) := by
  have hsub : D ⊆ (univ : Finset G).erase 1 :=
    fun x hx ↦ mem_erase.mpr ⟨fun hx1 ↦ h1 (hx1 ▸ hx), mem_univ x⟩
  rw [pdsValidSwaps_def, card_product, card_sdiff_of_subset hsub,
    card_erase_of_mem (mem_univ (1 : G)), card_univ]

/-- Every valid swap move `p ∈ pdsValidSwaps D` preserves membership in the local-search state
space `pdsCandidateSubsets G k`. -/
theorem swapElem_mem_pdsCandidateSubsets_of_mem_pdsValidSwaps {G : Type*} [One G] [Fintype G]
    [DecidableEq G] {k : ℕ} {D : Finset G} {p : G × G}
    (hD : D ∈ pdsCandidateSubsets G k) (hp : p ∈ pdsValidSwaps D) :
    swapElem D p.1 p.2 ∈ pdsCandidateSubsets G k := by
  rw [mem_pdsCandidateSubsets_iff] at hD ⊢
  rw [mem_pdsValidSwaps_iff] at hp
  exact ⟨one_notMem_swapElem hD.1 hp.2.1,
    (card_swapElem_of_mem_of_notMem hp.1 hp.2.2).trans hD.2⟩

end SearchSpaceAndSwaps

section GroupRingDiffAndError

/-- Integral group-ring residual
`Diff(D) = D² - k · 1 - ℓ · D - μ · (G \ ({1} ∪ D))` in `MonoidAlgebra ℤ G` measuring the
deviation of `D ⊆ G` from the `(n, k, ℓ, μ)`-partial difference set equation. -/
noncomputable def pdsGroupRingDiff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k ℓ μ : ℤ) (D : Finset G) : MonoidAlgebra ℤ G :=
  (D.groupRingSum ℤ) ^ 2 - k • (1 : MonoidAlgebra ℤ G) - ℓ • D.groupRingSum ℤ -
    μ • ((univ \ ({1} ∪ D)).groupRingSum ℤ)

lemma pdsGroupRingDiff_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k ℓ μ : ℤ) (D : Finset G) :
    pdsGroupRingDiff k ℓ μ D =
      (D.groupRingSum ℤ) ^ 2 - k • (1 : MonoidAlgebra ℤ G) - ℓ • D.groupRingSum ℤ -
        μ • ((univ \ ({1} ∪ D)).groupRingSum ℤ) := rfl

/-- When `D` is inverse-closed and `1 ∉ D`, the `g`-coefficient of `pdsGroupRingDiff k ℓ μ D`
equals `(D.mulDiffCount D g : ℤ)` minus the target multiplicity (`k` at `1`, `ℓ` on `D`, and `μ`
outside `{1} ∪ D`). -/
theorem coeff_pdsGroupRingDiff_of_isInvClosed {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {D : Finset G} (k ℓ μ : ℤ) (g : G) (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed) :
    (pdsGroupRingDiff k ℓ μ D).coeff g =
      (D.mulDiffCount D g : ℤ) -
        if g = 1 then k else if g ∈ D then ℓ else μ := by
  rw [pdsGroupRingDiff_def]
  simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul, Finsupp.sub_apply,
    Finsupp.smul_apply, coeff_groupRingSum_sq_of_isInvClosed hinv g, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_groupRingSum, mem_sdiff, mem_univ,
    mem_union, mem_singleton, true_and, not_or, smul_eq_mul]
  rcases eq_or_ne g 1 with rfl | hg1
  · simp [h1]
  · have hg1' : 1 ≠ g := hg1.symm
    by_cases hgD : g ∈ D <;> simp [hg1, hg1', hgD]

/-- The residual `pdsGroupRingDiff k ℓ μ D` vanishes if and only if `(D.groupRingSum ℤ) ^ 2`
satisfies the `(k, ℓ, μ)` group-ring equation. -/
theorem pdsGroupRingDiff_eq_zero_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k ℓ μ : ℤ} {D : Finset G} :
    pdsGroupRingDiff k ℓ μ D = 0 ↔
      (D.groupRingSum ℤ) ^ 2 =
        k • (1 : MonoidAlgebra ℤ G) + ℓ • D.groupRingSum ℤ +
          μ • ((univ \ ({1} ∪ D)).groupRingSum ℤ) := by
  rw [pdsGroupRingDiff_def, sub_sub, sub_sub, ← add_assoc, sub_eq_zero]

/-- Local-search error function `e(D) = l₂(Diff(D))` given by the squared `ℓ₂` norm of
`pdsGroupRingDiff k ℓ μ D` in `MonoidAlgebra ℤ G`. -/
noncomputable def pdsSearchError {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k ℓ μ : ℤ) (D : Finset G) : ℕ :=
  l2NormSq (pdsGroupRingDiff k ℓ μ D)

lemma pdsSearchError_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k ℓ μ : ℤ) (D : Finset G) :
    pdsSearchError k ℓ μ D = l2NormSq (pdsGroupRingDiff k ℓ μ D) := rfl

/-- Cast to `ℤ`, the local-search error `pdsSearchError k ℓ μ D` equals the sum of squared
residual coefficients `∑ g : G, ((pdsGroupRingDiff k ℓ μ D).coeff g) ^ 2`. -/
theorem natCast_pdsSearchError_eq_sum_sq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k ℓ μ : ℤ) (D : Finset G) :
    (pdsSearchError k ℓ μ D : ℤ) = ∑ g : G, ((pdsGroupRingDiff k ℓ μ D).coeff g) ^ 2 :=
  natCast_l2NormSq_eq_sum_sq _

/-- The search error `pdsSearchError k ℓ μ D` vanishes if and only if the group-ring residual
`pdsGroupRingDiff k ℓ μ D` vanishes. -/
@[simp, grind =]
theorem pdsSearchError_eq_zero_iff_pdsGroupRingDiff_eq_zero {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {k ℓ μ : ℤ} {D : Finset G} :
    pdsSearchError k ℓ μ D = 0 ↔ pdsGroupRingDiff k ℓ μ D = 0 := by
  rw [pdsSearchError_def, l2NormSq_eq_zero_iff]

/-- Every regular `(n, k, ℓ, μ)`-partial difference set `D ⊆ G` has zero group-ring residual
`pdsGroupRingDiff k ℓ μ D = 0`. -/
theorem isRegularMulPDS_pdsGroupRingDiff_eq_zero {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n k ℓ μ : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS n k ℓ μ) :
    pdsGroupRingDiff (k : ℤ) (ℓ : ℤ) (μ : ℤ) D = 0 :=
  pdsGroupRingDiff_eq_zero_iff.mpr hD.groupRingSum_sq_eq

/-- Every regular `(n, k, ℓ, μ)`-partial difference set `D ⊆ G` has zero search error
`pdsSearchError k ℓ μ D = 0`. -/
theorem isRegularMulPDS_pdsSearchError_eq_zero {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n k ℓ μ : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS n k ℓ μ) :
    pdsSearchError (k : ℤ) (ℓ : ℤ) (μ : ℤ) D = 0 :=
  pdsSearchError_eq_zero_iff_pdsGroupRingDiff_eq_zero.mpr
    (isRegularMulPDS_pdsGroupRingDiff_eq_zero hD)

/-- Complete zero-error characterization for an arbitrary subset `D ⊆ G` (without assuming
`1 ∉ D`): `pdsSearchError (#D) ℓ μ D = 0` holds if and only if `D` is a regular
`(|G|, #D, ℓ, μ)`-partial difference set or `D = {1}` with `ℓ = 0` and `(|G| = 1 ∨ μ = 0)`. -/
theorem pdsSearchError_eq_zero_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (ℓ μ : ℕ) :
    pdsSearchError (#D : ℤ) (ℓ : ℤ) (μ : ℤ) D = 0 ↔
      D.IsRegularMulPDS (Fintype.card G) (#D) ℓ μ ∨
        (D = {1} ∧ ℓ = 0 ∧ (Fintype.card G = 1 ∨ μ = 0)) := by
  rw [pdsSearchError_eq_zero_iff_pdsGroupRingDiff_eq_zero, pdsGroupRingDiff_eq_zero_iff,
    groupRingSum_sq_eq_iff]

/-- When `1 ∉ D`, `D` is a regular `(n, k, ℓ, μ)`-partial difference set if and only if
`Fintype.card G = n`, `#D = k`, and `pdsSearchError k ℓ μ D = 0` (which automatically forces
`D` to be inverse-closed). -/
theorem isRegularMulPDS_iff_pdsSearchError_eq_zero {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n k ℓ μ : ℕ} {D : Finset G} (h1 : (1 : G) ∉ D) :
    D.IsRegularMulPDS n k ℓ μ ↔
      Fintype.card G = n ∧ #D = k ∧ pdsSearchError (k : ℤ) (ℓ : ℤ) (μ : ℤ) D = 0 := by
  rw [isRegularMulPDS_iff_groupRingSum_sq_eq h1,
    pdsSearchError_eq_zero_iff_pdsGroupRingDiff_eq_zero, pdsGroupRingDiff_eq_zero_iff]

/-- When `2 ≤ k`, `D` is a regular `(n, k, ℓ, μ)`-partial difference set if and only if
`Fintype.card G = n`, `#D = k`, and `pdsSearchError k ℓ μ D = 0` (requiring neither `1 ∉ D`
nor `D.IsInvClosed` as prior assumptions). -/
theorem isRegularMulPDS_iff_pdsSearchError_eq_zero_of_two_le_card {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] {n k ℓ μ : ℕ} {D : Finset G} (hk : 2 ≤ k) :
    D.IsRegularMulPDS n k ℓ μ ↔
      Fintype.card G = n ∧ #D = k ∧ pdsSearchError (k : ℤ) (ℓ : ℤ) (μ : ℤ) D = 0 := by
  rw [isRegularMulPDS_iff_groupRingSum_sq_eq_of_two_le_card hk,
    pdsSearchError_eq_zero_iff_pdsGroupRingDiff_eq_zero, pdsGroupRingDiff_eq_zero_iff]

/-- Any local-search state `D ∈ pdsCandidateSubsets G k` in a group `G` of order `n` achieving
zero search error `pdsSearchError k ℓ μ D = 0` yields a strongly regular Cayley graph
`SimpleGraph.mulCayley (D : Set G)` with parameters `(n, k, ℓ, μ)`. -/
theorem isSRGWith_mulCayley_of_pdsSearchError_eq_zero {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n k ℓ μ : ℕ} {D : Finset G} (hn : Fintype.card G = n)
    (hD : D ∈ pdsCandidateSubsets G k)
    (herr : pdsSearchError (k : ℤ) (ℓ : ℤ) (μ : ℤ) D = 0) :
    (SimpleGraph.mulCayley (D : Set G)).IsSRGWith n k ℓ μ := by
  rw [mem_pdsCandidateSubsets_iff] at hD
  exact ((isRegularMulPDS_iff_pdsSearchError_eq_zero hD.1).mpr ⟨hn, hD.2, herr⟩).isSRGWith_mulCayley

/-- A valid single-element swap `p ∈ pdsValidSwaps D` strictly decreases the local-search error
`pdsSearchError k ℓ μ` (hill-climb step). -/
def IsImprovingSwap {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k ℓ μ : ℤ) (D : Finset G) (p : G × G) : Prop :=
  p ∈ pdsValidSwaps D ∧ pdsSearchError k ℓ μ (swapElem D p.1 p.2) < pdsSearchError k ℓ μ D

lemma isImprovingSwap_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k ℓ μ : ℤ) (D : Finset G) (p : G × G) :
    IsImprovingSwap k ℓ μ D p =
      (p ∈ pdsValidSwaps D ∧ pdsSearchError k ℓ μ (swapElem D p.1 p.2) < pdsSearchError k ℓ μ D) :=
  rfl

/-- Convergence state of local search: no valid swap neighbor of `D` strictly lowers
`pdsSearchError k ℓ μ`. -/
def IsLocalMinimum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k ℓ μ : ℤ) (D : Finset G) : Prop :=
  ∀ p ∈ pdsValidSwaps D, pdsSearchError k ℓ μ D ≤ pdsSearchError k ℓ μ (swapElem D p.1 p.2)

lemma isLocalMinimum_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (k ℓ μ : ℤ) (D : Finset G) :
    IsLocalMinimum k ℓ μ D =
      (∀ p ∈ pdsValidSwaps D,
        pdsSearchError k ℓ μ D ≤ pdsSearchError k ℓ μ (swapElem D p.1 p.2)) := rfl

/-- `D` is a local minimum under `pdsSearchError k ℓ μ` if and only if no valid swap is strictly
improving. -/
theorem isLocalMinimum_iff_not_exists_isImprovingSwap {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (k ℓ μ : ℤ) (D : Finset G) :
    IsLocalMinimum k ℓ μ D ↔ ¬ ∃ p, IsImprovingSwap k ℓ μ D p := by
  simp [IsLocalMinimum, IsImprovingSwap, not_lt]

/-- Every global minimum (`pdsSearchError = 0`), in particular every regular PDS, is trivially a
local minimum. -/
theorem isLocalMinimum_of_pdsSearchError_eq_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k ℓ μ : ℤ} {D : Finset G} (h0 : pdsSearchError k ℓ μ D = 0) :
    IsLocalMinimum k ℓ μ D := fun _ _ ↦ by
  rw [h0]
  exact Nat.zero_le _

end GroupRingDiffAndError

section IncrementalSwapUpdate

/-- The coefficient support of `S.groupRingSum ℤ` in `MonoidAlgebra ℤ G` is `S`. -/
@[simp]
theorem support_coeff_groupRingSum {G : Type*} (S : Finset G) :
    (S.groupRingSum ℤ).coeff.support = S := by
  classical
  ext x
  simp

/-- Left multiplication of `S.groupRingSum ℤ` by a basis element `MonoidAlgebra.single g 1` in a
group `G` equals the indicator sum of the left translate `S.image (g * ·)`. -/
theorem single_one_mul_groupRingSum {G : Type*} [Group G] [DecidableEq G]
    (g : G) (S : Finset G) :
    MonoidAlgebra.single g (1 : ℤ) * S.groupRingSum ℤ = (S.image (g * ·)).groupRingSum ℤ := by
  rw [groupRingSum_def, groupRingSum_def, sum_image fun _ _ _ _ h ↦ mul_left_cancel h, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [MonoidAlgebra.single_mul_single, one_mul]

/-- Right multiplication of `S.groupRingSum ℤ` by a basis element `MonoidAlgebra.single g 1` in a
group `G` equals the indicator sum of the right translate `S.image (· * g)`. -/
theorem groupRingSum_mul_single_one {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (g : G) :
    S.groupRingSum ℤ * MonoidAlgebra.single g (1 : ℤ) = (S.image (· * g)).groupRingSum ℤ := by
  rw [groupRingSum_def, groupRingSum_def, sum_image fun _ _ _ _ h ↦ mul_right_cancel h, sum_mul]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [MonoidAlgebra.single_mul_single, mul_one]

/-- First-order group-ring increment under a valid swap replacing `u ∈ D` by `v ∉ D`. -/
theorem groupRingSum_swapElem_sub {G : Type*} [DecidableEq G] {D : Finset G} {u v : G}
    (hu : u ∈ D) (hv : v ∉ D) :
    (swapElem D u v).groupRingSum ℤ - D.groupRingSum ℤ =
      MonoidAlgebra.single v 1 - MonoidAlgebra.single u 1 := by
  have hv0 : v ∉ D.erase u := fun h ↦ hv (erase_subset u D h)
  have hD : D.groupRingSum ℤ = MonoidAlgebra.single u 1 + (D.erase u).groupRingSum ℤ := by
    rw [← insert_erase hu, groupRingSum_insert_of_notMem ℤ (notMem_erase u D), insert_erase hu]
  rw [swapElem_def, groupRingSum_insert_of_notMem ℤ hv0, hD]
  abel

/-- Noncommutative quadratic group-ring increment `((swapElem D u v).groupRingSum ℤ)² -
(D.groupRingSum ℤ)²` in an arbitrary (not necessarily abelian) group `G` for `u ∈ D` and
`v ∉ D`. -/
theorem groupRingSum_swapElem_sq_sub {G : Type*} [Group G] [DecidableEq G] {D : Finset G}
    {u v : G} (hu : u ∈ D) (hv : v ∉ D) :
    ((swapElem D u v).groupRingSum ℤ) ^ 2 - (D.groupRingSum ℤ) ^ 2 =
      (MonoidAlgebra.single v 1 - MonoidAlgebra.single u 1) * (D.erase u).groupRingSum ℤ +
        (D.erase u).groupRingSum ℤ * (MonoidAlgebra.single v 1 - MonoidAlgebra.single u 1) +
        (MonoidAlgebra.single (v ^ 2) 1 - MonoidAlgebra.single (u ^ 2) 1) := by
  have hv0 : v ∉ D.erase u := fun h ↦ hv (erase_subset u D h)
  have hD : D.groupRingSum ℤ = MonoidAlgebra.single u 1 + (D.erase u).groupRingSum ℤ := by
    rw [← insert_erase hu, groupRingSum_insert_of_notMem ℤ (notMem_erase u D), insert_erase hu]
  have hS : (swapElem D u v).groupRingSum ℤ =
      MonoidAlgebra.single v 1 + (D.erase u).groupRingSum ℤ := by
    rw [swapElem_def, groupRingSum_insert_of_notMem ℤ hv0]
  rw [hS, hD]
  simp only [sq, add_mul, mul_add, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, mul_one]
  abel

/-- Exact incremental update identity for `pdsGroupRingDiff` in `MonoidAlgebra ℤ G` when
replacing `u ∈ D` by `v ∉ D` (`v ≠ 1`, `1 ∉ D`) in an arbitrary finite group `G`. -/
theorem pdsGroupRingDiff_swapElem_sub {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {D : Finset G} {u v : G} (k ℓ μ : ℤ) (hu : u ∈ D) (hv : v ∉ D)
    (h1 : (1 : G) ∉ D) (hv1 : v ≠ 1) :
    pdsGroupRingDiff k ℓ μ (swapElem D u v) - pdsGroupRingDiff k ℓ μ D =
      (MonoidAlgebra.single v 1 - MonoidAlgebra.single u 1) * (D.erase u).groupRingSum ℤ +
        (D.erase u).groupRingSum ℤ * (MonoidAlgebra.single v 1 - MonoidAlgebra.single u 1) +
        (MonoidAlgebra.single (v ^ 2) 1 - MonoidAlgebra.single (u ^ 2) 1) -
        (ℓ - μ) • (MonoidAlgebra.single v 1 - MonoidAlgebra.single u 1) := by
  have h1' : (1 : G) ∉ swapElem D u v := one_notMem_swapElem h1 hv1
  have hcomp : ∀ S : Finset G, (1 : G) ∉ S →
      (univ \ ({1} ∪ S)).groupRingSum ℤ =
        (univ : Finset G).groupRingSum ℤ - MonoidAlgebra.single 1 1 - S.groupRingSum ℤ := by
    intro S hS1
    rw [groupRingSum_sdiff ℤ (subset_univ _),
      groupRingSum_union_of_disjoint ℤ (disjoint_singleton_left.mpr hS1),
      groupRingSum_singleton, sub_add_eq_sub_sub]
  have hdiff : (univ \ ({1} ∪ swapElem D u v)).groupRingSum ℤ -
      (univ \ ({1} ∪ D)).groupRingSum ℤ =
      -(MonoidAlgebra.single v 1 - MonoidAlgebra.single u 1) := by
    rw [hcomp _ h1', hcomp _ h1, ← groupRingSum_swapElem_sub hu hv]
    abel
  have hsub1 := groupRingSum_swapElem_sub hu hv
  have hsub2 := groupRingSum_swapElem_sq_sub hu hv
  have hlin : pdsGroupRingDiff k ℓ μ (swapElem D u v) - pdsGroupRingDiff k ℓ μ D =
      (((swapElem D u v).groupRingSum ℤ) ^ 2 - (D.groupRingSum ℤ) ^ 2) -
        ℓ • ((swapElem D u v).groupRingSum ℤ - D.groupRingSum ℤ) -
        μ • ((univ \ ({1} ∪ swapElem D u v)).groupRingSum ℤ -
          (univ \ ({1} ∪ D)).groupRingSum ℤ) := by
    simp only [pdsGroupRingDiff_def, smul_sub]
    abel
  rw [hlin, hsub2, hsub1, hdiff, smul_neg, sub_neg_eq_add, sub_smul]
  abel

/-- Every group element whose `pdsGroupRingDiff` coefficient changes when swapping `u ∈ D` for
`v ∉ D` (`v ≠ 1`, `1 ∉ D`) lies in the union of the four `(D.erase u)`-translates by `u, v` and
`{v², u², v, u}`. -/
theorem support_pdsGroupRingDiff_swapElem_sub_subset {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {D : Finset G} {u v : G} (k ℓ μ : ℤ) (hu : u ∈ D) (hv : v ∉ D)
    (h1 : (1 : G) ∉ D) (hv1 : v ≠ 1) :
    (pdsGroupRingDiff k ℓ μ (swapElem D u v) - pdsGroupRingDiff k ℓ μ D).coeff.support ⊆
      (D.erase u).image (v * ·) ∪ (D.erase u).image (u * ·) ∪
        (D.erase u).image (· * v) ∪ (D.erase u).image (· * u) ∪ {v ^ 2, u ^ 2, v, u} := by
  intro g hg
  rw [Finsupp.mem_support_iff] at hg
  by_contra hnot
  apply hg
  rw [pdsGroupRingDiff_swapElem_sub k ℓ μ hu hv h1 hv1]
  simp only [sub_mul, mul_sub, single_one_mul_groupRingSum, groupRingSum_mul_single_one]
  simp only [mem_union, mem_insert, mem_singleton, not_or] at hnot
  rcases hnot with ⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5, hn6, hn7, hn8⟩
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul,
    Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, coeff_groupRingSum,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, hn1, hn2, hn3, hn4,
    Ne.symm hn5, Ne.symm hn6, Ne.symm hn7, Ne.symm hn8, ite_false, smul_zero, add_zero, sub_self]

/-- Single-swap sparsity bound: replacing `u ∈ D` by `v ∉ D` (`v ≠ 1`, `1 ∉ D`) modifies at most
`4 * (#D - 1) + 4` coordinates of `pdsGroupRingDiff k ℓ μ` in `MonoidAlgebra ℤ G`, establishing the
`O(k)` incremental update bound for `#D = k`. -/
theorem card_support_pdsGroupRingDiff_swapElem_sub_le {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {D : Finset G} {u v : G} (k ℓ μ : ℤ) (hu : u ∈ D) (hv : v ∉ D)
    (h1 : (1 : G) ∉ D) (hv1 : v ≠ 1) :
    ((pdsGroupRingDiff k ℓ μ (swapElem D u v) -
      pdsGroupRingDiff k ℓ μ D).coeff.support).card ≤ 4 * (#D - 1) + 4 := by
  have hsub := card_le_card (support_pdsGroupRingDiff_swapElem_sub_subset k ℓ μ hu hv h1 hv1)
  have hc1 : #((D.erase u).image (v * ·)) ≤ #D - 1 :=
    card_image_le.trans (card_erase_of_mem hu).le
  have hc2 : #((D.erase u).image (u * ·)) ≤ #D - 1 :=
    card_image_le.trans (card_erase_of_mem hu).le
  have hc3 : #((D.erase u).image (· * v)) ≤ #D - 1 :=
    card_image_le.trans (card_erase_of_mem hu).le
  have hc4 : #((D.erase u).image (· * u)) ≤ #D - 1 :=
    card_image_le.trans (card_erase_of_mem hu).le
  have hc5 : #({v ^ 2, u ^ 2, v, u} : Finset G) ≤ 4 := by
    calc #({v ^ 2, u ^ 2, v, u} : Finset G)
      _ ≤ #({u ^ 2, v, u} : Finset G) + 1 := card_insert_le _ _
      _ ≤ #({v, u} : Finset G) + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ ≤ #({u} : Finset G) + 1 + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hu1 := card_union_le ((D.erase u).image (v * ·) ∪ (D.erase u).image (u * ·) ∪
    (D.erase u).image (· * v) ∪ (D.erase u).image (· * u)) {v ^ 2, u ^ 2, v, u}
  have hu2 := card_union_le ((D.erase u).image (v * ·) ∪ (D.erase u).image (u * ·) ∪
    (D.erase u).image (· * v)) ((D.erase u).image (· * u))
  have hu3 := card_union_le ((D.erase u).image (v * ·) ∪ (D.erase u).image (u * ·))
    ((D.erase u).image (· * v))
  have hu4 := card_union_le ((D.erase u).image (v * ·)) ((D.erase u).image (u * ·))
  omega

/-- Updating `pdsSearchError` across a swap move sums squared-coefficient differences solely over
the sparse support of `pdsGroupRingDiff k ℓ μ (swapElem D u v) - pdsGroupRingDiff k ℓ μ D` (at most
`4 * (#D - 1) + 4` group elements for a valid swap). -/
theorem natCast_pdsSearchError_swapElem_sub_eq_sum_support {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (k ℓ μ : ℤ) (D : Finset G) (u v : G) :
    (pdsSearchError k ℓ μ (swapElem D u v) : ℤ) - (pdsSearchError k ℓ μ D : ℤ) =
      ∑ g ∈ (pdsGroupRingDiff k ℓ μ (swapElem D u v) -
          pdsGroupRingDiff k ℓ μ D).coeff.support,
        (((pdsGroupRingDiff k ℓ μ (swapElem D u v)).coeff g) ^ 2 -
          ((pdsGroupRingDiff k ℓ μ D).coeff g) ^ 2) :=
  natCast_l2NormSq_sub_eq_sum_support_sub _ _

end IncrementalSwapUpdate

section Witnesses

/-- Concrete zero-error witness on `Multiplicative (ZMod 5)`: the Paley subset
`{ofAdd 1, ofAdd 4}` has search error `pdsSearchError 2 0 1 = 0`. -/
theorem pdsSearchError_paleyFive_eq_zero :
    pdsSearchError 2 0 1
      ({Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd (4 : ZMod 5)} :
        Finset (Multiplicative (ZMod 5))) = 0 := by
  have hmap : ({1, 4} : Finset (ZMod 5)).map Multiplicative.ofAdd.toEmbedding =
      {Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd (4 : ZMod 5)} := by
    ext x
    simp
  have hD := isRegularMulPDS_paleyFive
  rw [hmap] at hD
  exact isRegularMulPDS_pdsSearchError_eq_zero hD

/-- Concrete swap witness on `Multiplicative (ZMod 5)`: swapping `ofAdd 4` to `ofAdd 2` in
`{ofAdd 1, ofAdd 4}` yields `{ofAdd 1, ofAdd 2}`, which has strictly positive search error
`pdsSearchError 2 0 1 > 0` (and conversely swapping `ofAdd 2` back to `ofAdd 4` is an improving
swap). -/
theorem swapElem_paleyFive_eq_and_pdsSearchError_pos :
    swapElem ({Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd (4 : ZMod 5)} :
        Finset (Multiplicative (ZMod 5)))
        (Multiplicative.ofAdd (4 : ZMod 5)) (Multiplicative.ofAdd (2 : ZMod 5)) =
      {Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd (2 : ZMod 5)} ∧
    0 < pdsSearchError 2 0 1
      ({Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd (2 : ZMod 5)} :
        Finset (Multiplicative (ZMod 5))) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_swapElem_iff, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | ⟨hne, rfl | rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact False.elim (hne rfl)
    · rintro (rfl | rfl)
      · exact Or.inr ⟨by decide, Or.inl rfl⟩
      · exact Or.inl rfl
  · rw [Nat.pos_iff_ne_zero]
    intro herr
    have h1 : (1 : Multiplicative (ZMod 5)) ∉
        ({Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd (2 : ZMod 5)} :
          Finset (Multiplicative (ZMod 5))) := by
      decide
    have hcardG : Fintype.card (Multiplicative (ZMod 5)) = 5 := by
      rw [Fintype.card_congr Multiplicative.ofAdd.symm, ZMod.card 5]
    have hcardD : #({Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd (2 : ZMod 5)} :
        Finset (Multiplicative (ZMod 5))) = 2 := by
      decide
    have hpds : ({Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd (2 : ZMod 5)} :
        Finset (Multiplicative (ZMod 5))).IsRegularMulPDS 5 2 0 1 :=
      (isRegularMulPDS_iff_pdsSearchError_eq_zero h1).mpr ⟨hcardG, hcardD, herr⟩
    have hmap : ({1, 2} : Finset (ZMod 5)).map Multiplicative.ofAdd.toEmbedding =
        {Multiplicative.ofAdd (1 : ZMod 5), Multiplicative.ofAdd (2 : ZMod 5)} := by
      ext x
      simp
    rw [← hmap, isRegularMulPDS_map_ofAdd_iff, isRegularPDS_iff] at hpds
    exact not_isPartialDifferenceSet_one_two_zmod_five hpds.1

/-- Nonabelian zero-error and positive-swap witness in `Equiv.Perm (Fin 3)` (`S₃`, order `6`):
the three transpositions form a regular `(6, 3, 0, 3)`-partial difference set with search error
`0`, whereas swapping `(1 2)` for the `3`-cycle `(0 1) * (1 2)` yields positive search error. -/
theorem pdsSearchError_symThree_transpositions :
    ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2} :
        Finset (Equiv.Perm (Fin 3))).IsRegularMulPDS 6 3 0 3 ∧
      pdsSearchError 3 0 3
        ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2} :
          Finset (Equiv.Perm (Fin 3))) = 0 ∧
      0 < pdsSearchError 3 0 3
        (swapElem ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2} :
          Finset (Equiv.Perm (Fin 3))) (Equiv.swap 1 2)
            (Equiv.swap 0 1 * Equiv.swap 1 2)) := by
  have hD : ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2} :
      Finset (Equiv.Perm (Fin 3))).IsRegularMulPDS 6 3 0 3 := by
    rw [isRegularMulPDS_iff, isMulPartialDifferenceSet_iff, isInvClosed_iff,
      Fintype.card_perm, Fintype.card_fin]
    refine ⟨⟨by decide, by decide, ?_⟩, by decide, by decide⟩
    decide
  refine ⟨hD, isRegularMulPDS_pdsSearchError_eq_zero hD, ?_⟩
  rw [Nat.pos_iff_ne_zero]
  intro herr
  have h1 : (1 : Equiv.Perm (Fin 3)) ∉
      swapElem ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2} :
        Finset (Equiv.Perm (Fin 3))) (Equiv.swap 1 2)
          (Equiv.swap 0 1 * Equiv.swap 1 2) := by
    decide
  have hcardG : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hcardS : #(swapElem
      ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2} :
        Finset (Equiv.Perm (Fin 3))) (Equiv.swap 1 2)
          (Equiv.swap 0 1 * Equiv.swap 1 2)) = 3 := by
    decide
  have hpds := (isRegularMulPDS_iff_pdsSearchError_eq_zero h1).mpr ⟨hcardG, hcardS, herr⟩
  have hnotinv : ¬ (swapElem
      ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2, Equiv.swap 1 2} :
        Finset (Equiv.Perm (Fin 3))) (Equiv.swap 1 2)
          (Equiv.swap 0 1 * Equiv.swap 1 2)).IsInvClosed := by
    rw [isInvClosed_iff]
    decide
  exact hnotinv hpds.isInvClosed

end Witnesses

end Papers.arxiv_2406_09550
