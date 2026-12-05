module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Hao Ling, Jonathan Scarlett, "Exact
   Error Exponents of Concatenated Codes for DNA Storage", arXiv:2409.01223,
   https://arxiv.org/abs/2409.01223, DOI: https://doi.org/10.1109/tit.2025.3581559. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01223.Models

/-!
# Outer Codebook Intersection Cardinalities and Separation Quantities

This module formalizes the outer codeword intersection cardinality and the achievability and
converse separation quantities for concatenated DNA storage codes from Ling and Scarlett
(`arXiv:2409.01223`) under standard Lean axioms:

1. **Multiset intersection cardinality (`codewordInterCard`)**: multiplicity-respecting
   intersection count `(A.1 ∩ B.1).card` between two size-`M` outer codewords over `Fin Q`,
   together with symmetry, `≤ M` bounds, frequency-sum characterization, and `Finset` intersection
   equivalence for multiset-free codewords.
2. **Separation quantities (`separationK1`, `separationK2`, `separationK3`)**:
   - `separationK1 Q M J`: minimum `K` achieved by a multiset-free `OuterCodebook Q M J` with all
     pairwise intersections at most `K`;
   - `separationK2 Q M J`: maximum `K` guaranteed as a pairwise intersection lower bound inside
     every `OuterCodebook Q M (J / 2)` (allowing multisets);
   - `separationK3 Q M J`: maximum `K` guaranteed as a pairwise intersection lower bound inside
     every multiset-free `OuterCodebook Q M (J / 2)`.
3. **Greedy disjoint collision-pair extraction**: given any outer codebook of size `J ≥ 4`,
   iterative removal while at least `J / 2` codewords remain extracts `r` pairwise disjoint
   collision pairs with `J ≤ 4 * r` (so `(1 / 4 : ℝ) ≤ (r : ℝ) / J`).

## Main declarations

- `Papers.arxiv_2409_01223.codewordInterCard`,
  `Papers.arxiv_2409_01223.codewordInterCard_eq_sum_min_count`,
  `Papers.arxiv_2409_01223.codewordInterCard_eq_toFinset_inter_card`.
- `Papers.arxiv_2409_01223.separationK1`,
  `Papers.arxiv_2409_01223.exists_codebook_separationK1`,
  `Papers.arxiv_2409_01223.separationK1_le_iff`.
- `Papers.arxiv_2409_01223.separationK2`,
  `Papers.arxiv_2409_01223.exists_pair_ge_separationK2`,
  `Papers.arxiv_2409_01223.le_separationK2_iff`.
- `Papers.arxiv_2409_01223.separationK3`,
  `Papers.arxiv_2409_01223.exists_pair_ge_separationK3`,
  `Papers.arxiv_2409_01223.le_separationK3_iff`,
  `Papers.arxiv_2409_01223.separationK2_le_separationK3`.
- `Papers.arxiv_2409_01223.exists_disjoint_pairs_of_large_subsets`,
  `Papers.arxiv_2409_01223.exists_collision_pairs_separationK2`,
  `Papers.arxiv_2409_01223.exists_collision_pairs_separationK3`.

## Source correspondence

- `main.tex` (`arXiv:2409.01223`):
  - `\label{def:K1}`: `separationK1`, `exists_codebook_separationK1`, `separationK1_le_iff`.
  - `\label{def:K2}`: `separationK2`, `exists_pair_ge_separationK2`, `le_separationK2_iff`.
  - `\label{thm:main}` (collision-pair extraction step):
    `exists_disjoint_pairs_of_large_subsets`, `exists_collision_pairs_separationK2`,
    `exists_collision_pairs_separationK3`.
  - `\label{thm:k_large}` (definition of `K_3`): `separationK3`,
    `exists_pair_ge_separationK3`, `le_separationK3_iff`, `separationK2_le_separationK3`.

## Formalization Notes

None in this definitions and structural-properties module.
-/

public section

namespace Papers.arxiv_2409_01223

open scoped BigOperators Finset

/-! ### 1. Outer Codeword Multiset Intersection Cardinality -/

section CodewordIntersection

/-- Multiplicity-respecting intersection cardinality `(A.1 ∩ B.1).card` of two outer codewords
`A, B : OuterCodeword Q M`. -/
def codewordInterCard {Q M : ℕ} (A B : OuterCodeword Q M) : ℕ :=
  (A.1 ∩ B.1).card

/-- Definitional unfolding of `codewordInterCard`. -/
theorem codewordInterCard_def {Q M : ℕ} (A B : OuterCodeword Q M) :
    codewordInterCard A B = (A.1 ∩ B.1).card := by rfl

/-- Intersection cardinality of a codeword with itself equals `M`. -/
@[simp, grind =]
theorem codewordInterCard_self {Q M : ℕ} (A : OuterCodeword Q M) :
    codewordInterCard A A = M := by
  have hself : A.1 ∩ A.1 = A.1 := inf_idem (a := A.1)
  rw [codewordInterCard_def, hself, A.2]

/-- `codewordInterCard` is symmetric. -/
theorem codewordInterCard_comm {Q M : ℕ} (A B : OuterCodeword Q M) :
    codewordInterCard A B = codewordInterCard B A := by
  rw [codewordInterCard_def, codewordInterCard_def, Multiset.inter_comm]

/-- `codewordInterCard A B` is at most the codeword size `M`. -/
theorem codewordInterCard_le {Q M : ℕ} (A B : OuterCodeword Q M) :
    codewordInterCard A B ≤ M := by
  rw [codewordInterCard_def]
  exact (Multiset.card_le_card Multiset.inter_le_left).trans_eq A.2

/-- `codewordInterCard A B` equals the sum over all inner molecules `x : Fin Q` of
`min (A.1.count x) (B.1.count x)`. -/
theorem codewordInterCard_eq_sum_min_count {Q M : ℕ} (A B : OuterCodeword Q M) :
    codewordInterCard A B = ∑ x : Fin Q, min (A.1.count x) (B.1.count x) := by
  rw [codewordInterCard_def, ← Multiset.toFinset_sum_count_eq (A.1 ∩ B.1)]
  have hsub : (A.1 ∩ B.1).toFinset ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun x _ ↦ Multiset.count_inter x A.1 B.1
  · intro x _ hx
    exact Multiset.count_eq_zero.mpr (by simpa using hx)

/-- When the first outer codeword is multiset-free (`Nodup`), `codewordInterCard A B` agrees with
the `Finset` intersection cardinality `(A.1.toFinset ∩ B.1.toFinset).card`. -/
theorem codewordInterCard_eq_toFinset_inter_card {Q M : ℕ} {A B : OuterCodeword Q M}
    (hA : A.1.Nodup) :
    codewordInterCard A B = (A.1.toFinset ∩ B.1.toFinset).card := by
  rw [codewordInterCard_def]
  have hnodup : (A.1 ∩ B.1).Nodup := hA.inter_left B.1
  rw [← Multiset.toFinset_card_of_nodup hnodup, Multiset.toFinset_inter]

/-- For codebooks constructed via `outerCodebookOfFinsets`, `codewordInterCard` equals the
intersection cardinality of the underlying `Finset`s. -/
@[simp, grind =]
theorem codewordInterCard_outerCodebookOfFinsets {Q M J : ℕ}
    (A : Fin J → {s : Finset (Fin Q) // s.card = M}) (i j : Fin J) :
    codewordInterCard (outerCodebookOfFinsets A i) (outerCodebookOfFinsets A j) =
      ((A i).1 ∩ (A j).1).card := by
  have hi : (outerCodebookOfFinsets A i).1.Nodup :=
    (isMultisetFree_iff _).mp (isMultisetFree_outerCodebookOfFinsets A) i
  rw [codewordInterCard_eq_toFinset_inter_card hi]
  simp [outerCodebookOfFinsets_apply]

end CodewordIntersection

/-! ### 2. Achievability and Converse Separation Quantities `K_1`, `K_2`, `K_3` -/

section SeparationQuantities

private def constMultisetCodebook {Q M : ℕ} (hQ : 0 < Q) (J : ℕ) : OuterCodebook Q M J :=
  fun _ ↦ ⟨Multiset.replicate M ⟨0, hQ⟩, Multiset.card_replicate M _⟩

private def constMultisetFreeCodebook {Q M : ℕ} (hMQ : M ≤ Q) (J : ℕ) : OuterCodebook Q M J :=
  fun _ ↦ ⟨Finset.univ.val.map (Fin.castLE hMQ), by simp⟩

private lemma isMultisetFree_constMultisetFreeCodebook {Q M : ℕ} (hMQ : M ≤ Q) (J : ℕ) :
    IsMultisetFree (constMultisetFreeCodebook hMQ J) :=
  (isMultisetFree_iff _).mpr fun _ ↦
    (Multiset.nodup_map_iff_of_injective (Fin.castLE_injective hMQ)).mpr Finset.univ.nodup

/-- Achievability separation quantity `K_1(Q, M, J)`: the smallest integer `K` such that there
exists a multiset-free outer codebook `C : OuterCodebook Q M J` satisfying
`codewordInterCard (C i) (C j) ≤ K` for all `i ≠ j`. -/
noncomputable def separationK1 (Q M J : ℕ) : ℕ :=
  sInf {K : ℕ | ∃ C : OuterCodebook Q M J, IsMultisetFree C ∧
    ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) ≤ K}

/-- Definitional unfolding of `separationK1`. -/
theorem separationK1_def (Q M J : ℕ) :
    separationK1 Q M J =
      sInf {K : ℕ | ∃ C : OuterCodebook Q M J, IsMultisetFree C ∧
        ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) ≤ K} := by rfl

/-- Any multiset-free outer codebook with pairwise intersections at most `K` witnesses
`separationK1 Q M J ≤ K`. -/
theorem separationK1_le_of_codebook {Q M J K : ℕ} {C : OuterCodebook Q M J}
    (hC : IsMultisetFree C) (hK : ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) ≤ K) :
    separationK1 Q M J ≤ K :=
  Nat.sInf_le ⟨C, hC, hK⟩

/-- When `M ≤ Q`, there exists a multiset-free outer codebook achieving `separationK1 Q M J`. -/
theorem exists_codebook_separationK1 {Q M : ℕ} (hMQ : M ≤ Q) (J : ℕ) :
    ∃ C : OuterCodebook Q M J, IsMultisetFree C ∧
      ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) ≤ separationK1 Q M J := by
  have hne : ({K : ℕ | ∃ C : OuterCodebook Q M J, IsMultisetFree C ∧
      ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) ≤ K}).Nonempty :=
    ⟨M, constMultisetFreeCodebook hMQ J, isMultisetFree_constMultisetFreeCodebook hMQ J,
      fun _ _ _ ↦ codewordInterCard_le _ _⟩
  exact Nat.sInf_mem hne

/-- Characterization of `separationK1 Q M J ≤ K` when `M ≤ Q`. -/
theorem separationK1_le_iff {Q M J K : ℕ} (hMQ : M ≤ Q) :
    separationK1 Q M J ≤ K ↔
      ∃ C : OuterCodebook Q M J, IsMultisetFree C ∧
        ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) ≤ K := by
  constructor
  · intro hle
    obtain ⟨C, hC, hCK⟩ := exists_codebook_separationK1 hMQ J
    exact ⟨C, hC, fun i j hij ↦ (hCK i j hij).trans hle⟩
  · rintro ⟨C, hC, hCK⟩
    exact separationK1_le_of_codebook hC hCK

/-- For `M ≤ Q`, `separationK1 Q M J ≤ M`. -/
theorem separationK1_le_card {Q M : ℕ} (hMQ : M ≤ Q) (J : ℕ) :
    separationK1 Q M J ≤ M :=
  separationK1_le_of_codebook (isMultisetFree_constMultisetFreeCodebook hMQ J)
    fun _ _ _ ↦ codewordInterCard_le _ _

/-- When `J ≤ 1` and `M ≤ Q`, `separationK1 Q M J = 0`. -/
theorem separationK1_eq_zero_of_le_one {Q M J : ℕ} (hMQ : M ≤ Q) (hJ : J ≤ 1) :
    separationK1 Q M J = 0 :=
  Nat.eq_zero_of_le_zero <| separationK1_le_of_codebook
    (isMultisetFree_constMultisetFreeCodebook hMQ J)
    fun i j hij ↦ absurd (Fin.ext (by omega)) hij

/-- Converse separation quantity `K_2(Q, M, J)`: the largest integer `K` such that every outer
codebook `C : OuterCodebook Q M (J / 2)` (allowing multisets) contains a distinct pair `i ≠ j`
with `K ≤ codewordInterCard (C i) (C j)`. -/
noncomputable def separationK2 (Q M J : ℕ) : ℕ :=
  sSup {K : ℕ | ∀ C : OuterCodebook Q M (J / 2),
    ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)}

/-- Definitional unfolding of `separationK2`. -/
theorem separationK2_def (Q M J : ℕ) :
    separationK2 Q M J =
      sSup {K : ℕ | ∀ C : OuterCodebook Q M (J / 2),
        ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)} := by rfl

private lemma bddAbove_separationK2_set {Q M : ℕ} (hQ : 0 < Q) (J : ℕ) :
    BddAbove {K : ℕ | ∀ C : OuterCodebook Q M (J / 2),
      ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)} := by
  refine ⟨M, fun K hK ↦ ?_⟩
  obtain ⟨i, j, _, hij⟩ := hK (constMultisetCodebook hQ (J / 2))
  exact hij.trans (codewordInterCard_le _ _)

/-- If every outer codebook of size `J / 2` contains a distinct pair with intersection at least
`K`, then `K ≤ separationK2 Q M J` (for `0 < Q`). -/
theorem le_separationK2_of_forall {Q M J K : ℕ} (hQ : 0 < Q)
    (hK : ∀ C : OuterCodebook Q M (J / 2),
      ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)) :
    K ≤ separationK2 Q M J :=
  le_csSup (bddAbove_separationK2_set hQ J) hK

/-- When `0 < Q` and `4 ≤ J` (so `2 ≤ J / 2`), every outer codebook of size `J / 2` contains a
distinct pair with intersection at least `separationK2 Q M J`. -/
theorem exists_pair_ge_separationK2 {Q M J : ℕ} (hQ : 0 < Q) (hJ : 4 ≤ J)
    (C : OuterCodebook Q M (J / 2)) :
    ∃ i j : Fin (J / 2), i ≠ j ∧ separationK2 Q M J ≤ codewordInterCard (C i) (C j) := by
  have hne : ({K : ℕ | ∀ C' : OuterCodebook Q M (J / 2),
      ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C' i) (C' j)}).Nonempty := by
    refine ⟨0, fun _ ↦ ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, Nat.zero_le _⟩⟩
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  exact Nat.sSup_mem hne (bddAbove_separationK2_set hQ J) C

/-- Characterization of `K ≤ separationK2 Q M J` when `0 < Q` and `4 ≤ J`. -/
theorem le_separationK2_iff {Q M J K : ℕ} (hQ : 0 < Q) (hJ : 4 ≤ J) :
    K ≤ separationK2 Q M J ↔
      ∀ C : OuterCodebook Q M (J / 2),
        ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j) := by
  constructor
  · intro hle C
    obtain ⟨i, j, hij, hge⟩ := exists_pair_ge_separationK2 hQ hJ C
    exact ⟨i, j, hij, hle.trans hge⟩
  · exact le_separationK2_of_forall hQ

/-- For `0 < Q`, `separationK2 Q M J ≤ M`. -/
theorem separationK2_le_card {Q M : ℕ} (hQ : 0 < Q) (J : ℕ) :
    separationK2 Q M J ≤ M := by
  by_cases hJ : 4 ≤ J
  · obtain ⟨_, _, _, hge⟩ := exists_pair_ge_separationK2 hQ hJ (constMultisetCodebook hQ (J / 2))
    exact hge.trans (codewordInterCard_le _ _)
  · have hemp : {K : ℕ | ∀ C : OuterCodebook Q M (J / 2),
        ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨constMultisetCodebook hQ (J / 2), ?_⟩
      rintro ⟨i, j, hij, _⟩
      exact hij (Fin.ext (by omega))
    rw [separationK2_def, hemp, csSup_empty]
    exact Nat.zero_le M

/-- Multiset-free converse separation quantity `K_3(Q, M, J)`: the largest integer `K` such that
every multiset-free outer codebook `C : OuterCodebook Q M (J / 2)` contains a distinct pair `i ≠ j`
with `K ≤ codewordInterCard (C i) (C j)`. -/
noncomputable def separationK3 (Q M J : ℕ) : ℕ :=
  sSup {K : ℕ | ∀ C : OuterCodebook Q M (J / 2), IsMultisetFree C →
    ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)}

/-- Definitional unfolding of `separationK3`. -/
theorem separationK3_def (Q M J : ℕ) :
    separationK3 Q M J =
      sSup {K : ℕ | ∀ C : OuterCodebook Q M (J / 2), IsMultisetFree C →
        ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)} := by rfl

private lemma bddAbove_separationK3_set {Q M : ℕ} (hMQ : M ≤ Q) (J : ℕ) :
    BddAbove {K : ℕ | ∀ C : OuterCodebook Q M (J / 2), IsMultisetFree C →
      ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)} := by
  refine ⟨M, fun K hK ↦ ?_⟩
  obtain ⟨_, _, _, hij⟩ := hK (constMultisetFreeCodebook hMQ (J / 2))
    (isMultisetFree_constMultisetFreeCodebook hMQ (J / 2))
  exact hij.trans (codewordInterCard_le _ _)

/-- If every multiset-free outer codebook of size `J / 2` contains a distinct pair with
intersection at least `K`, then `K ≤ separationK3 Q M J` (for `M ≤ Q`). -/
theorem le_separationK3_of_forall {Q M J K : ℕ} (hMQ : M ≤ Q)
    (hK : ∀ C : OuterCodebook Q M (J / 2), IsMultisetFree C →
      ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)) :
    K ≤ separationK3 Q M J :=
  le_csSup (bddAbove_separationK3_set hMQ J) hK

/-- When `M ≤ Q` and `4 ≤ J`, every multiset-free outer codebook of size `J / 2` contains a
distinct pair with intersection at least `separationK3 Q M J`. -/
theorem exists_pair_ge_separationK3 {Q M J : ℕ} (hMQ : M ≤ Q) (hJ : 4 ≤ J)
    {C : OuterCodebook Q M (J / 2)} (hC : IsMultisetFree C) :
    ∃ i j : Fin (J / 2), i ≠ j ∧ separationK3 Q M J ≤ codewordInterCard (C i) (C j) := by
  have hne : ({K : ℕ | ∀ C' : OuterCodebook Q M (J / 2), IsMultisetFree C' →
      ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C' i) (C' j)}).Nonempty := by
    refine ⟨0, fun _ _ ↦ ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, Nat.zero_le _⟩⟩
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  exact Nat.sSup_mem hne (bddAbove_separationK3_set hMQ J) C hC

/-- Characterization of `K ≤ separationK3 Q M J` when `M ≤ Q` and `4 ≤ J`. -/
theorem le_separationK3_iff {Q M J K : ℕ} (hMQ : M ≤ Q) (hJ : 4 ≤ J) :
    K ≤ separationK3 Q M J ↔
      ∀ C : OuterCodebook Q M (J / 2), IsMultisetFree C →
        ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j) := by
  constructor
  · intro hle C hC
    obtain ⟨i, j, hij, hge⟩ := exists_pair_ge_separationK3 hMQ hJ hC
    exact ⟨i, j, hij, hle.trans hge⟩
  · exact le_separationK3_of_forall hMQ

/-- For `M ≤ Q`, `separationK3 Q M J ≤ M`. -/
theorem separationK3_le_card {Q M : ℕ} (hMQ : M ≤ Q) (J : ℕ) :
    separationK3 Q M J ≤ M := by
  by_cases hJ : 4 ≤ J
  · obtain ⟨_, _, _, hge⟩ := exists_pair_ge_separationK3 hMQ hJ
      (isMultisetFree_constMultisetFreeCodebook hMQ (J / 2))
    exact hge.trans (codewordInterCard_le _ _)
  · have hemp : {K : ℕ | ∀ C : OuterCodebook Q M (J / 2), IsMultisetFree C →
        ∃ i j : Fin (J / 2), i ≠ j ∧ K ≤ codewordInterCard (C i) (C j)} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨constMultisetFreeCodebook hMQ (J / 2),
        isMultisetFree_constMultisetFreeCodebook hMQ (J / 2), ?_⟩
      rintro ⟨i, j, hij, _⟩
      exact hij (Fin.ext (by omega))
    rw [separationK3_def, hemp, csSup_empty]
    exact Nat.zero_le M

/-- Restricting from general codebooks to multiset-free codebooks cannot decrease the guaranteed
pairwise intersection (`separationK2 Q M J ≤ separationK3 Q M J`). -/
theorem separationK2_le_separationK3 {Q M J : ℕ} (hMQ : M ≤ Q) (hQ : 0 < Q) (hJ : 4 ≤ J) :
    separationK2 Q M J ≤ separationK3 Q M J :=
  le_separationK3_of_forall hMQ fun C _ ↦ exists_pair_ge_separationK2 hQ hJ C

end SeparationQuantities

/-! ### 3. Greedy Extraction of Disjoint Collision Pairs -/

section CollisionPairs

private lemma extract_embeddings_aux {α : Type*} {R : α → α → Prop} {m : ℕ}
    (hm : ∀ S : Finset α, m ≤ S.card → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ R a b) :
    ∀ (k : ℕ) (S : Finset α), m + 2 * k ≤ S.card + 2 →
      ∃ (u v : Fin k ↪ α),
        (∀ i : Fin k, u i ∈ S ∧ v i ∈ S) ∧
        Disjoint (Finset.univ.map u) (Finset.univ.map v) ∧
        ∀ i : Fin k, R (u i) (v i)
  | 0, _, _ =>
      ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩,
        fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i⟩
  | k + 1, S, hcard => by
      classical
      have hmS : m ≤ S.card := by omega
      obtain ⟨a, ha, b, hb, hab, hR⟩ := hm S hmS
      let S' : Finset α := (S.erase a).erase b
      have hcardS' : S'.card + 2 = S.card := by
        have h1 : S'.card = (S.erase a).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
        have h2 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
        have hpos : 2 ≤ S.card := Finset.one_lt_card_iff.mpr ⟨a, b, ha, hb, hab⟩
        omega
      obtain ⟨u', v', hmem', hdisj', hR'⟩ := extract_embeddings_aux hm k S' (by omega)
      have ha_not_u' : ∀ i : Fin k, a ≠ u' i := by
        intro i h
        have huS' := (hmem' i).1
        rw [← h] at huS'
        simp [S'] at huS'
      have hb_not_v' : ∀ i : Fin k, b ≠ v' i := by
        intro i h
        have hvS' := (hmem' i).2
        rw [← h] at hvS'
        simp [S'] at hvS'
      have ha_not_v' : ∀ i : Fin k, a ≠ v' i := by
        intro i h
        have hvS' := (hmem' i).2
        rw [← h] at hvS'
        simp [S'] at hvS'
      have hb_not_u' : ∀ i : Fin k, b ≠ u' i := by
        intro i h
        have huS' := (hmem' i).1
        rw [← h] at huS'
        simp [S'] at huS'
      let u : Fin (k + 1) ↪ α :=
        ⟨Fin.cons a u', by
          intro i j hij
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · rfl
          · exact absurd (by simpa using hij) (ha_not_u' j')
          · exact absurd (by simpa using hij.symm) (ha_not_u' i')
          · exact congrArg Fin.succ (u'.injective (by simpa using hij))⟩
      let v : Fin (k + 1) ↪ α :=
        ⟨Fin.cons b v', by
          intro i j hij
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · rfl
          · exact absurd (by simpa using hij) (hb_not_v' j')
          · exact absurd (by simpa using hij.symm) (hb_not_v' i')
          · exact congrArg Fin.succ (v'.injective (by simpa using hij))⟩
      refine ⟨u, v, ?_, ?_, ?_⟩
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact ⟨ha, hb⟩
        · exact ⟨Finset.erase_subset _ _ (Finset.erase_subset _ _ (hmem' i').1),
            Finset.erase_subset _ _ (Finset.erase_subset _ _ (hmem' i').2)⟩
      · rw [Finset.disjoint_left]
        intro x hxu hxv
        rw [Finset.mem_map] at hxu hxv
        rcases hxu with ⟨i, _, rfl⟩
        rcases hxv with ⟨j, _, heq⟩
        change @Fin.cons k (fun _ ↦ α) b v' j = @Fin.cons k (fun _ ↦ α) a u' i at heq
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact hab (by simpa using heq.symm)
        · exact ha_not_v' j' (by simpa using heq.symm)
        · exact hb_not_u' i' (by simpa using heq)
        · exact Finset.disjoint_left.mp hdisj'
            (Finset.mem_map.mpr ⟨i', Finset.mem_univ _, rfl⟩)
            (Finset.mem_map.mpr ⟨j', Finset.mem_univ _, by simpa using heq⟩)
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact hR
        · exact hR' i'

/-- Greedy extraction of disjoint pairs: if every subset of `Fin J` (`4 ≤ J`) of size at least
`J / 2` contains a distinct pair related by `R`, then there exist `r` pairwise disjoint pairs in
`Fin J` related by `R` with `J ≤ 4 * r`. -/
theorem exists_disjoint_pairs_of_large_subsets {J : ℕ} (hJ : 4 ≤ J) {R : Fin J → Fin J → Prop}
    (hR : ∀ e : Fin (J / 2) ↪ Fin J, ∃ i j : Fin (J / 2), i ≠ j ∧ R (e i) (e j)) :
    ∃ (r : ℕ) (u v : Fin r ↪ Fin J),
      1 ≤ r ∧ J ≤ 4 * r ∧ Disjoint (Finset.univ.map u) (Finset.univ.map v) ∧
        ∀ k : Fin r, R (u k) (v k) := by
  have hm : ∀ S : Finset (Fin J), J / 2 ≤ S.card →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ R a b := by
    intro S hS
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
    let eT : Fin (J / 2) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    let emb : Fin (J / 2) ↪ Fin J :=
      ⟨fun i ↦ (eT i).1, fun i j hij ↦ eT.injective (Subtype.ext hij)⟩
    obtain ⟨i, j, hij, hRij⟩ := hR emb
    exact ⟨emb i, hTS (eT i).2, emb j, hTS (eT j).2, fun h ↦ hij (emb.injective h), hRij⟩
  let r : ℕ := (J - J / 2 + 1) / 2
  have hr1 : 1 ≤ r := by omega
  have hr4 : J ≤ 4 * r := by omega
  have hcard : J / 2 + 2 * r ≤ (Finset.univ : Finset (Fin J)).card + 2 := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, v, _, hdisj, hRel⟩ := extract_embeddings_aux hm r Finset.univ hcard
  exact ⟨r, u, v, hr1, hr4, hdisj, hRel⟩

/-- Every outer codebook `C : OuterCodebook Q M J` (`0 < Q`, `4 ≤ J`) admits `r` pairwise disjoint
collision pairs `(u k, v k)` with `J ≤ 4 * r` and
`separationK2 Q M J ≤ codewordInterCard (C (u k)) (C (v k))`. -/
theorem exists_collision_pairs_separationK2 {Q M J : ℕ} (hQ : 0 < Q) (hJ : 4 ≤ J)
    (C : OuterCodebook Q M J) :
    ∃ (r : ℕ) (u v : Fin r ↪ Fin J),
      1 ≤ r ∧ J ≤ 4 * r ∧ Disjoint (Finset.univ.map u) (Finset.univ.map v) ∧
        ∀ k : Fin r, separationK2 Q M J ≤ codewordInterCard (C (u k)) (C (v k)) :=
  exists_disjoint_pairs_of_large_subsets
    (R := fun a b ↦ separationK2 Q M J ≤ codewordInterCard (C a) (C b))
    hJ fun e ↦ exists_pair_ge_separationK2 hQ hJ (fun i ↦ C (e i))

/-- Every multiset-free outer codebook `C : OuterCodebook Q M J` (`M ≤ Q`, `4 ≤ J`) admits `r`
pairwise disjoint collision pairs `(u k, v k)` with `J ≤ 4 * r` and
`separationK3 Q M J ≤ codewordInterCard (C (u k)) (C (v k))`. -/
theorem exists_collision_pairs_separationK3 {Q M J : ℕ} (hMQ : M ≤ Q) (hJ : 4 ≤ J)
    {C : OuterCodebook Q M J} (hC : IsMultisetFree C) :
    ∃ (r : ℕ) (u v : Fin r ↪ Fin J),
      1 ≤ r ∧ J ≤ 4 * r ∧ Disjoint (Finset.univ.map u) (Finset.univ.map v) ∧
        ∀ k : Fin r, separationK3 Q M J ≤ codewordInterCard (C (u k)) (C (v k)) :=
  exists_disjoint_pairs_of_large_subsets
    (R := fun a b ↦ separationK3 Q M J ≤ codewordInterCard (C a) (C b))
    hJ fun e ↦ exists_pair_ge_separationK3 hMQ hJ
      ((isMultisetFree_iff _).mpr fun i ↦ (isMultisetFree_iff _).mp hC (e i))

end CollisionPairs

end Papers.arxiv_2409_01223
