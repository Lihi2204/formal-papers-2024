module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Twist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cluster disjointness and arc thickening for `pattern132`

This module establishes the 6-vertex block-disjointness property of distinct `pattern132`
occurrences in a perfect matching and constructs the arc-thickening map `thickenMatching` that
expands `r` marked arcs of a size-`m` matching into occurrences of `pattern132` in a matching of
size `m + 2 * r`, toward Theorem 2.21 in Section 2.5 of
Biane, Hampikian, Kirgizov, and Nurligareev (`arXiv:2404.18802`).

## Main declarations

* `Papers.arxiv_2404_18802.hasOccurrence_pattern132_block_disjoint`:
  distinct `pattern132` occurrences have pairwise disjoint 6-vertex blocks.
* `Papers.arxiv_2404_18802.three_mul_card_le_of_subset_occurrenceFinset_pattern132`:
  every subset `S` of `pattern132` occurrences satisfies `3 * S.card ≤ n`.
* `Papers.arxiv_2404_18802.occurrenceCount_pattern132_le_div_three`:
  `occurrenceCount μ pattern132 ≤ n / 3`.
* `Papers.arxiv_2404_18802.thickenMatching`:
  arc-thickening construction turning marked arcs into `pattern132` clusters.
* `Papers.arxiv_2404_18802.thicken_occ_mem_iff`:
  identification of preserved vertices after thickening via `orderIsoOfFin`.

## Source correspondence

* Section 2.5

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section Disjointness132

/-- The 6-element vertex block `{i, i + 1, i + 2, j, j + 1, j + 2}` of a `pattern132`
occurrence. -/
def occBlock132 {n : ℕ} (ij : Fin (2 * n) × Fin (2 * n)) : Finset (Fin (2 * n)) :=
  if h : ij.1.1 + 2 < 2 * n ∧ ij.2.1 + 2 < 2 * n then
    {⟨ij.1.1, by omega⟩, ⟨ij.1.1 + 1, by omega⟩, ⟨ij.1.1 + 2, h.1⟩,
     ⟨ij.2.1, by omega⟩, ⟨ij.2.1 + 1, by omega⟩, ⟨ij.2.1 + 2, h.2⟩}
  else ∅

/-- The 4-element deleted inner vertex set `{i + 1, i + 2, j + 1, j + 2}` of a `pattern132`
occurrence. -/
def occInner132 {n : ℕ} (ij : Fin (2 * n) × Fin (2 * n)) : Finset (Fin (2 * n)) :=
  if h : ij.1.1 + 2 < 2 * n ∧ ij.2.1 + 2 < 2 * n then
    {⟨ij.1.1 + 1, by omega⟩, ⟨ij.1.1 + 2, h.1⟩,
     ⟨ij.2.1 + 1, by omega⟩, ⟨ij.2.1 + 2, h.2⟩}
  else ∅

/-- Explicit finset formula for `occInner132 ij` when both endpoints admit a size-3 block. -/
theorem occInner132_eq {n : ℕ} {ij : Fin (2 * n) × Fin (2 * n)}
    (h : ij.1.1 + 2 < 2 * n ∧ ij.2.1 + 2 < 2 * n) :
    occInner132 ij =
      {⟨ij.1.1 + 1, by omega⟩, ⟨ij.1.1 + 2, h.1⟩,
       ⟨ij.2.1 + 1, by omega⟩, ⟨ij.2.1 + 2, h.2⟩} := by
  simp [occInner132, h]

/-- Membership characterization for the 6-vertex block `occBlock132`. -/
theorem mem_occBlock132_iff {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {ij : Fin (2 * n) × Fin (2 * n)} (hocc : HasOccurrence μ pattern132 ij.1.1 ij.2.1)
    (x : Fin (2 * n)) :
    x ∈ occBlock132 ij ↔
      (x.1 = ij.1.1 ∨ x.1 = ij.1.1 + 1 ∨ x.1 = ij.1.1 + 2 ∨
       x.1 = ij.2.1 ∨ x.1 = ij.2.1 + 1 ∨ x.1 = ij.2.1 + 2) := by
  have h1 := hocc.left_add_le
  have h2 := hocc.right_add_le
  have hc : ij.1.1 + 2 < 2 * n ∧ ij.2.1 + 2 < 2 * n := ⟨by omega, by omega⟩
  simp only [occBlock132, hc, and_self, ↓reduceDIte, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]

/-- Membership characterization for the 4-vertex deleted inner set `occInner132`. -/
theorem mem_occInner132_iff {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {ij : Fin (2 * n) × Fin (2 * n)} (hocc : HasOccurrence μ pattern132 ij.1.1 ij.2.1)
    (x : Fin (2 * n)) :
    x ∈ occInner132 ij ↔
      (x.1 = ij.1.1 + 1 ∨ x.1 = ij.1.1 + 2 ∨ x.1 = ij.2.1 + 1 ∨ x.1 = ij.2.1 + 2) := by
  have h1 := hocc.left_add_le
  have h2 := hocc.right_add_le
  have hc : ij.1.1 + 2 < 2 * n ∧ ij.2.1 + 2 < 2 * n := ⟨by omega, by omega⟩
  simp only [occInner132, hc, and_self, ↓reduceDIte, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]

/-- Cardinality of the 6-vertex block `occBlock132` of a `pattern132` occurrence. -/
theorem occBlock132_card {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {ij : Fin (2 * n) × Fin (2 * n)} (hocc : HasOccurrence μ pattern132 ij.1.1 ij.2.1) :
    (occBlock132 ij).card = 6 := by
  have h1 := hocc.left_add_le
  have h2 := hocc.right_add_le
  have hc : ij.1.1 + 2 < 2 * n ∧ ij.2.1 + 2 < 2 * n := ⟨by omega, by omega⟩
  simp only [occBlock132, hc, and_self, ↓reduceDIte]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Fin.ext_iff] <;> omega

/-- Cardinality of the 4-vertex inner set `occInner132` of a `pattern132` occurrence. -/
theorem occInner132_card {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {ij : Fin (2 * n) × Fin (2 * n)} (hocc : HasOccurrence μ pattern132 ij.1.1 ij.2.1) :
    (occInner132 ij).card = 4 := by
  have h1 := hocc.left_add_le
  have h2 := hocc.right_add_le
  have hc : ij.1.1 + 2 < 2 * n ∧ ij.2.1 + 2 < 2 * n := ⟨by omega, by omega⟩
  simp only [occInner132, hc, and_self, ↓reduceDIte]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Fin.ext_iff] <;> omega

/-- Inclusion of `occInner132` inside `occBlock132`. -/
theorem occInner132_subset_block {n : ℕ} {ij : Fin (2 * n) × Fin (2 * n)} :
    occInner132 ij ⊆ occBlock132 ij := by
  intro x hx
  by_cases hc : ij.1.1 + 2 < 2 * n ∧ ij.2.1 + 2 < 2 * n
  · simp only [occInner132, occBlock132, hc, and_self, ↓reduceDIte, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · simp [occInner132, hc] at hx

private lemma hasOccurrence_pattern132_left_disjoint {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : HasOccurrence μ pattern132 i₁ j₁) (h₂ : HasOccurrence μ pattern132 i₂ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) {x : ℕ}
    (hx₁ : x = i₁ ∨ x = i₁ + 1 ∨ x = i₁ + 2)
    (hx₂ : x = i₂ ∨ x = i₂ + 1 ∨ x = i₂ + 2) : False := by
  rcases (hasOccurrence_pattern132_iff μ i₁ j₁).mp h₁ with
    ⟨_, _, hi₁0, hi₁1, hi₁2, h₁0, h₁1, h₁2⟩
  rcases (hasOccurrence_pattern132_iff μ i₂ j₂).mp h₂ with
    ⟨_, _, hi₂0, hi₂1, hi₂2, h₂0, h₂1, h₂2⟩
  have hne_i : i₁ ≠ i₂ := by
    intro hi_eq
    apply hne
    refine Prod.ext hi_eq ?_
    subst hi_eq
    have hfin : (⟨i₁, hi₁0⟩ : Fin (2 * n)) = ⟨i₁, hi₂0⟩ := rfl
    rw [hfin] at h₁0
    omega
  have hcase : ∀ (a b ja jb : ℕ) (ha0 : a < 2 * n) (ha1 : a + 1 < 2 * n) (ha2 : a + 2 < 2 * n)
      (hb0 : b < 2 * n) (hb1 : b + 1 < 2 * n) (hb2 : b + 2 < 2 * n),
      (μ.val ⟨a, ha0⟩).1 = ja → (μ.val ⟨a + 1, ha1⟩).1 = ja + 2 →
      (μ.val ⟨a + 2, ha2⟩).1 = ja + 1 →
      (μ.val ⟨b, hb0⟩).1 = jb → (μ.val ⟨b + 1, hb1⟩).1 = jb + 2 →
      (μ.val ⟨b + 2, hb2⟩).1 = jb + 1 →
      a < b → (b = a + 1 ∨ b = a + 2) → False := by
    intro a b ja jb ha0 ha1 ha2 hb0 hb1 hb2 ha0e ha1e ha2e hb0e hb1e hb2e hab hdiff
    rcases hdiff with rfl | rfl
    · have hf1 : (⟨a + 1, ha1⟩ : Fin (2 * n)) = ⟨a + 1, hb0⟩ := rfl
      rw [hf1] at ha1e
      have hjb : jb = ja + 2 := hb0e.symm.trans ha1e
      have hf2 : (⟨a + 2, ha2⟩ : Fin (2 * n)) = ⟨a + 1 + 1, hb1⟩ := rfl
      rw [hf2] at ha2e
      omega
    · have hf1 : (⟨a + 2, ha2⟩ : Fin (2 * n)) = ⟨a + 2, hb0⟩ := rfl
      rw [hf1] at ha2e
      have hjb : jb = ja + 1 := hb0e.symm.trans ha2e
      have hinj : (⟨a + 1, ha1⟩ : Fin (2 * n)) = ⟨a + 2 + 2, hb2⟩ := by
        apply μ.val.injective
        apply Fin.ext
        rw [ha1e, hb2e, hjb]
      have hval := congrArg Fin.val hinj
      dsimp at hval
      omega
  rcases lt_or_gt_of_ne hne_i with hab | hba
  · exact hcase i₁ i₂ j₁ j₂ hi₁0 hi₁1 hi₁2 hi₂0 hi₂1 hi₂2
      h₁0 h₁1 h₁2 h₂0 h₂1 h₂2 hab (by omega)
  · exact hcase i₂ i₁ j₂ j₁ hi₂0 hi₂1 hi₂2 hi₁0 hi₁1 hi₁2
      h₂0 h₂1 h₂2 h₁0 h₁1 h₁2 hba (by omega)

private lemma isStart_of_occ132_left {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {i j : ℕ} (h : HasOccurrence μ pattern132 i j) {x : Fin (2 * n)}
    (hx : x.1 = i ∨ x.1 = i + 1 ∨ x.1 = i + 2) : isStart μ x := by
  have hi := h.left_add_le
  have hj := h.right_add_le
  rcases hx with h0 | h1 | h2
  · have hf : x = ⟨i + (0 : Fin 3).1, by omega⟩ := Fin.ext (by simp [h0])
    rw [hf]; exact h.isStart 0
  · have hf : x = ⟨i + (1 : Fin 3).1, by omega⟩ := Fin.ext (by simp [h1])
    rw [hf]; exact h.isStart 1
  · have hf : x = ⟨i + (2 : Fin 3).1, by omega⟩ := Fin.ext (by simp [h2])
    rw [hf]; exact h.isStart 2

private lemma isEnd_of_occ132_right {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {i j : ℕ} (h : HasOccurrence μ pattern132 i j) {x : Fin (2 * n)}
    (hx : x.1 = j ∨ x.1 = j + 1 ∨ x.1 = j + 2) : isEnd μ x := by
  have hj := h.right_add_le
  rcases hx with h0 | h1 | h2
  · have hf : x = ⟨j + (0 : Fin 3).1, by omega⟩ := Fin.ext (by simp [h0])
    rw [hf]; exact h.isEnd 0
  · have hf : x = ⟨j + (1 : Fin 3).1, by omega⟩ := Fin.ext (by simp [h1])
    rw [hf]; exact h.isEnd 1
  · have hf : x = ⟨j + (2 : Fin 3).1, by omega⟩ := Fin.ext (by simp [h2])
    rw [hf]; exact h.isEnd 2

/-- Two distinct occurrences of `pattern132` in a matching `μ` occupy pairwise disjoint 6-vertex
blocks `{i, i + 1, i + 2, j, j + 1, j + 2}`. -/
theorem hasOccurrence_pattern132_block_disjoint {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : HasOccurrence μ pattern132 i₁ j₁) (h₂ : HasOccurrence μ pattern132 i₂ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    ∀ x : ℕ,
      (x = i₁ ∨ x = i₁ + 1 ∨ x = i₁ + 2 ∨ x = j₁ ∨ x = j₁ + 1 ∨ x = j₁ + 2) →
      ¬ (x = i₂ ∨ x = i₂ + 1 ∨ x = i₂ + 2 ∨ x = j₂ ∨ x = j₂ + 1 ∨ x = j₂ + 2) := by
  intro y hy₁ hy₂
  have hy_lt : y < 2 * n := by
    have h1 := h₁.left_add_le
    have h2 := h₁.right_add_le
    omega
  let x : Fin (2 * n) := ⟨y, hy_lt⟩
  have hx₁ : (x.1 = i₁ ∨ x.1 = i₁ + 1 ∨ x.1 = i₁ + 2) ∨
      (x.1 = j₁ ∨ x.1 = j₁ + 1 ∨ x.1 = j₁ + 2) := by
    rcases hy₁ with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hx₂ : (x.1 = i₂ ∨ x.1 = i₂ + 1 ∨ x.1 = i₂ + 2) ∨
      (x.1 = j₂ ∨ x.1 = j₂ + 1 ∨ x.1 = j₂ + 2) := by
    rcases hy₂ with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hx₁ with hx₁L | hx₁R
  · rcases hx₂ with hx₂L | hx₂R
    · exact hasOccurrence_pattern132_left_disjoint μ h₁ h₂ hne hx₁L hx₂L
    · exact ((isStart_iff_not_isEnd μ x).mp (isStart_of_occ132_left h₁ hx₁L))
        (isEnd_of_occ132_right h₂ hx₂R)
  · rcases hx₂ with hx₂L | hx₂R
    · exact ((isStart_iff_not_isEnd μ x).mp (isStart_of_occ132_left h₂ hx₂L))
        (isEnd_of_occ132_right h₁ hx₁R)
    · rcases (hasOccurrence_pattern132_iff μ i₁ j₁).mp h₁ with
        ⟨_, _, hi₁0, hi₁1, hi₁2, h₁0, h₁1, h₁2⟩
      rcases (hasOccurrence_pattern132_iff μ i₂ j₂).mp h₂ with
        ⟨_, _, hi₂0, hi₂1, hi₂2, h₂0, h₂1, h₂2⟩
      have hp₁ : (μ.val x).1 = i₁ ∨ (μ.val x).1 = i₁ + 1 ∨ (μ.val x).1 = i₁ + 2 := by
        rcases hx₁R with h | h | h
        · left
          exact congrArg Fin.val (μ.apply_eq_of_apply_eq (Fin.ext (h₁0.trans h.symm)))
        · right; right
          exact congrArg Fin.val (μ.apply_eq_of_apply_eq (Fin.ext (h₁2.trans h.symm)))
        · right; left
          exact congrArg Fin.val (μ.apply_eq_of_apply_eq (Fin.ext (h₁1.trans h.symm)))
      have hp₂ : (μ.val x).1 = i₂ ∨ (μ.val x).1 = i₂ + 1 ∨ (μ.val x).1 = i₂ + 2 := by
        rcases hx₂R with h | h | h
        · left
          exact congrArg Fin.val (μ.apply_eq_of_apply_eq (Fin.ext (h₂0.trans h.symm)))
        · right; right
          exact congrArg Fin.val (μ.apply_eq_of_apply_eq (Fin.ext (h₂2.trans h.symm)))
        · right; left
          exact congrArg Fin.val (μ.apply_eq_of_apply_eq (Fin.ext (h₂1.trans h.symm)))
      exact hasOccurrence_pattern132_left_disjoint μ h₁ h₂ hne hp₁ hp₂

/-- Pairwise disjointness of `occBlock132` across any subset `S` of `pattern132` occurrences. -/
theorem occBlock132_pairwiseDisjoint {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS : S ⊆ occurrenceFinset μ pattern132) :
    (S : Set (Fin (2 * n) × Fin (2 * n))).PairwiseDisjoint occBlock132 := by
  intro a ha b hb hne
  have ha' := (mem_occurrenceFinset μ pattern132 a).mp (hS ha)
  have hb' := (mem_occurrenceFinset μ pattern132 b).mp (hS hb)
  have hne' : (a.1.1, a.2.1) ≠ (b.1.1, b.2.1) := fun h ↦
    hne (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_occBlock132_iff ha'] at hx₁
  rw [mem_occBlock132_iff hb'] at hx₂
  exact hasOccurrence_pattern132_block_disjoint μ ha' hb' hne' x.1 hx₁ hx₂

/-- Any subset `S` of `pattern132` occurrences in a size-`n` matching satisfies `3 * S.card ≤ n`. -/
theorem three_mul_card_le_of_subset_occurrenceFinset_pattern132 {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))} (hS : S ⊆ occurrenceFinset μ pattern132) :
    3 * S.card ≤ n := by
  have hle : (S.biUnion occBlock132).card ≤ (Finset.univ : Finset (Fin (2 * n))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_biUnion (occBlock132_pairwiseDisjoint μ hS), Finset.card_univ,
    Fintype.card_fin] at hle
  have hcard_blk : ∀ ij ∈ S, (occBlock132 ij).card = 6 := fun ij hij ↦
    occBlock132_card ((mem_occurrenceFinset μ pattern132 ij).mp (hS hij))
  have hsum : ∑ ij ∈ S, (occBlock132 ij).card = 6 * S.card := by
    rw [Finset.sum_congr rfl hcard_blk, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Every perfect matching of size `n` has at most `n / 3` occurrences of `pattern132`. -/
theorem occurrenceCount_pattern132_le_div_three {n : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n))) :
    occurrenceCount μ pattern132 ≤ n / 3 := by
  rw [occurrenceCount_def]
  have h := three_mul_card_le_of_subset_occurrenceFinset_pattern132 μ (Finset.Subset.refl _)
  omega

end Disjointness132

section Thickening132

/-- Expansion multiplicity at vertex `x`: `3` if the arc containing `x` is marked in `A`, and `1`
otherwise. -/
def thickenWeight {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    (A : Finset (Fin (2 * m))) (x : Fin (2 * m)) : ℕ :=
  if x ∈ A ∨ ν.val x ∈ A then 3 else 1

/-- Formula for `thickenWeight` on marked vertices (`x ∈ A ∨ ν.val x ∈ A`). -/
theorem thickenWeight_eq_three {m : ℕ} {ν : TauCeti.PerfectMatching (Fin (2 * m))}
    {A : Finset (Fin (2 * m))} {x : Fin (2 * m)} (hx : x ∈ A ∨ ν.val x ∈ A) :
    thickenWeight ν A x = 3 := by
  simp [thickenWeight, hx]

/-- Formula for `thickenWeight` on unmarked vertices (`¬ (x ∈ A ∨ ν.val x ∈ A)`). -/
theorem thickenWeight_eq_one {m : ℕ} {ν : TauCeti.PerfectMatching (Fin (2 * m))}
    {A : Finset (Fin (2 * m))} {x : Fin (2 * m)} (hx : ¬ (x ∈ A ∨ ν.val x ∈ A)) :
    thickenWeight ν A x = 1 := by
  simp [thickenWeight, hx]

/-- `thickenWeight` is strictly positive at every vertex. -/
theorem thickenWeight_pos {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    (A : Finset (Fin (2 * m))) (x : Fin (2 * m)) :
    0 < thickenWeight ν A x := by
  dsimp [thickenWeight]; split_ifs <;> omega

/-- `thickenWeight` is invariant along arcs of `ν`. -/
theorem thickenWeight_apply {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    (A : Finset (Fin (2 * m))) (x : Fin (2 * m)) :
    thickenWeight ν A (ν.val x) = thickenWeight ν A x := by
  simp [thickenWeight, ν.apply_apply, or_comm]

private lemma sum_thickenWeight {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    {A : Finset (Fin (2 * m))} (hA : A ⊆ Finset.univ.filter (isStart ν)) :
    ∑ x : Fin (2 * m), thickenWeight ν A x = 2 * (m + 2 * A.card) := by
  let B : Finset (Fin (2 * m)) := A.image ν.val
  have hB_card : B.card = A.card := Finset.card_image_of_injective A ν.val.injective
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_image] at hxB
    rcases hxB with ⟨y, hyA, hyx⟩
    have hx_start : isStart ν x := (Finset.mem_filter.mp (hA hxA)).2
    have hy_start : isStart ν y := (Finset.mem_filter.mp (hA hyA)).2
    have hx_end : isEnd ν x := by
      rw [← hyx]
      exact (isEnd_apply_iff_isStart ν y).mpr hy_start
    exact (isStart_iff_not_isEnd ν x).mp hx_start hx_end
  have hAB : (Finset.univ.filter fun x : Fin (2 * m) ↦ x ∈ A ∨ ν.val x ∈ A) = A ∪ B := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hx | hnx)
      · exact Or.inl hx
      · exact Or.inr ⟨ν.val x, hnx, ν.apply_apply x⟩
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact Or.inl hx
      · rw [ν.apply_apply]; exact Or.inr hy
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : Fin (2 * m) ↦ x ∈ A ∨ ν.val x ∈ A) (thickenWeight ν A)]
  have h1_term : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * m) ↦ x ∈ A ∨ ν.val x ∈ A),
      thickenWeight ν A x = 3 := fun x hx ↦ by
    simp [thickenWeight, (Finset.mem_filter.mp hx).2]
  have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) ↦ x ∈ A ∨ ν.val x ∈ A),
      thickenWeight ν A x = 3 * (2 * A.card) := by
    rw [Finset.sum_congr rfl h1_term, Finset.sum_const, smul_eq_mul,
      hAB, Finset.card_union_of_disjoint hdisj, hB_card]
    ring
  have h2_term : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * m) ↦ ¬ (x ∈ A ∨ ν.val x ∈ A)),
      thickenWeight ν A x = 1 := fun x hx ↦ by
    simp [thickenWeight, (Finset.mem_filter.mp hx).2]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) ↦ ¬ (x ∈ A ∨ ν.val x ∈ A)),
      thickenWeight ν A x = 2 * m - 2 * A.card := by
    rw [Finset.sum_congr rfl h2_term, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.filter_not, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hAB, Finset.card_union_of_disjoint hdisj, hB_card]
    omega
  have hcard_le : 2 * A.card ≤ 2 * m := by
    have h := Finset.card_le_card hA
    rw [card_filter_isStart] at h
    omega
  rw [h1, h2]
  omega

/-- Index equivalence identifying thickened pairs `⟨x, k⟩` with `Fin (2 * (m + 2 * A.card))`. -/
def thickenFinEquiv {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    {A : Finset (Fin (2 * m))} (hA : A ⊆ Finset.univ.filter (isStart ν)) :
    ((x : Fin (2 * m)) × Fin (thickenWeight ν A x)) ≃ Fin (2 * (m + 2 * A.card)) :=
  finSigmaFinEquiv.trans (finCongr (sum_thickenWeight ν hA))

/-- Underlying natural number coordinate of `thickenFinEquiv ν hA p`. -/
theorem thickenFinEquiv_val {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    {A : Finset (Fin (2 * m))} (hA : A ⊆ Finset.univ.filter (isStart ν))
    (p : (x : Fin (2 * m)) × Fin (thickenWeight ν A x)) :
    (thickenFinEquiv ν hA p).1 =
      (∑ i : Fin p.1.1, thickenWeight ν A (Fin.castLE p.1.2.le i)) + p.2.1 := by
  change ((finCongr (sum_thickenWeight ν hA)) (finSigmaFinEquiv p)).1 = _
  rw [finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]

/-- Congruence lemma on the first component for `thickenFinEquiv`. -/
theorem thickenFinEquiv_congr_fst {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    {A : Finset (Fin (2 * m))} (hA : A ⊆ Finset.univ.filter (isStart ν))
    {u v : Fin (2 * m)} (huv : u = v) (k : ℕ)
    (hu : k < thickenWeight ν A u) (hv : k < thickenWeight ν A v) :
    thickenFinEquiv ν hA ⟨u, ⟨k, hu⟩⟩ = thickenFinEquiv ν hA ⟨v, ⟨k, hv⟩⟩ := by
  subst huv; rfl

private lemma thickenFinEquiv_lt_iff {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    {A : Finset (Fin (2 * m))} (hA : A ⊆ Finset.univ.filter (isStart ν))
    (a b : (x : Fin (2 * m)) × Fin (thickenWeight ν A x)) :
    thickenFinEquiv ν hA a < thickenFinEquiv ν hA b ↔
      (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1)) := by
  rcases a with ⟨⟨xa, ha⟩, ⟨ka, hka⟩⟩
  rcases b with ⟨⟨xb, hb⟩, ⟨kb, hkb⟩⟩
  rw [Fin.lt_def, thickenFinEquiv_val, thickenFinEquiv_val]
  dsimp
  have hsum_step : ∀ x y : ℕ, (hx : x < 2 * m) → (hy : y < 2 * m) → x < y →
      (∑ i : Fin x, thickenWeight ν A (Fin.castLE hx.le i)) + thickenWeight ν A ⟨x, hx⟩ ≤
        ∑ i : Fin y, thickenWeight ν A (Fin.castLE hy.le i) := by
    intro x y hx hy hxy
    have hsplit : ∑ i : Fin y, thickenWeight ν A (Fin.castLE hy.le i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin y ↦ i.1 < x),
          thickenWeight ν A (Fin.castLE hy.le i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin y ↦ x ≤ i.1),
          thickenWeight ν A (Fin.castLE hy.le i) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin y ↦ i.1 < x)]
      congr 2; ext i; simp [not_lt]
    have hfirst : ∑ i ∈ Finset.univ.filter (fun i : Fin y ↦ i.1 < x),
        thickenWeight ν A (Fin.castLE hy.le i) =
        ∑ i : Fin x, thickenWeight ν A (Fin.castLE hx.le i) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (fun z : Fin x ↦ z.1) h)
      · intro i _
        exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩
      · intro i _; rfl
    have hx_mem : (⟨x, hxy⟩ : Fin y) ∈ Finset.univ.filter (fun i : Fin y ↦ x ≤ i.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have hsecond : thickenWeight ν A ⟨x, hx⟩ ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin y ↦ x ≤ i.1),
          thickenWeight ν A (Fin.castLE hy.le i) :=
      Finset.single_le_sum (f := fun i : Fin y ↦ thickenWeight ν A (Fin.castLE hy.le i))
        (fun _ _ ↦ Nat.zero_le _) hx_mem
    rw [hsplit, hfirst]
    omega
  constructor
  · intro hlt
    rcases lt_trichotomy xa xb with hxab | rfl | hxba
    · exact Or.inl (Fin.lt_def.mpr hxab)
    · exact Or.inr ⟨rfl, by omega⟩
    · have hle := hsum_step xb xa hb ha hxba
      omega
  · rintro (hx | ⟨hxeq, hk⟩)
    · have hle := hsum_step xa xb ha hb (Fin.lt_def.mp hx)
      omega
    · have hxeq' : xa = xb := congrArg Fin.val hxeq
      subst hxeq'
      omega

/-- Thickening involution on `(x : Fin (2 * m)) × Fin (thickenWeight ν A x)` twisting copies `1`
and `2` of every marked arc. -/
def thickenSigmaInv {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    (A : Finset (Fin (2 * m))) (p : (x : Fin (2 * m)) × Fin (thickenWeight ν A x)) :
    (x : Fin (2 * m)) × Fin (thickenWeight ν A x) :=
  ⟨ν.val p.1, ⟨if p.2.1 = 0 then 0 else 3 - p.2.1, by
    by_cases hmem : p.1 ∈ A ∨ ν.val p.1 ∈ A
    · have hp' : p.2.1 < 3 := by simpa [thickenWeight, hmem] using p.2.2
      have hwt : thickenWeight ν A (ν.val p.1) = 3 := by
        rw [thickenWeight_apply]
        simp [thickenWeight, hmem]
      exact Nat.lt_of_lt_of_eq (by split_ifs <;> omega) hwt.symm
    · have hp' : p.2.1 < 1 := by simpa [thickenWeight, hmem] using p.2.2
      have hwt : thickenWeight ν A (ν.val p.1) = 1 := by
        rw [thickenWeight_apply]
        simp [thickenWeight, hmem]
      exact Nat.lt_of_lt_of_eq (by split_ifs <;> omega) hwt.symm⟩⟩

/-- Explicit characterization of `thickenSigmaInv ν A p` at any given second coordinate. -/
theorem thickenSigmaInv_eq {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    (A : Finset (Fin (2 * m))) (p : (x : Fin (2 * m)) × Fin (thickenWeight ν A x))
    {k : ℕ} (hk : k < thickenWeight ν A (ν.val p.1))
    (hval : k = if p.2.1 = 0 then 0 else 3 - p.2.1) :
    thickenSigmaInv ν A p = ⟨ν.val p.1, ⟨k, hk⟩⟩ :=
  Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hval.symm)

private lemma thickenSigmaInv_involutive {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    (A : Finset (Fin (2 * m))) : Function.Involutive (thickenSigmaInv ν A) := by
  intro ⟨x, k⟩
  dsimp [thickenSigmaInv]
  have hfst : ν.val (ν.val x) = x := ν.apply_apply x
  refine Sigma.ext hfst ?_
  have hwt : thickenWeight ν A (ν.val (ν.val x)) = thickenWeight ν A x := congrArg _ hfst
  have hk := k.2
  have h_eq : (if (if k.1 = 0 then 0 else 3 - k.1) = 0 then 0
      else 3 - (if k.1 = 0 then 0 else 3 - k.1)) = k.1 := by
    dsimp [thickenWeight] at hk
    split_ifs at hk ⊢ <;> omega
  exact (Fin.heq_ext_iff hwt).mpr h_eq

private lemma thickenSigmaInv_ne {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    (A : Finset (Fin (2 * m))) (p : (x : Fin (2 * m)) × Fin (thickenWeight ν A x)) :
    thickenSigmaInv ν A p ≠ p := fun h ↦
  ν.apply_ne p.1 (congrArg Sigma.fst h)

/-- Arc-thickening construction turning each marked arc `(x, ν x)` (`x ∈ A`) into a `pattern132`
occurrence. -/
def thickenMatching {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    {A : Finset (Fin (2 * m))} (hA : A ⊆ Finset.univ.filter (isStart ν)) :
    TauCeti.PerfectMatching (Fin (2 * (m + 2 * A.card))) :=
  TauCeti.PerfectMatching.congr (thickenFinEquiv ν hA)
    (TauCeti.PerfectMatching.ofInvolutive (thickenSigmaInv_involutive ν A)
      (thickenSigmaInv_ne ν A))

/-- Action of `thickenMatching ν hA` on `thickenFinEquiv ν hA p`. -/
theorem thickenMatching_val_apply {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    {A : Finset (Fin (2 * m))} (hA : A ⊆ Finset.univ.filter (isStart ν))
    (p : (x : Fin (2 * m)) × Fin (thickenWeight ν A x)) :
    (thickenMatching ν hA).val (thickenFinEquiv ν hA p) =
      thickenFinEquiv ν hA (thickenSigmaInv ν A p) := by
  rw [thickenMatching, TauCeti.PerfectMatching.congr_val_apply_apply,
    TauCeti.PerfectMatching.ofInvolutive_apply]

/-- Transport of `HasOccurrence μ pattern132 a b` across `TauCeti.PerfectMatching.congr finCongr`.
-/
theorem hasOccurrence_congr_finCongr {m n a b : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * m))}
    (hcast : 2 * m = 2 * n) (hocc : HasOccurrence μ pattern132 a b) :
    HasOccurrence (TauCeti.PerfectMatching.congr (finCongr hcast) μ) pattern132 a b := by
  rw [hasOccurrence_pattern132_iff] at hocc ⊢
  rcases hocc with ⟨hlt, hrb, ha0, ha1, ha2, h0, h1, h2⟩
  refine ⟨hlt, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · simpa [TauCeti.PerfectMatching.congr_val_apply] using h0
  · simpa [TauCeti.PerfectMatching.congr_val_apply] using h1
  · simpa [TauCeti.PerfectMatching.congr_val_apply] using h2

/-- Every marked arc `x ∈ A` yields a `pattern132` occurrence in `thickenMatching ν hA`. -/
theorem thickenMatching_hasOccurrence {m : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    {A : Finset (Fin (2 * m))} (hA : A ⊆ Finset.univ.filter (isStart ν))
    {x : Fin (2 * m)} (hx : x ∈ A) :
    HasOccurrence (thickenMatching ν hA) pattern132
      (thickenFinEquiv ν hA ⟨x, ⟨0, thickenWeight_pos ν A x⟩⟩).1
      (thickenFinEquiv ν hA ⟨ν.val x, ⟨0, thickenWeight_pos ν A (ν.val x)⟩⟩).1 := by
  have hwt_x : thickenWeight ν A x = 3 := by simp [thickenWeight, hx]
  have hwt_y : thickenWeight ν A (ν.val x) = 3 := by rw [thickenWeight_apply]; exact hwt_x
  have hstart : isStart ν x := (Finset.mem_filter.mp (hA hx)).2
  have hxlt : x < ν.val x := (isStart_iff ν x).mp hstart
  let px (k : Fin 3) : (z : Fin (2 * m)) × Fin (thickenWeight ν A z) :=
    ⟨x, ⟨k.1, by rw [hwt_x]; exact k.2⟩⟩
  let py (k : Fin 3) : (z : Fin (2 * m)) × Fin (thickenWeight ν A z) :=
    ⟨ν.val x, ⟨k.1, by rw [hwt_y]; exact k.2⟩⟩
  have hpx_val : ∀ k : Fin 3, (thickenFinEquiv ν hA (px k)).1 =
      (thickenFinEquiv ν hA (px 0)).1 + k.1 := fun k ↦ by
    simp only [thickenFinEquiv_val, px, Fin.val_zero, Nat.add_zero]
  have hpy_val : ∀ k : Fin 3, (thickenFinEquiv ν hA (py k)).1 =
      (thickenFinEquiv ν hA (py 0)).1 + k.1 := fun k ↦ by
    simp only [thickenFinEquiv_val, py, Fin.val_zero, Nat.add_zero]
  have hpx2 : (thickenFinEquiv ν hA (px 2)).1 = (thickenFinEquiv ν hA (px 0)).1 + 2 :=
    hpx_val 2
  have hpy2 : (thickenFinEquiv ν hA (py 2)).1 = (thickenFinEquiv ν hA (py 0)).1 + 2 :=
    hpy_val 2
  have hlt2 : (thickenFinEquiv ν hA (px 0)).1 + 2 < (thickenFinEquiv ν hA (py 0)).1 := by
    rw [← hpx2]
    exact (thickenFinEquiv_lt_iff ν hA (px 2) (py 0)).mpr (Or.inl hxlt)
  have hr2 : (thickenFinEquiv ν hA (py 0)).1 + 2 < 2 * (m + 2 * A.card) := by
    rw [← hpy2]; exact (thickenFinEquiv ν hA (py 2)).2
  change HasOccurrence (thickenMatching ν hA) pattern132
    (thickenFinEquiv ν hA (px 0)).1 (thickenFinEquiv ν hA (py 0)).1
  rw [hasOccurrence_pattern132_iff]
  refine ⟨hlt2, hr2, (thickenFinEquiv ν hA (px 0)).2, by omega, by omega, ?_, ?_, ?_⟩
  · have hfin0 : (⟨(thickenFinEquiv ν hA (px 0)).1, (thickenFinEquiv ν hA (px 0)).2⟩ :
        Fin (2 * (m + 2 * A.card))) = thickenFinEquiv ν hA (px 0) := Fin.ext rfl
    rw [hfin0, thickenMatching_val_apply]
    exact congrArg (fun p ↦ (thickenFinEquiv ν hA p).1)
      (Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr rfl))
  · have hfin1 : (⟨(thickenFinEquiv ν hA (px 0)).1 + 1, by omega⟩ :
        Fin (2 * (m + 2 * A.card))) = thickenFinEquiv ν hA (px 1) :=
      Fin.ext (hpx_val 1).symm
    rw [hfin1, thickenMatching_val_apply]
    have hsi : thickenSigmaInv ν A (px 1) = py 2 :=
      Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (by simp [thickenSigmaInv, px, py]))
    rw [hsi, hpy2]
  · have hfin2 : (⟨(thickenFinEquiv ν hA (px 0)).1 + 2, by omega⟩ :
        Fin (2 * (m + 2 * A.card))) = thickenFinEquiv ν hA (px 2) :=
      Fin.ext hpx2.symm
    rw [hfin2, thickenMatching_val_apply]
    have hsi : thickenSigmaInv ν A (px 2) = py 1 :=
      Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (by simp [thickenSigmaInv, px, py]))
    rw [hsi, hpy_val 1]
    rfl

/-- Congruence lemma for `Finset.orderIsoOfFin` on equal finsets. -/
theorem orderIsoOfFin_congr {N M : ℕ} {K₁ K₂ : Finset (Fin N)}
    (h1 : K₁.card = M) (h2 : K₂.card = M) (h : K₁ = K₂) (y : Fin M) :
    (K₁.orderIsoOfFin h1 y).1 = (K₂.orderIsoOfFin h2 y).1 := by
  subst h; rfl

private lemma orderIso_fin_unique {N M : ℕ} {K : Finset (Fin N)} (hK : K.card = M)
    (e : Fin M ≃o K) : ∀ i : Fin M, (e i).1 = (K.orderIsoOfFin hK i).1 := by
  intro i
  have hcard : ∀ y : Fin M, (Finset.univ.filter fun z : Fin M ↦ z < y).card = y.1 := fun y ↦ by
    refine (Finset.card_bij (t := Finset.range y.1) (fun z _ ↦ z.1) ?_ ?_ ?_).trans
      (Finset.card_range _)
    · intro z hz; exact Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro a ha
      have ha_lt := Finset.mem_range.mp ha
      exact ⟨⟨a, by have := y.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt⟩, rfl⟩
  have hlt_count : ∀ f : Fin M ≃o K,
      (Finset.univ.filter fun w : K ↦ w < f i).card = i.1 := fun f ↦ by
    rw [← hcard i]
    refine Finset.card_bij (fun w _ ↦ f.symm w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [← f.apply_symm_apply w] at hw
      exact f.strictMono.lt_iff_lt.mp hw
    · intro _ _ _ _ h; exact f.symm.injective h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨f z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.strictMono hz⟩, f.symm_apply_apply z⟩
  have hc1 := hlt_count e
  have hc2 := hlt_count (K.orderIsoOfFin hK)
  by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg Subtype.val h)) with hlt | hgt
  · have hsub : (Finset.univ.filter fun w : K ↦ w < e i) ⊂
        (Finset.univ.filter fun w : K ↦ w < K.orderIsoOfFin hK i) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨e i, ?_, ?_⟩
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact lt_trans hw hlt
      · simp [hlt]
      · simp
    have := Finset.card_lt_card hsub; omega
  · have hsub : (Finset.univ.filter fun w : K ↦ w < K.orderIsoOfFin hK i) ⊂
        (Finset.univ.filter fun w : K ↦ w < e i) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨K.orderIsoOfFin hK i, ?_, ?_⟩
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact lt_trans hw hgt
      · simp [hgt]
      · simp
    have := Finset.card_lt_card hsub; omega

/-- After deleting the inner 4-tuples of thickened `pattern132` occurrences, `orderIsoOfFin` on
the remaining vertices recovers the copy-0 positions of `thickenFinEquiv`. -/
theorem thicken_occ_mem_iff {m n : ℕ} (ν : TauCeti.PerfectMatching (Fin (2 * m)))
    {A : Finset (Fin (2 * m))} (hA : A ⊆ Finset.univ.filter (isStart ν))
    (hcast : 2 * (m + 2 * A.card) = 2 * n) :
    let S := A.image fun x ↦
      (finCongr hcast (thickenFinEquiv ν hA ⟨x, ⟨0, thickenWeight_pos ν A x⟩⟩),
       finCongr hcast (thickenFinEquiv ν hA
         ⟨ν.val x, ⟨0, thickenWeight_pos ν A (ν.val x)⟩⟩))
    let K : Finset (Fin (2 * n)) := Finset.univ \ S.biUnion occInner132
    ∃ (hK : K.card = 2 * m), ∀ y : Fin (2 * m),
      (K.orderIsoOfFin hK y).1 =
        finCongr hcast (thickenFinEquiv ν hA ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩) := by
  intro S K
  have hinK : ∀ y : Fin (2 * m),
      finCongr hcast (thickenFinEquiv ν hA ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩) ∈ K := by
    intro y
    simp only [K, S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image,
      true_and, not_exists, not_and]
    rintro _ ⟨x, hx, rfl⟩ hmem
    have hocc' := hasOccurrence_congr_finCongr hcast (thickenMatching_hasOccurrence ν hA hx)
    rw [mem_occInner132_iff hocc'] at hmem
    have hlt_check : ∀ z : Fin (2 * m), z ∈ A ∨ ν.val z ∈ A → ∀ k : Fin 2,
        (thickenFinEquiv ν hA ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩).1 ≠
        (thickenFinEquiv ν hA ⟨z, ⟨0, thickenWeight_pos ν A z⟩⟩).1 + (k.1 + 1) := by
      intro z hz k heq_z
      have hwtz : thickenWeight ν A z = 3 := by simp [thickenWeight, hz]
      have hzk : (thickenFinEquiv ν hA ⟨z, ⟨k.1 + 1, by omega⟩⟩).1 =
          (thickenFinEquiv ν hA ⟨z, ⟨0, thickenWeight_pos ν A z⟩⟩).1 + (k.1 + 1) := by
        rw [thickenFinEquiv_val, thickenFinEquiv_val]
        simp
      have heq_f := (thickenFinEquiv ν hA).injective (Fin.ext (heq_z.trans hzk.symm))
      have h2eq : (0 : ℕ) = k.1 + 1 := congrArg (fun q ↦ q.2.1) heq_f
      omega
    rcases hmem with hm | hm | hm | hm
    · exact hlt_check x (Or.inl hx) ⟨0, by omega⟩ hm
    · exact hlt_check x (Or.inl hx) ⟨1, by omega⟩ hm
    · exact hlt_check (ν.val x) (Or.inr (by rwa [ν.apply_apply])) ⟨0, by omega⟩ hm
    · exact hlt_check (ν.val x) (Or.inr (by rwa [ν.apply_apply])) ⟨1, by omega⟩ hm
  have hsurj : ∀ z ∈ K, ∃ y : Fin (2 * m),
      finCongr hcast (thickenFinEquiv ν hA ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩) = z := by
    intro z hz
    rcases (thickenFinEquiv ν hA).surjective ((finCongr hcast).symm z) with ⟨⟨y, k⟩, hyk⟩
    have hzk : z = finCongr hcast (thickenFinEquiv ν hA ⟨y, k⟩) := by
      rw [hyk, Equiv.apply_symm_apply]
    by_cases hk0 : k.1 = 0
    · refine ⟨y, ?_⟩
      rw [hzk]; congr 2; exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr hk0.symm)
    · exfalso
      have hwt : thickenWeight ν A y = 3 := by
        have := k.2; dsimp [thickenWeight] at this ⊢; split_ifs at this ⊢ <;> omega
      have hy_mem : y ∈ A ∨ ν.val y ∈ A := by
        by_contra hn; simp [thickenWeight, hn] at hwt
      simp only [K, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
      apply hz; rw [Finset.mem_biUnion]
      have hocc_of : ∀ w ∈ A, HasOccurrence (TauCeti.PerfectMatching.congr (finCongr hcast)
          (thickenMatching ν hA)) pattern132
          (finCongr hcast (thickenFinEquiv ν hA ⟨w, ⟨0, thickenWeight_pos ν A w⟩⟩)).1
          (finCongr hcast (thickenFinEquiv ν hA
            ⟨ν.val w, ⟨0, thickenWeight_pos ν A (ν.val w)⟩⟩)).1 := fun w hw ↦
        hasOccurrence_congr_finCongr hcast (thickenMatching_hasOccurrence ν hA hw)
      have hzv : z.1 = (thickenFinEquiv ν hA ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩).1 + k.1 := by
        rw [hzk]; simp [thickenFinEquiv_val]
      have hk_lt : k.1 < 3 := hwt ▸ k.2
      rcases hy_mem with hyA | hnyA
      · refine ⟨_, Finset.mem_image.mpr ⟨y, hyA, rfl⟩, ?_⟩
        rw [mem_occInner132_iff (hocc_of y hyA)]
        rcases show k.1 = 1 ∨ k.1 = 2 by omega with hk1 | hk2
        · left; exact hzv.trans (by simp [hk1])
        · right; left; exact hzv.trans (by simp [hk2])
      · refine ⟨_, Finset.mem_image.mpr ⟨ν.val y, hnyA, rfl⟩, ?_⟩
        rw [mem_occInner132_iff (hocc_of (ν.val y) hnyA)]
        have hpp : ν.val (ν.val y) = y := ν.apply_apply y
        have heq_y0 : (thickenFinEquiv ν hA
            ⟨ν.val (ν.val y), ⟨0, thickenWeight_pos ν A _⟩⟩).1 =
            (thickenFinEquiv ν hA ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩).1 :=
          congrArg Fin.val (thickenFinEquiv_congr_fst ν hA hpp 0
            (thickenWeight_pos ν A _) (thickenWeight_pos ν A y))
        rcases show k.1 = 1 ∨ k.1 = 2 by omega with hk1 | hk2
        · right; right; left
          dsimp only; simp only [finCongr_apply, Fin.val_cast]
          rw [heq_y0]; exact hzv.trans (by simp [hk1])
        · right; right; right
          dsimp only; simp only [finCongr_apply, Fin.val_cast]
          rw [heq_y0]; exact hzv.trans (by simp [hk2])
  let e : Fin (2 * m) ≃o K :=
    { toFun := fun y ↦ ⟨finCongr hcast
        (thickenFinEquiv ν hA ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩), hinK y⟩
      invFun := fun z ↦ (hsurj z.1 z.2).choose
      left_inv := fun y ↦ by
        have hc := (hsurj _ (hinK y)).choose_spec
        have hc' := congrArg (fun u ↦
          (thickenFinEquiv ν hA).symm ((finCongr hcast).symm u)) hc
        simp only [Equiv.symm_apply_apply] at hc'
        exact congrArg Sigma.fst hc'
      right_inv := fun z ↦ Subtype.ext (hsurj z.1 z.2).choose_spec
      map_rel_iff' := fun {a b} ↦ by
        change (finCongr hcast _ ≤ finCongr hcast _) ↔ a ≤ b
        rw [← not_lt, ← not_lt]
        have : finCongr hcast (thickenFinEquiv ν hA ⟨b, ⟨0, thickenWeight_pos ν A b⟩⟩) <
            finCongr hcast (thickenFinEquiv ν hA ⟨a, ⟨0, thickenWeight_pos ν A a⟩⟩) ↔
            b < a := by
          rw [Fin.lt_def, finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast,
            ← Fin.lt_def, thickenFinEquiv_lt_iff]
          simp
        exact this.not }
  have hK : K.card = 2 * m := by
    calc K.card = Fintype.card K := (Fintype.card_coe K).symm
      _ = Fintype.card (Fin (2 * m)) := (Fintype.card_congr e.toEquiv).symm
      _ = 2 * m := Fintype.card_fin _
  refine ⟨hK, fun y ↦ ?_⟩
  exact (orderIso_fin_unique hK e y).symm

end Thickening132

end Papers.arxiv_2404_18802
