module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengning Zhang, "On the Elementary Proof
   of the Inverse Erd\H{o}s-Heilbronn Problem", arXiv:2408.13755,
   https://arxiv.org/abs/2408.13755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13755.Defs

import Mathlib.Tactic.Ring

/-!
# Small-Cardinality Inverse Erdős–Heilbronn Theorems over `ℤ`

This module proves the inverse Erdős–Heilbronn classification for critical pairs `(A, B)` of
finite subsets of `ℤ` with `#A ∈ {2, 3, 4}` from Section 3 of Shengning Zhang's paper
(`arXiv:2408.13755`), reusing `Finset.restrictedAdd` and `IsCriticalPair` from
`Papers.arxiv_2408_13755.Defs`, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_13755.eq_quad_sorted_of_card_eq_four`: sorted four-element decomposition
  `A = {a₁, a₂, a₃, a₄}` (`a₁ < a₂ < a₃ < a₄`) for `#A = 4`.
- `Papers.arxiv_2408_13755.sorted_quad_add_eq_of_four_term_form`: deduces `a₁ + a₄ = a₂ + a₃`
  when a sorted four-element subset `{a₁, a₂, a₃, a₄} ⊆ ℤ` has the form `{a, c, a + d, c + d}`.
- `Papers.arxiv_2408_13755.critical_pair_cover_max_min`: shows that for any critical pair
  `(A, B)` of nonempty subsets of `ℤ`, `Finset.restrictedAdd {A.max' hA} B` and
  `A.restrictedAdd {B.min' hB}` cover `A.restrictedAdd B`, with `A.max' hA ∈ B` and
  `B.min' hB ∈ A`.
- `Papers.arxiv_2408_13755.isCriticalPair_iff_eq_of_card_eq_two`: characterization of critical
  pairs `(A, B)` in `ℤ` when `#A = 2` (`IsCriticalPair A B ↔ A = B`).
- `Papers.arxiv_2408_13755.isCriticalPair_iff_eq_of_card_eq_three`: characterization of critical
  pairs `(A, B)` in `ℤ` when `#A = 3` (`IsCriticalPair A B ↔ A = B`).
- `Papers.arxiv_2408_13755.exists_four_term_form_comm_iff`,
  `Papers.arxiv_2408_13755.exists_four_term_form_iff_min_add_max`: four-term rewriting and
  minimum-plus-maximum balance characterizations for four-element subsets of `ℤ`.
- `Papers.arxiv_2408_13755.isCriticalPair_iff_of_card_eq_four`: characterization of critical
  pairs `(A, B)` in `ℤ` when `#A = 4` (`A = B` and `A = {a, c, a + d, c + d}`).
- `Papers.arxiv_2408_13755.example_three_isCriticalPair`: concrete positive and negative ground
  witness for Theorem 2 (`#A = 3`).

## Source correspondence

- Section 3, Theorem 1 (`main.tex`, lines 135–150): `isCriticalPair_iff_eq_of_card_eq_two`.
- Section 3, Theorem 2 (`main.tex`, lines 151–192): `isCriticalPair_iff_eq_of_card_eq_three`.
- Section 3, Theorem 3 (`main.tex`, lines 193–222): `isCriticalPair_iff_of_card_eq_four`,
  `exists_four_term_form_comm_iff`, and `exists_four_term_form_iff_min_add_max`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_13755

/-! ### Order, cardinality, and critical-pair covering helpers over `ℤ` -/

section Helpers

private lemma min_lt_max_of_two_le_card {A : Finset ℤ} (hA : 2 ≤ #A) (hne : A.Nonempty) :
    A.min' hne < A.max' hne := by
  by_contra! hge
  have hsub : A ⊆ {A.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr <| by
    have := A.min'_le x hx; have := A.le_max' x hx; omega
  have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  omega

private lemma eq_pair_sorted_of_card_eq_two {A : Finset ℤ} (hA : #A = 2) :
    ∃ a₁ a₂ : ℤ, a₁ < a₂ ∧ A = {a₁, a₂} := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a₁ := A.min' hne; let a₂ := A.max' hne
  have hlt : a₁ < a₂ := min_lt_max_of_two_le_card (by omega) hne
  have hsub : {a₁, a₂} ⊆ A := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact A.min'_mem hne
    · rw [Finset.mem_singleton.mp hx2]; exact A.max'_mem hne
  have hcard : #({a₁, a₂} : Finset ℤ) = 2 := Finset.card_pair (ne_of_lt hlt)
  exact ⟨a₁, a₂, hlt, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

private lemma eq_triple_sorted_of_card_eq_three {A : Finset ℤ} (hA : #A = 3) :
    ∃ a₁ a₂ a₃ : ℤ, a₁ < a₂ ∧ a₂ < a₃ ∧ A = {a₁, a₂, a₃} := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a₁ := A.min' hne; let a₃ := A.max' hne
  have h13 : a₁ < a₃ := min_lt_max_of_two_le_card (by omega) hne
  have hcard' : #((A.erase a₁).erase a₃) = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(ne_of_lt h13).symm, A.max'_mem hne⟩),
      Finset.card_erase_of_mem (A.min'_mem hne)]; omega
  obtain ⟨a₂, hA'⟩ := Finset.card_eq_one.mp hcard'
  have ha₂_e := Finset.mem_erase.mp (hA'.symm ▸ Finset.mem_singleton_self a₂)
  have ha₂_e1 := Finset.mem_erase.mp ha₂_e.2
  have h12 : a₁ < a₂ := lt_of_le_of_ne (A.min'_le a₂ ha₂_e1.2) ha₂_e1.1.symm
  have h23 : a₂ < a₃ := lt_of_le_of_ne (A.le_max' a₂ ha₂_e1.2) ha₂_e.1
  have hsub : {a₁, a₂, a₃} ⊆ A := fun x hx ↦ by
    rcases (by simpa using hx : x = a₁ ∨ x = a₂ ∨ x = a₃) with rfl | rfl | rfl
    exacts [A.min'_mem hne, ha₂_e1.2, A.max'_mem hne]
  have hcard : #({a₁, a₂, a₃} : Finset ℤ) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
  exact ⟨a₁, a₂, a₃, h12, h23, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

/-- Every four-element finite subset `A ⊆ ℤ` decomposes uniquely in strictly increasing order as
`{a₁, a₂, a₃, a₄}` with `a₁ < a₂ < a₃ < a₄`. -/
theorem eq_quad_sorted_of_card_eq_four {A : Finset ℤ} (hA : #A = 4) :
    ∃ a₁ a₂ a₃ a₄ : ℤ, a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ A = {a₁, a₂, a₃, a₄} := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a₁ := A.min' hne; let a₄ := A.max' hne
  have h14 : a₁ < a₄ := min_lt_max_of_two_le_card (by omega) hne
  have hcard' : #((A.erase a₁).erase a₄) = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(ne_of_lt h14).symm, A.max'_mem hne⟩),
      Finset.card_erase_of_mem (A.min'_mem hne)]; omega
  obtain ⟨a₂, a₃, h23, hA'⟩ := eq_pair_sorted_of_card_eq_two hcard'
  have ha₂_e := Finset.mem_erase.mp (hA'.symm ▸ Finset.mem_insert_self a₂ {a₃})
  have ha₃_e := Finset.mem_erase.mp
    (hA'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₃))
  have ha₂_e1 := Finset.mem_erase.mp ha₂_e.2; have ha₃_e1 := Finset.mem_erase.mp ha₃_e.2
  have h12 : a₁ < a₂ := lt_of_le_of_ne (A.min'_le a₂ ha₂_e1.2) ha₂_e1.1.symm
  have h34 : a₃ < a₄ := lt_of_le_of_ne (A.le_max' a₃ ha₃_e1.2) ha₃_e.1
  have hsub : {a₁, a₂, a₃, a₄} ⊆ A := fun x hx ↦ by
    rcases (by simpa using hx : x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄) with rfl | rfl | rfl | rfl
    exacts [A.min'_mem hne, ha₂_e1.2, ha₃_e1.2, A.max'_mem hne]
  have hcard : #({a₁, a₂, a₃, a₄} : Finset ℤ) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
  exact ⟨a₁, a₂, a₃, a₄, h12, h23, h34, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

private lemma eq_of_pair_eq_of_lt {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (h : ({x₁, x₂} : Finset ℤ) = {y₁, y₂}) : x₁ = y₁ ∧ x₂ = y₂ := by
  have hx1 : x₁ ∈ ({y₁, y₂} : Finset ℤ) := h ▸ Finset.mem_insert_self x₁ {x₂}
  have hy1 : y₁ ∈ ({x₁, x₂} : Finset ℤ) := h.symm ▸ Finset.mem_insert_self y₁ {y₂}
  have hx2 : x₂ ∈ ({y₁, y₂} : Finset ℤ) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1 hx2; omega

private lemma pairwise_ne_of_card_eq_four {α : Type*} [DecidableEq α] {a b c d : α}
    (h : #({a, b, c, d} : Finset α) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h3 : ∀ S : Finset α, #S ≤ 3 → S = {a, b, c, d} → False := fun S hle heq ↦ by
    rw [heq] at hle; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
  · exact h3 {a, c, d} Finset.card_le_three (by ext x; simp)
  · exact h3 {a, b, d} Finset.card_le_three (by ext x; simp; tauto)
  · exact h3 {a, b, c} Finset.card_le_three (by ext x; simp; tauto)
  · exact h3 {a, b, d} Finset.card_le_three (by ext x; simp)
  · exact h3 {a, b, c} Finset.card_le_three (by ext x; simp; tauto)
  · exact h3 {a, b, c} Finset.card_le_three (by ext x; simp)

private lemma min'_sorted_quad {a₁ a₂ a₃ a₄ : ℤ} (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄)
    (hne : ({a₁, a₂, a₃, a₄} : Finset ℤ).Nonempty) :
    ({a₁, a₂, a₃, a₄} : Finset ℤ).min' hne = a₁ := by
  rw [Finset.min'_eq_iff]; refine ⟨by simp, fun x hx ↦ ?_⟩
  rcases (by simpa using hx : x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄) with rfl | rfl | rfl | rfl <;>
    omega

private lemma max'_sorted_quad {a₁ a₂ a₃ a₄ : ℤ} (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄)
    (hne : ({a₁, a₂, a₃, a₄} : Finset ℤ).Nonempty) :
    ({a₁, a₂, a₃, a₄} : Finset ℤ).max' hne = a₄ := by
  rw [Finset.max'_eq_iff]; refine ⟨by simp, fun x hx ↦ ?_⟩
  rcases (by simpa using hx : x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄) with rfl | rfl | rfl | rfl <;>
    omega

private lemma sum_sorted_quad {a₁ a₂ a₃ a₄ : ℤ} (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄) :
    ∑ x ∈ ({a₁, a₂, a₃, a₄} : Finset ℤ), x = a₁ + a₂ + a₃ + a₄ := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  ring

private lemma notMem_restrictedAdd_singleton_left_of_lt {a : ℤ} {B : Finset ℤ} {z : ℤ}
    (hz : ∀ b ∈ B, z < a + b) : z ∉ Finset.restrictedAdd {a} B := fun hmem ↦ by
  rcases Finset.mem_restrictedAdd.mp hmem with ⟨x, hx, b, hb, _, heq⟩
  rw [Finset.mem_singleton] at hx; have := hz b hb; omega

private lemma notMem_restrictedAdd_singleton_left_of_gt {a : ℤ} {B : Finset ℤ} {z : ℤ}
    (hz : ∀ b ∈ B, a + b < z) : z ∉ Finset.restrictedAdd {a} B := fun hmem ↦ by
  rcases Finset.mem_restrictedAdd.mp hmem with ⟨x, hx, b, hb, _, heq⟩
  rw [Finset.mem_singleton] at hx; have := hz b hb; omega

private lemma card_insert_two_le_restrictedAdd {A B S : Finset ℤ} {x y : ℤ}
    (hxy : x ≠ y) (hx : x ∉ S) (hy : y ∉ S)
    (hx_in : x ∈ A.restrictedAdd B) (hy_in : y ∈ A.restrictedAdd B)
    (hS : S ⊆ A.restrictedAdd B) : #S + 2 ≤ #(A.restrictedAdd B) := by
  have hle := Finset.card_le_card (Finset.insert_subset hx_in (Finset.insert_subset hy_in hS))
  rwa [Finset.card_insert_of_notMem (by simp [hx, hxy]), Finset.card_insert_of_notMem hy] at hle

private lemma inter_restrictedAdd_max_min_card_le_one {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    #(Finset.restrictedAdd {A.max' hA} B ∩ A.restrictedAdd {B.min' hB}) ≤ 1 := by
  have hsub : Finset.restrictedAdd {A.max' hA} B ∩ A.restrictedAdd {B.min' hB} ⊆
      {A.max' hA + B.min' hB} := fun z hz ↦ by
    rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
    rcases Finset.mem_restrictedAdd.mp hz1 with ⟨a, ha, b, hb, _, hab⟩
    rcases Finset.mem_restrictedAdd.mp hz2 with ⟨a', ha', b', hb', _, ha'b'⟩
    rw [Finset.mem_singleton] at ha hb'; subst ha; subst hb'
    have := A.le_max' a' ha'; have := B.min'_le b hb; rw [Finset.mem_singleton]; omega
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

private lemma inter_restrictedAdd_min_max_card_le_one {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    #(Finset.restrictedAdd {A.min' hA} B ∩ A.restrictedAdd {B.max' hB}) ≤ 1 := by
  have hsub : Finset.restrictedAdd {A.min' hA} B ∩ A.restrictedAdd {B.max' hB} ⊆
      {A.min' hA + B.max' hB} := fun z hz ↦ by
    rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
    rcases Finset.mem_restrictedAdd.mp hz1 with ⟨a, ha, b, hb, _, hab⟩
    rcases Finset.mem_restrictedAdd.mp hz2 with ⟨a', ha', b', hb', _, ha'b'⟩
    rw [Finset.mem_singleton] at ha hb'; subst ha; subst hb'
    have := A.min'_le a' ha'; have := B.le_max' b hb; rw [Finset.mem_singleton]; omega
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

private lemma critical_pair_cover_of_inter_le_one {A B : Finset ℤ} {a b : ℤ}
    (ha : a ∈ A) (hb : b ∈ B) (hcrit : IsCriticalPair A B)
    (hinter : #(Finset.restrictedAdd {a} B ∩ A.restrictedAdd {b}) ≤ 1) :
    Finset.restrictedAdd {a} B ∪ A.restrictedAdd {b} = A.restrictedAdd B ∧ a ∈ B ∧ b ∈ A := by
  let P := Finset.restrictedAdd {a} B; let Q := A.restrictedAdd {b}
  have hP_sub : P ⊆ A.restrictedAdd B :=
    Finset.restrictedAdd_mono (Finset.singleton_subset_iff.mpr ha) Finset.Subset.rfl
  have hQ_sub : Q ⊆ A.restrictedAdd B :=
    Finset.restrictedAdd_mono Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hb)
  have hPQ_inter : #(P ∩ Q) ≤ 1 := hinter
  have hP_card : #B - 1 ≤ #P := by
    rw [card_restrictedAdd_singleton_left]; exact Finset.pred_card_le_card_erase
  have hQ_card : #A - 1 ≤ #Q := by
    rw [card_restrictedAdd_singleton_right]; exact Finset.pred_card_le_card_erase
  have hPQ_union_le : #(P ∪ Q) ≤ #(A.restrictedAdd B) :=
    Finset.card_le_card (Finset.union_subset hP_sub hQ_sub)
  have hPQ_id := Finset.card_union_add_card_inter P Q
  have hcrit_card := hcrit.card_restrictedAdd_eq
  have hA2 := hcrit.two_le_card_left; have hB2 := hcrit.two_le_card_right
  refine ⟨Finset.eq_of_subset_of_card_le (Finset.union_subset hP_sub hQ_sub) (by
    change #(A.restrictedAdd B) ≤ #(P ∪ Q); omega), ?_, ?_⟩
  · by_contra hnot
    have h := card_restrictedAdd_singleton_left_of_notMem hnot; change #P = #B at h; omega
  · by_contra hnot
    have h := card_restrictedAdd_singleton_right_of_notMem hnot; change #Q = #A at h; omega

/-- For any critical pair `(A, B)` of nonempty subsets of `ℤ`,
`Finset.restrictedAdd {A.max' hA} B` and `A.restrictedAdd {B.min' hB}` cover `A.restrictedAdd B`,
and in particular `A.max' hA ∈ B` and `B.min' hB ∈ A`. -/
theorem critical_pair_cover_max_min {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hcrit : IsCriticalPair A B) :
    Finset.restrictedAdd {A.max' hA} B ∪ A.restrictedAdd {B.min' hB} = A.restrictedAdd B ∧
      A.max' hA ∈ B ∧ B.min' hB ∈ A :=
  critical_pair_cover_of_inter_le_one (A.max'_mem hA) (B.min'_mem hB) hcrit
    (inter_restrictedAdd_max_min_card_le_one hA hB)

end Helpers

/-! ### Cases `2 ≤ #A ≤ 4` in `ℤ` -/

section SmallCardinalities

/-- Critical-pair characterization in `ℤ` when `#A = 2`: `(A, B)` is critical if and only if
`A = B`. -/
theorem isCriticalPair_iff_eq_of_card_eq_two {A B : Finset ℤ} (hA : #A = 2) :
    IsCriticalPair A B ↔ A = B := by
  constructor
  · intro hcrit
    obtain ⟨a₁, a₂, h12, rfl⟩ := eq_pair_sorted_of_card_eq_two hA
    have hB_ne : B.Nonempty := hcrit.nonempty_right
    have hB2 : 2 ≤ #B := hcrit.two_le_card_right
    let b₁ := B.min' hB_ne; let bₙ := B.max' hB_ne
    have hcard_sum : #(Finset.restrictedAdd {a₁, a₂} B) = #B - 1 := by
      have h := hcrit.card_restrictedAdd_eq; rw [hA] at h; omega
    have ha₂_eq : a₂ = bₙ := by
      by_contra hne
      have hS₁_card : #B - 1 ≤ #(Finset.restrictedAdd {a₁} B) := by
        rw [card_restrictedAdd_singleton_left]; exact Finset.pred_card_le_card_erase
      have hnotMem : a₂ + bₙ ∉ Finset.restrictedAdd {a₁} B :=
        notMem_restrictedAdd_singleton_left_of_gt fun b hb ↦ by have := B.le_max' b hb; omega
      have hle := Finset.card_le_card (Finset.insert_subset
        (Finset.mem_restrictedAdd.mpr ⟨a₂, by simp, bₙ, B.max'_mem hB_ne, hne, rfl⟩)
        (Finset.restrictedAdd_mono (by simp) Finset.Subset.rfl :
          Finset.restrictedAdd {a₁} B ⊆ Finset.restrictedAdd {a₁, a₂} B))
      rw [Finset.card_insert_of_notMem hnotMem] at hle; omega
    have ha₁_eq : a₁ = b₁ := by
      by_contra hne
      have hS₂_card : #B - 1 ≤ #(Finset.restrictedAdd {a₂} B) := by
        rw [card_restrictedAdd_singleton_left]; exact Finset.pred_card_le_card_erase
      have hnotMem : a₁ + b₁ ∉ Finset.restrictedAdd {a₂} B :=
        notMem_restrictedAdd_singleton_left_of_lt fun b hb ↦ by have := B.min'_le b hb; omega
      have hle := Finset.card_le_card (Finset.insert_subset
        (Finset.mem_restrictedAdd.mpr ⟨a₁, by simp, b₁, B.min'_mem hB_ne, hne, rfl⟩)
        (Finset.restrictedAdd_mono (by simp) Finset.Subset.rfl :
          Finset.restrictedAdd {a₂} B ⊆ Finset.restrictedAdd {a₁, a₂} B))
      rw [Finset.card_insert_of_notMem hnotMem] at hle; omega
    have ha₁_memB : a₁ ∈ B := ha₁_eq ▸ B.min'_mem hB_ne
    have ha₂_memB : a₂ ∈ B := ha₂_eq ▸ B.max'_mem hB_ne
    have hsub : {a₁, a₂} ⊆ B := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact ha₁_memB
      · rw [Finset.mem_singleton.mp hx2]; exact ha₂_memB
    by_cases hB_eq2 : #B = 2
    · exact Finset.eq_of_subset_of_card_le hsub (by rw [hA, hB_eq2])
    · have hB_erase_ne : (B.erase b₁).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (B.min'_mem hB_ne)]; omega)
      let b' := (B.erase b₁).min' hB_erase_ne
      have hb'_e := Finset.mem_erase.mp ((B.erase b₁).min'_mem hB_erase_ne)
      have hb'_lt_bₙ : b' < bₙ := by
        by_contra! hge
        have hBsub : B ⊆ {b₁, bₙ} := fun x hx ↦ by
          by_cases hx1 : x = b₁
          · simp [hx1]
          · have := (B.erase b₁).min'_le x (Finset.mem_erase.mpr ⟨hx1, hx⟩)
            have := B.le_max' x hx; simp [show x = bₙ by omega]
        have := (Finset.card_le_card hBsub).trans Finset.card_le_two; omega
      have hS₁_eq : Finset.restrictedAdd {a₁} B = Finset.restrictedAdd {a₁, a₂} B :=
        Finset.eq_of_subset_of_card_le (Finset.restrictedAdd_mono (by simp) Finset.Subset.rfl)
          (by rw [card_restrictedAdd_singleton_left_of_mem ha₁_memB, hcard_sum])
      have hS₂_eq : Finset.restrictedAdd {a₂} B = Finset.restrictedAdd {a₁, a₂} B :=
        Finset.eq_of_subset_of_card_le (Finset.restrictedAdd_mono (by simp) Finset.Subset.rfl)
          (by rw [card_restrictedAdd_singleton_left_of_mem ha₂_memB, hcard_sum])
      have hmem2 : a₁ + b' ∈ Finset.restrictedAdd {a₂} B := by
        rw [hS₂_eq, ← hS₁_eq]
        exact Finset.mem_restrictedAdd.mpr ⟨a₁, Finset.mem_singleton_self _, b', hb'_e.2,
          by have := hb'_e.1; omega, rfl⟩
      rcases Finset.mem_restrictedAdd.mp hmem2 with ⟨x, hx, y, hy, _, heq⟩
      rw [Finset.mem_singleton] at hx; subst hx
      have hy_not : y ∉ B.erase b₁ := fun hm ↦
        not_lt_of_ge ((B.erase b₁).min'_le y hm) (by omega)
      have hy_eq : y = b₁ := by by_contra hne; exact hy_not (Finset.mem_erase.mpr ⟨hne, hy⟩)
      omega
  · rintro rfl
    obtain ⟨a₁, a₂, h12, rfl⟩ := eq_pair_sorted_of_card_eq_two hA
    have hsum : Finset.restrictedAdd {a₁, a₂} {a₁, a₂} = {a₁ + a₂} := by
      ext x; simp only [Finset.mem_restrictedAdd, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl | rfl, v, rfl | rfl, hne, rfl⟩ <;> first | exact absurd rfl hne | omega
      · rintro rfl; exact ⟨a₁, Or.inl rfl, a₂, Or.inr rfl, ne_of_lt h12, rfl⟩
    rw [isCriticalPair_iff, hsum, Finset.card_singleton, Finset.card_pair (ne_of_lt h12)]; omega

/-- Critical-pair characterization in `ℤ` when `#A = 3`: `(A, B)` is critical if and only if
`A = B`. -/
theorem isCriticalPair_iff_eq_of_card_eq_three {A B : Finset ℤ} (hA : #A = 3) :
    IsCriticalPair A B ↔ A = B := by
  constructor
  · intro hcrit
    have hB2 : 2 ≤ #B := hcrit.two_le_card_right
    have hB3 : 3 ≤ #B := by
      by_contra! hlt
      have hB_eq2 : #B = 2 := by omega
      have hBA : B = A := (isCriticalPair_iff_eq_of_card_eq_two hB_eq2).mp hcrit.symm
      rw [hBA, hA] at hB_eq2; omega
    obtain ⟨a₁, a₂, a₃, h12, h23, rfl⟩ := eq_triple_sorted_of_card_eq_three hA
    have hB_ne : B.Nonempty := hcrit.nonempty_right
    let b₁ := B.min' hB_ne; let bₙ := B.max' hB_ne
    have hcard_sum : #(Finset.restrictedAdd {a₁, a₂, a₃} B) = #B := by
      have h := hcrit.card_restrictedAdd_eq; rw [hA] at h; omega
    have ha₁_mem : a₁ ∈ B := by
      by_contra hnot
      have hS₁ : Finset.restrictedAdd {a₁} B = Finset.restrictedAdd {a₁, a₂, a₃} B :=
        Finset.eq_of_subset_of_card_le (Finset.restrictedAdd_mono (by simp) Finset.Subset.rfl)
          (by rw [card_restrictedAdd_singleton_left_of_notMem hnot, hcard_sum])
      have hex : ∃ a' ∈ ({a₁, a₂, a₃} : Finset ℤ), a₁ < a' ∧ a' ≠ bₙ :=
        if h2 : a₂ = bₙ then ⟨a₃, by simp, by omega, by omega⟩ else ⟨a₂, by simp, h12, h2⟩
      rcases hex with ⟨a', ha', _, hne_bn⟩
      have hmem : a' + bₙ ∈ Finset.restrictedAdd {a₁} B := by
        rw [hS₁]; exact Finset.mem_restrictedAdd.mpr ⟨a', ha', bₙ, B.max'_mem hB_ne, hne_bn, rfl⟩
      rcases Finset.mem_restrictedAdd.mp hmem with ⟨x, hx, b, hb, _, heq⟩
      rw [Finset.mem_singleton] at hx; have := B.le_max' b hb; omega
    have ha₃_mem : a₃ ∈ B := by
      by_contra hnot
      have hS₃ : Finset.restrictedAdd {a₃} B = Finset.restrictedAdd {a₁, a₂, a₃} B :=
        Finset.eq_of_subset_of_card_le (Finset.restrictedAdd_mono (by simp) Finset.Subset.rfl)
          (by rw [card_restrictedAdd_singleton_left_of_notMem hnot, hcard_sum])
      have hex : ∃ a' ∈ ({a₁, a₂, a₃} : Finset ℤ), a' < a₃ ∧ a' ≠ b₁ :=
        if h2 : a₂ = b₁ then ⟨a₁, by simp, by omega, by omega⟩ else ⟨a₂, by simp, h23, h2⟩
      rcases hex with ⟨a', ha', _, hne_b1⟩
      have hmem : a' + b₁ ∈ Finset.restrictedAdd {a₃} B := by
        rw [hS₃]; exact Finset.mem_restrictedAdd.mpr ⟨a', ha', b₁, B.min'_mem hB_ne, hne_b1, rfl⟩
      rcases Finset.mem_restrictedAdd.mp hmem with ⟨x, hx, b, hb, _, heq⟩
      rw [Finset.mem_singleton] at hx; have := B.min'_le b hb; omega
    have ha₁_eq : a₁ = b₁ := by
      by_contra hne
      have hb₁_lt : b₁ < a₁ := lt_of_le_of_ne (B.min'_le a₁ ha₁_mem) (Ne.symm hne)
      have hS₃_card : #(Finset.restrictedAdd {a₃} B) = #B - 1 :=
        card_restrictedAdd_singleton_left_of_mem ha₃_mem
      have hle := card_insert_two_le_restrictedAdd (A := {a₁, a₂, a₃})
        (S := Finset.restrictedAdd {a₃} B) (x := a₁ + b₁) (y := a₂ + b₁) (by omega)
        (notMem_restrictedAdd_singleton_left_of_lt fun b hb ↦ by have := B.min'_le b hb; omega)
        (notMem_restrictedAdd_singleton_left_of_lt fun b hb ↦ by have := B.min'_le b hb; omega)
        (Finset.mem_restrictedAdd.mpr ⟨a₁, by simp, b₁, B.min'_mem hB_ne, by omega, rfl⟩)
        (Finset.mem_restrictedAdd.mpr ⟨a₂, by simp, b₁, B.min'_mem hB_ne, by omega, rfl⟩)
        (Finset.restrictedAdd_mono (by simp) Finset.Subset.rfl)
      omega
    have ha₃_eq : a₃ = bₙ := by
      by_contra hne
      have hbn_gt : a₃ < bₙ := lt_of_le_of_ne (B.le_max' a₃ ha₃_mem) hne
      have hS₁_card : #(Finset.restrictedAdd {a₁} B) = #B - 1 :=
        card_restrictedAdd_singleton_left_of_mem ha₁_mem
      have hle := card_insert_two_le_restrictedAdd (A := {a₁, a₂, a₃})
        (S := Finset.restrictedAdd {a₁} B) (x := a₂ + bₙ) (y := a₃ + bₙ) (by omega)
        (notMem_restrictedAdd_singleton_left_of_gt fun b hb ↦ by have := B.le_max' b hb; omega)
        (notMem_restrictedAdd_singleton_left_of_gt fun b hb ↦ by have := B.le_max' b hb; omega)
        (Finset.mem_restrictedAdd.mpr ⟨a₂, by simp, bₙ, B.max'_mem hB_ne, by omega, rfl⟩)
        (Finset.mem_restrictedAdd.mpr ⟨a₃, by simp, bₙ, B.max'_mem hB_ne, by omega, rfl⟩)
        (Finset.restrictedAdd_mono (by simp) Finset.Subset.rfl)
      omega
    have hB_sub : B ⊆ {a₁, a₂, a₃} := fun b hb ↦ by
      by_cases hb1 : b = b₁
      · simp [hb1, ← ha₁_eq]
      · by_cases hbn : b = bₙ
        · simp [hbn, ← ha₃_eq]
        · have hlt1 : a₁ < b := lt_of_le_of_ne (ha₁_eq ▸ B.min'_le b hb) (by omega)
          have hlt3 : b < a₃ := lt_of_le_of_ne (ha₃_eq ▸ B.le_max' b hb) (by omega)
          have hb_eq : b = a₂ := by
            by_contra hne
            have hS₁_card : #(Finset.restrictedAdd {a₁} B) = #B - 1 :=
              card_restrictedAdd_singleton_left_of_mem ha₁_mem
            have hle := card_insert_two_le_restrictedAdd (A := {a₁, a₂, a₃})
              (S := Finset.restrictedAdd {a₁} B) (x := a₃ + b) (y := a₂ + bₙ) (by omega)
              (notMem_restrictedAdd_singleton_left_of_gt fun y hy ↦ by
                have := B.le_max' y hy; omega)
              (notMem_restrictedAdd_singleton_left_of_gt fun y hy ↦ by
                have := B.le_max' y hy; omega)
              (Finset.mem_restrictedAdd.mpr ⟨a₃, by simp, b, hb, by omega, rfl⟩)
              (Finset.mem_restrictedAdd.mpr ⟨a₂, by simp, bₙ, B.max'_mem hB_ne, by omega, rfl⟩)
              (Finset.restrictedAdd_mono (by simp) Finset.Subset.rfl)
            omega
          simp [hb_eq]
    exact (Finset.eq_of_subset_of_card_le hB_sub (by rw [hA]; exact hB3)).symm
  · rintro rfl
    obtain ⟨a₁, a₂, a₃, h12, h23, rfl⟩ := eq_triple_sorted_of_card_eq_three hA
    have hsum :
        Finset.restrictedAdd {a₁, a₂, a₃} {a₁, a₂, a₃} = {a₁ + a₂, a₁ + a₃, a₂ + a₃} := by
      ext x; simp only [Finset.mem_restrictedAdd, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, hu, v, hv, hne, rfl⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨a₁, Or.inl rfl, a₂, Or.inr (Or.inl rfl), ne_of_lt h12, rfl⟩
        · exact ⟨a₁, Or.inl rfl, a₃, Or.inr (Or.inr rfl), by omega, rfl⟩
        · exact ⟨a₂, Or.inr (Or.inl rfl), a₃, Or.inr (Or.inr rfl), ne_of_lt h23, rfl⟩
    have hcard_sum : #({a₁ + a₂, a₁ + a₃, a₂ + a₃} : Finset ℤ) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    rw [isCriticalPair_iff, hsum, hcard_sum, hA]; omega

/-- Rewriting equivalence between the two orderings `{a, c, a + d, c + d}` and
`{a, a + d, c, c + d}` of a four-element additive rectangle. -/
theorem exists_four_term_form_comm_iff {G : Type*} [DecidableEq G] [Add G] {A : Finset G} :
    (∃ a c d : G, A = {a, c, a + d, c + d}) ↔ (∃ a c d : G, A = {a, a + d, c, c + d}) := by
  constructor <;> rintro ⟨a, c, d, rfl⟩ <;> refine ⟨a, c, d, ?_⟩ <;>
    ext x <;> simp [or_left_comm]

/-- A four-element subset `A ⊆ ℤ` has the form `{a, c, a + d, c + d}` if and only if twice the sum
of its minimum and maximum equals the sum of all its elements. -/
theorem exists_four_term_form_iff_min_add_max {A : Finset ℤ} (hA : #A = 4) :
    (∃ a c d : ℤ, A = {a, c, a + d, c + d}) ↔
      2 * (A.min' (Finset.card_pos.mp (by omega)) + A.max' (Finset.card_pos.mp (by omega))) =
        ∑ x ∈ A, x := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  constructor
  · rintro ⟨a, c, d, rfl⟩
    have hdistinct := pairwise_ne_of_card_eq_four hA
    have hsum : ∑ x ∈ ({a, c, a + d, c + d} : Finset ℤ), x = 2 * (a + c + d) := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      ring
    have hmin : ({a, c, a + d, c + d} : Finset ℤ).min' hne = min a c + min 0 d := by
      rw [Finset.min'_eq_iff]; refine ⟨?_, fun x hx ↦ ?_⟩
      · rcases min_cases a c with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases min_cases 0 d with ⟨h2, _⟩ | ⟨h2, _⟩ <;> simp [h1, h2]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega
    have hmax : ({a, c, a + d, c + d} : Finset ℤ).max' hne = max a c + max 0 d := by
      rw [Finset.max'_eq_iff]; refine ⟨?_, fun x hx ↦ ?_⟩
      · rcases max_cases a c with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases max_cases 0 d with ⟨h2, _⟩ | ⟨h2, _⟩ <;> simp [h1, h2]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega
    rw [hsum, hmin, hmax]; omega
  · intro hbal
    obtain ⟨a₁, a₂, a₃, a₄, h12, h23, h34, rfl⟩ := eq_quad_sorted_of_card_eq_four hA
    rw [min'_sorted_quad h12 h23 h34, max'_sorted_quad h12 h23 h34,
      sum_sorted_quad h12 h23 h34] at hbal
    refine ⟨a₁, a₂, a₃ - a₁, ?_⟩
    rw [show a₁ + (a₃ - a₁) = a₃ by omega, show a₂ + (a₃ - a₁) = a₄ by omega]

/-- If a sorted four-element subset `{a₁, a₂, a₃, a₄} ⊆ ℤ` (`a₁ < a₂ < a₃ < a₄`) has the four-term
form `{a, c, a + d, c + d}`, then `a₁ + a₄ = a₂ + a₃`. -/
theorem sorted_quad_add_eq_of_four_term_form {a₁ a₂ a₃ a₄ : ℤ}
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄)
    (hform : ∃ a c d : ℤ, ({a₁, a₂, a₃, a₄} : Finset ℤ) = {a, c, a + d, c + d}) :
    a₁ + a₄ = a₂ + a₃ := by
  have hcard : #({a₁, a₂, a₃, a₄} : Finset ℤ) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
  have hbal := (exists_four_term_form_iff_min_add_max hcard).mp hform
  rw [min'_sorted_quad h12 h23 h34, max'_sorted_quad h12 h23 h34,
    sum_sorted_quad h12 h23 h34] at hbal
  omega

/-- Critical-pair characterization in `ℤ` when `#A = 4`: `(A, B)` is critical if and only if
`A = B` and `A` has the four-term form `{a, c, a + d, c + d}`. -/
theorem isCriticalPair_iff_of_card_eq_four {A B : Finset ℤ} (hA : #A = 4) :
    IsCriticalPair A B ↔ A = B ∧ ∃ a c d : ℤ, A = {a, c, a + d, c + d} := by
  constructor
  · intro hcrit
    have hA_ne := hcrit.nonempty_left; have hB_ne := hcrit.nonempty_right
    obtain ⟨a₁, a₂, a₃, a₄, h12, h23, h34, hA_eq⟩ := eq_quad_sorted_of_card_eq_four hA
    have ha₁_min : A.min' hA_ne = a₁ := by subst hA_eq; exact min'_sorted_quad h12 h23 h34 hA_ne
    have ha₄_max : A.max' hA_ne = a₄ := by subst hA_eq; exact max'_sorted_quad h12 h23 h34 hA_ne
    let b₁ := B.min' hB_ne; let bₙ := B.max' hB_ne
    obtain ⟨hPQ₁_eq, ha₄_memB, hb₁_memA⟩ := critical_pair_cover_max_min hA_ne hB_ne hcrit
    obtain ⟨hPQ₂_eq, ha₁_memB, hbₙ_memA⟩ := critical_pair_cover_of_inter_le_one
      (A.min'_mem hA_ne) (B.max'_mem hB_ne) hcrit
      (inter_restrictedAdd_min_max_card_le_one hA_ne hB_ne)
    rw [ha₄_max] at hPQ₁_eq ha₄_memB; rw [ha₁_min] at hPQ₂_eq ha₁_memB
    have ha₁_eq : a₁ = b₁ := le_antisymm (ha₁_min ▸ A.min'_le b₁ hb₁_memA) (B.min'_le a₁ ha₁_memB)
    have ha₄_eq : a₄ = bₙ := le_antisymm (B.le_max' a₄ ha₄_memB) (ha₄_max ▸ A.le_max' bₙ hbₙ_memA)
    let Slt := (A.restrictedAdd B).filter (· < a₁ + a₄)
    have hSlt_left : Slt = {a₁ + a₂, a₁ + a₃} := by
      rw [show Slt = (Finset.restrictedAdd {a₄} B ∪ A.restrictedAdd {b₁}).filter (· < a₁ + a₄) by
        rw [hPQ₁_eq]]
      ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_restrictedAdd,
        Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨⟨u, rfl, b, hb, _, rfl⟩ | ⟨a, ha, v, rfl, hne, rfl⟩, hlt⟩
        · have := B.min'_le b hb; omega
        · rw [hA_eq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          exacts [absurd ha₁_eq hne, Or.inl (by omega), Or.inr (by omega), by omega]
      · rintro (rfl | rfl)
        · exact ⟨Or.inr ⟨a₂, by rw [hA_eq]; simp, b₁, rfl, by omega, by omega⟩, by omega⟩
        · exact ⟨Or.inr ⟨a₃, by rw [hA_eq]; simp, b₁, rfl, by omega, by omega⟩, by omega⟩
    have hSlt_right : Slt = ((B.erase b₁).erase bₙ).image (a₁ + ·) := by
      rw [show Slt = (Finset.restrictedAdd {a₁} B ∪ A.restrictedAdd {bₙ}).filter (· < a₁ + a₄) by
        rw [hPQ₂_eq]]
      ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_restrictedAdd,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨u, rfl, b, hb, hne, rfl⟩ | ⟨a, ha, v, rfl, _, rfl⟩, hlt⟩
        · have := B.le_max' b hb; exact ⟨b, ⟨by omega, by omega, hb⟩, rfl⟩
        · have := ha₁_min ▸ A.min'_le a ha; omega
      · rintro ⟨b, ⟨hb_bn, _, hb⟩, rfl⟩
        have := lt_of_le_of_ne (B.le_max' b hb) hb_bn
        exact ⟨Or.inl ⟨a₁, rfl, b, hb, by omega, rfl⟩, by omega⟩
    have hB_mid_card : #((B.erase b₁).erase bₙ) = 2 := by
      have h1 : #Slt = 2 := by rw [hSlt_left, Finset.card_pair (by omega)]
      have h2 : #Slt = #((B.erase b₁).erase bₙ) := by
        rw [hSlt_right, Finset.card_image_of_injective _ (add_right_injective a₁)]
      omega
    obtain ⟨b₂, b₃, hb23, hB_mid⟩ := eq_pair_sorted_of_card_eq_two hB_mid_card
    have ha₂_eq : a₂ = b₂ ∧ a₃ = b₃ := by
      have himg : ({a₁ + a₂, a₁ + a₃} : Finset ℤ) = {a₁ + b₂, a₁ + b₃} := by
        rw [← hSlt_left, hSlt_right, hB_mid, Finset.image_insert, Finset.image_singleton]
      have := eq_of_pair_eq_of_lt (by omega) (by omega) himg; omega
    have hAB : A = B := by
      have hb_ne1 : bₙ ≠ b₁ := by omega
      have hB_eq : B = insert b₁ (insert bₙ ((B.erase b₁).erase bₙ)) := by
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hb_ne1, B.max'_mem hB_ne⟩),
          Finset.insert_erase (B.min'_mem hB_ne)]
      rw [hA_eq, hB_eq, hB_mid, ← ha₁_eq, ← ha₄_eq, ← ha₂_eq.1, ← ha₂_eq.2]
      ext x; simp [or_comm, or_left_comm]
    refine ⟨hAB, a₁, a₂, a₃ - a₁, ?_⟩
    have hmem23 : a₂ + a₃ ∈ A.restrictedAdd B := Finset.mem_restrictedAdd.mpr
      ⟨a₂, by rw [hA_eq]; simp, a₃, by rw [← hAB, hA_eq]; simp, ne_of_lt h23, rfl⟩
    rw [← hPQ₁_eq] at hmem23
    have hbal : a₂ + a₃ = a₁ + a₄ := by
      rcases Finset.mem_union.mp hmem23 with hP | hQ
      · rcases Finset.mem_restrictedAdd.mp hP with ⟨u, hu, b, hb, _, heq⟩
        rw [Finset.mem_singleton] at hu; rw [← hAB, hA_eq] at hb
        rcases (by simpa using hb : b = a₁ ∨ b = a₂ ∨ b = a₃ ∨ b = a₄) with
          rfl | rfl | rfl | rfl <;> omega
      · rcases Finset.mem_restrictedAdd.mp hQ with ⟨a, ha, v, hv, _, heq⟩
        rw [Finset.mem_singleton] at hv; rw [hA_eq] at ha
        rcases (by simpa using ha : a = a₁ ∨ a = a₂ ∨ a = a₃ ∨ a = a₄) with
          rfl | rfl | rfl | rfl <;> omega
    rw [hA_eq, show a₁ + (a₃ - a₁) = a₃ by omega, show a₂ + (a₃ - a₁) = a₄ by omega]
  · rintro ⟨rfl, a, c, d, rfl⟩
    have hdistinct := pairwise_ne_of_card_eq_four hA
    have hsum : Finset.restrictedAdd {a, c, a + d, c + d} {a, c, a + d, c + d} =
        {a + c, 2 * a + d, a + c + d, 2 * c + d, a + c + 2 * d} := by
      ext x; simp only [Finset.mem_restrictedAdd, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, hu, v, hv, hne, rfl⟩
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hne | omega
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨a, Or.inl rfl, c, Or.inr (Or.inl rfl), hdistinct.1, rfl⟩
        · exact ⟨a, Or.inl rfl, a + d, Or.inr (Or.inr (Or.inl rfl)), hdistinct.2.1, by ring⟩
        · exact ⟨a, Or.inl rfl, c + d, Or.inr (Or.inr (Or.inr rfl)), hdistinct.2.2.1, by ring⟩
        · exact ⟨c, Or.inr (Or.inl rfl), c + d, Or.inr (Or.inr (Or.inr rfl)),
            hdistinct.2.2.2.2.1, by ring⟩
        · exact ⟨a + d, Or.inr (Or.inr (Or.inl rfl)), c + d, Or.inr (Or.inr (Or.inr rfl)),
            hdistinct.2.2.2.2.2, by ring⟩
    have hcard_sum :
        #({a + c, 2 * a + d, a + c + d, 2 * c + d, a + c + 2 * d} : Finset ℤ) = 5 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    rw [isCriticalPair_iff, hsum, hcard_sum, hA]; omega

end SmallCardinalities

/-! ### Concrete ground witness for `#A = 3` -/

section Witnesses

/-- Concrete witness for Theorem 2: `{0, 1, 4} ⊆ ℤ` has cardinality `3` and forms a critical pair
with itself, whereas `({0, 1, 4}, {0, 1, 5})` is not a critical pair. -/
theorem example_three_isCriticalPair :
    IsCriticalPair ({0, 1, 4} : Finset ℤ) {0, 1, 4} ∧
      ¬ IsCriticalPair ({0, 1, 4} : Finset ℤ) {0, 1, 5} := by
  have hcard : #({0, 1, 4} : Finset ℤ) = 3 := by decide
  refine ⟨(isCriticalPair_iff_eq_of_card_eq_three hcard).mpr rfl, ?_⟩
  rw [isCriticalPair_iff_eq_of_card_eq_three hcard]
  decide

end Witnesses

end Papers.arxiv_2408_13755
