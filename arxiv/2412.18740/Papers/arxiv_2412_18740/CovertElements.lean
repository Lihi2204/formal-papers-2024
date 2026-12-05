module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory H. Colbert, "Chain Conditions and
   Optimal Elements in Generalized Union-Closed Families of Sets", arXiv:2412.18740,
   https://arxiv.org/abs/2412.18740, DOI: https://doi.org/10.1007/s11083-025-09717-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18740.Basic

/-!
# Covert Elements and Basis Sets

This module formalizes Section 3.3 of Cory H. Colbert, *Chain Conditions and Optimal Elements in
Generalized Union-Closed Families of Sets* (`arXiv:2412.18740`).

We formalize the six-set union-closed example `Papers.arxiv_2412_18740.covertFourExampleFamily`
on `Fin 4` exhibiting a covert (and hence abundant) element without its singleton belonging to the
family, prove that under `WellFoundedLT` on $(\mathcal{F}, \subseteq)$ union-closure reduces the
covertness / abundance test $A \cup \{x\} \in \mathcal{F}$ to the inclusion-minimal elements of
$\mathcal{F}_x^c$, show that inclusion-minimal members of $\mathcal{F}$ are basis sets (and exist
below every member under `WellFoundedLT`), and analyze the infinite-subset family
`Papers.arxiv_2412_18740.infiniteNatFamily` on `ℕ`, which has no basis sets and fails
`WellFoundedLT`, yet has every element covert, abundant, and optimal via an explicit bijection
`avoidingSubfamily infiniteNatFamily x ≃ containingSubfamily infiniteNatFamily x` and an antichain
neighborhood collection `containingSubfamilies infiniteNatFamily`.

## Main declarations

- `Papers.arxiv_2412_18740.covertFourExampleFamily`,
  `Papers.arxiv_2412_18740.isNontrivialFamily_covertFourExampleFamily`,
  `Papers.arxiv_2412_18740.isUnionClosed_covertFourExampleFamily`,
  `Papers.arxiv_2412_18740.singleton_two_notMem_covertFourExampleFamily`,
  `Papers.arxiv_2412_18740.minimal_avoidingSubfamily_covertFourExampleFamily_two`,
  `Papers.arxiv_2412_18740.isCovert_covertFourExampleFamily`,
  `Papers.arxiv_2412_18740.isAbundant_covertFourExampleFamily`: six-set family on `Fin 4`
  showing element `2` is covert and abundant while `{2}` is absent.
- `Papers.arxiv_2412_18740.exists_minimal_avoidingSubfamily_union_singleton_notMem`,
  `Papers.arxiv_2412_18740.isAbundant_of_forall_minimal_avoidingSubfamily_union_singleton_mem`,
  `Papers.arxiv_2412_18740.isCovert_of_forall_minimal_avoidingSubfamily_union_singleton_mem`:
  minimal-element reduction for covert and abundant elements in union-closed DCC families.
- `Papers.arxiv_2412_18740.isBasisSet_of_minimal`,
  `Papers.arxiv_2412_18740.exists_minimal_and_isBasisSet_subset_of_wellFoundedLT`: minimal
  members are basis sets and exist below every member under `WellFoundedLT`.
- `Papers.arxiv_2412_18740.infiniteNatFamily`,
  `Papers.arxiv_2412_18740.isNontrivialFamily_infiniteNatFamily`,
  `Papers.arxiv_2412_18740.isUnionClosed_infiniteNatFamily`,
  `Papers.arxiv_2412_18740.not_isBasisSet_infiniteNatFamily`,
  `Papers.arxiv_2412_18740.not_wellFoundedLT_infiniteNatFamily`,
  `Papers.arxiv_2412_18740.avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily`,
  `Papers.arxiv_2412_18740.isCovert_infiniteNatFamily`,
  `Papers.arxiv_2412_18740.isAbundant_infiniteNatFamily`,
  `Papers.arxiv_2412_18740.isOptimal_infiniteNatFamily`,
  `Papers.arxiv_2412_18740.containingSubfamilies_antichain_infiniteNatFamily`: infinite-subset
  family on `ℕ` without basis sets or DCC where every element is covert, abundant, and optimal.

## Source correspondence

- `ManuscriptOrder-3.tex`, Section 3.3, Example
  `\label{covertElementEx}` (lines 239–260): `covertFourExampleFamily`,
  `covertFourExampleFamily_def`, `mem_covertFourExampleFamily`,
  `isNontrivialFamily_covertFourExampleFamily`, `isUnionClosed_covertFourExampleFamily`,
  `singleton_two_notMem_covertFourExampleFamily`,
  `minimal_avoidingSubfamily_covertFourExampleFamily_two`, `isCovert_covertFourExampleFamily`,
  `isAbundant_covertFourExampleFamily`.
- Section 3.3, Lemma `\label{minimal}` / `\label{nice1}` (lines 261–267):
  `exists_minimal_avoidingSubfamily_union_singleton_notMem`,
  `isAbundant_of_forall_minimal_avoidingSubfamily_union_singleton_mem`,
  `isCovert_of_forall_minimal_avoidingSubfamily_union_singleton_mem`.
- Section 3.3, Example `\label{basisSetExample}` (lines 270–272): `isBasisSet_of_minimal`,
  `exists_minimal_and_isBasisSet_subset_of_wellFoundedLT`, `infiniteNatFamily`,
  `infiniteNatFamily_def`, `mem_infiniteNatFamily`, `isNontrivialFamily_infiniteNatFamily`,
  `isUnionClosed_infiniteNatFamily`, `not_isBasisSet_infiniteNatFamily`,
  `not_wellFoundedLT_infiniteNatFamily`,
  `avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily`,
  `coe_avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily_apply`,
  `coe_avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily_symm_apply`,
  `isCovert_infiniteNatFamily`, `isAbundant_infiniteNatFamily`,
  `containingSubfamilies_antichain_infiniteNatFamily`,
  `isAntichain_containingSubfamilies_infiniteNatFamily`, `isOptimal_infiniteNatFamily`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2412_18740

open Set Order

section CovertElementExample

/-- The six-set union-closed family on `Fin 4` witnessing a covert element `2` whose singleton
`{2}` does not belong to the family. -/
def covertFourExampleFamily : Set (Set (Fin 4)) :=
  {{0, 1}, {1, 3}, {0, 1, 2}, {0, 1, 3}, {1, 2, 3}, {0, 1, 2, 3}}

theorem covertFourExampleFamily_def :
    covertFourExampleFamily =
      {{0, 1}, {1, 3}, {0, 1, 2}, {0, 1, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by
  rfl

@[simp, grind =]
theorem mem_covertFourExampleFamily {A : Set (Fin 4)} :
    A ∈ covertFourExampleFamily ↔
      A = {0, 1} ∨ A = {1, 3} ∨ A = {0, 1, 2} ∨ A = {0, 1, 3} ∨
        A = {1, 2, 3} ∨ A = {0, 1, 2, 3} := by
  simp only [covertFourExampleFamily_def, mem_insert_iff, mem_singleton_iff]

private lemma fin4_set_ext {A B : Set (Fin 4)}
    (h0 : (0 : Fin 4) ∈ A ↔ (0 : Fin 4) ∈ B) (h1 : (1 : Fin 4) ∈ A ↔ (1 : Fin 4) ∈ B)
    (h2 : (2 : Fin 4) ∈ A ↔ (2 : Fin 4) ∈ B) (h3 : (3 : Fin 4) ∈ A ↔ (3 : Fin 4) ∈ B) :
    A = B := by
  ext x
  match x with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

private lemma mem_covertFourExampleFamily_iff {A : Set (Fin 4)} :
    A ∈ covertFourExampleFamily ↔ (1 : Fin 4) ∈ A ∧ A ≠ {1} ∧ A ≠ {1, 2} := by
  rw [mem_covertFourExampleFamily]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨by simp, ?_, ?_⟩ <;> intro h
      · have : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := h ▸ by simp
        simp at this
      · have : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ by simp
        simp at this
    · refine ⟨by simp, ?_, ?_⟩ <;> intro h
      · have : (3 : Fin 4) ∈ ({1} : Set (Fin 4)) := h ▸ by simp
        simp at this
      · have : (3 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ by simp
        simp at this
    · refine ⟨by simp, ?_, ?_⟩ <;> intro h
      · have : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := h ▸ by simp
        simp at this
      · have : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ by simp
        simp at this
    · refine ⟨by simp, ?_, ?_⟩ <;> intro h
      · have : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := h ▸ by simp
        simp at this
      · have : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ by simp
        simp at this
    · refine ⟨by simp, ?_, ?_⟩ <;> intro h
      · have : (3 : Fin 4) ∈ ({1} : Set (Fin 4)) := h ▸ by simp
        simp at this
      · have : (3 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ by simp
        simp at this
    · refine ⟨by simp, ?_, ?_⟩ <;> intro h
      · have : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := h ▸ by simp
        simp at this
      · have : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ by simp
        simp at this
  · rintro ⟨h1, hne1, hne12⟩
    by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h2 : (2 : Fin 4) ∈ A <;>
      by_cases h3 : (3 : Fin 4) ∈ A
    · right; right; right; right; right
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, h1, h2, h3]
    · right; right; left
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, h1, h2, h3]
    · right; right; right; left
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, h1, h2, h3]
    · left
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, h1, h2, h3]
    · right; right; right; right; left
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, h1, h2, h3]
    · exfalso; apply hne12
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, h1, h2, h3]
    · right; left
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, h1, h2, h3]
    · exfalso; apply hne1
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, h1, h2, h3]

/-- The six-set family `covertFourExampleFamily` is nontrivial. -/
theorem isNontrivialFamily_covertFourExampleFamily :
    IsNontrivialFamily covertFourExampleFamily := by
  rw [isNontrivialFamily_iff]
  exact ⟨0, mem_sUnion.mpr ⟨{0, 1}, mem_covertFourExampleFamily.mpr (Or.inl rfl), by simp⟩⟩

/-- The six-set family `covertFourExampleFamily` is union-closed. -/
theorem isUnionClosed_covertFourExampleFamily : IsUnionClosed covertFourExampleFamily := by
  rw [isUnionClosed_def]
  intro A hA B _
  rw [mem_covertFourExampleFamily_iff] at hA ⊢
  refine ⟨mem_union_left B hA.1, fun h1 ↦ hA.2.1 ?_, fun h12 ↦ ?_⟩
  · ext x
    refine ⟨fun hx ↦ h1 ▸ mem_union_left B hx, fun hx ↦ ?_⟩
    rw [mem_singleton_iff.mp hx]
    exact hA.1
  · have hAsub : A ⊆ ({1, 2} : Set (Fin 4)) := h12 ▸ subset_union_left
    have h0 : (0 : Fin 4) ∉ A := fun h ↦ by simpa using hAsub h
    have h3 : (3 : Fin 4) ∉ A := fun h ↦ by simpa using hAsub h
    by_cases h2 : (2 : Fin 4) ∈ A
    · apply hA.2.2
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, hA.1, h2, h3]
    · apply hA.2.1
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, hA.1, h2, h3]

/-- The singleton `{2}` does not belong to `covertFourExampleFamily`. -/
theorem singleton_two_notMem_covertFourExampleFamily :
    ({2} : Set (Fin 4)) ∉ covertFourExampleFamily := by
  rw [mem_covertFourExampleFamily_iff]
  intro h
  simpa using h.1

/-- The minimal members of `avoidingSubfamily covertFourExampleFamily 2` are `{0, 1}` and
`{1, 3}`. -/
theorem minimal_avoidingSubfamily_covertFourExampleFamily_two :
    ∀ A, Minimal (· ∈ avoidingSubfamily covertFourExampleFamily 2) A ↔
      A = {0, 1} ∨ A = {1, 3} := by
  have havoid :
      ∀ {B : Set (Fin 4)}, B ∈ avoidingSubfamily covertFourExampleFamily 2 ↔
        B = {0, 1} ∨ B = {1, 3} ∨ B = {0, 1, 3} := by
    intro B
    rw [mem_avoidingSubfamily, mem_covertFourExampleFamily]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h2⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd (by simp : (2 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))) h2
      · exact Or.inr (Or.inr rfl)
      · exact absurd (by simp : (2 : Fin 4) ∈ ({1, 2, 3} : Set (Fin 4))) h2
      · exact absurd (by simp : (2 : Fin 4) ∈ ({0, 1, 2, 3} : Set (Fin 4))) h2
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
  intro A
  constructor
  · intro hmin
    rcases havoid.mp hmin.prop with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have hle := hmin.2 (havoid.mpr (Or.inl rfl)) (fun x hx ↦ by
        simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
      exact absurd (hle (by simp : (3 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)))) (by simp)
  · rintro (rfl | rfl)
    · refine ⟨havoid.mpr (Or.inl rfl), fun B hB hBA ↦ ?_⟩
      rcases havoid.mp hB with rfl | rfl | rfl
      · exact Subset.rfl
      · exact absurd (hBA (by simp : (3 : Fin 4) ∈ ({1, 3} : Set (Fin 4)))) (by simp)
      · exact absurd (hBA (by simp : (3 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)))) (by simp)
    · refine ⟨havoid.mpr (Or.inr (Or.inl rfl)), fun B hB hBA ↦ ?_⟩
      rcases havoid.mp hB with rfl | rfl | rfl
      · exact absurd (hBA (by simp : (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4)))) (by simp)
      · exact Subset.rfl
      · exact absurd (hBA (by simp : (0 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)))) (by simp)

/-- Element `2` is covert in `covertFourExampleFamily`. -/
theorem isCovert_covertFourExampleFamily : IsCovert covertFourExampleFamily 2 := by
  rw [isCovert_iff]
  refine ⟨mem_sUnion.mpr ⟨{0, 1, 2}, ?_, by simp⟩,
    singleton_two_notMem_covertFourExampleFamily, fun A hA ↦ ?_⟩
  · exact mem_covertFourExampleFamily.mpr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [mem_avoidingSubfamily, mem_covertFourExampleFamily_iff] at hA
    rw [mem_covertFourExampleFamily_iff]
    refine ⟨mem_union_left _ hA.1.1, fun h1 ↦ ?_, fun h12 ↦ ?_⟩
    · have : (2 : Fin 4) ∈ ({1} : Set (Fin 4)) := h1 ▸ mem_union_right _ (mem_singleton 2)
      simp at this
    · have hAsub : A ⊆ ({1, 2} : Set (Fin 4)) := h12 ▸ subset_union_left
      have h0 : (0 : Fin 4) ∉ A := fun h ↦ by simpa using hAsub h
      have h3 : (3 : Fin 4) ∉ A := fun h ↦ by simpa using hAsub h
      apply hA.1.2.1
      refine fin4_set_ext ?_ ?_ ?_ ?_ <;> simp [h0, hA.1.1, hA.2, h3]

/-- Element `2` is abundant in `covertFourExampleFamily`. -/
theorem isAbundant_covertFourExampleFamily : IsAbundant covertFourExampleFamily 2 :=
  isCovert_covertFourExampleFamily.isAbundant

end CovertElementExample

section MinimalAvoidingCriterion

variable {α : Type u} {ℱ : Set (Set α)}

private lemma wellFoundedLT_of_subset [WellFoundedLT ℱ] {𝒢 : Set (Set α)} (h𝒢 : 𝒢 ⊆ ℱ) :
    WellFoundedLT 𝒢 :=
  InvImage.wf (Set.inclusion h𝒢) wellFounded_lt

/-- In a union-closed family `(ℱ, ⊆)` satisfying `WellFoundedLT`, if some
`A ∈ avoidingSubfamily ℱ x` satisfies `A ∪ {x} ∉ ℱ`, then there exists an inclusion-minimal
member `B` of `avoidingSubfamily ℱ x` such that `B ∪ {x} ∉ ℱ`. -/
theorem exists_minimal_avoidingSubfamily_union_singleton_notMem [WellFoundedLT ℱ]
    (hℱ : IsUnionClosed ℱ) {x : α} (hex : ∃ A ∈ avoidingSubfamily ℱ x, A ∪ {x} ∉ ℱ) :
    ∃ B, Minimal (· ∈ avoidingSubfamily ℱ x) B ∧ B ∪ {x} ∉ ℱ := by
  let 𝒜 : Set (Set α) := {A ∈ avoidingSubfamily ℱ x | A ∪ {x} ∉ ℱ}
  have h𝒜_sub : 𝒜 ⊆ ℱ := fun _ hA ↦ avoidingSubfamily_subset hA.1
  have : WellFoundedLT 𝒜 := wellFoundedLT_of_subset h𝒜_sub
  obtain ⟨A₀, hA₀_av, hA₀_not⟩ := hex
  obtain ⟨B, hBmin⟩ := exists_minimal_mem_of_wellFoundedLT (ℱ := 𝒜) ⟨A₀, hA₀_av, hA₀_not⟩
  have hB_av : B ∈ avoidingSubfamily ℱ x := hBmin.prop.1
  have hB_not : B ∪ {x} ∉ ℱ := hBmin.prop.2
  refine ⟨B, ⟨hB_av, fun B' hB'_av hB'B ↦ ?_⟩, hB_not⟩
  by_cases hB'_mem : B' ∪ {x} ∈ ℱ
  · exfalso
    apply hB_not
    have heq : B ∪ {x} = B ∪ (B' ∪ {x}) := by
      rw [← union_assoc, union_eq_left.mpr hB'B]
    rw [heq]
    exact hℱ.union_mem (avoidingSubfamily_subset hB_av) hB'_mem
  · exact hBmin.2 ⟨hB'_av, hB'_mem⟩ hB'B

/-- In a union-closed family `(ℱ, ⊆)` satisfying `WellFoundedLT`, if `x ∈ ⋃₀ ℱ` and `{x} ∉ ℱ`, and
`A ∪ {x} ∈ ℱ` for every inclusion-minimal member `A` of `avoidingSubfamily ℱ x`, then `x` is
covert in `ℱ`. -/
theorem isCovert_of_forall_minimal_avoidingSubfamily_union_singleton_mem [WellFoundedLT ℱ]
    (hℱ : IsUnionClosed ℱ) {x : α} (hx : x ∈ ⋃₀ ℱ) (hsingle : {x} ∉ ℱ)
    (hmin : ∀ ⦃A⦄, Minimal (· ∈ avoidingSubfamily ℱ x) A → A ∪ {x} ∈ ℱ) :
    IsCovert ℱ x := by
  refine isCovert_iff.mpr ⟨hx, hsingle, fun A hA ↦ ?_⟩
  by_contra hnot
  obtain ⟨B, hBmin, hBnot⟩ :=
    exists_minimal_avoidingSubfamily_union_singleton_notMem hℱ ⟨A, hA, hnot⟩
  exact hBnot (hmin hBmin)

/-- In a union-closed family `(ℱ, ⊆)` satisfying `WellFoundedLT`, if `x ∈ ⋃₀ ℱ` and `A ∪ {x} ∈ ℱ`
for every inclusion-minimal member `A` of `avoidingSubfamily ℱ x`, then `x` is abundant in `ℱ`. -/
theorem isAbundant_of_forall_minimal_avoidingSubfamily_union_singleton_mem [WellFoundedLT ℱ]
    (hℱ : IsUnionClosed ℱ) {x : α} (hx : x ∈ ⋃₀ ℱ)
    (hmin : ∀ ⦃A⦄, Minimal (· ∈ avoidingSubfamily ℱ x) A → A ∪ {x} ∈ ℱ) :
    IsAbundant ℱ x := by
  have hall : ∀ ⦃A⦄, A ∈ avoidingSubfamily ℱ x → A ∪ {x} ∈ ℱ := by
    intro A hA
    by_contra hnot
    obtain ⟨B, hBmin, hBnot⟩ :=
      exists_minimal_avoidingSubfamily_union_singleton_notMem hℱ ⟨A, hA, hnot⟩
    exact hBnot (hmin hBmin)
  refine isAbundant_iff.mpr ⟨hx, ⟨⟨fun A ↦ ⟨A.1 ∪ {x}, mem_containingSubfamily.mpr
    ⟨hall A.2, mem_union_right _ (mem_singleton x)⟩⟩, ?_⟩⟩⟩
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hAB
  have hval : A ∪ {x} = B ∪ {x} := congrArg Subtype.val hAB
  rw [mem_avoidingSubfamily] at hA hB
  apply Subtype.ext
  ext y
  by_cases hy : y = x
  · subst hy
    simp [hA.2, hB.2]
  · have hmem : y ∈ A ∪ {x} ↔ y ∈ B ∪ {x} := by rw [hval]
    simpa [hy] using hmem

end MinimalAvoidingCriterion

section BasisSetsAndInfiniteNatFamily

variable {α : Type u}

/-- Every inclusion-minimal member `B` of a family `ℱ` is a basis set in `ℱ`. -/
theorem isBasisSet_of_minimal {ℱ : Set (Set α)} {B : Set α} (hB : Minimal (· ∈ ℱ) B) :
    IsBasisSet ℱ B := by
  refine isBasisSet_iff.mpr ⟨hB.prop, fun X hX Y _ hXY ↦ Or.inl ?_⟩
  exact (hB.eq_of_le hX (hXY ▸ subset_union_left)).symm

/-- If `(ℱ, ⊆)` satisfies `WellFoundedLT` and `X ∈ ℱ`, then `X` contains an inclusion-minimal
member `M` of `ℱ` that is a basis set in `ℱ`. -/
theorem exists_minimal_and_isBasisSet_subset_of_wellFoundedLT {ℱ : Set (Set α)}
    [WellFoundedLT ℱ] {X : Set α} (hX : X ∈ ℱ) :
    ∃ M, Minimal (· ∈ ℱ) M ∧ IsBasisSet ℱ M ∧ M ⊆ X := by
  obtain ⟨M, hM, hMX⟩ := exists_minimal_subset_of_wellFoundedLT hX
  exact ⟨M, hM, isBasisSet_of_minimal hM, hMX⟩

/-- The family `{A : Set ℕ | A.Infinite}` of all infinite subsets of `ℕ`. -/
def infiniteNatFamily : Set (Set ℕ) := {A : Set ℕ | A.Infinite}

theorem infiniteNatFamily_def : infiniteNatFamily = {A : Set ℕ | A.Infinite} := by
  rfl

@[simp, grind =]
theorem mem_infiniteNatFamily {A : Set ℕ} : A ∈ infiniteNatFamily ↔ A.Infinite := by
  rfl

@[simp]
theorem sUnion_infiniteNatFamily : ⋃₀ infiniteNatFamily = Set.univ := by
  ext n
  simp only [mem_sUnion, mem_infiniteNatFamily, mem_univ, iff_true]
  exact ⟨Set.univ, infinite_univ, mem_univ n⟩

/-- The infinite-subset family `infiniteNatFamily` is nontrivial. -/
theorem isNontrivialFamily_infiniteNatFamily : IsNontrivialFamily infiniteNatFamily := by
  rw [isNontrivialFamily_iff, sUnion_infiniteNatFamily]
  exact ⟨0, mem_univ 0⟩

/-- The infinite-subset family `infiniteNatFamily` is union-closed. -/
theorem isUnionClosed_infiniteNatFamily : IsUnionClosed infiniteNatFamily := by
  rw [isUnionClosed_def]
  intro A hA _ _
  exact hA.mono subset_union_left

/-- No subset `A : Set ℕ` is a basis set in `infiniteNatFamily`. -/
theorem not_isBasisSet_infiniteNatFamily (A : Set ℕ) : ¬ IsBasisSet infiniteNatFamily A := by
  intro hA
  rw [isBasisSet_iff, mem_infiniteNatFamily] at hA
  have hAne : A.Nonempty := hA.1.nonempty
  let x₁ : ℕ := sInf A
  have hx₁ : x₁ ∈ A := Nat.sInf_mem hAne
  have hAne' : (A \ {x₁}).Nonempty := (hA.1.sdiff (finite_singleton x₁)).nonempty
  let x₂ : ℕ := sInf (A \ {x₁})
  have hx₂_diff : x₂ ∈ A \ {x₁} := Nat.sInf_mem hAne'
  have hx₂ : x₂ ∈ A := hx₂_diff.1
  have hne : x₂ ≠ x₁ := by simpa using hx₂_diff.2
  have hA₁ : A \ {x₁} ∈ infiniteNatFamily := hA.1.sdiff (finite_singleton x₁)
  have hA₂ : A \ {x₂} ∈ infiniteNatFamily := hA.1.sdiff (finite_singleton x₂)
  have hunion : A = (A \ {x₁}) ∪ (A \ {x₂}) := by
    ext y
    simp only [mem_union, mem_sdiff, mem_singleton_iff]
    constructor
    · intro hy
      by_cases hy1 : y = x₁
      · exact Or.inr ⟨hy, hy1 ▸ hne.symm⟩
      · exact Or.inl ⟨hy, hy1⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  rcases hA.2 hA₁ hA₂ hunion with heq | heq
  · have : x₁ ∈ A \ {x₁} := heq ▸ hx₁
    simp at this
  · have : x₂ ∈ A \ {x₂} := heq ▸ hx₂
    simp at this

/-- The infinite-subset family `(infiniteNatFamily, ⊆)` fails `WellFoundedLT`. -/
theorem not_wellFoundedLT_infiniteNatFamily : ¬ WellFoundedLT infiniteNatFamily := by
  intro hwf
  have hIci_inf : ∀ i : ℕ, (Set.Ici i).Infinite := fun i ↦
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ i + k)
      (fun _ _ h ↦ Nat.add_left_cancel h) (fun k ↦ Nat.le_add_right i k)
  let f : ℕ → infiniteNatFamily := fun i ↦ ⟨Set.Ici i, hIci_inf i⟩
  have hf : ∀ i, f (i + 1) < f i := by
    intro i
    change Set.Ici (i + 1) ⊂ Set.Ici i
    refine ssubset_iff_subset_ne.mpr
      ⟨fun _ hn ↦ le_trans (Nat.le_succ i) hn, fun heq ↦ ?_⟩
    have hi : i ∈ Set.Ici (i + 1) := heq ▸ mem_Ici.mpr le_rfl
    rw [mem_Ici] at hi
    lia
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨f, hf⟩

/-- The explicit bijection `A ↦ A ∪ {x}` (with inverse `B ↦ B \ {x}`) between
`avoidingSubfamily infiniteNatFamily x` and `containingSubfamily infiniteNatFamily x`. -/
def avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily (x : ℕ) :
    avoidingSubfamily infiniteNatFamily x ≃ containingSubfamily infiniteNatFamily x where
  toFun A :=
    ⟨A.1 ∪ {x}, mem_containingSubfamily.mpr
      ⟨(mem_avoidingSubfamily.mp A.2).1.mono subset_union_left,
        mem_union_right _ (mem_singleton x)⟩⟩
  invFun B :=
    ⟨B.1 \ {x}, mem_avoidingSubfamily.mpr
      ⟨(mem_containingSubfamily.mp B.2).1.sdiff (finite_singleton x),
        fun h ↦ h.2 (mem_singleton x)⟩⟩
  left_inv A := by
    apply Subtype.ext
    have hxA : x ∉ A.1 := (mem_avoidingSubfamily.mp A.2).2
    ext y
    simp only [mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hy | rfl, hne⟩
      · exact hy
      · exact absurd rfl hne
    · intro hy
      exact ⟨Or.inl hy, fun h ↦ hxA (h ▸ hy)⟩
  right_inv B := by
    apply Subtype.ext
    have hxB : x ∈ B.1 := (mem_containingSubfamily.mp B.2).2
    ext y
    simp only [mem_union, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (⟨hy, _⟩ | rfl)
      · exact hy
      · exact hxB
    · intro hy
      by_cases hyx : y = x
      · exact Or.inr hyx
      · exact Or.inl ⟨hy, hyx⟩

@[simp, grind =]
theorem coe_avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily_apply (x : ℕ)
    (A : avoidingSubfamily infiniteNatFamily x) :
    (avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily x A : Set ℕ) = A.1 ∪ {x} := by
  rfl

@[simp, grind =]
theorem coe_avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily_symm_apply (x : ℕ)
    (B : containingSubfamily infiniteNatFamily x) :
    ((avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily x).symm B : Set ℕ) =
      B.1 \ {x} := by
  rfl

/-- Every natural number `x : ℕ` is covert in `infiniteNatFamily`. -/
theorem isCovert_infiniteNatFamily (x : ℕ) : IsCovert infiniteNatFamily x := by
  refine isCovert_iff.mpr
    ⟨sUnion_infiniteNatFamily ▸ mem_univ x, (finite_singleton x).not_infinite, fun A hA ↦ ?_⟩
  exact (mem_containingSubfamily.mp
    (avoidingSubfamilyEquivContainingSubfamilyInfiniteNatFamily x ⟨A, hA⟩).2).1

/-- Every natural number `x : ℕ` is abundant in `infiniteNatFamily`. -/
theorem isAbundant_infiniteNatFamily (x : ℕ) : IsAbundant infiniteNatFamily x :=
  (isCovert_infiniteNatFamily x).isAbundant

/-- For distinct natural numbers `a ≠ b`, `containingSubfamily infiniteNatFamily a` is not
contained in `containingSubfamily infiniteNatFamily b`. -/
theorem containingSubfamilies_antichain_infiniteNatFamily {a b : ℕ} (hne : a ≠ b) :
    ¬ containingSubfamily infiniteNatFamily a ⊆ containingSubfamily infiniteNatFamily b := by
  intro hsub
  have hmem : (Set.univ \ {b} : Set ℕ) ∈ containingSubfamily infiniteNatFamily a :=
    mem_containingSubfamily.mpr
      ⟨infinite_univ.sdiff (finite_singleton b), ⟨mem_univ a, by simpa using hne⟩⟩
  have hmem_b := (mem_containingSubfamily.mp (hsub hmem)).2
  simp at hmem_b

/-- The neighborhood collection `(containingSubfamilies infiniteNatFamily, ⊆)` is an antichain. -/
theorem isAntichain_containingSubfamilies_infiniteNatFamily :
    IsAntichain (· ⊆ ·) (containingSubfamilies infiniteNatFamily) := by
  intro A hA B hB hne hsub
  obtain ⟨a, -, rfl⟩ := mem_containingSubfamilies.mp hA
  obtain ⟨b, -, rfl⟩ := mem_containingSubfamilies.mp hB
  have hab : a ≠ b := fun h ↦ hne (by rw [h])
  exact containingSubfamilies_antichain_infiniteNatFamily hab hsub

/-- Every natural number `a : ℕ` is optimal in `infiniteNatFamily`. -/
theorem isOptimal_infiniteNatFamily (a : ℕ) : IsOptimal infiniteNatFamily a := by
  refine isOptimal_iff.mpr ⟨sUnion_infiniteNatFamily ▸ mem_univ a, fun b _ hsub ↦ ?_⟩
  by_contra hne
  have hab : a ≠ b := fun h ↦ hne (by rw [h])
  exact containingSubfamilies_antichain_infiniteNatFamily hab hsub

end BasisSetsAndInfiniteNatFamily

end Papers.arxiv_2412_18740
